module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amon Lahr, Anna Scampicchio, Johannes
   Köhler, Melanie N. Zeilinger, "Optimal uncertainty bounds for multivariate kernel regression
   under bounded noise: A Gaussian process-based dual function", arXiv:2603.16481 (v3),
   https://arxiv.org/abs/2603.16481. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_16481.RepresenterAndDuality

/-!
# Analytical Relaxation and Closed-Form Dual Function

This module formalizes Appendix C (`\label{sec:app_relaxed_solution}`, eqs. (20)–(21)) and the
Lagrangian reparametrization and closed-form supremum of
Lahr et al. (2026), *Optimal uncertainty bounds for multivariate kernel regression under bounded
noise: A Gaussian process-based dual function* (`arXiv:2603.16481v3`), under standard Lean axioms.
-/

@[expose] public section

open InnerProductSpace Matrix
open scoped ComplexOrder

namespace Papers.arxiv_2603_16481

/-! ### Internal Feature and Matrix Helpers -/

section PrivateHelpers

variable {N n_f n_con r : ℕ}

private theorem res_noisePrecMat_quadForm (P_w : Fin n_con → Matrix (Fin N) (Fin N) ℝ)
    (σ : Fin n_con → ℝ) (res : Fin N → ℝ) :
    res ⬝ᵥ (noisePrecMat P_w σ *ᵥ res) =
      ∑ j : Fin n_con, ((σ j)⁻¹ ^ 2) * (res ⬝ᵥ (P_w j *ᵥ res)) := by
  simp only [noisePrecMat_def, mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
  calc ∑ a : Fin N, ∑ b : Fin N, ∑ j : Fin n_con, res a * ((σ j)⁻¹ ^ 2 * P_w j a b * res b)
      = ∑ a : Fin N, ∑ j : Fin n_con, ∑ b : Fin N, res a * ((σ j)⁻¹ ^ 2 * P_w j a b * res b) :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ j : Fin n_con, ∑ a : Fin N, ∑ b : Fin N, res a * ((σ j)⁻¹ ^ 2 * P_w j a b * res b) :=
        Finset.sum_comm
    _ = ∑ j : Fin n_con, ∑ a : Fin N, ∑ b : Fin N,
          (σ j)⁻¹ ^ 2 * (res a * (P_w j a b * res b)) := by
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun a _ ↦
          Finset.sum_congr rfl fun b _ ↦ by ring

private theorem posDef_mul_inv {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef) :
    M * M⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit)

private theorem posDef_inv_mul {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef) :
    M⁻¹ * M = 1 :=
  Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit)

private theorem posDef_transpose {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef) :
    Mᵀ = M := by
  have hh := hM.isHermitian
  rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at hh

private theorem posSemidef_mul_transpose_self {m k : ℕ} {M : Matrix (Fin k) (Fin k) ℝ}
    (hM : M.PosSemidef) (A : Matrix (Fin m) (Fin k) ℝ) :
    (A * M * Aᵀ).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v ↦ ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    simp only [transpose_mul, transpose_transpose]
    have hh := hM.isHermitian
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at hh
    rw [hh, Matrix.mul_assoc]
  · simp only [star_trivial]
    have hquad : v ⬝ᵥ ((A * M * Aᵀ) *ᵥ v) = (Aᵀ *ᵥ v) ⬝ᵥ (M *ᵥ (Aᵀ *ᵥ v)) := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        ← Matrix.mulVec_transpose]
    rw [hquad]
    simpa using hM.dotProduct_mulVec_nonneg (Aᵀ *ᵥ v)

private theorem dotProduct_testFeatureMat_mulVec
    (Φ : Matrix (Fin (N + 1) × Fin n_f) (Fin r) ℝ)
    (h : EuclideanSpace ℝ (Fin n_f)) (θ : Fin r → ℝ) :
    h.ofLp ⬝ᵥ (testFeatureMat Φ *ᵥ θ) = ((testFeatureMat Φ)ᵀ *ᵥ h.ofLp) ⬝ᵥ θ := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]

end PrivateHelpers

/-! ### Lagrangian, Dual Function, and Relaxed Finite-Dimensional Problem -/

section LagrangianAndRelaxation

variable {N n_f n_con r : ℕ}

/-- Reparametrized Lagrangian `\mathcal{L}^\sigma(\theta, \lambda_0, \sigma)`. -/
noncomputable def lagrangianRelaxed (c : Fin N → EuclideanSpace ℝ (Fin n_f)) (y : Fin N → ℝ)
    (P_w : Fin n_con → Matrix (Fin N) (Fin N) ℝ) (Γ_w : Fin n_con → ℝ) (Γ_f : ℝ)
    (Φ : Matrix (Fin (N + 1) × Fin n_f) (Fin r) ℝ) (h : EuclideanSpace ℝ (Fin n_f))
    (lam0 : ℝ) (σ : Fin n_con → ℝ) (θ : Fin r → ℝ) : ℝ :=
  h.ofLp ⬝ᵥ (testFeatureMat Φ *ᵥ θ) - lam0 * (θ ⬝ᵥ θ - Γ_f ^ 2) -
    lam0 *
      ((y - (measBlockMat c)ᵀ *ᵥ (trainFeatureMat Φ *ᵥ θ)) ⬝ᵥ
        (noisePrecMat P_w σ *ᵥ (y - (measBlockMat c)ᵀ *ᵥ (trainFeatureMat Φ *ᵥ θ))) -
        ∑ j : Fin n_con, (Γ_w j) ^ 2 / (σ j) ^ 2)

/-- Definitional unfolding of `lagrangianRelaxed`. -/
theorem lagrangianRelaxed_def (c : Fin N → EuclideanSpace ℝ (Fin n_f)) (y : Fin N → ℝ)
    (P_w : Fin n_con → Matrix (Fin N) (Fin N) ℝ) (Γ_w : Fin n_con → ℝ) (Γ_f : ℝ)
    (Φ : Matrix (Fin (N + 1) × Fin n_f) (Fin r) ℝ) (h : EuclideanSpace ℝ (Fin n_f))
    (lam0 : ℝ) (σ : Fin n_con → ℝ) (θ : Fin r → ℝ) :
    lagrangianRelaxed c y P_w Γ_w Γ_f Φ h lam0 σ θ =
      h.ofLp ⬝ᵥ (testFeatureMat Φ *ᵥ θ) - lam0 * (θ ⬝ᵥ θ - Γ_f ^ 2) -
        lam0 *
          ((y - (measBlockMat c)ᵀ *ᵥ (trainFeatureMat Φ *ᵥ θ)) ⬝ᵥ
            (noisePrecMat P_w σ *ᵥ (y - (measBlockMat c)ᵀ *ᵥ (trainFeatureMat Φ *ᵥ θ))) -
            ∑ j : Fin n_con, (Γ_w j) ^ 2 / (σ j) ^ 2) :=
  rfl

/-- Reparameterizing `\lambda_j = \lambda_0 \sigma_j^{-2}` identifies `lagrangianRelaxed` with
`finDimLagrangian`. -/
theorem lagrangianRelaxed_eq_finDimLagrangian (c : Fin N → EuclideanSpace ℝ (Fin n_f))
    (y : Fin N → ℝ) (P_w : Fin n_con → Matrix (Fin N) (Fin N) ℝ) (Γ_w : Fin n_con → ℝ)
    (Γ_f : ℝ) (Φ : Matrix (Fin (N + 1) × Fin n_f) (Fin r) ℝ) (h : EuclideanSpace ℝ (Fin n_f))
    (lam0 : ℝ) (σ : Fin n_con → ℝ) (θ : Fin r → ℝ) :
    lagrangianRelaxed c y P_w Γ_w Γ_f Φ h lam0 σ θ =
      finDimLagrangian c y P_w Γ_w Γ_f Φ h θ lam0 (fun j ↦ lam0 * (σ j)⁻¹ ^ 2) := by
  set res := y - (measBlockMat c)ᵀ *ᵥ (trainFeatureMat Φ *ᵥ θ)
  rw [lagrangianRelaxed_def, finDimLagrangian_def]
  change h.ofLp ⬝ᵥ (testFeatureMat Φ *ᵥ θ) - lam0 * (θ ⬝ᵥ θ - Γ_f ^ 2) -
    lam0 * (res ⬝ᵥ (noisePrecMat P_w σ *ᵥ res) - ∑ j : Fin n_con, (Γ_w j) ^ 2 / (σ j) ^ 2) =
    h.ofLp ⬝ᵥ (testFeatureMat Φ *ᵥ θ) - lam0 * (θ ⬝ᵥ θ - Γ_f ^ 2) -
      ∑ j : Fin n_con, lam0 * (σ j)⁻¹ ^ 2 * (res ⬝ᵥ (P_w j *ᵥ res) - (Γ_w j) ^ 2)
  rw [res_noisePrecMat_quadForm P_w σ res]
  simp only [mul_sub, Finset.mul_sum, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [div_eq_mul_inv, inv_pow]
  ring

/-- Single-quadratic-constraint feasible set of the relaxed primal problem. -/
def relaxedFeasibleSet (c : Fin N → EuclideanSpace ℝ (Fin n_f)) (y : Fin N → ℝ)
    (P_w : Fin n_con → Matrix (Fin N) (Fin N) ℝ) (Γ_w : Fin n_con → ℝ) (Γ_f : ℝ)
    (Φ : Matrix (Fin (N + 1) × Fin n_f) (Fin r) ℝ) (σ : Fin n_con → ℝ) : Set (Fin r → ℝ) :=
  { θ | θ ⬝ᵥ θ +
        (y - (measBlockMat c)ᵀ *ᵥ (trainFeatureMat Φ *ᵥ θ)) ⬝ᵥ
          (noisePrecMat P_w σ *ᵥ (y - (measBlockMat c)ᵀ *ᵥ (trainFeatureMat Φ *ᵥ θ))) ≤
        Γ_f ^ 2 + ∑ j : Fin n_con, (Γ_w j) ^ 2 / (σ j) ^ 2 }

/-- Definitional unfolding of `relaxedFeasibleSet`. -/
theorem relaxedFeasibleSet_def (c : Fin N → EuclideanSpace ℝ (Fin n_f)) (y : Fin N → ℝ)
    (P_w : Fin n_con → Matrix (Fin N) (Fin N) ℝ) (Γ_w : Fin n_con → ℝ) (Γ_f : ℝ)
    (Φ : Matrix (Fin (N + 1) × Fin n_f) (Fin r) ℝ) (σ : Fin n_con → ℝ) :
    relaxedFeasibleSet c y P_w Γ_w Γ_f Φ σ =
      { θ | θ ⬝ᵥ θ +
            (y - (measBlockMat c)ᵀ *ᵥ (trainFeatureMat Φ *ᵥ θ)) ⬝ᵥ
              (noisePrecMat P_w σ *ᵥ (y - (measBlockMat c)ᵀ *ᵥ (trainFeatureMat Φ *ᵥ θ))) ≤
            Γ_f ^ 2 + ∑ j : Fin n_con, (Γ_w j) ^ 2 / (σ j) ^ 2 } :=
  rfl

/-- Membership characterization for `relaxedFeasibleSet`. -/
@[simp]
theorem mem_relaxedFeasibleSet_iff {c : Fin N → EuclideanSpace ℝ (Fin n_f)} {y : Fin N → ℝ}
    {P_w : Fin n_con → Matrix (Fin N) (Fin N) ℝ} {Γ_w : Fin n_con → ℝ} {Γ_f : ℝ}
    {Φ : Matrix (Fin (N + 1) × Fin n_f) (Fin r) ℝ} {σ : Fin n_con → ℝ} {θ : Fin r → ℝ} :
    θ ∈ relaxedFeasibleSet c y P_w Γ_w Γ_f Φ σ ↔
      θ ⬝ᵥ θ +
        (y - (measBlockMat c)ᵀ *ᵥ (trainFeatureMat Φ *ᵥ θ)) ⬝ᵥ
          (noisePrecMat P_w σ *ᵥ (y - (measBlockMat c)ᵀ *ᵥ (trainFeatureMat Φ *ᵥ θ))) ≤
        Γ_f ^ 2 + ∑ j : Fin n_con, (Γ_w j) ^ 2 / (σ j) ^ 2 :=
  Iff.rfl

/-- Every feasible point of is feasible for the relaxed problem. -/
theorem finDimFeasibleSet_subset_relaxedFeasibleSet (c : Fin N → EuclideanSpace ℝ (Fin n_f))
    (y : Fin N → ℝ) (P_w : Fin n_con → Matrix (Fin N) (Fin N) ℝ) (Γ_w : Fin n_con → ℝ)
    (Γ_f : ℝ) (Φ : Matrix (Fin (N + 1) × Fin n_f) (Fin r) ℝ) (σ : Fin n_con → ℝ) :
    finDimFeasibleSet c y P_w Γ_w Γ_f Φ ⊆ relaxedFeasibleSet c y P_w Γ_w Γ_f Φ σ := by
  intro θ hθ
  rcases hθ with ⟨hθ_norm, hθ_noise⟩
  rw [mem_relaxedFeasibleSet_iff]
  set res := y - (measBlockMat c)ᵀ *ᵥ (trainFeatureMat Φ *ᵥ θ)
  have hsum : res ⬝ᵥ (noisePrecMat P_w σ *ᵥ res) ≤ ∑ j : Fin n_con, (Γ_w j) ^ 2 / (σ j) ^ 2 := by
    rw [res_noisePrecMat_quadForm P_w σ res]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [div_eq_mul_inv, inv_pow, mul_comm ((Γ_w j) ^ 2)]
    exact mul_le_mul_of_nonneg_left (hθ_noise j) (inv_nonneg.mpr (sq_nonneg (σ j)))
  linarith

end LagrangianAndRelaxation

/-! ### Schur Complement Matrix and Woodbury / Push-Through Identities -/

section SchurAndWoodbury

variable {X : Type*} {N n_f n_con r : ℕ}

/-- Schur complement matrix `S = I + A P^w_\sigma A^\top \in \mathbb{R}^{r \times r}`, where
`A = \Phi_{1:N}^\top C` (Appendix C). -/
noncomputable def schurMat (c : Fin N → EuclideanSpace ℝ (Fin n_f))
    (P_w : Fin n_con → Matrix (Fin N) (Fin N) ℝ)
    (Φ : Matrix (Fin (N + 1) × Fin n_f) (Fin r) ℝ) (σ : Fin n_con → ℝ) :
    Matrix (Fin r) (Fin r) ℝ :=
  (1 : Matrix (Fin r) (Fin r) ℝ) +
    ((trainFeatureMat Φ)ᵀ * measBlockMat c) * noisePrecMat P_w σ *
      ((measBlockMat c)ᵀ * trainFeatureMat Φ)

/-- Definitional unfolding of `schurMat`. -/
theorem schurMat_def (c : Fin N → EuclideanSpace ℝ (Fin n_f))
    (P_w : Fin n_con → Matrix (Fin N) (Fin N) ℝ)
    (Φ : Matrix (Fin (N + 1) × Fin n_f) (Fin r) ℝ) (σ : Fin n_con → ℝ) :
    schurMat c P_w Φ σ =
      (1 : Matrix (Fin r) (Fin r) ℝ) +
        ((trainFeatureMat Φ)ᵀ * measBlockMat c) * noisePrecMat P_w σ *
          ((measBlockMat c)ᵀ * trainFeatureMat Φ) :=
  rfl

/-- `schurMat c P_w Φ σ` is positive definite for `σ > 0`. -/
theorem schurMat_posDef (c : Fin N → EuclideanSpace ℝ (Fin n_f))
    {P_w : Fin n_con → Matrix (Fin N) (Fin N) ℝ}
    (hpsd : ∀ j, (P_w j).PosSemidef) (hpd : (∑ j, P_w j).PosDef)
    {Φ : Matrix (Fin (N + 1) × Fin n_f) (Fin r) ℝ}
    {σ : Fin n_con → ℝ} (hσ : PosNoiseParams σ) :
    (schurMat c P_w Φ σ).PosDef := by
  have hP_psd : (noisePrecMat P_w σ).PosSemidef := (noisePrecMat_posDef hpsd hpd hσ).posSemidef
  have hterm : (((trainFeatureMat Φ)ᵀ * measBlockMat c) * noisePrecMat P_w σ *
      ((measBlockMat c)ᵀ * trainFeatureMat Φ)).PosSemidef := by
    have htr : ((trainFeatureMat Φ)ᵀ * measBlockMat c)ᵀ =
        (measBlockMat c)ᵀ * trainFeatureMat Φ := by
      simp [transpose_mul]
    rw [← htr]
    exact posSemidef_mul_transpose_self hP_psd _
  rw [schurMat_def]
  exact Matrix.PosDef.one.add_posSemidef hterm

/-- Right inverse identity `S * S⁻¹ = 1` for `schurMat`. -/
theorem schurMat_mul_inv (c : Fin N → EuclideanSpace ℝ (Fin n_f))
    {P_w : Fin n_con → Matrix (Fin N) (Fin N) ℝ}
    (hpsd : ∀ j, (P_w j).PosSemidef) (hpd : (∑ j, P_w j).PosDef)
    {Φ : Matrix (Fin (N + 1) × Fin n_f) (Fin r) ℝ}
    {σ : Fin n_con → ℝ} (hσ : PosNoiseParams σ) :
    schurMat c P_w Φ σ * (schurMat c P_w Φ σ)⁻¹ = 1 :=
  posDef_mul_inv (schurMat_posDef c hpsd hpd hσ)

/-- Left inverse identity `S⁻¹ * S = 1` for `schurMat`. -/
theorem inv_mul_schurMat (c : Fin N → EuclideanSpace ℝ (Fin n_f))
    {P_w : Fin n_con → Matrix (Fin N) (Fin N) ℝ}
    (hpsd : ∀ j, (P_w j).PosSemidef) (hpd : (∑ j, P_w j).PosDef)
    {Φ : Matrix (Fin (N + 1) × Fin n_f) (Fin r) ℝ}
    {σ : Fin n_con → ℝ} (hσ : PosNoiseParams σ) :
    (schurMat c P_w Φ σ)⁻¹ * schurMat c P_w Φ σ = 1 :=
  posDef_inv_mul (schurMat_posDef c hpsd hpd hσ)

variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [RKHS ℝ H X (EuclideanSpace ℝ (Fin n_f))]

private theorem kernelBlockMat_train_eq_feature {x : Fin N → X} {x_test : X}
    {Φ : Matrix (Fin (N + 1) × Fin n_f) (Fin r) ℝ}
    (hPhi : IsFeatureFactorization (kernelBlockMat H (Fin.snoc x x_test) (Fin.snoc x x_test)) Φ) :
    kernelBlockMat H x x = trainFeatureMat Φ * (trainFeatureMat Φ)ᵀ := by
  ext p q
  have hentry : kernelBlockMat H x x p q =
      kernelBlockMat H (Fin.snoc x x_test) (Fin.snoc x x_test)
        (p.1.castSucc, p.2) (q.1.castSucc, q.2) := by
    simp only [kernelBlockMat_apply, Fin.snoc_castSucc]
  rw [hentry, hPhi.1]
  simp only [Matrix.mul_apply, transpose_apply, trainFeatureMat_apply]

private theorem kernelBlockMat_test_train_apply {x : Fin N → X} {x_test : X}
    {Φ : Matrix (Fin (N + 1) × Fin n_f) (Fin r) ℝ}
    (hPhi : IsFeatureFactorization (kernelBlockMat H (Fin.snoc x x_test) (Fin.snoc x x_test)) Φ)
    (a : Fin n_f) (q : Fin N × Fin n_f) :
    kernelBlockMat H (fun _ : Fin 1 ↦ x_test) x (0, a) q =
      (testFeatureMat Φ * (trainFeatureMat Φ)ᵀ) a q := by
  have hentry : kernelBlockMat H (fun _ : Fin 1 ↦ x_test) x (0, a) q =
      kernelBlockMat H (Fin.snoc x x_test) (Fin.snoc x x_test)
        (Fin.last N, a) (q.1.castSucc, q.2) := by
    simp only [kernelBlockMat_apply, Fin.snoc_last, Fin.snoc_castSucc]
  rw [hentry, hPhi.1]
  simp only [Matrix.mul_apply, transpose_apply, testFeatureMat_apply, trainFeatureMat_apply]

private theorem kernelBlockMat_train_test_apply {x : Fin N → X} {x_test : X}
    {Φ : Matrix (Fin (N + 1) × Fin n_f) (Fin r) ℝ}
    (hPhi : IsFeatureFactorization (kernelBlockMat H (Fin.snoc x x_test) (Fin.snoc x x_test)) Φ)
    (p : Fin N × Fin n_f) (b : Fin n_f) :
    kernelBlockMat H x (fun _ : Fin 1 ↦ x_test) p (0, b) =
      (trainFeatureMat Φ * (testFeatureMat Φ)ᵀ) p b := by
  have htr : kernelBlockMat H x (fun _ : Fin 1 ↦ x_test) p (0, b) =
      kernelBlockMat H (fun _ : Fin 1 ↦ x_test) x (0, b) p := by
    rw [← kernelBlockMat_transpose H (fun _ : Fin 1 ↦ x_test) x, transpose_apply]
  rw [htr, kernelBlockMat_test_train_apply H hPhi]
  simp only [Matrix.mul_apply, transpose_apply]
  refine Finset.sum_congr rfl fun k _ ↦ mul_comm _ _

private theorem kernelBlockMat_test_test_apply {x : Fin N → X} {x_test : X}
    {Φ : Matrix (Fin (N + 1) × Fin n_f) (Fin r) ℝ}
    (hPhi : IsFeatureFactorization (kernelBlockMat H (Fin.snoc x x_test) (Fin.snoc x x_test)) Φ)
    (a b : Fin n_f) :
    kernelBlockMat H (fun _ : Fin 1 ↦ x_test) (fun _ : Fin 1 ↦ x_test) (0, a) (0, b) =
      (testFeatureMat Φ * (testFeatureMat Φ)ᵀ) a b := by
  have hentry :
      kernelBlockMat H (fun _ : Fin 1 ↦ x_test) (fun _ : Fin 1 ↦ x_test) (0, a) (0, b) =
        kernelBlockMat H (Fin.snoc x x_test) (Fin.snoc x x_test)
          (Fin.last N, a) (Fin.last N, b) := by
    simp only [kernelBlockMat_apply, Fin.snoc_last]
  rw [hentry, hPhi.1]
  simp only [Matrix.mul_apply, transpose_apply, testFeatureMat_apply]

/-- Feature-space representation `\hat{K}_\sigma = A^\top A + (P^w_\sigma)^{-1}` of the projected
Gram matrix, where `A = \Phi_{1:N}^\top C` (Appendix C). -/
theorem gramMat_eq_feature (x : Fin N → X) (c : Fin N → EuclideanSpace ℝ (Fin n_f))
    (P_w : Fin n_con → Matrix (Fin N) (Fin N) ℝ) (σ : Fin n_con → ℝ) {x_test : X}
    {Φ : Matrix (Fin (N + 1) × Fin n_f) (Fin r) ℝ}
    (hPhi : IsFeatureFactorization (kernelBlockMat H (Fin.snoc x x_test) (Fin.snoc x x_test)) Φ) :
    gramMat H x c P_w σ =
      ((measBlockMat c)ᵀ * trainFeatureMat Φ) * ((trainFeatureMat Φ)ᵀ * measBlockMat c) +
        (noisePrecMat P_w σ)⁻¹ := by
  rw [gramMat_def, noiseCovMat_def, kernelBlockMat_train_eq_feature H hPhi]
  simp only [Matrix.mul_assoc]

/-- Push-through identity `S^{-1} A P^w_\sigma = A \hat{K}_\sigma^{-1}` (Appendix C). -/
theorem schurMat_inv_mul_eq_mul_gramMat_inv (x : Fin N → X)
    (c : Fin N → EuclideanSpace ℝ (Fin n_f)) {P_w : Fin n_con → Matrix (Fin N) (Fin N) ℝ}
    (hpsd : ∀ j, (P_w j).PosSemidef) (hpd : (∑ j, P_w j).PosDef)
    {σ : Fin n_con → ℝ} (hσ : PosNoiseParams σ) {x_test : X}
    {Φ : Matrix (Fin (N + 1) × Fin n_f) (Fin r) ℝ}
    (hPhi : IsFeatureFactorization (kernelBlockMat H (Fin.snoc x x_test) (Fin.snoc x x_test)) Φ) :
    (schurMat c P_w Φ σ)⁻¹ * ((trainFeatureMat Φ)ᵀ * measBlockMat c) * noisePrecMat P_w σ =
      ((trainFeatureMat Φ)ᵀ * measBlockMat c) * (gramMat H x c P_w σ)⁻¹ := by
  set A := (trainFeatureMat Φ)ᵀ * measBlockMat c
  set A_T := (measBlockMat c)ᵀ * trainFeatureMat Φ
  set P := noisePrecMat P_w σ
  set S := schurMat c P_w Φ σ
  set K := gramMat H x c P_w σ
  have hP_pd : P.PosDef := noisePrecMat_posDef hpsd hpd hσ
  have hK_pd : K.PosDef := gramMat_posDef H x c hpsd hpd hσ
  have hAP_K : A * P * K = S * A := by
    have hK : K = A_T * A + P⁻¹ := gramMat_eq_feature H x c P_w σ hPhi
    have hS : S = 1 + A * P * A_T := schurMat_def c P_w Φ σ
    rw [hK, hS, Matrix.mul_add, Matrix.add_mul, Matrix.one_mul, add_comm]
    congr 1
    · calc A * P * P⁻¹ = A * (P * P⁻¹) := by simp [Matrix.mul_assoc]
        _ = A * (1 : Matrix (Fin N) (Fin N) ℝ) := by rw [posDef_mul_inv hP_pd]
        _ = A := Matrix.mul_one A
    · simp only [Matrix.mul_assoc]
  calc S⁻¹ * A * P
      = S⁻¹ * (A * P * (1 : Matrix (Fin N) (Fin N) ℝ)) := by simp [Matrix.mul_assoc]
    _ = S⁻¹ * (A * P * (K * K⁻¹)) := by rw [posDef_mul_inv hK_pd]
    _ = S⁻¹ * ((A * P * K) * K⁻¹) := by simp [Matrix.mul_assoc]
    _ = S⁻¹ * ((S * A) * K⁻¹) := by rw [hAP_K]
    _ = (S⁻¹ * S) * (A * K⁻¹) := by simp [Matrix.mul_assoc]
    _ = (1 : Matrix (Fin r) (Fin r) ℝ) * (A * K⁻¹) := by rw [inv_mul_schurMat c hpsd hpd hσ]
    _ = A * K⁻¹ := Matrix.one_mul _

/-- Woodbury matrix identity
`\hat{K}_\sigma^{-1} = P^w_\sigma - P^w_\sigma A^\top S^{-1} A P^w_\sigma` (Appendix C). -/
theorem gramMat_inv_woodbury (x : Fin N → X) (c : Fin N → EuclideanSpace ℝ (Fin n_f))
    {P_w : Fin n_con → Matrix (Fin N) (Fin N) ℝ}
    (hpsd : ∀ j, (P_w j).PosSemidef) (hpd : (∑ j, P_w j).PosDef)
    {σ : Fin n_con → ℝ} (hσ : PosNoiseParams σ) {x_test : X}
    {Φ : Matrix (Fin (N + 1) × Fin n_f) (Fin r) ℝ}
    (hPhi : IsFeatureFactorization (kernelBlockMat H (Fin.snoc x x_test) (Fin.snoc x x_test)) Φ) :
    (gramMat H x c P_w σ)⁻¹ =
      noisePrecMat P_w σ -
        noisePrecMat P_w σ * ((measBlockMat c)ᵀ * trainFeatureMat Φ) *
          (schurMat c P_w Φ σ)⁻¹ * ((trainFeatureMat Φ)ᵀ * measBlockMat c) *
          noisePrecMat P_w σ := by
  set A := (trainFeatureMat Φ)ᵀ * measBlockMat c
  set A_T := (measBlockMat c)ᵀ * trainFeatureMat Φ
  set P := noisePrecMat P_w σ
  set S := schurMat c P_w Φ σ
  set K := gramMat H x c P_w σ
  set W := P - P * A_T * S⁻¹ * A * P
  have hP_pd : P.PosDef := noisePrecMat_posDef hpsd hpd hσ
  have hK_pd : K.PosDef := gramMat_posDef H x c hpsd hpd hσ
  have hKW : K * W = 1 := by
    have hK : K = A_T * A + P⁻¹ := gramMat_eq_feature H x c P_w σ hPhi
    have hS : S = 1 + A * P * A_T := schurMat_def c P_w Φ σ
    have hPinvP : P⁻¹ * P = 1 := posDef_inv_mul hP_pd
    have hSSinv : S * S⁻¹ = 1 := schurMat_mul_inv c hpsd hpd hσ
    have ht1 : P⁻¹ * (P * A_T * S⁻¹ * A * P) = A_T * S⁻¹ * A * P := by
      calc P⁻¹ * (P * A_T * S⁻¹ * A * P)
          = (P⁻¹ * P) * (A_T * S⁻¹ * A * P) := by simp [Matrix.mul_assoc]
        _ = A_T * S⁻¹ * A * P := by rw [hPinvP, Matrix.one_mul]
    have ht2 : A_T * A * P - A_T * A * (P * A_T * S⁻¹ * A * P) - A_T * S⁻¹ * A * P = 0 := by
      have hfactor :
          A_T * A * (P * A_T * S⁻¹ * A * P) + A_T * S⁻¹ * A * P =
            A_T * (S * S⁻¹) * A * P := by
        rw [hS]
        simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_assoc]
        rw [add_comm]
      calc A_T * A * P - A_T * A * (P * A_T * S⁻¹ * A * P) - A_T * S⁻¹ * A * P
          = A_T * A * P - (A_T * A * (P * A_T * S⁻¹ * A * P) + A_T * S⁻¹ * A * P) := by abel
        _ = A_T * A * P - A_T * (S * S⁻¹) * A * P := by rw [hfactor]
        _ = A_T * A * P - A_T * (1 : Matrix (Fin r) (Fin r) ℝ) * A * P := by rw [hSSinv]
        _ = 0 := by simp [Matrix.mul_assoc]
    calc K * W
        = (A_T * A + P⁻¹) * (P - P * A_T * S⁻¹ * A * P) := by rw [hK]
      _ = A_T * A * P - A_T * A * (P * A_T * S⁻¹ * A * P) +
            (P⁻¹ * P - P⁻¹ * (P * A_T * S⁻¹ * A * P)) := by
          rw [Matrix.add_mul, Matrix.mul_sub, Matrix.mul_sub]
      _ = A_T * A * P - A_T * A * (P * A_T * S⁻¹ * A * P) + (1 - A_T * S⁻¹ * A * P) := by
          rw [hPinvP, ht1]
      _ = 1 + (A_T * A * P - A_T * A * (P * A_T * S⁻¹ * A * P) - A_T * S⁻¹ * A * P) := by abel
      _ = 1 := by rw [ht2, add_zero]
  calc K⁻¹ = K⁻¹ * (1 : Matrix (Fin N) (Fin N) ℝ) := (Matrix.mul_one _).symm
    _ = K⁻¹ * (K * W) := by rw [hKW]
    _ = (K⁻¹ * K) * W := (Matrix.mul_assoc _ _ _).symm
    _ = (1 : Matrix (Fin N) (Fin N) ℝ) * W := by rw [posDef_inv_mul hK_pd]
    _ = W := Matrix.one_mul _

/-- Schur complement inverse identity `I - A \hat{K}_\sigma^{-1} A^\top = S^{-1}` (Appendix C). -/
theorem one_sub_mul_gramMat_inv_mul_eq_schurMat_inv (x : Fin N → X)
    (c : Fin N → EuclideanSpace ℝ (Fin n_f)) {P_w : Fin n_con → Matrix (Fin N) (Fin N) ℝ}
    (hpsd : ∀ j, (P_w j).PosSemidef) (hpd : (∑ j, P_w j).PosDef)
    {σ : Fin n_con → ℝ} (hσ : PosNoiseParams σ) {x_test : X}
    {Φ : Matrix (Fin (N + 1) × Fin n_f) (Fin r) ℝ}
    (hPhi : IsFeatureFactorization (kernelBlockMat H (Fin.snoc x x_test) (Fin.snoc x x_test)) Φ) :
    (1 : Matrix (Fin r) (Fin r) ℝ) -
      ((trainFeatureMat Φ)ᵀ * measBlockMat c) * (gramMat H x c P_w σ)⁻¹ *
        ((measBlockMat c)ᵀ * trainFeatureMat Φ) =
      (schurMat c P_w Φ σ)⁻¹ := by
  set A := (trainFeatureMat Φ)ᵀ * measBlockMat c
  set A_T := (measBlockMat c)ᵀ * trainFeatureMat Φ
  set P := noisePrecMat P_w σ
  set S := schurMat c P_w Φ σ
  have hpush : A * (gramMat H x c P_w σ)⁻¹ = S⁻¹ * A * P :=
    (schurMat_inv_mul_eq_mul_gramMat_inv H x c hpsd hpd hσ hPhi).symm
  have hSinvS : S⁻¹ * S = 1 := inv_mul_schurMat c hpsd hpd hσ
  have hS : S = 1 + A * P * A_T := schurMat_def c P_w Φ σ
  have hsum : S⁻¹ + S⁻¹ * A * P * A_T = 1 := by
    calc S⁻¹ + S⁻¹ * A * P * A_T
        = S⁻¹ * (1 + A * P * A_T) := by
          rw [Matrix.mul_add, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
      _ = S⁻¹ * S := by rw [← hS]
      _ = 1 := hSinvS
  rw [hpush]
  calc (1 : Matrix (Fin r) (Fin r) ℝ) - S⁻¹ * A * P * A_T
      = (S⁻¹ + S⁻¹ * A * P * A_T) - S⁻¹ * A * P * A_T := by rw [hsum]
    _ = S⁻¹ := add_sub_cancel_right _ _

end SchurAndWoodbury

/-! ### Feature-Space GP Posterior Mean and Covariance -/

section FeatureGPPosterior

variable {X : Type*} {N n_f n_con r : ℕ}
variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [RKHS ℝ H X (EuclideanSpace ℝ (Fin n_f))]

/-- Feature-space expression `f^\mu_\sigma(x_{N+1}) = \Phi_{N+1} \theta_\mu` for the multi-output
GP posterior mean (Appendix C). -/
theorem gpPosteriorMean_eq_testFeatureMat_mulVec (x : Fin N → X)
    (c : Fin N → EuclideanSpace ℝ (Fin n_f)) (y : Fin N → ℝ)
    {P_w : Fin n_con → Matrix (Fin N) (Fin N) ℝ}
    (hpsd : ∀ j, (P_w j).PosSemidef) (hpd : (∑ j, P_w j).PosDef)
    {σ : Fin n_con → ℝ} (hσ : PosNoiseParams σ) (x_test : X)
    {Φ : Matrix (Fin (N + 1) × Fin n_f) (Fin r) ℝ}
    (hPhi : IsFeatureFactorization (kernelBlockMat H (Fin.snoc x x_test) (Fin.snoc x x_test)) Φ) :
    gpPosteriorMean H x c y P_w σ x_test =
      WithLp.toLp 2 (testFeatureMat Φ *ᵥ
        ((schurMat c P_w Φ σ)⁻¹ *ᵥ
          ((((trainFeatureMat Φ)ᵀ * measBlockMat c) * noisePrecMat P_w σ) *ᵥ y))) := by
  rw [gpPosteriorMean_def]
  congr 1
  ext a
  set M := measBlockMat c * (gramMat H x c P_w σ)⁻¹
  have hrow :
      ((kernelBlockMat H (fun _ : Fin 1 ↦ x_test) x * M) *ᵥ y) (0, a) =
        (testFeatureMat Φ *ᵥ (((trainFeatureMat Φ)ᵀ * M) *ᵥ y)) a := by
    simp only [mulVec, dotProduct, Matrix.mul_apply]
    have hk : ∀ q : Fin N × Fin n_f,
        kernelBlockMat H (fun _ : Fin 1 ↦ x_test) x (0, a) q =
          ∑ k : Fin r, testFeatureMat Φ a k * (trainFeatureMat Φ)ᵀ k q := by
      intro q
      rw [kernelBlockMat_test_train_apply H hPhi a q, Matrix.mul_apply]
    simp_rw [hk]
    calc ∑ j : Fin N, (∑ q : Fin N × Fin n_f,
            (∑ k : Fin r, testFeatureMat Φ a k * (trainFeatureMat Φ)ᵀ k q) * M q j) * y j
        = ∑ j : Fin N, ∑ q : Fin N × Fin n_f, ∑ k : Fin r,
            testFeatureMat Φ a k * ((trainFeatureMat Φ)ᵀ k q * M q j * y j) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun q _ ↦ ?_
          rw [mul_assoc, Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ ↦ by ring
      _ = ∑ q : Fin N × Fin n_f, ∑ j : Fin N, ∑ k : Fin r,
            testFeatureMat Φ a k * ((trainFeatureMat Φ)ᵀ k q * M q j * y j) := Finset.sum_comm
      _ = ∑ q : Fin N × Fin n_f, ∑ k : Fin r, ∑ j : Fin N,
            testFeatureMat Φ a k * ((trainFeatureMat Φ)ᵀ k q * M q j * y j) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ k : Fin r, ∑ q : Fin N × Fin n_f, ∑ j : Fin N,
            testFeatureMat Φ a k * ((trainFeatureMat Φ)ᵀ k q * M q j * y j) := Finset.sum_comm
      _ = ∑ k : Fin r, testFeatureMat Φ a k *
            ∑ j : Fin N, (∑ q : Fin N × Fin n_f, (trainFeatureMat Φ)ᵀ k q * M q j) * y j := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_comm.trans (Finset.sum_congr rfl fun j _ ↦ ?_)
          rw [Finset.sum_mul]
          exact (Finset.mul_sum _ _ _).symm
  rw [Matrix.mul_assoc, hrow]
  congr 1
  have hpush : (trainFeatureMat Φ)ᵀ * M =
      (schurMat c P_w Φ σ)⁻¹ * ((trainFeatureMat Φ)ᵀ * measBlockMat c) * noisePrecMat P_w σ := by
    dsimp only [M]
    rw [← Matrix.mul_assoc]
    exact (schurMat_inv_mul_eq_mul_gramMat_inv H x c hpsd hpd hσ hPhi).symm
  rw [hpush, Matrix.mul_assoc, Matrix.mulVec_mulVec]

/-- Feature-space expression `\Sigma^f_\sigma(x_{N+1}) = \Phi_{N+1} S^{-1} \Phi_{N+1}^\top`
for the multi-output GP posterior covariance (Appendix C, unnumbered display). -/
theorem gpPosteriorCov_eq_testFeatureMat_mul (x : Fin N → X)
    (c : Fin N → EuclideanSpace ℝ (Fin n_f)) {P_w : Fin n_con → Matrix (Fin N) (Fin N) ℝ}
    (hpsd : ∀ j, (P_w j).PosSemidef) (hpd : (∑ j, P_w j).PosDef)
    {σ : Fin n_con → ℝ} (hσ : PosNoiseParams σ) (x_test : X)
    {Φ : Matrix (Fin (N + 1) × Fin n_f) (Fin r) ℝ}
    (hPhi : IsFeatureFactorization (kernelBlockMat H (Fin.snoc x x_test) (Fin.snoc x x_test)) Φ) :
    gpPosteriorCov H x c P_w σ x_test =
      testFeatureMat Φ * (schurMat c P_w Φ σ)⁻¹ * (testFeatureMat Φ)ᵀ := by
  rw [gpPosteriorCov_def]
  ext a b
  simp only [Matrix.of_apply, Matrix.sub_apply]
  set B := ((trainFeatureMat Φ)ᵀ * measBlockMat c) * (gramMat H x c P_w σ)⁻¹ *
    ((measBlockMat c)ᵀ * trainFeatureMat Φ)
  have h1 :
      kernelBlockMat H (fun _ : Fin 1 ↦ x_test) (fun _ : Fin 1 ↦ x_test) (0, a) (0, b) =
        (testFeatureMat Φ * (testFeatureMat Φ)ᵀ) a b :=
    kernelBlockMat_test_test_apply H hPhi a b
  have h2 :
      (kernelBlockMat H (fun _ : Fin 1 ↦ x_test) x * measBlockMat c *
        (gramMat H x c P_w σ)⁻¹ * (measBlockMat c)ᵀ *
        kernelBlockMat H x (fun _ : Fin 1 ↦ x_test)) (0, a) (0, b) =
        (testFeatureMat Φ * B * (testFeatureMat Φ)ᵀ) a b := by
    set C_mat := measBlockMat c * (gramMat H x c P_w σ)⁻¹ * (measBlockMat c)ᵀ
    have hassocL :
        kernelBlockMat H (fun _ : Fin 1 ↦ x_test) x * measBlockMat c *
          (gramMat H x c P_w σ)⁻¹ * (measBlockMat c)ᵀ *
          kernelBlockMat H x (fun _ : Fin 1 ↦ x_test) =
        (kernelBlockMat H (fun _ : Fin 1 ↦ x_test) x * C_mat) *
          kernelBlockMat H x (fun _ : Fin 1 ↦ x_test) := by
      dsimp only [C_mat]
      simp only [Matrix.mul_assoc]
    have hassocR :
        testFeatureMat Φ * B * (testFeatureMat Φ)ᵀ =
          (testFeatureMat Φ * ((trainFeatureMat Φ)ᵀ * C_mat)) *
            (trainFeatureMat Φ * (testFeatureMat Φ)ᵀ) := by
      dsimp only [B, C_mat]
      simp only [Matrix.mul_assoc]
    have hleft :
        ∀ p : Fin N × Fin n_f,
          (kernelBlockMat H (fun _ : Fin 1 ↦ x_test) x * C_mat) (0, a) p =
            (testFeatureMat Φ * ((trainFeatureMat Φ)ᵀ * C_mat)) a p := by
      intro p
      simp only [Matrix.mul_apply]
      have hkL : ∀ q : Fin N × Fin n_f,
          kernelBlockMat H (fun _ : Fin 1 ↦ x_test) x (0, a) q =
            ∑ k : Fin r, testFeatureMat Φ a k * (trainFeatureMat Φ)ᵀ k q := by
        intro q
        rw [kernelBlockMat_test_train_apply H hPhi a q, Matrix.mul_apply]
      simp_rw [hkL]
      calc ∑ q : Fin N × Fin n_f,
              (∑ k : Fin r, testFeatureMat Φ a k * (trainFeatureMat Φ)ᵀ k q) * C_mat q p
          = ∑ q : Fin N × Fin n_f, ∑ k : Fin r,
              testFeatureMat Φ a k * ((trainFeatureMat Φ)ᵀ k q * C_mat q p) := by
            refine Finset.sum_congr rfl fun q _ ↦ ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun k _ ↦ mul_assoc _ _ _
        _ = ∑ k : Fin r, ∑ q : Fin N × Fin n_f,
              testFeatureMat Φ a k * ((trainFeatureMat Φ)ᵀ k q * C_mat q p) := Finset.sum_comm
        _ = ∑ k : Fin r, testFeatureMat Φ a k *
              ∑ q : Fin N × Fin n_f, (trainFeatureMat Φ)ᵀ k q * C_mat q p :=
            Finset.sum_congr rfl fun k _ ↦ (Finset.mul_sum _ _ _).symm
    rw [hassocL, hassocR, Matrix.mul_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [hleft p, kernelBlockMat_train_test_apply H hPhi p b]
  rw [h1, h2]
  have hsub : testFeatureMat Φ - testFeatureMat Φ * B =
      testFeatureMat Φ * (schurMat c P_w Φ σ)⁻¹ := by
    conv_lhs => lhs; rw [← Matrix.mul_one (testFeatureMat Φ)]
    rw [← Matrix.mul_sub,
      one_sub_mul_gramMat_inv_mul_eq_schurMat_inv H x c hpsd hpd hσ hPhi]
  rw [← Matrix.sub_apply, ← Matrix.sub_mul, hsub]

/-- `gpPosteriorCov H x c P_w σ x_test` is positive semidefinite for `σ > 0`. -/
theorem gpPosteriorCov_posSemidef (x : Fin N → X)
    (c : Fin N → EuclideanSpace ℝ (Fin n_f)) {P_w : Fin n_con → Matrix (Fin N) (Fin N) ℝ}
    (hpsd : ∀ j, (P_w j).PosSemidef) (hpd : (∑ j, P_w j).PosDef)
    {σ : Fin n_con → ℝ} (hσ : PosNoiseParams σ) (x_test : X)
    {Φ : Matrix (Fin (N + 1) × Fin n_f) (Fin r) ℝ}
    (hPhi : IsFeatureFactorization (kernelBlockMat H (Fin.snoc x x_test) (Fin.snoc x x_test)) Φ) :
    (gpPosteriorCov H x c P_w σ x_test).PosSemidef := by
  rw [gpPosteriorCov_eq_testFeatureMat_mul H x c hpsd hpd hσ x_test hPhi]
  exact posSemidef_mul_transpose_self (schurMat_posDef c hpsd hpd hσ).inv.posSemidef _

/-- Nonnegativity of the quadratic form `h^\top \Sigma^f_\sigma(x_{N+1}) h \ge 0`. -/
theorem quadForm_gpPosteriorCov_nonneg (x : Fin N → X)
    (c : Fin N → EuclideanSpace ℝ (Fin n_f)) {P_w : Fin n_con → Matrix (Fin N) (Fin N) ℝ}
    (hpsd : ∀ j, (P_w j).PosSemidef) (hpd : (∑ j, P_w j).PosDef)
    {σ : Fin n_con → ℝ} (hσ : PosNoiseParams σ) (h : EuclideanSpace ℝ (Fin n_f)) (x_test : X)
    {Φ : Matrix (Fin (N + 1) × Fin n_f) (Fin r) ℝ}
    (hPhi : IsFeatureFactorization (kernelBlockMat H (Fin.snoc x x_test) (Fin.snoc x x_test)) Φ) :
    0 ≤ h.ofLp ⬝ᵥ (gpPosteriorCov H x c P_w σ x_test *ᵥ h.ofLp) := by
  simpa using (gpPosteriorCov_posSemidef H x c hpsd hpd hσ x_test hPhi).dotProduct_mulVec_nonneg
    h.ofLp

private theorem inner_gpPosteriorMean_eq (x : Fin N → X)
    (c : Fin N → EuclideanSpace ℝ (Fin n_f)) (y : Fin N → ℝ)
    {P_w : Fin n_con → Matrix (Fin N) (Fin N) ℝ}
    (hpsd : ∀ j, (P_w j).PosSemidef) (hpd : (∑ j, P_w j).PosDef)
    {σ : Fin n_con → ℝ} (hσ : PosNoiseParams σ) (h : EuclideanSpace ℝ (Fin n_f)) (x_test : X)
    {Φ : Matrix (Fin (N + 1) × Fin n_f) (Fin r) ℝ}
    (hPhi : IsFeatureFactorization (kernelBlockMat H (Fin.snoc x x_test) (Fin.snoc x x_test)) Φ) :
    ⟪h, gpPosteriorMean H x c y P_w σ x_test⟫_ℝ =
      ((testFeatureMat Φ)ᵀ *ᵥ h.ofLp) ⬝ᵥ
        ((schurMat c P_w Φ σ)⁻¹ *ᵥ
          ((((trainFeatureMat Φ)ᵀ * measBlockMat c) * noisePrecMat P_w σ) *ᵥ y)) := by
  rw [gpPosteriorMean_eq_testFeatureMat_mulVec H x c y hpsd hpd hσ x_test hPhi,
    PiLp.inner_apply]
  simp only [RCLike.inner_apply, RCLike.conj_to_real]
  rw [← dotProduct_testFeatureMat_mulVec, dotProduct]
  refine Finset.sum_congr rfl fun a _ ↦ mul_comm _ _

private theorem quadForm_gpPosteriorCov_eq (x : Fin N → X)
    (c : Fin N → EuclideanSpace ℝ (Fin n_f)) {P_w : Fin n_con → Matrix (Fin N) (Fin N) ℝ}
    (hpsd : ∀ j, (P_w j).PosSemidef) (hpd : (∑ j, P_w j).PosDef)
    {σ : Fin n_con → ℝ} (hσ : PosNoiseParams σ) (h : EuclideanSpace ℝ (Fin n_f)) (x_test : X)
    {Φ : Matrix (Fin (N + 1) × Fin n_f) (Fin r) ℝ}
    (hPhi : IsFeatureFactorization (kernelBlockMat H (Fin.snoc x x_test) (Fin.snoc x x_test)) Φ) :
    h.ofLp ⬝ᵥ (gpPosteriorCov H x c P_w σ x_test *ᵥ h.ofLp) =
      ((testFeatureMat Φ)ᵀ *ᵥ h.ofLp) ⬝ᵥ
        ((schurMat c P_w Φ σ)⁻¹ *ᵥ ((testFeatureMat Φ)ᵀ *ᵥ h.ofLp)) := by
  rw [gpPosteriorCov_eq_testFeatureMat_mul H x c hpsd hpd hσ x_test hPhi,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose]

end FeatureGPPosterior

/-! ### Quadratic Completion of Squares and Strict Positivity of `β_σ` -/

section CompletionOfSquares

variable {X : Type*} {N n_f n_con r : ℕ}
variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [RKHS ℝ H X (EuclideanSpace ℝ (Fin n_f))]

/-- Quadratic completion of squares identity
(Appendix C):
`\|\theta\|_2^2 + \|y - C^\top \Phi_{1:N}\theta\|_{P^w_\sigma}^2 =`
`\|\theta - \theta_\mu\|_S^2 + \|y\|_{\hat{K}_\sigma^{-1}}^2`. -/
theorem quad_completion_of_squares (x : Fin N → X)
    (c : Fin N → EuclideanSpace ℝ (Fin n_f)) (y : Fin N → ℝ)
    {P_w : Fin n_con → Matrix (Fin N) (Fin N) ℝ}
    (hpsd : ∀ j, (P_w j).PosSemidef) (hpd : (∑ j, P_w j).PosDef)
    {σ : Fin n_con → ℝ} (hσ : PosNoiseParams σ) {x_test : X}
    {Φ : Matrix (Fin (N + 1) × Fin n_f) (Fin r) ℝ}
    (hPhi : IsFeatureFactorization (kernelBlockMat H (Fin.snoc x x_test) (Fin.snoc x x_test)) Φ)
    (θ : Fin r → ℝ) :
    let θ_mu := (schurMat c P_w Φ σ)⁻¹ *ᵥ
      ((((trainFeatureMat Φ)ᵀ * measBlockMat c) * noisePrecMat P_w σ) *ᵥ y)
    θ ⬝ᵥ θ +
      (y - (measBlockMat c)ᵀ *ᵥ (trainFeatureMat Φ *ᵥ θ)) ⬝ᵥ
        (noisePrecMat P_w σ *ᵥ (y - (measBlockMat c)ᵀ *ᵥ (trainFeatureMat Φ *ᵥ θ))) =
      (θ - θ_mu) ⬝ᵥ (schurMat c P_w Φ σ *ᵥ (θ - θ_mu)) +
        y ⬝ᵥ ((gramMat H x c P_w σ)⁻¹ *ᵥ y) := by
  intro θ_mu
  set A := (trainFeatureMat Φ)ᵀ * measBlockMat c
  set A_T := (measBlockMat c)ᵀ * trainFeatureMat Φ
  set P := noisePrecMat P_w σ
  set S := schurMat c P_w Φ σ
  have hP_T : Pᵀ = P := posDef_transpose (noisePrecMat_posDef hpsd hpd hσ)
  have hS_T : Sᵀ = S := posDef_transpose (schurMat_posDef c hpsd hpd hσ)
  have hSinv_T : (S⁻¹)ᵀ = S⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, hS_T]
  have hres : (measBlockMat c)ᵀ *ᵥ (trainFeatureMat Φ *ᵥ θ) = A_T *ᵥ θ :=
    Matrix.mulVec_mulVec _ _ _
  rw [hres]
  have hcross1 : (A_T *ᵥ θ) ⬝ᵥ (P *ᵥ y) = ((A * P) *ᵥ y) ⬝ᵥ θ := by
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    have hAT_T : A_Tᵀ = A := by
      dsimp only [A_T, A]
      rw [Matrix.transpose_mul, Matrix.transpose_transpose]
    rw [hAT_T, Matrix.mulVec_mulVec]
  have hcross2 : y ⬝ᵥ (P *ᵥ (A_T *ᵥ θ)) = ((A * P) *ᵥ y) ⬝ᵥ θ := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hP_T, dotProduct_comm, ← hcross1]
  have hquadA : (A_T *ᵥ θ) ⬝ᵥ (P *ᵥ (A_T *ᵥ θ)) = θ ⬝ᵥ ((A * P * A_T) *ᵥ θ) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hP_T,
      Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    have hAT_T : A_Tᵀ = A := by
      dsimp only [A_T, A]
      rw [Matrix.transpose_mul, Matrix.transpose_transpose]
    rw [hAT_T, dotProduct_comm, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  have hLHS :
      θ ⬝ᵥ θ + (y - A_T *ᵥ θ) ⬝ᵥ (P *ᵥ (y - A_T *ᵥ θ)) =
        θ ⬝ᵥ (S *ᵥ θ) - 2 * (((A * P) *ᵥ y) ⬝ᵥ θ) + y ⬝ᵥ (P *ᵥ y) := by
    rw [Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, hcross1, hcross2, hquadA]
    have hS_mul : S *ᵥ θ = θ + (A * P * A_T) *ᵥ θ := by
      dsimp only [S]
      rw [schurMat_def c P_w Φ σ, Matrix.add_mulVec, Matrix.one_mulVec]
    rw [hS_mul, dotProduct_add]
    ring
  have hSθmu : S *ᵥ θ_mu = (A * P) *ᵥ y := by
    dsimp only [S, θ_mu]
    rw [Matrix.mulVec_mulVec, schurMat_mul_inv c hpsd hpd hσ, Matrix.one_mulVec]
  have hS_cross : (θ_mu) ⬝ᵥ (S *ᵥ θ) = ((A * P) *ᵥ y) ⬝ᵥ θ := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hS_T, hSθmu]
  have hθmu_quad : θ_mu ⬝ᵥ (S *ᵥ θ_mu) = y ⬝ᵥ ((P * A_T * S⁻¹ * A * P) *ᵥ y) := by
    rw [hSθmu]
    have hθmu_def : θ_mu = S⁻¹ *ᵥ ((A * P) *ᵥ y) := rfl
    rw [hθmu_def, dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hSinv_T,
      ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    have hA_T : Aᵀ = A_T := by
      dsimp only [A, A_T]
      rw [Matrix.transpose_mul, Matrix.transpose_transpose]
    rw [hA_T, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hP_T, dotProduct_comm]
    simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
  have hwood : y ⬝ᵥ ((P * A_T * S⁻¹ * A * P) *ᵥ y) + y ⬝ᵥ ((gramMat H x c P_w σ)⁻¹ *ᵥ y) =
      y ⬝ᵥ (P *ᵥ y) := by
    have hwood_mat := gramMat_inv_woodbury (Φ := Φ) H x c hpsd hpd hσ hPhi
    rw [hwood_mat]
    change y ⬝ᵥ ((P * A_T * S⁻¹ * A * P) *ᵥ y) +
      y ⬝ᵥ ((P - P * A_T * S⁻¹ * A * P) *ᵥ y) = y ⬝ᵥ (P *ᵥ y)
    rw [Matrix.sub_mulVec, dotProduct_sub]
    ring
  have hRHS :
      (θ - θ_mu) ⬝ᵥ (S *ᵥ (θ - θ_mu)) + y ⬝ᵥ ((gramMat H x c P_w σ)⁻¹ *ᵥ y) =
        θ ⬝ᵥ (S *ᵥ θ) - 2 * (((A * P) *ᵥ y) ⬝ᵥ θ) + y ⬝ᵥ (P *ᵥ y) := by
    rw [Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, hθmu_quad, hSθmu,
      hS_cross, dotProduct_comm θ ((A * P) *ᵥ y)]
    linarith [hwood]
  rw [hLHS, hRHS]

/-- Ellipsoidal rewrite of `relaxedFeasibleSet`. -/
theorem relaxedFeasibleSet_iff_ellipsoid (x : Fin N → X)
    (c : Fin N → EuclideanSpace ℝ (Fin n_f)) (y : Fin N → ℝ)
    {P_w : Fin n_con → Matrix (Fin N) (Fin N) ℝ}
    (hpsd : ∀ j, (P_w j).PosSemidef) (hpd : (∑ j, P_w j).PosDef)
    (Γ_w : Fin n_con → ℝ) (Γ_f : ℝ)
    {σ : Fin n_con → ℝ} (hσ : PosNoiseParams σ) (x_test : X)
    {Φ : Matrix (Fin (N + 1) × Fin n_f) (Fin r) ℝ}
    (hPhi : IsFeatureFactorization (kernelBlockMat H (Fin.snoc x x_test) (Fin.snoc x x_test)) Φ)
    (θ : Fin r → ℝ) :
    let θ_mu := (schurMat c P_w Φ σ)⁻¹ *ᵥ
      ((((trainFeatureMat Φ)ᵀ * measBlockMat c) * noisePrecMat P_w σ) *ᵥ y)
    θ ∈ relaxedFeasibleSet c y P_w Γ_w Γ_f Φ σ ↔
      (θ - θ_mu) ⬝ᵥ (schurMat c P_w Φ σ *ᵥ (θ - θ_mu)) ≤
        Γ_f ^ 2 + ∑ j : Fin n_con, (Γ_w j) ^ 2 / (σ j) ^ 2 -
          y ⬝ᵥ ((gramMat H x c P_w σ)⁻¹ *ᵥ y) := by
  intro θ_mu
  rw [mem_relaxedFeasibleSet_iff,
    quad_completion_of_squares H x c y hpsd hpd hσ hPhi θ]
  dsimp only [θ_mu]
  constructor <;> intro h <;> linarith

/-- Strict positivity of `\beta_\sigma^2` given any strictly feasible parameter vector
`\theta_{\mathrm{tr}}`. -/
theorem dualBeta_sq_pos_of_strictlyFeasible (x : Fin N → X)
    (c : Fin N → EuclideanSpace ℝ (Fin n_f)) (y : Fin N → ℝ)
    {P_w : Fin n_con → Matrix (Fin N) (Fin N) ℝ}
    (hpsd : ∀ j, (P_w j).PosSemidef) (hpd : (∑ j, P_w j).PosDef)
    (Γ_w : Fin n_con → ℝ) (Γ_f : ℝ)
    {σ : Fin n_con → ℝ} (hσ : PosNoiseParams σ) {x_test : X}
    {Φ : Matrix (Fin (N + 1) × Fin n_f) (Fin r) ℝ}
    (hPhi : IsFeatureFactorization (kernelBlockMat H (Fin.snoc x x_test) (Fin.snoc x x_test)) Φ)
    {θ_tr : Fin r → ℝ} (hθ_norm : θ_tr ⬝ᵥ θ_tr < Γ_f ^ 2)
    (hθ_noise : ∀ j : Fin n_con,
      (y - (measBlockMat c)ᵀ *ᵥ (trainFeatureMat Φ *ᵥ θ_tr)) ⬝ᵥ
        (P_w j *ᵥ (y - (measBlockMat c)ᵀ *ᵥ (trainFeatureMat Φ *ᵥ θ_tr))) < (Γ_w j) ^ 2) :
    0 < Γ_f ^ 2 + ∑ j : Fin n_con, (Γ_w j) ^ 2 / (σ j) ^ 2 -
      y ⬝ᵥ ((gramMat H x c P_w σ)⁻¹ *ᵥ y) := by
  set res_tr := y - (measBlockMat c)ᵀ *ᵥ (trainFeatureMat Φ *ᵥ θ_tr)
  have hsum_le : res_tr ⬝ᵥ (noisePrecMat P_w σ *ᵥ res_tr) ≤
      ∑ j : Fin n_con, (Γ_w j) ^ 2 / (σ j) ^ 2 := by
    rw [res_noisePrecMat_quadForm P_w σ res_tr]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [div_eq_mul_inv, inv_pow, mul_comm ((Γ_w j) ^ 2)]
    exact mul_le_mul_of_nonneg_left (le_of_lt (hθ_noise j)) (inv_nonneg.mpr (sq_nonneg (σ j)))
  set θ_mu := (schurMat c P_w Φ σ)⁻¹ *ᵥ
    ((((trainFeatureMat Φ)ᵀ * measBlockMat c) * noisePrecMat P_w σ) *ᵥ y)
  have hcomp := quad_completion_of_squares H x c y hpsd hpd hσ hPhi θ_tr
  have hS_nonneg : 0 ≤ (θ_tr - θ_mu) ⬝ᵥ (schurMat c P_w Φ σ *ᵥ (θ_tr - θ_mu)) :=
    (schurMat_posDef c hpsd hpd hσ).posSemidef.dotProduct_mulVec_nonneg _
  linarith

/-- Under Assumptions 1 and 2, the quantity
`\Gamma_f^2 + \sum_j \Gamma_{w,j}^2 / \sigma_j^2 - \|y\|_{\hat{K}_\sigma^{-1}}^2` is strictly
positive for every `\sigma \in \mathbb{R}_{>0}^{n_{\mathrm{con}}}`. -/
theorem dualBeta_sq_pos (x : Fin N → X) (c : Fin N → EuclideanSpace ℝ (Fin n_f))
    (y : Fin N → ℝ) {P_w : Fin n_con → Matrix (Fin N) (Fin N) ℝ} {Γ_w : Fin n_con → ℝ}
    {Γ_f : ℝ} {f_tr : H} {w : Fin N → ℝ}
    (hw : BoundedNoiseAssump P_w Γ_w w) (hf : RKHSNormAssump H Γ_f f_tr)
    (hdata : DataConsistent H x c y f_tr w) {σ : Fin n_con → ℝ} (hσ : PosNoiseParams σ)
    {x_test : X} {Φ : Matrix (Fin (N + 1) × Fin n_f) (Fin r) ℝ}
    (hPhi : IsFeatureFactorization (kernelBlockMat H (Fin.snoc x x_test) (Fin.snoc x x_test)) Φ) :
    0 < Γ_f ^ 2 + ∑ j : Fin n_con, (Γ_w j) ^ 2 / (σ j) ^ 2 -
      y ⬝ᵥ ((gramMat H x c P_w σ)⁻¹ *ᵥ y) := by
  obtain ⟨θ_tr, hθ_norm, hθ_res⟩ :=
    exists_interpolating_feature_vec H x_test hf hdata hPhi
  refine dualBeta_sq_pos_of_strictlyFeasible H x c y hw.2.1 hw.2.2.1 Γ_w Γ_f hσ hPhi hθ_norm ?_
  intro j
  rw [hθ_res]
  exact hw.2.2.2 j

/-- Strict positivity `\beta_\sigma > 0` of the dual scaling factor under Assumptions 1 and 2. -/
theorem dualBeta_pos (x : Fin N → X) (c : Fin N → EuclideanSpace ℝ (Fin n_f))
    (y : Fin N → ℝ) {P_w : Fin n_con → Matrix (Fin N) (Fin N) ℝ} {Γ_w : Fin n_con → ℝ}
    {Γ_f : ℝ} {f_tr : H} {w : Fin N → ℝ}
    (hw : BoundedNoiseAssump P_w Γ_w w) (hf : RKHSNormAssump H Γ_f f_tr)
    (hdata : DataConsistent H x c y f_tr w) {σ : Fin n_con → ℝ} (hσ : PosNoiseParams σ)
    {x_test : X} {Φ : Matrix (Fin (N + 1) × Fin n_f) (Fin r) ℝ}
    (hPhi : IsFeatureFactorization (kernelBlockMat H (Fin.snoc x x_test) (Fin.snoc x x_test)) Φ) :
    0 < dualBeta H x c y P_w Γ_w Γ_f σ := by
  rw [dualBeta_def]
  exact Real.sqrt_pos.mpr (dualBeta_sq_pos H x c y hw hf hdata hσ hPhi)

end CompletionOfSquares

/-! ### Closed-Form Dual Function and Partial Infimum over `λ₀ > 0` -/

section ClosedFormDual

variable {X : Type*} {N n_f n_con r : ℕ}
variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [RKHS ℝ H X (EuclideanSpace ℝ (Fin n_f))]

private theorem quad_sup_identity {r : ℕ} {S : Matrix (Fin r) (Fin r) ℝ}
    (hS : S.PosDef) {lam0 : ℝ} (hlam0 : 0 < lam0) (q δ : Fin r → ℝ) :
    q ⬝ᵥ δ - lam0 * (δ ⬝ᵥ (S *ᵥ δ)) =
      (q ⬝ᵥ (S⁻¹ *ᵥ q)) / (4 * lam0) -
        lam0 * ((δ - ((1 / (2 * lam0)) • (S⁻¹ *ᵥ q))) ⬝ᵥ
          (S *ᵥ (δ - ((1 / (2 * lam0)) • (S⁻¹ *ᵥ q))))) := by
  have hS_T : Sᵀ = S := posDef_transpose hS
  have hSSinv : S * S⁻¹ = 1 := posDef_mul_inv hS
  set δ_star := (1 / (2 * lam0)) • (S⁻¹ *ᵥ q)
  have hSδ_star : S *ᵥ δ_star = (1 / (2 * lam0)) • q := by
    dsimp only [δ_star]
    rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, hSSinv, Matrix.one_mulVec]
  have hcross1 : δ ⬝ᵥ (S *ᵥ δ_star) = (1 / (2 * lam0)) * (q ⬝ᵥ δ) := by
    rw [hSδ_star, dotProduct_smul, smul_eq_mul, dotProduct_comm]
  have hcross2 : δ_star ⬝ᵥ (S *ᵥ δ) = (1 / (2 * lam0)) * (q ⬝ᵥ δ) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hS_T, dotProduct_comm, hcross1]
  have hquad_star : δ_star ⬝ᵥ (S *ᵥ δ_star) = (1 / (4 * lam0 ^ 2)) * (q ⬝ᵥ (S⁻¹ *ᵥ q)) := by
    rw [hSδ_star]
    dsimp only [δ_star]
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, dotProduct_comm]
    ring
  rw [Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, hcross1, hcross2,
    hquad_star]
  have hne : lam0 ≠ 0 := ne_of_gt hlam0
  field_simp [hne]
  ring

private theorem lagrangianRelaxed_eq_quad_sub (x : Fin N → X)
    (c : Fin N → EuclideanSpace ℝ (Fin n_f)) (y : Fin N → ℝ)
    {P_w : Fin n_con → Matrix (Fin N) (Fin N) ℝ} {Γ_w : Fin n_con → ℝ}
    {Γ_f : ℝ} {f_tr : H} {w : Fin N → ℝ}
    (hw : BoundedNoiseAssump P_w Γ_w w) (hf : RKHSNormAssump H Γ_f f_tr)
    (hdata : DataConsistent H x c y f_tr w) (h : EuclideanSpace ℝ (Fin n_f)) (x_test : X)
    {Φ : Matrix (Fin (N + 1) × Fin n_f) (Fin r) ℝ}
    (hPhi : IsFeatureFactorization (kernelBlockMat H (Fin.snoc x x_test) (Fin.snoc x x_test)) Φ)
    {lam0 : ℝ} (hlam0 : 0 < lam0) {σ : Fin n_con → ℝ} (hσ : PosNoiseParams σ) (θ : Fin r → ℝ) :
    let S := schurMat c P_w Φ σ
    let θ_mu := S⁻¹ *ᵥ ((((trainFeatureMat Φ)ᵀ * measBlockMat c) * noisePrecMat P_w σ) *ᵥ y)
    let q := (testFeatureMat Φ)ᵀ *ᵥ h.ofLp
    lagrangianRelaxed c y P_w Γ_w Γ_f Φ h lam0 σ θ =
      ⟪h, gpPosteriorMean H x c y P_w σ x_test⟫_ℝ +
        (h.ofLp ⬝ᵥ (gpPosteriorCov H x c P_w σ x_test *ᵥ h.ofLp)) / (4 * lam0) +
        lam0 * (dualBeta H x c y P_w Γ_w Γ_f σ) ^ 2 -
        lam0 * (((θ - θ_mu) - ((1 / (2 * lam0)) • (S⁻¹ *ᵥ q))) ⬝ᵥ
          (S *ᵥ ((θ - θ_mu) - ((1 / (2 * lam0)) • (S⁻¹ *ᵥ q))))) := by
  intro S θ_mu q
  rw [lagrangianRelaxed_def]
  have hcomp := quad_completion_of_squares H x c y hw.2.1 hw.2.2.1 hσ hPhi θ
  have hlin : h.ofLp ⬝ᵥ (testFeatureMat Φ *ᵥ θ) = q ⬝ᵥ θ_mu + q ⬝ᵥ (θ - θ_mu) := by
    rw [dotProduct_testFeatureMat_mulVec, ← dotProduct_add, add_sub_cancel]
  have hsup :=
    quad_sup_identity (schurMat_posDef (Φ := Φ) c hw.2.1 hw.2.2.1 hσ) hlam0 q (θ - θ_mu)
  have hB_pos := dualBeta_sq_pos H x c y hw hf hdata hσ hPhi
  have hbeta_sq : (dualBeta H x c y P_w Γ_w Γ_f σ) ^ 2 =
      Γ_f ^ 2 + ∑ j : Fin n_con, (Γ_w j) ^ 2 / (σ j) ^ 2 -
        y ⬝ᵥ ((gramMat H x c P_w σ)⁻¹ *ᵥ y) := by
    rw [dualBeta_def]
    exact Real.sq_sqrt (le_of_lt hB_pos)
  rw [inner_gpPosteriorMean_eq H x c y hw.2.1 hw.2.2.1 hσ h x_test hPhi,
    quadForm_gpPosteriorCov_eq H x c hw.2.1 hw.2.2.1 hσ h x_test hPhi, hbeta_sq]
  dsimp only [S, θ_mu, q] at hcomp hlin hsup ⊢
  calc h.ofLp ⬝ᵥ (testFeatureMat Φ *ᵥ θ) - lam0 * (θ ⬝ᵥ θ - Γ_f ^ 2) -
        lam0 * ((y - (measBlockMat c)ᵀ *ᵥ (trainFeatureMat Φ *ᵥ θ)) ⬝ᵥ
          (noisePrecMat P_w σ *ᵥ (y - (measBlockMat c)ᵀ *ᵥ (trainFeatureMat Φ *ᵥ θ))) -
          ∑ j : Fin n_con, (Γ_w j) ^ 2 / (σ j) ^ 2)
      = h.ofLp ⬝ᵥ (testFeatureMat Φ *ᵥ θ) -
          lam0 * (θ ⬝ᵥ θ +
            (y - (measBlockMat c)ᵀ *ᵥ (trainFeatureMat Φ *ᵥ θ)) ⬝ᵥ
              (noisePrecMat P_w σ *ᵥ (y - (measBlockMat c)ᵀ *ᵥ (trainFeatureMat Φ *ᵥ θ)))) +
          lam0 * (Γ_f ^ 2 + ∑ j : Fin n_con, (Γ_w j) ^ 2 / (σ j) ^ 2) := by ring
    _ = ((testFeatureMat Φ)ᵀ *ᵥ h.ofLp) ⬝ᵥ
            ((schurMat c P_w Φ σ)⁻¹ *ᵥ
              ((((trainFeatureMat Φ)ᵀ * measBlockMat c) * noisePrecMat P_w σ) *ᵥ y)) +
          (((testFeatureMat Φ)ᵀ *ᵥ h.ofLp) ⬝ᵥ
              (θ - (schurMat c P_w Φ σ)⁻¹ *ᵥ
                ((((trainFeatureMat Φ)ᵀ * measBlockMat c) * noisePrecMat P_w σ) *ᵥ y)) -
            lam0 *
              ((θ - (schurMat c P_w Φ σ)⁻¹ *ᵥ
                ((((trainFeatureMat Φ)ᵀ * measBlockMat c) * noisePrecMat P_w σ) *ᵥ y)) ⬝ᵥ
                (schurMat c P_w Φ σ *ᵥ
                  (θ - (schurMat c P_w Φ σ)⁻¹ *ᵥ
                    ((((trainFeatureMat Φ)ᵀ * measBlockMat c) * noisePrecMat P_w σ) *ᵥ y))))) +
          lam0 * (Γ_f ^ 2 + ∑ j : Fin n_con, (Γ_w j) ^ 2 / (σ j) ^ 2 -
            y ⬝ᵥ ((gramMat H x c P_w σ)⁻¹ *ᵥ y)) := by
        rw [hlin, hcomp]
        ring
    _ = ((testFeatureMat Φ)ᵀ *ᵥ h.ofLp) ⬝ᵥ
            ((schurMat c P_w Φ σ)⁻¹ *ᵥ
              ((((trainFeatureMat Φ)ᵀ * measBlockMat c) * noisePrecMat P_w σ) *ᵥ y)) +
          (((testFeatureMat Φ)ᵀ *ᵥ h.ofLp) ⬝ᵥ
            ((schurMat c P_w Φ σ)⁻¹ *ᵥ ((testFeatureMat Φ)ᵀ *ᵥ h.ofLp))) / (4 * lam0) +
          lam0 * (Γ_f ^ 2 + ∑ j : Fin n_con, (Γ_w j) ^ 2 / (σ j) ^ 2 -
            y ⬝ᵥ ((gramMat H x c P_w σ)⁻¹ *ᵥ y)) -
          lam0 *
            (((θ - (schurMat c P_w Φ σ)⁻¹ *ᵥ
                ((((trainFeatureMat Φ)ᵀ * measBlockMat c) * noisePrecMat P_w σ) *ᵥ y)) -
              ((1 / (2 * lam0)) •
                ((schurMat c P_w Φ σ)⁻¹ *ᵥ ((testFeatureMat Φ)ᵀ *ᵥ h.ofLp)))) ⬝ᵥ
              (schurMat c P_w Φ σ *ᵥ
                ((θ - (schurMat c P_w Φ σ)⁻¹ *ᵥ
                  ((((trainFeatureMat Φ)ᵀ * measBlockMat c) * noisePrecMat P_w σ) *ᵥ y)) -
                ((1 / (2 * lam0)) •
                  ((schurMat c P_w Φ σ)⁻¹ *ᵥ ((testFeatureMat Φ)ᵀ *ᵥ h.ofLp)))))) := by
        rw [hsup]
        ring

/-- Closed-form evaluation of the dual function `d(\lambda_0, \lambda)` for strictly positive
multipliers `\lambda_0 > 0`, `\lambda_j > 0`, with `\sigma_j = \sqrt{\lambda_0 / \lambda_j}`
(`\label{eq:relaxed_bound}`, Appendix C). -/
theorem dualFn_eq_closedForm (x : Fin N → X) (c : Fin N → EuclideanSpace ℝ (Fin n_f))
    (y : Fin N → ℝ) {P_w : Fin n_con → Matrix (Fin N) (Fin N) ℝ} {Γ_w : Fin n_con → ℝ}
    {Γ_f : ℝ} {f_tr : H} {w : Fin N → ℝ}
    (hw : BoundedNoiseAssump P_w Γ_w w) (hf : RKHSNormAssump H Γ_f f_tr)
    (hdata : DataConsistent H x c y f_tr w) (h : EuclideanSpace ℝ (Fin n_f)) (x_test : X)
    {Φ : Matrix (Fin (N + 1) × Fin n_f) (Fin r) ℝ}
    (hPhi : IsFeatureFactorization (kernelBlockMat H (Fin.snoc x x_test) (Fin.snoc x x_test)) Φ)
    {lam0 : ℝ} (hlam0 : 0 < lam0) {lam : Fin n_con → ℝ} (hlam : ∀ j, 0 < lam j) :
    let σ : Fin n_con → ℝ := fun j ↦ Real.sqrt (lam0 / lam j)
    finDimDualFn c y P_w Γ_w Γ_f Φ h lam0 lam =
      ⟪h, gpPosteriorMean H x c y P_w σ x_test⟫_ℝ +
        (h.ofLp ⬝ᵥ (gpPosteriorCov H x c P_w σ x_test *ᵥ h.ofLp)) / (4 * lam0) +
        lam0 * (dualBeta H x c y P_w Γ_w Γ_f σ) ^ 2 := by
  intro σ
  have hσ : PosNoiseParams σ := fun j ↦ Real.sqrt_pos.mpr (div_pos hlam0 (hlam j))
  have hlam_eq : lam = fun j ↦ lam0 * (σ j)⁻¹ ^ 2 := by
    ext j
    have hsq : (σ j) ^ 2 = lam0 / lam j :=
      Real.sq_sqrt (le_of_lt (div_pos hlam0 (hlam j)))
    rw [inv_pow, hsq]
    have hne : lam j ≠ 0 := ne_of_gt (hlam j)
    field_simp [hne]
  set S := schurMat c P_w Φ σ
  set θ_mu := S⁻¹ *ᵥ ((((trainFeatureMat Φ)ᵀ * measBlockMat c) * noisePrecMat P_w σ) *ᵥ y)
  set q := (testFeatureMat Φ)ᵀ *ᵥ h.ofLp
  set M_val := ⟪h, gpPosteriorMean H x c y P_w σ x_test⟫_ℝ +
    (h.ofLp ⬝ᵥ (gpPosteriorCov H x c P_w σ x_test *ᵥ h.ofLp)) / (4 * lam0) +
    lam0 * (dualBeta H x c y P_w Γ_w Γ_f σ) ^ 2
  have hle_M : ∀ θ : Fin r → ℝ, finDimLagrangian c y P_w Γ_w Γ_f Φ h θ lam0 lam ≤ M_val := by
    intro θ
    rw [hlam_eq, ← lagrangianRelaxed_eq_finDimLagrangian,
      lagrangianRelaxed_eq_quad_sub H x c y hw hf hdata h x_test hPhi hlam0 hσ θ]
    have hS_nonneg :
        0 ≤ (((θ - θ_mu) - ((1 / (2 * lam0)) • (S⁻¹ *ᵥ q))) ⬝ᵥ
          (S *ᵥ ((θ - θ_mu) - ((1 / (2 * lam0)) • (S⁻¹ *ᵥ q))))) :=
      (schurMat_posDef c hw.2.1 hw.2.2.1 hσ).posSemidef.dotProduct_mulVec_nonneg _
    dsimp only [M_val]
    nlinarith
  rw [finDimDualFn_def]
  refine le_antisymm ?_ ?_
  · refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨θ, rfl⟩
    exact hle_M θ
  · set θ_star := θ_mu + ((1 / (2 * lam0)) • (S⁻¹ *ᵥ q))
    have hbdd : BddAbove (Set.range fun θ : Fin r → ℝ ↦
        finDimLagrangian c y P_w Γ_w Γ_f Φ h θ lam0 lam) := by
      refine ⟨M_val, ?_⟩
      rintro _ ⟨θ, rfl⟩
      exact hle_M θ
    have hat : finDimLagrangian c y P_w Γ_w Γ_f Φ h θ_star lam0 lam = M_val := by
      rw [hlam_eq, ← lagrangianRelaxed_eq_finDimLagrangian,
        lagrangianRelaxed_eq_quad_sub H x c y hw hf hdata h x_test hPhi hlam0 hσ θ_star]
      have hzero : (θ_star - θ_mu) - ((1 / (2 * lam0)) • (S⁻¹ *ᵥ q)) = 0 := by
        dsimp only [θ_star]
        simp
      rw [hzero, Matrix.mulVec_zero, dotProduct_zero, mul_zero, sub_zero]
    rw [← hat]
    exact le_csSup hbdd ⟨θ_star, rfl⟩

/-- Partial infimum `\inf_{\lambda_0 > 0} d(\lambda_0, \lambda_0 \sigma^{-2})` recovers the
GP-based dual upper bound `\overline{f}^\sigma_h(x_{N+1})`. -/
theorem sInf_dualFn_reparam_eq_dualBound (x : Fin N → X)
    (c : Fin N → EuclideanSpace ℝ (Fin n_f)) (y : Fin N → ℝ)
    {P_w : Fin n_con → Matrix (Fin N) (Fin N) ℝ} {Γ_w : Fin n_con → ℝ}
    {Γ_f : ℝ} {f_tr : H} {w : Fin N → ℝ}
    (hw : BoundedNoiseAssump P_w Γ_w w) (hf : RKHSNormAssump H Γ_f f_tr)
    (hdata : DataConsistent H x c y f_tr w) (h : EuclideanSpace ℝ (Fin n_f)) (x_test : X)
    {Φ : Matrix (Fin (N + 1) × Fin n_f) (Fin r) ℝ}
    (hPhi : IsFeatureFactorization (kernelBlockMat H (Fin.snoc x x_test) (Fin.snoc x x_test)) Φ)
    {σ : Fin n_con → ℝ} (hσ : PosNoiseParams σ) :
    sInf { val : ℝ | ∃ lam0 > 0,
      val = finDimDualFn c y P_w Γ_w Γ_f Φ h lam0 (fun j ↦ lam0 * (σ j)⁻¹ ^ 2) } =
      dualBound H x c y P_w Γ_w Γ_f h x_test σ := by
  set μ := ⟪h, gpPosteriorMean H x c y P_w σ x_test⟫_ℝ
  set v := h.ofLp ⬝ᵥ (gpPosteriorCov H x c P_w σ x_test *ᵥ h.ofLp)
  set β := dualBeta H x c y P_w Γ_w Γ_f σ
  have hv_nonneg : 0 ≤ v := quadForm_gpPosteriorCov_nonneg H x c hw.2.1 hw.2.2.1 hσ h x_test hPhi
  have hβ_pos : 0 < β := dualBeta_pos H x c y hw hf hdata hσ hPhi
  have heval : ∀ {lam0 : ℝ}, 0 < lam0 →
      finDimDualFn c y P_w Γ_w Γ_f Φ h lam0 (fun j ↦ lam0 * (σ j)⁻¹ ^ 2) =
        μ + v / (4 * lam0) + lam0 * β ^ 2 := by
    intro lam0 hlam0
    have hlam : ∀ j : Fin n_con, 0 < lam0 * (σ j)⁻¹ ^ 2 := fun j ↦
      mul_pos hlam0 (sq_pos_of_pos (inv_pos.mpr (hσ j)))
    have hσ_rec : (fun j : Fin n_con ↦ Real.sqrt (lam0 / (lam0 * (σ j)⁻¹ ^ 2))) = σ := by
      ext j
      have hdiv : lam0 / (lam0 * (σ j)⁻¹ ^ 2) = (σ j) ^ 2 := by
        have hne : lam0 ≠ 0 := ne_of_gt hlam0
        rw [inv_pow]
        field_simp [hne]
      rw [hdiv, Real.sqrt_sq (le_of_lt (hσ j))]
    have hcf := dualFn_eq_closedForm H x c y hw hf hdata h x_test hPhi hlam0 hlam
    dsimp only at hcf
    rw [hσ_rec] at hcf
    exact hcf
  have hlower : ∀ {lam0 : ℝ}, 0 < lam0 →
      dualBound H x c y P_w Γ_w Γ_f h x_test σ ≤
        finDimDualFn c y P_w Γ_w Γ_f Φ h lam0 (fun j ↦ lam0 * (σ j)⁻¹ ^ 2) := by
    intro lam0 hlam0
    rw [heval hlam0, dualBound_def]
    dsimp only [μ, v, β]
    have hsq : 0 ≤ (Real.sqrt v / (2 * Real.sqrt lam0) - Real.sqrt lam0 * β) ^ 2 := sq_nonneg _
    have hsv : Real.sqrt v ^ 2 = v := Real.sq_sqrt hv_nonneg
    have hsl : Real.sqrt lam0 ^ 2 = lam0 := Real.sq_sqrt (le_of_lt hlam0)
    have hne : Real.sqrt lam0 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hlam0)
    have hexp : (Real.sqrt v / (2 * Real.sqrt lam0) - Real.sqrt lam0 * β) ^ 2 =
        v / (4 * lam0) + lam0 * β ^ 2 - β * Real.sqrt v := by
      calc (Real.sqrt v / (2 * Real.sqrt lam0) - Real.sqrt lam0 * β) ^ 2
          = Real.sqrt v ^ 2 / (4 * Real.sqrt lam0 ^ 2) + Real.sqrt lam0 ^ 2 * β ^ 2 -
              β * Real.sqrt v * (Real.sqrt lam0 / Real.sqrt lam0) := by ring
        _ = v / (4 * lam0) + lam0 * β ^ 2 - β * Real.sqrt v * 1 := by
            rw [hsv, hsl, div_self hne]
        _ = v / (4 * lam0) + lam0 * β ^ 2 - β * Real.sqrt v := by ring
    linarith
  set S_set := { val : ℝ | ∃ lam0 > 0,
    val = finDimDualFn c y P_w Γ_w Γ_f Φ h lam0 (fun j ↦ lam0 * (σ j)⁻¹ ^ 2) }
  have hne_set : S_set.Nonempty := ⟨_, ⟨1, zero_lt_one, rfl⟩⟩
  have hbdd_below : BddBelow S_set := by
    refine ⟨dualBound H x c y P_w Γ_w Γ_f h x_test σ, ?_⟩
    rintro val ⟨lam0, hlam0, rfl⟩
    exact hlower hlam0
  refine le_antisymm ?_ (le_csInf hne_set fun val ⟨lam0, hlam0, hval⟩ ↦ hval ▸ hlower hlam0)
  by_cases hv_pos : 0 < v
  · set lam0_star := Real.sqrt v / (2 * β)
    have hlam0_star : 0 < lam0_star :=
      div_pos (Real.sqrt_pos.mpr hv_pos) (mul_pos two_pos hβ_pos)
    have hat : finDimDualFn c y P_w Γ_w Γ_f Φ h lam0_star (fun j ↦ lam0_star * (σ j)⁻¹ ^ 2) =
        dualBound H x c y P_w Γ_w Γ_f h x_test σ := by
      rw [heval hlam0_star, dualBound_def]
      dsimp only [μ, v, β, lam0_star]
      have hsv : Real.sqrt v ^ 2 = v := Real.sq_sqrt hv_nonneg
      have hne_sv : Real.sqrt v ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hv_pos)
      have hne_β : β ≠ 0 := ne_of_gt hβ_pos
      calc μ + v / (4 * (Real.sqrt v / (2 * β))) + (Real.sqrt v / (2 * β)) * β ^ 2
          = μ + Real.sqrt v ^ 2 / (4 * (Real.sqrt v / (2 * β))) +
              (Real.sqrt v / (2 * β)) * β ^ 2 := by rw [hsv]
        _ = μ + β * Real.sqrt v := by
            field_simp [hne_sv, hne_β]
            ring
    rw [← hat]
    exact csInf_le hbdd_below ⟨lam0_star, hlam0_star, rfl⟩
  · have hv0 : v = 0 := le_antisymm (not_lt.mp hv_pos) hv_nonneg
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    set lam0_ε := ε / (2 * β ^ 2)
    have hlam0_ε : 0 < lam0_ε := div_pos hε (mul_pos two_pos (sq_pos_of_pos hβ_pos))
    have hle_ε : sInf S_set ≤
        finDimDualFn c y P_w Γ_w Γ_f Φ h lam0_ε (fun j ↦ lam0_ε * (σ j)⁻¹ ^ 2) :=
      csInf_le hbdd_below ⟨lam0_ε, hlam0_ε, rfl⟩
    rw [heval hlam0_ε] at hle_ε
    rw [dualBound_def]
    change sInf S_set ≤ μ + β * Real.sqrt v + ε
    rw [hv0] at hle_ε ⊢
    rw [Real.sqrt_zero, mul_zero, add_zero]
    rw [zero_div, add_zero] at hle_ε
    have hval_ε : lam0_ε * β ^ 2 = ε / 2 := by
      dsimp only [lam0_ε]
      have hne_β : β ≠ 0 := ne_of_gt hβ_pos
      field_simp [hne_β]
    linarith

/-- Weak-duality upper bound for the relaxed feasible set: every `\theta` feasible for satisfies
`h^\top \Phi_{N+1} \theta \le \overline{f}^\sigma_h(x_{N+1})`. -/
theorem relaxedBound_le_dualBound (x : Fin N → X)
    (c : Fin N → EuclideanSpace ℝ (Fin n_f)) (y : Fin N → ℝ)
    {P_w : Fin n_con → Matrix (Fin N) (Fin N) ℝ} {Γ_w : Fin n_con → ℝ}
    {Γ_f : ℝ} {f_tr : H} {w : Fin N → ℝ}
    (hw : BoundedNoiseAssump P_w Γ_w w) (hf : RKHSNormAssump H Γ_f f_tr)
    (hdata : DataConsistent H x c y f_tr w) (h : EuclideanSpace ℝ (Fin n_f)) (x_test : X)
    {Φ : Matrix (Fin (N + 1) × Fin n_f) (Fin r) ℝ}
    (hPhi : IsFeatureFactorization (kernelBlockMat H (Fin.snoc x x_test) (Fin.snoc x x_test)) Φ)
    {σ : Fin n_con → ℝ} (hσ : PosNoiseParams σ)
    {θ : Fin r → ℝ} (hθ : θ ∈ relaxedFeasibleSet c y P_w Γ_w Γ_f Φ σ) :
    h.ofLp ⬝ᵥ (testFeatureMat Φ *ᵥ θ) ≤ dualBound H x c y P_w Γ_w Γ_f h x_test σ := by
  rw [← sInf_dualFn_reparam_eq_dualBound H x c y hw hf hdata h x_test hPhi hσ]
  refine le_csInf ⟨_, ⟨1, zero_lt_one, rfl⟩⟩ ?_
  rintro _ ⟨lam0, hlam0, rfl⟩
  have hlag_le : lagrangianRelaxed c y P_w Γ_w Γ_f Φ h lam0 σ θ ≤
      finDimDualFn c y P_w Γ_w Γ_f Φ h lam0 (fun j ↦ lam0 * (σ j)⁻¹ ^ 2) := by
    rw [lagrangianRelaxed_eq_finDimLagrangian, finDimDualFn_def]
    refine le_csSup ?_ ⟨θ, rfl⟩
    set S := schurMat c P_w Φ σ
    set θ_mu := S⁻¹ *ᵥ ((((trainFeatureMat Φ)ᵀ * measBlockMat c) * noisePrecMat P_w σ) *ᵥ y)
    set q := (testFeatureMat Φ)ᵀ *ᵥ h.ofLp
    set M_val := ⟪h, gpPosteriorMean H x c y P_w σ x_test⟫_ℝ +
      (h.ofLp ⬝ᵥ (gpPosteriorCov H x c P_w σ x_test *ᵥ h.ofLp)) / (4 * lam0) +
      lam0 * (dualBeta H x c y P_w Γ_w Γ_f σ) ^ 2
    refine ⟨M_val, ?_⟩
    rintro _ ⟨θ', rfl⟩
    dsimp only
    rw [← lagrangianRelaxed_eq_finDimLagrangian,
      lagrangianRelaxed_eq_quad_sub H x c y hw hf hdata h x_test hPhi hlam0 hσ θ']
    have hS_nonneg :
        0 ≤ (((θ' - θ_mu) - ((1 / (2 * lam0)) • (S⁻¹ *ᵥ q))) ⬝ᵥ
          (S *ᵥ ((θ' - θ_mu) - ((1 / (2 * lam0)) • (S⁻¹ *ᵥ q))))) :=
      (schurMat_posDef c hw.2.1 hw.2.2.1 hσ).posSemidef.dotProduct_mulVec_nonneg _
    dsimp only [M_val]
    nlinarith
  rw [mem_relaxedFeasibleSet_iff] at hθ
  rw [lagrangianRelaxed_def] at hlag_le
  have hpen_nonpos :
      lam0 * (θ ⬝ᵥ θ +
        (y - (measBlockMat c)ᵀ *ᵥ (trainFeatureMat Φ *ᵥ θ)) ⬝ᵥ
          (noisePrecMat P_w σ *ᵥ (y - (measBlockMat c)ᵀ *ᵥ (trainFeatureMat Φ *ᵥ θ))) -
        (Γ_f ^ 2 + ∑ j : Fin n_con, (Γ_w j) ^ 2 / (σ j) ^ 2)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (le_of_lt hlam0) (sub_nonpos.mpr hθ)
  linarith

/-- Analytical solution (`\label{eq:relaxed_bound}`, eq. (19), Appendix B/C): the supremum
of `h^\top \Phi_{N+1} \theta` over the relaxed feasible set
coincides with `\overline{f}^\sigma_h(x_{N+1})`. -/
theorem sSup_relaxedFeasibleSet_eq_dualBound (x : Fin N → X)
    (c : Fin N → EuclideanSpace ℝ (Fin n_f)) (y : Fin N → ℝ)
    {P_w : Fin n_con → Matrix (Fin N) (Fin N) ℝ} {Γ_w : Fin n_con → ℝ}
    {Γ_f : ℝ} {f_tr : H} {w : Fin N → ℝ}
    (hw : BoundedNoiseAssump P_w Γ_w w) (hf : RKHSNormAssump H Γ_f f_tr)
    (hdata : DataConsistent H x c y f_tr w) (h : EuclideanSpace ℝ (Fin n_f)) (x_test : X)
    {Φ : Matrix (Fin (N + 1) × Fin n_f) (Fin r) ℝ}
    (hPhi : IsFeatureFactorization (kernelBlockMat H (Fin.snoc x x_test) (Fin.snoc x x_test)) Φ)
    {σ : Fin n_con → ℝ} (hσ : PosNoiseParams σ) :
    sSup ((fun θ : Fin r → ℝ ↦ h.ofLp ⬝ᵥ (testFeatureMat Φ *ᵥ θ)) ''
      relaxedFeasibleSet c y P_w Γ_w Γ_f Φ σ) =
      dualBound H x c y P_w Γ_w Γ_f h x_test σ := by
  set S := schurMat c P_w Φ σ
  set θ_mu := S⁻¹ *ᵥ ((((trainFeatureMat Φ)ᵀ * measBlockMat c) * noisePrecMat P_w σ) *ᵥ y)
  set q := (testFeatureMat Φ)ᵀ *ᵥ h.ofLp
  set v := h.ofLp ⬝ᵥ (gpPosteriorCov H x c P_w σ x_test *ᵥ h.ofLp)
  set β := dualBeta H x c y P_w Γ_w Γ_f σ
  have hv_nonneg : 0 ≤ v := quadForm_gpPosteriorCov_nonneg H x c hw.2.1 hw.2.2.1 hσ h x_test hPhi
  have hβ_pos : 0 < β := dualBeta_pos H x c y hw hf hdata hσ hPhi
  have hB_pos := dualBeta_sq_pos H x c y hw hf hdata hσ hPhi
  have hbeta_sq : β ^ 2 =
      Γ_f ^ 2 + ∑ j : Fin n_con, (Γ_w j) ^ 2 / (σ j) ^ 2 -
        y ⬝ᵥ ((gramMat H x c P_w σ)⁻¹ *ᵥ y) := by
    dsimp only [β]
    rw [dualBeta_def]
    exact Real.sq_sqrt (le_of_lt hB_pos)
  have hcov : v = q ⬝ᵥ (S⁻¹ *ᵥ q) :=
    quadForm_gpPosteriorCov_eq H x c hw.2.1 hw.2.2.1 hσ h x_test hPhi
  have hmean : ⟪h, gpPosteriorMean H x c y P_w σ x_test⟫_ℝ = q ⬝ᵥ θ_mu :=
    inner_gpPosteriorMean_eq H x c y hw.2.1 hw.2.2.1 hσ h x_test hPhi
  have hθmu_mem : θ_mu ∈ relaxedFeasibleSet c y P_w Γ_w Γ_f Φ σ := by
    have hiff :=
      relaxedFeasibleSet_iff_ellipsoid H x c y hw.2.1 hw.2.2.1 Γ_w Γ_f hσ x_test hPhi θ_mu
    dsimp only [θ_mu, S] at hiff
    rw [hiff]
    simp only [sub_self, Matrix.mulVec_zero, dotProduct_zero]
    exact le_of_lt hB_pos
  have hbdd : BddAbove ((fun θ : Fin r → ℝ ↦ h.ofLp ⬝ᵥ (testFeatureMat Φ *ᵥ θ)) ''
      relaxedFeasibleSet c y P_w Γ_w Γ_f Φ σ) := by
    refine ⟨dualBound H x c y P_w Γ_w Γ_f h x_test σ, ?_⟩
    rintro _ ⟨θ, hθ, rfl⟩
    exact relaxedBound_le_dualBound H x c y hw hf hdata h x_test hPhi hσ hθ
  refine le_antisymm (csSup_le ⟨_, ⟨θ_mu, hθmu_mem, rfl⟩⟩ fun _ ⟨θ, hθ, hval⟩ ↦
    hval ▸ relaxedBound_le_dualBound H x c y hw hf hdata h x_test hPhi hσ hθ) ?_
  by_cases hv_pos : 0 < v
  · set θ_star := θ_mu + (β / Real.sqrt v) • (S⁻¹ *ᵥ q)
    have hS_cancel : schurMat c P_w Φ σ *ᵥ (S⁻¹ *ᵥ q) = q := by
      dsimp only [S]
      rw [Matrix.mulVec_mulVec, schurMat_mul_inv c hw.2.1 hw.2.2.1 hσ, Matrix.one_mulVec]
    have hmem_star : θ_star ∈ relaxedFeasibleSet c y P_w Γ_w Γ_f Φ σ := by
      have hiff :=
        relaxedFeasibleSet_iff_ellipsoid H x c y hw.2.1 hw.2.2.1 Γ_w Γ_f hσ x_test hPhi θ_star
      dsimp only at hiff
      rw [hiff]
      have hdiff : θ_star - θ_mu = (β / Real.sqrt v) • (S⁻¹ *ᵥ q) := add_sub_cancel_left _ _
      rw [hdiff, Matrix.mulVec_smul, hS_cancel,
        smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
        dotProduct_comm (S⁻¹ *ᵥ q) q, ← hcov, ← hbeta_sq]
      have hsv : Real.sqrt v ^ 2 = v := Real.sq_sqrt hv_nonneg
      have hne_sv : Real.sqrt v ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hv_pos)
      calc (β / Real.sqrt v) * ((β / Real.sqrt v) * v)
          = (β / Real.sqrt v) * ((β / Real.sqrt v) * Real.sqrt v ^ 2) := by rw [hsv]
        _ ≤ β ^ 2 := by
            apply le_of_eq
            field_simp [hne_sv]
    have hobj_star : h.ofLp ⬝ᵥ (testFeatureMat Φ *ᵥ θ_star) =
        dualBound H x c y P_w Γ_w Γ_f h x_test σ := by
      rw [dotProduct_testFeatureMat_mulVec, dualBound_def, hmean]
      change q ⬝ᵥ θ_star = q ⬝ᵥ θ_mu + β * Real.sqrt v
      dsimp only [θ_star]
      rw [dotProduct_add, dotProduct_smul, smul_eq_mul, ← hcov]
      have hsv : Real.sqrt v ^ 2 = v := Real.sq_sqrt hv_nonneg
      have hne_sv : Real.sqrt v ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hv_pos)
      calc q ⬝ᵥ θ_mu + (β / Real.sqrt v) * v
          = q ⬝ᵥ θ_mu + (β / Real.sqrt v) * Real.sqrt v ^ 2 := by rw [hsv]
        _ = q ⬝ᵥ θ_mu + β * Real.sqrt v := by
            field_simp [hne_sv]
    rw [← hobj_star]
    exact le_csSup hbdd ⟨θ_star, hmem_star, rfl⟩
  · have hv0 : v = 0 := le_antisymm (not_lt.mp hv_pos) hv_nonneg
    have hobj_mu : h.ofLp ⬝ᵥ (testFeatureMat Φ *ᵥ θ_mu) =
        dualBound H x c y P_w Γ_w Γ_f h x_test σ := by
      rw [dotProduct_testFeatureMat_mulVec, dualBound_def, hmean]
      change q ⬝ᵥ θ_mu = q ⬝ᵥ θ_mu + β * Real.sqrt v
      rw [hv0, Real.sqrt_zero, mul_zero, add_zero]
    rw [← hobj_mu]
    exact le_csSup hbdd ⟨θ_mu, hθmu_mem, rfl⟩

end ClosedFormDual

end Papers.arxiv_2603_16481
