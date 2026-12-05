module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sonia Reilly, Georg Stadler, "Amortized
   low-rank approximation for hyperparameter marginalization in PDE-governed Bayesian inverse
   problems", arXiv:2607.03355, https://arxiv.org/abs/2607.03355v1. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import TauCeti.MeasureTheory.Measure.Support
public import Papers.arxiv_2607_03355.PriorPreconditioned

/-!
# Amortized Weakest-Prior and Unpreconditioned Low-Rank Precision Updates

This module formalizes the amortized low-rank approximation methods, spectral error bounds,
Matérn reference-prior Loewner domination, unpreconditioned reduction, and arithmetic complexity
comparison from Section 4 of Reilly and Stadler, `arXiv:2607.03355v1`, under standard Lean axioms,
building on `Papers.arxiv_2607_03355.WeightedBayesian` and
`Papers.arxiv_2607_03355.PriorPreconditioned`.

When marginalizing hyperparameters `θ = (γ, δ, σ)` across `N` posterior evaluations, recomputing
the prior-preconditioned eigendecomposition for every `θ` requires repeated forward and adjoint PDE
solves. The weakest-prior preconditioned (WP) method instead precomputes a single descending
eigendecomposition of `(R_hat^♯)⁻¹ * A^♯ * P * A * R_hat⁻¹` using a fixed reference prior factor
`R_hat` satisfying the Loewner domination condition `R_hatᵀ * R_hat ≤ Rᵀ * R`, transfers the
rank-`r` basis via `B = (R^♯)⁻¹ * R_hat^♯ = (R_hat * R⁻¹)ᵀ`, and re-orthogonalizes in the
`r`-dimensional subspace for each `θ` without any further applications of `A` or `A^♯`.

We formalize:
* Mass-matrix cancellation `wpTransferMatrix M R R_hat = (R_hat * R⁻¹)ᵀ` and equivalence of the
  reference-prior Loewner condition `R_hatᵀ * R_hat ≤ Rᵀ * R` with the transfer contraction
  `Bᵀ * B ≤ 1`, plus exact bridges to `sharpAdjoint`, `postPrecision`, `factoredPriorPrecision`,
  `scaledNoisePrecision`, `logDetError`, `meanQuadError`, and `totalMarginalError`.
* Exact rank-`r` re-orthogonalization of `B * V_hat_r * Λ_hat_r * V_hat_rᵀ * Bᵀ` into
  `V_bar_r * Λ_bar_r * V_bar_rᵀ`, together with its Sherman–Morrison–Woodbury covariance and
  determinant-ratio log formula.
* The main weakest-prior log-determinant error bound (`wp_logDetError_le`, uniform bound
  `wp_logDetError_le_uniform`, and support bound `wp_logDetError_le_on_hyperprior_support`):
  `e_1 ≤ (1 / (2 * σ^2 * δ^2)) * (r * λ_hat_{r+1} + ∑_{i ≥ r} λ_hat_i)
       ≤ (1 / (2 * σ_min^2 * δ_min^2)) * (r * λ_hat_{r+1} + ∑_{i ≥ r} λ_hat_i)`,
  proved via Weyl's perturbation sandwich `λ_bar_i ≤ λ_i ≤ λ_bar_i + λ_hat_{r+1}` and congruence
  contraction `λ_i ≤ λ_hat_i`, together with dimension (`n ≤ r`) and observation-rank (`q ≤ r`)
  exactness.
* Discretized Matérn Gaussian random field priors `Q_pr = δ^2 • M⁻¹ * (M + γ L) * M⁻¹ * (M + γ L)`
  on finite-element mass and stiffness matrices (`M.PosDef`, `L.PosSemidef`, `0 ≤ γ_min ≤ γ`),
  proving `R_hatᵀ * R_hat ≤ Rᵀ * R` uniformly over the hyperprior support and composing directly
  with the weakest-prior error bound (`matern_wp_logDetError_le_on_hyperprior_support`).
* Unpreconditioned precision updates (UP) corresponding to `Q_hat_pr = 1` (`R_hatᵀ * R_hat = M`),
  equivalence between `(R_hat^♯)⁻¹ * A^♯ * P * A * R_hat⁻¹ = V_hat * Λ_hat * V_hatᵀ` and the
  `M`-weighted factorization `A^♯ * P * A = W * Λ_hat * W^⋄` with `W = R_hat⁻¹ * V_hat` and
  `diamondAdjoint M W = Wᵀ * M`, `M`-orthonormality `W^⋄ * W = 1`, and calibration of
  `δ^2 = λ_min(Q_pr)` so `R_hatᵀ * R_hat = M ≤ Rᵀ * R`.
* Exact arithmetic operation counts across PP, WP, and UP for `N` hyperparameter evaluations,
  including removal of the `O(N r)` forward/adjoint PDE solve term and complete `N`-independence
  of `A, A^♯` applications in WP and UP when `ℓ = 0`.

## Main declarations

* `Papers.arxiv_2607_03355.wpTransferMatrix`, `Papers.arxiv_2607_03355.wpTransferredApprox`,
  `Papers.arxiv_2607_03355.wpApproxPrecision`,
  `Papers.arxiv_2607_03355.IsReorthogonalizedApprox`: weakest-prior transfer matrix
  `B = (R^♯)⁻¹ * R_hat^♯`, transferred rank-`r` update, WP approximate posterior precision, and
  exact `r`-dimensional re-orthogonalization.
* `Papers.arxiv_2607_03355.wpReferenceDomination_iff_contraction`: equivalence of
  `R_hatᵀ * R_hat ≤ Rᵀ * R` and `Bᵀ * B ≤ 1`.
* `Papers.arxiv_2607_03355.wp_eigenvalue_sandwich`,
  `Papers.arxiv_2607_03355.wp_logDetError_le`,
  `Papers.arxiv_2607_03355.wp_logDetError_le_uniform`,
  `Papers.arxiv_2607_03355.wp_logDetError_le_on_hyperprior_support`: eigenvalue comparison
  inequalities and main weakest-prior log-determinant error bounds (`e_1`).
* `Papers.arxiv_2607_03355.maternPriorPrecision`,
  `Papers.arxiv_2607_03355.maternPriorFactorGram`,
  `Papers.arxiv_2607_03355.maternPriorFactorGram_mono`,
  `Papers.arxiv_2607_03355.matern_wp_logDetError_le_on_hyperprior_support`: discretized Matérn
  GRF prior precision, Loewner monotonicity in `γ`, and end-to-end WP error bound on hyperprior
  support.
* `Papers.arxiv_2607_03355.up_update_eq_iff_weighted_factorization`,
  `Papers.arxiv_2607_03355.diamondAdjoint_mul_self_of_up`,
  `Papers.arxiv_2607_03355.up_calibrated_delta_domination`: unpreconditioned precision update
  equivalence, `M`-orthonormality, and minimum-eigenvalue `δ^2` calibration.
* `Papers.arxiv_2607_03355.ppForwardAdjointApplies`,
  `Papers.arxiv_2607_03355.wpForwardAdjointApplies`,
  `Papers.arxiv_2607_03355.upForwardAdjointApplies`,
  `Papers.arxiv_2607_03355.ppPriorSolves`, `Papers.arxiv_2607_03355.wpPriorSolves`,
  `Papers.arxiv_2607_03355.upPriorSolves`, `Papers.arxiv_2607_03355.ppPriorApplies`,
  `Papers.arxiv_2607_03355.wpPriorApplies`, `Papers.arxiv_2607_03355.upPriorApplies`:
  operation-count formulas and amortization theorems.

## Source correspondence

* Section 2.1 (`latent.tex`, lines 166–170, `eq:adjoint`): weighted adjoint `diamondAdjoint`.
* Section 4.1 (`latent.tex`, lines 442–583, `thm:weakest_precon`, `eq:R-cond`, `eq:wk_precon_error`,
  `lem:matern`): weakest-prior preconditioning (WP), transfer matrix `B = (R^♯)⁻¹ * R_hat^♯`,
  re-orthogonalization, log-determinant error bound `e_1`, and discretized Matérn GRF reference
  prior lemma.
* Section 4.2 (`latent.tex`, lines 585–604, `sec:unprecond`): unpreconditioned precision update (UP)
  as `Q_hat_pr = I` (`R_hatᵀ * R_hat = M`) and `δ^2 = λ_min(Q_pr)` calibration.
* Section 4.3 (`latent.tex`, lines 638–676, `tab:complexity`): computational complexity comparison
  across PP, WP, and UP.

## Formalization Notes

None.
-/

public section

open Matrix
open scoped BigOperators MatrixOrder

namespace Papers.arxiv_2607_03355

/-! ### Section 4.1: Weakest-Prior Transfer Matrix `B = (R^♯)⁻¹ * R_hat^♯` and Domination -/

/-- Weakest-prior transfer matrix `B = (R^♯)⁻¹ * R_hat^♯ = (M⁻¹ * Rᵀ)⁻¹ * (M⁻¹ * R_hatᵀ)` mapping
reference-prior whitened coordinates to target-prior whitened coordinates. -/
noncomputable def wpTransferMatrix {n : ℕ} (M R R_hat : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  (M⁻¹ * Rᵀ)⁻¹ * (M⁻¹ * R_hatᵀ)

/-- Explicit definition of `wpTransferMatrix`. -/
theorem wpTransferMatrix_def {n : ℕ} (M R R_hat : Matrix (Fin n) (Fin n) ℝ) :
    wpTransferMatrix M R R_hat = (M⁻¹ * Rᵀ)⁻¹ * (M⁻¹ * R_hatᵀ) := by rfl

/-- Mass-matrix cancellation for the transfer matrix: when `M` and `R` are nonsingular,
`wpTransferMatrix M R R_hat = (R_hat * R⁻¹)ᵀ`. -/
theorem wpTransferMatrix_eq_transpose {n : ℕ} {M R : Matrix (Fin n) (Fin n) ℝ}
    (hM : IsUnit M.det) (hR : IsUnit R.det) (R_hat : Matrix (Fin n) (Fin n) ℝ) :
    wpTransferMatrix M R R_hat = (R_hat * R⁻¹)ᵀ := by
  have hMRinv : (M⁻¹ * Rᵀ)⁻¹ = (R⁻¹)ᵀ * M := by
    refine Matrix.inv_eq_left_inv ?_
    calc
      ((R⁻¹)ᵀ * M) * (M⁻¹ * Rᵀ) = (R⁻¹)ᵀ * (M * M⁻¹) * Rᵀ := by simp [Matrix.mul_assoc]
      _ = 1 := by
          rw [Matrix.mul_nonsing_inv M hM, Matrix.mul_one, ← Matrix.transpose_mul,
            Matrix.mul_nonsing_inv R hR, Matrix.transpose_one]
  rw [wpTransferMatrix_def, hMRinv, Matrix.transpose_mul]
  calc
    ((R⁻¹)ᵀ * M) * (M⁻¹ * R_hatᵀ) = (R⁻¹)ᵀ * (M * M⁻¹) * R_hatᵀ := by simp [Matrix.mul_assoc]
    _ = (R⁻¹)ᵀ * R_hatᵀ := by rw [Matrix.mul_nonsing_inv M hM, Matrix.mul_one]

/-- Transpose of `wpTransferMatrix`: `(wpTransferMatrix M R R_hat)ᵀ = R_hat * R⁻¹` when `M, R` are
nonsingular. -/
theorem transpose_wpTransferMatrix {n : ℕ} {M R : Matrix (Fin n) (Fin n) ℝ}
    (hM : IsUnit M.det) (hR : IsUnit R.det) (R_hat : Matrix (Fin n) (Fin n) ℝ) :
    (wpTransferMatrix M R R_hat)ᵀ = R_hat * R⁻¹ := by
  rw [wpTransferMatrix_eq_transpose hM hR R_hat, Matrix.transpose_transpose]

/-- Congruence relation between the target PP update and the reference PP update:
`ppUpdateMatrix M R A P = B * ppUpdateMatrix M R_hat A P * Bᵀ`. -/
theorem ppUpdateMatrix_eq_wpTransfer_congruence {n q : ℕ}
    {M R R_hat : Matrix (Fin n) (Fin n) ℝ}
    (hM : IsUnit M.det) (hR : IsUnit R.det) (hRhat : IsUnit R_hat.det)
    (A : Matrix (Fin q) (Fin n) ℝ) (P : Matrix (Fin q) (Fin q) ℝ) :
    ppUpdateMatrix M R A P =
      wpTransferMatrix M R R_hat * ppUpdateMatrix M R_hat A P *
        (wpTransferMatrix M R R_hat)ᵀ := by
  rw [ppUpdateMatrix_eq_congruence hM hR A P, ppUpdateMatrix_eq_congruence hM hRhat A P,
    wpTransferMatrix_eq_transpose hM hR R_hat, Matrix.transpose_transpose]
  have hAR : A * R⁻¹ = (A * R_hat⁻¹) * (R_hat * R⁻¹) := by
    calc
      A * R⁻¹ = A * (R_hat⁻¹ * R_hat) * R⁻¹ := by
        rw [Matrix.nonsing_inv_mul _ hRhat, Matrix.mul_one]
      _ = (A * R_hat⁻¹) * (R_hat * R⁻¹) := by simp [Matrix.mul_assoc]
  rw [hAR, Matrix.transpose_mul]
  simp [Matrix.mul_assoc]

/-- Equivalence between `R_hatᵀ * R_hat ≤ Rᵀ * R` and `B * Bᵀ ≤ 1`. -/
theorem wpReferenceDomination_iff_mul_transpose_le_one {n : ℕ}
    {M R R_hat : Matrix (Fin n) (Fin n) ℝ} (hM : IsUnit M.det) (hR : IsUnit R.det) :
    R_hatᵀ * R_hat ≤ Rᵀ * R ↔
      wpTransferMatrix M R R_hat * (wpTransferMatrix M R R_hat)ᵀ ≤ 1 := by
  rw [wpTransferMatrix_eq_transpose hM hR R_hat, Matrix.transpose_transpose,
    Matrix.le_iff, Matrix.le_iff]
  constructor
  · intro h
    have hdiff : (1 : Matrix (Fin n) (Fin n) ℝ) - (R_hat * R⁻¹)ᵀ * (R_hat * R⁻¹) =
        (R⁻¹)ᵀ * (Rᵀ * R - R_hatᵀ * R_hat) * R⁻¹ := by
      rw [Matrix.transpose_mul, Matrix.mul_sub, Matrix.sub_mul]
      have h1 : (R⁻¹)ᵀ * (Rᵀ * R) * R⁻¹ = 1 := by
        calc
          (R⁻¹)ᵀ * (Rᵀ * R) * R⁻¹ = (R * R⁻¹)ᵀ * (R * R⁻¹) := by
            rw [Matrix.transpose_mul]; simp [Matrix.mul_assoc]
          _ = 1 := by rw [Matrix.mul_nonsing_inv _ hR, Matrix.transpose_one, Matrix.one_mul]
      rw [h1]; simp [Matrix.mul_assoc]
    rw [hdiff, ← conjTranspose_eq_transpose_of_trivial]
    exact h.conjTranspose_mul_mul_same R⁻¹
  · intro h
    have hdiff : Rᵀ * R - R_hatᵀ * R_hat =
        Rᵀ * ((1 : Matrix (Fin n) (Fin n) ℝ) - (R_hat * R⁻¹)ᵀ * (R_hat * R⁻¹)) * R := by
      rw [Matrix.transpose_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
      have hL : Rᵀ * (R⁻¹)ᵀ = 1 := by
        rw [← Matrix.transpose_mul, Matrix.nonsing_inv_mul _ hR, Matrix.transpose_one]
      have hcancel : Rᵀ * ((R⁻¹)ᵀ * R_hatᵀ * (R_hat * R⁻¹)) * R = R_hatᵀ * R_hat := by
        calc
          Rᵀ * ((R⁻¹)ᵀ * R_hatᵀ * (R_hat * R⁻¹)) * R
            = (Rᵀ * (R⁻¹)ᵀ) * R_hatᵀ * R_hat * (R⁻¹ * R) := by simp [Matrix.mul_assoc]
          _ = R_hatᵀ * R_hat := by
            rw [hL, Matrix.nonsing_inv_mul _ hR, Matrix.one_mul, Matrix.mul_one]
      rw [hcancel]
    rw [hdiff, ← conjTranspose_eq_transpose_of_trivial]
    exact h.conjTranspose_mul_mul_same R

private theorem scalar_mul_one_isDescendingEigenbasis {n : ℕ} (c : ℝ) :
    IsDescendingEigenbasis (c • (1 : Matrix (Fin n) (Fin n) ℝ)) 1 (fun _ ↦ c) := by
  rw [isDescendingEigenbasis_iff]
  refine ⟨by simp, fun _ _ _ ↦ le_rfl, ?_⟩
  ext i j
  by_cases hij : i = j <;> simp [Matrix.diagonal, hij]

/-- Cyclic Loewner contraction: for any square real matrix `B`, `B * Bᵀ ≤ 1` iff `Bᵀ * B ≤ 1`
(since their largest sorted eigenvalues coincide via `sortedEigenvalues_transpose_mul_self_eq'`). -/
theorem mul_transpose_le_one_iff_transpose_mul_le_one {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) :
    B * Bᵀ ≤ 1 ↔ Bᵀ * B ≤ 1 := by
  have aux : ∀ X : Matrix (Fin n) (Fin n) ℝ, X * Xᵀ ≤ 1 → Xᵀ * X ≤ 1 := by
    intro X hXXt
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [Matrix.le_iff]
      refine ⟨by ext i j; exact Fin.elim0 i, fun x ↦ ?_⟩
      have hx : x = 0 := by ext i; exact Fin.elim0 i
      simp [hx]
    · have h1 : (1 : Matrix (Fin n) (Fin n) ℝ).IsHermitian := isHermitian_one
      have hXXt_psd : (X * Xᵀ).PosSemidef := by
        simpa [conjTranspose_eq_transpose_of_trivial] using posSemidef_self_mul_conjTranspose X
      have hXtX_psd : (Xᵀ * X).PosSemidef := by
        simpa [conjTranspose_eq_transpose_of_trivial] using posSemidef_conjTranspose_mul_self X
      have htop_le : sortedEigenvalues hXXt_psd.isHermitian ⟨0, hn⟩ ≤ 1 := by
        have hm := sortedEigenvalues_mono hXXt_psd.isHermitian h1 hXXt ⟨0, hn⟩
        have hc := scalar_mul_one_isDescendingEigenbasis (n := n) 1
        rw [one_smul] at hc
        linarith [hc.eq_sortedEigenvalues h1 ⟨0, hn⟩]
      have htop_eq : sortedEigenvalues hXtX_psd.isHermitian ⟨0, hn⟩ =
          sortedEigenvalues hXXt_psd.isHermitian ⟨0, hn⟩ :=
        sortedEigenvalues_transpose_mul_self_eq' X ⟨0, hn⟩
      have hcanon := isDescendingEigenbasis_canonical hXtX_psd.isHermitian
      let Vc := canonicalEigenbasisMatrix hXtX_psd.isHermitian
      let lamc := sortedEigenvalues hXtX_psd.isHermitian
      have h1_eq : (1 : Matrix (Fin n) (Fin n) ℝ) - Xᵀ * X =
          Vc * Matrix.diagonal (fun i ↦ 1 - lamc i) * Vcᵀ := by
        have hid : (1 : Matrix (Fin n) (Fin n) ℝ) =
            Vc * Matrix.diagonal (fun _ ↦ (1 : ℝ)) * Vcᵀ := by
          rw [Matrix.diagonal_one, Matrix.mul_one]
          exact (mul_transpose_self_of_transpose_mul_self hcanon.orthogonal).symm
        have hspec : Xᵀ * X = Vc * Matrix.diagonal lamc * Vcᵀ := hcanon.eq_spectral
        rw [hspec]
        conv_lhs => rw [hid]
        rw [← Matrix.sub_mul, ← Matrix.mul_sub]
        congr 2; ext i j; by_cases hij : i = j <;> simp [Matrix.diagonal, hij]
      rw [Matrix.le_iff, h1_eq, ← conjTranspose_eq_transpose_of_trivial]
      refine (Matrix.PosSemidef.diagonal fun i ↦ ?_).mul_mul_conjTranspose_same Vc
      change 0 ≤ 1 - lamc i
      have h0i : (⟨0, hn⟩ : Fin n) ≤ i := Fin.le_def.mpr (Nat.zero_le _)
      have hi_le : lamc i ≤ lamc ⟨0, hn⟩ := sortedEigenvalues_antitone hXtX_psd.isHermitian h0i
      dsimp only [lamc] at hi_le ⊢
      linarith
  exact ⟨aux B, fun h ↦ by simpa using aux Bᵀ (by simpa using h)⟩

/-- Exact transfer contraction equivalence:
`R_hatᵀ * R_hat ≤ Rᵀ * R ↔ (wpTransferMatrix M R R_hat)ᵀ * wpTransferMatrix M R R_hat ≤ 1`. -/
theorem wpReferenceDomination_iff_contraction {n : ℕ}
    {M R R_hat : Matrix (Fin n) (Fin n) ℝ} (hM : IsUnit M.det) (hR : IsUnit R.det) :
    R_hatᵀ * R_hat ≤ Rᵀ * R ↔
      (wpTransferMatrix M R R_hat)ᵀ * wpTransferMatrix M R R_hat ≤ 1 :=
  (wpReferenceDomination_iff_mul_transpose_le_one hM hR).trans
    (mul_transpose_le_one_iff_transpose_mul_le_one _)

/-! ### Transferred Rank-`r` Update, Re-Orthogonalization, and WP Precision -/

/-- Transferred rank-`r` update `B * V_hat_r * Λ_hat_r * V_hat_rᵀ * Bᵀ` obtained from the
reference eigendecomposition `(V_hat, lam_hat)` truncated at rank `r`. -/
noncomputable def wpTransferredApprox {n : ℕ} (M R R_hat : Matrix (Fin n) (Fin n) ℝ)
    (r : ℕ) (V_hat : Matrix (Fin n) (Fin n) ℝ) (lam_hat : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  wpTransferMatrix M R R_hat * truncSpectralApprox r V_hat lam_hat *
    (wpTransferMatrix M R R_hat)ᵀ

/-- Explicit definition of `wpTransferredApprox`. -/
theorem wpTransferredApprox_def {n : ℕ} (M R R_hat : Matrix (Fin n) (Fin n) ℝ)
    (r : ℕ) (V_hat : Matrix (Fin n) (Fin n) ℝ) (lam_hat : Fin n → ℝ) :
    wpTransferredApprox M R R_hat r V_hat lam_hat =
      wpTransferMatrix M R R_hat * truncSpectralApprox r V_hat lam_hat *
        (wpTransferMatrix M R R_hat)ᵀ := by rfl

/-- Transferred spectral remainder `B * V_hat_{r+} * Λ_hat_{r+} * V_hat_{r+}ᵀ * Bᵀ`. -/
noncomputable def wpTransferredRem {n : ℕ} (M R R_hat : Matrix (Fin n) (Fin n) ℝ)
    (r : ℕ) (V_hat : Matrix (Fin n) (Fin n) ℝ) (lam_hat : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  wpTransferMatrix M R R_hat * remSpectralApprox r V_hat lam_hat *
    (wpTransferMatrix M R R_hat)ᵀ

/-- Explicit definition of `wpTransferredRem`. -/
theorem wpTransferredRem_def {n : ℕ} (M R R_hat : Matrix (Fin n) (Fin n) ℝ)
    (r : ℕ) (V_hat : Matrix (Fin n) (Fin n) ℝ) (lam_hat : Fin n → ℝ) :
    wpTransferredRem M R R_hat r V_hat lam_hat =
      wpTransferMatrix M R R_hat * remSpectralApprox r V_hat lam_hat *
        (wpTransferMatrix M R R_hat)ᵀ := by rfl

/-- Exact decomposition `ppUpdateMatrix M R A P = wpTransferredApprox + wpTransferredRem` for any
reference eigendecomposition `(V_hat, lam_hat)` of `ppUpdateMatrix M R_hat A P`. -/
theorem ppUpdateMatrix_eq_wpTransferred_add_rem {n q : ℕ}
    {M R R_hat : Matrix (Fin n) (Fin n) ℝ}
    (hM : IsUnit M.det) (hR : IsUnit R.det) (hRhat : IsUnit R_hat.det)
    {A : Matrix (Fin q) (Fin n) ℝ} {P : Matrix (Fin q) (Fin q) ℝ}
    (r : ℕ) {V_hat : Matrix (Fin n) (Fin n) ℝ} {lam_hat : Fin n → ℝ}
    (hEigHat : IsDescendingEigenbasis (ppUpdateMatrix M R_hat A P) V_hat lam_hat) :
    ppUpdateMatrix M R A P =
      wpTransferredApprox M R R_hat r V_hat lam_hat +
        wpTransferredRem M R R_hat r V_hat lam_hat := by
  rw [ppUpdateMatrix_eq_wpTransfer_congruence hM hR hRhat A P, hEigHat.eq_trunc_add_rem r,
    wpTransferredApprox_def, wpTransferredRem_def, Matrix.mul_add, Matrix.add_mul]

/-- Positive semidefiniteness of `wpTransferredApprox` when `0 ≤ lam_hat`. -/
theorem posSemidef_wpTransferredApprox {n : ℕ} (M R R_hat : Matrix (Fin n) (Fin n) ℝ)
    (r : ℕ) (V_hat : Matrix (Fin n) (Fin n) ℝ) {lam_hat : Fin n → ℝ}
    (hlam : ∀ i, 0 ≤ lam_hat i) :
    (wpTransferredApprox M R R_hat r V_hat lam_hat).PosSemidef := by
  rw [wpTransferredApprox_def, ← conjTranspose_eq_transpose_of_trivial]
  exact (posSemidef_truncSpectralApprox r V_hat hlam).mul_mul_conjTranspose_same _

/-- Positive semidefiniteness of `wpTransferredRem` when `0 ≤ lam_hat`. -/
theorem posSemidef_wpTransferredRem {n : ℕ} (M R R_hat : Matrix (Fin n) (Fin n) ℝ)
    (r : ℕ) (V_hat : Matrix (Fin n) (Fin n) ℝ) {lam_hat : Fin n → ℝ}
    (hlam : ∀ i, 0 ≤ lam_hat i) :
    (wpTransferredRem M R R_hat r V_hat lam_hat).PosSemidef := by
  rw [wpTransferredRem_def, ← conjTranspose_eq_transpose_of_trivial]
  exact (posSemidef_remSpectralApprox r V_hat hlam).mul_mul_conjTranspose_same _

/-- Rank bound `(wpTransferredApprox M R R_hat r V_hat lam_hat).rank ≤ r`. -/
theorem rank_wpTransferredApprox_le {n : ℕ} (M R R_hat : Matrix (Fin n) (Fin n) ℝ)
    (r : ℕ) (V_hat : Matrix (Fin n) (Fin n) ℝ) (lam_hat : Fin n → ℝ) :
    (wpTransferredApprox M R R_hat r V_hat lam_hat).rank ≤ r := by
  rw [wpTransferredApprox_def]
  exact (Matrix.rank_mul_le_left _ _).trans
    ((Matrix.rank_mul_le_right _ _).trans (rank_truncSpectralApprox_le r V_hat lam_hat))

/-- Weakest-prior approximate posterior precision matrix constructed by transferring the rank-`r`
reference-prior spectral approximation to the target prior `R`. -/
noncomputable def wpApproxPrecision {n : ℕ} (M R R_hat : Matrix (Fin n) (Fin n) ℝ)
    (δ σ : ℝ) (r : ℕ) (V_hat : Matrix (Fin n) (Fin n) ℝ) (lam_hat : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  (δ ^ 2) • ((M⁻¹ * Rᵀ) *
    (1 + (1 / (σ ^ 2 * δ ^ 2)) • wpTransferredApprox M R R_hat r V_hat lam_hat) * R)

/-- Explicit definition of `wpApproxPrecision`. -/
theorem wpApproxPrecision_def {n : ℕ} (M R R_hat : Matrix (Fin n) (Fin n) ℝ)
    (δ σ : ℝ) (r : ℕ) (V_hat : Matrix (Fin n) (Fin n) ℝ) (lam_hat : Fin n → ℝ) :
    wpApproxPrecision M R R_hat δ σ r V_hat lam_hat =
      (δ ^ 2) • ((M⁻¹ * Rᵀ) *
        (1 + (1 / (σ ^ 2 * δ ^ 2)) • wpTransferredApprox M R R_hat r V_hat lam_hat) * R) := by
  rfl

/-- Exact rank-`r` orthonormal descending re-orthogonalization `(V_bar, lam_bar)` of a symmetric
matrix `S` of rank at most `r`: `IsDescendingEigenbasis S V_bar lam_bar` and
`S = V_bar_r * Λ_bar_r * V_bar_rᵀ`. -/
def IsReorthogonalizedApprox {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) (r : ℕ)
    (V_bar : Matrix (Fin n) (Fin n) ℝ) (lam_bar : Fin n → ℝ) : Prop :=
  IsDescendingEigenbasis S V_bar lam_bar ∧
    S = truncSpectralApprox r V_bar lam_bar

/-- Explicit unfolding of `IsReorthogonalizedApprox`. -/
theorem isReorthogonalizedApprox_def {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) (r : ℕ)
    (V_bar : Matrix (Fin n) (Fin n) ℝ) (lam_bar : Fin n → ℝ) :
    IsReorthogonalizedApprox S r V_bar lam_bar ↔
      IsDescendingEigenbasis S V_bar lam_bar ∧
        S = truncSpectralApprox r V_bar lam_bar := by rfl

/-- Simp characterization of `IsReorthogonalizedApprox`. -/
@[simp, grind =]
theorem isReorthogonalizedApprox_iff {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) (r : ℕ)
    (V_bar : Matrix (Fin n) (Fin n) ℝ) (lam_bar : Fin n → ℝ) :
    IsReorthogonalizedApprox S r V_bar lam_bar ↔
      IsDescendingEigenbasis S V_bar lam_bar ∧
        S = truncSpectralApprox r V_bar lam_bar := by rfl

/-- Canonical existence of the exact rank-`r` re-orthogonalization `(V_bar, lam_bar)` for
`wpTransferredApprox M R R_hat r V_hat lam_hat` whenever `0 ≤ lam_hat`. -/
theorem exists_isReorthogonalizedApprox_wpTransferredApprox {n : ℕ}
    (M R R_hat : Matrix (Fin n) (Fin n) ℝ) (r : ℕ)
    (V_hat : Matrix (Fin n) (Fin n) ℝ) {lam_hat : Fin n → ℝ} (hlam : ∀ i, 0 ≤ lam_hat i) :
    let hPSD := posSemidef_wpTransferredApprox M R R_hat r V_hat hlam
    IsReorthogonalizedApprox (wpTransferredApprox M R R_hat r V_hat lam_hat) r
      (canonicalEigenbasisMatrix hPSD.isHermitian) (sortedEigenvalues hPSD.isHermitian) := by
  intro hPSD
  have hcanon := isDescendingEigenbasis_canonical hPSD.isHermitian
  refine ⟨hcanon, ?_⟩
  have htail : ∀ i : Fin n, r ≤ (i : ℕ) → sortedEigenvalues hPSD.isHermitian i = 0 := fun i hi ↦
    sortedEigenvalues_eq_zero_of_rank_le hPSD
      (rank_wpTransferredApprox_le M R R_hat r V_hat lam_hat) i hi
  rw [truncSpectralApprox_eq_full_of_tail_eq_zero r _ htail, ← hcanon.eq_spectral]

/-- Once `wpTransferredApprox` is re-orthogonalized into `(V_bar, lam_bar)`, `wpApproxPrecision`
equals `ppApproxPrecision M R δ σ r V_bar lam_bar`, allowing direct use of the
Sherman–Morrison–Woodbury inverse and determinant-ratio formulas. -/
theorem wpApproxPrecision_eq_ppApproxPrecision {n : ℕ}
    (M R R_hat : Matrix (Fin n) (Fin n) ℝ) (δ σ : ℝ) (r : ℕ)
    (V_hat : Matrix (Fin n) (Fin n) ℝ) (lam_hat : Fin n → ℝ)
    {V_bar : Matrix (Fin n) (Fin n) ℝ} {lam_bar : Fin n → ℝ}
    (hReorth : IsReorthogonalizedApprox (wpTransferredApprox M R R_hat r V_hat lam_hat) r
      V_bar lam_bar) :
    wpApproxPrecision M R R_hat δ σ r V_hat lam_hat =
      ppApproxPrecision M R δ σ r V_bar lam_bar := by
  rw [wpApproxPrecision_def, ppApproxPrecision_def, ← hReorth.2]

/-- Sherman–Morrison–Woodbury inverse of `wpApproxPrecision` via the re-orthogonalized factors
`(V_bar, lam_bar)`. -/
theorem wpApproxPrecision_inv {n : ℕ} {M R R_hat : Matrix (Fin n) (Fin n) ℝ}
    (hM : IsUnit M.det) (hR : IsUnit R.det) {δ σ : ℝ} (hδ : δ ≠ 0) (hσ : σ ≠ 0)
    (r : ℕ) (V_hat : Matrix (Fin n) (Fin n) ℝ) {lam_hat : Fin n → ℝ}
    (hlam_hat : ∀ i, 0 ≤ lam_hat i)
    {V_bar : Matrix (Fin n) (Fin n) ℝ} {lam_bar : Fin n → ℝ}
    (hReorth : IsReorthogonalizedApprox (wpTransferredApprox M R R_hat r V_hat lam_hat) r
      V_bar lam_bar) :
    (wpApproxPrecision M R R_hat δ σ r V_hat lam_hat)⁻¹ =
      ppApproxCovariance M R δ σ r V_bar lam_bar := by
  have hPSD := posSemidef_wpTransferredApprox M R R_hat r V_hat hlam_hat
  rw [wpApproxPrecision_eq_ppApproxPrecision M R R_hat δ σ r V_hat lam_hat hReorth]
  exact ppApproxPrecision_inv hM hR hδ hσ r hReorth.1.orthogonal (hReorth.1.lam_nonneg hPSD)

/-- Log-determinant ratio identity for `wpApproxPrecision` via the re-orthogonalized eigenvalues
`lam_bar`. -/
theorem neg_log_det_ratio_wpApproxPrecision {n : ℕ} {M R R_hat : Matrix (Fin n) (Fin n) ℝ}
    (hM : IsUnit M.det) (hR : IsUnit R.det) {δ σ : ℝ} (hδ : δ ≠ 0) (hσ : σ ≠ 0)
    (r : ℕ) (V_hat : Matrix (Fin n) (Fin n) ℝ) {lam_hat : Fin n → ℝ}
    (hlam_hat : ∀ i, 0 ≤ lam_hat i)
    {V_bar : Matrix (Fin n) (Fin n) ℝ} {lam_bar : Fin n → ℝ}
    (hReorth : IsReorthogonalizedApprox (wpTransferredApprox M R R_hat r V_hat lam_hat) r
      V_bar lam_bar) :
    -Real.log ((ppPriorPrecision M R δ).det /
        (wpApproxPrecision M R R_hat δ σ r V_hat lam_hat).det) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < r),
        Real.log (1 + lam_bar i / (σ ^ 2 * δ ^ 2)) := by
  have hPSD := posSemidef_wpTransferredApprox M R R_hat r V_hat hlam_hat
  rw [wpApproxPrecision_eq_ppApproxPrecision M R R_hat δ σ r V_hat lam_hat hReorth]
  exact neg_log_det_ratio_ppApproxPrecision hM hR hδ hσ r hReorth.1.orthogonal
    (hReorth.1.lam_nonneg hPSD)

/-! ### Main Weakest-Prior Log-Determinant Error Theorem -/

/-- Under `R_hatᵀ * R_hat ≤ Rᵀ * R`, the largest sorted eigenvalue of the transferred remainder
`wpTransferredRem M R R_hat r V_hat lam_hat` (`r < n`) is at most `lam_hat ⟨r, hr⟩`. -/
theorem sortedEigenvalues_wpTransferredRem_le {n : ℕ}
    {M R R_hat : Matrix (Fin n) (Fin n) ℝ} (hM : IsUnit M.det) (hR : IsUnit R.det)
    (hDom : R_hatᵀ * R_hat ≤ Rᵀ * R) {r : ℕ} (hr : r < n)
    {V_hat : Matrix (Fin n) (Fin n) ℝ} (hVhat : V_hatᵀ * V_hat = 1)
    {lam_hat : Fin n → ℝ} (hAnti : Antitone lam_hat) (hlam : ∀ i, 0 ≤ lam_hat i) :
    sortedEigenvalues (posSemidef_wpTransferredRem M R R_hat r V_hat hlam).isHermitian
        ⟨0, by omega⟩ ≤ lam_hat ⟨r, hr⟩ := by
  have hBcontr : (wpTransferMatrix M R R_hat)ᵀ * wpTransferMatrix M R R_hat ≤ 1 :=
    (wpReferenceDomination_iff_contraction hM hR).mp hDom
  have hRemPSD := posSemidef_remSpectralApprox r V_hat hlam
  have hHerm := (posSemidef_wpTransferredRem M R R_hat r V_hat hlam).isHermitian
  have hle1 := sortedEigenvalues_conj_le_of_transpose_mul_self_le_one hBcontr hRemPSD hHerm
    ⟨0, by omega⟩
  refine hle1.trans ?_
  have hRemBound : remSpectralApprox r V_hat lam_hat ≤
      (lam_hat ⟨r, hr⟩) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    rw [Matrix.le_iff, remSpectralApprox_eq_diagonal]
    have hVVt : V_hat * V_hatᵀ = 1 := mul_transpose_self_of_transpose_mul_self hVhat
    have h1 : (lam_hat ⟨r, hr⟩) • (1 : Matrix (Fin n) (Fin n) ℝ) =
        V_hat * Matrix.diagonal (fun _ ↦ lam_hat ⟨r, hr⟩) * V_hatᵀ := by
      calc
        (lam_hat ⟨r, hr⟩) • (1 : Matrix (Fin n) (Fin n) ℝ)
          = ((lam_hat ⟨r, hr⟩) • (V_hat * Matrix.diagonal (fun _ ↦ (1 : ℝ)))) * V_hatᵀ := by
            rw [Matrix.diagonal_one, Matrix.mul_one, Matrix.smul_mul, hVVt]
        _ = (V_hat * ((lam_hat ⟨r, hr⟩) • Matrix.diagonal (fun _ ↦ (1 : ℝ)))) * V_hatᵀ := by
            rw [Matrix.mul_smul]
        _ = V_hat * Matrix.diagonal (fun _ ↦ lam_hat ⟨r, hr⟩) * V_hatᵀ := by
            congr 2; ext i j; simp [Matrix.diagonal]
    have hscale : (lam_hat ⟨r, hr⟩) • (1 : Matrix (Fin n) (Fin n) ℝ) -
        V_hat * Matrix.diagonal (remDiag r lam_hat) * V_hatᵀ =
        V_hat * Matrix.diagonal (fun i ↦ lam_hat ⟨r, hr⟩ - remDiag r lam_hat i) * V_hatᵀ := by
      rw [h1, ← Matrix.sub_mul, ← Matrix.mul_sub]
      congr 2; ext i j; by_cases hij : i = j <;> simp [Matrix.diagonal, hij]
    rw [hscale, ← conjTranspose_eq_transpose_of_trivial]
    refine (Matrix.PosSemidef.diagonal fun i ↦ ?_).mul_mul_conjTranspose_same V_hat
    change 0 ≤ lam_hat ⟨r, hr⟩ - remDiag r lam_hat i
    rw [sub_nonneg, remDiag_apply]
    split_ifs with hi
    · exact hlam ⟨r, hr⟩
    · have hri : (⟨r, hr⟩ : Fin n) ≤ i := Fin.le_def.mpr (Nat.le_of_not_lt hi)
      exact hAnti hri
  have hScaleHerm : ((lam_hat ⟨r, hr⟩) • (1 : Matrix (Fin n) (Fin n) ℝ)).IsHermitian := by
    rw [Matrix.IsHermitian, conjTranspose_smul, star_trivial, conjTranspose_one]
  have hle2 := sortedEigenvalues_mono hRemPSD.isHermitian hScaleHerm hRemBound ⟨0, by omega⟩
  have hScaleEig :=
    (scalar_mul_one_isDescendingEigenbasis (lam_hat ⟨r, hr⟩)).eq_sortedEigenvalues hScaleHerm
      ⟨0, by omega⟩
  linarith

/-- Eigenvalue comparison sandwich for weakest-prior preconditioning: under
`R_hatᵀ * R_hat ≤ Rᵀ * R` and `r < n`,
1. `lam_bar i ≤ lam i`,
2. `lam i ≤ lam_bar i + lam_hat ⟨r, hr⟩`, and
3. `lam i ≤ lam_hat i` for every `i : Fin n`. -/
theorem wp_eigenvalue_sandwich {n q : ℕ}
    {M R R_hat : Matrix (Fin n) (Fin n) ℝ}
    (hM : IsUnit M.det) (hR : IsUnit R.det) (hRhat : IsUnit R_hat.det)
    (hDom : R_hatᵀ * R_hat ≤ Rᵀ * R)
    {A : Matrix (Fin q) (Fin n) ℝ} {P : Matrix (Fin q) (Fin q) ℝ} (hP : P.PosSemidef)
    {r : ℕ} (hr : r < n)
    {V_hat : Matrix (Fin n) (Fin n) ℝ} {lam_hat : Fin n → ℝ}
    (hEigHat : IsDescendingEigenbasis (ppUpdateMatrix M R_hat A P) V_hat lam_hat)
    {V : Matrix (Fin n) (Fin n) ℝ} {lam : Fin n → ℝ}
    (hEig : IsDescendingEigenbasis (ppUpdateMatrix M R A P) V lam)
    {V_bar : Matrix (Fin n) (Fin n) ℝ} {lam_bar : Fin n → ℝ}
    (hReorth : IsReorthogonalizedApprox (wpTransferredApprox M R R_hat r V_hat lam_hat) r
      V_bar lam_bar)
    (i : Fin n) :
    lam_bar i ≤ lam i ∧ lam i ≤ lam_bar i + lam_hat ⟨r, hr⟩ ∧ lam i ≤ lam_hat i := by
  have hPSD_hat := posSemidef_ppUpdateMatrix hM hRhat A hP
  have hlam_hat : ∀ k, 0 ≤ lam_hat k := hEigHat.lam_nonneg hPSD_hat
  have hPSD := posSemidef_ppUpdateMatrix hM hR A hP
  have hT_psd := posSemidef_wpTransferredApprox M R R_hat r V_hat hlam_hat
  have hRem_psd := posSemidef_wpTransferredRem M R R_hat r V_hat hlam_hat
  have hSplit := ppUpdateMatrix_eq_wpTransferred_add_rem hM hR hRhat r hEigHat
  rw [hEig.eq_sortedEigenvalues hPSD.isHermitian i,
    hReorth.1.eq_sortedEigenvalues hT_psd.isHermitian i,
    hEigHat.eq_sortedEigenvalues hPSD_hat.isHermitian i]
  have hSandwich := sortedEigenvalues_add_posSemidef_sandwich hT_psd.isHermitian hRem_psd i
  have hEqSplit : sortedEigenvalues hPSD.isHermitian i =
      sortedEigenvalues (hT_psd.isHermitian.add hRem_psd.isHermitian) i :=
    sortedEigenvalues_proof_irrel hPSD.isHermitian
      (hT_psd.isHermitian.add hRem_psd.isHermitian) hSplit i
  have hRemTop := sortedEigenvalues_wpTransferredRem_le hM hR hDom hr hEigHat.orthogonal
    hEigHat.antitone hlam_hat
  have hn : 0 < n := i.pos
  refine ⟨by linarith [hSandwich.1, hEqSplit], ?_, ?_⟩
  · have h2 := hSandwich.2
    split_ifs at h2
    linarith [h2, hEqSplit, hRemTop]
  · have hBcontr : (wpTransferMatrix M R R_hat)ᵀ * wpTransferMatrix M R R_hat ≤ 1 :=
      (wpReferenceDomination_iff_contraction hM hR).mp hDom
    have hCongr := ppUpdateMatrix_eq_wpTransfer_congruence hM hR hRhat A P
    have hHermCongr : (wpTransferMatrix M R R_hat * ppUpdateMatrix M R_hat A P *
        (wpTransferMatrix M R R_hat)ᵀ).IsHermitian := by
      rw [← hCongr]; exact hPSD.isHermitian
    rw [sortedEigenvalues_proof_irrel hPSD.isHermitian hHermCongr hCongr i]
    exact sortedEigenvalues_conj_le_of_transpose_mul_self_le_one hBcontr hPSD_hat hHermCongr i

/-- Nonnegativity of the weakest-prior log-determinant error `e_1 ≥ 0`
(`Q_hat_{post,r} ≤ Q_post`). -/
theorem wp_logDetError_nonneg {n q : ℕ}
    {M R R_hat : Matrix (Fin n) (Fin n) ℝ}
    (hM : IsUnit M.det) (hR : IsUnit R.det) (hRhat : IsUnit R_hat.det)
    {A : Matrix (Fin q) (Fin n) ℝ} {P : Matrix (Fin q) (Fin q) ℝ} (hP : P.PosSemidef)
    {δ σ : ℝ} (hδ : δ ≠ 0) (hσ : σ ≠ 0)
    (r : ℕ) {V_hat : Matrix (Fin n) (Fin n) ℝ} {lam_hat : Fin n → ℝ}
    (hEigHat : IsDescendingEigenbasis (ppUpdateMatrix M R_hat A P) V_hat lam_hat) :
    0 ≤ ppLogDetError (ppPriorPrecision M R δ) (ppExactPrecision M R A P δ σ)
      (wpApproxPrecision M R R_hat δ σ r V_hat lam_hat) := by
  have hPSD_hat := posSemidef_ppUpdateMatrix hM hRhat A hP
  have hlam_hat : ∀ k, 0 ≤ lam_hat k := hEigHat.lam_nonneg hPSD_hat
  have hPSD := posSemidef_ppUpdateMatrix hM hR A hP
  have hEig := isDescendingEigenbasis_canonical hPSD.isHermitian
  have hlam := sortedEigenvalues_nonneg hPSD
  have hReorth := exists_isReorthogonalizedApprox_wpTransferredApprox M R R_hat r V_hat hlam_hat
  have hT_psd := posSemidef_wpTransferredApprox M R R_hat r V_hat hlam_hat
  have hRem_psd := posSemidef_wpTransferredRem M R R_hat r V_hat hlam_hat
  have hSplit := ppUpdateMatrix_eq_wpTransferred_add_rem hM hR hRhat r hEigHat
  have h1 := neg_log_det_ratio_ppExactPrecision hM hR hδ hσ hEig hlam
  have h2 := neg_log_det_ratio_wpApproxPrecision hM hR hδ hσ r V_hat hlam_hat hReorth
  have hexpr : ppLogDetError (ppPriorPrecision M R δ) (ppExactPrecision M R A P δ σ)
      (wpApproxPrecision M R R_hat δ σ r V_hat lam_hat) =
      (1 / 2) * (-Real.log ((ppPriorPrecision M R δ).det / (ppExactPrecision M R A P δ σ).det) -
        (-Real.log ((ppPriorPrecision M R δ).det /
          (wpApproxPrecision M R R_hat δ σ r V_hat lam_hat).det))) := by
    rw [ppLogDetError_def]; ring
  rw [hexpr, h1, h2,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n ↦ (i : ℕ) < r),
    add_sub_right_comm, ← Finset.sum_sub_distrib]
  have hc : 0 < σ ^ 2 * δ ^ 2 := mul_pos (sq_pos_of_ne_zero hσ) (sq_pos_of_ne_zero hδ)
  refine mul_nonneg (by positivity) (add_nonneg (Finset.sum_nonneg fun i _ ↦ ?_)
    (Finset.sum_nonneg fun i _ ↦ ?_))
  · have hle : sortedEigenvalues hT_psd.isHermitian i ≤ sortedEigenvalues hPSD.isHermitian i := by
      have hs := (sortedEigenvalues_add_posSemidef_sandwich hT_psd.isHermitian hRem_psd i).1
      have he := sortedEigenvalues_proof_irrel hPSD.isHermitian
        (hT_psd.isHermitian.add hRem_psd.isHermitian) hSplit i
      linarith
    rw [sub_nonneg]
    refine Real.log_le_log (add_pos_of_pos_of_nonneg zero_lt_one
      (div_nonneg (sortedEigenvalues_nonneg hT_psd i) hc.le)) ?_
    exact add_le_add_right (div_le_div_of_nonneg_right hle hc.le) 1
  · exact Real.log_nonneg (by linarith [div_nonneg (hlam i) hc.le])

/-- **Main Weakest-Prior Truncation Error Bound (`θ`-specific inequality)**:
assuming `R_hatᵀ * R_hat ≤ Rᵀ * R`, `P.PosSemidef`, `σ, δ ≠ 0`, and `r < n`, the weakest-prior
log-determinant error `e_1` satisfies
`e_1 ≤ (1 / (2 * σ^2 * δ^2)) * (r * lam_hat ⟨r, hr⟩ + ∑_{r ≤ i} lam_hat i)`. -/
theorem wp_logDetError_le {n q : ℕ}
    {M R R_hat : Matrix (Fin n) (Fin n) ℝ}
    (hM : IsUnit M.det) (hR : IsUnit R.det) (hRhat : IsUnit R_hat.det)
    (hDom : R_hatᵀ * R_hat ≤ Rᵀ * R)
    {A : Matrix (Fin q) (Fin n) ℝ} {P : Matrix (Fin q) (Fin q) ℝ} (hP : P.PosSemidef)
    {δ σ : ℝ} (hδ : δ ≠ 0) (hσ : σ ≠ 0)
    {r : ℕ} (hr : r < n)
    {V_hat : Matrix (Fin n) (Fin n) ℝ} {lam_hat : Fin n → ℝ}
    (hEigHat : IsDescendingEigenbasis (ppUpdateMatrix M R_hat A P) V_hat lam_hat) :
    ppLogDetError (ppPriorPrecision M R δ) (ppExactPrecision M R A P δ σ)
        (wpApproxPrecision M R R_hat δ σ r V_hat lam_hat) ≤
      (1 / (2 * σ ^ 2 * δ ^ 2)) *
        ((r : ℝ) * lam_hat ⟨r, hr⟩ +
          ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ r ≤ (i : ℕ)), lam_hat i) := by
  have hPSD_hat := posSemidef_ppUpdateMatrix hM hRhat A hP
  have hlam_hat : ∀ k, 0 ≤ lam_hat k := hEigHat.lam_nonneg hPSD_hat
  have hPSD := posSemidef_ppUpdateMatrix hM hR A hP
  have hEig := isDescendingEigenbasis_canonical hPSD.isHermitian
  have hlam := sortedEigenvalues_nonneg hPSD
  have hReorth := exists_isReorthogonalizedApprox_wpTransferredApprox M R R_hat r V_hat hlam_hat
  have hT_psd := posSemidef_wpTransferredApprox M R R_hat r V_hat hlam_hat
  have hlam_bar := sortedEigenvalues_nonneg hT_psd
  let lam := sortedEigenvalues hPSD.isHermitian
  let lam_bar := sortedEigenvalues hT_psd.isHermitian
  have h1 := neg_log_det_ratio_ppExactPrecision hM hR hδ hσ hEig hlam
  have h2 := neg_log_det_ratio_wpApproxPrecision hM hR hδ hσ r V_hat hlam_hat hReorth
  have hexpr : ppLogDetError (ppPriorPrecision M R δ) (ppExactPrecision M R A P δ σ)
      (wpApproxPrecision M R R_hat δ σ r V_hat lam_hat) =
      (1 / 2) * (-Real.log ((ppPriorPrecision M R δ).det / (ppExactPrecision M R A P δ σ).det) -
        (-Real.log ((ppPriorPrecision M R δ).det /
          (wpApproxPrecision M R R_hat δ σ r V_hat lam_hat).det))) := by
    rw [ppLogDetError_def]; ring
  rw [hexpr, h1, h2,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n ↦ (i : ℕ) < r),
    add_sub_right_comm, ← Finset.sum_sub_distrib]
  have hnot : Finset.univ.filter (fun i : Fin n ↦ ¬(i : ℕ) < r) =
      Finset.univ.filter (fun i : Fin n ↦ r ≤ (i : ℕ)) := by ext i; simp
  rw [hnot]
  have hc : 0 < σ ^ 2 * δ ^ 2 := mul_pos (sq_pos_of_ne_zero hσ) (sq_pos_of_ne_zero hδ)
  have hhead : ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < r),
      (Real.log (1 + lam i / (σ ^ 2 * δ ^ 2)) - Real.log (1 + lam_bar i / (σ ^ 2 * δ ^ 2))) ≤
      (r : ℝ) * (lam_hat ⟨r, hr⟩ / (σ ^ 2 * δ ^ 2)) := by
    have hterm : ∀ i ∈ Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < r),
        Real.log (1 + lam i / (σ ^ 2 * δ ^ 2)) - Real.log (1 + lam_bar i / (σ ^ 2 * δ ^ 2)) ≤
          lam_hat ⟨r, hr⟩ / (σ ^ 2 * δ ^ 2) := by
      intro i _
      obtain ⟨h_lo, h_hi, _⟩ :=
        wp_eigenvalue_sandwich hM hR hRhat hDom hP hr hEigHat hEig hReorth i
      have hden_bar : 0 < σ ^ 2 * δ ^ 2 + lam_bar i := add_pos_of_pos_of_nonneg hc (hlam_bar i)
      have hpos1 : 0 < 1 + lam i / (σ ^ 2 * δ ^ 2) :=
        add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg (hlam i) hc.le)
      have hpos2 : 0 < 1 + lam_bar i / (σ ^ 2 * δ ^ 2) :=
        add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg (hlam_bar i) hc.le)
      have hlog_eq : Real.log (1 + lam i / (σ ^ 2 * δ ^ 2)) -
          Real.log (1 + lam_bar i / (σ ^ 2 * δ ^ 2)) =
          Real.log (1 + (lam i - lam_bar i) / (σ ^ 2 * δ ^ 2 + lam_bar i)) := by
        rw [← Real.log_div hpos1.ne' hpos2.ne']
        congr 1
        have hc' : σ ^ 2 * δ ^ 2 ≠ 0 := hc.ne'
        have hd' : σ ^ 2 * δ ^ 2 + lam_bar i ≠ 0 := hden_bar.ne'
        field_simp [hc', hd']
        ring
      rw [hlog_eq]
      have hquot_nonneg : 0 ≤ (lam i - lam_bar i) / (σ ^ 2 * δ ^ 2 + lam_bar i) :=
        div_nonneg (sub_nonneg.mpr h_lo) hden_bar.le
      have hlog_le := Real.log_le_sub_one_of_pos
        (add_pos_of_pos_of_nonneg zero_lt_one hquot_nonneg)
      have hfrac_le : (lam i - lam_bar i) / (σ ^ 2 * δ ^ 2 + lam_bar i) ≤
          lam_hat ⟨r, hr⟩ / (σ ^ 2 * δ ^ 2) := by
        calc
          (lam i - lam_bar i) / (σ ^ 2 * δ ^ 2 + lam_bar i)
            ≤ (lam i - lam_bar i) / (σ ^ 2 * δ ^ 2) := by
              by_cases hnum : lam i - lam_bar i = 0
              · simp [hnum]
              · have hnum_pos : 0 < lam i - lam_bar i :=
                  lt_of_le_of_ne (sub_nonneg.mpr h_lo) (Ne.symm hnum)
                exact div_le_div_of_nonneg_left hnum_pos.le hc (by linarith [hlam_bar i])
          _ ≤ lam_hat ⟨r, hr⟩ / (σ ^ 2 * δ ^ 2) :=
              div_le_div_of_nonneg_right (by linarith) hc.le
      linarith
    have hcard : (Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < r)).card = r := by
      rw [Fin.card_filter_val_lt, min_eq_right hr.le]
    calc
      ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < r),
          (Real.log (1 + lam i / (σ ^ 2 * δ ^ 2)) - Real.log (1 + lam_bar i / (σ ^ 2 * δ ^ 2)))
        ≤ ∑ _i ∈ Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < r),
            (lam_hat ⟨r, hr⟩ / (σ ^ 2 * δ ^ 2)) := Finset.sum_le_sum hterm
      _ = (r : ℝ) * (lam_hat ⟨r, hr⟩ / (σ ^ 2 * δ ^ 2)) := by
          rw [Finset.sum_const, hcard, nsmul_eq_mul]
  have htail : ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ r ≤ (i : ℕ)),
      Real.log (1 + lam i / (σ ^ 2 * δ ^ 2)) ≤
      ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ r ≤ (i : ℕ)),
        lam_hat i / (σ ^ 2 * δ ^ 2) := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    obtain ⟨_, _, h_hat⟩ :=
      wp_eigenvalue_sandwich hM hR hRhat hDom hP hr hEigHat hEig hReorth i
    have hpos : 0 < 1 + lam i / (σ ^ 2 * δ ^ 2) :=
      add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg (hlam i) hc.le)
    have hlog := Real.log_le_sub_one_of_pos hpos
    have hdiv : lam i / (σ ^ 2 * δ ^ 2) ≤ lam_hat i / (σ ^ 2 * δ ^ 2) :=
      div_le_div_of_nonneg_right h_hat hc.le
    linarith
  calc
    (1 / 2) * (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < r),
        (Real.log (1 + lam i / (σ ^ 2 * δ ^ 2)) - Real.log (1 + lam_bar i / (σ ^ 2 * δ ^ 2))) +
      ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ r ≤ (i : ℕ)),
        Real.log (1 + lam i / (σ ^ 2 * δ ^ 2)))
      ≤ (1 / 2) * ((r : ℝ) * (lam_hat ⟨r, hr⟩ / (σ ^ 2 * δ ^ 2)) +
          ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ r ≤ (i : ℕ)),
            lam_hat i / (σ ^ 2 * δ ^ 2)) := by linarith
    _ = (1 / (2 * σ ^ 2 * δ ^ 2)) *
          ((r : ℝ) * lam_hat ⟨r, hr⟩ +
            ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ r ≤ (i : ℕ)), lam_hat i) := by
        simp_rw [div_eq_inv_mul (lam_hat _)]
        rw [← Finset.mul_sum]
        ring

/-- **Uniform Weakest-Prior Truncation Error Bound (both inequalities)**:
for `0 < σ_min ≤ σ` and `0 < δ_min ≤ δ`, both the `θ`-specific and uniform weakest-prior error
bounds hold simultaneously. -/
theorem wp_logDetError_le_uniform {n q : ℕ}
    {M R R_hat : Matrix (Fin n) (Fin n) ℝ}
    (hM : IsUnit M.det) (hR : IsUnit R.det) (hRhat : IsUnit R_hat.det)
    (hDom : R_hatᵀ * R_hat ≤ Rᵀ * R)
    {A : Matrix (Fin q) (Fin n) ℝ} {P : Matrix (Fin q) (Fin q) ℝ} (hP : P.PosSemidef)
    {δ δ_min σ σ_min : ℝ} (hδ_min : 0 < δ_min) (hδ_ge : δ_min ≤ δ)
    (hσ_min : 0 < σ_min) (hσ_ge : σ_min ≤ σ)
    {r : ℕ} (hr : r < n)
    {V_hat : Matrix (Fin n) (Fin n) ℝ} {lam_hat : Fin n → ℝ}
    (hEigHat : IsDescendingEigenbasis (ppUpdateMatrix M R_hat A P) V_hat lam_hat) :
    let tailTerm := (r : ℝ) * lam_hat ⟨r, hr⟩ +
      ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ r ≤ (i : ℕ)), lam_hat i
    ppLogDetError (ppPriorPrecision M R δ) (ppExactPrecision M R A P δ σ)
        (wpApproxPrecision M R R_hat δ σ r V_hat lam_hat) ≤
      (1 / (2 * σ ^ 2 * δ ^ 2)) * tailTerm ∧
      (1 / (2 * σ ^ 2 * δ ^ 2)) * tailTerm ≤
        (1 / (2 * σ_min ^ 2 * δ_min ^ 2)) * tailTerm := by
  intro tailTerm
  have hδ : δ ≠ 0 := (lt_of_lt_of_le hδ_min hδ_ge).ne'
  have hσ : σ ≠ 0 := (lt_of_lt_of_le hσ_min hσ_ge).ne'
  refine ⟨wp_logDetError_le hM hR hRhat hDom hP hδ hσ hr hEigHat, ?_⟩
  have hPSD_hat := posSemidef_ppUpdateMatrix hM hRhat A hP
  have hlam_hat : ∀ k, 0 ≤ lam_hat k := hEigHat.lam_nonneg hPSD_hat
  have htail_nonneg : 0 ≤ tailTerm := add_nonneg
    (mul_nonneg (Nat.cast_nonneg r) (hlam_hat ⟨r, hr⟩))
    (Finset.sum_nonneg fun i _ ↦ hlam_hat i)
  refine mul_le_mul_of_nonneg_right ?_ htail_nonneg
  have hmin_pos : 0 < 2 * σ_min ^ 2 * δ_min ^ 2 := by positivity
  have hprod_le : 2 * σ_min ^ 2 * δ_min ^ 2 ≤ 2 * σ ^ 2 * δ ^ 2 := by
    have hσ2 : σ_min ^ 2 ≤ σ ^ 2 := sq_le_sq' (by linarith) hσ_ge
    have hδ2 : δ_min ^ 2 ≤ δ ^ 2 := sq_le_sq' (by linarith) hδ_ge
    nlinarith [sq_nonneg σ_min, sq_nonneg δ]
  exact one_div_le_one_div_of_le hmin_pos hprod_le

/-- Full-rank exactness (`n ≤ r`) of `wpApproxPrecision` (`e_1 = 0` and `e_2 = 0`). -/
theorem wpApproxPrecision_exact_of_dim_le {n q : ℕ}
    {M R R_hat : Matrix (Fin n) (Fin n) ℝ}
    (hM : IsUnit M.det) (hR : IsUnit R.det) (hRhat : IsUnit R_hat.det)
    {A : Matrix (Fin q) (Fin n) ℝ} {P : Matrix (Fin q) (Fin q) ℝ}
    {δ σ : ℝ} (hδ : δ ≠ 0) (hσ : σ ≠ 0)
    {r : ℕ} (hr : n ≤ r)
    {V_hat : Matrix (Fin n) (Fin n) ℝ} {lam_hat : Fin n → ℝ}
    (hEigHat : IsDescendingEigenbasis (ppUpdateMatrix M R_hat A P) V_hat lam_hat)
    (g : Fin n → ℝ) :
    wpApproxPrecision M R R_hat δ σ r V_hat lam_hat = ppExactPrecision M R A P δ σ ∧
      ppLogDetError (ppPriorPrecision M R δ) (ppExactPrecision M R A P δ σ)
        (wpApproxPrecision M R R_hat δ σ r V_hat lam_hat) = 0 ∧
      ppMeanError M (ppExactPrecision M R A P δ σ)
        (wpApproxPrecision M R R_hat δ σ r V_hat lam_hat) g = 0 := by
  have hrem0 : wpTransferredRem M R R_hat r V_hat lam_hat = 0 := by
    rw [wpTransferredRem_def, remSpectralApprox_eq_zero_of_le hr, Matrix.mul_zero, Matrix.zero_mul]
  have heq : wpApproxPrecision M R R_hat δ σ r V_hat lam_hat = ppExactPrecision M R A P δ σ := by
    rw [wpApproxPrecision_def, ppExactPrecision_eq_factorization hM hR A P hδ hσ,
      ppUpdateMatrix_eq_wpTransferred_add_rem hM hR hRhat r hEigHat, hrem0, add_zero]
  refine ⟨heq, by rw [heq, ppLogDetError_def]; ring, ?_⟩
  rw [heq, ppMeanError_def, sub_self, Matrix.mul_zero, Matrix.zero_mulVec, dotProduct_zero,
    mul_zero]

/-- Exactness of `wpApproxPrecision` (`e_1 = 0` and `e_2 = 0`) whenever `q ≤ r` (observation-rank
exactness), even before re-orthogonalization. -/
theorem wpApproxPrecision_exact_of_obs_le {n q : ℕ}
    {M R R_hat : Matrix (Fin n) (Fin n) ℝ}
    (hM : IsUnit M.det) (hR : IsUnit R.det) (hRhat : IsUnit R_hat.det)
    {A : Matrix (Fin q) (Fin n) ℝ} {P : Matrix (Fin q) (Fin q) ℝ} (hP : P.PosSemidef)
    {δ σ : ℝ} (hδ : δ ≠ 0) (hσ : σ ≠ 0)
    {r : ℕ} (hr : q ≤ r)
    {V_hat : Matrix (Fin n) (Fin n) ℝ} {lam_hat : Fin n → ℝ}
    (hEigHat : IsDescendingEigenbasis (ppUpdateMatrix M R_hat A P) V_hat lam_hat)
    (g : Fin n → ℝ) :
    wpApproxPrecision M R R_hat δ σ r V_hat lam_hat = ppExactPrecision M R A P δ σ ∧
      ppLogDetError (ppPriorPrecision M R δ) (ppExactPrecision M R A P δ σ)
        (wpApproxPrecision M R R_hat δ σ r V_hat lam_hat) = 0 ∧
      ppMeanError M (ppExactPrecision M R A P δ σ)
        (wpApproxPrecision M R R_hat δ σ r V_hat lam_hat) g = 0 := by
  obtain ⟨htail, _, _, _⟩ := ppApproxPrecision_exact_of_obs_le hM hRhat hP hδ hσ hr hEigHat g
  have hrem0 : wpTransferredRem M R R_hat r V_hat lam_hat = 0 := by
    rw [wpTransferredRem_def, remSpectralApprox_eq_zero_of_tail_eq_zero r V_hat htail,
      Matrix.mul_zero, Matrix.zero_mul]
  have heq : wpApproxPrecision M R R_hat δ σ r V_hat lam_hat = ppExactPrecision M R A P δ σ := by
    rw [wpApproxPrecision_def, ppExactPrecision_eq_factorization hM hR A P hδ hσ,
      ppUpdateMatrix_eq_wpTransferred_add_rem hM hR hRhat r hEigHat, hrem0, add_zero]
  refine ⟨heq, by rw [heq, ppLogDetError_def]; ring, ?_⟩
  rw [heq, ppMeanError_def, sub_self, Matrix.mul_zero, Matrix.zero_mulVec, dotProduct_zero,
    mul_zero]

/-- Hyperprior-support formulation of the weakest-prior truncation error bound: for any hyperprior
measure `π_hyp` on `EuclideanSpace ℝ (Fin k)` and `θ`-indexed family `(R θ, δ θ, σ θ)` satisfying
`IsUnit (R θ).det`, `R_hatᵀ * R_hat ≤ (R θ)ᵀ * (R θ)`, `δ_min ≤ δ θ`, and `σ_min ≤ σ θ` for every
`θ ∈ π_hyp.support`, both the `θ`-specific and uniform `e_1` bounds hold across
`π_hyp.support`. -/
theorem wp_logDetError_le_on_hyperprior_support {k n q : ℕ}
    (π_hyp : MeasureTheory.Measure (EuclideanSpace ℝ (Fin k)))
    {M R_hat : Matrix (Fin n) (Fin n) ℝ} (hM : IsUnit M.det) (hRhat : IsUnit R_hat.det)
    (R : EuclideanSpace ℝ (Fin k) → Matrix (Fin n) (Fin n) ℝ)
    (δ σ : EuclideanSpace ℝ (Fin k) → ℝ)
    {δ_min σ_min : ℝ} (hδ_min : 0 < δ_min) (hσ_min : 0 < σ_min)
    (hR : ∀ θ ∈ π_hyp.support, IsUnit (R θ).det)
    (hDom : ∀ θ ∈ π_hyp.support, R_hatᵀ * R_hat ≤ (R θ)ᵀ * R θ)
    (hδ : ∀ θ ∈ π_hyp.support, δ_min ≤ δ θ)
    (hσ : ∀ θ ∈ π_hyp.support, σ_min ≤ σ θ)
    {A : Matrix (Fin q) (Fin n) ℝ} {P : Matrix (Fin q) (Fin q) ℝ} (hP : P.PosSemidef)
    {r : ℕ} (hr : r < n)
    {V_hat : Matrix (Fin n) (Fin n) ℝ} {lam_hat : Fin n → ℝ}
    (hEigHat : IsDescendingEigenbasis (ppUpdateMatrix M R_hat A P) V_hat lam_hat) :
    let tailTerm := (r : ℝ) * lam_hat ⟨r, hr⟩ +
      ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ r ≤ (i : ℕ)), lam_hat i
    ∀ θ ∈ π_hyp.support,
      ppLogDetError (ppPriorPrecision M (R θ) (δ θ)) (ppExactPrecision M (R θ) A P (δ θ) (σ θ))
          (wpApproxPrecision M (R θ) R_hat (δ θ) (σ θ) r V_hat lam_hat) ≤
        (1 / (2 * (σ θ) ^ 2 * (δ θ) ^ 2)) * tailTerm ∧
        (1 / (2 * (σ θ) ^ 2 * (δ θ) ^ 2)) * tailTerm ≤
          (1 / (2 * σ_min ^ 2 * δ_min ^ 2)) * tailTerm :=
  fun θ hθ ↦ wp_logDetError_le_uniform hM (hR θ hθ) hRhat (hDom θ hθ) hP
    hδ_min (hδ θ hθ) hσ_min (hσ θ hθ) hr hEigHat

/-! ### Discretized Matérn Gaussian Random Field Reference Prior -/

/-- Finite-element Matérn prior precision matrix
`Q_pr(γ, δ) = δ^2 • M⁻¹ * (M + γ • L) * M⁻¹ * (M + γ • L)`. -/
noncomputable def maternPriorPrecision {n : ℕ} (M L : Matrix (Fin n) (Fin n) ℝ) (γ δ : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  (δ ^ 2) • (M⁻¹ * (M + γ • L) * M⁻¹ * (M + γ • L))

/-- Explicit definition of `maternPriorPrecision`. -/
theorem maternPriorPrecision_def {n : ℕ} (M L : Matrix (Fin n) (Fin n) ℝ) (γ δ : ℝ) :
    maternPriorPrecision M L γ δ =
      (δ ^ 2) • (M⁻¹ * (M + γ • L) * M⁻¹ * (M + γ • L)) := by rfl

/-- Gram matrix `R(γ)ᵀ * R(γ) = M + (2 * γ) • L + γ^2 • (L * M⁻¹ * L)` of the discretized Matérn
prior factor. -/
noncomputable def maternPriorFactorGram {n : ℕ} (M L : Matrix (Fin n) (Fin n) ℝ) (γ : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  M + (2 * γ) • L + (γ ^ 2) • (L * M⁻¹ * L)

/-- Explicit definition of `maternPriorFactorGram`. -/
theorem maternPriorFactorGram_def {n : ℕ} (M L : Matrix (Fin n) (Fin n) ℝ) (γ : ℝ) :
    maternPriorFactorGram M L γ = M + (2 * γ) • L + (γ ^ 2) • (L * M⁻¹ * L) := by rfl

/-- Exact finite-element algebraic identity
`maternPriorPrecision M L γ δ = δ^2 • (M⁻¹ * maternPriorFactorGram M L γ)` when `M` is
nonsingular. -/
theorem maternPriorPrecision_eq_gram {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : IsUnit M.det)
    (L : Matrix (Fin n) (Fin n) ℝ) (γ δ : ℝ) :
    maternPriorPrecision M L γ δ = (δ ^ 2) • (M⁻¹ * maternPriorFactorGram M L γ) := by
  rw [maternPriorPrecision_def, maternPriorFactorGram_def]
  congr 1
  have hexpand : (M + γ • L) * M⁻¹ * (M + γ • L) =
      M + (2 * γ) • L + (γ ^ 2) • (L * M⁻¹ * L) := by
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul]
    have hMM : M * M⁻¹ * M = M := by rw [Matrix.mul_nonsing_inv M hM, Matrix.one_mul]
    have hM1 : M * M⁻¹ * (γ • L) = γ • L := by rw [Matrix.mul_nonsing_inv M hM, Matrix.one_mul]
    have hM2 : (γ • L) * M⁻¹ * M = γ • L := by
      rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul M hM, Matrix.mul_one]
    have hLL : (γ • L) * M⁻¹ * (γ • L) = (γ ^ 2) • (L * M⁻¹ * L) := by
      calc
        (γ • L) * M⁻¹ * (γ • L) = (γ • (L * M⁻¹)) * (γ • L) := by rw [Matrix.smul_mul]
        _ = γ • ((L * M⁻¹) * (γ • L)) := Matrix.smul_mul _ _ _
        _ = (γ * γ) • (L * M⁻¹ * L) := by rw [Matrix.mul_smul, smul_smul]
        _ = (γ ^ 2) • (L * M⁻¹ * L) := by rw [sq]
    rw [hMM, hM1, hM2, hLL]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  calc
    M⁻¹ * (M + γ • L) * M⁻¹ * (M + γ • L)
      = M⁻¹ * ((M + γ • L) * M⁻¹ * (M + γ • L)) := by simp [Matrix.mul_assoc]
    _ = M⁻¹ * (M + (2 * γ) • L + (γ ^ 2) • (L * M⁻¹ * L)) := by rw [hexpand]

/-- Explicit square-root factor `R(γ) = (CFC.sqrt M)⁻¹ * (M + γ • L)` realizing
`R(γ)ᵀ * R(γ) = maternPriorFactorGram M L γ` and
`ppPriorPrecision M (R(γ)) δ = maternPriorPrecision M L γ δ` for symmetric positive-definite `M`
and symmetric `L`. -/
noncomputable def maternPriorFactor {n : ℕ} (M L : Matrix (Fin n) (Fin n) ℝ) (γ : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  (CFC.sqrt M)⁻¹ * (M + γ • L)

/-- Explicit definition of `maternPriorFactor`. -/
theorem maternPriorFactor_def {n : ℕ} (M L : Matrix (Fin n) (Fin n) ℝ) (γ : ℝ) :
    maternPriorFactor M L γ = (CFC.sqrt M)⁻¹ * (M + γ • L) := by rfl

private theorem sqrt_posDef_props {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef) :
    (CFC.sqrt M)ᵀ = CFC.sqrt M ∧ CFC.sqrt M * CFC.sqrt M = M ∧
      IsUnit M.det ∧ IsUnit (CFC.sqrt M).det := by
  let S := CFC.sqrt M
  have hS_psd : S.PosSemidef := Matrix.LE.le.posSemidef (CFC.sqrt_nonneg M)
  have hS_tr : Sᵀ = S := by
    simpa [conjTranspose_eq_transpose_of_trivial] using hS_psd.isHermitian.eq
  have hS_sq : S * S = M := CFC.sqrt_mul_sqrt_self M hM.posSemidef.nonneg
  have hM_unit : IsUnit M.det := isUnit_iff_isUnit_det _ |>.mp hM.isUnit
  have hS_unit : IsUnit S.det := by
    have hd : S.det * S.det = M.det := by rw [← Matrix.det_mul, hS_sq]
    have hSu : IsUnit (S.det * S.det) := by rwa [hd]
    exact isUnit_of_mul_isUnit_left hSu
  exact ⟨hS_tr, hS_sq, hM_unit, hS_unit⟩

/-- Nonsingularity of `maternPriorFactor M L γ` whenever `M` is symmetric positive definite, `L` is
symmetric positive semidefinite, and `0 ≤ γ`. -/
theorem isUnit_det_maternPriorFactor {n : ℕ} {M L : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosDef) (hL : L.PosSemidef) {γ : ℝ} (hγ : 0 ≤ γ) :
    IsUnit (maternPriorFactor M L γ).det := by
  obtain ⟨_, _, _, hS_unit⟩ := sqrt_posDef_props hM
  have hML_pos : (M + γ • L).PosDef := hM.add_posSemidef (hL.smul hγ)
  have hML_unit : IsUnit (M + γ • L).det := isUnit_iff_ne_zero.mpr hML_pos.det_pos.ne'
  rw [maternPriorFactor_def, Matrix.det_mul]
  exact ((CFC.sqrt M).isUnit_nonsing_inv_det hS_unit).mul hML_unit

/-- Verification that `(maternPriorFactor M L γ)ᵀ * maternPriorFactor M L γ` equals
`maternPriorFactorGram M L γ` and `ppPriorPrecision M (maternPriorFactor M L γ) δ` equals
`maternPriorPrecision M L γ δ` whenever `M` is symmetric positive definite and `L` is symmetric. -/
theorem maternPriorFactor_gram_and_precision {n : ℕ} {M L : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosDef) (hL : L.IsHermitian) (γ δ : ℝ) :
    (maternPriorFactor M L γ)ᵀ * maternPriorFactor M L γ = maternPriorFactorGram M L γ ∧
      ppPriorPrecision M (maternPriorFactor M L γ) δ = maternPriorPrecision M L γ δ := by
  let S := CFC.sqrt M
  obtain ⟨hS_tr, hS_sq, hM_unit, hS_unit⟩ := sqrt_posDef_props hM
  have hSinv_sq : S⁻¹ * S⁻¹ = M⁻¹ := by
    refine (Matrix.inv_eq_right_inv ?_).symm
    calc
      M * (S⁻¹ * S⁻¹) = (S * S) * (S⁻¹ * S⁻¹) := by rw [hS_sq]
      _ = S * (S * S⁻¹) * S⁻¹ := by simp [Matrix.mul_assoc]
      _ = 1 := by
          rw [Matrix.mul_nonsing_inv S hS_unit, Matrix.mul_one, Matrix.mul_nonsing_inv S hS_unit]
  have hSinv_tr : (S⁻¹)ᵀ = S⁻¹ := by rw [Matrix.transpose_nonsing_inv, hS_tr]
  have hMt : Mᵀ = M := by simpa [conjTranspose_eq_transpose_of_trivial] using hM.isHermitian.eq
  have hLt : Lᵀ = L := by simpa [conjTranspose_eq_transpose_of_trivial] using hL.eq
  have hgram : (maternPriorFactor M L γ)ᵀ * maternPriorFactor M L γ =
      maternPriorFactorGram M L γ := by
    rw [maternPriorFactor_def]
    change (S⁻¹ * (M + γ • L))ᵀ * (S⁻¹ * (M + γ • L)) = maternPriorFactorGram M L γ
    rw [Matrix.transpose_mul, Matrix.transpose_add, Matrix.transpose_smul, hMt, hLt, hSinv_tr]
    have hassoc : (M + γ • L) * S⁻¹ * (S⁻¹ * (M + γ • L)) =
        (M + γ • L) * M⁻¹ * (M + γ • L) := by
      calc
        (M + γ • L) * S⁻¹ * (S⁻¹ * (M + γ • L))
          = (M + γ • L) * (S⁻¹ * S⁻¹) * (M + γ • L) := by simp [Matrix.mul_assoc]
        _ = (M + γ • L) * M⁻¹ * (M + γ • L) := by rw [hSinv_sq]
    rw [hassoc]
    have h1 := maternPriorPrecision_eq_gram hM_unit L γ 1
    rw [maternPriorPrecision_def, one_pow, one_smul, one_smul] at h1
    have hinj := congrArg (fun X ↦ M * X) h1
    simpa only [← Matrix.mul_assoc, Matrix.mul_nonsing_inv M hM_unit, Matrix.one_mul] using hinj
  refine ⟨hgram, ?_⟩
  rw [ppPriorPrecision_def, Matrix.mul_assoc M⁻¹, hgram,
    maternPriorPrecision_eq_gram hM_unit L γ δ]

/-- **Matérn Reference-Prior Loewner Domination**: for any symmetric positive-definite mass matrix
`M` (`M.PosDef`), symmetric positive-semidefinite stiffness matrix `L` (`L.PosSemidef`), and
correlation-length parameters `0 ≤ γ_min ≤ γ`, the discretized Matérn prior factors satisfy
`maternPriorFactorGram M L γ_min ≤ maternPriorFactorGram M L γ` (i.e. `R_hatᵀ * R_hat ≤ Rᵀ * R`). -/
theorem maternPriorFactorGram_mono {n : ℕ} {M L : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosDef) (hL : L.PosSemidef) {γ_min γ : ℝ}
    (hγ_min : 0 ≤ γ_min) (hγ : γ_min ≤ γ) :
    maternPriorFactorGram M L γ_min ≤ maternPriorFactorGram M L γ := by
  rw [Matrix.le_iff, maternPriorFactorGram_def, maternPriorFactorGram_def]
  have hdiff : (M + (2 * γ) • L + (γ ^ 2) • (L * M⁻¹ * L)) -
      (M + (2 * γ_min) • L + (γ_min ^ 2) • (L * M⁻¹ * L)) =
      (2 * (γ - γ_min)) • L + (γ ^ 2 - γ_min ^ 2) • (L * M⁻¹ * L) := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [hdiff]
  have hL_term : ((2 * (γ - γ_min)) • L).PosSemidef := hL.smul (by linarith)
  have hLML_psd : (L * M⁻¹ * L).PosSemidef := by
    have hMinv_psd : M⁻¹.PosSemidef := hM.inv.posSemidef
    have hLt : Lᴴ = L := hL.isHermitian.eq
    have hcong := hMinv_psd.mul_mul_conjTranspose_same L
    rwa [hLt] at hcong
  have hsq_nonneg : 0 ≤ γ ^ 2 - γ_min ^ 2 := by nlinarith
  exact hL_term.add (hLML_psd.smul hsq_nonneg)

/-- End-to-end Matérn weakest-prior error bound on the hyperprior support `π_hyp.support`:
combining `maternPriorFactorGram_mono` and `wp_logDetError_le_on_hyperprior_support` yields uniform
`e_1` control over `π_hyp.support` with reference factor `maternPriorFactor M L γ_min`. -/
theorem matern_wp_logDetError_le_on_hyperprior_support {k n q : ℕ}
    (π_hyp : MeasureTheory.Measure (EuclideanSpace ℝ (Fin k)))
    {M L : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef) (hL : L.PosSemidef)
    (γ δ σ : EuclideanSpace ℝ (Fin k) → ℝ)
    {γ_min δ_min σ_min : ℝ} (hγ_min : 0 ≤ γ_min) (hδ_min : 0 < δ_min) (hσ_min : 0 < σ_min)
    (hγ : ∀ θ ∈ π_hyp.support, γ_min ≤ γ θ)
    (hδ : ∀ θ ∈ π_hyp.support, δ_min ≤ δ θ)
    (hσ : ∀ θ ∈ π_hyp.support, σ_min ≤ σ θ)
    {A : Matrix (Fin q) (Fin n) ℝ} {P : Matrix (Fin q) (Fin q) ℝ} (hP : P.PosSemidef)
    {r : ℕ} (hr : r < n)
    {V_hat : Matrix (Fin n) (Fin n) ℝ} {lam_hat : Fin n → ℝ}
    (hEigHat : IsDescendingEigenbasis
      (ppUpdateMatrix M (maternPriorFactor M L γ_min) A P) V_hat lam_hat) :
    let R_hat := maternPriorFactor M L γ_min
    let R := fun θ ↦ maternPriorFactor M L (γ θ)
    let tailTerm := (r : ℝ) * lam_hat ⟨r, hr⟩ +
      ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ r ≤ (i : ℕ)), lam_hat i
    ∀ θ ∈ π_hyp.support,
      (R_hatᵀ * R_hat ≤ (R θ)ᵀ * R θ) ∧
      ppLogDetError (maternPriorPrecision M L (γ θ) (δ θ))
          (ppExactPrecision M (R θ) A P (δ θ) (σ θ))
          (wpApproxPrecision M (R θ) R_hat (δ θ) (σ θ) r V_hat lam_hat) ≤
        (1 / (2 * (σ θ) ^ 2 * (δ θ) ^ 2)) * tailTerm ∧
      (1 / (2 * (σ θ) ^ 2 * (δ θ) ^ 2)) * tailTerm ≤
        (1 / (2 * σ_min ^ 2 * δ_min ^ 2)) * tailTerm := by
  intro R_hat R tailTerm θ hθ
  have hM_unit : IsUnit M.det := isUnit_iff_ne_zero.mpr hM.det_pos.ne'
  have hRhat_unit : IsUnit R_hat.det := isUnit_det_maternPriorFactor hM hL hγ_min
  have hR_unit : IsUnit (R θ).det :=
    isUnit_det_maternPriorFactor hM hL (hγ_min.trans (hγ θ hθ))
  have hGramHat := (maternPriorFactor_gram_and_precision hM hL.isHermitian γ_min 1).1
  have hGramθ := (maternPriorFactor_gram_and_precision hM hL.isHermitian (γ θ) (δ θ))
  have hDom : R_hatᵀ * R_hat ≤ (R θ)ᵀ * R θ := by
    rw [hGramHat, hGramθ.1]
    exact maternPriorFactorGram_mono hM hL hγ_min (hγ θ hθ)
  refine ⟨hDom, ?_⟩
  rw [← hGramθ.2]
  exact wp_logDetError_le_uniform hM_unit hR_unit hRhat_unit hDom hP
    hδ_min (hδ θ hθ) hσ_min (hσ θ hθ) hr hEigHat

/-! ### Unpreconditioned Precision Update (UP) and `δ^2` Calibration -/

/-- Equivalence between the reference prior-preconditioned update with `Q_hat_pr = I`
(`R_hatᵀ * R_hat = M`) and the unpreconditioned `M`-weighted factorization
`A^♯ * P * A = W * Λ_hat * W^⋄` with `W = R_hat⁻¹ * V_hat` and `diamondAdjoint M W = Wᵀ * M`. -/
theorem up_update_eq_iff_weighted_factorization {n q : ℕ}
    {M R_hat : Matrix (Fin n) (Fin n) ℝ}
    (hM : IsUnit M.det) (hRhat : IsUnit R_hat.det) (hGram : R_hatᵀ * R_hat = M)
    (A : Matrix (Fin q) (Fin n) ℝ) (P : Matrix (Fin q) (Fin q) ℝ)
    (V_hat : Matrix (Fin n) (Fin n) ℝ) (lam_hat : Fin n → ℝ) :
    ppUpdateMatrix M R_hat A P = V_hat * Matrix.diagonal lam_hat * V_hatᵀ ↔
      precisionUpdate M A P =
        (R_hat⁻¹ * V_hat) * Matrix.diagonal lam_hat *
          diamondAdjoint M (R_hat⁻¹ * V_hat) := by
  have hMRhat : M⁻¹ * R_hatᵀ = R_hat⁻¹ := by
    refine (Matrix.inv_eq_left_inv (A := R_hat) ?_).symm
    calc
      (M⁻¹ * R_hatᵀ) * R_hat = M⁻¹ * (R_hatᵀ * R_hat) := by simp [Matrix.mul_assoc]
      _ = M⁻¹ * M := by rw [hGram]
      _ = 1 := Matrix.nonsing_inv_mul M hM
  have hMRhat_inv : (M⁻¹ * R_hatᵀ)⁻¹ = R_hat := by
    rw [hMRhat]
    exact Matrix.inv_eq_left_inv (A := R_hat⁻¹) (Matrix.mul_nonsing_inv R_hat hRhat)
  have hWdiamond : diamondAdjoint M (R_hat⁻¹ * V_hat) = V_hatᵀ * R_hat := by
    rw [diamondAdjoint_def, Matrix.transpose_mul, ← hGram]
    calc
      V_hatᵀ * (R_hat⁻¹)ᵀ * (R_hatᵀ * R_hat)
        = V_hatᵀ * ((R_hat * R_hat⁻¹)ᵀ * R_hat) := by
          rw [Matrix.transpose_mul]; simp [Matrix.mul_assoc]
      _ = V_hatᵀ * R_hat := by
          rw [Matrix.mul_nonsing_inv _ hRhat, Matrix.transpose_one, Matrix.one_mul]
  rw [ppUpdateMatrix_def, precisionUpdate_def, sharpAdjoint_def, hMRhat_inv, hWdiamond]
  constructor
  · intro h
    calc
      M⁻¹ * Aᵀ * P * A
        = R_hat⁻¹ * (R_hat * (M⁻¹ * Aᵀ * P * A) * R_hat⁻¹) * R_hat := by
          calc
            M⁻¹ * Aᵀ * P * A = (R_hat⁻¹ * R_hat) * (M⁻¹ * Aᵀ * P * A) * (R_hat⁻¹ * R_hat) := by
              rw [Matrix.nonsing_inv_mul _ hRhat, Matrix.one_mul, Matrix.mul_one]
            _ = R_hat⁻¹ * (R_hat * (M⁻¹ * Aᵀ * P * A) * R_hat⁻¹) * R_hat := by
              simp [Matrix.mul_assoc]
      _ = (R_hat⁻¹ * V_hat) * Matrix.diagonal lam_hat * (V_hatᵀ * R_hat) := by
          rw [h]; simp [Matrix.mul_assoc]
  · intro h
    have h' : M⁻¹ * Aᵀ * P * A =
        R_hat⁻¹ * (V_hat * Matrix.diagonal lam_hat * V_hatᵀ) * R_hat := by
      simpa [Matrix.mul_assoc] using h
    calc
      R_hat * (M⁻¹ * Aᵀ * P * A) * R_hat⁻¹
        = (R_hat * R_hat⁻¹) * (V_hat * Matrix.diagonal lam_hat * V_hatᵀ) *
            (R_hat * R_hat⁻¹) := by rw [h']; simp [Matrix.mul_assoc]
      _ = V_hat * Matrix.diagonal lam_hat * V_hatᵀ := by
          rw [Matrix.mul_nonsing_inv _ hRhat, Matrix.one_mul, Matrix.mul_one]

/-- `M`-weighted orthonormality `W^⋄ * W = 1` of the unpreconditioned basis `W = R_hat⁻¹ * V_hat`
when `R_hatᵀ * R_hat = M` and `V_hatᵀ * V_hat = 1`. -/
theorem diamondAdjoint_mul_self_of_up {n : ℕ}
    {M R_hat V_hat : Matrix (Fin n) (Fin n) ℝ}
    (hRhat : IsUnit R_hat.det) (hGram : R_hatᵀ * R_hat = M) (hVhat : V_hatᵀ * V_hat = 1) :
    diamondAdjoint M (R_hat⁻¹ * V_hat) * (R_hat⁻¹ * V_hat) = 1 := by
  rw [diamondAdjoint_def, Matrix.transpose_mul, ← hGram]
  calc
    V_hatᵀ * (R_hat⁻¹)ᵀ * (R_hatᵀ * R_hat) * (R_hat⁻¹ * V_hat)
      = V_hatᵀ * ((R_hat * R_hat⁻¹)ᵀ * (R_hat * R_hat⁻¹)) * V_hat := by
        rw [Matrix.transpose_mul]; simp [Matrix.mul_assoc]
    _ = 1 := by
        rw [Matrix.mul_nonsing_inv _ hRhat, Matrix.transpose_one, Matrix.one_mul,
          Matrix.mul_one, hVhat]

/-- Positive definiteness of the whitened prior matrix `(CFC.sqrt M)⁻¹ * K * (CFC.sqrt M)⁻¹` when
`M` and `K` are symmetric positive definite. -/
theorem posDef_sqrt_inv_conj {n : ℕ} {M K : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosDef) (hK : K.PosDef) :
    ((CFC.sqrt M)⁻¹ * K * (CFC.sqrt M)⁻¹).PosDef := by
  let S := CFC.sqrt M
  obtain ⟨hS_tr, _, _, hS_unit⟩ := sqrt_posDef_props hM
  have hSinv_unit : IsUnit S⁻¹ :=
    (isUnit_iff_isUnit_det _).mpr (S.isUnit_nonsing_inv_det hS_unit)
  have hSinv_star : star S⁻¹ = S⁻¹ := by
    rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial, Matrix.transpose_nonsing_inv,
      hS_tr]
  have hpos := (hSinv_unit.posDef_star_left_conjugate_iff (x := K)).mpr hK
  rwa [hSinv_star] at hpos

/-- Unpreconditioned `δ^2` calibration: for any symmetric positive-definite mass matrix `M`
(`M.PosDef`), symmetric positive-definite unscaled prior matrix `K` (`K.PosDef`) representing
`Q_pr = M⁻¹ * K`, and reference factor `R_hat` with `R_hatᵀ * R_hat = M`, setting `δ = √λ_min`
where `λ_min` is the smallest generalized eigenvalue of `Q_pr` (the smallest eigenvalue of
`M^{-1/2} * K * M^{-1/2}`) and factoring `Q_pr = δ^2 • ((M⁻¹ * Rᵀ) * R)` with
`R = δ⁻¹ • CFC.sqrt K` yields `0 < δ` and satisfies the domination condition
`R_hatᵀ * R_hat = M ≤ Rᵀ * R`. -/
theorem up_calibrated_delta_domination {n : ℕ} (hn : 0 < n)
    {M K R_hat : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosDef) (hK : K.PosDef) (hGram : R_hatᵀ * R_hat = M) :
    let hG_pos := posDef_sqrt_inv_conj hM hK
    let lam_min := sortedEigenvalues hG_pos.isHermitian ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
    let δ := Real.sqrt lam_min
    let R := δ⁻¹ • CFC.sqrt K
    0 < δ ∧ ppPriorPrecision M R δ = M⁻¹ * K ∧ R_hatᵀ * R_hat ≤ Rᵀ * R := by
  intro hG_pos lam_min δ R
  let S := CFC.sqrt M
  let G := S⁻¹ * K * S⁻¹
  obtain ⟨hS_tr, hS_sq, _, hS_unit⟩ := sqrt_posDef_props hM
  have hlam_min_pos : 0 < lam_min := sortedEigenvalues_pos hG_pos _
  have hδ_pos : 0 < δ := Real.sqrt_pos.mpr hlam_min_pos
  have hδ_sq : δ ^ 2 = lam_min := Real.sq_sqrt hlam_min_pos.le
  obtain ⟨hKsqrt_tr, hKsqrt_sq, _, _⟩ := sqrt_posDef_props hK
  have hRtR : Rᵀ * R = lam_min⁻¹ • K := by
    dsimp only [R]
    rw [Matrix.transpose_smul, hKsqrt_tr, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hKsqrt_sq]
    have hinv_sq : δ⁻¹ * δ⁻¹ = lam_min⁻¹ := by rw [← mul_inv, ← sq, hδ_sq]
    rw [hinv_sq]
  refine ⟨hδ_pos, ?_, ?_⟩
  · rw [ppPriorPrecision_def, Matrix.mul_assoc M⁻¹, hRtR, Matrix.mul_smul, smul_smul, hδ_sq,
      mul_inv_cancel₀ hlam_min_pos.ne', one_smul]
  · rw [hGram, hRtR]
    have hG_ge : lam_min • (1 : Matrix (Fin n) (Fin n) ℝ) ≤ G := by
      have hcanon := isDescendingEigenbasis_canonical hG_pos.isHermitian
      let Vc := canonicalEigenbasisMatrix hG_pos.isHermitian
      let lamc := sortedEigenvalues hG_pos.isHermitian
      have h1 : lam_min • (1 : Matrix (Fin n) (Fin n) ℝ) =
          Vc * Matrix.diagonal (fun _ ↦ lam_min) * Vcᵀ := by
        calc
          lam_min • (1 : Matrix (Fin n) (Fin n) ℝ)
            = (lam_min • (Vc * Matrix.diagonal (fun _ ↦ (1 : ℝ)))) * Vcᵀ := by
              rw [Matrix.diagonal_one, Matrix.mul_one, Matrix.smul_mul,
                mul_transpose_self_of_transpose_mul_self hcanon.orthogonal]
          _ = (Vc * (lam_min • Matrix.diagonal (fun _ ↦ (1 : ℝ)))) * Vcᵀ := by
              rw [Matrix.mul_smul]
          _ = Vc * Matrix.diagonal (fun _ ↦ lam_min) * Vcᵀ := by
              congr 2; ext i j; simp [Matrix.diagonal]
      have hspec : G = Vc * Matrix.diagonal lamc * Vcᵀ := hcanon.eq_spectral
      have hdiff : G - lam_min • (1 : Matrix (Fin n) (Fin n) ℝ) =
          Vc * Matrix.diagonal (fun i ↦ lamc i - lam_min) * Vcᵀ := by
        rw [hspec, h1, ← Matrix.sub_mul, ← Matrix.mul_sub]
        congr 2; ext i j; by_cases hij : i = j <;> simp [Matrix.diagonal, hij]
      rw [Matrix.le_iff, hdiff, ← conjTranspose_eq_transpose_of_trivial]
      refine (Matrix.PosSemidef.diagonal fun i ↦ ?_).mul_mul_conjTranspose_same Vc
      change 0 ≤ lamc i - lam_min
      rw [sub_nonneg]
      have hlast : i ≤ ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ :=
        Fin.le_def.mpr (Nat.le_sub_one_of_lt i.2)
      exact sortedEigenvalues_antitone hG_pos.isHermitian hlast
    have hK_ge : lam_min • M ≤ K := by
      rw [Matrix.le_iff]
      have hSG : S * (G - lam_min • 1) * Sᵀ = K - lam_min • M := by
        dsimp only [G]
        rw [hS_tr, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
          Matrix.mul_one, hS_sq]
        have hSKS : S * (S⁻¹ * K * S⁻¹) * S = K := by
          calc
            S * (S⁻¹ * K * S⁻¹) * S = (S * S⁻¹) * K * (S⁻¹ * S) := by simp [Matrix.mul_assoc]
            _ = K := by
              rw [Matrix.mul_nonsing_inv S hS_unit, Matrix.nonsing_inv_mul S hS_unit,
                Matrix.one_mul, Matrix.mul_one]
        rw [hSKS]
      rw [← hSG, ← conjTranspose_eq_transpose_of_trivial]
      exact (Matrix.le_iff.mp hG_ge).mul_mul_conjTranspose_same S
    rw [Matrix.le_iff]
    have hscale : lam_min⁻¹ • K - M = lam_min⁻¹ • (K - lam_min • M) := by
      rw [smul_sub, smul_smul, inv_mul_cancel₀ hlam_min_pos.ne', one_smul]
    rw [hscale]
    exact (Matrix.le_iff.mp hK_ge).smul (inv_nonneg.mpr hlam_min_pos.le)

/-! ### Computational Complexity Comparison -/

/-- Forward and adjoint PDE operator applications (`A, A^♯` applies) for `N` hyperparameter
evaluations in the prior-preconditioned (PP) method with rank `r`, oversampling fraction `p`, and
`ℓ` CG iterations. -/
def ppForwardAdjointApplies (N : ℝ) (p : ℝ) (r : ℝ) (ℓ : ℝ) : ℝ :=
  N * (2 * (1 + p) * r + 2 * ℓ) + 1

/-- Explicit definition of `ppForwardAdjointApplies`. -/
@[simp, grind =]
theorem ppForwardAdjointApplies_def (N p r ℓ : ℝ) :
    ppForwardAdjointApplies N p r ℓ = N * (2 * (1 + p) * r + 2 * ℓ) + 1 := by rfl

/-- Forward and adjoint PDE operator applications (`A, A^♯` applies) for `N` hyperparameter
evaluations in the weakest-prior (WP) method with rank `r_hat`, oversampling fraction `p`, and `ℓ`
CG iterations. -/
def wpForwardAdjointApplies (N : ℝ) (p : ℝ) (r_hat : ℝ) (ℓ : ℝ) : ℝ :=
  2 * N * ℓ + 2 * (1 + p) * r_hat + 1

/-- Explicit definition of `wpForwardAdjointApplies`. -/
@[simp, grind =]
theorem wpForwardAdjointApplies_def (N p r_hat ℓ : ℝ) :
    wpForwardAdjointApplies N p r_hat ℓ = 2 * N * ℓ + 2 * (1 + p) * r_hat + 1 := by rfl

/-- Forward and adjoint PDE operator applications (`A, A^♯` applies) for `N` hyperparameter
evaluations in the unpreconditioned (UP) method with rank `r_bar`, oversampling fraction `p`, and
`ℓ` CG iterations. -/
def upForwardAdjointApplies (N : ℝ) (p : ℝ) (r_bar : ℝ) (ℓ : ℝ) : ℝ :=
  2 * N * ℓ + 2 * (1 + p) * r_bar + 1

/-- Explicit definition of `upForwardAdjointApplies`. -/
@[simp, grind =]
theorem upForwardAdjointApplies_def (N p r_bar ℓ : ℝ) :
    upForwardAdjointApplies N p r_bar ℓ = 2 * N * ℓ + 2 * (1 + p) * r_bar + 1 := by rfl

/-- Prior precision linear solves (`Q_pr` solves) for the PP method. -/
def ppPriorSolves (N p r ℓ : ℝ) : ℝ := N * ((1 + p) * r + ℓ)

/-- Explicit definition of `ppPriorSolves`. -/
@[simp, grind =]
theorem ppPriorSolves_def (N p r ℓ : ℝ) :
    ppPriorSolves N p r ℓ = N * ((1 + p) * r + ℓ) := by rfl

/-- Prior precision linear solves (`Q_pr` solves) for the WP method. -/
def wpPriorSolves (N p r_hat ℓ : ℝ) : ℝ := N * (r_hat + ℓ) + (1 + p) * r_hat

/-- Explicit definition of `wpPriorSolves`. -/
@[simp, grind =]
theorem wpPriorSolves_def (N p r_hat ℓ : ℝ) :
    wpPriorSolves N p r_hat ℓ = N * (r_hat + ℓ) + (1 + p) * r_hat := by rfl

/-- Prior precision linear solves (`Q_pr` solves) for the UP method. -/
def upPriorSolves (N r_bar ℓ : ℝ) : ℝ := N * (r_bar + ℓ)

/-- Explicit definition of `upPriorSolves`. -/
@[simp, grind =]
theorem upPriorSolves_def (N r_bar ℓ : ℝ) :
    upPriorSolves N r_bar ℓ = N * (r_bar + ℓ) := by rfl

/-- Prior precision matrix-vector applications (`Q_pr` applies) for the PP method. -/
def ppPriorApplies (N p r ℓ : ℝ) : ℝ := N * (3 * (1 + p) * r + ℓ + 1)

/-- Explicit definition of `ppPriorApplies`. -/
@[simp, grind =]
theorem ppPriorApplies_def (N p r ℓ : ℝ) :
    ppPriorApplies N p r ℓ = N * (3 * (1 + p) * r + ℓ + 1) := by rfl

/-- Prior precision matrix-vector applications (`Q_pr` applies) for the WP method. -/
def wpPriorApplies (N p r_hat ℓ : ℝ) : ℝ :=
  N * ((4 + 3 * p) * r_hat + ℓ + 1) + 3 * (1 + p) * r_hat

/-- Explicit definition of `wpPriorApplies`. -/
@[simp, grind =]
theorem wpPriorApplies_def (N p r_hat ℓ : ℝ) :
    wpPriorApplies N p r_hat ℓ = N * ((4 + 3 * p) * r_hat + ℓ + 1) + 3 * (1 + p) * r_hat := by rfl

/-- Prior precision matrix-vector applications (`Q_pr` applies) for the UP method. -/
def upPriorApplies (N p r_bar ℓ : ℝ) : ℝ := N * (3 * (1 + p) * r_bar + ℓ + 1)

/-- Explicit definition of `upPriorApplies`. -/
@[simp, grind =]
theorem upPriorApplies_def (N p r_bar ℓ : ℝ) :
    upPriorApplies N p r_bar ℓ = N * (3 * (1 + p) * r_bar + ℓ + 1) := by rfl

/-- Complete `N`-independence of forward and adjoint PDE solves (`A, A^♯` applies) in WP and UP
when no CG iterations are required (`ℓ = 0`). -/
theorem wp_up_forwardAdjointApplies_zero_cg_indep_N (N₁ N₂ p r_hat r_bar : ℝ) :
    wpForwardAdjointApplies N₁ p r_hat 0 = 2 * (1 + p) * r_hat + 1 ∧
      wpForwardAdjointApplies N₁ p r_hat 0 = wpForwardAdjointApplies N₂ p r_hat 0 ∧
      upForwardAdjointApplies N₁ p r_bar 0 = 2 * (1 + p) * r_bar + 1 ∧
      upForwardAdjointApplies N₁ p r_bar 0 = upForwardAdjointApplies N₂ p r_bar 0 := by
  simp [wpForwardAdjointApplies, upForwardAdjointApplies]

/-- Exact forward/adjoint PDE solve savings of WP over PP:
`ppForwardAdjointApplies N p r ℓ - wpForwardAdjointApplies N p r_hat ℓ =
  2 * (1 + p) * (N * r - r_hat)`. -/
theorem pp_sub_wp_forwardAdjointApplies (N p r r_hat ℓ : ℝ) :
    ppForwardAdjointApplies N p r ℓ - wpForwardAdjointApplies N p r_hat ℓ =
      2 * (1 + p) * (N * r - r_hat) := by
  simp only [ppForwardAdjointApplies_def, wpForwardAdjointApplies_def]
  ring

/-- Strictly fewer forward/adjoint PDE solves in WP than in PP whenever `0 < 1 + p` and
`r_hat < N * r`. -/
theorem wpForwardAdjointApplies_lt_pp {N p r r_hat ℓ : ℝ}
    (hp : 0 < 1 + p) (hN : r_hat < N * r) :
    wpForwardAdjointApplies N p r_hat ℓ < ppForwardAdjointApplies N p r ℓ := by
  have hdiff := pp_sub_wp_forwardAdjointApplies N p r r_hat ℓ
  have hpos : 0 < 2 * (1 + p) * (N * r - r_hat) :=
    mul_pos (mul_pos zero_lt_two hp) (sub_pos.mpr hN)
  linarith

/-! ### Exact Bridges to `WeightedBayesian` Precision, Adjoint, and Marginal Error Definitions -/

/-- Exact agreement between `wpTransferMatrix M R R_hat` and
`(sharpAdjoint M R)⁻¹ * sharpAdjoint M R_hat`. -/
theorem wpTransferMatrix_eq_sharpAdjoint {n : ℕ} (M R R_hat : Matrix (Fin n) (Fin n) ℝ) :
    wpTransferMatrix M R R_hat = (sharpAdjoint M R)⁻¹ * sharpAdjoint M R_hat := by
  rw [wpTransferMatrix_def, sharpAdjoint_def, sharpAdjoint_def]

/-- Exact agreement between `ppUpdateMatrix M R A P` and
`(sharpAdjoint M R)⁻¹ * precisionUpdate M A P * R⁻¹`. -/
theorem ppUpdateMatrix_eq_sharpAdjoint_precisionUpdate {n q : ℕ}
    (M R : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin q) (Fin n) ℝ)
    (P : Matrix (Fin q) (Fin q) ℝ) :
    ppUpdateMatrix M R A P = (sharpAdjoint M R)⁻¹ * precisionUpdate M A P * R⁻¹ := by
  rw [ppUpdateMatrix_def, precisionUpdate_def, sharpAdjoint_def, sharpAdjoint_def]

/-- Exact agreement between `ppExactPrecision M R A P δ σ` and
`postPrecision M (factoredPriorPrecision M δ R) A (scaledNoisePrecision σ P)`. -/
theorem ppExactPrecision_eq_postPrecision {n q : ℕ}
    (M R : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin q) (Fin n) ℝ)
    (P : Matrix (Fin q) (Fin q) ℝ) (δ σ : ℝ) :
    ppExactPrecision M R A P δ σ =
      postPrecision M (factoredPriorPrecision M δ R) A (scaledNoisePrecision σ P) := by
  rw [ppExactPrecision_def, ppPriorPrecision_eq_factoredPriorPrecision,
    postPrecision_factored_eq, factoredPriorPrecision_def, sharpAdjoint_def, sharpAdjoint_def]

/-- Exact agreement between `ppLogDetError Q_pr Q_post Q_approx` and `logDetError Q_post Q_approx`
when `Q_pr`, `Q_post`, and `Q_approx` have nonzero determinants. -/
theorem ppLogDetError_eq_logDetError {n : ℕ}
    {Q_pr Q_post Q_approx : Matrix (Fin n) (Fin n) ℝ}
    (hpr : Q_pr.det ≠ 0) (hpost : Q_post.det ≠ 0) (happrox : Q_approx.det ≠ 0) :
    ppLogDetError Q_pr Q_post Q_approx = logDetError Q_post Q_approx := by
  rw [ppLogDetError_eq_half_log_ratio hpr hpost happrox, logDetError_def]

/-- Exact agreement between `ppMeanError M Q_post Q_approx g` and
`meanQuadError M Q_post (Q_post⁻¹ *ᵥ g) Q_approx (Q_approx⁻¹ *ᵥ g)`. -/
theorem ppMeanError_eq_meanQuadError {n : ℕ}
    {M Q_post Q_approx : Matrix (Fin n) (Fin n) ℝ}
    (hMsym : M.IsHermitian) (hQpost : IsUnit Q_post.det) (hQapprox : IsUnit Q_approx.det)
    (hSymPost : (M * Q_post).IsHermitian) (hSymApprox : (M * Q_approx).IsHermitian)
    (g : Fin n → ℝ) :
    ppMeanError M Q_post Q_approx g =
      meanQuadError M Q_post (Q_post⁻¹ *ᵥ g) Q_approx (Q_approx⁻¹ *ᵥ g) := by
  rw [← ppMeanError_eq_norm_sq_diff hMsym hQpost hQapprox hSymPost hSymApprox g,
    meanQuadError_def, weightedQuadNormSq_apply, weightedQuadNormSq_apply]

end Papers.arxiv_2607_03355
