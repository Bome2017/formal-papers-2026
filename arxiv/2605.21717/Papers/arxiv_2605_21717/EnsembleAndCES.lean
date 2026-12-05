module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arne Bouillon, Oliver R. A. Dunbar,
   "Likelihood-informed dimension reduction across tempered Bayesian posteriors",
   arXiv:2605.21717 (v1), https://arxiv.org/abs/2605.21717. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_21717.Defs
public import Papers.arxiv_2605_21717.LinearGaussianModel

import TauCeti.Analysis.Matrix.MeasurableSpace
import TauCeti.Analysis.Matrix.PosSemidef.Determinant

/-!
# Ensemble Kalman Inversion, Statistical Linearization, and Calibrate–Emulate–Sample

Formalizes the ensemble-based and emulator-accelerated components of Arne Bouillon and
Oliver R. A. Dunbar, *Likelihood-informed dimension reduction across tempered Bayesian posteriors*
(`arXiv:2605.21717v1`), under standard Lean axioms:

1. **Ensemble Kalman inversion (`ex:eki`, `eq:eki`, `main.tex:148-168`)**: symmetry and positive
   semidefiniteness of `empiricalCov`, strict positive definiteness `posDef_ekiPrecond` of the
   EKI innovation covariance $C^{GG}_n + \Delta t^{-1}\Gamma$, Woodbury / Kalman gain identity
   `eki_linearGaussian_kalman_identity` matching `linearGaussianFullMean` and
   `linearGaussianFullCov`, exact linear-ensemble mean update `eki_linear_ensemble_mean_update`,
   and the pseudo-time indexing erratum `eki_pseudoTime_indexing_erratum` with repaired schedule
   `eki_pseudoTime_repaired`.
2. **Statistical linearization (`sec:tempered:gradfree`, `main.tex:371-386, 902`)**: affine
   identities `empiricalCrossCov_affine` and `statLinJacobian_exact_of_affine`, nugget
   regularization `posDef_empiricalCov_add_nugget` (and trace nugget $\mathrm{Tr}(\Gamma)/J$), and
   ridge least-squares optimality `statLinJacobian_ridge_normal_eq` and
   `statLinJacobian_ridge_minimizer`.
3. **Noisy function evaluations (`main.tex:664`)**: exact second-moment shift
   `noisyKernelExpectation_eq` under zero-mean Gaussian evaluation noise $\eta \sim \mathcal{N}(0,
   \Gamma)$, showing noise invariance at $\alpha = 0$ (`noisyKernelExpectation_zero`).
4. **Calibrate–Emulate–Sample (`sec:ces`, `main.tex:953-984`)**: emulator log-likelihood
   `cesEmulatorLogLik`, `cesEmulatorLikelihood`, reduced posterior `cesReducedPosterior`,
   deterministic-emulator reduction `cesReducedPosterior_deterministic_eq`, and unconditional
   well-posedness `isProbabilityMeasure_cesReducedPosterior` /
   `isProbabilityMeasure_cesReducedPosterior_of_loewner`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal InnerProductSpace Matrix MatrixOrder NNReal RealInnerProductSpace

namespace Papers.arxiv_2605_21717

/-! ### 1. Empirical covariances and Ensemble Kalman Inversion (`ex:eki`, `eq:eki`) -/

section EmpiricalAndEKI

private lemma sampleMean_add {E : Type*} [AddCommMonoid E] [Module ℝ E] {J : ℕ}
    (a b : Fin J → E) :
    sampleMean (fun j ↦ a j + b j) = sampleMean a + sampleMean b := by
  simp only [sampleMean_def, Finset.sum_add_distrib, smul_add]

private lemma sampleMean_sub {E : Type*} [AddCommGroup E] [Module ℝ E] {J : ℕ}
    (a b : Fin J → E) :
    sampleMean (fun j ↦ a j - b j) = sampleMean a - sampleMean b := by
  simp only [sampleMean_def, Finset.sum_sub_distrib, smul_sub]

private lemma sampleMean_linear {E F : Type*} [AddCommMonoid E] [Module ℝ E]
    [AddCommMonoid F] [Module ℝ F] (L : E →ₗ[ℝ] F) {J : ℕ} (a : Fin J → E) :
    sampleMean (fun j ↦ L (a j)) = L (sampleMean a) := by
  simp only [sampleMean_def, map_smul, map_sum]

private lemma sampleMean_const {E : Type*} [AddCommMonoid E] [Module ℝ E] {J : ℕ}
    (hJ : J ≠ 0) (c : E) :
    sampleMean (fun _ : Fin J ↦ c) = c := by
  rw [sampleMean_def, Finset.sum_const, Finset.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hJ), one_smul]

private lemma sampleMean_affine {ι κ : Type*} [Fintype ι] [DecidableEq ι] {J : ℕ}
    (hJ : J ≠ 0) (x : Fin J → EuclideanSpace ℝ ι) (A : Matrix κ ι ℝ)
    (b : EuclideanSpace ℝ κ) :
    sampleMean (fun j ↦ A.toEuclideanLin (x j) + b) =
      A.toEuclideanLin (sampleMean x) + b := by
  rw [sampleMean_add, sampleMean_linear, sampleMean_const hJ]

/-- Symmetry of the empirical covariance matrix `empiricalCov a`. -/
theorem isSymm_empiricalCov {ι : Type*} {J : ℕ} (a : Fin J → EuclideanSpace ℝ ι) :
    (empiricalCov a).IsSymm := by
  rw [empiricalCov_def, empiricalCrossCov_def, Matrix.IsSymm, Matrix.transpose_smul,
    Matrix.transpose_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  exact vecOuter_transpose _ _

/-- Positive semidefiniteness of the empirical covariance matrix `empiricalCov a`. -/
theorem posSemidef_empiricalCov {ι : Type*} [Finite ι] {J : ℕ}
    (a : Fin J → EuclideanSpace ℝ ι) :
    (empiricalCov a).PosSemidef := by
  let _ : Fintype ι := Fintype.ofFinite ι
  rw [empiricalCov_def, empiricalCrossCov_def]
  exact Matrix.PosSemidef.smul
    (Finset.sum_induction _ (fun M : Matrix ι ι ℝ ↦ M.PosSemidef) (fun _ _ ha hb ↦ ha.add hb)
      Matrix.PosSemidef.zero fun j _ ↦ posSemidef_vecOuter _)
    (inv_nonneg.mpr (Nat.cast_nonneg J))

/-- For any affine map $g_j = A x_j + b$, the empirical cross-covariance satisfies
$C^{xG} = C^{xx} A^\top$. -/
theorem empiricalCrossCov_affine {ι κ : Type*} [Fintype ι] [DecidableEq ι] {J : ℕ}
    (x : Fin J → EuclideanSpace ℝ ι) (g : Fin J → EuclideanSpace ℝ κ)
    (A : Matrix κ ι ℝ) (b : EuclideanSpace ℝ κ)
    (hg : ∀ j, g j = A.toEuclideanLin (x j) + b) :
    empiricalCrossCov x g = empiricalCov x * Aᵀ := by
  by_cases hJ : J = 0
  · subst hJ; simp [empiricalCrossCov_def, empiricalCov_def]
  · have hmean : sampleMean g = A.toEuclideanLin (sampleMean x) + b := by
      rw [show g = fun j ↦ A.toEuclideanLin (x j) + b from funext hg]
      exact sampleMean_affine hJ x A b
    rw [empiricalCrossCov_def, empiricalCov_def, empiricalCrossCov_def, Matrix.smul_mul,
      Matrix.sum_mul]
    refine congrArg _ (Finset.sum_congr rfl fun j _ ↦ ?_)
    have hdiff : g j - sampleMean g = A.toEuclideanLin (x j - sampleMean x) := by
      rw [hg j, hmean, map_sub]; abel
    rw [hdiff, vecOuter_mul, Matrix.transpose_transpose]

/-- For any affine map $g_j = A x_j + b$, the empirical covariance satisfies
$C^{GG} = A C^{xx} A^\top$. -/
theorem empiricalCov_affine {ι κ : Type*} [Fintype ι] [DecidableEq ι] {J : ℕ}
    (x : Fin J → EuclideanSpace ℝ ι) (g : Fin J → EuclideanSpace ℝ κ)
    (A : Matrix κ ι ℝ) (b : EuclideanSpace ℝ κ)
    (hg : ∀ j, g j = A.toEuclideanLin (x j) + b) :
    empiricalCov g = A * empiricalCov x * Aᵀ := by
  by_cases hJ : J = 0
  · subst hJ; simp [empiricalCov_def, empiricalCrossCov_def]
  · have hmean : sampleMean g = A.toEuclideanLin (sampleMean x) + b := by
      rw [show g = fun j ↦ A.toEuclideanLin (x j) + b from funext hg]
      exact sampleMean_affine hJ x A b
    rw [empiricalCov_def, empiricalCrossCov_def, empiricalCov_def, empiricalCrossCov_def,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul]
    refine congrArg _ (Finset.sum_congr rfl fun j _ ↦ ?_)
    have hdiff : g j - sampleMean g = A.toEuclideanLin (x j - sampleMean x) := by
      rw [hg j, hmean, map_sub]; abel
    rw [hdiff, mul_vecOuter, vecOuter_mul, Matrix.transpose_transpose]

/-- For positive definite observation covariance $\Gamma \succ 0$ and step size $\Delta t > 0$,
the EKI innovation covariance `empiricalCov g + Δt⁻¹ • Γ` (`eq:eki`) is positive definite and
hence nonsingular. -/
theorem posDef_ekiPrecond {κ : Type*} [Finite κ] {J : ℕ}
    (g : Fin J → EuclideanSpace ℝ κ) {Γ : Matrix κ κ ℝ} (hΓ : Γ.PosDef)
    {Δt : ℝ} (hΔt : 0 < Δt) :
    (empiricalCov g + Δt⁻¹ • Γ).PosDef := by
  let _ : Fintype κ := Fintype.ofFinite κ
  classical
  rw [add_comm]
  exact (hΓ.smul (inv_pos.mpr hΔt)).add_posSemidef (posSemidef_empiricalCov g)

/-- Woodbury / Kalman gain identity (`main.tex:159`): for $\Gamma_0 \succ 0$ and $\Gamma \succ 0$,
$\Gamma_0 A^\top (A \Gamma_0 A^\top + \Gamma)^{-1} =
(\Gamma_0^{-1} + A^\top \Gamma^{-1} A)^{-1} A^\top \Gamma^{-1}$. -/
theorem eki_linearGaussian_kalman_gain {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {Γ₀ : Matrix ι ι ℝ} (hΓ₀ : Γ₀.PosDef)
    {Γ : Matrix κ κ ℝ} (hΓ : Γ.PosDef) (A : Matrix κ ι ℝ) :
    Γ₀ * Aᵀ * (A * Γ₀ * Aᵀ + Γ)⁻¹ = (Γ₀⁻¹ + Aᵀ * Γ⁻¹ * A)⁻¹ * Aᵀ * Γ⁻¹ := by
  have hΓ₀_unit : IsUnit Γ₀.det := isUnit_iff_ne_zero.mpr hΓ₀.det_pos.ne'
  have hΓ_unit : IsUnit Γ.det := isUnit_iff_ne_zero.mpr hΓ.det_pos.ne'
  have hAGAt : (A * Γ₀ * Aᵀ).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hΓ₀.posSemidef.mul_mul_conjTranspose_same A
  have hInnov_unit : IsUnit (A * Γ₀ * Aᵀ + Γ).det :=
    isUnit_iff_ne_zero.mpr (by rw [add_comm]; exact (hΓ.add_posSemidef hAGAt).det_pos.ne')
  have hPrec_unit : IsUnit (Γ₀⁻¹ + Aᵀ * Γ⁻¹ * A).det :=
    isUnit_iff_ne_zero.mpr (posDef_linearGaussianFullPrec hΓ₀ hΓ.posSemidef A).det_pos.ne'
  have hKey : (Γ₀⁻¹ + Aᵀ * Γ⁻¹ * A) * (Γ₀ * Aᵀ) = Aᵀ * Γ⁻¹ * (A * Γ₀ * Aᵀ + Γ) := by
    rw [Matrix.add_mul, Matrix.mul_add]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Γ₀⁻¹ Γ₀ Aᵀ, Matrix.nonsing_inv_mul _ hΓ₀_unit, Matrix.one_mul,
      Matrix.nonsing_inv_mul _ hΓ_unit, Matrix.mul_one, add_comm]
  calc Γ₀ * Aᵀ * (A * Γ₀ * Aᵀ + Γ)⁻¹
      = (Γ₀⁻¹ + Aᵀ * Γ⁻¹ * A)⁻¹ * ((Γ₀⁻¹ + Aᵀ * Γ⁻¹ * A) * (Γ₀ * Aᵀ)) *
          (A * Γ₀ * Aᵀ + Γ)⁻¹ := by
        simp only [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hPrec_unit, Matrix.one_mul]
    _ = (Γ₀⁻¹ + Aᵀ * Γ⁻¹ * A)⁻¹ * Aᵀ * Γ⁻¹ *
          ((A * Γ₀ * Aᵀ + Γ) * (A * Γ₀ * Aᵀ + Γ)⁻¹) := by
        rw [hKey]; simp only [Matrix.mul_assoc]
    _ = (Γ₀⁻¹ + Aᵀ * Γ⁻¹ * A)⁻¹ * Aᵀ * Γ⁻¹ := by
        rw [Matrix.mul_nonsing_inv _ hInnov_unit, Matrix.mul_one]

/-- Exact linear-Gaussian Kalman correspondence for EKI (`main.tex:159`): for $\Gamma_0 \succ 0$
and $\Gamma \succ 0$, the Kalman gain identity yields exact agreement with both
`linearGaussianFullMean` and `linearGaussianFullCov`. -/
theorem eki_linearGaussian_kalman_identity {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {Γ₀ : Matrix ι ι ℝ} (hΓ₀ : Γ₀.PosDef)
    {Γ : Matrix κ κ ℝ} (hΓ : Γ.PosDef) (A : Matrix κ ι ℝ) (y_dag : EuclideanSpace ℝ κ) :
    Γ₀ * Aᵀ * (A * Γ₀ * Aᵀ + Γ)⁻¹ = (Γ₀⁻¹ + Aᵀ * Γ⁻¹ * A)⁻¹ * Aᵀ * Γ⁻¹ ∧
      (Γ₀ * Aᵀ * (A * Γ₀ * Aᵀ + Γ)⁻¹).toEuclideanLin y_dag =
        linearGaussianFullMean Γ₀ Γ A y_dag ∧
      Γ₀ - (Γ₀ * Aᵀ * (A * Γ₀ * Aᵀ + Γ)⁻¹) * (A * Γ₀) =
        linearGaussianFullCov Γ₀ Γ A := by
  have hgain := eki_linearGaussian_kalman_gain hΓ₀ hΓ A
  refine ⟨hgain, ?_, ?_⟩
  · rw [hgain, linearGaussianFullMean_def, linearGaussianFullCov_def]
  · rw [hgain, linearGaussianFullCov_def]
    have hΓ₀_unit : IsUnit Γ₀.det := isUnit_iff_ne_zero.mpr hΓ₀.det_pos.ne'
    have hPrec_unit : IsUnit (Γ₀⁻¹ + Aᵀ * Γ⁻¹ * A).det :=
      isUnit_iff_ne_zero.mpr (posDef_linearGaussianFullPrec hΓ₀ hΓ.posSemidef A).det_pos.ne'
    set S : Matrix ι ι ℝ := (Γ₀⁻¹ + Aᵀ * Γ⁻¹ * A)⁻¹
    have hId : S + S * Aᵀ * Γ⁻¹ * (A * Γ₀) = Γ₀ := by
      calc S + S * Aᵀ * Γ⁻¹ * (A * Γ₀)
          = S * (Γ₀⁻¹ + Aᵀ * Γ⁻¹ * A) * Γ₀ := by
            rw [Matrix.mul_add, Matrix.add_mul]
            simp only [Matrix.mul_assoc]
            rw [Matrix.nonsing_inv_mul _ hΓ₀_unit, Matrix.mul_one]
        _ = Γ₀ := by rw [Matrix.nonsing_inv_mul _ hPrec_unit, Matrix.one_mul]
    nth_rw 1 [← hId]
    simp only [Matrix.mul_assoc, add_sub_cancel_right]

/-- Exact ensemble mean update for EKI (`eq:eki`) under an affine forward map $G(x) = Ax + b$. -/
theorem eki_linear_ensemble_mean_update {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {J : ℕ} (x : Fin J → EuclideanSpace ℝ ι)
    {G : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ} (A : Matrix κ ι ℝ) (b : EuclideanSpace ℝ κ)
    (hG : ∀ z, G z = A.toEuclideanLin z + b)
    (Γ : Matrix κ κ ℝ) (Δt : ℝ) (yNoise : Fin J → EuclideanSpace ℝ κ) :
    sampleMean (ekiNextEnsemble x G Γ Δt yNoise) =
      sampleMean x +
        (empiricalCov x * Aᵀ * (A * empiricalCov x * Aᵀ + Δt⁻¹ • Γ)⁻¹).toEuclideanLin
          (sampleMean yNoise - (A.toEuclideanLin (sampleMean x) + b)) := by
  by_cases hJ : J = 0
  · subst hJ; simp [sampleMean_def, empiricalCov_def, empiricalCrossCov_def]
  · let g : Fin J → EuclideanSpace ℝ κ := fun j ↦ G (x j)
    have hg : ∀ j, g j = A.toEuclideanLin (x j) + b := fun j ↦ hG (x j)
    have hg_mean : sampleMean g = A.toEuclideanLin (sampleMean x) + b := by
      rw [show g = fun j ↦ A.toEuclideanLin (x j) + b from funext hg]
      exact sampleMean_affine hJ x A b
    have hnext : ekiNextEnsemble x G Γ Δt yNoise = fun j ↦
        x j + (empiricalCrossCov x g * (empiricalCov g + Δt⁻¹ • Γ)⁻¹).toEuclideanLin
          (yNoise j - g j) :=
      ekiNextEnsemble_def x G Γ Δt yNoise
    rw [hnext, sampleMean_add, sampleMean_linear, sampleMean_sub, hg_mean,
      empiricalCrossCov_affine x g A b hg, empiricalCov_affine x g A b hg]

/-- Paper's pseudo-time partial sum $\alpha_k = \sum_{n=1}^k \Delta t_n$ (`main.tex:165`). -/
def ekiAlphaPaper (Δt : ℕ → ℝ) (k : ℕ) : ℝ := ∑ n ∈ Finset.Icc 1 k, Δt n

/-- Unfolding equation for `ekiAlphaPaper`. -/
theorem ekiAlphaPaper_def (Δt : ℕ → ℝ) (k : ℕ) :
    ekiAlphaPaper Δt k = ∑ n ∈ Finset.Icc 1 k, Δt n := by rfl

/-- Repaired cumulative pseudo-time $\alpha_k = \sum_{n=0}^{k-1} \Delta t_n$ matching the EKI
iteration $n = 0, \dots, N-1$ (`main.tex:149`). -/
def ekiAlphaRepaired (Δt : ℕ → ℝ) (k : ℕ) : ℝ := ∑ n ∈ Finset.range k, Δt n

/-- Unfolding equation for `ekiAlphaRepaired`. -/
theorem ekiAlphaRepaired_def (Δt : ℕ → ℝ) (k : ℕ) :
    ekiAlphaRepaired Δt k = ∑ n ∈ Finset.range k, Δt n := by rfl

/-- Off-by-one pseudo-time indexing erratum (`main.tex:161, 165`): if $\Delta t_n > 0$ and
$\sum_{n=0}^N \Delta t_n = 1$, then the paper's 1-indexed formula
$\alpha_k = \sum_{n=1}^k \Delta t_n$ satisfies $\alpha_N = 1 - \Delta t_0 < 1$, contradicting
the termination condition $\alpha_N = 1$ (`main.tex:167`). -/
theorem eki_pseudoTime_indexing_erratum {N : ℕ} {Δt : ℕ → ℝ}
    (hpos : ∀ n, 0 < Δt n) (hsum : ∑ n ∈ Finset.range (N + 1), Δt n = 1) :
    ekiAlphaPaper Δt N = 1 - Δt 0 ∧ ekiAlphaPaper Δt N < 1 := by
  have hshift : ∀ M, ∑ n ∈ Finset.Icc 1 M, Δt n = ∑ n ∈ Finset.range M, Δt (n + 1) := by
    intro M
    induction M with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ← ih,
        show Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) by
          ext m; simp [Finset.mem_Icc]; omega,
        Finset.sum_insert (by simp), add_comm]
  have hsplit : ∑ n ∈ Finset.range (N + 1), Δt n = Δt 0 + ∑ n ∈ Finset.Icc 1 N, Δt n := by
    rw [Finset.sum_range_succ', hshift N, add_comm]
  have hval : ekiAlphaPaper Δt N = 1 - Δt 0 := by rw [ekiAlphaPaper_def]; linarith
  exact ⟨hval, by linarith [hpos 0]⟩

/-- Repaired pseudo-time schedule (`main.tex:149, 161, 165`): indexing the $N$ steps by
$n = 0, \dots, N-1$ with $\sum_{n=0}^{N-1} \Delta t_n = 1$ and $\Delta t_n \ge 0$ gives
$\alpha_0 = 0$, $\alpha_N = 1$, and monotonicity $0 \le \alpha_k \le \alpha_{k+1} \le 1$ for
all $k + 1 \le N$. -/
theorem eki_pseudoTime_repaired {N : ℕ} {Δt : ℕ → ℝ}
    (hnn : ∀ n, 0 ≤ Δt n) (hsum : ∑ n ∈ Finset.range N, Δt n = 1) :
    ekiAlphaRepaired Δt 0 = 0 ∧ ekiAlphaRepaired Δt N = 1 ∧
      ∀ k, k + 1 ≤ N →
        0 ≤ ekiAlphaRepaired Δt k ∧
          ekiAlphaRepaired Δt k ≤ ekiAlphaRepaired Δt (k + 1) ∧
          ekiAlphaRepaired Δt (k + 1) ≤ 1 := by
  refine ⟨by simp [ekiAlphaRepaired_def], by simpa [ekiAlphaRepaired_def] using hsum, ?_⟩
  intro k hk
  refine ⟨Finset.sum_nonneg fun n _ ↦ hnn n, ?_, ?_⟩
  · rw [ekiAlphaRepaired_def, ekiAlphaRepaired_def, Finset.sum_range_succ]
    linarith [hnn k]
  · rw [ekiAlphaRepaired_def, ← hsum]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hk) fun n _ _ ↦ hnn n

end EmpiricalAndEKI

/-! ### 2. Statistical Linearization (`sec:tempered:gradfree`, `main.tex:371-386, 902`) -/

section StatisticalLinearization

/-- Exact recovery of an affine map under statistical linearization when `IsUnit (empiricalCov x)`.
-/
theorem statLinJacobian_exact_of_affine_isUnit {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    {J : ℕ} (x : Fin J → EuclideanSpace ℝ ι) (g : Fin J → EuclideanSpace ℝ κ)
    (A : Matrix κ ι ℝ) (b : EuclideanSpace ℝ κ)
    (hg : ∀ j, g j = A.toEuclideanLin (x j) + b)
    (hCov : IsUnit (empiricalCov x)) :
    statLinJacobian x g 0 = A := by
  have hdet : IsUnit (empiricalCov x).det := (Matrix.isUnit_iff_isUnit_det _).mp hCov
  rw [statLinJacobian_def, zero_smul, add_zero, Matrix.IsUnit.pinv_eq_inv hCov,
    empiricalCrossCov_affine x g A b hg, ← Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul, Matrix.transpose_transpose]

/-- Exact recovery of an affine forward map $g_j = A x_j + b$ by unregularized statistical
linearization (`sec:tempered:gradfree`) whenever $C^{xx} \succ 0$. -/
theorem statLinJacobian_exact_of_affine {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    {J : ℕ} (x : Fin J → EuclideanSpace ℝ ι) (g : Fin J → EuclideanSpace ℝ κ)
    (A : Matrix κ ι ℝ) (b : EuclideanSpace ℝ κ)
    (hg : ∀ j, g j = A.toEuclideanLin (x j) + b)
    (hCov : (empiricalCov x).PosDef) :
    statLinJacobian x g 0 = A :=
  statLinJacobian_exact_of_affine_isUnit x g A b hg
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hCov.det_pos.ne'))

/-- Adding any positive nugget $\gamma > 0$ renders $C^{xx} + \gamma I$ positive definite and
invertible, even when the ensemble size $J$ is smaller than the parameter dimension. -/
theorem posDef_empiricalCov_add_nugget {ι : Type*} [Finite ι] [DecidableEq ι] {J : ℕ}
    (x : Fin J → EuclideanSpace ℝ ι) {nugget : ℝ} (hn : 0 < nugget) :
    (empiricalCov x + nugget • (1 : Matrix ι ι ℝ)).PosDef := by
  let _ : Fintype ι := Fintype.ofFinite ι
  rw [add_comm]
  exact (Matrix.PosDef.one.smul hn).add_posSemidef (posSemidef_empiricalCov x)

/-- Trace-scaled SL regularization (`main.tex:902`): for $\Gamma \succ 0$, nonempty observation
space, and $J > 0$, adding $\gamma = \mathrm{Tr}(\Gamma) / J$ yields a positive definite matrix
$C^{xx} + (\mathrm{Tr}(\Gamma)/J) I$. -/
theorem posDef_empiricalCov_add_trace_nugget {ι κ : Type*} [Finite ι] [DecidableEq ι]
    [Fintype κ] [Nonempty κ] {J : ℕ} (hJ : 0 < J)
    (x : Fin J → EuclideanSpace ℝ ι) {Γ : Matrix κ κ ℝ} (hΓ : Γ.PosDef) :
    (empiricalCov x + (Γ.trace / (J : ℝ)) • (1 : Matrix ι ι ℝ)).PosDef := by
  classical
  have htr : 0 < Γ.trace := by
    rw [Matrix.trace]
    refine Finset.sum_pos (fun k _ ↦ ?_) Finset.univ_nonempty
    have hdiag : Γ.diag k = star (Pi.single k (1 : ℝ)) ⬝ᵥ (Γ *ᵥ Pi.single k (1 : ℝ)) := by
      simp [Matrix.diag, Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [hdiag]
    exact hΓ.dotProduct_mulVec_pos fun h0 ↦ by
      have hk := congrFun h0 k
      simp at hk
  exact posDef_empiricalCov_add_nugget x (div_pos htr (Nat.cast_pos.mpr hJ))

/-- Regularized empirical least-squares objective for statistical linearization:
$\frac{1}{J}\sum_{j=1}^J \|(g_j - \bar{g}) - M(x_j - \bar{x})\|^2 + \gamma \|M\|_F^2$. -/
def slObjective {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] {J : ℕ}
    (x : Fin J → EuclideanSpace ℝ ι) (g : Fin J → EuclideanSpace ℝ κ)
    (nugget : ℝ) (M : Matrix κ ι ℝ) : ℝ :=
  (J : ℝ)⁻¹ * ∑ j : Fin J,
    ‖(g j - sampleMean g) - M.toEuclideanLin (x j - sampleMean x)‖ ^ 2 +
  nugget * ∑ i : ι, ∑ k : κ, (M k i) ^ 2

/-- Unfolding equation for `slObjective`. -/
theorem slObjective_def {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] {J : ℕ}
    (x : Fin J → EuclideanSpace ℝ ι) (g : Fin J → EuclideanSpace ℝ κ)
    (nugget : ℝ) (M : Matrix κ ι ℝ) :
    slObjective x g nugget M =
      (J : ℝ)⁻¹ * ∑ j : Fin J,
        ‖(g j - sampleMean g) - M.toEuclideanLin (x j - sampleMean x)‖ ^ 2 +
      nugget * ∑ i : ι, ∑ k : κ, (M k i) ^ 2 := by rfl

/-- Normal equation for regularized statistical linearization: whenever
$C^{xx} + \gamma I \succ 0$, $M_* = \mathrm{statLinJacobian}(x, g, \gamma)$ satisfies
$(C^{xx} + \gamma I) M_*^\top = C^{xG}$. -/
theorem statLinJacobian_ridge_normal_eq {ι κ : Type*} [Fintype ι] [DecidableEq ι] {J : ℕ}
    (x : Fin J → EuclideanSpace ℝ ι) (g : Fin J → EuclideanSpace ℝ κ) {nugget : ℝ}
    (hC : (empiricalCov x + nugget • (1 : Matrix ι ι ℝ)).PosDef) :
    (empiricalCov x + nugget • (1 : Matrix ι ι ℝ)) * (statLinJacobian x g nugget)ᵀ =
      empiricalCrossCov x g := by
  have hdet : IsUnit (empiricalCov x + nugget • (1 : Matrix ι ι ℝ)).det :=
    isUnit_iff_ne_zero.mpr hC.det_pos.ne'
  have hunit : IsUnit (empiricalCov x + nugget • (1 : Matrix ι ι ℝ)) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr hdet
  rw [statLinJacobian_def, Matrix.transpose_transpose, Matrix.IsUnit.pinv_eq_inv hunit,
    ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mul]

private lemma inv_card_sum_inner_sub_toEuclideanLin {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] {J : ℕ} (x : Fin J → EuclideanSpace ℝ ι) (y : Fin J → EuclideanSpace ℝ κ)
    (A : Matrix κ ι ℝ) :
    (J : ℝ)⁻¹ * ∑ j : Fin J,
        ⟪y j - sampleMean y, A.toEuclideanLin (x j - sampleMean x)⟫_ℝ =
      (A * empiricalCrossCov x y).trace := by
  have hpt : ∀ j : Fin J,
      ⟪y j - sampleMean y, A.toEuclideanLin (x j - sampleMean x)⟫_ℝ =
        ∑ k : κ, ∑ i : ι,
          A k i * ((x j i - sampleMean x i) * (y j k - sampleMean y k)) := fun j ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
    change (y j - sampleMean y).ofLp ⬝ᵥ (A *ᵥ (x j - sampleMean x).ofLp) = _
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, PiLp.sub_apply]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
  simp_rw [hpt, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun j i ↦ (J : ℝ)⁻¹ * (A _ i * ((x j i - sampleMean x i) *
      (y j _ - sampleMean y _))))]
  rw [Matrix.trace]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.diag_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [empiricalCrossCov_apply, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Global optimality of statistical linearization: for $\gamma \ge 0$ with $C^{xx} + \gamma I
\succ 0$, $M_* = \mathrm{statLinJacobian}(x, g, \gamma)$ minimizes `slObjective x g γ`. -/
theorem statLinJacobian_ridge_minimizer {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] {J : ℕ} (x : Fin J → EuclideanSpace ℝ ι) (g : Fin J → EuclideanSpace ℝ κ)
    {nugget : ℝ} (hn : 0 ≤ nugget)
    (hC : (empiricalCov x + nugget • (1 : Matrix ι ι ℝ)).PosDef)
    (M : Matrix κ ι ℝ) :
    slObjective x g nugget (statLinJacobian x g nugget) ≤ slObjective x g nugget M := by
  let Mstar : Matrix κ ι ℝ := statLinJacobian x g nugget
  let ΔM : Matrix κ ι ℝ := M - Mstar
  let dx : Fin J → EuclideanSpace ℝ ι := fun j ↦ x j - sampleMean x
  let dg : Fin J → EuclideanSpace ℝ κ := fun j ↦ g j - sampleMean g
  let r : Fin J → EuclideanSpace ℝ κ := fun j ↦ dg j - Mstar.toEuclideanLin (dx j)
  have hM_eq : M = Mstar + ΔM := by ext k i; simp [ΔM]
  have hres (j : Fin J) : dg j - M.toEuclideanLin (dx j) = r j - ΔM.toEuclideanLin (dx j) := by
    rw [hM_eq, map_add, LinearMap.add_apply]; dsimp only [r]; abel
  have hsq : ∑ j : Fin J, ‖dg j - M.toEuclideanLin (dx j)‖ ^ 2 =
      ∑ j : Fin J, ‖r j‖ ^ 2 - 2 * ∑ j : Fin J, ⟪r j, ΔM.toEuclideanLin (dx j)⟫_ℝ +
        ∑ j : Fin J, ‖ΔM.toEuclideanLin (dx j)‖ ^ 2 := by
    have hpt (j : Fin J) : ‖dg j - M.toEuclideanLin (dx j)‖ ^ 2 =
        (‖r j‖ ^ 2 + ‖ΔM.toEuclideanLin (dx j)‖ ^ 2) -
          2 * ⟪r j, ΔM.toEuclideanLin (dx j)⟫_ℝ := by rw [hres j, norm_sub_sq_real]; ring
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]; ring
  have hfrob : ∑ i : ι, ∑ k : κ, (M k i) ^ 2 =
      ∑ i : ι, ∑ k : κ, (Mstar k i) ^ 2 + 2 * ∑ i : ι, ∑ k : κ, Mstar k i * ΔM k i +
        ∑ i : ι, ∑ k : κ, (ΔM k i) ^ 2 := by
    have hpt (i : ι) (k : κ) : (M k i) ^ 2 =
        ((Mstar k i) ^ 2 + (ΔM k i) ^ 2) + 2 * (Mstar k i * ΔM k i) := by
      rw [hM_eq, Matrix.add_apply]; ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]; ring
  have hcross2 : (J : ℝ)⁻¹ * ∑ j : Fin J,
      ⟪Mstar.toEuclideanLin (dx j), ΔM.toEuclideanLin (dx j)⟫_ℝ =
      (ΔM * (empiricalCov x * Mstarᵀ)).trace := by
    let g_star : Fin J → EuclideanSpace ℝ κ := fun j ↦ Mstar.toEuclideanLin (x j)
    have hgs_sub (j : Fin J) : g_star j - sampleMean g_star = Mstar.toEuclideanLin (dx j) := by
      rw [show g_star = fun k ↦ Mstar.toEuclideanLin (x k) from rfl, sampleMean_linear, ← map_sub]
    rw [← empiricalCrossCov_affine x g_star Mstar 0 fun j ↦ by simp [g_star]]
    simpa only [hgs_sub] using inv_card_sum_inner_sub_toEuclideanLin x g_star ΔM
  have hcross3 : nugget * ∑ i : ι, ∑ k : κ, Mstar k i * ΔM k i =
      (ΔM * ((nugget • (1 : Matrix ι ι ℝ)) * Mstarᵀ)).trace := by
    rw [Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
      Matrix.trace, Finset.sum_comm]
    refine congrArg _ (Finset.sum_congr rfl fun k _ ↦ ?_)
    rw [Matrix.diag_apply, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [mul_comm]
  have hcross_zero :
      (J : ℝ)⁻¹ * ∑ j : Fin J, ⟪r j, ΔM.toEuclideanLin (dx j)⟫_ℝ -
        nugget * ∑ i : ι, ∑ k : κ, Mstar k i * ΔM k i = 0 := by
    have hr : (J : ℝ)⁻¹ * ∑ j : Fin J, ⟪r j, ΔM.toEuclideanLin (dx j)⟫_ℝ =
        (J : ℝ)⁻¹ * ∑ j : Fin J, ⟪dg j, ΔM.toEuclideanLin (dx j)⟫_ℝ -
          (J : ℝ)⁻¹ * ∑ j : Fin J, ⟪Mstar.toEuclideanLin (dx j), ΔM.toEuclideanLin (dx j)⟫_ℝ := by
      simp_rw [show ∀ j : Fin J, ⟪r j, ΔM.toEuclideanLin (dx j)⟫_ℝ =
          ⟪dg j, ΔM.toEuclideanLin (dx j)⟫_ℝ -
            ⟪Mstar.toEuclideanLin (dx j), ΔM.toEuclideanLin (dx j)⟫_ℝ from
          fun j ↦ by simp only [r, inner_sub_left],
        Finset.sum_sub_distrib, mul_sub]
    rw [hr, inv_card_sum_inner_sub_toEuclideanLin x g ΔM, hcross2, hcross3]
    have htr : (ΔM * empiricalCrossCov x g).trace - (ΔM * (empiricalCov x * Mstarᵀ)).trace -
        (ΔM * ((nugget • (1 : Matrix ι ι ℝ)) * Mstarᵀ)).trace =
        (ΔM * (empiricalCrossCov x g -
          (empiricalCov x + nugget • (1 : Matrix ι ι ℝ)) * Mstarᵀ)).trace := by
      rw [Matrix.add_mul, Matrix.mul_sub, Matrix.mul_add, Matrix.trace_sub, Matrix.trace_add]; ring
    rw [htr, statLinJacobian_ridge_normal_eq x g hC, sub_self, Matrix.mul_zero, Matrix.trace_zero]
  have hdiff : slObjective x g nugget M - slObjective x g nugget Mstar =
      (J : ℝ)⁻¹ * ∑ j : Fin J, ‖ΔM.toEuclideanLin (dx j)‖ ^ 2 +
        nugget * ∑ i : ι, ∑ k : κ, (ΔM k i) ^ 2 := by
    rw [slObjective_def, slObjective_def]
    change (J : ℝ)⁻¹ * ∑ j : Fin J, ‖dg j - M.toEuclideanLin (dx j)‖ ^ 2 +
        nugget * ∑ i : ι, ∑ k : κ, (M k i) ^ 2 -
      ((J : ℝ)⁻¹ * ∑ j : Fin J, ‖r j‖ ^ 2 + nugget * ∑ i : ι, ∑ k : κ, (Mstar k i) ^ 2) = _
    rw [hsq, hfrob]; linarith [hcross_zero]
  have hnn : 0 ≤ (J : ℝ)⁻¹ * ∑ j : Fin J, ‖ΔM.toEuclideanLin (dx j)‖ ^ 2 +
      nugget * ∑ i : ι, ∑ k : κ, (ΔM k i) ^ 2 :=
    add_nonneg (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg J))
        (Finset.sum_nonneg fun j _ ↦ sq_nonneg _))
      (mul_nonneg hn (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun k _ ↦ sq_nonneg _))
  linarith

/-- Ridge optimality of statistical linearization for any positive nugget $\gamma > 0$. -/
theorem statLinJacobian_ridge_minimizer_of_pos {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] {J : ℕ} (x : Fin J → EuclideanSpace ℝ ι) (g : Fin J → EuclideanSpace ℝ κ)
    {nugget : ℝ} (hn : 0 < nugget) (M : Matrix κ ι ℝ) :
    slObjective x g nugget (statLinJacobian x g nugget) ≤ slObjective x g nugget M :=
  statLinJacobian_ridge_minimizer x g hn.le (posDef_empiricalCov_add_nugget x hn) M

end StatisticalLinearization

/-! ### 3. Noisy function evaluations (`main.tex:664`) -/

section NoisyEvaluations

/-- Expected tempered kernel matrix under zero-mean Gaussian evaluation noise
$\eta \sim \mathcal{N}(0, \Gamma)$ (`main.tex:664`):
$\mathbb{E}_{\eta \sim \mathcal{N}(0, \Gamma)}[M_\alpha(z + \eta)] = M_\alpha(z) + \alpha^2 \Gamma$.
-/
theorem noisyKernelExpectation_eq {κ : Type*} [Fintype κ] [DecidableEq κ]
    {Γ : Matrix κ κ ℝ} (hΓ : Γ.PosSemidef) (y_dag z : EuclideanSpace ℝ κ) (α : ℝ) :
    matrixIntegral (multivariateGaussian (0 : EuclideanSpace ℝ κ) Γ)
        (fun η ↦ temperedKernelMatrix Γ y_dag (z + η) α) =
      temperedKernelMatrix Γ y_dag z α + α ^ 2 • Γ := by
  let μ := multivariateGaussian (0 : EuclideanSpace ℝ κ) Γ
  have hcoord (i : κ) : MemLp (fun η : EuclideanSpace ℝ κ ↦ η i) 2 μ :=
    IsGaussian.memLp_dual μ (EuclideanSpace.proj (𝕜 := ℝ) i) 2 (by simp)
  ext i j
  simp only [matrixIntegral_apply, Matrix.add_apply, temperedKernelMatrix_def,
    Matrix.smul_apply, smul_eq_mul, vecOuter_apply, PiLp.sub_apply, PiLp.add_apply]
  let c : κ → ℝ := fun k ↦ y_dag k - z k
  have hmi : ∫ η, η i ∂μ = 0 := TauCeti.Probability.integral_eval_multivariateGaussian 0 Γ i
  have hmj : ∫ η, η j ∂μ = 0 := TauCeti.Probability.integral_eval_multivariateGaussian 0 Γ j
  have hprod : ∫ η, η i * η j ∂μ = Γ i j := by
    have hcov := covariance_eval_multivariateGaussian (μ := (0 : EuclideanSpace ℝ κ)) hΓ i j
    rw [covariance_eq_sub (hcoord i) (hcoord j)] at hcov
    change (∫ η, η i * η j ∂μ) - (∫ η, η i ∂μ) * (∫ η, η j ∂μ) = Γ i j at hcov
    rw [hmi, hmj] at hcov; linarith
  have hi : Integrable (fun η : EuclideanSpace ℝ κ ↦ η i) μ := (hcoord i).integrable one_le_two
  have hj : Integrable (fun η : EuclideanSpace ℝ κ ↦ η j) μ := (hcoord j).integrable one_le_two
  have hij : Integrable (fun η : EuclideanSpace ℝ κ ↦ η i * η j) μ :=
    (hcoord i).integrable_mul (hcoord j)
  have hi1 : Integrable (fun η : EuclideanSpace ℝ κ ↦ η i * η j - c i * η j) μ :=
    hij.sub (hj.const_mul (c i))
  have hi2 : Integrable (fun η : EuclideanSpace ℝ κ ↦ η i * c j - c i * c j) μ :=
    (hi.mul_const (c j)).sub (integrable_const (c i * c j))
  have hquad_int : Integrable (fun η : EuclideanSpace ℝ κ ↦ (c i - η i) * (c j - η j)) μ := by
    rw [show (fun η : EuclideanSpace ℝ κ ↦ (c i - η i) * (c j - η j)) =
      fun η ↦ (η i * η j - c i * η j) - (η i * c j - c i * c j) from funext fun η ↦ by ring]
    exact hi1.sub hi2
  have hquad : ∫ η, (c i - η i) * (c j - η j) ∂μ = Γ i j + c i * c j := by
    rw [show (fun η : EuclideanSpace ℝ κ ↦ (c i - η i) * (c j - η j)) =
        fun η ↦ (η i * η j - c i * η j) - (η i * c j - c i * c j) from funext fun η ↦ by ring,
      integral_sub hi1 hi2, integral_sub hij (hj.const_mul _),
      integral_sub (hi.mul_const _) (integrable_const _), hprod, integral_const_mul,
      integral_mul_const, hmi, hmj, integral_const, probReal_univ, one_smul]
    ring
  rw [show (fun η : EuclideanSpace ℝ κ ↦
        (1 - α) * Γ i j + α ^ 2 * ((y_dag i - (z i + η i)) * (y_dag j - (z j + η j)))) =
      fun η ↦ (1 - α) * Γ i j + α ^ 2 * ((c i - η i) * (c j - η j)) from
      funext fun η ↦ by simp only [c]; ring,
    integral_add (integrable_const _) (hquad_int.const_mul _), integral_const,
    probReal_univ, smul_eq_mul, one_mul, integral_const_mul, hquad]
  simp only [c]; ring

/-- At $\alpha = 0$, additive zero-mean Gaussian evaluation noise leaves the expected tempered
kernel matrix unchanged (`main.tex:664`). -/
theorem noisyKernelExpectation_zero {κ : Type*} [Fintype κ] [DecidableEq κ]
    {Γ : Matrix κ κ ℝ} (hΓ : Γ.PosSemidef) (y_dag z : EuclideanSpace ℝ κ) :
    matrixIntegral (multivariateGaussian (0 : EuclideanSpace ℝ κ) Γ)
        (fun η ↦ temperedKernelMatrix Γ y_dag (z + η) 0) =
      temperedKernelMatrix Γ y_dag z 0 := by
  rw [noisyKernelExpectation_eq hΓ y_dag z 0]; simp

end NoisyEvaluations

/-! ### 4. Calibrate–Emulate–Sample (`sec:ces`, `main.tex:953-984`) -/

section CalibrateEmulateSample

/-- Surrogate Gaussian emulator log-likelihood (`sec:ces`, `main.tex:973`) up to an additive
$x_r$-independent normalizing constant:
$-\frac{1}{2}\|y_s - \widetilde{G}_s(x_r)\|^2_{\widetilde{\Gamma}_s(x_r)} -
\frac{1}{2}\log\det \widetilde{\Gamma}_s(x_r)$. -/
def cesEmulatorLogLik {ι₁ κ₁ : Type*} [Fintype κ₁] [DecidableEq κ₁]
    (G_tilde : EuclideanSpace ℝ ι₁ → EuclideanSpace ℝ κ₁)
    (Γ_tilde : EuclideanSpace ℝ ι₁ → Matrix κ₁ κ₁ ℝ)
    (y_s : EuclideanSpace ℝ κ₁) (x_r : EuclideanSpace ℝ ι₁) : ℝ :=
  -(2⁻¹ : ℝ) * ⟪y_s - G_tilde x_r, (Γ_tilde x_r)⁻¹.toEuclideanLin (y_s - G_tilde x_r)⟫_ℝ -
    (2⁻¹ : ℝ) * Real.log (Γ_tilde x_r).det

/-- Unfolding equation for `cesEmulatorLogLik`. -/
theorem cesEmulatorLogLik_def {ι₁ κ₁ : Type*} [Fintype κ₁] [DecidableEq κ₁]
    (G_tilde : EuclideanSpace ℝ ι₁ → EuclideanSpace ℝ κ₁)
    (Γ_tilde : EuclideanSpace ℝ ι₁ → Matrix κ₁ κ₁ ℝ)
    (y_s : EuclideanSpace ℝ κ₁) :
    cesEmulatorLogLik G_tilde Γ_tilde y_s = fun x_r ↦
      -(2⁻¹ : ℝ) * ⟪y_s - G_tilde x_r, (Γ_tilde x_r)⁻¹.toEuclideanLin (y_s - G_tilde x_r)⟫_ℝ -
        (2⁻¹ : ℝ) * Real.log (Γ_tilde x_r).det := by rfl

/-- Pointwise evaluation of `cesEmulatorLogLik`. -/
@[simp]
theorem cesEmulatorLogLik_apply {ι₁ κ₁ : Type*} [Fintype κ₁] [DecidableEq κ₁]
    (G_tilde : EuclideanSpace ℝ ι₁ → EuclideanSpace ℝ κ₁)
    (Γ_tilde : EuclideanSpace ℝ ι₁ → Matrix κ₁ κ₁ ℝ)
    (y_s : EuclideanSpace ℝ κ₁) (x_r : EuclideanSpace ℝ ι₁) :
    cesEmulatorLogLik G_tilde Γ_tilde y_s x_r =
      -(2⁻¹ : ℝ) * ⟪y_s - G_tilde x_r, (Γ_tilde x_r)⁻¹.toEuclideanLin (y_s - G_tilde x_r)⟫_ℝ -
        (2⁻¹ : ℝ) * Real.log (Γ_tilde x_r).det := by rfl

/-- Surrogate emulator likelihood $\widetilde{\pi}_{Y_s\mid X_r}(y_s\mid x_r) =
\exp(\mathrm{cesEmulatorLogLik})$ (`sec:ces`, `main.tex:973`). -/
def cesEmulatorLikelihood {ι₁ κ₁ : Type*} [Fintype κ₁] [DecidableEq κ₁]
    (G_tilde : EuclideanSpace ℝ ι₁ → EuclideanSpace ℝ κ₁)
    (Γ_tilde : EuclideanSpace ℝ ι₁ → Matrix κ₁ κ₁ ℝ)
    (y_s : EuclideanSpace ℝ κ₁) (x_r : EuclideanSpace ℝ ι₁) : ℝ :=
  Real.exp (cesEmulatorLogLik G_tilde Γ_tilde y_s x_r)

/-- Unfolding equation for `cesEmulatorLikelihood`. -/
theorem cesEmulatorLikelihood_def {ι₁ κ₁ : Type*} [Fintype κ₁] [DecidableEq κ₁]
    (G_tilde : EuclideanSpace ℝ ι₁ → EuclideanSpace ℝ κ₁)
    (Γ_tilde : EuclideanSpace ℝ ι₁ → Matrix κ₁ κ₁ ℝ)
    (y_s : EuclideanSpace ℝ κ₁) :
    cesEmulatorLikelihood G_tilde Γ_tilde y_s = fun x_r ↦
      Real.exp (cesEmulatorLogLik G_tilde Γ_tilde y_s x_r) := by rfl

/-- Pointwise evaluation of `cesEmulatorLikelihood`. -/
@[simp]
theorem cesEmulatorLikelihood_apply {ι₁ κ₁ : Type*} [Fintype κ₁] [DecidableEq κ₁]
    (G_tilde : EuclideanSpace ℝ ι₁ → EuclideanSpace ℝ κ₁)
    (Γ_tilde : EuclideanSpace ℝ ι₁ → Matrix κ₁ κ₁ ℝ)
    (y_s : EuclideanSpace ℝ κ₁) (x_r : EuclideanSpace ℝ ι₁) :
    cesEmulatorLikelihood G_tilde Γ_tilde y_s x_r =
      Real.exp (cesEmulatorLogLik G_tilde Γ_tilde y_s x_r) := by rfl

/-- Strict positivity of `cesEmulatorLikelihood`. -/
theorem cesEmulatorLikelihood_pos {ι₁ κ₁ : Type*} [Fintype κ₁] [DecidableEq κ₁]
    (G_tilde : EuclideanSpace ℝ ι₁ → EuclideanSpace ℝ κ₁)
    (Γ_tilde : EuclideanSpace ℝ ι₁ → Matrix κ₁ κ₁ ℝ)
    (y_s : EuclideanSpace ℝ κ₁) (x_r : EuclideanSpace ℝ ι₁) :
    0 < cesEmulatorLikelihood G_tilde Γ_tilde y_s x_r :=
  Real.exp_pos _

/-- CES emulated reduced posterior $\widetilde{\pi}^*_{X\mid Y}(\cdot\mid y_s)$ (`sec:ces`,
`main.tex:981`), reweighting the prior $\pi_0$ by $\widetilde{\pi}_{Y_s\mid X_r}(y_s\mid
U_r^\top x)$. -/
def cesReducedPosterior {ι ι₁ κ₁ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ₁] [DecidableEq κ₁]
    (π₀ : Measure (EuclideanSpace ℝ ι))
    (G_tilde : EuclideanSpace ℝ ι₁ → EuclideanSpace ℝ κ₁)
    (Γ_tilde : EuclideanSpace ℝ ι₁ → Matrix κ₁ κ₁ ℝ)
    (U_r : Matrix ι ι₁ ℝ) (y_s : EuclideanSpace ℝ κ₁) : Measure (EuclideanSpace ℝ ι) :=
  weightedGibbsPosterior π₀
    (fun x ↦ cesEmulatorLikelihood G_tilde Γ_tilde y_s (U_rᵀ.toEuclideanLin x))
    (fun _ ↦ 0)

/-- Unfolding equation for `cesReducedPosterior`. -/
theorem cesReducedPosterior_def {ι ι₁ κ₁ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ₁] [DecidableEq κ₁]
    (π₀ : Measure (EuclideanSpace ℝ ι))
    (G_tilde : EuclideanSpace ℝ ι₁ → EuclideanSpace ℝ κ₁)
    (Γ_tilde : EuclideanSpace ℝ ι₁ → Matrix κ₁ κ₁ ℝ)
    (U_r : Matrix ι ι₁ ℝ) (y_s : EuclideanSpace ℝ κ₁) :
    cesReducedPosterior π₀ G_tilde Γ_tilde U_r y_s =
      weightedGibbsPosterior π₀
        (fun x ↦ cesEmulatorLikelihood G_tilde Γ_tilde y_s (U_rᵀ.toEuclideanLin x))
        (fun _ ↦ 0) := by rfl

private lemma weightedGibbsPosterior_const_mul_exp {Θ : Type*} [MeasurableSpace Θ]
    (ψ₀ : Measure Θ) {c : ℝ} (hc : c ≠ 0) (Φ : Θ → ℝ) :
    weightedGibbsPosterior ψ₀ (fun θ ↦ c * Real.exp (-Φ θ)) (fun _ ↦ 0) =
      gibbsPosterior ψ₀ Φ := by
  rw [weightedGibbsPosterior_def, gibbsPosterior_def, weightedGibbsPosterior_def]
  congr 1; ext θ; congr 1
  have hZ : weightedGibbsPartition ψ₀ (fun θ ↦ c * Real.exp (-Φ θ)) (fun _ ↦ 0) =
      c * gibbsPartition ψ₀ Φ := by
    rw [weightedGibbsPartition_def, gibbsPartition_eq_integral, ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun t ↦ by simp [weightedGibbsLikelihood_apply])
  rw [weightedGibbsDensity_apply, weightedGibbsDensity_apply, hZ, mul_inv,
    weightedGibbsLikelihood_apply, weightedGibbsLikelihood_apply, gibbsPartition_def]
  simp only [neg_zero, Real.exp_zero, mul_one, one_mul]
  rw [mul_mul_mul_comm, inv_mul_cancel₀ hc, one_mul]

/-- Simplification of `cesEmulatorLogLik` for constant surrogate covariance `R`. -/
theorem cesEmulatorLogLik_const_cov {ι₁ κ₁ : Type*} [Fintype κ₁] [DecidableEq κ₁]
    (G_tilde : EuclideanSpace ℝ ι₁ → EuclideanSpace ℝ κ₁) (R : Matrix κ₁ κ₁ ℝ)
    (y_s : EuclideanSpace ℝ κ₁) (x_r : EuclideanSpace ℝ ι₁) :
    cesEmulatorLogLik G_tilde (fun _ ↦ R) y_s x_r =
      -anisotropicGaussianPotential R G_tilde y_s x_r - (2⁻¹ : ℝ) * Real.log R.det := by
  rw [cesEmulatorLogLik_apply, anisotropicGaussianPotential_apply]; ring

/-- Constant-covariance specialization of `cesReducedPosterior`: the $x_r$-independent
$\log\det R$ term cancels, reducing `cesReducedPosterior` to `bayesianPosterior` with forward map
`G_tilde ∘ U_rᵀ.toEuclideanLin` and noise covariance `R`. -/
theorem cesReducedPosterior_const_cov {ι ι₁ κ₁ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ₁] [DecidableEq κ₁]
    (π₀ : Measure (EuclideanSpace ℝ ι))
    (G_tilde : EuclideanSpace ℝ ι₁ → EuclideanSpace ℝ κ₁) (R : Matrix κ₁ κ₁ ℝ)
    (U_r : Matrix ι ι₁ ℝ) (y_s : EuclideanSpace ℝ κ₁) :
    cesReducedPosterior π₀ G_tilde (fun _ ↦ R) U_r y_s =
      bayesianPosterior π₀ R (fun x ↦ G_tilde (U_rᵀ.toEuclideanLin x)) y_s := by
  let c : ℝ := Real.exp (-(2⁻¹ : ℝ) * Real.log R.det)
  have hlik : (fun x ↦ cesEmulatorLikelihood G_tilde (fun _ ↦ R) y_s (U_rᵀ.toEuclideanLin x)) =
      fun x ↦ c * Real.exp (-anisotropicGaussianPotential R
        (fun z ↦ G_tilde (U_rᵀ.toEuclideanLin z)) y_s x) := by
    funext x
    rw [cesEmulatorLikelihood_apply, cesEmulatorLogLik_const_cov, sub_eq_add_neg, Real.exp_add,
      mul_comm _ (Real.exp (-(2⁻¹ * Real.log R.det)))]
    simp only [c, anisotropicGaussianPotential_apply, neg_mul]
  rw [cesReducedPosterior_def, hlik,
    weightedGibbsPosterior_const_mul_exp π₀ (Real.exp_ne_zero _), bayesianPosterior_def]

/-- Deterministic-emulator specialization (`main.tex:979`): when $\widetilde{G}_s$ is
deterministic with fixed $\widetilde{\Gamma}_s(\cdot) = V_s^\top \Gamma V_s$ and
$y_s = V_s^\top y^\dagger$, `cesReducedPosterior` equals the exact Bayesian posterior for
`G_tilde ∘ U_rᵀ.toEuclideanLin` and covariance `V_sᵀ * Γ * V_s`. -/
theorem cesReducedPosterior_deterministic_eq {ι ι₁ κ κ₁ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] [Fintype κ₁] [DecidableEq κ₁]
    (π₀ : Measure (EuclideanSpace ℝ ι))
    (G_tilde : EuclideanSpace ℝ ι₁ → EuclideanSpace ℝ κ₁)
    (Γ : Matrix κ κ ℝ) (V_s : Matrix κ κ₁ ℝ)
    (U_r : Matrix ι ι₁ ℝ) (y_dag : EuclideanSpace ℝ κ) :
    cesReducedPosterior π₀ G_tilde (fun _ ↦ V_sᵀ * Γ * V_s) U_r (V_sᵀ.toEuclideanLin y_dag) =
      bayesianPosterior π₀ (V_sᵀ * Γ * V_s)
        (fun x ↦ G_tilde (U_rᵀ.toEuclideanLin x)) (V_sᵀ.toEuclideanLin y_dag) :=
  cesReducedPosterior_const_cov π₀ G_tilde (V_sᵀ * Γ * V_s) U_r (V_sᵀ.toEuclideanLin y_dag)

/-- Well-posedness of the deterministic-emulator posterior (`main.tex:979`): when
$\Gamma \succ 0$, `IsHalfOrthogonal V_s`, `G_tilde` is measurable, and $\pi_0$ is a probability
measure, $V_s^\top \Gamma V_s \succ 0$ and `cesReducedPosterior` is a probability measure. -/
theorem isProbabilityMeasure_cesReducedPosterior_deterministic {ι ι₁ κ κ₁ : Type*}
    [Fintype ι] [DecidableEq ι] [Finite ι₁] [Fintype κ] [DecidableEq κ]
    [Fintype κ₁] [DecidableEq κ₁]
    {π₀ : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure π₀]
    {G_tilde : EuclideanSpace ℝ ι₁ → EuclideanSpace ℝ κ₁} (hG : Measurable G_tilde)
    {Γ : Matrix κ κ ℝ} (hΓ : Γ.PosDef) {V_s : Matrix κ κ₁ ℝ} (hV : IsHalfOrthogonal V_s)
    (U_r : Matrix ι ι₁ ℝ) (y_dag : EuclideanSpace ℝ κ) :
    (V_sᵀ * Γ * V_s).PosDef ∧
      IsProbabilityMeasure (cesReducedPosterior π₀ G_tilde (fun _ ↦ V_sᵀ * Γ * V_s)
        U_r (V_sᵀ.toEuclideanLin y_dag)) := by
  let _ : Fintype ι₁ := Fintype.ofFinite ι₁
  have hS : (V_sᵀ * Γ * V_s).PosDef := hV.posDef_conj hΓ
  have hGU : Measurable fun x ↦ G_tilde (U_rᵀ.toEuclideanLin x) :=
    hG.comp U_rᵀ.toEuclideanLin.toContinuousLinearMap.continuous.measurable
  refine ⟨hS, ?_⟩
  rw [cesReducedPosterior_deterministic_eq, bayesianPosterior_def]
  exact isProbabilityMeasure_gibbsPosterior_anisotropicGaussianPotential hS.posSemidef hGU _

/-- Well-posedness of `cesReducedPosterior` (`sec:ces`, `main.tex:973, 981`): whenever
$\widetilde{G}_s$ and $\widetilde{\Gamma}_s$ are measurable, $\widetilde{\Gamma}_s(x_r) \succ 0$
everywhere, and $\det\widetilde{\Gamma}_s(x_r) \ge c_{\det} > 0$ uniformly,
`cesReducedPosterior` is a probability measure. -/
theorem isProbabilityMeasure_cesReducedPosterior {ι ι₁ κ₁ : Type*}
    [Fintype ι] [DecidableEq ι] [Finite ι₁] [Fintype κ₁] [DecidableEq κ₁]
    {π₀ : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure π₀]
    {G_tilde : EuclideanSpace ℝ ι₁ → EuclideanSpace ℝ κ₁} (hG : Measurable G_tilde)
    {Γ_tilde : EuclideanSpace ℝ ι₁ → Matrix κ₁ κ₁ ℝ} (hΓ_meas : Measurable Γ_tilde)
    (hΓ_pos : ∀ x_r, (Γ_tilde x_r).PosDef)
    {c_det : ℝ} (hc_pos : 0 < c_det) (hdet_lb : ∀ x_r, c_det ≤ (Γ_tilde x_r).det)
    (U_r : Matrix ι ι₁ ℝ) (y_s : EuclideanSpace ℝ κ₁) :
    IsProbabilityMeasure (cesReducedPosterior π₀ G_tilde Γ_tilde U_r y_s) := by
  let _ : Fintype ι₁ := Fintype.ofFinite ι₁
  rw [cesReducedPosterior_def]
  refine isProbabilityMeasure_weightedGibbsPosterior
    (ae_of_all _ fun x ↦ cesEmulatorLikelihood_pos _ _ _ _) ?_
  have hinv_m : Measurable fun x_r ↦ (Γ_tilde x_r)⁻¹ :=
    TauCeti.measurable_matrix_inv.comp hΓ_meas
  have hcoord (k : κ₁) : Measurable fun x_r ↦ y_s k - G_tilde x_r k :=
    measurable_const.sub ((PiLp.continuous_apply 2 (fun _ : κ₁ ↦ ℝ) k).measurable.comp hG)
  have hquad_m : Measurable fun x_r ↦
      ⟪y_s - G_tilde x_r, (Γ_tilde x_r)⁻¹.toEuclideanLin (y_s - G_tilde x_r)⟫_ℝ := by
    have heq : (fun x_r ↦
          ⟪y_s - G_tilde x_r, (Γ_tilde x_r)⁻¹.toEuclideanLin (y_s - G_tilde x_r)⟫_ℝ) =
        fun x_r ↦ ∑ i : κ₁, ∑ j : κ₁,
          (y_s i - G_tilde x_r i) * ((Γ_tilde x_r)⁻¹ i j * (y_s j - G_tilde x_r j)) := by
      funext x_r
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
      change (y_s - G_tilde x_r).ofLp ⬝ᵥ ((Γ_tilde x_r)⁻¹ *ᵥ (y_s - G_tilde x_r).ofLp) = _
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, PiLp.sub_apply]
    rw [heq]
    exact Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun j _ ↦
      (hcoord i).mul ((hinv_m.eval_matrix).mul (hcoord j))
  have hdet_m : Measurable fun x_r ↦ Real.log (Γ_tilde x_r).det :=
    Real.measurable_log.comp ((Continuous.matrix_det continuous_id).measurable.comp hΓ_meas)
  have hloglik_m : Measurable (cesEmulatorLogLik G_tilde Γ_tilde y_s) := by
    rw [cesEmulatorLogLik_def]
    exact (measurable_const.mul hquad_m).sub (measurable_const.mul hdet_m)
  have hlik_m : Measurable
      (weightedGibbsLikelihood
        (fun x ↦ cesEmulatorLikelihood G_tilde Γ_tilde y_s (U_rᵀ.toEuclideanLin x))
        (fun _ ↦ 0)) := by
    have hcomp : Measurable fun x ↦
        cesEmulatorLikelihood G_tilde Γ_tilde y_s (U_rᵀ.toEuclideanLin x) :=
      (Real.continuous_exp.measurable.comp hloglik_m).comp
        U_rᵀ.toEuclideanLin.toContinuousLinearMap.continuous.measurable
    simpa only [weightedGibbsLikelihood_def, neg_zero, Real.exp_zero, mul_one] using hcomp
  refine (integrable_const (Real.exp (-(2⁻¹ : ℝ) * Real.log c_det))).mono'
    hlik_m.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  rw [weightedGibbsLikelihood_apply, neg_zero, Real.exp_zero, mul_one,
    Real.norm_of_nonneg (cesEmulatorLikelihood_pos _ _ _ _).le, cesEmulatorLikelihood_apply]
  refine Real.exp_le_exp.mpr ?_
  rw [cesEmulatorLogLik_apply]
  have hq : ⟪y_s - G_tilde (U_rᵀ.toEuclideanLin x),
      (Γ_tilde (U_rᵀ.toEuclideanLin x))⁻¹.toEuclideanLin
        (y_s - G_tilde (U_rᵀ.toEuclideanLin x))⟫_ℝ =
      star (y_s - G_tilde (U_rᵀ.toEuclideanLin x)).ofLp ⬝ᵥ
        ((Γ_tilde (U_rᵀ.toEuclideanLin x))⁻¹ *ᵥ
          (y_s - G_tilde (U_rᵀ.toEuclideanLin x)).ofLp) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]; rfl
  have hq_nn : 0 ≤ ⟪y_s - G_tilde (U_rᵀ.toEuclideanLin x),
      (Γ_tilde (U_rᵀ.toEuclideanLin x))⁻¹.toEuclideanLin
        (y_s - G_tilde (U_rᵀ.toEuclideanLin x))⟫_ℝ :=
    hq ▸ (hΓ_pos (U_rᵀ.toEuclideanLin x)).inv.posSemidef.dotProduct_mulVec_nonneg _
  have hlog_le : Real.log c_det ≤ Real.log (Γ_tilde (U_rᵀ.toEuclideanLin x)).det :=
    Real.log_le_log hc_pos (hdet_lb (U_rᵀ.toEuclideanLin x))
  linarith

/-- Loewner-bounded specialization of `isProbabilityMeasure_cesReducedPosterior`: if
$\widetilde{\Gamma}_s(x_r) \succeq c_1 I$ uniformly with $c_1 > 0$, then
`cesReducedPosterior` is a probability measure. -/
theorem isProbabilityMeasure_cesReducedPosterior_of_loewner {ι ι₁ κ₁ : Type*}
    [Fintype ι] [DecidableEq ι] [Finite ι₁] [Fintype κ₁] [DecidableEq κ₁]
    {π₀ : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure π₀]
    {G_tilde : EuclideanSpace ℝ ι₁ → EuclideanSpace ℝ κ₁} (hG : Measurable G_tilde)
    {Γ_tilde : EuclideanSpace ℝ ι₁ → Matrix κ₁ κ₁ ℝ} (hΓ_meas : Measurable Γ_tilde)
    {c₁ : ℝ} (hc₁ : 0 < c₁)
    (hloewner : ∀ x_r, c₁ • (1 : Matrix κ₁ κ₁ ℝ) ≤ Γ_tilde x_r)
    (U_r : Matrix ι ι₁ ℝ) (y_s : EuclideanSpace ℝ κ₁) :
    IsProbabilityMeasure (cesReducedPosterior π₀ G_tilde Γ_tilde U_r y_s) := by
  have hΓ_pos (x_r : EuclideanSpace ℝ ι₁) : (Γ_tilde x_r).PosDef := by
    simpa only [add_sub_cancel] using
      (Matrix.PosDef.one.smul hc₁).add_posSemidef (Matrix.le_iff.mp (hloewner x_r))
  have hdet_lb (x_r : EuclideanSpace ℝ ι₁) : c₁ ^ Fintype.card κ₁ ≤ (Γ_tilde x_r).det := by
    simpa [Matrix.det_smul] using
      ((Matrix.PosDef.one.smul hc₁).posSemidef).det_le_det (hloewner x_r)
  exact isProbabilityMeasure_cesReducedPosterior hG hΓ_meas hΓ_pos (pow_pos hc₁ _) hdet_lb
    U_r y_s

/-- Non-vacuity witness for `isProbabilityMeasure_cesReducedPosterior_of_loewner` with a
non-constant state-dependent surrogate covariance $\widetilde{\Gamma}_s(x_r) = (1 + \|x_r\|^2) I$.
-/
theorem exists_cesReducedPosterior_nonconst_cov_witness :
    ∃ (G_tilde : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (Γ_tilde : EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ),
      Γ_tilde 0 ≠ Γ_tilde (WithLp.toLp 2 fun _ ↦ 1) ∧
        IsProbabilityMeasure
          (cesReducedPosterior
            (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) (1 : Matrix (Fin 2) (Fin 2) ℝ))
            G_tilde Γ_tilde !![1; 0] (WithLp.toLp 2 fun _ ↦ 0)) := by
  let G_tilde : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := id
  let Γ_tilde : EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ :=
    fun x_r ↦ (1 + ‖x_r‖ ^ 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ)
  have hne : Γ_tilde 0 ≠ Γ_tilde (WithLp.toLp 2 fun _ ↦ 1) := by
    intro h; have h00 := congrFun (congrFun h 0) 0
    norm_num [Γ_tilde, EuclideanSpace.norm_sq_eq] at h00
  have hΓ_m : Measurable Γ_tilde := by
    rw [Matrix.measurable_iff]; intro i j; fin_cases i; fin_cases j
    change Measurable fun x_r : EuclideanSpace ℝ (Fin 1) ↦ (1 + ‖x_r‖ ^ 2) * (1 : ℝ)
    fun_prop
  have hloewner (x_r : EuclideanSpace ℝ (Fin 1)) :
      (1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) ≤ Γ_tilde x_r := by
    rw [Matrix.le_iff, show Γ_tilde x_r - (1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) =
      ‖x_r‖ ^ 2 • (1 : Matrix (Fin 1) (Fin 1) ℝ) from by ext i j; simp [Γ_tilde]; ring]
    exact Matrix.PosDef.one.posSemidef.smul (sq_nonneg _)
  exact ⟨G_tilde, Γ_tilde, hne,
    isProbabilityMeasure_cesReducedPosterior_of_loewner measurable_id hΓ_m one_pos hloewner
      !![1; 0] (WithLp.toLp 2 fun _ ↦ 0)⟩

end CalibrateEmulateSample

end Papers.arxiv_2605_21717
