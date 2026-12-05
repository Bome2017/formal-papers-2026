module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joonas Lahtinen and Alexandra Koulouri,
   "Overview of Bayesian Solvers in EEG Distributed Source Models: Prior Selection, Algorithmic
   Implementation, and Depth Bias Reduction", arXiv:2604.05913 (v1),
   https://arxiv.org/abs/2604.05913v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Papers.arxiv_2604_05913.ForwardModel
public import Papers.arxiv_2604_05913.GaussianScaleMixtures

/-!
# Conditionally Gaussian Joint Posterior, Weighted MNE, and IAS Algorithm

This module formalizes the Weighted Gaussian (`wMNE`) and Weighted Conditionally Gaussian (`wCG`)
objectives of Table 2, the Conditionally Gaussian joint posterior with
Generalized Gamma hyperprior (Section 2.2.1, lines 246--259), and Algorithm 1
(`\label{algo:IAS_CG}`, lines 261--321, Iterative Alternating Sequential estimation) from Joonas
Lahtinen and Alexandra Koulouri, *Overview of Bayesian Solvers in EEG Distributed Source Models:
Prior Selection, Algorithmic Implementation, and Depth Bias Reduction* (`arXiv:2604.05913v1`).
Hyperparameters `α, β : Fin n → ℝ` are indexed per dipole location so both uniform-hyperparameter
Conditionally Gaussian models and depth-weighted `wCG` models are covered simultaneously.

## Main declarations

### Weighted Gaussian (`wMNE`) and Conditionally Gaussian joint posterior (`wCG`)
* `weightedGaussianObjective`, `wmneEstimate`,
  `wmneEstimate_eq_primal`,
  `weightedGaussianObjective_strict_min`,
  `isMinOn_weightedGaussianObjective_iff`: Weighted Gaussian (`wMNE`, Table 2)
  cost function, dual Woodbury estimator, primal normal-equation equivalence, and unique global
  optimality.
* `cgJointDensity`, `cgJointObjective`,
  `cgJointNormConst`, `cgJointDensity_eq_const_mul_exp`,
  `neg_log_cgJointDensity_eq`,
  `isMaxOn_cgJointDensity_iff_isMinOn_cgJointObjective`: Conditionally Gaussian
  joint density with Generalized Gamma hyperprior and exact negative log-posterior decomposition.

### Iterative Alternating Sequential
* `cgIasXUpdate`, `cgIasXUpdate_eq_dual`,
  `cgJointObjective_strict_min_x`,
  `isMinOn_cgJointObjective_x_iff`: Step 1 closed-form `x`-update and strict
  global optimality.
* `cgGammaBlockPenalty`, `hasDerivAt_cgGammaBlockPenalty`,
  `stationarity_cgGammaBlockPenalty_of_isLocalMin`: Step 2 single-block negative
  log-hyperposterior and exact scalar derivative / stationarity equation.
* `cgIasGammaUpdateGa`, `cgIasGammaUpdateGa_eq_gigMode`,
  `cgIasGammaUpdateGa_pos`, `cgIasGammaUpdateGa_stationarity`,
  `cgGammaBlockPenalty_strict_min_ga`,
  `isMinOn_cgGammaBlockPenalty_ga_iff`: `s = 1` Gamma hyperprior closed-form
  `γ_k`-update and strict global optimality on `(0, ∞)`.
* `cgIasGammaUpdateIG`, `cgIasGammaUpdateIG_pos`,
  `cgIasGammaUpdateIG_stationarity`,
  `cgGammaBlockPenalty_strict_min_ig`,
  `isMinOn_cgGammaBlockPenalty_ig_iff`,
  `cgIasGammaPaperLine311`,
  `cgIasGammaPaperLine311_counterexample`: repaired `s = -1` Inverse-Gamma
  `γ_k`-update, strict global optimality on `(0, ∞)`, and concrete discrepancy witnesses for the
  printed denominator `α - (d + 2) / 2`.
* `cgIasStepGa`, `cgIasStepIG`,
  `cgJointObjective_cgIasStepGa_le`,
  `cgJointObjective_cgIasStepIG_le`,
  `antitone_cgJointObjective_iterate_cgIasStepGa`,
  `antitone_cgJointObjective_iterate_cgIasStepIG`: full IAS iterations and
  monotone joint-objective descent.

## Source correspondence

* `\label{sub:CG}` (Section 2.2.1, lines 246--321): Conditionally Gaussian joint posterior and IAS.
* `\label{tab:map-costs}` (Table 2, lines 926--945): `wMNE` (`weightedGaussianObjective`) and
  `wCG` (`cgJointObjective`).

## Formalization Notes

* In `\label{algo:IAS_CG}` (line 311, `s = -1` Inverse-Gamma branch), the denominator is printed as
  `α - (d + 2) / 2` instead of `α + (d + 2) / 2`; `cgIasGammaPaperLine311_counterexample` shows
  both that valid parameters (`d = 2, α = 3 / 2, β = 1, ‖x_k‖² = 1`) yield `-3 < 0` outside
  `(0, ∞)` and that even when `α > (d + 2) / 2` (`d = 2, α = 4, β = 1, ‖x_k‖² = 4`), the printed
  value `3 / 2` fails to minimize `cgGammaBlockPenalty` (true unique minimizer `1 / 2`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2604_05913

open MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped Matrix RealInnerProductSpace BigOperators

section WeightedGaussianAndJointPosterior

/-- Weighted Gaussian (`wMNE`) regularized least-squares objective (`\label{tab:map-costs}`,
line 927): `½ (y - L x)ᵀ Γ_ξ⁻¹ (y - L x) + ∑ k, w_k ‖x_k‖₂²`. -/
def weightedGaussianObjective {m n d : ℕ} (L : Matrix (Fin m) (Fin n × Fin d) ℝ)
    (Γξ : Matrix (Fin m) (Fin m) ℝ) (w : Fin n → ℝ) (y : Fin m → ℝ)
    (x : Fin n × Fin d → ℝ) : ℝ :=
  (1 / 2) * noiseMisfitSq Γξ (y - L *ᵥ x) + ∑ k : Fin n, w k * ‖dipoleBlock x k‖ ^ 2

theorem weightedGaussianObjective_def {m n d : ℕ} (L : Matrix (Fin m) (Fin n × Fin d) ℝ)
    (Γξ : Matrix (Fin m) (Fin m) ℝ) (w : Fin n → ℝ) (y : Fin m → ℝ)
    (x : Fin n × Fin d → ℝ) :
    weightedGaussianObjective L Γξ w y x =
      (1 / 2) * noiseMisfitSq Γξ (y - L *ᵥ x) + ∑ k : Fin n, w k * ‖dipoleBlock x k‖ ^ 2 := rfl

/-- Closed-form dual Woodbury `wMNE` estimator with prior covariance `diag((2 w_k)⁻¹) ⊗ I_d`. -/
def wmneEstimate {m n d : ℕ} (L : Matrix (Fin m) (Fin n × Fin d) ℝ)
    (Γξ : Matrix (Fin m) (Fin m) ℝ) (w : Fin n → ℝ) (y : Fin m → ℝ) : Fin n × Fin d → ℝ :=
  (blockDiagMatrix d (fun k ↦ (2 * w k)⁻¹) * Lᵀ) *ᵥ
    ((L * blockDiagMatrix d (fun k ↦ (2 * w k)⁻¹) * Lᵀ + Γξ)⁻¹ *ᵥ y)

theorem wmneEstimate_def {m n d : ℕ} (L : Matrix (Fin m) (Fin n × Fin d) ℝ)
    (Γξ : Matrix (Fin m) (Fin m) ℝ) (w : Fin n → ℝ) (y : Fin m → ℝ) :
    wmneEstimate L Γξ w y =
      (blockDiagMatrix d (fun k ↦ (2 * w k)⁻¹) * Lᵀ) *ᵥ
        ((L * blockDiagMatrix d (fun k ↦ (2 * w k)⁻¹) * Lᵀ + Γξ)⁻¹ *ᵥ y) := rfl

/-- Primal-dual equivalence for `wmneEstimate`: when `Γ_ξ.PosDef` and `∀ k, 0 < w k`, the dual
estimator equals `(Lᵀ Γ_ξ⁻¹ L + diag(2 w) ⊗ I_d)⁻¹ Lᵀ Γ_ξ⁻¹ y`. -/
theorem wmneEstimate_eq_primal {m n d : ℕ} (L : Matrix (Fin m) (Fin n × Fin d) ℝ)
    {Γξ : Matrix (Fin m) (Fin m) ℝ} (hΓξ : Γξ.PosDef)
    {w : Fin n → ℝ} (hw : ∀ k, 0 < w k) (y : Fin m → ℝ) :
    wmneEstimate L Γξ w y =
      (Lᵀ * Γξ⁻¹ * L + blockDiagMatrix d (fun k ↦ 2 * w k))⁻¹ *ᵥ
        (Lᵀ *ᵥ (Γξ⁻¹ *ᵥ y)) := by
  have h2w : ∀ k, 0 < (2 * w k)⁻¹ := fun k ↦ inv_pos.mpr (mul_pos two_pos (hw k))
  have hΓx : (blockDiagMatrix d (fun k ↦ (2 * w k)⁻¹)).PosDef := posDef_blockDiagMatrix h2w
  have hinv : (blockDiagMatrix d (fun k ↦ (2 * w k)⁻¹))⁻¹ =
      blockDiagMatrix d (fun k ↦ 2 * w k) := by
    rw [blockDiagMatrix_inv (fun k ↦ (h2w k).ne')]
    simp only [inv_inv]
  have hpush := regularizedLS_pushThrough L hΓξ hΓx
  rw [hinv] at hpush
  calc wmneEstimate L Γξ w y
      = (blockDiagMatrix d (fun k ↦ (2 * w k)⁻¹) * Lᵀ *
          (L * blockDiagMatrix d (fun k ↦ (2 * w k)⁻¹) * Lᵀ + Γξ)⁻¹) *ᵥ y := by
        rw [wmneEstimate_def, Matrix.mulVec_mulVec]
    _ = ((Lᵀ * Γξ⁻¹ * L + blockDiagMatrix d (fun k ↦ 2 * w k))⁻¹ * Lᵀ * Γξ⁻¹) *ᵥ y := by
        rw [← hpush]
    _ = (Lᵀ * Γξ⁻¹ * L + blockDiagMatrix d (fun k ↦ 2 * w k))⁻¹ *ᵥ
          (Lᵀ *ᵥ (Γξ⁻¹ *ᵥ y)) := by
        rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]

/-- Strict global optimality of `wmneEstimate` for `weightedGaussianObjective` when `Γ_ξ.PosDef`
and `∀ k, 0 < w k`. -/
theorem weightedGaussianObjective_strict_min {m n d : ℕ} (L : Matrix (Fin m) (Fin n × Fin d) ℝ)
    {Γξ : Matrix (Fin m) (Fin m) ℝ} (hΓξ : Γξ.PosDef)
    {w : Fin n → ℝ} (hw : ∀ k, 0 < w k) (y : Fin m → ℝ) {x : Fin n × Fin d → ℝ}
    (hx : x ≠ wmneEstimate L Γξ w y) :
    weightedGaussianObjective L Γξ w y (wmneEstimate L Γξ w y) <
      weightedGaussianObjective L Γξ w y x := by
  have h2w : ∀ k, 0 < (2 * w k)⁻¹ := fun k ↦ inv_pos.mpr (mul_pos two_pos (hw k))
  have hΓx : (blockDiagMatrix d (fun k ↦ (2 * w k)⁻¹)).PosDef := posDef_blockDiagMatrix h2w
  have hinv : (blockDiagMatrix d (fun k ↦ (2 * w k)⁻¹))⁻¹ =
      blockDiagMatrix d (fun k ↦ 2 * w k) := by
    rw [blockDiagMatrix_inv (fun k ↦ (h2w k).ne')]
    simp only [inv_inv]
  have hopt := (regularizedLS_optimality L hΓξ hΓx y).1
  have hobj : ∀ z : Fin n × Fin d → ℝ,
      weightedGaussianObjective L Γξ w y z =
        (1 / 2 : ℝ) * ((y - L *ᵥ z) ⬝ᵥ (Γξ⁻¹ *ᵥ (y - L *ᵥ z))) +
          (1 / 2 : ℝ) * (z ⬝ᵥ ((blockDiagMatrix d (fun k ↦ (2 * w k)⁻¹))⁻¹ *ᵥ z)) := by
    intro z
    rw [weightedGaussianObjective_def, noiseMisfitSq_def, hinv, dotProduct_blockDiagMatrix_mulVec]
    congr 1
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hobj, hobj, wmneEstimate_eq_primal L hΓξ hw y, ← hinv]
  exact hopt x (by rwa [hinv, ← wmneEstimate_eq_primal L hΓξ hw y])

/-- Exact characterization of global minimizers of `weightedGaussianObjective`. -/
theorem isMinOn_weightedGaussianObjective_iff {m n d : ℕ} (L : Matrix (Fin m) (Fin n × Fin d) ℝ)
    {Γξ : Matrix (Fin m) (Fin m) ℝ} (hΓξ : Γξ.PosDef)
    {w : Fin n → ℝ} (hw : ∀ k, 0 < w k) (y : Fin m → ℝ) (xhat : Fin n × Fin d → ℝ) :
    IsMinOn (weightedGaussianObjective L Γξ w y) Set.univ xhat ↔
      xhat = wmneEstimate L Γξ w y := by
  rw [isMinOn_univ_iff]
  refine ⟨fun hmin ↦ ?_, fun h ↦ h ▸ fun z ↦ ?_⟩
  · by_contra hne
    linarith [weightedGaussianObjective_strict_min L hΓξ hw y hne, hmin (wmneEstimate L Γξ w y)]
  · exact (eq_or_ne z (wmneEstimate L Γξ w y)).elim (fun hz ↦ hz ▸ le_rfl) fun hz ↦
      (weightedGaussianObjective_strict_min L hΓξ hw y hz).le

/-- Unnormalized Conditionally Gaussian joint density `p(y ∣ x) p(x ∣ γ) p(γ)` (Section 2.2.1,
lines 249--251) with per-location Generalized Gamma hyperparameters `α_k, β_k` and shape power
`s`. -/
def cgJointDensity {m n d : ℕ} (L : Matrix (Fin m) (Fin n × Fin d) ℝ)
    (Γξ : Matrix (Fin m) (Fin m) ℝ) (α β : Fin n → ℝ) (s : ℝ)
    (y : Fin m → ℝ) (x : Fin n × Fin d → ℝ) (γ : Fin n → ℝ) : ℝ :=
  eegGaussianLikelihood L 0 Γξ x y *
    ∏ k : Fin n,
      (TauCeti.Probability.multivariateGaussianPDFReal 0
          (γ k • (1 : Matrix (Fin d) (Fin d) ℝ)) (dipoleBlock x k) *
        TauCeti.Probability.generalizedGammaPDFReal (α k) s (β k) (γ k))

theorem cgJointDensity_def {m n d : ℕ} (L : Matrix (Fin m) (Fin n × Fin d) ℝ)
    (Γξ : Matrix (Fin m) (Fin m) ℝ) (α β : Fin n → ℝ) (s : ℝ)
    (y : Fin m → ℝ) (x : Fin n × Fin d → ℝ) (γ : Fin n → ℝ) :
    cgJointDensity L Γξ α β s y x γ =
      eegGaussianLikelihood L 0 Γξ x y *
        ∏ k : Fin n,
          (TauCeti.Probability.multivariateGaussianPDFReal 0
              (γ k • (1 : Matrix (Fin d) (Fin d) ℝ)) (dipoleBlock x k) *
            TauCeti.Probability.generalizedGammaPDFReal (α k) s (β k) (γ k)) := rfl

/-- Nonnegativity of `cgJointDensity` for all arguments. -/
theorem cgJointDensity_nonneg {m n d : ℕ} (L : Matrix (Fin m) (Fin n × Fin d) ℝ)
    (Γξ : Matrix (Fin m) (Fin m) ℝ) (α β : Fin n → ℝ) (s : ℝ)
    (y : Fin m → ℝ) (x : Fin n × Fin d → ℝ) (γ : Fin n → ℝ) :
    0 ≤ cgJointDensity L Γξ α β s y x γ := by
  rw [cgJointDensity_def]
  exact mul_nonneg (eegGaussianLikelihood_nonneg L 0 Γξ x y)
    (Finset.prod_nonneg fun k _ ↦ mul_nonneg
      (multivariateGaussianPDFReal_nonneg _ _ _)
      (generalizedGammaPDFReal_nonneg _ _ _ _))

/-- Conditionally Gaussian (`wCG`) negative log-posterior MAP objective (Section 2.2.1,
lines 253--257, and Table 2 `\label{tab:map-costs}`, line 941). -/
def cgJointObjective {m n d : ℕ} (L : Matrix (Fin m) (Fin n × Fin d) ℝ)
    (Γξ : Matrix (Fin m) (Fin m) ℝ) (α β : Fin n → ℝ) (s : ℝ)
    (y : Fin m → ℝ) (x : Fin n × Fin d → ℝ) (γ : Fin n → ℝ) : ℝ :=
  (1 / 2) * noiseMisfitSq Γξ (y - L *ᵥ x) +
    ∑ k : Fin n, (‖dipoleBlock x k‖ ^ 2 / (2 * γ k) + (γ k / β k) ^ s -
      (s * α k - ((d : ℝ) + 2) / 2) * Real.log (γ k))

theorem cgJointObjective_def {m n d : ℕ} (L : Matrix (Fin m) (Fin n × Fin d) ℝ)
    (Γξ : Matrix (Fin m) (Fin m) ℝ) (α β : Fin n → ℝ) (s : ℝ)
    (y : Fin m → ℝ) (x : Fin n × Fin d → ℝ) (γ : Fin n → ℝ) :
    cgJointObjective L Γξ α β s y x γ =
      (1 / 2) * noiseMisfitSq Γξ (y - L *ᵥ x) +
        ∑ k : Fin n, (‖dipoleBlock x k‖ ^ 2 / (2 * γ k) + (γ k / β k) ^ s -
          (s * α k - ((d : ℝ) + 2) / 2) * Real.log (γ k)) := rfl

/-- `(x, γ)`-independent normalizing prefactor relating `cgJointDensity` to
`exp (-cgJointObjective)`. -/
def cgJointNormConst {n : ℕ} (m d : ℕ) (Γξ : Matrix (Fin m) (Fin m) ℝ)
    (α β : Fin n → ℝ) (s : ℝ) : ℝ :=
  ((2 * π) ^ m * Γξ.det) ^ (-(1 : ℝ) / 2) *
    ∏ k : Fin n,
      ((2 * π) ^ (-(d : ℝ) / 2) * (|s| / (β k ^ (s * α k) * Real.Gamma (α k))))

theorem cgJointNormConst_def {n : ℕ} (m d : ℕ) (Γξ : Matrix (Fin m) (Fin m) ℝ)
    (α β : Fin n → ℝ) (s : ℝ) :
    cgJointNormConst m d Γξ α β s =
      ((2 * π) ^ m * Γξ.det) ^ (-(1 : ℝ) / 2) *
        ∏ k : Fin n,
          ((2 * π) ^ (-(d : ℝ) / 2) * (|s| / (β k ^ (s * α k) * Real.Gamma (α k)))) := rfl

/-- Strict positivity of `cgJointNormConst` for positive-definite `Γ_ξ`, positive `α_k, β_k`, and
`s ≠ 0`. -/
theorem cgJointNormConst_pos {m n : ℕ} (d : ℕ) {Γξ : Matrix (Fin m) (Fin m) ℝ} (hΓξ : Γξ.PosDef)
    {α β : Fin n → ℝ} (hα : ∀ k, 0 < α k) (hβ : ∀ k, 0 < β k) {s : ℝ} (hs : s ≠ 0) :
    0 < cgJointNormConst m d Γξ α β s := by
  rw [cgJointNormConst_def]
  refine mul_pos (Real.rpow_pos_of_pos (mul_pos (by positivity) hΓξ.det_pos) _)
    (Finset.prod_pos fun k _ ↦ mul_pos (Real.rpow_pos_of_pos (by positivity) _)
      (div_pos (abs_pos.mpr hs)
        (mul_pos (Real.rpow_pos_of_pos (hβ k) _) (Real.Gamma_pos_of_pos (hα k)))))

/-- Exact exponential decomposition of `cgJointDensity` (Section 2.2.1, lines 252--257):
`cgJointDensity = cgJointNormConst * exp (-cgJointObjective)`. -/
theorem cgJointDensity_eq_const_mul_exp {m n d : ℕ} (L : Matrix (Fin m) (Fin n × Fin d) ℝ)
    {Γξ : Matrix (Fin m) (Fin m) ℝ} (hΓξ : Γξ.PosDef)
    {α β : Fin n → ℝ} (hα : ∀ k, 0 < α k) (hβ : ∀ k, 0 < β k)
    {s : ℝ} (hs : s ≠ 0) (y : Fin m → ℝ) (x : Fin n × Fin d → ℝ)
    {γ : Fin n → ℝ} (hγ : ∀ k, 0 < γ k) :
    cgJointDensity L Γξ α β s y x γ =
      cgJointNormConst m d Γξ α β s * Real.exp (-cgJointObjective L Γξ α β s y x γ) := by
  have hblock : ∀ k : Fin n,
      multivariateGaussianPDFReal 0 (γ k • (1 : Matrix (Fin d) (Fin d) ℝ)) (dipoleBlock x k) *
          generalizedGammaPDFReal (α k) s (β k) (γ k) =
        ((2 * π) ^ (-(d : ℝ) / 2) * (|s| / (β k ^ (s * α k) * Real.Gamma (α k)))) *
          Real.exp (-(‖dipoleBlock x k‖ ^ 2 / (2 * γ k) + (γ k / β k) ^ s -
            (s * α k - ((d : ℝ) + 2) / 2) * Real.log (γ k))) := by
    intro k
    rw [multivariateGaussianPDFReal_smul_one 0 (hγ k) (dipoleBlock x k), sub_zero,
      Fintype.card_fin, generalizedGammaPDFReal_eq_exp_form (hα k) hs (hβ k) (hγ k),
      Real.mul_rpow (by positivity) (hγ k).le, Real.rpow_def_of_pos (hγ k) (-(d : ℝ) / 2),
      ← Real.div_rpow (hγ k).le (hβ k).le s]
    have hexp : Real.exp (Real.log (γ k) * (-(d : ℝ) / 2)) *
        Real.exp (-‖dipoleBlock x k‖ ^ 2 / (2 * γ k)) *
        Real.exp (-((γ k / β k) ^ s) + (s * α k - 1) * Real.log (γ k)) =
        Real.exp (-(‖dipoleBlock x k‖ ^ 2 / (2 * γ k) + (γ k / β k) ^ s -
          (s * α k - ((d : ℝ) + 2) / 2) * Real.log (γ k))) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1; ring
    calc (2 * π) ^ (-(d : ℝ) / 2) * Real.exp (Real.log (γ k) * (-(d : ℝ) / 2)) *
          Real.exp (-‖dipoleBlock x k‖ ^ 2 / (2 * γ k)) *
          (|s| / (β k ^ (s * α k) * Real.Gamma (α k)) *
            Real.exp (-((γ k / β k) ^ s) + (s * α k - 1) * Real.log (γ k)))
        = ((2 * π) ^ (-(d : ℝ) / 2) * (|s| / (β k ^ (s * α k) * Real.Gamma (α k)))) *
            (Real.exp (Real.log (γ k) * (-(d : ℝ) / 2)) *
              Real.exp (-‖dipoleBlock x k‖ ^ 2 / (2 * γ k)) *
              Real.exp (-((γ k / β k) ^ s) + (s * α k - 1) * Real.log (γ k))) := by ring
      _ = _ := by rw [hexp]
  rw [cgJointDensity_def, eegGaussianLikelihood_eq L 0 hΓξ x y, sub_zero,
    cgJointNormConst_def, cgJointObjective_def]
  simp_rw [hblock, Finset.prod_mul_distrib, ← Real.exp_sum]
  rw [show -((1 / 2) * noiseMisfitSq Γξ (y - L *ᵥ x) +
      ∑ k : Fin n, (‖dipoleBlock x k‖ ^ 2 / (2 * γ k) + (γ k / β k) ^ s -
        (s * α k - ((d : ℝ) + 2) / 2) * Real.log (γ k))) =
      -(1 / 2) * noiseMisfitSq Γξ (y - L *ᵥ x) +
        ∑ k : Fin n, -(‖dipoleBlock x k‖ ^ 2 / (2 * γ k) + (γ k / β k) ^ s -
          (s * α k - ((d : ℝ) + 2) / 2) * Real.log (γ k)) by
    rw [Finset.sum_neg_distrib]; ring]
  rw [Real.exp_add]; ring

/-- Strict positivity of `cgJointDensity` on the positive hyperparameter orthant `∀ k, 0 < γ k`. -/
theorem cgJointDensity_pos {m n d : ℕ} (L : Matrix (Fin m) (Fin n × Fin d) ℝ)
    {Γξ : Matrix (Fin m) (Fin m) ℝ} (hΓξ : Γξ.PosDef)
    {α β : Fin n → ℝ} (hα : ∀ k, 0 < α k) (hβ : ∀ k, 0 < β k)
    {s : ℝ} (hs : s ≠ 0) (y : Fin m → ℝ) (x : Fin n × Fin d → ℝ)
    {γ : Fin n → ℝ} (hγ : ∀ k, 0 < γ k) :
    0 < cgJointDensity L Γξ α β s y x γ := by
  rw [cgJointDensity_eq_const_mul_exp L hΓξ hα hβ hs y x hγ]
  exact mul_pos (cgJointNormConst_pos d hΓξ hα hβ hs) (Real.exp_pos _)

/-- Exact negative log-joint-posterior identity (Section 2.2.1, lines 253--257):
`-log (cgJointDensity L Γξ α β s y x γ) = cgJointObjective L Γξ α β s y x γ - log const`. -/
theorem neg_log_cgJointDensity_eq {m n d : ℕ} (L : Matrix (Fin m) (Fin n × Fin d) ℝ)
    {Γξ : Matrix (Fin m) (Fin m) ℝ} (hΓξ : Γξ.PosDef)
    {α β : Fin n → ℝ} (hα : ∀ k, 0 < α k) (hβ : ∀ k, 0 < β k)
    {s : ℝ} (hs : s ≠ 0) (y : Fin m → ℝ) (x : Fin n × Fin d → ℝ)
    {γ : Fin n → ℝ} (hγ : ∀ k, 0 < γ k) :
    -Real.log (cgJointDensity L Γξ α β s y x γ) =
      cgJointObjective L Γξ α β s y x γ - Real.log (cgJointNormConst m d Γξ α β s) := by
  have hC := cgJointNormConst_pos d hΓξ hα hβ hs
  rw [cgJointDensity_eq_const_mul_exp L hΓξ hα hβ hs y x hγ,
    Real.log_mul hC.ne' (Real.exp_pos _).ne', Real.log_exp]; ring

/-- Joint MAP equivalence: maximizing `cgJointDensity` over `{p | ∀ k, 0 < p.2 k}` is equivalent to
minimizing `cgJointObjective` over `{p | ∀ k, 0 < p.2 k}`. -/
theorem isMaxOn_cgJointDensity_iff_isMinOn_cgJointObjective {m n d : ℕ}
    (L : Matrix (Fin m) (Fin n × Fin d) ℝ)
    {Γξ : Matrix (Fin m) (Fin m) ℝ} (hΓξ : Γξ.PosDef)
    {α β : Fin n → ℝ} (hα : ∀ k, 0 < α k) (hβ : ∀ k, 0 < β k)
    {s : ℝ} (hs : s ≠ 0) (y : Fin m → ℝ)
    {phat : (Fin n × Fin d → ℝ) × (Fin n → ℝ)} (hγhat : ∀ k, 0 < phat.2 k) :
    IsMaxOn (fun p : (Fin n × Fin d → ℝ) × (Fin n → ℝ) ↦
        cgJointDensity L Γξ α β s y p.1 p.2) {p | ∀ k, 0 < p.2 k} phat ↔
      IsMinOn (fun p : (Fin n × Fin d → ℝ) × (Fin n → ℝ) ↦
        cgJointObjective L Γξ α β s y p.1 p.2) {p | ∀ k, 0 < p.2 k} phat := by
  have hC := cgJointNormConst_pos d hΓξ hα hβ hs
  simp only [isMaxOn_iff, isMinOn_iff, Set.mem_ofPred_eq]
  refine ⟨fun h p hp ↦ ?_, fun h p hp ↦ ?_⟩
  · have hle := h p hp
    rw [cgJointDensity_eq_const_mul_exp L hΓξ hα hβ hs y p.1 hp,
      cgJointDensity_eq_const_mul_exp L hΓξ hα hβ hs y phat.1 hγhat,
      mul_le_mul_iff_right₀ hC, Real.exp_le_exp] at hle
    linarith
  · have hle := h p hp
    rw [cgJointDensity_eq_const_mul_exp L hΓξ hα hβ hs y p.1 hp,
      cgJointDensity_eq_const_mul_exp L hΓξ hα hβ hs y phat.1 hγhat,
      mul_le_mul_iff_right₀ hC, Real.exp_le_exp]
    linarith

end WeightedGaussianAndJointPosterior

section IASConditionallyGaussian

/-- Closed-form Step 1 `x`-update of `\label{algo:IAS_CG}` (lines 265 and 305):
`(Lᵀ Γ_ξ⁻¹ L + Γ_x⁻¹)⁻¹ Lᵀ Γ_ξ⁻¹ y` with `Γ_x = blockDiagMatrix d γ`. -/
def cgIasXUpdate {m n d : ℕ} (L : Matrix (Fin m) (Fin n × Fin d) ℝ)
    (Γξ : Matrix (Fin m) (Fin m) ℝ) (γ : Fin n → ℝ) (y : Fin m → ℝ) : Fin n × Fin d → ℝ :=
  (Lᵀ * Γξ⁻¹ * L + (blockDiagMatrix d γ)⁻¹)⁻¹ *ᵥ (Lᵀ *ᵥ (Γξ⁻¹ *ᵥ y))

theorem cgIasXUpdate_def {m n d : ℕ} (L : Matrix (Fin m) (Fin n × Fin d) ℝ)
    (Γξ : Matrix (Fin m) (Fin m) ℝ) (γ : Fin n → ℝ) (y : Fin m → ℝ) :
    cgIasXUpdate L Γξ γ y =
      (Lᵀ * Γξ⁻¹ * L + (blockDiagMatrix d γ)⁻¹)⁻¹ *ᵥ (Lᵀ *ᵥ (Γξ⁻¹ *ᵥ y)) := rfl

/-- Dual Woodbury representation of `cgIasXUpdate`:
`Γ_x Lᵀ (L Γ_x Lᵀ + Γ_ξ)⁻¹ y` when `Γ_ξ.PosDef` and `∀ k, 0 < γ k`. -/
theorem cgIasXUpdate_eq_dual {m n d : ℕ} (L : Matrix (Fin m) (Fin n × Fin d) ℝ)
    {Γξ : Matrix (Fin m) (Fin m) ℝ} (hΓξ : Γξ.PosDef)
    {γ : Fin n → ℝ} (hγ : ∀ k, 0 < γ k) (y : Fin m → ℝ) :
    cgIasXUpdate L Γξ γ y =
      (blockDiagMatrix d γ * Lᵀ) *ᵥ ((L * blockDiagMatrix d γ * Lᵀ + Γξ)⁻¹ *ᵥ y) := by
  have hpush := regularizedLS_pushThrough L hΓξ (posDef_blockDiagMatrix hγ)
  calc cgIasXUpdate L Γξ γ y
      = ((Lᵀ * Γξ⁻¹ * L + (blockDiagMatrix d γ)⁻¹)⁻¹ * Lᵀ * Γξ⁻¹) *ᵥ y := by
        rw [cgIasXUpdate_def, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    _ = (blockDiagMatrix d γ * Lᵀ * (L * blockDiagMatrix d γ * Lᵀ + Γξ)⁻¹) *ᵥ y := by rw [hpush]
    _ = (blockDiagMatrix d γ * Lᵀ) *ᵥ ((L * blockDiagMatrix d γ * Lᵀ + Γξ)⁻¹ *ᵥ y) := by
        rw [Matrix.mulVec_mulVec]

/-- Unique global strict optimality of `cgIasXUpdate` for `x ↦ cgJointObjective L Γξ α β s y x γ`
when `Γ_ξ.PosDef` and `∀ k, 0 < γ k`. -/
theorem cgJointObjective_strict_min_x {m n d : ℕ} (L : Matrix (Fin m) (Fin n × Fin d) ℝ)
    {Γξ : Matrix (Fin m) (Fin m) ℝ} (hΓξ : Γξ.PosDef)
    (α β : Fin n → ℝ) (s : ℝ) (y : Fin m → ℝ)
    {γ : Fin n → ℝ} (hγ : ∀ k, 0 < γ k) {x : Fin n × Fin d → ℝ}
    (hx : x ≠ cgIasXUpdate L Γξ γ y) :
    cgJointObjective L Γξ α β s y (cgIasXUpdate L Γξ γ y) γ <
      cgJointObjective L Γξ α β s y x γ := by
  have hΓx : (blockDiagMatrix d γ).PosDef := posDef_blockDiagMatrix hγ
  have hopt := (regularizedLS_optimality L hΓξ hΓx y).1 x (by rwa [← cgIasXUpdate_def])
  dsimp only at hopt
  rw [← cgIasXUpdate_def] at hopt
  have hinv := blockDiagMatrix_inv (d := d) (fun k ↦ (hγ k).ne')
  have hquad : ∀ z : Fin n × Fin d → ℝ,
      (1 / 2 : ℝ) * (z ⬝ᵥ ((blockDiagMatrix d γ)⁻¹ *ᵥ z)) =
        ∑ k : Fin n, ‖dipoleBlock z k‖ ^ 2 / (2 * γ k) := by
    intro z
    rw [hinv, dotProduct_blockDiagMatrix_mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by field_simp [(hγ k).ne']
  have hsplit : ∀ z : Fin n × Fin d → ℝ,
      cgJointObjective L Γξ α β s y z γ =
        ((1 / 2 : ℝ) * ((y - L *ᵥ z) ⬝ᵥ (Γξ⁻¹ *ᵥ (y - L *ᵥ z))) +
          (1 / 2 : ℝ) * (z ⬝ᵥ ((blockDiagMatrix d γ)⁻¹ *ᵥ z))) +
        ∑ k : Fin n, ((γ k / β k) ^ s - (s * α k - ((d : ℝ) + 2) / 2) * Real.log (γ k)) := by
    intro z
    rw [cgJointObjective_def, noiseMisfitSq_def, hquad, add_assoc]
    congr 1
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hsplit, hsplit]
  linarith

/-- Exact characterization of Step 1 global minimizers of `x ↦ cgJointObjective L Γξ α β s y x γ`.
-/
theorem isMinOn_cgJointObjective_x_iff {m n d : ℕ} (L : Matrix (Fin m) (Fin n × Fin d) ℝ)
    {Γξ : Matrix (Fin m) (Fin m) ℝ} (hΓξ : Γξ.PosDef)
    (α β : Fin n → ℝ) (s : ℝ) (y : Fin m → ℝ)
    {γ : Fin n → ℝ} (hγ : ∀ k, 0 < γ k) (xhat : Fin n × Fin d → ℝ) :
    IsMinOn (fun x ↦ cgJointObjective L Γξ α β s y x γ) Set.univ xhat ↔
      xhat = cgIasXUpdate L Γξ γ y := by
  rw [isMinOn_univ_iff]
  refine ⟨fun hmin ↦ ?_, fun h ↦ h ▸ fun z ↦ ?_⟩
  · by_contra hne
    linarith [cgJointObjective_strict_min_x L hΓξ α β s y hγ hne, hmin (cgIasXUpdate L Γξ γ y)]
  · exact (eq_or_ne z (cgIasXUpdate L Γξ γ y)).elim (fun hz ↦ hz ▸ le_rfl) fun hz ↦
      (cgJointObjective_strict_min_x L hΓξ α β s y hγ hz).le

/-- Single-block negative log-hyperposterior `‖x_k‖² / (2γ) + (γ / β)^s - (sα - (d + 2)/2) log γ`
optimized in Step 2 of `\label{algo:IAS_CG}` (lines 271--275). -/
def cgGammaBlockPenalty (d : ℕ) (α β s normSq γ : ℝ) : ℝ :=
  normSq / (2 * γ) + (γ / β) ^ s - (s * α - ((d : ℝ) + 2) / 2) * Real.log γ

theorem cgGammaBlockPenalty_def (d : ℕ) (α β s normSq γ : ℝ) :
    cgGammaBlockPenalty d α β s normSq γ =
      normSq / (2 * γ) + (γ / β) ^ s - (s * α - ((d : ℝ) + 2) / 2) * Real.log γ := rfl

/-- Blockwise decomposition of `cgJointObjective` into data misfit plus `∑ k, cgGammaBlockPenalty`.
-/
theorem cgJointObjective_eq_sum_cgGammaBlockPenalty {m n d : ℕ}
    (L : Matrix (Fin m) (Fin n × Fin d) ℝ) (Γξ : Matrix (Fin m) (Fin m) ℝ)
    (α β : Fin n → ℝ) (s : ℝ) (y : Fin m → ℝ) (x : Fin n × Fin d → ℝ) (γ : Fin n → ℝ) :
    cgJointObjective L Γξ α β s y x γ =
      (1 / 2) * noiseMisfitSq Γξ (y - L *ᵥ x) +
        ∑ k : Fin n, cgGammaBlockPenalty d (α k) (β k) s (‖dipoleBlock x k‖ ^ 2) (γ k) := rfl

/-- Exact scalar derivative of `cgGammaBlockPenalty d α β s normSq` at `γ > 0` for `β > 0`
(matching the negated log-posterior derivative of Section 2.2.1, lines 277--280 and 314--316). -/
theorem hasDerivAt_cgGammaBlockPenalty (d : ℕ) (α : ℝ) {β : ℝ} (hβ : 0 < β)
    (s normSq : ℝ) {γ : ℝ} (hγ : 0 < γ) :
    HasDerivAt (cgGammaBlockPenalty d α β s normSq)
      (-(normSq / (2 * γ ^ 2) - s * γ ^ (s - 1) / β ^ s + (s * α - ((d : ℝ) + 2) / 2) / γ)) γ := by
  have h1 : HasDerivAt (fun u : ℝ ↦ normSq / (2 * u)) (-(normSq / (2 * γ ^ 2))) γ := by
    have hinv := (hasDerivAt_inv hγ.ne').const_mul (normSq / 2)
    have hfun : (fun u : ℝ ↦ (normSq / 2) * u⁻¹) = fun u : ℝ ↦ normSq / (2 * u) := by
      funext u; ring
    rw [hfun] at hinv
    exact hinv.congr_deriv (by ring)
  have h2 : HasDerivAt (fun u : ℝ ↦ (u / β) ^ s) (s * γ ^ (s - 1) / β ^ s) γ := by
    have hrpow : HasDerivAt (fun u : ℝ ↦ u ^ s / β ^ s) (s * γ ^ (s - 1) / β ^ s) γ :=
      (Real.hasDerivAt_rpow_const (p := s) (Or.inl hγ.ne')).div_const (β ^ s)
    refine hrpow.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioi.mem_nhds hγ] with u (hu : 0 < u)
    exact Real.div_rpow hu.le hβ.le s
  have h3 : HasDerivAt (fun u : ℝ ↦ (s * α - ((d : ℝ) + 2) / 2) * Real.log u)
      ((s * α - ((d : ℝ) + 2) / 2) / γ) γ := by
    simpa only [div_eq_mul_inv] using
      (Real.hasDerivAt_log hγ.ne').const_mul (s * α - ((d : ℝ) + 2) / 2)
  have hcomb := (h1.add h2).sub h3
  change HasDerivAt (cgGammaBlockPenalty d α β s normSq) _ γ at hcomb
  exact hcomb.congr_deriv (by ring)

/-- Every local minimizer `γ > 0` of `cgGammaBlockPenalty` (with `β > 0`) satisfies the nonlinear
stationarity equation of lines 277--280 and 314--316. -/
theorem stationarity_cgGammaBlockPenalty_of_isLocalMin (d : ℕ) (α : ℝ) {β : ℝ} (hβ : 0 < β)
    (s normSq : ℝ) {γ : ℝ} (hγ : 0 < γ)
    (hmin : IsLocalMin (cgGammaBlockPenalty d α β s normSq) γ) :
    normSq / (2 * γ ^ 2) - s * γ ^ (s - 1) / β ^ s + (s * α - ((d : ℝ) + 2) / 2) / γ = 0 :=
  neg_eq_zero.mp (hmin.hasDerivAt_eq_zero (hasDerivAt_cgGammaBlockPenalty d α hβ s normSq hγ))

/-- Closed-form `γ_k`-update for the `s = 1` Gamma hyperprior (`\label{algo:IAS_CG}`, line 309). -/
def cgIasGammaUpdateGa (d : ℕ) (α β normSq : ℝ) : ℝ :=
  (β / 2) * (α - ((d : ℝ) + 2) / 2 +
    Real.sqrt ((α - ((d : ℝ) + 2) / 2) ^ 2 + 2 * normSq / β))

theorem cgIasGammaUpdateGa_def (d : ℕ) (α β normSq : ℝ) :
    cgIasGammaUpdateGa d α β normSq =
      (β / 2) * (α - ((d : ℝ) + 2) / 2 +
        Real.sqrt ((α - ((d : ℝ) + 2) / 2) ^ 2 + 2 * normSq / β)) := rfl

/-- Exact agreement between `cgIasGammaUpdateGa` and the GIG mode `gigMode (α - d/2) (2/β) normSq`
for `0 < β`. -/
theorem cgIasGammaUpdateGa_eq_gigMode (d : ℕ) (α : ℝ) {β : ℝ} (hβ : 0 < β) (normSq : ℝ) :
    cgIasGammaUpdateGa d α β normSq = gigMode (α - (d : ℝ) / 2) (2 / β) normSq := by
  rw [cgIasGammaUpdateGa_def, gigMode_def]
  have hq : α - (d : ℝ) / 2 - 1 = α - ((d : ℝ) + 2) / 2 := by ring
  have hab : 2 / β * normSq = 2 * normSq / β := by ring
  rw [hq, hab]; field_simp [hβ.ne']

/-- Strict positivity of `cgIasGammaUpdateGa` when `0 < β` and either `0 < normSq` or
`(d + 2) / 2 < α`. -/
theorem cgIasGammaUpdateGa_pos (d : ℕ) {α β normSq : ℝ} (hβ : 0 < β)
    (hpos : 0 < normSq ∨ ((d : ℝ) + 2) / 2 < α) :
    0 < cgIasGammaUpdateGa d α β normSq := by
  set p := α - ((d : ℝ) + 2) / 2
  rw [cgIasGammaUpdateGa_def]
  change 0 < (β / 2) * (p + Real.sqrt (p ^ 2 + 2 * normSq / β))
  rcases hpos with hns | hα
  · have hlt : |p| < Real.sqrt (p ^ 2 + 2 * normSq / β) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_lt_sqrt (sq_nonneg p) (lt_add_of_pos_right _ (by positivity))
    exact mul_pos (half_pos hβ) (by linarith [neg_abs_le p])
  · have hp : 0 < p := by dsimp [p]; linarith
    have hsqrt : 0 ≤ Real.sqrt (p ^ 2 + 2 * normSq / β) := Real.sqrt_nonneg _
    exact mul_pos (half_pos hβ) (by linarith)

private lemma cgIasGammaUpdateGa_quad_eq (d : ℕ) (α : ℝ) {β normSq : ℝ} (hβ : 0 < β)
    (hnorm : 0 ≤ normSq) :
    2 * (cgIasGammaUpdateGa d α β normSq) ^ 2 -
      2 * β * (α - ((d : ℝ) + 2) / 2) * cgIasGammaUpdateGa d α β normSq = β * normSq := by
  set p := α - ((d : ℝ) + 2) / 2
  set s := Real.sqrt (p ^ 2 + 2 * normSq / β)
  have hs2 : β * s ^ 2 = β * p ^ 2 + 2 * normSq := by
    rw [Real.sq_sqrt (by positivity)]; field_simp [hβ.ne']
  rw [cgIasGammaUpdateGa_def]
  change 2 * ((β / 2) * (p + s)) ^ 2 - 2 * β * p * ((β / 2) * (p + s)) = β * normSq
  linear_combination (β / 2) * hs2

/-- `cgIasGammaUpdateGa` satisfies the exact `s = 1` stationarity equation of lines 277--280 and
314--316. -/
theorem cgIasGammaUpdateGa_stationarity (d : ℕ) {α β normSq : ℝ} (hβ : 0 < β) (hnorm : 0 ≤ normSq)
    (hpos : 0 < normSq ∨ ((d : ℝ) + 2) / 2 < α) :
    let γstar := cgIasGammaUpdateGa d α β normSq
    normSq / (2 * γstar ^ 2) - 1 * γstar ^ ((1 : ℝ) - 1) / β ^ (1 : ℝ) +
      (1 * α - ((d : ℝ) + 2) / 2) / γstar = 0 := by
  intro γstar
  have hγ : 0 < γstar := cgIasGammaUpdateGa_pos d hβ hpos
  have hquad := cgIasGammaUpdateGa_quad_eq d α hβ hnorm
  change 2 * γstar ^ 2 - 2 * β * (α - ((d : ℝ) + 2) / 2) * γstar = β * normSq at hquad
  simp only [sub_self, Real.rpow_zero, Real.rpow_one, one_mul]
  field_simp [hβ.ne', hγ.ne']
  linear_combination -hquad

/-- Strict global optimality of `cgIasGammaUpdateGa` for `cgGammaBlockPenalty d α β 1 normSq` on
`(0, ∞)` when `0 < β`, `0 ≤ normSq`, and `0 < normSq ∨ (d + 2) / 2 < α`. -/
theorem cgGammaBlockPenalty_strict_min_ga (d : ℕ) {α β normSq : ℝ} (hβ : 0 < β)
    (hnorm : 0 ≤ normSq) (hpos : 0 < normSq ∨ ((d : ℝ) + 2) / 2 < α)
    {γ : ℝ} (hγ : 0 < γ) (hne : γ ≠ cgIasGammaUpdateGa d α β normSq) :
    cgGammaBlockPenalty d α β 1 normSq (cgIasGammaUpdateGa d α β normSq) <
      cgGammaBlockPenalty d α β 1 normSq γ := by
  set γstar := cgIasGammaUpdateGa d α β normSq
  have hγstar : 0 < γstar := cgIasGammaUpdateGa_pos d hβ hpos
  set p := α - ((d : ℝ) + 2) / 2
  have hquad := cgIasGammaUpdateGa_quad_eq d α hβ hnorm
  change 2 * γstar ^ 2 - 2 * β * p * γstar = β * normSq at hquad
  have hp_eq : p = γstar / β - normSq / (2 * γstar) := by
    field_simp [hβ.ne', hγstar.ne']; linear_combination -hquad
  have hlog1 := Real.log_lt_sub_one_of_pos (div_pos hγ hγstar)
    (by rw [ne_eq, div_eq_one_iff_eq hγstar.ne']; exact hne)
  have hlog2 := Real.log_le_sub_one_of_pos (div_pos hγstar hγ)
  rw [Real.log_div hγ.ne' hγstar.ne'] at hlog1
  rw [Real.log_div hγstar.ne' hγ.ne'] at hlog2
  rw [cgGammaBlockPenalty_def, cgGammaBlockPenalty_def]
  simp only [Real.rpow_one, one_mul]
  change normSq / (2 * γstar) + γstar / β - p * Real.log γstar <
    normSq / (2 * γ) + γ / β - p * Real.log γ
  have hdiff : (normSq / (2 * γ) + γ / β - p * Real.log γ) -
      (normSq / (2 * γstar) + γstar / β - p * Real.log γstar) =
      (γstar / β) * ((γ / γstar - 1) - (Real.log γ - Real.log γstar)) +
        (normSq / (2 * γstar)) * ((γstar / γ - 1) - (Real.log γstar - Real.log γ)) := by
    rw [hp_eq]; field_simp [hβ.ne', hγ.ne', hγstar.ne']; ring
  have hterm1 : 0 < (γstar / β) * ((γ / γstar - 1) - (Real.log γ - Real.log γstar)) :=
    mul_pos (div_pos hγstar hβ) (by linarith)
  have hterm2 : 0 ≤ (normSq / (2 * γstar)) * ((γstar / γ - 1) - (Real.log γstar - Real.log γ)) :=
    mul_nonneg (by positivity) (by linarith)
  linarith

/-- Exact characterization of global minimizers of `cgGammaBlockPenalty d α β 1 normSq` on
`(0, ∞)`. -/
theorem isMinOn_cgGammaBlockPenalty_ga_iff (d : ℕ) {α β normSq : ℝ} (hβ : 0 < β)
    (hnorm : 0 ≤ normSq) (hpos : 0 < normSq ∨ ((d : ℝ) + 2) / 2 < α)
    {γhat : ℝ} (hγhat : 0 < γhat) :
    IsMinOn (cgGammaBlockPenalty d α β 1 normSq) (Ioi 0) γhat ↔
      γhat = cgIasGammaUpdateGa d α β normSq := by
  have hγstar := cgIasGammaUpdateGa_pos d hβ hpos
  simp only [isMinOn_iff, mem_Ioi]
  refine ⟨fun hmin ↦ ?_, fun h ↦ h ▸ fun γ hγ ↦ ?_⟩
  · by_contra hne
    linarith [cgGammaBlockPenalty_strict_min_ga d hβ hnorm hpos hγhat hne,
      hmin (cgIasGammaUpdateGa d α β normSq) hγstar]
  · exact (eq_or_ne γ (cgIasGammaUpdateGa d α β normSq)).elim (fun heq ↦ heq ▸ le_rfl) fun hne ↦
      (cgGammaBlockPenalty_strict_min_ga d hβ hnorm hpos hγ hne).le

/-- Repaired closed-form `γ_k`-update for the `s = -1` Inverse-Gamma hyperprior
(repaired line 311 of `\label{algo:IAS_CG}`, with denominator `α + (d + 2) / 2`). -/
def cgIasGammaUpdateIG (d : ℕ) (α β normSq : ℝ) : ℝ :=
  (normSq / 2 + β) / (α + ((d : ℝ) + 2) / 2)

theorem cgIasGammaUpdateIG_def (d : ℕ) (α β normSq : ℝ) :
    cgIasGammaUpdateIG d α β normSq = (normSq / 2 + β) / (α + ((d : ℝ) + 2) / 2) := rfl

/-- Strict positivity of `cgIasGammaUpdateIG` for `0 < α`, `0 < β`, and `0 ≤ normSq`. -/
theorem cgIasGammaUpdateIG_pos (d : ℕ) {α β normSq : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hnorm : 0 ≤ normSq) : 0 < cgIasGammaUpdateIG d α β normSq := by
  rw [cgIasGammaUpdateIG_def]; positivity

/-- `cgIasGammaUpdateIG` satisfies the exact `s = -1` stationarity equation of lines 277--280 and
314--316. -/
theorem cgIasGammaUpdateIG_stationarity (d : ℕ) {α β normSq : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hnorm : 0 ≤ normSq) :
    let γstar := cgIasGammaUpdateIG d α β normSq
    normSq / (2 * γstar ^ 2) - (-1) * γstar ^ ((-1 : ℝ) - 1) / β ^ (-1 : ℝ) +
      ((-1) * α - ((d : ℝ) + 2) / 2) / γstar = 0 := by
  intro γstar
  have hγ : 0 < γstar := cgIasGammaUpdateIG_pos d hα hβ hnorm
  have hden : 0 < α + ((d : ℝ) + 2) / 2 := by positivity
  have hpowγ : γstar ^ ((-1 : ℝ) - 1) = (γstar ^ 2)⁻¹ := by
    rw [show (-1 : ℝ) - 1 = -(2 : ℝ) by norm_num, Real.rpow_neg hγ.le, Real.rpow_two]
  rw [hpowγ, Real.rpow_neg_one]
  have hrel : (α + ((d : ℝ) + 2) / 2) * γstar = normSq / 2 + β := by
    dsimp [γstar]; rw [cgIasGammaUpdateIG_def]; field_simp [hden.ne']
  field_simp [hγ.ne', hβ.ne']
  linarith

/-- Strict global optimality of `cgIasGammaUpdateIG` for `cgGammaBlockPenalty d α β (-1) normSq`
on `(0, ∞)` when `0 < α`, `0 < β`, and `0 ≤ normSq`. -/
theorem cgGammaBlockPenalty_strict_min_ig (d : ℕ) {α β normSq : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hnorm : 0 ≤ normSq) {γ : ℝ} (hγ : 0 < γ) (hne : γ ≠ cgIasGammaUpdateIG d α β normSq) :
    cgGammaBlockPenalty d α β (-1) normSq (cgIasGammaUpdateIG d α β normSq) <
      cgGammaBlockPenalty d α β (-1) normSq γ := by
  set γstar := cgIasGammaUpdateIG d α β normSq
  have hγstar : 0 < γstar := cgIasGammaUpdateIG_pos d hα hβ hnorm
  set B := α + ((d : ℝ) + 2) / 2
  have hB : 0 < B := by dsimp [B]; positivity
  have hrel : normSq / 2 + β = B * γstar := by
    dsimp [γstar, B]; rw [cgIasGammaUpdateIG_def]; field_simp [hB.ne']
  have hlog := Real.log_lt_sub_one_of_pos (div_pos hγstar hγ)
    (by rw [ne_eq, div_eq_one_iff_eq hγ.ne']; exact hne.symm)
  rw [Real.log_div hγstar.ne' hγ.ne'] at hlog
  rw [cgGammaBlockPenalty_def, cgGammaBlockPenalty_def, Real.rpow_neg_one, Real.rpow_neg_one,
    inv_div, inv_div]
  have hdiff : (normSq / (2 * γ) + β / γ - ((-1) * α - ((d : ℝ) + 2) / 2) * Real.log γ) -
      (normSq / (2 * γstar) + β / γstar - ((-1) * α - ((d : ℝ) + 2) / 2) * Real.log γstar) =
      B * ((γstar / γ - 1) - (Real.log γstar - Real.log γ)) := by
    have hnum : ∀ u : ℝ, u ≠ 0 → normSq / (2 * u) + β / u = (normSq / 2 + β) / u := by
      intro u hu; field_simp [hu]
    rw [hnum γ hγ.ne', hnum γstar hγstar.ne', hrel]
    dsimp [B]
    field_simp [hγ.ne', hγstar.ne']; ring
  have hpos_diff : 0 < B * ((γstar / γ - 1) - (Real.log γstar - Real.log γ)) :=
    mul_pos hB (by linarith)
  linarith

/-- Exact characterization of global minimizers of `cgGammaBlockPenalty d α β (-1) normSq` on
`(0, ∞)`. -/
theorem isMinOn_cgGammaBlockPenalty_ig_iff (d : ℕ) {α β normSq : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hnorm : 0 ≤ normSq) {γhat : ℝ} (hγhat : 0 < γhat) :
    IsMinOn (cgGammaBlockPenalty d α β (-1) normSq) (Ioi 0) γhat ↔
      γhat = cgIasGammaUpdateIG d α β normSq := by
  have hγstar := cgIasGammaUpdateIG_pos d hα hβ hnorm
  simp only [isMinOn_iff, mem_Ioi]
  refine ⟨fun hmin ↦ ?_, fun h ↦ h ▸ fun γ hγ ↦ ?_⟩
  · by_contra hne
    linarith [cgGammaBlockPenalty_strict_min_ig d hα hβ hnorm hγhat hne,
      hmin (cgIasGammaUpdateIG d α β normSq) hγstar]
  · exact (eq_or_ne γ (cgIasGammaUpdateIG d α β normSq)).elim (fun heq ↦ heq ▸ le_rfl) fun hne ↦
      (cgGammaBlockPenalty_strict_min_ig d hα hβ hnorm hγ hne).le

/-- Printed `s = -1` formula on line 311 of `\label{algo:IAS_CG}` with denominator
`α - (d + 2) / 2`. -/
def cgIasGammaPaperLine311 (d : ℕ) (α β normSq : ℝ) : ℝ :=
  (normSq / 2 + β) / (α - ((d : ℝ) + 2) / 2)

theorem cgIasGammaPaperLine311_def (d : ℕ) (α β normSq : ℝ) :
    cgIasGammaPaperLine311 d α β normSq = (normSq / 2 + β) / (α - ((d : ℝ) + 2) / 2) := rfl

/-- Two-part counterexample for line 311 of `\label{algo:IAS_CG}`:
(a) at `d = 2, α = 3 / 2, β = 1, normSq = 1` (`1 < α`, `0 < β`, `0 < normSq`),
`cgIasGammaPaperLine311 2 (3 / 2) 1 1 = -3 < 0` leaves `(0, ∞)`; and
(b) even when `(d + 2) / 2 < α` (`d = 2, α = 4, β = 1, normSq = 4`),
`cgIasGammaPaperLine311 2 4 1 4 = 3 / 2 > 0` has strictly larger `cgGammaBlockPenalty` than
`1 / 2`. -/
theorem cgIasGammaPaperLine311_counterexample :
    (cgIasGammaPaperLine311 2 (3 / 2) 1 1 = -3 ∧ cgIasGammaPaperLine311 2 (3 / 2) 1 1 < 0) ∧
      (cgIasGammaPaperLine311 2 4 1 4 = 3 / 2 ∧
        0 < cgIasGammaPaperLine311 2 4 1 4 ∧
        cgGammaBlockPenalty 2 4 1 (-1) 4 (1 / 2) <
          cgGammaBlockPenalty 2 4 1 (-1) 4 (cgIasGammaPaperLine311 2 4 1 4)) := by
  have ha : cgIasGammaPaperLine311 2 (3 / 2) 1 1 = -3 := by
    rw [cgIasGammaPaperLine311_def]; norm_num
  have hb : cgIasGammaPaperLine311 2 4 1 4 = 3 / 2 := by
    rw [cgIasGammaPaperLine311_def]; norm_num
  have htrue : cgIasGammaUpdateIG 2 4 1 4 = 1 / 2 := by
    rw [cgIasGammaUpdateIG_def]; norm_num
  refine ⟨⟨ha, by linarith⟩, ⟨hb, by linarith, ?_⟩⟩
  rw [hb, ← htrue]
  exact cgGammaBlockPenalty_strict_min_ig 2 (by norm_num) one_pos (by norm_num)
    (by norm_num) (by rw [htrue]; norm_num)

/-- Full single iteration `(x, γ) ↦ (x', γ')` of `\label{algo:IAS_CG}` for the `s = 1` Gamma
hyperprior (`x' = cgIasXUpdate L Γξ γ y`, `γ'_k = cgIasGammaUpdateGa d α_k β_k ‖x'_k‖²`). -/
def cgIasStepGa {m n d : ℕ} (L : Matrix (Fin m) (Fin n × Fin d) ℝ)
    (Γξ : Matrix (Fin m) (Fin m) ℝ) (α β : Fin n → ℝ) (y : Fin m → ℝ)
    (state : (Fin n × Fin d → ℝ) × (Fin n → ℝ)) :
    (Fin n × Fin d → ℝ) × (Fin n → ℝ) :=
  let x' := cgIasXUpdate L Γξ state.2 y
  (x', fun k ↦ cgIasGammaUpdateGa d (α k) (β k) (‖dipoleBlock x' k‖ ^ 2))

theorem cgIasStepGa_def {m n d : ℕ} (L : Matrix (Fin m) (Fin n × Fin d) ℝ)
    (Γξ : Matrix (Fin m) (Fin m) ℝ) (α β : Fin n → ℝ) (y : Fin m → ℝ)
    (state : (Fin n × Fin d → ℝ) × (Fin n → ℝ)) :
    cgIasStepGa L Γξ α β y state =
      let x' := cgIasXUpdate L Γξ state.2 y
      (x', fun k ↦ cgIasGammaUpdateGa d (α k) (β k) (‖dipoleBlock x' k‖ ^ 2)) := rfl

@[simp, grind =]
theorem cgIasStepGa_fst {m n d : ℕ} (L : Matrix (Fin m) (Fin n × Fin d) ℝ)
    (Γξ : Matrix (Fin m) (Fin m) ℝ) (α β : Fin n → ℝ) (y : Fin m → ℝ)
    (state : (Fin n × Fin d → ℝ) × (Fin n → ℝ)) :
    (cgIasStepGa L Γξ α β y state).1 = cgIasXUpdate L Γξ state.2 y := rfl

@[simp, grind =]
theorem cgIasStepGa_snd {m n d : ℕ} (L : Matrix (Fin m) (Fin n × Fin d) ℝ)
    (Γξ : Matrix (Fin m) (Fin m) ℝ) (α β : Fin n → ℝ) (y : Fin m → ℝ)
    (state : (Fin n × Fin d → ℝ) × (Fin n → ℝ)) (k : Fin n) :
    (cgIasStepGa L Γξ α β y state).2 k =
      cgIasGammaUpdateGa d (α k) (β k) (‖dipoleBlock (cgIasXUpdate L Γξ state.2 y) k‖ ^ 2) := rfl

/-- Full single iteration `(x, γ) ↦ (x', γ')` of repaired `\label{algo:IAS_CG}` for the `s = -1`
Inverse-Gamma hyperprior (`x' = cgIasXUpdate L Γξ γ y`,
`γ'_k = cgIasGammaUpdateIG d α_k β_k ‖x'_k‖²`). -/
def cgIasStepIG {m n d : ℕ} (L : Matrix (Fin m) (Fin n × Fin d) ℝ)
    (Γξ : Matrix (Fin m) (Fin m) ℝ) (α β : Fin n → ℝ) (y : Fin m → ℝ)
    (state : (Fin n × Fin d → ℝ) × (Fin n → ℝ)) :
    (Fin n × Fin d → ℝ) × (Fin n → ℝ) :=
  let x' := cgIasXUpdate L Γξ state.2 y
  (x', fun k ↦ cgIasGammaUpdateIG d (α k) (β k) (‖dipoleBlock x' k‖ ^ 2))

theorem cgIasStepIG_def {m n d : ℕ} (L : Matrix (Fin m) (Fin n × Fin d) ℝ)
    (Γξ : Matrix (Fin m) (Fin m) ℝ) (α β : Fin n → ℝ) (y : Fin m → ℝ)
    (state : (Fin n × Fin d → ℝ) × (Fin n → ℝ)) :
    cgIasStepIG L Γξ α β y state =
      let x' := cgIasXUpdate L Γξ state.2 y
      (x', fun k ↦ cgIasGammaUpdateIG d (α k) (β k) (‖dipoleBlock x' k‖ ^ 2)) := rfl

@[simp, grind =]
theorem cgIasStepIG_fst {m n d : ℕ} (L : Matrix (Fin m) (Fin n × Fin d) ℝ)
    (Γξ : Matrix (Fin m) (Fin m) ℝ) (α β : Fin n → ℝ) (y : Fin m → ℝ)
    (state : (Fin n × Fin d → ℝ) × (Fin n → ℝ)) :
    (cgIasStepIG L Γξ α β y state).1 = cgIasXUpdate L Γξ state.2 y := rfl

@[simp, grind =]
theorem cgIasStepIG_snd {m n d : ℕ} (L : Matrix (Fin m) (Fin n × Fin d) ℝ)
    (Γξ : Matrix (Fin m) (Fin m) ℝ) (α β : Fin n → ℝ) (y : Fin m → ℝ)
    (state : (Fin n × Fin d → ℝ) × (Fin n → ℝ)) (k : Fin n) :
    (cgIasStepIG L Γξ α β y state).2 k =
      cgIasGammaUpdateIG d (α k) (β k) (‖dipoleBlock (cgIasXUpdate L Γξ state.2 y) k‖ ^ 2) := rfl

/-- Positivity preservation and monotone `cgJointObjective` decrease across a `cgIasStepGa`
iteration. -/
theorem cgJointObjective_cgIasStepGa_le {m n d : ℕ} (L : Matrix (Fin m) (Fin n × Fin d) ℝ)
    {Γξ : Matrix (Fin m) (Fin m) ℝ} (hΓξ : Γξ.PosDef)
    {α β : Fin n → ℝ} (hβ : ∀ k, 0 < β k) (y : Fin m → ℝ)
    {state : (Fin n × Fin d → ℝ) × (Fin n → ℝ)} (hγ : ∀ k, 0 < state.2 k)
    (hdom : ∀ k, 0 < ‖dipoleBlock (cgIasXUpdate L Γξ state.2 y) k‖ ^ 2 ∨
      ((d : ℝ) + 2) / 2 < α k) :
    (∀ k, 0 < (cgIasStepGa L Γξ α β y state).2 k) ∧
      cgJointObjective L Γξ α β 1 y
        (cgIasStepGa L Γξ α β y state).1 (cgIasStepGa L Γξ α β y state).2 ≤
      cgJointObjective L Γξ α β 1 y state.1 state.2 := by
  have hγ' : ∀ k, 0 < (cgIasStepGa L Γξ α β y state).2 k := fun k ↦
    cgIasGammaUpdateGa_pos d (hβ k) (hdom k)
  refine ⟨hγ', ?_⟩
  have hx_min : IsMinOn (fun x ↦ cgJointObjective L Γξ α β 1 y x state.2) Set.univ
      (cgIasStepGa L Γξ α β y state).1 :=
    (isMinOn_cgJointObjective_x_iff L hΓξ α β 1 y hγ _).mpr rfl
  have hγ_min : IsMinOn (fun γ ↦ cgJointObjective L Γξ α β 1 y (cgIasStepGa L Γξ α β y state).1 γ)
      {γ | ∀ k, 0 < γ k} (cgIasStepGa L Γξ α β y state).2 := by
    intro γ hγ_mem
    simp only [cgJointObjective_eq_sum_cgGammaBlockPenalty]
    refine add_le_add le_rfl (Finset.sum_le_sum fun k _ ↦ ?_)
    exact (isMinOn_cgGammaBlockPenalty_ga_iff d (hβ k) (sq_nonneg _) (hdom k) (hγ' k)).mpr rfl
      (hγ_mem k)
  exact (ias_coordinate_descent_monotone (cgJointObjective L Γξ α β 1 y)
    {γ | ∀ k, 0 < γ k} hγ hx_min hγ_min).2

/-- Multi-step monotonicity of `cgJointObjective` along `Nat.iterate` of `cgIasStepGa` when
`∀ k, (d + 2) / 2 < α k`. -/
theorem antitone_cgJointObjective_iterate_cgIasStepGa {m n d : ℕ}
    (L : Matrix (Fin m) (Fin n × Fin d) ℝ)
    {Γξ : Matrix (Fin m) (Fin m) ℝ} (hΓξ : Γξ.PosDef)
    {α β : Fin n → ℝ} (hα : ∀ k, ((d : ℝ) + 2) / 2 < α k) (hβ : ∀ k, 0 < β k)
    (y : Fin m → ℝ) {state₀ : (Fin n × Fin d → ℝ) × (Fin n → ℝ)} (hγ₀ : ∀ k, 0 < state₀.2 k) :
    Antitone (fun t : ℕ ↦
      let st := (cgIasStepGa L Γξ α β y)^[t] state₀
      cgJointObjective L Γξ α β 1 y st.1 st.2) := by
  have hpos_iter : ∀ t : ℕ, ∀ k, 0 < ((cgIasStepGa L Γξ α β y)^[t] state₀).2 k := by
    intro t; induction t with
    | zero => exact hγ₀
    | succ t ih =>
      rw [Function.iterate_succ_apply']
      exact (cgJointObjective_cgIasStepGa_le L hΓξ hβ y ih fun k ↦ Or.inr (hα k)).1
  refine antitone_nat_of_succ_le fun t ↦ ?_
  dsimp only
  rw [Function.iterate_succ_apply']
  exact (cgJointObjective_cgIasStepGa_le L hΓξ hβ y (hpos_iter t) fun k ↦ Or.inr (hα k)).2

/-- Positivity preservation and monotone `cgJointObjective` decrease across a `cgIasStepIG`
iteration. -/
theorem cgJointObjective_cgIasStepIG_le {m n d : ℕ} (L : Matrix (Fin m) (Fin n × Fin d) ℝ)
    {Γξ : Matrix (Fin m) (Fin m) ℝ} (hΓξ : Γξ.PosDef)
    {α β : Fin n → ℝ} (hα : ∀ k, 0 < α k) (hβ : ∀ k, 0 < β k) (y : Fin m → ℝ)
    {state : (Fin n × Fin d → ℝ) × (Fin n → ℝ)} (hγ : ∀ k, 0 < state.2 k) :
    (∀ k, 0 < (cgIasStepIG L Γξ α β y state).2 k) ∧
      cgJointObjective L Γξ α β (-1) y
        (cgIasStepIG L Γξ α β y state).1 (cgIasStepIG L Γξ α β y state).2 ≤
      cgJointObjective L Γξ α β (-1) y state.1 state.2 := by
  have hγ' : ∀ k, 0 < (cgIasStepIG L Γξ α β y state).2 k := fun k ↦
    cgIasGammaUpdateIG_pos d (hα k) (hβ k) (sq_nonneg _)
  refine ⟨hγ', ?_⟩
  have hx_min : IsMinOn (fun x ↦ cgJointObjective L Γξ α β (-1) y x state.2) Set.univ
      (cgIasStepIG L Γξ α β y state).1 :=
    (isMinOn_cgJointObjective_x_iff L hΓξ α β (-1) y hγ _).mpr rfl
  have hγ_min : IsMinOn
      (fun γ ↦ cgJointObjective L Γξ α β (-1) y (cgIasStepIG L Γξ α β y state).1 γ)
      {γ | ∀ k, 0 < γ k} (cgIasStepIG L Γξ α β y state).2 := by
    intro γ hγ_mem
    simp only [cgJointObjective_eq_sum_cgGammaBlockPenalty]
    refine add_le_add le_rfl (Finset.sum_le_sum fun k _ ↦ ?_)
    exact (isMinOn_cgGammaBlockPenalty_ig_iff d (hα k) (hβ k) (sq_nonneg _) (hγ' k)).mpr rfl
      (hγ_mem k)
  exact (ias_coordinate_descent_monotone (cgJointObjective L Γξ α β (-1) y)
    {γ | ∀ k, 0 < γ k} hγ hx_min hγ_min).2

/-- Multi-step monotonicity of `cgJointObjective` along `Nat.iterate` of `cgIasStepIG`. -/
theorem antitone_cgJointObjective_iterate_cgIasStepIG {m n d : ℕ}
    (L : Matrix (Fin m) (Fin n × Fin d) ℝ)
    {Γξ : Matrix (Fin m) (Fin m) ℝ} (hΓξ : Γξ.PosDef)
    {α β : Fin n → ℝ} (hα : ∀ k, 0 < α k) (hβ : ∀ k, 0 < β k)
    (y : Fin m → ℝ) {state₀ : (Fin n × Fin d → ℝ) × (Fin n → ℝ)} (hγ₀ : ∀ k, 0 < state₀.2 k) :
    Antitone (fun t : ℕ ↦
      let st := (cgIasStepIG L Γξ α β y)^[t] state₀
      cgJointObjective L Γξ α β (-1) y st.1 st.2) := by
  have hpos_iter : ∀ t : ℕ, ∀ k, 0 < ((cgIasStepIG L Γξ α β y)^[t] state₀).2 k := by
    intro t; induction t with
    | zero => exact hγ₀
    | succ t ih =>
      rw [Function.iterate_succ_apply']
      exact (cgJointObjective_cgIasStepIG_le L hΓξ hα hβ y ih).1
  refine antitone_nat_of_succ_le fun t ↦ ?_
  dsimp only
  rw [Function.iterate_succ_apply']
  exact (cgJointObjective_cgIasStepIG_le L hΓξ hα hβ y (hpos_iter t)).2

end IASConditionallyGaussian

end Papers.arxiv_2604_05913
