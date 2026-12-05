module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Depen Morwani, Alexandru Meterez, Pranav
   Nair, Sham Kakade, "Compute Efficiency and Serial Runtime Tradeoffs for Stochastic Momentum
   Methods", arXiv:2606.19179 (v1), https://arxiv.org/abs/2606.19179. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_19179.BlockSpectrum
public import Papers.arxiv_2606_19179.GaussianFourthMoment
public import Papers.arxiv_2606_19179.SpectralSetup

/-!
# Accelerated SGD Covariance Operators, Stability Band, and Secular Equation

This module formalizes the Accelerated SGD (ASGD) augmented-state recursion, stochastic and
deterministic covariance operators, exact minibatch Gaussian fourth-moment expectation, PSD-cone
monotonicity and Krein–Rutman spectral properties, deterministic stability band, deterministic
spectral-gap bounds, and secular equation analysis under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2606.19179».asgdBufferStep`, `Papers.«arxiv-2606.19179».asgdStochMat`,
  `Papers.«arxiv-2606.19179».asgdDetMat`, `Papers.«arxiv-2606.19179».asgdNoiseMat`,
  `Papers.«arxiv-2606.19179».asgdStochMat_eq_add`, `Papers.«arxiv-2606.19179».asgdStochMat_mulVec`.
- `Papers.«arxiv-2606.19179».asgdRankTwoMat`, `Papers.«arxiv-2606.19179».asgdKronNoise`,
  `Papers.«arxiv-2606.19179».asgdDetSymmOp`, `Papers.«arxiv-2606.19179».asgdStochOp`,
  `Papers.«arxiv-2606.19179».asgdStochOpExact`, `Papers.«arxiv-2606.19179».asgdStochOpTwoB`,
  `Papers.«arxiv-2606.19179».asgdStochOpFull`,
  `Papers.«arxiv-2606.19179».expected_asgdStochMat_congr_eq`.
- `Papers.«arxiv-2606.19179».asgd_det_upper_bound`,
  `Papers.«arxiv-2606.19179».asgd_stochOp_le_exact_radius`,
  `Papers.«arxiv-2606.19179».asgd_exact_le_twoB_radius`,
  `Papers.«arxiv-2606.19179».asgd_kreinRutman`, `Papers.«arxiv-2606.19179».asgd_full_eq_symm`,
  `Papers.«arxiv-2606.19179».gelfandRadius_asgdStochOp_eq_diag`,
  `Papers.«arxiv-2606.19179».gelfandRadius_asgdDetSymmOp_eq`,
  `Papers.«arxiv-2606.19179».lem_ASGD_det_band`, `Papers.«arxiv-2606.19179».asgd_det_gap_bound`,
  `Papers.«arxiv-2606.19179».asgd_det_gap_ceiling`.
- `Papers.«arxiv-2606.19179».asgdPhi`, `Papers.«arxiv-2606.19179».asgdSecularFn`,
  `Papers.«arxiv-2606.19179».asgdPhi_denom_expand`, `Papers.«arxiv-2606.19179».asgdPhi_one_eq`,
  `Papers.«arxiv-2606.19179».asgdSecularFn_one_eq`,
  `Papers.«arxiv-2606.19179».asgd_secular_lt_one_of_gt_one`,
  `Papers.«arxiv-2606.19179».asgd_det_strict_of_stoch_stable`,
  `Papers.«arxiv-2606.19179».asgd_secular_le_one_of_stable`,
  `Papers.«arxiv-2606.19179».asgdSpectralRadius`,
  `Papers.«arxiv-2606.19179».asgdOptimalSpectralRadius`,
  `Papers.«arxiv-2606.19179».asgdSpectralRadiusExact`,
  `Papers.«arxiv-2606.19179».asgdOptimalSpectralRadiusExact`.

## Source correspondence

Compiled source `main.tex` (`arXiv:2606.19179v1`): Section 3
(`\label{eqn:asgd_update}`, lines 387–392), Section 4.2 (`\label{eqn:rec_vec_asgd}`,
`\label{eqn:st_recur_zeta}`, lines 522–572), and Appendix B preamble & B.1–B.3
(`\label{eq:TS_zeta}`, `\label{eqn:sec_eq_asgd}`, `\label{eq:asgd-gap-etabeta-zeta-hbstyle}`,
`\label{lem:ASGD-det-band-hbstyle}`, `\label{eq:asgd-F1-exact-hbstyle}`, lines 1459–1778 &
2240–2248).

-/

@[expose] public section

namespace Papers.arxiv_2606_19179

open Filter MeasureTheory Metric ProbabilityTheory Set Topology
open scoped Matrix MatrixOrder BigOperators

section StateTransition

/-- One step of the Accelerated SGD momentum-buffer update:
`μ' = β • μ + (1 - β) • g w` and `w' = w - η • (μ' + ζ • g w)`. -/
def asgdBufferStep {E : Type*} [AddCommGroup E] [Module ℝ E]
    (g : E → E) (η β ζ : ℝ) (μ w : E) : E × E :=
  let μ' := β • μ + (1 - β) • g w; (μ', w - η • (μ' + ζ • g w))
lemma asgdBufferStep_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (g : E → E) (η β ζ : ℝ) (μ w : E) : asgdBufferStep g η β ζ μ w =
      (β • μ + (1 - β) • g w, w - η • ((β • μ + (1 - β) • g w) + ζ • g w)) := rfl
@[simp] lemma asgdBufferStep_fst {E : Type*} [AddCommGroup E] [Module ℝ E]
    (g : E → E) (η β ζ : ℝ) (μ w : E) :
    (asgdBufferStep g η β ζ μ w).1 = β • μ + (1 - β) • g w := rfl
@[simp] lemma asgdBufferStep_snd {E : Type*} [AddCommGroup E] [Module ℝ E]
    (g : E → E) (η β ζ : ℝ) (μ w : E) :
    (asgdBufferStep g η β ζ μ w).2 = w - η • ((β • μ + (1 - β) • g w) + ζ • g w) := rfl

variable {d : ℕ}

/-- Block `2 × 2` matrix over `Fin 2 × Fin d` assembled from four `d × d` blocks. -/
def asgdTwoBlockMat (M₀₀ M₀₁ M₁₀ M₁₁ : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin 2 × Fin d) (Fin 2 × Fin d) ℝ :=
  Matrix.of fun p q ↦ match p.1, q.1 with
    | 0, 0 => M₀₀ p.2 q.2 | 0, 1 => M₀₁ p.2 q.2 | 1, 0 => M₁₀ p.2 q.2 | 1, 1 => M₁₁ p.2 q.2
lemma asgdTwoBlockMat_def (M₀₀ M₀₁ M₁₀ M₁₁ : Matrix (Fin d) (Fin d) ℝ) :
    asgdTwoBlockMat M₀₀ M₀₁ M₁₀ M₁₁ = Matrix.of fun p q ↦ match p.1, q.1 with
      | 0, 0 => M₀₀ p.2 q.2 | 0, 1 => M₀₁ p.2 q.2 | 1, 0 => M₁₀ p.2 q.2 | 1, 1 => M₁₁ p.2 q.2 :=
  rfl
@[simp] lemma asgdTwoBlockMat_zz (M₀₀ M₀₁ M₁₀ M₁₁ : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d) :
    asgdTwoBlockMat M₀₀ M₀₁ M₁₀ M₁₁ (0, i) (0, j) = M₀₀ i j := rfl
@[simp] lemma asgdTwoBlockMat_zo (M₀₀ M₀₁ M₁₀ M₁₁ : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d) :
    asgdTwoBlockMat M₀₀ M₀₁ M₁₀ M₁₁ (0, i) (1, j) = M₀₁ i j := rfl
@[simp] lemma asgdTwoBlockMat_oz (M₀₀ M₀₁ M₁₀ M₁₁ : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d) :
    asgdTwoBlockMat M₀₀ M₀₁ M₁₀ M₁₁ (1, i) (0, j) = M₁₀ i j := rfl
@[simp] lemma asgdTwoBlockMat_oo (M₀₀ M₀₁ M₁₀ M₁₁ : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d) :
    asgdTwoBlockMat M₀₀ M₀₁ M₁₀ M₁₁ (1, i) (1, j) = M₁₁ i j := rfl

/-- Augmented `2d`-vector stacking `u, v : Fin d → ℝ` on `Fin 2 × Fin d`. -/
def asgdPairVec (u v : Fin d → ℝ) : Fin 2 × Fin d → ℝ :=
  fun p ↦ match p.1 with | 0 => u p.2 | 1 => v p.2
lemma asgdPairVec_def (u v : Fin d → ℝ) :
    asgdPairVec u v = fun p ↦ match p.1 with | 0 => u p.2 | 1 => v p.2 := rfl
@[simp] lemma asgdPairVec_apply_zero (u v : Fin d → ℝ) (i : Fin d) :
    asgdPairVec u v (0, i) = u i := rfl
@[simp] lemma asgdPairVec_apply_one (u v : Fin d → ℝ) (i : Fin d) :
    asgdPairVec u v (1, i) = v i := rfl

/-- Deterministic ASGD augmented transition matrix. -/
def asgdDetMat (H : Matrix (Fin d) (Fin d) ℝ) (η β ζ : ℝ) :
    Matrix (Fin 2 × Fin d) (Fin 2 × Fin d) ℝ :=
  asgdTwoBlockMat ((1 + β) • 1 - (η * (ζ + 1 - β)) • H) ((-β) • 1) (1 - (η * ζ) • H) 0
lemma asgdDetMat_def (H : Matrix (Fin d) (Fin d) ℝ) (η β ζ : ℝ) : asgdDetMat H η β ζ =
    asgdTwoBlockMat ((1 + β) • 1 - (η * (ζ + 1 - β)) • H) ((-β) • 1) (1 - (η * ζ) • H) 0 := rfl
@[simp] lemma asgdDetMat_apply (H : Matrix (Fin d) (Fin d) ℝ) (η β ζ : ℝ) (p q : Fin 2 × Fin d) :
    asgdDetMat H η β ζ p q =
      asgdTwoBlockMat ((1 + β) • 1 - (η * (ζ + 1 - β)) • H) ((-β) • 1) (1 - (η * ζ) • H) 0 p q :=
  rfl

/-- Stochastic ASGD augmented transition matrix driven by `minibatchCovMatrix B ω`. -/
noncomputable def asgdStochMat (B : ℕ) (ω : Fin B → EuclideanSpace ℝ (Fin d)) (η β ζ : ℝ) :
    Matrix (Fin 2 × Fin d) (Fin 2 × Fin d) ℝ := asgdDetMat (minibatchCovMatrix B ω) η β ζ
lemma asgdStochMat_def (B : ℕ) (ω : Fin B → EuclideanSpace ℝ (Fin d)) (η β ζ : ℝ) :
    asgdStochMat B ω η β ζ = asgdDetMat (minibatchCovMatrix B ω) η β ζ := rfl
@[simp] lemma asgdStochMat_apply (B : ℕ) (ω : Fin B → EuclideanSpace ℝ (Fin d)) (η β ζ : ℝ)
    (p q : Fin 2 × Fin d) : asgdStochMat B ω η β ζ p q =
      asgdTwoBlockMat ((1 + β) • 1 - (η * (ζ + 1 - β)) • minibatchCovMatrix B ω) ((-β) • 1)
        (1 - (η * ζ) • minibatchCovMatrix B ω) 0 p q := rfl

/-- Zero-mean stochastic perturbation matrix for ASGD. -/
noncomputable def asgdNoiseMat (B : ℕ) (ω : Fin B → EuclideanSpace ℝ (Fin d))
    (H : Matrix (Fin d) (Fin d) ℝ) (η β ζ : ℝ) : Matrix (Fin 2 × Fin d) (Fin 2 × Fin d) ℝ :=
  asgdTwoBlockMat (-(η * (ζ + 1 - β)) • (minibatchCovMatrix B ω - H)) 0
    (-(η * ζ) • (minibatchCovMatrix B ω - H)) 0
lemma asgdNoiseMat_def (B : ℕ) (ω : Fin B → EuclideanSpace ℝ (Fin d))
    (H : Matrix (Fin d) (Fin d) ℝ) (η β ζ : ℝ) : asgdNoiseMat B ω H η β ζ =
      asgdTwoBlockMat (-(η * (ζ + 1 - β)) • (minibatchCovMatrix B ω - H)) 0
        (-(η * ζ) • (minibatchCovMatrix B ω - H)) 0 := rfl
@[simp] lemma asgdNoiseMat_apply (B : ℕ) (ω : Fin B → EuclideanSpace ℝ (Fin d))
    (H : Matrix (Fin d) (Fin d) ℝ) (η β ζ : ℝ) (p q : Fin 2 × Fin d) :
    asgdNoiseMat B ω H η β ζ p q =
      asgdTwoBlockMat (-(η * (ζ + 1 - β)) • (minibatchCovMatrix B ω - H)) 0
        (-(η * ζ) • (minibatchCovMatrix B ω - H)) 0 p q := rfl

/-- Decomposition of the stochastic ASGD transition matrix into deterministic and noise parts. -/
theorem asgdStochMat_eq_add (B : ℕ) (ω : Fin B → EuclideanSpace ℝ (Fin d))
    (H : Matrix (Fin d) (Fin d) ℝ) (η β ζ : ℝ) :
    asgdStochMat B ω η β ζ = asgdDetMat H η β ζ + asgdNoiseMat B ω H η β ζ := by
  ext ⟨r₁, i⟩ ⟨r₂, j⟩; fin_cases r₁ <;> fin_cases r₂ <;> simp <;> ring

private lemma sum_smul_one_sub_mul (c₁ c₂ : ℝ) (X : Matrix (Fin d) (Fin d) ℝ)
    (u : Fin d → ℝ) (i : Fin d) :
    ∑ j : Fin d, (c₁ • (1 : Matrix (Fin d) (Fin d) ℝ) - c₂ • X) i j * u j =
      c₁ * u i - c₂ * (X *ᵥ u) i := by
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, sub_mul,
    Finset.sum_sub_distrib, ← Finset.mul_sum, mul_assoc, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Matrix.mulVec, dotProduct]

/-- Augmented linear-recursion identity on `[w - wStar, w - wStar + η μ]`. -/
theorem asgdStochMat_mulVec (B : ℕ) (ω : Fin B → EuclideanSpace ℝ (Fin d)) (η β ζ : ℝ)
    (wStar μ w : EuclideanSpace ℝ (Fin d)) :
    let g := fun v ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (minibatchCovMatrix B ω) (v - wStar)
    let step := asgdBufferStep g η β ζ μ w
    asgdStochMat B ω η β ζ *ᵥ asgdPairVec (w - wStar).ofLp (w - wStar + η • μ).ofLp =
      asgdPairVec (step.2 - wStar).ofLp (step.2 - wStar + η • step.1).ofLp := by
  intro g step
  have hg : ∀ i, (g w).ofLp i = (minibatchCovMatrix B ω *ᵥ (w - wStar).ofLp) i := fun i ↦ by
    simp only [g, Matrix.ofLp_toEuclideanCLM]
  ext ⟨r, i⟩; fin_cases r
  · simp only [Fin.zero_eta, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
      Fin.isValue, asgdStochMat_apply, asgdTwoBlockMat_zz, asgdTwoBlockMat_zo,
      asgdPairVec_apply_zero, asgdPairVec_apply_one, step, asgdBufferStep_snd, PiLp.sub_apply,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have h1 := sum_smul_one_sub_mul (1 + β) (η * (ζ + 1 - β)) (minibatchCovMatrix B ω)
      (w - wStar).ofLp i
    have h2 := sum_smul_one_sub_mul (-β) 0 (0 : Matrix (Fin d) (Fin d) ℝ)
      (w - wStar + η • μ).ofLp i
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, zero_smul, sub_zero,
      zero_mul] at h1 h2; rw [h1, h2, hg i]; ring
  · simp only [Fin.mk_one, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
      Fin.isValue, asgdStochMat_apply, asgdTwoBlockMat_oz, asgdTwoBlockMat_oo,
      asgdPairVec_apply_zero, asgdPairVec_apply_one, Matrix.zero_apply, zero_mul,
      Finset.sum_const_zero, add_zero, step, asgdBufferStep_fst, asgdBufferStep_snd,
      PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have h1 := sum_smul_one_sub_mul 1 (η * ζ) (minibatchCovMatrix B ω) (w - wStar).ofLp i
    simp only [one_smul, one_mul, PiLp.sub_apply] at h1; rw [h1, hg i]; ring

end StateTransition

section CovarianceOperators

variable {d : ℕ}

/-- Top-left `d × d` block of a `2d × 2d` matrix on `Fin 2 × Fin d`. -/
def asgdTopLeft (S : Matrix (Fin 2 × Fin d) (Fin 2 × Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦ S (0, i) (0, j)
lemma asgdTopLeft_def (S : Matrix (Fin 2 × Fin d) (Fin 2 × Fin d) ℝ) :
    asgdTopLeft S = Matrix.of fun i j ↦ S (0, i) (0, j) := rfl
@[simp] lemma asgdTopLeft_apply (S : Matrix (Fin 2 × Fin d) (Fin 2 × Fin d) ℝ) (i j : Fin d) :
    asgdTopLeft S i j = S (0, i) (0, j) := rfl
theorem asgdTopLeft_isSymm {S : Matrix (Fin 2 × Fin d) (Fin 2 × Fin d) ℝ} (hS : S.IsSymm) :
    (asgdTopLeft S).IsSymm := by
  ext i j; simpa [asgdTopLeft_apply, Matrix.transpose_apply] using congrFun (congrFun hS (0, i)) _
theorem asgdTopLeft_posSemidef {S : Matrix.SymmFrobenius (Fin 2 × Fin d)}
    (hS : S ∈ (ProperCone.psdCone (Fin 2 × Fin d) : Set (Matrix.SymmFrobenius (Fin 2 × Fin d)))) :
    (asgdTopLeft S.toMatrix).PosSemidef :=
  Matrix.PosSemidef.submatrix hS fun i : Fin d ↦ ((0 : Fin 2), i)

/-- Rank-one `2 × 2` coefficient matrix of the ASGD noise covariance. -/
def asgdRankTwoMat (β ζ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun r₁ r₂ ↦ match r₁, r₂ with
    | 0, 0 => (ζ + 1 - β) ^ 2 | 0, 1 => ζ * (ζ + 1 - β)
    | 1, 0 => ζ * (ζ + 1 - β) | 1, 1 => ζ ^ 2
lemma asgdRankTwoMat_def (β ζ : ℝ) : asgdRankTwoMat β ζ = Matrix.of fun r₁ r₂ ↦ match r₁, r₂ with
  | 0, 0 => (ζ + 1 - β) ^ 2 | 0, 1 => ζ * (ζ + 1 - β)
  | 1, 0 => ζ * (ζ + 1 - β) | 1, 1 => ζ ^ 2 := rfl
lemma asgdRankTwoMat_apply (β ζ : ℝ) (r₁ r₂ : Fin 2) :
    asgdRankTwoMat β ζ r₁ r₂ = match r₁, r₂ with
      | 0, 0 => (ζ + 1 - β) ^ 2 | 0, 1 => ζ * (ζ + 1 - β)
      | 1, 0 => ζ * (ζ + 1 - β) | 1, 1 => ζ ^ 2 := rfl
@[simp] lemma asgdRankTwoMat_zero_zero (β ζ : ℝ) : asgdRankTwoMat β ζ 0 0 = (ζ + 1 - β) ^ 2 := rfl
@[simp] lemma asgdRankTwoMat_zero_one (β ζ : ℝ) : asgdRankTwoMat β ζ 0 1 = ζ * (ζ + 1 - β) := rfl
@[simp] lemma asgdRankTwoMat_one_zero (β ζ : ℝ) : asgdRankTwoMat β ζ 1 0 = ζ * (ζ + 1 - β) := rfl
@[simp] lemma asgdRankTwoMat_one_one (β ζ : ℝ) : asgdRankTwoMat β ζ 1 1 = ζ ^ 2 := rfl

private def asgdNoiseWeight (β ζ : ℝ) : Fin 2 → ℝ | 0 => ζ + 1 - β | 1 => ζ
private lemma asgdRankTwoMat_eq_mul (β ζ : ℝ) (r₁ r₂ : Fin 2) :
    asgdRankTwoMat β ζ r₁ r₂ = asgdNoiseWeight β ζ r₁ * asgdNoiseWeight β ζ r₂ := by
  fin_cases r₁ <;> fin_cases r₂ <;> simp [asgdNoiseWeight] <;> ring

/-- Kronecker-structured `2d × 2d` noise matrix
`(p, q) ↦ asgdRankTwoMat β ζ p.1 q.1 * M p.2 q.2`. -/
def asgdKronNoise (β ζ : ℝ) (M : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin 2 × Fin d) (Fin 2 × Fin d) ℝ :=
  Matrix.of fun p q ↦ asgdRankTwoMat β ζ p.1 q.1 * M p.2 q.2
lemma asgdKronNoise_def (β ζ : ℝ) (M : Matrix (Fin d) (Fin d) ℝ) :
    asgdKronNoise β ζ M = Matrix.of fun p q ↦ asgdRankTwoMat β ζ p.1 q.1 * M p.2 q.2 := rfl
@[simp] lemma asgdKronNoise_apply (β ζ : ℝ) (M : Matrix (Fin d) (Fin d) ℝ) (p q : Fin 2 × Fin d) :
    asgdKronNoise β ζ M p q = asgdRankTwoMat β ζ p.1 q.1 * M p.2 q.2 := rfl
theorem asgdKronNoise_isSymm (β ζ : ℝ) {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.IsSymm) :
    (asgdKronNoise β ζ M).IsSymm := by
  ext ⟨r₁, i⟩ ⟨r₂, j⟩
  simp only [Matrix.transpose_apply, asgdKronNoise_apply, asgdRankTwoMat_eq_mul]
  rw [show M j i = M i j from congrFun (congrFun hM i) j]; ring

/-- Positive semidefiniteness of `asgdKronNoise β ζ M` when `M` is positive semidefinite. -/
theorem asgdKronNoise_posSemidef (β ζ : ℝ) {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.PosSemidef) :
    (asgdKronNoise β ζ M).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (Matrix.isHermitian_iff_isSymm.mpr
    (asgdKronNoise_isSymm β ζ (Matrix.isHermitian_iff_isSymm.mp hM.isHermitian))) fun v ↦ ?_
  let w : Fin d → ℝ := fun i ↦ ∑ r : Fin 2, asgdNoiseWeight β ζ r * v (r, i)
  rw [show star v ⬝ᵥ (asgdKronNoise β ζ M *ᵥ v) = star w ⬝ᵥ (M *ᵥ w) by
    simp only [star_trivial, dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fin.sum_univ_two,
      asgdKronNoise_apply, asgdRankTwoMat_eq_mul, w, Finset.mul_sum, mul_add, add_mul,
      Finset.sum_add_distrib]
    congr 1 <;> congr 1 <;>
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring]
  exact hM.dotProduct_mulVec_nonneg w

/-- Deterministic ASGD covariance operator on `Matrix.SymmFrobenius (Fin 2 × Fin d)`. -/
noncomputable def asgdDetSymmOp (H : Matrix (Fin d) (Fin d) ℝ) (η β ζ : ℝ) :
    Matrix.SymmFrobenius (Fin 2 × Fin d) →L[ℝ] Matrix.SymmFrobenius (Fin 2 × Fin d) :=
  congrSymmCLM (asgdDetMat H η β ζ)
lemma asgdDetSymmOp_def (H : Matrix (Fin d) (Fin d) ℝ) (η β ζ : ℝ) :
    asgdDetSymmOp H η β ζ = congrSymmCLM (asgdDetMat H η β ζ) := rfl
@[simp] lemma toMatrix_asgdDetSymmOp (H : Matrix (Fin d) (Fin d) ℝ) (η β ζ : ℝ)
    (S : Matrix.SymmFrobenius (Fin 2 × Fin d)) :
    (asgdDetSymmOp H η β ζ S).toMatrix = asgdDetMat H η β ζ * S.toMatrix * (asgdDetMat H η β ζ)ᵀ :=
  rfl

/-- Rank-one trace-weighted noise operator on `Matrix.SymmFrobenius (Fin 2 × Fin d)`. -/
noncomputable def asgdTraceKronCLM {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.IsHermitian)
    (c β ζ : ℝ) :
    Matrix.SymmFrobenius (Fin 2 × Fin d) →L[ℝ] Matrix.SymmFrobenius (Fin 2 × Fin d) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun S ↦ (c * (H * asgdTopLeft S.toMatrix).trace) • Matrix.SymmFrobenius.ofIsSymm
        (asgdKronNoise β ζ H) (asgdKronNoise_isSymm β ζ (Matrix.isHermitian_iff_isSymm.mp hH))
      map_add' := fun S₁ S₂ ↦ by
        rw [show asgdTopLeft (S₁ + S₂).toMatrix = asgdTopLeft S₁.toMatrix +
            asgdTopLeft S₂.toMatrix by ext; simp, Matrix.mul_add, Matrix.trace_add, mul_add,
          add_smul]
      map_smul' := fun r S ↦ by
        rw [show asgdTopLeft (r • S).toMatrix = r • asgdTopLeft S.toMatrix by ext; simp,
          Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, RingHom.id_apply]
        ext; simp only [map_smul, Matrix.smul_apply, smul_eq_mul]; ring }
lemma asgdTraceKronCLM_def {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.IsHermitian) (c β ζ : ℝ)
    (S : Matrix.SymmFrobenius (Fin 2 × Fin d)) : (asgdTraceKronCLM hH c β ζ S).toMatrix =
      (c * (H * asgdTopLeft S.toMatrix).trace) • asgdKronNoise β ζ H := rfl
@[simp] lemma toMatrix_asgdTraceKronCLM {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.IsHermitian)
    (c β ζ : ℝ) (S : Matrix.SymmFrobenius (Fin 2 × Fin d)) :
    (asgdTraceKronCLM hH c β ζ S).toMatrix =
      (c * (H * asgdTopLeft S.toMatrix).trace) • asgdKronNoise β ζ H := rfl

/-- Stochastic ASGD trace covariance operator. -/
noncomputable def asgdStochOp {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.IsHermitian)
    (η β ζ : ℝ) (B : ℕ) :
    Matrix.SymmFrobenius (Fin 2 × Fin d) →L[ℝ] Matrix.SymmFrobenius (Fin 2 × Fin d) :=
  asgdDetSymmOp H η β ζ + asgdTraceKronCLM hH (η ^ 2 / (B : ℝ)) β ζ
lemma asgdStochOp_def {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.IsHermitian) (η β ζ : ℝ) (B : ℕ)
    (S : Matrix.SymmFrobenius (Fin 2 × Fin d)) : (asgdStochOp hH η β ζ B S).toMatrix =
      asgdDetMat H η β ζ * S.toMatrix * (asgdDetMat H η β ζ)ᵀ +
        ((η ^ 2 / (B : ℝ)) * (H * asgdTopLeft S.toMatrix).trace) • asgdKronNoise β ζ H := rfl
@[simp] lemma toMatrix_asgdStochOp {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.IsHermitian)
    (η β ζ : ℝ) (B : ℕ) (S : Matrix.SymmFrobenius (Fin 2 × Fin d)) :
    (asgdStochOp hH η β ζ B S).toMatrix =
      asgdDetMat H η β ζ * S.toMatrix * (asgdDetMat H η β ζ)ᵀ +
        ((η ^ 2 / (B : ℝ)) * (H * asgdTopLeft S.toMatrix).trace) • asgdKronNoise β ζ H := rfl

/-- Exact Gaussian minibatch covariance update operator for ASGD. -/
noncomputable def asgdStochOpExact {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.IsHermitian)
    (η β ζ : ℝ) (B : ℕ) :
    Matrix.SymmFrobenius (Fin 2 × Fin d) →L[ℝ] Matrix.SymmFrobenius (Fin 2 × Fin d) :=
  asgdDetSymmOp H η β ζ + LinearMap.toContinuousLinearMap
    { toFun := fun S ↦ (η ^ 2 / (B : ℝ)) • Matrix.SymmFrobenius.ofIsSymm
        (asgdKronNoise β ζ
          (H * asgdTopLeft S.toMatrix * H + (H * asgdTopLeft S.toMatrix).trace • H))
        (asgdKronNoise_isSymm β ζ <| by
          have hHs := Matrix.isHermitian_iff_isSymm.mp hH
          have hS0 := asgdTopLeft_isSymm S.isSymm_toMatrix
          exact (by rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, hHs.eq, hS0.eq,
            Matrix.mul_assoc] : (H * asgdTopLeft S.toMatrix * H).IsSymm).add (hHs.smul _))
      map_add' := fun S₁ S₂ ↦ by
        apply Matrix.SymmFrobenius.toMatrix_injective
        simp only [map_add, map_smul, Matrix.SymmFrobenius.toMatrix_ofIsSymm]
        rw [show asgdTopLeft (S₁.toMatrix + S₂.toMatrix) =
            asgdTopLeft S₁.toMatrix + asgdTopLeft S₂.toMatrix by ext; simp,
          Matrix.mul_add, Matrix.add_mul, Matrix.trace_add, add_smul]
        ext; simp only [Matrix.add_apply, Matrix.smul_apply, asgdKronNoise_apply, smul_eq_mul]; ring
      map_smul' := fun c S ↦ by
        apply Matrix.SymmFrobenius.toMatrix_injective
        simp only [map_smul, Matrix.SymmFrobenius.toMatrix_ofIsSymm, RingHom.id_apply]
        rw [show asgdTopLeft (c • S.toMatrix) = c • asgdTopLeft S.toMatrix by ext; simp,
          Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul]
        ext; simp only [Matrix.add_apply, Matrix.smul_apply, asgdKronNoise_apply, smul_eq_mul]
        ring }
lemma asgdStochOpExact_def {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.IsHermitian) (η β ζ : ℝ) (B : ℕ)
    (S : Matrix.SymmFrobenius (Fin 2 × Fin d)) : (asgdStochOpExact hH η β ζ B S).toMatrix =
      asgdDetMat H η β ζ * S.toMatrix * (asgdDetMat H η β ζ)ᵀ + (η ^ 2 / (B : ℝ)) • asgdKronNoise
        β ζ (H * asgdTopLeft S.toMatrix * H + (H * asgdTopLeft S.toMatrix).trace • H) := rfl
@[simp] lemma toMatrix_asgdStochOpExact {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.IsHermitian)
    (η β ζ : ℝ) (B : ℕ) (S : Matrix.SymmFrobenius (Fin 2 × Fin d)) :
    (asgdStochOpExact hH η β ζ B S).toMatrix =
      asgdDetMat H η β ζ * S.toMatrix * (asgdDetMat H η β ζ)ᵀ + (η ^ 2 / (B : ℝ)) • asgdKronNoise
        β ζ (H * asgdTopLeft S.toMatrix * H + (H * asgdTopLeft S.toMatrix).trace • H) := rfl

/-- Loewner `2/B` upper-bound ASGD covariance operator. -/
noncomputable def asgdStochOpTwoB {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.IsHermitian)
    (η β ζ : ℝ) (B : ℕ) :
    Matrix.SymmFrobenius (Fin 2 × Fin d) →L[ℝ] Matrix.SymmFrobenius (Fin 2 × Fin d) :=
  asgdDetSymmOp H η β ζ + asgdTraceKronCLM hH (2 * η ^ 2 / (B : ℝ)) β ζ
lemma asgdStochOpTwoB_def {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.IsHermitian) (η β ζ : ℝ) (B : ℕ)
    (S : Matrix.SymmFrobenius (Fin 2 × Fin d)) : (asgdStochOpTwoB hH η β ζ B S).toMatrix =
      asgdDetMat H η β ζ * S.toMatrix * (asgdDetMat H η β ζ)ᵀ +
        ((2 * η ^ 2 / (B : ℝ)) * (H * asgdTopLeft S.toMatrix).trace) • asgdKronNoise β ζ H := rfl
@[simp] lemma toMatrix_asgdStochOpTwoB {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.IsHermitian)
    (η β ζ : ℝ) (B : ℕ) (S : Matrix.SymmFrobenius (Fin 2 × Fin d)) :
    (asgdStochOpTwoB hH η β ζ B S).toMatrix =
      asgdDetMat H η β ζ * S.toMatrix * (asgdDetMat H η β ζ)ᵀ +
        ((2 * η ^ 2 / (B : ℝ)) * (H * asgdTopLeft S.toMatrix).trace) • asgdKronNoise β ζ H := rfl

open scoped Matrix.Norms.L2Operator in
/-- Full `2d × 2d` matrix extension of `asgdStochOp`. -/
noncomputable def asgdStochOpFull (H : Matrix (Fin d) (Fin d) ℝ) (η β ζ : ℝ) (B : ℕ) :
    Matrix (Fin 2 × Fin d) (Fin 2 × Fin d) ℝ →L[ℝ] Matrix (Fin 2 × Fin d) (Fin 2 × Fin d) ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ asgdDetMat H η β ζ * M * (asgdDetMat H η β ζ)ᵀ +
        ((η ^ 2 / (B : ℝ)) * (H * asgdTopLeft M).trace) • asgdKronNoise β ζ H
      map_add' := fun M₁ M₂ ↦ by
        rw [Matrix.mul_add, Matrix.add_mul, show asgdTopLeft (M₁ + M₂) = asgdTopLeft M₁ +
          asgdTopLeft M₂ by ext; simp, Matrix.mul_add, Matrix.trace_add, mul_add, add_smul]; abel
      map_smul' := fun c M ↦ by
        rw [Matrix.mul_smul, Matrix.smul_mul, show asgdTopLeft (c • M) = c • asgdTopLeft M by
          ext; simp, Matrix.mul_smul, Matrix.trace_smul, RingHom.id_apply]
        ext; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring }
open scoped Matrix.Norms.L2Operator in
lemma asgdStochOpFull_def (H : Matrix (Fin d) (Fin d) ℝ) (η β ζ : ℝ) (B : ℕ)
    (M : Matrix (Fin 2 × Fin d) (Fin 2 × Fin d) ℝ) : asgdStochOpFull H η β ζ B M =
      asgdDetMat H η β ζ * M * (asgdDetMat H η β ζ)ᵀ +
        ((η ^ 2 / (B : ℝ)) * (H * asgdTopLeft M).trace) • asgdKronNoise β ζ H := rfl
open scoped Matrix.Norms.L2Operator in
@[simp] lemma asgdStochOpFull_apply (H : Matrix (Fin d) (Fin d) ℝ) (η β ζ : ℝ) (B : ℕ)
    (M : Matrix (Fin 2 × Fin d) (Fin 2 × Fin d) ℝ) : asgdStochOpFull H η β ζ B M =
      asgdDetMat H η β ζ * M * (asgdDetMat H η β ζ)ᵀ +
        ((η ^ 2 / (B : ℝ)) * (H * asgdTopLeft M).trace) • asgdKronNoise β ζ H := rfl

private lemma asgdNoiseMat_mul_apply (B : ℕ) (ω : Fin B → EuclideanSpace ℝ (Fin d))
    (H : Matrix (Fin d) (Fin d) ℝ) (η β ζ : ℝ)
    (M : Matrix (Fin 2 × Fin d) (Fin 2 × Fin d) ℝ) (p q : Fin 2 × Fin d) :
    (asgdNoiseMat B ω H η β ζ * M) p q =
      ∑ k : Fin d, (-(η * asgdNoiseWeight β ζ p.1) * M (0, k) q) *
        (minibatchCovMatrix B ω p.2 k - H p.2 k) := by
  rcases p with ⟨r₁, i⟩; fin_cases r₁ <;>
    simp only [Fin.zero_eta, Fin.mk_one, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
      Fin.isValue, asgdNoiseMat_apply, asgdTwoBlockMat_zz, asgdTwoBlockMat_zo, asgdTwoBlockMat_oz,
      asgdTwoBlockMat_oo, Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero,
      Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, asgdNoiseWeight] <;>
    exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Exact Gaussian minibatch expectation of the ASGD random congruence update. -/
theorem expected_asgdStochMat_congr_eq {B : ℕ} (hB : 0 < B) {H : Matrix (Fin d) (Fin d) ℝ}
    (hH : H.PosSemidef) (η β ζ : ℝ) (S : Matrix.SymmFrobenius (Fin 2 × Fin d))
    (p q : Fin 2 × Fin d) :
    (∫ ω, (asgdStochMat B ω η β ζ * S.toMatrix * (asgdStochMat B ω η β ζ)ᵀ) p q
        ∂(Measure.pi fun _ : Fin B ↦ multivariateGaussian 0 H)) =
      (asgdStochOpExact hH.1 η β ζ B S).toMatrix p q := by
  let ν : Measure (Fin B → EuclideanSpace ℝ (Fin d)) :=
    Measure.pi fun _ : Fin B ↦ multivariateGaussian 0 H
  let A := asgdDetMat H η β ζ; let S₀₀ := asgdTopLeft S.toMatrix
  have hHs := Matrix.isHermitian_iff_isSymm.mp hH.1
  have hS₀₀_sym := asgdTopLeft_isSymm S.isSymm_toMatrix
  have hprob : ν.real Set.univ = 1 := by simp [ν]
  have hint_delta : ∀ i j, Integrable (fun ω ↦ minibatchCovMatrix B ω i j - H i j) ν :=
    fun i j ↦ (integrable_minibatchCovMatrix B H i j).sub (integrable_const _)
  have hmean0 : ∀ i j, (∫ ω, (minibatchCovMatrix B ω i j - H i j) ∂ν) = 0 := fun i j ↦ by
    rw [integral_sub (integrable_minibatchCovMatrix B H i j) (integrable_const _),
      integral_minibatchCovMatrix hB hH i j, integral_const, hprob, one_smul, sub_self]
  have hlin_int : ∀ (M : Matrix (Fin 2 × Fin d) (Fin 2 × Fin d) ℝ) (x y : Fin 2 × Fin d),
      Integrable (fun ω ↦ (asgdNoiseMat B ω H η β ζ * M) x y) ν ∧
        (∫ ω, (asgdNoiseMat B ω H η β ζ * M) x y ∂ν) = 0 := fun M x y ↦ by
    simp_rw [asgdNoiseMat_mul_apply]
    refine ⟨integrable_finsetSum _ fun k _ ↦ (hint_delta x.2 k).const_mul _, ?_⟩
    rw [integral_finsetSum _ fun k _ ↦ (hint_delta x.2 k).const_mul _]
    exact Finset.sum_eq_zero fun k _ ↦ by rw [integral_const_mul, hmean0 x.2 k, mul_zero]
  have hquad_pt : ∀ ω, (asgdNoiseMat B ω H η β ζ * S.toMatrix * (asgdNoiseMat B ω H η β ζ)ᵀ) p q =
      (η ^ 2 * asgdRankTwoMat β ζ p.1 q.1) *
        ((minibatchCovMatrix B ω - H) * S₀₀ * (minibatchCovMatrix B ω - H)) p.2 q.2 := fun ω ↦ by
    have hsym : ∀ l j, minibatchCovMatrix B ω j l - H j l = minibatchCovMatrix B ω l j - H l j :=
      fun l j ↦ by
        rw [show minibatchCovMatrix B ω j l = minibatchCovMatrix B ω l j by
          simp only [minibatchCovMatrix_apply]
          exact congrArg _ (Finset.sum_congr rfl fun _ _ ↦ by ring),
          show H j l = H l j from congrFun (congrFun hHs l) j]
    have hSN : ∀ k, (S.toMatrix * (asgdNoiseMat B ω H η β ζ)ᵀ) (0, k) q =
        (asgdNoiseMat B ω H η β ζ * S.toMatrix) q (0, k) := fun k ↦ by
      simpa [Matrix.transpose_transpose, S.transpose_toMatrix] using
        congrFun (congrFun (Matrix.transpose_mul S.toMatrix (asgdNoiseMat B ω H η β ζ)ᵀ) q) (0, k)
    rw [Matrix.mul_assoc, asgdNoiseMat_mul_apply]; simp_rw [hSN, asgdNoiseMat_mul_apply]
    simp only [S₀₀, asgdTopLeft_apply, asgdRankTwoMat_eq_mul, Matrix.mul_apply, Matrix.sub_apply,
      Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ by
      rw [hsym l q.2, S.toMatrix_apply_comm (0, l) (0, k)]; ring
  have hdecomp : ∀ ω, (asgdStochMat B ω η β ζ * S.toMatrix * (asgdStochMat B ω η β ζ)ᵀ) p q =
      (A * S.toMatrix * Aᵀ) p q + (asgdNoiseMat B ω H η β ζ * (S.toMatrix * Aᵀ)) q p +
        (asgdNoiseMat B ω H η β ζ * (S.toMatrix * Aᵀ)) p q +
        (asgdNoiseMat B ω H η β ζ * S.toMatrix * (asgdNoiseMat B ω H η β ζ)ᵀ) p q := fun ω ↦ by
    have hc : (A * S.toMatrix * (asgdNoiseMat B ω H η β ζ)ᵀ) p q =
        (asgdNoiseMat B ω H η β ζ * (S.toMatrix * Aᵀ)) q p := by
      simpa only [Matrix.transpose_apply, Matrix.transpose_mul, S.transpose_toMatrix,
        Matrix.transpose_transpose, Matrix.mul_assoc] using congrFun (congrFun
          (Matrix.transpose_mul (A * S.toMatrix) (asgdNoiseMat B ω H η β ζ)ᵀ) q) p
    rw [← hc, ← Matrix.mul_assoc (asgdNoiseMat B ω H η β ζ), asgdStochMat_eq_add B ω H η β ζ]
    simp only [A, Matrix.add_mul, Matrix.mul_add, Matrix.transpose_add, Matrix.add_apply]; ring
  have hint0 : Integrable (fun _ ↦ (A * S.toMatrix * Aᵀ) p q) ν := integrable_const _
  have hint1 := (hlin_int (S.toMatrix * Aᵀ) q p).1; have hint2 := (hlin_int (S.toMatrix * Aᵀ) p q).1
  have hint01 : Integrable (fun ω ↦ (A * S.toMatrix * Aᵀ) p q +
      (asgdNoiseMat B ω H η β ζ * (S.toMatrix * Aᵀ)) q p) ν := hint0.add hint1
  have hint012 : Integrable (fun ω ↦ ((A * S.toMatrix * Aᵀ) p q +
      (asgdNoiseMat B ω H η β ζ * (S.toMatrix * Aᵀ)) q p) +
      (asgdNoiseMat B ω H η β ζ * (S.toMatrix * Aᵀ)) p q) ν := hint01.add hint2
  have hint3 : Integrable (fun ω ↦
      (asgdNoiseMat B ω H η β ζ * S.toMatrix * (asgdNoiseMat B ω H η β ζ)ᵀ) p q) ν := by
    simp_rw [hquad_pt]
    exact (integrable_minibatchCenteredFourthMoment_entry B H S₀₀ p.2 q.2).const_mul _
  have hval3 : (∫ ω, (asgdNoiseMat B ω H η β ζ * S.toMatrix *
        (asgdNoiseMat B ω H η β ζ)ᵀ) p q ∂ν) =
      ((η ^ 2 / (B : ℝ)) • asgdKronNoise β ζ (H * S₀₀ * H + (H * S₀₀).trace • H)) p q := by
    simp_rw [hquad_pt]; rw [integral_const_mul]
    change (η ^ 2 * asgdRankTwoMat β ζ p.1 q.1) * minibatchCenteredFourthMoment B H S₀₀ p.2 q.2 = _
    rw [minibatch_centered_fourth_eq hB hH S₀₀, hS₀₀_sym.eq]
    simp only [Matrix.smul_apply, Matrix.add_apply, asgdKronNoise_apply, smul_eq_mul]; ring
  change (∫ ω, (asgdStochMat B ω η β ζ * S.toMatrix * (asgdStochMat B ω η β ζ)ᵀ) p q ∂ν) = _
  simp_rw [hdecomp]; rw [integral_add hint012 hint3, integral_add hint01 hint2,
    integral_add hint0 hint1, (hlin_int (S.toMatrix * Aᵀ) q p).2,
    (hlin_int (S.toMatrix * Aᵀ) p q).2, hval3, integral_const, toMatrix_asgdStochOpExact]
  simp [A, S₀₀, hprob]

end CovarianceOperators

section ConeDominanceAndEigenbasis

variable {d : ℕ}

private lemma traceKron_posSemidef {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.PosSemidef)
    {c : ℝ} (hc : 0 ≤ c) (β ζ : ℝ) {S : Matrix.SymmFrobenius (Fin 2 × Fin d)}
    (hS : S ∈ (ProperCone.psdCone (Fin 2 × Fin d) : Set (Matrix.SymmFrobenius (Fin 2 × Fin d)))) :
    ((c * (H * asgdTopLeft S.toMatrix).trace) • asgdKronNoise β ζ H).PosSemidef :=
  (asgdKronNoise_posSemidef β ζ hH).smul
    (mul_nonneg hc (hH.trace_mul_nonneg (asgdTopLeft_posSemidef hS)))

/-- `asgdStochOp` maps `ProperCone.psdCone (Fin 2 × Fin d)` into itself. -/
theorem asgdStochOp_mapsTo_psdCone {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.PosSemidef)
    (η β ζ : ℝ) (B : ℕ) : MapsTo (asgdStochOp hH.1 η β ζ B)
      (ProperCone.psdCone (Fin 2 × Fin d) : Set (Matrix.SymmFrobenius (Fin 2 × Fin d)))
      (ProperCone.psdCone (Fin 2 × Fin d) : Set (Matrix.SymmFrobenius (Fin 2 × Fin d))) :=
  fun _ hS ↦ (congrSymmCLM_mapsTo_psdCone _ hS).add (traceKron_posSemidef hH (by positivity) β ζ hS)

/-- `asgdStochOpExact` maps `ProperCone.psdCone (Fin 2 × Fin d)` into itself. -/
theorem asgdStochOpExact_mapsTo_psdCone {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.PosSemidef)
    (η β ζ : ℝ) (B : ℕ) : MapsTo (asgdStochOpExact hH.1 η β ζ B)
      (ProperCone.psdCone (Fin 2 × Fin d) : Set (Matrix.SymmFrobenius (Fin 2 × Fin d)))
      (ProperCone.psdCone (Fin 2 × Fin d) : Set (Matrix.SymmFrobenius (Fin 2 × Fin d))) := by
  intro S hS; have hS0 := asgdTopLeft_posSemidef hS
  have hHSH : (H * asgdTopLeft S.toMatrix * H).PosSemidef := by
    have h := hS0.mul_mul_conjTranspose_same H; rwa [hH.1.eq] at h
  exact (congrSymmCLM_mapsTo_psdCone _ hS).add
    ((asgdKronNoise_posSemidef β ζ (hHSH.add (hH.smul (hH.trace_mul_nonneg hS0)))).smul
      (by positivity))

/-- `asgdStochOpTwoB` maps `ProperCone.psdCone (Fin 2 × Fin d)` into itself. -/
theorem asgdStochOpTwoB_mapsTo_psdCone {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.PosSemidef)
    (η β ζ : ℝ) (B : ℕ) : MapsTo (asgdStochOpTwoB hH.1 η β ζ B)
      (ProperCone.psdCone (Fin 2 × Fin d) : Set (Matrix.SymmFrobenius (Fin 2 × Fin d)))
      (ProperCone.psdCone (Fin 2 × Fin d) : Set (Matrix.SymmFrobenius (Fin 2 × Fin d))) :=
  fun _ hS ↦ (congrSymmCLM_mapsTo_psdCone _ hS).add (traceKron_posSemidef hH (by positivity) β ζ hS)

private lemma nonempty_fin2_prod [NeZero d] : Nonempty (Fin 2 × Fin d) :=
  ⟨(0, ⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩)⟩

/-- Deterministic spectral-radius lower bound for `asgdStochOp`. -/
theorem asgd_det_upper_bound [NeZero d] {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.PosSemidef)
    (η β ζ : ℝ) (B : ℕ) :
    gelfandRadius (asgdDetSymmOp H η β ζ) ≤ gelfandRadius (asgdStochOp hH.1 η β ζ B) := by
  have : Nonempty (Fin 2 × Fin d) := nonempty_fin2_prod
  refine gelfandRadius_le_of_psdCone_le (congrSymmCLM_mapsTo_psdCone _)
    (asgdStochOp_mapsTo_psdCone hH η β ζ B) fun S hS ↦ ?_
  rw [SetLike.mem_coe, ProperCone.mem_psdCone_iff, map_sub, toMatrix_asgdStochOp,
    toMatrix_asgdDetSymmOp, add_sub_cancel_left]
  exact traceKron_posSemidef hH (by positivity) β ζ hS

/-- Spectral-radius dominance of `asgdStochOpExact` over `asgdStochOp`. -/
theorem asgd_stochOp_le_exact_radius [NeZero d] {H : Matrix (Fin d) (Fin d) ℝ}
    (hH : H.PosSemidef) (η β ζ : ℝ) (B : ℕ) :
    gelfandRadius (asgdStochOp hH.1 η β ζ B) ≤ gelfandRadius (asgdStochOpExact hH.1 η β ζ B) := by
  have : Nonempty (Fin 2 × Fin d) := nonempty_fin2_prod
  refine gelfandRadius_le_of_psdCone_le (asgdStochOp_mapsTo_psdCone hH η β ζ B)
    (asgdStochOpExact_mapsTo_psdCone hH η β ζ B) fun S hS ↦ ?_
  rw [SetLike.mem_coe, ProperCone.mem_psdCone_iff, map_sub]
  have hHSH : (H * asgdTopLeft S.toMatrix * H).PosSemidef := by
    have h := (asgdTopLeft_posSemidef hS).mul_mul_conjTranspose_same H; rwa [hH.1.eq] at h
  rw [show (asgdStochOpExact hH.1 η β ζ B S).toMatrix - (asgdStochOp hH.1 η β ζ B S).toMatrix =
      (η ^ 2 / (B : ℝ)) • asgdKronNoise β ζ (H * asgdTopLeft S.toMatrix * H) by
    ext p q; rw [Matrix.sub_apply, toMatrix_asgdStochOpExact, toMatrix_asgdStochOp]
    simp only [Matrix.add_apply, Matrix.smul_apply, asgdKronNoise_apply, smul_eq_mul]; ring]
  exact (asgdKronNoise_posSemidef β ζ hHSH).smul (by positivity)

/-- Spectral-radius dominance of `asgdStochOpTwoB` over `asgdStochOpExact`. -/
theorem asgd_exact_le_twoB_radius [NeZero d] {H : Matrix (Fin d) (Fin d) ℝ}
    (hH : H.PosSemidef) (η β ζ : ℝ) (B : ℕ) :
    gelfandRadius (asgdStochOpExact hH.1 η β ζ B) ≤
      gelfandRadius (asgdStochOpTwoB hH.1 η β ζ B) := by
  have : Nonempty (Fin 2 × Fin d) := nonempty_fin2_prod
  refine gelfandRadius_le_of_psdCone_le (asgdStochOpExact_mapsTo_psdCone hH η β ζ B)
    (asgdStochOpTwoB_mapsTo_psdCone hH η β ζ B) fun S hS ↦ ?_
  rw [SetLike.mem_coe, ProperCone.mem_psdCone_iff, map_sub]
  have hloew := Matrix.le_iff.mp (posSemidef_mul_mul_le_trace_mul hH (asgdTopLeft_posSemidef hS))
  rw [show (asgdStochOpTwoB hH.1 η β ζ B S).toMatrix -
      (asgdStochOpExact hH.1 η β ζ B S).toMatrix = (η ^ 2 / (B : ℝ)) • asgdKronNoise β ζ
        ((H * asgdTopLeft S.toMatrix).trace • H - H * asgdTopLeft S.toMatrix * H) by
    ext p q; rw [Matrix.sub_apply, toMatrix_asgdStochOpTwoB, toMatrix_asgdStochOpExact]
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, asgdKronNoise_apply,
      smul_eq_mul]; ring]
  exact (asgdKronNoise_posSemidef β ζ hloew).smul (by positivity)

/-- Krein–Rutman eigenmatrix theorem for `asgdStochOp`. -/
theorem asgd_kreinRutman [NeZero d] {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.PosSemidef)
    (η β ζ : ℝ) (B : ℕ) :
    ∃ Sstar ∈ (ProperCone.psdCone (Fin 2 × Fin d) : Set (Matrix.SymmFrobenius (Fin 2 × Fin d))),
      Sstar ≠ 0 ∧
        asgdStochOp hH.1 η β ζ B Sstar = gelfandRadius (asgdStochOp hH.1 η β ζ B) • Sstar := by
  have : Nonempty (Fin 2 × Fin d) := nonempty_fin2_prod
  exact kreinRutman_psdCone _ (asgdStochOp_mapsTo_psdCone hH η β ζ B)

open scoped Matrix.Norms.L2Operator in
/-- Symmetric reduction for ASGD: extending `asgdStochOp` to all `2d × 2d` matrices preserves its
Gelfand spectral radius. -/
theorem asgd_full_eq_symm [NeZero d] {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.PosSemidef)
    (η β ζ : ℝ) (B : ℕ) :
    gelfandRadius (asgdStochOpFull H η β ζ B) = gelfandRadius (asgdStochOp hH.1 η β ζ B) := by
  have : Nonempty (Fin 2 × Fin d) := nonempty_fin2_prod
  have hHs := Matrix.isHermitian_iff_isSymm.mp hH.1
  refine gelfandRadius_full_eq_symm_of_skew_dom (asgdDetMat H η β ζ) (asgdStochOpFull H η β ζ B)
    (asgdStochOp hH.1 η β ζ B) (fun S ↦ by rw [toMatrix_asgdStochOp, asgdStochOpFull_apply])
    (fun K hK ↦ ?_)
    (by rw [← gelfandRadius_congrSymmCLM_eq_sq]; exact asgd_det_upper_bound hH η β ζ B)
  have hK0 : (asgdTopLeft K)ᵀ = -asgdTopLeft K := by
    ext i j; simpa [asgdTopLeft_apply, Matrix.transpose_apply] using congrFun (congrFun hK (0, i)) _
  have htr : (H * asgdTopLeft K).trace = -(H * asgdTopLeft K).trace := by
    calc (H * asgdTopLeft K).trace = ((asgdTopLeft K)ᵀ * Hᵀ).trace := by
          rw [← Matrix.trace_transpose, Matrix.transpose_mul]
      _ = -(H * asgdTopLeft K).trace := by
          rw [hK0, hHs.eq, Matrix.neg_mul, Matrix.trace_neg, Matrix.trace_mul_comm]
  simp [asgdStochOpFull_apply, show (H * asgdTopLeft K).trace = 0 by linarith]

/-- Per-coordinate `2 × 2` companion block of ASGD in the eigenbasis of `H`. -/
def asgdBlock (lam η β ζ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun r₁ r₂ ↦ match r₁, r₂ with
    | 0, 0 => 1 + β - η * (ζ + 1 - β) * lam | 0, 1 => -β
    | 1, 0 => 1 - η * ζ * lam | 1, 1 => 0
lemma asgdBlock_def (lam η β ζ : ℝ) : asgdBlock lam η β ζ = Matrix.of fun r₁ r₂ ↦ match r₁, r₂ with
  | 0, 0 => 1 + β - η * (ζ + 1 - β) * lam | 0, 1 => -β
  | 1, 0 => 1 - η * ζ * lam | 1, 1 => 0 := rfl
lemma asgdBlock_apply (lam η β ζ : ℝ) (r₁ r₂ : Fin 2) :
    asgdBlock lam η β ζ r₁ r₂ = match r₁, r₂ with
      | 0, 0 => 1 + β - η * (ζ + 1 - β) * lam | 0, 1 => -β
      | 1, 0 => 1 - η * ζ * lam | 1, 1 => 0 := rfl
@[simp] lemma asgdBlock_zero_zero (lam η β ζ : ℝ) :
    asgdBlock lam η β ζ 0 0 = 1 + β - η * (ζ + 1 - β) * lam := rfl
@[simp] lemma asgdBlock_zero_one (lam η β ζ : ℝ) : asgdBlock lam η β ζ 0 1 = -β := rfl
@[simp] lemma asgdBlock_one_zero (lam η β ζ : ℝ) : asgdBlock lam η β ζ 1 0 = 1 - η * ζ * lam := rfl
@[simp] lemma asgdBlock_one_one (lam η β ζ : ℝ) : asgdBlock lam η β ζ 1 1 = 0 := rfl

/-- Block-diagonal deterministic ASGD transition matrix `blkdiag(A_1, ..., A_d)`. -/
def asgdDetDiagMat (lam : Fin d → ℝ) (η β ζ : ℝ) : Matrix (Fin 2 × Fin d) (Fin 2 × Fin d) ℝ :=
  Matrix.blockDiagonal fun i ↦ asgdBlock (lam i) η β ζ
lemma asgdDetDiagMat_def (lam : Fin d → ℝ) (η β ζ : ℝ) :
    asgdDetDiagMat lam η β ζ = Matrix.blockDiagonal fun i ↦ asgdBlock (lam i) η β ζ := rfl
@[simp] lemma asgdDetDiagMat_apply (lam : Fin d → ℝ) (η β ζ : ℝ) (p q : Fin 2 × Fin d) :
    asgdDetDiagMat lam η β ζ p q =
      if p.2 = q.2 then asgdBlock (lam p.2) η β ζ p.1 q.1 else 0 :=
  Matrix.blockDiagonal_apply _ p q

private lemma asgdDetDiagMat_eq_asgdDetMat (lam : Fin d → ℝ) (η β ζ : ℝ) :
    asgdDetDiagMat lam η β ζ = asgdDetMat (Matrix.diagonal lam) η β ζ := by
  ext ⟨r₁, i⟩ ⟨r₂, j⟩; fin_cases r₁ <;> fin_cases r₂ <;> by_cases hij : i = j <;> simp [hij]

/-- Eigenbasis-rotated ASGD stochastic covariance operator. -/
noncomputable def asgdStochOpDiag (lam : Fin d → ℝ) (η β ζ : ℝ) (B : ℕ) :
    Matrix.SymmFrobenius (Fin 2 × Fin d) →L[ℝ] Matrix.SymmFrobenius (Fin 2 × Fin d) :=
  congrSymmCLM (asgdDetDiagMat lam η β ζ) +
    asgdTraceKronCLM (Matrix.isHermitian_iff_isSymm.mpr (Matrix.isSymm_diagonal lam))
      (η ^ 2 / (B : ℝ)) β ζ
lemma asgdStochOpDiag_def (lam : Fin d → ℝ) (η β ζ : ℝ) (B : ℕ)
    (S : Matrix.SymmFrobenius (Fin 2 × Fin d)) : (asgdStochOpDiag lam η β ζ B S).toMatrix =
      asgdDetDiagMat lam η β ζ * S.toMatrix * (asgdDetDiagMat lam η β ζ)ᵀ +
        ((η ^ 2 / (B : ℝ)) * (Matrix.diagonal lam * asgdTopLeft S.toMatrix).trace) •
          asgdKronNoise β ζ (Matrix.diagonal lam) := rfl
@[simp] lemma toMatrix_asgdStochOpDiag (lam : Fin d → ℝ) (η β ζ : ℝ) (B : ℕ)
    (S : Matrix.SymmFrobenius (Fin 2 × Fin d)) : (asgdStochOpDiag lam η β ζ B S).toMatrix =
      asgdDetDiagMat lam η β ζ * S.toMatrix * (asgdDetDiagMat lam η β ζ)ᵀ +
        ((η ^ 2 / (B : ℝ)) * (Matrix.diagonal lam * asgdTopLeft S.toMatrix).trace) •
          asgdKronNoise β ζ (Matrix.diagonal lam) := rfl

private def asgdLift2d (Q : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin 2 × Fin d) (Fin 2 × Fin d) ℝ :=
  Matrix.of fun p q ↦ if p.1 = q.1 then Q p.2 q.2 else 0
private lemma asgdLift2d_transpose (Q : Matrix (Fin d) (Fin d) ℝ) :
    (asgdLift2d Q)ᵀ = asgdLift2d Qᵀ := by
  ext ⟨r₁, i⟩ ⟨r₂, j⟩; by_cases h : r₁ = r₂ <;> simp [asgdLift2d, h, eq_comm]
private lemma asgdLift2d_one : asgdLift2d (1 : Matrix (Fin d) (Fin d) ℝ) = 1 := by
  ext ⟨r₁, i⟩ ⟨r₂, j⟩; by_cases h : r₁ = r₂ <;> simp [asgdLift2d, Matrix.one_apply, Prod.ext_iff, h]
private lemma asgdLift2d_mul (Q₁ Q₂ : Matrix (Fin d) (Fin d) ℝ) :
    asgdLift2d Q₁ * asgdLift2d Q₂ = asgdLift2d (Q₁ * Q₂) := by
  ext ⟨r₁, i⟩ ⟨r₂, j⟩; rw [Matrix.mul_apply, Fintype.sum_prod_type]
  by_cases hr : r₁ = r₂
  · subst hr; rw [Finset.sum_eq_single r₁]
    · simp [asgdLift2d, Matrix.mul_apply]
    · intro r _ hne; exact Finset.sum_eq_zero fun _ _ ↦ by simp [asgdLift2d, Ne.symm hne]
    · simp
  · refine (Finset.sum_eq_zero fun r _ ↦ Finset.sum_eq_zero fun _ _ ↦ ?_).trans
      (by simp [asgdLift2d, hr])
    by_cases h1 : r₁ = r
    · subst h1; simp [asgdLift2d, hr]
    · simp [asgdLift2d, h1]
private lemma asgdLift2d_unitary {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.IsHermitian) :
    (asgdLift2d (sortedEigenUnitary hH))ᵀ * asgdLift2d (sortedEigenUnitary hH) = 1 ∧
      asgdLift2d (sortedEigenUnitary hH) * (asgdLift2d (sortedEigenUnitary hH))ᵀ = 1 :=
  ⟨by rw [asgdLift2d_transpose, asgdLift2d_mul, sortedEigenUnitary_transpose_mul hH,
      asgdLift2d_one],
   by rw [asgdLift2d_transpose, asgdLift2d_mul, sortedEigenUnitary_mul_transpose hH,
      asgdLift2d_one]⟩
private lemma asgdLift2d_conj_block (Q : Matrix (Fin d) (Fin d) ℝ)
    (M : Matrix (Fin 2 × Fin d) (Fin 2 × Fin d) ℝ) (r₁ r₂ : Fin 2) (i j : Fin d) :
    ((asgdLift2d Q)ᵀ * M * asgdLift2d Q) (r₁, i) (r₂, j) =
      (Qᵀ * Matrix.of (fun k l ↦ M (r₁, k) (r₂, l)) * Q) i j := by
  simp only [Matrix.mul_apply, Fintype.sum_prod_type]; rw [Finset.sum_eq_single r₂]
  · refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp only [asgdLift2d, Matrix.of_apply, ↓reduceIte]; congr 1; rw [Finset.sum_eq_single r₁]
    · exact Finset.sum_congr rfl fun _ _ ↦ by simp
    · intro r _ hne; exact Finset.sum_eq_zero fun _ _ ↦ by simp [hne]
    · simp
  · intro r _ hne; exact Finset.sum_eq_zero fun _ _ ↦ by simp [asgdLift2d, hne]
  · simp

private lemma congrSymmCLM_conj_detMat {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.IsHermitian)
    (η β ζ : ℝ) (S : Matrix.SymmFrobenius (Fin 2 × Fin d)) :
    congrSymmCLM (asgdLift2d (sortedEigenUnitary hH))ᵀ (asgdDetSymmOp H η β ζ S) =
      congrSymmCLM (asgdDetDiagMat (sortedEigenvalues hH) η β ζ)
        (congrSymmCLM (asgdLift2d (sortedEigenUnitary hH))ᵀ S) := by
  let Q := sortedEigenUnitary hH; have hQtQ := sortedEigenUnitary_transpose_mul hH
  have hconj : (asgdLift2d Q)ᵀ * asgdDetMat H η β ζ * asgdLift2d Q =
      asgdDetDiagMat (sortedEigenvalues hH) η β ζ := by
    rw [asgdDetDiagMat_eq_asgdDetMat, ← sortedEigenUnitary_conj_eq_diagonal hH]
    ext ⟨r₁, i⟩ ⟨r₂, j⟩; rw [asgdLift2d_conj_block]
    fin_cases r₁ <;> fin_cases r₂ <;> simp only [Fin.zero_eta, Fin.mk_one]
    · change (Qᵀ * ((1 + β) • (1 : Matrix (Fin d) (Fin d) ℝ) - (η * (ζ + 1 - β)) • H) * Q) i j = _
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hQtQ,
        Matrix.mul_smul, Matrix.smul_mul]; rfl
    · change (Qᵀ * ((-β) • (1 : Matrix (Fin d) (Fin d) ℝ)) * Q) i j = _
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hQtQ]; rfl
    · change (Qᵀ * ((1 : Matrix (Fin d) (Fin d) ℝ) - (η * ζ) • H) * Q) i j = _
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hQtQ, Matrix.mul_smul,
        Matrix.smul_mul]; rfl
    · change (Qᵀ * (0 : Matrix (Fin d) (Fin d) ℝ) * Q) i j = _
      rw [Matrix.mul_zero, Matrix.zero_mul]; rfl
  have hmat : (asgdLift2d Q)ᵀ * asgdDetMat H η β ζ =
      asgdDetDiagMat (sortedEigenvalues hH) η β ζ * (asgdLift2d Q)ᵀ := by
    rw [← Matrix.mul_one ((asgdLift2d Q)ᵀ * asgdDetMat H η β ζ), ← (asgdLift2d_unitary hH).2,
      ← Matrix.mul_assoc _ (asgdLift2d Q), hconj]
  rw [asgdDetSymmOp_def, ← ContinuousLinearMap.comp_apply, ← congrSymmCLM_mul, hmat,
    congrSymmCLM_mul, ContinuousLinearMap.comp_apply]

/-- Orthogonal rotation into the eigenbasis of `H` preserves the Gelfand spectral radius of
`asgdStochOp`. -/
theorem gelfandRadius_asgdStochOp_eq_diag {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.IsHermitian)
    (η β ζ : ℝ) (B : ℕ) : gelfandRadius (asgdStochOp hH η β ζ B) =
      gelfandRadius (asgdStochOpDiag (sortedEigenvalues hH) η β ζ B) := by
  let Q := sortedEigenUnitary hH; obtain ⟨hQtQ, hQQt⟩ := asgdLift2d_unitary hH
  refine gelfandRadius_congr_orthogonal hQtQ hQQt fun S ↦ ?_
  have hdet := congrArg Matrix.SymmFrobenius.toMatrix (congrSymmCLM_conj_detMat hH η β ζ S)
  simp only [toMatrix_congrSymmCLM, Matrix.transpose_transpose] at hdet
  have hkron : (asgdLift2d Q)ᵀ * asgdKronNoise β ζ H * asgdLift2d Q =
      asgdKronNoise β ζ (Matrix.diagonal (sortedEigenvalues hH)) := by
    ext ⟨r₁, i⟩ ⟨r₂, j⟩; rw [asgdLift2d_conj_block]
    change (Qᵀ * ((asgdRankTwoMat β ζ r₁ r₂) • H) * Q) i j = _
    rw [Matrix.mul_smul, Matrix.smul_mul, sortedEigenUnitary_conj_eq_diagonal hH]
    simp [asgdKronNoise_apply]
  have htr_eq : (Matrix.diagonal (sortedEigenvalues hH) *
      asgdTopLeft ((asgdLift2d Q)ᵀ * S.toMatrix * asgdLift2d Q)).trace =
        (H * asgdTopLeft S.toMatrix).trace := by
    rw [show asgdTopLeft ((asgdLift2d Q)ᵀ * S.toMatrix * asgdLift2d Q) =
        Qᵀ * asgdTopLeft S.toMatrix * Q by
      ext k l; simpa [asgdTopLeft_def] using asgdLift2d_conj_block Q S.toMatrix 0 0 k l,
      ← sortedEigenUnitary_conj_eq_diagonal hH]
    have hQ := sortedEigenUnitary_mul_transpose hH
    calc (Qᵀ * H * Q * (Qᵀ * asgdTopLeft S.toMatrix * Q)).trace
        = (Qᵀ * (H * (Q * Qᵀ) * asgdTopLeft S.toMatrix * Q)).trace := by
          simp only [Matrix.mul_assoc]
      _ = ((Q * Qᵀ) * (H * asgdTopLeft S.toMatrix)).trace := by
          rw [hQ, Matrix.mul_one, Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
          rw [hQ, Matrix.mul_one, Matrix.one_mul]
      _ = (H * asgdTopLeft S.toMatrix).trace := by rw [hQ, Matrix.one_mul]
  apply Matrix.SymmFrobenius.toMatrix_injective
  simp only [toMatrix_congrSymmCLM, toMatrix_asgdStochOp, toMatrix_asgdStochOpDiag,
    Matrix.transpose_transpose, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
  dsimp only [Q] at hdet hkron htr_eq ⊢; rw [← toMatrix_asgdDetSymmOp, hdet, htr_eq, hkron]

/-- Spectral radius of `asgdDetSymmOp` equals the maximum squared block spectral radius across the
eigenvalues of `H`. -/
theorem gelfandRadius_asgdDetSymmOp_eq [NeZero d] {H : Matrix (Fin d) (Fin d) ℝ}
    (hH : H.IsHermitian) (η β ζ : ℝ) :
    gelfandRadius (asgdDetSymmOp H η β ζ) =
        gelfandRadius (Matrix.toEuclideanCLM (𝕜 := ℝ)
          (asgdDetDiagMat (sortedEigenvalues hH) η β ζ)) ^ 2 ∧
      gelfandRadius (asgdDetSymmOp H η β ζ) =
        (Finset.univ.sup' Finset.univ_nonempty fun i : Fin d ↦
          gelfandRadius (Matrix.toEuclideanCLM (𝕜 := ℝ)
            (asgdBlock (sortedEigenvalues hH i) η β ζ))) ^ 2 := by
  have : Nonempty (Fin d) := ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩⟩
  obtain ⟨hQtQ, hQQt⟩ := asgdLift2d_unitary hH
  rw [gelfandRadius_congr_orthogonal hQtQ hQQt (congrSymmCLM_conj_detMat hH η β ζ),
    gelfandRadius_congrSymmCLM_eq_sq]
  exact ⟨rfl, by rw [asgdDetDiagMat_def, gelfandRadius_blockDiagonal_toEuclideanCLM]⟩

end ConeDominanceAndEigenbasis

section DeterministicStabilityAndGap

variable {d : ℕ}

private lemma asgdBlock_charpoly_isRoot_iff (lam η β ζ : ℝ) (z : ℂ) :
    ((asgdBlock lam η β ζ).map Complex.ofReal).charpoly.IsRoot z ↔
      z ^ 2 + ((-(1 + β - η * (ζ + 1 - β) * lam) : ℝ) : ℂ) * z +
        ((β * (1 - η * ζ * lam) : ℝ) : ℂ) = 0 := by
  refine (charpoly_fin_two_companion (1 + β - η * (ζ + 1 - β) * lam) (-β)
    (1 - η * ζ * lam) z).trans ?_
  constructor <;> intro h <;> (push_cast at h ⊢; linear_combination h)

private lemma norm_le_gelfandRadius_of_isRoot {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    (A : Matrix n n ℝ) {z : ℂ} (hz : (A.map Complex.ofReal).charpoly.IsRoot z) :
    ‖z‖ ≤ gelfandRadius (Matrix.toEuclideanCLM (𝕜 := ℝ) A) := by
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  have hr : 0 < gelfandRadius (Matrix.toEuclideanCLM (𝕜 := ℝ) A) + ε := by
    linarith [gelfandRadius_nonneg (Matrix.toEuclideanCLM (𝕜 := ℝ) A)]
  exact (gelfandRadius_toEuclideanCLM_lt_iff_charpoly A hr).mp (by linarith) z hz

/-- Deterministic ASGD stability band: every block `asgdBlock λ_i η β ζ` has all complex
eigenvalues inside the open unit disk (equivalently `gelfandRadius (asgdDetSymmOp H η β ζ) < 1`)
iff `β < 1` and `η < 2 * (1 + β) / ((1 - β + ζ * (1 + β)) * eigMax hH.1)`. -/
theorem lem_ASGD_det_band [NeZero d] {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.PosDef)
    {η β ζ : ℝ} (hβ0 : 0 ≤ β) (hζ : 0 < ζ) (hη : 0 < η) :
    ((∀ i : Fin d, ∀ z : ℂ,
        ((asgdBlock (sortedEigenvalues hH.1 i) η β ζ).map Complex.ofReal).charpoly.IsRoot z →
          ‖z‖ < 1) ↔
      β < 1 ∧ η < 2 * (1 + β) / ((1 - β + ζ * (1 + β)) * eigMax hH.1)) ∧
    (gelfandRadius (asgdDetSymmOp H η β ζ) < 1 ↔
      β < 1 ∧ η < 2 * (1 + β) / ((1 - β + ζ * (1 + β)) * eigMax hH.1)) := by
  have hd : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  have hchar : (∀ i : Fin d, ∀ z : ℂ,
      ((asgdBlock (sortedEigenvalues hH.1 i) η β ζ).map Complex.ofReal).charpoly.IsRoot z →
        ‖z‖ < 1) ↔ β < 1 ∧ η < 2 * (1 + β) / ((1 - β + ζ * (1 + β)) * eigMax hH.1) := by
    constructor
    · intro hall; let i₀ : Fin d := ⟨0, hd⟩
      have hschur := (schur_quadratic_lt_one_iff
        (-(1 + β - η * (ζ + 1 - β) * sortedEigenvalues hH.1 i₀))
        (β * (1 - η * ζ * sortedEigenvalues hH.1 i₀))).mp fun z hz ↦
          hall i₀ z ((asgdBlock_charpoly_isRoot_iff _ _ _ _ z).mpr hz)
      change _ at hschur; rw [← eigMax_def hH.1] at hschur
      have hL : 0 < eigMax hH.1 := eigMax_pos hH
      have hc : 0 < η * eigMax hH.1 * (1 + ζ) := by positivity
      have hpos : 0 < (η * eigMax hH.1 * (1 + ζ)) * (1 - β) := by linarith [hschur.2.1]
      have hβ1 : β < 1 := by linarith [(mul_pos_iff_of_pos_left hc).mp hpos]
      have : 0 < 1 - β := sub_pos.mpr hβ1
      exact ⟨hβ1, (lt_div_iff₀ (by positivity)).mpr (by linarith [hschur.2.2])⟩
    · rintro ⟨hβ1, hη_lt⟩ i z hz; let lam := sortedEigenvalues hH.1 i
      have hlam_pos : 0 < lam := pos_sortedEigenvalues hH i
      have hlam_le : lam ≤ eigMax hH.1 := sortedEigenvalues_le_eigMax hH.1 i
      have h1b : 0 < 1 - β := sub_pos.mpr hβ1; have hcoef : 0 < 1 - β + ζ * (1 + β) := by positivity
      have hmax_prod := (lt_div_iff₀ (mul_pos hcoef (eigMax_pos hH))).mp hη_lt
      have hi_prod : η * lam * (1 - β + ζ * (1 + β)) < 2 * (1 + β) := by
        have : lam * (1 - β + ζ * (1 + β)) ≤ (1 - β + ζ * (1 + β)) * eigMax hH.1 := by nlinarith
        exact (show η * lam * (1 - β + ζ * (1 + β)) ≤ η * ((1 - β + ζ * (1 + β)) * eigMax hH.1)
          by nlinarith).trans_lt hmax_prod
      have hζlam0 : 0 < η * ζ * lam := by positivity
      have hζlam : η * ζ * lam < 2 := by nlinarith
      rw [asgdBlock_charpoly_isRoot_iff] at hz
      refine (schur_quadratic_lt_one_iff (-(1 + β - η * (ζ + 1 - β) * lam))
        (β * (1 - η * ζ * lam))).mpr ⟨abs_lt.mpr ⟨?_, ?_⟩, ?_, by linarith⟩ z hz
      · nlinarith [mul_le_mul_of_nonneg_left hζlam.le hβ0]
      · nlinarith [mul_nonneg hβ0 hζlam0.le]
      · rw [show 1 + -(1 + β - η * (ζ + 1 - β) * lam) + β * (1 - η * ζ * lam) =
          η * lam * (1 - β) * (1 + ζ) by ring]; positivity
  refine ⟨hchar, ?_⟩; rw [← hchar, (gelfandRadius_asgdDetSymmOp_eq hH.1 η β ζ).2]
  let S := Finset.univ.sup' Finset.univ_nonempty fun i : Fin d ↦
    gelfandRadius (Matrix.toEuclideanCLM (𝕜 := ℝ) (asgdBlock (sortedEigenvalues hH.1 i) η β ζ))
  have hS_nn : 0 ≤ S := le_trans (gelfandRadius_nonneg _)
    (Finset.le_sup' (fun i : Fin d ↦ gelfandRadius (Matrix.toEuclideanCLM (𝕜 := ℝ)
      (asgdBlock (sortedEigenvalues hH.1 i) η β ζ))) (Finset.mem_univ ⟨0, hd⟩))
  rw [show S ^ 2 < 1 ↔ S < 1 from ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩, Finset.sup'_lt_iff]
  exact ⟨fun h i z hz ↦ (gelfandRadius_toEuclideanCLM_lt_one_iff_charpoly _).mp
    (h i (Finset.mem_univ i)) z hz,
    fun h i _ ↦ (gelfandRadius_toEuclideanCLM_lt_one_iff_charpoly _).mpr (h i)⟩

/-- Deterministic ASGD spectral-gap upper bound across real and complex eigenvalue regimes. -/
theorem asgd_det_gap_bound [NeZero d] {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.PosDef)
    {η β ζ : ℝ} (hβ1 : β < 1) (hζ : 0 < ζ) (hη : 0 < η) :
    1 - gelfandRadius (asgdDetSymmOp H η β ζ) ≤
      min (4 * η * eigMin hH.1 * (1 + ζ)) ((1 - β) + η * β * ζ * eigMin hH.1) := by
  have hd : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  let imin : Fin d := ⟨d - 1, Nat.sub_lt hd one_pos⟩
  let μ := eigMin hH.1; have hμ_pos : 0 < μ := eigMin_pos hH
  have hρ_ge : gelfandRadius (Matrix.toEuclideanCLM (𝕜 := ℝ) (asgdBlock μ η β ζ)) ^ 2 ≤
      gelfandRadius (asgdDetSymmOp H η β ζ) := by
    rw [(gelfandRadius_asgdDetSymmOp_eq hH.1 η β ζ).2]
    have hle := Finset.le_sup' (fun i : Fin d ↦ gelfandRadius (Matrix.toEuclideanCLM (𝕜 := ℝ)
      (asgdBlock (sortedEigenvalues hH.1 i) η β ζ))) (Finset.mem_univ imin)
    rw [← eigMin_def hH.1] at hle; exact pow_le_pow_left₀ (gelfandRadius_nonneg _) hle 2
  let a := 1 + β - η * (ζ + 1 - β) * μ; let c := 1 - η * ζ * μ
  have hroot_le : ∀ z : ℂ, z ^ 2 + ((-a : ℝ) : ℂ) * z + ((β * c : ℝ) : ℂ) = 0 →
      ‖z‖ ^ 2 ≤ gelfandRadius (asgdDetSymmOp H η β ζ) := fun z hz ↦
    (pow_le_pow_left₀ (norm_nonneg z)
      (norm_le_gelfandRadius_of_isRoot _ ((asgdBlock_charpoly_isRoot_iff μ η β ζ z).mpr hz))
      2).trans hρ_ge
  have hprod_bound : 1 - gelfandRadius (asgdDetSymmOp H η β ζ) ≤ (1 - β) + η * β * ζ * μ := by
    by_cases hdisc : a ^ 2 ≤ 4 * β * c
    · let D := Real.sqrt (4 * β * c - a ^ 2)
      have hD2 : D ^ 2 = 4 * β * c - a ^ 2 := Real.sq_sqrt (by linarith)
      let z : ℂ := ((a / 2 : ℝ) : ℂ) + ((D / 2 : ℝ) : ℂ) * Complex.I
      have hle := hroot_le z (by
        apply Complex.ext
        · simp [z, pow_two]; ring_nf; rw [hD2]; ring
        · simp [z, pow_two]; ring)
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at hle
      have hnsq : a / 2 * (a / 2) + D / 2 * (D / 2) = β * c := by ring_nf; rw [hD2]; ring
      simp only [z, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im,
        Complex.mul_im, zero_add, hnsq] at hle; dsimp only [c] at hle; linarith
    · let D := Real.sqrt (a ^ 2 - 4 * β * c)
      have hD2 : D ^ 2 = a ^ 2 - 4 * β * c := Real.sq_sqrt (by linarith)
      let r₁ : ℝ := (a + D) / 2; let r₂ : ℝ := (a - D) / 2
      have hb₁ : r₁ ^ 2 ≤ gelfandRadius (asgdDetSymmOp H η β ζ) := by
        simpa [Complex.norm_real, Real.norm_eq_abs, sq_abs] using
          hroot_le r₁ (by norm_cast; dsimp [r₁]; ring_nf; rw [hD2]; ring)
      have hb₂ : r₂ ^ 2 ≤ gelfandRadius (asgdDetSymmOp H η β ζ) := by
        simpa [Complex.norm_real, Real.norm_eq_abs, sq_abs] using
          hroot_le r₂ (by norm_cast; dsimp [r₂]; ring_nf; rw [hD2]; ring)
      have hmul : r₁ * r₂ = β * c := by dsimp [r₁, r₂]; ring_nf; rw [hD2]; ring
      have hbc : β * c ≤ gelfandRadius (asgdDetSymmOp H η β ζ) := by nlinarith [sq_nonneg (r₁ - r₂)]
      dsimp only [c] at hbc; linarith
  refine le_min ?_ hprod_bound; by_cases hdisc : 4 * β * c ≤ a ^ 2
  · let D := Real.sqrt (a ^ 2 - 4 * β * c); have hD_nn : 0 ≤ D := Real.sqrt_nonneg _
    have hD2 : D ^ 2 = a ^ 2 - 4 * β * c := Real.sq_sqrt (by linarith)
    let rp : ℝ := (a + D) / 2; let rm : ℝ := (a - D) / 2
    have hbp : rp ^ 2 ≤ gelfandRadius (asgdDetSymmOp H η β ζ) := by
      simpa [Complex.norm_real, Real.norm_eq_abs, sq_abs] using
        hroot_le rp (by norm_cast; dsimp [rp]; ring_nf; rw [hD2]; ring)
    have hfac : (1 - rp) * (1 - rm) = η * μ * (1 - β) * (1 + ζ) := by
      dsimp [rp, rm, a, c]; ring_nf; rw [hD2]; ring
    have ha_le : a ≤ 1 + β := by
      have := mul_nonneg (mul_nonneg hη.le (by linarith : 0 ≤ ζ + 1 - β)) hμ_pos.le
      dsimp [a]; linarith
    have hrm_ge : (1 - β) / 2 ≤ 1 - rm := by dsimp [rm]; linarith
    by_cases hrp1 : 1 ≤ rp
    · have : 1 ≤ rp ^ 2 := by nlinarith
      have : 0 ≤ 4 * η * μ * (1 + ζ) := by positivity
      linarith
    · have h1b : 0 < 1 - β := sub_pos.mpr hβ1
      have hle_prod := (mul_le_mul_of_nonneg_left hrm_ge (by linarith)).trans hfac.le
      have h1rp_le : 1 - rp ≤ 2 * η * μ * (1 + ζ) := by nlinarith
      nlinarith [sq_nonneg (1 - rp)]
  · have hexpand : 4 * β * c - a ^ 2 = -(1 - β) ^ 2 + 2 * (1 - β) * (1 + β + ζ) * (η * μ) -
        (ζ + 1 - β) ^ 2 * (η * μ) ^ 2 := by dsimp [a, c]; ring
    have h1b : 0 < 1 - β := sub_pos.mpr hβ1
    have h1b_lt : 1 - β < 2 * (1 + β + ζ) * (η * μ) := by
      have : 0 ≤ (ζ + 1 - β) ^ 2 * (η * μ) ^ 2 := by positivity
      nlinarith
    have hδ : 0 < η * μ := mul_pos hη hμ_pos
    have hc1 := mul_le_mul_of_nonneg_right (show 2 * (1 + β) ≤ 4 by linarith) hδ.le
    have hc2 := mul_le_mul_of_nonneg_right (show 2 + β ≤ 4 by linarith) (mul_pos hζ hδ).le
    exact hprod_bound.trans (by linarith)

/-- Deterministic ASGD spectral-gap ceiling within the deterministic stability band. -/
theorem asgd_det_gap_ceiling [NeZero d] {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.PosDef)
    {η β ζ : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hζ : 0 < ζ) (hη : 0 < η)
    (hη_max : η < 2 * (1 + β) / ((1 - β + ζ * (1 + β)) * eigMax hH.1)) :
    1 - gelfandRadius (asgdDetSymmOp H η β ζ) ≤ 32 * Real.sqrt (eigMin hH.1 / eigMax hH.1) := by
  let μ := eigMin hH.1; let L := eigMax hH.1
  have hμ : 0 < μ := eigMin_pos hH; have hL : 0 < L := eigMax_pos hH
  let u := Real.sqrt (μ / L); have hu_pos : 0 < u := Real.sqrt_pos.mpr (div_pos hμ hL)
  have hu2 : u ^ 2 = μ / L := Real.sq_sqrt (div_nonneg hμ.le hL.le)
  have hu_le_one : u ≤ 1 := by
    have : μ / L ≤ 1 := (div_le_one hL).mpr (eigMin_le_eigMax hH.1); nlinarith [hu_pos]
  have hu2_le_u : u ^ 2 ≤ u := by nlinarith
  have h1b : 0 < 1 - β := sub_pos.mpr hβ1
  have hηL := (lt_div_iff₀ (show 0 < (1 - β + ζ * (1 + β)) * L by positivity)).mp hη_max
  have hηL4 : η * L * (1 - β + ζ) < 4 := by
    have : 0 ≤ η * L * (β * ζ) := by positivity
    linarith
  have hημ : η * μ * (1 - β + ζ) < 4 * u ^ 2 := by
    have hmul := mul_lt_mul_of_pos_right hηL4 (div_pos hμ hL)
    have hsimp : (η * L * (1 - β + ζ)) * (μ / L) = η * μ * (1 - β + ζ) := by field_simp [hL.ne']
    linarith [hu2]
  have hgap := asgd_det_gap_bound hH hβ1 hζ hη
  rcases le_or_gt (max (1 - β) ζ) u with hsmall | hlarge
  · have h1bu : 1 - β ≤ u := (le_max_left _ _).trans hsmall
    have : 0 ≤ η * μ * (1 - β) := by positivity
    have : 0 ≤ (1 - β) * (η * μ * ζ) := by positivity
    exact (hgap.trans (min_le_right _ _)).trans (by linarith)
  · by_cases hζ1 : 1 ≤ ζ
    · have hle := mul_le_mul_of_nonneg_left (show 1 + ζ ≤ 2 * (1 - β + ζ) by linarith)
        (show 0 ≤ 4 * (η * μ) by positivity)
      exact (hgap.trans (min_le_left _ _)).trans (by linarith)
    · have hsum_gt : u < 1 - β + ζ := by rcases lt_max_iff.mp hlarge with h | h <;> linarith
      have hημ_lt : η * μ < 4 * u := by
        have := mul_lt_mul_of_pos_left hsum_gt (mul_pos hη hμ); nlinarith
      have hle := mul_le_mul_of_nonneg_left (show 1 + ζ ≤ 2 by linarith)
        (show 0 ≤ 4 * (η * μ) by positivity)
      exact (hgap.trans (min_le_left _ _)).trans (by linarith)

end DeterministicStabilityAndGap

section SecularEquationAndStability

variable {d : ℕ}

/-- Per-eigenmode secular rational weight `e_1ᵀ (s I - A_i ⊗ A_i)⁻¹ p`. -/
noncomputable def asgdPhi (lam η β ζ s : ℝ) : ℝ :=
  let q := ζ + 1 - β; let a := 1 + β - η * q * lam; let c := 1 - η * ζ * lam
  ((s + β * c) * (s * q ^ 2 + β ^ 2 * ζ ^ 2) - 2 * a * β * s * ζ * q) /
    ((s - β * c) * ((s + β * c) ^ 2 - a ^ 2 * s))
lemma asgdPhi_def (lam η β ζ s : ℝ) : asgdPhi lam η β ζ s =
    ((s + β * (1 - η * ζ * lam)) * (s * (ζ + 1 - β) ^ 2 + β ^ 2 * ζ ^ 2) -
        2 * (1 + β - η * (ζ + 1 - β) * lam) * β * s * ζ * (ζ + 1 - β)) /
      ((s - β * (1 - η * ζ * lam)) *
        ((s + β * (1 - η * ζ * lam)) ^ 2 - (1 + β - η * (ζ + 1 - β) * lam) ^ 2 * s)) := rfl
lemma asgdPhi_apply (lam η β ζ s : ℝ) : asgdPhi lam η β ζ s =
    ((s + β * (1 - η * ζ * lam)) * (s * (ζ + 1 - β) ^ 2 + β ^ 2 * ζ ^ 2) -
        2 * (1 + β - η * (ζ + 1 - β) * lam) * β * s * ζ * (ζ + 1 - β)) /
      ((s - β * (1 - η * ζ * lam)) *
        ((s + β * (1 - η * ζ * lam)) ^ 2 - (1 + β - η * (ζ + 1 - β) * lam) ^ 2 * s)) := rfl

/-- Secular function `F(s) = (η^2 / B) * ∑_i λ_i^2 * asgdPhi λ_i η β ζ s`. -/
noncomputable def asgdSecularFn (lam : Fin d → ℝ) (η β ζ : ℝ) (B : ℕ) (s : ℝ) : ℝ :=
  (η ^ 2 / (B : ℝ)) * ∑ i : Fin d, lam i ^ 2 * asgdPhi (lam i) η β ζ s
lemma asgdSecularFn_def (lam : Fin d → ℝ) (η β ζ : ℝ) (B : ℕ) : asgdSecularFn lam η β ζ B =
    fun s ↦ (η ^ 2 / (B : ℝ)) * ∑ i : Fin d, lam i ^ 2 * asgdPhi (lam i) η β ζ s := rfl
@[simp] lemma asgdSecularFn_apply (lam : Fin d → ℝ) (η β ζ : ℝ) (B : ℕ) (s : ℝ) :
    asgdSecularFn lam η β ζ B s =
      (η ^ 2 / (B : ℝ)) * ∑ i : Fin d, lam i ^ 2 * asgdPhi (lam i) η β ζ s := rfl

/-- Polynomial expansion of the quadratic denominator factor `(s + β c)^2 - a^2 s` in `asgdPhi`. -/
theorem asgdPhi_denom_expand (lam η β ζ s : ℝ) :
    (s + β * (1 - η * ζ * lam)) ^ 2 - (1 + β - η * (ζ + 1 - β) * lam) ^ 2 * s =
      (s - 1) * (s - β ^ 2) + 2 * η * lam * (s * (1 + ζ - β ^ 2) - β ^ 2 * ζ) +
        η ^ 2 * lam ^ 2 * (β ^ 2 * ζ ^ 2 - s * (ζ + 1 - β) ^ 2) := by ring

/-- Exact evaluation of `asgdPhi` at `s = 1`. -/
theorem asgdPhi_one_eq {lam η β ζ : ℝ} (hβ : β ≠ 1) (hζ : 0 < ζ) :
    asgdPhi lam η β ζ 1 =
      ((1 - β ^ 2) * (1 + ζ) + β * η * ζ * lam * (ζ + 1 - β + β * ζ)) /
        (η * lam * ((1 - β) + β * η * ζ * lam) *
          (2 * (1 + β) - η * lam * (1 - β + ζ * (1 + β)))) := by
  have hc : (1 - β) * (1 + ζ) ≠ 0 := mul_ne_zero (sub_ne_zero.mpr hβ.symm) (by linarith)
  rw [asgdPhi_def, show (1 + β * (1 - η * ζ * lam)) * (1 * (ζ + 1 - β) ^ 2 + β ^ 2 * ζ ^ 2) -
      2 * (1 + β - η * (ζ + 1 - β) * lam) * β * 1 * ζ * (ζ + 1 - β) =
    ((1 - β) * (1 + ζ)) * ((1 - β ^ 2) * (1 + ζ) + β * η * ζ * lam * (ζ + 1 - β + β * ζ)) by ring,
    show (1 - β * (1 - η * ζ * lam)) *
      ((1 + β * (1 - η * ζ * lam)) ^ 2 - (1 + β - η * (ζ + 1 - β) * lam) ^ 2 * 1) =
    ((1 - β) * (1 + ζ)) * (η * lam * ((1 - β) + β * η * ζ * lam) *
      (2 * (1 + β) - η * lam * (1 - β + ζ * (1 + β)))) by ring, mul_div_mul_left _ _ hc]

/-- Exact evaluation of `asgdSecularFn` at `s = 1`. -/
theorem asgdSecularFn_one_eq {lam : Fin d → ℝ} {η β ζ : ℝ} (B : ℕ)
    (hlam : ∀ i : Fin d, lam i ≠ 0) (hη : η ≠ 0) (hβ : β ≠ 1) (hζ : 0 < ζ) :
    asgdSecularFn lam η β ζ B 1 = (η / (B : ℝ)) * ∑ i : Fin d, lam i *
      (((1 - β ^ 2) * (1 + ζ) + β * η * ζ * lam i * (ζ + 1 - β + β * ζ)) /
        (((1 - β) + β * η * ζ * lam i) *
          (2 * (1 + β) - η * lam i * (1 - β + ζ * (1 + β))))) := by
  rw [asgdSecularFn_apply, show η ^ 2 / (B : ℝ) = (η / (B : ℝ)) * η by ring, mul_assoc,
    Finset.mul_sum]; congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [asgdPhi_one_eq hβ hζ]
  set N := (1 - β ^ 2) * (1 + ζ) + β * η * ζ * lam i * (ζ + 1 - β + β * ζ)
  set D := ((1 - β) + β * η * ζ * lam i) * (2 * (1 + β) - η * lam i * (1 - β + ζ * (1 + β)))
  rw [mul_assoc (η * lam i), show η * (lam i ^ 2 * (N / (η * lam i * D))) =
    lam i * ((η * lam i * N) / (η * lam i * D)) by ring,
    mul_div_mul_left _ _ (mul_ne_zero hη (hlam i))]

private lemma asgdBlock_root_le_one [NeZero d] {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.IsHermitian)
    {η β ζ : ℝ} (hdet : gelfandRadius (asgdDetSymmOp H η β ζ) ≤ 1) (i : Fin d) {z : ℂ}
    (hz : ((asgdBlock (sortedEigenvalues hH i) η β ζ).map Complex.ofReal).charpoly.IsRoot z) :
    ‖z‖ ≤ 1 := by
  rw [(gelfandRadius_asgdDetSymmOp_eq hH η β ζ).2] at hdet
  have h1 := (norm_le_gelfandRadius_of_isRoot _ hz).trans
    (Finset.le_sup' (fun j : Fin d ↦ gelfandRadius (Matrix.toEuclideanCLM (𝕜 := ℝ)
      (asgdBlock (sortedEigenvalues hH j) η β ζ))) (Finset.mem_univ i))
  nlinarith [norm_nonneg z]

private lemma asgdPhi_denom_pos_of_det_le_one {lam η β ζ s : ℝ}
    (hroot : ∀ z : ℂ, ((asgdBlock lam η β ζ).map Complex.ofReal).charpoly.IsRoot z → ‖z‖ ≤ 1)
    (hs : 1 < s) : 0 < (s - β * (1 - η * ζ * lam)) *
      ((s + β * (1 - η * ζ * lam)) ^ 2 - (1 + β - η * (ζ + 1 - β) * lam) ^ 2 * s) := by
  let a := 1 + β - η * (ζ + 1 - β) * lam; let c := 1 - η * ζ * lam; have hs0 : 0 < s := by linarith
  let r := Real.sqrt s; have hr_pos : 0 < r := Real.sqrt_pos.mpr hs0
  have hr2 : r ^ 2 = s := Real.sq_sqrt hs0.le; have hr_gt1 : 1 < r := by nlinarith
  have hschur := (schur_quadratic_lt_one_iff (-a / r) (β * c / s)).mp fun w hw ↦ by
    have hz : ((asgdBlock lam η β ζ).map Complex.ofReal).charpoly.IsRoot ((r : ℂ) * w) := by
      rw [asgdBlock_charpoly_isRoot_iff]
      have hsc : ((s : ℝ) : ℂ) = (r : ℂ) ^ 2 := by exact_mod_cast hr2.symm
      have hr_ne := Complex.ofReal_ne_zero.mpr hr_pos.ne'
      have hs_ne := Complex.ofReal_ne_zero.mpr hs0.ne'
      have hmul : (s : ℂ) * (w ^ 2 + ((-a / r : ℝ) : ℂ) * w + ((β * c / s : ℝ) : ℂ)) =
          ((r : ℂ) * w) ^ 2 + ((-a : ℝ) : ℂ) * ((r : ℂ) * w) + ((β * c : ℝ) : ℂ) := by
        push_cast at hsc ⊢
        calc (s : ℂ) * (w ^ 2 + -(a : ℂ) / (r : ℂ) * w + (β : ℂ) * (c : ℂ) / (s : ℂ))
            = (s : ℂ) * w ^ 2 + ((r : ℂ) ^ 2 / (r : ℂ)) * (-(a : ℂ) * w) +
                ((s : ℂ) / (s : ℂ)) * ((β : ℂ) * (c : ℂ)) := by rw [← hsc]; ring
          _ = ((r : ℂ) * w) ^ 2 + -(a : ℂ) * ((r : ℂ) * w) + (β : ℂ) * (c : ℂ) := by
              rw [sq (r : ℂ), mul_div_cancel_right₀ _ hr_ne, div_self hs_ne, hsc]; ring
      rw [← hmul, hw, mul_zero]
    have hnorm := hroot ((r : ℂ) * w) hz
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le] at hnorm
    nlinarith [norm_nonneg w]
  have hf1 : 0 < s - a * r + β * c := by
    have hp := mul_pos hs0 hschur.2.1
    rw [show s * (1 + -a / r + β * c / s) = s + (r ^ 2 / r) * (-a) + (s / s) * (β * c) by
      rw [← hr2]; ring, sq r, mul_div_cancel_right₀ _ hr_pos.ne', div_self hs0.ne'] at hp
    linarith
  have hf2 : 0 < s + a * r + β * c := by
    have hp := mul_pos hs0 hschur.2.2
    rw [show s * (1 - -a / r + β * c / s) = s + (r ^ 2 / r) * a + (s / s) * (β * c) by
      rw [← hr2]; ring, sq r, mul_div_cancel_right₀ _ hr_pos.ne', div_self hs0.ne'] at hp
    linarith
  have hprod := mul_pos hf1 hf2
  rw [show (s - a * r + β * c) * (s + a * r + β * c) = (s + β * c) ^ 2 - a ^ 2 * r ^ 2 by ring,
    hr2] at hprod
  exact mul_pos (sub_pos.mpr ((div_lt_one hs0).mp (abs_lt.mp hschur.1).2)) hprod

private lemma asgdDetDiagMat_conj_block (lam : Fin d → ℝ) (η β ζ : ℝ)
    (M : Matrix (Fin 2 × Fin d) (Fin 2 × Fin d) ℝ) (i : Fin d) (r₁ r₂ : Fin 2) :
    (asgdDetDiagMat lam η β ζ * M * (asgdDetDiagMat lam η β ζ)ᵀ) (r₁, i) (r₂, i) =
      (asgdBlock (lam i) η β ζ * Matrix.of (fun s₁ s₂ ↦ M (s₁, i) (s₂, i)) *
        (asgdBlock (lam i) η β ζ)ᵀ) r₁ r₂ := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_prod_type]; rw [Finset.sum_comm]
  refine (Finset.sum_eq_single i (fun k _ hk ↦ Finset.sum_eq_zero fun _ _ ↦ ?_) (by simp)).trans ?_
  · simp [asgdDetDiagMat_apply, Ne.symm hk]
  · refine Finset.sum_congr rfl fun s₂ _ ↦ ?_
    simp only [asgdDetDiagMat_apply, ↓reduceIte, Matrix.of_apply]; congr 1; rw [Finset.sum_comm]
    refine (Finset.sum_eq_single i (fun k _ hk ↦ Finset.sum_eq_zero fun _ _ ↦ ?_)
      (by simp)).trans (Finset.sum_congr rfl fun _ _ ↦ by simp)
    simp [Ne.symm hk]

/-- For `s > 1`, covariance stability `gelfandRadius (asgdStochOp hH.1 η β ζ B) ≤ 1` implies
`0 ≤ asgdPhi λ_i η β ζ s` for every `i` and `asgdSecularFn λ η β ζ B s < 1`. -/
theorem asgd_secular_lt_one_of_gt_one [NeZero d] {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.PosDef)
    {η β ζ s : ℝ} {B : ℕ}
    (hstab : gelfandRadius (asgdStochOp hH.1 η β ζ B) ≤ 1) (hs : 1 < s) :
    (∀ i : Fin d, 0 ≤ asgdPhi (sortedEigenvalues hH.1 i) η β ζ s) ∧
      asgdSecularFn (sortedEigenvalues hH.1) η β ζ B s < 1 := by
  let lam := sortedEigenvalues hH.1
  have hdet_le := (asgd_det_upper_bound hH.posSemidef η β ζ B).trans hstab
  have hdiag_psd : (Matrix.diagonal lam).PosSemidef :=
    Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (Matrix.isHermitian_iff_isSymm.mpr (Matrix.isSymm_diagonal lam)) fun v ↦ by
        simp only [star_trivial, dotProduct, Matrix.mulVec_diagonal]
        exact Finset.sum_nonneg fun i _ ↦ by
          have := pos_sortedEigenvalues hH i; nlinarith [sq_nonneg (v i)]
  have hT_maps : MapsTo (asgdStochOpDiag lam η β ζ B)
      (ProperCone.psdCone (Fin 2 × Fin d) : Set (Matrix.SymmFrobenius (Fin 2 × Fin d)))
      (ProperCone.psdCone (Fin 2 × Fin d) : Set (Matrix.SymmFrobenius (Fin 2 × Fin d))) := by
    rw [show asgdStochOpDiag lam η β ζ B = asgdStochOp hdiag_psd.1 η β ζ B by
      ext S p q; simp [asgdDetDiagMat_eq_asgdDetMat]]
    exact asgdStochOp_mapsTo_psdCone hdiag_psd η β ζ B
  have hgT : gelfandRadius (asgdStochOpDiag lam η β ζ B) < s := by
    rw [← gelfandRadius_asgdStochOp_eq_diag hH.1 η β ζ B]; linarith
  let P := Matrix.SymmFrobenius.ofIsSymm (asgdKronNoise β ζ (Matrix.diagonal lam))
    (asgdKronNoise_isSymm β ζ (Matrix.isSymm_diagonal lam))
  obtain ⟨X, hX_psd, hsolve⟩ := neumann_psdCone_solve hT_maps (by linarith) hgT
    (show P ∈ _ from asgdKronNoise_posSemidef β ζ hdiag_psd)
  let γ := (Matrix.diagonal lam * asgdTopLeft X.toMatrix).trace
  have hγ_nn : 0 ≤ γ := hdiag_psd.trace_mul_nonneg (asgdTopLeft_posSemidef hX_psd)
  let cγ := 1 + (η ^ 2 / (B : ℝ)) * γ
  have hcγ_pos : 0 < cγ := by
    have : 0 ≤ (η ^ 2 / (B : ℝ)) * γ := mul_nonneg (by positivity) hγ_nn; dsimp [cγ]; linarith
  have hXi_eq : ∀ i : Fin d, X.toMatrix (0, i) (0, i) = cγ * lam i * asgdPhi (lam i) η β ζ s :=
    fun i ↦ by
      let Xi : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun r₁ r₂ ↦ X.toMatrix (r₁, i) (r₂, i)
      have hXi_sym : Xi.IsSymm := by ext r₁ r₂; simp [Xi, X.toMatrix_apply_comm]
      let α := Real.sqrt (cγ * lam i)
      have hα2 : α ^ 2 = cγ * lam i :=
        Real.sq_sqrt (mul_pos hcγ_pos (pos_sortedEigenvalues hH i)).le
      let Pi := (cγ * lam i) • asgdRankTwoMat β ζ
      have hblock : s • Xi - asgdBlock (lam i) η β ζ * Xi * (asgdBlock (lam i) η β ζ)ᵀ = Pi := by
        ext r₁ r₂
        have hent := congrFun (congrFun (congrArg Matrix.SymmFrobenius.toMatrix hsolve) (r₁, i))
          (r₂, i)
        simp only [map_sub, map_smul, toMatrix_asgdStochOpDiag, P,
          Matrix.SymmFrobenius.toMatrix_ofIsSymm, Matrix.sub_apply, Matrix.add_apply,
          Matrix.smul_apply, smul_eq_mul, asgdKronNoise_apply, Matrix.diagonal_apply_eq] at hent
        rw [asgdDetDiagMat_conj_block] at hent
        simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Pi, Xi, Matrix.of_apply]
          at hent ⊢; dsimp only [cγ, γ]; linear_combination hent
      rw [asgdBlock_def] at hblock
      have hres := symmTwoBlock_resolvent_00 hXi_sym
        (show Pi 0 0 = (α * (ζ + 1 - β)) ^ 2 by
          simp only [Pi, Matrix.smul_apply, asgdRankTwoMat_zero_zero, smul_eq_mul]
          rw [mul_pow, hα2])
        (show Pi 0 1 = (α * (ζ + 1 - β)) * (α * ζ) by
          simp only [Pi, Matrix.smul_apply, asgdRankTwoMat_zero_one, smul_eq_mul]
          rw [← hα2]; ring)
        (show Pi 1 1 = (α * ζ) ^ 2 by
          simp only [Pi, Matrix.smul_apply, asgdRankTwoMat_one_one, smul_eq_mul]
          rw [mul_pow, hα2]) hblock
      have hden_pos :=
        asgdPhi_denom_pos_of_det_le_one (fun z ↦ asgdBlock_root_le_one hH.1 hdet_le i) hs
      rw [show (s + -β * (1 - η * ζ * lam i)) *
            ((s - -β * (1 - η * ζ * lam i)) ^ 2 - (1 + β - η * (ζ + 1 - β) * lam i) ^ 2 * s) =
          (s - β * (1 - η * ζ * lam i)) * ((s + β * (1 - η * ζ * lam i)) ^ 2 -
            (1 + β - η * (ζ + 1 - β) * lam i) ^ 2 * s) by ring,
        show (s - -β * (1 - η * ζ * lam i)) *
            (s * (α * (ζ + 1 - β)) ^ 2 + (-β) ^ 2 * (α * ζ) ^ 2) +
            2 * (1 + β - η * (ζ + 1 - β) * lam i) * -β * s * (α * (ζ + 1 - β)) * (α * ζ) =
          cγ * lam i * ((s + β * (1 - η * ζ * lam i)) * (s * (ζ + 1 - β) ^ 2 + β ^ 2 * ζ ^ 2) -
            2 * (1 + β - η * (ζ + 1 - β) * lam i) * β * s * ζ * (ζ + 1 - β)) by
          rw [← hα2]; ring, mul_comm] at hres
      rw [asgdPhi_def, ← mul_div_assoc]; exact (eq_div_iff hden_pos.ne').mpr hres
  have hphi_nn : ∀ i : Fin d, 0 ≤ asgdPhi (lam i) η β ζ s := fun i ↦ by
    have hXi_psd : (Matrix.of fun r₁ r₂ : Fin 2 ↦ X.toMatrix (r₁, i) (r₂, i)).PosSemidef :=
      Matrix.PosSemidef.submatrix hX_psd fun r : Fin 2 ↦ (r, i)
    have h00_nn : 0 ≤ X.toMatrix (0, i) (0, i) := by
      simpa [dotProduct, Matrix.mulVec, Fin.sum_univ_two] using
        hXi_psd.dotProduct_mulVec_nonneg (fun r : Fin 2 ↦ if r = 0 then 1 else 0)
    rw [hXi_eq i] at h00_nn
    exact nonneg_of_mul_nonneg_right h00_nn (mul_pos hcγ_pos (pos_sortedEigenvalues hH i))
  have hγ_sum : γ = cγ * ∑ i : Fin d, lam i ^ 2 * asgdPhi (lam i) η β ζ s := by
    rw [show γ = ∑ i : Fin d, lam i * X.toMatrix (0, i) (0, i) by
      simp [γ, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.diagonal_apply,
        asgdTopLeft_apply], Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hXi_eq i]; ring
  have hsec_eq : cγ * (1 - asgdSecularFn lam η β ζ B s) = 1 := by
    rw [asgdSecularFn_apply]; have hmul := congrArg (fun t ↦ (η ^ 2 / (B : ℝ)) * t) hγ_sum
    dsimp only [cγ] at hmul ⊢; linarith
  exact ⟨hphi_nn, by nlinarith⟩

private lemma tendsto_one_add_inv_succ :
    Tendsto (fun k : ℕ ↦ 1 + ((k : ℝ) + 1)⁻¹) atTop (𝓝 1) := by
  have h1 : Tendsto (fun k : ℕ ↦ (k : ℝ) + 1) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_inv_atTop_zero.comp h1)

/-- Stochastic stability forces strict deterministic step-size stability. -/
theorem asgd_det_strict_of_stoch_stable [NeZero d] {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.PosDef)
    {η β ζ : ℝ} {B : ℕ} (hB : 0 < B) (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hζ : 0 < ζ) (hη : 0 < η)
    (hstab : gelfandRadius (asgdStochOp hH.1 η β ζ B) ≤ 1) :
    η < 2 * (1 + β) / ((1 - β + ζ * (1 + β)) * eigMax hH.1) := by
  have hd : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  let lam := sortedEigenvalues hH.1; let i₀ : Fin d := ⟨0, hd⟩
  have hlam₀_pos : 0 < lam i₀ := pos_sortedEigenvalues hH i₀
  have h1b : 0 < 1 - β := sub_pos.mpr hβ1
  have hdet_le := (asgd_det_upper_bound hH.posSemidef η β ζ B).trans hstab
  let N : ℝ → ℝ := fun s ↦ (s + β * (1 - η * ζ * lam i₀)) * (s * (ζ + 1 - β) ^ 2 + β ^ 2 * ζ ^ 2) -
    2 * (1 + β - η * (ζ + 1 - β) * lam i₀) * β * s * ζ * (ζ + 1 - β)
  let D : ℝ → ℝ := fun s ↦ (s - β * (1 - η * ζ * lam i₀)) *
    ((s + β * (1 - η * ζ * lam i₀)) ^ 2 - (1 + β - η * (ζ + 1 - β) * lam i₀) ^ 2 * s)
  let M : ℝ := (B : ℝ) / (η ^ 2 * lam i₀ ^ 2); have hM_pos : 0 < M := by positivity
  have hND_gt1 : ∀ s : ℝ, 1 < s → N s ≤ M * D s := fun s hs ↦ by
    obtain ⟨hphi_nn, hsec_lt⟩ := asgd_secular_lt_one_of_gt_one hH hstab hs
    have hterm_le := Finset.single_le_sum
      (fun j _ ↦ mul_nonneg (sq_nonneg (lam j)) (hphi_nn j)) (Finset.mem_univ i₀)
    rw [asgdSecularFn_apply] at hsec_lt
    have hmul_le := (mul_le_mul_of_nonneg_left hterm_le (by positivity)).trans_lt hsec_lt
    rw [div_mul_eq_mul_div, div_lt_one (Nat.cast_pos.mpr hB)] at hmul_le
    have hphi_le : asgdPhi (lam i₀) η β ζ s ≤ M := (le_div_iff₀ (by positivity)).mpr (by linarith)
    have hD_pos : 0 < D s :=
      asgdPhi_denom_pos_of_det_le_one (fun z ↦ asgdBlock_root_le_one hH.1 hdet_le i₀) hs
    rw [show asgdPhi (lam i₀) η β ζ s = N s / D s from rfl, div_le_iff₀ hD_pos] at hphi_le
    linarith
  have hN_cont : Continuous N := by fun_prop
  have hD_cont : Continuous (fun s ↦ M * D s) := by fun_prop
  have hND1 := le_of_tendsto_of_tendsto
    (hN_cont.continuousAt.tendsto.comp tendsto_one_add_inv_succ)
    (hD_cont.continuousAt.tendsto.comp tendsto_one_add_inv_succ)
    (Eventually.of_forall fun k ↦ hND_gt1 _ (lt_add_of_pos_right 1 (by positivity)))
  have hN1_pos : 0 < N 1 := by
    rw [show N 1 = (1 - β) * (1 + ζ) *
      ((1 - β ^ 2) * (1 + ζ) + β * η * ζ * lam i₀ * (ζ + 1 - β + β * ζ)) by dsimp [N]; ring]
    have : 0 < 1 - β ^ 2 := by nlinarith
    have : 0 < ζ + 1 - β + β * ζ := by nlinarith
    have : 0 ≤ β * η * ζ * lam i₀ * (ζ + 1 - β + β * ζ) := by positivity
    exact mul_pos (mul_pos h1b (by linarith)) (by positivity)
  have hD1_pos : 0 < D 1 := by nlinarith
  rw [show D 1 = (((1 - β) + β * η * ζ * lam i₀) * (η * lam i₀ * (1 - β) * (1 + ζ))) *
      (2 * (1 + β) - η * lam i₀ * (1 - β + ζ * (1 + β))) by dsimp [D]; ring] at hD1_pos
  have hpref_pos : 0 < ((1 - β) + β * η * ζ * lam i₀) * (η * lam i₀ * (1 - β) * (1 + ζ)) := by
    have : 0 ≤ β * η * ζ * lam i₀ := by positivity
    positivity
  have hfac_pos := (mul_pos_iff_of_pos_left hpref_pos).mp hD1_pos
  rw [show lam i₀ = eigMax hH.1 from (eigMax_def hH.1).symm] at hfac_pos
  exact (lt_div_iff₀ (mul_pos (by positivity) (eigMax_pos hH))).mpr (by linarith)

/-- Secular stability inequality at `s = 1`: covariance stability implies `F(1) ≤ 1`. -/
theorem asgd_secular_le_one_of_stable [NeZero d] {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.PosDef)
    {η β ζ : ℝ} {B : ℕ} (hB : 0 < B) (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hζ : 0 < ζ) (hη : 0 < η)
    (hstab : gelfandRadius (asgdStochOp hH.1 η β ζ B) ≤ 1) :
    asgdSecularFn (sortedEigenvalues hH.1) η β ζ B 1 ≤ 1 := by
  let lam := sortedEigenvalues hH.1
  have hroot_lt := (lem_ASGD_det_band hH hβ0 hζ hη).1.mpr
    ⟨hβ1, asgd_det_strict_of_stoch_stable hH hB hβ0 hβ1 hζ hη hstab⟩
  have hD1_ne : ∀ i : Fin d, (1 - β * (1 - η * ζ * lam i)) *
      ((1 + β * (1 - η * ζ * lam i)) ^ 2 - (1 + β - η * (ζ + 1 - β) * lam i) ^ 2 * 1) ≠ 0 :=
    fun i ↦ by
      have hschur := (schur_quadratic_lt_one_iff
        (-(1 + β - η * (ζ + 1 - β) * lam i)) (β * (1 - η * ζ * lam i))).mp fun z hz ↦
          hroot_lt i z ((asgdBlock_charpoly_isRoot_iff _ _ _ _ z).mpr hz)
      have hquad : 0 < (1 + β * (1 - η * ζ * lam i)) ^ 2 -
          (1 + β - η * (ζ + 1 - β) * lam i) ^ 2 * 1 := by
        have hp := mul_pos hschur.2.1 hschur.2.2
        linarith [show (1 + -(1 + β - η * (ζ + 1 - β) * lam i) + β * (1 - η * ζ * lam i)) *
            (1 - -(1 + β - η * (ζ + 1 - β) * lam i) + β * (1 - η * ζ * lam i)) =
          (1 + β * (1 - η * ζ * lam i)) ^ 2 -
            (1 + β - η * (ζ + 1 - β) * lam i) ^ 2 * 1 by ring]
      exact (mul_pos (by linarith [(abs_lt.mp hschur.1).2]) hquad).ne'
  have hsum_cont : ∀ s_fin : Finset (Fin d),
      ContinuousAt (fun s : ℝ ↦ ∑ i ∈ s_fin, lam i ^ 2 * asgdPhi (lam i) η β ζ s) 1 := by
    classical
    intro s_fin; induction s_fin using Finset.induction_on with
    | empty => simpa using continuousAt_const
    | @insert i s_fin hi ih =>
      simp_rw [Finset.sum_insert hi]
      have hN : ContinuousAt (fun s : ℝ ↦
          (s + β * (1 - η * ζ * lam i)) * (s * (ζ + 1 - β) ^ 2 + β ^ 2 * ζ ^ 2) -
            2 * (1 + β - η * (ζ + 1 - β) * lam i) * β * s * ζ * (ζ + 1 - β)) 1 :=
        (by fun_prop : Continuous _).continuousAt
      have hD : ContinuousAt (fun s : ℝ ↦ (s - β * (1 - η * ζ * lam i)) *
          ((s + β * (1 - η * ζ * lam i)) ^ 2 -
            (1 + β - η * (ζ + 1 - β) * lam i) ^ 2 * s)) 1 :=
        (by fun_prop : Continuous _).continuousAt
      exact (continuousAt_const.mul (hN.div hD (hD1_ne i))).add ih
  have hcont_at : ContinuousAt (asgdSecularFn lam η β ζ B) 1 := by
    rw [asgdSecularFn_def]; exact continuousAt_const.mul (hsum_cont Finset.univ)
  exact le_of_tendsto (hcont_at.tendsto.comp tendsto_one_add_inv_succ)
    (Eventually.of_forall fun k ↦
      (asgd_secular_lt_one_of_gt_one hH hstab (lt_add_of_pos_right 1 (by positivity))).2.le)

/-- Spectral radius of the ASGD trace covariance operator `asgdStochOp`. -/
noncomputable def asgdSpectralRadius (H : Matrix (Fin d) (Fin d) ℝ) (hH : H.IsHermitian)
    (η β ζ : ℝ) (B : ℕ) : ℝ := gelfandRadius (asgdStochOp hH η β ζ B)
lemma asgdSpectralRadius_def (H : Matrix (Fin d) (Fin d) ℝ) (hH : H.IsHermitian)
    (η β ζ : ℝ) (B : ℕ) :
    asgdSpectralRadius H hH η β ζ B = gelfandRadius (asgdStochOp hH η β ζ B) := rfl
theorem asgdSpectralRadius_nonneg (H : Matrix (Fin d) (Fin d) ℝ) (hH : H.IsHermitian)
    (η β ζ : ℝ) (B : ℕ) : 0 ≤ asgdSpectralRadius H hH η β ζ B := gelfandRadius_nonneg _

/-- Optimal ASGD spectral radius over `η > 0`, `β ∈ [0, 1)`, `ζ > 0`. -/
noncomputable def asgdOptimalSpectralRadius (H : Matrix (Fin d) (Fin d) ℝ) (hH : H.IsHermitian)
    (B : ℕ) : ℝ :=
  sInf {r : ℝ | ∃ η > 0, ∃ β ∈ Set.Ico (0 : ℝ) 1, ∃ ζ > 0, r = asgdSpectralRadius H hH η β ζ B}
lemma asgdOptimalSpectralRadius_def (H : Matrix (Fin d) (Fin d) ℝ) (hH : H.IsHermitian) (B : ℕ) :
    asgdOptimalSpectralRadius H hH B = sInf {r : ℝ | ∃ η > 0, ∃ β ∈ Set.Ico (0 : ℝ) 1, ∃ ζ > 0,
      r = asgdSpectralRadius H hH η β ζ B} := rfl
theorem asgdOptimalSpectralRadius_le_of_mem (H : Matrix (Fin d) (Fin d) ℝ) (hH : H.IsHermitian)
    (B : ℕ) {η β ζ : ℝ} (hη : 0 < η) (hβ : β ∈ Set.Ico (0 : ℝ) 1) (hζ : 0 < ζ) :
    asgdOptimalSpectralRadius H hH B ≤ asgdSpectralRadius H hH η β ζ B := by
  rw [asgdOptimalSpectralRadius_def]
  exact csInf_le ⟨0, fun _ h ↦ by
      rcases h with ⟨η', _, β', _, ζ', _, rfl⟩; exact asgdSpectralRadius_nonneg H hH η' β' ζ' B⟩
    ⟨η, hη, β, hβ, ζ, hζ, rfl⟩
theorem le_asgdOptimalSpectralRadius (H : Matrix (Fin d) (Fin d) ℝ) (hH : H.IsHermitian) (B : ℕ)
    {c : ℝ}
    (hc : ∀ η > 0, ∀ β ∈ Set.Ico (0 : ℝ) 1, ∀ ζ > 0, c ≤ asgdSpectralRadius H hH η β ζ B) :
    c ≤ asgdOptimalSpectralRadius H hH B := by
  rw [asgdOptimalSpectralRadius_def]
  refine le_csInf ⟨asgdSpectralRadius H hH 1 0 1 B, 1, one_pos, 0, ⟨le_rfl, one_pos⟩, 1, one_pos,
    rfl⟩ fun _ h ↦ by rcases h with ⟨η, hη, β, hβ, ζ, hζ, rfl⟩; exact hc η hη β hβ ζ hζ
theorem asgdOptimalSpectralRadius_nonneg (H : Matrix (Fin d) (Fin d) ℝ) (hH : H.IsHermitian)
    (B : ℕ) : 0 ≤ asgdOptimalSpectralRadius H hH B :=
  le_asgdOptimalSpectralRadius H hH B fun η _ β _ ζ _ ↦ asgdSpectralRadius_nonneg H hH η β ζ B

/-- Spectral radius of the exact Gaussian ASGD covariance operator `asgdStochOpExact`. -/
noncomputable def asgdSpectralRadiusExact (H : Matrix (Fin d) (Fin d) ℝ) (hH : H.IsHermitian)
    (η β ζ : ℝ) (B : ℕ) : ℝ := gelfandRadius (asgdStochOpExact hH η β ζ B)
lemma asgdSpectralRadiusExact_def (H : Matrix (Fin d) (Fin d) ℝ) (hH : H.IsHermitian)
    (η β ζ : ℝ) (B : ℕ) :
    asgdSpectralRadiusExact H hH η β ζ B = gelfandRadius (asgdStochOpExact hH η β ζ B) := rfl
theorem asgdSpectralRadiusExact_nonneg (H : Matrix (Fin d) (Fin d) ℝ) (hH : H.IsHermitian)
    (η β ζ : ℝ) (B : ℕ) : 0 ≤ asgdSpectralRadiusExact H hH η β ζ B := gelfandRadius_nonneg _

/-- Optimal exact Gaussian ASGD spectral radius over `η > 0`, `β ∈ [0, 1)`, `ζ > 0`. -/
noncomputable def asgdOptimalSpectralRadiusExact (H : Matrix (Fin d) (Fin d) ℝ)
    (hH : H.IsHermitian) (B : ℕ) : ℝ :=
  sInf {r : ℝ | ∃ η > 0, ∃ β ∈ Set.Ico (0 : ℝ) 1, ∃ ζ > 0,
    r = asgdSpectralRadiusExact H hH η β ζ B}
lemma asgdOptimalSpectralRadiusExact_def (H : Matrix (Fin d) (Fin d) ℝ) (hH : H.IsHermitian)
    (B : ℕ) : asgdOptimalSpectralRadiusExact H hH B =
      sInf {r : ℝ | ∃ η > 0, ∃ β ∈ Set.Ico (0 : ℝ) 1, ∃ ζ > 0,
        r = asgdSpectralRadiusExact H hH η β ζ B} := rfl
theorem asgdOptimalSpectralRadiusExact_le_of_mem (H : Matrix (Fin d) (Fin d) ℝ)
    (hH : H.IsHermitian) (B : ℕ) {η β ζ : ℝ} (hη : 0 < η) (hβ : β ∈ Set.Ico (0 : ℝ) 1)
    (hζ : 0 < ζ) :
    asgdOptimalSpectralRadiusExact H hH B ≤ asgdSpectralRadiusExact H hH η β ζ B := by
  rw [asgdOptimalSpectralRadiusExact_def]
  exact csInf_le ⟨0, fun _ h ↦ by
      rcases h with ⟨η', _, β', _, ζ', _, rfl⟩
      exact asgdSpectralRadiusExact_nonneg H hH η' β' ζ' B⟩ ⟨η, hη, β, hβ, ζ, hζ, rfl⟩
theorem le_asgdOptimalSpectralRadiusExact (H : Matrix (Fin d) (Fin d) ℝ) (hH : H.IsHermitian)
    (B : ℕ) {c : ℝ}
    (hc : ∀ η > 0, ∀ β ∈ Set.Ico (0 : ℝ) 1, ∀ ζ > 0, c ≤ asgdSpectralRadiusExact H hH η β ζ B) :
    c ≤ asgdOptimalSpectralRadiusExact H hH B := by
  rw [asgdOptimalSpectralRadiusExact_def]
  refine le_csInf ⟨asgdSpectralRadiusExact H hH 1 0 1 B, 1, one_pos, 0, ⟨le_rfl, one_pos⟩, 1,
    one_pos, rfl⟩ fun _ h ↦ by rcases h with ⟨η, hη, β, hβ, ζ, hζ, rfl⟩; exact hc η hη β hβ ζ hζ
theorem asgdOptimalSpectralRadiusExact_nonneg (H : Matrix (Fin d) (Fin d) ℝ) (hH : H.IsHermitian)
    (B : ℕ) : 0 ≤ asgdOptimalSpectralRadiusExact H hH B :=
  le_asgdOptimalSpectralRadiusExact H hH B fun η _ β _ ζ _ ↦
    asgdSpectralRadiusExact_nonneg H hH η β ζ B

/-- Monotonicity `asgdOptimalSpectralRadius H hH.1 B ≤ asgdOptimalSpectralRadiusExact H hH.1 B`. -/
theorem asgdOptimalSpectralRadius_le_exact [NeZero d] {H : Matrix (Fin d) (Fin d) ℝ}
    (hH : H.PosSemidef) (B : ℕ) :
    asgdOptimalSpectralRadius H hH.1 B ≤ asgdOptimalSpectralRadiusExact H hH.1 B :=
  le_asgdOptimalSpectralRadiusExact H hH.1 B fun η hη β hβ ζ hζ ↦
    (asgdOptimalSpectralRadius_le_of_mem H hH.1 B hη hβ hζ).trans
      (asgd_stochOp_le_exact_radius hH η β ζ B)

end SecularEquationAndStability

end Papers.arxiv_2606_19179
