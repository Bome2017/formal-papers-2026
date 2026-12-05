module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yongjiang Wu, Lihua Feng, "Rigidity and
   stability for biased cross-intersecting families", arXiv:2607.26871,
   https://arxiv.org/abs/2607.26871. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2607_26871.SemidefiniteMatrices

/-!
# Semidefinite Estimate and Biased Fourier High-Degree Bound

Spectral block diagonalization of the $2 \times 2$ block semidefinite matrix, uniform $2 \times 2$
mode gap, inhomogeneous $\mathbf{r}$-biased orthonormal Fourier analysis, and the higher-degree
Fourier weight bound for near-extremal cross-intersecting families in `arXiv:2607.26871`
(`arXiv:2607.26871v1`), formalized under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2607_26871.sdpBlockS`, `Papers.arxiv_2607_26871.sdpBlockZ`,
  `Papers.arxiv_2607_26871.sdpModeBlock`,
  `Papers.arxiv_2607_26871.dotProduct_sdpBlockS_mulVec`,
  `Papers.arxiv_2607_26871.sdpBlockS_posSemidef_and_mode_gap`: block semidefinite matrix $S$,
  complementary nonnegative block $Z$, $2 \times 2$ invariant mode blocks $M_T$, quadratic-form
  congruence, and uniform spectral gap $\gamma(p, q) > 0$ on modes $|T| \ge 2$.
- `Papers.arxiv_2607_26871.fourierBasis`,
  `Papers.arxiv_2607_26871.fourierBasis_singleton_apply`,
  `Papers.arxiv_2607_26871.biasedInner`, `Papers.arxiv_2607_26871.fourierCoeff`,
  `Papers.arxiv_2607_26871.fourierWeightGtOne`: inhomogeneous $\mathbf{r}$-biased orthonormal
  Fourier basis, singleton evaluation, inner product, coefficients, inversion, Parseval's
  identity, and Fourier weight above degree one.
- `Papers.arxiv_2607_26871.sdpHighDegConst`,
  `Papers.arxiv_2607_26871.fourierWeightGtOne_add_le_of_crossIntersecting`: uniform bound
  $W_{>1}^{\mu_1}(\mathbf{1}_{\mathcal{A}}) + W_{>1}^{\mu_2}(\mathbf{1}_{\mathcal{B}}) \le
  C_{\mathrm{sd}}(p, q) \varepsilon$ for near-extremal cross-intersecting families.

## Source correspondence

- `Rigidity_and_stability.tex` (`arXiv:2607.26871v1`):
  - Section 3.1: block congruence
    (lines 3326–3422),  (lines 3424–3725), biased Fourier basis and
     /  (lines 3736–4082).
  - Section 3.4 variance-Parseval Fourier decomposition (lines 4582–4853).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2607_26871

open scoped Matrix

/-! ### Block matrix $S$, $2 \times 2$ mode blocks $M_T$, and spectral gap -/

/-- Diagonal scalar parameter $s(p, q) = \sqrt{p q} / 2$. -/
def sdpSParam (p q : ℝ) : ℝ := Real.sqrt (p * q) / 2

/-- Unfolding equation for `sdpSParam`. -/
theorem sdpSParam_def (p q : ℝ) : sdpSParam p q = Real.sqrt (p * q) / 2 := by rfl

/-- First diagonal weight parameter
$\xi_1(p, q, \tau) = \frac{q}{p}\tau + \frac{(p - q) q}{2\sqrt{p q}}$. -/
def sdpXi1 (p q τ : ℝ) : ℝ := (q / p) * τ + (p - q) * q / (2 * Real.sqrt (p * q))

/-- Unfolding equation for `sdpXi1`. -/
theorem sdpXi1_def (p q τ : ℝ) :
    sdpXi1 p q τ = (q / p) * τ + (p - q) * q / (2 * Real.sqrt (p * q)) := by rfl

/-- Second diagonal weight parameter $\xi_2(\tau) = \tau$. -/
def sdpXi2 (τ : ℝ) : ℝ := τ

/-- Unfolding equation for `sdpXi2`. -/
theorem sdpXi2_def (τ : ℝ) : sdpXi2 τ = τ := by rfl

/-- Off-diagonal coupling parameter
$\eta(p, q, \tau) = \frac{q}{\sqrt{p q}}\tau + \frac{1 - q}{2}$. -/
def sdpEta (p q τ : ℝ) : ℝ := (q / Real.sqrt (p * q)) * τ + (1 - q) / 2

/-- Unfolding equation for `sdpEta`. -/
theorem sdpEta_def (p q τ : ℝ) :
    sdpEta p q τ = (q / Real.sqrt (p * q)) * τ + (1 - q) / 2 := by rfl

/-- The $2 \times 2$ block semidefinite matrix $S$ on `Finset ι ⊕ Finset ι`. -/
def sdpBlockS {ι : Type*} [Fintype ι] (p q τ : ℝ) (r₁ r₂ : ι → ℝ) :
    Matrix (Finset ι ⊕ Finset ι) (Finset ι ⊕ Finset ι) ℝ :=
  Matrix.fromBlocks
    (sdpSParam p q • sdpDelta r₁ - sdpXi1 p q τ • (sdpDelta r₁ * sdpA r₁ r₁))
    (sdpEta p q τ • (sdpDelta r₁ * sdpA r₁ r₂) -
      (1 / 2 : ℝ) • (sdpDelta r₁ * allOnesMat * sdpDelta r₂))
    (sdpEta p q τ • (sdpDelta r₂ * sdpA r₂ r₁) -
      (1 / 2 : ℝ) • (sdpDelta r₂ * allOnesMat * sdpDelta r₁))
    (sdpSParam p q • sdpDelta r₂ - sdpXi2 τ • (sdpDelta r₂ * sdpA r₂ r₂))

/-- Unfolding equation for `sdpBlockS`. -/
theorem sdpBlockS_def {ι : Type*} [Fintype ι] (p q τ : ℝ) (r₁ r₂ : ι → ℝ) :
    sdpBlockS p q τ r₁ r₂ = Matrix.fromBlocks
      (sdpSParam p q • sdpDelta r₁ - sdpXi1 p q τ • (sdpDelta r₁ * sdpA r₁ r₁))
      (sdpEta p q τ • (sdpDelta r₁ * sdpA r₁ r₂) -
        (1 / 2 : ℝ) • (sdpDelta r₁ * allOnesMat * sdpDelta r₂))
      (sdpEta p q τ • (sdpDelta r₂ * sdpA r₂ r₁) -
        (1 / 2 : ℝ) • (sdpDelta r₂ * allOnesMat * sdpDelta r₁))
      (sdpSParam p q • sdpDelta r₂ - sdpXi2 τ • (sdpDelta r₂ * sdpA r₂ r₂)) := by rfl

/-- Complementary nonnegative block diagonal matrix $Z$ on `Finset ι ⊕ Finset ι`. -/
def sdpBlockZ {ι : Type*} [Fintype ι] (p q τ : ℝ) (r₁ r₂ : ι → ℝ) :
    Matrix (Finset ι ⊕ Finset ι) (Finset ι ⊕ Finset ι) ℝ :=
  Matrix.fromBlocks (sdpXi1 p q τ • (sdpDelta r₁ * sdpA r₁ r₁)) 0
    0 (sdpXi2 τ • (sdpDelta r₂ * sdpA r₂ r₂))

/-- Unfolding equation for `sdpBlockZ`. -/
theorem sdpBlockZ_def {ι : Type*} [Fintype ι] (p q τ : ℝ) (r₁ r₂ : ι → ℝ) :
    sdpBlockZ p q τ r₁ r₂ = Matrix.fromBlocks (sdpXi1 p q τ • (sdpDelta r₁ * sdpA r₁ r₁)) 0
      0 (sdpXi2 τ • (sdpDelta r₂ * sdpA r₂ r₂)) := by rfl

/-- The $2 \times 2$ mode block $M_T$ indexed by $T \subseteq \iota$. -/
def sdpModeBlock {ι : Type*} (p q τ : ℝ) (r₁ r₂ : ι → ℝ) (T : Finset ι) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦
    if i = 0 then
      if j = 0 then sdpSParam p q - sdpXi1 p q τ * sdpEigenval r₁ r₁ T
      else sdpEta p q τ * sdpEigenval r₁ r₂ T -
        (by classical exact if T = ∅ then (1 / 2 : ℝ) else 0)
    else
      if j = 0 then sdpEta p q τ * sdpEigenval r₁ r₂ T -
        (by classical exact if T = ∅ then (1 / 2 : ℝ) else 0)
      else sdpSParam p q - sdpXi2 τ * sdpEigenval r₂ r₂ T

/-- Unfolding equation for `sdpModeBlock`. -/
theorem sdpModeBlock_def {ι : Type*} (p q τ : ℝ) (r₁ r₂ : ι → ℝ) (T : Finset ι) :
    sdpModeBlock p q τ r₁ r₂ T = Matrix.of fun i j : Fin 2 ↦
      if i = 0 then
        if j = 0 then sdpSParam p q - sdpXi1 p q τ * sdpEigenval r₁ r₁ T
        else sdpEta p q τ * sdpEigenval r₁ r₂ T -
          (by classical exact if T = ∅ then (1 / 2 : ℝ) else 0)
      else
        if j = 0 then sdpEta p q τ * sdpEigenval r₁ r₂ T -
          (by classical exact if T = ∅ then (1 / 2 : ℝ) else 0)
        else sdpSParam p q - sdpXi2 τ * sdpEigenval r₂ r₂ T := by rfl

section BlockCongruence
variable {ι : Type*} [Fintype ι]

/-- Symmetry of the block matrix `sdpBlockS`. -/
theorem sdpBlockS_isHermitian (p q τ : ℝ) {r₁ r₂ : ι → ℝ}
    (hr₁ : ∀ ℓ, r₁ ℓ ∈ Set.Ioo 0 1) (hr₂ : ∀ ℓ, r₂ ℓ ∈ Set.Ioo 0 1) :
    (sdpBlockS p q τ r₁ r₂).IsHermitian := by
  rw [Matrix.isHermitian_iff_isSymm, sdpBlockS_def]
  refine Matrix.IsSymm.fromBlocks ?_ ?_ ?_
  · rw [Matrix.IsSymm, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_smul,
      sdpDelta_transpose, sdpDelta_mul_sdpA_transpose hr₁ hr₁]
  · rw [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_smul,
      sdpDelta_mul_sdpA_transpose hr₁ hr₂, Matrix.transpose_mul, Matrix.transpose_mul,
      sdpDelta_transpose, sdpDelta_transpose, allOnesMat_transpose, mul_assoc]
  · rw [Matrix.IsSymm, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_smul,
      sdpDelta_transpose, sdpDelta_mul_sdpA_transpose hr₂ hr₂]

/-- Matrix block diagonalization of `sdpBlockS` under $\mathrm{diag}(V_1, V_2)$. -/
theorem sdpBlockS_congr [DecidableEq ι] (p q τ : ℝ) {r₁ r₂ : ι → ℝ}
    (hr₁ : ∀ ℓ, r₁ ℓ ∈ Set.Ioo 0 1) (hr₂ : ∀ ℓ, r₂ ℓ ∈ Set.Ioo 0 1) :
    (Matrix.fromBlocks (sdpV r₁) 0 0 (sdpV r₂))ᵀ * sdpBlockS p q τ r₁ r₂ *
      Matrix.fromBlocks (sdpV r₁) 0 0 (sdpV r₂) =
    Matrix.fromBlocks
      (sdpSParam p q • 1 - sdpXi1 p q τ • sdpD r₁ r₁)
      (sdpEta p q τ • sdpD r₁ r₂ - (1 / 2 : ℝ) • Matrix.single ∅ ∅ 1)
      (sdpEta p q τ • sdpD r₂ r₁ - (1 / 2 : ℝ) • Matrix.single ∅ ∅ 1)
      (sdpSParam p q • 1 - sdpXi2 τ • sdpD r₂ r₂) := by
  have hdiag : ∀ {u : ι → ℝ} (hu : ∀ ℓ, u ℓ ∈ Set.Ioo 0 1) (ξ : ℝ),
      (sdpV u)ᵀ * (sdpSParam p q • sdpDelta u - ξ • (sdpDelta u * sdpA u u)) * sdpV u =
      sdpSParam p q • 1 - ξ • sdpD u u := fun {u} hu ξ ↦ by
    rw [Matrix.mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.smul_mul, sdpV_transpose_mul_sdpDelta_mul_sdpV hu]
    have ha : (sdpV u)ᵀ * (sdpDelta u * sdpA u u) * sdpV u = sdpD u u := by
      calc (sdpV u)ᵀ * (sdpDelta u * sdpA u u) * sdpV u
          = (sdpV u)ᵀ * sdpDelta u * (sdpA u u * sdpV u) := by simp only [mul_assoc]
        _ = (sdpV u)ᵀ * sdpDelta u * (sdpV u * sdpD u u) := by rw [sdpA_mul_sdpV hu hu]
        _ = ((sdpV u)ᵀ * sdpDelta u * sdpV u) * sdpD u u := by simp only [mul_assoc]
        _ = sdpD u u := by rw [sdpV_transpose_mul_sdpDelta_mul_sdpV hu, one_mul]
    rw [ha]
  have hoff : ∀ {u₁ u₂ : ι → ℝ} (hu₁ : ∀ ℓ, u₁ ℓ ∈ Set.Ioo 0 1) (hu₂ : ∀ ℓ, u₂ ℓ ∈ Set.Ioo 0 1),
      (sdpV u₁)ᵀ * (sdpEta p q τ • (sdpDelta u₁ * sdpA u₁ u₂) -
        (1 / 2 : ℝ) • (sdpDelta u₁ * allOnesMat * sdpDelta u₂)) * sdpV u₂ =
      sdpEta p q τ • sdpD u₁ u₂ - (1 / 2 : ℝ) • Matrix.single ∅ ∅ 1 := fun {u₁ u₂} hu₁ hu₂ ↦ by
    rw [Matrix.mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.smul_mul]
    have ha : (sdpV u₁)ᵀ * (sdpDelta u₁ * sdpA u₁ u₂) * sdpV u₂ = sdpD u₁ u₂ := by
      calc (sdpV u₁)ᵀ * (sdpDelta u₁ * sdpA u₁ u₂) * sdpV u₂
          = (sdpV u₁)ᵀ * sdpDelta u₁ * (sdpA u₁ u₂ * sdpV u₂) := by simp only [mul_assoc]
        _ = (sdpV u₁)ᵀ * sdpDelta u₁ * (sdpV u₁ * sdpD u₁ u₂) := by rw [sdpA_mul_sdpV hu₁ hu₂]
        _ = ((sdpV u₁)ᵀ * sdpDelta u₁ * sdpV u₁) * sdpD u₁ u₂ := by simp only [mul_assoc]
        _ = sdpD u₁ u₂ := by rw [sdpV_transpose_mul_sdpDelta_mul_sdpV hu₁, one_mul]
    have hb : (sdpV u₁)ᵀ * (sdpDelta u₁ * allOnesMat * sdpDelta u₂) * sdpV u₂ =
        Matrix.single ∅ ∅ 1 := by
      simpa only [mul_assoc] using sdpV_transpose_mul_allOnesMat hu₁ hu₂
    rw [ha, hb]
  rw [sdpBlockS_def, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_multiply]
  simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, Matrix.transpose_zero]
  rw [hdiag hr₁, hdiag hr₂, hoff hr₁ hr₂, hoff hr₂ hr₁]

/-- Quadratic-form decomposition of `sdpBlockS` into a direct sum over $2 \times 2$ mode blocks
`sdpModeBlock`. -/
theorem dotProduct_sdpBlockS_mulVec (p q τ : ℝ) {r₁ r₂ : ι → ℝ}
    (hr₁ : ∀ ℓ, r₁ ℓ ∈ Set.Ioo 0 1) (hr₂ : ∀ ℓ, r₂ ℓ ∈ Set.Ioo 0 1) (u₁ u₂ : Finset ι → ℝ) :
    let θ₁ := (sdpV r₁)ᵀ *ᵥ (sdpDelta r₁ *ᵥ u₁)
    let θ₂ := (sdpV r₂)ᵀ *ᵥ (sdpDelta r₂ *ᵥ u₂)
    Sum.elim u₁ u₂ ⬝ᵥ (sdpBlockS p q τ r₁ r₂ *ᵥ Sum.elim u₁ u₂) =
      ∑ T : Finset ι, ![θ₁ T, θ₂ T] ⬝ᵥ (sdpModeBlock p q τ r₁ r₂ T *ᵥ ![θ₁ T, θ₂ T]) := by
  classical
  intro θ₁ θ₂
  let W := Matrix.fromBlocks (sdpV r₁) 0 0 (sdpV r₂)
  have hu₁ : sdpV r₁ *ᵥ θ₁ = u₁ := by
    change sdpV r₁ *ᵥ ((sdpV r₁)ᵀ *ᵥ (sdpDelta r₁ *ᵥ u₁)) = u₁
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, mul_assoc,
      sdpV_mul_transpose_mul_sdpDelta hr₁, Matrix.one_mulVec]
  have hu₂ : sdpV r₂ *ᵥ θ₂ = u₂ := by
    change sdpV r₂ *ᵥ ((sdpV r₂)ᵀ *ᵥ (sdpDelta r₂ *ᵥ u₂)) = u₂
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, mul_assoc,
      sdpV_mul_transpose_mul_sdpDelta hr₂, Matrix.one_mulVec]
  have hW : W *ᵥ Sum.elim θ₁ θ₂ = Sum.elim u₁ u₂ := by
    simp [W, Matrix.fromBlocks_mulVec, hu₁, hu₂]
  rw [← hW, Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, ← Matrix.dotProduct_mulVec,
    Matrix.mulVec_mulVec]
  dsimp only [W]
  rw [sdpBlockS_congr p q τ hr₁ hr₂, Matrix.fromBlocks_mulVec, Matrix.dotProduct_block]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr]
  have hsingle : Matrix.single (∅ : Finset ι) (∅ : Finset ι) (1 : ℝ) =
      Matrix.diagonal (fun T : Finset ι ↦ if T = ∅ then (1 : ℝ) else 0) := by
    ext S T; by_cases hST : S = T <;> by_cases hS : S = ∅ <;>
      simp [Matrix.single_apply, Matrix.diagonal, hST, hS, eq_comm]
  rw [sdpD_eq_diagonal, sdpD_eq_diagonal, sdpD_eq_diagonal, sdpD_eq_diagonal, hsingle]
  simp only [dotProduct, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    Matrix.mulVec_diagonal, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  rw [sdpModeBlock_def]
  simp only [Fin.sum_univ_two, Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, one_ne_zero, ↓reduceIte,
    sdpEigenval_comm r₂ r₁ T]
  by_cases hT : T = ∅ <;> simp [hT] <;> ring

end BlockCongruence

/-- Uniform spectral gap constant $\gamma(p, q) > 0$ on modes $|T| \ge 2$. -/
def sdpGapGamma (p q : ℝ) : ℝ :=
  min (p * q * (1 - (p / (1 - p)) ^ 2) / 4)
      ((p * q - (1 - q) ^ 2 * (p / (1 - p)) ^ 3 * (q / (1 - q)) ^ 3) / 4) /
    (2 * (2 * sdpSParam p q + (p - q) * q / (2 * Real.sqrt (p * q)) * (p / (1 - p)) ^ 2))

/-- Unfolding equation for `sdpGapGamma`. -/
theorem sdpGapGamma_def (p q : ℝ) :
    sdpGapGamma p q =
      min (p * q * (1 - (p / (1 - p)) ^ 2) / 4)
          ((p * q - (1 - q) ^ 2 * (p / (1 - p)) ^ 3 * (q / (1 - q)) ^ 3) / 4) /
        (2 * (2 * sdpSParam p q +
          (p - q) * q / (2 * Real.sqrt (p * q)) * (p / (1 - p)) ^ 2)) := by
  rfl

/-- Threshold $\tau_{\max}(p, q) = \min(s(p, q), \gamma(p, q) / 2) > 0$ for `sdpBlockS`. -/
def sdpTauMax (p q : ℝ) : ℝ := min (sdpSParam p q) (sdpGapGamma p q / 2)

/-- Unfolding equation for `sdpTauMax`. -/
theorem sdpTauMax_def (p q : ℝ) : sdpTauMax p q = min (sdpSParam p q) (sdpGapGamma p q / 2) := by
  rfl

/-- Positivity of `sdpGapGamma p q` for $0 < q \le p < 1/2$. -/
theorem sdpGapGamma_pos {p q : ℝ} (hq : 0 < q) (hqp : q ≤ p) (hp : p < 1 / 2) :
    0 < sdpGapGamma p q := by
  have hp0 : 0 < p := hq.trans_le hqp
  have hpq : 0 < p * q := mul_pos hp0 hq
  have h1p : 0 < 1 - p := by linarith
  have h1q : 0 < 1 - q := by linarith
  obtain ⟨hR₁0, _, hR₁1⟩ := odds_bounds hp0 le_rfl hp
  have hδe : 0 < p * q * (1 - (p / (1 - p)) ^ 2) / 4 := by
    have : (p / (1 - p)) ^ 2 < 1 := by nlinarith
    positivity
  have hδo : 0 < (p * q - (1 - q) ^ 2 * (p / (1 - p)) ^ 3 * (q / (1 - q)) ^ 3) / 4 := by
    have hrew : (1 - q) ^ 2 * (p / (1 - p)) ^ 3 * (q / (1 - q)) ^ 3 =
        p * q * (p ^ 2 * q ^ 2 / ((1 - p) ^ 3 * (1 - q))) := by field_simp [h1p.ne', h1q.ne']
    have hnum : p ^ 2 * q ^ 2 < (1 - p) ^ 3 * (1 - q) := by
      have hp4 : p ^ 4 < (1 - p) ^ 4 := pow_lt_pow_left₀ (by linarith) hp0.le (by norm_num)
      have hden : (1 - p) ^ 4 ≤ (1 - p) ^ 3 * (1 - q) := by
        calc (1 - p) ^ 4 = (1 - p) ^ 3 * (1 - p) := by ring
          _ ≤ (1 - p) ^ 3 * (1 - q) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      nlinarith [sq_nonneg p]
    linarith [mul_lt_of_lt_one_right hpq ((div_lt_one (by positivity)).mpr hnum)]
  have hL0 : 0 < 2 * (2 * sdpSParam p q +
      (p - q) * q / (2 * Real.sqrt (p * q)) * (p / (1 - p)) ^ 2) := by
    rw [sdpSParam_def]
    have hsq : 0 < Real.sqrt (p * q) := Real.sqrt_pos.mpr hpq
    have : 0 ≤ (p - q) * q / (2 * Real.sqrt (p * q)) * (p / (1 - p)) ^ 2 := by
      have : 0 ≤ p - q := sub_nonneg.mpr hqp
      positivity
    linarith
  exact div_pos (lt_min hδe hδo) hL0

/-- Positivity of `sdpTauMax p q` for $0 < q \le p < 1/2$. -/
theorem sdpTauMax_pos {p q : ℝ} (hq : 0 < q) (hqp : q ≤ p) (hp : p < 1 / 2) :
    0 < sdpTauMax p q := by
  have hs : 0 < sdpSParam p q := by
    rw [sdpSParam_def]
    exact div_pos (Real.sqrt_pos.mpr (mul_pos (hq.trans_le hqp) hq)) zero_lt_two
  exact lt_min hs (div_pos (sdpGapGamma_pos hq hqp hp) zero_lt_two)

private lemma posSemidef_fin2_of_pos_det_nonneg {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hsym : M 0 1 = M 1 0) (hd : 0 < M 1 1) (hdet : 0 ≤ M 0 0 * M 1 1 - M 0 1 ^ 2) :
    M.PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
  · rw [Matrix.isHermitian_iff_isSymm]; ext i j; fin_cases i <;> fin_cases j <;> simp [hsym]
  · simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Fin.isValue]
    have hid : M 1 1 * (x 0 * (M 0 0 * x 0 + M 0 1 * x 1) + x 1 * (M 1 0 * x 0 + M 1 1 * x 1)) =
        (M 0 1 * x 0 + M 1 1 * x 1) ^ 2 + (M 0 0 * M 1 1 - M 0 1 ^ 2) * x 0 ^ 2 := by
      rw [← hsym]; ring
    exact nonneg_of_mul_nonneg_right
      (by rw [hid]; nlinarith [sq_nonneg (M 0 1 * x 0 + M 1 1 * x 1), sq_nonneg (x 0)]) hd

private lemma quad_fin2_trace_det_lower {a b d δ L : ℝ} (hd : 0 < d) (hδ : 0 < δ)
    (hL : 0 < L) (hdet : δ ≤ a * d - b ^ 2) (htr : a + d ≤ L) (x₀ x₁ : ℝ) :
    (δ / L) * (x₀ ^ 2 + x₁ ^ 2) ≤ a * x₀ ^ 2 + 2 * b * x₀ * x₁ + d * x₁ ^ 2 := by
  set γ₀ := δ / L
  have hγ₀ : 0 < γ₀ := div_pos hδ hL
  have hγL : γ₀ * L = δ := div_mul_cancel₀ δ hL.ne'
  have ha : 0 < a := by nlinarith [sq_nonneg b]
  have hγtr : γ₀ * (a + d) ≤ δ := by nlinarith
  have hd_gt : 0 < d - γ₀ := by
    have : γ₀ * a < a * d := by nlinarith [sq_nonneg b]
    nlinarith
  have hdet' : 0 ≤ (a - γ₀) * (d - γ₀) - b ^ 2 := by nlinarith [sq_nonneg γ₀]
  have hid : (d - γ₀) * ((a - γ₀) * x₀ ^ 2 + 2 * b * x₀ * x₁ + (d - γ₀) * x₁ ^ 2) =
      (b * x₀ + (d - γ₀) * x₁) ^ 2 + ((a - γ₀) * (d - γ₀) - b ^ 2) * x₀ ^ 2 := by ring
  have hq := nonneg_of_mul_nonneg_right
    (by rw [hid]; nlinarith [sq_nonneg (b * x₀ + (d - γ₀) * x₁), sq_nonneg x₀]) hd_gt
  linarith

private lemma sdpModeBlock_gap_ge_two {ι : Type*} {p q τ : ℝ}
    (hq : 0 < q) (hqp : q ≤ p) (hp : p < 1 / 2) (hτ0 : 0 < τ) (hτ : τ ≤ sdpTauMax p q)
    {r₁ r₂ : ι → ℝ} (hr₁ : ∀ ℓ, 0 < r₁ ℓ ∧ r₁ ℓ ≤ p) (hr₂ : ∀ ℓ, 0 < r₂ ℓ ∧ r₂ ℓ ≤ q)
    {T : Finset ι} (hT2 : 2 ≤ T.card) :
    (sdpModeBlock p q τ r₁ r₂ T -
      sdpGapGamma p q • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosSemidef := by
  have hp0 : 0 < p := hq.trans_le hqp
  have hq_half : q < 1 / 2 := hqp.trans_lt hp
  have hpq : 0 < p * q := mul_pos hp0 hq
  have hsqrt : 0 < Real.sqrt (p * q) := Real.sqrt_pos.mpr hpq
  have hsq_sqrt : Real.sqrt (p * q) ^ 2 = p * q := Real.sq_sqrt hpq.le
  have hr₁_Ioo : ∀ ℓ, r₁ ℓ ∈ Set.Ioo 0 1 := fun ℓ ↦ ⟨(hr₁ ℓ).1, by linarith [(hr₁ ℓ).2]⟩
  have hr₂_Ioo : ∀ ℓ, r₂ ℓ ∈ Set.Ioo 0 1 := fun ℓ ↦ ⟨(hr₂ ℓ).1, by linarith [(hr₂ ℓ).2]⟩
  have hr₁_half : ∀ ℓ, r₁ ℓ ∈ Set.Ioo 0 (1 / 2) := fun ℓ ↦ ⟨(hr₁ ℓ).1, (hr₁ ℓ).2.trans_lt hp⟩
  have hr₂_half : ∀ ℓ, r₂ ℓ ∈ Set.Ioo 0 (1 / 2) := fun ℓ ↦ ⟨(hr₂ ℓ).1, (hr₂ ℓ).2.trans_lt hq_half⟩
  have hτ_γ : τ ≤ sdpGapGamma p q / 2 := hτ.trans (min_le_right _ _)
  have hTne : T ≠ ∅ := by intro h; subst h; simp at hT2
  set R₁ := p / (1 - p); set R₂ := q / (1 - q)
  have h1q : 0 < 1 - q := by linarith
  obtain ⟨hR₁0, _, hR₁1⟩ := odds_bounds hp0 le_rfl hp
  obtain ⟨hR₂0, _, hR₂1⟩ := odds_bounds hq le_rfl hq_half
  obtain ⟨hρ₁0, hρ₁_pow⟩ := sdpRho_bounds hr₁ hp T
  obtain ⟨hρ₂0, hρ₂_pow⟩ := sdpRho_bounds hr₂ hq_half T
  set δe := p * q * (1 - R₁ ^ 2) / 4
  set δo := (p * q - (1 - q) ^ 2 * R₁ ^ 3 * R₂ ^ 3) / 4
  set δ := min δe δo
  set L₀ := 2 * sdpSParam p q + (p - q) * q / (2 * Real.sqrt (p * q)) * R₁ ^ 2
  have hL₀_pos : 0 < L₀ := by
    have hs : 0 < sdpSParam p q := by rw [sdpSParam_def]; positivity
    have : 0 ≤ p - q := sub_nonneg.mpr hqp
    have ht : 0 ≤ (p - q) * q / (2 * Real.sqrt (p * q)) * R₁ ^ 2 := by positivity
    linarith
  have hγ_eq : δ / L₀ = 2 * sdpGapGamma p q := by
    rw [sdpGapGamma_def]; dsimp only [δ, δe, δo, L₀, R₁, R₂]; field_simp [hL₀_pos.ne']
  have hδ_pos : 0 < δ := by
    have : δ = 2 * sdpGapGamma p q * L₀ := by rw [← hγ_eq, div_mul_cancel₀ _ hL₀_pos.ne']
    nlinarith [sdpGapGamma_pos hq hqp hp]
  set a₀ := sdpSParam p q - sdpXi1 p q 0 * sdpEigenval r₁ r₁ T
  set b₀ := sdpEta p q 0 * sdpEigenval r₁ r₂ T
  set d₀ := sdpSParam p q
  have hd₀ : 0 < d₀ := by dsimp only [d₀]; rw [sdpSParam_def]; positivity
  have hρ₁_le_R₁2 : sdpRho r₁ T ≤ R₁ ^ 2 :=
    hρ₁_pow.trans (pow_le_pow_of_le_one hR₁0.le hR₁1.le hT2)
  have htr₀ : a₀ + d₀ ≤ L₀ := by
    have hξ₀ : sdpXi1 p q 0 = (p - q) * q / (2 * Real.sqrt (p * q)) := by simp [sdpXi1_def]
    have hξ₀_nn : 0 ≤ sdpXi1 p q 0 := by
      rw [hξ₀]; have : 0 ≤ p - q := sub_nonneg.mpr hqp; positivity
    have habs : |sdpEigenval r₁ r₁ T| = sdpRho r₁ T := by
      rw [sdpEigenval_self_eq_sign_mul_sdpRho hr₁_Ioo, abs_mul, abs_neg_one_pow, one_mul,
        abs_of_pos hρ₁0]
    have hle : -sdpEigenval r₁ r₁ T ≤ R₁ ^ 2 := (neg_le_abs _).trans (habs.le.trans hρ₁_le_R₁2)
    dsimp only [a₀, d₀, L₀]; rw [← hξ₀]; nlinarith only [hξ₀_nn, hle]
  have hdet₀ : δ ≤ a₀ * d₀ - b₀ ^ 2 := by
    have hexp : 4 * (a₀ * d₀ - b₀ ^ 2) =
        p * q - (p - q) * q * sdpEigenval r₁ r₁ T -
          (1 - q) ^ 2 * (sdpRho r₁ T * sdpRho r₂ T) := by
      dsimp only [a₀, b₀, d₀]
      rw [mul_pow, sq_sdpEigenval_eq_mul_sdpRho hr₁_Ioo hr₂_Ioo, sdpSParam_def, sdpXi1_def,
        sdpEta_def]
      simp only [mul_zero, zero_add]; field_simp [hsqrt.ne']; rw [hsq_sqrt]; ring
    rcases Nat.even_or_odd T.card with heven | hodd
    · have hlam : sdpEigenval r₁ r₁ T = sdpRho r₁ T := by
        rw [sdpEigenval_self_eq_sign_mul_sdpRho hr₁_Ioo, heven.neg_one_pow, one_mul]
      rw [hlam] at hexp
      have hρ₂_le_R₂2 : sdpRho r₂ T ≤ R₂ ^ 2 :=
        hρ₂_pow.trans (pow_le_pow_of_le_one hR₂0.le hR₂1.le hT2)
      have h1qR₂ : (1 - q) ^ 2 * R₂ ^ 2 = q ^ 2 := by dsimp only [R₂]; field_simp [h1q.ne']
      have h1 : (p - q) * q * sdpRho r₁ T ≤ (p - q) * q * R₁ ^ 2 :=
        mul_le_mul_of_nonneg_left hρ₁_le_R₁2 (mul_nonneg (sub_nonneg.mpr hqp) hq.le)
      have h2 : (1 - q) ^ 2 * (sdpRho r₁ T * sdpRho r₂ T) ≤ (1 - q) ^ 2 * (R₁ ^ 2 * R₂ ^ 2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hρ₁_le_R₁2 hρ₂_le_R₂2 hρ₂0.le (sq_nonneg _))
          (sq_nonneg _)
      have hbound : (p - q) * q * sdpRho r₁ T + (1 - q) ^ 2 * (sdpRho r₁ T * sdpRho r₂ T) ≤
          p * q * R₁ ^ 2 := by
        calc (p - q) * q * sdpRho r₁ T + (1 - q) ^ 2 * (sdpRho r₁ T * sdpRho r₂ T)
            ≤ R₁ ^ 2 * ((p - q) * q + (1 - q) ^ 2 * R₂ ^ 2) := by
              have hadd := add_le_add h1 h2
              linear_combination (norm := linarith only [hadd])
          _ = p * q * R₁ ^ 2 := by rw [h1qR₂]; ring
      have hδe_le : δ ≤ δe := min_le_left _ _
      have hδe_eq : 4 * δe = p * q - p * q * R₁ ^ 2 := by dsimp only [δe]; ring
      linarith only [hexp, hbound, hδe_le, hδe_eq]
    · have hT3 : 3 ≤ T.card := by obtain ⟨k, hk⟩ := hodd; omega
      have hlam : sdpEigenval r₁ r₁ T = -sdpRho r₁ T := by
        rw [sdpEigenval_self_eq_sign_mul_sdpRho hr₁_Ioo, hodd.neg_one_pow, neg_one_mul]
      rw [hlam] at hexp
      have hneg : (p - q) * q * -sdpRho r₁ T = -((p - q) * q * sdpRho r₁ T) := by ring
      have hprod3 : sdpRho r₁ T * sdpRho r₂ T ≤ R₁ ^ 3 * R₂ ^ 3 :=
        mul_le_mul (hρ₁_pow.trans (pow_le_pow_of_le_one hR₁0.le hR₁1.le hT3))
          (hρ₂_pow.trans (pow_le_pow_of_le_one hR₂0.le hR₂1.le hT3)) hρ₂0.le (by positivity)
      have hmid : 0 ≤ (p - q) * q * sdpRho r₁ T :=
        mul_nonneg (mul_nonneg (sub_nonneg.mpr hqp) hq.le) hρ₁0.le
      have h3 : (1 - q) ^ 2 * (sdpRho r₁ T * sdpRho r₂ T) ≤ (1 - q) ^ 2 * R₁ ^ 3 * R₂ ^ 3 := by
        simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hprod3 (sq_nonneg (1 - q))
      have hδo_le : δ ≤ δo := min_le_right _ _
      have hδo_eq : 4 * δo = p * q - (1 - q) ^ 2 * R₁ ^ 3 * R₂ ^ 3 := by dsimp only [δo]; ring
      linarith only [hexp, hneg, hmid, h3, hδo_le, hδo_eq]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
  · rw [Matrix.isHermitian_iff_isSymm]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [sdpModeBlock_def, hTne]
  · simp only [star_trivial, dotProduct, Matrix.mulVec, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul, Fin.sum_univ_two, Fin.isValue]
    rw [sdpModeBlock_def]
    simp only [Matrix.of_apply, Fin.isValue, one_ne_zero, zero_ne_one, ↓reduceIte, hTne, sub_zero,
      mul_one, mul_zero]
    have hq0_bound := quad_fin2_trace_det_lower hd₀ hδ_pos hL₀_pos hdet₀ htr₀ (x 0) (x 1)
    rw [hγ_eq] at hq0_bound
    have hlam11 := abs_sdpEigenval_le_one hr₁_half hr₁_half T
    have hlam12 := abs_sdpEigenval_le_one hr₁_half hr₂_half T
    have hlam22 := abs_sdpEigenval_le_one hr₂_half hr₂_half T
    have hqp_div : q / p ≤ 1 := (div_le_one hp0).mpr hqp
    have hqp_sqrt : q / Real.sqrt (p * q) ≤ 1 := by
      rw [div_le_one hsqrt]
      conv_lhs => rw [← Real.sqrt_mul_self hq.le]
      exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hqp hq.le)
    have hd11 : |-(q / p * τ * sdpEigenval r₁ r₁ T)| ≤ τ := by
      rw [abs_neg, abs_mul, abs_mul, abs_of_pos (div_pos hq hp0), abs_of_pos hτ0]
      calc q / p * τ * |sdpEigenval r₁ r₁ T| ≤ 1 * τ * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_right hqp_div hτ0.le) hlam11 (abs_nonneg _)
              (by positivity)
        _ = τ := by ring
    have hd12 : |q / Real.sqrt (p * q) * τ * sdpEigenval r₁ r₂ T| ≤ τ := by
      rw [abs_mul, abs_mul, abs_of_pos (div_pos hq hsqrt), abs_of_pos hτ0]
      calc q / Real.sqrt (p * q) * τ * |sdpEigenval r₁ r₂ T| ≤ 1 * τ * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_right hqp_sqrt hτ0.le) hlam12 (abs_nonneg _)
              (by positivity)
        _ = τ := by ring
    have hd22 : |-(τ * sdpEigenval r₂ r₂ T)| ≤ τ := by
      rw [abs_neg, abs_mul, abs_of_pos hτ0]
      exact (mul_le_mul_of_nonneg_left hlam22 hτ0.le).trans_eq (mul_one τ)
    have ht1 : -(τ * x 0 ^ 2) ≤ (-(q / p * τ * sdpEigenval r₁ r₁ T)) * x 0 ^ 2 := by
      simpa only [neg_mul] using
        mul_le_mul_of_nonneg_right (neg_le_of_abs_le hd11) (sq_nonneg (x 0))
    have ht3 : -(τ * x 1 ^ 2) ≤ (-(τ * sdpEigenval r₂ r₂ T)) * x 1 ^ 2 := by
      simpa only [neg_mul] using
        mul_le_mul_of_nonneg_right (neg_le_of_abs_le hd22) (sq_nonneg (x 1))
    have ht2 : -(τ * (x 0 ^ 2 + x 1 ^ 2)) ≤
        2 * (q / Real.sqrt (p * q) * τ * sdpEigenval r₁ r₂ T) * x 0 * x 1 := by
      have h2xy : 2 * (|x 0| * |x 1|) ≤ x 0 ^ 2 + x 1 ^ 2 := by
        have hsq := sq_nonneg (|x 0| - |x 1|)
        have hx0 := sq_abs (x 0); have hx1 := sq_abs (x 1)
        nlinarith only [hsq, hx0, hx1]
      refine neg_le_of_abs_le ?_
      calc |2 * (q / Real.sqrt (p * q) * τ * sdpEigenval r₁ r₂ T) * x 0 * x 1|
          = |q / Real.sqrt (p * q) * τ * sdpEigenval r₁ r₂ T| * (2 * (|x 0| * |x 1|)) := by
            rw [abs_mul, abs_mul, abs_mul, abs_of_pos zero_lt_two]; ring
        _ ≤ τ * (x 0 ^ 2 + x 1 ^ 2) := mul_le_mul hd12 h2xy (by positivity) hτ0.le
    have hexpand : x 0 * ((sdpSParam p q - sdpXi1 p q τ * sdpEigenval r₁ r₁ T -
          sdpGapGamma p q) * x 0 + sdpEta p q τ * sdpEigenval r₁ r₂ T * x 1) +
        x 1 * (sdpEta p q τ * sdpEigenval r₁ r₂ T * x 0 +
          (sdpSParam p q - sdpXi2 τ * sdpEigenval r₂ r₂ T - sdpGapGamma p q) * x 1) =
        (a₀ * x 0 ^ 2 + 2 * b₀ * x 0 * x 1 + d₀ * x 1 ^ 2) +
        ((-(q / p * τ * sdpEigenval r₁ r₁ T)) * x 0 ^ 2 +
          2 * (q / Real.sqrt (p * q) * τ * sdpEigenval r₁ r₂ T) * x 0 * x 1 +
          (-(τ * sdpEigenval r₂ r₂ T)) * x 1 ^ 2) -
        sdpGapGamma p q * (x 0 ^ 2 + x 1 ^ 2) := by
      dsimp only [a₀, b₀, d₀]; simp only [sdpXi1_def, sdpXi2_def, sdpEta_def]; ring
    have hτx : 2 * τ * (x 0 ^ 2 + x 1 ^ 2) ≤ sdpGapGamma p q * (x 0 ^ 2 + x 1 ^ 2) :=
      mul_le_mul_of_nonneg_right (by linarith only [hτ_γ])
        (add_nonneg (sq_nonneg (x 0)) (sq_nonneg (x 1)))
    have hτ_dist : 2 * τ * (x 0 ^ 2 + x 1 ^ 2) =
        τ * x 0 ^ 2 + τ * (x 0 ^ 2 + x 1 ^ 2) + τ * x 1 ^ 2 := by ring
    have hγ_dist : 2 * sdpGapGamma p q * (x 0 ^ 2 + x 1 ^ 2) =
        2 * (sdpGapGamma p q * (x 0 ^ 2 + x 1 ^ 2)) := by ring
    rw [hexpand]
    linarith only [hq0_bound, ht1, ht2, ht3, hτx, hτ_dist, hγ_dist]

private lemma sdpModeBlock_posSemidef {ι : Type*} {p q τ : ℝ}
    (hq : 0 < q) (hqp : q ≤ p) (hp : p < 1 / 2) (hτ0 : 0 < τ) (hτ : τ ≤ sdpTauMax p q)
    {r₁ r₂ : ι → ℝ} (hr₁ : ∀ ℓ, 0 < r₁ ℓ ∧ r₁ ℓ ≤ p) (hr₂ : ∀ ℓ, 0 < r₂ ℓ ∧ r₂ ℓ ≤ q)
    (T : Finset ι) : (sdpModeBlock p q τ r₁ r₂ T).PosSemidef := by
  have hp0 : 0 < p := hq.trans_le hqp
  have hq_half : q < 1 / 2 := hqp.trans_lt hp
  have hpq : 0 < p * q := mul_pos hp0 hq
  have hsqrt : 0 < Real.sqrt (p * q) := Real.sqrt_pos.mpr hpq
  have hsq_sqrt : Real.sqrt (p * q) ^ 2 = p * q := Real.sq_sqrt hpq.le
  have hr₁_Ioo : ∀ ℓ, r₁ ℓ ∈ Set.Ioo 0 1 := fun ℓ ↦ ⟨(hr₁ ℓ).1, by linarith [(hr₁ ℓ).2]⟩
  have hr₂_Ioo : ∀ ℓ, r₂ ℓ ∈ Set.Ioo 0 1 := fun ℓ ↦ ⟨(hr₂ ℓ).1, by linarith [(hr₂ ℓ).2]⟩
  have hτ_s : τ ≤ sdpSParam p q := hτ.trans (min_le_left _ _)
  by_cases hT0 : T.card = 0
  · obtain rfl := Finset.card_eq_zero.mp hT0
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
    · rw [Matrix.isHermitian_iff_isSymm]; ext i j; fin_cases i <;> fin_cases j <;>
        simp [sdpModeBlock_def]
    · simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Fin.isValue,
        sdpModeBlock_def, Matrix.of_apply, one_ne_zero, ↓reduceIte, sdpEigenval_empty, mul_one]
      have heq1 : sdpSParam p q - sdpXi1 p q τ = (q / p) * (sdpSParam p q - τ) := by
        rw [sdpSParam_def, sdpXi1_def]; field_simp [hp0.ne', hsqrt.ne']
        linear_combination (p - q) * hsq_sqrt
      have heq2 : sdpEta p q τ - 1 / 2 = -(q / Real.sqrt (p * q)) * (sdpSParam p q - τ) := by
        rw [sdpSParam_def, sdpEta_def]; field_simp [hsqrt.ne']; ring
      have heq3 : (q / Real.sqrt (p * q)) ^ 2 = q / p := by
        rw [div_pow, hsq_sqrt]; field_simp [hp0.ne', hq.ne']
      rw [heq1, heq2, sdpXi2_def]
      have hfac : x 0 * (q / p * (sdpSParam p q - τ) * x 0 +
            -(q / Real.sqrt (p * q)) * (sdpSParam p q - τ) * x 1) +
          x 1 * (-(q / Real.sqrt (p * q)) * (sdpSParam p q - τ) * x 0 +
            (sdpSParam p q - τ) * x 1) =
          (sdpSParam p q - τ) * (q / Real.sqrt (p * q) * x 0 - x 1) ^ 2 := by
        rw [← heq3]; ring
      rw [hfac]; exact mul_nonneg (sub_nonneg.mpr hτ_s) (sq_nonneg _)
  · by_cases hT1 : T.card = 1
    · have hTne : T ≠ ∅ := by intro h; subst h; simp at hT1
      set R₁ := p / (1 - p); set R₂ := q / (1 - q)
      have h1p : 0 < 1 - p := by linarith
      have h1q : 0 < 1 - q := by linarith
      obtain ⟨hR₁0, _, _⟩ := odds_bounds hp0 le_rfl hp
      obtain ⟨hR₂0, _, _⟩ := odds_bounds hq le_rfl hq_half
      obtain ⟨hu0, huR₁⟩ := sdpRho_bounds hr₁ hp T
      obtain ⟨hv0, hvR₂⟩ := sdpRho_bounds hr₂ hq_half T
      rw [hT1, pow_one] at huR₁ hvR₂
      set u := sdpRho r₁ T; set v := sdpRho r₂ T
      have hlam1 : sdpEigenval r₁ r₁ T = -u := by
        rw [sdpEigenval_self_eq_sign_mul_sdpRho hr₁_Ioo, hT1, pow_one, neg_one_mul]
      have hlam2 : sdpEigenval r₂ r₂ T = -v := by
        rw [sdpEigenval_self_eq_sign_mul_sdpRho hr₂_Ioo, hT1, pow_one, neg_one_mul]
      have hs : 0 < sdpSParam p q := by rw [sdpSParam_def]; positivity
      refine posSemidef_fin2_of_pos_det_nonneg (by simp [sdpModeBlock_def, hTne]) ?_ ?_
      · simp only [sdpModeBlock_def, Matrix.of_apply, Fin.isValue, one_ne_zero, ↓reduceIte,
          hlam2, sdpXi2_def]; nlinarith only [hs, hτ0, hv0]
      · simp only [sdpModeBlock_def, Matrix.of_apply, Fin.isValue, one_ne_zero, ↓reduceIte,
          hTne, sub_zero, hlam1, hlam2, sdpXi2_def]
        rw [mul_pow, sq_sdpEigenval_eq_mul_sdpRho hr₁_Ioo hr₂_Ioo]
        set s := sdpSParam p q; set ξ₁ := sdpXi1 p q τ; set η := sdpEta p q τ
        set H := Real.sqrt (p * q) * (1 - q) / 2 + q * τ
        have hH_pos : 0 < H := by positivity
        have h_sξR₁ : s + ξ₁ * R₁ = H / (1 - p) := by
          dsimp only [s, ξ₁, R₁, H]; rw [sdpSParam_def, sdpXi1_def]
          field_simp [hp0.ne', hsqrt.ne', h1p.ne']
          linear_combination (q - p) * hsq_sqrt
        have h_sτR₂ : s + τ * R₂ = H / (1 - q) := by
          dsimp only [s, R₂, H]; rw [sdpSParam_def]; field_simp [h1q.ne']
        have h_η : η = H / Real.sqrt (p * q) := by
          dsimp only [η, H]; rw [sdpEta_def]; field_simp [hsqrt.ne']; ring
        have h_c11 : (s + ξ₁ * R₁) * (s + τ * R₂) - η ^ 2 * (R₁ * R₂) = 0 := by
          rw [h_sξR₁, h_sτR₂, h_η, div_pow, hsq_sqrt]; dsimp only [R₁, R₂]
          field_simp [h1p.ne', h1q.ne', hp0.ne', hq.ne']; ring
        set α := u / R₁; set β := v / R₂
        have hα0 : 0 ≤ α := div_nonneg hu0.le hR₁0.le
        have hα1 : 0 ≤ 1 - α := sub_nonneg.mpr ((div_le_one hR₁0).mpr huR₁)
        have hβ0 : 0 ≤ β := div_nonneg hv0.le hR₂0.le
        have hβ1 : 0 ≤ 1 - β := sub_nonneg.mpr ((div_le_one hR₂0).mpr hvR₂)
        have hu_eq : u = α * R₁ := (div_mul_cancel₀ u hR₁0.ne').symm
        have hv_eq : v = β * R₂ := (div_mul_cancel₀ v hR₂0.ne').symm
        have hbilin : (s - ξ₁ * -u) * (s - τ * -v) - η ^ 2 * (u * v) =
            (1 - α) * (1 - β) * s ^ 2 + α * (1 - β) * ((s + ξ₁ * R₁) * s) +
              (1 - α) * β * (s * (s + τ * R₂)) +
              α * β * ((s + ξ₁ * R₁) * (s + τ * R₂) - η ^ 2 * (R₁ * R₂)) := by
          rw [hu_eq, hv_eq]; ring
        rw [hbilin, h_c11, mul_zero, add_zero, h_sξR₁, h_sτR₂]; positivity
    · have hsub := sdpModeBlock_gap_ge_two hq hqp hp hτ0 hτ hr₁ hr₂ (by omega : 2 ≤ T.card)
      have hTne : T ≠ ∅ := by intro h; subst h; simp at hT0
      refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
      · rw [Matrix.isHermitian_iff_isSymm]; ext i j; fin_cases i <;> fin_cases j <;>
          simp [sdpModeBlock_def, hTne]
      · have hg := hsub.dotProduct_mulVec_nonneg x
        rw [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
          dotProduct_sub, dotProduct_smul, smul_eq_mul] at hg
        rw [star_trivial]
        have hx_nn : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (x i)
        have hγx : 0 ≤ sdpGapGamma p q * (x ⬝ᵥ x) :=
          mul_nonneg (sdpGapGamma_pos hq hqp hp).le hx_nn
        linarith only [hg, hγx]

/-- Uniform positive semidefiniteness of `sdpBlockS` and uniform spectral gap $\gamma(p, q) > 0$
on all $2 \times 2$ mode blocks `sdpModeBlock` with $|T| \ge 2$. -/
theorem sdpBlockS_posSemidef_and_mode_gap {ι : Type*} [Fintype ι]
    {p q τ : ℝ} (hq : 0 < q) (hqp : q ≤ p) (hp : p < 1 / 2)
    (hτ0 : 0 < τ) (hτ : τ ≤ sdpTauMax p q)
    {r₁ r₂ : ι → ℝ} (hr₁ : ∀ ℓ, 0 < r₁ ℓ ∧ r₁ ℓ ≤ p) (hr₂ : ∀ ℓ, 0 < r₂ ℓ ∧ r₂ ℓ ≤ q) :
    (sdpBlockS p q τ r₁ r₂).PosSemidef ∧
      ∀ T : Finset ι, 2 ≤ T.card →
        (sdpModeBlock p q τ r₁ r₂ T -
          sdpGapGamma p q • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosSemidef := by
  have hr₁_Ioo : ∀ ℓ, r₁ ℓ ∈ Set.Ioo 0 1 := fun ℓ ↦ ⟨(hr₁ ℓ).1, by linarith [(hr₁ ℓ).2]⟩
  have hr₂_Ioo : ∀ ℓ, r₂ ℓ ∈ Set.Ioo 0 1 := fun ℓ ↦ ⟨(hr₂ ℓ).1, by linarith [(hr₂ ℓ).2, hqp]⟩
  refine ⟨Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (sdpBlockS_isHermitian p q τ hr₁_Ioo hr₂_Ioo) fun u ↦ ?_,
    fun _ hT2 ↦ sdpModeBlock_gap_ge_two hq hqp hp hτ0 hτ hr₁ hr₂ hT2⟩
  have hu_elim : u = Sum.elim (u ∘ Sum.inl) (u ∘ Sum.inr) := by ext x; cases x <;> rfl
  rw [star_trivial, hu_elim, dotProduct_sdpBlockS_mulVec p q τ hr₁_Ioo hr₂_Ioo]
  exact Finset.sum_nonneg fun T _ ↦ by
    simpa only [star_trivial] using
      (sdpModeBlock_posSemidef hq hqp hp hτ0 hτ hr₁ hr₂ T).dotProduct_mulVec_nonneg _

/-! ### Inhomogeneous $\mathbf{r}$-biased orthonormal Fourier analysis -/

section BiasedFourier
variable {ι : Type*} [Fintype ι]

/-- The $T$-th $\mathbf{r}$-biased orthonormal Fourier basis function $v_{\mathbf{r}}(T)$,
defined as column $T$ of `sdpV r`. -/
def fourierBasis (r : ι → ℝ) (T S : Finset ι) : ℝ := sdpV r S T

/-- Unfolding equation for `fourierBasis`. -/
theorem fourierBasis_def (r : ι → ℝ) (T : Finset ι) :
    fourierBasis r T = fun S ↦ sdpV r S T := by rfl

/-- Pointwise identification `fourierBasis r T S = sdpV r S T`. -/
theorem fourierBasis_eq_sdpV (r : ι → ℝ) (T S : Finset ι) : fourierBasis r T S = sdpV r S T := by
  rfl

/-- Explicit coordinate product formula for `fourierBasis r T S`. -/
theorem fourierBasis_eq_prod [DecidableEq ι] (r : ι → ℝ) (T S : Finset ι) :
    fourierBasis r T S =
      ∏ ℓ ∈ T, if ℓ ∈ S then -1 / coordSqrtOdds (r ℓ) else coordSqrtOdds (r ℓ) := by
  rw [fourierBasis_eq_sdpV, sdpV_def, tensorProdMat_apply]
  have h1 : (∏ ℓ : ι, coordV (r ℓ) (decide (ℓ ∈ S)) (decide (ℓ ∈ T))) =
      ∏ ℓ : ι, if ℓ ∈ T then
        (if ℓ ∈ S then -1 / coordSqrtOdds (r ℓ) else coordSqrtOdds (r ℓ)) else 1 :=
    Finset.prod_congr rfl fun ℓ _ ↦ by
      by_cases hT : ℓ ∈ T <;> by_cases hS : ℓ ∈ S <;> simp [hT, hS]
  rw [h1, Finset.prod_ite_mem, Finset.univ_inter]

/-- The empty Fourier character is identically $1$. -/
@[simp] theorem fourierBasis_empty (r : ι → ℝ) (S : Finset ι) : fourierBasis r ∅ S = 1 := by
  classical rw [fourierBasis_eq_prod, Finset.prod_empty]

/-- Pointwise evaluation of the singleton Fourier character $v_{\mathbf{r}}(\{i\})$, showing that
it depends only on membership of $i$ in $S$. -/
@[simp, grind =] theorem fourierBasis_singleton_apply [DecidableEq ι] (r : ι → ℝ) (i : ι)
    (S : Finset ι) :
    fourierBasis r {i} S = if i ∈ S then -1 / coordSqrtOdds (r i) else coordSqrtOdds (r i) := by
  rw [fourierBasis_eq_prod, Finset.prod_singleton]

/-- The singleton Fourier character $v_{\mathbf{r}}(\{i\})$ depends only on membership of $i$. -/
theorem fourierBasis_singleton_depends_only_on [DecidableEq ι] (r : ι → ℝ) (i : ι)
    (S : Finset ι) :
    fourierBasis r {i} S = if i ∈ S then -1 / coordSqrtOdds (r i) else coordSqrtOdds (r i) :=
  fourierBasis_singleton_apply r i S

/-- The $\mathbf{r}$-biased inner product
$\langle f, g \rangle_{\mu_{\mathbf{r}}} = \sum_{S} \mu_{\mathbf{r}}(\{S\}) f(S) g(S)$. -/
def biasedInner (r : ι → ℝ) (f g : Finset ι → ℝ) : ℝ :=
  ∑ S : Finset ι, biasedWeight r S * f S * g S

/-- Unfolding equation for `biasedInner`. -/
theorem biasedInner_def (r : ι → ℝ) (f g : Finset ι → ℝ) :
    biasedInner r f g = ∑ S : Finset ι, biasedWeight r S * f S * g S := by rfl

/-- Symmetry of `biasedInner`. -/
theorem biasedInner_comm (r : ι → ℝ) (f g : Finset ι → ℝ) :
    biasedInner r f g = biasedInner r g f :=
  Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Matrix-vector form
$\langle f, g \rangle_{\mu_{\mathbf{r}}} = f^{\mathsf T} \Delta_{\mathbf{r}} g$ of
`biasedInner`. -/
theorem biasedInner_eq_dotProduct (r : ι → ℝ) (f g : Finset ι → ℝ) :
    biasedInner r f g = f ⬝ᵥ (sdpDelta r *ᵥ g) := by
  classical
  rw [biasedInner_def, sdpDelta_eq_diagonal]
  simp only [dotProduct, Matrix.mulVec_diagonal]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- The $T$-th $\mathbf{r}$-biased Fourier coefficient
$\widehat{f}_{\mathbf{r}}(T) = \langle f, v_{\mathbf{r}}(T) \rangle_{\mu_{\mathbf{r}}}$. -/
def fourierCoeff (r : ι → ℝ) (f : Finset ι → ℝ) (T : Finset ι) : ℝ :=
  biasedInner r f (fourierBasis r T)

/-- Unfolding equation for `fourierCoeff`. -/
theorem fourierCoeff_def (r : ι → ℝ) (f : Finset ι → ℝ) (T : Finset ι) :
    fourierCoeff r f T = biasedInner r f (fourierBasis r T) := by rfl

/-- Vector identity
$\widehat{f}_{\mathbf{r}} = V_{\mathbf{r}}^{\mathsf T} \Delta_{\mathbf{r}} f$. -/
theorem fourierCoeff_eq_mulVec (r : ι → ℝ) (f : Finset ι → ℝ) :
    fourierCoeff r f = (sdpV r)ᵀ *ᵥ (sdpDelta r *ᵥ f) := by
  classical
  ext T; rw [fourierCoeff_def, biasedInner_def, sdpDelta_eq_diagonal, Matrix.mulVec, dotProduct]
  simp only [Matrix.transpose_apply, Matrix.mulVec_diagonal, fourierBasis_eq_sdpV]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Orthonormality of `{fourierBasis r T}` under `biasedInner r`. -/
theorem biasedInner_fourierBasis [DecidableEq ι] {r : ι → ℝ} (hr : ∀ ℓ, r ℓ ∈ Set.Ioo 0 1)
    (T U : Finset ι) :
    biasedInner r (fourierBasis r T) (fourierBasis r U) = if T = U then 1 else 0 := by
  have h := congr_fun (congr_fun (sdpV_transpose_mul_sdpDelta_mul_sdpV hr) T) U
  rw [Matrix.one_apply] at h
  rw [← h, biasedInner_def, sdpDelta_eq_diagonal, mul_assoc, Matrix.mul_apply]
  simp only [Matrix.transpose_apply, Matrix.diagonal_mul, fourierBasis_eq_sdpV]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Fourier inversion $f(S) = \sum_T \widehat{f}_{\mathbf{r}}(T) v_{\mathbf{r}}(T)(S)$. -/
theorem fourier_inversion {r : ι → ℝ} (hr : ∀ ℓ, r ℓ ∈ Set.Ioo 0 1) (f : Finset ι → ℝ)
    (S : Finset ι) :
    ∑ T : Finset ι, fourierCoeff r f T * fourierBasis r T S = f S := by
  classical
  have hvec : sdpV r *ᵥ fourierCoeff r f = f := by
    rw [fourierCoeff_eq_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, mul_assoc,
      sdpV_mul_transpose_mul_sdpDelta hr, Matrix.one_mulVec]
  rw [← congr_fun hvec S]
  simp only [Matrix.mulVec, dotProduct, fourierBasis_eq_sdpV]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- Parseval's identity for `biasedInner r`. -/
theorem parseval_biasedInner {r : ι → ℝ} (hr : ∀ ℓ, r ℓ ∈ Set.Ioo 0 1) (f g : Finset ι → ℝ) :
    biasedInner r f g = ∑ T : Finset ι, fourierCoeff r f T * fourierCoeff r g T := by
  classical
  have hinv : ∀ h : Finset ι → ℝ, sdpV r *ᵥ fourierCoeff r h = h := fun h ↦ by
    rw [fourierCoeff_eq_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, mul_assoc,
      sdpV_mul_transpose_mul_sdpDelta hr, Matrix.one_mulVec]
  conv_lhs => rw [biasedInner_eq_dotProduct, ← hinv f, ← hinv g]
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, ← Matrix.dotProduct_mulVec,
    Matrix.mulVec_mulVec, sdpV_transpose_mul_sdpDelta_mul_sdpV hr, Matrix.one_mulVec, dotProduct]

/-- Empty-set Fourier coefficient equals the $\mathbf{r}$-biased expectation. -/
theorem fourierCoeff_empty (r : ι → ℝ) (f : Finset ι → ℝ) :
    fourierCoeff r f ∅ = ∑ S : Finset ι, biasedWeight r S * f S := by
  simp [fourierCoeff_def, biasedInner_def]

/-- Linearity of `fourierCoeff` in sums. -/
theorem fourierCoeff_add (r : ι → ℝ) (f g : Finset ι → ℝ) (T : Finset ι) :
    fourierCoeff r (fun S ↦ f S + g S) T = fourierCoeff r f T + fourierCoeff r g T := by
  simp only [fourierCoeff_def, biasedInner_def, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Linearity of `fourierCoeff` in differences. -/
theorem fourierCoeff_sub (r : ι → ℝ) (f g : Finset ι → ℝ) (T : Finset ι) :
    fourierCoeff r (fun S ↦ f S - g S) T = fourierCoeff r f T - fourierCoeff r g T := by
  simp only [fourierCoeff_def, biasedInner_def, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Homogeneity of `fourierCoeff` under scalar multiplication. -/
theorem fourierCoeff_const_mul (r : ι → ℝ) (c : ℝ) (f : Finset ι → ℝ) (T : Finset ι) :
    fourierCoeff r (fun S ↦ c * f S) T = c * fourierCoeff r f T := by
  simp only [fourierCoeff_def, biasedInner_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Fourier coefficients of a constant function vanish on all nonempty modes. -/
theorem fourierCoeff_const [DecidableEq ι] {r : ι → ℝ} (hr : ∀ ℓ, r ℓ ∈ Set.Ioo 0 1) (c : ℝ)
    (T : Finset ι) :
    fourierCoeff r (fun _ ↦ c) T = if T = ∅ then c else 0 := by
  have hc : (fun _ : Finset ι ↦ c) = fun S ↦ c * fourierBasis r ∅ S := by funext _; simp
  rw [hc, fourierCoeff_const_mul, fourierCoeff_def, biasedInner_fourierBasis hr]
  by_cases hT : T = ∅ <;> simp [hT, eq_comm]

/-- Variance-Parseval identity $\sum_{T \neq \emptyset} \widehat{f}_{\mathbf{r}}(T)^2 =
\langle f, f \rangle_{\mu_{\mathbf{r}}} - \widehat{f}_{\mathbf{r}}(\emptyset)^2$. -/
theorem sum_fourierCoeff_sq_nonempty [DecidableEq ι] {r : ι → ℝ} (hr : ∀ ℓ, r ℓ ∈ Set.Ioo 0 1)
    (f : Finset ι → ℝ) :
    ∑ T ∈ Finset.univ.filter (· ≠ (∅ : Finset ι)), fourierCoeff r f T ^ 2 =
      biasedInner r f f - fourierCoeff r f ∅ ^ 2 := by
  have hp := parseval_biasedInner hr f f; simp_rw [← sq] at hp
  have herase : Finset.univ.filter (· ≠ (∅ : Finset ι)) = Finset.univ.erase ∅ := by ext; simp
  rw [herase]
  linarith [Finset.add_sum_erase Finset.univ (fun T ↦ fourierCoeff r f T ^ 2)
    (Finset.mem_univ (∅ : Finset ι))]

/-- Total Fourier weight of $f$ above degree one:
$W_{>1}^{\mu_{\mathbf{r}}}(f) = \sum_{|T| \ge 2} \widehat{f}_{\mathbf{r}}(T)^2$. -/
def fourierWeightGtOne (r : ι → ℝ) (f : Finset ι → ℝ) : ℝ :=
  ∑ T ∈ Finset.univ.filter (fun T : Finset ι ↦ 2 ≤ T.card), fourierCoeff r f T ^ 2

/-- Unfolding equation for `fourierWeightGtOne`. -/
theorem fourierWeightGtOne_def (r : ι → ℝ) (f : Finset ι → ℝ) :
    fourierWeightGtOne r f =
      ∑ T ∈ Finset.univ.filter (fun T : Finset ι ↦ 2 ≤ T.card), fourierCoeff r f T ^ 2 := by rfl

/-- Nonnegativity of `fourierWeightGtOne`. -/
theorem fourierWeightGtOne_nonneg (r : ι → ℝ) (f : Finset ι → ℝ) :
    0 ≤ fourierWeightGtOne r f :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Quadratic scaling of `fourierWeightGtOne` under scalar multiplication. -/
theorem fourierWeightGtOne_const_mul (r : ι → ℝ) (c : ℝ) (f : Finset ι → ℝ) :
    fourierWeightGtOne r (fun S ↦ c * f S) = c ^ 2 * fourierWeightGtOne r f := by
  simp only [fourierWeightGtOne_def, fourierCoeff_const_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Decomposition of nonconstant Fourier weight into singleton modes and `fourierWeightGtOne`. -/
theorem sum_fourierCoeff_singleton_sq_add_fourierWeightGtOne [DecidableEq ι] (r : ι → ℝ)
    (f : Finset ι → ℝ) :
    ∑ T ∈ Finset.univ.filter (· ≠ (∅ : Finset ι)), fourierCoeff r f T ^ 2 =
      (∑ i : ι, fourierCoeff r f {i} ^ 2) + fourierWeightGtOne r f := by
  have hpart : Finset.univ.filter (· ≠ (∅ : Finset ι)) =
      Finset.univ.filter (fun T : Finset ι ↦ T.card = 1) ∪
        Finset.univ.filter (fun T : Finset ι ↦ 2 ≤ T.card) := by
    ext T
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      ← Finset.card_pos, Finset.nonempty_iff_ne_empty.symm]; omega
  have hdisj : Disjoint (Finset.univ.filter (fun T : Finset ι ↦ T.card = 1))
      (Finset.univ.filter (fun T : Finset ι ↦ 2 ≤ T.card)) := by
    rw [Finset.disjoint_filter]; intro _ _ h1 h2; omega
  have himg : Finset.univ.filter (fun T : Finset ι ↦ T.card = 1) =
      Finset.univ.image (fun i : ι ↦ ({i} : Finset ι)) := by
    ext T; simp [Finset.card_eq_one, eq_comm]
  rw [hpart, Finset.sum_union hdisj, himg,
    Finset.sum_image fun _ _ _ _ h ↦ Finset.singleton_injective h, fourierWeightGtOne_def]

end BiasedFourier

/-! ### Higher-degree Fourier weight bound for cross-intersecting families -/

/-- Explicit higher-degree semidefinite constant
$C_{\mathrm{sd}}(p, q) = \sqrt{p q} / \gamma(p, q)$. -/
def sdpHighDegConst (p q : ℝ) : ℝ := Real.sqrt (p * q) / sdpGapGamma p q

/-- Unfolding equation for `sdpHighDegConst`. -/
theorem sdpHighDegConst_def (p q : ℝ) :
    sdpHighDegConst p q = Real.sqrt (p * q) / sdpGapGamma p q := by rfl

/-- Positivity of `sdpHighDegConst p q` for $0 < q \le p < 1/2$. -/
theorem sdpHighDegConst_pos {p q : ℝ} (hq : 0 < q) (hqp : q ≤ p) (hp : p < 1 / 2) :
    0 < sdpHighDegConst p q :=
  div_pos (Real.sqrt_pos.mpr (mul_pos (hq.trans_le hqp) hq)) (sdpGapGamma_pos hq hqp hp)

/-- Near-extremal cross-intersecting families have total Fourier weight above degree one at most
$C_{\mathrm{sd}}(p, q) \varepsilon$. -/
theorem fourierWeightGtOne_add_le_of_crossIntersecting {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p q ε : ℝ} (hq : 0 < q) (hqp : q ≤ p) (hp : p < 1 / 2)
    {r₁ r₂ : ι → ℝ} (hr₁ : ∀ ℓ, 0 < r₁ ℓ ∧ r₁ ℓ ≤ p) (hr₂ : ∀ ℓ, 0 < r₂ ℓ ∧ r₂ ℓ ≤ q)
    (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    {𝒜 ℬ : Set (Finset ι)} (hcross : Set.CrossIntersecting 𝒜 ℬ)
    (hmeas : (1 - ε) * (p * q) ≤ biasedMeasure r₁ 𝒜 * biasedMeasure r₂ ℬ) :
    fourierWeightGtOne r₁ (𝒜.indicator 1) + fourierWeightGtOne r₂ (ℬ.indicator 1) ≤
      sdpHighDegConst p q * ε := by
  have hp0 : 0 < p := hq.trans_le hqp
  have hq_half : q < 1 / 2 := hqp.trans_lt hp
  have hpq : 0 < p * q := mul_pos hp0 hq
  have hsqrt_pq : 0 < Real.sqrt (p * q) := Real.sqrt_pos.mpr hpq
  have hr₁_Icc : ∀ ℓ, r₁ ℓ ∈ Set.Icc 0 1 := fun ℓ ↦ ⟨(hr₁ ℓ).1.le, by linarith [(hr₁ ℓ).2]⟩
  have hr₂_Icc : ∀ ℓ, r₂ ℓ ∈ Set.Icc 0 1 := fun ℓ ↦ ⟨(hr₂ ℓ).1.le, by linarith [(hr₂ ℓ).2]⟩
  have hr₁_Ioo : ∀ ℓ, r₁ ℓ ∈ Set.Ioo 0 1 := fun ℓ ↦ ⟨(hr₁ ℓ).1, by linarith [(hr₁ ℓ).2]⟩
  have hr₂_Ioo : ∀ ℓ, r₂ ℓ ∈ Set.Ioo 0 1 := fun ℓ ↦ ⟨(hr₂ ℓ).1, by linarith [(hr₂ ℓ).2]⟩
  have hr₁_half : ∀ ℓ, r₁ ℓ ∈ Set.Ioo 0 (1 / 2) := fun ℓ ↦ ⟨(hr₁ ℓ).1, (hr₁ ℓ).2.trans_lt hp⟩
  have hr₂_half : ∀ ℓ, r₂ ℓ ∈ Set.Ioo 0 (1 / 2) := fun ℓ ↦ ⟨(hr₂ ℓ).1, (hr₂ ℓ).2.trans_lt hq_half⟩
  set x₁ : Finset ι → ℝ := 𝒜.indicator 1; set x₂ : Finset ι → ℝ := ℬ.indicator 1
  set a₁ := biasedMeasure r₁ 𝒜; set a₂ := biasedMeasure r₂ ℬ
  have ha₁_le : a₁ ≤ 1 := biasedMeasure_le_one hr₁_Icc 𝒜
  have ha₂_le : a₂ ≤ 1 := biasedMeasure_le_one hr₂_Icc ℬ
  have ha₁_nn : 0 ≤ a₁ := biasedMeasure_nonneg hr₁_Icc 𝒜
  have ha₂_nn : 0 ≤ a₂ := biasedMeasure_nonneg hr₂_Icc ℬ
  have ha₁₂_pos : 0 < a₁ * a₂ := lt_of_lt_of_le (mul_pos (sub_pos.mpr hε1) hpq) hmeas
  have ha₁_pos : 0 < a₁ := by nlinarith only [ha₁₂_pos, ha₂_nn]
  have ha₂_pos : 0 < a₂ := by nlinarith only [ha₁₂_pos, ha₁_nn]
  have hsa₁ : 0 < Real.sqrt a₁ := Real.sqrt_pos.mpr ha₁_pos
  have hsa₂ : 0 < Real.sqrt a₂ := Real.sqrt_pos.mpr ha₂_pos
  set u₁ : Finset ι → ℝ := (1 / Real.sqrt a₁) • x₁
  set u₂ : Finset ι → ℝ := (1 / Real.sqrt a₂) • x₂
  have hΔ_unit : ∀ {r : ι → ℝ} {𝒞 : Set (Finset ι)} (hpos : 0 < biasedMeasure r 𝒞),
      ((1 / Real.sqrt (biasedMeasure r 𝒞)) • (𝒞.indicator (1 : Finset ι → ℝ))) ⬝ᵥ
        (sdpDelta r *ᵥ ((1 / Real.sqrt (biasedMeasure r 𝒞)) • 𝒞.indicator 1)) = 1 := by
    intro r 𝒞 hpos; classical
    rw [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, sdpDelta_eq_diagonal]
    have hx : (𝒞.indicator (1 : Finset ι → ℝ)) ⬝ᵥ
        (Matrix.diagonal (biasedWeight r) *ᵥ 𝒞.indicator 1) = biasedMeasure r 𝒞 := by
      rw [biasedMeasure_def]; simp only [dotProduct, Matrix.mulVec_diagonal]
      exact Finset.sum_congr rfl fun S _ ↦ by by_cases hS : S ∈ 𝒞 <;> simp [hS]
    rw [hx]; simp only [smul_eq_mul]
    have hs : Real.sqrt (biasedMeasure r 𝒞) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    field_simp [hs]; exact (Real.sq_sqrt hpos.le).symm
  have hu₁_norm : u₁ ⬝ᵥ (sdpDelta r₁ *ᵥ u₁) = 1 := hΔ_unit ha₁_pos
  have hu₂_norm : u₂ ⬝ᵥ (sdpDelta r₂ *ᵥ u₂) = 1 := hΔ_unit ha₂_pos
  have hx12_zero : x₁ ⬝ᵥ ((sdpDelta r₁ * sdpA r₁ r₂) *ᵥ x₂) = 0 := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_eq_zero fun S _ ↦ Finset.sum_eq_zero fun T _ ↦ ?_
    by_cases hS : S ∈ 𝒜 <;> by_cases hT : T ∈ ℬ
    · rw [sdpDelta_mul_sdpA_eq_zero_of_not_disjoint r₁ r₂ (hcross hS hT)]; ring
    · simp [x₁, x₂, hS, hT]
    · simp [x₁, x₂, hS, hT]
    · simp [x₁, x₂, hS, hT]
  have hu12_zero : u₁ ⬝ᵥ ((sdpDelta r₁ * sdpA r₁ r₂) *ᵥ u₂) = 0 := by
    dsimp only [u₁, u₂]
    rw [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, hx12_zero, smul_zero, smul_zero]
  have hu21_zero : u₂ ⬝ᵥ ((sdpDelta r₂ * sdpA r₂ r₁) *ᵥ u₁) = 0 := by
    rw [← sdpDelta_mul_sdpA_transpose hr₁_Ioo hr₂_Ioo, Matrix.dotProduct_mulVec,
      Matrix.vecMul_transpose, dotProduct_comm, hu12_zero]
  have hxJ : x₁ ⬝ᵥ ((sdpDelta r₁ * allOnesMat * sdpDelta r₂) *ᵥ x₂) = a₁ * a₂ := by
    have hsum : ∀ (r : ι → ℝ) (𝒞 : Set (Finset ι)),
        ∑ S : Finset ι, biasedWeight r S * 𝒞.indicator (1 : Finset ι → ℝ) S =
          biasedMeasure r 𝒞 := fun r 𝒞 ↦ by
      classical rw [biasedMeasure_def]
      exact Finset.sum_congr rfl fun S _ ↦ by by_cases hS : S ∈ 𝒞 <;> simp [hS]
    rw [sdpDelta_eq_diagonal, sdpDelta_eq_diagonal]
    simp only [dotProduct, Matrix.mulVec, Matrix.diagonal_mul, Matrix.mul_diagonal,
      allOnesMat_apply, mul_one]
    calc ∑ S : Finset ι, x₁ S * ∑ T : Finset ι, biasedWeight r₁ S * biasedWeight r₂ T * x₂ T
        = (∑ S : Finset ι, biasedWeight r₁ S * x₁ S) *
            ∑ T : Finset ι, biasedWeight r₂ T * x₂ T := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun S _ ↦ ?_
          rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun T _ ↦ by ring
      _ = a₁ * a₂ := by rw [hsum r₁ 𝒜, hsum r₂ ℬ]
  have huJ12 : u₁ ⬝ᵥ ((sdpDelta r₁ * allOnesMat * sdpDelta r₂) *ᵥ u₂) = Real.sqrt (a₁ * a₂) := by
    dsimp only [u₁, u₂]; rw [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, hxJ]
    simp only [smul_eq_mul, Real.sqrt_mul ha₁_pos.le]; field_simp [hsa₁.ne', hsa₂.ne']
    rw [Real.sq_sqrt ha₁_pos.le, Real.sq_sqrt ha₂_pos.le]; ring
  have huJ21 : u₂ ⬝ᵥ ((sdpDelta r₂ * allOnesMat * sdpDelta r₁) *ᵥ u₁) = Real.sqrt (a₁ * a₂) := by
    have htr : (sdpDelta r₁ * allOnesMat * sdpDelta r₂)ᵀ =
        sdpDelta r₂ * allOnesMat * sdpDelta r₁ := by
      rw [Matrix.transpose_mul, Matrix.transpose_mul, sdpDelta_transpose, sdpDelta_transpose,
        allOnesMat_transpose, mul_assoc]
    rw [← htr, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm, huJ12]
  set τ := sdpTauMax p q
  have hτ_pos : 0 < τ := sdpTauMax_pos hq hqp hp
  obtain ⟨_, hmode_gap⟩ := sdpBlockS_posSemidef_and_mode_gap hq hqp hp hτ_pos le_rfl hr₁ hr₂
  set u := Sum.elim u₁ u₂
  have hSZ_sum : u ⬝ᵥ (sdpBlockS p q τ r₁ r₂ *ᵥ u) + u ⬝ᵥ (sdpBlockZ p q τ r₁ r₂ *ᵥ u) =
      Real.sqrt (p * q) - Real.sqrt (a₁ * a₂) := by
    dsimp only [u]; rw [sdpBlockS_def, sdpBlockZ_def, Matrix.fromBlocks_mulVec,
      Matrix.fromBlocks_mulVec, Matrix.dotProduct_block, Matrix.dotProduct_block]
    simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.zero_mulVec, add_zero, zero_add,
      Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_sub, dotProduct_smul,
      smul_eq_mul, hu₁_norm, hu₂_norm, hu12_zero, hu21_zero, huJ12, huJ21, sdpSParam_def]; ring
  have hZ_nn : 0 ≤ u ⬝ᵥ (sdpBlockZ p q τ r₁ r₂ *ᵥ u) := by
    dsimp only [u]; rw [sdpBlockZ_def, Matrix.fromBlocks_mulVec, Matrix.dotProduct_block]
    simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.zero_mulVec, add_zero, zero_add,
      Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    have hξ₁_nn : 0 ≤ sdpXi1 p q τ := by
      rw [sdpXi1_def]; have : 0 ≤ p - q := sub_nonneg.mpr hqp; positivity
    have hq_nn : ∀ {r : ι → ℝ} (_ : ∀ ℓ, r ℓ ∈ Set.Ioo 0 (1 / 2)) {v : Finset ι → ℝ}
        (_ : ∀ S, 0 ≤ v S), 0 ≤ v ⬝ᵥ ((sdpDelta r * sdpA r r) *ᵥ v) := fun {r} hr {v} hv ↦ by
      simp only [dotProduct, Matrix.mulVec]
      exact Finset.sum_nonneg fun S _ ↦ mul_nonneg (hv S) (Finset.sum_nonneg fun T _ ↦
        mul_nonneg (sdpDelta_mul_sdpA_self_nonneg hr S T) (hv T))
    have hu₁_nn : ∀ S, 0 ≤ u₁ S := fun S ↦ mul_nonneg (by positivity)
      (Set.indicator_apply_nonneg fun _ ↦ zero_le_one)
    have hu₂_nn : ∀ S, 0 ≤ u₂ S := fun S ↦ mul_nonneg (by positivity)
      (Set.indicator_apply_nonneg fun _ ↦ zero_le_one)
    exact add_nonneg (mul_nonneg hξ₁_nn (hq_nn hr₁_half hu₁_nn))
      (mul_nonneg hτ_pos.le (hq_nn hr₂_half hu₂_nn))
  have hSu_upper : u ⬝ᵥ (sdpBlockS p q τ r₁ r₂ *ᵥ u) ≤ Real.sqrt (p * q) * ε := by
    have h1ε : 0 ≤ 1 - ε := by linarith only [hε1]
    have hsqrt_le : Real.sqrt (1 - ε) * Real.sqrt (p * q) ≤ Real.sqrt (a₁ * a₂) := by
      rw [← Real.sqrt_mul h1ε]; exact Real.sqrt_le_sqrt hmeas
    have h1_sub_sqrt : 1 - Real.sqrt (1 - ε) ≤ ε := by
      have hle := Real.sqrt_le_sqrt (by nlinarith only [hε0, h1ε] : (1 - ε) ^ 2 ≤ 1 - ε)
      rw [Real.sqrt_sq h1ε] at hle; linarith only [hle]
    have hdiff : Real.sqrt (p * q) - Real.sqrt (a₁ * a₂) ≤ Real.sqrt (p * q) * ε := by
      calc Real.sqrt (p * q) - Real.sqrt (a₁ * a₂)
          ≤ Real.sqrt (p * q) * (1 - Real.sqrt (1 - ε)) := by
            linear_combination (norm := linarith only [hsqrt_le])
        _ ≤ Real.sqrt (p * q) * ε := mul_le_mul_of_nonneg_left h1_sub_sqrt hsqrt_pq.le
    linarith only [hSZ_sum, hZ_nn, hdiff]
  set γ := sdpGapGamma p q
  have hγ_pos : 0 < γ := sdpGapGamma_pos hq hqp hp
  set θ₁ := fourierCoeff r₁ u₁; set θ₂ := fourierCoeff r₂ u₂
  have hcongr : u ⬝ᵥ (sdpBlockS p q τ r₁ r₂ *ᵥ u) =
      ∑ T : Finset ι, ![θ₁ T, θ₂ T] ⬝ᵥ (sdpModeBlock p q τ r₁ r₂ T *ᵥ ![θ₁ T, θ₂ T]) := by
    rw [dotProduct_sdpBlockS_mulVec p q τ hr₁_Ioo hr₂_Ioo u₁ u₂]
    simp only [θ₁, θ₂, fourierCoeff_eq_mulVec]
  have hSu_lower : γ * (fourierWeightGtOne r₁ u₁ + fourierWeightGtOne r₂ u₂) ≤
      u ⬝ᵥ (sdpBlockS p q τ r₁ r₂ *ᵥ u) := by
    rw [hcongr, fourierWeightGtOne_def, fourierWeightGtOne_def, ← Finset.sum_add_distrib,
      Finset.mul_sum]
    refine (Finset.sum_le_sum fun T hT ↦ ?_).trans (Finset.sum_le_univ_sum_of_nonneg fun T ↦ by
      simpa only [star_trivial] using
        (sdpModeBlock_posSemidef hq hqp hp hτ_pos le_rfl hr₁ hr₂ T).dotProduct_mulVec_nonneg _)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT
    have hg := (hmode_gap T hT).dotProduct_mulVec_nonneg ![θ₁ T, θ₂ T]
    have hdot : ![θ₁ T, θ₂ T] ⬝ᵥ ![θ₁ T, θ₂ T] =
        fourierCoeff r₁ u₁ T ^ 2 + fourierCoeff r₂ u₂ T ^ 2 := by
      simp [dotProduct, Fin.sum_univ_two, θ₁, θ₂, sq]
    rw [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_sub, dotProduct_smul, smul_eq_mul, hdot] at hg
    linarith only [hg]
  have hx₁_eq : x₁ = fun S ↦ Real.sqrt a₁ * u₁ S := by
    funext S; dsimp only [u₁, Pi.smul_apply, smul_eq_mul]; field_simp [hsa₁.ne']
  have hx₂_eq : x₂ = fun S ↦ Real.sqrt a₂ * u₂ S := by
    funext S; dsimp only [u₂, Pi.smul_apply, smul_eq_mul]; field_simp [hsa₂.ne']
  have hw₁_le : fourierWeightGtOne r₁ x₁ ≤ fourierWeightGtOne r₁ u₁ := by
    rw [hx₁_eq, fourierWeightGtOne_const_mul, Real.sq_sqrt ha₁_pos.le]
    exact mul_le_of_le_one_left (fourierWeightGtOne_nonneg r₁ u₁) ha₁_le
  have hw₂_le : fourierWeightGtOne r₂ x₂ ≤ fourierWeightGtOne r₂ u₂ := by
    rw [hx₂_eq, fourierWeightGtOne_const_mul, Real.sq_sqrt ha₂_pos.le]
    exact mul_le_of_le_one_left (fourierWeightGtOne_nonneg r₂ u₂) ha₂_le
  rw [sdpHighDegConst_def, div_mul_eq_mul_div, le_div_iff₀ hγ_pos]
  have hw_sum := mul_le_mul_of_nonneg_left (add_le_add hw₁_le hw₂_le) hγ_pos.le
  linarith only [hw_sum, hSu_lower, hSu_upper]

end Papers.arxiv_2607_26871
