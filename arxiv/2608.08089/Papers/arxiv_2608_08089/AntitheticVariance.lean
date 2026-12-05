module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Srijan Chattopadhyay, Sifan Liu, and Snigdha Panigrahi, "On the optimality of antithetic
randomization for cross-validation", arXiv:2608.08089 (2026-08-08),
https://arxiv.org/abs/2608.08089. Original paper copyright (c) 2026 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5;
see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2608_08089.AntitheticSchemes
public import Papers.arxiv_2608_08089.SmoothNecessity

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Independence.Integration
import Papers.arxiv_2608_08089.AsymptoticTools
import Papers.arxiv_2608_08089.GaussianHalfSpace
import TauCeti.Probability.Independence.CondExp

/-!
# Small-Noise Variance Decomposition for Matrix Antithetic Randomization

Exact small-`α` variance decomposition for randomized normal-means cross-validation under
matrix-based antithetic randomization schemes, proved under standard Lean axioms:

1. **Symmetrized Jacobian and off-diagonal Gram deviation**: definitions and algebraic/analytic
   properties of `symmJacobian` (`H_g(y) = (Dg(y) + Dg(y)ᵀ) / 2`) and `antitheticCrossDev`
   (`D_{jk} = M^j (M^k)ᵀ + (K - 1)⁻¹ I_n`), including Frobenius norm contraction
   `frobeniusSq (symmJacobian Dg y) ≤ frobeniusSq (Dg y)` and quadratic-form invariance.
2. **Co-isometry bounds and off-diagonal cross-product moments**: entrywise boundedness of
   co-isometric matrices and their cross-products, exact off-diagonal expectation
   `𝔼[M^j (M^k)ᵀ] = -(K - 1)⁻¹ I_n` for `j ≠ k` from sum-zero and exchangeability, and centering
   `𝔼[antitheticCrossDev M j k] = 0`.
3. **Fixed-matrix quadratic-form variance**: exact unconditional variance formula
   `variance_quadForm_antitheticOmega` for `(2 / K) ∑ k, (ω^k)ᵀ H ω^k` with deterministic
   symmetric `H`.
4. **Asymptotic reducible variance decomposition**: exact `α → 0⁺` limit
   `tendsto_reducibleVariance_matrixAntithetic` of `𝔼[Var[CV_α | Y]]` and the functional
   `reducibleVarianceLimit` with specializations to vanishing off-diagonal deviation and the
   jointly normal centering construction.

## Main declarations

- `symmJacobian`, `symmJacobian_def`, `symmJacobian_apply`, `isSymm_symmJacobian`,
  `measurable_symmJacobian`, `frobeniusSq_symmJacobian_le`, `dotProduct_symmJacobian_mulVec`.
- `antitheticCrossDev`, `antitheticCrossDev_def`, `antitheticCrossDev_apply`,
  `measurable_antitheticCrossDev`, `antitheticCrossDev_jointNormalM`,
  `trace_smul_one_mul_mul_transpose`.
- `norm_entry_le_one_of_coisometry`, `abs_mul_transpose_entry_le_one`,
  `integral_mul_transpose_eq_of_ne`, `integral_antitheticCrossDev_eq_zero`.
- `variance_quadForm_antitheticOmega`.
- `integrable_frobeniusSq_deriv_comp`, `integrable_frobeniusSq_symmJacobian_comp`,
  `integral_condVar_smoothRegularLimit_matrixAntithetic`,
  `tendsto_reducibleVariance_matrixAntithetic`, `reducibleVarianceLimit`,
  `reducibleVarianceLimit_def`, `reducibleVarianceLimit_apply`,
  `reducibleVarianceLimit_of_rho_eq`, `reducibleVarianceLimit_matrixAntithetic`,
  `reducibleVarianceLimit_eq_of_antitheticCrossDev_ae_zero`,
  `reducibleVarianceLimit_le_of_antitheticCrossDev_ae_zero`,
  `reducibleVarianceLimit_jointNormal`.

## Source correspondence

- `main.tex` (`arXiv:2608.08089`), Appendix A.4:
  - Lemma A.2 (, lines 941–1159): `symmJacobian`,
    `antitheticCrossDev`, `integral_mul_transpose_eq_of_ne`, `integral_antitheticCrossDev_eq_zero`,
    `variance_quadForm_antitheticOmega`, `tendsto_reducibleVariance_matrixAntithetic`,
    `reducibleVarianceLimit_matrixAntithetic`;
  - Lines 1162–1195 and 1239–1266: `reducibleVarianceLimit`, `frobeniusSq_symmJacobian_le`,
    `reducibleVarianceLimit_eq_of_antitheticCrossDev_ae_zero`,
    `reducibleVarianceLimit_le_of_antitheticCrossDev_ae_zero`,
    `reducibleVarianceLimit_jointNormal`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Real
open scoped ENNReal InnerProductSpace Matrix MeasureTheory NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2608_08089

/-! ### 1. Symmetrized Jacobian and Off-Diagonal Deviation Matrix -/

section SymmJacobianAndCrossDev

/-- Symmetrized Jacobian matrix `H_g(y) = 2⁻¹ • (Dg(y) + Dg(y)ᵀ)`. -/
def symmJacobian {n : ℕ}
    (Dg : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  (2⁻¹ : ℝ) • (Dg y + (Dg y)ᵀ)

/-- Unfolding lemma for `symmJacobian`. -/
theorem symmJacobian_def {n : ℕ}
    (Dg : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ) :
    symmJacobian Dg = fun y ↦ (2⁻¹ : ℝ) • (Dg y + (Dg y)ᵀ) := by
  rfl

/-- Pointwise evaluation of `symmJacobian`. -/
@[simp, grind =]
theorem symmJacobian_apply {n : ℕ}
    (Dg : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    symmJacobian Dg y = (2⁻¹ : ℝ) • (Dg y + (Dg y)ᵀ) := by
  rfl

/-- `symmJacobian Dg y` is symmetric for every `y`. -/
theorem isSymm_symmJacobian {n : ℕ}
    (Dg : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    (symmJacobian Dg y).IsSymm := by
  rw [Matrix.IsSymm, symmJacobian_apply, Matrix.transpose_smul, Matrix.transpose_add,
    Matrix.transpose_transpose, add_comm]

/-- Measurability of `symmJacobian Dg`. -/
@[fun_prop]
theorem measurable_symmJacobian {n : ℕ}
    {Dg : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ} (hDg : Measurable Dg) :
    Measurable (symmJacobian Dg) := by
  refine Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦ ?_
  have hij : Measurable fun y ↦ Dg y i j :=
    (measurable_pi_apply j).comp ((measurable_pi_apply i).comp hDg)
  have hji : Measurable fun y ↦ Dg y j i :=
    (measurable_pi_apply i).comp ((measurable_pi_apply j).comp hDg)
  simp only [symmJacobian_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply,
    smul_eq_mul]
  fun_prop

/-- Symmetrizing a matrix does not increase its squared Frobenius norm:
`frobeniusSq (symmJacobian Dg y) ≤ frobeniusSq (Dg y)`. -/
theorem frobeniusSq_symmJacobian_le {n : ℕ}
    (Dg : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    frobeniusSq (symmJacobian Dg y) ≤ frobeniusSq (Dg y) := by
  rw [frobeniusSq_def, frobeniusSq_def]
  have hpt (i j : Fin n) :
      (symmJacobian Dg y i j) ^ 2 ≤ 2⁻¹ * (Dg y i j ^ 2 + Dg y j i ^ 2) := by
    simp only [symmJacobian_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply,
      smul_eq_mul]
    nlinarith [sq_nonneg (Dg y i j - Dg y j i)]
  have hle :
      ∑ i : Fin n, ∑ j : Fin n, (symmJacobian Dg y i j) ^ 2 ≤
        ∑ i : Fin n, ∑ j : Fin n, 2⁻¹ * (Dg y i j ^ 2 + Dg y j i ^ 2) :=
    Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hpt i j
  refine hle.trans_eq ?_
  simp_rw [← Finset.mul_sum, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j : Fin n ↦ Dg y j i ^ 2)]
  ring

/-- Quadratic forms of `symmJacobian Dg y` agree with those of `Dg y`. -/
theorem dotProduct_symmJacobian_mulVec {n : ℕ}
    (Dg : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (v : Fin n → ℝ) :
    v ⬝ᵥ symmJacobian Dg y *ᵥ v = v ⬝ᵥ Dg y *ᵥ v := by
  have htr : v ⬝ᵥ (Dg y)ᵀ *ᵥ v = v ⬝ᵥ Dg y *ᵥ v := by
    simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [symmJacobian_apply, Matrix.smul_mulVec, Matrix.add_mulVec, dotProduct_smul,
    dotProduct_add, htr, smul_eq_mul]
  ring

/-- Off-diagonal cross-product deviation matrix
`D_{jk}(x) = M j x * (M k x)ᵀ + (1 / (K - 1)) • 1`. -/
def antitheticCrossDev {Ω : Type*} {n d K : ℕ}
    (M : Fin K → Ω → Matrix (Fin n) (Fin d) ℝ)
    (j k : Fin K) (x : Ω) : Matrix (Fin n) (Fin n) ℝ :=
  M j x * (M k x)ᵀ + (1 / ((K : ℝ) - 1)) • (1 : Matrix (Fin n) (Fin n) ℝ)

/-- Unfolding lemma for `antitheticCrossDev`. -/
theorem antitheticCrossDev_def {Ω : Type*} {n d K : ℕ}
    (M : Fin K → Ω → Matrix (Fin n) (Fin d) ℝ) (j k : Fin K) :
    antitheticCrossDev M j k =
      fun x ↦ M j x * (M k x)ᵀ + (1 / ((K : ℝ) - 1)) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  rfl

/-- Pointwise evaluation of `antitheticCrossDev`. -/
@[simp, grind =]
theorem antitheticCrossDev_apply {Ω : Type*} {n d K : ℕ}
    (M : Fin K → Ω → Matrix (Fin n) (Fin d) ℝ) (j k : Fin K) (x : Ω) :
    antitheticCrossDev M j k x =
      M j x * (M k x)ᵀ + (1 / ((K : ℝ) - 1)) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  rfl

private lemma measurable_matrix_mul_transpose {α : Type*} [MeasurableSpace α] {n d : ℕ}
    {A B : α → Matrix (Fin n) (Fin d) ℝ} (hA : Measurable A) (hB : Measurable B) :
    Measurable fun x ↦ A x * (B x)ᵀ := by
  refine Measurable.of_eval fun i ↦ Measurable.of_eval fun i' ↦ ?_
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  refine Finset.measurable_sum Finset.univ fun r _ ↦ ?_
  exact (((measurable_pi_apply r).comp ((measurable_pi_apply i).comp hA))).mul
    (((measurable_pi_apply r).comp ((measurable_pi_apply i').comp hB)))

/-- Measurability of `antitheticCrossDev M j k`. -/
@[fun_prop]
theorem measurable_antitheticCrossDev {Ω : Type*} [MeasurableSpace Ω] {n d K : ℕ}
    {M : Fin K → Ω → Matrix (Fin n) (Fin d) ℝ} {j k : Fin K}
    (hMj : Measurable (M j)) (hMk : Measurable (M k)) :
    Measurable (antitheticCrossDev M j k) := by
  refine Measurable.of_eval fun i ↦ Measurable.of_eval fun i' ↦ ?_
  have hprod := measurable_matrix_mul_transpose hMj hMk
  have hentry : Measurable fun x ↦ (M j x * (M k x)ᵀ) i i' :=
    (measurable_pi_apply i').comp ((measurable_pi_apply i).comp hprod)
  simp only [antitheticCrossDev_apply, Matrix.add_apply]
  exact hentry.add_const _

/-- For the jointly normal centering scheme `jointNormalM`, the off-diagonal cross-product
deviation vanishes identically whenever `j ≠ k`. -/
theorem antitheticCrossDev_jointNormalM {n K : ℕ} (hK : 2 ≤ K) {j k : Fin K} (hjk : j ≠ k)
    (x : JointNormalSpace n K) :
    antitheticCrossDev (jointNormalM n K) j k x = 0 := by
  rw [antitheticCrossDev_apply, jointNormalM_mul_transpose_eq hK hjk x, neg_smul, neg_add_cancel]

/-- For any scalar multiple `c • 1` of the identity matrix and any `n × n` matrix `D`,
`((c • 1) * D * (c • 1) * Dᵀ).trace = c ^ 2 * frobeniusSq D`. -/
theorem trace_smul_one_mul_mul_transpose {n : ℕ} (c : ℝ) (D : Matrix (Fin n) (Fin n) ℝ) :
    ((c • (1 : Matrix (Fin n) (Fin n) ℝ)) * D *
      (c • (1 : Matrix (Fin n) (Fin n) ℝ)) * Dᵀ).trace = c ^ 2 * frobeniusSq D := by
  have htr : (D * Dᵀ).trace = frobeniusSq D := by
    rw [frobeniusSq_def]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, sq]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_smul,
    Matrix.trace_smul, htr, smul_eq_mul, sq]

end SymmJacobianAndCrossDev

/-! ### 2. Co-Isometry Entry Bounds and Off-Diagonal Expectations -/

section CrossProductMoments

/-- Every entry of a co-isometry `A * Aᵀ = 1` has absolute value at most `1`. -/
theorem norm_entry_le_one_of_coisometry {n d : ℕ} {A : Matrix (Fin n) (Fin d) ℝ}
    (hA : A * Aᵀ = 1) (i : Fin n) (r : Fin d) :
    |A i r| ≤ 1 := by
  have hdiag : ∑ s : Fin d, A i s ^ 2 = 1 := by
    have h1 := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M i i) hA
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq, sq] using h1
  have hle : A i r ^ 2 ≤ 1 := by
    rw [← hdiag]
    exact Finset.single_le_sum (fun s _ ↦ sq_nonneg (A i s)) (Finset.mem_univ r)
  exact abs_le_one_iff_mul_self_le_one.mpr (by simpa only [sq] using hle)

/-- For co-isometries `A * Aᵀ = 1` and `B * Bᵀ = 1`, every entry of `A * Bᵀ` has absolute value at
most `1`. -/
theorem abs_mul_transpose_entry_le_one {n d : ℕ} {A B : Matrix (Fin n) (Fin d) ℝ}
    (hA : A * Aᵀ = 1) (hB : B * Bᵀ = 1) (i i' : Fin n) :
    |(A * Bᵀ) i i'| ≤ 1 := by
  have hA_diag : ∑ r : Fin d, A i r ^ 2 = 1 := by
    have h1 := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M i i) hA
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq, sq] using h1
  have hB_diag : ∑ r : Fin d, B i' r ^ 2 = 1 := by
    have h1 := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M i' i') hB
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq, sq] using h1
  have hcs : ((A * Bᵀ) i i') ^ 2 ≤ 1 := by
    rw [Matrix.mul_apply]
    simp only [Matrix.transpose_apply]
    calc (∑ r : Fin d, A i r * B i' r) ^ 2
        ≤ (∑ r : Fin d, A i r ^ 2) * ∑ r : Fin d, B i' r ^ 2 :=
          Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun r ↦ A i r) (fun r ↦ B i' r)
      _ = 1 := by rw [hA_diag, hB_diag, mul_one]
  exact abs_le_one_iff_mul_self_le_one.mpr (by simpa only [sq] using hcs)

private lemma abs_antitheticCrossDev_entry_le_two {Ω : Type*} {n d K : ℕ} (hK : 2 ≤ K)
    {M : Fin K → Ω → Matrix (Fin n) (Fin d) ℝ}
    (hco : ∀ k : Fin K, ∀ x : Ω, M k x * (M k x)ᵀ = 1)
    (j k : Fin K) (x : Ω) (i i' : Fin n) :
    |antitheticCrossDev M j k x i i'| ≤ 2 := by
  have hK1 : 1 ≤ (K : ℝ) - 1 := by
    have hk : (2 : ℝ) ≤ K := by exact_mod_cast hK
    linarith
  have hinv_le : 1 / ((K : ℝ) - 1) ≤ 1 := div_le_one_of_le₀ hK1 (by linarith)
  have hinv_nn : 0 ≤ 1 / ((K : ℝ) - 1) := div_nonneg zero_le_one (by linarith)
  have h1 : |(M j x * (M k x)ᵀ) i i'| ≤ 1 :=
    abs_mul_transpose_entry_le_one (hco j x) (hco k x) i i'
  have h2 : |((1 / ((K : ℝ) - 1)) • (1 : Matrix (Fin n) (Fin n) ℝ)) i i'| ≤ 1 := by
    rw [Matrix.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hinv_nn]
    by_cases hii' : i = i'
    · subst hii'
      simpa using hinv_le
    · simp [Matrix.one_apply_ne hii']
  rw [antitheticCrossDev_apply, Matrix.add_apply]
  exact (abs_add_le _ _).trans (by linarith)

private lemma integral_pair_eq_of_ne
    {Ω : Type*} [MeasurableSpace Ω] {n d K : ℕ}
    {P : Measure Ω} {Y : Ω → EuclideanSpace ℝ (Fin n)}
    {Z : Ω → EuclideanSpace ℝ (Fin d)}
    {M : Fin K → Ω → Matrix (Fin n) (Fin d) ℝ} {σ : ℝ}
    (hM : IsMatrixAntitheticScheme P Y Z M σ)
    {j k j' k' : Fin K} (hjk : j ≠ k) (hjk' : j' ≠ k')
    {Φ : Matrix (Fin n) (Fin d) ℝ × Matrix (Fin n) (Fin d) ℝ → ℝ}
    (hΦ : Measurable Φ) :
    ∫ x, Φ (M j x, M k x) ∂P = ∫ x, Φ (M j' x, M k' x) ∂P := by
  let idx₁ : Fin 2 → Fin K := fun t ↦ if t = 0 then j else k
  let idx₂ : Fin 2 → Fin K := fun t ↦ if t = 0 then j' else k'
  have hinj₁ : Function.Injective idx₁ := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [idx₁]
  have hinj₂ : Function.Injective idx₂ := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [idx₂]
  have hlaw := hM.exchangeable_M.blockLaw_eq idx₁ idx₂ hinj₁ hinj₂
  rw [TauCeti.Probability.blockLaw_def, TauCeti.Probability.blockLaw_def] at hlaw
  let ψ : (Fin 2 → Matrix (Fin n) (Fin d) ℝ) → ℝ := fun p ↦ Φ (p 0, p 1)
  have hψ : Measurable ψ := hΦ.comp ((measurable_pi_apply 0).prodMk (measurable_pi_apply 1))
  have hm₁ : Measurable (fun x (t : Fin 2) ↦ M (idx₁ t) x) :=
    Measurable.of_eval fun t ↦ hM.measurable_M (idx₁ t)
  have hm₂ : Measurable (fun x (t : Fin 2) ↦ M (idx₂ t) x) :=
    Measurable.of_eval fun t ↦ hM.measurable_M (idx₂ t)
  calc ∫ x, Φ (M j x, M k x) ∂P
      = ∫ x, ψ (fun t ↦ M (idx₁ t) x) ∂P := rfl
    _ = ∫ p, ψ p ∂(P.map (fun x (t : Fin 2) ↦ M (idx₁ t) x)) :=
          (integral_map hm₁.aemeasurable hψ.aestronglyMeasurable).symm
    _ = ∫ p, ψ p ∂(P.map (fun x (t : Fin 2) ↦ M (idx₂ t) x)) := by rw [hlaw]
    _ = ∫ x, ψ (fun t ↦ M (idx₂ t) x) ∂P :=
          integral_map hm₂.aemeasurable hψ.aestronglyMeasurable
    _ = ∫ x, Φ (M j' x, M k' x) ∂P := rfl

/-- Off-diagonal cross-product expectation under a matrix antithetic scheme:
for `j ≠ k`, `𝔼[(M j * (M k)ᵀ) i i'] = -(1 / (K - 1))` on the diagonal and `0` off-diagonal. -/
theorem integral_mul_transpose_eq_of_ne
    {Ω : Type*} [MeasurableSpace Ω] {n d K : ℕ}
    {P : Measure Ω} {Y : Ω → EuclideanSpace ℝ (Fin n)}
    {Z : Ω → EuclideanSpace ℝ (Fin d)}
    {M : Fin K → Ω → Matrix (Fin n) (Fin d) ℝ} {σ : ℝ}
    (hM : IsMatrixAntitheticScheme P Y Z M σ)
    {j k : Fin K} (hjk : j ≠ k) (i i' : Fin n) :
    ∫ x, (M j x * (M k x)ᵀ) i i' ∂P =
      if i = i' then -(1 / ((K : ℝ) - 1)) else 0 := by
  have := hM.law_Z.isProbabilityMeasure
  have hK1_pos : 0 < (K : ℝ) - 1 := by
    have hk : (2 : ℝ) ≤ K := by exact_mod_cast hM.two_le_folds
    linarith
  have hint (l : Fin K) : Integrable (fun x ↦ (M j x * (M l x)ᵀ) i i') P := by
    have hm : Measurable (fun x ↦ (M j x * (M l x)ᵀ) i i') :=
      (measurable_pi_apply i').comp
        ((measurable_pi_apply i).comp
          (measurable_matrix_mul_transpose (hM.measurable_M j) (hM.measurable_M l)))
    refine (integrable_const (1 : ℝ)).mono' hm.aestronglyMeasurable (.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs]
    exact abs_mul_transpose_entry_le_one (hM.coisometry j x) (hM.coisometry l x) i i'
  have hsum_pt (x : Ω) :
      ∑ l ∈ Finset.univ.erase j, (M j x * (M l x)ᵀ) i i' =
        if i = i' then (-1 : ℝ) else 0 := by
    have herase : ∑ l ∈ Finset.univ.erase j, M l x = -M j x := by
      have htot := hM.sum_zero x
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)] at htot
      exact eq_neg_of_add_eq_zero_right htot
    have hmat : ∑ l ∈ Finset.univ.erase j, M j x * (M l x)ᵀ = -(1 : Matrix (Fin n) (Fin n) ℝ) := by
      calc ∑ l ∈ Finset.univ.erase j, M j x * (M l x)ᵀ
          = M j x * (∑ l ∈ Finset.univ.erase j, (M l x)ᵀ) := (Matrix.mul_sum _ _ _).symm
        _ = M j x * (∑ l ∈ Finset.univ.erase j, M l x)ᵀ := by rw [Matrix.transpose_sum]
        _ = M j x * (-M j x)ᵀ := by rw [herase]
        _ = -(M j x * (M j x)ᵀ) := by rw [Matrix.transpose_neg, Matrix.mul_neg]
        _ = -1 := by rw [hM.coisometry j x]
    have hentry := congrArg (fun A : Matrix (Fin n) (Fin n) ℝ ↦ A i i') hmat
    simp only [Matrix.sum_apply, Matrix.neg_apply, Matrix.one_apply] at hentry
    by_cases hii' : i = i'
    · subst hii'
      simpa only [↓reduceIte] using hentry
    · simpa only [hii', ↓reduceIte, neg_zero] using hentry
  have hsum_int :
      ∑ l ∈ Finset.univ.erase j, ∫ x, (M j x * (M l x)ᵀ) i i' ∂P =
        if i = i' then (-1 : ℝ) else 0 := by
    rw [← integral_finsetSum (Finset.univ.erase j) fun l _ ↦ hint l]
    simp_rw [hsum_pt]
    rw [integral_const, probReal_univ, one_smul]
  let Φ : Matrix (Fin n) (Fin d) ℝ × Matrix (Fin n) (Fin d) ℝ → ℝ :=
    fun p ↦ (p.1 * p.2ᵀ) i i'
  have hΦ : Measurable Φ :=
    (measurable_pi_apply i').comp
      ((measurable_pi_apply i).comp (measurable_matrix_mul_transpose measurable_fst measurable_snd))
  have heq_all (l : Fin K) (hl : l ∈ Finset.univ.erase j) :
      ∫ x, (M j x * (M l x)ᵀ) i i' ∂P = ∫ x, (M j x * (M k x)ᵀ) i i' ∂P :=
    integral_pair_eq_of_ne hM (Finset.ne_of_mem_erase hl).symm hjk hΦ
  rw [Finset.sum_congr rfl heq_all, Finset.sum_const,
    Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_sub (by have := hM.two_le_folds; omega : 1 ≤ K), Nat.cast_one]
    at hsum_int
  by_cases hii' : i = i'
  · subst hii'
    simp only [↓reduceIte] at hsum_int ⊢
    field_simp [hK1_pos.ne']
    linarith
  · simp only [hii', ↓reduceIte] at hsum_int ⊢
    exact (mul_eq_zero.mp hsum_int).resolve_left hK1_pos.ne'

/-- Every entry of `antitheticCrossDev M j k` has zero expectation whenever `j ≠ k`. -/
theorem integral_antitheticCrossDev_eq_zero
    {Ω : Type*} [MeasurableSpace Ω] {n d K : ℕ}
    {P : Measure Ω} {Y : Ω → EuclideanSpace ℝ (Fin n)}
    {Z : Ω → EuclideanSpace ℝ (Fin d)}
    {M : Fin K → Ω → Matrix (Fin n) (Fin d) ℝ} {σ : ℝ}
    (hM : IsMatrixAntitheticScheme P Y Z M σ)
    {j k : Fin K} (hjk : j ≠ k) (i i' : Fin n) :
    ∫ x, antitheticCrossDev M j k x i i' ∂P = 0 := by
  have := hM.law_Z.isProbabilityMeasure
  have hint : Integrable (fun x ↦ (M j x * (M k x)ᵀ) i i') P := by
    have hm : Measurable (fun x ↦ (M j x * (M k x)ᵀ) i i') :=
      (measurable_pi_apply i').comp
        ((measurable_pi_apply i).comp
          (measurable_matrix_mul_transpose (hM.measurable_M j) (hM.measurable_M k)))
    refine (integrable_const (1 : ℝ)).mono' hm.aestronglyMeasurable (.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs]
    exact abs_mul_transpose_entry_le_one (hM.coisometry j x) (hM.coisometry k x) i i'
  have hrew : (fun x ↦ antitheticCrossDev M j k x i i') =
      fun x ↦ (M j x * (M k x)ᵀ) i i' +
        ((1 / ((K : ℝ) - 1)) • (1 : Matrix (Fin n) (Fin n) ℝ)) i i' := by
    ext x
    simp [antitheticCrossDev_apply]
  rw [hrew, integral_add hint (integrable_const _), integral_mul_transpose_eq_of_ne hM hjk i i',
    integral_const, probReal_univ, one_smul]
  by_cases hii' : i = i'
  · subst hii'
    simp only [↓reduceIte, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
      neg_add_cancel]
  · simp only [hii', ↓reduceIte, Matrix.smul_apply, Matrix.one_apply_ne hii', smul_eq_mul,
      mul_zero, add_zero]

end CrossProductMoments

/-! ### 3. Fixed-Matrix Quadratic-Form Variance Formula -/

section FixedMatrixVariance

private def gramSumMatrix {n d K : ℕ} (H : Matrix (Fin n) (Fin n) ℝ)
    (m : Fin K → Matrix (Fin n) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  ∑ k : Fin K, (m k)ᵀ * H * m k

private lemma isSymm_gramSumMatrix {n d K : ℕ} {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsSymm)
    (m : Fin K → Matrix (Fin n) (Fin d) ℝ) :
    (gramSumMatrix H m).IsSymm := by
  rw [Matrix.IsSymm, gramSumMatrix, Matrix.transpose_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hH.eq,
    Matrix.mul_assoc]

private lemma sum_quadForm_eq_gramSumMatrix {n d K : ℕ} (H : Matrix (Fin n) (Fin n) ℝ)
    (m : Fin K → Matrix (Fin n) (Fin d) ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    ∑ k : Fin K, ((m k).toEuclideanLin z).ofLp ⬝ᵥ H *ᵥ ((m k).toEuclideanLin z).ofLp =
      z.ofLp ⬝ᵥ gramSumMatrix H m *ᵥ z.ofLp := by
  have hterm (k : Fin K) :
      ((m k).toEuclideanLin z).ofLp ⬝ᵥ H *ᵥ ((m k).toEuclideanLin z).ofLp =
        z.ofLp ⬝ᵥ ((m k)ᵀ * H * m k) *ᵥ z.ofLp := by
    have hlin : ((m k).toEuclideanLin z).ofLp = m k *ᵥ z.ofLp := by
      simp [Matrix.toLpLin_apply]
    rw [hlin, dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      dotProduct_comm, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  simp_rw [hterm, gramSumMatrix, Matrix.sum_mulVec, dotProduct_sum]

private lemma trace_gramSumMatrix_of_coisometry {n d K : ℕ} (H : Matrix (Fin n) (Fin n) ℝ)
    {m : Fin K → Matrix (Fin n) (Fin d) ℝ} (hm : ∀ k : Fin K, m k * (m k)ᵀ = 1) :
    (gramSumMatrix H m).trace = (K : ℝ) * H.trace := by
  rw [gramSumMatrix, Matrix.trace_sum]
  have hterm (k : Fin K) : ((m k)ᵀ * H * m k).trace = H.trace := by
    rw [Matrix.mul_assoc, Matrix.trace_mul_comm ((m k)ᵀ) (H * m k), Matrix.mul_assoc, hm k,
      Matrix.mul_one]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

private lemma trace_symm_sq {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsSymm) :
    (H * H).trace = frobeniusSq H := by
  rw [frobeniusSq_def]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hH.apply j i, sq]

private lemma frobeniusSq_gramSumMatrix_eq {n d K : ℕ} {H : Matrix (Fin n) (Fin n) ℝ}
    (hH : H.IsSymm) (m : Fin K → Matrix (Fin n) (Fin d) ℝ) :
    frobeniusSq (gramSumMatrix H m) =
      ∑ j : Fin K, ∑ k : Fin K,
        (H * (m j * (m k)ᵀ) * H * (m j * (m k)ᵀ)ᵀ).trace := by
  rw [← trace_symm_sq (isSymm_gramSumMatrix hH m), gramSumMatrix, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [Matrix.trace_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.trace_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  calc (((m j)ᵀ * H * m j) * ((m k)ᵀ * H * m k)).trace
      = ((m j)ᵀ * (H * m j * ((m k)ᵀ * H * m k))).trace := by
          simp only [Matrix.mul_assoc]
    _ = ((H * m j * ((m k)ᵀ * H * m k)) * (m j)ᵀ).trace :=
          Matrix.trace_mul_comm ((m j)ᵀ) _
    _ = (H * (m j * (m k)ᵀ) * H * (m j * (m k)ᵀ)ᵀ).trace := by
          simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]

private lemma abs_trace_quad_le {n : ℕ} (H D : Matrix (Fin n) (Fin n) ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hD : ∀ i j : Fin n, |D i j| ≤ C) :
    |(H * D * H * Dᵀ).trace| ≤ C ^ 2 * (n : ℝ) ^ 4 * frobeniusSq H := by
  have hexp :
      (H * D * H * Dᵀ).trace =
        ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ e : Fin n,
          H a b * D b c * H c e * D a e := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    conv_lhs => arg 2; ext c; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
  rw [hexp]
  have hterm (a b c e : Fin n) :
      |H a b * D b c * H c e * D a e| ≤ C ^ 2 * frobeniusSq H := by
    have hab_le : H a b ^ 2 ≤ frobeniusSq H := by
      rw [frobeniusSq_def]
      refine le_trans (Finset.single_le_sum (fun j _ ↦ sq_nonneg (H a j)) (Finset.mem_univ b)) ?_
      exact Finset.single_le_sum
        (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg (H i j)) (Finset.mem_univ a)
    have hce_le : H c e ^ 2 ≤ frobeniusSq H := by
      rw [frobeniusSq_def]
      refine le_trans (Finset.single_le_sum (fun j _ ↦ sq_nonneg (H c j)) (Finset.mem_univ e)) ?_
      exact Finset.single_le_sum
        (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg (H i j)) (Finset.mem_univ c)
    have hHH : |H a b| * |H c e| ≤ frobeniusSq H := by
      have h2 : 2 * (|H a b| * |H c e|) ≤ H a b ^ 2 + H c e ^ 2 := by
        nlinarith [sq_nonneg (|H a b| - |H c e|), sq_abs (H a b), sq_abs (H c e)]
      linarith
    have hDD : |D b c| * |D a e| ≤ C ^ 2 := by
      rw [sq]
      exact mul_le_mul (hD b c) (hD a e) (abs_nonneg _) hC
    calc |H a b * D b c * H c e * D a e|
        = (|D b c| * |D a e|) * (|H a b| * |H c e|) := by
          simp only [abs_mul]
          ring
      _ ≤ C ^ 2 * frobeniusSq H :=
          mul_le_mul hDD hHH (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (sq_nonneg C)
  calc |∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ e : Fin n, H a b * D b c * H c e * D a e|
      ≤ ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ e : Fin n,
          |H a b * D b c * H c e * D a e| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ ↦ ?_)
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ ↦ ?_)
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c _ ↦ ?_)
        exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _a : Fin n, ∑ _b : Fin n, ∑ _c : Fin n, ∑ _e : Fin n, (C ^ 2 * frobeniusSq H) :=
        Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦
          Finset.sum_le_sum fun c _ ↦ Finset.sum_le_sum fun e _ ↦ hterm a b c e
    _ = C ^ 2 * (n : ℝ) ^ 4 * frobeniusSq H := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

private lemma measurable_gramSumMatrix {n d K : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) :
    Measurable
      (gramSumMatrix H : (Fin K → Matrix (Fin n) (Fin d) ℝ) → Matrix (Fin d) (Fin d) ℝ) := by
  have hentry (k : Fin K) (i : Fin n) (r : Fin d) :
      Measurable (fun m : Fin K → Matrix (Fin n) (Fin d) ℝ ↦ m k i r) :=
    (measurable_pi_apply r).comp ((measurable_pi_apply i).comp (measurable_pi_apply k))
  refine Measurable.of_eval fun r ↦ Measurable.of_eval fun s ↦ ?_
  simp only [gramSumMatrix, Matrix.sum_apply, Matrix.mul_apply, Matrix.transpose_apply]
  refine Finset.measurable_sum Finset.univ fun k _ ↦ ?_
  refine Finset.measurable_sum Finset.univ fun j _ ↦ ?_
  exact (Finset.measurable_sum Finset.univ fun i _ ↦ (hentry k i r).mul measurable_const).mul
    (hentry k j s)

private lemma measurable_trace_quad {α : Type*} [MeasurableSpace α] {n : ℕ}
    {A B : α → Matrix (Fin n) (Fin n) ℝ} (hA : Measurable A) (hB : Measurable B) :
    Measurable fun x ↦ (A x * B x * A x * (B x)ᵀ).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
  refine Finset.measurable_sum Finset.univ fun a _ ↦ ?_
  refine Finset.measurable_sum Finset.univ fun e _ ↦ ?_
  refine (Finset.measurable_sum Finset.univ fun c _ ↦ ?_).mul
    (((measurable_pi_apply e).comp ((measurable_pi_apply a).comp hB)))
  refine (Finset.measurable_sum Finset.univ fun b _ ↦ ?_).mul
    (((measurable_pi_apply e).comp ((measurable_pi_apply c).comp hA)))
  exact (((measurable_pi_apply b).comp ((measurable_pi_apply a).comp hA))).mul
    (((measurable_pi_apply c).comp ((measurable_pi_apply b).comp hB)))

/-- Exact unconditional variance of the quadratic form `(2 / K) * ∑ k, (ω k)ᵀ H (ω k)` for a
deterministic symmetric matrix `H` under any `IsMatrixAntitheticScheme`. -/
theorem variance_quadForm_antitheticOmega
    {Ω : Type*} [MeasurableSpace Ω] {n d K : ℕ}
    {P : Measure Ω} {Y : Ω → EuclideanSpace ℝ (Fin n)}
    {Z : Ω → EuclideanSpace ℝ (Fin d)}
    {M : Fin K → Ω → Matrix (Fin n) (Fin d) ℝ} {σ : ℝ}
    (hM : IsMatrixAntitheticScheme P Y Z M σ)
    {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsSymm) :
    Var[fun x ↦ (2 / (K : ℝ)) * ∑ k : Fin K,
        (antitheticOmega M Z k x).ofLp ⬝ᵥ H *ᵥ (antitheticOmega M Z k x).ofLp; P] =
      (8 * σ ^ 4 / ((K : ℝ) - 1)) * frobeniusSq H +
        (8 * ((K : ℝ) - 1) * σ ^ 4 / (K : ℝ)) *
          ∫ x, (H * antitheticCrossDev M ⟨0, by have := hM.two_le_folds; omega⟩
              ⟨1, hM.two_le_folds⟩ x * H *
            (antitheticCrossDev M ⟨0, by have := hM.two_le_folds; omega⟩
              ⟨1, hM.two_le_folds⟩ x)ᵀ).trace ∂P := by
  have := hM.law_Z.isProbabilityMeasure
  have hK_pos : (0 : ℝ) < K := by exact_mod_cast (by have := hM.two_le_folds; omega : 0 < K)
  have hK_ne : (K : ℝ) ≠ 0 := hK_pos.ne'
  have hK1_pos : 0 < (K : ℝ) - 1 := by
    have hk : (2 : ℝ) ≤ K := by exact_mod_cast hM.two_le_folds
    linarith
  have hK1_ne : (K : ℝ) - 1 ≠ 0 := hK1_pos.ne'
  let M_vec : Ω → Fin K → Matrix (Fin n) (Fin d) ℝ := fun x k ↦ M k x
  have hM_vec_meas : Measurable M_vec := Measurable.of_eval hM.measurable_M
  let μM : Measure (Fin K → Matrix (Fin n) (Fin d) ℝ) := P.map M_vec
  have : IsProbabilityMeasure μM :=
    ⟨by rw [Measure.map_apply hM_vec_meas MeasurableSet.univ]; simp⟩
  let γZ : Measure (EuclideanSpace ℝ (Fin d)) :=
    multivariateGaussian 0 (σ ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ))
  have hS_psd : (σ ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef :=
    Matrix.PosSemidef.one.smul (sq_nonneg σ)
  have : IsProbabilityMeasure γZ := by dsimp only [γZ]; infer_instance
  have hprod_law : P.map (fun x ↦ (M_vec x, Z x)) = μM.prod γZ := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hM_vec_meas.aemeasurable
      hM.law_Z.aemeasurable).mp hM.indep_matrices_Z, hM.law_Z.map_eq]
  have hae_pair : AEMeasurable (fun x ↦ (M_vec x, Z x)) P :=
    hM_vec_meas.aemeasurable.prodMk hM.law_Z.aemeasurable
  -- Clamp `gramSumMatrix` to co-isometric tuples so it is globally bounded on the product space
  let good : Set (Fin K → Matrix (Fin n) (Fin d) ℝ) := {m | ∀ k : Fin K, m k * (m k)ᵀ = 1}
  have hgood_meas : MeasurableSet good := by
    have heq : good = ⋂ k : Fin K,
        (fun m : Fin K → Matrix (Fin n) (Fin d) ℝ ↦ m k * (m k)ᵀ) ⁻¹' {1} := by
      ext m; simp [good]
    rw [heq]
    exact MeasurableSet.iInter fun k ↦
      (measurable_matrix_mul_transpose (measurable_pi_apply k) (measurable_pi_apply k))
        (measurableSet_singleton 1)
  classical
  let S_clamp : (Fin K → Matrix (Fin n) (Fin d) ℝ) → Matrix (Fin d) (Fin d) ℝ :=
    fun m ↦ if m ∈ good then gramSumMatrix H m else 0
  have hS_clamp_meas : Measurable S_clamp :=
    (measurable_gramSumMatrix H).ite hgood_meas measurable_const
  have hS_clamp_symm (m : Fin K → Matrix (Fin n) (Fin d) ℝ) : (S_clamp m).IsSymm := by
    dsimp only [S_clamp]
    split_ifs
    · exact isSymm_gramSumMatrix hH m
    · exact Matrix.isSymm_zero
  let B_S : ℝ := (K : ℝ) ^ 2 * (n : ℝ) ^ 4 * frobeniusSq H
  have hB_S_nn : 0 ≤ B_S := mul_nonneg (by positivity) (frobeniusSq_nonneg H)
  have hS_clamp_frob (m : Fin K → Matrix (Fin n) (Fin d) ℝ) :
      frobeniusSq (S_clamp m) ≤ B_S := by
    dsimp only [S_clamp]
    split_ifs with hm
    · rw [frobeniusSq_gramSumMatrix_eq hH m]
      have hle_jk (j k : Fin K) :
          (H * (m j * (m k)ᵀ) * H * (m j * (m k)ᵀ)ᵀ).trace ≤
            (n : ℝ) ^ 4 * frobeniusSq H := by
        have habs := abs_trace_quad_le H (m j * (m k)ᵀ) zero_le_one
          (abs_mul_transpose_entry_le_one (hm j) (hm k))
        rw [one_pow, one_mul] at habs
        exact (le_abs_self _).trans habs
      calc ∑ j : Fin K, ∑ k : Fin K, (H * (m j * (m k)ᵀ) * H * (m j * (m k)ᵀ)ᵀ).trace
          ≤ ∑ _j : Fin K, ∑ _k : Fin K, ((n : ℝ) ^ 4 * frobeniusSq H) :=
            Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun k _ ↦ hle_jk j k
        _ = B_S := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, B_S]
            ring
    · rw [frobeniusSq_def]
      simp [hB_S_nn]
  let ψ : (Fin K → Matrix (Fin n) (Fin d) ℝ) × EuclideanSpace ℝ (Fin d) → ℝ :=
    fun p ↦ p.2.ofLp ⬝ᵥ S_clamp p.1 *ᵥ p.2.ofLp
  have hψ_meas : Measurable ψ := by
    have hrew : ψ = fun p ↦ ∑ r : Fin d, p.2 r * ∑ s : Fin d, S_clamp p.1 r s * p.2 s := by
      ext p; simp [ψ, dotProduct, Matrix.mulVec]
    rw [hrew]
    refine Finset.measurable_sum Finset.univ fun r _ ↦
      ((EuclideanSpace.proj r).continuous.measurable.comp measurable_snd).mul ?_
    refine Finset.measurable_sum Finset.univ fun s _ ↦ ?_
    exact (((measurable_pi_apply s).comp ((measurable_pi_apply r).comp
      (hS_clamp_meas.comp measurable_fst)))).mul
      ((EuclideanSpace.proj s).continuous.measurable.comp measurable_snd)
  have hZ4_int : Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖ ^ 4) γZ :=
    (IsGaussian.memLp_id γZ 4 (by simp)).integrable_norm_pow (by norm_num)
  have hZ2_int : Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖ ^ 2) γZ :=
    (IsGaussian.memLp_id γZ 2 (by simp)).integrable_norm_pow (by norm_num)
  have hψ_int : Integrable ψ (μM.prod γZ) := by
    have hdom : Integrable
        (fun p : (Fin K → Matrix (Fin n) (Fin d) ℝ) × EuclideanSpace ℝ (Fin d) ↦
          (1 : ℝ) * (√B_S * ‖p.2‖ ^ 2)) (μM.prod γZ) :=
      (integrable_const (1 : ℝ)).mul_prod (hZ2_int.const_mul √B_S)
    refine hdom.mono' hψ_meas.aestronglyMeasurable (.of_forall fun p ↦ ?_)
    rw [Real.norm_eq_abs, one_mul]
    calc |p.2.ofLp ⬝ᵥ S_clamp p.1 *ᵥ p.2.ofLp|
        ≤ √(frobeniusSq (S_clamp p.1)) * ‖p.2‖ * ‖p.2‖ :=
          abs_dotProduct_mulVec_le (S_clamp p.1) p.2 p.2
      _ ≤ √B_S * ‖p.2‖ * ‖p.2‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (hS_clamp_frob p.1)) (norm_nonneg _))
            (norm_nonneg _)
      _ = √B_S * ‖p.2‖ ^ 2 := by ring
  have hψ2_int : Integrable (fun p ↦ ψ p ^ 2) (μM.prod γZ) := by
    have hdom : Integrable
        (fun p : (Fin K → Matrix (Fin n) (Fin d) ℝ) × EuclideanSpace ℝ (Fin d) ↦
          (1 : ℝ) * (B_S * ‖p.2‖ ^ 4)) (μM.prod γZ) :=
      (integrable_const (1 : ℝ)).mul_prod (hZ4_int.const_mul B_S)
    refine hdom.mono' (hψ_meas.pow_const 2).aestronglyMeasurable (.of_forall fun p ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), one_mul]
    have h1 := abs_dotProduct_mulVec_le (S_clamp p.1) p.2 p.2
    have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
    rw [sq_abs, mul_pow, mul_pow, Real.sq_sqrt (frobeniusSq_nonneg _)] at h2
    calc ψ p ^ 2 ≤ frobeniusSq (S_clamp p.1) * ‖p.2‖ ^ 2 * ‖p.2‖ ^ 2 := h2
      _ ≤ B_S * ‖p.2‖ ^ 2 * ‖p.2‖ ^ 2 :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (hS_clamp_frob p.1) (sq_nonneg _)) (sq_nonneg _)
      _ = B_S * ‖p.2‖ ^ 4 := by ring
  let Q : Ω → ℝ := fun x ↦ ψ (M_vec x, Z x)
  have hM_in_good (x : Ω) : M_vec x ∈ good := fun k ↦ hM.coisometry k x
  have hQ_eq (x : Ω) :
      ∑ k : Fin K, (antitheticOmega M Z k x).ofLp ⬝ᵥ H *ᵥ (antitheticOmega M Z k x).ofLp =
        Q x := by
    simp only [antitheticOmega_apply, Q, ψ, S_clamp, hM_in_good x, ↓reduceIte]
    exact sum_quadForm_eq_gramSumMatrix H (M_vec x) (Z x)
  have hQ_lp : MemLp Q 2 P := by
    have haesm : AEStronglyMeasurable Q P :=
      hψ_meas.aestronglyMeasurable.comp_aemeasurable hae_pair
    rw [memLp_two_iff_integrable_sq_norm haesm]
    have hmap_int : Integrable (fun p ↦ ψ p ^ 2) (P.map (fun x ↦ (M_vec x, Z x))) := by
      rwa [hprod_law]
    have hint := (integrable_map_measure (hψ_meas.pow_const 2).aestronglyMeasurable hae_pair).1
      hmap_int
    refine hint.congr (.of_forall fun x ↦ ?_)
    simp [Q]
  have hLaw_id : HasLaw (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) γZ γZ :=
    ⟨measurable_id.aemeasurable, Measure.map_id⟩
  have hQ_mean : ∫ x, Q x ∂P = σ ^ 2 * ((K : ℝ) * H.trace) := by
    have hmap : ∫ x, Q x ∂P = ∫ p, ψ p ∂(μM.prod γZ) := by
      rw [← hprod_law, integral_map hae_pair hψ_meas.aestronglyMeasurable]
    rw [hmap, integral_prod _ hψ_int]
    have hinner (m : Fin K → Matrix (Fin n) (Fin d) ℝ) :
        ∫ z, ψ (m, z) ∂γZ = σ ^ 2 * (S_clamp m).trace :=
      integral_dotProduct_mulVec_gaussian hLaw_id (S_clamp m)
    simp_rw [hinner]
    have htr_meas : Measurable (fun m ↦ σ ^ 2 * (S_clamp m).trace) :=
      measurable_const.mul
        (Finset.measurable_sum Finset.univ fun r _ ↦
          (measurable_pi_apply r).comp ((measurable_pi_apply r).comp hS_clamp_meas))
    rw [integral_map hM_vec_meas.aemeasurable htr_meas.aestronglyMeasurable]
    have hpt (x : Ω) : (S_clamp (M_vec x)).trace = (K : ℝ) * H.trace := by
      simp only [S_clamp, hM_in_good x, ↓reduceIte]
      exact trace_gramSumMatrix_of_coisometry H (hM_in_good x)
    simp_rw [hpt, integral_const, probReal_univ, one_smul]
  have hfrob_meas : Measurable (fun m ↦ frobeniusSq (S_clamp m)) :=
    Finset.measurable_sum Finset.univ fun r _ ↦ Finset.measurable_sum Finset.univ fun s _ ↦
      (((measurable_pi_apply s).comp ((measurable_pi_apply r).comp hS_clamp_meas))).pow_const 2
  have hfrob_int : Integrable (fun x ↦ frobeniusSq (gramSumMatrix H (M_vec x))) P := by
    have hm : Measurable (fun x ↦ frobeniusSq (gramSumMatrix H (M_vec x))) := by
      refine Finset.measurable_sum Finset.univ fun r _ ↦
        Finset.measurable_sum Finset.univ fun s _ ↦ ?_
      exact (((measurable_pi_apply s).comp ((measurable_pi_apply r).comp
        ((measurable_gramSumMatrix H).comp hM_vec_meas)))).pow_const 2
    refine (integrable_const B_S).mono' hm.aestronglyMeasurable (.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (frobeniusSq_nonneg _)]
    simpa only [S_clamp, hM_in_good x, ↓reduceIte] using hS_clamp_frob (M_vec x)
  have hQ_sq :
      ∫ x, Q x ^ 2 ∂P =
        2 * σ ^ 4 * (∫ x, frobeniusSq (gramSumMatrix H (M_vec x)) ∂P) +
          (σ ^ 2 * ((K : ℝ) * H.trace)) ^ 2 := by
    have hmap : ∫ x, Q x ^ 2 ∂P = ∫ p, ψ p ^ 2 ∂(μM.prod γZ) := by
      rw [← hprod_law, integral_map hae_pair (hψ_meas.pow_const 2).aestronglyMeasurable]
    rw [hmap, integral_prod _ hψ2_int]
    have hinner (m : Fin K → Matrix (Fin n) (Fin d) ℝ) :
        ∫ z, ψ (m, z) ^ 2 ∂γZ =
          2 * σ ^ 4 * frobeniusSq (S_clamp m) + (σ ^ 2 * (S_clamp m).trace) ^ 2 := by
      have hlp_z := memLp_two_dotProduct_mulVec_gaussian hLaw_id (S_clamp m)
      have hv := variance_eq_sub hlp_z
      have hvar_m := variance_dotProduct_mulVec_gaussian hLaw_id (hS_clamp_symm m)
      have hmean_m := integral_dotProduct_mulVec_gaussian hLaw_id (S_clamp m)
      rw [← frobeniusSq_def] at hvar_m
      dsimp only [id_eq] at hv hvar_m hmean_m
      change Var[fun z ↦ ψ (m, z); γZ] =
        (∫ z, ψ (m, z) ^ 2 ∂γZ) - (∫ z, ψ (m, z) ∂γZ) ^ 2 at hv
      change Var[fun z ↦ ψ (m, z); γZ] = 2 * σ ^ 4 * frobeniusSq (S_clamp m) at hvar_m
      change ∫ z, ψ (m, z) ∂γZ = σ ^ 2 * (S_clamp m).trace at hmean_m
      rw [hvar_m, hmean_m] at hv
      linarith
    simp_rw [hinner]
    have hcomb_meas :
        Measurable (fun m ↦ 2 * σ ^ 4 * frobeniusSq (S_clamp m) +
          (σ ^ 2 * (S_clamp m).trace) ^ 2) :=
      (measurable_const.mul hfrob_meas).add
        ((measurable_const.mul
          (Finset.measurable_sum Finset.univ fun r _ ↦
            (measurable_pi_apply r).comp ((measurable_pi_apply r).comp hS_clamp_meas))).pow_const 2)
    rw [integral_map hM_vec_meas.aemeasurable hcomb_meas.aestronglyMeasurable]
    have hpt (x : Ω) :
        2 * σ ^ 4 * frobeniusSq (S_clamp (M_vec x)) +
            (σ ^ 2 * (S_clamp (M_vec x)).trace) ^ 2 =
          2 * σ ^ 4 * frobeniusSq (gramSumMatrix H (M_vec x)) +
            (σ ^ 2 * ((K : ℝ) * H.trace)) ^ 2 := by
      simp only [S_clamp, hM_in_good x, ↓reduceIte,
        trace_gramSumMatrix_of_coisometry H (hM_in_good x)]
    simp_rw [hpt]
    rw [integral_add (hfrob_int.const_mul _) (integrable_const _), integral_const_mul,
      integral_const, probReal_univ, one_smul]
  have hVar_Q : Var[Q; P] = 2 * σ ^ 4 * ∫ x, frobeniusSq (gramSumMatrix H (M_vec x)) ∂P := by
    have hv := variance_eq_sub hQ_lp
    change Var[Q; P] = (∫ x, Q x ^ 2 ∂P) - (∫ x, Q x ∂P) ^ 2 at hv
    rw [hv, hQ_sq, hQ_mean]
    ring
  -- Now expand `∫ x, frobeniusSq (gramSumMatrix H (M_vec x)) ∂P`
  let k0 : Fin K := ⟨0, by have := hM.two_le_folds; omega⟩
  let k1 : Fin K := ⟨1, hM.two_le_folds⟩
  have hk01 : k0 ≠ k1 := by simp [k0, k1]
  have hint_jk (j k : Fin K) :
      Integrable (fun x ↦ (H * (M j x * (M k x)ᵀ) * H * (M j x * (M k x)ᵀ)ᵀ).trace) P := by
    have hm : Measurable (fun x ↦ (H * (M j x * (M k x)ᵀ) * H * (M j x * (M k x)ᵀ)ᵀ).trace) :=
      measurable_trace_quad measurable_const
        (measurable_matrix_mul_transpose (hM.measurable_M j) (hM.measurable_M k))
    refine (integrable_const ((n : ℝ) ^ 4 * frobeniusSq H)).mono' hm.aestronglyMeasurable
      (.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs]
    simpa only [one_pow, one_mul] using abs_trace_quad_le H (M j x * (M k x)ᵀ) zero_le_one
      (abs_mul_transpose_entry_le_one (hM.coisometry j x) (hM.coisometry k x))
  have hS_frob_split :
      ∫ x, frobeniusSq (gramSumMatrix H (M_vec x)) ∂P =
        (K : ℝ) * frobeniusSq H +
          (K : ℝ) * ((K : ℝ) - 1) *
            ∫ x, (H * (M k0 x * (M k1 x)ᵀ) * H * (M k0 x * (M k1 x)ᵀ)ᵀ).trace ∂P := by
    have hpt (x : Ω) :
        frobeniusSq (gramSumMatrix H (M_vec x)) =
          ∑ j : Fin K, ∑ k : Fin K,
            (H * (M j x * (M k x)ᵀ) * H * (M j x * (M k x)ᵀ)ᵀ).trace :=
      frobeniusSq_gramSumMatrix_eq hH (M_vec x)
    simp_rw [hpt]
    rw [integral_finsetSum Finset.univ fun j _ ↦
      integrable_finsetSum Finset.univ fun k _ ↦ hint_jk j k]
    let Φ_tr : Matrix (Fin n) (Fin d) ℝ × Matrix (Fin n) (Fin d) ℝ → ℝ :=
      fun p ↦ (H * (p.1 * p.2ᵀ) * H * (p.1 * p.2ᵀ)ᵀ).trace
    have hΦ_tr : Measurable Φ_tr :=
      measurable_trace_quad measurable_const
        (measurable_matrix_mul_transpose measurable_fst measurable_snd)
    have hrow (j : Fin K) :
        ∫ x, (∑ k : Fin K,
            (H * (M j x * (M k x)ᵀ) * H * (M j x * (M k x)ᵀ)ᵀ).trace) ∂P =
          frobeniusSq H +
            ((K : ℝ) - 1) *
              ∫ x, (H * (M k0 x * (M k1 x)ᵀ) * H * (M k0 x * (M k1 x)ᵀ)ᵀ).trace ∂P := by
      rw [integral_finsetSum Finset.univ fun k _ ↦ hint_jk j k,
        ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
      have hdiag_j :
          ∫ x, (H * (M j x * (M j x)ᵀ) * H * (M j x * (M j x)ᵀ)ᵀ).trace ∂P = frobeniusSq H := by
        have hp (x : Ω) :
            (H * (M j x * (M j x)ᵀ) * H * (M j x * (M j x)ᵀ)ᵀ).trace = frobeniusSq H := by
          rw [hM.coisometry j x, Matrix.transpose_one, Matrix.mul_one, Matrix.mul_one,
            trace_symm_sq hH]
        simp_rw [hp, integral_const, probReal_univ, one_smul]
      have hoff (k : Fin K) (hk : k ∈ Finset.univ.erase j) :
          ∫ x, (H * (M j x * (M k x)ᵀ) * H * (M j x * (M k x)ᵀ)ᵀ).trace ∂P =
            ∫ x, (H * (M k0 x * (M k1 x)ᵀ) * H * (M k0 x * (M k1 x)ᵀ)ᵀ).trace ∂P :=
        integral_pair_eq_of_ne hM (Finset.ne_of_mem_erase hk).symm hk01 hΦ_tr
      rw [hdiag_j, Finset.sum_congr rfl hoff, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_sub (by have := hM.two_le_folds; omega : 1 ≤ K), Nat.cast_one]
    simp_rw [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  -- Center `M k0 x * (M k1 x)ᵀ = -(1 / (K - 1)) • 1 + D x`
  let D : Ω → Matrix (Fin n) (Fin n) ℝ := antitheticCrossDev M k0 k1
  have hD_meas : Measurable D :=
    measurable_antitheticCrossDev (hM.measurable_M k0) (hM.measurable_M k1)
  have hD_entry_int (i i' : Fin n) : Integrable (fun x ↦ D x i i') P := by
    have hm : Measurable (fun x ↦ D x i i') :=
      (measurable_pi_apply i').comp ((measurable_pi_apply i).comp hD_meas)
    refine (integrable_const (2 : ℝ)).mono' hm.aestronglyMeasurable (.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs]
    exact abs_antitheticCrossDev_entry_le_two hM.two_le_folds hM.coisometry k0 k1 x i i'
  have hD_quad_int : Integrable (fun x ↦ (H * D x * H * (D x)ᵀ).trace) P := by
    have hm : Measurable (fun x ↦ (H * D x * H * (D x)ᵀ).trace) :=
      measurable_trace_quad measurable_const hD_meas
    refine (integrable_const (2 ^ 2 * (n : ℝ) ^ 4 * frobeniusSq H)).mono' hm.aestronglyMeasurable
      (.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs]
    exact abs_trace_quad_le H (D x) (by norm_num)
      (abs_antitheticCrossDev_entry_le_two hM.two_le_folds hM.coisometry k0 k1 x)
  let HH_entry : Fin n → Fin n → ℝ := fun i i' ↦ (H * H) i i'
  have hlin1_int : Integrable (fun x ↦ (H * H * (D x)ᵀ).trace) P := by
    have hrew : (fun x ↦ (H * H * (D x)ᵀ).trace) =
        fun x ↦ ∑ i : Fin n, ∑ i' : Fin n, HH_entry i i' * D x i i' := by
      ext x
      simp [HH_entry, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
    rw [hrew]
    exact integrable_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun i' _ ↦ (hD_entry_int i i').const_mul _
  have hlin1_zero : ∫ x, (H * H * (D x)ᵀ).trace ∂P = 0 := by
    have hrew : (fun x ↦ (H * H * (D x)ᵀ).trace) =
        fun x ↦ ∑ i : Fin n, ∑ i' : Fin n, HH_entry i i' * D x i i' := by
      ext x
      simp [HH_entry, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
    rw [hrew, integral_finsetSum Finset.univ
      (f := fun i x ↦ ∑ i' : Fin n, HH_entry i i' * D x i i')
      (fun i _ ↦ integrable_finsetSum Finset.univ fun i' _ ↦ (hD_entry_int i i').const_mul _)]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [integral_finsetSum Finset.univ (f := fun i' x ↦ HH_entry i i' * D x i i')
      (fun i' _ ↦ (hD_entry_int i i').const_mul _)]
    refine Finset.sum_eq_zero fun i' _ ↦ ?_
    rw [integral_const_mul, integral_antitheticCrossDev_eq_zero hM hk01 i i', mul_zero]
  have hlin2_eq (x : Ω) : (H * D x * H).trace = (H * H * (D x)ᵀ).trace := by
    calc (H * D x * H).trace
        = (H * (H * D x)).trace := Matrix.trace_mul_comm (H * D x) H
      _ = ((H * H * D x)ᵀ).trace := by rw [← Matrix.trace_transpose, Matrix.mul_assoc]
      _ = ((D x)ᵀ * (H * H)).trace := by
          rw [Matrix.transpose_mul, Matrix.transpose_mul, hH.eq]
      _ = (H * H * (D x)ᵀ).trace := Matrix.trace_mul_comm ((D x)ᵀ) (H * H)
  have hP12_center :
      ∫ x, (H * (M k0 x * (M k1 x)ᵀ) * H * (M k0 x * (M k1 x)ᵀ)ᵀ).trace ∂P =
        (1 / ((K : ℝ) - 1) ^ 2) * frobeniusSq H +
          ∫ x, (H * D x * H * (D x)ᵀ).trace ∂P := by
    let c : ℝ := -(1 / ((K : ℝ) - 1))
    have hpt (x : Ω) :
        (H * (M k0 x * (M k1 x)ᵀ) * H * (M k0 x * (M k1 x)ᵀ)ᵀ).trace =
          (c ^ 2 * frobeniusSq H + 2 * c * (H * H * (D x)ᵀ).trace) +
            (H * D x * H * (D x)ᵀ).trace := by
      have hP : M k0 x * (M k1 x)ᵀ = c • (1 : Matrix (Fin n) (Fin n) ℝ) + D x := by
        simp [D, antitheticCrossDev_apply, c]
      rw [hP, Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_one]
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
        Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]
      rw [hlin2_eq x, trace_symm_sq hH]
      ring
    simp_rw [hpt]
    rw [integral_add
        (f := fun x ↦ c ^ 2 * frobeniusSq H + 2 * c * (H * H * (D x)ᵀ).trace)
        (g := fun x ↦ (H * D x * H * (D x)ᵀ).trace)
        ((integrable_const _).add (hlin1_int.const_mul (2 * c))) hD_quad_int,
      integral_add
        (f := fun _ ↦ c ^ 2 * frobeniusSq H)
        (g := fun x ↦ 2 * c * (H * H * (D x)ᵀ).trace)
        (integrable_const _) (hlin1_int.const_mul (2 * c)),
      integral_const, probReal_univ, one_smul, integral_const_mul, hlin1_zero, mul_zero, add_zero]
    simp only [c, neg_sq, one_div, inv_pow]
  have hfun_eq :
      (fun x ↦ (2 / (K : ℝ)) * ∑ k : Fin K,
        (antitheticOmega M Z k x).ofLp ⬝ᵥ H *ᵥ (antitheticOmega M Z k x).ofLp) =
      fun x ↦ (2 / (K : ℝ)) * Q x := by
    ext x
    rw [hQ_eq x]
  rw [hfun_eq, variance_const_mul, hVar_Q, hS_frob_split, hP12_center]
  field_simp [hK_ne, hK1_ne]
  ring

end FixedMatrixVariance

/-! ### 4. Asymptotic Reducible Variance Decomposition -/

section ReducibleVarianceDecomposition

/-- Under `IsWeaklyDiffWithMoments` and `Y ~ N(μ, σ² Iₙ)` with `0 < σ`, `frobeniusSq (Dg (Y ·))`
is `P`-integrable. -/
theorem integrable_frobeniusSq_deriv_comp
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ}
    {μ : EuclideanSpace ℝ (Fin n)} {σ : ℝ} (hσ : 0 < σ)
    {Y : Ω → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Dg : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    (hY : HasLaw Y (multivariateGaussian μ (σ ^ 2 • 1)) P)
    (hg : IsWeaklyDiffWithMoments μ σ g Dg) :
    Integrable (fun x ↦ frobeniusSq (Dg (Y x))) P := by
  obtain ⟨α₀, hα₀, _, hDg_inf⟩ := hg.memLp_four_inflated
  have hmem1 : MemLp (fun y ↦ frobeniusSq (Dg y)) 1
      (multivariateGaussian μ (((1 + α₀) * σ ^ 2) • 1)) :=
    memLp_one_iff_integrable.2 hDg_inf
  have hmem0 : MemLp (fun y ↦ frobeniusSq (Dg y)) 1
      (multivariateGaussian μ (((1 + 0) * σ ^ 2) • 1)) :=
    memLp_of_memLp_inflated_le hσ le_rfl hα₀.le hmem1
  have hint_law : Integrable (fun y ↦ frobeniusSq (Dg y)) (multivariateGaussian μ (σ ^ 2 • 1)) := by
    simpa only [add_zero, one_mul] using memLp_one_iff_integrable.1 hmem0
  exact hY.integrable_comp hint_law

/-- Under `IsWeaklyDiffWithMoments` and `Y ~ N(μ, σ² Iₙ)` with `0 < σ`,
`frobeniusSq (symmJacobian Dg (Y ·))` is `P`-integrable. -/
theorem integrable_frobeniusSq_symmJacobian_comp
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ}
    {μ : EuclideanSpace ℝ (Fin n)} {σ : ℝ} (hσ : 0 < σ)
    {Y : Ω → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Dg : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    (hY : HasLaw Y (multivariateGaussian μ (σ ^ 2 • 1)) P)
    (hg : IsWeaklyDiffWithMoments μ σ g Dg) :
    Integrable (fun x ↦ frobeniusSq (symmJacobian Dg (Y x))) P := by
  have hm : Measurable (fun y ↦ frobeniusSq (symmJacobian Dg y)) :=
    Finset.measurable_sum Finset.univ fun i _ ↦ Finset.measurable_sum Finset.univ fun j _ ↦
      (((measurable_pi_apply j).comp ((measurable_pi_apply i).comp
        (measurable_symmJacobian hg.measurable_deriv)))).pow_const 2
  refine (integrable_frobeniusSq_deriv_comp hσ hY hg).mono'
    (hm.comp_aemeasurable hY.aemeasurable).aestronglyMeasurable (.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (frobeniusSq_nonneg _)]
  exact frobeniusSq_symmJacobian_le Dg (Y x)

private lemma isMatrixAntitheticScheme_of_ae_eq_Z
    {Ω : Type*} [MeasurableSpace Ω] {n d K : ℕ}
    {P : Measure Ω} {Y : Ω → EuclideanSpace ℝ (Fin n)}
    {Z Z' : Ω → EuclideanSpace ℝ (Fin d)}
    {M : Fin K → Ω → Matrix (Fin n) (Fin d) ℝ} {σ : ℝ}
    (hM : IsMatrixAntitheticScheme P Y Z M σ) (hZZ' : Z =ᵐ[P] Z')
    (hZ'_meas : Measurable Z') :
    IsMatrixAntitheticScheme P Y Z' M σ := by
  have hpair : (fun x ↦ (Z x, fun k ↦ M k x)) =ᵐ[P] fun x ↦ (Z' x, fun k ↦ M k x) := by
    filter_upwards [hZZ'] with x hx
    rw [hx]
  refine
    { two_le_folds := hM.two_le_folds
      dim_le := hM.dim_le
      sigma_pos := hM.sigma_pos
      indep_data := hM.indep_data.congr hpair EventuallyEq.rfl
      indep_matrices_Z := hM.indep_matrices_Z.congr EventuallyEq.rfl hZZ'
      law_Z := ⟨hZ'_meas.aemeasurable, (Measure.map_congr hZZ'.symm).trans hM.law_Z.map_eq⟩
      measurable_M := hM.measurable_M
      exchangeable_M := hM.exchangeable_M
      coisometry := hM.coisometry
      sum_zero := hM.sum_zero }

/-- Exact evaluation of `𝔼[Var[smoothRegularLimit Y (antitheticOmega M Z) g Dg | Y]]` under any
`IsMatrixAntitheticScheme`. -/
theorem integral_condVar_smoothRegularLimit_matrixAntithetic
    {Ω : Type*} [MeasurableSpace Ω] {n d K : ℕ}
    {P : Measure Ω} {μ : EuclideanSpace ℝ (Fin n)} {σ : ℝ}
    {Y : Ω → EuclideanSpace ℝ (Fin n)}
    {Z : Ω → EuclideanSpace ℝ (Fin d)}
    {M : Fin K → Ω → Matrix (Fin n) (Fin d) ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Dg : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    (hM : IsMatrixAntitheticScheme P Y Z M σ)
    (hY_meas : Measurable Y)
    (hY : HasLaw Y (multivariateGaussian μ (σ ^ 2 • 1)) P)
    (hg : IsWeaklyDiffWithMoments μ σ g Dg) :
    ∫ x, Var[smoothRegularLimit Y (antitheticOmega M Z) g Dg;
        P | MeasurableSpace.comap Y inferInstance] x ∂P =
      (8 * σ ^ 4 / ((K : ℝ) - 1)) * ∫ x, frobeniusSq (symmJacobian Dg (Y x)) ∂P +
        (8 * ((K : ℝ) - 1) * σ ^ 4 / (K : ℝ)) *
          ∫ x, (symmJacobian Dg (Y x) *
            antitheticCrossDev M ⟨0, by have := hM.two_le_folds; omega⟩ ⟨1, hM.two_le_folds⟩ x *
            symmJacobian Dg (Y x) *
            (antitheticCrossDev M ⟨0, by have := hM.two_le_folds; omega⟩
              ⟨1, hM.two_le_folds⟩ x)ᵀ).trace ∂P := by
  have := hY.isProbabilityMeasure
  -- Replace `Z` with an everywhere-measurable representative `Z'`
  let Z' : Ω → EuclideanSpace ℝ (Fin d) := hM.law_Z.aemeasurable.mk Z
  have hZ'_meas : Measurable Z' := hM.law_Z.aemeasurable.measurable_mk
  have hZZ' : Z =ᵐ[P] Z' := hM.law_Z.aemeasurable.ae_eq_mk
  have hM' : IsMatrixAntitheticScheme P Y Z' M σ :=
    isMatrixAntitheticScheme_of_ae_eq_Z hM hZZ' hZ'_meas
  have hR0_ae :
      smoothRegularLimit Y (antitheticOmega M Z) g Dg =ᵐ[P]
        smoothRegularLimit Y (antitheticOmega M Z') g Dg := by
    filter_upwards [hZZ'] with x hx
    simp only [smoothRegularLimit_apply, antitheticOmega_apply, hx]
  rw [integral_congr_ae (condVar_congr_ae hR0_ae)]
  let hRand' := hM'.isExchangeableNormalRandomization
  -- Separate the `Y`-measurable squared residual `‖Y - g(Y)‖²` from the quadratic form
  let resSq : Ω → ℝ := fun x ↦ ‖Y x - g (Y x)‖ ^ 2
  have hresSq_sm : StronglyMeasurable[MeasurableSpace.comap Y inferInstance] resSq :=
    (((measurable_id.sub hg.measurable_val).norm.pow_const 2).comp
      (comap_measurable Y)).stronglyMeasurable
  have hresSq_lp : MemLp resSq 2 P := by
    have hY4 : MemLp Y 4 P := hY.memLp_comp (IsGaussian.memLp_id _ 4 (by simp))
    have hdiff4 : MemLp (fun x ↦ Y x - g (Y x)) 4 P :=
      hY4.sub (hg.memLp_four_comp hM'.sigma_pos hY)
    have haesm : AEStronglyMeasurable resSq P := hdiff4.aestronglyMeasurable.norm.pow 2
    rw [memLp_two_iff_integrable_sq_norm haesm]
    refine (hdiff4.integrable_norm_pow (by norm_num : (4 : ℕ) ≠ 0)).congr (.of_forall fun x ↦ ?_)
    simp only [resSq, Real.norm_of_nonneg (sq_nonneg _)]
    ring
  let U : Ω → Fin K → EuclideanSpace ℝ (Fin n) := fun x k ↦ antitheticOmega M Z' k x
  have hU_meas : Measurable U :=
    Measurable.of_eval fun k ↦ measurable_antitheticOmega hM'.measurable_M hZ'_meas k
  let qPair : EuclideanSpace ℝ (Fin n) × (Fin K → EuclideanSpace ℝ (Fin n)) → ℝ :=
    fun p ↦ (2 / (K : ℝ)) * ∑ k : Fin K, (p.2 k).ofLp ⬝ᵥ symmJacobian Dg p.1 *ᵥ (p.2 k).ofLp
  have hqPair_meas : Measurable qPair := by
    have hrew : qPair = fun p ↦ (2 / (K : ℝ)) * ∑ k : Fin K, ∑ i : Fin n, p.2 k i *
        ∑ j : Fin n, symmJacobian Dg p.1 i j * p.2 k j := by
      ext p; simp [qPair, dotProduct, Matrix.mulVec]
    rw [hrew]
    refine measurable_const.mul (Finset.measurable_sum Finset.univ fun k _ ↦ ?_)
    refine Finset.measurable_sum Finset.univ fun i _ ↦
      (((EuclideanSpace.proj i).continuous.measurable.comp
        ((measurable_pi_apply k).comp measurable_snd))).mul ?_
    refine Finset.measurable_sum Finset.univ fun j _ ↦ ?_
    exact (((measurable_pi_apply j).comp ((measurable_pi_apply i).comp
      ((measurable_symmJacobian hg.measurable_deriv).comp measurable_fst)))).mul
      (((EuclideanSpace.proj j).continuous.measurable.comp
        ((measurable_pi_apply k).comp measurable_snd)))
  have hR0_split :
      smoothRegularLimit Y (antitheticOmega M Z') g Dg = resSq + fun x ↦ qPair (Y x, U x) := by
    ext x
    simp only [smoothRegularLimit_apply, Pi.add_apply, resSq, qPair, U,
      dotProduct_symmJacobian_mulVec]
  have hR0_lp : MemLp (smoothRegularLimit Y (antitheticOmega M Z') g Dg) 2 P :=
    memLp_two_smoothRegularLimit hM'.sigma_pos hY hRand'.marginal_gaussian hRand'.indep_fold hg
  have hq_lp : MemLp (fun x ↦ qPair (Y x, U x)) 2 P := by
    have heq : (fun x ↦ qPair (Y x, U x)) =
        smoothRegularLimit Y (antitheticOmega M Z') g Dg - resSq := by
      rw [hR0_split, add_sub_cancel_left]
    rw [heq]
    exact hR0_lp.sub hresSq_lp
  have hshift_var :
      Var[smoothRegularLimit Y (antitheticOmega M Z') g Dg;
          P | MeasurableSpace.comap Y inferInstance] =ᵐ[P]
        Var[fun x ↦ qPair (Y x, U x); P | MeasurableSpace.comap Y inferInstance] := by
    rw [hR0_split]
    exact condVarGiven_add_stronglyMeasurable_left hY_meas hresSq_sm
      (hresSq_lp.integrable one_le_two) (hq_lp.integrable one_le_two)
  -- Evaluate `Var[qPair (Y ·, U ·) | Y]` via independence `U ⟂ Y`
  have hind_UY :
      Indep (MeasurableSpace.comap U inferInstance)
        (MeasurableSpace.comap Y inferInstance) P :=
    (IndepFun_iff_Indep U Y P).mp hRand'.indep_data
  have hce1 :
      P[fun x ↦ qPair (Y x, U x) | MeasurableSpace.comap Y inferInstance] =ᵐ[P]
        fun x ↦ ∫ u, qPair (Y x, u) ∂(P.map U) :=
    TauCeti.Probability.condExp_comp_prodMk_ae_eq_integral_of_indep
      hY_meas.comap_le (comap_measurable Y) hU_meas hind_UY
      hqPair_meas.stronglyMeasurable (hq_lp.integrable one_le_two)
  have hce2 :
      P[(fun x ↦ qPair (Y x, U x)) * (fun x ↦ qPair (Y x, U x)) |
          MeasurableSpace.comap Y inferInstance] =ᵐ[P]
        fun x ↦ ∫ u, qPair (Y x, u) * qPair (Y x, u) ∂(P.map U) :=
    TauCeti.Probability.condExp_comp_prodMk_ae_eq_integral_of_indep
      (f := fun p ↦ qPair p * qPair p) hY_meas.comap_le (comap_measurable Y) hU_meas hind_UY
      (hqPair_meas.mul hqPair_meas).stronglyMeasurable (hq_lp.integrable_mul hq_lp)
  have hcondVar_formula :
      Var[fun x ↦ qPair (Y x, U x); P | MeasurableSpace.comap Y inferInstance] =ᵐ[P]
        fun x ↦ Var[fun z ↦ qPair (Y x, U z); P] := by
    have hcov := condCov_ae_eq_condExp_mul_sub_mul_condExp (μ := P) hY_meas.comap_le hq_lp hq_lp
    rw [condCov_self] at hcov
    filter_upwards [hcov, hce1, hce2] with x hx_cov hx1 hx2
    simp only [Pi.sub_apply, Pi.mul_apply] at hx_cov
    rw [hx_cov, hx2, hx1]
    have hq_y_meas : Measurable (fun u ↦ qPair (Y x, u)) :=
      hqPair_meas.comp (measurable_const.prodMk measurable_id)
    have hmap1 : ∫ u, qPair (Y x, u) ∂(P.map U) = ∫ z, qPair (Y x, U z) ∂P :=
      integral_map hU_meas.aemeasurable hq_y_meas.aestronglyMeasurable
    have hmap2 :
        ∫ u, qPair (Y x, u) * qPair (Y x, u) ∂(P.map U) = ∫ z, (qPair (Y x, U z)) ^ 2 ∂P := by
      simp_rw [← sq]
      exact integral_map hU_meas.aemeasurable (hq_y_meas.pow_const 2).aestronglyMeasurable
    have hlp_y : MemLp (fun z ↦ qPair (Y x, U z)) 2 P := by
      dsimp only [qPair, U]
      exact (memLp_finsetSum Finset.univ fun k _ ↦
        memLp_two_dotProduct_mulVec_gaussian (hRand'.marginal_gaussian k)
          (symmJacobian Dg (Y x))).const_mul (2 / (K : ℝ))
    have hv_y := variance_eq_sub hlp_y
    change Var[fun z ↦ qPair (Y x, U z); P] =
      (∫ z, (qPair (Y x, U z)) ^ 2 ∂P) - (∫ z, qPair (Y x, U z) ∂P) ^ 2 at hv_y
    rw [hmap2, hmap1, hv_y, sq]
  let k0 : Fin K := ⟨0, by have := hM.two_le_folds; omega⟩
  let k1 : Fin K := ⟨1, hM.two_le_folds⟩
  let D : Ω → Matrix (Fin n) (Fin n) ℝ := antitheticCrossDev M k0 k1
  have hD_meas : Measurable D :=
    measurable_antitheticCrossDev (hM.measurable_M k0) (hM.measurable_M k1)
  have hpt_var (x : Ω) :
      Var[fun z ↦ qPair (Y x, U z); P] =
        (8 * σ ^ 4 / ((K : ℝ) - 1)) * frobeniusSq (symmJacobian Dg (Y x)) +
          (8 * ((K : ℝ) - 1) * σ ^ 4 / (K : ℝ)) *
            ∫ z, (symmJacobian Dg (Y x) * D z * symmJacobian Dg (Y x) * (D z)ᵀ).trace ∂P := by
    dsimp only [qPair, U, D, k0, k1]
    exact variance_quadForm_antitheticOmega hM' (isSymm_symmJacobian Dg (Y x))
  rw [integral_congr_ae (hshift_var.trans hcondVar_formula)]
  simp_rw [hpt_var]
  -- Fubini identification of the independent iterated integral over `(Y, D)`
  have hind_DY : IndepFun D Y P := by
    let M_snd : Fin K →
        EuclideanSpace ℝ (Fin d) × (Fin K → Matrix (Fin n) (Fin d) ℝ) →
          Matrix (Fin n) (Fin d) ℝ :=
      fun k p ↦ p.2 k
    let φD := antitheticCrossDev M_snd k0 k1
    have hφD : Measurable φD := by
      dsimp only [φD]
      exact measurable_antitheticCrossDev (M := M_snd)
        ((measurable_pi_apply k0).comp measurable_snd)
        ((measurable_pi_apply k1).comp measurable_snd)
    have hD_eq : D = φD ∘ fun x ↦ (Z x, fun k ↦ M k x) := by
      ext x i i'
      simp [D, φD, M_snd, antitheticCrossDev_apply]
    rw [hD_eq]
    exact hM.indep_data.comp hφD measurable_id
  have hYD_prod : P.map (fun x ↦ (Y x, D x)) = (P.map Y).prod (P.map D) :=
    (indepFun_iff_map_prod_eq_prod_map_map hY_meas.aemeasurable hD_meas.aemeasurable).mp
      hind_DY.symm
  let goodD : Set (Matrix (Fin n) (Fin n) ℝ) := {A | ∀ i j : Fin n, |A i j| ≤ 2}
  have hgoodD_meas : MeasurableSet goodD := by
    have hentry (i j : Fin n) : Measurable (fun A : Matrix (Fin n) (Fin n) ℝ ↦ A i j) :=
      (measurable_pi_apply j).comp (measurable_pi_apply i)
    have heq : goodD = ⋂ i : Fin n, ⋂ j : Fin n,
        (fun A : Matrix (Fin n) (Fin n) ℝ ↦ |A i j|) ⁻¹' Set.Iic 2 := by
      ext A; simp [goodD]
    rw [heq]
    exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦
      (continuous_abs.measurable.comp (hentry i j)) measurableSet_Iic
  classical
  let D_clamp : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ :=
    fun A ↦ if A ∈ goodD then A else 0
  have hD_clamp_meas : Measurable D_clamp := measurable_id.ite hgoodD_meas measurable_const
  have hD_clamp_le (A : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) : |D_clamp A i j| ≤ 2 := by
    dsimp only [D_clamp]
    split_ifs with hA
    · exact hA i j
    · simp
  have hD_in_good (z : Ω) : D z ∈ goodD :=
    abs_antitheticCrossDev_entry_le_two hM.two_le_folds hM.coisometry k0 k1 z
  let Ψ : EuclideanSpace ℝ (Fin n) × Matrix (Fin n) (Fin n) ℝ → ℝ :=
    fun p ↦ (symmJacobian Dg p.1 * D_clamp p.2 * symmJacobian Dg p.1 * (D_clamp p.2)ᵀ).trace
  have hΨ_meas : Measurable Ψ :=
    measurable_trace_quad ((measurable_symmJacobian hg.measurable_deriv).comp measurable_fst)
      (hD_clamp_meas.comp measurable_snd)
  have hfrob_H_int : Integrable (fun x ↦ frobeniusSq (symmJacobian Dg (Y x))) P :=
    integrable_frobeniusSq_symmJacobian_comp hM.sigma_pos hY hg
  have hfrob_Y_map : Integrable (fun y ↦ frobeniusSq (symmJacobian Dg y)) (P.map Y) := by
    have hm : Measurable (fun y ↦ frobeniusSq (symmJacobian Dg y)) :=
      Finset.measurable_sum Finset.univ fun i _ ↦ Finset.measurable_sum Finset.univ fun j _ ↦
        (((measurable_pi_apply j).comp ((measurable_pi_apply i).comp
          (measurable_symmJacobian hg.measurable_deriv)))).pow_const 2
    exact (integrable_map_measure hm.aestronglyMeasurable hY_meas.aemeasurable).2 hfrob_H_int
  have : IsProbabilityMeasure (P.map D) :=
    ⟨by rw [Measure.map_apply hD_meas MeasurableSet.univ]; simp⟩
  have hΨ_prod_int : Integrable Ψ ((P.map Y).prod (P.map D)) := by
    have hdom : Integrable
        (fun p : EuclideanSpace ℝ (Fin n) × Matrix (Fin n) (Fin n) ℝ ↦
          (4 * (n : ℝ) ^ 4 * frobeniusSq (symmJacobian Dg p.1)) * (1 : ℝ))
        ((P.map Y).prod (P.map D)) :=
      (hfrob_Y_map.const_mul (4 * (n : ℝ) ^ 4)).mul_prod (integrable_const (1 : ℝ))
    refine hdom.mono' hΨ_meas.aestronglyMeasurable (.of_forall fun p ↦ ?_)
    rw [Real.norm_eq_abs, mul_one]
    simpa only [show (2 : ℝ) ^ 2 = 4 by norm_num] using
      abs_trace_quad_le (symmJacobian Dg p.1) (D_clamp p.2) (by norm_num) (hD_clamp_le p.2)
  have hiter_eq (x : Ω) :
      (∫ z, (symmJacobian Dg (Y x) * D z * symmJacobian Dg (Y x) * (D z)ᵀ).trace ∂P) =
        ∫ A, Ψ (Y x, A) ∂(P.map D) := by
    have hm_x : Measurable (fun A ↦ Ψ (Y x, A)) :=
      hΨ_meas.comp (measurable_const.prodMk measurable_id)
    rw [integral_map hD_meas.aemeasurable hm_x.aestronglyMeasurable]
    refine integral_congr_ae (.of_forall fun z ↦ ?_)
    simp [Ψ, D_clamp, hD_in_good z]
  have hiter_int :
      Integrable (fun x ↦
        ∫ z, (symmJacobian Dg (Y x) * D z * symmJacobian Dg (Y x) * (D z)ᵀ).trace ∂P) P := by
    simp_rw [hiter_eq]
    have hg_meas : StronglyMeasurable (fun y ↦ ∫ A, Ψ (y, A) ∂(P.map D)) :=
      hΨ_meas.stronglyMeasurable.integral_prod_right'
    exact (integrable_map_measure hg_meas.aestronglyMeasurable hY_meas.aemeasurable).1
      hΨ_prod_int.integral_prod_left
  have hfubini :
      (∫ x, (∫ z, (symmJacobian Dg (Y x) * D z * symmJacobian Dg (Y x) * (D z)ᵀ).trace ∂P) ∂P) =
        ∫ x, (symmJacobian Dg (Y x) * D x * symmJacobian Dg (Y x) * (D x)ᵀ).trace ∂P := by
    simp_rw [hiter_eq]
    have hg_meas : StronglyMeasurable (fun y ↦ ∫ A, Ψ (y, A) ∂(P.map D)) :=
      hΨ_meas.stronglyMeasurable.integral_prod_right'
    rw [← integral_map hY_meas.aemeasurable hg_meas.aestronglyMeasurable,
      ← integral_prod _ hΨ_prod_int, ← hYD_prod,
      integral_map (hY_meas.prodMk hD_meas).aemeasurable hΨ_meas.aestronglyMeasurable]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    simp [Ψ, D_clamp, hD_in_good x]
  rw [integral_add (hfrob_H_int.const_mul _) (hiter_int.const_mul _),
    integral_const_mul, integral_const_mul, hfubini]

/-- Small-noise variance decomposition under a matrix antithetic randomization scheme:
as `α → 0⁺`, `𝔼[Var[cvEstimator Y (antitheticOmega M Z) g α | Y]]` converges to
`(8 σ⁴ / (K - 1)) 𝔼[frobeniusSq (symmJacobian Dg (Y ·))] +
  (8 (K - 1) σ⁴ / K) 𝔼[tr(symmJacobian Dg (Y ·) * D * symmJacobian Dg (Y ·) * Dᵀ)]`. -/
theorem tendsto_reducibleVariance_matrixAntithetic
    {Ω : Type*} [MeasurableSpace Ω] {n d K : ℕ}
    {P : Measure Ω} {μ : EuclideanSpace ℝ (Fin n)} {σ : ℝ}
    {Y : Ω → EuclideanSpace ℝ (Fin n)}
    {Z : Ω → EuclideanSpace ℝ (Fin d)}
    {M : Fin K → Ω → Matrix (Fin n) (Fin d) ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Dg : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    (hM : IsMatrixAntitheticScheme P Y Z M σ)
    (hY_meas : Measurable Y)
    (hY : HasLaw Y (multivariateGaussian μ (σ ^ 2 • 1)) P)
    (hg : IsWeaklyDiffWithMoments μ σ g Dg) :
    Filter.Tendsto
      (fun α : ℝ ↦ ∫ x,
        Var[cvEstimator Y (antitheticOmega M Z) g α;
          P | MeasurableSpace.comap Y inferInstance] x ∂P)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds ((8 * σ ^ 4 / ((K : ℝ) - 1)) * ∫ x, frobeniusSq (symmJacobian Dg (Y x)) ∂P +
        (8 * ((K : ℝ) - 1) * σ ^ 4 / (K : ℝ)) *
          ∫ x, (symmJacobian Dg (Y x) *
            antitheticCrossDev M ⟨0, by have := hM.two_le_folds; omega⟩ ⟨1, hM.two_le_folds⟩ x *
            symmJacobian Dg (Y x) *
            (antitheticCrossDev M ⟨0, by have := hM.two_le_folds; omega⟩
              ⟨1, hM.two_le_folds⟩ x)ᵀ).trace ∂P)) := by
  rw [← integral_condVar_smoothRegularLimit_matrixAntithetic hM hY_meas hY hg]
  exact tendsto_reducibleVariance_of_rho_eq hM.isExchangeableNormalRandomization hY_meas hY hg rfl

/-- Small-`α` limit functional `lim_{α → 0⁺} 𝔼[Var[cvEstimator Y ω g α | Y]]` of the reducible
variance of `cvEstimator`. -/
def reducibleVarianceLimit {Ω : Type*} [MeasurableSpace Ω] {n K : ℕ}
    (P : Measure Ω)
    (Y : Ω → EuclideanSpace ℝ (Fin n))
    (ω : Fin K → Ω → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) : ℝ :=
  limUnder (nhdsWithin 0 (Set.Ioi 0))
    (fun α : ℝ ↦ ∫ x, Var[cvEstimator Y ω g α; P | MeasurableSpace.comap Y inferInstance] x ∂P)

/-- Unfolding lemma for `reducibleVarianceLimit`. -/
theorem reducibleVarianceLimit_def {Ω : Type*} [MeasurableSpace Ω] {n K : ℕ}
    (P : Measure Ω)
    (Y : Ω → EuclideanSpace ℝ (Fin n))
    (ω : Fin K → Ω → EuclideanSpace ℝ (Fin n)) :
    reducibleVarianceLimit P Y ω = fun g ↦
      limUnder (nhdsWithin 0 (Set.Ioi 0))
        (fun α : ℝ ↦
          ∫ x, Var[cvEstimator Y ω g α; P | MeasurableSpace.comap Y inferInstance] x ∂P) := by
  rfl

/-- Pointwise evaluation of `reducibleVarianceLimit`. -/
@[simp, grind =]
theorem reducibleVarianceLimit_apply {Ω : Type*} [MeasurableSpace Ω] {n K : ℕ}
    (P : Measure Ω)
    (Y : Ω → EuclideanSpace ℝ (Fin n))
    (ω : Fin K → Ω → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    reducibleVarianceLimit P Y ω g =
      limUnder (nhdsWithin 0 (Set.Ioi 0))
        (fun α : ℝ ↦
          ∫ x, Var[cvEstimator Y ω g α; P | MeasurableSpace.comap Y inferInstance] x ∂P) := by
  rfl

/-- At the antithetic equicorrelation `ρ = -(1 / (K - 1))`, `reducibleVarianceLimit` equals
`𝔼[Var[smoothRegularLimit Y ω g Dg | Y]]`. -/
theorem reducibleVarianceLimit_of_rho_eq
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n K : ℕ}
    {μ : EuclideanSpace ℝ (Fin n)} {σ ρ : ℝ}
    {Y : Ω → EuclideanSpace ℝ (Fin n)} {ω : Fin K → Ω → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Dg : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    (hRand : IsExchangeableNormalRandomization P Y ω σ ρ)
    (hY_meas : Measurable Y)
    (hY : HasLaw Y (multivariateGaussian μ (σ ^ 2 • 1)) P)
    (hg : IsWeaklyDiffWithMoments μ σ g Dg)
    (hρ : ρ = -(1 / ((K : ℝ) - 1))) :
    reducibleVarianceLimit P Y ω g =
      ∫ x, Var[smoothRegularLimit Y ω g Dg; P | MeasurableSpace.comap Y inferInstance] x ∂P := by
  have : (nhdsWithin (0 : ℝ) (Set.Ioi 0)).NeBot := nhdsWithin_Ioi_neBot le_rfl
  rw [reducibleVarianceLimit_apply]
  exact (tendsto_reducibleVariance_of_rho_eq hRand hY_meas hY hg hρ).limUnder_eq

/-- Exact formula for `reducibleVarianceLimit` under any `IsMatrixAntitheticScheme`. -/
theorem reducibleVarianceLimit_matrixAntithetic
    {Ω : Type*} [MeasurableSpace Ω] {n d K : ℕ}
    {P : Measure Ω} {μ : EuclideanSpace ℝ (Fin n)} {σ : ℝ}
    {Y : Ω → EuclideanSpace ℝ (Fin n)}
    {Z : Ω → EuclideanSpace ℝ (Fin d)}
    {M : Fin K → Ω → Matrix (Fin n) (Fin d) ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Dg : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    (hM : IsMatrixAntitheticScheme P Y Z M σ)
    (hY_meas : Measurable Y)
    (hY : HasLaw Y (multivariateGaussian μ (σ ^ 2 • 1)) P)
    (hg : IsWeaklyDiffWithMoments μ σ g Dg) :
    reducibleVarianceLimit P Y (antitheticOmega M Z) g =
      (8 * σ ^ 4 / ((K : ℝ) - 1)) * ∫ x, frobeniusSq (symmJacobian Dg (Y x)) ∂P +
        (8 * ((K : ℝ) - 1) * σ ^ 4 / (K : ℝ)) *
          ∫ x, (symmJacobian Dg (Y x) *
            antitheticCrossDev M ⟨0, by have := hM.two_le_folds; omega⟩ ⟨1, hM.two_le_folds⟩ x *
            symmJacobian Dg (Y x) *
            (antitheticCrossDev M ⟨0, by have := hM.two_le_folds; omega⟩
              ⟨1, hM.two_le_folds⟩ x)ᵀ).trace ∂P := by
  have : (nhdsWithin (0 : ℝ) (Set.Ioi 0)).NeBot := nhdsWithin_Ioi_neBot le_rfl
  rw [reducibleVarianceLimit_apply]
  exact (tendsto_reducibleVariance_matrixAntithetic hM hY_meas hY hg).limUnder_eq

/-- When the off-diagonal cross-product deviation vanishes `P`-almost surely,
`reducibleVarianceLimit` simplifies to `(8 σ⁴ / (K - 1)) * 𝔼[frobeniusSq (symmJacobian Dg (Y ·))]`.
-/
theorem reducibleVarianceLimit_eq_of_antitheticCrossDev_ae_zero
    {Ω : Type*} [MeasurableSpace Ω] {n d K : ℕ}
    {P : Measure Ω} {μ : EuclideanSpace ℝ (Fin n)} {σ : ℝ}
    {Y : Ω → EuclideanSpace ℝ (Fin n)}
    {Z : Ω → EuclideanSpace ℝ (Fin d)}
    {M : Fin K → Ω → Matrix (Fin n) (Fin d) ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Dg : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    (hM : IsMatrixAntitheticScheme P Y Z M σ)
    (hY_meas : Measurable Y)
    (hY : HasLaw Y (multivariateGaussian μ (σ ^ 2 • 1)) P)
    (hg : IsWeaklyDiffWithMoments μ σ g Dg)
    (hD0 : ∀ᵐ x ∂P,
      antitheticCrossDev M ⟨0, by have := hM.two_le_folds; omega⟩ ⟨1, hM.two_le_folds⟩ x = 0) :
    reducibleVarianceLimit P Y (antitheticOmega M Z) g =
      (8 * σ ^ 4 / ((K : ℝ) - 1)) * ∫ x, frobeniusSq (symmJacobian Dg (Y x)) ∂P := by
  rw [reducibleVarianceLimit_matrixAntithetic hM hY_meas hY hg]
  have hae :
      (fun x ↦ (symmJacobian Dg (Y x) *
        antitheticCrossDev M ⟨0, by have := hM.two_le_folds; omega⟩ ⟨1, hM.two_le_folds⟩ x *
        symmJacobian Dg (Y x) *
        (antitheticCrossDev M ⟨0, by have := hM.two_le_folds; omega⟩
          ⟨1, hM.two_le_folds⟩ x)ᵀ).trace) =ᵐ[P] 0 := by
    filter_upwards [hD0] with x hx
    rw [hx]
    simp
  rw [integral_congr_ae hae]
  simp

/-- When `antitheticCrossDev` vanishes `P`-a.e. and `𝔼[frobeniusSq (Dg (Y ·))] ≤ 1`,
`reducibleVarianceLimit` is at most `8 σ⁴ / (K - 1)`. -/
theorem reducibleVarianceLimit_le_of_antitheticCrossDev_ae_zero
    {Ω : Type*} [MeasurableSpace Ω] {n d K : ℕ}
    {P : Measure Ω} {μ : EuclideanSpace ℝ (Fin n)} {σ : ℝ}
    {Y : Ω → EuclideanSpace ℝ (Fin n)}
    {Z : Ω → EuclideanSpace ℝ (Fin d)}
    {M : Fin K → Ω → Matrix (Fin n) (Fin d) ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Dg : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    (hM : IsMatrixAntitheticScheme P Y Z M σ)
    (hY_meas : Measurable Y)
    (hY : HasLaw Y (multivariateGaussian μ (σ ^ 2 • 1)) P)
    (hg : IsWeaklyDiffWithMoments μ σ g Dg)
    (hD0 : ∀ᵐ x ∂P,
      antitheticCrossDev M ⟨0, by have := hM.two_le_folds; omega⟩ ⟨1, hM.two_le_folds⟩ x = 0)
    (hnorm : ∫ x, frobeniusSq (Dg (Y x)) ∂P ≤ 1) :
    reducibleVarianceLimit P Y (antitheticOmega M Z) g ≤ 8 * σ ^ 4 / ((K : ℝ) - 1) := by
  have hK1_pos : 0 < (K : ℝ) - 1 := by
    have hk : (2 : ℝ) ≤ K := by exact_mod_cast hM.two_le_folds
    linarith
  have hcoef_nn : 0 ≤ 8 * σ ^ 4 / ((K : ℝ) - 1) :=
    div_nonneg (by positivity) hK1_pos.le
  have hint_le : ∫ x, frobeniusSq (symmJacobian Dg (Y x)) ∂P ≤ 1 := by
    refine (integral_mono (integrable_frobeniusSq_symmJacobian_comp hM.sigma_pos hY hg)
      (integrable_frobeniusSq_deriv_comp hM.sigma_pos hY hg) fun x ↦
        frobeniusSq_symmJacobian_le Dg (Y x)).trans hnorm
  rw [reducibleVarianceLimit_eq_of_antitheticCrossDev_ae_zero hM hY_meas hY hg hD0]
  exact (mul_le_mul_of_nonneg_left hint_le hcoef_nn).trans_eq (mul_one _)

/-- Concrete evaluation of `reducibleVarianceLimit` on the jointly normal centering scheme
`jointNormalMeasure n K σ`. -/
theorem reducibleVarianceLimit_jointNormal
    {n K : ℕ} (hK : 2 ≤ K) {σ : ℝ} (hσ : 0 < σ)
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Dg : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    (hg : IsWeaklyDiffWithMoments 0 σ g Dg) :
    reducibleVarianceLimit (jointNormalMeasure n K σ) (jointNormalY n K)
        (antitheticOmega (jointNormalM n K) (jointNormalZ n K)) g =
      (8 * σ ^ 4 / ((K : ℝ) - 1)) *
        ∫ x, frobeniusSq (symmJacobian Dg (jointNormalY n K x)) ∂(jointNormalMeasure n K σ) := by
  have hscheme := isMatrixAntitheticScheme_jointNormal (n := n) hK hσ
  have hY_law :
      HasLaw (jointNormalY n K) (multivariateGaussian 0 (σ ^ 2 • 1))
        (jointNormalMeasure n K σ) := by
    have : IsProbabilityMeasure (uniformPermMeasure K) := isProbabilityMeasure_uniformPermMeasure K
    refine ⟨(measurable_jointNormalY n K).aemeasurable, ?_⟩
    rw [jointNormalMeasure_def, jointNormalY_def]
    exact measurePreserving_fst.map_eq
  refine reducibleVarianceLimit_eq_of_antitheticCrossDev_ae_zero hscheme
    (measurable_jointNormalY n K) hY_law hg (.of_forall fun x ↦ ?_)
  exact antitheticCrossDev_jointNormalM hK (by simp) x

end ReducibleVarianceDecomposition

end Papers.arxiv_2608_08089
