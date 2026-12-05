module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kurtulus Kidik and Dietmar Bauer, "On the
   relation between Global VAR Models and Matrix Time Series Models with Multiple Terms",
   arXiv:2602.12710 (v1), https://arxiv.org/abs/2602.12710. Original paper copyright (c) 2026
   Kurtulus Kidik and Dietmar Bauer, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Statistics.TimeSeries.WhiteNoise
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2602_12710.MatrixAutoregression

import Mathlib.Analysis.Matrix.Order
import Mathlib.Probability.Independence.Integration

/-!
# Separable Vector White Noise and Single-Term Kronecker Ambiguity

This module formalizes centered second-order vector white noise, its covariance structure under
linear transformations, separable matrix-variate innovation covariance $\Sigma_c \otimes \Sigma_r$,
concrete infinite-product Rademacher realizations, a joint non-degenerate $\mathrm{MAR}_1(1)$
model witness, and the single-term Kronecker scalar-multiple non-identifiability characterization
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2602_12710.IsVectorWhiteNoise`,
  `Papers.arxiv_2602_12710.IsVectorWhiteNoise.isWhiteNoise_coord`,
  `Papers.arxiv_2602_12710.IsVectorWhiteNoise.isSymm`,
  `Papers.arxiv_2602_12710.IsVectorWhiteNoise.posSemidef`,
  `Papers.arxiv_2602_12710.IsVectorWhiteNoise.mulVec`: centered second-order vector white noise,
  coordinatewise bridge to `ProbabilityTheory.IsWhiteNoise`, covariance symmetry and positive
  semidefiniteness, and closure under linear transformations $u_t \mapsto L u_t$.
- `Papers.arxiv_2602_12710.isSymm_kronecker`, `Papers.arxiv_2602_12710.posSemidef_kronecker`,
  `Papers.arxiv_2602_12710.posDef_kronecker`,
  `Papers.arxiv_2602_12710.IsVectorWhiteNoise.cov_entry_of_separable`,
  `Papers.arxiv_2602_12710.IsVectorWhiteNoise.cov_entry_of_one_kronecker_of_ne`,
  `Papers.arxiv_2602_12710.one_kronecker_apply`,
  `Papers.arxiv_2602_12710.exists_isVectorWhiteNoise_separable`,
  `Papers.arxiv_2602_12710.exists_nontrivial_mar_model`: separable innovation covariance
  $\mathbb{V}(u_t) = \Sigma_c \otimes \Sigma_r$, regional uncorrelatedness when $\Sigma_c = I_N$,
  explicit probability-space realizations, and a joint $M = N = 2$ stochastic witness.
- `Papers.arxiv_2602_12710.kronecker_smul_inv_smul`,
  `Papers.arxiv_2602_12710.kronecker_units_inv_smul_smul`,
  `Papers.arxiv_2602_12710.exists_smul_of_kronecker_eq`,
  `Papers.arxiv_2602_12710.kronecker_eq_kronecker_iff`: exact scalar-multiple ambiguity of a
  single nonzero Kronecker product $B \otimes A$.

## Source correspondence

Corresponds to `main.tex`:

- `\label{sec:Intro}`, lines 204–211: `IsVectorWhiteNoise`, `IsVectorWhiteNoise.mulVec`,
  `IsVectorWhiteNoise.cov_entry_of_separable`,
  `IsVectorWhiteNoise.cov_entry_of_one_kronecker_of_ne`, `one_kronecker_apply`,
  `exists_isVectorWhiteNoise_separable`, and `exists_nontrivial_mar_model`.
- `\label{sec:MArJP}`, lines 310–312: `kronecker_smul_inv_smul`, `kronecker_units_inv_smul_smul`,
  `smul_ne_self_of_ne_zero_of_ne_one`, `exists_smul_of_kronecker_eq`, and
  `kronecker_eq_kronecker_iff`.

## Formalization Notes

None.
-/

@[expose] public section

open Matrix MeasureTheory
open scoped Kronecker ProbabilityTheory

namespace Papers.arxiv_2602_12710

universe u v

/-! ### 1. Stochastic Vector White Noise and Separable Matrix-Variate Covariance -/

section VectorWhiteNoise

/-- A discrete-time $\mathbb{R}^\iota$-valued stochastic process `u : ℤ → Ω → ι → ℝ` is centered
second-order vector white noise with contemporaneous covariance matrix `Sigma_u : Matrix ι ι ℝ`
under `μ` if every coordinate belongs to $L^2(\mu)$, has zero expectation, has contemporaneous
covariance $\mathrm{Cov}(u_{t,i}, u_{t,j}) = (\Sigma_u)_{i,j}$ at every time $t$, and has zero
cross-covariance across distinct times $t \ne s$. -/
def IsVectorWhiteNoise {Ω ι : Type*} [MeasurableSpace Ω]
    (u : ℤ → Ω → ι → ℝ) (Sigma_u : Matrix ι ι ℝ) (μ : Measure Ω) : Prop :=
  (∀ t : ℤ, ∀ i : ι, MemLp (fun ω ↦ u t ω i) 2 μ) ∧
    (∀ t : ℤ, ∀ i : ι, ∫ ω, u t ω i ∂μ = 0) ∧
    (∀ t : ℤ, ∀ i j : ι, cov[fun ω ↦ u t ω i, fun ω ↦ u t ω j; μ] = Sigma_u i j) ∧
    (∀ t s : ℤ, ∀ i j : ι, t ≠ s → cov[fun ω ↦ u t ω i, fun ω ↦ u s ω j; μ] = 0)

/-- Definitional equality for `IsVectorWhiteNoise`. -/
lemma isVectorWhiteNoise_def {Ω ι : Type*} [MeasurableSpace Ω]
    (u : ℤ → Ω → ι → ℝ) (Sigma_u : Matrix ι ι ℝ) (μ : Measure Ω) :
    IsVectorWhiteNoise u Sigma_u μ =
      ((∀ t : ℤ, ∀ i : ι, MemLp (fun ω ↦ u t ω i) 2 μ) ∧
        (∀ t : ℤ, ∀ i : ι, ∫ ω, u t ω i ∂μ = 0) ∧
        (∀ t : ℤ, ∀ i j : ι, cov[fun ω ↦ u t ω i, fun ω ↦ u t ω j; μ] = Sigma_u i j) ∧
        (∀ t s : ℤ, ∀ i j : ι, t ≠ s → cov[fun ω ↦ u t ω i, fun ω ↦ u s ω j; μ] = 0)) :=
  rfl

/-- Unfolding equivalence characterizing `IsVectorWhiteNoise`. -/
@[grind =]
lemma isVectorWhiteNoise_iff {Ω ι : Type*} [MeasurableSpace Ω]
    {u : ℤ → Ω → ι → ℝ} {Sigma_u : Matrix ι ι ℝ} {μ : Measure Ω} :
    IsVectorWhiteNoise u Sigma_u μ ↔
      (∀ t : ℤ, ∀ i : ι, MemLp (fun ω ↦ u t ω i) 2 μ) ∧
        (∀ t : ℤ, ∀ i : ι, ∫ ω, u t ω i ∂μ = 0) ∧
        (∀ t : ℤ, ∀ i j : ι, cov[fun ω ↦ u t ω i, fun ω ↦ u t ω j; μ] = Sigma_u i j) ∧
        (∀ t s : ℤ, ∀ i j : ι, t ≠ s → cov[fun ω ↦ u t ω i, fun ω ↦ u s ω j; μ] = 0) :=
  Iff.rfl

/-- Every coordinate of a vector white-noise process belongs to $L^2(\mu)$. -/
lemma IsVectorWhiteNoise.memLp {Ω ι : Type*} [MeasurableSpace Ω]
    {u : ℤ → Ω → ι → ℝ} {Sigma_u : Matrix ι ι ℝ} {μ : Measure Ω}
    (h : IsVectorWhiteNoise u Sigma_u μ) (t : ℤ) (i : ι) :
    MemLp (fun ω ↦ u t ω i) 2 μ :=
  h.1 t i

/-- Every coordinate of a vector white-noise process has expectation zero. -/
lemma IsVectorWhiteNoise.integral_eq_zero {Ω ι : Type*} [MeasurableSpace Ω]
    {u : ℤ → Ω → ι → ℝ} {Sigma_u : Matrix ι ι ℝ} {μ : Measure Ω}
    (h : IsVectorWhiteNoise u Sigma_u μ) (t : ℤ) (i : ι) :
    ∫ ω, u t ω i ∂μ = 0 :=
  h.2.1 t i

/-- Contemporaneous covariance of coordinates `i` and `j` at time `t` equals `Sigma_u i j`. -/
lemma IsVectorWhiteNoise.cov_same_eq {Ω ι : Type*} [MeasurableSpace Ω]
    {u : ℤ → Ω → ι → ℝ} {Sigma_u : Matrix ι ι ℝ} {μ : Measure Ω}
    (h : IsVectorWhiteNoise u Sigma_u μ) (t : ℤ) (i j : ι) :
    cov[fun ω ↦ u t ω i, fun ω ↦ u t ω j; μ] = Sigma_u i j :=
  h.2.2.1 t i j

/-- Cross-covariance of any coordinates `i` and `j` at distinct times `t ≠ s` vanishes. -/
lemma IsVectorWhiteNoise.cov_ne_eq {Ω ι : Type*} [MeasurableSpace Ω]
    {u : ℤ → Ω → ι → ℝ} {Sigma_u : Matrix ι ι ℝ} {μ : Measure Ω}
    (h : IsVectorWhiteNoise u Sigma_u μ) {t s : ℤ} (i j : ι) (hts : t ≠ s) :
    cov[fun ω ↦ u t ω i, fun ω ↦ u s ω j; μ] = 0 :=
  h.2.2.2 t s i j hts

/-- Coordinate `i` of a vector white-noise process has variance `Sigma_u i i` at every time `t`. -/
theorem IsVectorWhiteNoise.variance_coord_eq {Ω ι : Type*} [MeasurableSpace Ω]
    {u : ℤ → Ω → ι → ℝ} {Sigma_u : Matrix ι ι ℝ} {μ : Measure Ω}
    (h : IsVectorWhiteNoise u Sigma_u μ) (t : ℤ) (i : ι) :
    Var[fun ω ↦ u t ω i; μ] = Sigma_u i i := by
  rw [← ProbabilityTheory.covariance_self (h.memLp t i).aemeasurable, h.cov_same_eq t i i]

/-- Every scalar coordinate `i : ι` of a vector white-noise process is a scalar weak white-noise
process (`ProbabilityTheory.IsWhiteNoise`) with variance `Sigma_u i i`. -/
theorem IsVectorWhiteNoise.isWhiteNoise_coord {Ω ι : Type*} [MeasurableSpace Ω]
    {u : ℤ → Ω → ι → ℝ} {Sigma_u : Matrix ι ι ℝ} {μ : Measure Ω}
    (h : IsVectorWhiteNoise u Sigma_u μ) (i : ι) :
    ProbabilityTheory.IsWhiteNoise (fun t ω ↦ u t ω i) (Sigma_u i i) μ :=
  ⟨fun t ↦ h.memLp t i, fun t ↦ h.integral_eq_zero t i,
    fun t ↦ h.variance_coord_eq t i, fun _ _ hts ↦ h.cov_ne_eq i i hts⟩

/-- The covariance matrix `Sigma_u` of a vector white-noise process is uniquely determined by
`(u, μ)`. -/
theorem IsVectorWhiteNoise.covMatrix_unique {Ω ι : Type*} [MeasurableSpace Ω]
    {u : ℤ → Ω → ι → ℝ} {Sigma₁ Sigma₂ : Matrix ι ι ℝ} {μ : Measure Ω}
    (h₁ : IsVectorWhiteNoise u Sigma₁ μ) (h₂ : IsVectorWhiteNoise u Sigma₂ μ) :
    Sigma₁ = Sigma₂ := by
  ext i j
  rw [← h₁.cov_same_eq 0 i j, h₂.cov_same_eq 0 i j]

/-- On a probability space, contemporaneous second moments $\mathbb{E}[u_{t,i} u_{t,j}]$ equal
$(\Sigma_u)_{i,j}$. -/
theorem IsVectorWhiteNoise.integral_mul_same_eq {Ω ι : Type*} [MeasurableSpace Ω]
    {u : ℤ → Ω → ι → ℝ} {Sigma_u : Matrix ι ι ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (h : IsVectorWhiteNoise u Sigma_u μ) (t : ℤ) (i j : ι) :
    ∫ ω, u t ω i * u t ω j ∂μ = Sigma_u i j := by
  have hc := ProbabilityTheory.covariance_eq_sub (h.memLp t i) (h.memLp t j)
  rw [h.cov_same_eq t i j, h.integral_eq_zero t i, h.integral_eq_zero t j,
    zero_mul, sub_zero] at hc
  simpa only [Pi.mul_apply] using hc.symm

/-- On a probability space, distinct-time cross-moments $\mathbb{E}[u_{t,i} u_{s,j}]$ ($t \ne s$)
vanish. -/
theorem IsVectorWhiteNoise.integral_mul_ne_eq_zero {Ω ι : Type*} [MeasurableSpace Ω]
    {u : ℤ → Ω → ι → ℝ} {Sigma_u : Matrix ι ι ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (h : IsVectorWhiteNoise u Sigma_u μ) {t s : ℤ} (i j : ι) (hts : t ≠ s) :
    ∫ ω, u t ω i * u s ω j ∂μ = 0 := by
  have hc := ProbabilityTheory.covariance_eq_sub (h.memLp t i) (h.memLp s j)
  rw [h.cov_ne_eq i j hts, h.integral_eq_zero t i, h.integral_eq_zero s j,
    zero_mul, sub_zero] at hc
  simpa only [Pi.mul_apply] using hc.symm

/-- The covariance matrix `Sigma_u` of any vector white-noise process is symmetric. -/
theorem IsVectorWhiteNoise.isSymm {Ω ι : Type*} [MeasurableSpace Ω]
    {u : ℤ → Ω → ι → ℝ} {Sigma_u : Matrix ι ι ℝ} {μ : Measure Ω}
    (h : IsVectorWhiteNoise u Sigma_u μ) :
    Sigma_u.IsSymm := by
  ext i j
  rw [Matrix.transpose_apply, ← h.cov_same_eq 0 j i, ProbabilityTheory.covariance_comm,
    h.cov_same_eq 0 i j]

/-- On a finite measure space (including any probability space), the covariance matrix `Sigma_u` of
a vector white-noise process is positive semidefinite. -/
theorem IsVectorWhiteNoise.posSemidef {Ω ι : Type*} [MeasurableSpace Ω]
    {u : ℤ → Ω → ι → ℝ} {Sigma_u : Matrix ι ι ℝ} {μ : Measure Ω} [IsFiniteMeasure μ]
    (h : IsVectorWhiteNoise u Sigma_u μ) :
    Sigma_u.PosSemidef := by
  refine ⟨Matrix.isHermitian_iff_isSymm.mpr h.isSymm, fun x ↦ ?_⟩
  have hvar :
      Var[fun ω ↦ ∑ i ∈ x.support, x i * u 0 ω i; μ] =
        x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * Sigma_u i j * xj := by
    rw [ProbabilityTheory.variance_fun_sum' (fun i _ ↦ (h.memLp 0 i).const_mul (x i))]
    simp only [Finsupp.sum, star_trivial]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [ProbabilityTheory.covariance_const_mul_left, ProbabilityTheory.covariance_const_mul_right,
      h.cov_same_eq 0 i j]
    ring
  rw [← hvar]
  exact ProbabilityTheory.variance_nonneg _ μ

/-- Linear transformation of vector white noise: if `u` is vector white noise with covariance
`Sigma_u` on a finite measure space and `L : Matrix κ ι ℝ`, then `fun t ω ↦ L *ᵥ u t ω` is vector
white noise with covariance `L * Sigma_u * Lᵀ`. -/
theorem IsVectorWhiteNoise.mulVec {Ω ι κ : Type*} [MeasurableSpace Ω] [Fintype ι]
    {u : ℤ → Ω → ι → ℝ} {Sigma_u : Matrix ι ι ℝ} {μ : Measure Ω} [IsFiniteMeasure μ]
    (h : IsVectorWhiteNoise u Sigma_u μ) (L : Matrix κ ι ℝ) :
    IsVectorWhiteNoise (fun t ω ↦ L *ᵥ u t ω) (L * Sigma_u * Lᵀ) μ := by
  have hterm : ∀ (t : ℤ) (k : κ) (i : ι), MemLp (fun ω ↦ L k i * u t ω i) 2 μ :=
    fun t k i ↦ (h.memLp t i).const_mul (L k i)
  have hfun : ∀ (t : ℤ) (k : κ),
      (fun ω ↦ (L *ᵥ u t ω) k) = fun ω ↦ ∑ i : ι, L k i * u t ω i := by
    intro t k
    ext ω
    simp [Matrix.mulVec, dotProduct]
  have hint_sum : ∀ (s : Finset ι) (t : ℤ) (k : κ),
      ∫ ω, (∑ i ∈ s, L k i * u t ω i) ∂μ = ∑ i ∈ s, ∫ ω, L k i * u t ω i ∂μ := by
    intro s t k
    classical
    induction s using Finset.induction with
    | empty => simp
    | insert i s his ih =>
      have hsplit : (fun ω ↦ ∑ j ∈ insert i s, L k j * u t ω j) =
          (fun ω ↦ L k i * u t ω i + ∑ j ∈ s, L k j * u t ω j) := by
        ext ω
        exact Finset.sum_insert his
      have hint_s : Integrable (fun ω ↦ ∑ j ∈ s, L k j * u t ω j) μ := by
        have heq : (fun ω ↦ ∑ j ∈ s, L k j * u t ω j) =
            ∑ j ∈ s, fun ω ↦ L k j * u t ω j := by
          ext ω
          simp
        rw [heq]
        exact (memLp_finsetSum' s fun j _ ↦ hterm t k j).integrable one_le_two
      rw [hsplit, integral_add ((hterm t k i).integrable one_le_two) hint_s,
        Finset.sum_insert his, ih]
  refine ⟨fun t k ↦ ?_, fun t k ↦ ?_, fun t k₁ k₂ ↦ ?_, fun t s k₁ k₂ hts ↦ ?_⟩
  · have heq : (fun ω ↦ (L *ᵥ u t ω) k) = ∑ i : ι, fun ω ↦ L k i * u t ω i := by
      rw [hfun t k]
      ext ω
      simp
    rw [heq]
    exact memLp_finsetSum' Finset.univ fun i _ ↦ hterm t k i
  · rw [hfun t k, hint_sum Finset.univ t k]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [integral_const_mul, h.integral_eq_zero t i, mul_zero]
  · rw [hfun t k₁, hfun t k₂,
      ProbabilityTheory.covariance_fun_sum_fun_sum (hterm t k₁) (hterm t k₂), Matrix.mul_assoc]
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [ProbabilityTheory.covariance_const_mul_left, ProbabilityTheory.covariance_const_mul_right,
      h.cov_same_eq t i j]
    ring
  · rw [hfun t k₁, hfun s k₂,
      ProbabilityTheory.covariance_fun_sum_fun_sum (hterm t k₁) (hterm s k₂)]
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
    rw [ProbabilityTheory.covariance_const_mul_left, ProbabilityTheory.covariance_const_mul_right,
      h.cov_ne_eq i j hts, mul_zero, mul_zero]

/-! #### Separable Covariance Structure $\Sigma_c \otimes \Sigma_r$ -/

/-- The Kronecker product of two symmetric matrices is symmetric. -/
theorem isSymm_kronecker {m n R : Type*} [Mul R] {Sigma_c : Matrix n n R} {Sigma_r : Matrix m m R}
    (hSigma_c : Sigma_c.IsSymm) (hSigma_r : Sigma_r.IsSymm) :
    (Sigma_c ⊗ₖ Sigma_r).IsSymm := by
  rw [Matrix.IsSymm, ← Matrix.kroneckerMap_transpose, hSigma_c.eq, hSigma_r.eq]

/-- The Kronecker product of two real positive-semidefinite matrices is positive semidefinite. -/
theorem posSemidef_kronecker {m n : Type*} [Finite m] [Finite n]
    {Sigma_c : Matrix n n ℝ} {Sigma_r : Matrix m m ℝ}
    (hSigma_c : Sigma_c.PosSemidef) (hSigma_r : Sigma_r.PosSemidef) :
    (Sigma_c ⊗ₖ Sigma_r).PosSemidef :=
  Matrix.PosSemidef.kronecker hSigma_c hSigma_r

/-- The Kronecker product of two real positive-definite matrices is positive definite. -/
theorem posDef_kronecker {m n : Type*} [Finite m] [Finite n]
    {Sigma_c : Matrix n n ℝ} {Sigma_r : Matrix m m ℝ}
    (hSigma_c : Sigma_c.PosDef) (hSigma_r : Sigma_r.PosDef) :
    (Sigma_c ⊗ₖ Sigma_r).PosDef :=
  Matrix.PosDef.kronecker hSigma_c hSigma_r

/-- Entrywise contemporaneous covariance under separable innovation covariance
$\mathbb{V}(\mathrm{vec}(U_t)) = \Sigma_c \otimes \Sigma_r$:
$\mathrm{Cov}(U_{t,m_1,n_1}, U_{t,m_2,n_2}) = (\Sigma_c)_{n_1,n_2} (\Sigma_r)_{m_1,m_2}$. -/
theorem IsVectorWhiteNoise.cov_entry_of_separable {Ω m n : Type*} [MeasurableSpace Ω]
    {U : ℤ → Ω → Matrix m n ℝ} {Sigma_c : Matrix n n ℝ} {Sigma_r : Matrix m m ℝ} {μ : Measure Ω}
    (h : IsVectorWhiteNoise (fun t ω ↦ (U t ω).vec) (Sigma_c ⊗ₖ Sigma_r) μ)
    (t : ℤ) (n₁ n₂ : n) (m₁ m₂ : m) :
    cov[fun ω ↦ U t ω m₁ n₁, fun ω ↦ U t ω m₂ n₂; μ] = Sigma_c n₁ n₂ * Sigma_r m₁ m₂ :=
  h.cov_same_eq t (n₁, m₁) (n₂, m₂)

/-- Entrywise cross-time covariance of `U` vanishes for `t ≠ s` whenever its vectorization is
vector white noise. -/
theorem IsVectorWhiteNoise.cov_entry_ne_zero {Ω m n : Type*} [MeasurableSpace Ω]
    {U : ℤ → Ω → Matrix m n ℝ} {Sigma_u : Matrix (n × m) (n × m) ℝ} {μ : Measure Ω}
    (h : IsVectorWhiteNoise (fun t ω ↦ (U t ω).vec) Sigma_u μ)
    {t s : ℤ} (n₁ n₂ : n) (m₁ m₂ : m) (hts : t ≠ s) :
    cov[fun ω ↦ U t ω m₁ n₁, fun ω ↦ U s ω m₂ n₂; μ] = 0 :=
  h.cov_ne_eq (n₁, m₁) (n₂, m₂) hts

/-- Block-diagonal entry formula for the leading separable covariance case $I_N \otimes \Sigma_r$:
diagonal regional blocks ($n_1 = n_2$) equal $\Sigma_r$ and off-diagonal blocks ($n_1 \ne n_2$)
vanish. -/
@[grind =]
theorem one_kronecker_apply {m n R : Type*} [DecidableEq n] [MulZeroOneClass R]
    (Sigma_r : Matrix m m R) (n₁ n₂ : n) (m₁ m₂ : m) :
    ((1 : Matrix n n R) ⊗ₖ Sigma_r) (n₁, m₁) (n₂, m₂) =
      if n₁ = n₂ then Sigma_r m₁ m₂ else 0 := by
  rw [Matrix.kronecker_apply, Matrix.one_apply]
  split_ifs <;> simp

/-- In the leading separable case $\Sigma_c = I_N$, innovations from distinct regions $n_1 \ne n_2$
are contemporaneously uncorrelated. -/
theorem IsVectorWhiteNoise.cov_entry_of_one_kronecker_of_ne {Ω m n : Type*} [MeasurableSpace Ω]
    [DecidableEq n] {U : ℤ → Ω → Matrix m n ℝ} {Sigma_r : Matrix m m ℝ} {μ : Measure Ω}
    (h : IsVectorWhiteNoise (fun t ω ↦ (U t ω).vec) ((1 : Matrix n n ℝ) ⊗ₖ Sigma_r) μ)
    (t : ℤ) {n₁ n₂ : n} (hne : n₁ ≠ n₂) (m₁ m₂ : m) :
    cov[fun ω ↦ U t ω m₁ n₁, fun ω ↦ U t ω m₂ n₂; μ] = 0 := by
  rw [h.cov_entry_of_separable t n₁ n₂ m₁ m₂, Matrix.one_apply_ne hne, zero_mul]

/-- In the leading separable case $\Sigma_c = I_N$, each region `i : n` has innovation vector
process $U_{t,:,i}$ satisfying `IsVectorWhiteNoise` with covariance matrix `Sigma_r`. -/
theorem IsVectorWhiteNoise.region_of_one_kronecker {Ω m n : Type*} [MeasurableSpace Ω]
    [DecidableEq n] {U : ℤ → Ω → Matrix m n ℝ} {Sigma_r : Matrix m m ℝ} {μ : Measure Ω}
    (h : IsVectorWhiteNoise (fun t ω ↦ (U t ω).vec) ((1 : Matrix n n ℝ) ⊗ₖ Sigma_r) μ) (i : n) :
    IsVectorWhiteNoise (fun t ω v ↦ U t ω v i) Sigma_r μ := by
  refine ⟨fun t v ↦ h.memLp t (i, v), fun t v ↦ h.integral_eq_zero t (i, v),
    fun t v₁ v₂ ↦ ?_, fun t s v₁ v₂ hts ↦ h.cov_ne_eq (i, v₁) (i, v₂) hts⟩
  rw [h.cov_entry_of_separable t i i v₁ v₂, Matrix.one_apply_eq, one_mul]

/-! #### Concrete Probability-Space Realization of Separable Vector White Noise -/

/-- Coordinate Rademacher vector process $\varepsilon_{t,i}(\omega) = \pm 1$ on the product sample
space `(ℤ × Option ι) → Bool` (whose `none` coordinate guarantees nontriviality even when `ι` is
empty). -/
def rademacherVectorProcess {ι : Type*} (t : ℤ) (ω : ℤ × Option ι → Bool) (i : ι) : ℝ :=
  if ω (t, some i) then 1 else -1

/-- Definitional equality for `rademacherVectorProcess`. -/
lemma rademacherVectorProcess_def {ι : Type*} :
    rademacherVectorProcess (ι := ι) =
      fun t ω i ↦ if ω (t, some i) then (1 : ℝ) else -1 :=
  rfl

/-- Pointwise evaluation of `rademacherVectorProcess`. -/
@[simp, grind =]
lemma rademacherVectorProcess_apply {ι : Type*} (t : ℤ) (ω : ℤ × Option ι → Bool) (i : ι) :
    rademacherVectorProcess t ω i = if ω (t, some i) then 1 else -1 :=
  rfl

/-- `rademacherVectorProcess` under the infinite fair-coin product measure on
`(ℤ × Option ι) → Bool` is centered vector white noise with identity covariance matrix `1`. -/
theorem isVectorWhiteNoise_rademacherVectorProcess {ι : Type*} [DecidableEq ι] :
    IsVectorWhiteNoise (rademacherVectorProcess (ι := ι)) (1 : Matrix ι ι ℝ)
      (Measure.infinitePi (fun _ : ℤ × Option ι ↦ ProbabilityTheory.fairCoinMeasure)) := by
  let μ : Measure (ℤ × Option ι → Bool) :=
    Measure.infinitePi (fun _ : ℤ × Option ι ↦ ProbabilityTheory.fairCoinMeasure)
  have hprob : IsProbabilityMeasure μ := inferInstance
  let φ : Bool → ℝ := fun b ↦ if b then 1 else -1
  have hφ : Measurable φ := Measurable.of_discrete
  have hmeas : ∀ (t : ℤ) (i : ι), Measurable (fun ω ↦ rademacherVectorProcess t ω i) :=
    fun t i ↦ hφ.comp (measurable_pi_apply (t, some i))
  have hL2 : ∀ (t : ℤ) (i : ι), MemLp (fun ω ↦ rademacherVectorProcess t ω i) 2 μ := by
    intro t i
    refine MemLp.of_bound (hmeas t i).aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs, rademacherVectorProcess_apply]
    cases ω (t, some i) <;> norm_num
  have hmean : ∀ (t : ℤ) (i : ι), ∫ ω, rademacherVectorProcess t ω i ∂μ = 0 := by
    intro t i
    have hmap : μ.map (fun ω : ℤ × Option ι → Bool ↦ ω (t, some i)) =
        ProbabilityTheory.fairCoinMeasure :=
      Measure.infinitePi_map_eval (fun _ : ℤ × Option ι ↦ ProbabilityTheory.fairCoinMeasure)
        (t, some i)
    have hint : ∫ ω, φ (ω (t, some i)) ∂μ = ∫ b, φ b ∂ProbabilityTheory.fairCoinMeasure := by
      rw [← hmap, integral_map (measurable_pi_apply (t, some i)).aemeasurable
        hφ.aestronglyMeasurable]
    have hval : ∫ b, φ b ∂ProbabilityTheory.fairCoinMeasure = 0 := by
      rw [ProbabilityTheory.integral_fairCoinMeasure]
      simp only [φ]
      norm_num
    simpa only [φ, rademacherVectorProcess_apply] using hint.trans hval
  have hind : ProbabilityTheory.iIndepFun
      (fun (p : ℤ × Option ι) (ω : ℤ × Option ι → Bool) ↦ φ (ω p)) μ :=
    ProbabilityTheory.iIndepFun_infinitePi
      (P := fun _ : ℤ × Option ι ↦ ProbabilityTheory.fairCoinMeasure)
      (X := fun _ : ℤ × Option ι ↦ φ) (fun _ ↦ hφ)
  have hcov_same : ∀ (t : ℤ) (i j : ι),
      cov[fun ω ↦ rademacherVectorProcess t ω i,
          fun ω ↦ rademacherVectorProcess t ω j; μ] = (1 : Matrix ι ι ℝ) i j := by
    intro t i j
    by_cases hij : i = j
    · subst hij
      rw [Matrix.one_apply_eq, ProbabilityTheory.covariance_self (hL2 t i).aemeasurable,
        ProbabilityTheory.variance_eq_sub (hL2 t i), hmean t i]
      have hsq : (fun ω : ℤ × Option ι → Bool ↦ (rademacherVectorProcess t ω i) ^ 2) =
          fun _ ↦ (1 : ℝ) := by
        ext ω
        rw [rademacherVectorProcess_apply]
        cases ω (t, some i) <;> norm_num
      simp only [Pi.pow_apply, hsq, integral_const, probReal_univ, smul_eq_mul, mul_one,
        ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero]
    · rw [Matrix.one_apply_ne hij]
      have hne : ((t, some i) : ℤ × Option ι) ≠ (t, some j) := by
        simp [hij]
      exact (hind.indepFun hne).covariance_eq_zero (hL2 t i) (hL2 t j)
  have hcov_ne : ∀ (t s : ℤ) (i j : ι), t ≠ s →
      cov[fun ω ↦ rademacherVectorProcess t ω i,
          fun ω ↦ rademacherVectorProcess s ω j; μ] = 0 := by
    intro t s i j hts
    have hne : ((t, some i) : ℤ × Option ι) ≠ (s, some j) := fun h ↦ hts (congr_arg Prod.fst h)
    exact (hind.indepFun hne).covariance_eq_zero (hL2 t i) (hL2 s j)
  exact ⟨hL2, hmean, hcov_same, hcov_ne⟩

open scoped MatrixOrder in
private lemma exists_mul_transpose_self_of_posSemidef {ι : Type*} [Fintype ι]
    {Sigma_u : Matrix ι ι ℝ} (hSigma_u : Sigma_u.PosSemidef) :
    ∃ L : Matrix ι ι ℝ, L * Lᵀ = Sigma_u := by
  classical
  obtain ⟨a, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hSigma_u.nonneg
  refine ⟨aᵀ, ?_⟩
  rw [Matrix.transpose_transpose, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial]

/-- Every finite-dimensional positive-semidefinite real matrix `Sigma_u` is the covariance matrix of
a centered vector white-noise process on a nontrivial probability space. -/
theorem exists_isVectorWhiteNoise {ι : Type u} [Finite ι]
    {Sigma_u : Matrix ι ι ℝ} (hSigma_u : Sigma_u.PosSemidef) :
    ∃ (Ω : Type u) (mΩ : MeasurableSpace Ω) (μ : @Measure Ω mΩ)
      (u : ℤ → Ω → ι → ℝ),
      Nontrivial Ω ∧ @IsProbabilityMeasure Ω mΩ μ ∧ IsVectorWhiteNoise u Sigma_u μ := by
  classical
  have _ : Fintype ι := Fintype.ofFinite ι
  obtain ⟨L, hL⟩ := exists_mul_transpose_self_of_posSemidef hSigma_u
  let Ω : Type u := ℤ × Option ι → Bool
  let μ : Measure Ω :=
    Measure.infinitePi (fun _ : ℤ × Option ι ↦ ProbabilityTheory.fairCoinMeasure)
  have hprob : IsProbabilityMeasure μ := inferInstance
  have hnontriv : Nontrivial Ω :=
    ⟨fun _ ↦ true, fun _ ↦ false, fun h ↦ by simpa using congr_fun h (0, none)⟩
  have hwn := isVectorWhiteNoise_rademacherVectorProcess (ι := ι).mulVec L
  rw [Matrix.mul_one, hL] at hwn
  exact ⟨Ω, inferInstance, μ, fun t ω ↦ L *ᵥ rademacherVectorProcess t ω, hnontriv, hprob, hwn⟩

/-- Concrete probability-space witness for separable matrix-variate white noise: for any finite
index types `m, n` and any positive-semidefinite matrices `Sigma_c : Matrix n n ℝ` and
`Sigma_r : Matrix m m ℝ`, there exist a nontrivial probability space `(Ω, μ)` and a matrix
innovation process `U : ℤ → Ω → Matrix m n ℝ` whose columnwise vectorization satisfies
`IsVectorWhiteNoise (fun t ω ↦ (U t ω).vec) (Sigma_c ⊗ₖ Sigma_r) μ`. -/
theorem exists_isVectorWhiteNoise_separable {m : Type u} {n : Type v} [Finite m] [Finite n]
    {Sigma_c : Matrix n n ℝ} {Sigma_r : Matrix m m ℝ}
    (hSigma_c : Sigma_c.PosSemidef) (hSigma_r : Sigma_r.PosSemidef) :
    ∃ (Ω : Type (max u v)) (mΩ : MeasurableSpace Ω) (μ : @Measure Ω mΩ)
      (U : ℤ → Ω → Matrix m n ℝ),
      Nontrivial Ω ∧ @IsProbabilityMeasure Ω mΩ μ ∧
        IsVectorWhiteNoise (fun t ω ↦ (U t ω).vec) (Sigma_c ⊗ₖ Sigma_r) μ := by
  obtain ⟨Ω, mΩ, μ, u, hnontriv, hprob, hu⟩ :=
    exists_isVectorWhiteNoise (posSemidef_kronecker hSigma_c hSigma_r)
  let U : ℤ → Ω → Matrix m n ℝ := fun t ω ↦ Matrix.of fun v i ↦ u t ω (i, v)
  have hvec : (fun t ω ↦ (U t ω).vec) = u := rfl
  exact ⟨Ω, mΩ, μ, U, hnontriv, hprob, hvec ▸ hu⟩

/-- Joint intended-domain non-vacuity witness: on multi-variable ($M = 2$), multi-region ($N = 2$)
matrices with lag order $p = 1$, there exist nonzero coefficient matrices $A_0, B_0$, positive
definite separable covariance factors $\Sigma_c, \Sigma_r$, a nontrivial probability space
$(\Omega, \mu)$, and stochastic matrix processes $U, Y$ jointly satisfying `SatisfiesMAR`,
`SatisfiesVAR` on vectorizations, and `IsVectorWhiteNoise` with positive-definite covariance
$\Sigma_c \otimes \Sigma_r$. -/
theorem exists_nontrivial_mar_model :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (μ : @Measure Ω mΩ)
      (A : (r : Fin 1) → Fin 1 → Matrix (Fin 2) (Fin 2) ℝ)
      (B : (r : Fin 1) → Fin 1 → Matrix (Fin 2) (Fin 2) ℝ)
      (Sigma_c Sigma_r : Matrix (Fin 2) (Fin 2) ℝ)
      (U Y : ℤ → Ω → Matrix (Fin 2) (Fin 2) ℝ),
      Nontrivial Ω ∧ @IsProbabilityMeasure Ω mΩ μ ∧
        A 0 0 ≠ 0 ∧ B 0 0 ≠ 0 ∧
        Sigma_c.PosDef ∧ Sigma_r.PosDef ∧ (Sigma_c ⊗ₖ Sigma_r).PosDef ∧
        (∀ ω, SatisfiesMAR A B (fun t ↦ U t ω) (fun t ↦ Y t ω)) ∧
        (∀ ω, SatisfiesVAR (marLagMatrix A B) (fun t ↦ (U t ω).vec) (fun t ↦ (Y t ω).vec)) ∧
        IsVectorWhiteNoise (fun t ω ↦ (U t ω).vec) (Sigma_c ⊗ₖ Sigma_r) μ := by
  let A₀ : Matrix (Fin 2) (Fin 2) ℝ := !![0, 0; 1, 0]
  let B₀ : Matrix (Fin 2) (Fin 2) ℝ := !![1, 2; 0, 1]
  have hA₀ : A₀ ≠ 0 := fun h ↦ one_ne_zero (congr_fun (congr_fun h 1) 0)
  have hB₀ : B₀ ≠ 0 := fun h ↦ one_ne_zero (congr_fun (congr_fun h 0) 0)
  have hA₀_sq : A₀ * A₀ = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A₀, Matrix.mul_apply, Fin.sum_univ_two]
  have hPos : (1 : Matrix (Fin 2) (Fin 2) ℝ).PosDef := Matrix.PosDef.one
  obtain ⟨Ω, mΩ, μ, U, hnontriv, hprob, hU⟩ :=
    exists_isVectorWhiteNoise_separable hPos.posSemidef hPos.posSemidef
  let A : (r : Fin 1) → Fin 1 → Matrix (Fin 2) (Fin 2) ℝ := fun _ _ ↦ A₀
  let B : (r : Fin 1) → Fin 1 → Matrix (Fin 2) (Fin 2) ℝ := fun _ _ ↦ B₀
  let Y : ℤ → Ω → Matrix (Fin 2) (Fin 2) ℝ := fun t ω ↦ A₀ * U (t - 1) ω * B₀ᵀ + U t ω
  have hMAR : ∀ ω : Ω, SatisfiesMAR A B (fun t ↦ U t ω) (fun t ↦ Y t ω) := by
    intro ω t
    simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.val_zero, CharP.cast_eq_zero,
      zero_add, Finset.sum_singleton, A, B, Y]
    have hnil : A₀ * (A₀ * U (t - 1 - 1) ω * B₀ᵀ + U (t - 1) ω) * B₀ᵀ =
        A₀ * U (t - 1) ω * B₀ᵀ := by
      simp only [Matrix.mul_add, ← Matrix.mul_assoc, hA₀_sq, Matrix.zero_mul, zero_add]
    rw [hnil]
  exact ⟨Ω, mΩ, μ, A, B, 1, 1, U, Y, hnontriv, hprob, hA₀, hB₀, hPos, hPos,
    posDef_kronecker hPos hPos, hMAR,
    (forall_satisfiesMAR_iff_forall_satisfiesVAR_vec A B U Y).mp hMAR, hU⟩

end VectorWhiteNoise

/-! ### 2. Single-Term Kronecker Scale Ambiguity -/

section KroneckerScaleAmbiguity

/-- Over any commutative semiring, rescaling `A` by a unit `c : Rˣ` and `B` by `c⁻¹` leaves the
Kronecker product `B ⊗ₖ A` invariant. -/
@[simp, grind =]
theorem kronecker_units_inv_smul_smul {m₁ m₂ n₁ n₂ R : Type*} [CommSemiring R]
    (c : Rˣ) (A : Matrix m₁ m₂ R) (B : Matrix n₁ n₂ R) :
    (c⁻¹ • B) ⊗ₖ (c • A) = B ⊗ₖ A := by
  rw [Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul, inv_mul_cancel, one_smul]

/-- Over a field `K`, rescaling `A` by any nonzero scalar `c ≠ 0` and `B` by `c⁻¹` leaves the
Kronecker product `B ⊗ₖ A` invariant: $(c^{-1} B) \otimes (c A) = B \otimes A$. -/
theorem kronecker_smul_inv_smul {m₁ m₂ n₁ n₂ K : Type*} [Field K]
    {c : K} (hc : c ≠ 0) (A : Matrix m₁ m₂ K) (B : Matrix n₁ n₂ K) :
    (c⁻¹ • B) ⊗ₖ (c • A) = B ⊗ₖ A := by
  rw [Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul, inv_mul_cancel₀ hc, one_smul]

/-- Multiplying a nonzero matrix over a division ring by a scalar `c ≠ 1` produces a distinct
matrix `c • A ≠ A`. -/
theorem smul_ne_self_of_ne_zero_of_ne_one {m₁ m₂ K : Type*} [DivisionRing K]
    {A : Matrix m₁ m₂ K} (hA : A ≠ 0) {c : K} (hc : c ≠ 1) :
    c • A ≠ A := by
  intro h
  have hex : ∃ i j, A i j ≠ 0 := by
    by_contra! hzero
    exact hA (Matrix.ext hzero)
  obtain ⟨i, j, hij⟩ := hex
  have hij_eq : c * A i j = 1 * A i j := by
    simpa only [Matrix.smul_apply, smul_eq_mul, one_mul] using congr_fun (congr_fun h i) j
  exact hc (mul_right_cancel₀ hij hij_eq)

/-- Converse scalar-multiple characterization for nonzero Kronecker products over a field: if
$A_1 \ne 0$, $B_1 \ne 0$, and $B_1 \otimes A_1 = B_2 \otimes A_2$, then there exists a nonzero
scalar $c \in K$ such that $A_2 = c A_1$ and $B_2 = c^{-1} B_1$. -/
theorem exists_smul_of_kronecker_eq {m₁ m₂ n₁ n₂ K : Type*} [Field K]
    {A₁ A₂ : Matrix m₁ m₂ K} {B₁ B₂ : Matrix n₁ n₂ K}
    (hA₁ : A₁ ≠ 0) (hB₁ : B₁ ≠ 0) (h : B₁ ⊗ₖ A₁ = B₂ ⊗ₖ A₂) :
    ∃ c : K, c ≠ 0 ∧ A₂ = c • A₁ ∧ B₂ = c⁻¹ • B₁ := by
  have hexA : ∃ i₀ j₀, A₁ i₀ j₀ ≠ 0 := by
    by_contra! hzero
    exact hA₁ (Matrix.ext hzero)
  have hexB : ∃ k₀ l₀, B₁ k₀ l₀ ≠ 0 := by
    by_contra! hzero
    exact hB₁ (Matrix.ext hzero)
  obtain ⟨i₀, j₀, hA₀⟩ := hexA
  obtain ⟨k₀, l₀, hB₀⟩ := hexB
  have hentry : ∀ k l i j, B₁ k l * A₁ i j = B₂ k l * A₂ i j := fun k l i j ↦ by
    simpa only [Matrix.kronecker_apply] using congr_fun (congr_fun h (k, i)) (l, j)
  have hprod_ne : B₂ k₀ l₀ * A₂ i₀ j₀ ≠ 0 := hentry k₀ l₀ i₀ j₀ ▸ mul_ne_zero hB₀ hA₀
  have hB₂₀ : B₂ k₀ l₀ ≠ 0 := left_ne_zero_of_mul hprod_ne
  have hA₂₀ : A₂ i₀ j₀ ≠ 0 := right_ne_zero_of_mul hprod_ne
  let c : K := A₂ i₀ j₀ * (A₁ i₀ j₀)⁻¹
  have hc : c ≠ 0 := mul_ne_zero hA₂₀ (inv_ne_zero hA₀)
  have hBc : B₂ k₀ l₀ * c = B₁ k₀ l₀ := by
    calc
      B₂ k₀ l₀ * (A₂ i₀ j₀ * (A₁ i₀ j₀)⁻¹) = (B₂ k₀ l₀ * A₂ i₀ j₀) * (A₁ i₀ j₀)⁻¹ :=
        (mul_assoc _ _ _).symm
      _ = (B₁ k₀ l₀ * A₁ i₀ j₀) * (A₁ i₀ j₀)⁻¹ := by rw [← hentry k₀ l₀ i₀ j₀]
      _ = B₁ k₀ l₀ := mul_inv_cancel_right₀ hA₀ (B₁ k₀ l₀)
  refine ⟨c, hc, ?_, ?_⟩
  · ext i j
    rw [Matrix.smul_apply, smul_eq_mul]
    apply mul_left_cancel₀ hB₂₀
    rw [← hentry k₀ l₀ i j, ← mul_assoc, hBc]
  · ext k l
    rw [Matrix.smul_apply, smul_eq_mul]
    have hA₂_ij : A₂ i₀ j₀ = c * A₁ i₀ j₀ := inv_mul_cancel_right₀ hA₀ (A₂ i₀ j₀) |>.symm
    have hBkl : B₁ k l = B₂ k l * c := by
      apply mul_right_cancel₀ hA₀
      calc
        B₁ k l * A₁ i₀ j₀ = B₂ k l * A₂ i₀ j₀ := hentry k l i₀ j₀
        _ = B₂ k l * (c * A₁ i₀ j₀) := by rw [hA₂_ij]
        _ = (B₂ k l * c) * A₁ i₀ j₀ := (mul_assoc _ _ _).symm
    rw [hBkl, mul_comm (B₂ k l) c, inv_mul_cancel_left₀ hc]

/-- Complete characterization of Kronecker product equality for nonzero factors over a field:
$B_1 \otimes A_1 = B_2 \otimes A_2$ if and only if $(A_2, B_2) = (c A_1, c^{-1} B_1)$ for some
nonzero scalar $c \in K$. -/
theorem kronecker_eq_kronecker_iff {m₁ m₂ n₁ n₂ K : Type*} [Field K]
    {A₁ A₂ : Matrix m₁ m₂ K} {B₁ B₂ : Matrix n₁ n₂ K}
    (hA₁ : A₁ ≠ 0) (hB₁ : B₁ ≠ 0) :
    B₁ ⊗ₖ A₁ = B₂ ⊗ₖ A₂ ↔ ∃ c : K, c ≠ 0 ∧ A₂ = c • A₁ ∧ B₂ = c⁻¹ • B₁ := by
  refine ⟨exists_smul_of_kronecker_eq hA₁ hB₁, ?_⟩
  rintro ⟨c, hc, rfl, rfl⟩
  exact (kronecker_smul_inv_smul hc A₁ B₁).symm

end KroneckerScaleAmbiguity

end Papers.arxiv_2602_12710
