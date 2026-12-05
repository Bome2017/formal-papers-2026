module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Devran Kara, "Reinforcement Learning
   with Function Approximation for Non-Markov Processes", arXiv:2601.00151 (v1),
   https://arxiv.org/abs/2601.00151. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Martingale.Basic
public import PaperLib.Probability.StochasticApproximation.StepSize
public import PaperLib.Statistics.TimeSeries.Mixing

/-!
# Core Stochastic Approximation and Mixing Definitions for Non-Markov Processes

Formalizes the shared matrix norms, Poisson/Gordin series, strong $\alpha$-mixing coefficients,
and linear stochastic-approximation recursions and stopping times from `arXiv:2601.00151v1`
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2601_00151.spectralNorm`, `Papers.arxiv_2601_00151.frobeniusNorm`:
  Euclidean spectral operator norm and Frobenius norm on `Matrix (Fin d) (Fin d) ℝ`.
- `Papers.arxiv_2601_00151.ennrealGordinMatrixSum`,
  `Papers.arxiv_2601_00151.ennrealGordinVecSum`,
  `Papers.arxiv_2601_00151.IsPoissonErgodic`: Poisson/Gordin ergodicity condition for
  non-Markov processes with `ℝ≥0∞`-guarded series tails.
- `Papers.arxiv_2601_00151.natStrongMixingCoeff`,
  `Papers.arxiv_2601_00151.IsMixingAssmp`: strong $\alpha$-mixing coefficients and summable
  square-root mixing hypothesis.
- `Papers.arxiv_2601_00151.linearSAIter`, `Papers.arxiv_2601_00151.saStoppingTime`,
  `Papers.arxiv_2601_00151.dyadicStoppingTime`: linear stochastic approximation recursion
  under non-Markov noise and threshold stopping times.

## Source correspondence

- `linear_pomdp_arxiv.tex` (`arXiv:2601.00151v1`), Sections 1.2
  and 2.1 (`\label{poisson}`, `\label{gordin}`, `\label{alpha}`, `\label{mixing}`,
  `\label{mixing_assmp}`, `\label{stop_time}`).

## Formalization notes

None in this module; see `Papers/arxiv_2601_00151/README.md#formalization-notes` for downstream
statement notes.
-/

public section

namespace Papers.arxiv_2601_00151

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

/-! ### Euclidean Matrix Norms, Outer Products, and Minimum Eigenvalue -/

section MatrixDefs

variable {d : ℕ}

/-- Spectral ($L^2 \to L^2$ operator) norm of a real $d \times d$ matrix acting on
`EuclideanSpace ℝ (Fin d)`. -/
noncomputable def spectralNorm (A : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  ‖LinearMap.toContinuousLinearMap A.toEuclideanLin‖

theorem spectralNorm_def (A : Matrix (Fin d) (Fin d) ℝ) :
    spectralNorm A = ‖LinearMap.toContinuousLinearMap A.toEuclideanLin‖ := by rfl

/-- Frobenius ($\ell^2$ entrywise) norm of a real $d \times d$ matrix. -/
noncomputable def frobeniusNorm (A : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  √(∑ i : Fin d, ∑ j : Fin d, (A i j) ^ 2)

theorem frobeniusNorm_def (A : Matrix (Fin d) (Fin d) ℝ) :
    frobeniusNorm A = √(∑ i : Fin d, ∑ j : Fin d, (A i j) ^ 2) := by rfl

/-- Rank-one outer product $u v^\intercal$ of two vectors in `EuclideanSpace ℝ (Fin d)`. -/
def outerProd (u v : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦ u.ofLp i * v.ofLp j

theorem outerProd_def (u v : EuclideanSpace ℝ (Fin d)) :
    outerProd u v = Matrix.of fun i j ↦ u.ofLp i * v.ofLp j := by rfl

@[simp]
theorem outerProd_apply (u v : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    outerProd u v i j = u.ofLp i * v.ofLp j := by rfl

/-- Coercivity (positive definiteness of the symmetric part) of a possibly non-symmetric real
$d \times d$ matrix: $v^\intercal A v > 0$ for every nonzero $v \in \mathbb{R}^d$. -/
def IsCoerciveMatrix (A : Matrix (Fin d) (Fin d) ℝ) : Prop :=
  ∀ v : EuclideanSpace ℝ (Fin d), v ≠ 0 → 0 < ⟪v, A.toEuclideanLin v⟫

theorem isCoerciveMatrix_def (A : Matrix (Fin d) (Fin d) ℝ) :
    IsCoerciveMatrix A =
      ∀ v : EuclideanSpace ℝ (Fin d), v ≠ 0 → 0 < ⟪v, A.toEuclideanLin v⟫ := by rfl

@[simp]
theorem isCoerciveMatrix_iff {A : Matrix (Fin d) (Fin d) ℝ} :
    IsCoerciveMatrix A ↔
      ∀ v : EuclideanSpace ℝ (Fin d), v ≠ 0 → 0 < ⟪v, A.toEuclideanLin v⟫ := by rfl

/-- Minimum eigenvalue of a symmetric real $d \times d$ matrix ($d \ge 1$). -/
noncomputable def minEigenvalue [NeZero d] {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.IsHermitian) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty hA.eigenvalues

theorem minEigenvalue_def [NeZero d] {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsHermitian) :
    minEigenvalue hA = Finset.univ.inf' Finset.univ_nonempty hA.eigenvalues := by rfl

theorem spectralNorm_nonneg (A : Matrix (Fin d) (Fin d) ℝ) : 0 ≤ spectralNorm A :=
  norm_nonneg _

theorem frobeniusNorm_nonneg (A : Matrix (Fin d) (Fin d) ℝ) : 0 ≤ frobeniusNorm A :=
  Real.sqrt_nonneg _

theorem norm_toEuclideanLin_le_spectralNorm (A : Matrix (Fin d) (Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    ‖A.toEuclideanLin v‖ ≤ spectralNorm A * ‖v‖ :=
  ContinuousLinearMap.le_opNorm (LinearMap.toContinuousLinearMap A.toEuclideanLin) v

@[simp]
theorem toEuclideanLin_outerProd (u v w : EuclideanSpace ℝ (Fin d)) :
    (outerProd u v).toEuclideanLin w = ⟪v, w⟫ • u := by
  ext i
  change ((outerProd u v).mulVec w.ofLp) i = (⟪v, w⟫ • u).ofLp i
  simp only [Matrix.mulVec, dotProduct, outerProd_apply, PiLp.smul_apply, smul_eq_mul,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

end MatrixDefs

/-! ### Non-Markov Processes, Gordin/Poisson Series, and Mixing Assumptions -/

section CondExpMatrixDefs

/-- Entrywise conditional expectation of a random $d \times d$ real matrix with respect to a
sub-$\sigma$-algebra `m`. -/
noncomputable def condExpMatrix {Ω : Type*} {mΩ : MeasurableSpace Ω} {d : ℕ}
    (P : @Measure Ω mΩ) (m : MeasurableSpace Ω)
    (M : Ω → Matrix (Fin d) (Fin d) ℝ) (ω : Ω) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦ MeasureTheory.condExp m P (fun ω' ↦ M ω' i j) ω

theorem condExpMatrix_def {Ω : Type*} {mΩ : MeasurableSpace Ω} {d : ℕ}
    (P : @Measure Ω mΩ) (m : MeasurableSpace Ω)
    (M : Ω → Matrix (Fin d) (Fin d) ℝ) (ω : Ω) :
    condExpMatrix P m M ω =
      Matrix.of fun i j ↦ MeasureTheory.condExp m P (fun ω' ↦ M ω' i j) ω := by rfl

@[simp]
theorem condExpMatrix_apply {Ω : Type*} {mΩ : MeasurableSpace Ω} {d : ℕ}
    (P : @Measure Ω mΩ) (m : MeasurableSpace Ω)
    (M : Ω → Matrix (Fin d) (Fin d) ℝ) (ω : Ω) (i j : Fin d) :
    condExpMatrix P m M ω i j =
      MeasureTheory.condExp m P (fun ω' ↦ M ω' i j) ω := by rfl

end CondExpMatrixDefs

section ProcessDefs

variable {Ω α : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace α]

/-- Stationary expectation matrix $A := \int A(z)\,\pi(dz)$ entrywise. -/
noncomputable def statMeanMatrix {d : ℕ} (π : Measure α)
    (A_fn : α → Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦ ∫ z, A_fn z i j ∂π

theorem statMeanMatrix_def {d : ℕ} (π : Measure α) (A_fn : α → Matrix (Fin d) (Fin d) ℝ) :
    statMeanMatrix π A_fn = Matrix.of fun i j ↦ ∫ z, A_fn z i j ∂π := by rfl

@[simp]
theorem statMeanMatrix_apply {d : ℕ} (π : Measure α) (A_fn : α → Matrix (Fin d) (Fin d) ℝ)
    (i j : Fin d) :
    statMeanMatrix π A_fn i j = ∫ z, A_fn z i j ∂π := by rfl

/-- Stationary expectation vector $b := \int b(z)\,\pi(dz)$ in `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def statMeanVec {d : ℕ} (π : Measure α)
    (b_fn : α → EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  ∫ z, b_fn z ∂π

theorem statMeanVec_def {d : ℕ} (π : Measure α) (b_fn : α → EuclideanSpace ℝ (Fin d)) :
    statMeanVec π b_fn = ∫ z, b_fn z ∂π := by rfl

/-- Extended non-negative Gordin/Poisson series
$Y_t^A = \sum_{k=0}^\infty \|E[A(Z_{t+k}) \mid \mathcal{F}_t] - A\|$ in `ℝ≥0∞`, avoiding
divergent real `tsum` junk values. -/
noncomputable def ennrealGordinMatrixSum {d : ℕ} (P : Measure Ω) (ℱ : Filtration ℕ mΩ)
    (π : Measure α) (A_fn : α → Matrix (Fin d) (Fin d) ℝ) (Z : ℕ → Ω → α)
    (t : ℕ) (ω : Ω) : ℝ≥0∞ :=
  ∑' k : ℕ, ENNReal.ofReal
    (spectralNorm (condExpMatrix P (ℱ t) (fun ω' ↦ A_fn (Z (t + k) ω')) ω -
      statMeanMatrix π A_fn))

theorem ennrealGordinMatrixSum_def {d : ℕ} (P : Measure Ω) (ℱ : Filtration ℕ mΩ)
    (π : Measure α) (A_fn : α → Matrix (Fin d) (Fin d) ℝ) (Z : ℕ → Ω → α)
    (t : ℕ) (ω : Ω) :
    ennrealGordinMatrixSum P ℱ π A_fn Z t ω =
      ∑' k : ℕ, ENNReal.ofReal
        (spectralNorm (condExpMatrix P (ℱ t) (fun ω' ↦ A_fn (Z (t + k) ω')) ω -
          statMeanMatrix π A_fn)) := by rfl

/-- Real-valued Gordin/Poisson matrix series $Y_t^A$. -/
noncomputable def gordinMatrixSum {d : ℕ} (P : Measure Ω) (ℱ : Filtration ℕ mΩ)
    (π : Measure α) (A_fn : α → Matrix (Fin d) (Fin d) ℝ) (Z : ℕ → Ω → α)
    (t : ℕ) (ω : Ω) : ℝ :=
  (ennrealGordinMatrixSum P ℱ π A_fn Z t ω).toReal

theorem gordinMatrixSum_def {d : ℕ} (P : Measure Ω) (ℱ : Filtration ℕ mΩ)
    (π : Measure α) (A_fn : α → Matrix (Fin d) (Fin d) ℝ) (Z : ℕ → Ω → α) :
    gordinMatrixSum P ℱ π A_fn Z =
      fun t ω ↦ (ennrealGordinMatrixSum P ℱ π A_fn Z t ω).toReal := by rfl

@[simp]
theorem gordinMatrixSum_apply {d : ℕ} (P : Measure Ω) (ℱ : Filtration ℕ mΩ)
    (π : Measure α) (A_fn : α → Matrix (Fin d) (Fin d) ℝ) (Z : ℕ → Ω → α)
    (t : ℕ) (ω : Ω) :
    gordinMatrixSum P ℱ π A_fn Z t ω =
      (ennrealGordinMatrixSum P ℱ π A_fn Z t ω).toReal := by rfl

/-- Extended non-negative Gordin/Poisson series
$Y_t^b = \sum_{k=0}^\infty \|E[b(Z_{t+k}) \mid \mathcal{F}_t] - b\|$ in `ℝ≥0∞`. -/
noncomputable def ennrealGordinVecSum {d : ℕ} (P : Measure Ω) (ℱ : Filtration ℕ mΩ)
    (π : Measure α) (b_fn : α → EuclideanSpace ℝ (Fin d)) (Z : ℕ → Ω → α)
    (t : ℕ) (ω : Ω) : ℝ≥0∞ :=
  ∑' k : ℕ, ENNReal.ofReal
    ‖MeasureTheory.condExp (ℱ t) P (fun ω' ↦ b_fn (Z (t + k) ω')) ω - statMeanVec π b_fn‖

theorem ennrealGordinVecSum_def {d : ℕ} (P : Measure Ω) (ℱ : Filtration ℕ mΩ)
    (π : Measure α) (b_fn : α → EuclideanSpace ℝ (Fin d)) (Z : ℕ → Ω → α)
    (t : ℕ) (ω : Ω) :
    ennrealGordinVecSum P ℱ π b_fn Z t ω =
      ∑' k : ℕ, ENNReal.ofReal
        ‖MeasureTheory.condExp (ℱ t) P (fun ω' ↦ b_fn (Z (t + k) ω')) ω -
          statMeanVec π b_fn‖ := by rfl

/-- Real-valued Gordin/Poisson vector series $Y_t^b$. -/
noncomputable def gordinVecSum {d : ℕ} (P : Measure Ω) (ℱ : Filtration ℕ mΩ)
    (π : Measure α) (b_fn : α → EuclideanSpace ℝ (Fin d)) (Z : ℕ → Ω → α)
    (t : ℕ) (ω : Ω) : ℝ :=
  (ennrealGordinVecSum P ℱ π b_fn Z t ω).toReal

theorem gordinVecSum_def {d : ℕ} (P : Measure Ω) (ℱ : Filtration ℕ mΩ)
    (π : Measure α) (b_fn : α → EuclideanSpace ℝ (Fin d)) (Z : ℕ → Ω → α) :
    gordinVecSum P ℱ π b_fn Z =
      fun t ω ↦ (ennrealGordinVecSum P ℱ π b_fn Z t ω).toReal := by rfl

@[simp]
theorem gordinVecSum_apply {d : ℕ} (P : Measure Ω) (ℱ : Filtration ℕ mΩ)
    (π : Measure α) (b_fn : α → EuclideanSpace ℝ (Fin d)) (Z : ℕ → Ω → α)
    (t : ℕ) (ω : Ω) :
    gordinVecSum P ℱ π b_fn Z t ω =
      (ennrealGordinVecSum P ℱ π b_fn Z t ω).toReal := by rfl

/-- Poisson/Gordin ergodicity assumption for a general non-Markov process `Z`:
(i) almost-sure Cesàro averaging against `π` for all bounded measurable functions,
(ii) uniform `L²` bounds on the `ℝ≥0∞`-guarded series `Y_t^A` and `Y_t^b`, and
(iii) uniform boundedness and measurability of `A_fn` and `b_fn`. -/
structure IsPoissonErgodic {d : ℕ} (P : Measure Ω) (ℱ : Filtration ℕ mΩ)
    (π : Measure α) (A_fn : α → Matrix (Fin d) (Fin d) ℝ)
    (b_fn : α → EuclideanSpace ℝ (Fin d)) (Z : ℕ → Ω → α) : Prop where
  /-- Almost-sure Cesàro convergence $(1/N)\sum_{t=1}^N f(Z_t) \to \int f\,d\pi$ for bounded
  measurable $f$. -/
  ae_cesaro : ∀ f : α → ℝ, Measurable f → (∃ M : ℝ, ∀ z, |f z| ≤ M) →
    ∀ᵐ ω ∂P, Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ t ∈ Finset.range N, f (Z (t + 1) ω))
      atTop (𝓝 (∫ z, f z ∂π))
  /-- Uniform `L²` bound on `Y_t^A` in `ℝ≥0∞`, preventing `⊤` series divergence. -/
  bdd_l2_A : ∃ B : ℝ, 0 ≤ B ∧
    ∀ t : ℕ, ∫⁻ ω, (ennrealGordinMatrixSum P ℱ π A_fn Z t ω) ^ 2 ∂P ≤ ENNReal.ofReal (B ^ 2)
  /-- Uniform `L²` bound on `Y_t^b` in `ℝ≥0∞`, preventing `⊤` series divergence. -/
  bdd_l2_b : ∃ B : ℝ, 0 ≤ B ∧
    ∀ t : ℕ, ∫⁻ ω, (ennrealGordinVecSum P ℱ π b_fn Z t ω) ^ 2 ∂P ≤ ENNReal.ofReal (B ^ 2)
  /-- Entrywise measurability of `A_fn`. -/
  measurable_A : ∀ i j : Fin d, Measurable fun z ↦ A_fn z i j
  /-- Coordinatewise measurability of `b_fn`. -/
  measurable_b : ∀ i : Fin d, Measurable fun z ↦ (b_fn z).ofLp i
  /-- Uniform spectral-norm and Euclidean-norm bound on `A_fn` and `b_fn`. -/
  uniform_bdd : ∃ K : ℝ, 0 ≤ K ∧ (∀ z : α, spectralNorm (A_fn z) ≤ K) ∧ (∀ z : α, ‖b_fn z‖ ≤ K)

end ProcessDefs

section MixingAndTrajectoryDefs

/-- Past $\sigma$-algebra $\mathcal{F}_j^- := \sigma(Z_t : t \le j)$ of an $\mathbb{N}$-indexed
process. -/
@[instance_reducible]
def natPastSigma {Ω α : Type*} [MeasurableSpace α] (Z : ℕ → Ω → α) (j : ℕ) :
    MeasurableSpace Ω :=
  ⨆ (t : ℕ) (_ : t ≤ j), MeasurableSpace.comap (Z t) inferInstance

theorem natPastSigma_def {Ω α : Type*} [MeasurableSpace α] (Z : ℕ → Ω → α) (j : ℕ) :
    natPastSigma Z j =
      ⨆ (t : ℕ) (_ : t ≤ j), MeasurableSpace.comap (Z t) inferInstance := by rfl

/-- Future $\sigma$-algebra $\mathcal{F}_j^+ := \sigma(Z_t : t \ge j)$ of an $\mathbb{N}$-indexed
process. -/
@[instance_reducible]
def natFutureSigma {Ω α : Type*} [MeasurableSpace α] (Z : ℕ → Ω → α) (j : ℕ) :
    MeasurableSpace Ω :=
  ⨆ (t : ℕ) (_ : j ≤ t), MeasurableSpace.comap (Z t) inferInstance

theorem natFutureSigma_def {Ω α : Type*} [MeasurableSpace α] (Z : ℕ → Ω → α) (j : ℕ) :
    natFutureSigma Z j =
      ⨆ (t : ℕ) (_ : j ≤ t), MeasurableSpace.comap (Z t) inferInstance := by rfl

/-- Strong $\alpha$-mixing coefficient $\alpha(k) := \sup_j \alpha(\mathcal{F}_j^-,
\mathcal{F}_{j+k}^+)$ of an $\mathbb{N}$-indexed process `Z`. -/
noncomputable def natStrongMixingCoeff {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    (P : Measure Ω) (Z : ℕ → Ω → α) (k : ℕ) : ℝ :=
  ⨆ j : ℕ, ProbabilityTheory.alphaMixing (natPastSigma Z j) (natFutureSigma Z (j + k)) P

theorem natStrongMixingCoeff_def {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    (P : Measure Ω) (Z : ℕ → Ω → α) (k : ℕ) :
    natStrongMixingCoeff P Z k =
      ⨆ j : ℕ, ProbabilityTheory.alphaMixing (natPastSigma Z j) (natFutureSigma Z (j + k)) P := by
  rfl

/-- Sufficient strong-mixing assumption: finite initial $L^2$ norms $\|Y_0^A\|_2 < \infty$ and
$\|Y_0^b\|_2 < \infty$ together with $\sum_{k=0}^\infty \sqrt{\alpha(k)} < \infty$. -/
structure IsMixingAssmp {Ω α : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace α] {d : ℕ}
    (P : Measure Ω) (ℱ : Filtration ℕ mΩ) (π : Measure α)
    (A_fn : α → Matrix (Fin d) (Fin d) ℝ) (b_fn : α → EuclideanSpace ℝ (Fin d))
    (Z : ℕ → Ω → α) : Prop where
  /-- Initial matrix Gordin sum $Y_0^A$ lies in $L^2(P)$. -/
  l2_zero_A : ∫⁻ ω, (ennrealGordinMatrixSum P ℱ π A_fn Z 0 ω) ^ 2 ∂P < ⊤
  /-- Initial vector Gordin sum $Y_0^b$ lies in $L^2(P)$. -/
  l2_zero_b : ∫⁻ ω, (ennrealGordinVecSum P ℱ π b_fn Z 0 ω) ^ 2 ∂P < ⊤
  /-- Summability of square-root strong mixing coefficients $\sum_{k=0}^\infty \sqrt{\alpha(k)}$. -/
  summable_sqrt_alpha : Summable fun k : ℕ ↦ √(natStrongMixingCoeff P Z k)

/-- Joint state-transition, cost, and action process $Z_t := (S_{t+1}, S_t, C_t, U_t)$. -/
def jointProcess {Ω S U : Type*} (sProc : ℕ → Ω → S) (cProc : ℕ → Ω → ℝ) (uProc : ℕ → Ω → U)
    (t : ℕ) (ω : Ω) : S × S × ℝ × U :=
  (sProc (t + 1) ω, sProc t ω, cProc t ω, uProc t ω)

theorem jointProcess_def {Ω S U : Type*} (sProc : ℕ → Ω → S) (cProc : ℕ → Ω → ℝ)
    (uProc : ℕ → Ω → U) :
    jointProcess sProc cProc uProc =
      fun t ω ↦ (sProc (t + 1) ω, sProc t ω, cProc t ω, uProc t ω) := by rfl

@[simp]
theorem jointProcess_apply {Ω S U : Type*} (sProc : ℕ → Ω → S) (cProc : ℕ → Ω → ℝ)
    (uProc : ℕ → Ω → U) (t : ℕ) (ω : Ω) :
    jointProcess sProc cProc uProc t ω =
      (sProc (t + 1) ω, sProc t ω, cProc t ω, uProc t ω) := by rfl

end MixingAndTrajectoryDefs

/-! ### Linear Stochastic Approximation Recursion and Stopping Times -/

section LinearSADefs

variable {Ω α : Type*} {d : ℕ}

/-- Nonincreasing Robbins–Monro learning-rate schedule: $\alpha_t \ge 0$, $\alpha_{t+1} \le
\alpha_t$, $\sum_t \alpha_t = \infty$, and $\sum_t \alpha_t^2 < \infty$. -/
def IsDecreasingRobbinsMonro (αSeq : ℕ → ℝ) : Prop :=
  ProbabilityTheory.IsRobbinsMonroStepSize αSeq ∧ Antitone αSeq

theorem isDecreasingRobbinsMonro_def (αSeq : ℕ → ℝ) :
    IsDecreasingRobbinsMonro αSeq =
      (ProbabilityTheory.IsRobbinsMonroStepSize αSeq ∧ Antitone αSeq) := by rfl

@[simp]
theorem isDecreasingRobbinsMonro_iff {αSeq : ℕ → ℝ} :
    IsDecreasingRobbinsMonro αSeq ↔
      ProbabilityTheory.IsRobbinsMonroStepSize αSeq ∧ Antitone αSeq := by rfl

/-- Linear stochastic approximation iteration
$\theta_{t+1} = \theta_t + \alpha_t (-A(Z_t)\theta_t + b(Z_t))$. -/
noncomputable def linearSAIter (A_fn : α → Matrix (Fin d) (Fin d) ℝ)
    (b_fn : α → EuclideanSpace ℝ (Fin d)) (αSeq : ℕ → ℝ)
    (θ₀ : Ω → EuclideanSpace ℝ (Fin d)) (Z : ℕ → Ω → α) : ℕ → Ω → EuclideanSpace ℝ (Fin d)
  | 0 => θ₀
  | t + 1 => fun ω ↦
      let θ := linearSAIter A_fn b_fn αSeq θ₀ Z t ω
      θ + αSeq t • (-(A_fn (Z t ω)).toEuclideanLin θ + b_fn (Z t ω))

@[simp]
theorem linearSAIter_zero (A_fn : α → Matrix (Fin d) (Fin d) ℝ)
    (b_fn : α → EuclideanSpace ℝ (Fin d)) (αSeq : ℕ → ℝ)
    (θ₀ : Ω → EuclideanSpace ℝ (Fin d)) (Z : ℕ → Ω → α) :
    linearSAIter A_fn b_fn αSeq θ₀ Z 0 = θ₀ := by rfl

@[simp]
theorem linearSAIter_succ (A_fn : α → Matrix (Fin d) (Fin d) ℝ)
    (b_fn : α → EuclideanSpace ℝ (Fin d)) (αSeq : ℕ → ℝ)
    (θ₀ : Ω → EuclideanSpace ℝ (Fin d)) (Z : ℕ → Ω → α) (t : ℕ) (ω : Ω) :
    linearSAIter A_fn b_fn αSeq θ₀ Z (t + 1) ω =
      linearSAIter A_fn b_fn αSeq θ₀ Z t ω +
        αSeq t • (-(A_fn (Z t ω)).toEuclideanLin (linearSAIter A_fn b_fn αSeq θ₀ Z t ω) +
          b_fn (Z t ω)) := by rfl

/-- Zero-mean perturbation vector $M_t := (A - A(Z_t))\theta_t + b(Z_t) - b$. -/
noncomputable def saNoiseTerm [MeasurableSpace α] (π : Measure α)
    (A_fn : α → Matrix (Fin d) (Fin d) ℝ) (b_fn : α → EuclideanSpace ℝ (Fin d))
    (θ : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (Z : ℕ → Ω → α)
    (t : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin d) :=
  ((statMeanMatrix π A_fn - A_fn (Z t ω)).toEuclideanLin (θ t ω)) +
    (b_fn (Z t ω) - statMeanVec π b_fn)

theorem saNoiseTerm_def [MeasurableSpace α] (π : Measure α)
    (A_fn : α → Matrix (Fin d) (Fin d) ℝ) (b_fn : α → EuclideanSpace ℝ (Fin d))
    (θ : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (Z : ℕ → Ω → α) :
    saNoiseTerm π A_fn b_fn θ Z = fun t ω ↦
      ((statMeanMatrix π A_fn - A_fn (Z t ω)).toEuclideanLin (θ t ω)) +
        (b_fn (Z t ω) - statMeanVec π b_fn) := by rfl

@[simp]
theorem saNoiseTerm_apply [MeasurableSpace α] (π : Measure α)
    (A_fn : α → Matrix (Fin d) (Fin d) ℝ) (b_fn : α → EuclideanSpace ℝ (Fin d))
    (θ : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (Z : ℕ → Ω → α) (t : ℕ) (ω : Ω) :
    saNoiseTerm π A_fn b_fn θ Z t ω =
      ((statMeanMatrix π A_fn - A_fn (Z t ω)).toEuclideanLin (θ t ω)) +
        (b_fn (Z t ω) - statMeanVec π b_fn) := by rfl

/-- First exit stopping time $\sigma(C) := \inf\{t \in \mathbb{N} : \|\theta_t - \theta^*\|^2 >
C\} \in \mathbb{N}_\infty$, taking value `⊤` when $\|\theta_t - \theta^*\|^2 \le C$ for all $t$. -/
noncomputable def saStoppingTime (θ : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (θStar : EuclideanSpace ℝ (Fin d)) (C : ℝ) (ω : Ω) : ℕ∞ :=
  sInf {(t : ℕ∞) | ∃ k : ℕ, (k : ℕ∞) = t ∧ C < ‖θ k ω - θStar‖ ^ 2}

theorem saStoppingTime_def (θ : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (θStar : EuclideanSpace ℝ (Fin d)) (C : ℝ) (ω : Ω) :
    saStoppingTime θ θStar C ω =
      sInf {(t : ℕ∞) | ∃ k : ℕ, (k : ℕ∞) = t ∧ C < ‖θ k ω - θStar‖ ^ 2} := by rfl

/-- Dyadic stopping time
$\sigma_n := \inf\{t \in \mathbb{N} : \|\theta_t - \theta^*\|^2 > 2^n\}$. -/
noncomputable def dyadicStoppingTime (θ : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (θStar : EuclideanSpace ℝ (Fin d)) (n : ℕ) (ω : Ω) : ℕ∞ :=
  saStoppingTime θ θStar ((2 : ℝ) ^ n) ω

theorem dyadicStoppingTime_def (θ : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (θStar : EuclideanSpace ℝ (Fin d)) (n : ℕ) :
    dyadicStoppingTime θ θStar n = saStoppingTime θ θStar ((2 : ℝ) ^ n) := by rfl

@[simp]
theorem dyadicStoppingTime_apply (θ : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (θStar : EuclideanSpace ℝ (Fin d)) (n : ℕ) (ω : Ω) :
    dyadicStoppingTime θ θStar n ω = saStoppingTime θ θStar ((2 : ℝ) ^ n) ω := by rfl

theorem coe_add_one_le_saStoppingTime_iff {θ : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {θStar : EuclideanSpace ℝ (Fin d)} {C : ℝ} {t : ℕ} {ω : Ω} :
    ((t + 1 : ℕ) : ℕ∞) ≤ saStoppingTime θ θStar C ω ↔
      ∀ s ≤ t, ‖θ s ω - θStar‖ ^ 2 ≤ C := by
  rw [saStoppingTime_def, le_sInf_iff]
  constructor
  · intro h s hst
    by_contra hgt
    push Not at hgt
    have hle := h (s : ℕ∞) ⟨s, rfl, hgt⟩
    norm_cast at hle
    omega
  · rintro h _ ⟨k, rfl, hk⟩
    by_contra hlt
    push Not at hlt
    have hkle : k ≤ t := by
      norm_cast at hlt
      omega
    linarith [h k hkle]

theorem saStoppingTime_eq_top_iff {θ : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {θStar : EuclideanSpace ℝ (Fin d)} {C : ℝ} {ω : Ω} :
    saStoppingTime θ θStar C ω = ⊤ ↔ ∀ t : ℕ, ‖θ t ω - θStar‖ ^ 2 ≤ C := by
  rw [saStoppingTime_def, sInf_eq_top]
  constructor
  · intro h t
    by_contra hgt
    push Not at hgt
    exact ENat.natCast_ne_top t (h (t : ℕ∞) ⟨t, rfl, hgt⟩)
  · rintro h _ ⟨k, rfl, hk⟩
    linarith [h k]

end LinearSADefs

end Papers.arxiv_2601_00151
