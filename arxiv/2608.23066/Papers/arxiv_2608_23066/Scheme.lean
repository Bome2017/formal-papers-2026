module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Herty, Hui Huang, and Hicham
   Kouhkouh, "Convergence of Time-Discrete Finite-Particle Consensus-Based Optimization in Hilbert
   Spaces", arXiv:2608.23066 (2026-08-24), https://arxiv.org/abs/2608.23066.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md. -/

public import PaperLib.Analysis.OperatorIdeal.NuclearTraceClass
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Process.Adapted

import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Independence.CondExp

/-!
# Time-Discrete Hilbert-Space CBO Particle Scheme and Stochastic Increments

Discrete-time finite-particle Consensus-Based Optimization (CBO) dynamics in a real Hilbert space
`H` driven by a common finite-mode truncation of a trace-class covariance operator `Q`, together
with active-subspace invariance, covariance trace bounds, adaptedness, $L^2$ moment propagation,
and conditional mean-zero and conditional variance properties of the stochastic increment.

## Main declarations

* **Subspace, trace constant, and consensus point**:
  `Papers.arxiv_2608_23066.activeSubspace`, `Papers.arxiv_2608_23066.truncatedTrace`,
  `Papers.arxiv_2608_23066.gibbsWeights`, `Papers.arxiv_2608_23066.consensusPoint`, and
  `Papers.arxiv_2608_23066.norm_sub_consensusPoint_sq_le`.
* **Common-noise particle dynamics**:
  `Papers.arxiv_2608_23066.commonNoise`, `Papers.arxiv_2608_23066.noiseIncrement`,
  `Papers.arxiv_2608_23066.cboStep`, `Papers.arxiv_2608_23066.cboTrajectory`, and
  `Papers.arxiv_2608_23066.cboTrajectory_mem_activeSubspace`.
* **Trace-class covariance bounds**:
  `Papers.arxiv_2608_23066.truncatedTrace_le_operatorTrace`,
  `Papers.arxiv_2608_23066.summable_eigenvalue_of_mem_traceClass`, and
  `Papers.arxiv_2608_23066.tsum_eigenvalue_le_operatorTrace`.
* **Stochastic regularity and conditional moments**:
  `Papers.arxiv_2608_23066.stronglyAdapted_cboTrajectory`,
  `Papers.arxiv_2608_23066.memLp_cboTrajectory`,
  `Papers.arxiv_2608_23066.memLp_noiseIncrement`,
  `Papers.arxiv_2608_23066.condExp_noiseIncrement_ae_eq_zero`, and
  `Papers.arxiv_2608_23066.condExp_norm_sq_noiseIncrement_ae_eq`.

## Source correspondence

Read against `main.tex`:

* Section 2, Definition (`\label{def}`, `\label{eq:dynamics recursive}`):
  `activeSubspace`, `gibbsWeights`, `consensusPoint`, `commonNoise`, `noiseIncrement`, `cboStep`,
  `cboTrajectory`, `truncatedTrace`, `cboTrajectory_mem_activeSubspace`,
  `truncatedTrace_le_operatorTrace`, `summable_eigenvalue_of_mem_traceClass`, and
  `tsum_eigenvalue_le_operatorTrace`.
* Section 2, Remark (`\label{rmk: noise}`):
  `condExp_noiseIncrement_ae_eq_zero` and `condExp_norm_sq_noiseIncrement_ae_eq`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped InnerProductSpace Topology

namespace Papers.arxiv_2608_23066

/-! ### Truncated trace and Gibbs weights -/

section TraceAndWeights

/-- Truncated trace constant `C_{Q,M} = ∑ k, β k` of the first `M` covariance eigenvalues. -/
def truncatedTrace {M : ℕ} (β : Fin M → ℝ) : ℝ :=
  ∑ k : Fin M, β k

/-- Defining formula for `truncatedTrace`. -/
theorem truncatedTrace_def {M : ℕ} (β : Fin M → ℝ) :
    truncatedTrace β = ∑ k : Fin M, β k := by rfl

/-- Nonnegativity of `truncatedTrace β` when `∀ k, 0 ≤ β k`. -/
theorem truncatedTrace_nonneg {M : ℕ} {β : Fin M → ℝ} (hβ : ∀ k, 0 ≤ β k) :
    0 ≤ truncatedTrace β :=
  Finset.sum_nonneg fun k _ ↦ hβ k

/-- Strict positivity of `truncatedTrace β` when `M ≠ 0` and `∀ k, 0 < β k`. -/
theorem truncatedTrace_pos {M : ℕ} [NeZero M] {β : Fin M → ℝ} (hβ : ∀ k, 0 < β k) :
    0 < truncatedTrace β :=
  Finset.sum_pos (fun k _ ↦ hβ k) Finset.univ_nonempty

/-- Gibbs weights `ω^j = exp (-α * ℰ(x j)) / ∑ l, exp (-α * ℰ(x l))` on a particle tuple
`x : Fin N → H`. -/
noncomputable def gibbsWeights {H : Type*} {N : ℕ} (ℰ : H → ℝ) (α : ℝ) (x : Fin N → H)
    (j : Fin N) : ℝ :=
  Real.exp (-α * ℰ (x j)) / ∑ l : Fin N, Real.exp (-α * ℰ (x l))

/-- Defining formula for `gibbsWeights`. -/
theorem gibbsWeights_def {H : Type*} {N : ℕ} (ℰ : H → ℝ) (α : ℝ) (x : Fin N → H) (j : Fin N) :
    gibbsWeights ℰ α x j =
      Real.exp (-α * ℰ (x j)) / ∑ l : Fin N, Real.exp (-α * ℰ (x l)) := by rfl

private lemma sum_exp_pos {H : Type*} {N : ℕ} [NeZero N] (ℰ : H → ℝ) (α : ℝ) (x : Fin N → H) :
    0 < ∑ l : Fin N, Real.exp (-α * ℰ (x l)) :=
  Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty

/-- Strict positivity of each Gibbs weight when `N ≠ 0`. -/
theorem gibbsWeights_pos {H : Type*} {N : ℕ} [NeZero N] (ℰ : H → ℝ) (α : ℝ) (x : Fin N → H)
    (j : Fin N) : 0 < gibbsWeights ℰ α x j :=
  div_pos (Real.exp_pos _) (sum_exp_pos ℰ α x)

/-- Nonnegativity of each Gibbs weight. -/
theorem gibbsWeights_nonneg {H : Type*} {N : ℕ} (ℰ : H → ℝ) (α : ℝ) (x : Fin N → H)
    (j : Fin N) : 0 ≤ gibbsWeights ℰ α x j :=
  div_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le)

/-- Every Gibbs weight satisfies `gibbsWeights ℰ α x j ≤ 1` when `N ≠ 0`. -/
theorem gibbsWeights_le_one {H : Type*} {N : ℕ} [NeZero N] (ℰ : H → ℝ) (α : ℝ) (x : Fin N → H)
    (j : Fin N) : gibbsWeights ℰ α x j ≤ 1 := by
  rw [gibbsWeights_def, div_le_one (sum_exp_pos ℰ α x)]
  exact Finset.single_le_sum (fun l _ ↦ (Real.exp_pos (-α * ℰ (x l))).le) (Finset.mem_univ j)

/-- Gibbs weights sum to `1` when `N ≠ 0`. -/
@[simp]
theorem sum_gibbsWeights_eq_one {H : Type*} {N : ℕ} [NeZero N] (ℰ : H → ℝ) (α : ℝ)
    (x : Fin N → H) : ∑ j : Fin N, gibbsWeights ℰ α x j = 1 := by
  simp_rw [gibbsWeights_def, ← Finset.sum_div]
  exact div_self (sum_exp_pos ℰ α x).ne'

end TraceAndWeights

/-! ### Active subspace, consensus point, and common-noise CBO scheme -/

section DeterministicScheme

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The `M`-dimensional active subspace `V = span {φ_k : k < M}` spanned by the orthonormal
active directions `φ : Fin M → H`. -/
def activeSubspace {M : ℕ} (φ : Fin M → H) : Submodule ℝ H :=
  Submodule.span ℝ (Set.range φ)

/-- Defining formula for `activeSubspace`. -/
theorem activeSubspace_def {M : ℕ} (φ : Fin M → H) :
    activeSubspace φ = Submodule.span ℝ (Set.range φ) := by rfl

/-- Membership characterization for `activeSubspace`. -/
@[simp, grind =]
theorem mem_activeSubspace_iff {M : ℕ} {φ : Fin M → H} {x : H} :
    x ∈ activeSubspace φ ↔ x ∈ Submodule.span ℝ (Set.range φ) := by
  rw [activeSubspace_def]

/-- Every finite linear combination `∑ k, c k • φ k` belongs to `activeSubspace φ`. -/
theorem sum_smul_mem_activeSubspace {M : ℕ} (φ : Fin M → H) (c : Fin M → ℝ) :
    (∑ k : Fin M, c k • φ k) ∈ activeSubspace φ := by
  rw [mem_activeSubspace_iff]
  refine Submodule.sum_mem _ fun k _ ↦ ?_
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)

/-- `activeSubspace φ` is closed in any real inner product space `H`. -/
theorem isClosed_activeSubspace {M : ℕ} (φ : Fin M → H) :
    IsClosed (activeSubspace φ : Set H) := by
  rw [activeSubspace_def]
  have : FiniteDimensional ℝ (Submodule.span ℝ (Set.range φ)) :=
    FiniteDimensional.span_of_finite ℝ (Set.finite_range φ)
  exact Submodule.isClosed_of_finiteDimensional _

/-- Empirical Gibbs-weighted consensus point `m^{α,N}(x) = ∑ j, ω^j • x j`. -/
noncomputable def consensusPoint {N : ℕ} (ℰ : H → ℝ) (α : ℝ) (x : Fin N → H) : H :=
  ∑ j : Fin N, gibbsWeights ℰ α x j • x j

/-- Defining formula for `consensusPoint`. -/
theorem consensusPoint_def {N : ℕ} (ℰ : H → ℝ) (α : ℝ) (x : Fin N → H) :
    consensusPoint ℰ α x = ∑ j : Fin N, gibbsWeights ℰ α x j • x j := by rfl

/-- The weighted deviation around the empirical consensus point vanishes:
`∑ j, gibbsWeights ℰ α x j • (x j - consensusPoint ℰ α x) = 0`. -/
theorem sum_gibbsWeights_smul_sub_consensusPoint {N : ℕ} [NeZero N]
    (ℰ : H → ℝ) (α : ℝ) (x : Fin N → H) :
    ∑ j : Fin N, gibbsWeights ℰ α x j • (x j - consensusPoint ℰ α x) = 0 := by
  simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, sum_gibbsWeights_eq_one, one_smul]
  rw [← consensusPoint_def, sub_self]

/-- Unnormalized Gibbs-weighted deviation vanishes:
`∑ j, exp (-α * ℰ(x j)) • (x j - consensusPoint ℰ α x) = 0`. -/
theorem sum_exp_smul_sub_consensusPoint {N : ℕ} [NeZero N]
    (ℰ : H → ℝ) (α : ℝ) (x : Fin N → H) :
    ∑ j : Fin N, Real.exp (-α * ℰ (x j)) • (x j - consensusPoint ℰ α x) = 0 := by
  set Z : ℝ := ∑ l : Fin N, Real.exp (-α * ℰ (x l))
  have hZ : Z ≠ 0 := (sum_exp_pos ℰ α x).ne'
  have hmul : ∑ j : Fin N, Real.exp (-α * ℰ (x j)) • (x j - consensusPoint ℰ α x) =
      Z • ∑ j : Fin N, gibbsWeights ℰ α x j • (x j - consensusPoint ℰ α x) := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_smul, gibbsWeights_def, mul_div_cancel₀ _ hZ]
  rw [hmul, sum_gibbsWeights_smul_sub_consensusPoint, smul_zero]

/-- If all particles lie in `activeSubspace φ`, so does `consensusPoint ℰ α x`. -/
theorem consensusPoint_mem_activeSubspace {M N : ℕ} {φ : Fin M → H} {ℰ : H → ℝ} {α : ℝ}
    {x : Fin N → H} (hx : ∀ j, x j ∈ activeSubspace φ) :
    consensusPoint ℰ α x ∈ activeSubspace φ := by
  rw [consensusPoint_def]
  exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (hx j)

/-- Convexity bound for the squared distance to `consensusPoint`:
`‖x i - consensusPoint ℰ α x‖ ^ 2 ≤ ∑ j, gibbsWeights ℰ α x j * ‖x i - x j‖ ^ 2`. -/
theorem norm_sub_consensusPoint_sq_le_sum_gibbs {N : ℕ} [NeZero N]
    (ℰ : H → ℝ) (α : ℝ) (x : Fin N → H) (i : Fin N) :
    ‖x i - consensusPoint ℰ α x‖ ^ 2 ≤
      ∑ j : Fin N, gibbsWeights ℰ α x j * ‖x i - x j‖ ^ 2 := by
  let w := gibbsWeights ℰ α x
  have hw0 : ∀ j, 0 ≤ w j := gibbsWeights_nonneg ℰ α x
  have hw1 : ∑ j : Fin N, w j = 1 := sum_gibbsWeights_eq_one ℰ α x
  have hdiff : x i - consensusPoint ℰ α x = ∑ j : Fin N, w j • (x i - x j) := by
    simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hw1, one_smul]
    dsimp only [w]
    rw [← consensusPoint_def]
  rw [hdiff, ← real_inner_self_eq_norm_sq, sum_inner]
  simp_rw [inner_sum, real_inner_smul_left, real_inner_smul_right]
  have hcross : ∀ j l : Fin N,
      w j * (w l * ⟪x i - x j, x i - x l⟫_ℝ) ≤
        w j * w l * ((‖x i - x j‖ ^ 2 + ‖x i - x l‖ ^ 2) / 2) := fun j l ↦ by
    have hcs : 2 * ⟪x i - x j, x i - x l⟫_ℝ ≤ ‖x i - x j‖ ^ 2 + ‖x i - x l‖ ^ 2 := by
      have hn : 0 ≤ ‖(x i - x j) - (x i - x l)‖ ^ 2 := sq_nonneg _
      rw [norm_sub_sq_real] at hn
      linarith
    have hmul := mul_le_mul_of_nonneg_left (show ⟪x i - x j, x i - x l⟫_ℝ ≤
      (‖x i - x j‖ ^ 2 + ‖x i - x l‖ ^ 2) / 2 by linarith) (mul_nonneg (hw0 j) (hw0 l))
    simpa only [mul_assoc] using hmul
  calc
    ∑ j : Fin N, ∑ l : Fin N, w j * (w l * ⟪x i - x j, x i - x l⟫_ℝ)
        ≤ ∑ j : Fin N, ∑ l : Fin N,
            w j * w l * ((‖x i - x j‖ ^ 2 + ‖x i - x l‖ ^ 2) / 2) :=
          Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun l _ ↦ hcross j l
    _ = ∑ j : Fin N, w j * ‖x i - x j‖ ^ 2 := by
        simp_rw [← mul_div_assoc, mul_add, add_div, Finset.sum_add_distrib]
        have h1 : (∑ j : Fin N, ∑ l : Fin N, w j * w l * ‖x i - x j‖ ^ 2 / 2) =
            (∑ j : Fin N, w j * ‖x i - x j‖ ^ 2) / 2 := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← Finset.sum_div]
          congr 1
          simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, hw1, one_mul]
        have h2 : (∑ j : Fin N, ∑ l : Fin N, w j * w l * ‖x i - x l‖ ^ 2 / 2) =
            (∑ l : Fin N, w l * ‖x i - x l‖ ^ 2) / 2 := by
          rw [Finset.sum_comm, Finset.sum_div]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [← Finset.sum_div]
          congr 1
          simp_rw [mul_right_comm, ← Finset.sum_mul, hw1, one_mul, mul_comm]
        rw [h1, h2, add_halves]

/-- Dropping the bounded Gibbs weights (`w j ≤ 1`) gives
`‖x i - consensusPoint ℰ α x‖ ^ 2 ≤ ∑ j, ‖x i - x j‖ ^ 2`. -/
theorem norm_sub_consensusPoint_sq_le {N : ℕ} [NeZero N]
    (ℰ : H → ℝ) (α : ℝ) (x : Fin N → H) (i : Fin N) :
    ‖x i - consensusPoint ℰ α x‖ ^ 2 ≤ ∑ j : Fin N, ‖x i - x j‖ ^ 2 := by
  refine (norm_sub_consensusPoint_sq_le_sum_gibbs ℰ α x i).trans ?_
  refine Finset.sum_le_sum fun j _ ↦ ?_
  exact mul_le_of_le_one_left (sq_nonneg _) (gibbsWeights_le_one ℰ α x j)

/-- Truncated common trace-class Gaussian noise vector `Z^Q = ∑ k, √(β k) * z k • φ k`. -/
noncomputable def commonNoise {M : ℕ} (β : Fin M → ℝ) (φ : Fin M → H) (z : Fin M → ℝ) : H :=
  ∑ k : Fin M, (Real.sqrt (β k) * z k) • φ k

/-- Defining formula for `commonNoise`. -/
theorem commonNoise_def {M : ℕ} (β : Fin M → ℝ) (φ : Fin M → H) (z : Fin M → ℝ) :
    commonNoise β φ z = ∑ k : Fin M, (Real.sqrt (β k) * z k) • φ k := by rfl

/-- `commonNoise β φ z` lies in `activeSubspace φ`. -/
theorem commonNoise_mem_activeSubspace {M : ℕ} (β : Fin M → ℝ) (φ : Fin M → H) (z : Fin M → ℝ) :
    commonNoise β φ z ∈ activeSubspace φ :=
  sum_smul_mem_activeSubspace φ _

/-- Pathwise Parseval identity for `commonNoise`: when `Orthonormal ℝ φ` and `∀ k, 0 ≤ β k`,
`‖commonNoise β φ z‖ ^ 2 = ∑ k, β k * z k ^ 2`. -/
theorem norm_sq_commonNoise_eq {M : ℕ} {β : Fin M → ℝ} {φ : Fin M → H}
    (hφ : Orthonormal ℝ φ) (hβ : ∀ k, 0 ≤ β k) (z : Fin M → ℝ) :
    ‖commonNoise β φ z‖ ^ 2 = ∑ k : Fin M, β k * z k ^ 2 := by
  rw [commonNoise_def, ← real_inner_self_eq_norm_sq, hφ.inner_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [starRingEnd_apply, star_trivial]
  rw [show (Real.sqrt (β k) * z k) * (Real.sqrt (β k) * z k) =
    (Real.sqrt (β k)) ^ 2 * z k ^ 2 by ring, Real.sq_sqrt (hβ k)]

/-- Stochastic increment `𝓝_n^i = σ √h ‖x i - m^{α,N}(x)‖ Z^Q` for particle `i`. -/
noncomputable def noiseIncrement {M N : ℕ} (σ h : ℝ) (β : Fin M → ℝ) (φ : Fin M → H)
    (ℰ : H → ℝ) (α : ℝ) (x : Fin N → H) (z : Fin M → ℝ) (i : Fin N) : H :=
  (σ * Real.sqrt h * ‖x i - consensusPoint ℰ α x‖) • commonNoise β φ z

/-- Defining formula for `noiseIncrement`. -/
theorem noiseIncrement_def {M N : ℕ} (σ h : ℝ) (β : Fin M → ℝ) (φ : Fin M → H)
    (ℰ : H → ℝ) (α : ℝ) (x : Fin N → H) (z : Fin M → ℝ) (i : Fin N) :
    noiseIncrement σ h β φ ℰ α x z i =
      (σ * Real.sqrt h * ‖x i - consensusPoint ℰ α x‖) • commonNoise β φ z := by rfl

/-- `noiseIncrement` lies in `activeSubspace φ`. -/
theorem noiseIncrement_mem_activeSubspace {M N : ℕ} (σ h : ℝ) (β : Fin M → ℝ) (φ : Fin M → H)
    (ℰ : H → ℝ) (α : ℝ) (x : Fin N → H) (z : Fin M → ℝ) (i : Fin N) :
    noiseIncrement σ h β φ ℰ α x z i ∈ activeSubspace φ :=
  Submodule.smul_mem _ _ (commonNoise_mem_activeSubspace β φ z)

/-- Single discrete-time CBO Euler step for particle `i`:
`x i - (λ * h) • (x i - consensusPoint ℰ α x) + noiseIncrement σ h β φ ℰ α x z i`. -/
noncomputable def cboStep {M N : ℕ} (lam σ h : ℝ) (β : Fin M → ℝ) (φ : Fin M → H)
    (ℰ : H → ℝ) (α : ℝ) (x : Fin N → H) (z : Fin M → ℝ) (i : Fin N) : H :=
  x i - (lam * h) • (x i - consensusPoint ℰ α x) + noiseIncrement σ h β φ ℰ α x z i

/-- Defining formula for `cboStep`. -/
theorem cboStep_def {M N : ℕ} (lam σ h : ℝ) (β : Fin M → ℝ) (φ : Fin M → H)
    (ℰ : H → ℝ) (α : ℝ) (x : Fin N → H) (z : Fin M → ℝ) (i : Fin N) :
    cboStep lam σ h β φ ℰ α x z i =
      x i - (lam * h) • (x i - consensusPoint ℰ α x) +
        noiseIncrement σ h β φ ℰ α x z i := by rfl

/-- Difference `cboStep ... i - x i` expressed in drift and noise form. -/
theorem cboStep_sub_self {M N : ℕ} (lam σ h : ℝ) (β : Fin M → ℝ) (φ : Fin M → H)
    (ℰ : H → ℝ) (α : ℝ) (x : Fin N → H) (z : Fin M → ℝ) (i : Fin N) :
    cboStep lam σ h β φ ℰ α x z i - x i =
      -((lam * h) • (x i - consensusPoint ℰ α x)) + noiseIncrement σ h β φ ℰ α x z i := by
  rw [cboStep_def]
  abel

/-- Difference `cboStep ... i - cboStep ... j` between two particles sharing the common noise `z`.
-/
theorem cboStep_sub_cboStep {M N : ℕ} (lam σ h : ℝ) (β : Fin M → ℝ) (φ : Fin M → H)
    (ℰ : H → ℝ) (α : ℝ) (x : Fin N → H) (z : Fin M → ℝ) (i j : Fin N) :
    cboStep lam σ h β φ ℰ α x z i - cboStep lam σ h β φ ℰ α x z j =
      (1 - lam * h) • (x i - x j) +
        (σ * Real.sqrt h *
          (‖x i - consensusPoint ℰ α x‖ - ‖x j - consensusPoint ℰ α x‖)) •
          commonNoise β φ z := by
  simp only [cboStep_def, noiseIncrement_def]
  set m := consensusPoint ℰ α x
  set γ := lam * h
  set c₁ := σ * Real.sqrt h * ‖x i - m‖
  set c₂ := σ * Real.sqrt h * ‖x j - m‖
  set Z := commonNoise β φ z
  have h1 : x i - γ • (x i - m) - (x j - γ • (x j - m)) = (1 - γ) • (x i - x j) := by
    rw [sub_smul, one_smul, smul_sub, smul_sub, smul_sub]
    abel
  have h2 : c₁ • Z - c₂ • Z =
      (σ * Real.sqrt h * (‖x i - m‖ - ‖x j - m‖)) • Z := by
    rw [← sub_smul]
    congr 1
    ring
  calc
    (x i - γ • (x i - m) + c₁ • Z) - (x j - γ • (x j - m) + c₂ • Z)
        = (x i - γ • (x i - m) - (x j - γ • (x j - m))) + (c₁ • Z - c₂ • Z) := by abel
    _ = (1 - γ) • (x i - x j) +
          (σ * Real.sqrt h * (‖x i - m‖ - ‖x j - m‖)) • Z := by rw [h1, h2]

/-- If all particles lie in `activeSubspace φ`, then `cboStep ... i ∈ activeSubspace φ`. -/
theorem cboStep_mem_activeSubspace {M N : ℕ} {lam σ h : ℝ} {β : Fin M → ℝ} {φ : Fin M → H}
    {ℰ : H → ℝ} {α : ℝ} {x : Fin N → H} (hx : ∀ j, x j ∈ activeSubspace φ)
    (z : Fin M → ℝ) (i : Fin N) :
    cboStep lam σ h β φ ℰ α x z i ∈ activeSubspace φ := by
  rw [cboStep_def]
  exact Submodule.add_mem _
    (Submodule.sub_mem _ (hx i)
      (Submodule.smul_mem _ _ (Submodule.sub_mem _ (hx i) (consensusPoint_mem_activeSubspace hx))))
    (noiseIncrement_mem_activeSubspace σ h β φ ℰ α x z i)

/-- Recursive discrete-time finite-particle CBO trajectory `X_n^i(ω)` starting from `X₀` and
driven by the shared Gaussian increments `ζ n k ω`. -/
noncomputable def cboTrajectory {Ω : Type*} {M N : ℕ} (lam σ h : ℝ) (β : Fin M → ℝ)
    (φ : Fin M → H) (ℰ : H → ℝ) (α : ℝ) (X₀ : Fin N → Ω → H)
    (ζ : ℕ → Fin M → Ω → ℝ) : ℕ → Fin N → Ω → H
  | 0, i, ω => X₀ i ω
  | n + 1, i, ω =>
      cboStep lam σ h β φ ℰ α (fun j ↦ cboTrajectory lam σ h β φ ℰ α X₀ ζ n j ω)
        (fun k ↦ ζ n k ω) i

/-- Initial value of `cboTrajectory`. -/
@[simp, grind =]
theorem cboTrajectory_zero {Ω : Type*} {M N : ℕ} (lam σ h : ℝ) (β : Fin M → ℝ)
    (φ : Fin M → H) (ℰ : H → ℝ) (α : ℝ) (X₀ : Fin N → Ω → H)
    (ζ : ℕ → Fin M → Ω → ℝ) (i : Fin N) (ω : Ω) :
    cboTrajectory lam σ h β φ ℰ α X₀ ζ 0 i ω = X₀ i ω := by rfl

/-- Inductive step of `cboTrajectory`. -/
@[simp, grind =]
theorem cboTrajectory_succ {Ω : Type*} {M N : ℕ} (lam σ h : ℝ) (β : Fin M → ℝ)
    (φ : Fin M → H) (ℰ : H → ℝ) (α : ℝ) (X₀ : Fin N → Ω → H)
    (ζ : ℕ → Fin M → Ω → ℝ) (n : ℕ) (i : Fin N) (ω : Ω) :
    cboTrajectory lam σ h β φ ℰ α X₀ ζ (n + 1) i ω =
      cboStep lam σ h β φ ℰ α (fun j ↦ cboTrajectory lam σ h β φ ℰ α X₀ ζ n j ω)
        (fun k ↦ ζ n k ω) i := by rfl

/-- If initial particle positions lie in `activeSubspace φ`, then `cboTrajectory` remains in
`activeSubspace φ` for all `n : ℕ`, `i : Fin N`, and `ω : Ω`. -/
theorem cboTrajectory_mem_activeSubspace {Ω : Type*} {M N : ℕ} (lam σ h : ℝ) (β : Fin M → ℝ)
    (φ : Fin M → H) (ℰ : H → ℝ) (α : ℝ) (X₀ : Fin N → Ω → H) (ζ : ℕ → Fin M → Ω → ℝ)
    (hX₀ : ∀ i ω, X₀ i ω ∈ activeSubspace φ) (n : ℕ) (i : Fin N) (ω : Ω) :
    cboTrajectory lam σ h β φ ℰ α X₀ ζ n i ω ∈ activeSubspace φ := by
  induction n generalizing i with
  | zero => simpa only [cboTrajectory_zero] using hX₀ i ω
  | succ n ih =>
      rw [cboTrajectory_succ]
      exact cboStep_mem_activeSubspace (fun j ↦ ih j) _ i

end DeterministicScheme

/-! ### Trace-class covariance operator bounds -/

section TraceClassBounds

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Every positive trace-class covariance operator `Q : H →L[ℝ] H` satisfies
`∑ k ∈ s, ⟪φ k, Q (φ k)⟫_ℝ ≤ Q.operatorTrace` for any orthonormal family `φ : ι → H` and any
finite index set `s : Finset ι`. -/
theorem sum_inner_apply_le_operatorTrace {ι : Type*} (s : Finset ι) {Q : H →L[ℝ] H}
    (hQ_tc : Q ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge H H).finiteSubmodule)
    (hQ_pos : ∀ x : H, 0 ≤ ⟪x, Q x⟫_ℝ) {φ : ι → H} (hφ : Orthonormal ℝ φ) :
    ∑ k ∈ s, ⟪φ k, Q (φ k)⟫_ℝ ≤ Q.operatorTrace := by
  classical
  have hrange : Orthonormal ℝ ((↑) : Set.range φ → H) :=
    ⟨by rintro ⟨_, k, rfl⟩; exact hφ.1 k,
      by
        rintro ⟨_, k, rfl⟩ ⟨_, l, rfl⟩ hne
        exact hφ.2 fun hkl ↦ hne (Subtype.ext (congrArg φ hkl))⟩
  obtain ⟨W, b, hW_sub, hb_coe⟩ := hrange.exists_hilbertBasis_extension
  have hdiag_nn : ∀ w : W, 0 ≤ ⟪b w, Q (b w)⟫_ℝ := fun w ↦ hQ_pos (b w)
  have hdiag_sum : Summable fun w : W ↦ ⟪b w, Q (b w)⟫_ℝ := by
    refine .of_norm_bounded
      (ContinuousLinearMap.summable_norm_inner_apply_of_mem_traceClass hQ_tc b) fun w ↦ ?_
    rw [Real.norm_of_nonneg (hdiag_nn w)]
  have htsum_eq : ∑' w : W, ⟪b w, Q (b w)⟫_ℝ = Q.operatorTrace :=
    ContinuousLinearMap.tsum_inner_apply_eq_operatorTrace_of_mem_traceClass hQ_tc b
  let emb : ι → W := fun k ↦ ⟨φ k, hW_sub ⟨k, rfl⟩⟩
  have hemb_inj : Function.Injective emb := fun k l hkl ↦
    hφ.linearIndependent.injective (congrArg Subtype.val hkl)
  have h_sum_eq : ∑ k ∈ s, ⟪φ k, Q (φ k)⟫_ℝ = ∑ w ∈ s.image emb, ⟪b w, Q (b w)⟫_ℝ := by
    rw [Finset.sum_image (fun k _ l _ hkl ↦ hemb_inj hkl)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hb_emb : b (emb k) = φ k := by rw [hb_coe]
    rw [hb_emb]
  rw [h_sum_eq, ← htsum_eq]
  exact hdiag_sum.sum_le_tsum (s.image emb) fun w _ ↦ hdiag_nn w

/-- For any positive trace-class covariance operator `Q : H →L[ℝ] H` and orthonormal eigenmodes
`φ : Fin M → H` with `Q (φ k) = β k • φ k`, the truncated trace satisfies
`truncatedTrace β ≤ Q.operatorTrace`. -/
theorem truncatedTrace_le_operatorTrace {M : ℕ} {Q : H →L[ℝ] H}
    (hQ_tc : Q ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge H H).finiteSubmodule)
    (hQ_pos : ∀ x : H, 0 ≤ ⟪x, Q x⟫_ℝ) {φ : Fin M → H} (hφ : Orthonormal ℝ φ)
    {β : Fin M → ℝ} (heig : ∀ k, Q (φ k) = β k • φ k) :
    truncatedTrace β ≤ Q.operatorTrace := by
  have h_eq : truncatedTrace β = ∑ k : Fin M, ⟪φ k, Q (φ k)⟫_ℝ := by
    rw [truncatedTrace_def]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [heig k, real_inner_smul_right, real_inner_self_eq_norm_sq, hφ.1 k, one_pow, mul_one]
  rw [h_eq]
  exact sum_inner_apply_le_operatorTrace Finset.univ hQ_tc hQ_pos hφ

/-- An infinite sequence of eigenvalues `β : ℕ → ℝ` on orthonormal eigenmodes `φ : ℕ → H` of a
positive trace-class operator `Q` is summable. -/
theorem summable_eigenvalue_of_mem_traceClass {Q : H →L[ℝ] H}
    (hQ_tc : Q ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge H H).finiteSubmodule)
    (hQ_pos : ∀ x : H, 0 ≤ ⟪x, Q x⟫_ℝ) {φ : ℕ → H} (hφ : Orthonormal ℝ φ)
    {β : ℕ → ℝ} (heig : ∀ k, Q (φ k) = β k • φ k) :
    Summable β := by
  have hβ_nn : ∀ k, 0 ≤ β k := fun k ↦ by
    have := hQ_pos (φ k)
    rwa [heig k, real_inner_smul_right, real_inner_self_eq_norm_sq, hφ.1 k, one_pow, mul_one]
      at this
  refine summable_of_sum_le (c := Q.operatorTrace) hβ_nn fun s ↦ ?_
  have h_eq : ∑ k ∈ s, β k = ∑ k ∈ s, ⟪φ k, Q (φ k)⟫_ℝ :=
    Finset.sum_congr rfl fun k _ ↦ by
      rw [heig k, real_inner_smul_right, real_inner_self_eq_norm_sq, hφ.1 k, one_pow, mul_one]
  rw [h_eq]
  exact sum_inner_apply_le_operatorTrace s hQ_tc hQ_pos hφ

/-- For an infinite sequence of orthonormal eigenmodes `(φ, β)` of a positive trace-class
operator `Q`, `∑' k, β k ≤ Q.operatorTrace` and `truncatedTrace (fun k : Fin M ↦ β k) ≤ ∑' k, β k`.
-/
theorem tsum_eigenvalue_le_operatorTrace {Q : H →L[ℝ] H}
    (hQ_tc : Q ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge H H).finiteSubmodule)
    (hQ_pos : ∀ x : H, 0 ≤ ⟪x, Q x⟫_ℝ) {φ : ℕ → H} (hφ : Orthonormal ℝ φ)
    {β : ℕ → ℝ} (heig : ∀ k, Q (φ k) = β k • φ k) :
    ∑' k, β k ≤ Q.operatorTrace := by
  refine (summable_eigenvalue_of_mem_traceClass hQ_tc hQ_pos hφ heig).tsum_le_of_sum_le fun s ↦ ?_
  have h_eq : ∑ k ∈ s, β k = ∑ k ∈ s, ⟪φ k, Q (φ k)⟫_ℝ :=
    Finset.sum_congr rfl fun k _ ↦ by
      rw [heig k, real_inner_smul_right, real_inner_self_eq_norm_sq, hφ.1 k, one_pow, mul_one]
  rw [h_eq]
  exact sum_inner_apply_le_operatorTrace s hQ_tc hQ_pos hφ

/-- Truncated sum of the first `M` eigenvalues is bounded by the full infinite trace sum. -/
theorem truncatedTrace_le_tsum_eigenvalue {M : ℕ} {β : ℕ → ℝ} (hβ_nn : ∀ k, 0 ≤ β k)
    (hβ_sum : Summable β) :
    truncatedTrace (fun k : Fin M ↦ β k) ≤ ∑' k, β k := by
  rw [truncatedTrace_def, Fin.sum_univ_eq_sum_range]
  exact hβ_sum.sum_le_tsum (Finset.range M) fun k _ ↦ hβ_nn k

/-- When `φ : HilbertBasis ℕ ℝ H` is a complete orthonormal Hilbert basis of eigenmodes of `Q`,
the infinite eigenvalue sum equals `Q.operatorTrace` identically. -/
theorem tsum_eigenvalue_eq_operatorTrace {Q : H →L[ℝ] H}
    (hQ_tc : Q ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge H H).finiteSubmodule)
    (φ : HilbertBasis ℕ ℝ H) {β : ℕ → ℝ} (heig : ∀ k, Q (φ k) = β k • φ k) :
    ∑' k, β k = Q.operatorTrace := by
  have h_eq : β = fun k ↦ ⟪φ k, Q (φ k)⟫_ℝ := funext fun k ↦ by
    rw [heig k, real_inner_smul_right, real_inner_self_eq_norm_sq, φ.orthonormal.1 k, one_pow,
      mul_one]
  rw [h_eq]
  exact ContinuousLinearMap.tsum_inner_apply_eq_operatorTrace_of_mem_traceClass hQ_tc φ

end TraceClassBounds

/-! ### Measurability, adaptedness, $L^2$ propagation, and conditional noise moments -/

section StochasticProperties

open TopologicalSpace

variable {H Ω : Type*} {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] [SeparableSpace H]

private lemma measurable_fun_fin {Ω α : Type*} {n : ℕ} (m : MeasurableSpace Ω) [MeasurableSpace α]
    {f : Ω → Fin n → α} (hf : ∀ k, @Measurable Ω α m inferInstance fun ω ↦ f ω k) :
    @Measurable Ω (Fin n → α) m inferInstance f := by
  let _ : MeasurableSpace Ω := m
  exact measurable_pi_iff.2 hf

omit [InnerProductSpace ℝ H] [CompleteSpace H] [SeparableSpace H] in
private lemma measurable_gibbsWeights {N : ℕ} {ℰ : H → ℝ} (hℰ : Continuous ℰ) (α : ℝ) :
    Measurable (gibbsWeights ℰ α : (Fin N → H) → Fin N → ℝ) := by
  rw [measurable_pi_iff]
  intro j
  change Measurable fun x : Fin N → H ↦
    Real.exp (-α * ℰ (x j)) / ∑ l : Fin N, Real.exp (-α * ℰ (x l))
  have hcomp : ∀ l : Fin N, Measurable fun x : Fin N → H ↦ Real.exp (-α * ℰ (x l)) := fun l ↦
    ((Real.continuous_exp.comp (continuous_const.mul hℰ)).measurable).comp
      (measurable_pi_apply l)
  exact (hcomp j).div (Finset.measurable_sum Finset.univ fun l _ ↦ hcomp l)

private lemma measurable_consensusPoint {N : ℕ} {ℰ : H → ℝ} (hℰ : Continuous ℰ) (α : ℝ) :
    Measurable (consensusPoint ℰ α : (Fin N → H) → H) := by
  change Measurable fun x : Fin N → H ↦ ∑ j : Fin N, gibbsWeights ℰ α x j • x j
  refine Finset.measurable_sum Finset.univ fun j _ ↦ ?_
  have hw := (measurable_pi_apply j).comp (measurable_gibbsWeights hℰ α)
  exact hw.smul (measurable_pi_apply j)

/-- Measurability of `commonNoise β φ` as a continuous linear map of `z : Fin M → ℝ`. -/
theorem measurable_commonNoise {M : ℕ} (β : Fin M → ℝ) (φ : Fin M → H) :
    Measurable (commonNoise β φ) := by
  change Measurable fun z : Fin M → ℝ ↦ ∑ k : Fin M, (Real.sqrt (β k) * z k) • φ k
  refine Finset.measurable_sum Finset.univ fun k _ ↦ ?_
  exact (measurable_const.mul (measurable_pi_apply k)).smul measurable_const

private lemma measurable_cboStep {M N : ℕ} (lam σ h : ℝ) (β : Fin M → ℝ) (φ : Fin M → H)
    {ℰ : H → ℝ} (hℰ : Continuous ℰ) (α : ℝ) (i : Fin N) :
    Measurable fun p : (Fin N → H) × (Fin M → ℝ) ↦ cboStep lam σ h β φ ℰ α p.1 p.2 i := by
  simp_rw [cboStep_def, noiseIncrement_def]
  have hx : Measurable fun p : (Fin N → H) × (Fin M → ℝ) ↦ p.1 i :=
    (measurable_pi_apply i).comp measurable_fst
  have hm : Measurable fun p : (Fin N → H) × (Fin M → ℝ) ↦ consensusPoint ℰ α p.1 :=
    (measurable_consensusPoint hℰ α).comp measurable_fst
  have hz : Measurable fun p : (Fin N → H) × (Fin M → ℝ) ↦ commonNoise β φ p.2 :=
    (measurable_commonNoise β φ).comp measurable_snd
  have hdiff := hx.sub hm
  exact (hx.sub (hdiff.const_smul (lam * h))).add
    (((hdiff.norm.const_smul (σ * Real.sqrt h))).smul hz)

/-- Strong `ℱ n`-adaptedness of `cboTrajectory`: when `ℰ` is continuous, each initial position
`X₀ i` is strongly `ℱ 0`-measurable, and each `ζ n k` is strongly `ℱ (n + 1)`-measurable, every
particle trajectory `n ↦ cboTrajectory ... n i` is `StronglyAdapted ℱ`. -/
theorem stronglyAdapted_cboTrajectory {M N : ℕ} (lam σ h : ℝ) (β : Fin M → ℝ) (φ : Fin M → H)
    {ℰ : H → ℝ} (hℰ : Continuous ℰ) (α : ℝ) {ℱ : Filtration ℕ mΩ} {X₀ : Fin N → Ω → H}
    {ζ : ℕ → Fin M → Ω → ℝ} (hX₀_meas : ∀ i, StronglyMeasurable[ℱ 0] (X₀ i))
    (hζ_meas : ∀ n k, StronglyMeasurable[ℱ (n + 1)] (ζ n k)) :
    ∀ i : Fin N, StronglyAdapted ℱ (fun n ω ↦ cboTrajectory lam σ h β φ ℰ α X₀ ζ n i ω) := by
  have key : ∀ n : ℕ, ∀ i : Fin N,
      StronglyMeasurable[ℱ n] (cboTrajectory lam σ h β φ ℰ α X₀ ζ n i) := by
    intro n
    induction n with
    | zero => exact fun i ↦ hX₀_meas i
    | succ n ih =>
        intro i
        have hX_meas : @Measurable Ω (Fin N → H) (ℱ (n + 1)) inferInstance
            (fun ω j ↦ cboTrajectory lam σ h β φ ℰ α X₀ ζ n j ω) :=
          measurable_fun_fin (ℱ (n + 1)) fun j ↦ ((ih j).mono (ℱ.mono (Nat.le_succ n))).measurable
        have hZ_meas : @Measurable Ω (Fin M → ℝ) (ℱ (n + 1)) inferInstance
            (fun ω k ↦ ζ n k ω) :=
          measurable_fun_fin (ℱ (n + 1)) fun k ↦ (hζ_meas n k).measurable
        have hcomp : @Measurable Ω H (ℱ (n + 1)) inferInstance
            (cboTrajectory lam σ h β φ ℰ α X₀ ζ (n + 1) i) :=
          (measurable_cboStep lam σ h β φ hℰ α i).comp (hX_meas.prodMk hZ_meas)
        exact hcomp.stronglyMeasurable
  exact fun i n ↦ key n i

/-- Strong `ℱ n`-measurability of `consensusPoint` evaluated along `cboTrajectory`. -/
theorem stronglyMeasurable_consensusPoint_trajectory {M N : ℕ} (lam σ h : ℝ) (β : Fin M → ℝ)
    (φ : Fin M → H) {ℰ : H → ℝ} (hℰ : Continuous ℰ) (α : ℝ) {ℱ : Filtration ℕ mΩ}
    {X₀ : Fin N → Ω → H} {ζ : ℕ → Fin M → Ω → ℝ}
    (hX₀_meas : ∀ i, StronglyMeasurable[ℱ 0] (X₀ i))
    (hζ_meas : ∀ n k, StronglyMeasurable[ℱ (n + 1)] (ζ n k)) (n : ℕ) :
    StronglyMeasurable[ℱ n]
      (fun ω ↦ consensusPoint ℰ α (fun j ↦ cboTrajectory lam σ h β φ ℰ α X₀ ζ n j ω)) := by
  have hadp := stronglyAdapted_cboTrajectory lam σ h β φ hℰ α hX₀_meas hζ_meas
  have hX_meas : @Measurable Ω (Fin N → H) (ℱ n) inferInstance
      (fun ω j ↦ cboTrajectory lam σ h β φ ℰ α X₀ ζ n j ω) :=
    measurable_fun_fin (ℱ n) fun j ↦ (hadp j n).measurable
  exact ((measurable_consensusPoint hℰ α).comp hX_meas).stronglyMeasurable

/-- Strong `ℱ (n + 1)`-measurability of `noiseIncrement` at step `n`. -/
theorem stronglyMeasurable_noiseIncrement {M N : ℕ} (lam σ h : ℝ) (β : Fin M → ℝ)
    (φ : Fin M → H) {ℰ : H → ℝ} (hℰ : Continuous ℰ) (α : ℝ) {ℱ : Filtration ℕ mΩ}
    {X₀ : Fin N → Ω → H} {ζ : ℕ → Fin M → Ω → ℝ}
    (hX₀_meas : ∀ i, StronglyMeasurable[ℱ 0] (X₀ i))
    (hζ_meas : ∀ n k, StronglyMeasurable[ℱ (n + 1)] (ζ n k)) (n : ℕ) (i : Fin N) :
    StronglyMeasurable[ℱ (n + 1)] (fun ω ↦
      noiseIncrement σ h β φ ℰ α (fun j ↦ cboTrajectory lam σ h β φ ℰ α X₀ ζ n j ω)
        (fun k ↦ ζ n k ω) i) := by
  have hadp := stronglyAdapted_cboTrajectory lam σ h β φ hℰ α hX₀_meas hζ_meas
  have hX_sm : StronglyMeasurable[ℱ (n + 1)]
      (fun ω ↦ cboTrajectory lam σ h β φ ℰ α X₀ ζ n i ω) :=
    (hadp i n).mono (ℱ.mono (Nat.le_succ n))
  have hm_sm : StronglyMeasurable[ℱ (n + 1)]
      (fun ω ↦ consensusPoint ℰ α (fun j ↦ cboTrajectory lam σ h β φ ℰ α X₀ ζ n j ω)) :=
    (stronglyMeasurable_consensusPoint_trajectory lam σ h β φ hℰ α hX₀_meas hζ_meas n).mono
      (ℱ.mono (Nat.le_succ n))
  have hZ_meas : @Measurable Ω (Fin M → ℝ) (ℱ (n + 1)) inferInstance (fun ω k ↦ ζ n k ω) :=
    measurable_fun_fin (ℱ (n + 1)) fun k ↦ (hζ_meas n k).measurable
  have hZ_sm : StronglyMeasurable[ℱ (n + 1)] (fun ω ↦ commonNoise β φ (fun k ↦ ζ n k ω)) :=
    ((measurable_commonNoise β φ).comp hZ_meas).stronglyMeasurable
  exact ((((hX_sm.sub hm_sm).norm).const_mul (σ * Real.sqrt h))).smul hZ_sm

private lemma memLp_gaussianReal_id {μ : Measure Ω} {g : Ω → ℝ}
    (hg : HasLaw g (gaussianReal 0 1) μ) : MemLp g 2 μ :=
  hg.memLp (by simpa using memLp_id_gaussianReal (μ := 0) (v := 1) 2)

omit [CompleteSpace H] [MeasurableSpace H] [BorelSpace H] [SeparableSpace H] in
private lemma memLp_smul_const_real {μ : Measure Ω} {f : Ω → ℝ} (hf : MemLp f 2 μ) (v : H) :
    MemLp (fun ω ↦ f ω • v) 2 μ := by
  have hae : AEStronglyMeasurable (fun ω ↦ f ω • v) μ :=
    ((continuous_id.smul continuous_const).comp_aestronglyMeasurable hf.aestronglyMeasurable)
  refine (hf.norm.const_mul ‖v‖).mono' hae (Eventually.of_forall fun ω ↦ ?_)
  rw [norm_smul, Real.norm_eq_abs, mul_comm]

private lemma integral_gaussianReal_id_zero {μ : Measure Ω} {g : Ω → ℝ}
    (hg : HasLaw g (gaussianReal 0 1) μ) : ∫ ω, g ω ∂μ = 0 := by
  rw [hg.integral_eq, integral_id_gaussianReal]

private lemma integral_gaussianReal_sq_one {μ : Measure Ω} {g : Ω → ℝ}
    (hg : HasLaw g (gaussianReal 0 1) μ) : ∫ ω, g ω ^ 2 ∂μ = 1 := by
  have h_eq : (fun ω ↦ g ω ^ 2) = (fun x : ℝ ↦ x ^ 2) ∘ g := rfl
  rw [h_eq, hg.integral_comp (f := fun x : ℝ ↦ x ^ 2) (by fun_prop),
    TauCeti.Probability.integral_sq_gaussianReal]
  norm_num

omit [CompleteSpace H] [MeasurableSpace H] [BorelSpace H] [SeparableSpace H] in
/-- `commonNoise` driven by standard normal draws belongs to `L^2(μ; H)`. -/
theorem memLp_commonNoise {M : ℕ} (β : Fin M → ℝ) (φ : Fin M → H)
    {ζ_n : Fin M → Ω → ℝ} {μ : Measure Ω}
    (hζ_law : ∀ k, HasLaw (ζ_n k) (gaussianReal 0 1) μ) :
    MemLp (fun ω ↦ commonNoise β φ (fun k ↦ ζ_n k ω)) 2 μ := by
  simp_rw [commonNoise_def]
  refine memLp_finsetSum Finset.univ fun k _ ↦ ?_
  exact memLp_smul_const_real ((memLp_gaussianReal_id (hζ_law k)).const_mul (Real.sqrt (β k))) (φ k)

omit [MeasurableSpace H] [BorelSpace H] [SeparableSpace H] in
/-- The unconditional mean of `commonNoise` under standard normal draws vanishes. -/
theorem integral_commonNoise_eq_zero {M : ℕ} (β : Fin M → ℝ) (φ : Fin M → H)
    {ζ_n : Fin M → Ω → ℝ} {μ : Measure Ω}
    (hζ_law : ∀ k, HasLaw (ζ_n k) (gaussianReal 0 1) μ) :
    ∫ ω, commonNoise β φ (fun k ↦ ζ_n k ω) ∂μ = 0 := by
  simp_rw [commonNoise_def]
  have hint : ∀ k ∈ (Finset.univ : Finset (Fin M)),
      Integrable (fun ω ↦ (Real.sqrt (β k) * ζ_n k ω) • φ k) μ := fun k _ ↦ by
    let : IsFiniteMeasure μ := (hζ_law k).isFiniteMeasure
    have hgk : Integrable (fun ω ↦ Real.sqrt (β k) * ζ_n k ω) μ :=
      ((memLp_gaussianReal_id (hζ_law k)).integrable one_le_two).const_mul (Real.sqrt (β k))
    exact hgk.smul_const (φ k)
  rw [integral_finsetSum Finset.univ hint]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [integral_smul_const, integral_const_mul, integral_gaussianReal_id_zero (hζ_law k),
    mul_zero, zero_smul]

omit [CompleteSpace H] [MeasurableSpace H] [BorelSpace H] [SeparableSpace H] in
/-- The expected squared norm of `commonNoise` under orthonormal `φ` and standard normal draws
equals `truncatedTrace β`. -/
theorem integral_norm_sq_commonNoise_eq {M : ℕ} {β : Fin M → ℝ} {φ : Fin M → H}
    (hφ : Orthonormal ℝ φ) (hβ : ∀ k, 0 ≤ β k) {ζ_n : Fin M → Ω → ℝ} {μ : Measure Ω}
    (hζ_law : ∀ k, HasLaw (ζ_n k) (gaussianReal 0 1) μ) :
    ∫ ω, ‖commonNoise β φ (fun k ↦ ζ_n k ω)‖ ^ 2 ∂μ = truncatedTrace β := by
  simp_rw [norm_sq_commonNoise_eq hφ hβ]
  have hint : ∀ k ∈ (Finset.univ : Finset (Fin M)),
      Integrable (fun ω ↦ β k * ζ_n k ω ^ 2) μ := fun k _ ↦
    ((memLp_gaussianReal_id (hζ_law k)).integrable_sq).const_mul (β k)
  rw [integral_finsetSum Finset.univ hint, truncatedTrace_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [integral_const_mul, integral_gaussianReal_sq_one (hζ_law k), mul_one]

private lemma indepFun_of_stronglyMeasurable_indep {α β : Type*}
    {m mΩ : MeasurableSpace Ω} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure Ω} {Z : Ω → β}
    (hind : Indep (MeasurableSpace.comap Z inferInstance) m μ)
    {X : Ω → α} (hX : Measurable[m] X) :
    X ⟂ᵢ[μ] Z :=
  (indep_of_indep_of_le_right hind hX.comap_le).symm

/-- `MemLp` propagation for `consensusPoint` whenever all particles are in `L^2(μ; H)`. -/
theorem memLp_consensusPoint_of_memLp {N : ℕ} [NeZero N] {ℰ : H → ℝ} (hℰ : Continuous ℰ)
    (α : ℝ) {x : Fin N → Ω → H} {μ : Measure Ω} (hm : ∀ j, AEStronglyMeasurable (x j) μ)
    (hx : ∀ j, MemLp (x j) 2 μ) :
    MemLp (fun ω ↦ consensusPoint ℰ α (fun j ↦ x j ω)) 2 μ := by
  have hmeas : AEStronglyMeasurable (fun ω ↦ consensusPoint ℰ α (fun j ↦ x j ω)) μ := by
    have hpi : AEMeasurable (fun ω j ↦ x j ω) μ :=
      aemeasurable_pi_iff.2 fun j ↦ (hm j).aemeasurable
    exact ((measurable_consensusPoint hℰ α).comp_aemeasurable hpi).aestronglyMeasurable
  have hsum : MemLp (fun ω ↦ ∑ j : Fin N, ‖x j ω‖) 2 μ :=
    memLp_finsetSum Finset.univ fun j _ ↦ (hx j).norm
  refine hsum.mono' hmeas (Eventually.of_forall fun ω ↦ ?_)
  rw [consensusPoint_def]
  refine (norm_sum_le Finset.univ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [norm_smul, Real.norm_of_nonneg (gibbsWeights_nonneg ℰ α (fun l ↦ x l ω) j)]
  exact mul_le_of_le_one_left (norm_nonneg _) (gibbsWeights_le_one ℰ α (fun l ↦ x l ω) j)

/-- $L^2$ moment propagation along `cboTrajectory`: when initial positions belong to `L^2(μ; H)`
and each step's Gaussian vector `ζ n` is independent of `ℱ n`, every particle
`cboTrajectory ... n i` belongs to `L^2(μ; H)`. -/
theorem memLp_cboTrajectory {M N : ℕ} [NeZero N] (lam σ h : ℝ) (β : Fin M → ℝ) (φ : Fin M → H)
    {ℰ : H → ℝ} (hℰ : Continuous ℰ) (α : ℝ) {ℱ : Filtration ℕ mΩ} {μ : Measure Ω}
    {X₀ : Fin N → Ω → H} {ζ : ℕ → Fin M → Ω → ℝ}
    (hX₀_meas : ∀ i, StronglyMeasurable[ℱ 0] (X₀ i)) (hX₀_L2 : ∀ i, MemLp (X₀ i) 2 μ)
    (hζ_meas : ∀ n k, StronglyMeasurable[ℱ (n + 1)] (ζ n k))
    (hζ_law : ∀ n k, HasLaw (ζ n k) (gaussianReal 0 1) μ)
    (hζ_indep : ∀ n, Indep (MeasurableSpace.comap (fun ω k ↦ ζ n k ω) inferInstance) (ℱ n) μ) :
    ∀ n : ℕ, ∀ i : Fin N, MemLp (cboTrajectory lam σ h β φ ℰ α X₀ ζ n i) 2 μ := by
  have hadp := stronglyAdapted_cboTrajectory lam σ h β φ hℰ α hX₀_meas hζ_meas
  intro n
  induction n with
  | zero => exact fun i ↦ hX₀_L2 i
  | succ n ih =>
      intro i
      set Xn : Fin N → Ω → H := fun j ω ↦ cboTrajectory lam σ h β φ ℰ α X₀ ζ n j ω
      set mn : Ω → H := fun ω ↦ consensusPoint ℰ α (fun j ↦ Xn j ω)
      set Zn : Ω → H := fun ω ↦ commonNoise β φ (fun k ↦ ζ n k ω)
      have hXn_sm : ∀ j, StronglyMeasurable[ℱ n] (Xn j) := fun j ↦ hadp j n
      have hmn_sm : StronglyMeasurable[ℱ n] mn :=
        stronglyMeasurable_consensusPoint_trajectory lam σ h β φ hℰ α hX₀_meas hζ_meas n
      have hmn_L2 : MemLp mn 2 μ :=
        memLp_consensusPoint_of_memLp hℰ α
          (fun j ↦ ((hXn_sm j).mono (ℱ.le n)).aestronglyMeasurable) ih
      have hdiff_sm : StronglyMeasurable[ℱ n] (fun ω ↦ Xn i ω - mn ω) := (hXn_sm i).sub hmn_sm
      have hdiff_L2 : MemLp (fun ω ↦ Xn i ω - mn ω) 2 μ := (ih i).sub hmn_L2
      have hscal_meas : Measurable[ℱ n] (fun ω ↦ σ * Real.sqrt h * ‖Xn i ω - mn ω‖) :=
        ((hdiff_sm.norm).const_mul (σ * Real.sqrt h)).measurable
      have hscal_L2 : MemLp (fun ω ↦ σ * Real.sqrt h * ‖Xn i ω - mn ω‖) 2 μ :=
        hdiff_L2.norm.const_mul (σ * Real.sqrt h)
      have hZ_meas_comap :
          Measurable[(MeasurableSpace.comap (fun ω k ↦ ζ n k ω) inferInstance)] Zn :=
        (measurable_commonNoise β φ).comp (comap_measurable (f := fun ω k ↦ ζ n k ω))
      have hZ_L2 : MemLp Zn 2 μ := memLp_commonNoise β φ (hζ_law n)
      have hind_pair : (fun ω ↦ σ * Real.sqrt h * ‖Xn i ω - mn ω‖) ⟂ᵢ[μ] Zn := by
        have hcomp_indep :
            Indep (MeasurableSpace.comap Zn inferInstance) (ℱ n) μ :=
          indep_of_indep_of_le_left (hζ_indep n) hZ_meas_comap.comap_le
        exact indepFun_of_stronglyMeasurable_indep hcomp_indep hscal_meas
      have hind_sq :
          (fun ω ↦ (σ * Real.sqrt h * ‖Xn i ω - mn ω‖) ^ 2) ⟂ᵢ[μ] (fun ω ↦ ‖Zn ω‖ ^ 2) :=
        hind_pair.comp (measurable_id.pow_const 2) (continuous_norm.pow 2).measurable
      have hint_sq :
          Integrable (fun ω ↦ ‖(σ * Real.sqrt h * ‖Xn i ω - mn ω‖) • Zn ω‖ ^ 2) μ := by
        have h1 : Integrable (fun ω ↦ (σ * Real.sqrt h * ‖Xn i ω - mn ω‖) ^ 2) μ :=
          hscal_L2.integrable_sq
        have h2 : Integrable (fun ω ↦ ‖Zn ω‖ ^ 2) μ := hZ_L2.norm.integrable_sq
        have hmul :
            (fun ω ↦ ‖(σ * Real.sqrt h * ‖Xn i ω - mn ω‖) • Zn ω‖ ^ 2) =
              (fun ω ↦ (σ * Real.sqrt h * ‖Xn i ω - mn ω‖) ^ 2) * (fun ω ↦ ‖Zn ω‖ ^ 2) := by
          ext ω
          simp only [Pi.mul_apply, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
        rw [hmul]
        exact hind_sq.integrable_mul h1 h2
      have hnoise_L2 : MemLp (fun ω ↦
          noiseIncrement σ h β φ ℰ α (fun j ↦ Xn j ω) (fun k ↦ ζ n k ω) i) 2 μ := by
        have hae : AEStronglyMeasurable
            (fun ω ↦ noiseIncrement σ h β φ ℰ α (fun j ↦ Xn j ω) (fun k ↦ ζ n k ω) i) μ :=
          ((stronglyMeasurable_noiseIncrement lam σ h β φ hℰ α hX₀_meas hζ_meas n i).mono
            (ℱ.le (n + 1))).aestronglyMeasurable
        exact (memLp_two_iff_integrable_sq_norm hae).2 hint_sq
      have hstep_eq : cboTrajectory lam σ h β φ ℰ α X₀ ζ (n + 1) i =
          fun ω ↦ Xn i ω - (lam * h) • (Xn i ω - mn ω) +
            noiseIncrement σ h β φ ℰ α (fun j ↦ Xn j ω) (fun k ↦ ζ n k ω) i := by
        ext ω
        rw [cboTrajectory_succ, cboStep_def]
      rw [hstep_eq]
      exact ((ih i).sub (hdiff_L2.const_smul (lam * h))).add hnoise_L2

/-- Every `noiseIncrement` along `cboTrajectory` belongs to `L^2(μ; H)`. -/
theorem memLp_noiseIncrement {M N : ℕ} [NeZero N] (lam σ h : ℝ) (β : Fin M → ℝ) (φ : Fin M → H)
    {ℰ : H → ℝ} (hℰ : Continuous ℰ) (α : ℝ) {ℱ : Filtration ℕ mΩ} {μ : Measure Ω}
    {X₀ : Fin N → Ω → H} {ζ : ℕ → Fin M → Ω → ℝ}
    (hX₀_meas : ∀ i, StronglyMeasurable[ℱ 0] (X₀ i)) (hX₀_L2 : ∀ i, MemLp (X₀ i) 2 μ)
    (hζ_meas : ∀ n k, StronglyMeasurable[ℱ (n + 1)] (ζ n k))
    (hζ_law : ∀ n k, HasLaw (ζ n k) (gaussianReal 0 1) μ)
    (hζ_indep : ∀ n, Indep (MeasurableSpace.comap (fun ω k ↦ ζ n k ω) inferInstance) (ℱ n) μ)
    (n : ℕ) (i : Fin N) :
    MemLp (fun ω ↦
      noiseIncrement σ h β φ ℰ α (fun j ↦ cboTrajectory lam σ h β φ ℰ α X₀ ζ n j ω)
        (fun k ↦ ζ n k ω) i) 2 μ := by
  have htraj := memLp_cboTrajectory lam σ h β φ hℰ α hX₀_meas hX₀_L2 hζ_meas hζ_law hζ_indep
  have hadp := stronglyAdapted_cboTrajectory lam σ h β φ hℰ α hX₀_meas hζ_meas
  set Xn := cboTrajectory lam σ h β φ ℰ α X₀ ζ n
  set Xn1 := cboTrajectory lam σ h β φ ℰ α X₀ ζ (n + 1)
  have hmn_L2 : MemLp (fun ω ↦ consensusPoint ℰ α (fun j ↦ Xn j ω)) 2 μ :=
    memLp_consensusPoint_of_memLp hℰ α
      (fun j ↦ ((hadp j n).mono (ℱ.le n)).aestronglyMeasurable) (htraj n)
  have hEq : (fun ω ↦ noiseIncrement σ h β φ ℰ α (fun j ↦ Xn j ω) (fun k ↦ ζ n k ω) i) =
      fun ω ↦ Xn1 i ω - Xn i ω + (lam * h) • (Xn i ω - consensusPoint ℰ α (fun j ↦ Xn j ω)) := by
    ext ω
    simp only [Xn1, cboTrajectory_succ, cboStep_def]
    abel
  rw [hEq]
  exact ((htraj (n + 1) i).sub (htraj n i)).add (((htraj n i).sub hmn_L2).const_smul (lam * h))

/-- Conditional mean-zero property of `noiseIncrement` given `ℱ n`:
`μ[𝓝_n^i | ℱ n] =ᵐ[μ] 0`. -/
theorem condExp_noiseIncrement_ae_eq_zero {M N : ℕ} [NeZero N] (lam σ h : ℝ) (β : Fin M → ℝ)
    (φ : Fin M → H) {ℰ : H → ℝ} (hℰ : Continuous ℰ) (α : ℝ) {ℱ : Filtration ℕ mΩ}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X₀ : Fin N → Ω → H} {ζ : ℕ → Fin M → Ω → ℝ}
    (hX₀_meas : ∀ i, StronglyMeasurable[ℱ 0] (X₀ i)) (hX₀_L2 : ∀ i, MemLp (X₀ i) 2 μ)
    (hζ_meas : ∀ n k, StronglyMeasurable[ℱ (n + 1)] (ζ n k))
    (hζ_law : ∀ n k, HasLaw (ζ n k) (gaussianReal 0 1) μ)
    (hζ_indep : ∀ n, Indep (MeasurableSpace.comap (fun ω k ↦ ζ n k ω) inferInstance) (ℱ n) μ)
    (n : ℕ) (i : Fin N) :
    μ[fun ω ↦
      noiseIncrement σ h β φ ℰ α (fun j ↦ cboTrajectory lam σ h β φ ℰ α X₀ ζ n j ω)
        (fun k ↦ ζ n k ω) i | ℱ n] =ᵐ[μ] 0 := by
  have hadp := stronglyAdapted_cboTrajectory lam σ h β φ hℰ α hX₀_meas hζ_meas
  have hnoise_L2 :=
    memLp_noiseIncrement lam σ h β φ hℰ α hX₀_meas hX₀_L2 hζ_meas hζ_law hζ_indep n i
  set Xn := cboTrajectory lam σ h β φ ℰ α X₀ ζ n
  set mn : Ω → H := fun ω ↦ consensusPoint ℰ α (fun j ↦ Xn j ω)
  set c : Ω → ℝ := fun ω ↦ σ * Real.sqrt h * ‖Xn i ω - mn ω‖
  set Z : Ω → H := fun ω ↦ commonNoise β φ (fun k ↦ ζ n k ω)
  have hmn_sm : StronglyMeasurable[ℱ n] mn :=
    stronglyMeasurable_consensusPoint_trajectory lam σ h β φ hℰ α hX₀_meas hζ_meas n
  have hc_sm : StronglyMeasurable[ℱ n] c :=
    ((hadp i n).sub hmn_sm).norm.const_mul (σ * Real.sqrt h)
  have hZ_meas_comap :
      Measurable[(MeasurableSpace.comap (fun ω k ↦ ζ n k ω) inferInstance)] Z :=
    (measurable_commonNoise β φ).comp (comap_measurable (f := fun ω k ↦ ζ n k ω))
  have hZ_meas : Measurable Z :=
    (measurable_commonNoise β φ).comp
      (measurable_pi_iff.2 fun k ↦ ((hζ_meas n k).mono (ℱ.le (n + 1))).measurable)
  have hZ_indep : Indep (MeasurableSpace.comap Z inferInstance) (ℱ n) μ :=
    indep_of_indep_of_le_left (hζ_indep n) hZ_meas_comap.comap_le
  have hZ_L2 : MemLp Z 2 μ := memLp_commonNoise β φ (hζ_law n)
  have hZ_int : Integrable Z μ := hZ_L2.integrable one_le_two
  have hnoise_int : Integrable (c • Z) μ := hnoise_L2.integrable one_le_two
  have hpull : μ[c • Z | ℱ n] =ᵐ[μ] c • μ[Z | ℱ n] :=
    condExp_smul_of_aestronglyMeasurable_left hc_sm.aestronglyMeasurable hnoise_int hZ_int
  have hZ_cond : μ[Z | ℱ n] =ᵐ[μ] μ[Z | ⊥] := by
    refine ProbabilityTheory.Indep.condExp_eq_of_le_of_stronglyMeasurable_sup
      hZ_indep.symm bot_le (ℱ.le n) hZ_meas.comap_le ?_ hZ_int
    rw [bot_sup_eq]
    exact (comap_measurable (f := Z)).stronglyMeasurable
  have hZ_bot : μ[Z | ⊥] = fun _ ↦ ∫ ω, Z ω ∂μ := condExp_bot Z
  have hZ_mean : ∫ ω, Z ω ∂μ = 0 := integral_commonNoise_eq_zero β φ (hζ_law n)
  refine hpull.trans ?_
  filter_upwards [hZ_cond] with ω h1
  simp only [Pi.zero_apply]
  change c ω • μ[Z | ℱ n] ω = 0
  rw [h1, hZ_bot, hZ_mean, smul_zero]

/-- Conditional variance identity for `noiseIncrement` given `ℱ n` (Remark 2.2-(2)):
when `0 ≤ h`, `Orthonormal ℝ φ`, and `∀ k, 0 ≤ β k`,
`μ[‖𝓝_n^i‖ ^ 2 | ℱ n] =ᵐ[μ] fun ω ↦ σ ^ 2 * h * C_{Q,M} * ‖X_n^i ω - m_n ω‖ ^ 2`. -/
theorem condExp_norm_sq_noiseIncrement_ae_eq {M N : ℕ} [NeZero N] (lam σ : ℝ) {h : ℝ} (hh : 0 ≤ h)
    {β : Fin M → ℝ} (hβ : ∀ k, 0 ≤ β k) {φ : Fin M → H} (hφ : Orthonormal ℝ φ)
    {ℰ : H → ℝ} (hℰ : Continuous ℰ) (α : ℝ) {ℱ : Filtration ℕ mΩ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X₀ : Fin N → Ω → H} {ζ : ℕ → Fin M → Ω → ℝ}
    (hX₀_meas : ∀ i, StronglyMeasurable[ℱ 0] (X₀ i)) (hX₀_L2 : ∀ i, MemLp (X₀ i) 2 μ)
    (hζ_meas : ∀ n k, StronglyMeasurable[ℱ (n + 1)] (ζ n k))
    (hζ_law : ∀ n k, HasLaw (ζ n k) (gaussianReal 0 1) μ)
    (hζ_indep : ∀ n, Indep (MeasurableSpace.comap (fun ω k ↦ ζ n k ω) inferInstance) (ℱ n) μ)
    (n : ℕ) (i : Fin N) :
    μ[fun ω ↦ ‖noiseIncrement σ h β φ ℰ α
        (fun j ↦ cboTrajectory lam σ h β φ ℰ α X₀ ζ n j ω) (fun k ↦ ζ n k ω) i‖ ^ 2 | ℱ n]
      =ᵐ[μ]
    fun ω ↦ σ ^ 2 * h * truncatedTrace β *
      ‖cboTrajectory lam σ h β φ ℰ α X₀ ζ n i ω -
        consensusPoint ℰ α (fun j ↦ cboTrajectory lam σ h β φ ℰ α X₀ ζ n j ω)‖ ^ 2 := by
  have hadp := stronglyAdapted_cboTrajectory lam σ h β φ hℰ α hX₀_meas hζ_meas
  have hnoise_L2 :=
    memLp_noiseIncrement lam σ h β φ hℰ α hX₀_meas hX₀_L2 hζ_meas hζ_law hζ_indep n i
  set Xn := cboTrajectory lam σ h β φ ℰ α X₀ ζ n
  set mn : Ω → H := fun ω ↦ consensusPoint ℰ α (fun j ↦ Xn j ω)
  set f : Ω → ℝ := fun ω ↦ σ ^ 2 * h * ‖Xn i ω - mn ω‖ ^ 2
  set Z : Ω → H := fun ω ↦ commonNoise β φ (fun k ↦ ζ n k ω)
  have hmn_sm : StronglyMeasurable[ℱ n] mn :=
    stronglyMeasurable_consensusPoint_trajectory lam σ h β φ hℰ α hX₀_meas hζ_meas n
  have hf_sm : StronglyMeasurable[ℱ n] f :=
    (((hadp i n).sub hmn_sm).norm.pow 2).const_mul (σ ^ 2 * h)
  have hZ_meas_comap :
      Measurable[(MeasurableSpace.comap (fun ω k ↦ ζ n k ω) inferInstance)] Z :=
    (measurable_commonNoise β φ).comp (comap_measurable (f := fun ω k ↦ ζ n k ω))
  have hZ_meas : Measurable Z :=
    (measurable_commonNoise β φ).comp
      (measurable_pi_iff.2 fun k ↦ ((hζ_meas n k).mono (ℱ.le (n + 1))).measurable)
  have hZ_indep : Indep (MeasurableSpace.comap Z inferInstance) (ℱ n) μ :=
    indep_of_indep_of_le_left (hζ_indep n) hZ_meas_comap.comap_le
  have hZ_L2 : MemLp Z 2 μ := memLp_commonNoise β φ (hζ_law n)
  have hZ_sq_int : Integrable (fun ω ↦ ‖Z ω‖ ^ 2) μ := hZ_L2.norm.integrable_sq
  have hnoise_sq_eq :
      (fun ω ↦ ‖noiseIncrement σ h β φ ℰ α (fun j ↦ Xn j ω) (fun k ↦ ζ n k ω) i‖ ^ 2) =
        f * (fun ω ↦ ‖Z ω‖ ^ 2) := by
    ext ω
    simp only [noiseIncrement_def, Pi.mul_apply, f, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      Real.sq_sqrt hh]
    ring
  have hnoise_sq_int : Integrable (f * (fun ω ↦ ‖Z ω‖ ^ 2)) μ :=
    hnoise_sq_eq ▸ hnoise_L2.norm.integrable_sq
  have hpull : μ[f * (fun ω ↦ ‖Z ω‖ ^ 2) | ℱ n] =ᵐ[μ] f * μ[fun ω ↦ ‖Z ω‖ ^ 2 | ℱ n] :=
    condExp_mul_of_stronglyMeasurable_left hf_sm hnoise_sq_int hZ_sq_int
  have hZ_sq_cond : μ[fun ω ↦ ‖Z ω‖ ^ 2 | ℱ n] =ᵐ[μ] μ[fun ω ↦ ‖Z ω‖ ^ 2 | ⊥] := by
    refine ProbabilityTheory.Indep.condExp_eq_of_le_of_stronglyMeasurable_sup
      hZ_indep.symm bot_le (ℱ.le n) hZ_meas.comap_le ?_ hZ_sq_int
    rw [bot_sup_eq]
    have hZm : Measurable[MeasurableSpace.comap Z inferInstance] (fun ω ↦ ‖Z ω‖ ^ 2) :=
      (continuous_norm.pow 2).measurable.comp (comap_measurable (f := Z))
    exact hZm.stronglyMeasurable
  have hZ_sq_bot : μ[fun ω ↦ ‖Z ω‖ ^ 2 | ⊥] = fun _ ↦ ∫ ω, ‖Z ω‖ ^ 2 ∂μ :=
    condExp_bot (fun ω ↦ ‖Z ω‖ ^ 2)
  have hZ_sq_int_val : ∫ ω, ‖Z ω‖ ^ 2 ∂μ = truncatedTrace β :=
    integral_norm_sq_commonNoise_eq hφ hβ (hζ_law n)
  rw [hnoise_sq_eq]
  refine hpull.trans ?_
  filter_upwards [hZ_sq_cond] with ω h1
  simp only [Pi.mul_apply, f]
  rw [h1, hZ_sq_bot, hZ_sq_int_val]
  ring

end StochasticProperties

end Papers.arxiv_2608_23066
