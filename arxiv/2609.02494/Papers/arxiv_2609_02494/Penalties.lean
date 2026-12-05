module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Bemporad, Tatiana Tatarenko,
   "Learning Parametric Monotone Games", arXiv:2609.02494 (v1),
   https://arxiv.org/abs/2609.02494. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_02494.Equilibria

import PaperLib.Analysis.Matrix.Cholesky
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.WithLp

/-!
# Direct and Inverse Learning Losses and Monotonicity Violation Penalties

Formalization of Sections 2.1–2.3 and Section 3 of Alberto Bemporad and Tatiana Tatarenko,
*Learning Parametric Monotone Games* (`arXiv:2609.02494v1`):

1. **Agent best responses and training losses** (Sections 2.1–2.3): `IsAgentBestResponse`,
   `agentBestResponse`, direct cost loss `directCostLoss` (`\mathcal{L}_{DJ}`), inverse bilevel
   best-response loss `inverseBRLoss` (`\mathcal{L}_{DX}`), and optional NE sample losses
   `nePseudogradLoss` (`\mathcal{L}_{EF}`), `neCostLoss` (`\mathcal{L}_{EJ}`), and `neBRLoss`
   (`\mathcal{L}_{EX}`).
2. **Monotonicity-promoting penalties and regularized objective** (Section 3):
   pairwise operator violation penalty `monotonePenaltyPairwise` (`\mathcal{L}_{M1}`), spectral
   minimum-eigenvalue penalty `monotonePenaltyMinEig` (`\mathcal{L}_{M2}`), auxiliary ICNN
   Hessian-matching penalty `monotonePenaltyHessian` (`\mathcal{L}_{M3}`), and combined regularized
   objective `totalLearningLoss`, together with global penalty soundness and a finite-sample
   non-sufficiency witness (`exists_zero_monotonePenalty_not_monotone_fin2`).

## Main declarations

* **Best responses & data losses**: `IsAgentBestResponse`,
  `isAgentBestResponse_iff_gradient_eq_zero`,
  `existsUnique_isAgentBestResponse_of_stronglyMonotone`, `agentBestResponse`,
  `agentBestResponse_spec`, `agentBestResponse_eq_of_strictConvexOn`, `directCostLoss`,
  `inverseBRLoss`, `inverseBRLoss_eq_of_strictConvexOn`, `nePseudogradLoss`,
  `nePseudogradLoss_eq_zero_of_isUnconstrainedNE`, `neCostLoss`, `neBRLoss`,
  `neBRLoss_eq_zero_of_isUnconstrainedNE`.
* **Monotonicity penalties**: `symmPartMinEig`, `symmPartMinEig_ge_iff_posSemidef`,
  `frobeniusNormSq`, `frobeniusNormSq_eq_zero_iff`, `monotonePenaltyPairwise`,
  `monotonePenaltyMinEig`, `monotonePenaltyHessian`, `totalLearningLoss`,
  `monotonePenaltyPairwise_eq_zero_of_isParametricMonotoneGame`,
  `monotonePenaltyMinEig_eq_zero_of_isParametricMonotoneGame`,
  `isParametricMonotoneGame_of_monotonePenaltyHessian_eq_zero_everywhere`,
  `symmPart_posSemidef_of_monotonePenaltyHessian_eq_zero`,
  `exists_zero_monotonePenalty_not_monotone_fin2`.

## Source correspondence

Anchored to `main.tex` (Sections 2.1–3, lines 152–256):
`\eqref{eq:training_problem-J}`, `\eqref{eq:bilevel}`, `\eqref{eq:NE-samples-F}`–
`\eqref{eq:NE-samples-X}`, and
(`\eqref{eq:monotonicity-violation-1}`–`\eqref{eq:learning-problem-point}`).

## Formalization Notes

None in Sections 2.1–3; see `README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_02494

open Filter InnerProductSpace Matrix Set Topology
open PaperLib.Optimization.FirstOrder
open scoped ComplexOrder Gradient Matrix

/-! ### 1. Spectral Minimum Eigenvalue and Frobenius Norm Primitives -/

section SpectralAndFrobenius

/-- Minimum eigenvalue $\lambda_{\min}(B + B^\top)$ of `B + Bᵀ` on `Fin d` when `0 < d`. -/
def symmPartMinEig {d : ℕ} (hd : 0 < d) (B : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  (by rw [Matrix.isHermitian_iff_isSymm]; change (B + Bᵀ)ᵀ = B + Bᵀ; simp [add_comm] :
    (B + Bᵀ).IsHermitian).eigenvalues₀
    ⟨d - 1, by rw [Fintype.card_fin]; exact Nat.sub_lt hd zero_lt_one⟩

theorem symmPartMinEig_def {d : ℕ} (hd : 0 < d) (B : Matrix (Fin d) (Fin d) ℝ) :
    symmPartMinEig hd B =
      (by rw [Matrix.isHermitian_iff_isSymm]; change (B + Bᵀ)ᵀ = B + Bᵀ; simp [add_comm] :
        (B + Bᵀ).IsHermitian).eigenvalues₀
        ⟨d - 1, by rw [Fintype.card_fin]; exact Nat.sub_lt hd zero_lt_one⟩ := by rfl

/-- Spectral PSD equivalence: `2 * μ ≤ symmPartMinEig hd B` holds if and only if
`((1 / 2 : ℝ) • (B + Bᵀ) - μ • 1).PosSemidef`. -/
theorem symmPartMinEig_ge_iff_posSemidef {d : ℕ} (hd : 0 < d)
    (B : Matrix (Fin d) (Fin d) ℝ) (μ : ℝ) :
    2 * μ ≤ symmPartMinEig hd B ↔
      ((1 / 2 : ℝ) • (B + Bᵀ) - μ • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef := by
  have hS : (B + Bᵀ).IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm]; change (B + Bᵀ)ᵀ = B + Bᵀ; simp [add_comm]
  let U := hS.eigenvectorUnitary
  have hspec : (1 / 2 : ℝ) • (B + Bᵀ) - μ • (1 : Matrix (Fin d) (Fin d) ℝ) =
      Unitary.conjStarAlgAut ℝ (Matrix (Fin d) (Fin d) ℝ) U
        (Matrix.diagonal fun i ↦ (1 / 2 : ℝ) * hS.eigenvalues i - μ) := by
    have hS_eq : B + Bᵀ =
        Unitary.conjStarAlgAut ℝ (Matrix (Fin d) (Fin d) ℝ) U (Matrix.diagonal hS.eigenvalues) := by
      simpa [U] using hS.spectral_theorem
    have hdiag : Matrix.diagonal (fun i : Fin d ↦ (1 / 2 : ℝ) * hS.eigenvalues i - μ) =
        (1 / 2 : ℝ) • Matrix.diagonal hS.eigenvalues -
          μ • (1 : Matrix (Fin d) (Fin d) ℝ) := by
      ext i j; rcases eq_or_ne i j with rfl | hne <;> [simp; simp [hne]]
    rw [hdiag, map_sub, map_smul, map_smul, map_one, ← hS_eq]
  have hpsd_iff : ((1 / 2 : ℝ) • (B + Bᵀ) - μ • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef ↔
      ∀ i : Fin d, 2 * μ ≤ hS.eigenvalues i := by
    rw [hspec, Unitary.conjStarAlgAut_apply,
      Unitary.isUnit_coe.posSemidef_star_right_conjugate_iff, Matrix.posSemidef_diagonal_iff]
    refine forall_congr' fun i ↦ ?_
    constructor <;> intro h <;> linarith
  rw [hpsd_iff, symmPartMinEig_def]
  let e : Fin (Fintype.card (Fin d)) ≃ Fin d :=
    Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin d)))
  let kLast : Fin (Fintype.card (Fin d)) :=
    ⟨d - 1, by rw [Fintype.card_fin]; exact Nat.sub_lt hd zero_lt_one⟩
  constructor
  · intro h i
    have hk_le : e.symm i ≤ kLast := by
      change (e.symm i).1 ≤ d - 1
      have hlt : (e.symm i).1 < d := by simpa [Fintype.card_fin] using (e.symm i).isLt
      omega
    exact h.trans (hS.eigenvalues₀_antitone hk_le)
  · intro h; simpa [Matrix.IsHermitian.eigenvalues, e] using h (e kLast)

/-- Squared Frobenius norm `‖A‖_F^2 = ∑ r c, (A r c)^2` of a real matrix `A`. -/
def frobeniusNormSq {ι κ : Type*} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℝ) : ℝ :=
  ∑ r : ι, ∑ c : κ, (A r c) ^ 2

theorem frobeniusNormSq_def {ι κ : Type*} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℝ) :
    frobeniusNormSq A = ∑ r : ι, ∑ c : κ, (A r c) ^ 2 := by rfl

/-- Nonnegativity of `frobeniusNormSq`. -/
theorem frobeniusNormSq_nonneg {ι κ : Type*} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℝ) :
    0 ≤ frobeniusNormSq A := by rw [frobeniusNormSq_def]; positivity

/-- `frobeniusNormSq A = 0` if and only if `A = 0`. -/
@[simp]
theorem frobeniusNormSq_eq_zero_iff {ι κ : Type*} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℝ) :
    frobeniusNormSq A = 0 ↔ A = 0 := by
  rw [frobeniusNormSq_def, Finset.sum_eq_zero_iff_of_nonneg fun r _ ↦
    Finset.sum_nonneg fun c _ ↦ sq_nonneg (A r c)]
  simp only [Finset.mem_univ, forall_const]
  refine ⟨fun h ↦ ?_, fun h r ↦ by subst h; simp⟩
  ext r c
  exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
    sq_nonneg (A r k)).mp (h r) c (Finset.mem_univ c))

end SpectralAndFrobenius

/-! ### 2. Best Responses and Direct, Inverse, and NE Sample Losses -/

section LearningLosses

private lemma isVariationalInequalitySol_univ_iff' {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {G : E → E} {x : E} :
    GameTheory.IsVariationalInequalitySol Set.univ G x ↔ G x = 0 := by
  rw [GameTheory.isVariationalInequalitySol_iff]
  refine ⟨fun ⟨_, hvi⟩ ↦ ?_, fun hzero ↦ ⟨Set.mem_univ x, fun y _ ↦ by simp [hzero]⟩⟩
  have hneg := hvi (x - G x) (Set.mem_univ _)
  rw [sub_sub_cancel_left, inner_neg_right, real_inner_self_eq_norm_sq, neg_nonneg] at hneg
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hneg (sq_nonneg _)))

variable {N m K KStar : ℕ} {n : Fin N → ℕ}

/-- Agent `i`'s decision `y` is an unconstrained best response to `(x, p)`. -/
def IsAgentBestResponse (J : Fin N → AgentSpace n → EuclideanSpace ℝ (Fin m) → ℝ)
    (i : Fin N) (x : AgentSpace n) (p : EuclideanSpace ℝ (Fin m))
    (y : EuclideanSpace ℝ (Fin (n i))) : Prop :=
  ∀ z : EuclideanSpace ℝ (Fin (n i)), J i (agentUpdate x i y) p ≤ J i (agentUpdate x i z) p

theorem isAgentBestResponse_def (J : Fin N → AgentSpace n → EuclideanSpace ℝ (Fin m) → ℝ)
    (i : Fin N) (x : AgentSpace n) (p : EuclideanSpace ℝ (Fin m))
    (y : EuclideanSpace ℝ (Fin (n i))) : IsAgentBestResponse J i x p y =
      ∀ z : EuclideanSpace ℝ (Fin (n i)), J i (agentUpdate x i y) p ≤ J i (agentUpdate x i z) p :=
  by rfl

@[simp, grind =]
theorem isAgentBestResponse_iff {J : Fin N → AgentSpace n → EuclideanSpace ℝ (Fin m) → ℝ}
    {i : Fin N} {x : AgentSpace n} {p : EuclideanSpace ℝ (Fin m)}
    {y : EuclideanSpace ℝ (Fin (n i))} : IsAgentBestResponse J i x p y ↔
      ∀ z : EuclideanSpace ℝ (Fin (n i)), J i (agentUpdate x i y) p ≤ J i (agentUpdate x i z) p :=
  Iff.rfl

/-- Equivalence with `GameTheory.IsBestResponse` on negated costs. -/
theorem isAgentBestResponse_iff_isBestResponse_neg
    {J : Fin N → AgentSpace n → EuclideanSpace ℝ (Fin m) → ℝ} {i : Fin N}
    {x : AgentSpace n} {p : EuclideanSpace ℝ (Fin m)} {y : EuclideanSpace ℝ (Fin (n i))} :
    IsAgentBestResponse J i x p y ↔
      GameTheory.IsBestResponse (fun j z ↦ -J j (WithLp.toLp 2 z) p) i x.ofLp y := by
  simp only [isAgentBestResponse_iff, GameTheory.isBestResponse_iff, neg_le_neg_iff,
    agentUpdate_def]

/-- First-order characterization of unconstrained best responses for convex differentiable costs. -/
theorem isAgentBestResponse_iff_gradient_eq_zero
    {J : Fin N → AgentSpace n → EuclideanSpace ℝ (Fin m) → ℝ} {i : Fin N}
    {x : AgentSpace n} {p : EuclideanSpace ℝ (Fin m)} {y : EuclideanSpace ℝ (Fin (n i))}
    (hconv : ConvexOn ℝ Set.univ (fun w ↦ J i (agentUpdate x i w) p))
    (hdiff : DifferentiableAt ℝ (fun w ↦ J i (agentUpdate x i w) p) y) :
    IsAgentBestResponse J i x p y ↔ gradient (fun w ↦ J i (agentUpdate x i w) p) y = 0 := by
  rw [isAgentBestResponse_iff]
  have hiff : (∀ z, J i (agentUpdate x i y) p ≤ J i (agentUpdate x i z) p) ↔
      IsMinOn (fun w ↦ J i (agentUpdate x i w) p) Set.univ y := by simp [isMinOn_iff]
  rw [hiff, GameTheory.isMinOn_iff_isVariationalInequalitySol_of_convexOn hconv (Set.mem_univ y)
    hdiff.hasGradientAt, isVariationalInequalitySol_univ_iff']

/-- In a strongly monotone game (`0 < μ`) with differentiable unilateral cost slices, every agent
has a unique best response to `(x, p)`. -/
theorem existsUnique_isAgentBestResponse_of_stronglyMonotone
    {J : Fin N → AgentSpace n → EuclideanSpace ℝ (Fin m) → ℝ} {μ : ℝ}
    (hμ : 0 < μ) (hmono : IsParametricMonotoneGame μ J) (i : Fin N) (x : AgentSpace n)
    (p : EuclideanSpace ℝ (Fin m))
    (hdiff : Differentiable ℝ (fun w ↦ J i (agentUpdate x i w) p)) :
    ∃! y : EuclideanSpace ℝ (Fin (n i)), IsAgentBestResponse J i x p y := by
  simpa only [isMinOn_univ_iff, isAgentBestResponse_iff] using
    existsUnique_isMinOn_of_strongConvexOn hμ
      (strongConvexOn_agent_of_isParametricMonotoneGame hmono i x p hdiff)

/-- Chosen unconstrained best response of agent `i` against `(x, p)` given `hex`. -/
def agentBestResponse (J : Fin N → AgentSpace n → EuclideanSpace ℝ (Fin m) → ℝ)
    (i : Fin N) (x : AgentSpace n) (p : EuclideanSpace ℝ (Fin m))
    (hex : ∃ y, IsAgentBestResponse J i x p y) : EuclideanSpace ℝ (Fin (n i)) := hex.choose

theorem agentBestResponse_def (J : Fin N → AgentSpace n → EuclideanSpace ℝ (Fin m) → ℝ)
    (i : Fin N) (x : AgentSpace n) (p : EuclideanSpace ℝ (Fin m))
    (hex : ∃ y, IsAgentBestResponse J i x p y) :
    agentBestResponse J i x p hex = hex.choose := by rfl

/-- `agentBestResponse` satisfies `IsAgentBestResponse`. -/
theorem agentBestResponse_spec (J : Fin N → AgentSpace n → EuclideanSpace ℝ (Fin m) → ℝ)
    (i : Fin N) (x : AgentSpace n) (p : EuclideanSpace ℝ (Fin m))
    (hex : ∃ y, IsAgentBestResponse J i x p y) :
    IsAgentBestResponse J i x p (agentBestResponse J i x p hex) := hex.choose_spec

/-- Under strict unilateral convexity, any best response coincides with `agentBestResponse`. -/
theorem agentBestResponse_eq_of_strictConvexOn
    {J : Fin N → AgentSpace n → EuclideanSpace ℝ (Fin m) → ℝ} {i : Fin N}
    {x : AgentSpace n} {p : EuclideanSpace ℝ (Fin m)}
    (hstrict : StrictConvexOn ℝ Set.univ (fun w ↦ J i (agentUpdate x i w) p))
    (hex : ∃ y, IsAgentBestResponse J i x p y) {y : EuclideanSpace ℝ (Fin (n i))}
    (hy : IsAgentBestResponse J i x p y) : agentBestResponse J i x p hex = y := by
  by_contra hne
  let yStar := agentBestResponse J i x p hex
  have hyStar := agentBestResponse_spec J i x p hex
  have hmid_lt := hstrict.2 (Set.mem_univ yStar) (Set.mem_univ y) hne
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have h1 : J i (agentUpdate x i yStar) p ≤
      J i (agentUpdate x i ((1 / 2 : ℝ) • yStar + (1 / 2 : ℝ) • y)) p := hyStar _
  have h2 : J i (agentUpdate x i yStar) p = J i (agentUpdate x i y) p :=
    le_antisymm (hyStar y) (hy yStar)
  simp only [smul_eq_mul] at hmid_lt; linarith

/-- Direct cost regression loss $\mathcal{L}_{DJ}$ (`\eqref{eq:training_problem-J}`). -/
def directCostLoss (J : Fin N → AgentSpace n → EuclideanSpace ℝ (Fin m) → ℝ)
    (x : Fin K → AgentSpace n) (p : Fin K → EuclideanSpace ℝ (Fin m))
    (yObs : Fin K → Fin N → ℝ) : ℝ :=
  (K : ℝ)⁻¹ * ∑ k : Fin K, ∑ i : Fin N, ‖J i (x k) (p k) - yObs k i‖ ^ 2

theorem directCostLoss_def (J : Fin N → AgentSpace n → EuclideanSpace ℝ (Fin m) → ℝ)
    (x : Fin K → AgentSpace n) (p : Fin K → EuclideanSpace ℝ (Fin m))
    (yObs : Fin K → Fin N → ℝ) : directCostLoss J x p yObs =
      (K : ℝ)⁻¹ * ∑ k : Fin K, ∑ i : Fin N, ‖J i (x k) (p k) - yObs k i‖ ^ 2 := by rfl

/-- Nonnegativity of `directCostLoss`. -/
theorem directCostLoss_nonneg (J : Fin N → AgentSpace n → EuclideanSpace ℝ (Fin m) → ℝ)
    (x : Fin K → AgentSpace n) (p : Fin K → EuclideanSpace ℝ (Fin m))
    (yObs : Fin K → Fin N → ℝ) : 0 ≤ directCostLoss J x p yObs := by
  rw [directCostLoss_def]; positivity

/-- Inverse best-response learning loss $\mathcal{L}_{DX}$ (`\eqref{eq:bilevel}`). -/
def inverseBRLoss (J : Fin N → AgentSpace n → EuclideanSpace ℝ (Fin m) → ℝ)
    (iObs : Fin K → Fin N) (x : Fin K → AgentSpace n) (p : Fin K → EuclideanSpace ℝ (Fin m))
    (hex : ∀ k : Fin K, ∃ y, IsAgentBestResponse J (iObs k) (x k) (p k) y) : ℝ :=
  (K : ℝ)⁻¹ * ∑ k : Fin K,
    ‖agentBestResponse J (iObs k) (x k) (p k) (hex k) - x k (iObs k)‖ ^ 2

theorem inverseBRLoss_def (J : Fin N → AgentSpace n → EuclideanSpace ℝ (Fin m) → ℝ)
    (iObs : Fin K → Fin N) (x : Fin K → AgentSpace n) (p : Fin K → EuclideanSpace ℝ (Fin m))
    (hex : ∀ k : Fin K, ∃ y, IsAgentBestResponse J (iObs k) (x k) (p k) y) :
    inverseBRLoss J iObs x p hex = (K : ℝ)⁻¹ * ∑ k : Fin K,
      ‖agentBestResponse J (iObs k) (x k) (p k) (hex k) - x k (iObs k)‖ ^ 2 := by rfl

/-- Nonnegativity of `inverseBRLoss`. -/
theorem inverseBRLoss_nonneg (J : Fin N → AgentSpace n → EuclideanSpace ℝ (Fin m) → ℝ)
    (iObs : Fin K → Fin N) (x : Fin K → AgentSpace n) (p : Fin K → EuclideanSpace ℝ (Fin m))
    (hex : ∀ k : Fin K, ∃ y, IsAgentBestResponse J (iObs k) (x k) (p k) y) :
    0 ≤ inverseBRLoss J iObs x p hex := by rw [inverseBRLoss_def]; positivity

/-- Under strict unilateral convexity, `inverseBRLoss` agrees with any best-response predictor
`brHat`. -/
theorem inverseBRLoss_eq_of_strictConvexOn
    {J : Fin N → AgentSpace n → EuclideanSpace ℝ (Fin m) → ℝ} {iObs : Fin K → Fin N}
    {x : Fin K → AgentSpace n} {p : Fin K → EuclideanSpace ℝ (Fin m)}
    (hex : ∀ k : Fin K, ∃ y, IsAgentBestResponse J (iObs k) (x k) (p k) y)
    (hstrict : ∀ k : Fin K,
      StrictConvexOn ℝ Set.univ (fun w ↦ J (iObs k) (agentUpdate (x k) (iObs k) w) (p k)))
    {brHat : ∀ k : Fin K, EuclideanSpace ℝ (Fin (n (iObs k)))}
    (hbr : ∀ k : Fin K, IsAgentBestResponse J (iObs k) (x k) (p k) (brHat k)) :
    inverseBRLoss J iObs x p hex = (K : ℝ)⁻¹ * ∑ k : Fin K, ‖brHat k - x k (iObs k)‖ ^ 2 := by
  rw [inverseBRLoss_def]; congr 1
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [agentBestResponse_eq_of_strictConvexOn (hstrict k) (hex k) (hbr k)]

/-- NE pseudogradient residual loss $\mathcal{L}_{EF}$ (`\eqref{eq:NE-samples-F}`). -/
def nePseudogradLoss (lam₂ : ℝ) (J : Fin N → AgentSpace n → EuclideanSpace ℝ (Fin m) → ℝ)
    (xStar : Fin KStar → AgentSpace n) (pStar : Fin KStar → EuclideanSpace ℝ (Fin m)) : ℝ :=
  (lam₂ / (KStar : ℝ)) * ∑ k : Fin KStar, ‖pseudoGradient J (xStar k) (pStar k)‖ ^ 2

theorem nePseudogradLoss_def (lam₂ : ℝ)
    (J : Fin N → AgentSpace n → EuclideanSpace ℝ (Fin m) → ℝ)
    (xStar : Fin KStar → AgentSpace n) (pStar : Fin KStar → EuclideanSpace ℝ (Fin m)) :
    nePseudogradLoss lam₂ J xStar pStar =
      (lam₂ / (KStar : ℝ)) * ∑ k : Fin KStar, ‖pseudoGradient J (xStar k) (pStar k)‖ ^ 2 := by rfl

/-- Nonnegativity of `nePseudogradLoss` when `0 ≤ lam₂`. -/
theorem nePseudogradLoss_nonneg {lam₂ : ℝ} (hlam : 0 ≤ lam₂)
    (J : Fin N → AgentSpace n → EuclideanSpace ℝ (Fin m) → ℝ)
    (xStar : Fin KStar → AgentSpace n) (pStar : Fin KStar → EuclideanSpace ℝ (Fin m)) :
    0 ≤ nePseudogradLoss lam₂ J xStar pStar := by rw [nePseudogradLoss_def]; positivity

/-- If every sample `(xStar k, pStar k)` is a convex differentiable unconstrained NE,
`nePseudogradLoss` vanishes. -/
theorem nePseudogradLoss_eq_zero_of_isUnconstrainedNE (lam₂ : ℝ)
    {J : Fin N → AgentSpace n → EuclideanSpace ℝ (Fin m) → ℝ}
    {xStar : Fin KStar → AgentSpace n} {pStar : Fin KStar → EuclideanSpace ℝ (Fin m)}
    (hne : ∀ k : Fin KStar, IsUnconstrainedNE J (pStar k) (xStar k))
    (hconv : ∀ (k : Fin KStar) (i : Fin N),
      ConvexOn ℝ Set.univ (fun y ↦ J i (agentUpdate (xStar k) i y) (pStar k)))
    (hdiff : ∀ (k : Fin KStar) (i : Fin N),
      DifferentiableAt ℝ (fun y ↦ J i (agentUpdate (xStar k) i y) (pStar k)) (xStar k i)) :
    nePseudogradLoss lam₂ J xStar pStar = 0 := by
  rw [nePseudogradLoss_def]
  have hsum : ∑ k : Fin KStar, ‖pseudoGradient J (xStar k) (pStar k)‖ ^ 2 = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by
      simp [(isUnconstrainedNE_iff_pseudoGradient_eq_zero (hconv k) (hdiff k)).mp (hne k)]
  rw [hsum, mul_zero]

/-- NE cost discrepancy loss $\mathcal{L}_{EJ}$ (`\eqref{eq:NE-samples-J}`). -/
def neCostLoss (lam₁ : ℝ) (J : Fin N → AgentSpace n → EuclideanSpace ℝ (Fin m) → ℝ)
    (xStar : Fin KStar → AgentSpace n) (pStar : Fin KStar → EuclideanSpace ℝ (Fin m))
    (yStarObs : Fin KStar → Fin N → ℝ) : ℝ :=
  (lam₁ / (KStar : ℝ)) * ∑ k : Fin KStar, ∑ i : Fin N,
    ‖J i (xStar k) (pStar k) - yStarObs k i‖ ^ 2

theorem neCostLoss_def (lam₁ : ℝ) (J : Fin N → AgentSpace n → EuclideanSpace ℝ (Fin m) → ℝ)
    (xStar : Fin KStar → AgentSpace n) (pStar : Fin KStar → EuclideanSpace ℝ (Fin m))
    (yStarObs : Fin KStar → Fin N → ℝ) : neCostLoss lam₁ J xStar pStar yStarObs =
      (lam₁ / (KStar : ℝ)) *
        ∑ k : Fin KStar, ∑ i : Fin N, ‖J i (xStar k) (pStar k) - yStarObs k i‖ ^ 2 := by rfl

/-- Nonnegativity of `neCostLoss` when `0 ≤ lam₁`. -/
theorem neCostLoss_nonneg {lam₁ : ℝ} (hlam : 0 ≤ lam₁)
    (J : Fin N → AgentSpace n → EuclideanSpace ℝ (Fin m) → ℝ)
    (xStar : Fin KStar → AgentSpace n) (pStar : Fin KStar → EuclideanSpace ℝ (Fin m))
    (yStarObs : Fin KStar → Fin N → ℝ) :
    0 ≤ neCostLoss lam₁ J xStar pStar yStarObs := by rw [neCostLoss_def]; positivity

/-- NE best-response consistency loss $\mathcal{L}_{EX}$ (`\eqref{eq:NE-samples-X}`). -/
def neBRLoss (lam₁ : ℝ) (J : Fin N → AgentSpace n → EuclideanSpace ℝ (Fin m) → ℝ)
    (xStar : Fin KStar → AgentSpace n) (pStar : Fin KStar → EuclideanSpace ℝ (Fin m))
    (hex : ∀ (k : Fin KStar) (i : Fin N), ∃ y, IsAgentBestResponse J i (xStar k) (pStar k) y) :
    ℝ :=
  (lam₁ / (KStar : ℝ)) * ∑ k : Fin KStar, ∑ i : Fin N,
    ‖agentBestResponse J i (xStar k) (pStar k) (hex k i) - xStar k i‖ ^ 2

theorem neBRLoss_def (lam₁ : ℝ) (J : Fin N → AgentSpace n → EuclideanSpace ℝ (Fin m) → ℝ)
    (xStar : Fin KStar → AgentSpace n) (pStar : Fin KStar → EuclideanSpace ℝ (Fin m))
    (hex : ∀ (k : Fin KStar) (i : Fin N), ∃ y, IsAgentBestResponse J i (xStar k) (pStar k) y) :
    neBRLoss lam₁ J xStar pStar hex = (lam₁ / (KStar : ℝ)) * ∑ k : Fin KStar, ∑ i : Fin N,
      ‖agentBestResponse J i (xStar k) (pStar k) (hex k i) - xStar k i‖ ^ 2 := by rfl

/-- Nonnegativity of `neBRLoss` when `0 ≤ lam₁`. -/
theorem neBRLoss_nonneg {lam₁ : ℝ} (hlam : 0 ≤ lam₁)
    (J : Fin N → AgentSpace n → EuclideanSpace ℝ (Fin m) → ℝ)
    (xStar : Fin KStar → AgentSpace n) (pStar : Fin KStar → EuclideanSpace ℝ (Fin m))
    (hex : ∀ (k : Fin KStar) (i : Fin N), ∃ y, IsAgentBestResponse J i (xStar k) (pStar k) y) :
    0 ≤ neBRLoss lam₁ J xStar pStar hex := by rw [neBRLoss_def]; positivity

/-- If every sample `(xStar k, pStar k)` is an unconstrained NE with strictly convex unilateral
cost slices, `neBRLoss` vanishes. -/
theorem neBRLoss_eq_zero_of_isUnconstrainedNE (lam₁ : ℝ)
    {J : Fin N → AgentSpace n → EuclideanSpace ℝ (Fin m) → ℝ}
    {xStar : Fin KStar → AgentSpace n} {pStar : Fin KStar → EuclideanSpace ℝ (Fin m)}
    (hex : ∀ (k : Fin KStar) (i : Fin N), ∃ y, IsAgentBestResponse J i (xStar k) (pStar k) y)
    (hne : ∀ k : Fin KStar, IsUnconstrainedNE J (pStar k) (xStar k))
    (hstrict : ∀ (k : Fin KStar) (i : Fin N),
      StrictConvexOn ℝ Set.univ (fun w ↦ J i (agentUpdate (xStar k) i w) (pStar k))) :
    neBRLoss lam₁ J xStar pStar hex = 0 := by
  rw [neBRLoss_def]
  have hsum : ∑ k : Fin KStar, ∑ i : Fin N,
      ‖agentBestResponse J i (xStar k) (pStar k) (hex k i) - xStar k i‖ ^ 2 = 0 := by
    refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun i _ ↦ ?_
    have hbr : IsAgentBestResponse J i (xStar k) (pStar k) (xStar k i) := fun z ↦ by
      simpa only [agentUpdate_self] using (isUnconstrainedNE_iff.mp (hne k)) i z
    rw [agentBestResponse_eq_of_strictConvexOn (hstrict k i) (hex k i) hbr]; simp
  rw [hsum, mul_zero]

end LearningLosses

/-! ### 3. Monotonicity Violation Penalties and Finite-Sample Non-Sufficiency -/

section MonotonicityPenalties

variable {N m M : ℕ} {n : Fin N → ℕ}

/-- Pairwise monotonicity violation penalty $\mathcal{L}_{M1}$
(`\eqref{eq:monotonicity-violation-1}`). -/
def monotonePenaltyPairwise (γ μ : ℝ)
    (J : Fin N → AgentSpace n → EuclideanSpace ℝ (Fin m) → ℝ)
    (x : Fin M → AgentSpace n) (p : Fin M → EuclideanSpace ℝ (Fin m)) : ℝ :=
  (γ / ((M : ℝ) * ((M : ℝ) - 1))) * ∑ j : Fin M, ∑ h ∈ Finset.univ.erase j,
    (max 0 (μ * ‖x h - x j‖ ^ 2 -
      ⟪x j - x h, pseudoGradient J (x j) (p j) - pseudoGradient J (x h) (p j)⟫_ℝ)) ^ 2

theorem monotonePenaltyPairwise_def (γ μ : ℝ)
    (J : Fin N → AgentSpace n → EuclideanSpace ℝ (Fin m) → ℝ)
    (x : Fin M → AgentSpace n) (p : Fin M → EuclideanSpace ℝ (Fin m)) :
    monotonePenaltyPairwise γ μ J x p =
      (γ / ((M : ℝ) * ((M : ℝ) - 1))) * ∑ j : Fin M, ∑ h ∈ Finset.univ.erase j,
        (max 0 (μ * ‖x h - x j‖ ^ 2 -
          ⟪x j - x h, pseudoGradient J (x j) (p j) - pseudoGradient J (x h) (p j)⟫_ℝ)) ^ 2 := by rfl

/-- Nonnegativity of `monotonePenaltyPairwise` when `0 ≤ γ`. -/
theorem monotonePenaltyPairwise_nonneg {γ : ℝ} (hγ : 0 ≤ γ) (μ : ℝ)
    (J : Fin N → AgentSpace n → EuclideanSpace ℝ (Fin m) → ℝ)
    (x : Fin M → AgentSpace n) (p : Fin M → EuclideanSpace ℝ (Fin m)) :
    0 ≤ monotonePenaltyPairwise γ μ J x p := by
  rw [monotonePenaltyPairwise_def]
  have hden : 0 ≤ (M : ℝ) * ((M : ℝ) - 1) := by
    rcases M with _ | k
    · norm_num
    · have hsub : ((k + 1 : ℕ) : ℝ) - 1 = (k : ℝ) := by push_cast; ring
      rw [hsub]; exact mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  exact mul_nonneg (div_nonneg hγ hden)
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Spectral minimum-eigenvalue monotonicity penalty $\mathcal{L}_{M2}$
(`\eqref{eq:monotonicity-violation-2}`). -/
def monotonePenaltyMinEig (hd : 0 < totalDim n) (γ μ : ℝ)
    (J : Fin N → AgentSpace n → EuclideanSpace ℝ (Fin m) → ℝ)
    (x : Fin M → AgentSpace n) (p : Fin M → EuclideanSpace ℝ (Fin m)) : ℝ :=
  (γ / (M : ℝ)) * ∑ j : Fin M,
    (max 0 (2 * μ - symmPartMinEig hd (pseudoGradientJacobian J (x j) (p j)))) ^ 2

theorem monotonePenaltyMinEig_def (hd : 0 < totalDim n) (γ μ : ℝ)
    (J : Fin N → AgentSpace n → EuclideanSpace ℝ (Fin m) → ℝ)
    (x : Fin M → AgentSpace n) (p : Fin M → EuclideanSpace ℝ (Fin m)) :
    monotonePenaltyMinEig hd γ μ J x p =
      (γ / (M : ℝ)) * ∑ j : Fin M,
        (max 0 (2 * μ - symmPartMinEig hd (pseudoGradientJacobian J (x j) (p j)))) ^ 2 := by rfl

/-- Nonnegativity of `monotonePenaltyMinEig` when `0 ≤ γ`. -/
theorem monotonePenaltyMinEig_nonneg (hd : 0 < totalDim n) {γ : ℝ} (hγ : 0 ≤ γ) (μ : ℝ)
    (J : Fin N → AgentSpace n → EuclideanSpace ℝ (Fin m) → ℝ)
    (x : Fin M → AgentSpace n) (p : Fin M → EuclideanSpace ℝ (Fin m)) :
    0 ≤ monotonePenaltyMinEig hd γ μ J x p := by
  rw [monotonePenaltyMinEig_def]
  exact mul_nonneg (div_nonneg hγ (Nat.cast_nonneg M)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Auxiliary Hessian-matching monotonicity penalty $\mathcal{L}_{M3}$
(`\eqref{eq:monotonicity-violation-3}`). -/
def monotonePenaltyHessian (γ μ : ℝ)
    (J : Fin N → AgentSpace n → EuclideanSpace ℝ (Fin m) → ℝ)
    (Φ : AgentSpace n → EuclideanSpace ℝ (Fin m) → ℝ)
    (x : Fin M → AgentSpace n) (p : Fin M → EuclideanSpace ℝ (Fin m)) : ℝ :=
  (γ / (M : ℝ)) * ∑ j : Fin M, frobeniusNormSq
    (pseudoGradientJacobian J (x j) (p j) + (pseudoGradientJacobian J (x j) (p j))ᵀ -
      agentHessian (fun y ↦ Φ y (p j)) (x j) -
      (2 * μ) • (1 : Matrix (Fin (totalDim n)) (Fin (totalDim n)) ℝ))

theorem monotonePenaltyHessian_def (γ μ : ℝ)
    (J : Fin N → AgentSpace n → EuclideanSpace ℝ (Fin m) → ℝ)
    (Φ : AgentSpace n → EuclideanSpace ℝ (Fin m) → ℝ)
    (x : Fin M → AgentSpace n) (p : Fin M → EuclideanSpace ℝ (Fin m)) :
    monotonePenaltyHessian γ μ J Φ x p = (γ / (M : ℝ)) * ∑ j : Fin M, frobeniusNormSq
      (pseudoGradientJacobian J (x j) (p j) + (pseudoGradientJacobian J (x j) (p j))ᵀ -
        agentHessian (fun y ↦ Φ y (p j)) (x j) -
        (2 * μ) • (1 : Matrix (Fin (totalDim n)) (Fin (totalDim n)) ℝ)) := by rfl

/-- Nonnegativity of `monotonePenaltyHessian` when `0 ≤ γ`. -/
theorem monotonePenaltyHessian_nonneg {γ : ℝ} (hγ : 0 ≤ γ) (μ : ℝ)
    (J : Fin N → AgentSpace n → EuclideanSpace ℝ (Fin m) → ℝ)
    (Φ : AgentSpace n → EuclideanSpace ℝ (Fin m) → ℝ)
    (x : Fin M → AgentSpace n) (p : Fin M → EuclideanSpace ℝ (Fin m)) :
    0 ≤ monotonePenaltyHessian γ μ J Φ x p := by
  rw [monotonePenaltyHessian_def]
  exact mul_nonneg (div_nonneg hγ (Nat.cast_nonneg M))
    (Finset.sum_nonneg fun _ _ ↦ frobeniusNormSq_nonneg _)

/-- Total regularized learning objective (`\eqref{eq:learning-problem-point}`). -/
def totalLearningLoss {nTheta : ℕ}
    (lossD lossM lossE lossEF : EuclideanSpace ℝ (Fin nTheta) → ℝ)
    (ρ : ℝ) (θ : EuclideanSpace ℝ (Fin nTheta)) : ℝ :=
  lossD θ + lossM θ + lossE θ + lossEF θ + (ρ / 2) * ‖θ‖ ^ 2

theorem totalLearningLoss_def {nTheta : ℕ}
    (lossD lossM lossE lossEF : EuclideanSpace ℝ (Fin nTheta) → ℝ)
    (ρ : ℝ) (θ : EuclideanSpace ℝ (Fin nTheta)) : totalLearningLoss lossD lossM lossE lossEF ρ θ =
      lossD θ + lossM θ + lossE θ + lossEF θ + (ρ / 2) * ‖θ‖ ^ 2 := by rfl

/-- Nonnegativity of `totalLearningLoss` when each loss term is nonnegative and `0 ≤ ρ`. -/
theorem totalLearningLoss_nonneg {nTheta : ℕ}
    {lossD lossM lossE lossEF : EuclideanSpace ℝ (Fin nTheta) → ℝ}
    {ρ : ℝ} (θ : EuclideanSpace ℝ (Fin nTheta))
    (hD : 0 ≤ lossD θ) (hM : 0 ≤ lossM θ) (hE : 0 ≤ lossE θ) (hEF : 0 ≤ lossEF θ)
    (hρ : 0 ≤ ρ) : 0 ≤ totalLearningLoss lossD lossM lossE lossEF ρ θ := by
  rw [totalLearningLoss_def]; positivity

/-- A `μ`-monotone game incurs zero pairwise monotonicity penalty `L_{M1}`. -/
theorem monotonePenaltyPairwise_eq_zero_of_isParametricMonotoneGame
    (γ : ℝ) {μ : ℝ} {J : Fin N → AgentSpace n → EuclideanSpace ℝ (Fin m) → ℝ}
    (hmono : IsParametricMonotoneGame μ J)
    (x : Fin M → AgentSpace n) (p : Fin M → EuclideanSpace ℝ (Fin m)) :
    monotonePenaltyPairwise γ μ J x p = 0 := by
  rw [monotonePenaltyPairwise_def]
  have hsum : ∑ j : Fin M, ∑ h ∈ Finset.univ.erase j,
      (max 0 (μ * ‖x h - x j‖ ^ 2 -
        ⟪x j - x h, pseudoGradient J (x j) (p j) - pseudoGradient J (x h) (p j)⟫_ℝ)) ^ 2 = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun h _ ↦ ?_
    have hle := isParametricMonotoneGame_iff.mp hmono (p j) (x j) (x h)
    rw [real_inner_comm, norm_sub_rev] at hle
    have hnonpos : μ * ‖x h - x j‖ ^ 2 -
        ⟪x j - x h, pseudoGradient J (x j) (p j) - pseudoGradient J (x h) (p j)⟫_ℝ ≤ 0 := by
      linarith
    simp [max_eq_left hnonpos]
  rw [hsum, mul_zero]

/-- A `μ`-monotone game with `C¹` pseudogradient incurs zero spectral penalty `L_{M2}` when
`0 < totalDim n`. -/
theorem monotonePenaltyMinEig_eq_zero_of_isParametricMonotoneGame
    (hd : 0 < totalDim n) (γ : ℝ) {μ : ℝ}
    {J : Fin N → AgentSpace n → EuclideanSpace ℝ (Fin m) → ℝ}
    (hF : ∀ p : EuclideanSpace ℝ (Fin m), ContDiff ℝ 1 (fun x ↦ pseudoGradient J x p))
    (hmono : IsParametricMonotoneGame μ J)
    (x : Fin M → AgentSpace n) (p : Fin M → EuclideanSpace ℝ (Fin m)) :
    monotonePenaltyMinEig hd γ μ J x p = 0 := by
  rw [monotonePenaltyMinEig_def]
  have hpsd := (isParametricMonotoneGame_iff_posSemidef_jacobianMatrix hF).mp hmono
  have hsum : ∑ j : Fin M,
      (max 0 (2 * μ - symmPartMinEig hd (pseudoGradientJacobian J (x j) (p j)))) ^ 2 = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hge := (symmPartMinEig_ge_iff_posSemidef hd
      (pseudoGradientJacobian J (x j) (p j)) μ).mpr (hpsd (p j) (x j))
    have hnonpos :
        2 * μ - symmPartMinEig hd (pseudoGradientJacobian J (x j) (p j)) ≤ 0 := by linarith
    simp [max_eq_left hnonpos]
  rw [hsum, mul_zero]

/-- If `F(·, p)` is `C¹`, `Φ(·, p)` is convex and `C²`, and the `L_{M3}` integrand residual
vanishes for all `(x, p)`, then the game is `μ`-monotone globally. -/
theorem isParametricMonotoneGame_of_monotonePenaltyHessian_eq_zero_everywhere
    {μ : ℝ} {J : Fin N → AgentSpace n → EuclideanSpace ℝ (Fin m) → ℝ}
    {Φ : AgentSpace n → EuclideanSpace ℝ (Fin m) → ℝ}
    (hF : ∀ p : EuclideanSpace ℝ (Fin m), ContDiff ℝ 1 (fun x ↦ pseudoGradient J x p))
    (hΦ_c2 : ∀ p : EuclideanSpace ℝ (Fin m), ContDiff ℝ 2 (fun x ↦ Φ x p))
    (hΦ_conv : ∀ p : EuclideanSpace ℝ (Fin m), ConvexOn ℝ Set.univ (fun x ↦ Φ x p))
    (hzero : ∀ (x : AgentSpace n) (p : EuclideanSpace ℝ (Fin m)),
      pseudoGradientJacobian J x p + (pseudoGradientJacobian J x p)ᵀ -
        agentHessian (fun y ↦ Φ y p) x -
        (2 * μ) • (1 : Matrix (Fin (totalDim n)) (Fin (totalDim n)) ℝ) = 0) :
    IsParametricMonotoneGame μ J := by
  rw [isParametricMonotoneGame_iff_forall_inner_fderiv hF]
  intro p x v
  have hsum : pseudoGradientJacobian J x p + (pseudoGradientJacobian J x p)ᵀ =
      agentHessian (fun y ↦ Φ y p) x +
        (2 * μ) • (1 : Matrix (Fin (totalDim n)) (Fin (totalDim n)) ℝ) :=
    sub_eq_zero.mp (by rw [← hzero x p]; abel)
  have hsymm_eq : (1 / 2 : ℝ) • (pseudoGradientJacobian J x p + (pseudoGradientJacobian J x p)ᵀ) -
      μ • (1 : Matrix (Fin (totalDim n)) (Fin (totalDim n)) ℝ) =
      (1 / 2 : ℝ) • agentHessian (fun y ↦ Φ y p) x := by
    rw [hsum, smul_add, smul_smul, show (1 / 2 : ℝ) * (2 * μ) = μ by ring]; abel
  have hquad : ⟪((1 / 2 : ℝ) • agentHessian (fun y ↦ Φ y p) x).toEuclideanLin
      (agentFinEquiv n v), agentFinEquiv n v⟫_ℝ =
      ⟪fderiv ℝ (fun y ↦ pseudoGradient J y p) x v, v⟫_ℝ - μ * ‖v‖ ^ 2 := by
    rw [← hsymm_eq]
    have hM := inner_pseudoGradientJacobian_toEuclideanLin J x v p
    have hMt : ⟪(pseudoGradientJacobian J x p)ᵀ.toEuclideanLin (agentFinEquiv n v),
        agentFinEquiv n v⟫_ℝ =
        ⟪(pseudoGradientJacobian J x p).toEuclideanLin (agentFinEquiv n v),
          agentFinEquiv n v⟫_ℝ := by
      rw [← Matrix.inner_toEuclideanLin_eq_inner_transpose, real_inner_comm]
    have h1 : ⟪(1 : Matrix (Fin (totalDim n)) (Fin (totalDim n)) ℝ).toEuclideanLin
        (agentFinEquiv n v), agentFinEquiv n v⟫_ℝ = ‖v‖ ^ 2 := by
      have hid : (1 : Matrix (Fin (totalDim n)) (Fin (totalDim n)) ℝ).toEuclideanLin
          (agentFinEquiv n v) = agentFinEquiv n v := by
        apply WithLp.ofLp_injective 2
        change (1 : Matrix (Fin (totalDim n)) (Fin (totalDim n)) ℝ) *ᵥ (agentFinEquiv n v).ofLp =
          (agentFinEquiv n v).ofLp
        exact Matrix.one_mulVec _
      rw [hid, real_inner_self_eq_norm_sq, norm_agentFinEquiv]
    simp only [map_sub, map_smul, map_add, LinearMap.sub_apply, LinearMap.smul_apply,
      LinearMap.add_apply, inner_sub_left, real_inner_smul_left, inner_add_left, hMt, hM, h1]
    ring
  have hH_nonneg := inner_agentHessian_nonneg_of_convexOn (hΦ_c2 p) (hΦ_conv p) x
    (agentFinEquiv n v)
  have hhalf_nonneg : 0 ≤
      ⟪((1 / 2 : ℝ) • agentHessian (fun y ↦ Φ y p) x).toEuclideanLin
        (agentFinEquiv n v), agentFinEquiv n v⟫_ℝ := by
    rw [map_smul, LinearMap.smul_apply, real_inner_smul_left]
    exact mul_nonneg (by norm_num) hH_nonneg
  linarith

/-- If `monotonePenaltyHessian γ μ J Φ x p = 0` with `0 < γ` and `0 < M`, and `Φ(·, p j)` is
`C²` convex, then the symmetric part of `pseudoGradientJacobian J (x j) (p j)` satisfies the
`μ`-PSD condition at every sample `j`. -/
theorem symmPart_posSemidef_of_monotonePenaltyHessian_eq_zero {γ μ : ℝ} (hγ : 0 < γ)
    (hM : 0 < M) {J : Fin N → AgentSpace n → EuclideanSpace ℝ (Fin m) → ℝ}
    {Φ : AgentSpace n → EuclideanSpace ℝ (Fin m) → ℝ}
    {x : Fin M → AgentSpace n} {p : Fin M → EuclideanSpace ℝ (Fin m)}
    (hΦ_c2 : ∀ j : Fin M, ContDiff ℝ 2 (fun y ↦ Φ y (p j)))
    (hΦ_conv : ∀ j : Fin M, ConvexOn ℝ Set.univ (fun y ↦ Φ y (p j)))
    (hpen : monotonePenaltyHessian γ μ J Φ x p = 0) (j : Fin M) :
    ((1 / 2 : ℝ) • (pseudoGradientJacobian J (x j) (p j) +
      (pseudoGradientJacobian J (x j) (p j))ᵀ) -
      μ • (1 : Matrix (Fin (totalDim n)) (Fin (totalDim n)) ℝ)).PosSemidef := by
  have hcoef : 0 < γ / (M : ℝ) := div_pos hγ (Nat.cast_pos.mpr hM)
  rw [monotonePenaltyHessian_def, mul_eq_zero] at hpen
  have hsum_zero : ∑ k : Fin M, frobeniusNormSq
      (pseudoGradientJacobian J (x k) (p k) + (pseudoGradientJacobian J (x k) (p k))ᵀ -
        agentHessian (fun y ↦ Φ y (p k)) (x k) -
        (2 * μ) • (1 : Matrix (Fin (totalDim n)) (Fin (totalDim n)) ℝ)) = 0 :=
    hpen.resolve_left hcoef.ne'
  have hj_sq : frobeniusNormSq
      (pseudoGradientJacobian J (x j) (p j) + (pseudoGradientJacobian J (x j) (p j))ᵀ -
        agentHessian (fun y ↦ Φ y (p j)) (x j) -
        (2 * μ) • (1 : Matrix (Fin (totalDim n)) (Fin (totalDim n)) ℝ)) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ frobeniusNormSq_nonneg _).mp hsum_zero j
      (Finset.mem_univ j)
  have hj_mat : pseudoGradientJacobian J (x j) (p j) + (pseudoGradientJacobian J (x j) (p j))ᵀ -
      agentHessian (fun y ↦ Φ y (p j)) (x j) -
      (2 * μ) • (1 : Matrix (Fin (totalDim n)) (Fin (totalDim n)) ℝ) = 0 :=
    (frobeniusNormSq_eq_zero_iff _).mp hj_sq
  have hsum : pseudoGradientJacobian J (x j) (p j) + (pseudoGradientJacobian J (x j) (p j))ᵀ =
      agentHessian (fun y ↦ Φ y (p j)) (x j) +
        (2 * μ) • (1 : Matrix (Fin (totalDim n)) (Fin (totalDim n)) ℝ) :=
    sub_eq_zero.mp (by rw [← hj_mat]; abel)
  have hsymm_eq : (1 / 2 : ℝ) •
      (pseudoGradientJacobian J (x j) (p j) + (pseudoGradientJacobian J (x j) (p j))ᵀ) -
      μ • (1 : Matrix (Fin (totalDim n)) (Fin (totalDim n)) ℝ) =
      (1 / 2 : ℝ) • agentHessian (fun y ↦ Φ y (p j)) (x j) := by
    rw [hsum, smul_add, smul_smul, show (1 / 2 : ℝ) * (2 * μ) = μ by ring]; abel
  have hH_symm := agentHessian_transpose_eq_self (hΦ_c2 j) (x j)
  have hhalf_eq : (1 / 2 : ℝ) • agentHessian (fun y ↦ Φ y (p j)) (x j) =
      (1 / 2 : ℝ) • ((1 / 2 : ℝ) • agentHessian (fun y ↦ Φ y (p j)) (x j) +
        ((1 / 2 : ℝ) • agentHessian (fun y ↦ Φ y (p j)) (x j))ᵀ) -
      (0 : ℝ) • (1 : Matrix (Fin (totalDim n)) (Fin (totalDim n)) ℝ) := by
    rw [Matrix.transpose_smul, hH_symm, ← two_smul ℝ ((1 / 2 : ℝ) • _), smul_smul]
    norm_num
  rw [hsymm_eq, hhalf_eq, ← Matrix.forall_mul_norm_sq_le_inner_toEuclideanLin_iff_posSemidef]
  intro w
  rw [zero_mul, map_smul, LinearMap.smul_apply, real_inner_smul_left]
  exact mul_nonneg (by norm_num)
    (inner_agentHessian_nonneg_of_convexOn (hΦ_c2 j) (hΦ_conv j) (x j) w)

private lemma hasDerivAt_quad_coeff (c y : ℝ) :
    HasDerivAt (fun t : ℝ ↦ c * t ^ 2) (2 * c * y) y := by
  have hd := (hasDerivAt_pow 2 y).const_mul c
  convert hd using 1; simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; ring

/-- **Non-sufficiency of finite-sample monotonicity penalties**: on `N = 1, n = ![1], m = 1`, there
exists a quadratic game and two distinct sample points where both `monotonePenaltyPairwise` and
`monotonePenaltyMinEig` vanish for all `γ`, yet global `0`-monotonicity fails. -/
theorem exists_zero_monotonePenalty_not_monotone_fin2 :
    let n : Fin 1 → ℕ := ![1]
    ∃ (hd : 0 < totalDim n)
      (J : Fin 1 → AgentSpace n → EuclideanSpace ℝ (Fin 1) → ℝ)
      (x : Fin 2 → AgentSpace n)
      (p : Fin 2 → EuclideanSpace ℝ (Fin 1)),
      x 0 ≠ x 1 ∧
      (∀ γ : ℝ, monotonePenaltyPairwise γ 0 J x p = 0) ∧
      (∀ γ : ℝ, monotonePenaltyMinEig hd γ 0 J x p = 0) ∧
      ¬ IsParametricMonotoneGame 0 J := by
  let n : Fin 1 → ℕ := fun _ ↦ 1
  have hn_eq : (![1] : Fin 1 → ℕ) = n := by ext i; fin_cases i; rfl
  have hd : 0 < totalDim n := by simp [n]
  let J : Fin 1 → AgentSpace n → EuclideanSpace ℝ (Fin 1) → ℝ :=
    fun _ z q ↦ (1 / 2 - q 0) * (z 0 0) ^ 2
  let x : Fin 2 → AgentSpace n :=
    ![WithLp.toLp 2 fun _ ↦ (!₂[-1] : EuclideanSpace ℝ (Fin 1)),
      WithLp.toLp 2 fun _ ↦ (!₂[1] : EuclideanSpace ℝ (Fin 1))]
  let p : Fin 2 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
  have hpg : ∀ (z : AgentSpace n) (q : EuclideanSpace ℝ (Fin 1)),
      pseudoGradient J z q = (1 - 2 * q 0) • z := by
    intro z q; apply WithLp.ofLp_injective 2; funext i; fin_cases i
    apply WithLp.ofLp_injective 2; funext k; fin_cases k
    have hfd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ J 0 (agentUpdate z 0 y) q)
        ((2 * (1 / 2 - q 0) * (z 0 0)) •
          (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)) (z 0) := by
      have hc : (fun y : EuclideanSpace ℝ (Fin 1) ↦ J 0 (agentUpdate z 0 y) q) =
          (fun t : ℝ ↦ (1 / 2 - q 0) * t ^ 2) ∘ fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0 := by
        funext y; simp [J]
      rw [hc]
      exact (hasDerivAt_quad_coeff (1 / 2 - q 0) (z 0 0)).comp_hasFDerivAt (z 0)
        (PiLp.hasFDerivAt_apply 2 (z 0) 0)
    have hgrad : HasGradientAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ J 0 (agentUpdate z 0 y) q)
        (!₂[(1 - 2 * q 0) * (z 0 0)]) (z 0) := by
      rw [hasGradientAt_iff_hasFDerivAt_innerSL]; convert hfd using 1; ext v
      simp only [innerSL_apply_apply, smul_apply, smul_eq_mul,
        EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_one]
      change v 0 * ((1 - 2 * q 0) * (z 0 0)) = (2 * (1 / 2 - q 0) * (z 0 0)) * v 0; ring
    change (pseudoGradient J z q 0) 0 = (1 - 2 * q 0) * (z 0 0)
    rw [pseudoGradient_apply, hgrad.gradient]; rfl
  rw [hn_eq]; refine ⟨hd, J, x, p, ?_, ?_, ?_, ?_⟩
  · intro h01; have hv := congrArg (fun z : AgentSpace n ↦ z 0 0) h01; norm_num [x] at hv
  · intro γ; rw [monotonePenaltyPairwise_def]
    have hsum : ∑ j : Fin 2, ∑ h ∈ Finset.univ.erase j,
        (max 0 (0 * ‖x h - x j‖ ^ 2 -
          ⟪x j - x h, pseudoGradient J (x j) (p j) - pseudoGradient J (x h) (p j)⟫_ℝ)) ^ 2 = 0 :=
      Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun h _ ↦ by
        have hp0 : p j 0 = 0 := rfl; rw [hpg (x j) (p j), hpg (x h) (p j), hp0]; simp
    rw [hsum, mul_zero]
  · intro γ; rw [monotonePenaltyMinEig_def]
    have hsum : ∑ j : Fin 2,
        (max 0 (2 * (0 : ℝ) - symmPartMinEig hd (pseudoGradientJacobian J (x j) (p j)))) ^ 2 =
        0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hjac_id : pseudoGradientJacobian J (x j) (p j) = 1 := by
        have hfun : (fun y : AgentSpace n ↦ pseudoGradient J y (p j)) =
            fun y ↦ agentMatCLM 1 y + 0 := by
          funext y; have hp0 : p j 0 = 0 := rfl; rw [hpg y (p j), hp0]
          apply WithLp.ofLp_injective 2; funext a; fin_cases a
          apply WithLp.ofLp_injective 2; funext b; fin_cases b
          simp [agentMatCLM_apply_block]
        rw [pseudoGradientJacobian_def, hfun, agentJacobian_agentMatCLM_add_const]
      rw [hjac_id]
      have hpsd1 : ((1 / 2 : ℝ) • ((1 : Matrix (Fin (totalDim n)) (Fin (totalDim n)) ℝ) + 1ᵀ) -
          (0 : ℝ) • 1).PosSemidef := by
        simp only [Matrix.transpose_one, zero_smul, sub_zero]
        rw [← two_smul ℝ (1 : Matrix (Fin (totalDim n)) (Fin (totalDim n)) ℝ), smul_smul]
        norm_num; exact Matrix.PosSemidef.one
      have hge := (symmPartMinEig_ge_iff_posSemidef hd
        (1 : Matrix (Fin (totalDim n)) (Fin (totalDim n)) ℝ) 0).mpr hpsd1
      have h0 : 0 ≤ symmPartMinEig hd (1 : Matrix (Fin (totalDim n)) (Fin (totalDim n)) ℝ) := by
        linarith
      simp [h0]
    rw [hsum, mul_zero]
  · intro hmono; let q : EuclideanSpace ℝ (Fin 1) := !₂[1]
    have hle := isParametricMonotoneGame_iff.mp hmono q (x 1) 0
    have hq0 : q 0 = 1 := rfl
    rw [hpg (x 1) q, hpg 0 q, hq0] at hle
    norm_num [sub_zero, smul_zero, neg_smul, inner_neg_left, real_inner_self_eq_norm_sq] at hle
    have hx1 : ‖x 1‖ ^ 2 = 1 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one, EuclideanSpace.real_norm_sq_eq,
        Fin.sum_univ_one]
      norm_num [x]
    rw [hle, norm_zero, zero_pow two_ne_zero] at hx1; norm_num at hx1

end MonotonicityPenalties

end Papers.arxiv_2609_02494
