module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Richardson, "When Is a Graph a
   Covariance? Bayesian Residual Propagation under Covariance Uncertainty", arXiv:2610.04989,
   https://arxiv.org/abs/2610.04989. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.GaussianTail.MillsRatio
public import Mathlib.Basic.Real.Sign
public import Papers.arxiv_2610_04989.PropagationIdentity

import Mathlib.Probability.Moments.Variance

/-!
# Pairwise Regret Identity and Perturbation Moments

This module formalizes the pairwise ranking discrepancy functionals, the algebraic pair regret
identity $\sum_{i < j} \sigma_{ij}^2 \le |U| \mathcal{R}(C)$, and the first and second moments
$\mathbb{E}[p_{ij}] = 0$ and $\mathbb{E}[p_{ij}^2] = \mathrm{Var}(p_{ij}) = \sigma_{ij}^2$ from
Section 2 and Supplement Section S1.4 of Robert Richardson, *When Is a Graph a Covariance? Bayesian
Residual Propagation under Covariance Uncertainty* (`arXiv:2610.04989v1`), building on
`Papers.«arxiv-2610.04989».PropagationIdentity`.

## Main declarations

* `unrevealedPairs`, `weightedRegretRow`, `pairPerturbStdSq`, `postPropScore`, `pairPerturb`,
  `oracleScoreGap`, `IsMisorderedScore`, `misorderedPairs`, `smallGapPairs`, `largePerturbPairs`,
  `gaussianTwoTail` (`_eq_cdf`): pairwise ranking discrepancy functionals and their
  `_def`/`_apply`/`_iff` API.
* `pairPerturbStdSq_sum_eq`, `pairPerturbStdSq_sum_le_sum_sq`,
  `sum_sq_weightedRegretRow_eq_linearPropRegret`, `pairPerturbStdSq_sum_le`,
  `pairPerturbStdSq_eq_quadraticForm`: algebraic pair regret identity and quadratic form
  representation.
* `memLp_pairPerturb`, `integral_pairPerturb_eq_zero`, `integral_pairPerturb_sq_eq`,
  `variance_pairPerturb_eq`: $L^2$ integrability, mean zero, and variance $\sigma_{ij}^2$ of the
  pairwise score perturbation $p_{ij} = (D_i - D_j) z_S$.

## Source correspondence

* Section 2 ranking remark (lines 181–190) and Supplement S1.4 (`Regret controls ranking`, lines
  1046–1071) of `arXiv:2610.04989v1`: all definitions and theorems in Sections 1–2.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2610_04989

open MeasureTheory Matrix ProbabilityTheory
open scoped Matrix MatrixOrder NNReal ProbabilityTheory

/-! ### 1. Unordered Pairs, Perturbation Scales, Scores, and Misordering Counts -/

section Definitions

variable {Ω V : Type*} [Fintype V] [DecidableEq V]

/-- Ordered-pair index set `{(i, j) ∈ U × U | i < j}` of distinct unrevealed vertex pairs. -/
def unrevealedPairs (S : Finset V) [LinearOrder ↥(Sᶜ)] : Finset (↥(Sᶜ) × ↥(Sᶜ)) :=
  Finset.univ.filter fun p : ↥(Sᶜ) × ↥(Sᶜ) ↦ p.1 < p.2

/-- Definitional expansion of `unrevealedPairs`. -/
theorem unrevealedPairs_def (S : Finset V) [LinearOrder ↥(Sᶜ)] :
    unrevealedPairs S = Finset.univ.filter fun p : ↥(Sᶜ) × ↥(Sᶜ) ↦ p.1 < p.2 := rfl

/-- Membership characterization for `unrevealedPairs`. -/
@[simp, grind =]
theorem mem_unrevealedPairs {S : Finset V} [LinearOrder ↥(Sᶜ)] {p : ↥(Sᶜ) × ↥(Sᶜ)} :
    p ∈ unrevealedPairs S ↔ p.1 < p.2 := by simp [unrevealedPairs]

/-- Weighted regret row vector $u_i = (C - C^\star)_i V_S^{1/2} \in \mathbb{R}^S$. -/
def weightedRegretRow (M : Matrix V V ℝ) (S : Finset V) (σ : ℝ)
    (C : Matrix ↥(Sᶜ) ↥S ℝ) (i : ↥(Sᶜ)) : ↥S → ℝ :=
  ((C - optLinearPropMatrix M S σ) * CFC.sqrt (obsDispersionMatrix M S σ)) i

/-- Definitional expansion of `weightedRegretRow`. -/
theorem weightedRegretRow_def (M : Matrix V V ℝ) (S : Finset V) (σ : ℝ)
    (C : Matrix ↥(Sᶜ) ↥S ℝ) (i : ↥(Sᶜ)) : weightedRegretRow M S σ C i =
      ((C - optLinearPropMatrix M S σ) * CFC.sqrt (obsDispersionMatrix M S σ)) i := rfl

/-- Coordinate evaluation of `weightedRegretRow`. -/
@[simp, grind =]
theorem weightedRegretRow_apply (M : Matrix V V ℝ) (S : Finset V) (σ : ℝ)
    (C : Matrix ↥(Sᶜ) ↥S ℝ) (i : ↥(Sᶜ)) (a : ↥S) : weightedRegretRow M S σ C i a =
      ∑ b : ↥S, (C i b - optLinearPropMatrix M S σ i b) *
        CFC.sqrt (obsDispersionMatrix M S σ) b a := by simp [weightedRegretRow, Matrix.mul_apply]

/-- Squared pairwise perturbation scale $\sigma_{ij}^2 = \|u_i - u_j\|_2^2$. -/
def pairPerturbStdSq (M : Matrix V V ℝ) (S : Finset V) (σ : ℝ)
    (C : Matrix ↥(Sᶜ) ↥S ℝ) (i j : ↥(Sᶜ)) : ℝ :=
  ∑ a : ↥S, (weightedRegretRow M S σ C i a - weightedRegretRow M S σ C j a) ^ 2

/-- Definitional expansion of `pairPerturbStdSq`. -/
theorem pairPerturbStdSq_def (M : Matrix V V ℝ) (S : Finset V) (σ : ℝ)
    (C : Matrix ↥(Sᶜ) ↥S ℝ) (i j : ↥(Sᶜ)) : pairPerturbStdSq M S σ C i j =
      ∑ a : ↥S, (weightedRegretRow M S σ C i a - weightedRegretRow M S σ C j a) ^ 2 := rfl

/-- `pairPerturbStdSq` is nonnegative. -/
theorem pairPerturbStdSq_nonneg (M : Matrix V V ℝ) (S : Finset V) (σ : ℝ)
    (C : Matrix ↥(Sᶜ) ↥S ℝ) (i j : ↥(Sᶜ)) : 0 ≤ pairPerturbStdSq M S σ C i j :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- `pairPerturbStdSq` vanishes on the diagonal $i = j$. -/
@[simp] theorem pairPerturbStdSq_self (M : Matrix V V ℝ) (S : Finset V) (σ : ℝ)
    (C : Matrix ↥(Sᶜ) ↥S ℝ) (i : ↥(Sᶜ)) : pairPerturbStdSq M S σ C i i = 0 := by
  simp [pairPerturbStdSq]

/-- `pairPerturbStdSq` is symmetric in $(i, j)$. -/
theorem pairPerturbStdSq_comm (M : Matrix V V ℝ) (S : Finset V) (σ : ℝ)
    (C : Matrix ↥(Sᶜ) ↥S ℝ) (i j : ↥(Sᶜ)) :
    pairPerturbStdSq M S σ C i j = pairPerturbStdSq M S σ C j i :=
  Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Post-propagation score $\mu_i(C) = m_i + (C z_S)_i$ at $i \in S^{\mathrm{c}}$. -/
def postPropScore {S : Finset V} (m r : Ω → V → ℝ) (ε : Ω → ↥S → ℝ)
    (C : Matrix ↥(Sᶜ) ↥S ℝ) (ω : Ω) (i : ↥(Sᶜ)) : ℝ :=
  m ω i + (C *ᵥ obsResidual S r ε ω) i

/-- Definitional expansion of `postPropScore`. -/
theorem postPropScore_def {S : Finset V} (m r : Ω → V → ℝ) (ε : Ω → ↥S → ℝ)
    (C : Matrix ↥(Sᶜ) ↥S ℝ) (ω : Ω) (i : ↥(Sᶜ)) :
    postPropScore m r ε C ω i = m ω i + (C *ᵥ obsResidual S r ε ω) i := rfl

/-- Coordinate expansion of `postPropScore`. -/
@[simp, grind =]
theorem postPropScore_apply {S : Finset V} (m r : Ω → V → ℝ) (ε : Ω → ↥S → ℝ)
    (C : Matrix ↥(Sᶜ) ↥S ℝ) (ω : Ω) (i : ↥(Sᶜ)) : postPropScore m r ε C ω i =
      m ω i + ∑ a : ↥S, C i a * obsResidual S r ε ω a := by
  simp [postPropScore, Matrix.mulVec, dotProduct]

/-- Pairwise score-difference perturbation $p_{ij} = (D_i - D_j) z_S$ ($D = C - C^\star$). -/
def pairPerturb (M : Matrix V V ℝ) (S : Finset V) (σ : ℝ) (r : Ω → V → ℝ) (ε : Ω → ↥S → ℝ)
    (C : Matrix ↥(Sᶜ) ↥S ℝ) (ω : Ω) (i j : ↥(Sᶜ)) : ℝ :=
  ∑ a : ↥S, (C i a - optLinearPropMatrix M S σ i a - (C j a - optLinearPropMatrix M S σ j a)) *
    obsResidual S r ε ω a

/-- Definitional expansion of `pairPerturb`. -/
theorem pairPerturb_def (M : Matrix V V ℝ) (S : Finset V) (σ : ℝ) (r : Ω → V → ℝ)
    (ε : Ω → ↥S → ℝ) (C : Matrix ↥(Sᶜ) ↥S ℝ) (ω : Ω) (i j : ↥(Sᶜ)) :
    pairPerturb M S σ r ε C ω i j = ∑ a : ↥S,
      (C i a - optLinearPropMatrix M S σ i a - (C j a - optLinearPropMatrix M S σ j a)) *
        obsResidual S r ε ω a := rfl

/-- Oracle post-propagation score gap $g_{ij} = |\mu_i(C^\star) - \mu_j(C^\star)|$. -/
def oracleScoreGap (M : Matrix V V ℝ) (S : Finset V) (σ : ℝ) (m r : Ω → V → ℝ)
    (ε : Ω → ↥S → ℝ) (ω : Ω) (i j : ↥(Sᶜ)) : ℝ :=
  |postPropScore m r ε (optLinearPropMatrix M S σ) ω i -
    postPropScore m r ε (optLinearPropMatrix M S σ) ω j|

/-- Definitional expansion of `oracleScoreGap`. -/
theorem oracleScoreGap_def (M : Matrix V V ℝ) (S : Finset V) (σ : ℝ) (m r : Ω → V → ℝ)
    (ε : Ω → ↥S → ℝ) (ω : Ω) (i j : ↥(Sᶜ)) : oracleScoreGap M S σ m r ε ω i j =
      |postPropScore m r ε (optLinearPropMatrix M S σ) ω i -
        postPropScore m r ε (optLinearPropMatrix M S σ) ω j| := rfl

/-- Pairwise score-sign disagreement $\mathrm{sign}(a' - b') \neq \mathrm{sign}(a - b)$. -/
def IsMisorderedScore (a b a' b' : ℝ) : Prop := Real.sign (a' - b') ≠ Real.sign (a - b)

/-- Definitional expansion of `IsMisorderedScore`. -/
theorem isMisorderedScore_def (a b a' b' : ℝ) :
    IsMisorderedScore a b a' b' = (Real.sign (a' - b') ≠ Real.sign (a - b)) := rfl

/-- Equivalence characterization of `IsMisorderedScore`. -/
theorem isMisorderedScore_iff (a b a' b' : ℝ) :
    IsMisorderedScore a b a' b' ↔ Real.sign (a' - b') ≠ Real.sign (a - b) := Iff.rfl

/-- Unrevealed pairs $(i, j)$ ($i < j$) misordered under $C$ relative to $C^\star$. -/
def misorderedPairs (M : Matrix V V ℝ) (S : Finset V) (σ : ℝ) [LinearOrder ↥(Sᶜ)]
    (m r : Ω → V → ℝ) (ε : Ω → ↥S → ℝ) (C : Matrix ↥(Sᶜ) ↥S ℝ) (ω : Ω) :
    Finset (↥(Sᶜ) × ↥(Sᶜ)) :=
  @Finset.filter _ (fun p ↦ IsMisorderedScore
      (postPropScore m r ε (optLinearPropMatrix M S σ) ω p.1)
      (postPropScore m r ε (optLinearPropMatrix M S σ) ω p.2)
      (postPropScore m r ε C ω p.1) (postPropScore m r ε C ω p.2))
    (Classical.decPred _) (unrevealedPairs S)

/-- Definitional expansion of `misorderedPairs`. -/
theorem misorderedPairs_def (M : Matrix V V ℝ) (S : Finset V) (σ : ℝ) [LinearOrder ↥(Sᶜ)]
    (m r : Ω → V → ℝ) (ε : Ω → ↥S → ℝ) (C : Matrix ↥(Sᶜ) ↥S ℝ) (ω : Ω) :
    misorderedPairs M S σ m r ε C ω = @Finset.filter _ (fun p ↦ IsMisorderedScore
        (postPropScore m r ε (optLinearPropMatrix M S σ) ω p.1)
        (postPropScore m r ε (optLinearPropMatrix M S σ) ω p.2)
        (postPropScore m r ε C ω p.1) (postPropScore m r ε C ω p.2))
      (Classical.decPred _) (unrevealedPairs S) := rfl

/-- Membership characterization for `misorderedPairs`. -/
@[simp, grind =]
theorem mem_misorderedPairs {M : Matrix V V ℝ} {S : Finset V} {σ : ℝ} [LinearOrder ↥(Sᶜ)]
    {m r : Ω → V → ℝ} {ε : Ω → ↥S → ℝ} {C : Matrix ↥(Sᶜ) ↥S ℝ} {ω : Ω} {p : ↥(Sᶜ) × ↥(Sᶜ)} :
    p ∈ misorderedPairs M S σ m r ε C ω ↔ p.1 < p.2 ∧ IsMisorderedScore
      (postPropScore m r ε (optLinearPropMatrix M S σ) ω p.1)
      (postPropScore m r ε (optLinearPropMatrix M S σ) ω p.2)
      (postPropScore m r ε C ω p.1) (postPropScore m r ε C ω p.2) := by
  simp [misorderedPairs, Finset.mem_filter]

/-- Unrevealed pairs $(i, j)$ ($i < j$) with oracle score gap $g_{ij} < t$. -/
def smallGapPairs (M : Matrix V V ℝ) (S : Finset V) (σ : ℝ) [LinearOrder ↥(Sᶜ)]
    (m r : Ω → V → ℝ) (ε : Ω → ↥S → ℝ) (ω : Ω) (t : ℝ) : Finset (↥(Sᶜ) × ↥(Sᶜ)) :=
  @Finset.filter _ (fun p ↦ oracleScoreGap M S σ m r ε ω p.1 p.2 < t)
    (Classical.decPred _) (unrevealedPairs S)

/-- Definitional expansion of `smallGapPairs`. -/
theorem smallGapPairs_def (M : Matrix V V ℝ) (S : Finset V) (σ : ℝ) [LinearOrder ↥(Sᶜ)]
    (m r : Ω → V → ℝ) (ε : Ω → ↥S → ℝ) (ω : Ω) (t : ℝ) :
    smallGapPairs M S σ m r ε ω t = @Finset.filter _
      (fun p ↦ oracleScoreGap M S σ m r ε ω p.1 p.2 < t)
      (Classical.decPred _) (unrevealedPairs S) := rfl

/-- Membership characterization for `smallGapPairs`. -/
@[simp, grind =]
theorem mem_smallGapPairs {M : Matrix V V ℝ} {S : Finset V} {σ : ℝ} [LinearOrder ↥(Sᶜ)]
    {m r : Ω → V → ℝ} {ε : Ω → ↥S → ℝ} {ω : Ω} {t : ℝ} {p : ↥(Sᶜ) × ↥(Sᶜ)} :
    p ∈ smallGapPairs M S σ m r ε ω t ↔ p.1 < p.2 ∧ oracleScoreGap M S σ m r ε ω p.1 p.2 < t := by
  simp [smallGapPairs, Finset.mem_filter]

/-- Unrevealed pairs $(i, j)$ ($i < j$) with perturbation $|p_{ij}| \ge t$. -/
def largePerturbPairs (M : Matrix V V ℝ) (S : Finset V) (σ : ℝ) [LinearOrder ↥(Sᶜ)]
    (r : Ω → V → ℝ) (ε : Ω → ↥S → ℝ) (C : Matrix ↥(Sᶜ) ↥S ℝ) (ω : Ω) (t : ℝ) :
    Finset (↥(Sᶜ) × ↥(Sᶜ)) :=
  @Finset.filter _ (fun p ↦ t ≤ |pairPerturb M S σ r ε C ω p.1 p.2|)
    (Classical.decPred _) (unrevealedPairs S)

/-- Definitional expansion of `largePerturbPairs`. -/
theorem largePerturbPairs_def (M : Matrix V V ℝ) (S : Finset V) (σ : ℝ) [LinearOrder ↥(Sᶜ)]
    (r : Ω → V → ℝ) (ε : Ω → ↥S → ℝ) (C : Matrix ↥(Sᶜ) ↥S ℝ) (ω : Ω) (t : ℝ) :
    largePerturbPairs M S σ r ε C ω t = @Finset.filter _
      (fun p ↦ t ≤ |pairPerturb M S σ r ε C ω p.1 p.2|)
      (Classical.decPred _) (unrevealedPairs S) := rfl

/-- Membership characterization for `largePerturbPairs`. -/
@[simp, grind =]
theorem mem_largePerturbPairs {M : Matrix V V ℝ} {S : Finset V} {σ : ℝ} [LinearOrder ↥(Sᶜ)]
    {r : Ω → V → ℝ} {ε : Ω → ↥S → ℝ} {C : Matrix ↥(Sᶜ) ↥S ℝ} {ω : Ω} {t : ℝ}
    {p : ↥(Sᶜ) × ↥(Sᶜ)} : p ∈ largePerturbPairs M S σ r ε C ω t ↔
      p.1 < p.2 ∧ t ≤ |pairPerturb M S σ r ε C ω p.1 p.2| := by
  simp [largePerturbPairs, Finset.mem_filter]

/-- Two-sided Gaussian tail $2\Phi(-t / \sigma)$ parameterized by $(t, \sigma^2)$, taking the
value $0$ when $\sigma^2 = 0$. -/
def gaussianTwoTail (t σsq : ℝ) : ℝ :=
  if σsq = 0 then 0 else 2 * ProbabilityTheory.gaussianQ (t / Real.sqrt σsq)

/-- Definitional expansion of `gaussianTwoTail`. -/
theorem gaussianTwoTail_def (t σsq : ℝ) : gaussianTwoTail t σsq =
    if σsq = 0 then 0 else 2 * ProbabilityTheory.gaussianQ (t / Real.sqrt σsq) := rfl

/-- At zero variance $\sigma^2 = 0$, `gaussianTwoTail` equals $0$. -/
@[simp] theorem gaussianTwoTail_zero (t : ℝ) : gaussianTwoTail t 0 = 0 := ite_eq_left rfl

/-- When $\sigma^2 \neq 0$, `gaussianTwoTail t σsq` equals $2\,Q(t / \sqrt{\sigma^2})$. -/
theorem gaussianTwoTail_of_ne_zero (t : ℝ) {σsq : ℝ} (h : σsq ≠ 0) :
    gaussianTwoTail t σsq = 2 * ProbabilityTheory.gaussianQ (t / Real.sqrt σsq) := ite_eq_right h

/-- When $\sigma^2 \neq 0$, `gaussianTwoTail t σsq` equals $2\,\Phi(-t / \sqrt{\sigma^2})$, where
$\Phi = \mathrm{cdf}(\mathcal{N}(0, 1))$. -/
theorem gaussianTwoTail_eq_cdf (t : ℝ) {σsq : ℝ} (h : σsq ≠ 0) :
    gaussianTwoTail t σsq = 2 * cdf (gaussianReal 0 1) (-t / Real.sqrt σsq) := by
  rw [gaussianTwoTail_of_ne_zero t h, ProbabilityTheory.gaussianQ_eq_cdf_neg, neg_div]

/-- `gaussianTwoTail` is always nonnegative. -/
theorem gaussianTwoTail_nonneg (t σsq : ℝ) : 0 ≤ gaussianTwoTail t σsq := by
  rw [gaussianTwoTail_def]; split_ifs
  · exact le_rfl
  · exact mul_nonneg zero_le_two (ProbabilityTheory.gaussianQ_nonneg _)

end Definitions

/-! ### 2. The Pair Identity and Second-Moment Identities -/

section PairIdentity

private lemma two_mul_sum_lt_eq_sum_sum {ι : Type*} [Fintype ι] [LinearOrder ι]
    (f : ι → ι → ℝ) (hf_symm : ∀ i j, f i j = f j i) (hf_diag : ∀ i, f i i = 0) :
    2 * (∑ p ∈ Finset.univ.filter (fun p : ι × ι ↦ p.1 < p.2), f p.1 p.2) =
      ∑ i : ι, ∑ j : ι, f i j := by
  classical
  rw [← Fintype.sum_prod_type', ← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun p : ι × ι ↦ p.1 < p.2) (fun p : ι × ι ↦ f p.1 p.2),
    ← Finset.sum_filter_add_sum_filter_not (Finset.univ.filter fun p : ι × ι ↦ ¬ p.1 < p.2)
      (fun p : ι × ι ↦ p.2 < p.1) (fun p : ι × ι ↦ f p.1 p.2)]
  have hgt : (Finset.univ.filter fun p : ι × ι ↦ ¬ p.1 < p.2).filter
      (fun p : ι × ι ↦ p.2 < p.1) = Finset.univ.filter (fun p : ι × ι ↦ p.2 < p.1) := by
    ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
    exact lt_asymm
  have hswap : (∑ p ∈ Finset.univ.filter (fun p : ι × ι ↦ p.2 < p.1), f p.1 p.2) =
      ∑ p ∈ Finset.univ.filter (fun p : ι × ι ↦ p.1 < p.2), f p.1 p.2 :=
    Finset.sum_bij (fun p _ ↦ p.swap) (fun _ hp ↦ by simpa using hp)
      (fun _ _ _ _ h ↦ Prod.swap_injective h)
      (fun q hq ↦ ⟨q.swap, by simpa using hq, Prod.swap_swap q⟩) (fun p _ ↦ hf_symm p.1 p.2)
  have hdiag : ∑ p ∈ (Finset.univ.filter fun p : ι × ι ↦ ¬ p.1 < p.2).filter
      (fun p : ι × ι ↦ ¬ p.2 < p.1), f p.1 p.2 = 0 := Finset.sum_eq_zero fun p hp ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hp
    rw [le_antisymm hp.2 hp.1, hf_diag]
  rw [hgt, hswap, hdiag, add_zero, two_mul]

/-- Exact algebraic pair identity:
$\sum_{i < j} \|u_i - u_j\|_2^2 = |U| \sum_i \|u_i\|_2^2 - \|\sum_i u_i\|_2^2$. -/
theorem pairPerturbStdSq_sum_eq {V : Type*} [Fintype V] [DecidableEq V]
    (M : Matrix V V ℝ) (S : Finset V) (σ : ℝ) [LinearOrder ↥(Sᶜ)] (C : Matrix ↥(Sᶜ) ↥S ℝ) :
    ∑ p ∈ unrevealedPairs S, pairPerturbStdSq M S σ C p.1 p.2 = (Fintype.card ↥(Sᶜ) : ℝ) *
        (∑ i : ↥(Sᶜ), ∑ a : ↥S, (weightedRegretRow M S σ C i a) ^ 2) -
      ∑ a : ↥S, (∑ i : ↥(Sᶜ), weightedRegretRow M S σ C i a) ^ 2 := by
  let u : ↥(Sᶜ) → ↥S → ℝ := weightedRegretRow M S σ C
  have hdouble : 2 * (∑ p ∈ unrevealedPairs S, pairPerturbStdSq M S σ C p.1 p.2) =
      ∑ i : ↥(Sᶜ), ∑ j : ↥(Sᶜ), pairPerturbStdSq M S σ C i j := by
    rw [unrevealedPairs_def]
    exact two_mul_sum_lt_eq_sum_sum (pairPerturbStdSq M S σ C)
      (pairPerturbStdSq_comm M S σ C) (pairPerturbStdSq_self M S σ C)
  have hcalc : (∑ i : ↥(Sᶜ), ∑ j : ↥(Sᶜ), pairPerturbStdSq M S σ C i j) =
      2 * ((Fintype.card ↥(Sᶜ) : ℝ) * (∑ i : ↥(Sᶜ), ∑ a : ↥S, (u i a) ^ 2) -
        ∑ a : ↥S, (∑ i : ↥(Sᶜ), u i a) ^ 2) := by
    simp only [pairPerturbStdSq_def]
    change (∑ i : ↥(Sᶜ), ∑ j : ↥(Sᶜ), ∑ a : ↥S, (u i a - u j a) ^ 2) = _
    have hexp : ∀ i j : ↥(Sᶜ), (∑ a : ↥S, (u i a - u j a) ^ 2) =
        ∑ a : ↥S, ((u i a) ^ 2 + (u j a) ^ 2 - 2 * (u i a * u j a)) := fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ by ring
    simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
    have hcross : (∑ i : ↥(Sᶜ), ∑ j : ↥(Sᶜ), ∑ a : ↥S, u i a * u j a) =
        ∑ a : ↥S, (∑ i : ↥(Sᶜ), u i a) ^ 2 := by
      simp_rw [fun i : ↥(Sᶜ) ↦ Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
        (f := fun j a ↦ u i a * u j a)]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ ↦ by simp_rw [sq, Finset.sum_mul_sum]
    rw [hcross]; ring
  linarith

/-- Dropping $-\|\sum_i u_i\|_2^2 \le 0$ bounds $\sum_{i < j} \sigma_{ij}^2$ by
$|U| \sum_i \|u_i\|_2^2$. -/
theorem pairPerturbStdSq_sum_le_sum_sq {V : Type*} [Fintype V] [DecidableEq V]
    (M : Matrix V V ℝ) (S : Finset V) (σ : ℝ) [LinearOrder ↥(Sᶜ)] (C : Matrix ↥(Sᶜ) ↥S ℝ) :
    ∑ p ∈ unrevealedPairs S, pairPerturbStdSq M S σ C p.1 p.2 ≤
      (Fintype.card ↥(Sᶜ) : ℝ) * ∑ i : ↥(Sᶜ), ∑ a : ↥S, (weightedRegretRow M S σ C i a) ^ 2 := by
  rw [pairPerturbStdSq_sum_eq]; exact sub_le_self _ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

open scoped Matrix.Norms.Frobenius in
/-- Sum of squared weighted regret rows equals `linearPropRegret` when $V_S \succ 0$ and $M$ is
symmetric. -/
theorem sum_sq_weightedRegretRow_eq_linearPropRegret {V : Type*} [Fintype V] [DecidableEq V]
    {M : Matrix V V ℝ} (hM : M.IsSymm) {S : Finset V} {σ : ℝ}
    (hVS : (obsDispersionMatrix M S σ).PosDef) (C : Matrix ↥(Sᶜ) ↥S ℝ) :
    (∑ i : ↥(Sᶜ), ∑ a : ↥S, (weightedRegretRow M S σ C i a) ^ 2) = linearPropRegret M S σ C := by
  let _ := Matrix.frobeniusNormedAddCommGroup (m := ↥(Sᶜ)) (n := ↥S) (α := ℝ)
  rw [linearPropRegret_eq_frobenius_norm_sq hM hVS C, Matrix.frobenius_norm_def,
    ← Real.sqrt_eq_rpow,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
  simp only [Real.rpow_two, Real.norm_eq_abs, sq_abs, weightedRegretRow]

/-- **Pair regret bound**: for symmetric $M$ with $V_S \succ 0$,
$\sum_{i < j} \sigma_{ij}^2 \le |U|\,\mathcal{R}(C)$. -/
theorem pairPerturbStdSq_sum_le {V : Type*} [Fintype V] [DecidableEq V]
    {M : Matrix V V ℝ} (hM : M.IsSymm) {S : Finset V} {σ : ℝ} [LinearOrder ↥(Sᶜ)]
    (hVS : (obsDispersionMatrix M S σ).PosDef) (C : Matrix ↥(Sᶜ) ↥S ℝ) :
    ∑ p ∈ unrevealedPairs S, pairPerturbStdSq M S σ C p.1 p.2 ≤
      (Fintype.card ↥(Sᶜ) : ℝ) * linearPropRegret M S σ C := by
  rw [← sum_sq_weightedRegretRow_eq_linearPropRegret hM hVS C]
  exact pairPerturbStdSq_sum_le_sum_sq M S σ C

/-- Quadratic form representation $\sigma_{ij}^2 = (D_i - D_j) V_S (D_i - D_j)^\top$ whenever
$V_S \succeq 0$. -/
theorem pairPerturbStdSq_eq_quadraticForm {V : Type*} [Fintype V] [DecidableEq V]
    {M : Matrix V V ℝ} {S : Finset V} {σ : ℝ}
    (hVS : (obsDispersionMatrix M S σ).PosSemidef) (C : Matrix ↥(Sᶜ) ↥S ℝ) (i j : ↥(Sᶜ)) :
    pairPerturbStdSq M S σ C i j = ∑ a : ↥S, ∑ b : ↥S,
      (C i a - optLinearPropMatrix M S σ i a - (C j a - optLinearPropMatrix M S σ j a)) *
        obsDispersionMatrix M S σ a b *
        (C i b - optLinearPropMatrix M S σ i b - (C j b - optLinearPropMatrix M S σ j b)) := by
  let V_S := obsDispersionMatrix M S σ
  let W := CFC.sqrt V_S
  let d : ↥S → ℝ := fun a ↦
    C i a - optLinearPropMatrix M S σ i a - (C j a - optLinearPropMatrix M S σ j a)
  have hW_symm : Wᵀ = W :=
    (isHermitian_iff_isSymm (A := W)).mp (CFC.sqrt_nonneg V_S).posSemidef.isHermitian
  have hW_sq : W * W = V_S := CFC.sqrt_mul_sqrt_self V_S hVS.nonneg
  have hrow : ∀ c : ↥S, weightedRegretRow M S σ C i c - weightedRegretRow M S σ C j c =
      ∑ a : ↥S, d a * W a c := fun c ↦ by
    simp only [weightedRegretRow_apply, ← Finset.sum_sub_distrib, d]
    exact Finset.sum_congr rfl fun a _ ↦ by ring
  rw [pairPerturbStdSq_def]; simp_rw [hrow, sq, Finset.sum_mul_sum]
  calc
    (∑ c : ↥S, ∑ a : ↥S, ∑ b : ↥S, (d a * W a c) * (d b * W b c))
        = ∑ a : ↥S, ∑ b : ↥S, d a * d b * ∑ c : ↥S, W a c * W b c := by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun c _ ↦ by ring
    _ = ∑ a : ↥S, ∑ b : ↥S, d a * V_S a b * d b := by
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      have hWW : (∑ c : ↥S, W a c * W b c) = V_S a b := by
        calc (∑ c : ↥S, W a c * W b c) = ∑ c : ↥S, W a c * W c b :=
              Finset.sum_congr rfl fun c _ ↦ by rw [← transpose_apply W c b, hW_symm]
          _ = (W * W) a b := by rw [Matrix.mul_apply]
          _ = V_S a b := by rw [hW_sq]
      rw [hWW]; ring

section Moments

variable {Ω V : Type*} {mΩ : MeasurableSpace Ω} [Fintype V] [DecidableEq V]

/-- Under $L^2$ residuals and $L^2$ observation noise, `pairPerturb` belongs to $L^2(P)$. -/
theorem memLp_pairPerturb {S : Finset V} {r : Ω → V → ℝ} {ε : Ω → ↥S → ℝ} {P : Measure Ω}
    (M : Matrix V V ℝ) (σ : ℝ) (hr_lp : ∀ v, MemLp (fun ω ↦ r ω v) 2 P)
    (hε_lp : ∀ a, MemLp (fun ω ↦ ε ω a) 2 P) (C : Matrix ↥(Sᶜ) ↥S ℝ) (i j : ↥(Sᶜ)) :
    MemLp (fun ω ↦ pairPerturb M S σ r ε C ω i j) 2 P := by
  simp_rw [pairPerturb_def]
  exact memLp_finsetSum Finset.univ fun a _ ↦ (memLp_obsResidual hr_lp hε_lp a).const_mul _

/-- Under centred residuals and zero-mean observation noise, $\mathbb{E}[p_{ij}] = 0$. -/
theorem integral_pairPerturb_eq_zero {S : Finset V} {r : Ω → V → ℝ} {ε : Ω → ↥S → ℝ}
    {P : Measure Ω} [IsProbabilityMeasure P] (M : Matrix V V ℝ) (σ : ℝ)
    (hr_lp : ∀ v, MemLp (fun ω ↦ r ω v) 2 P) (hr_mean : ∀ v, ∫ ω, r ω v ∂P = 0)
    (hε_lp : ∀ a, MemLp (fun ω ↦ ε ω a) 2 P) (hε_mean : ∀ a, ∫ ω, ε ω a ∂P = 0)
    (C : Matrix ↥(Sᶜ) ↥S ℝ) (i j : ↥(Sᶜ)) :
    ∫ ω, pairPerturb M S σ r ε C ω i j ∂P = 0 := by
  simp_rw [pairPerturb_def]
  rw [integral_finsetSum Finset.univ fun a _ ↦
    ((memLp_obsResidual hr_lp hε_lp a).const_mul _).integrable one_le_two]
  exact Finset.sum_eq_zero fun a _ ↦ by
    rw [integral_const_mul, integral_obsResidual_eq_zero hr_lp hr_mean hε_lp hε_mean a, mul_zero]

/-- Under centred residuals and independent zero-mean spherical noise of variance $\sigma^2$,
$\mathbb{E}[p_{ij}^2] = \sigma_{ij}^2$. -/
theorem integral_pairPerturb_sq_eq {S : Finset V} {r : Ω → V → ℝ} {ε : Ω → ↥S → ℝ}
    {P : Measure Ω} [IsProbabilityMeasure P] {σ : ℝ}
    (hr_lp : ∀ v, MemLp (fun ω ↦ r ω v) 2 P) (hr_mean : ∀ v, ∫ ω, r ω v ∂P = 0)
    (h_indep : IndepFun r ε P) (hε_lp : ∀ a, MemLp (fun ω ↦ ε ω a) 2 P)
    (hε_mean : ∀ a, ∫ ω, ε ω a ∂P = 0)
    (hε_cov : ∀ a b : ↥S, ∫ ω, ε ω a * ε ω b ∂P = if a = b then σ ^ 2 else 0)
    (C : Matrix ↥(Sᶜ) ↥S ℝ) (i j : ↥(Sᶜ)) :
    ∫ ω, (pairPerturb (residualCovMatrix r P) S σ r ε C ω i j) ^ 2 ∂P =
      pairPerturbStdSq (residualCovMatrix r P) S σ C i j := by
  let M := residualCovMatrix r P
  let d : ↥S → ℝ := fun a ↦
    C i a - optLinearPropMatrix M S σ i a - (C j a - optLinearPropMatrix M S σ j a)
  have hz_int : ∀ a b : ↥S, Integrable (fun ω ↦
      (d a * d b) * (obsResidual S r ε ω a * obsResidual S r ε ω b)) P := fun a b ↦
    ((memLp_obsResidual hr_lp hε_lp a).integrable_mul
      (memLp_obsResidual hr_lp hε_lp b)).const_mul _
  have hexp : (fun ω ↦ (pairPerturb M S σ r ε C ω i j) ^ 2) = fun ω ↦ ∑ a : ↥S, ∑ b : ↥S,
      (d a * d b) * (obsResidual S r ε ω a * obsResidual S r ε ω b) := by
    ext ω; simp only [pairPerturb_def, sq, Finset.sum_mul_sum, d, M]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hexp, integral_finsetSum Finset.univ fun a _ ↦
    integrable_finsetSum Finset.univ fun b _ ↦ hz_int a b]
  simp_rw [integral_finsetSum Finset.univ fun b _ ↦ hz_int _ b, integral_const_mul,
    integral_obsResidual_mul_obsResidual hr_lp hr_mean h_indep hε_lp hε_mean hε_cov]
  rw [pairPerturbStdSq_eq_quadraticForm
    (posSemidef_obsDispersionMatrix (posSemidef_residualCovMatrix hr_lp) S σ) C i j]
  exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by dsimp only [d, M]; ring

/-- Under centred residuals and independent zero-mean spherical noise of variance $\sigma^2$,
$\mathrm{Var}(p_{ij}) = \sigma_{ij}^2$. -/
theorem variance_pairPerturb_eq {S : Finset V} {r : Ω → V → ℝ} {ε : Ω → ↥S → ℝ}
    {P : Measure Ω} [IsProbabilityMeasure P] {σ : ℝ}
    (hr_lp : ∀ v, MemLp (fun ω ↦ r ω v) 2 P) (hr_mean : ∀ v, ∫ ω, r ω v ∂P = 0)
    (h_indep : IndepFun r ε P) (hε_lp : ∀ a, MemLp (fun ω ↦ ε ω a) 2 P)
    (hε_mean : ∀ a, ∫ ω, ε ω a ∂P = 0)
    (hε_cov : ∀ a b : ↥S, ∫ ω, ε ω a * ε ω b ∂P = if a = b then σ ^ 2 else 0)
    (C : Matrix ↥(Sᶜ) ↥S ℝ) (i j : ↥(Sᶜ)) :
    Var[fun ω ↦ pairPerturb (residualCovMatrix r P) S σ r ε C ω i j; P] =
      pairPerturbStdSq (residualCovMatrix r P) S σ C i j := by
  rw [variance_of_integral_eq_zero
      (memLp_pairPerturb (residualCovMatrix r P) σ hr_lp hε_lp C i j).aemeasurable
      (integral_pairPerturb_eq_zero (residualCovMatrix r P) σ hr_lp hr_mean hε_lp hε_mean C i j),
    integral_pairPerturb_sq_eq hr_lp hr_mean h_indep hε_lp hε_mean hε_cov C i j]

end Moments

end PairIdentity

end Papers.arxiv_2610_04989
