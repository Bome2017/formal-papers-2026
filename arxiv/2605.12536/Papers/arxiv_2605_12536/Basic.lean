module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Kearney, "Information as
   Maximum-Caliber Deviation: A bridge between Integrated Information Theory and the Free Energy
   Principle", arXiv:2605.12536 (v1), https://arxiv.org/abs/2605.12536v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Tsallis

/-!
# Single-Step Transition Networks, Maximum-Caliber Ensembles, Information, and Perplexity

Foundational definitions and theorems for single-step Markov transition networks
$\mathcal{G} = (\bm{X}^t \sqcup \bm{X}^{t+1}, \bm{P})$, path ensembles $\rho \times \bm{P}$,
row and conditional path entropies $h(x)$ and $h(\rho)$, the path-entropy chain rule
$\mathcal{H}^\rho(\mathcal{G}) = \mathcal{H}(\rho) + h(\rho)$, the unconstrained Maximum-Caliber
(MaxCal) Gibbs input distribution $\mu(x) = e^{h(x)} / \kappa$ with partition constant
$\kappa = \sum_x e^{h(x)}$, stochastic information as MaxCal deviation
$\psi(\rho \times \bm{P}) = \mathcal{H}^\mu(\mathcal{G}) - \mathcal{H}^\rho(\mathcal{G}) =
\mathcal{D}(\rho \parallel \mu)$, and state/conditional perplexity
$\mathrm{Perp}(\rho) = e^{\mathcal{H}(\rho)}$ and $\mathrm{PP}(x) = e^{h(x)}$.

## Main declarations

- `Papers.arxiv_2605_12536.pathEnsemble`, `Papers.arxiv_2605_12536.outputMarginal`:
  joint path distribution $(\rho \times \bm{P})(x, y) = \rho(x) \bm{P}(x, y)$ and output marginal
  $(\rho \bm{P})(y) = \sum_x \rho(x) \bm{P}(x, y)$.
- `Papers.arxiv_2605_12536.rowCondEntropy`, `Papers.arxiv_2605_12536.condPathEntropy`,
  `Papers.arxiv_2605_12536.pathEntropy`, `Papers.arxiv_2605_12536.pathEntropy_eq_add`:
  row conditional entropy $h(x)$, conditional path entropy $h(\rho)$, total path entropy
  $\mathcal{H}^\rho(\mathcal{G})$, and the chain rule
  $\mathcal{H}^\rho(\mathcal{G}) = \mathcal{H}(\rho) + h(\rho)$.
- `Papers.arxiv_2605_12536.IsDeterministicMatrix`,
  `Papers.arxiv_2605_12536.pathEntropy_eq_of_isDeterministicMatrix`:
  deterministic transition probability matrices and reduction
  $\mathcal{H}^\rho(\mathcal{G}) = \mathcal{H}(\rho)$.
- `Papers.arxiv_2605_12536.maxCalPartition`, `Papers.arxiv_2605_12536.maxCalInputDist`,
  `Papers.arxiv_2605_12536.pathEntropy_maxCalInputDist`,
  `Papers.arxiv_2605_12536.pathEntropy_le_log_maxCalPartition`:
  MaxCal partition constant $\kappa = \sum_x e^{h(x)}$, unconstrained MaxCal input marginal
  $\mu(x) = e^{h(x)} / \kappa$, maximal caliber $\mathcal{H}^\mu(\mathcal{G}) = \log \kappa$,
  and variational inequality $\mathcal{H}^\rho(\mathcal{G}) \le \log \kappa$.
- `Papers.arxiv_2605_12536.finiteCrossEntropy`, `Papers.arxiv_2605_12536.stochasticInfo`,
  `Papers.arxiv_2605_12536.stochasticInfo_eq_discreteKLDiv`,
  `Papers.arxiv_2605_12536.stochasticInfo_nonneg`,
  `Papers.arxiv_2605_12536.stochasticInfo_eq_zero_iff`:
  discrete cross-entropy, MaxCal deviation information $\psi(\rho, \bm{P})$, exact identification
  $\psi(\rho, \bm{P}) = \mathcal{D}(\rho \parallel \mu)$, nonnegativity, and vanishing iff
  $\rho = \mu$.
- `Papers.arxiv_2605_12536.perplexity`, `Papers.arxiv_2605_12536.crossPerplexity`,
  `Papers.arxiv_2605_12536.stateCondPerplexity`, `Papers.arxiv_2605_12536.condPerplexity`:
  perplexity $\mathrm{Perp}(\rho) = e^{\mathcal{H}(\rho)}$, cross-perplexity
  $\mathrm{Perp}(\rho, \mu) = e^{\mathcal{H}(\rho, \mu)}$, and conditional perplexities
  $\mathrm{PP}(x) = e^{h(x)}$ and $\mathrm{PP}(\rho) = e^{h(\rho)}$.
- `Papers.arxiv_2605_12536.markovPathDist`, `Papers.arxiv_2605_12536.isProbDist_markovPathDist`,
  `Papers.arxiv_2605_12536.sum_markovPathDist_mul_last`,
  `Papers.arxiv_2605_12536.timeMarginal`:
  canonical $T$-step Markov trajectory probability distributions $\pi \times \bm{P}^T$,
  terminal-state marginals under stationarity, and single-time marginals.

## Source correspondence

Corresponds to `arXiv:2605.12536v1`:
- Chapter 4 (`4-info-dev/4_info_dev.tex`): `\label{trans_Ntwk}`, `\label{transitionEnt}`.
- Chapter 5 (`5-IIT-FEP/5_IIT_FEP.tex`): `\label{transNtwk}`,
  `\label{cond_perp}`.

## Formalization notes

None.
-/

public section

noncomputable section

open scoped BigOperators
open Finset InformationTheory ProbabilityTheory

namespace Papers.arxiv_2605_12536

section TransitionNetwork

variable {X Y : Type*}

/-- The single-step path ensemble $(\rho \times \bm{P})(x, y) = \rho(x) \bm{P}(x, y)$ over a
transition network $\mathcal{G} = (\bm{X}^t \sqcup \bm{X}^{t+1}, \bm{P})$ initiated by $\rho$. -/
@[expose] def pathEnsemble (ρ : X → ℝ) (P : Matrix X Y ℝ) (xy : X × Y) : ℝ :=
  ρ xy.1 * P xy.1 xy.2

/-- Unfolding lemma for `pathEnsemble`. -/
lemma pathEnsemble_def (ρ : X → ℝ) (P : Matrix X Y ℝ) :
    pathEnsemble ρ P = fun xy ↦ ρ xy.1 * P xy.1 xy.2 := rfl

@[grind =]
lemma pathEnsemble_apply (ρ : X → ℝ) (P : Matrix X Y ℝ) (x : X) (y : Y) :
    pathEnsemble ρ P (x, y) = ρ x * P x y := rfl

/-- The output marginal $(\rho \bm{P})(y) = \sum_x \rho(x) \bm{P}(x, y)$ of a transition network
initiated by $\rho$. -/
def outputMarginal [Fintype X] (ρ : X → ℝ) (P : Matrix X Y ℝ) (y : Y) : ℝ :=
  ∑ x : X, ρ x * P x y

/-- Unfolding lemma for `outputMarginal`. -/
lemma outputMarginal_def [Fintype X] (ρ : X → ℝ) (P : Matrix X Y ℝ) :
    outputMarginal ρ P = fun y ↦ ∑ x : X, ρ x * P x y := by rfl

@[grind =]
lemma outputMarginal_apply [Fintype X] (ρ : X → ℝ) (P : Matrix X Y ℝ) (y : Y) :
    outputMarginal ρ P y = ∑ x : X, ρ x * P x y := by rfl

/-- On a square transition matrix, `outputMarginal ρ P` coincides with `P.vecMul ρ`. -/
lemma outputMarginal_eq_vecMul [Fintype X] (ρ : X → ℝ) (P : Matrix X X ℝ) :
    outputMarginal ρ P = P.vecMul ρ := by
  ext y
  simp [outputMarginal_apply, Matrix.vecMul, dotProduct]

/-- If $\rho$ is a probability distribution and $\bm{P}$ is row-stochastic, then the joint path
ensemble $\rho \times \bm{P}$ is a probability distribution on $X \times Y$. -/
theorem isProbDist_pathEnsemble [Fintype X] [Fintype Y] {ρ : X → ℝ} {P : Matrix X Y ℝ}
    (hρ : IsProbDist ρ) (hP : IsStochasticMatrix P) :
    IsProbDist (pathEnsemble ρ P) := by
  rw [isProbDist_iff]
  refine ⟨fun ⟨x, y⟩ ↦ mul_nonneg (hρ.nonneg x) (hP.nonneg x y), ?_⟩
  rw [Fintype.sum_prod_type]
  simp_rw [pathEnsemble_apply, ← Finset.mul_sum, hP.row_sum, mul_one]
  exact hρ.sum_eq_one

/-- If $\rho$ is a probability distribution and $\bm{P}$ is row-stochastic, then the output
marginal $\rho \bm{P}$ is a probability distribution on $Y$. -/
theorem isProbDist_outputMarginal [Fintype X] [Fintype Y] {ρ : X → ℝ} {P : Matrix X Y ℝ}
    (hρ : IsProbDist ρ) (hP : IsStochasticMatrix P) :
    IsProbDist (outputMarginal ρ P) := by
  rw [isProbDist_iff]
  refine ⟨fun y ↦ Finset.sum_nonneg fun x _ ↦ mul_nonneg (hρ.nonneg x) (hP.nonneg x y), ?_⟩
  simp_rw [outputMarginal_apply]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, hP.row_sum, mul_one]
  exact hρ.sum_eq_one

/-- For a stationary measure $\pi$ of $\bm{P}$, the output marginal $\pi \bm{P}$ equals $\pi$. -/
theorem outputMarginal_eq_self_of_isStationaryMeasure [Fintype X] {π : X → ℝ} {P : Matrix X X ℝ}
    (hstat : IsStationaryMeasure P π) :
    outputMarginal π P = π := by
  rw [outputMarginal_eq_vecMul]
  exact (isStationaryMeasure_iff P π).mp hstat

/-- The conditional Shannon entropy $h(x) = \mathcal{H}(\bm{X}^{t+1} \mid \bm{X}^t = x) =
-\sum_y \bm{P}(x, y) \log \bm{P}(x, y)$ of row $x$ of a transition matrix $\bm{P}$. -/
@[expose] def rowCondEntropy [Fintype Y] (P : Matrix X Y ℝ) (x : X) : ℝ :=
  finiteShannonEntropy (P x)

/-- Unfolding lemma for `rowCondEntropy`. -/
lemma rowCondEntropy_def [Fintype Y] (P : Matrix X Y ℝ) (x : X) :
    rowCondEntropy P x = finiteShannonEntropy (P x) := rfl

/-- Every row of a row-stochastic matrix has nonnegative conditional Shannon entropy. -/
theorem rowCondEntropy_nonneg [Fintype Y] {P : Matrix X Y ℝ} (hP : IsStochasticMatrix P) (x : X) :
    0 ≤ rowCondEntropy P x :=
  finiteShannonEntropy_nonneg (isProbDist_iff.mpr ⟨hP.nonneg x, hP.row_sum x⟩)

/-- Every row conditional entropy of a row-stochastic matrix is bounded by $\log |Y|$. -/
theorem rowCondEntropy_le_log_card [Fintype Y] {P : Matrix X Y ℝ} (hP : IsStochasticMatrix P)
    (x : X) : rowCondEntropy P x ≤ Real.log (Fintype.card Y) :=
  finiteShannonEntropy_le_log_card (isProbDist_iff.mpr ⟨hP.nonneg x, hP.row_sum x⟩)

/-- The conditional path entropy $h(\rho) = \mathcal{H}(\bm{X}^{t+1} \mid \bm{X}^t \sim \rho) =
\sum_x \rho(x) h(x)$ of a transition matrix $\bm{P}$ under input distribution $\rho$. -/
def condPathEntropy [Fintype X] [Fintype Y] (ρ : X → ℝ) (P : Matrix X Y ℝ) : ℝ :=
  ∑ x : X, ρ x * rowCondEntropy P x

/-- Unfolding lemma for `condPathEntropy`. -/
lemma condPathEntropy_def [Fintype X] [Fintype Y] (ρ : X → ℝ) (P : Matrix X Y ℝ) :
    condPathEntropy ρ P = ∑ x : X, ρ x * rowCondEntropy P x := by rfl

/-- On a square transition matrix, `condPathEntropy ρ P` equals `markovEntropyRate ρ P`. -/
theorem condPathEntropy_eq_markovEntropyRate [Fintype X] (ρ : X → ℝ) (P : Matrix X X ℝ) :
    condPathEntropy ρ P = markovEntropyRate ρ P :=
  (markovEntropyRate_eq_sum_finiteShannonEntropy ρ P).symm

/-- Conditional path entropy $h(\rho)$ is nonnegative for a probability distribution $\rho$ and
row-stochastic matrix $\bm{P}$. -/
theorem condPathEntropy_nonneg [Fintype X] [Fintype Y] {ρ : X → ℝ} {P : Matrix X Y ℝ}
    (hρ : IsProbDist ρ) (hP : IsStochasticMatrix P) :
    0 ≤ condPathEntropy ρ P :=
  Finset.sum_nonneg fun x _ ↦ mul_nonneg (hρ.nonneg x) (rowCondEntropy_nonneg hP x)

/-- Total single-step path entropy (caliber) $\mathcal{H}^\rho(\mathcal{G}) =
\mathcal{H}(\rho \times \bm{P})$ of a transition network initiated by $\rho$. -/
def pathEntropy [Fintype X] [Fintype Y] (ρ : X → ℝ) (P : Matrix X Y ℝ) : ℝ :=
  finiteShannonEntropy (pathEnsemble ρ P)

/-- Unfolding lemma for `pathEntropy`. -/
lemma pathEntropy_def [Fintype X] [Fintype Y] (ρ : X → ℝ) (P : Matrix X Y ℝ) :
    pathEntropy ρ P = finiteShannonEntropy (pathEnsemble ρ P) := by rfl

/-- **Path entropy chain rule**: for any nonnegative input distribution
$\rho$ and row-stochastic transition matrix $\bm{P}$,
$\mathcal{H}^\rho(\mathcal{G}) = \mathcal{H}(\rho) + h(\rho)$. -/
theorem pathEntropy_eq_add [Fintype X] [Fintype Y] {ρ : X → ℝ} {P : Matrix X Y ℝ}
    (hρ : ∀ x, 0 ≤ ρ x) (hP : IsStochasticMatrix P) :
    pathEntropy ρ P = finiteShannonEntropy ρ + condPathEntropy ρ P := by
  rw [pathEntropy_def, finiteShannonEntropy_def, finiteShannonEntropy_def, condPathEntropy_def,
    Fintype.sum_prod_type]
  have hrow : ∀ x : X,
      (∑ y : Y, pathEnsemble ρ P (x, y) * Real.log (pathEnsemble ρ P (x, y))) =
        ρ x * Real.log (ρ x) - ρ x * rowCondEntropy P x := fun x ↦ by
    by_cases hρx : ρ x = 0
    · simp [pathEnsemble_apply, hρx]
    · have hρx_pos : 0 < ρ x := lt_of_le_of_ne (hρ x) (Ne.symm hρx)
      have hterm : ∀ y : Y,
          ρ x * P x y * Real.log (ρ x * P x y) =
            (ρ x * Real.log (ρ x)) * P x y + ρ x * (P x y * Real.log (P x y)) := fun y ↦ by
        by_cases hPxy : P x y = 0
        · simp [hPxy]
        · have hPxy_pos : 0 < P x y := lt_of_le_of_ne (hP.nonneg x y) (Ne.symm hPxy)
          rw [Real.log_mul hρx_pos.ne' hPxy_pos.ne']; ring
      simp_rw [pathEnsemble_apply, hterm]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, hP.row_sum x, mul_one, ← Finset.mul_sum,
        rowCondEntropy_def, finiteShannonEntropy_def]
      ring
  simp_rw [hrow, Finset.sum_sub_distrib]
  ring

/-- A transition probability matrix $\bm{P}$ is *deterministic* if it is row-stochastic and every
row concentrates mass $1$ on a single output state. -/
@[expose] def IsDeterministicMatrix [Fintype Y] (P : Matrix X Y ℝ) : Prop :=
  IsStochasticMatrix P ∧ ∀ x : X, ∃ y : Y, P x y = 1

/-- Unfolding lemma for `IsDeterministicMatrix`. -/
lemma isDeterministicMatrix_def [Fintype Y] (P : Matrix X Y ℝ) :
    IsDeterministicMatrix P = (IsStochasticMatrix P ∧ ∀ x : X, ∃ y : Y, P x y = 1) := rfl

/-- Every row of a deterministic transition matrix has zero conditional entropy $h(x) = 0$. -/
theorem rowCondEntropy_eq_zero_of_isDeterministicMatrix [Fintype Y] {P : Matrix X Y ℝ}
    (hP : IsDeterministicMatrix P) (x : X) :
    rowCondEntropy P x = 0 := by
  classical
  obtain ⟨y₀, hy₀⟩ := hP.2 x
  have hzero : ∀ y ≠ y₀, P x y = 0 := fun y hy ↦ by
    have hle : P x y₀ + P x y ≤ ∑ z : Y, P x z := by
      simpa [Finset.sum_pair hy.symm] using
        Finset.sum_le_sum_of_subset_of_nonneg (s := {y₀, y}) (t := Finset.univ)
          (Finset.subset_univ _) (fun z _ _ ↦ hP.1.nonneg x z)
    linarith [hP.1.row_sum x, hP.1.nonneg x y]
  have hsingle : P x = Pi.single y₀ (1 : ℝ) := by
    ext y
    by_cases hy : y = y₀
    · subst hy; simp [hy₀]
    · simp [hy, hzero y hy]
  rw [rowCondEntropy_def, hsingle, finiteShannonEntropy_pi_single]

/-- Conditional path entropy $h(\rho)$ vanishes for any deterministic transition matrix. -/
theorem condPathEntropy_eq_zero_of_isDeterministicMatrix [Fintype X] [Fintype Y] (ρ : X → ℝ)
    {P : Matrix X Y ℝ} (hP : IsDeterministicMatrix P) :
    condPathEntropy ρ P = 0 := by
  rw [condPathEntropy_def]
  exact Finset.sum_eq_zero fun x _ ↦ by
    rw [rowCondEntropy_eq_zero_of_isDeterministicMatrix hP x, mul_zero]

/-- **Deterministic transition network entropy**: for a deterministic
transition matrix $\bm{P}$ and nonnegative input distribution $\rho$, the path entropy of the
transition network equals the input entropy:
$\mathcal{H}^\rho(\mathcal{G}) = \mathcal{H}(\rho)$. -/
theorem pathEntropy_eq_of_isDeterministicMatrix [Fintype X] [Fintype Y] {ρ : X → ℝ}
    (hρ : ∀ x, 0 ≤ ρ x) {P : Matrix X Y ℝ} (hP : IsDeterministicMatrix P) :
    pathEntropy ρ P = finiteShannonEntropy ρ := by
  rw [pathEntropy_eq_add hρ hP.1, condPathEntropy_eq_zero_of_isDeterministicMatrix ρ hP, add_zero]

end TransitionNetwork

section MaxCalEnsemble

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- The Maximum-Caliber partition constant $\kappa(\bm{P}) = \sum_{x \in X} e^{h(x)}$. -/
@[expose] def maxCalPartition (P : Matrix X Y ℝ) : ℝ :=
  ∑ x : X, Real.exp (rowCondEntropy P x)

/-- Unfolding lemma for `maxCalPartition`. -/
lemma maxCalPartition_def (P : Matrix X Y ℝ) :
    maxCalPartition P = ∑ x : X, Real.exp (rowCondEntropy P x) := rfl

/-- On a nonempty input space $X$, the MaxCal partition constant $\kappa(\bm{P})$ is strictly
positive. -/
theorem maxCalPartition_pos [Nonempty X] (P : Matrix X Y ℝ) :
    0 < maxCalPartition P :=
  Finset.sum_pos (fun x _ ↦ Real.exp_pos (rowCondEntropy P x)) Finset.univ_nonempty

/-- For a row-stochastic matrix $\bm{P}$, $\kappa(\bm{P}) \ge |X|$ since $h(x) \ge 0$ for every
row $x$. -/
theorem card_le_maxCalPartition {P : Matrix X Y ℝ} (hP : IsStochasticMatrix P) :
    (Fintype.card X : ℝ) ≤ maxCalPartition P := by
  have h1 : (Fintype.card X : ℝ) = ∑ _ : X, (1 : ℝ) := by simp
  rw [h1, maxCalPartition_def]
  exact Finset.sum_le_sum fun x _ ↦ Real.one_le_exp (rowCondEntropy_nonneg hP x)

/-- The unconstrained Maximum-Caliber (MaxCal) Gibbs input distribution
$\mu(x) = e^{h(x)} / \kappa(\bm{P})$. -/
@[expose] def maxCalInputDist (P : Matrix X Y ℝ) (x : X) : ℝ :=
  Real.exp (rowCondEntropy P x) / maxCalPartition P

/-- Unfolding lemma for `maxCalInputDist`. -/
lemma maxCalInputDist_def (P : Matrix X Y ℝ) :
    maxCalInputDist P = fun x ↦ Real.exp (rowCondEntropy P x) / maxCalPartition P := rfl

@[grind =]
lemma maxCalInputDist_apply (P : Matrix X Y ℝ) (x : X) :
    maxCalInputDist P x = Real.exp (rowCondEntropy P x) / maxCalPartition P := rfl

/-- Every coordinate of `maxCalInputDist P` is strictly positive when $X$ is nonempty. -/
theorem maxCalInputDist_pos [Nonempty X] (P : Matrix X Y ℝ) (x : X) :
    0 < maxCalInputDist P x :=
  div_pos (Real.exp_pos _) (maxCalPartition_pos P)

/-- Every coordinate of `maxCalInputDist P` is nonzero when $X$ is nonempty. -/
theorem maxCalInputDist_ne_zero [Nonempty X] (P : Matrix X Y ℝ) (x : X) :
    maxCalInputDist P x ≠ 0 :=
  (maxCalInputDist_pos P x).ne'

/-- On a nonempty finite state space $X$, `maxCalInputDist P` is a probability distribution. -/
theorem isProbDist_maxCalInputDist [Nonempty X] (P : Matrix X Y ℝ) :
    IsProbDist (maxCalInputDist P) := by
  rw [isProbDist_iff]
  refine ⟨fun x ↦ (maxCalInputDist_pos P x).le, ?_⟩
  simp_rw [maxCalInputDist_apply, ← Finset.sum_div]
  exact div_self (maxCalPartition_pos P).ne'

/-- Logarithm of `maxCalInputDist P x`: $\log \mu(x) = h(x) - \log \kappa$. -/
theorem log_maxCalInputDist [Nonempty X] (P : Matrix X Y ℝ) (x : X) :
    Real.log (maxCalInputDist P x) = rowCondEntropy P x - Real.log (maxCalPartition P) := by
  rw [maxCalInputDist_apply, Real.log_div (Real.exp_pos _).ne' (maxCalPartition_pos P).ne',
    Real.log_exp]

/-- The path entropy of the unconstrained MaxCal ensemble $\mu \times \bm{P}$ equals
$\log \kappa(\bm{P})$. -/
theorem pathEntropy_maxCalInputDist [Nonempty X] {P : Matrix X Y ℝ}
    (hP : IsStochasticMatrix P) :
    pathEntropy (maxCalInputDist P) P = Real.log (maxCalPartition P) := by
  rw [pathEntropy_eq_add (fun x ↦ (maxCalInputDist_pos P x).le) hP, finiteShannonEntropy_def,
    condPathEntropy_def]
  simp_rw [log_maxCalInputDist P]
  have hsum :
      -(∑ x : X, maxCalInputDist P x * (rowCondEntropy P x - Real.log (maxCalPartition P))) +
        ∑ x : X, maxCalInputDist P x * rowCondEntropy P x =
      (∑ x : X, maxCalInputDist P x) * Real.log (maxCalPartition P) := by
    rw [Finset.sum_mul, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ ↦ by ring
  rw [hsum, (isProbDist_maxCalInputDist P).sum_eq_one, one_mul]

/-- Discrete cross-entropy $\mathcal{H}(p, q) = -\sum_{x \in X} p(x) \log q(x)$ between real-valued
distributions on a finite type $X$. -/
def finiteCrossEntropy (p q : X → ℝ) : ℝ :=
  -∑ x : X, p x * Real.log (q x)

/-- Unfolding lemma for `finiteCrossEntropy`. -/
lemma finiteCrossEntropy_def (p q : X → ℝ) :
    finiteCrossEntropy p q = -∑ x : X, p x * Real.log (q x) := by rfl

@[simp, grind =]
lemma finiteCrossEntropy_self (p : X → ℝ) :
    finiteCrossEntropy p p = finiteShannonEntropy p := by rfl

/-- Cross-entropy / KL divergence decomposition: for nonnegative distributions $0 \le p$ and
$0 \le q$ satisfying $q(x) = 0 \implies p(x) = 0$,
$\mathcal{H}(p, q) - \mathcal{H}(p) = \mathcal{D}(p \parallel q)$. -/
theorem finiteCrossEntropy_sub_finiteShannonEntropy {p q : X → ℝ}
    (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x) (hsupp : ∀ x, q x = 0 → p x = 0) :
    finiteCrossEntropy p q - finiteShannonEntropy p = discreteKLDiv p q := by
  rw [finiteCrossEntropy_def, finiteShannonEntropy_def, discreteKLDiv_eq_sum, sub_neg_eq_add,
    ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hpx : p x = 0
  · simp [hpx]
  · have hqx : q x ≠ 0 := mt (hsupp x) hpx
    have hpx_pos : 0 < p x := lt_of_le_of_ne (hp x) (Ne.symm hpx)
    have hqx_pos : 0 < q x := lt_of_le_of_ne (hq x) (Ne.symm hqx)
    rw [Real.log_div hpx_pos.ne' hqx_pos.ne']
    ring

/-- Cross-entropy of any probability distribution $\rho$ against the MaxCal input marginal
$\mu_{\bm{P}}$ equals $\log \kappa(\bm{P}) - h(\rho)$. -/
theorem finiteCrossEntropy_maxCalInputDist [Nonempty X] {ρ : X → ℝ} (hρ : IsProbDist ρ)
    (P : Matrix X Y ℝ) :
    finiteCrossEntropy ρ (maxCalInputDist P) =
      Real.log (maxCalPartition P) - condPathEntropy ρ P := by
  rw [finiteCrossEntropy_def, condPathEntropy_def]
  simp_rw [log_maxCalInputDist P]
  have h :
      -(∑ x : X, ρ x * (rowCondEntropy P x - Real.log (maxCalPartition P))) =
        (∑ x : X, ρ x) * Real.log (maxCalPartition P) -
          ∑ x : X, ρ x * rowCondEntropy P x := by
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun x _ ↦ by ring
  rw [h, hρ.sum_eq_one, one_mul]

/-- **Stochastic information as MaxCal deviation**:
$\psi(\rho \times \bm{P}) = \mathcal{H}^{\mu_{\bm{P}}}(\mathcal{G}) -
\mathcal{H}^\rho(\mathcal{G})$. -/
@[expose] def stochasticInfo (ρ : X → ℝ) (P : Matrix X Y ℝ) : ℝ :=
  pathEntropy (maxCalInputDist P) P - pathEntropy ρ P

/-- Unfolding lemma for `stochasticInfo`. -/
lemma stochasticInfo_def (ρ : X → ℝ) (P : Matrix X Y ℝ) :
    stochasticInfo ρ P = pathEntropy (maxCalInputDist P) P - pathEntropy ρ P := rfl

/-- Explicit expansion $\psi(\rho, \bm{P}) = \log \kappa(\bm{P}) - \mathcal{H}(\rho) - h(\rho)$
for any nonnegative input distribution $\rho$ and row-stochastic matrix $\bm{P}$. -/
theorem stochasticInfo_eq_log_sub [Nonempty X] {ρ : X → ℝ} {P : Matrix X Y ℝ}
    (hρ : ∀ x, 0 ≤ ρ x) (hP : IsStochasticMatrix P) :
    stochasticInfo ρ P =
      Real.log (maxCalPartition P) - finiteShannonEntropy ρ - condPathEntropy ρ P := by
  rw [stochasticInfo_def, pathEntropy_maxCalInputDist hP, pathEntropy_eq_add hρ hP]
  ring

/-- Cross-entropy difference formula $\psi(\rho, \bm{P}) = \mathcal{H}(\rho, \mu_{\bm{P}}) -
\mathcal{H}(\rho)$. -/
theorem stochasticInfo_eq_crossEntropy_sub [Nonempty X] {ρ : X → ℝ} {P : Matrix X Y ℝ}
    (hρ : IsProbDist ρ) (hP : IsStochasticMatrix P) :
    stochasticInfo ρ P =
      finiteCrossEntropy ρ (maxCalInputDist P) - finiteShannonEntropy ρ := by
  rw [stochasticInfo_eq_log_sub hρ.nonneg hP, finiteCrossEntropy_maxCalInputDist hρ P]
  ring

/-- **Information as Kullback–Leibler divergence**: for any input
probability distribution $\rho$ and row-stochastic transition matrix $\bm{P}$,
$\psi(\rho \times \bm{P}) = \mathcal{D}(\rho \parallel \mu_{\bm{P}})$. -/
theorem stochasticInfo_eq_discreteKLDiv [Nonempty X] {ρ : X → ℝ} {P : Matrix X Y ℝ}
    (hρ : IsProbDist ρ) (hP : IsStochasticMatrix P) :
    stochasticInfo ρ P = discreteKLDiv ρ (maxCalInputDist P) := by
  rw [stochasticInfo_eq_crossEntropy_sub hρ hP]
  exact finiteCrossEntropy_sub_finiteShannonEntropy hρ.nonneg
    (fun x ↦ (maxCalInputDist_pos P x).le) fun x hx ↦
      False.elim (maxCalInputDist_ne_zero P x hx)

/-- Stochastic information $\psi(\rho, \bm{P})$ is nonnegative for every input probability
distribution $\rho$ and row-stochastic matrix $\bm{P}$. -/
theorem stochasticInfo_nonneg [Nonempty X] {ρ : X → ℝ} {P : Matrix X Y ℝ}
    (hρ : IsProbDist ρ) (hP : IsStochasticMatrix P) :
    0 ≤ stochasticInfo ρ P := by
  rw [stochasticInfo_eq_discreteKLDiv hρ hP]
  exact discreteKLDiv_nonneg hρ.nonneg (isProbDist_maxCalInputDist P).nonneg
    hρ.sum_eq_one (isProbDist_maxCalInputDist P).sum_eq_one
    fun x hx ↦ False.elim (maxCalInputDist_ne_zero P x hx)

/-- **Variational maximality of the MaxCal ensemble**: for any input probability distribution
$\rho$ and row-stochastic matrix $\bm{P}$,
$\mathcal{H}^\rho(\mathcal{G}) \le \mathcal{H}^{\mu_{\bm{P}}}(\mathcal{G}) =
\log \kappa(\bm{P})$. -/
theorem pathEntropy_le_log_maxCalPartition [Nonempty X] {ρ : X → ℝ} {P : Matrix X Y ℝ}
    (hρ : IsProbDist ρ) (hP : IsStochasticMatrix P) :
    pathEntropy ρ P ≤ Real.log (maxCalPartition P) := by
  have h := stochasticInfo_nonneg hρ hP
  rw [stochasticInfo_def, pathEntropy_maxCalInputDist hP] at h
  linarith

/-- Discrete KL divergence $\mathcal{D}(p \parallel q)$ between probability distributions $p, q$
with $q > 0$ vanishes if and only if $p = q$. -/
theorem discreteKLDiv_eq_zero_iff_of_pos {p q : X → ℝ}
    (hp : IsProbDist p) (hq : IsProbDist q) (hq_pos : ∀ x, 0 < q x) :
    discreteKLDiv p q = 0 ↔ p = q := by
  refine ⟨fun h0 ↦ ?_, fun h ↦ by subst h; exact discreteKLDiv_self p⟩
  have hterm_nn : ∀ x : X, 0 ≤ p x * Real.log (p x / q x) - (p x - q x) := fun x ↦ by
    by_cases hpx : p x = 0
    · simp [hpx, (hq_pos x).le]
    · have hp_pos : 0 < p x := lt_of_le_of_ne (hp.nonneg x) (Ne.symm hpx)
      have hlog := Real.log_le_sub_one_of_pos (div_pos (hq_pos x) hp_pos)
      rw [show Real.log (q x / p x) = -Real.log (p x / q x) by rw [← inv_div, Real.log_inv]]
        at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog hp_pos.le
      have hsimp : p x * (q x / p x - 1) = q x - p x := by field_simp [hp_pos.ne']
      linarith
  have hsum_zero : ∑ x : X, (p x * Real.log (p x / q x) - (p x - q x)) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← discreteKLDiv_eq_sum, h0,
      hp.sum_eq_one, hq.sum_eq_one, sub_self, sub_zero]
  have hall := (Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦ hterm_nn x).mp hsum_zero
  ext x
  have hx := hall x (Finset.mem_univ x)
  by_cases hpx : p x = 0
  · simp [hpx] at hx
    linarith
  · have hp_pos : 0 < p x := lt_of_le_of_ne (hp.nonneg x) (Ne.symm hpx)
    have hlog_eq : Real.log (q x / p x) = q x / p x - 1 := by
      rw [show Real.log (q x / p x) = -Real.log (p x / q x) by rw [← inv_div, Real.log_inv]]
      have hdiv : p x * (q x / p x - 1) = q x - p x := by field_simp [hp_pos.ne']
      nlinarith
    have hrat : q x / p x = 1 := by
      by_contra hne
      have hsub_ne : q x / p x - 1 ≠ 0 := sub_ne_zero.mpr hne
      have hlt := Real.add_one_lt_exp hsub_ne
      have hexp : Real.exp (q x / p x - 1) = q x / p x := by
        rw [← hlog_eq, Real.exp_log (div_pos (hq_pos x) hp_pos)]
      linarith
    exact ((div_eq_one_iff_eq hp_pos.ne').mp hrat).symm

/-- Stochastic information $\psi(\rho, \bm{P})$ vanishes if and only if $\rho = \mu_{\bm{P}}$. -/
theorem stochasticInfo_eq_zero_iff [Nonempty X] {ρ : X → ℝ} {P : Matrix X Y ℝ}
    (hρ : IsProbDist ρ) (hP : IsStochasticMatrix P) :
    stochasticInfo ρ P = 0 ↔ ρ = maxCalInputDist P := by
  rw [stochasticInfo_eq_discreteKLDiv hρ hP]
  exact discreteKLDiv_eq_zero_iff_of_pos hρ (isProbDist_maxCalInputDist P)
    (maxCalInputDist_pos P)

end MaxCalEnsemble

section Perplexity

variable {X Y : Type*}

/-- Perplexity $\mathrm{Perp}(\rho) = e^{\mathcal{H}(\rho)}$ of a distribution $\rho$ on a finite
state space $X$. -/
@[expose] def perplexity [Fintype X] (ρ : X → ℝ) : ℝ :=
  Real.exp (finiteShannonEntropy ρ)

/-- Unfolding lemma for `perplexity`. -/
lemma perplexity_def [Fintype X] (ρ : X → ℝ) :
    perplexity ρ = Real.exp (finiteShannonEntropy ρ) := by rfl

/-- Perplexity is always strictly positive. -/
theorem perplexity_pos [Fintype X] (ρ : X → ℝ) : 0 < perplexity ρ :=
  Real.exp_pos _

/-- Logarithm of perplexity recovers Shannon entropy:
$\log \mathrm{Perp}(\rho) = \mathcal{H}(\rho)$. -/
@[simp, grind =]
theorem log_perplexity [Fintype X] (ρ : X → ℝ) :
    Real.log (perplexity ρ) = finiteShannonEntropy ρ :=
  Real.log_exp _

/-- Cross-perplexity $\mathrm{Perp}(\rho, \mu) = e^{\mathcal{H}(\rho, \mu)}$ of $\rho$ under model
$\mu$. -/
def crossPerplexity [Fintype X] (ρ μ : X → ℝ) : ℝ :=
  Real.exp (finiteCrossEntropy ρ μ)

/-- Unfolding lemma for `crossPerplexity`. -/
lemma crossPerplexity_def [Fintype X] (ρ μ : X → ℝ) :
    crossPerplexity ρ μ = Real.exp (finiteCrossEntropy ρ μ) := by rfl

@[simp, grind =]
theorem log_crossPerplexity [Fintype X] (ρ μ : X → ℝ) :
    Real.log (crossPerplexity ρ μ) = finiteCrossEntropy ρ μ :=
  Real.log_exp _

/-- Conditional perplexity $\mathrm{PP}(x) = \mathrm{Perp}(\bm{P}(x, \cdot)) = e^{h(x)}$ of outgoing
transitions from state $x$. -/
@[expose] def stateCondPerplexity [Fintype Y] (P : Matrix X Y ℝ) (x : X) : ℝ :=
  Real.exp (rowCondEntropy P x)

/-- Unfolding lemma for `stateCondPerplexity`. -/
lemma stateCondPerplexity_def [Fintype Y] (P : Matrix X Y ℝ) (x : X) :
    stateCondPerplexity P x = Real.exp (rowCondEntropy P x) := rfl

/-- State conditional perplexity is always strictly positive. -/
theorem stateCondPerplexity_pos [Fintype Y] (P : Matrix X Y ℝ) (x : X) :
    0 < stateCondPerplexity P x :=
  Real.exp_pos _

@[simp, grind =]
theorem log_stateCondPerplexity [Fintype Y] (P : Matrix X Y ℝ) (x : X) :
    Real.log (stateCondPerplexity P x) = rowCondEntropy P x :=
  Real.log_exp _

/-- The MaxCal partition constant equals the sum of state conditional perplexities:
$\kappa(\bm{P}) = \sum_x \mathrm{PP}(x)$. -/
theorem maxCalPartition_eq_sum_stateCondPerplexity [Fintype X] [Fintype Y]
    (P : Matrix X Y ℝ) :
    maxCalPartition P = ∑ x : X, stateCondPerplexity P x := rfl

/-- The MaxCal input marginal weights each state by its conditional perplexity:
$\mu(x) = \mathrm{PP}(x) / \kappa(\bm{P})$. -/
theorem maxCalInputDist_eq_stateCondPerplexity_div [Fintype X] [Fintype Y]
    (P : Matrix X Y ℝ) (x : X) :
    maxCalInputDist P x = stateCondPerplexity P x / maxCalPartition P := rfl

/-- Conditional perplexity $\mathrm{PP}(\rho) = e^{h(\rho)}$ of a transition network initiated by
$\rho$. -/
@[expose] def condPerplexity [Fintype X] [Fintype Y] (ρ : X → ℝ) (P : Matrix X Y ℝ) : ℝ :=
  Real.exp (condPathEntropy ρ P)

/-- Unfolding lemma for `condPerplexity`. -/
lemma condPerplexity_def [Fintype X] [Fintype Y] (ρ : X → ℝ) (P : Matrix X Y ℝ) :
    condPerplexity ρ P = Real.exp (condPathEntropy ρ P) := rfl

@[simp, grind =]
theorem log_condPerplexity [Fintype X] [Fintype Y] (ρ : X → ℝ) (P : Matrix X Y ℝ) :
    Real.log (condPerplexity ρ P) = condPathEntropy ρ P :=
  Real.log_exp _

end Perplexity

section MarkovTrajectories

variable {X : Type*}

/-- Canonical $T$-step homogeneous Markov trajectory probability distribution
$(\pi \times \bm{P}^T)(\gamma) = \pi(\gamma_0) \prod_{t=0}^{T-1} \bm{P}(\gamma_t, \gamma_{t+1})$
on $\mathrm{Fin}(T + 1) \to X$. Shared by Dynamic Bayesian Networks (`BayesianNetworks.lean`)
and Large Deviations / MaxCal trajectory ensembles (`IsingLDP.lean`). -/
@[expose] def markovPathDist (T : ℕ) (π : X → ℝ) (P : Matrix X X ℝ) (γ : Fin (T + 1) → X) : ℝ :=
  π (γ 0) * ∏ t : Fin T, P (γ t.castSucc) (γ t.succ)

/-- Unfolding lemma for `markovPathDist`. -/
lemma markovPathDist_def (T : ℕ) (π : X → ℝ) (P : Matrix X X ℝ) (γ : Fin (T + 1) → X) :
    markovPathDist T π P γ = π (γ 0) * ∏ t : Fin T, P (γ t.castSucc) (γ t.succ) := rfl

/-- Canonical splitting equivalence `(Fin (n + 1) → X) ≃ (Fin n → X) × X` peeling off the
terminal coordinate `Fin.last n`. -/
@[expose] def markovPathSplitEquiv (n : ℕ) (X : Type*) : (Fin (n + 1) → X) ≃ (Fin n → X) × X where
  toFun γ := (fun i ↦ γ i.castSucc, γ (Fin.last n))
  invFun p := Fin.lastCases p.2 p.1
  left_inv γ := by
    ext i
    refine Fin.lastCases ?_ ?_ i
    · simp
    · intro j; simp
  right_inv p := by
    ext
    · simp
    · simp

/-- One-step decomposition of `markovPathDist (T + 1)` under `markovPathSplitEquiv`. -/
theorem markovPathDist_succ_split (T : ℕ) (π : X → ℝ) (P : Matrix X X ℝ)
    (γ : Fin (T + 1) → X) (y : X) :
    markovPathDist (T + 1) π P ((markovPathSplitEquiv (T + 1) X).symm (γ, y)) =
      markovPathDist T π P γ * P (γ (Fin.last T)) y := by
  rw [markovPathDist_def, markovPathDist_def, Fin.prod_univ_castSucc]
  change π (Fin.lastCases y γ (0 : Fin (T + 1)).castSucc) *
    ((∏ i : Fin T,
      P (Fin.lastCases y γ i.castSucc.castSucc) (Fin.lastCases y γ i.castSucc.succ)) *
      P (Fin.lastCases y γ (Fin.last T).castSucc) (Fin.lastCases y γ (Fin.last T).succ)) =
    (π (γ 0) * ∏ t : Fin T, P (γ t.castSucc) (γ t.succ)) * P (γ (Fin.last T)) y
  rw [Fin.lastCases_castSucc 0, Fin.lastCases_castSucc (Fin.last T), Fin.succ_last,
    Fin.lastCases_last]
  have hinit :
      (∏ i : Fin T,
        P (Fin.lastCases y γ i.castSucc.castSucc) (Fin.lastCases y γ i.castSucc.succ)) =
      ∏ i : Fin T, P (γ i.castSucc) (γ i.succ) := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Fin.lastCases_castSucc i.castSucc, ← Fin.castSucc_succ, Fin.lastCases_castSucc i.succ]
  rw [hinit, mul_assoc]

/-- Whenever $\pi$ is a probability distribution and $\bm{P}$ is row-stochastic, the $T$-step
Markov trajectory ensemble $\pi \times \bm{P}^T$ is a probability distribution on
$\mathrm{Fin}(T + 1) \to X$. -/
theorem isProbDist_markovPathDist [Fintype X] (T : ℕ) {π : X → ℝ} {P : Matrix X X ℝ}
    (hπ : IsProbDist π) (hP : IsStochasticMatrix P) :
    IsProbDist (markovPathDist T π P) := by
  induction T with
  | zero =>
    rw [isProbDist_iff]
    refine ⟨fun γ ↦ by simp [markovPathDist_def, hπ.nonneg (γ 0)], ?_⟩
    have heq : (∑ γ : Fin 1 → X, markovPathDist 0 π P γ) = ∑ x : X, π x := by
      simpa [markovPathDist_def] using
        Equiv.sum_comp (Equiv.funUnique (Fin 1) X) π
    rw [heq, hπ.sum_eq_one]
  | succ T ih =>
    rw [isProbDist_iff]
    refine ⟨fun γ ↦ mul_nonneg (hπ.nonneg (γ 0))
      (Finset.prod_nonneg fun t _ ↦ hP.nonneg _ _), ?_⟩
    rw [← Equiv.sum_comp (markovPathSplitEquiv (T + 1) X).symm (markovPathDist (T + 1) π P),
      Fintype.sum_prod_type]
    simp_rw [markovPathDist_succ_split, ← Finset.mul_sum, hP.row_sum, mul_one]
    exact ih.sum_eq_one

/-- Stationarity preservation along a Markov trajectory: if $\rho \bm{P} = \rho$, then the
marginal expectation of any function $f$ of the terminal state $\gamma_T$ under
$\rho \times \bm{P}^T$ equals $\sum_x \rho(x) f(x)$. -/
theorem sum_markovPathDist_mul_last [Fintype X] (T : ℕ) {ρ : X → ℝ} {Q : Matrix X X ℝ}
    (hstat : outputMarginal ρ Q = ρ) (f : X → ℝ) :
    (∑ γ : Fin (T + 1) → X, markovPathDist T ρ Q γ * f (γ (Fin.last T))) =
      ∑ x : X, ρ x * f x := by
  induction T generalizing f with
  | zero =>
    simpa [markovPathDist_def, Fin.last] using
      Equiv.sum_comp (Equiv.funUnique (Fin 1) X) (fun x ↦ ρ x * f x)
  | succ T ih =>
    rw [← Equiv.sum_comp (markovPathSplitEquiv (T + 1) X).symm
      (fun γ ↦ markovPathDist (T + 1) ρ Q γ * f (γ (Fin.last (T + 1)))),
      Fintype.sum_prod_type]
    have hlast : ∀ (γ : Fin (T + 1) → X) (y : X),
        ((markovPathSplitEquiv (T + 1) X).symm (γ, y)) (Fin.last (T + 1)) = y := fun _ _ ↦ by
      simp [markovPathSplitEquiv]
    simp_rw [markovPathDist_succ_split, hlast, mul_assoc, ← Finset.mul_sum]
    rw [ih (fun x ↦ ∑ y : X, Q x y * f y)]
    simp_rw [Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [← Finset.sum_mul, ← outputMarginal_apply, hstat]

/-- Single-time marginal distribution at step `t : Fin (T + 1)` of a $T$-step trajectory
distribution `Γ : (Fin (T + 1) → X) → ℝ`. -/
def timeMarginal [Fintype X] [DecidableEq X] (T : ℕ)
    (Γ : (Fin (T + 1) → X) → ℝ) (t : Fin (T + 1)) (x : X) : ℝ :=
  ∑ γ : Fin (T + 1) → X, if γ t = x then Γ γ else 0

/-- Unfolding lemma for `timeMarginal`. -/
lemma timeMarginal_def [Fintype X] [DecidableEq X] (T : ℕ)
    (Γ : (Fin (T + 1) → X) → ℝ) (t : Fin (T + 1)) (x : X) :
    timeMarginal T Γ t x = ∑ γ : Fin (T + 1) → X, if γ t = x then Γ γ else 0 := by rfl

/-- Any single-time marginal of a probability distribution on trajectories is a probability
distribution on `X`. -/
theorem isProbDist_timeMarginal [Fintype X] [DecidableEq X] (T : ℕ)
    {Γ : (Fin (T + 1) → X) → ℝ} (hΓ : IsProbDist Γ) (t : Fin (T + 1)) :
    IsProbDist (timeMarginal T Γ t) := by
  rw [isProbDist_iff]
  refine ⟨fun x ↦ Finset.sum_nonneg fun γ _ ↦ by split_ifs <;> [exact hΓ.nonneg γ; exact le_rfl],
    ?_⟩
  simp_rw [timeMarginal_def]
  rw [Finset.sum_comm]
  have hrow : ∀ γ : Fin (T + 1) → X,
      (∑ x : X, if γ t = x then Γ γ else 0) = Γ γ := fun γ ↦ by simp
  simp_rw [hrow, hΓ.sum_eq_one]

/-- The initial-time ($t = 0$) marginal of `markovPathDist T π P` equals `π` whenever `P` is
row-stochastic. -/
theorem timeMarginal_markovPathDist_zero [Fintype X] [DecidableEq X] (T : ℕ)
    (π : X → ℝ) {P : Matrix X X ℝ} (hP : IsStochasticMatrix P) :
    timeMarginal T (markovPathDist T π P) 0 = π := by
  ext x₀
  rw [timeMarginal_def]
  induction T with
  | zero =>
    have heq : (∑ γ : Fin 1 → X, if γ 0 = x₀ then markovPathDist 0 π P γ else 0) =
        ∑ x : X, if x = x₀ then π x else 0 := by
      simpa [markovPathDist_def] using Equiv.sum_comp (Equiv.funUnique (Fin 1) X)
        (fun x ↦ if x = x₀ then π x else 0)
    rw [heq]
    simp
  | succ T ih =>
    rw [← Equiv.sum_comp (markovPathSplitEquiv (T + 1) X).symm
      (fun γ ↦ if γ 0 = x₀ then markovPathDist (T + 1) π P γ else 0), Fintype.sum_prod_type]
    have hzero : ∀ (γ : Fin (T + 1) → X) (y : X),
        ((markovPathSplitEquiv (T + 1) X).symm (γ, y)) 0 = γ 0 := fun γ y ↦ by
      change Fin.lastCases y γ (0 : Fin (T + 1)).castSucc = γ 0
      rw [Fin.lastCases_castSucc]
    simp_rw [hzero, markovPathDist_succ_split]
    have hsplit : ∀ γ : Fin (T + 1) → X,
        (∑ y : X, if γ 0 = x₀ then markovPathDist T π P γ * P (γ (Fin.last T)) y else 0) =
          if γ 0 = x₀ then markovPathDist T π P γ else 0 := fun γ ↦ by
      by_cases h0 : γ 0 = x₀
      · simp [h0, ← Finset.mul_sum, hP.row_sum]
      · simp [h0]
    simp_rw [hsplit]
    exact ih

end MarkovTrajectories

end Papers.arxiv_2605_12536

end
