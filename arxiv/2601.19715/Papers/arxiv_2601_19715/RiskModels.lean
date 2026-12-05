module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Poulami Paul, Chanchal Kundu, "Normalized
   Fractional Order Entropy-Based Decision-Making Models under Risk", arXiv:2601.19715 (v1),
   https://arxiv.org/abs/2601.19715. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_19715.Basic

/-!
# NEU-FE and NEU-FEV Risk Measures and Decision Preferences

Definitions and basic structural properties of the Normalized Expected Utility–Fractional Entropy
(NEU-FE) and Normalized Expected Utility–Fractional Entropy–Variance (NEU-FEV) risk measures,
preference orderings, optimal action existence, and reduction to expected utility maximization at
$\lambda = 0$ from Section 3 of Poulami Paul and Chanchal Kundu, "Normalized Fractional Order
Entropy-Based Decision-Making Models under Risk" (`arXiv:2601.19715v1`).

## Main declarations

- `Papers.arxiv_2601_19715.maxAbsExpectedUtility`: $\max_{A \in \mathcal{A}} |E[\vartheta(X)]|$.
- `Papers.arxiv_2601_19715.maxVariance`: $\max_{A \in \mathcal{A}} \mathrm{Var}[X]$.
- `Papers.arxiv_2601_19715.neuFERisk`: NEU-FE risk measure (Definition 3.1, Eq. (3.8)).
- `Papers.arxiv_2601_19715.neuFEVRisk`: NEU-FEV risk measure (Definition 3.2, Eq. (3.9)).
- `Papers.arxiv_2601_19715.preferAction`, `Papers.arxiv_2601_19715.indiffAction`,
  `Papers.arxiv_2601_19715.exists_min_risk`: risk-based preference order and optimal action
  selection (Definition 3.3).
- `Papers.arxiv_2601_19715.neuFERisk_zero_lt_iff`,
  `Papers.arxiv_2601_19715.neuFEVRisk_zero_lt_iff`: expected utility reduction at $\lambda = 0$.

## Source correspondence

In `document.tex` (`arXiv:2601.19715v1`):
- Definition 3.1 (`\label{def_3.1}`, Eq. (3.8), `document.tex:201-212`): `neuFERisk`,
  `neuFERisk_def`, `neuFERisk_of_ne_zero`, `neuFERisk_of_eq_zero`.
- Definition 3.2 (`\label{def_3.2}`, Eq. (3.9), `document.tex:214-222`): `neuFEVRisk`,
  `neuFEVRisk_def`, `neuFEVRisk_of_ne_zero`, `neuFEVRisk_of_maxAbsExpectedUtility_eq_zero`,
  `neuFEVRisk_of_maxVariance_eq_zero`.
- Definition 3.3 (`\label{def_3.3}`, `document.tex:226-237`): `preferAction`, `indiffAction`,
  `exists_min_risk`, `exists_optimal_neuFERisk`, `exists_optimal_neuFEVRisk`.
- Expected utility reduction at $\lambda = 0$ (`document.tex:239`): `neuFERisk_zero`,
  `neuFEVRisk_zero`, `neuFERisk_zero_lt_iff`, `neuFEVRisk_zero_lt_iff`.

## Formalization Notes

Definition 3.2 (`document.tex:217-220`) specifies the piecewise fallback when
$\max_{A \in \mathcal{A}} |E[\vartheta(X)]| = 0$, while leaving $\max_{A \in \mathcal{A}}
\mathrm{Var}[X] = 0$ unguarded; here the normalized variance ratio is explicitly set to $0$ when
$\max_{A \in \mathcal{A}} \mathrm{Var}[X] = 0$.
-/

public section

noncomputable section

namespace Papers.arxiv_2601_19715

section Normalizers

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- Maximum absolute expected utility $\max_{i \in \iota} |E[\vartheta(X(A_i, \theta))]|$ across
a finite nonempty action space `𝒜`. -/
def maxAbsExpectedUtility (𝒜 : ι → RiskyAction) (ϑ : ℝ → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i ↦ |(𝒜 i).expectedUtility ϑ|

/-- Definitional unfolding of `maxAbsExpectedUtility`. -/
lemma maxAbsExpectedUtility_def (𝒜 : ι → RiskyAction) (ϑ : ℝ → ℝ) :
    maxAbsExpectedUtility 𝒜 ϑ =
      Finset.univ.sup' Finset.univ_nonempty fun i ↦ |(𝒜 i).expectedUtility ϑ| := by rfl

/-- Each action's absolute expected utility is bounded by `maxAbsExpectedUtility`. -/
theorem abs_expectedUtility_le_maxAbsExpectedUtility (𝒜 : ι → RiskyAction) (ϑ : ℝ → ℝ)
    (i : ι) : |(𝒜 i).expectedUtility ϑ| ≤ maxAbsExpectedUtility 𝒜 ϑ :=
  Finset.le_sup' (fun j ↦ |(𝒜 j).expectedUtility ϑ|) (Finset.mem_univ i)

/-- `maxAbsExpectedUtility` is nonnegative. -/
theorem maxAbsExpectedUtility_nonneg (𝒜 : ι → RiskyAction) (ϑ : ℝ → ℝ) :
    0 ≤ maxAbsExpectedUtility 𝒜 ϑ := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  exact (abs_nonneg _).trans (abs_expectedUtility_le_maxAbsExpectedUtility 𝒜 ϑ i)

/-- Some action attains `maxAbsExpectedUtility`. -/
theorem exists_eq_maxAbsExpectedUtility (𝒜 : ι → RiskyAction) (ϑ : ℝ → ℝ) :
    ∃ i : ι, maxAbsExpectedUtility 𝒜 ϑ = |(𝒜 i).expectedUtility ϑ| := by
  obtain ⟨i, _, hi⟩ :=
    Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun j ↦ |(𝒜 j).expectedUtility ϑ|)
  exact ⟨i, hi⟩

/-- Characterization of upper bounds on `maxAbsExpectedUtility`. -/
theorem maxAbsExpectedUtility_le_iff (𝒜 : ι → RiskyAction) (ϑ : ℝ → ℝ) {M : ℝ} :
    maxAbsExpectedUtility 𝒜 ϑ ≤ M ↔ ∀ i : ι, |(𝒜 i).expectedUtility ϑ| ≤ M := by
  rw [maxAbsExpectedUtility_def, Finset.sup'_le_iff]
  simp only [Finset.mem_univ, forall_true_left]

/-- `maxAbsExpectedUtility` vanishes iff every action has zero expected utility. -/
theorem maxAbsExpectedUtility_eq_zero_iff (𝒜 : ι → RiskyAction) (ϑ : ℝ → ℝ) :
    maxAbsExpectedUtility 𝒜 ϑ = 0 ↔ ∀ i : ι, (𝒜 i).expectedUtility ϑ = 0 := by
  constructor
  · intro h i
    have hle := abs_expectedUtility_le_maxAbsExpectedUtility 𝒜 ϑ i
    rw [h] at hle
    exact abs_eq_zero.mp (le_antisymm hle (abs_nonneg _))
  · intro h
    refine le_antisymm ((maxAbsExpectedUtility_le_iff 𝒜 ϑ).mpr fun i ↦ ?_)
      (maxAbsExpectedUtility_nonneg 𝒜 ϑ)
    rw [h i, abs_zero]

/-- Explicit two-action formula for `maxAbsExpectedUtility`. -/
theorem maxAbsExpectedUtility_fin_two (𝒜 : Fin 2 → RiskyAction) (ϑ : ℝ → ℝ) :
    maxAbsExpectedUtility 𝒜 ϑ = max |(𝒜 0).expectedUtility ϑ| |(𝒜 1).expectedUtility ϑ| := by
  rw [maxAbsExpectedUtility_def]
  refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ ?_) (max_le ?_ ?_)
  · fin_cases i
    · exact le_max_left _ _
    · exact le_max_right _ _
  · exact Finset.le_sup' (fun j : Fin 2 ↦ |(𝒜 j).expectedUtility ϑ|) (Finset.mem_univ 0)
  · exact Finset.le_sup' (fun j : Fin 2 ↦ |(𝒜 j).expectedUtility ϑ|) (Finset.mem_univ 1)

/-- Maximum payoff variance $\max_{i \in \iota} \mathrm{Var}[X(A_i, \theta)]$ across a finite
nonempty action space `𝒜`. -/
def maxVariance (𝒜 : ι → RiskyAction) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i ↦ (𝒜 i).variance

/-- Definitional unfolding of `maxVariance`. -/
lemma maxVariance_def (𝒜 : ι → RiskyAction) :
    maxVariance 𝒜 = Finset.univ.sup' Finset.univ_nonempty fun i ↦ (𝒜 i).variance := by rfl

/-- Each action's variance is bounded above by `maxVariance`. -/
theorem variance_le_maxVariance (𝒜 : ι → RiskyAction) (i : ι) :
    (𝒜 i).variance ≤ maxVariance 𝒜 :=
  Finset.le_sup' (fun j ↦ (𝒜 j).variance) (Finset.mem_univ i)

/-- `maxVariance` is nonnegative. -/
theorem maxVariance_nonneg (𝒜 : ι → RiskyAction) : 0 ≤ maxVariance 𝒜 := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  exact (𝒜 i).variance_nonneg.trans (variance_le_maxVariance 𝒜 i)

/-- Some action attains `maxVariance`. -/
theorem exists_eq_maxVariance (𝒜 : ι → RiskyAction) :
    ∃ i : ι, maxVariance 𝒜 = (𝒜 i).variance := by
  obtain ⟨i, _, hi⟩ :=
    Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun j ↦ (𝒜 j).variance)
  exact ⟨i, hi⟩

/-- Characterization of upper bounds on `maxVariance`. -/
theorem maxVariance_le_iff (𝒜 : ι → RiskyAction) {V : ℝ} :
    maxVariance 𝒜 ≤ V ↔ ∀ i : ι, (𝒜 i).variance ≤ V := by
  rw [maxVariance_def, Finset.sup'_le_iff]
  simp only [Finset.mem_univ, forall_true_left]

/-- `maxVariance` vanishes iff every action has zero payoff variance. -/
theorem maxVariance_eq_zero_iff (𝒜 : ι → RiskyAction) :
    maxVariance 𝒜 = 0 ↔ ∀ i : ι, (𝒜 i).variance = 0 := by
  constructor
  · intro h i
    have hle := variance_le_maxVariance 𝒜 i
    rw [h] at hle
    exact le_antisymm hle (𝒜 i).variance_nonneg
  · intro h
    refine le_antisymm ((maxVariance_le_iff 𝒜).mpr fun i ↦ (h i).le)
      (maxVariance_nonneg 𝒜)

/-- Explicit two-action formula for `maxVariance`. -/
theorem maxVariance_fin_two (𝒜 : Fin 2 → RiskyAction) :
    maxVariance 𝒜 = max (𝒜 0).variance (𝒜 1).variance := by
  rw [maxVariance_def]
  refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ ?_) (max_le ?_ ?_)
  · fin_cases i
    · exact le_max_left _ _
    · exact le_max_right _ _
  · exact Finset.le_sup' (fun j : Fin 2 ↦ (𝒜 j).variance) (Finset.mem_univ 0)
  · exact Finset.le_sup' (fun j : Fin 2 ↦ (𝒜 j).variance) (Finset.mem_univ 1)

end Normalizers

section RiskMeasures

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- Normalized expected utility–fractional entropy (NEU-FE) risk measure
$R(A_i) = \lambda NS_q(A_i) - (1 - \lambda) E[\vartheta(A_i)] / \max_j |E[\vartheta(A_j)]|$
(with fallback $\lambda NS_q(A_i)$ when the denominator vanishes), Definition 3.1 (Eq. (3.8)). -/
def neuFERisk (𝒜 : ι → RiskyAction) (ϑ : ℝ → ℝ) (q lam : ℝ) (i : ι) : ℝ :=
  let M := maxAbsExpectedUtility 𝒜 ϑ
  if M = 0 then
    lam * (𝒜 i).normalizedEntropy q
  else
    lam * (𝒜 i).normalizedEntropy q - (1 - lam) * ((𝒜 i).expectedUtility ϑ / M)

/-- Definitional unfolding of `neuFERisk`. -/
lemma neuFERisk_def (𝒜 : ι → RiskyAction) (ϑ : ℝ → ℝ) (q lam : ℝ) (i : ι) :
    neuFERisk 𝒜 ϑ q lam i =
      let M := maxAbsExpectedUtility 𝒜 ϑ
      if M = 0 then
        lam * (𝒜 i).normalizedEntropy q
      else
        lam * (𝒜 i).normalizedEntropy q - (1 - lam) * ((𝒜 i).expectedUtility ϑ / M) := by rfl

/-- Evaluation of `neuFERisk` when $\max_{j} |E[\vartheta(A_j)]| \neq 0$. -/
theorem neuFERisk_of_ne_zero (𝒜 : ι → RiskyAction) (ϑ : ℝ → ℝ) (q lam : ℝ) (i : ι)
    (hM : maxAbsExpectedUtility 𝒜 ϑ ≠ 0) :
    neuFERisk 𝒜 ϑ q lam i =
      lam * (𝒜 i).normalizedEntropy q -
        (1 - lam) * ((𝒜 i).expectedUtility ϑ / maxAbsExpectedUtility 𝒜 ϑ) := by
  rw [neuFERisk_def]
  simp [hM]

/-- Evaluation of `neuFERisk` when $\max_{j} |E[\vartheta(A_j)]| = 0$. -/
theorem neuFERisk_of_eq_zero (𝒜 : ι → RiskyAction) (ϑ : ℝ → ℝ) (q lam : ℝ) (i : ι)
    (hM : maxAbsExpectedUtility 𝒜 ϑ = 0) :
    neuFERisk 𝒜 ϑ q lam i = lam * (𝒜 i).normalizedEntropy q := by
  rw [neuFERisk_def]
  simp [hM]

/-- Algebraic form of `neuFERisk` valid for both zero and nonzero utility normalizers. -/
theorem neuFERisk_eq (𝒜 : ι → RiskyAction) (ϑ : ℝ → ℝ) (q lam : ℝ) (i : ι) :
    neuFERisk 𝒜 ϑ q lam i =
      lam * (𝒜 i).normalizedEntropy q -
        (1 - lam) * ((𝒜 i).expectedUtility ϑ / maxAbsExpectedUtility 𝒜 ϑ) := by
  by_cases hM : maxAbsExpectedUtility 𝒜 ϑ = 0
  · rw [neuFERisk_of_eq_zero 𝒜 ϑ q lam i hM, hM, div_zero, mul_zero, sub_zero]
  · exact neuFERisk_of_ne_zero 𝒜 ϑ q lam i hM

/-- Normalized expected utility–fractional entropy–variance (NEU-FEV) risk measure
$R(A_i) = \frac{\lambda}{2}[NS_q(A_i) + \mathrm{Var}(A_i)/\max_j \mathrm{Var}(A_j)] -
(1 - \lambda) E[\vartheta(A_i)] / \max_j |E[\vartheta(A_j)]|$
(setting a vanishing variance or utility normalizer ratio to $0$), Definition 3.2 (Eq. (3.9)). -/
def neuFEVRisk (𝒜 : ι → RiskyAction) (ϑ : ℝ → ℝ) (q lam : ℝ) (i : ι) : ℝ :=
  let M := maxAbsExpectedUtility 𝒜 ϑ
  let V := maxVariance 𝒜
  let varTerm := if V = 0 then 0 else (𝒜 i).variance / V
  let entVar := (lam / 2) * ((𝒜 i).normalizedEntropy q + varTerm)
  if M = 0 then
    entVar
  else
    entVar - (1 - lam) * ((𝒜 i).expectedUtility ϑ / M)

/-- Definitional unfolding of `neuFEVRisk`. -/
lemma neuFEVRisk_def (𝒜 : ι → RiskyAction) (ϑ : ℝ → ℝ) (q lam : ℝ) (i : ι) :
    neuFEVRisk 𝒜 ϑ q lam i =
      let M := maxAbsExpectedUtility 𝒜 ϑ
      let V := maxVariance 𝒜
      let varTerm := if V = 0 then 0 else (𝒜 i).variance / V
      let entVar := (lam / 2) * ((𝒜 i).normalizedEntropy q + varTerm)
      if M = 0 then
        entVar
      else
        entVar - (1 - lam) * ((𝒜 i).expectedUtility ϑ / M) := by rfl

/-- Evaluation of `neuFEVRisk` when both $\max_j |E[\vartheta(A_j)]| \neq 0$ and
$\max_j \mathrm{Var}(A_j) \neq 0$. -/
theorem neuFEVRisk_of_ne_zero (𝒜 : ι → RiskyAction) (ϑ : ℝ → ℝ) (q lam : ℝ) (i : ι)
    (hM : maxAbsExpectedUtility 𝒜 ϑ ≠ 0) (hV : maxVariance 𝒜 ≠ 0) :
    neuFEVRisk 𝒜 ϑ q lam i =
      (lam / 2) * ((𝒜 i).normalizedEntropy q + (𝒜 i).variance / maxVariance 𝒜) -
        (1 - lam) * ((𝒜 i).expectedUtility ϑ / maxAbsExpectedUtility 𝒜 ϑ) := by
  rw [neuFEVRisk_def]
  simp [hV, hM]

/-- Evaluation of `neuFEVRisk` when $\max_j |E[\vartheta(A_j)]| = 0$. -/
theorem neuFEVRisk_of_maxAbsExpectedUtility_eq_zero (𝒜 : ι → RiskyAction) (ϑ : ℝ → ℝ)
    (q lam : ℝ) (i : ι) (hM : maxAbsExpectedUtility 𝒜 ϑ = 0) :
    neuFEVRisk 𝒜 ϑ q lam i =
      (lam / 2) * ((𝒜 i).normalizedEntropy q +
        if maxVariance 𝒜 = 0 then 0 else (𝒜 i).variance / maxVariance 𝒜) := by
  rw [neuFEVRisk_def]
  simp [hM]

/-- Evaluation of `neuFEVRisk` when $\max_j \mathrm{Var}(A_j) = 0$. -/
theorem neuFEVRisk_of_maxVariance_eq_zero (𝒜 : ι → RiskyAction) (ϑ : ℝ → ℝ) (q lam : ℝ)
    (i : ι) (hV : maxVariance 𝒜 = 0) :
    neuFEVRisk 𝒜 ϑ q lam i =
      (lam / 2) * (𝒜 i).normalizedEntropy q -
        (if maxAbsExpectedUtility 𝒜 ϑ = 0 then 0
          else (1 - lam) * ((𝒜 i).expectedUtility ϑ / maxAbsExpectedUtility 𝒜 ϑ)) := by
  rw [neuFEVRisk_def]
  by_cases hM : maxAbsExpectedUtility 𝒜 ϑ = 0
  · simp [hV, hM]
  · simp [hV, hM]

/-- Algebraic form of `neuFEVRisk` valid for all normalizer values. -/
theorem neuFEVRisk_eq (𝒜 : ι → RiskyAction) (ϑ : ℝ → ℝ) (q lam : ℝ) (i : ι) :
    neuFEVRisk 𝒜 ϑ q lam i =
      (lam / 2) * ((𝒜 i).normalizedEntropy q + (𝒜 i).variance / maxVariance 𝒜) -
        (1 - lam) * ((𝒜 i).expectedUtility ϑ / maxAbsExpectedUtility 𝒜 ϑ) := by
  rw [neuFEVRisk_def]
  dsimp only
  by_cases hV : maxVariance 𝒜 = 0 <;> by_cases hM : maxAbsExpectedUtility 𝒜 ϑ = 0 <;>
    simp [hV, hM]

/-- Bound `neuFERisk` in $[-(1 - \lambda), 1]$ for $q \ge 0$ and $\lambda \in [0, 1]$. -/
theorem neuFERisk_bounds (𝒜 : ι → RiskyAction) (ϑ : ℝ → ℝ) {q lam : ℝ}
    (hq : 0 ≤ q) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) (i : ι) :
    -(1 - lam) ≤ neuFERisk 𝒜 ϑ q lam i ∧ neuFERisk 𝒜 ϑ q lam i ≤ 1 := by
  rw [neuFERisk_eq]
  have hent0 : 0 ≤ (𝒜 i).normalizedEntropy q := (𝒜 i).normalizedEntropy_nonneg hq
  have hent1 : (𝒜 i).normalizedEntropy q ≤ 1 := (𝒜 i).normalizedEntropy_le_one hq
  have hrat : |(𝒜 i).expectedUtility ϑ / maxAbsExpectedUtility 𝒜 ϑ| ≤ 1 := by
    by_cases hM : maxAbsExpectedUtility 𝒜 ϑ = 0
    · simp [hM]
    · have hMpos : 0 < maxAbsExpectedUtility 𝒜 ϑ :=
        lt_of_le_of_ne (maxAbsExpectedUtility_nonneg 𝒜 ϑ) (Ne.symm hM)
      rw [abs_div, abs_of_pos hMpos]
      exact (div_le_one hMpos).mpr (abs_expectedUtility_le_maxAbsExpectedUtility 𝒜 ϑ i)
  have hrat_bounds := abs_le.mp hrat
  have h1lam : 0 ≤ 1 - lam := sub_nonneg.mpr hlam1
  constructor <;> nlinarith

/-- Bound `neuFEVRisk` in $[-(1 - \lambda), 1]$ for $q \ge 0$ and $\lambda \in [0, 1]$. -/
theorem neuFEVRisk_bounds (𝒜 : ι → RiskyAction) (ϑ : ℝ → ℝ) {q lam : ℝ}
    (hq : 0 ≤ q) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) (i : ι) :
    -(1 - lam) ≤ neuFEVRisk 𝒜 ϑ q lam i ∧ neuFEVRisk 𝒜 ϑ q lam i ≤ 1 := by
  rw [neuFEVRisk_eq]
  have hent0 : 0 ≤ (𝒜 i).normalizedEntropy q := (𝒜 i).normalizedEntropy_nonneg hq
  have hent1 : (𝒜 i).normalizedEntropy q ≤ 1 := (𝒜 i).normalizedEntropy_le_one hq
  have hvar0 : 0 ≤ (𝒜 i).variance / maxVariance 𝒜 :=
    div_nonneg (𝒜 i).variance_nonneg (maxVariance_nonneg 𝒜)
  have hvar1 : (𝒜 i).variance / maxVariance 𝒜 ≤ 1 := by
    by_cases hV : maxVariance 𝒜 = 0
    · simp [hV]
    · have hVpos : 0 < maxVariance 𝒜 := lt_of_le_of_ne (maxVariance_nonneg 𝒜) (Ne.symm hV)
      exact (div_le_one hVpos).mpr (variance_le_maxVariance 𝒜 i)
  have hrat : |(𝒜 i).expectedUtility ϑ / maxAbsExpectedUtility 𝒜 ϑ| ≤ 1 := by
    by_cases hM : maxAbsExpectedUtility 𝒜 ϑ = 0
    · simp [hM]
    · have hMpos : 0 < maxAbsExpectedUtility 𝒜 ϑ :=
        lt_of_le_of_ne (maxAbsExpectedUtility_nonneg 𝒜 ϑ) (Ne.symm hM)
      rw [abs_div, abs_of_pos hMpos]
      exact (div_le_one hMpos).mpr (abs_expectedUtility_le_maxAbsExpectedUtility 𝒜 ϑ i)
  have hrat_bounds := abs_le.mp hrat
  have h1lam : 0 ≤ 1 - lam := sub_nonneg.mpr hlam1
  constructor <;> nlinarith

end RiskMeasures

section DecisionPreferences

variable {ι : Type*}

/-- Action `i₁` is strictly preferred over action `i₂` under risk measure `R` when
$R(A_{i_1}) < R(A_{i_2})$ (Definition 3.3, part 1(i)–(ii)). -/
def preferAction (R : ι → ℝ) (i₁ i₂ : ι) : Prop :=
  R i₁ < R i₂

/-- Actions `i₁` and `i₂` are indifferent under risk measure `R` when $R(A_{i_1}) = R(A_{i_2})$
(Definition 3.3, part 1(iii)). -/
def indiffAction (R : ι → ℝ) (i₁ i₂ : ι) : Prop :=
  R i₁ = R i₂

/-- Definitional equivalence for `preferAction`. -/
@[simp, grind =]
lemma preferAction_iff (R : ι → ℝ) (i₁ i₂ : ι) :
    preferAction R i₁ i₂ ↔ R i₁ < R i₂ := Iff.rfl

/-- Definitional equivalence for `indiffAction`. -/
@[simp, grind =]
lemma indiffAction_iff (R : ι → ℝ) (i₁ i₂ : ι) :
    indiffAction R i₁ i₂ ↔ R i₁ = R i₂ := Iff.rfl

/-- Trichotomy of the risk-based decision preference (Definition 3.3, part 1). -/
theorem preferAction_trichotomy (R : ι → ℝ) (i₁ i₂ : ι) :
    preferAction R i₁ i₂ ∨ preferAction R i₂ i₁ ∨ indiffAction R i₁ i₂ := by
  simp only [preferAction_iff, indiffAction_iff]
  rcases lt_trichotomy (R i₁) (R i₂) with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inr h)
  · exact Or.inr (Or.inl h)

/-- Strict preference `preferAction R` is irreflexive. -/
theorem preferAction_irrefl (R : ι → ℝ) (i : ι) : ¬ preferAction R i i :=
  lt_irrefl (R i)

/-- Strict preference `preferAction R` is transitive. -/
theorem preferAction_trans (R : ι → ℝ) {i₁ i₂ i₃ : ι}
    (h₁ : preferAction R i₁ i₂) (h₂ : preferAction R i₂ i₃) :
    preferAction R i₁ i₃ :=
  lt_trans h₁ h₂

/-- Strict preference `preferAction R` is asymmetric. -/
theorem preferAction_asymm (R : ι → ℝ) {i₁ i₂ : ι} (h : preferAction R i₁ i₂) :
    ¬ preferAction R i₂ i₁ :=
  lt_asymm h

/-- Every finite nonempty action set has an optimal (minimum-risk) action
$R(A_{i_0}) = \min_j R(A_j)$ (Definition 3.3, part 2). -/
theorem exists_min_risk [Fintype ι] [Nonempty ι] (R : ι → ℝ) :
    ∃ i₀ : ι, R i₀ = Finset.univ.inf' Finset.univ_nonempty R ∧ ∀ i : ι, R i₀ ≤ R i := by
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty R
  refine ⟨i₀, hi₀.symm, fun i ↦ ?_⟩
  rw [← hi₀]
  exact Finset.inf'_le R (Finset.mem_univ i)

/-- Existence of an optimal action under the NEU-FE risk measure (Definition 3.3, part 2). -/
theorem exists_optimal_neuFERisk [Fintype ι] [Nonempty ι]
    (𝒜 : ι → RiskyAction) (ϑ : ℝ → ℝ) (q lam : ℝ) :
    ∃ i₀ : ι, ∀ i : ι, neuFERisk 𝒜 ϑ q lam i₀ ≤ neuFERisk 𝒜 ϑ q lam i := by
  obtain ⟨i₀, _, hi₀⟩ := exists_min_risk (neuFERisk 𝒜 ϑ q lam)
  exact ⟨i₀, hi₀⟩

/-- Existence of an optimal action under the NEU-FEV risk measure (Definition 3.3, part 2). -/
theorem exists_optimal_neuFEVRisk [Fintype ι] [Nonempty ι]
    (𝒜 : ι → RiskyAction) (ϑ : ℝ → ℝ) (q lam : ℝ) :
    ∃ i₀ : ι, ∀ i : ι, neuFEVRisk 𝒜 ϑ q lam i₀ ≤ neuFEVRisk 𝒜 ϑ q lam i := by
  obtain ⟨i₀, _, hi₀⟩ := exists_min_risk (neuFEVRisk 𝒜 ϑ q lam)
  exact ⟨i₀, hi₀⟩

end DecisionPreferences

section TradeoffBoundary

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- At $\lambda = 0$, the NEU-FE risk reduces to
$-E[\vartheta(A_i)] / \max_j |E[\vartheta(A_j)]|$. -/
@[simp, grind =]
theorem neuFERisk_zero (𝒜 : ι → RiskyAction) (ϑ : ℝ → ℝ) (q : ℝ) (i : ι) :
    neuFERisk 𝒜 ϑ q 0 i =
      -((𝒜 i).expectedUtility ϑ / maxAbsExpectedUtility 𝒜 ϑ) := by
  rw [neuFERisk_eq]
  ring

/-- At $\lambda = 0$, the NEU-FEV risk reduces to
$-E[\vartheta(A_i)] / \max_j |E[\vartheta(A_j)]|$. -/
@[simp, grind =]
theorem neuFEVRisk_zero (𝒜 : ι → RiskyAction) (ϑ : ℝ → ℝ) (q : ℝ) (i : ι) :
    neuFEVRisk 𝒜 ϑ q 0 i =
      -((𝒜 i).expectedUtility ϑ / maxAbsExpectedUtility 𝒜 ϑ) := by
  rw [neuFEVRisk_eq]
  ring

/-- At $\lambda = 1$, the NEU-FE risk reduces to the normalized fractional entropy
$NS_q(A_i)$. -/
@[simp, grind =]
theorem neuFERisk_one (𝒜 : ι → RiskyAction) (ϑ : ℝ → ℝ) (q : ℝ) (i : ι) :
    neuFERisk 𝒜 ϑ q 1 i = (𝒜 i).normalizedEntropy q := by
  rw [neuFERisk_eq]
  ring

/-- At $\lambda = 1$, the NEU-FEV risk reduces to
$\frac{1}{2}[NS_q(A_i) + \mathrm{Var}(A_i) / \max_j \mathrm{Var}(A_j)]$. -/
@[simp, grind =]
theorem neuFEVRisk_one (𝒜 : ι → RiskyAction) (ϑ : ℝ → ℝ) (q : ℝ) (i : ι) :
    neuFEVRisk 𝒜 ϑ q 1 i =
      (1 / 2 : ℝ) * ((𝒜 i).normalizedEntropy q + (𝒜 i).variance / maxVariance 𝒜) := by
  rw [neuFEVRisk_eq]
  ring

/-- At $\lambda = 0$, NEU-FE preference agrees with expected utility maximization
(`document.tex:239`). -/
theorem neuFERisk_zero_lt_iff (𝒜 : ι → RiskyAction) (ϑ : ℝ → ℝ) (q : ℝ) (i₁ i₂ : ι) :
    neuFERisk 𝒜 ϑ q 0 i₁ < neuFERisk 𝒜 ϑ q 0 i₂ ↔
      (𝒜 i₂).expectedUtility ϑ < (𝒜 i₁).expectedUtility ϑ := by
  rw [neuFERisk_zero, neuFERisk_zero]
  by_cases hM : maxAbsExpectedUtility 𝒜 ϑ = 0
  · have hzero := (maxAbsExpectedUtility_eq_zero_iff 𝒜 ϑ).mp hM
    simp [hzero i₁, hzero i₂]
  · have hMpos : 0 < maxAbsExpectedUtility 𝒜 ϑ :=
      lt_of_le_of_ne (maxAbsExpectedUtility_nonneg 𝒜 ϑ) (Ne.symm hM)
    rw [neg_lt_neg_iff, div_lt_div_iff_of_pos_right hMpos]

/-- At $\lambda = 0$, NEU-FEV preference agrees with expected utility maximization
(`document.tex:239`). -/
theorem neuFEVRisk_zero_lt_iff (𝒜 : ι → RiskyAction) (ϑ : ℝ → ℝ) (q : ℝ) (i₁ i₂ : ι) :
    neuFEVRisk 𝒜 ϑ q 0 i₁ < neuFEVRisk 𝒜 ϑ q 0 i₂ ↔
      (𝒜 i₂).expectedUtility ϑ < (𝒜 i₁).expectedUtility ϑ := by
  rw [neuFEVRisk_zero, neuFEVRisk_zero]
  by_cases hM : maxAbsExpectedUtility 𝒜 ϑ = 0
  · have hzero := (maxAbsExpectedUtility_eq_zero_iff 𝒜 ϑ).mp hM
    simp [hzero i₁, hzero i₂]
  · have hMpos : 0 < maxAbsExpectedUtility 𝒜 ϑ :=
      lt_of_le_of_ne (maxAbsExpectedUtility_nonneg 𝒜 ϑ) (Ne.symm hM)
    rw [neg_lt_neg_iff, div_lt_div_iff_of_pos_right hMpos]

end TradeoffBoundary

end Papers.arxiv_2601_19715
