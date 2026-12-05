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

public import PaperLib.InformationTheory.Entropy.FractionalUbriaco
public import Mathlib.Probability.Moments.Variance

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Normalized Fractional Entropy and Finite-State Risky Actions

Foundational definitions and properties from Sections 1–3 of Poulami Paul and Chanchal Kundu,
"Normalized Fractional Order Entropy-Based Decision-Making Models under Risk"
(`arXiv:2601.19715v1`).

## Main declarations

- `Papers.arxiv_2601_19715.normalizedShannonEntropy`: normalized Shannon entropy $NS(p)$
  (Section 1, Eq. (1.2)).
- `Papers.arxiv_2601_19715.normalizedUbriacoEntropy`: normalized fractional Ubriaco entropy
  $NS_q(p) = S_q(p) / (|X|\, q^q e^{-q})$ with bounds $0 \le NS_q(p) \le 1$ (Section 2, Eq. (2.5)).
- `Papers.arxiv_2601_19715.RiskyAction`: finite-state action $A = (x_1, p_1; \dots; x_m, p_m)$
  with `expectedPayoff`, `expectedUtility`, `variance`, `normalizedEntropy`, bridges to
  `PMF.toMeasure` integrals and `ProbabilityTheory.variance`, affine action transforms `shift`
  and `scale`, and the zero-entropy implies zero-variance lemma (`0 < q`).

## Source correspondence

In `document.tex` (`arXiv:2601.19715v1`):
- Eq. (1.2) (`document.tex:69-74`): `normalizedShannonEntropy`,
  `normalizedShannonEntropy_nonneg`, `normalizedShannonEntropy_le_one`.
- Eq. (1.1) (`document.tex:59-66`): `RiskyAction`.
- Eq. (2.5) (`document.tex:111-114`): `normalizedUbriacoEntropy`,
  `normalizedUbriacoEntropy_nonneg`, `normalizedUbriacoEntropy_le_one`,
  `normalizedUbriacoEntropy_one`, `normalizedUbriacoEntropy_zero_order`.
- `document.tex:254`: `RiskyAction.variance_eq_zero_of_normalizedEntropy_eq_zero`.
- `document.tex:268-287`: `RiskyAction.normalizedEntropy_shift`,
  `RiskyAction.normalizedEntropy_scale`, `RiskyAction.variance_shift`,
  `RiskyAction.variance_scale`, `RiskyAction.expectedUtility_shift_gt`,
  `RiskyAction.expectedUtility_scale_gt`.
-/

public section

noncomputable section

namespace Papers.arxiv_2601_19715

open scoped BigOperators ENNReal NNReal
open InformationTheory MeasureTheory

section NormalizedEntropies

variable {X Y : Type*}

/-- Normalized Shannon entropy $NS(p)$ of a finite probability mass function `p : PMF X`,
defined as $S(p)/\log |X|$ for $|X| > 1$ and $0$ for $|X| \le 1$ (Section 1, Eq. (1.2)). -/
def normalizedShannonEntropy [Fintype X] (p : PMF X) : ℝ :=
  if 1 < Fintype.card X then
    pmfShannonEntropyReal p / Real.log (Fintype.card X)
  else
    0

/-- Definitional unfolding of `normalizedShannonEntropy`. -/
lemma normalizedShannonEntropy_def [Fintype X] (p : PMF X) :
    normalizedShannonEntropy p =
      if 1 < Fintype.card X then
        pmfShannonEntropyReal p / Real.log (Fintype.card X)
      else 0 := by rfl

/-- When $|X| \le 1$, the normalized Shannon entropy vanishes. -/
lemma normalizedShannonEntropy_eq_zero_of_card_le_one [Fintype X] (h : Fintype.card X ≤ 1)
    (p : PMF X) : normalizedShannonEntropy p = 0 := by
  rw [normalizedShannonEntropy_def, ite_eq_right_iff]
  intro hlt
  omega

/-- Normalized Shannon entropy is nonnegative. -/
theorem normalizedShannonEntropy_nonneg [Fintype X] (p : PMF X) :
    0 ≤ normalizedShannonEntropy p := by
  rw [normalizedShannonEntropy_def]
  split_ifs with h
  · have hlog : 0 < Real.log (Fintype.card X) := by
      apply Real.log_pos
      exact_mod_cast h
    exact div_nonneg (pmfShannonEntropyReal_nonneg p) hlog.le
  · exact le_rfl

/-- Normalized Shannon entropy is bounded above by $1$. -/
theorem normalizedShannonEntropy_le_one [Fintype X] (p : PMF X) :
    normalizedShannonEntropy p ≤ 1 := by
  rw [normalizedShannonEntropy_def]
  split_ifs with h
  · have hlog : 0 < Real.log (Fintype.card X) := by
      apply Real.log_pos
      exact_mod_cast h
    exact (div_le_one hlog).mpr (pmfShannonEntropyReal_le_log_card p)
  · norm_num

/-- Ubriaco fractional order information gain $I_q(p(x)) = (-\log p(x))^q$
(Section 2, Eq. (2.3)). -/
public abbrev ubriacoInfoGain : ℝ → ℝ → ℝ :=
  InformationTheory.ubriacoInfoGain

/-- Normalized fractional Ubriaco entropy
$NS_q(p) = S_q(p) / (|X|\, q^q e^{-q})$ of a finite probability mass function `p : PMF X`
(Section 2, Eq. (2.5)). -/
def normalizedUbriacoEntropy [Fintype X] (q : ℝ) (p : PMF X) : ℝ :=
  pmfUbriacoEntropy q p / ((Fintype.card X : ℝ) * (q ^ q * Real.exp (-q)))

/-- Definitional unfolding of `normalizedUbriacoEntropy`. -/
lemma normalizedUbriacoEntropy_def [Fintype X] (q : ℝ) (p : PMF X) :
    normalizedUbriacoEntropy q p =
      pmfUbriacoEntropy q p / ((Fintype.card X : ℝ) * (q ^ q * Real.exp (-q))) := by rfl

private lemma normDenom_pos [Fintype X] (p : PMF X) {q : ℝ} (hq : 0 ≤ q) :
    0 < (Fintype.card X : ℝ) * (q ^ q * Real.exp (-q)) := by
  obtain ⟨x, _⟩ := p.support_nonempty
  have hcard : (0 : ℝ) < Fintype.card X := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨x⟩)
  have hqq : 0 < q ^ q := by
    rcases eq_or_lt_of_le hq with rfl | hq_pos
    · simp
    · exact Real.rpow_pos_of_pos hq_pos q
  exact mul_pos hcard (mul_pos hqq (Real.exp_pos (-q)))

/-- Normalized fractional Ubriaco entropy is nonnegative for every $q \ge 0$. -/
theorem normalizedUbriacoEntropy_nonneg [Fintype X] {q : ℝ} (hq : 0 ≤ q) (p : PMF X) :
    0 ≤ normalizedUbriacoEntropy q p := by
  rw [normalizedUbriacoEntropy_def]
  exact div_nonneg (pmfUbriacoEntropy_nonneg q p) (normDenom_pos p hq).le

/-- Normalized fractional Ubriaco entropy lies in $[0, 1]$ for all $q \ge 0$ (Eq. (2.5)). -/
theorem normalizedUbriacoEntropy_le_one [Fintype X] {q : ℝ} (hq : 0 ≤ q) (p : PMF X) :
    normalizedUbriacoEntropy q p ≤ 1 := by
  rw [normalizedUbriacoEntropy_def]
  exact (div_le_one (normDenom_pos p hq)).mpr (pmfUbriacoEntropy_le_card_mul hq p)

/-- At $q = 1$, normalized fractional Ubriaco entropy equals $S(p) / (|X| e^{-1})$. -/
@[simp, grind =]
theorem normalizedUbriacoEntropy_one [Fintype X] (p : PMF X) :
    normalizedUbriacoEntropy 1 p =
      pmfShannonEntropyReal p / ((Fintype.card X : ℝ) * Real.exp (-1)) := by
  simp [normalizedUbriacoEntropy_def]

/-- At $q = 0$, normalized fractional Ubriaco entropy equals $|X|^{-1}$. -/
@[simp, grind =]
theorem normalizedUbriacoEntropy_zero_order [Fintype X] (p : PMF X) :
    normalizedUbriacoEntropy 0 p = (Fintype.card X : ℝ)⁻¹ := by
  simp [normalizedUbriacoEntropy_def]

/-- For $q > 0$, normalized fractional Ubriaco entropy vanishes on every Dirac point mass. -/
@[simp, grind =]
theorem normalizedUbriacoEntropy_pure [Fintype X] {q : ℝ} (hq : 0 < q) (a : X) :
    normalizedUbriacoEntropy q (PMF.pure a) = 0 := by
  simp [normalizedUbriacoEntropy_def, pmfUbriacoEntropy_pure hq]

/-- For $q > 0$, `normalizedUbriacoEntropy q p = 0` iff `p` is a Dirac point mass. -/
theorem normalizedUbriacoEntropy_eq_zero_iff [Fintype X] {q : ℝ} (hq : 0 < q) (p : PMF X) :
    normalizedUbriacoEntropy q p = 0 ↔ ∃ a : X, p = PMF.pure a := by
  rw [normalizedUbriacoEntropy_def, div_eq_zero_iff]
  have hden := (normDenom_pos p hq.le).ne'
  simp [hden, pmfUbriacoEntropy_eq_zero_iff hq]

/-- Normalized fractional Ubriaco entropy is invariant under pushforward by an equivalence. -/
theorem normalizedUbriacoEntropy_map_equiv [Fintype X] [Fintype Y] (q : ℝ) (p : PMF X)
    (e : X ≃ Y) :
    normalizedUbriacoEntropy q (p.map e) = normalizedUbriacoEntropy q p := by
  rw [normalizedUbriacoEntropy_def, normalizedUbriacoEntropy_def,
    pmfUbriacoEntropy_map_equiv q p e, Fintype.card_congr e]

end NormalizedEntropies

section RiskyActionDef

/-- A finite-state risky action $A = (x_1, p_1; \dots; x_m, p_m)$ with $m \ge 1$ states of
nature, real payoffs `payoff`, and probability mass function `dist : PMF (Fin numStates)`. -/
structure RiskyAction where
  /-- Number of states of nature ($m \ge 1$). -/
  numStates : ℕ
  /-- Positivity of the number of states of nature. -/
  numStates_pos : 0 < numStates
  /-- Payoff vector $x_j = X(A, \theta_j)$ across states $j \in \mathrm{Fin}\, m$. -/
  payoff : Fin numStates → ℝ
  /-- Probability mass function $p_j = P(X = x_j)$ on the states of nature. -/
  dist : PMF (Fin numStates)

/-- Construct a `RiskyAction` from an arbitrary finite nonempty state space `Ω`. -/
def RiskyAction.ofFinite {Ω : Type*} [Fintype Ω] [Nonempty Ω] (payoff : Ω → ℝ)
    (dist : PMF Ω) : RiskyAction where
  numStates := Fintype.card Ω
  numStates_pos := Fintype.card_pos
  payoff := payoff ∘ (Fintype.equivFin Ω).symm
  dist := dist.map (Fintype.equivFin Ω)

/-- Add a constant $c \in \mathbb{R}$ to all payoff outcomes of an action, keeping the
probability distribution fixed. -/
@[expose] def RiskyAction.shift (A : RiskyAction) (c : ℝ) : RiskyAction where
  numStates := A.numStates
  numStates_pos := A.numStates_pos
  payoff := fun j ↦ A.payoff j + c
  dist := A.dist

/-- Scale all payoff outcomes of an action by $k \in \mathbb{R}$, keeping the probability
distribution fixed. -/
@[expose] def RiskyAction.scale (A : RiskyAction) (k : ℝ) : RiskyAction where
  numStates := A.numStates
  numStates_pos := A.numStates_pos
  payoff := fun j ↦ k * A.payoff j
  dist := A.dist

/-- Expected payoff $E[X(A, \theta)] = \sum_j p_j x_j$. -/
def RiskyAction.expectedPayoff (A : RiskyAction) : ℝ :=
  ∑ j : Fin A.numStates, (A.dist j).toReal * A.payoff j

lemma RiskyAction.expectedPayoff_def (A : RiskyAction) :
    A.expectedPayoff = ∑ j : Fin A.numStates, (A.dist j).toReal * A.payoff j := by rfl

/-- Expected utility $E[\vartheta(X(A, \theta))] = \sum_j p_j \vartheta(x_j)$. -/
def RiskyAction.expectedUtility (A : RiskyAction) (ϑ : ℝ → ℝ) : ℝ :=
  ∑ j : Fin A.numStates, (A.dist j).toReal * ϑ (A.payoff j)

lemma RiskyAction.expectedUtility_def (A : RiskyAction) (ϑ : ℝ → ℝ) :
    A.expectedUtility ϑ = ∑ j : Fin A.numStates, (A.dist j).toReal * ϑ (A.payoff j) := by rfl

/-- Payoff variance $\mathrm{Var}[X(A, \theta)] = \sum_j p_j (x_j - E[X])^2$. -/
def RiskyAction.variance (A : RiskyAction) : ℝ :=
  ∑ j : Fin A.numStates, (A.dist j).toReal * (A.payoff j - A.expectedPayoff) ^ 2

lemma RiskyAction.variance_def (A : RiskyAction) :
    A.variance =
      ∑ j : Fin A.numStates, (A.dist j).toReal * (A.payoff j - A.expectedPayoff) ^ 2 := by rfl

/-- Normalized fractional Ubriaco entropy $NS_q(A, \theta)$ of the state distribution of `A`. -/
def RiskyAction.normalizedEntropy (A : RiskyAction) (q : ℝ) : ℝ :=
  normalizedUbriacoEntropy q A.dist

lemma RiskyAction.normalizedEntropy_def (A : RiskyAction) (q : ℝ) :
    A.normalizedEntropy q = normalizedUbriacoEntropy q A.dist := by rfl

end RiskyActionDef

section RiskyActionProperties

private lemma dist_toReal_nonneg (A : RiskyAction) (j : Fin A.numStates) :
    0 ≤ (A.dist j).toReal :=
  ENNReal.toReal_nonneg

private lemma dist_sum_toReal (A : RiskyAction) :
    ∑ j : Fin A.numStates, (A.dist j).toReal = 1 :=
  PMF.sum_toReal_eq_one A.dist

/-- Expected payoff agrees with the Lebesgue integral with respect to `A.dist.toMeasure`
under the discrete measurable space `⊤`. -/
theorem RiskyAction.expectedPayoff_eq_integral (A : RiskyAction) :
    A.expectedPayoff = @MeasureTheory.integral (Fin A.numStates) ℝ _ _ ⊤
      (@PMF.toMeasure (Fin A.numStates) ⊤ A.dist) A.payoff := by
  let : MeasurableSpace (Fin A.numStates) := ⊤
  rw [A.expectedPayoff_def, PMF.integral_eq_sum]
  rfl

/-- Expected utility agrees with the Lebesgue integral of `ϑ ∘ A.payoff` with respect to
`A.dist.toMeasure` under the discrete measurable space `⊤`. -/
theorem RiskyAction.expectedUtility_eq_integral (A : RiskyAction) (ϑ : ℝ → ℝ) :
    A.expectedUtility ϑ = @MeasureTheory.integral (Fin A.numStates) ℝ _ _ ⊤
      (@PMF.toMeasure (Fin A.numStates) ⊤ A.dist) (fun j ↦ ϑ (A.payoff j)) := by
  let : MeasurableSpace (Fin A.numStates) := ⊤
  rw [A.expectedUtility_def, PMF.integral_eq_sum]
  rfl

/-- `RiskyAction.variance` agrees with `ProbabilityTheory.variance A.payoff A.dist.toMeasure`
under the discrete measurable space `⊤`. -/
theorem RiskyAction.variance_eq_probVariance (A : RiskyAction) :
    A.variance = @ProbabilityTheory.variance (Fin A.numStates) ⊤ A.payoff
      (@PMF.toMeasure (Fin A.numStates) ⊤ A.dist) := by
  let : MeasurableSpace (Fin A.numStates) := ⊤
  have hae : AEMeasurable A.payoff (@PMF.toMeasure (Fin A.numStates) ⊤ A.dist) :=
    Measurable.of_discrete.aemeasurable
  rw [ProbabilityTheory.variance_eq_integral hae, PMF.integral_eq_sum, A.variance_def]
  have hexp : ∫ j : Fin A.numStates, A.payoff j ∂(@PMF.toMeasure (Fin A.numStates) ⊤ A.dist) =
      A.expectedPayoff := by
    rw [← A.expectedPayoff_eq_integral]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  change (A.dist j).toReal * (A.payoff j - A.expectedPayoff) ^ 2 =
    (A.dist j).toReal * (A.payoff j -
      ∫ x : Fin A.numStates, A.payoff x ∂(@PMF.toMeasure (Fin A.numStates) ⊤ A.dist)) ^ 2
  rw [hexp]

/-- Variance identity $\mathrm{Var}[X] = E[X^2] - E[X]^2$. -/
theorem RiskyAction.variance_eq_second_moment_sub_sq (A : RiskyAction) :
    A.variance = (∑ j : Fin A.numStates, (A.dist j).toReal * A.payoff j ^ 2) -
      A.expectedPayoff ^ 2 := by
  rw [A.variance_def, A.expectedPayoff_def]
  have hsum1 : ∑ j : Fin A.numStates, (A.dist j).toReal *
      (A.payoff j - ∑ i : Fin A.numStates, (A.dist i).toReal * A.payoff i) ^ 2 =
      ∑ j : Fin A.numStates, ((A.dist j).toReal * A.payoff j ^ 2 -
        2 * (∑ i : Fin A.numStates, (A.dist i).toReal * A.payoff i) *
          ((A.dist j).toReal * A.payoff j) +
        (A.dist j).toReal * (∑ i : Fin A.numStates, (A.dist i).toReal * A.payoff i) ^ 2) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hsum1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul, dist_sum_toReal A, one_mul]
  ring

/-- Payoff variance of an action is nonnegative. -/
theorem RiskyAction.variance_nonneg (A : RiskyAction) : 0 ≤ A.variance :=
  Finset.sum_nonneg fun j _ ↦ mul_nonneg (dist_toReal_nonneg A j) (sq_nonneg _)

/-- Normalized entropy of a `RiskyAction` lies in $[0, 1]$ for all $q \ge 0$. -/
theorem RiskyAction.normalizedEntropy_nonneg (A : RiskyAction) {q : ℝ} (hq : 0 ≤ q) :
    0 ≤ A.normalizedEntropy q :=
  normalizedUbriacoEntropy_nonneg hq A.dist

/-- Normalized entropy of a `RiskyAction` is at most $1$ for all $q \ge 0$. -/
theorem RiskyAction.normalizedEntropy_le_one (A : RiskyAction) {q : ℝ} (hq : 0 ≤ q) :
    A.normalizedEntropy q ≤ 1 :=
  normalizedUbriacoEntropy_le_one hq A.dist

/-- A degenerate (Dirac point-mass) action has zero variance. -/
theorem RiskyAction.variance_eq_zero_of_pure (A : RiskyAction) {j₀ : Fin A.numStates}
    (hp : A.dist = PMF.pure j₀) : A.variance = 0 := by
  rw [A.variance_def]
  have hexp : A.expectedPayoff = A.payoff j₀ := by
    rw [A.expectedPayoff_def]
    refine (Finset.sum_eq_single j₀ (fun j _ hj ↦ ?_) (fun h ↦ (h (Finset.mem_univ _)).elim)).trans
      ?_
    · simp [hp, PMF.pure_apply, hj]
    · simp [hp]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  by_cases hj : j = j₀
  · subst hj; simp [hexp]
  · simp [hp, PMF.pure_apply, hj]

/-- For $q > 0$, vanishing normalized fractional entropy forces zero variance
(`document.tex:254`). -/
theorem RiskyAction.variance_eq_zero_of_normalizedEntropy_eq_zero (A : RiskyAction)
    {q : ℝ} (hq : 0 < q) (hns : A.normalizedEntropy q = 0) : A.variance = 0 := by
  rw [RiskyAction.normalizedEntropy_def, normalizedUbriacoEntropy_eq_zero_iff hq] at hns
  obtain ⟨j₀, hj₀⟩ := hns
  exact A.variance_eq_zero_of_pure hj₀

/-- Adding a constant $c$ to all payoffs preserves normalized entropy. -/
@[simp, grind =]
theorem RiskyAction.normalizedEntropy_shift (A : RiskyAction) (c q : ℝ) :
    (A.shift c).normalizedEntropy q = A.normalizedEntropy q := by
  rw [RiskyAction.normalizedEntropy_def, RiskyAction.normalizedEntropy_def]
  rfl

/-- Scaling all payoffs by $k$ preserves normalized entropy. -/
@[simp, grind =]
theorem RiskyAction.normalizedEntropy_scale (A : RiskyAction) (k q : ℝ) :
    (A.scale k).normalizedEntropy q = A.normalizedEntropy q := by
  rw [RiskyAction.normalizedEntropy_def, RiskyAction.normalizedEntropy_def]
  rfl

/-- Shifting payoffs by $c$ shifts expected payoff by $c$. -/
@[simp, grind =]
theorem RiskyAction.expectedPayoff_shift (A : RiskyAction) (c : ℝ) :
    (A.shift c).expectedPayoff = A.expectedPayoff + c := by
  change (∑ j : Fin A.numStates, (A.dist j).toReal * (A.payoff j + c)) =
    (∑ j : Fin A.numStates, (A.dist j).toReal * A.payoff j) + c
  simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, dist_sum_toReal A, one_mul]

/-- Scaling payoffs by $k$ scales expected payoff by $k$. -/
@[simp, grind =]
theorem RiskyAction.expectedPayoff_scale (A : RiskyAction) (k : ℝ) :
    (A.scale k).expectedPayoff = k * A.expectedPayoff := by
  change (∑ j : Fin A.numStates, (A.dist j).toReal * (k * A.payoff j)) =
    k * ∑ j : Fin A.numStates, (A.dist j).toReal * A.payoff j
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- Shifting payoffs by a constant $c$ leaves payoff variance unchanged. -/
@[simp, grind =]
theorem RiskyAction.variance_shift (A : RiskyAction) (c : ℝ) :
    (A.shift c).variance = A.variance := by
  rw [RiskyAction.variance_def, RiskyAction.variance_def, A.expectedPayoff_shift]
  change (∑ j : Fin A.numStates,
      (A.dist j).toReal * ((A.payoff j + c) - (A.expectedPayoff + c)) ^ 2) =
    ∑ j : Fin A.numStates, (A.dist j).toReal * (A.payoff j - A.expectedPayoff) ^ 2
  refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- Scaling payoffs by $k$ scales payoff variance by $k^2$. -/
@[simp, grind =]
theorem RiskyAction.variance_scale (A : RiskyAction) (k : ℝ) :
    (A.scale k).variance = k ^ 2 * A.variance := by
  rw [RiskyAction.variance_def, RiskyAction.variance_def, A.expectedPayoff_scale, Finset.mul_sum]
  change (∑ j : Fin A.numStates,
      (A.dist j).toReal * (k * A.payoff j - k * A.expectedPayoff) ^ 2) =
    ∑ j : Fin A.numStates, k ^ 2 * ((A.dist j).toReal * (A.payoff j - A.expectedPayoff) ^ 2)
  refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- Expected utility of a shifted action `A.shift c`. -/
theorem RiskyAction.expectedUtility_shift (A : RiskyAction) (ϑ : ℝ → ℝ) (c : ℝ) :
    (A.shift c).expectedUtility ϑ =
      ∑ j : Fin A.numStates, (A.dist j).toReal * ϑ (A.payoff j + c) := by
  rw [RiskyAction.expectedUtility_def]
  rfl

/-- Expected utility of a scaled action `A.scale k`. -/
theorem RiskyAction.expectedUtility_scale (A : RiskyAction) (ϑ : ℝ → ℝ) (k : ℝ) :
    (A.scale k).expectedUtility ϑ =
      ∑ j : Fin A.numStates, (A.dist j).toReal * ϑ (k * A.payoff j) := by
  rw [RiskyAction.expectedUtility_def]
  rfl

/-- For a strictly increasing utility function $\vartheta$ and $c > 0$, shifting all payoffs
upward by $c$ strictly increases expected utility. -/
theorem RiskyAction.expectedUtility_shift_gt (A : RiskyAction) {ϑ : ℝ → ℝ}
    (hϑ : StrictMono ϑ) {c : ℝ} (hc : 0 < c) :
    A.expectedUtility ϑ < (A.shift c).expectedUtility ϑ := by
  obtain ⟨j₀, hj₀⟩ := A.dist.support_nonempty
  have hj₀_pos : 0 < (A.dist j₀).toReal :=
    ENNReal.toReal_pos ((A.dist.mem_support_iff j₀).1 hj₀) (A.dist.apply_ne_top j₀)
  rw [RiskyAction.expectedUtility_def, A.expectedUtility_shift]
  refine Finset.sum_lt_sum (fun j _ ↦ ?_) ⟨j₀, Finset.mem_univ j₀, ?_⟩
  · exact mul_le_mul_of_nonneg_left (hϑ (lt_add_of_pos_right _ hc)).le (dist_toReal_nonneg A j)
  · exact mul_lt_mul_of_pos_left (hϑ (lt_add_of_pos_right _ hc)) hj₀_pos

/-- For non-negative payoffs with strictly positive expected payoff (i.e. not identically zero
a.s.), strictly increasing $\vartheta$, and $k > 1$, scaling payoffs by $k$ strictly increases
expected utility. -/
theorem RiskyAction.expectedUtility_scale_gt (A : RiskyAction) {ϑ : ℝ → ℝ}
    (hϑ : StrictMono ϑ) {k : ℝ} (hk : 1 < k) (hnn : ∀ j, 0 ≤ A.payoff j)
    (hpos : 0 < A.expectedPayoff) :
    A.expectedUtility ϑ < (A.scale k).expectedUtility ϑ := by
  have hex : ∃ j₀ : Fin A.numStates, 0 < (A.dist j₀).toReal ∧ 0 < A.payoff j₀ := by
    by_contra hall
    push Not at hall
    have hle : A.expectedPayoff ≤ 0 := by
      rw [A.expectedPayoff_def]
      refine Finset.sum_nonpos fun j _ ↦ ?_
      rcases eq_or_lt_of_le (dist_toReal_nonneg A j) with hp0 | hp_pos
      · rw [← hp0, zero_mul]
      · have hx0 : A.payoff j ≤ 0 := hall j hp_pos
        have hxeq : A.payoff j = 0 := le_antisymm hx0 (hnn j)
        rw [hxeq, mul_zero]
    linarith
  obtain ⟨j₀, hp₀, hx₀⟩ := hex
  rw [RiskyAction.expectedUtility_def, A.expectedUtility_scale]
  refine Finset.sum_lt_sum (fun j _ ↦ ?_) ⟨j₀, Finset.mem_univ j₀, ?_⟩
  · have hle : A.payoff j ≤ k * A.payoff j :=
      le_mul_of_one_le_left (hnn j) hk.le
    exact mul_le_mul_of_nonneg_left (hϑ.monotone hle) (dist_toReal_nonneg A j)
  · have hlt : A.payoff j₀ < k * A.payoff j₀ := lt_mul_of_one_lt_left hx₀ hk
    exact mul_lt_mul_of_pos_left (hϑ hlt) hp₀

/-- Non-negative payoffs with positive variance have strictly positive expected payoff. -/
theorem RiskyAction.expectedPayoff_pos_of_variance_pos (A : RiskyAction)
    (hnn : ∀ j, 0 ≤ A.payoff j) (hvar : 0 < A.variance) :
    0 < A.expectedPayoff := by
  have hex : ∃ j₀ : Fin A.numStates, 0 < (A.dist j₀).toReal ∧ 0 < A.payoff j₀ := by
    by_contra hall
    push Not at hall
    have hexp0 : A.expectedPayoff = 0 := by
      rw [A.expectedPayoff_def]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rcases eq_or_lt_of_le (dist_toReal_nonneg A j) with hp0 | hp_pos
      · rw [← hp0, zero_mul]
      · rw [le_antisymm (hall j hp_pos) (hnn j), mul_zero]
    have hvar0 : A.variance = 0 := by
      rw [A.variance_def, hexp0]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rcases eq_or_lt_of_le (dist_toReal_nonneg A j) with hp0 | hp_pos
      · rw [← hp0, zero_mul]
      · rw [le_antisymm (hall j hp_pos) (hnn j)]; ring
    linarith
  obtain ⟨j₀, hp₀, hx₀⟩ := hex
  rw [A.expectedPayoff_def]
  exact Finset.sum_pos' (fun j _ ↦ mul_nonneg (dist_toReal_nonneg A j) (hnn j))
    ⟨j₀, Finset.mem_univ j₀, mul_pos hp₀ hx₀⟩

end RiskyActionProperties

end Papers.arxiv_2601_19715
