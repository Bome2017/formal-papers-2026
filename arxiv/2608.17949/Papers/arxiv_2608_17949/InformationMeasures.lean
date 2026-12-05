module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Adway Girish, Andreina Patrizia Motter, and Emre Telatar, "Tail Exponents of Conditional Guesswork
via the Method of Types", arXiv:2608.17949 (v1), https://arxiv.org/abs/2608.17949. Original paper
copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.InformationTheory.Entropy.SourceCoding
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.InformationTheory.KullbackLeibler.Basic

import Mathlib.InformationTheory.KullbackLeibler.KLFun
import TauCeti.InformationTheory.KullbackLeibler.Finite
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Base-2 Information Measures, Support Containment, Tilted Distributions, and Pythagorean Identities

Base-2 discrete Shannon entropy, Kullback–Leibler divergence, cross-entropy, conditional
information measures on joint probability mass functions, support containment predicates,
and power-tilted / conditional tilted / joint tilted distributions with exact Pythagorean
identities from Section 2.1 and Equation (2) of
Girish–Motter–Telatar (`arXiv:2608.17949v1`).

All results for KL divergence, cross-entropy, and tilted distributions are proved under the sharp
support-containment condition `SuppLe` / `CondSuppLe` rather than full joint support, matching the
paper's standing assumptions (Section 3, lines 399–403) and enabling direct application to
non-full-support channels such as the $m$-ary erasure channel in Section 4.

## Main declarations

- `Papers.arxiv_2608_17949.pmfEntropy2`, `Papers.arxiv_2608_17949.pmfKLDiv2`,
  `Papers.arxiv_2608_17949.pmfCrossEntropy2`, `Papers.arxiv_2608_17949.pmfSupportCard`,
  `Papers.arxiv_2608_17949.SuppLe`, `Papers.arxiv_2608_17949.CondSuppLe`.
- `Papers.arxiv_2608_17949.jointOfCondPMF`, `Papers.arxiv_2608_17949.condXGivenYPMF`,
  `Papers.arxiv_2608_17949.condEntropy2`, `Papers.arxiv_2608_17949.condKLDiv2`,
  `Papers.arxiv_2608_17949.condCrossEntropy2`.
- `Papers.arxiv_2608_17949.tiltPartitionPMF`, `Papers.arxiv_2608_17949.tiltedPMF`,
  `Papers.arxiv_2608_17949.condTiltedPMF`, `Papers.arxiv_2608_17949.tiltedMarginalPartitionPMF`,
  `Papers.arxiv_2608_17949.tiltedMarginalPMF`, `Papers.arxiv_2608_17949.jointTiltedPMF`.
- `Papers.arxiv_2608_17949.pmfEntropy2_tiltedPMF_sub`,
  `Papers.arxiv_2608_17949.mul_pmfKLDiv2_sub_tiltedPMF`,
  `Papers.arxiv_2608_17949.pmfKLDiv2_tiltedPMF_eq`,
  `Papers.arxiv_2608_17949.condEntropy2_condTiltedPMF_sub`,
  `Papers.arxiv_2608_17949.mul_condKLDiv2_sub_condTiltedPMF`,
  `Papers.arxiv_2608_17949.pmfKLDiv2_jointTiltedPMF_eq`,
  `Papers.arxiv_2608_17949.pmfKLDiv2_jointOfCondPMF_sub_jointTiltedPMF`.

## Source correspondence

In `main.tex` (`arXiv:2608.17949v1`):
- Section 2.1 (Notation, lines 255–304): base-2 entropy, KL divergence, cross-entropy, conditional
  counterparts, tilted distributions $P^{(\lambda)}$ and $P_{X \mid Y}^{(\lambda)}$.
- Section 3 (`\label{eqn: q_cond_exp}`, lines 666–672): tilted $Y$-marginal $Q_{Y, \lambda}$.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal
open InformationTheory

namespace Papers.arxiv_2608_17949

/-! ### 1. Support predicates and base-2 discrete information measures on `PMF α` -/

section UnconditionalMeasures

variable {α : Type*}

/-- Support containment $Q \ll P$: every symbol outside $\mathrm{supp}(P)$ has zero probability
under `Q`. -/
def SuppLe (Q P : PMF α) : Prop := ∀ x : α, P x = 0 → Q x = 0

/-- Definitional unfolding of `SuppLe`. -/
lemma SuppLe_def (Q P : PMF α) : SuppLe Q P = (∀ x : α, P x = 0 → Q x = 0) := rfl

/-- Reflexivity of `SuppLe`. -/
lemma SuppLe_refl (P : PMF α) : SuppLe P P := fun _ h ↦ h

/-- Transitivity of `SuppLe`. -/
lemma SuppLe_trans {R Q P : PMF α} (hRQ : SuppLe R Q) (hQP : SuppLe Q P) : SuppLe R P :=
  fun x hx ↦ hRQ x (hQP x hx)

/-- Any `Q : PMF α` satisfies `SuppLe Q P` when `P` has full support. -/
lemma SuppLe_of_fullSupport {Q P : PMF α} (hP : ∀ x, P x ≠ 0) : SuppLe Q P :=
  fun x hx ↦ False.elim (hP x hx)

variable [Fintype α]

/-- Cardinality $|\mathrm{supp}(P)|$ of the support of a finite probability mass function
`P : PMF α`. -/
def pmfSupportCard (P : PMF α) : ℕ := by
  classical exact (Finset.univ.filter (fun x : α ↦ P x ≠ 0)).card

/-- Definitional unfolding of `pmfSupportCard`. -/
lemma pmfSupportCard_def (P : PMF α) :
    pmfSupportCard P = by classical exact (Finset.univ.filter (fun x : α ↦ P x ≠ 0)).card := rfl

/-- Every probability mass function on a finite type has nonempty support, so
$1 \le |\mathrm{supp}(P)|$. -/
theorem pmfSupportCard_pos (P : PMF α) : 0 < pmfSupportCard P := by
  classical
  obtain ⟨x₀, hx₀⟩ := P.support_nonempty
  exact Finset.card_pos.mpr ⟨x₀, Finset.mem_filter.mpr ⟨Finset.mem_univ x₀,
    (P.mem_support_iff x₀).mp hx₀⟩⟩

/-- Support cardinality is bounded above by the alphabet cardinality. -/
theorem pmfSupportCard_le_card (P : PMF α) : pmfSupportCard P ≤ Fintype.card α := by
  classical
  exact (Finset.card_filter_le _ _).trans_eq (Finset.card_univ)

/-- If `P` has full support, then `pmfSupportCard P = Fintype.card α`. -/
theorem pmfSupportCard_eq_card {P : PMF α} (hP : ∀ x, P x ≠ 0) :
    pmfSupportCard P = Fintype.card α := by
  classical
  rw [pmfSupportCard_def, Finset.filter_true_of_mem fun x _ ↦ hP x, Finset.card_univ]

/-- Base-2 discrete Shannon entropy $H(P) = -\sum_{x \in \alpha} P(x) \log_2 P(x)$ of a
probability mass function `P : PMF α` on a finite type `α`. -/
def pmfEntropy2 (P : PMF α) : ℝ := -∑ x : α, (P x).toReal * Real.logb 2 (P x).toReal

/-- Definitional unfolding of `pmfEntropy2`. -/
lemma pmfEntropy2_def (P : PMF α) :
    pmfEntropy2 P = -∑ x : α, (P x).toReal * Real.logb 2 (P x).toReal := rfl

/-- Base-2 discrete Shannon entropy equals natural-base Shannon entropy divided by $\log 2$. -/
theorem pmfEntropy2_eq_pmfShannonEntropyReal_div_log_two (P : PMF α) :
    pmfEntropy2 P = pmfShannonEntropyReal P / Real.log 2 := by
  rw [pmfEntropy2_def, pmfShannonEntropyReal_def, Finset.sum_div, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Real.logb, Real.negMulLog]; ring

/-- Base-2 discrete Shannon entropy `pmfEntropy2 P` agrees with `pmfEntropyBase 2 P`. -/
theorem pmfEntropy2_eq_pmfEntropyBase (P : PMF α) : pmfEntropy2 P = pmfEntropyBase 2 P := by
  rw [pmfEntropy2_eq_pmfShannonEntropyReal_div_log_two, pmfEntropyBase_def,
    pmfShannonEntropyReal_def, Nat.cast_ofNat]

/-- Base-2 discrete Shannon entropy of any probability mass function is nonnegative. -/
theorem pmfEntropy2_nonneg (P : PMF α) : 0 ≤ pmfEntropy2 P := by
  rw [pmfEntropy2_eq_pmfEntropyBase]; exact pmfEntropyBase_nonneg 2 P

/-- Base-2 discrete Shannon entropy of a Dirac point mass `PMF.pure a` vanishes. -/
@[simp, grind =] theorem pmfEntropy2_pure (a : α) : pmfEntropy2 (PMF.pure a) = 0 := by
  rw [pmfEntropy2_eq_pmfEntropyBase, pmfEntropyBase_pure]

/-- Base-2 discrete Shannon entropy vanishes if and only if `P` is a Dirac point mass. -/
theorem pmfEntropy2_eq_zero_iff (P : PMF α) : pmfEntropy2 P = 0 ↔ ∃ a : α, P = PMF.pure a := by
  rw [pmfEntropy2_eq_pmfShannonEntropyReal_div_log_two, div_eq_zero_iff,
    or_iff_left (Real.log_pos one_lt_two).ne', pmfShannonEntropyReal_eq_zero_iff]

/-- Base-2 discrete Shannon entropy is bounded above by $\log_2 |\alpha|$. -/
theorem pmfEntropy2_le_logb_card (P : PMF α) : pmfEntropy2 P ≤ Real.logb 2 (Fintype.card α) := by
  rw [pmfEntropy2_eq_pmfShannonEntropyReal_div_log_two, Real.logb]
  exact div_le_div_of_nonneg_right (pmfShannonEntropyReal_le_log_card P)
    (Real.log_pos one_lt_two).le

/-- Base-2 discrete Shannon entropy of the uniform distribution on a finite nonempty type `α`
equals $\log_2 |\alpha|$. -/
@[simp, grind =] theorem pmfEntropy2_uniformFintype [Nonempty α] :
    pmfEntropy2 (PMF.uniformFintype α) = Real.logb 2 (Fintype.card α) := by
  rw [pmfEntropy2_eq_pmfShannonEntropyReal_div_log_two,
    (pmfShannonEntropyReal_eq_log_card_iff (PMF.uniformFintype α)).mpr rfl, Real.logb]

/-- Base-2 Kullback–Leibler divergence
$D(Q \Vert P) = \sum_{x \in \alpha} Q(x) \log_2 (Q(x) / P(x))$ between probability mass functions
`Q, P : PMF α` on a finite type `α` (meaningful under support containment `SuppLe Q P`). -/
def pmfKLDiv2 (Q P : PMF α) : ℝ :=
  ∑ x : α, (Q x).toReal * Real.logb 2 ((Q x).toReal / (P x).toReal)

/-- Definitional unfolding of `pmfKLDiv2`. -/
lemma pmfKLDiv2_def (Q P : PMF α) :
    pmfKLDiv2 Q P = ∑ x : α, (Q x).toReal * Real.logb 2 ((Q x).toReal / (P x).toReal) := rfl

/-- Base-2 Kullback–Leibler divergence of a probability mass function with itself vanishes. -/
@[simp, grind =] theorem pmfKLDiv2_self (P : PMF α) : pmfKLDiv2 P P = 0 := by
  rw [pmfKLDiv2_def]
  exact Finset.sum_eq_zero fun x _ ↦ by
    by_cases hx : (P x).toReal = 0 <;> [simp [hx]; simp [div_self hx]]

/-- Bridge to Mathlib's `InformationTheory.klDiv`: for full-support `P` on a finite discrete
measurable space, `pmfKLDiv2 Q P = (klDiv Q.toMeasure P.toMeasure).toReal / Real.log 2`. -/
theorem pmfKLDiv2_eq_toReal_klDiv_div_log_two [MeasurableSpace α] [DiscreteMeasurableSpace α]
    {Q P : PMF α} (hP : ∀ x, P x ≠ 0) :
    pmfKLDiv2 Q P = (klDiv Q.toMeasure P.toMeasure).toReal / Real.log 2 := by
  have hP' : ∀ x : α, P.toMeasure {x} ≠ 0 := fun x ↦ by
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x)]; exact hP x
  have hkl := TauCeti.klDiv_eq_ofReal_sum_log_singleton (μ := Q.toMeasure) (ν := P.toMeasure) hP'
  have hreal : ∀ (R : PMF α) (x : α), R.toMeasure.real {x} = (R x).toReal := fun R x ↦ by
    rw [MeasureTheory.measureReal_def,
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x)]
  have huniv : ∀ R : PMF α, R.toMeasure.real Set.univ = 1 := fun R ↦ by
    rw [MeasureTheory.measureReal_def, MeasureTheory.measure_univ, ENNReal.toReal_one]
  simp_rw [hreal, huniv, add_sub_cancel_right] at hkl
  have hnn : 0 ≤ ∑ x : α, (Q x).toReal * Real.log ((Q x).toReal / (P x).toReal) := by
    have hsum : ∑ x : α, (Q x).toReal * Real.log ((Q x).toReal / (P x).toReal) =
        ∑ x : α, (P x).toReal * klFun ((Q x).toReal / (P x).toReal) := by
      have hterm : ∀ x : α, (P x).toReal * klFun ((Q x).toReal / (P x).toReal) =
          (Q x).toReal * Real.log ((Q x).toReal / (P x).toReal) +
            (P x).toReal - (Q x).toReal := fun x ↦ by
        have hPpos : 0 < (P x).toReal := ENNReal.toReal_pos (hP x) (P.apply_ne_top x)
        rw [klFun_apply]; have := hPpos.ne'; field_simp
      simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, P.sum_toReal_eq_one,
        Q.sum_toReal_eq_one, add_sub_cancel_right]
    rw [hsum]
    exact Finset.sum_nonneg fun x _ ↦
      mul_nonneg ENNReal.toReal_nonneg
        (klFun_nonneg (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg))
  rw [hkl, ENNReal.toReal_ofReal hnn, pmfKLDiv2_def, Finset.sum_div]
  exact Finset.sum_congr rfl fun x _ ↦ by rw [Real.logb, mul_div_assoc]

private lemma pmfKLDiv2_eq_sum_klFun_div_log_two {Q P : PMF α} (hQP : SuppLe Q P) :
    pmfKLDiv2 Q P =
      (∑ x : α, (P x).toReal * klFun ((Q x).toReal / (P x).toReal)) / Real.log 2 := by
  have hterm : ∀ x : α,
      (P x).toReal * klFun ((Q x).toReal / (P x).toReal) =
        (Q x).toReal * Real.log ((Q x).toReal / (P x).toReal) +
          (P x).toReal - (Q x).toReal := fun x ↦ by
    by_cases hPx : P x = 0
    · simp [hPx, hQP x hPx]
    · have hPpos : 0 < (P x).toReal := ENNReal.toReal_pos hPx (P.apply_ne_top x)
      rw [klFun_apply]; have := hPpos.ne'; field_simp
  have hsum : ∑ x : α, (P x).toReal * klFun ((Q x).toReal / (P x).toReal) =
      ∑ x : α, (Q x).toReal * Real.log ((Q x).toReal / (P x).toReal) := by
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, P.sum_toReal_eq_one,
      Q.sum_toReal_eq_one, add_sub_cancel_right]
  rw [hsum, pmfKLDiv2_def, Finset.sum_div]
  exact Finset.sum_congr rfl fun x _ ↦ by rw [Real.logb, mul_div_assoc]

/-- Base-2 Kullback–Leibler divergence $D(Q \Vert P)$ is nonnegative whenever
$\mathrm{supp}(Q) \subseteq \mathrm{supp}(P)$. -/
theorem pmfKLDiv2_nonneg_of_support {Q P : PMF α} (hQP : SuppLe Q P) :
    0 ≤ pmfKLDiv2 Q P := by
  rw [pmfKLDiv2_eq_sum_klFun_div_log_two hQP]
  refine div_nonneg (Finset.sum_nonneg fun x _ ↦ ?_) (Real.log_pos one_lt_two).le
  exact mul_nonneg ENNReal.toReal_nonneg
    (klFun_nonneg (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg))

/-- Base-2 Kullback–Leibler divergence $D(Q \Vert P)$ is nonnegative when $P$ has full support. -/
theorem pmfKLDiv2_nonneg {Q P : PMF α} (hP : ∀ x, P x ≠ 0) : 0 ≤ pmfKLDiv2 Q P :=
  pmfKLDiv2_nonneg_of_support (SuppLe_of_fullSupport hP)

/-- Under support containment $\mathrm{supp}(Q) \subseteq \mathrm{supp}(P)$,
$D(Q \Vert P) = 0$ if and only if $Q = P$. -/
theorem pmfKLDiv2_eq_zero_iff_of_support {Q P : PMF α} (hQP : SuppLe Q P) :
    pmfKLDiv2 Q P = 0 ↔ Q = P := by
  refine ⟨fun h0 ↦ ?_, fun h ↦ by subst h; exact pmfKLDiv2_self _⟩
  rw [pmfKLDiv2_eq_sum_klFun_div_log_two hQP, div_eq_zero_iff,
    or_iff_left (Real.log_pos one_lt_two).ne',
    Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦ mul_nonneg ENNReal.toReal_nonneg
      (klFun_nonneg (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg))] at h0
  ext x
  by_cases hPx : P x = 0
  · rw [hPx, hQP x hPx]
  · have hPpos : 0 < (P x).toReal := ENNReal.toReal_pos hPx (P.apply_ne_top x)
    have hkl : klFun ((Q x).toReal / (P x).toReal) = 0 :=
      (mul_eq_zero.mp (h0 x (Finset.mem_univ x))).resolve_left hPpos.ne'
    have hdiv : (Q x).toReal / (P x).toReal = 1 :=
      (klFun_eq_zero_iff (div_nonneg ENNReal.toReal_nonneg hPpos.le)).mp hkl
    have htr : (Q x).toReal = (P x).toReal := (div_eq_one_iff_eq hPpos.ne').mp hdiv
    exact (ENNReal.toReal_eq_toReal_iff' (Q.apply_ne_top x) (P.apply_ne_top x)).mp htr

/-- When $P$ has full support, $D(Q \Vert P) = 0$ if and only if $Q = P$. -/
theorem pmfKLDiv2_eq_zero_iff {Q P : PMF α} (hP : ∀ x, P x ≠ 0) : pmfKLDiv2 Q P = 0 ↔ Q = P :=
  pmfKLDiv2_eq_zero_iff_of_support (SuppLe_of_fullSupport hP)

/-- Under support containment $\mathrm{supp}(Q) \subseteq \mathrm{supp}(P)$, if $Q \ne P$ then
$0 < D(Q \Vert P)$. -/
theorem pmfKLDiv2_pos_of_ne_of_support {Q P : PMF α} (hQP : SuppLe Q P) (hne : Q ≠ P) :
    0 < pmfKLDiv2 Q P :=
  lt_of_le_of_ne (pmfKLDiv2_nonneg_of_support hQP)
    (Ne.symm ((pmfKLDiv2_eq_zero_iff_of_support hQP).not.mpr hne))

/-- When $P$ has full support and $Q \ne P$, $0 < D(Q \Vert P)$. -/
theorem pmfKLDiv2_pos_of_ne {Q P : PMF α} (hP : ∀ x, P x ≠ 0) (hne : Q ≠ P) :
    0 < pmfKLDiv2 Q P :=
  pmfKLDiv2_pos_of_ne_of_support (SuppLe_of_fullSupport hP) hne

/-- Uniform distribution on the finite support of `P : PMF α`. -/
def uniformOnSupportPMF (P : PMF α) : PMF α := by
  classical
  exact PMF.ofFintype
    (fun x ↦ if P x ≠ 0 then (pmfSupportCard P : ℝ≥0∞)⁻¹ else 0)
    (by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, ← pmfSupportCard_def]
      exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (pmfSupportCard_pos P).ne')
        (ENNReal.natCast_ne_top _))

/-- Pointwise evaluation of `uniformOnSupportPMF P`. -/
lemma uniformOnSupportPMF_apply (P : PMF α) (x : α) :
    uniformOnSupportPMF P x =
      by classical exact if P x ≠ 0 then (pmfSupportCard P : ℝ≥0∞)⁻¹ else 0 := rfl

/-- `uniformOnSupportPMF P` has the same support as `P`. -/
lemma uniformOnSupportPMF_apply_eq_zero_iff (P : PMF α) (x : α) :
    uniformOnSupportPMF P x = 0 ↔ P x = 0 := by
  classical
  rw [uniformOnSupportPMF_apply]
  by_cases hx : P x = 0
  · simp [hx]
  · simp [hx, ENNReal.inv_eq_zero]

/-- Base-2 Shannon entropy of `uniformOnSupportPMF P` equals $\log_2 |\mathrm{supp}(P)|$. -/
theorem pmfEntropy2_uniformOnSupportPMF (P : PMF α) :
    pmfEntropy2 (uniformOnSupportPMF P) = Real.logb 2 (pmfSupportCard P) := by
  classical
  have hpos : (0 : ℝ) < (pmfSupportCard P : ℝ) := Nat.cast_pos.mpr (pmfSupportCard_pos P)
  rw [pmfEntropy2_def]
  have hterm : ∀ x : α,
      (uniformOnSupportPMF P x).toReal * Real.logb 2 (uniformOnSupportPMF P x).toReal =
        if P x ≠ 0 then -((pmfSupportCard P : ℝ)⁻¹ * Real.logb 2 (pmfSupportCard P)) else 0 := by
    intro x
    rw [uniformOnSupportPMF_apply]
    by_cases hx : P x = 0
    · simp [hx]
    · simp only [hx, ne_eq, not_false_eq_true, ↓reduceIte, ENNReal.toReal_inv,
        ENNReal.toReal_natCast, Real.logb_inv, mul_neg]
  simp_rw [hterm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, ← pmfSupportCard_def]
  field_simp [hpos.ne']

/-- Base-2 Shannon entropy is bounded above by $\log_2 |\mathrm{supp}(P)|$ whenever
$\mathrm{supp}(Q) \subseteq \mathrm{supp}(P)$. -/
theorem pmfEntropy2_le_logb_supportCard_of_support {Q P : PMF α} (hQP : SuppLe Q P) :
    pmfEntropy2 Q ≤ Real.logb 2 (pmfSupportCard P) := by
  classical
  have hsupp : SuppLe Q (uniformOnSupportPMF P) := fun x hx ↦
    hQP x ((uniformOnSupportPMF_apply_eq_zero_iff P x).mp hx)
  have hkl : 0 ≤ pmfKLDiv2 Q (uniformOnSupportPMF P) := pmfKLDiv2_nonneg_of_support hsupp
  have hpos : (0 : ℝ) < (pmfSupportCard P : ℝ) := Nat.cast_pos.mpr (pmfSupportCard_pos P)
  have heq : pmfKLDiv2 Q (uniformOnSupportPMF P) =
      Real.logb 2 (pmfSupportCard P) - pmfEntropy2 Q := by
    rw [pmfKLDiv2_def, pmfEntropy2_def, sub_neg_eq_add]
    have hsum :
        ∑ x : α, (Q x).toReal * Real.logb 2 ((Q x).toReal / (uniformOnSupportPMF P x).toReal) =
          ∑ x : α, ((Q x).toReal * Real.logb 2 (Q x).toReal +
            (Q x).toReal * Real.logb 2 (pmfSupportCard P)) := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      by_cases hQx : Q x = 0
      · simp [hQx]
      · have hPx : P x ≠ 0 := fun h ↦ hQx (hQP x h)
        have hQpos : 0 < (Q x).toReal := ENNReal.toReal_pos hQx (Q.apply_ne_top x)
        have hU : (uniformOnSupportPMF P x).toReal = (pmfSupportCard P : ℝ)⁻¹ := by
          rw [uniformOnSupportPMF_apply]; simp [hPx]
        rw [hU, div_inv_eq_mul, Real.logb_mul hQpos.ne' hpos.ne']; ring
    rw [hsum, Finset.sum_add_distrib, ← Finset.sum_mul, Q.sum_toReal_eq_one, one_mul, add_comm]
  linarith

/-- Base-2 Shannon entropy of `P` is bounded above by $\log_2 |\mathrm{supp}(P)|$. -/
theorem pmfEntropy2_le_logb_supportCard (P : PMF α) :
    pmfEntropy2 P ≤ Real.logb 2 (pmfSupportCard P) :=
  pmfEntropy2_le_logb_supportCard_of_support (SuppLe_refl P)

/-- If `P` has a unique maximizer and $|\mathrm{supp}(P)| \ge 2$, then
$0 < H(P) < \log_2 |\mathrm{supp}(P)|$. -/
theorem pmfEntropy2_pos_and_lt_logb_supportCard_of_unique_max {P : PMF α} {x₀ : α}
    (hx₀ : ∀ x, x ≠ x₀ → P x < P x₀) (hcard : 2 ≤ pmfSupportCard P) :
    0 < pmfEntropy2 P ∧ pmfEntropy2 P < Real.logb 2 (pmfSupportCard P) := by
  classical
  have hne_pure : ∀ a : α, P ≠ PMF.pure a := fun a ha ↦ by
    have hsc : pmfSupportCard P = 1 := by
      rw [ha, pmfSupportCard_def]
      have hfilt : Finset.univ.filter (fun x : α ↦ PMF.pure a x ≠ 0) = {a} := by
        ext x; simp [PMF.pure_apply]
      rw [hfilt, Finset.card_singleton]
    omega
  have hpos : 0 < pmfEntropy2 P :=
    lt_of_le_of_ne (pmfEntropy2_nonneg P)
      (Ne.symm fun h0 ↦ by obtain ⟨a, ha⟩ := (pmfEntropy2_eq_zero_iff P).mp h0; exact hne_pure a ha)
  have hne_unif : P ≠ uniformOnSupportPMF P := fun heq ↦ by
    have hex : ∃ x₁ : α, x₁ ≠ x₀ ∧ P x₁ ≠ 0 := by
      by_contra! hall
      have hsub : Finset.univ.filter (fun x : α ↦ P x ≠ 0) ⊆ {x₀} := fun x hx ↦ by
        rw [Finset.mem_singleton]
        by_contra hne
        exact (Finset.mem_filter.mp hx).2 (hall x hne)
      have hle : pmfSupportCard P ≤ 1 := by
        rw [pmfSupportCard_def]
        exact (Finset.card_le_card hsub).trans_eq (Finset.card_singleton x₀)
      omega
    obtain ⟨x₁, hne1, hx₁⟩ := hex
    have hlt := hx₀ x₁ hne1
    have hx₀_ne : P x₀ ≠ 0 := ne_of_gt ((pos_iff_ne_zero.mpr hx₁).trans hlt)
    have he1 : P x₁ = (pmfSupportCard P : ℝ≥0∞)⁻¹ := by
      have h := congrFun (congrArg DFunLike.coe heq) x₁
      simpa [uniformOnSupportPMF_apply, hx₁] using h
    have he0 : P x₀ = (pmfSupportCard P : ℝ≥0∞)⁻¹ := by
      have h := congrFun (congrArg DFunLike.coe heq) x₀
      simpa [uniformOnSupportPMF_apply, hx₀_ne] using h
    rw [he1, he0] at hlt
    exact lt_irrefl _ hlt
  have hsupp : SuppLe P (uniformOnSupportPMF P) := fun x hx ↦
    (uniformOnSupportPMF_apply_eq_zero_iff P x).mp hx
  have hkl_pos : 0 < pmfKLDiv2 P (uniformOnSupportPMF P) :=
    pmfKLDiv2_pos_of_ne_of_support hsupp hne_unif
  have hsc_pos : (0 : ℝ) < (pmfSupportCard P : ℝ) := Nat.cast_pos.mpr (pmfSupportCard_pos P)
  have hkl_eq : pmfKLDiv2 P (uniformOnSupportPMF P) =
      Real.logb 2 (pmfSupportCard P) - pmfEntropy2 P := by
    rw [pmfKLDiv2_def, pmfEntropy2_def, sub_neg_eq_add]
    have hsum :
        ∑ x : α, (P x).toReal * Real.logb 2 ((P x).toReal / (uniformOnSupportPMF P x).toReal) =
          ∑ x : α, ((P x).toReal * Real.logb 2 (P x).toReal +
            (P x).toReal * Real.logb 2 (pmfSupportCard P)) := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      by_cases hPx : P x = 0
      · simp [hPx]
      · have hPpos : 0 < (P x).toReal := ENNReal.toReal_pos hPx (P.apply_ne_top x)
        have hU : (uniformOnSupportPMF P x).toReal = (pmfSupportCard P : ℝ)⁻¹ := by
          rw [uniformOnSupportPMF_apply]; simp [hPx]
        rw [hU, div_inv_eq_mul, Real.logb_mul hPpos.ne' hsc_pos.ne']; ring
    rw [hsum, Finset.sum_add_distrib, ← Finset.sum_mul, P.sum_toReal_eq_one, one_mul, add_comm]
  exact ⟨hpos, by linarith⟩

/-- Base-2 discrete cross-entropy $H(Q \Vert P) = -\sum_{x \in \alpha} Q(x) \log_2 P(x)$ between
probability mass functions `Q, P : PMF α` on a finite type `α` (meaningful under `SuppLe Q P`). -/
def pmfCrossEntropy2 (Q P : PMF α) : ℝ := -∑ x : α, (Q x).toReal * Real.logb 2 (P x).toReal

/-- Definitional unfolding of `pmfCrossEntropy2`. -/
lemma pmfCrossEntropy2_def (Q P : PMF α) :
    pmfCrossEntropy2 Q P = -∑ x : α, (Q x).toReal * Real.logb 2 (P x).toReal := rfl

/-- Base-2 cross-entropy of a distribution with itself equals its base-2 Shannon entropy. -/
@[simp, grind =] theorem pmfCrossEntropy2_self (P : PMF α) :
    pmfCrossEntropy2 P P = pmfEntropy2 P := rfl

/-- Under support containment $\mathrm{supp}(Q) \subseteq \mathrm{supp}(P)$,
$H(Q \Vert P) = H(Q) + D(Q \Vert P)$. -/
theorem pmfCrossEntropy2_eq_pmfEntropy2_add_pmfKLDiv2_of_support {Q P : PMF α}
    (hQP : SuppLe Q P) :
    pmfCrossEntropy2 Q P = pmfEntropy2 Q + pmfKLDiv2 Q P := by
  rw [pmfCrossEntropy2_def, pmfEntropy2_def, pmfKLDiv2_def, ← Finset.sum_neg_distrib,
    ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hQx : Q x = 0
  · simp [hQx]
  · have hQtr : (Q x).toReal ≠ 0 := (ENNReal.toReal_pos hQx (Q.apply_ne_top x)).ne'
    have hPx : P x ≠ 0 := fun h ↦ hQx (hQP x h)
    have hPtr : (P x).toReal ≠ 0 := (ENNReal.toReal_pos hPx (P.apply_ne_top x)).ne'
    rw [Real.logb, Real.logb, Real.logb, Real.log_div hQtr hPtr]; ring

/-- When $P$ has full support, $H(Q \Vert P) = H(Q) + D(Q \Vert P)$. -/
theorem pmfCrossEntropy2_eq_pmfEntropy2_add_pmfKLDiv2 {Q P : PMF α} (hP : ∀ x, P x ≠ 0) :
    pmfCrossEntropy2 Q P = pmfEntropy2 Q + pmfKLDiv2 Q P :=
  pmfCrossEntropy2_eq_pmfEntropy2_add_pmfKLDiv2_of_support (SuppLe_of_fullSupport hP)

/-- Cross-entropy difference identity
$H(Q \Vert P) - H(Q' \Vert P) = \sum_{x \in \alpha} (Q(x) - Q'(x)) \log_2 (1 / P(x))$. -/
theorem pmfCrossEntropy2_sub_pmfCrossEntropy2 (Q Q' P : PMF α) :
    pmfCrossEntropy2 Q P - pmfCrossEntropy2 Q' P =
      ∑ x : α, ((Q x).toReal - (Q' x).toReal) * Real.logb 2 (1 / (P x).toReal) := by
  rw [pmfCrossEntropy2_def, pmfCrossEntropy2_def, neg_sub_neg, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun x _ ↦ by rw [one_div, Real.logb_inv]; ring

end UnconditionalMeasures

/-! ### 2. Joint, marginal, and conditional distributions on `PMF (α × β)` -/

section JointAndConditional

variable {α β : Type*}

/-- Conditional support containment $V \ll_{Q_Y} W$: on every fiber $y \in \beta$ with
$Q_Y(y) \ne 0$, $\mathrm{supp}(V(\cdot \mid y)) \subseteq \mathrm{supp}(W(\cdot \mid y))$. -/
def CondSuppLe (V W : β → PMF α) (Q_Y : PMF β) : Prop :=
  ∀ y : β, Q_Y y ≠ 0 → SuppLe (V y) (W y)

/-- Definitional unfolding of `CondSuppLe`. -/
lemma CondSuppLe_def (V W : β → PMF α) (Q_Y : PMF β) :
    CondSuppLe V W Q_Y = (∀ y : β, Q_Y y ≠ 0 → SuppLe (V y) (W y)) := rfl

/-- Reflexivity of `CondSuppLe`. -/
lemma CondSuppLe_refl (W : β → PMF α) (Q_Y : PMF β) : CondSuppLe W W Q_Y :=
  fun _ _ _ h ↦ h

/-- Joint probability mass function $(Q_Y V)(x, y) = Q_Y(y) V(x \mid y)$ on $\alpha \times \beta$
induced by a $Y$-marginal `Q_Y : PMF β` and a conditional kernel `V : β → PMF α`. -/
def jointOfCondPMF (Q_Y : PMF β) (V : β → PMF α) : PMF (α × β) :=
  ⟨fun z ↦ Q_Y z.2 * V z.2 z.1, CompleteLattice.summable.hasSum_iff.2 <| by
    rw [_root_.tsum_prod', _root_.tsum_comm]
    simp only [ENNReal.tsum_mul_left, PMF.tsum_coe, mul_one]⟩

/-- Definitional unfolding of `jointOfCondPMF`. -/
lemma jointOfCondPMF_def (Q_Y : PMF β) (V : β → PMF α) :
    (jointOfCondPMF Q_Y V : α × β → ℝ≥0∞) = fun z ↦ Q_Y z.2 * V z.2 z.1 := rfl

/-- Pointwise evaluation of `jointOfCondPMF Q_Y V` at `z : α × β`. -/
@[simp, grind =] lemma jointOfCondPMF_apply (Q_Y : PMF β) (V : β → PMF α) (z : α × β) :
    jointOfCondPMF Q_Y V z = Q_Y z.2 * V z.2 z.1 := rfl

/-- Real-valued pointwise evaluation of `jointOfCondPMF Q_Y V`. -/
@[grind =] lemma toReal_jointOfCondPMF_apply (Q_Y : PMF β) (V : β → PMF α) (z : α × β) :
    (jointOfCondPMF Q_Y V z).toReal = (Q_Y z.2).toReal * (V z.2 z.1).toReal := by
  rw [jointOfCondPMF_apply, ENNReal.toReal_mul]

/-- The second marginal of `jointOfCondPMF Q_Y V` is `Q_Y`. -/
@[simp, grind =] theorem map_snd_jointOfCondPMF (Q_Y : PMF β) (V : β → PMF α) :
    (jointOfCondPMF Q_Y V).map Prod.snd = Q_Y := by
  ext y; rw [PMF.map_snd_apply]
  simp only [jointOfCondPMF_apply, ENNReal.tsum_mul_left, PMF.tsum_coe, mul_one]

/-- Support containment for joint distributions factors into marginal and conditional support
containment. -/
theorem suppLe_jointOfCondPMF_iff {Q_Y P_Y : PMF β} {V W : β → PMF α} :
    SuppLe (jointOfCondPMF Q_Y V) (jointOfCondPMF P_Y W) ↔
      SuppLe Q_Y P_Y ∧ CondSuppLe V W Q_Y := by
  refine ⟨fun h ↦ ⟨fun y hPy ↦ ?_, fun y hQy x hWyx ↦ ?_⟩, fun ⟨hM, hC⟩ ⟨x, y⟩ hPW ↦ ?_⟩
  · obtain ⟨x₀, hx₀⟩ := (V y).support_nonempty
    have hmul : Q_Y y * V y x₀ = 0 := h (x₀, y) (by simp [hPy])
    exact (mul_eq_zero.mp hmul).resolve_right ((V y).mem_support_iff x₀ |>.mp hx₀)
  · have hmul : Q_Y y * V y x = 0 := h (x, y) (by simp [hWyx])
    exact (mul_eq_zero.mp hmul).resolve_left hQy
  · rw [jointOfCondPMF_apply] at hPW ⊢
    rcases mul_eq_zero.mp hPW with hPy | hWyx
    · rw [hM y hPy, zero_mul]
    · by_cases hQy : Q_Y y = 0
      · rw [hQy, zero_mul]
      · rw [hC y hQy x hWyx, mul_zero]

section FiniteFirstFactor

variable [Fintype α] [Nonempty α]

/-- Conditional distribution $P_{X \mid Y}(\cdot \mid y)$ of $X$ given $Y = y$ extracted from a
joint distribution `P_XY : PMF (α × β)`: equals $P_{XY}(x, y) / P_Y(y)$ when
$P_Y(y) = (P_{XY}.\mathrm{map}\,\mathrm{Prod.snd})(y) \ne 0$, and `PMF.uniformFintype α`
otherwise. -/
def condXGivenYPMF (P_XY : PMF (α × β)) (y : β) : PMF α := by
  classical
  exact if hy : (P_XY.map Prod.snd) y ≠ 0 then
    PMF.ofFintype (fun x ↦ P_XY (x, y) / (P_XY.map Prod.snd) y) (by
      simp only [div_eq_mul_inv, ← Finset.sum_mul, ← PMF.map_snd_apply_fintype]
      exact ENNReal.mul_inv_cancel hy ((P_XY.map Prod.snd).apply_ne_top y))
  else PMF.uniformFintype α

/-- Definitional unfolding of `condXGivenYPMF`. -/
lemma condXGivenYPMF_def (P_XY : PMF (α × β)) (y : β) :
    condXGivenYPMF P_XY y = by
      classical
      exact if hy : (P_XY.map Prod.snd) y ≠ 0 then
        PMF.ofFintype (fun x ↦ P_XY (x, y) / (P_XY.map Prod.snd) y) (by
          simp only [div_eq_mul_inv, ← Finset.sum_mul, ← PMF.map_snd_apply_fintype]
          exact ENNReal.mul_inv_cancel hy ((P_XY.map Prod.snd).apply_ne_top y))
      else PMF.uniformFintype α := rfl

/-- Pointwise evaluation of `condXGivenYPMF P_XY y x` when `(P_XY.map Prod.snd) y ≠ 0`. -/
lemma condXGivenYPMF_apply_of_ne_zero {P_XY : PMF (α × β)} {y : β}
    (hy : (P_XY.map Prod.snd) y ≠ 0) (x : α) :
    condXGivenYPMF P_XY y x = P_XY (x, y) / (P_XY.map Prod.snd) y := by
  rw [condXGivenYPMF_def, dite_eq_left hy]; rfl

/-- Real-valued pointwise evaluation of `condXGivenYPMF P_XY y x` when
`(P_XY.map Prod.snd) y ≠ 0`. -/
lemma toReal_condXGivenYPMF_apply_of_ne_zero {P_XY : PMF (α × β)} {y : β}
    (hy : (P_XY.map Prod.snd) y ≠ 0) (x : α) :
    (condXGivenYPMF P_XY y x).toReal =
      (P_XY (x, y)).toReal / ((P_XY.map Prod.snd) y).toReal := by
  rw [condXGivenYPMF_apply_of_ne_zero hy, ENNReal.toReal_div]

/-- Reassembling a joint distribution `P_XY` from its second marginal `P_XY.map Prod.snd` and
its conditional kernel `condXGivenYPMF P_XY` recovers `P_XY`. -/
@[simp, grind =] theorem jointOfCondPMF_snd_condXGivenYPMF (P_XY : PMF (α × β)) :
    jointOfCondPMF (P_XY.map Prod.snd) (condXGivenYPMF P_XY) = P_XY := by
  ext ⟨x, y⟩; rw [jointOfCondPMF_apply]
  by_cases hy : (P_XY.map Prod.snd) y = 0
  · have hsum : ∑ x' : α, P_XY (x', y) = 0 := by rw [← PMF.map_snd_apply_fintype, hy]
    have hxy : P_XY (x, y) = 0 :=
      le_antisymm ((Finset.single_le_sum (fun _ _ ↦ zero_le) (Finset.mem_univ x)).trans_eq hsum)
        zero_le
    simp [hy, hxy]
  · rw [condXGivenYPMF_apply_of_ne_zero hy,
      ENNReal.mul_div_cancel hy ((P_XY.map Prod.snd).apply_ne_top y)]

/-- Conditioning `jointOfCondPMF Q_Y V` at any $y \in \beta$ with $Q_Y(y) \ne 0$ recovers $V(y)$. -/
theorem condXGivenYPMF_jointOfCondPMF {Q_Y : PMF β} (V : β → PMF α) {y : β} (hy : Q_Y y ≠ 0) :
    condXGivenYPMF (jointOfCondPMF Q_Y V) y = V y := by
  have hy' : ((jointOfCondPMF Q_Y V).map Prod.snd) y ≠ 0 := by rwa [map_snd_jointOfCondPMF]
  ext x
  rw [condXGivenYPMF_apply_of_ne_zero hy', map_snd_jointOfCondPMF, jointOfCondPMF_apply,
    mul_comm (Q_Y y), ENNReal.mul_div_cancel_right hy (Q_Y.apply_ne_top y)]

/-- Extracting conditional support containment from joint support containment `SuppLe Q P_XY`. -/
theorem condSuppLe_of_suppLe {Q P_XY : PMF (α × β)} (hQP : SuppLe Q P_XY) :
    CondSuppLe (condXGivenYPMF Q) (condXGivenYPMF P_XY) (Q.map Prod.snd) := by
  intro y hQy x hWyx
  have hPy : (P_XY.map Prod.snd) y ≠ 0 := by
    intro hPy0
    apply hQy
    rw [PMF.map_snd_apply, tsum_eq_zero_iff] at hPy0 ⊢
    exact fun x' ↦ hQP (x', y) (hPy0 x')
  rw [condXGivenYPMF_apply_of_ne_zero hPy, ENNReal.div_eq_zero_iff] at hWyx
  have hPxy : P_XY (x, y) = 0 := hWyx.resolve_right ((P_XY.map Prod.snd).apply_ne_top y)
  rw [condXGivenYPMF_apply_of_ne_zero hQy, hQP (x, y) hPxy, ENNReal.zero_div]

end FiniteFirstFactor

/-- Extracting marginal support containment from joint support containment `SuppLe Q P_XY`. -/
theorem suppLe_map_snd_of_suppLe {Q P_XY : PMF (α × β)} (hQP : SuppLe Q P_XY) :
    SuppLe (Q.map Prod.snd) (P_XY.map Prod.snd) := by
  intro y hPy
  rw [PMF.map_snd_apply, tsum_eq_zero_iff] at hPy ⊢
  exact fun x ↦ hQP (x, y) (hPy x)

section ConditionalMeasures

variable [Fintype α] [Fintype β]

section WithNonempty

variable [Nonempty α]

/-- Base-2 conditional Shannon entropy
$H_{P_{XY}}(X \mid Y) = \sum_{y \in \beta} P_Y(y) H(P_{X \mid Y}(\cdot \mid y))$ of a joint
probability mass function `P_XY : PMF (α × β)`. -/
def condEntropy2 (P_XY : PMF (α × β)) : ℝ :=
  ∑ y : β, ((P_XY.map Prod.snd) y).toReal * pmfEntropy2 (condXGivenYPMF P_XY y)

/-- Definitional unfolding of `condEntropy2`. -/
lemma condEntropy2_def (P_XY : PMF (α × β)) :
    condEntropy2 P_XY =
      ∑ y : β, ((P_XY.map Prod.snd) y).toReal * pmfEntropy2 (condXGivenYPMF P_XY y) := rfl

/-- Base-2 conditional entropy of `jointOfCondPMF Q_Y V` equals
$\sum_{y \in \beta} Q_Y(y) H(V(\cdot \mid y))$. -/
@[simp, grind =] theorem condEntropy2_jointOfCondPMF (Q_Y : PMF β) (V : β → PMF α) :
    condEntropy2 (jointOfCondPMF Q_Y V) = ∑ y : β, (Q_Y y).toReal * pmfEntropy2 (V y) := by
  rw [condEntropy2_def, map_snd_jointOfCondPMF]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  by_cases hy : Q_Y y = 0 <;> [simp [hy]; rw [condXGivenYPMF_jointOfCondPMF V hy]]

/-- Base-2 conditional Shannon entropy is nonnegative. -/
theorem condEntropy2_nonneg (P_XY : PMF (α × β)) : 0 ≤ condEntropy2 P_XY :=
  Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg (pmfEntropy2_nonneg _)

/-- Base-2 conditional Shannon entropy is bounded above by $\log_2 |\alpha|$. -/
theorem condEntropy2_le_logb_card (P_XY : PMF (α × β)) :
    condEntropy2 P_XY ≤ Real.logb 2 (Fintype.card α) := by
  calc
    condEntropy2 P_XY =
        ∑ y : β, ((P_XY.map Prod.snd) y).toReal * pmfEntropy2 (condXGivenYPMF P_XY y) := rfl
    _ ≤ ∑ y : β, ((P_XY.map Prod.snd) y).toReal * Real.logb 2 (Fintype.card α) :=
      Finset.sum_le_sum fun y _ ↦
        mul_le_mul_of_nonneg_left (pmfEntropy2_le_logb_card _) ENNReal.toReal_nonneg
    _ = Real.logb 2 (Fintype.card α) := by
      rw [← Finset.sum_mul, (P_XY.map Prod.snd).sum_toReal_eq_one, one_mul]

/-- Joint-sum formula for base-2 conditional Shannon entropy:
$H_{P_{XY}}(X \mid Y) = -\sum_{(x, y) \in \alpha \times \beta} P_{XY}(x, y)
\log_2 P_{X \mid Y}(x \mid y)$. -/
theorem condEntropy2_eq_sum (P_XY : PMF (α × β)) :
    condEntropy2 P_XY =
      -∑ z : α × β, (P_XY z).toReal * Real.logb 2 (condXGivenYPMF P_XY z.2 z.1).toReal := by
  rw [condEntropy2_def, Fintype.sum_prod_type_right, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [pmfEntropy2_def, mul_neg, Finset.mul_sum]; congr 1
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hxy : P_XY (x, y) = (P_XY.map Prod.snd) y * condXGivenYPMF P_XY y x := by
    conv_lhs => rw [← jointOfCondPMF_snd_condXGivenYPMF P_XY, jointOfCondPMF_apply]
  rw [hxy, ENNReal.toReal_mul, mul_assoc]

end WithNonempty

/-- Base-2 conditional Kullback–Leibler divergence
$D(V \Vert W \mid Q_Y) = \sum_{y \in \beta} Q_Y(y) D(V(\cdot \mid y) \Vert W(\cdot \mid y))$
between conditional kernels `V, W : β → PMF α` averaged over `Q_Y : PMF β`. -/
def condKLDiv2 (V W : β → PMF α) (Q_Y : PMF β) : ℝ :=
  ∑ y : β, (Q_Y y).toReal * pmfKLDiv2 (V y) (W y)

/-- Definitional unfolding of `condKLDiv2`. -/
lemma condKLDiv2_def (V W : β → PMF α) (Q_Y : PMF β) :
    condKLDiv2 V W Q_Y = ∑ y : β, (Q_Y y).toReal * pmfKLDiv2 (V y) (W y) := rfl

/-- Base-2 conditional KL divergence of a conditional kernel with itself vanishes. -/
@[simp, grind =] theorem condKLDiv2_self (V : β → PMF α) (Q_Y : PMF β) :
    condKLDiv2 V V Q_Y = 0 := by simp [condKLDiv2_def]

/-- Base-2 conditional KL divergence $D(V \Vert W \mid Q_Y)$ is nonnegative under conditional
support containment `CondSuppLe V W Q_Y`. -/
theorem condKLDiv2_nonneg_of_support {V W : β → PMF α} {Q_Y : PMF β} (hVW : CondSuppLe V W Q_Y) :
    0 ≤ condKLDiv2 V W Q_Y :=
  Finset.sum_nonneg fun y _ ↦ by
    by_cases hy : Q_Y y = 0
    · simp [hy]
    · exact mul_nonneg ENNReal.toReal_nonneg (pmfKLDiv2_nonneg_of_support (hVW y hy))

/-- Base-2 conditional KL divergence $D(V \Vert W \mid Q_Y)$ is nonnegative when each $W(y)$ has
full support. -/
theorem condKLDiv2_nonneg {V W : β → PMF α} {Q_Y : PMF β} (hW : ∀ y x, W y x ≠ 0) :
    0 ≤ condKLDiv2 V W Q_Y :=
  condKLDiv2_nonneg_of_support fun y _ ↦ SuppLe_of_fullSupport (hW y)

/-- Under `CondSuppLe V W Q_Y`, $D(V \Vert W \mid Q_Y) = 0$ if and only if $V(y) = W(y)$ for every
$y$ with $Q_Y(y) \ne 0$. -/
theorem condKLDiv2_eq_zero_iff_of_support {V W : β → PMF α} {Q_Y : PMF β}
    (hVW : CondSuppLe V W Q_Y) :
    condKLDiv2 V W Q_Y = 0 ↔ ∀ y : β, Q_Y y ≠ 0 → V y = W y := by
  rw [condKLDiv2_def, Finset.sum_eq_zero_iff_of_nonneg fun y _ ↦ by
    by_cases hy : Q_Y y = 0
    · simp [hy]
    · exact mul_nonneg ENNReal.toReal_nonneg (pmfKLDiv2_nonneg_of_support (hVW y hy))]
  refine ⟨fun h y hy ↦ ?_, fun h y _ ↦ ?_⟩
  · have hQy : (Q_Y y).toReal ≠ 0 := (ENNReal.toReal_pos hy (Q_Y.apply_ne_top y)).ne'
    have hkl : pmfKLDiv2 (V y) (W y) = 0 :=
      (mul_eq_zero.mp (h y (Finset.mem_univ y))).resolve_left hQy
    exact (pmfKLDiv2_eq_zero_iff_of_support (hVW y hy)).mp hkl
  · by_cases hy : Q_Y y = 0
    · simp [hy]
    · rw [h y hy, pmfKLDiv2_self, mul_zero]

/-- Chain rule for base-2 Kullback–Leibler divergence on joint distributions under support
containment `SuppLe Q_Y P_Y` and `CondSuppLe V W Q_Y`:
$D(Q_Y V \Vert P_Y W) = D(Q_Y \Vert P_Y) + D(V \Vert W \mid Q_Y)$. -/
theorem pmfKLDiv2_jointOfCondPMF_of_support {Q_Y P_Y : PMF β} {V W : β → PMF α}
    (hQP : SuppLe Q_Y P_Y) (hVW : CondSuppLe V W Q_Y) :
    pmfKLDiv2 (jointOfCondPMF Q_Y V) (jointOfCondPMF P_Y W) =
      pmfKLDiv2 Q_Y P_Y + condKLDiv2 V W Q_Y := by
  rw [pmfKLDiv2_def, Fintype.sum_prod_type_right, pmfKLDiv2_def, condKLDiv2_def,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  by_cases hQy : Q_Y y = 0
  · simp [hQy]
  · have hQtr : (Q_Y y).toReal ≠ 0 := (ENNReal.toReal_pos hQy (Q_Y.apply_ne_top y)).ne'
    have hPy : P_Y y ≠ 0 := fun h ↦ hQy (hQP y h)
    have hPYtr : (P_Y y).toReal ≠ 0 := (ENNReal.toReal_pos hPy (P_Y.apply_ne_top y)).ne'
    have hterm : ∀ x : α,
        (jointOfCondPMF Q_Y V (x, y)).toReal *
            Real.logb 2 ((jointOfCondPMF Q_Y V (x, y)).toReal /
              (jointOfCondPMF P_Y W (x, y)).toReal) =
          (Q_Y y).toReal * (V y x).toReal * Real.logb 2 ((Q_Y y).toReal / (P_Y y).toReal) +
            (Q_Y y).toReal * ((V y x).toReal * Real.logb 2 ((V y x).toReal / (W y x).toReal)) :=
      fun x ↦ by
        rw [toReal_jointOfCondPMF_apply, toReal_jointOfCondPMF_apply]
        by_cases hVx : V y x = 0
        · simp [hVx]
        · have hVtr : (V y x).toReal ≠ 0 := (ENNReal.toReal_pos hVx ((V y).apply_ne_top x)).ne'
          have hWx : W y x ≠ 0 := fun h ↦ hVx (hVW y hQy x h)
          have hWtr : (W y x).toReal ≠ 0 := (ENNReal.toReal_pos hWx ((W y).apply_ne_top x)).ne'
          rw [mul_div_mul_comm, Real.logb, Real.logb, Real.logb,
            Real.log_mul (div_ne_zero hQtr hPYtr) (div_ne_zero hVtr hWtr)]; ring
    simp_rw [hterm]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← pmfKLDiv2_def,
      show ∑ x : α, (Q_Y y).toReal * (V y x).toReal *
          Real.logb 2 ((Q_Y y).toReal / (P_Y y).toReal) =
        (Q_Y y).toReal * (∑ x : α, (V y x).toReal) *
          Real.logb 2 ((Q_Y y).toReal / (P_Y y).toReal) by
        rw [Finset.mul_sum, Finset.sum_mul],
      (V y).sum_toReal_eq_one, mul_one]

/-- Base-2 conditional cross-entropy
$H(V \Vert W \mid Q_Y) = \sum_{y \in \beta} Q_Y(y) H(V(\cdot \mid y) \Vert W(\cdot \mid y))$
between conditional kernels `V, W : β → PMF α` averaged over `Q_Y : PMF β`. -/
def condCrossEntropy2 (V W : β → PMF α) (Q_Y : PMF β) : ℝ :=
  ∑ y : β, (Q_Y y).toReal * pmfCrossEntropy2 (V y) (W y)

/-- Definitional unfolding of `condCrossEntropy2`. -/
lemma condCrossEntropy2_def (V W : β → PMF α) (Q_Y : PMF β) :
    condCrossEntropy2 V W Q_Y = ∑ y : β, (Q_Y y).toReal * pmfCrossEntropy2 (V y) (W y) := rfl

/-- Base-2 conditional cross-entropy of a conditional kernel `V` with itself under `Q_Y` equals the
conditional Shannon entropy `condEntropy2 (jointOfCondPMF Q_Y V)`. -/
@[simp, grind =] theorem condCrossEntropy2_self [Nonempty α] (V : β → PMF α) (Q_Y : PMF β) :
    condCrossEntropy2 V V Q_Y = condEntropy2 (jointOfCondPMF Q_Y V) := by
  rw [condCrossEntropy2_def, condEntropy2_jointOfCondPMF]; simp

/-- Conditional cross-entropy decomposition under `CondSuppLe V W Q_Y`:
$H(V \Vert W \mid Q_Y) = H_{Q_Y V}(X \mid Y) + D(V \Vert W \mid Q_Y)$. -/
theorem condCrossEntropy2_eq_condEntropy2_add_condKLDiv2_of_support [Nonempty α]
    {V W : β → PMF α} {Q_Y : PMF β} (hVW : CondSuppLe V W Q_Y) :
    condCrossEntropy2 V W Q_Y = condEntropy2 (jointOfCondPMF Q_Y V) + condKLDiv2 V W Q_Y := by
  rw [condCrossEntropy2_def, condEntropy2_jointOfCondPMF, condKLDiv2_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  by_cases hy : Q_Y y = 0
  · simp [hy]
  · rw [pmfCrossEntropy2_eq_pmfEntropy2_add_pmfKLDiv2_of_support (hVW y hy), mul_add]

/-- Conditional cross-entropy difference identity. -/
theorem condCrossEntropy2_sub_condCrossEntropy2 (V V' W : β → PMF α) (Q_Y : PMF β) :
    condCrossEntropy2 V W Q_Y - condCrossEntropy2 V' W Q_Y =
      ∑ y : β, (Q_Y y).toReal *
        ∑ x : α, ((V y x).toReal - (V' y x).toReal) * Real.logb 2 (1 / (W y x).toReal) := by
  rw [condCrossEntropy2_def, condCrossEntropy2_def, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun y _ ↦ by rw [← mul_sub, pmfCrossEntropy2_sub_pmfCrossEntropy2]

end ConditionalMeasures

end JointAndConditional

/-! ### 3. Tilted distributions and support-generalized Pythagorean identities -/

section TiltedDistributions

variable {α β : Type*} [Fintype α]

/-- Partition function $Z(P, \lambda) = \sum_{x \in \alpha} P(x)^\lambda$ of the tilted
distribution $P^{(\lambda)}$. -/
def tiltPartitionPMF (P : PMF α) (lam : ℝ) : ℝ := ∑ x : α, (P x).toReal ^ lam

/-- Definitional unfolding of `tiltPartitionPMF`. -/
lemma tiltPartitionPMF_def (P : PMF α) (lam : ℝ) :
    tiltPartitionPMF P lam = ∑ x : α, (P x).toReal ^ lam := rfl

/-- The tilted partition function $Z(P, \lambda)$ is strictly positive for all `P` and `lam`. -/
theorem tiltPartitionPMF_pos (P : PMF α) (lam : ℝ) : 0 < tiltPartitionPMF P lam := by
  obtain ⟨x₀, hx₀⟩ := P.support_nonempty
  have hx₀_pos : 0 < (P x₀).toReal :=
    ENNReal.toReal_pos ((P.mem_support_iff x₀).mp hx₀) (P.apply_ne_top x₀)
  exact (Real.rpow_pos_of_pos hx₀_pos lam).trans_le
    (Finset.single_le_sum (fun x _ ↦ Real.rpow_nonneg ENNReal.toReal_nonneg lam)
      (Finset.mem_univ x₀))

/-- At $\lambda = 1$, the tilted partition function equals $1$. -/
@[simp, grind =] theorem tiltPartitionPMF_one (P : PMF α) : tiltPartitionPMF P 1 = 1 := by
  simp [tiltPartitionPMF_def]

/-- Power-tilted probability mass function
$P^{(\lambda)}(x) = P(x)^\lambda / \sum_{x' \in \alpha} P(x')^\lambda$ on a finite type `α`. -/
def tiltedPMF (P : PMF α) (lam : ℝ) : PMF α :=
  PMF.ofFintype (fun x ↦ ENNReal.ofReal ((P x).toReal ^ lam / tiltPartitionPMF P lam)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun x _ ↦
      div_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg lam) (tiltPartitionPMF_pos P lam).le,
      ← Finset.sum_div, ← tiltPartitionPMF_def, div_self (tiltPartitionPMF_pos P lam).ne',
      ENNReal.ofReal_one])

/-- Definitional unfolding of `tiltedPMF`. -/
lemma tiltedPMF_def (P : PMF α) (lam : ℝ) :
    tiltedPMF P lam =
      PMF.ofFintype (fun x ↦ ENNReal.ofReal ((P x).toReal ^ lam / tiltPartitionPMF P lam)) (by
        rw [← ENNReal.ofReal_sum_of_nonneg fun x _ ↦
          div_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg lam) (tiltPartitionPMF_pos P lam).le,
          ← Finset.sum_div, ← tiltPartitionPMF_def, div_self (tiltPartitionPMF_pos P lam).ne',
          ENNReal.ofReal_one]) := rfl

/-- Pointwise evaluation of `tiltedPMF P lam` at `x : α`. -/
@[simp, grind =] lemma tiltedPMF_apply (P : PMF α) (lam : ℝ) (x : α) :
    tiltedPMF P lam x = ENNReal.ofReal ((P x).toReal ^ lam / tiltPartitionPMF P lam) := rfl

/-- Real-valued pointwise evaluation of `tiltedPMF P lam` at `x : α`. -/
@[grind =] lemma toReal_tiltedPMF_apply (P : PMF α) (lam : ℝ) (x : α) :
    (tiltedPMF P lam x).toReal = (P x).toReal ^ lam / tiltPartitionPMF P lam :=
  ENNReal.toReal_ofReal
    (div_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg lam) (tiltPartitionPMF_pos P lam).le)

/-- Tilting at $\lambda = 1$ recovers the original distribution `P`. -/
@[simp, grind =] theorem tiltedPMF_one (P : PMF α) : tiltedPMF P 1 = P := by
  ext x; simp [ENNReal.ofReal_toReal (P.apply_ne_top x)]

/-- For $\lambda \ne 0$, $P^{(\lambda)}$ has the exact same support as $P$:
$P^{(\lambda)}(x) = 0 \iff P(x) = 0$. -/
theorem tiltedPMF_apply_eq_zero_iff (P : PMF α) {lam : ℝ} (hlam : lam ≠ 0) (x : α) :
    tiltedPMF P lam x = 0 ↔ P x = 0 := by
  rw [tiltedPMF_apply, ENNReal.ofReal_eq_zero]
  constructor
  · intro h
    by_contra hPx
    have hpos : 0 < (P x).toReal ^ lam / tiltPartitionPMF P lam :=
      div_pos (Real.rpow_pos_of_pos (ENNReal.toReal_pos hPx (P.apply_ne_top x)) lam)
        (tiltPartitionPMF_pos P lam)
    linarith
  · intro hPx
    rw [hPx, ENNReal.toReal_zero, Real.zero_rpow hlam, zero_div]

/-- For $\lambda \ne 0$, `SuppLe (tiltedPMF P lam) P`. -/
lemma suppLe_tiltedPMF_self (P : PMF α) {lam : ℝ} (hlam : lam ≠ 0) :
    SuppLe (tiltedPMF P lam) P := fun x hx ↦ (tiltedPMF_apply_eq_zero_iff P hlam x).mpr hx

/-- For $\lambda \ne 0$, `SuppLe Q (tiltedPMF P lam)` holds whenever `SuppLe Q P`. -/
lemma suppLe_tiltedPMF_of_suppLe {Q P : PMF α} (hQP : SuppLe Q P) {lam : ℝ} (hlam : lam ≠ 0) :
    SuppLe Q (tiltedPMF P lam) :=
  fun x hx ↦ hQP x ((tiltedPMF_apply_eq_zero_iff P hlam x).mp hx)

/-- If $P$ has full support, then $P^{(\lambda)}$ has full support for every
$\lambda \in \mathbb{R}$. -/
theorem tiltedPMF_apply_ne_zero {P : PMF α} (hP : ∀ x, P x ≠ 0) (lam : ℝ) (x : α) :
    tiltedPMF P lam x ≠ 0 := by
  rw [tiltedPMF_apply, ne_eq, ENNReal.ofReal_eq_zero, not_le]
  exact div_pos (Real.rpow_pos_of_pos (ENNReal.toReal_pos (hP x) (P.apply_ne_top x)) lam)
    (tiltPartitionPMF_pos P lam)

private lemma logb_toReal_tiltedPMF_of_ne_zero {P : PMF α} {x : α} (hPx : P x ≠ 0) (lam : ℝ) :
    Real.logb 2 (tiltedPMF P lam x).toReal =
      lam * Real.logb 2 (P x).toReal - Real.logb 2 (tiltPartitionPMF P lam) := by
  have hPpos : 0 < (P x).toReal := ENNReal.toReal_pos hPx (P.apply_ne_top x)
  have hZ : 0 < tiltPartitionPMF P lam := tiltPartitionPMF_pos P lam
  rw [toReal_tiltedPMF_apply, Real.logb, Real.logb, Real.logb,
    Real.log_div (Real.rpow_pos_of_pos hPpos lam).ne' hZ.ne', Real.log_rpow hPpos]; ring

/-- **Unconditional cross-entropy tilting identity** (support-generalized): for $\lambda \ne 0$
and $\mathrm{supp}(Q) \subseteq \mathrm{supp}(P)$,
$H(P^{(\lambda)}) - H(Q) = D(Q \Vert P^{(\lambda)}) + \lambda (H(P^{(\lambda)} \Vert P) -
H(Q \Vert P))$. -/
theorem pmfEntropy2_tiltedPMF_sub {Q P : PMF α} (hQP : SuppLe Q P) {lam : ℝ} (hlam : lam ≠ 0) :
    pmfEntropy2 (tiltedPMF P lam) - pmfEntropy2 Q =
      pmfKLDiv2 Q (tiltedPMF P lam) +
        lam * (pmfCrossEntropy2 (tiltedPMF P lam) P - pmfCrossEntropy2 Q P) := by
  have hQPlam : SuppLe Q (tiltedPMF P lam) := suppLe_tiltedPMF_of_suppLe hQP hlam
  have hcross_diff : pmfCrossEntropy2 Q (tiltedPMF P lam) -
      pmfCrossEntropy2 (tiltedPMF P lam) (tiltedPMF P lam) =
        lam * (pmfCrossEntropy2 Q P - pmfCrossEntropy2 (tiltedPMF P lam) P) := by
    rw [pmfCrossEntropy2_sub_pmfCrossEntropy2, pmfCrossEntropy2_sub_pmfCrossEntropy2,
      Finset.mul_sum]
    have hterm : ∀ x : α,
        ((Q x).toReal - (tiltedPMF P lam x).toReal) *
            Real.logb 2 (1 / (tiltedPMF P lam x).toReal) =
          lam * (((Q x).toReal - (tiltedPMF P lam x).toReal) *
            Real.logb 2 (1 / (P x).toReal)) +
          ((Q x).toReal - (tiltedPMF P lam x).toReal) *
            Real.logb 2 (tiltPartitionPMF P lam) := fun x ↦ by
      by_cases hPx : P x = 0
      · have hQx : Q x = 0 := hQP x hPx
        have hTx : tiltedPMF P lam x = 0 := (tiltedPMF_apply_eq_zero_iff P hlam x).mpr hPx
        simp [hQx, hTx]
      · rw [one_div, Real.logb_inv, one_div, Real.logb_inv,
          logb_toReal_tiltedPMF_of_ne_zero hPx lam]; ring
    simp_rw [hterm]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_sub_distrib, Q.sum_toReal_eq_one,
      (tiltedPMF P lam).sum_toReal_eq_one, sub_self, zero_mul, add_zero]
  rw [pmfCrossEntropy2_eq_pmfEntropy2_add_pmfKLDiv2_of_support hQPlam,
    pmfCrossEntropy2_self] at hcross_diff
  linarith

/-- **Unconditional Pythagorean KL identity for tilted distributions** (support-generalized):
for $\lambda \ne 0$ and $\mathrm{supp}(Q) \subseteq \mathrm{supp}(P)$,
$\lambda (D(Q \Vert P) - D(P^{(\lambda)} \Vert P)) = D(Q \Vert P^{(\lambda)}) +
(1 - \lambda) (H(Q) - H(P^{(\lambda)}))$. -/
theorem mul_pmfKLDiv2_sub_tiltedPMF {Q P : PMF α} (hQP : SuppLe Q P) {lam : ℝ} (hlam : lam ≠ 0) :
    lam * (pmfKLDiv2 Q P - pmfKLDiv2 (tiltedPMF P lam) P) =
      pmfKLDiv2 Q (tiltedPMF P lam) +
        (1 - lam) * (pmfEntropy2 Q - pmfEntropy2 (tiltedPMF P lam)) := by
  have hid := pmfEntropy2_tiltedPMF_sub hQP hlam
  rw [pmfCrossEntropy2_eq_pmfEntropy2_add_pmfKLDiv2_of_support hQP,
    pmfCrossEntropy2_eq_pmfEntropy2_add_pmfKLDiv2_of_support
      (suppLe_tiltedPMF_self P hlam)] at hid
  linarith

/-- Closed-form expression for the KL divergence of a tilted distribution from its base (valid
for any `P : PMF α` and $\lambda \ne 0$, without full-support assumptions):
$D(P^{(\lambda)} \Vert P) = \frac{1 - \lambda}{\lambda} H(P^{(\lambda)}) -
\frac{1}{\lambda} \log_2 Z(P, \lambda)$. -/
theorem pmfKLDiv2_tiltedPMF_eq (P : PMF α) {lam : ℝ} (hlam : lam ≠ 0) :
    pmfKLDiv2 (tiltedPMF P lam) P =
      ((1 - lam) / lam) * pmfEntropy2 (tiltedPMF P lam) -
        (1 / lam) * Real.logb 2 (tiltPartitionPMF P lam) := by
  have hmul : lam * pmfKLDiv2 (tiltedPMF P lam) P =
      (1 - lam) * pmfEntropy2 (tiltedPMF P lam) - Real.logb 2 (tiltPartitionPMF P lam) := by
    have hent : pmfEntropy2 (tiltedPMF P lam) =
        lam * pmfCrossEntropy2 (tiltedPMF P lam) P + Real.logb 2 (tiltPartitionPMF P lam) := by
      rw [pmfEntropy2_def, pmfCrossEntropy2_def]
      have hterm : ∀ x : α,
          (tiltedPMF P lam x).toReal * Real.logb 2 (tiltedPMF P lam x).toReal =
            lam * ((tiltedPMF P lam x).toReal * Real.logb 2 (P x).toReal) -
              (tiltedPMF P lam x).toReal * Real.logb 2 (tiltPartitionPMF P lam) := fun x ↦ by
        by_cases hPx : P x = 0
        · have hTx : tiltedPMF P lam x = 0 := (tiltedPMF_apply_eq_zero_iff P hlam x).mpr hPx
          simp [hTx]
        · rw [logb_toReal_tiltedPMF_of_ne_zero hPx lam]; ring
      simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
        (tiltedPMF P lam).sum_toReal_eq_one, one_mul]; ring
    rw [pmfCrossEntropy2_eq_pmfEntropy2_add_pmfKLDiv2_of_support
      (suppLe_tiltedPMF_self P hlam)] at hent
    linarith
  calc
    pmfKLDiv2 (tiltedPMF P lam) P = (lam * pmfKLDiv2 (tiltedPMF P lam) P) / lam := by
      rw [mul_div_cancel_left₀ _ hlam]
    _ = ((1 - lam) / lam) * pmfEntropy2 (tiltedPMF P lam) -
          (1 / lam) * Real.logb 2 (tiltPartitionPMF P lam) := by rw [hmul]; ring

/-- Conditional tilted kernel $W^{(\lambda)}(x \mid y) = (W(\cdot \mid y))^{(\lambda)}(x)$ obtained
by tilting each fiber distribution `W y : PMF α` with parameter `lam`. -/
def condTiltedPMF (W : β → PMF α) (lam : ℝ) (y : β) : PMF α := tiltedPMF (W y) lam

/-- Definitional unfolding of `condTiltedPMF`. -/
lemma condTiltedPMF_def (W : β → PMF α) (lam : ℝ) (y : β) :
    condTiltedPMF W lam y = tiltedPMF (W y) lam := rfl

/-- Evaluation of `condTiltedPMF W lam` at fiber `y : β`. -/
@[simp, grind =] lemma condTiltedPMF_apply (W : β → PMF α) (lam : ℝ) (y : β) :
    condTiltedPMF W lam y = tiltedPMF (W y) lam := rfl

/-- Conditional tilting at $\lambda = 1$ recovers the original kernel `W`. -/
@[simp, grind =] theorem condTiltedPMF_one (W : β → PMF α) : condTiltedPMF W 1 = W := by
  ext y x; simp

/-- For $\lambda \ne 0$, `CondSuppLe (condTiltedPMF W lam) W Q_Y` holds unconditionally. -/
lemma condSuppLe_condTiltedPMF_self (W : β → PMF α) (Q_Y : PMF β) {lam : ℝ} (hlam : lam ≠ 0) :
    CondSuppLe (condTiltedPMF W lam) W Q_Y :=
  fun y _ ↦ suppLe_tiltedPMF_self (W y) hlam

/-- For $\lambda \ne 0$, `CondSuppLe V (condTiltedPMF W lam) Q_Y` follows from
`CondSuppLe V W Q_Y`. -/
lemma condSuppLe_condTiltedPMF_of_condSuppLe {V W : β → PMF α} {Q_Y : PMF β}
    (hVW : CondSuppLe V W Q_Y) {lam : ℝ} (hlam : lam ≠ 0) :
    CondSuppLe V (condTiltedPMF W lam) Q_Y :=
  fun y hy ↦ suppLe_tiltedPMF_of_suppLe (hVW y hy) hlam

section ConditionalAndJointTilted

variable [Fintype β]

section ConditionalPythagorean

variable [Nonempty α]

/-- **Conditional cross-entropy tilting identity** (support-generalized): for $\lambda \ne 0$ and
`CondSuppLe V W Q_Y`,
$H_{Q_Y W^{(\lambda)}}(X \mid Y) - H_{Q_Y V}(X \mid Y) = D(V \Vert W^{(\lambda)} \mid Q_Y) +
\lambda (H(W^{(\lambda)} \Vert W \mid Q_Y) - H(V \Vert W \mid Q_Y))$. -/
theorem condEntropy2_condTiltedPMF_sub {V W : β → PMF α} {Q_Y : PMF β}
    (hVW : CondSuppLe V W Q_Y) {lam : ℝ} (hlam : lam ≠ 0) :
    condEntropy2 (jointOfCondPMF Q_Y (condTiltedPMF W lam)) -
        condEntropy2 (jointOfCondPMF Q_Y V) =
      condKLDiv2 V (condTiltedPMF W lam) Q_Y +
        lam * (condCrossEntropy2 (condTiltedPMF W lam) W Q_Y - condCrossEntropy2 V W Q_Y) := by
  rw [condEntropy2_jointOfCondPMF, condEntropy2_jointOfCondPMF, condKLDiv2_def,
    condCrossEntropy2_def, condCrossEntropy2_def, ← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  by_cases hy : Q_Y y = 0
  · simp [hy]
  · have h := pmfEntropy2_tiltedPMF_sub (hVW y hy) hlam
    rw [condTiltedPMF_apply, ← mul_sub, h]; ring

/-- **Conditional Pythagorean KL identity** (support-generalized): for $\lambda \ne 0$ and
`CondSuppLe V W Q_Y`,
$\lambda (D(V \Vert W \mid Q_Y) - D(W^{(\lambda)} \Vert W \mid Q_Y)) =
D(V \Vert W^{(\lambda)} \mid Q_Y) + (1 - \lambda) (H_{Q_Y V}(X \mid Y) -
H_{Q_Y W^{(\lambda)}}(X \mid Y))$. -/
theorem mul_condKLDiv2_sub_condTiltedPMF {V W : β → PMF α} {Q_Y : PMF β}
    (hVW : CondSuppLe V W Q_Y) {lam : ℝ} (hlam : lam ≠ 0) :
    lam * (condKLDiv2 V W Q_Y - condKLDiv2 (condTiltedPMF W lam) W Q_Y) =
      condKLDiv2 V (condTiltedPMF W lam) Q_Y +
        (1 - lam) * (condEntropy2 (jointOfCondPMF Q_Y V) -
          condEntropy2 (jointOfCondPMF Q_Y (condTiltedPMF W lam))) := by
  have hid := condEntropy2_condTiltedPMF_sub hVW hlam
  rw [condCrossEntropy2_eq_condEntropy2_add_condKLDiv2_of_support hVW,
    condCrossEntropy2_eq_condEntropy2_add_condKLDiv2_of_support
      (condSuppLe_condTiltedPMF_self W Q_Y hlam)] at hid
  linarith

end ConditionalPythagorean

/-- Partition function
$Z_Y(P_Y, W, \lambda) =
\sum_{y \in \beta} P_Y(y) (\sum_{x \in \alpha} W(x \mid y)^\lambda)^{1/\lambda}$
of the tilted $Y$-marginal distribution $Q_{Y, \lambda}$ in `\label{eqn: q_cond_exp}`. -/
def tiltedMarginalPartitionPMF (P_Y : PMF β) (W : β → PMF α) (lam : ℝ) : ℝ :=
  ∑ y : β, (P_Y y).toReal * (tiltPartitionPMF (W y) lam) ^ (1 / lam)

/-- Definitional unfolding of `tiltedMarginalPartitionPMF`. -/
lemma tiltedMarginalPartitionPMF_def (P_Y : PMF β) (W : β → PMF α) (lam : ℝ) :
    tiltedMarginalPartitionPMF P_Y W lam =
      ∑ y : β, (P_Y y).toReal * (tiltPartitionPMF (W y) lam) ^ (1 / lam) := rfl

/-- The tilted $Y$-marginal partition function is strictly positive for all `P_Y`, `W`, `lam`. -/
theorem tiltedMarginalPartitionPMF_pos (P_Y : PMF β) (W : β → PMF α) (lam : ℝ) :
    0 < tiltedMarginalPartitionPMF P_Y W lam := by
  obtain ⟨y₀, hy₀⟩ := P_Y.support_nonempty
  have hy₀_pos : 0 < (P_Y y₀).toReal :=
    ENNReal.toReal_pos ((P_Y.mem_support_iff y₀).mp hy₀) (P_Y.apply_ne_top y₀)
  have hterm_pos : 0 < (P_Y y₀).toReal * (tiltPartitionPMF (W y₀) lam) ^ (1 / lam) :=
    mul_pos hy₀_pos (Real.rpow_pos_of_pos (tiltPartitionPMF_pos (W y₀) lam) (1 / lam))
  exact hterm_pos.trans_le
    (Finset.single_le_sum (fun y _ ↦ mul_nonneg ENNReal.toReal_nonneg
      (Real.rpow_nonneg (tiltPartitionPMF_pos (W y) lam).le (1 / lam)))
      (Finset.mem_univ y₀))

/-- At $\lambda = 1$, `tiltedMarginalPartitionPMF P_Y W 1 = 1`. -/
@[simp, grind =] theorem tiltedMarginalPartitionPMF_one (P_Y : PMF β) (W : β → PMF α) :
    tiltedMarginalPartitionPMF P_Y W 1 = 1 := by simp [tiltedMarginalPartitionPMF_def]

/-- Tilted $Y$-marginal distribution
$Q_{Y, \lambda}(y) = P_Y(y) (\sum_x W(x \mid y)^\lambda)^{1/\lambda} / Z_Y(P_Y, W, \lambda)$
from Equation (2). -/
def tiltedMarginalPMF (P_Y : PMF β) (W : β → PMF α) (lam : ℝ) : PMF β :=
  PMF.ofFintype
    (fun y ↦ ENNReal.ofReal ((P_Y y).toReal * (tiltPartitionPMF (W y) lam) ^ (1 / lam) /
      tiltedMarginalPartitionPMF P_Y W lam))
    (by
      rw [← ENNReal.ofReal_sum_of_nonneg fun y _ ↦
        div_nonneg (mul_nonneg ENNReal.toReal_nonneg
          (Real.rpow_nonneg (tiltPartitionPMF_pos (W y) lam).le (1 / lam)))
          (tiltedMarginalPartitionPMF_pos P_Y W lam).le,
        ← Finset.sum_div, ← tiltedMarginalPartitionPMF_def,
        div_self (tiltedMarginalPartitionPMF_pos P_Y W lam).ne', ENNReal.ofReal_one])

/-- Definitional unfolding of `tiltedMarginalPMF`. -/
lemma tiltedMarginalPMF_def (P_Y : PMF β) (W : β → PMF α) (lam : ℝ) :
    tiltedMarginalPMF P_Y W lam =
      PMF.ofFintype
        (fun y ↦ ENNReal.ofReal ((P_Y y).toReal * (tiltPartitionPMF (W y) lam) ^ (1 / lam) /
          tiltedMarginalPartitionPMF P_Y W lam))
        (by
          rw [← ENNReal.ofReal_sum_of_nonneg fun y _ ↦
            div_nonneg (mul_nonneg ENNReal.toReal_nonneg
              (Real.rpow_nonneg (tiltPartitionPMF_pos (W y) lam).le (1 / lam)))
              (tiltedMarginalPartitionPMF_pos P_Y W lam).le,
            ← Finset.sum_div, ← tiltedMarginalPartitionPMF_def,
            div_self (tiltedMarginalPartitionPMF_pos P_Y W lam).ne', ENNReal.ofReal_one]) := rfl

/-- Pointwise evaluation of `tiltedMarginalPMF P_Y W lam` at `y : β`. -/
@[simp, grind =] lemma tiltedMarginalPMF_apply (P_Y : PMF β) (W : β → PMF α) (lam : ℝ) (y : β) :
    tiltedMarginalPMF P_Y W lam y =
      ENNReal.ofReal ((P_Y y).toReal * (tiltPartitionPMF (W y) lam) ^ (1 / lam) /
        tiltedMarginalPartitionPMF P_Y W lam) := rfl

/-- Real-valued pointwise evaluation of `tiltedMarginalPMF P_Y W lam` at `y : β`. -/
@[grind =] lemma toReal_tiltedMarginalPMF_apply (P_Y : PMF β) (W : β → PMF α) (lam : ℝ)
    (y : β) :
    (tiltedMarginalPMF P_Y W lam y).toReal =
      (P_Y y).toReal * (tiltPartitionPMF (W y) lam) ^ (1 / lam) /
        tiltedMarginalPartitionPMF P_Y W lam :=
  ENNReal.toReal_ofReal (div_nonneg (mul_nonneg ENNReal.toReal_nonneg
    (Real.rpow_nonneg (tiltPartitionPMF_pos (W y) lam).le (1 / lam)))
    (tiltedMarginalPartitionPMF_pos P_Y W lam).le)

/-- At $\lambda = 1$, `tiltedMarginalPMF P_Y W 1 = P_Y`. -/
@[simp, grind =] theorem tiltedMarginalPMF_one (P_Y : PMF β) (W : β → PMF α) :
    tiltedMarginalPMF P_Y W 1 = P_Y := by
  ext y; simp [ENNReal.ofReal_toReal (P_Y.apply_ne_top y)]

/-- `tiltedMarginalPMF P_Y W lam` has the exact same support as `P_Y` for every
$\lambda \in \mathbb{R}$. -/
theorem tiltedMarginalPMF_apply_eq_zero_iff (P_Y : PMF β) (W : β → PMF α) (lam : ℝ) (y : β) :
    tiltedMarginalPMF P_Y W lam y = 0 ↔ P_Y y = 0 := by
  rw [tiltedMarginalPMF_apply, ENNReal.ofReal_eq_zero]
  constructor
  · intro h
    by_contra hPy
    have hpos : 0 < (P_Y y).toReal * (tiltPartitionPMF (W y) lam) ^ (1 / lam) /
        tiltedMarginalPartitionPMF P_Y W lam :=
      div_pos (mul_pos (ENNReal.toReal_pos hPy (P_Y.apply_ne_top y))
        (Real.rpow_pos_of_pos (tiltPartitionPMF_pos (W y) lam) (1 / lam)))
        (tiltedMarginalPartitionPMF_pos P_Y W lam)
    linarith
  · intro hPy
    simp [hPy]

/-- If $P_Y$ has full support, then `tiltedMarginalPMF P_Y W lam` has full support. -/
theorem tiltedMarginalPMF_apply_ne_zero {P_Y : PMF β} (hPY : ∀ y, P_Y y ≠ 0) (W : β → PMF α)
    (lam : ℝ) (y : β) : tiltedMarginalPMF P_Y W lam y ≠ 0 :=
  fun h ↦ hPY y ((tiltedMarginalPMF_apply_eq_zero_iff P_Y W lam y).mp h)

/-- Joint tilted distribution $Q_{Y, \lambda} W^{(\lambda)}$ on $\alpha \times \beta$ formed from
the tilted $Y$-marginal `tiltedMarginalPMF P_Y W lam` and the conditional tilted kernel
`condTiltedPMF W lam`. -/
def jointTiltedPMF (P_Y : PMF β) (W : β → PMF α) (lam : ℝ) : PMF (α × β) :=
  jointOfCondPMF (tiltedMarginalPMF P_Y W lam) (condTiltedPMF W lam)

/-- Definitional unfolding of `jointTiltedPMF`. -/
lemma jointTiltedPMF_def (P_Y : PMF β) (W : β → PMF α) (lam : ℝ) :
    jointTiltedPMF P_Y W lam =
      jointOfCondPMF (tiltedMarginalPMF P_Y W lam) (condTiltedPMF W lam) := rfl

/-- At $\lambda = 1$, `jointTiltedPMF P_Y W 1 = jointOfCondPMF P_Y W`. -/
@[simp, grind =] theorem jointTiltedPMF_one (P_Y : PMF β) (W : β → PMF α) :
    jointTiltedPMF P_Y W 1 = jointOfCondPMF P_Y W := by simp [jointTiltedPMF_def]

/-- For $\lambda \ne 0$, `jointTiltedPMF P_Y W lam` has the exact same support as
`jointOfCondPMF P_Y W`. -/
theorem jointTiltedPMF_apply_eq_zero_iff (P_Y : PMF β) (W : β → PMF α) {lam : ℝ} (hlam : lam ≠ 0)
    (z : α × β) :
    jointTiltedPMF P_Y W lam z = 0 ↔ jointOfCondPMF P_Y W z = 0 := by
  simp only [jointTiltedPMF_def, jointOfCondPMF_apply, mul_eq_zero,
    tiltedMarginalPMF_apply_eq_zero_iff, condTiltedPMF_apply,
    tiltedPMF_apply_eq_zero_iff _ hlam]

/-- For $\lambda \ne 0$, `SuppLe (jointTiltedPMF P_Y W lam) (jointOfCondPMF P_Y W)`. -/
lemma suppLe_jointTiltedPMF_self (P_Y : PMF β) (W : β → PMF α) {lam : ℝ} (hlam : lam ≠ 0) :
    SuppLe (jointTiltedPMF P_Y W lam) (jointOfCondPMF P_Y W) :=
  fun z hz ↦ (jointTiltedPMF_apply_eq_zero_iff P_Y W hlam z).mpr hz

private lemma pmfKLDiv2_sub_tiltedMarginalPMF {Q_Y P_Y : PMF β} (hQP : SuppLe Q_Y P_Y)
    (W : β → PMF α) (lam : ℝ) :
    pmfKLDiv2 Q_Y P_Y - pmfKLDiv2 Q_Y (tiltedMarginalPMF P_Y W lam) =
      (1 / lam) * (∑ y : β, (Q_Y y).toReal * Real.logb 2 (tiltPartitionPMF (W y) lam)) -
        Real.logb 2 (tiltedMarginalPartitionPMF P_Y W lam) := by
  have hQlam : SuppLe Q_Y (tiltedMarginalPMF P_Y W lam) :=
    fun y hy ↦ hQP y ((tiltedMarginalPMF_apply_eq_zero_iff P_Y W lam y).mp hy)
  have hdiff : pmfKLDiv2 Q_Y P_Y - pmfKLDiv2 Q_Y (tiltedMarginalPMF P_Y W lam) =
      pmfCrossEntropy2 Q_Y P_Y - pmfCrossEntropy2 Q_Y (tiltedMarginalPMF P_Y W lam) := by
    rw [pmfCrossEntropy2_eq_pmfEntropy2_add_pmfKLDiv2_of_support hQP,
      pmfCrossEntropy2_eq_pmfEntropy2_add_pmfKLDiv2_of_support hQlam]; ring
  rw [hdiff, pmfCrossEntropy2_def, pmfCrossEntropy2_def, neg_sub_neg, ← Finset.sum_sub_distrib]
  have hterm : ∀ y : β,
      (Q_Y y).toReal * Real.logb 2 (tiltedMarginalPMF P_Y W lam y).toReal -
          (Q_Y y).toReal * Real.logb 2 (P_Y y).toReal =
        (1 / lam) * ((Q_Y y).toReal * Real.logb 2 (tiltPartitionPMF (W y) lam)) -
          (Q_Y y).toReal * Real.logb 2 (tiltedMarginalPartitionPMF P_Y W lam) := fun y ↦ by
    by_cases hQy : Q_Y y = 0
    · simp [hQy]
    · have hPy : P_Y y ≠ 0 := fun h ↦ hQy (hQP y h)
      have hPYy : 0 < (P_Y y).toReal := ENNReal.toReal_pos hPy (P_Y.apply_ne_top y)
      have hZy : 0 < tiltPartitionPMF (W y) lam := tiltPartitionPMF_pos (W y) lam
      have hZY : 0 < tiltedMarginalPartitionPMF P_Y W lam :=
        tiltedMarginalPartitionPMF_pos P_Y W lam
      rw [toReal_tiltedMarginalPMF_apply, Real.logb, Real.logb, Real.logb, Real.logb,
        Real.log_div (mul_pos hPYy (Real.rpow_pos_of_pos hZy (1 / lam))).ne' hZY.ne',
        Real.log_mul hPYy.ne' (Real.rpow_pos_of_pos hZy (1 / lam)).ne', Real.log_rpow hZy]; ring
  simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
    Q_Y.sum_toReal_eq_one, one_mul]

section JointPythagorean

variable [Nonempty α]

/-- Closed-form expression for the KL divergence of the joint tilted distribution (valid for ANY
`P_Y`, `W` without full-support restrictions, and any $\lambda \ne 0$):
$D(Q_{Y, \lambda} W^{(\lambda)} \Vert P_Y W) = \frac{1 - \lambda}{\lambda}
H_{Q_{Y, \lambda} W^{(\lambda)}}(X \mid Y) - \log_2 Z_Y(P_Y, W, \lambda)$. -/
theorem pmfKLDiv2_jointTiltedPMF_eq (P_Y : PMF β) (W : β → PMF α) {lam : ℝ} (hlam : lam ≠ 0) :
    pmfKLDiv2 (jointTiltedPMF P_Y W lam) (jointOfCondPMF P_Y W) =
      ((1 - lam) / lam) * condEntropy2 (jointTiltedPMF P_Y W lam) -
        Real.logb 2 (tiltedMarginalPartitionPMF P_Y W lam) := by
  have hM : SuppLe (tiltedMarginalPMF P_Y W lam) P_Y :=
    fun y hy ↦ (tiltedMarginalPMF_apply_eq_zero_iff P_Y W lam y).mpr hy
  have hC : CondSuppLe (condTiltedPMF W lam) W (tiltedMarginalPMF P_Y W lam) :=
    condSuppLe_condTiltedPMF_self W _ hlam
  have hm := pmfKLDiv2_sub_tiltedMarginalPMF hM W lam
  rw [pmfKLDiv2_self, sub_zero] at hm
  have hcond : condKLDiv2 (condTiltedPMF W lam) W (tiltedMarginalPMF P_Y W lam) =
      ((1 - lam) / lam) * condEntropy2 (jointTiltedPMF P_Y W lam) -
        (1 / lam) * ∑ y : β,
          (tiltedMarginalPMF P_Y W lam y).toReal * Real.logb 2 (tiltPartitionPMF (W y) lam) := by
    rw [condKLDiv2_def, jointTiltedPMF_def, condEntropy2_jointOfCondPMF]
    have hterm : ∀ y : β,
        (tiltedMarginalPMF P_Y W lam y).toReal * pmfKLDiv2 (condTiltedPMF W lam y) (W y) =
          ((1 - lam) / lam) *
              ((tiltedMarginalPMF P_Y W lam y).toReal * pmfEntropy2 (condTiltedPMF W lam y)) -
            (1 / lam) *
              ((tiltedMarginalPMF P_Y W lam y).toReal *
                Real.logb 2 (tiltPartitionPMF (W y) lam)) := fun y ↦ by
      rw [condTiltedPMF_apply, pmfKLDiv2_tiltedPMF_eq (W y) hlam]; ring
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [jointTiltedPMF_def, pmfKLDiv2_jointOfCondPMF_of_support hM hC, hm, ← jointTiltedPMF_def,
    hcond]
  ring

/-- **Joint Pythagorean KL identity for conditional guesswork** (support-generalized): for any
`P_Y`, `W`, `Q_Y`, `V` satisfying `SuppLe Q_Y P_Y` and `CondSuppLe V W Q_Y`, and any
$\lambda \ne 0$,
$D(Q_Y V \Vert P_Y W) - D(Q_{Y, \lambda} W^{(\lambda)} \Vert P_Y W) =
D(Q_Y \Vert Q_{Y, \lambda}) + \frac{1}{\lambda} D(V \Vert W^{(\lambda)} \mid Q_Y) +
\frac{1 - \lambda}{\lambda} (H_{Q_Y V}(X \mid Y) - H_{Q_{Y, \lambda} W^{(\lambda)}}(X \mid Y))$. -/
theorem pmfKLDiv2_jointOfCondPMF_sub_jointTiltedPMF {Q_Y P_Y : PMF β} {V W : β → PMF α}
    (hQP : SuppLe Q_Y P_Y) (hVW : CondSuppLe V W Q_Y) {lam : ℝ} (hlam : lam ≠ 0) :
    pmfKLDiv2 (jointOfCondPMF Q_Y V) (jointOfCondPMF P_Y W) -
        pmfKLDiv2 (jointTiltedPMF P_Y W lam) (jointOfCondPMF P_Y W) =
      pmfKLDiv2 Q_Y (tiltedMarginalPMF P_Y W lam) +
        (1 / lam) * condKLDiv2 V (condTiltedPMF W lam) Q_Y +
        ((1 - lam) / lam) *
          (condEntropy2 (jointOfCondPMF Q_Y V) - condEntropy2 (jointTiltedPMF P_Y W lam)) := by
  have hm := pmfKLDiv2_sub_tiltedMarginalPMF hQP W lam
  have hcond_pyth : condKLDiv2 V W Q_Y =
      condKLDiv2 (condTiltedPMF W lam) W Q_Y +
        (1 / lam) * condKLDiv2 V (condTiltedPMF W lam) Q_Y +
        ((1 - lam) / lam) *
          (condEntropy2 (jointOfCondPMF Q_Y V) -
            condEntropy2 (jointOfCondPMF Q_Y (condTiltedPMF W lam))) := by
    have hmul := mul_condKLDiv2_sub_condTiltedPMF hVW hlam
    calc
      condKLDiv2 V W Q_Y =
          condKLDiv2 (condTiltedPMF W lam) W Q_Y +
            (lam * (condKLDiv2 V W Q_Y - condKLDiv2 (condTiltedPMF W lam) W Q_Y)) / lam := by
        rw [mul_div_cancel_left₀ _ hlam, add_sub_cancel]
      _ = condKLDiv2 (condTiltedPMF W lam) W Q_Y +
            (1 / lam) * condKLDiv2 V (condTiltedPMF W lam) Q_Y +
            ((1 - lam) / lam) *
              (condEntropy2 (jointOfCondPMF Q_Y V) -
                condEntropy2 (jointOfCondPMF Q_Y (condTiltedPMF W lam))) := by rw [hmul]; ring
  have hcond_tilt : condKLDiv2 (condTiltedPMF W lam) W Q_Y =
      ((1 - lam) / lam) * condEntropy2 (jointOfCondPMF Q_Y (condTiltedPMF W lam)) -
        (1 / lam) * ∑ y : β, (Q_Y y).toReal * Real.logb 2 (tiltPartitionPMF (W y) lam) := by
    rw [condKLDiv2_def, condEntropy2_jointOfCondPMF]
    have hterm : ∀ y : β,
        (Q_Y y).toReal * pmfKLDiv2 (condTiltedPMF W lam y) (W y) =
          ((1 - lam) / lam) * ((Q_Y y).toReal * pmfEntropy2 (condTiltedPMF W lam y)) -
            (1 / lam) * ((Q_Y y).toReal * Real.logb 2 (tiltPartitionPMF (W y) lam)) := fun y ↦ by
      rw [condTiltedPMF_apply, pmfKLDiv2_tiltedPMF_eq (W y) hlam]; ring
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [pmfKLDiv2_jointOfCondPMF_of_support hQP hVW, pmfKLDiv2_jointTiltedPMF_eq P_Y W hlam,
    hcond_pyth, hcond_tilt]
  linarith

end JointPythagorean

end ConditionalAndJointTilted

end TiltedDistributions

end Papers.arxiv_2608_17949

end
