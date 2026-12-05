module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Asha Barua, Sajad Khodadadian, "Finite-Time
   Analysis of the Natural Policy Gradient in Finite-Horizon Markov Decision Processes",
   arXiv:2607.22982 (v1), https://arxiv.org/abs/2607.22982v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.EReal.Basic
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Papers.arxiv_2607_22982.Defs

import Mathlib.Tactic.Linarith
import TauCeti.InformationTheory.KullbackLeibler.Finite
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Kullback-Leibler Divergence, NPG Multiplicative Update, and KL-PMD Equivalence

Action-space Kullback-Leibler divergence (`InformationTheory.klDiv` on `PMF` measures and
`InformationTheory.discreteKLDiv`), multiplicative NPG updates, extended-real variational KL-PMD
optimality over the full probability simplex, the three-point Bregman identity, and suboptimality
gap monotonicity (`arXiv:2607.22982v1`).

## Main declarations

- `Papers.arxiv_2607_22982.actionKL`, `actionKL_nonneg`, `actionKL_of_not_support_subset`,
  `actionKL_eq_ofReal_discreteKLDiv`, `discreteKLDiv_uniformFintype_le`,
  `toReal_actionKL_uniformPolicy_le`: extended `ℝ≥0∞` KL divergence on `PMF`, bridge to
  `InformationTheory.discreteKLDiv`, and $\log |\mathcal{A}|$ uniform-reference bound.
- `Papers.arxiv_2607_22982.NonstationaryMDP.npgNormalizer`, `npgStep`, `npgIterates`,
  `pmdObjective`, `IsPMDStep`, `IsPMDSequence`, `pmdObjective_eq_log_normalizer_sub_actionKL`,
  `isPMDStep_iff_eq_npgStep`, `IsPMDSequence.eq_npgIterates`: multiplicative NPG / KL-PMD
  equivalence (`eq:NPG` ↔ `eq:PMD`) over all $p \in \Delta(\mathcal{A})$ and iterate congruence.
- `Papers.arxiv_2607_22982.NonstationaryMDP.three_point_kl_pmd_ineq`, `onestep_kl_pmd_le`,
  `onestep_pmd_self_nonneg`, `gap_mono_of_value_mono`: mirror-descent three-point inequalities,
  local expected action-value improvement, and monotonicity of suboptimality gaps.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2607.22982v1`):
- Section `sec:prelim` (lines 277–310): `eq:NPG`, `eq:PMD`.
- Section `app:Tabularlem`: `lem:KL` (`actionKL_nonneg`, `actionKL_of_not_support_subset`),
  `lemma:Vk` (`gap_mono_of_value_mono`), uniform KL bound (`lem:m_0` part 1).
- Section `app:lin`: three-point KL mirror-descent inequalities (`eq:local_Q_nonneg_J`,
  `eq:use_onestep`) used in `lem:global_multistart_monotone` and `lem:onestep_multistart_potential`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open InformationTheory MeasureTheory

namespace Papers.arxiv_2607_22982

/-! ### Kullback-Leibler Divergence on Action PMFs -/

section ActionKL

variable {A : Type*}

/-- Extended Kullback-Leibler divergence `InformationTheory.klDiv p.toMeasure q.toMeasure : ℝ≥0∞`
on a type `A` with discrete σ-algebra `⊤`, equal to `∞` when `¬ p.support ⊆ q.support`. -/
def actionKL (p q : PMF A) : ℝ≥0∞ :=
  @klDiv A ⊤ (@PMF.toMeasure A ⊤ p) (@PMF.toMeasure A ⊤ q)

lemma actionKL_def (p q : PMF A) :
    actionKL p q = @klDiv A ⊤ (@PMF.toMeasure A ⊤ p) (@PMF.toMeasure A ⊤ q) := by rfl

@[simp, grind =]
lemma actionKL_self (p : PMF A) : actionKL p p = 0 := by
  let _ : MeasurableSpace A := ⊤
  exact klDiv_self p.toMeasure

/-- Support inclusion is equivalent to absolute continuity for `PMF` measures on `⊤`. -/
private lemma pmf_ac_iff_support_subset (p q : PMF A) :
    @MeasureTheory.Measure.AbsolutelyContinuous A ⊤ (@PMF.toMeasure A ⊤ p)
      (@PMF.toMeasure A ⊤ q) ↔ p.support ⊆ q.support := by
  let _ : MeasurableSpace A := ⊤
  have _ : MeasurableSingletonClass A := ⟨fun _ ↦ trivial⟩
  refine ⟨fun hac a ha ↦ ?_, fun hsub ↦ Measure.AbsolutelyContinuous.mk fun s _ hqs ↦ ?_⟩
  · rw [PMF.mem_support_iff] at ha ⊢
    intro hqa
    apply ha
    have hq0 : q.toMeasure {a} = 0 := by
      rw [q.toMeasure_apply_singleton a (measurableSet_singleton a), hqa]
    have hp0 := hac hq0
    rwa [p.toMeasure_apply_singleton a (measurableSet_singleton a)] at hp0
  · rw [p.toMeasure_apply (by trivial : @MeasurableSet A ⊤ s)]
    rw [q.toMeasure_apply (by trivial : @MeasurableSet A ⊤ s)] at hqs
    rw [tsum_eq_zero_iff] at hqs ⊢
    intro a
    by_cases has : a ∈ s
    · have hqa : q a = 0 := by simpa [has] using hqs a
      have hpa : p a = 0 := by
        by_contra hne
        exact (hsub ((p.mem_support_iff a).2 hne)) hqa
      simp [has, hpa]
    · simp [has]

/-- Nonnegativity of `actionKL`: `0 ≤ actionKL p q` unconditionally across all action laws `p, q`
(including `actionKL p q = ∞` when `¬ p.support ⊆ q.support`). -/
theorem actionKL_nonneg (p q : PMF A) : 0 ≤ actionKL p q :=
  zero_le

/-- When `¬ p.support ⊆ q.support`, `actionKL p q = ∞`. -/
lemma actionKL_of_not_support_subset {p q : PMF A} (h : ¬ p.support ⊆ q.support) :
    actionKL p q = ∞ := by
  let _ : MeasurableSpace A := ⊤
  exact klDiv_of_not_ac fun hac ↦ h ((pmf_ac_iff_support_subset p q).1 hac)

/-- Zero-divergence characterization: `actionKL p q = 0` if and only if `p = q`. -/
@[simp]
lemma actionKL_eq_zero_iff {p q : PMF A} : actionKL p q = 0 ↔ p = q := by
  let _ : MeasurableSpace A := ⊤
  have _ : MeasurableSingletonClass A := ⟨fun _ ↦ trivial⟩
  rw [actionKL_def, klDiv_eq_zero_iff, PMF.toMeasure_inj]

end ActionKL

section ActionKLFinite

variable {A : Type*} [Fintype A]

/-- Under `p.support ⊆ q.support`, `actionKL p q` equals
`ENNReal.ofReal (discreteKLDiv (fun a ↦ (p a).toReal) (fun a ↦ (q a).toReal))`. -/
theorem actionKL_eq_ofReal_discreteKLDiv {p q : PMF A} (hsub : p.support ⊆ q.support) :
    actionKL p q =
      ENNReal.ofReal (discreteKLDiv (fun a ↦ (p a).toReal) (fun a ↦ (q a).toReal)) := by
  let _ : MeasurableSpace A := ⊤
  have _ : MeasurableSingletonClass A := ⟨fun _ ↦ trivial⟩
  have hac := (pmf_ac_iff_support_subset p q).2 hsub
  have h1 : actionKL p q = ENNReal.ofReal (∑ a : A, (p a).toReal *
      Real.log ((p a).toReal / (q a).toReal)) := by
    rw [actionKL_def, klDiv_of_ac_of_integrable hac Integrable.of_finite,
        integral_fintype Integrable.of_finite]
    have hsum : (∑ a : A, p.toMeasure.real {a} • llr p.toMeasure q.toMeasure a) =
        ∑ a : A, (p a).toReal * Real.log ((p a).toReal / (q a).toReal) := by
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [smul_eq_mul, Measure.real, p.toMeasure_apply_singleton a (measurableSet_singleton a)]
      by_cases hpa : p a = 0
      · simp [hpa]
      · have hqa : q a ≠ 0 := hsub ((p.mem_support_iff a).2 hpa)
        have hqmeas : q.toMeasure {a} ≠ 0 := by
          rwa [q.toMeasure_apply_singleton a (measurableSet_singleton a)]
        rw [Measure.llr_eq_log_real_div_real_singleton p.toMeasure q.toMeasure a hqmeas
          (measure_ne_top _ _), Measure.real, Measure.real,
          p.toMeasure_apply_singleton a (measurableSet_singleton a),
          q.toMeasure_apply_singleton a (measurableSet_singleton a)]
    have hmass : q.toMeasure.real Set.univ - p.toMeasure.real Set.univ = 0 := by
      simp [Measure.real]
    rw [hsum]
    congr 1
    linarith
  rw [h1, discreteKLDiv_eq_sum]

/-- Real-valued bridge: under `p.support ⊆ q.support`, `(actionKL p q).toReal` equals
`discreteKLDiv (fun a ↦ (p a).toReal) (fun a ↦ (q a).toReal)`. -/
lemma toReal_actionKL_eq_discreteKLDiv {p q : PMF A} (hsub : p.support ⊆ q.support) :
    (actionKL p q).toReal = discreteKLDiv (fun a ↦ (p a).toReal) (fun a ↦ (q a).toReal) := by
  rw [actionKL_eq_ofReal_discreteKLDiv hsub, ENNReal.toReal_ofReal]
  refine discreteKLDiv_nonneg (fun _ ↦ ENNReal.toReal_nonneg) (fun _ ↦ ENNReal.toReal_nonneg)
    p.sum_toReal_eq_one q.sum_toReal_eq_one fun a hqa ↦ ?_
  have hq0 : q a = 0 := ((ENNReal.toReal_eq_zero_iff (q a)).1 hqa).resolve_right (q.apply_ne_top a)
  by_contra hp0
  have hpa : p a ≠ 0 := fun h ↦ hp0 (by simp [h])
  exact hsub ((p.mem_support_iff a).2 hpa) hq0

/-- Real-valued nonnegativity of `discreteKLDiv` on finite `PMF`s with `p.support ⊆ q.support`. -/
lemma discreteKLDiv_pmf_nonneg {p q : PMF A} (hsub : p.support ⊆ q.support) :
    0 ≤ discreteKLDiv (fun a ↦ (p a).toReal) (fun a ↦ (q a).toReal) := by
  rw [← toReal_actionKL_eq_discreteKLDiv hsub]
  exact ENNReal.toReal_nonneg

/-- Uniform-reference KL divergence bound: for any distribution $p \in \Delta(\mathcal{A})$,
$D_{\mathrm{KL}}(p \Vert \mathrm{Unif}(\mathcal{A})) \le \log |\mathcal{A}|$. -/
lemma discreteKLDiv_uniformFintype_le [Nonempty A] (p : PMF A) :
    discreteKLDiv (fun a ↦ (p a).toReal) (fun a ↦ (PMF.uniformFintype A a).toReal) ≤
      Real.log (Fintype.card A) := by
  rw [discreteKLDiv_eq_sum]
  have hterm : ∀ a : A,
      (p a).toReal * Real.log ((p a).toReal / (PMF.uniformFintype A a).toReal) =
        (p a).toReal * Real.log (p a).toReal + (p a).toReal * Real.log (Fintype.card A) := by
    intro a
    rw [PMF.uniformFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, div_inv_eq_mul]
    by_cases h0 : (p a).toReal = 0
    · simp [h0]
    · rw [Real.log_mul h0 (Nat.cast_ne_zero.2 Fintype.card_ne_zero), mul_add]
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
  have hneg : ∑ a : A, (p a).toReal * Real.log (p a).toReal ≤ 0 := by
    refine Finset.sum_nonpos fun a _ ↦ ?_
    have hle : (p a).toReal ≤ 1 := ENNReal.toReal_mono ENNReal.one_ne_top (p.coe_le_one a)
    exact mul_nonpos_of_nonneg_of_nonpos ENNReal.toReal_nonneg
      (Real.log_nonpos ENNReal.toReal_nonneg hle)
  linarith

/-- Uniform-policy KL divergence bound: for any `S`, action distribution `p : PMF A`, stage `i`,
and state `s`, `(actionKL p (uniformPolicy S A i s)).toReal ≤ Real.log (Fintype.card A)`. -/
lemma toReal_actionKL_uniformPolicy_le {S : Type*} [Nonempty A] (p : PMF A) (i : ℕ) (s : S) :
    (actionKL p (uniformPolicy S A i s)).toReal ≤ Real.log (Fintype.card A) := by
  have hsub : p.support ⊆ (uniformPolicy S A i s).support := by
    intro a _
    rw [PMF.mem_support_iff, uniformPolicy_apply]
    exact ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top _)
  rw [toReal_actionKL_eq_discreteKLDiv hsub, uniformPolicy_def]
  exact discreteKLDiv_uniformFintype_le p

end ActionKLFinite

section ActionKLFiniteProp

variable {A : Type*} [Finite A]

/-- Finiteness characterization on finite action sets: `actionKL p q ≠ ∞` iff
`p.support ⊆ q.support`. -/
lemma actionKL_ne_top_iff {p q : PMF A} : actionKL p q ≠ ∞ ↔ p.support ⊆ q.support := by
  classical
  let _ : Fintype A := Fintype.ofFinite A
  refine ⟨fun hne ↦ ?_, fun hsub ↦ ?_⟩
  · by_contra hnsub
    exact hne (actionKL_of_not_support_subset hnsub)
  · rw [actionKL_eq_ofReal_discreteKLDiv hsub]
    exact ENNReal.ofReal_ne_top

end ActionKLFiniteProp

namespace NonstationaryMDP

/-! ### Multiplicative NPG and KL-PMD Equivalence -/

section NPGUpdate

variable {S A : Type*} [Fintype S] [Fintype A] (M : NonstationaryMDP S A)

/-- Multiplicative NPG normalization constant
$Z_t^h(s) = \sum_{a' \in \mathcal{A}} \pi_t^h(a' \mid s) \exp(\eta Q^{\pi_t, h}(s, a'))$. -/
def npgNormalizer (π : NonstationaryPolicy S A) (η : ℝ) (h : ℕ) (s : S) : ℝ :=
  ∑ a : A, (π h s a).toReal * Real.exp (η * M.qValue π h s a)

lemma npgNormalizer_def (π : NonstationaryPolicy S A) (η : ℝ) (h : ℕ) (s : S) :
    M.npgNormalizer π η h s = ∑ a : A, (π h s a).toReal * Real.exp (η * M.qValue π h s a) := by
  rfl

/-- Policy congruence for `npgNormalizer` on active stages $1 \le h \le H$. -/
lemma npgNormalizer_congr {π₁ π₂ : NonstationaryPolicy S A}
    (heq : ∀ j, 1 ≤ j → j ≤ M.horizon → ∀ s, π₁ j s = π₂ j s) (η : ℝ) {h : ℕ}
    (hh1 : 1 ≤ h) (hhH : h ≤ M.horizon) (s : S) :
    M.npgNormalizer π₁ η h s = M.npgNormalizer π₂ η h s := by
  simp only [npgNormalizer_def, heq h hh1 hhH s]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [M.qValue_congr heq h s a]

/-- Strict positivity of the NPG partition function `npgNormalizer`: since `π h s` sums to 1,
at least one action has positive probability and `exp(...) > 0`. -/
lemma npgNormalizer_pos (π : NonstationaryPolicy S A) (η : ℝ) (h : ℕ) (s : S) :
    0 < M.npgNormalizer π η h s := by
  have hne : ∃ a : A, 0 < (π h s a).toReal := by
    by_contra hall
    push Not at hall
    have hzero : ∑ a : A, (π h s a).toReal = 0 :=
      Finset.sum_eq_zero fun a _ ↦ le_antisymm (hall a) ENNReal.toReal_nonneg
    linarith [PMF.sum_toReal_eq_one (π h s)]
  obtain ⟨a₀, ha₀⟩ := hne
  refine Finset.sum_pos' (fun a _ ↦ mul_nonneg ENNReal.toReal_nonneg (Real.exp_pos _).le)
    ⟨a₀, Finset.mem_univ a₀, mul_pos ha₀ (Real.exp_pos _)⟩

/-- One step of the multiplicative NPG update:
$\pi_{t+1}^h(a \mid s) = \frac{\pi_t^h(a \mid s) \exp(\eta Q^{\pi_t, h}(s, a))}{Z_t^h(s)}$. -/
def npgStep (π : NonstationaryPolicy S A) (η : ℝ) : NonstationaryPolicy S A :=
  fun h s ↦
    PMF.ofFintype
      (fun a ↦ ENNReal.ofReal
        ((π h s a).toReal * Real.exp (η * M.qValue π h s a) / M.npgNormalizer π η h s))
      (by
        have hnn : ∀ a : A, 0 ≤
            (π h s a).toReal * Real.exp (η * M.qValue π h s a) / M.npgNormalizer π η h s :=
          fun a ↦ div_nonneg (mul_nonneg ENNReal.toReal_nonneg (Real.exp_pos _).le)
            (M.npgNormalizer_pos π η h s).le
        rw [← ENNReal.ofReal_sum_of_nonneg fun a _ ↦ hnn a, ← Finset.sum_div,
          ← npgNormalizer_def, div_self (M.npgNormalizer_pos π η h s).ne', ENNReal.ofReal_one])

lemma npgStep_def (π : NonstationaryPolicy S A) (η : ℝ) (h : ℕ) (s : S) (a : A) :
    M.npgStep π η h s a = ENNReal.ofReal
      ((π h s a).toReal * Real.exp (η * M.qValue π h s a) / M.npgNormalizer π η h s) := by rfl

@[simp, grind =]
lemma toReal_npgStep_apply (π : NonstationaryPolicy S A) (η : ℝ) (h : ℕ) (s : S) (a : A) :
    (M.npgStep π η h s a).toReal =
      (π h s a).toReal * Real.exp (η * M.qValue π h s a) / M.npgNormalizer π η h s := by
  rw [npgStep_def]
  exact ENNReal.toReal_ofReal (div_nonneg (mul_nonneg ENNReal.toReal_nonneg (Real.exp_pos _).le)
    (M.npgNormalizer_pos π η h s).le)

/-- Policy congruence for `npgStep` on active stages $1 \le h \le H$. -/
lemma npgStep_congr {π₁ π₂ : NonstationaryPolicy S A}
    (heq : ∀ j, 1 ≤ j → j ≤ M.horizon → ∀ s, π₁ j s = π₂ j s) (η : ℝ) {h : ℕ}
    (hh1 : 1 ≤ h) (hhH : h ≤ M.horizon) (s : S) :
    M.npgStep π₁ η h s = M.npgStep π₂ η h s := by
  ext a
  rw [npgStep_def, npgStep_def, heq h hh1 hhH s, M.qValue_congr heq h s a,
    M.npgNormalizer_congr heq η hh1 hhH s]

/-- Multiplicative NPG preserves the exact action support at every stage and state. -/
@[simp]
lemma support_npgStep (π : NonstationaryPolicy S A) (η : ℝ) (h : ℕ) (s : S) :
    (M.npgStep π η h s).support = (π h s).support := by
  ext a
  rw [PMF.mem_support_iff, PMF.mem_support_iff, npgStep_def, ne_eq, ENNReal.ofReal_eq_zero]
  have hZ : 0 < M.npgNormalizer π η h s := M.npgNormalizer_pos π η h s
  have hexp : 0 < Real.exp (η * M.qValue π h s a) := Real.exp_pos _
  constructor
  · intro hpos h0
    apply hpos
    simp [h0]
  · intro hne hle
    have hpos : 0 < (π h s a).toReal :=
      ENNReal.toReal_pos hne ((π h s).apply_ne_top a)
    linarith [div_pos (mul_pos hpos hexp) hZ]

/-- NPG update preserves full action support at finite step sizes. -/
theorem fullSupportPolicy_npgStep {π : NonstationaryPolicy S A} (hπ : FullSupportPolicy M.horizon π)
    (η : ℝ) : FullSupportPolicy M.horizon (M.npgStep π η) := by
  rw [fullSupportPolicy_iff]
  intro h hh1 hhH s a
  rw [toReal_npgStep_apply]
  exact div_pos (mul_pos (fullSupportPolicy_iff.1 hπ h hh1 hhH s a) (Real.exp_pos _))
    (M.npgNormalizer_pos π η h s)

/-- Sequence of policies generated by NPG with a time-varying step-size schedule `η : ℕ → ℝ`. -/
def npgIterates (π₀ : NonstationaryPolicy S A) (η : ℕ → ℝ) : ℕ → NonstationaryPolicy S A
  | 0 => π₀
  | t + 1 => M.npgStep (npgIterates π₀ η t) (η t)

@[simp, grind =]
lemma npgIterates_zero (π₀ : NonstationaryPolicy S A) (η : ℕ → ℝ) :
    M.npgIterates π₀ η 0 = π₀ := by rfl

@[simp, grind =]
lemma npgIterates_succ (π₀ : NonstationaryPolicy S A) (η : ℕ → ℝ) (t : ℕ) :
    M.npgIterates π₀ η (t + 1) = M.npgStep (M.npgIterates π₀ η t) (η t) := by rfl

/-- Full action support is preserved along all iterates of `npgIterates`. -/
theorem fullSupportPolicy_npgIterates {π₀ : NonstationaryPolicy S A}
    (hπ₀ : FullSupportPolicy M.horizon π₀) (η : ℕ → ℝ) (t : ℕ) :
    FullSupportPolicy M.horizon (M.npgIterates π₀ η t) := by
  induction t with
  | zero => exact hπ₀
  | succ t ih => exact M.fullSupportPolicy_npgStep ih (η t)

/-- Extended-real KL-PMD variational objective
$\eta \langle Q^{\pi, h}(s, \cdot), p \rangle - D_{\mathrm{KL}}(p \Vert \pi^h(\cdot \mid s))
\in [-\infty, +\infty)$ over all $p \in \Delta(\mathcal{A})$, taking value `⊥` ($-\infty$) when
`actionKL p (π h s) = ∞`. -/
def pmdObjective (π : NonstationaryPolicy S A) (η : ℝ) (h : ℕ) (s : S) (p : PMF A) : EReal :=
  ((η * ∑ a : A, (p a).toReal * M.qValue π h s a : ℝ) : EReal) - (actionKL p (π h s)).toEReal

lemma pmdObjective_def (π : NonstationaryPolicy S A) (η : ℝ) (h : ℕ) (s : S) (p : PMF A) :
    M.pmdObjective π η h s p =
      ((η * ∑ a : A, (p a).toReal * M.qValue π h s a : ℝ) : EReal) -
        (actionKL p (π h s)).toEReal := by rfl

/-- Variational KL-PMD optimality predicate over the full simplex $\Delta(\mathcal{A})$:
$\pi_{\mathrm{next}}^h(\cdot \mid s) \in \arg\max_{p \in \Delta(\mathcal{A})}
\{\eta \langle Q^{\pi, h}(s, \cdot), p \rangle - D_{\mathrm{KL}}(p \Vert \pi^h(\cdot \mid s))\}$
across all $h \in [H]$ and $s \in \mathcal{S}$. -/
def IsPMDStep (π πNext : NonstationaryPolicy S A) (η : ℝ) : Prop :=
  ∀ h, 1 ≤ h → h ≤ M.horizon → ∀ s : S, ∀ p : PMF A,
    M.pmdObjective π η h s p ≤ M.pmdObjective π η h s (πNext h s)

lemma isPMDStep_def (π πNext : NonstationaryPolicy S A) (η : ℝ) :
    M.IsPMDStep π πNext η =
      (∀ h, 1 ≤ h → h ≤ M.horizon → ∀ s : S, ∀ p : PMF A,
        M.pmdObjective π η h s p ≤ M.pmdObjective π η h s (πNext h s)) := by rfl

@[simp, grind =]
lemma isPMDStep_iff {π πNext : NonstationaryPolicy S A} {η : ℝ} :
    M.IsPMDStep π πNext η ↔
      ∀ h, 1 ≤ h → h ≤ M.horizon → ∀ s : S, ∀ p : PMF A,
        M.pmdObjective π η h s p ≤ M.pmdObjective π η h s (πNext h s) := by rfl

/-- Sequence predicate asserting that `πSeq` is generated by the KL-based PMD update with
step-size schedule `η : ℕ → ℝ`. -/
def IsPMDSequence (πSeq : ℕ → NonstationaryPolicy S A) (η : ℕ → ℝ) : Prop :=
  ∀ t : ℕ, M.IsPMDStep (πSeq t) (πSeq (t + 1)) (η t)

lemma isPMDSequence_def (πSeq : ℕ → NonstationaryPolicy S A) (η : ℕ → ℝ) :
    M.IsPMDSequence πSeq η = ∀ t : ℕ, M.IsPMDStep (πSeq t) (πSeq (t + 1)) (η t) := by rfl

@[simp, grind =]
lemma isPMDSequence_iff {πSeq : ℕ → NonstationaryPolicy S A} {η : ℕ → ℝ} :
    M.IsPMDSequence πSeq η ↔ ∀ t : ℕ, M.IsPMDStep (πSeq t) (πSeq (t + 1)) (η t) := by rfl

/-- Algebraic rearrangement of `npgStep`: for any full-support policy `π` and $\eta \ne 0$,
$Q^{\pi, h}(s, a) =
\frac{1}{\eta} \log \frac{\pi_{\mathrm{next}}^h(a \mid s) Z^h(s)}{\pi^h(a \mid s)}$. -/
lemma qValue_eq_one_div_eta_log_npgStep {π : NonstationaryPolicy S A}
    (hπ : FullSupportPolicy M.horizon π) {η : ℝ} (hη : η ≠ 0) {h : ℕ} (hh1 : 1 ≤ h)
    (hhH : h ≤ M.horizon) (s : S) (a : A) :
    M.qValue π h s a = η⁻¹ * Real.log
      (((M.npgStep π η h s a).toReal * M.npgNormalizer π η h s) / (π h s a).toReal) := by
  have hpa : 0 < (π h s a).toReal := fullSupportPolicy_iff.1 hπ h hh1 hhH s a
  have hZ : 0 < M.npgNormalizer π η h s := M.npgNormalizer_pos π η h s
  rw [toReal_npgStep_apply, div_mul_cancel₀ _ hZ.ne', mul_div_cancel_left₀ _ hpa.ne',
    Real.log_exp, inv_mul_cancel_left₀ hη]

/-- Real-valued NPG/PMD Bregman identity on `p.support ⊆ (π h s).support`:
$\eta \langle Q^{\pi, h}(s, \cdot), p \rangle - D_{\mathrm{KL}}(p \Vert \pi^h(\cdot \mid s))
= \log Z_\eta(Q^{\pi, h}, \pi^h) - D_{\mathrm{KL}}(p \Vert \pi_{\mathrm{next}}^h(\cdot \mid s))$. -/
theorem pmdObjective_real_eq_log_normalizer_sub_actionKL (π : NonstationaryPolicy S A) (η : ℝ)
    (h : ℕ) (s : S) {p : PMF A} (hsub : p.support ⊆ (π h s).support) :
    η * (∑ a : A, (p a).toReal * M.qValue π h s a) - (actionKL p (π h s)).toReal =
      Real.log (M.npgNormalizer π η h s) - (actionKL p (M.npgStep π η h s)).toReal := by
  have hsub2 : p.support ⊆ (M.npgStep π η h s).support := by
    rwa [M.support_npgStep π η h s]
  rw [toReal_actionKL_eq_discreteKLDiv hsub, toReal_actionKL_eq_discreteKLDiv hsub2,
    discreteKLDiv_eq_sum, discreteKLDiv_eq_sum]
  have hterm : ∀ a : A,
      η * ((p a).toReal * M.qValue π h s a) -
        (p a).toReal * Real.log ((p a).toReal / (π h s a).toReal) =
      (p a).toReal * Real.log (M.npgNormalizer π η h s) -
        (p a).toReal * Real.log ((p a).toReal / (M.npgStep π η h s a).toReal) := by
    intro a
    by_cases hpa0 : (p a).toReal = 0
    · simp [hpa0]
    · have hpne : p a ≠ 0 := fun h0 ↦ hpa0 (by simp [h0])
      have hqne : π h s a ≠ 0 := hsub ((p.mem_support_iff a).2 hpne)
      have hq0 : 0 < (π h s a).toReal := ENNReal.toReal_pos hqne ((π h s).apply_ne_top a)
      have hZ : 0 < M.npgNormalizer π η h s := M.npgNormalizer_pos π η h s
      have hratio : (p a).toReal / (M.npgStep π η h s a).toReal =
          ((p a).toReal / (π h s a).toReal) *
            (M.npgNormalizer π η h s / Real.exp (η * M.qValue π h s a)) := by
        rw [toReal_npgStep_apply]
        field_simp [hq0.ne', hZ.ne', (Real.exp_pos _).ne']
      rw [hratio, Real.log_mul (div_pos (ENNReal.toReal_pos hpne (p.apply_ne_top a))
          hq0).ne' (div_pos hZ (Real.exp_pos _)).ne',
        Real.log_div hZ.ne' (Real.exp_pos _).ne', Real.log_exp]
      ring
  have hsum_eq : ∑ a : A, (η * ((p a).toReal * M.qValue π h s a) -
        (p a).toReal * Real.log ((p a).toReal / (π h s a).toReal)) =
      ∑ a : A, ((p a).toReal * Real.log (M.npgNormalizer π η h s) -
        (p a).toReal * Real.log ((p a).toReal / (M.npgStep π η h s a).toReal)) :=
    Finset.sum_congr rfl fun a _ ↦ hterm a
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, PMF.sum_toReal_eq_one,
    one_mul] at hsum_eq
  exact hsum_eq

/-- Extended-real NPG/PMD Bregman identity holding unconditionally for every policy `π`, step size
`η`, stage `h`, state `s`, and competitor $p \in \Delta(\mathcal{A})$. -/
theorem pmdObjective_eq_log_normalizer_sub_actionKL (π : NonstationaryPolicy S A) (η : ℝ)
    (h : ℕ) (s : S) (p : PMF A) :
    M.pmdObjective π η h s p =
      (Real.log (M.npgNormalizer π η h s) : EReal) -
        (actionKL p (M.npgStep π η h s)).toEReal := by
  by_cases hsub : p.support ⊆ (π h s).support
  · have hsub2 : p.support ⊆ (M.npgStep π η h s).support := by rwa [M.support_npgStep]
    have htop1 : actionKL p (π h s) ≠ ∞ := actionKL_ne_top_iff.2 hsub
    have htop2 : actionKL p (M.npgStep π η h s) ≠ ∞ := actionKL_ne_top_iff.2 hsub2
    have he1 : (actionKL p (π h s)).toEReal = ((actionKL p (π h s)).toReal : EReal) := by
      conv_lhs => rw [← ENNReal.ofReal_toReal htop1]
      rw [EReal.coe_ennreal_ofReal, max_eq_left ENNReal.toReal_nonneg]
    have he2 : (actionKL p (M.npgStep π η h s)).toEReal =
        ((actionKL p (M.npgStep π η h s)).toReal : EReal) := by
      conv_lhs => rw [← ENNReal.ofReal_toReal htop2]
      rw [EReal.coe_ennreal_ofReal, max_eq_left ENNReal.toReal_nonneg]
    rw [pmdObjective_def, he1, he2, ← EReal.coe_sub, ← EReal.coe_sub,
      M.pmdObjective_real_eq_log_normalizer_sub_actionKL π η h s hsub]
  · have hnsub2 : ¬ p.support ⊆ (M.npgStep π η h s).support := by rwa [M.support_npgStep]
    rw [pmdObjective_def, actionKL_of_not_support_subset hsub,
      actionKL_of_not_support_subset hnsub2]
    simp

/-- Equivalence between multiplicative NPG and variational KL-PMD updates over the full action
simplex: `IsPMDStep M π πNext η` holds iff `πNext h s = M.npgStep π η h s` for all
$1 \le h \le H$ and $s \in \mathcal{S}$. -/
theorem isPMDStep_iff_eq_npgStep (π πNext : NonstationaryPolicy S A) (η : ℝ) :
    M.IsPMDStep π πNext η ↔
      ∀ h, 1 ≤ h → h ≤ M.horizon → ∀ s : S, πNext h s = M.npgStep π η h s := by
  rw [isPMDStep_iff]
  constructor
  · intro hpmd h hh1 hhH s
    have hopt := hpmd h hh1 hhH s (M.npgStep π η h s)
    rw [M.pmdObjective_eq_log_normalizer_sub_actionKL π η h s (M.npgStep π η h s),
      actionKL_self, EReal.coe_ennreal_zero, sub_zero,
      M.pmdObjective_eq_log_normalizer_sub_actionKL π η h s (πNext h s)] at hopt
    set c : ℝ := Real.log (M.npgNormalizer π η h s)
    set x : ℝ≥0∞ := actionKL (πNext h s) (M.npgStep π η h s)
    have hx_ne_top : x ≠ ∞ := by
      intro htop
      simp [htop] at hopt
    have hxe : x.toEReal = (x.toReal : EReal) := by
      conv_lhs => rw [← ENNReal.ofReal_toReal hx_ne_top]
      rw [EReal.coe_ennreal_ofReal, max_eq_left ENNReal.toReal_nonneg]
    rw [hxe, ← EReal.coe_sub, EReal.coe_le_coe_iff] at hopt
    have hx_real_zero : x.toReal = 0 := le_antisymm (by linarith) ENNReal.toReal_nonneg
    have hx_zero : x = 0 := by
      rwa [ENNReal.toReal_eq_zero_iff, or_iff_left hx_ne_top] at hx_real_zero
    exact actionKL_eq_zero_iff.1 hx_zero
  · intro heq h hh1 hhH s p
    rw [heq h hh1 hhH s,
      M.pmdObjective_eq_log_normalizer_sub_actionKL π η h s p,
      M.pmdObjective_eq_log_normalizer_sub_actionKL π η h s (M.npgStep π η h s),
      actionKL_self, EReal.coe_ennreal_zero, sub_zero]
    set y : ℝ≥0∞ := actionKL p (M.npgStep π η h s)
    by_cases hy : y = ∞
    · simp [hy]
    · have hye : y.toEReal = (y.toReal : EReal) := by
        conv_lhs => rw [← ENNReal.ofReal_toReal hy]
        rw [EReal.coe_ennreal_ofReal, max_eq_left ENNReal.toReal_nonneg]
      rw [hye, ← EReal.coe_sub, EReal.coe_le_coe_iff]
      exact sub_le_self _ ENNReal.toReal_nonneg

/-- Every single step of `npgStep` satisfies `IsPMDStep`. -/
theorem isPMDStep_npgStep (π : NonstationaryPolicy S A) (η : ℝ) :
    M.IsPMDStep π (M.npgStep π η) η :=
  (M.isPMDStep_iff_eq_npgStep π (M.npgStep π η) η).2 fun _ _ _ _ ↦ rfl

/-- `npgIterates π₀ η` satisfies `IsPMDSequence`. -/
theorem isPMDSequence_npgIterates (π₀ : NonstationaryPolicy S A) (η : ℕ → ℝ) :
    M.IsPMDSequence (M.npgIterates π₀ η) η :=
  fun t ↦ M.isPMDStep_npgStep (M.npgIterates π₀ η t) (η t)

/-- Every KL-PMD sequence `IsPMDSequence πSeq η` agrees with `M.npgIterates (πSeq 0) η` on all
active stages $1 \le h \le H$ and all iterations $t \ge 0$. -/
theorem IsPMDSequence.eq_npgIterates {πSeq : ℕ → NonstationaryPolicy S A} {η : ℕ → ℝ}
    (hSeq : M.IsPMDSequence πSeq η) (t : ℕ) {h : ℕ} (hh1 : 1 ≤ h) (hhH : h ≤ M.horizon)
    (s : S) :
    πSeq t h s = M.npgIterates (πSeq 0) η t h s := by
  induction t generalizing h s with
  | zero => rfl
  | succ t ih =>
      have hstep := (M.isPMDStep_iff_eq_npgStep (πSeq t) (πSeq (t + 1)) (η t)).1 (hSeq t)
      rw [hstep h hh1 hhH s, npgIterates_succ]
      exact M.npgStep_congr (fun j hj1 hjH s' ↦ ih hj1 hjH s') (η t) hh1 hhH s

/-- Full action support is preserved along any KL-PMD sequence `IsPMDSequence`. -/
theorem IsPMDSequence.fullSupportPolicy {πSeq : ℕ → NonstationaryPolicy S A} {η : ℕ → ℝ}
    (hSeq : M.IsPMDSequence πSeq η) (hπ₀ : FullSupportPolicy M.horizon (πSeq 0)) (t : ℕ) :
    FullSupportPolicy M.horizon (πSeq t) :=
  (M.fullSupportPolicy_npgIterates hπ₀ η t).congr fun _ hh1 hhH s ↦
    (IsPMDSequence.eq_npgIterates M hSeq t hh1 hhH s).symm

/-- Three-point KL mirror-descent identity on `p.support ⊆ (π h s).support`:
for any policy `π`, $\eta > 0$, stage $h$, state $s$, and $p \in \Delta(\mathcal{A})$ with
`p.support ⊆ (π h s).support`,
$\langle Q^{\pi, h}(s, \cdot), p - \pi_{\mathrm{next}}^h(\cdot \mid s) \rangle
= \frac{1}{\eta}(D_{\mathrm{KL}}(p \Vert \pi^h(\cdot \mid s)) -
D_{\mathrm{KL}}(p \Vert \pi_{\mathrm{next}}^h(\cdot \mid s)) -
D_{\mathrm{KL}}(\pi_{\mathrm{next}}^h(\cdot \mid s) \Vert \pi^h(\cdot \mid s)))$. -/
theorem three_point_kl_pmd_of_support_subset (π : NonstationaryPolicy S A) {η : ℝ} (hη : 0 < η)
    (h : ℕ) (s : S) {p : PMF A} (hsub : p.support ⊆ (π h s).support) :
    ∑ a : A, M.qValue π h s a * ((p a).toReal - (M.npgStep π η h s a).toReal) =
      η⁻¹ * ((actionKL p (π h s)).toReal -
        (actionKL p (M.npgStep π η h s)).toReal -
        (actionKL (M.npgStep π η h s) (π h s)).toReal) := by
  have h1 := M.pmdObjective_real_eq_log_normalizer_sub_actionKL π η h s hsub
  have h2 := M.pmdObjective_real_eq_log_normalizer_sub_actionKL π η h s
    (by rw [M.support_npgStep] : (M.npgStep π η h s).support ⊆ (π h s).support)
  rw [actionKL_self, ENNReal.toReal_zero, sub_zero] at h2
  have hdiff : η * ∑ a : A, M.qValue π h s a * ((p a).toReal - (M.npgStep π η h s a).toReal) =
      (actionKL p (π h s)).toReal - (actionKL p (M.npgStep π η h s)).toReal -
        (actionKL (M.npgStep π η h s) (π h s)).toReal := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, mul_comm (M.qValue π h s _)]
    linarith
  calc
    ∑ a : A, M.qValue π h s a * ((p a).toReal - (M.npgStep π η h s a).toReal)
      = η⁻¹ * (η * ∑ a : A, M.qValue π h s a * ((p a).toReal - (M.npgStep π η h s a).toReal)) := by
          rw [inv_mul_cancel_left₀ hη.ne']
    _ = _ := by rw [hdiff]

/-- Local expected action-value improvement for any KL-PMD step (`eq:local_Q_nonneg_J`):
for any policy `π` (not requiring full support), if `M.IsPMDStep π πNext η` and `0 < η`, then
$0 \le \langle Q^{\pi, h}(s, \cdot), \pi_{\mathrm{next}}^h(\cdot \mid s) - \pi^h(\cdot \mid s)
\rangle$ for every $1 \le h \le H$ and $s \in \mathcal{S}$. -/
theorem onestep_pmd_self_nonneg {π πNext : NonstationaryPolicy S A} {η : ℝ}
    (hpmd : M.IsPMDStep π πNext η) (hη : 0 < η) {h : ℕ} (hh1 : 1 ≤ h)
    (hhH : h ≤ M.horizon) (s : S) :
    0 ≤ ∑ a : A, M.qValue π h s a * ((πNext h s a).toReal - (π h s a).toReal) := by
  have heq := (M.isPMDStep_iff_eq_npgStep π πNext η).1 hpmd h hh1 hhH s
  rw [heq]
  have h3 := M.three_point_kl_pmd_of_support_subset π hη h s (Set.Subset.refl _)
  rw [actionKL_self, ENNReal.toReal_zero, zero_sub] at h3
  have hneg : ∑ a : A, M.qValue π h s a *
      ((M.npgStep π η h s a).toReal - (π h s a).toReal) =
      η⁻¹ * ((actionKL (π h s) (M.npgStep π η h s)).toReal +
        (actionKL (M.npgStep π η h s) (π h s)).toReal) := by
    have hsum : ∑ a : A, M.qValue π h s a *
        ((M.npgStep π η h s a).toReal - (π h s a).toReal) =
        -(∑ a : A, M.qValue π h s a *
          ((π h s a).toReal - (M.npgStep π η h s a).toReal)) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun a _ ↦ by ring
    rw [hsum, h3]
    ring
  rw [hneg]
  exact mul_nonneg (inv_nonneg.2 hη.le)
    (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)

/-- Three-Point KL Mirror Descent Identity under full support:
for any full-support policy `π`, $\eta > 0$, $1 \le h \le H$, state $s$, and $p \in \Delta(A)$,
$\langle Q^{\pi, h}(s, \cdot), p - \pi_{\mathrm{next}}^h(\cdot \mid s) \rangle
= \frac{1}{\eta}(D_{\mathrm{KL}}(p \Vert \pi^h(\cdot \mid s)) -
D_{\mathrm{KL}}(p \Vert \pi_{\mathrm{next}}^h(\cdot \mid s)) -
D_{\mathrm{KL}}(\pi_{\mathrm{next}}^h(\cdot \mid s) \Vert \pi^h(\cdot \mid s)))$. -/
theorem three_point_kl_pmd_ineq {π : NonstationaryPolicy S A}
    (hπ : FullSupportPolicy M.horizon π) {η : ℝ} (hη : 0 < η) {h : ℕ} (hh1 : 1 ≤ h)
    (hhH : h ≤ M.horizon) (s : S) (p : PMF A) :
    ∑ a : A, M.qValue π h s a * ((p a).toReal - (M.npgStep π η h s a).toReal) =
      η⁻¹ * ((actionKL p (π h s)).toReal -
        (actionKL p (M.npgStep π η h s)).toReal -
        (actionKL (M.npgStep π η h s) (π h s)).toReal) :=
  M.three_point_kl_pmd_of_support_subset π hη h s fun a _ ↦ hπ.mem_support hh1 hhH s a

/-- One-step KL three-point inequality dropping the negative divergence term:
$\langle Q^{\pi, h}(s, \cdot), p - \pi_{\mathrm{next}}^h(\cdot \mid s) \rangle
\le \frac{1}{\eta}(D_{\mathrm{KL}}(p \Vert \pi^h(\cdot \mid s)) -
D_{\mathrm{KL}}(p \Vert \pi_{\mathrm{next}}^h(\cdot \mid s)))$. -/
lemma onestep_kl_pmd_le {π : NonstationaryPolicy S A}
    (hπ : FullSupportPolicy M.horizon π) {η : ℝ} (hη : 0 < η) {h : ℕ} (hh1 : 1 ≤ h)
    (hhH : h ≤ M.horizon) (s : S) (p : PMF A) :
    ∑ a : A, M.qValue π h s a * ((p a).toReal - (M.npgStep π η h s a).toReal) ≤
      η⁻¹ * ((actionKL p (π h s)).toReal - (actionKL p (M.npgStep π η h s)).toReal) := by
  rw [M.three_point_kl_pmd_ineq hπ hη hh1 hhH s p]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hη.le)
  exact sub_le_self _ ENNReal.toReal_nonneg

end NPGUpdate

/-! ### Value Monotonicity Implies Gap Monotonicity -/

section GapMonotonicity

variable {S A : Type*} [Fintype S] [Fintype A] (M : NonstationaryMDP S A)

/-- Monotonicity of suboptimality gaps along value-monotone iterates: if
$V^{\pi_{t+1}, h}(s) \ge V^{\pi_t, h}(s)$ for all $s$ and $0 \le t < T$, then for every $t \le T$
and reference policy $\pi^\star$,
$V^{\pi^\star, h}(s) - V^{\pi_T, h}(s) \le V^{\pi^\star, h}(s) - V^{\pi_t, h}(s)$. -/
theorem gap_mono_of_value_mono {T h : ℕ} {πSeq : ℕ → NonstationaryPolicy S A}
    (hmono : ∀ t < T, ∀ s : S, M.value (πSeq t) h s ≤ M.value (πSeq (t + 1)) h s)
    (πStar : NonstationaryPolicy S A) {t : ℕ} (ht : t ≤ T) (s : S) :
    M.value πStar h s - M.value (πSeq T) h s ≤
      M.value πStar h s - M.value (πSeq t) h s := by
  suffices hval : ∀ n ≤ T, t ≤ n → M.value (πSeq t) h s ≤ M.value (πSeq n) h s by
    linarith [hval T le_rfl ht]
  intro n hnT htn
  induction n with
  | zero =>
      obtain rfl : t = 0 := by omega
      exact le_rfl
  | succ k ih =>
      by_cases htk : t ≤ k
      · exact (ih (Nat.le_of_succ_le hnT) htk).trans (hmono k (by omega) s)
      · obtain rfl : t = k + 1 := by omega
        exact le_rfl

end GapMonotonicity

end NonstationaryMDP

end Papers.arxiv_2607_22982

end
