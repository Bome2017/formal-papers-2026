module

/- Source paper attribution (adapted work):
Authors: Alexander Shapiro and Yan Li.
Title: Statistical robustness and time consistency in risk averse optimization.
Source: arXiv:2611.23640 (v1), https://arxiv.org/abs/2611.23640.
Copyright © 2026 Alexander Shapiro and Yan Li.
License: CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
  https://creativecommons.org/licenses/by/4.0/legalcode); provided without
  warranties per the CC BY 4.0 disclaimer of warranties (Section 5).
Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
No endorsement by the authors or licensor is implied. -/

public import Mathlib.Probability.ConditionalProbability
public import Papers.arxiv_2611_23640.LawInvarianceAndSpectral

/-!
# Time Consistency in Markov Decision Processes

This module formalizes Section 3.1 of Shapiro and Li (`arXiv:2611.23640v1`), constructing
conditional risk measures for finite-horizon Markov decision processes (MDPs) and history-dependent
policies under the no-uniformly-better-policy assumption, and proving time consistency of the
reference policy `πbar`.

## Main declarations

* `Papers.arxiv_2611_23640.MarkovPolicy`, `Papers.arxiv_2611_23640.HistoryState`,
  `Papers.arxiv_2611_23640.HistoryStateAt`, `Papers.arxiv_2611_23640.HistoryPolicy`: finite-horizon
  Markov and history-dependent policies.
* `Papers.arxiv_2611_23640.cond_isProbabilityMeasure_of_pos`,
  `Papers.arxiv_2611_23640.remark3_1_cond_distEquiv`,
  `Papers.arxiv_2611_23640.remark3_1_lawInvariant`: conditional probability measures on
  positive-measure events and law-invariant risk equivalence for random variables agreeing on the
  conditioning event.
* `Papers.arxiv_2611_23640.MDPNoUniformlyBetter`, `Papers.arxiv_2611_23640.mdpWitnessSet`,
  `Papers.arxiv_2611_23640.mdpCondMeasure`, `Papers.arxiv_2611_23640.mdpTailRiskWith`,
  `Papers.arxiv_2611_23640.mdpTailRisk`, `Papers.arxiv_2611_23640.mdpValueFunctionWith`,
  `Papers.arxiv_2611_23640.mdpValueFunction`: Assumption 3.1, the worst-case conditional tail risk
  `(3.1)`, and the backward-recursive value function `(3.2)`.
* `Papers.arxiv_2611_23640.mdp_time_consistency_bounded`,
  `Papers.arxiv_2611_23640.mdp_time_consistency_discrete`,
  `Papers.arxiv_2611_23640.mdp_time_consistency`: time consistency of `πbar` (Proposition 3.1) for
  bounded-cost MDPs, discrete-state MDPs, and general risk-space MDPs.
* `Papers.arxiv_2611_23640.MDPHistoryNoUniformlyBetter`,
  `Papers.arxiv_2611_23640.mdpHistoryTailRisk`,
  `Papers.arxiv_2611_23640.mdpHistoryValueFunction`,
  `Papers.arxiv_2611_23640.mdp_history_time_consistency_bounded`: extension to history-dependent
  policies.
* `Papers.arxiv_2611_23640.witnessMDP_noUniformlyBetter`,
  `Papers.arxiv_2611_23640.witnessMDP_time_consistency`,
  `Papers.arxiv_2611_23640.witnessMDP_strict_ineq`: non-degenerate 2-stage MDP witness with
  Value-at-Risk.

## Source correspondence

All references are to `Non-convex-Nov16.tex` (`arXiv:2611.23640v1`):

* Finite-horizon MDP setup (lines 660–672): `Papers.arxiv_2611_23640.MarkovPolicy`,
  `Papers.arxiv_2611_23640.HistoryState`, `Papers.arxiv_2611_23640.HistoryPolicy`.
* Remark 3.1 (lines 674–678):
  `Papers.arxiv_2611_23640.cond_isProbabilityMeasure_of_pos`,
  `Papers.arxiv_2611_23640.remark3_1_cond_distEquiv`,
  `Papers.arxiv_2611_23640.remark3_1_lawInvariant`.
* Assumption 3.1 (lines 693–696): `Papers.arxiv_2611_23640.MDPNoUniformlyBetter`,
  `Papers.arxiv_2611_23640.mdpNoUniformlyBetter_iff_forall_policy`,
  `Papers.arxiv_2611_23640.mdpWitnessSet`, `Papers.arxiv_2611_23640.mdpCondMeasure`.
* Eq. `(3.1)` (lines 706–711): `Papers.arxiv_2611_23640.mdpTailRiskWith`,
  `Papers.arxiv_2611_23640.mdpTailRisk`.
* Eq. `(3.2)` (lines 716–723): `Papers.arxiv_2611_23640.mdpValueFunctionWith`,
  `Papers.arxiv_2611_23640.mdpValueFunction`.
* Proposition 3.1 (lines 725–758):
  `Papers.arxiv_2611_23640.mdp_time_consistency_bounded`,
  `Papers.arxiv_2611_23640.mdp_time_consistency_discrete`,
  `Papers.arxiv_2611_23640.mdp_time_consistency`.
* History-dependent extension (lines 760–766):
  `Papers.arxiv_2611_23640.MDPHistoryNoUniformlyBetter`,
  `Papers.arxiv_2611_23640.mdpHistoryTailRisk`,
  `Papers.arxiv_2611_23640.mdpHistoryValueFunction`,
  `Papers.arxiv_2611_23640.mdp_history_time_consistency_bounded`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ProbabilityTheory

namespace Papers.arxiv_2611_23640

/-! ### Finite-horizon MDP policies and histories (lines 660–672) -/

section MDPDefs

variable {T : ℕ}

/-- A **Markov policy** maps each stage `t : Fin T` and state `s : S t.castSucc` to an action in
`A t`. -/
abbrev MarkovPolicy (S : Fin (T + 1) → Type*) (A : Fin T → Type*) :=
  (t : Fin T) → S t.castSucc → A t

/-- A **state history** up to stage `t : Fin T`: `k ↦ s_k` for `k ≤ t`. -/
abbrev HistoryState (S : Fin (T + 1) → Type*) (t : Fin T) :=
  (k : Fin (t.1 + 1)) → S (Fin.castLE (Nat.succ_le_succ t.isLt.le) k)

/-- A **state history** up to stage `k : Fin (T + 1)`: `j ↦ s_j` for `j ≤ k`. -/
abbrev HistoryStateAt (S : Fin (T + 1) → Type*) (k : Fin (T + 1)) :=
  (j : Fin (k.1 + 1)) → S (Fin.castLE (Nat.succ_le_succ (Nat.le_of_lt_succ k.isLt)) j)

/-- The current state `s_t` at the end of a state history `h : HistoryState S t`. -/
abbrev historyCurrentState {S : Fin (T + 1) → Type*} {t : Fin T}
    (h : HistoryState S t) : S t.castSucc :=
  h (Fin.last t.1)

/-- Appending a next state `s' : S t.succ` to a state history `h : HistoryState S t`. -/
@[expose]
def historySnoc {S : Fin (T + 1) → Type*} {t : Fin T}
    (h : HistoryState S t) (s' : S t.succ) : HistoryStateAt S t.succ :=
  Fin.snoc h s'

/-- A **history-dependent policy** maps each stage `t : Fin T` and state history
`h : HistoryState S t` to an action in `A t`. -/
abbrev HistoryPolicy (S : Fin (T + 1) → Type*) (A : Fin T → Type*) :=
  (t : Fin T) → HistoryState S t → A t

end MDPDefs

/-! ### Remark 3.1: Conditioning on positive-measure events -/

section Remark31

/-- Conditioning a probability measure on a set of positive measure yields a probability
measure. -/
theorem cond_isProbabilityMeasure_of_pos {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {C : Set Ω} (hC : 0 < P C) :
    IsProbabilityMeasure P[|C] :=
  cond_isProbabilityMeasure hC.ne'

/-- **Remark 3.1 (`\label{rem-a}`, distributional equivalence)**: measurable random variables
`Z, Z'` that agree on a measurable event `C` of positive probability are distributionally
equivalent under the conditional probability measure `P[|C]`. -/
theorem remark3_1_cond_distEquiv {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {C : Set Ω}
    (hC_meas : MeasurableSet C) (_hC_pos : 0 < P C) {Z Z' : Ω → ℝ}
    (_hZ : Measurable Z) (_hZ' : Measurable Z') (heq : ∀ ω ∈ C, Z ω = Z' ω) :
    DistEquiv P[|C] Z Z' := by
  intro z
  rw [cond_apply hC_meas, cond_apply hC_meas]
  congr 2
  ext ω
  simp only [mem_inter_iff, mem_ofPred_eq]
  exact ⟨fun ⟨hC, hZle⟩ ↦ ⟨hC, heq ω hC ▸ hZle⟩,
    fun ⟨hC, hZ'le⟩ ↦ ⟨hC, (heq ω hC).symm ▸ hZ'le⟩⟩

/-- **Remark 3.1 (`\label{rem-a}`, law invariance)**: if `R P[|C]` is law invariant on `Z_space`,
then `R P[|C] Z = R P[|C] Z'` whenever `Z, Z' ∈ Z_space` agree on `C`. -/
theorem remark3_1_lawInvariant {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {C : Set Ω}
    (hC_meas : MeasurableSet C) (hC_pos : 0 < P C)
    {Z_space : Submodule ℝ (Ω → ℝ)} {R : Measure Ω → (Ω → ℝ) → ℝ}
    (hlaw : IsLawInvariantOn P[|C] Z_space (R P[|C])) {Z Z' : Ω → ℝ}
    (hZ_meas : Measurable Z) (hZ'_meas : Measurable Z')
    (hZ_mem : Z ∈ Z_space) (hZ'_mem : Z' ∈ Z_space)
    (heq : ∀ ω ∈ C, Z ω = Z' ω) :
    R P[|C] Z = R P[|C] Z' :=
  hlaw.eq_of_distEquiv hZ_mem hZ'_mem
    (remark3_1_cond_distEquiv P hC_meas hC_pos hZ_meas hZ'_meas heq)

end Remark31

/-! ### Assumption 3.1, conditional tail risk (3.1), and value functions (3.2) -/

section MDPDefinitions

variable {T : ℕ} {S : Fin (T + 1) → Type*} [∀ k, MeasurableSpace (S k)] {A : Fin T → Type*}

/-- **Assumption 3.1 (`\label{ass-1}`)**: no policy is uniformly better than `πbar`. For every
stage `t`, state `s`, and action `a`, there is a measurable event `C ⊆ S t.succ` of positive
`P t s a`-measure on which `c t s (πbar t s) s' ≤ c t s a s'` almost everywhere. -/
@[expose]
def MDPNoUniformlyBetter
    (P : (t : Fin T) → S t.castSucc → A t → Measure (S t.succ))
    (c : (t : Fin T) → S t.castSucc → A t → S t.succ → ℝ)
    (πbar : MarkovPolicy S A) : Prop :=
  ∀ (t : Fin T) (s : S t.castSucc) (a : A t),
    ∃ C : Set (S t.succ), MeasurableSet C ∧ 0 < P t s a C ∧
      ∀ᵐ s' ∂((P t s a).restrict C), c t s (πbar t s) s' ≤ c t s a s'

/-- Definitional equality for `Papers.arxiv_2611_23640.MDPNoUniformlyBetter`. -/
lemma mdpNoUniformlyBetter_def
    (P : (t : Fin T) → S t.castSucc → A t → Measure (S t.succ))
    (c : (t : Fin T) → S t.castSucc → A t → S t.succ → ℝ)
    (πbar : MarkovPolicy S A) :
    MDPNoUniformlyBetter P c πbar =
      (∀ (t : Fin T) (s : S t.castSucc) (a : A t),
        ∃ C : Set (S t.succ), MeasurableSet C ∧ 0 < P t s a C ∧
          ∀ᵐ s' ∂((P t s a).restrict C), c t s (πbar t s) s' ≤ c t s a s') := rfl

/-- Equivalence characterization of `Papers.arxiv_2611_23640.MDPNoUniformlyBetter`. -/
@[simp, grind =] lemma mdpNoUniformlyBetter_iff
    {P : (t : Fin T) → S t.castSucc → A t → Measure (S t.succ)}
    {c : (t : Fin T) → S t.castSucc → A t → S t.succ → ℝ}
    {πbar : MarkovPolicy S A} :
    MDPNoUniformlyBetter P c πbar ↔
      ∀ (t : Fin T) (s : S t.castSucc) (a : A t),
        ∃ C : Set (S t.succ), MeasurableSet C ∧ 0 < P t s a C ∧
          ∀ᵐ s' ∂((P t s a).restrict C), c t s (πbar t s) s' ≤ c t s a s' := Iff.rfl

/-- Policy-quantified formulation of Assumption 3.1 (`\label{ass-1}`). -/
theorem mdpNoUniformlyBetter_iff_forall_policy
    (P : (t : Fin T) → S t.castSucc → A t → Measure (S t.succ))
    (c : (t : Fin T) → S t.castSucc → A t → S t.succ → ℝ)
    (πbar : MarkovPolicy S A) :
    MDPNoUniformlyBetter P c πbar ↔
      ∀ (π : MarkovPolicy S A) (t : Fin T) (s : S t.castSucc),
        ∃ C : Set (S t.succ), MeasurableSet C ∧ 0 < P t s (π t s) C ∧
          ∀ᵐ s' ∂((P t s (π t s)).restrict C),
            c t s (πbar t s) s' ≤ c t s (π t s) s' := by
  classical
  constructor
  · exact fun h π t s ↦ h t s (π t s)
  · intro h t s a
    let π : MarkovPolicy S A := fun t' s' ↦ if ht : t' = t then ht ▸ a else πbar t' s'
    have hπ : π t s = a := dite_eq_left rfl
    simpa [hπ] using h π t s

/-- Witness conditioning event `C_t(s_t, a_t)` extracted from `MDPNoUniformlyBetter`. -/
@[expose]
noncomputable def mdpWitnessSet
    {P : (t : Fin T) → S t.castSucc → A t → Measure (S t.succ)}
    {c : (t : Fin T) → S t.castSucc → A t → S t.succ → ℝ}
    {πbar : MarkovPolicy S A}
    (hAss : MDPNoUniformlyBetter P c πbar)
    (t : Fin T) (s : S t.castSucc) (a : A t) : Set (S t.succ) :=
  (hAss t s a).choose

/-- Measurability of `mdpWitnessSet`. -/
lemma measurableSet_mdpWitnessSet
    {P : (t : Fin T) → S t.castSucc → A t → Measure (S t.succ)}
    {c : (t : Fin T) → S t.castSucc → A t → S t.succ → ℝ}
    {πbar : MarkovPolicy S A}
    (hAss : MDPNoUniformlyBetter P c πbar)
    (t : Fin T) (s : S t.castSucc) (a : A t) :
    MeasurableSet (mdpWitnessSet hAss t s a) :=
  (hAss t s a).choose_spec.1

/-- Positive measure of `mdpWitnessSet` under `P t s a`. -/
lemma pos_measure_mdpWitnessSet
    {P : (t : Fin T) → S t.castSucc → A t → Measure (S t.succ)}
    {c : (t : Fin T) → S t.castSucc → A t → S t.succ → ℝ}
    {πbar : MarkovPolicy S A}
    (hAss : MDPNoUniformlyBetter P c πbar)
    (t : Fin T) (s : S t.castSucc) (a : A t) :
    0 < P t s a (mdpWitnessSet hAss t s a) :=
  (hAss t s a).choose_spec.2.1

/-- Almost-everywhere cost dominance of `πbar` on `mdpWitnessSet`. -/
lemma ae_restrict_mdpWitnessSet
    {P : (t : Fin T) → S t.castSucc → A t → Measure (S t.succ)}
    {c : (t : Fin T) → S t.castSucc → A t → S t.succ → ℝ}
    {πbar : MarkovPolicy S A}
    (hAss : MDPNoUniformlyBetter P c πbar)
    (t : Fin T) (s : S t.castSucc) (a : A t) :
    ∀ᵐ s' ∂((P t s a).restrict (mdpWitnessSet hAss t s a)),
      c t s (πbar t s) s' ≤ c t s a s' :=
  (hAss t s a).choose_spec.2.2

/-- Conditional probability measure `(P t s a)[|mdpWitnessSet hAss t s a]`. -/
@[expose]
noncomputable def mdpCondMeasure
    {P : (t : Fin T) → S t.castSucc → A t → Measure (S t.succ)}
    {c : (t : Fin T) → S t.castSucc → A t → S t.succ → ℝ}
    {πbar : MarkovPolicy S A}
    (hAss : MDPNoUniformlyBetter P c πbar)
    (t : Fin T) (s : S t.castSucc) (a : A t) : Measure (S t.succ) :=
  (P t s a)[|mdpWitnessSet hAss t s a]

/-- Definitional equality for `Papers.arxiv_2611_23640.mdpCondMeasure`. -/
lemma mdpCondMeasure_def
    {P : (t : Fin T) → S t.castSucc → A t → Measure (S t.succ)}
    {c : (t : Fin T) → S t.castSucc → A t → S t.succ → ℝ}
    {πbar : MarkovPolicy S A}
    (hAss : MDPNoUniformlyBetter P c πbar)
    (t : Fin T) (s : S t.castSucc) (a : A t) :
    mdpCondMeasure hAss t s a = (P t s a)[|mdpWitnessSet hAss t s a] := rfl

/-- Each conditional transition measure `mdpCondMeasure hAss t s a` is a probability measure. -/
lemma isProbabilityMeasure_mdpCondMeasure
    {P : (t : Fin T) → S t.castSucc → A t → Measure (S t.succ)}
    [∀ t s a, IsProbabilityMeasure (P t s a)]
    {c : (t : Fin T) → S t.castSucc → A t → S t.succ → ℝ}
    {πbar : MarkovPolicy S A}
    (hAss : MDPNoUniformlyBetter P c πbar)
    (t : Fin T) (s : S t.castSucc) (a : A t) :
    IsProbabilityMeasure (mdpCondMeasure hAss t s a) :=
  cond_isProbabilityMeasure_of_pos (P t s a) (pos_measure_mdpWitnessSet hAss t s a)

/-- Almost-everywhere cost dominance of `πbar` under `mdpCondMeasure`. -/
lemma ae_mdpCondMeasure
    {P : (t : Fin T) → S t.castSucc → A t → Measure (S t.succ)}
    {c : (t : Fin T) → S t.castSucc → A t → S t.succ → ℝ}
    {πbar : MarkovPolicy S A}
    (hAss : MDPNoUniformlyBetter P c πbar)
    (t : Fin T) (s : S t.castSucc) (a : A t) :
    ∀ᵐ s' ∂(mdpCondMeasure hAss t s a), c t s (πbar t s) s' ≤ c t s a s' :=
  Measure.ae_smul_measure (ae_restrict_mdpWitnessSet hAss t s a) _

/-- Constructed conditional risk measure `(3.1)` (`\label{tail_risk_mdp}`) for an explicit
conditioning set family `C`. -/
@[expose]
noncomputable def mdpTailRiskWith
    (R : (t : Fin T) → Measure (S t.succ) → (S t.succ → ℝ) → ℝ)
    (P : (t : Fin T) → S t.castSucc → A t → Measure (S t.succ))
    (c : (t : Fin T) → S t.castSucc → A t → S t.succ → ℝ)
    (πbar : MarkovPolicy S A)
    (C : MarkovPolicy S A → (t : Fin T) → S t.castSucc → Set (S t.succ))
    (t : Fin T) (s : S t.castSucc) (Z : S t.succ → ℝ) : ℝ :=
  sSup (Set.range fun π : MarkovPolicy S A ↦
    R t ((P t s (π t s))[|C π t s]) (fun s' ↦ Z s' - c t s (πbar t s) s'))

/-- Definitional equality for `Papers.arxiv_2611_23640.mdpTailRiskWith`. -/
lemma mdpTailRiskWith_def
    (R : (t : Fin T) → Measure (S t.succ) → (S t.succ → ℝ) → ℝ)
    (P : (t : Fin T) → S t.castSucc → A t → Measure (S t.succ))
    (c : (t : Fin T) → S t.castSucc → A t → S t.succ → ℝ)
    (πbar : MarkovPolicy S A)
    (C : MarkovPolicy S A → (t : Fin T) → S t.castSucc → Set (S t.succ))
    (t : Fin T) (s : S t.castSucc) :
    mdpTailRiskWith R P c πbar C t s = fun Z ↦ sSup (Set.range fun π : MarkovPolicy S A ↦
      R t ((P t s (π t s))[|C π t s]) (fun s' ↦ Z s' - c t s (πbar t s) s')) := rfl

/-- Pointwise evaluation of `Papers.arxiv_2611_23640.mdpTailRiskWith`. -/
@[simp, grind =] lemma mdpTailRiskWith_apply
    (R : (t : Fin T) → Measure (S t.succ) → (S t.succ → ℝ) → ℝ)
    (P : (t : Fin T) → S t.castSucc → A t → Measure (S t.succ))
    (c : (t : Fin T) → S t.castSucc → A t → S t.succ → ℝ)
    (πbar : MarkovPolicy S A)
    (C : MarkovPolicy S A → (t : Fin T) → S t.castSucc → Set (S t.succ))
    (t : Fin T) (s : S t.castSucc) (Z : S t.succ → ℝ) :
    mdpTailRiskWith R P c πbar C t s Z = sSup (Set.range fun π : MarkovPolicy S A ↦
      R t ((P t s (π t s))[|C π t s]) (fun s' ↦ Z s' - c t s (πbar t s) s')) := rfl

/-- Constructed conditional risk measure `(3.1)` (`\label{tail_risk_mdp}`) using the witness
events from `MDPNoUniformlyBetter`. -/
@[expose]
noncomputable def mdpTailRisk
    (R : (t : Fin T) → Measure (S t.succ) → (S t.succ → ℝ) → ℝ)
    {P : (t : Fin T) → S t.castSucc → A t → Measure (S t.succ)}
    {c : (t : Fin T) → S t.castSucc → A t → S t.succ → ℝ}
    {πbar : MarkovPolicy S A}
    (hAss : MDPNoUniformlyBetter P c πbar)
    (t : Fin T) (s : S t.castSucc) (Z : S t.succ → ℝ) : ℝ :=
  mdpTailRiskWith R P c πbar (fun π t s ↦ mdpWitnessSet hAss t s (π t s)) t s Z

/-- Definitional equality for `Papers.arxiv_2611_23640.mdpTailRisk`. -/
lemma mdpTailRisk_def
    (R : (t : Fin T) → Measure (S t.succ) → (S t.succ → ℝ) → ℝ)
    {P : (t : Fin T) → S t.castSucc → A t → Measure (S t.succ)}
    {c : (t : Fin T) → S t.castSucc → A t → S t.succ → ℝ}
    {πbar : MarkovPolicy S A}
    (hAss : MDPNoUniformlyBetter P c πbar)
    (t : Fin T) (s : S t.castSucc) :
    mdpTailRisk R hAss t s =
      mdpTailRiskWith R P c πbar (fun π t s ↦ mdpWitnessSet hAss t s (π t s)) t s := rfl

/-- Pointwise evaluation of `Papers.arxiv_2611_23640.mdpTailRisk`. -/
@[simp, grind =] lemma mdpTailRisk_apply
    (R : (t : Fin T) → Measure (S t.succ) → (S t.succ → ℝ) → ℝ)
    {P : (t : Fin T) → S t.castSucc → A t → Measure (S t.succ)}
    {c : (t : Fin T) → S t.castSucc → A t → S t.succ → ℝ}
    {πbar : MarkovPolicy S A}
    (hAss : MDPNoUniformlyBetter P c πbar)
    (t : Fin T) (s : S t.castSucc) (Z : S t.succ → ℝ) :
    mdpTailRisk R hAss t s Z = sSup (Set.range fun π : MarkovPolicy S A ↦
      R t (mdpCondMeasure hAss t s (π t s)) (fun s' ↦ Z s' - c t s (πbar t s) s')) := rfl

/-- Backward-recursive value function `(3.2)` (`\label{value_pi_mdp}`) for an explicit
conditioning set family `C`. -/
@[expose]
noncomputable def mdpValueFunctionWith
    (R : (t : Fin T) → Measure (S t.succ) → (S t.succ → ℝ) → ℝ)
    (P : (t : Fin T) → S t.castSucc → A t → Measure (S t.succ))
    (c : (t : Fin T) → S t.castSucc → A t → S t.succ → ℝ)
    (πbar : MarkovPolicy S A)
    (C : MarkovPolicy S A → (t : Fin T) → S t.castSucc → Set (S t.succ))
    (π : MarkovPolicy S A) (k : Fin (T + 1)) : S k → ℝ :=
  Fin.reverseInduction (fun _ ↦ 0)
    (fun t Vnext s ↦ mdpTailRiskWith R P c πbar C t s
      (fun s' ↦ c t s (π t s) s' + Vnext s')) k

/-- Terminal boundary condition `V^π_{T+1} ≡ 0` for `mdpValueFunctionWith`. -/
@[simp, grind =] lemma mdpValueFunctionWith_last
    (R : (t : Fin T) → Measure (S t.succ) → (S t.succ → ℝ) → ℝ)
    (P : (t : Fin T) → S t.castSucc → A t → Measure (S t.succ))
    (c : (t : Fin T) → S t.castSucc → A t → S t.succ → ℝ)
    (πbar : MarkovPolicy S A)
    (C : MarkovPolicy S A → (t : Fin T) → S t.castSucc → Set (S t.succ))
    (π : MarkovPolicy S A) (s : S (Fin.last T)) :
    mdpValueFunctionWith R P c πbar C π (Fin.last T) s = 0 := by
  rw [mdpValueFunctionWith, Fin.reverseInduction_last]

/-- Dynamic programming recursion `(3.2)` for `mdpValueFunctionWith`. -/
@[simp, grind =] lemma mdpValueFunctionWith_castSucc
    (R : (t : Fin T) → Measure (S t.succ) → (S t.succ → ℝ) → ℝ)
    (P : (t : Fin T) → S t.castSucc → A t → Measure (S t.succ))
    (c : (t : Fin T) → S t.castSucc → A t → S t.succ → ℝ)
    (πbar : MarkovPolicy S A)
    (C : MarkovPolicy S A → (t : Fin T) → S t.castSucc → Set (S t.succ))
    (π : MarkovPolicy S A) (t : Fin T) (s : S t.castSucc) :
    mdpValueFunctionWith R P c πbar C π t.castSucc s =
      mdpTailRiskWith R P c πbar C t s
        (fun s' ↦ c t s (π t s) s' +
          mdpValueFunctionWith R P c πbar C π t.succ s') := by
  rw [mdpValueFunctionWith, Fin.reverseInduction_castSucc]
  rfl

/-- Backward-recursive value function `(3.2)` (`\label{value_pi_mdp}`) using the witness events
from `MDPNoUniformlyBetter`. -/
@[expose]
noncomputable def mdpValueFunction
    (R : (t : Fin T) → Measure (S t.succ) → (S t.succ → ℝ) → ℝ)
    {P : (t : Fin T) → S t.castSucc → A t → Measure (S t.succ)}
    {c : (t : Fin T) → S t.castSucc → A t → S t.succ → ℝ}
    {πbar : MarkovPolicy S A}
    (hAss : MDPNoUniformlyBetter P c πbar)
    (π : MarkovPolicy S A) (k : Fin (T + 1)) : S k → ℝ :=
  mdpValueFunctionWith R P c πbar (fun π t s ↦ mdpWitnessSet hAss t s (π t s)) π k

/-- Definitional equality for `Papers.arxiv_2611_23640.mdpValueFunction`. -/
lemma mdpValueFunction_def
    (R : (t : Fin T) → Measure (S t.succ) → (S t.succ → ℝ) → ℝ)
    {P : (t : Fin T) → S t.castSucc → A t → Measure (S t.succ)}
    {c : (t : Fin T) → S t.castSucc → A t → S t.succ → ℝ}
    {πbar : MarkovPolicy S A}
    (hAss : MDPNoUniformlyBetter P c πbar)
    (π : MarkovPolicy S A) (k : Fin (T + 1)) :
    mdpValueFunction R hAss π k =
      mdpValueFunctionWith R P c πbar
        (fun π t s ↦ mdpWitnessSet hAss t s (π t s)) π k := rfl

/-- Terminal boundary condition `V^π_{T+1} ≡ 0` for `mdpValueFunction`. -/
@[simp, grind =] lemma mdpValueFunction_last
    (R : (t : Fin T) → Measure (S t.succ) → (S t.succ → ℝ) → ℝ)
    {P : (t : Fin T) → S t.castSucc → A t → Measure (S t.succ)}
    {c : (t : Fin T) → S t.castSucc → A t → S t.succ → ℝ}
    {πbar : MarkovPolicy S A}
    (hAss : MDPNoUniformlyBetter P c πbar)
    (π : MarkovPolicy S A) (s : S (Fin.last T)) :
    mdpValueFunction R hAss π (Fin.last T) s = 0 :=
  mdpValueFunctionWith_last R P c πbar _ π s

/-- Dynamic programming recursion `(3.2)` for `mdpValueFunction`. -/
@[simp, grind =] lemma mdpValueFunction_castSucc
    (R : (t : Fin T) → Measure (S t.succ) → (S t.succ → ℝ) → ℝ)
    {P : (t : Fin T) → S t.castSucc → A t → Measure (S t.succ)}
    {c : (t : Fin T) → S t.castSucc → A t → S t.succ → ℝ}
    {πbar : MarkovPolicy S A}
    (hAss : MDPNoUniformlyBetter P c πbar)
    (π : MarkovPolicy S A) (t : Fin T) (s : S t.castSucc) :
    mdpValueFunction R hAss π t.castSucc s =
      mdpTailRisk R hAss t s
        (fun s' ↦ c t s (π t s) s' + mdpValueFunction R hAss π t.succ s') :=
  mdpValueFunctionWith_castSucc R P c πbar _ π t s

end MDPDefinitions

/-! ### Proposition 3.1: Time consistency for Markov policies -/

section Proposition31

variable {T : ℕ} {S : Fin (T + 1) → Type*} [∀ k, MeasurableSpace (S k)] {A : Fin T → Type*}

/-- If `R t Q 0 = 0` for every probability measure `Q`, then `V^{\bar{\pi}}_k ≡ 0` for every stage
`k`. -/
theorem mdpValueFunction_piBar_eq_zero
    (R : (t : Fin T) → Measure (S t.succ) → (S t.succ → ℝ) → ℝ)
    {P : (t : Fin T) → S t.castSucc → A t → Measure (S t.succ)}
    [∀ t s a, IsProbabilityMeasure (P t s a)]
    {c : (t : Fin T) → S t.castSucc → A t → S t.succ → ℝ}
    {πbar : MarkovPolicy S A}
    (hAss : MDPNoUniformlyBetter P c πbar)
    (hzero : ∀ (t : Fin T) (Q : Measure (S t.succ)), IsProbabilityMeasure Q → R t Q 0 = 0)
    (k : Fin (T + 1)) (s : S k) :
    mdpValueFunction R hAss πbar k s = 0 := by
  induction k using Fin.reverseInduction with
  | last => simp
  | cast t ih =>
    rw [mdpValueFunction_castSucc, mdpTailRisk_apply]
    have hconst0 : ∀ π' : MarkovPolicy S A,
        R t (mdpCondMeasure hAss t s (π' t s))
          (fun s' ↦ c t s (πbar t s) s' + mdpValueFunction R hAss πbar t.succ s' -
            c t s (πbar t s) s') = 0 := fun π' ↦ by
      have hfun : (fun s' ↦ c t s (πbar t s) s' + mdpValueFunction R hAss πbar t.succ s' -
          c t s (πbar t s) s') = (0 : S t.succ → ℝ) := by
        ext s'; simp [ih s']
      rw [hfun]
      exact hzero t _ (isProbabilityMeasure_mdpCondMeasure hAss t s (π' t s))
    have hrng : Set.range (fun π' : MarkovPolicy S A ↦
        R t (mdpCondMeasure hAss t s (π' t s))
          (fun s' ↦ c t s (πbar t s) s' + mdpValueFunction R hAss πbar t.succ s' -
            c t s (πbar t s) s')) = {0} := by
      ext y; simp only [mem_range, mem_singleton_iff]
      exact ⟨fun ⟨π', hπ'⟩ ↦ hπ' ▸ hconst0 π',
        fun hy ↦ ⟨πbar, hy ▸ hconst0 πbar⟩⟩
    rw [hrng, csSup_singleton]

private lemma abs_risk_le_of_mono_const {Ω : Type*} [MeasurableSpace Ω]
    {Q : Measure Ω} [IsProbabilityMeasure Q] {R : (Ω → ℝ) → ℝ}
    (hmono : ∀ (f g : Ω → ℝ) (M : ℝ),
      (∀ ω, |f ω| ≤ M) → (∀ ω, |g ω| ≤ M) → f ≤ᵐ[Q] g → R f ≤ R g)
    (hconst : ∀ b : ℝ, R (fun _ ↦ b) = b)
    {f : Ω → ℝ} {M : ℝ} (hf : ∀ ω, |f ω| ≤ M) :
    |R f| ≤ M := by
  obtain ⟨ω₀⟩ := nonempty_of_isProbabilityMeasure Q
  have hM0 : 0 ≤ M := (abs_nonneg (f ω₀)).trans (hf ω₀)
  have hneg : ∀ _ : Ω, |(-M : ℝ)| ≤ M := fun _ ↦ by simp [abs_neg, abs_of_nonneg hM0]
  have hpos : ∀ _ : Ω, |M| ≤ M := fun _ ↦ by simp [abs_of_nonneg hM0]
  have hlo : -M ≤ R f := by
    rw [← hconst (-M)]
    exact hmono (fun _ ↦ -M) f M hneg hf (ae_of_all Q fun ω ↦ (abs_le.mp (hf ω)).1)
  have hhi : R f ≤ M := by
    rw [← hconst M]
    exact hmono f (fun _ ↦ M) M hf hpos (ae_of_all Q fun ω ↦ (abs_le.mp (hf ω)).2)
  exact abs_le.mpr ⟨hlo, hhi⟩

private lemma mdpTailRisk_bddAbove_and_abs_le
    (R : (t : Fin T) → Measure (S t.succ) → (S t.succ → ℝ) → ℝ)
    {P : (t : Fin T) → S t.castSucc → A t → Measure (S t.succ)}
    [∀ t s a, IsProbabilityMeasure (P t s a)]
    {c : (t : Fin T) → S t.castSucc → A t → S t.succ → ℝ}
    {πbar : MarkovPolicy S A}
    (hAss : MDPNoUniformlyBetter P c πbar)
    (hmono : ∀ (t : Fin T) (Q : Measure (S t.succ)), IsProbabilityMeasure Q →
      ∀ (f g : S t.succ → ℝ) (M : ℝ),
        (∀ s', |f s'| ≤ M) → (∀ s', |g s'| ≤ M) → f ≤ᵐ[Q] g → R t Q f ≤ R t Q g)
    (hconst : ∀ (t : Fin T) (Q : Measure (S t.succ)), IsProbabilityMeasure Q →
      ∀ b : ℝ, R t Q (fun _ ↦ b) = b)
    {B : ℝ} (hc_bdd : ∀ t s a s', |c t s a s'| ≤ B)
    (t : Fin T) (s : S t.castSucc) {g : S t.succ → ℝ} {M : ℝ} (hg : ∀ s', |g s'| ≤ M) :
    BddAbove (Set.range fun π' : MarkovPolicy S A ↦
      R t (mdpCondMeasure hAss t s (π' t s)) (fun s' ↦ g s' - c t s (πbar t s) s')) ∧
    |mdpTailRisk R hAss t s g| ≤ max M 0 + max B 0 := by
  let M' : ℝ := max M 0 + max B 0
  have hdiff_bdd : ∀ s', |g s' - c t s (πbar t s) s'| ≤ M' := fun s' ↦ by
    have h1 := (hg s').trans (le_max_left M 0)
    have h2 := (hc_bdd t s (πbar t s) s').trans (le_max_left B 0)
    exact (abs_sub _ _).trans (add_le_add h1 h2)
  have hterm_bdd : ∀ π' : MarkovPolicy S A,
      |R t (mdpCondMeasure hAss t s (π' t s))
        (fun s' ↦ g s' - c t s (πbar t s) s')| ≤ M' := by
    intro π'
    have hQ : IsProbabilityMeasure (mdpCondMeasure hAss t s (π' t s)) :=
      isProbabilityMeasure_mdpCondMeasure hAss t s (π' t s)
    exact abs_risk_le_of_mono_const (hmono t _ hQ) (hconst t _ hQ) hdiff_bdd
  have hbdd : BddAbove (Set.range fun π' : MarkovPolicy S A ↦
      R t (mdpCondMeasure hAss t s (π' t s)) (fun s' ↦ g s' - c t s (πbar t s) s')) :=
    ⟨M', by rintro _ ⟨π', rfl⟩; exact (le_abs_self _).trans (hterm_bdd π')⟩
  refine ⟨hbdd, ?_⟩
  rw [mdpTailRisk_apply]
  refine abs_le.mpr ⟨?_, csSup_le ⟨_, πbar, rfl⟩ ?_⟩
  · have hbar := (abs_le.mp (hterm_bdd πbar)).1
    exact hbar.trans (le_csSup hbdd ⟨πbar, rfl⟩)
  · rintro _ ⟨π', rfl⟩; exact (le_abs_self _).trans (hterm_bdd π')

private lemma mdpValueFunction_bdd
    (R : (t : Fin T) → Measure (S t.succ) → (S t.succ → ℝ) → ℝ)
    {P : (t : Fin T) → S t.castSucc → A t → Measure (S t.succ)}
    [∀ t s a, IsProbabilityMeasure (P t s a)]
    {c : (t : Fin T) → S t.castSucc → A t → S t.succ → ℝ}
    {πbar : MarkovPolicy S A}
    (hAss : MDPNoUniformlyBetter P c πbar)
    (hmono : ∀ (t : Fin T) (Q : Measure (S t.succ)), IsProbabilityMeasure Q →
      ∀ (f g : S t.succ → ℝ) (M : ℝ),
        (∀ s', |f s'| ≤ M) → (∀ s', |g s'| ≤ M) → f ≤ᵐ[Q] g → R t Q f ≤ R t Q g)
    (hconst : ∀ (t : Fin T) (Q : Measure (S t.succ)), IsProbabilityMeasure Q →
      ∀ b : ℝ, R t Q (fun _ ↦ b) = b)
    {B : ℝ} (hc_bdd : ∀ t s a s', |c t s a s'| ≤ B)
    (π : MarkovPolicy S A) (k : Fin (T + 1)) :
    ∃ M : ℝ, ∀ s : S k, |mdpValueFunction R hAss π k s| ≤ M := by
  induction k using Fin.reverseInduction with
  | last => exact ⟨0, fun s ↦ by simp⟩
  | cast t ih =>
    obtain ⟨M, hM⟩ := ih
    refine ⟨max (max B 0 + max M 0) 0 + max B 0, fun s ↦ ?_⟩
    rw [mdpValueFunction_castSucc]
    have hg : ∀ s', |c t s (π t s) s' + mdpValueFunction R hAss π t.succ s'| ≤
        max B 0 + max M 0 := fun s' ↦
      (abs_add_le _ _).trans (add_le_add ((hc_bdd t s (π t s) s').trans (le_max_left B 0))
        ((hM s').trans (le_max_left M 0)))
    exact (mdpTailRisk_bddAbove_and_abs_le R hAss hmono hconst hc_bdd t s hg).2

/-- **Proposition 3.1 (`\label{prop_tc_mdp}`, bounded-cost form without `BddAbove` or `V^π`
measurability assumptions)**: under boundedness of `c` and monotonicity + constant calibration of
`R` on bounded functions, `V^{\bar{\pi}}_k ≡ 0` and `V^{\bar{\pi}}_k(s) ≤ V^\pi_k(s)` for all
`π`, `k`, `s`. -/
theorem mdp_time_consistency_bounded
    (R : (t : Fin T) → Measure (S t.succ) → (S t.succ → ℝ) → ℝ)
    {P : (t : Fin T) → S t.castSucc → A t → Measure (S t.succ)}
    [∀ t s a, IsProbabilityMeasure (P t s a)]
    {c : (t : Fin T) → S t.castSucc → A t → S t.succ → ℝ}
    {πbar : MarkovPolicy S A}
    (hAss : MDPNoUniformlyBetter P c πbar)
    (hmono : ∀ (t : Fin T) (Q : Measure (S t.succ)), IsProbabilityMeasure Q →
      ∀ (f g : S t.succ → ℝ) (M : ℝ),
        (∀ s', |f s'| ≤ M) → (∀ s', |g s'| ≤ M) → f ≤ᵐ[Q] g → R t Q f ≤ R t Q g)
    (hconst : ∀ (t : Fin T) (Q : Measure (S t.succ)), IsProbabilityMeasure Q →
      ∀ b : ℝ, R t Q (fun _ ↦ b) = b)
    {B : ℝ} (hc_bdd : ∀ t s a s', |c t s a s'| ≤ B)
    (π : MarkovPolicy S A) (k : Fin (T + 1)) (s : S k) :
    mdpValueFunction R hAss πbar k s = 0 ∧
      mdpValueFunction R hAss πbar k s ≤ mdpValueFunction R hAss π k s := by
  have hzero : ∀ (t : Fin T) (Q : Measure (S t.succ)), IsProbabilityMeasure Q → R t Q 0 = 0 :=
    fun t Q hQ ↦ hconst t Q hQ 0
  refine ⟨mdpValueFunction_piBar_eq_zero R hAss hzero k s, ?_⟩
  induction k using Fin.reverseInduction with
  | last => simp
  | cast t ih =>
    rw [mdpValueFunction_piBar_eq_zero R hAss hzero t.castSucc s, mdpValueFunction_castSucc]
    have hQ : IsProbabilityMeasure (mdpCondMeasure hAss t s (π t s)) :=
      isProbabilityMeasure_mdpCondMeasure hAss t s (π t s)
    let M0 : ℝ := 2 * max B 0
    have h0_bdd : ∀ s' : S t.succ, |(0 : S t.succ → ℝ) s'| ≤ M0 := fun _ ↦ by
      simp [M0]
    have hZ_bdd : ∀ s' : S t.succ,
        |c t s (π t s) s' - c t s (πbar t s) s'| ≤ M0 := fun s' ↦ by
      have h1 := (hc_bdd t s (π t s) s').trans (le_max_left B 0)
      have h2 := (hc_bdd t s (πbar t s) s').trans (le_max_left B 0)
      simpa [M0, two_mul] using (abs_sub _ _).trans (add_le_add h1 h2)
    have hstep_a : 0 ≤ R t (mdpCondMeasure hAss t s (π t s))
        (fun s' ↦ c t s (π t s) s' - c t s (πbar t s) s') := by
      rw [← hzero t _ hQ]
      exact hmono t _ hQ 0 _ M0 h0_bdd hZ_bdd
        ((ae_mdpCondMeasure hAss t s (π t s)).mono fun s' hs' ↦ sub_nonneg.mpr hs')
    have hstep_b : R t (mdpCondMeasure hAss t s (π t s))
          (fun s' ↦ c t s (π t s) s' - c t s (πbar t s) s') ≤
        mdpTailRisk R hAss t s (fun s' ↦ c t s (π t s) s') := by
      rw [mdpTailRisk_apply]
      exact le_csSup (mdpTailRisk_bddAbove_and_abs_le R hAss hmono hconst hc_bdd t s
        (fun s' ↦ hc_bdd t s (π t s) s')).1 ⟨π, rfl⟩
    obtain ⟨MV, hMV⟩ := mdpValueFunction_bdd R hAss hmono hconst hc_bdd π t.succ
    let M1 : ℝ := 2 * max B 0 + max MV 0
    have hstep_d : mdpTailRisk R hAss t s (fun s' ↦ c t s (π t s) s') ≤
        mdpTailRisk R hAss t s (fun s' ↦ c t s (π t s) s' +
          mdpValueFunction R hAss π t.succ s') := by
      have hbdd_rhs := (mdpTailRisk_bddAbove_and_abs_le R hAss hmono hconst hc_bdd t s
        (fun s' ↦ (abs_add_le _ _).trans (add_le_add ((hc_bdd t s (π t s) s').trans
          (le_max_left B 0)) ((hMV s').trans (le_max_left MV 0))))).1
      rw [mdpTailRisk_apply, mdpTailRisk_apply]
      refine csSup_le ⟨_, πbar, rfl⟩ ?_
      rintro _ ⟨π', rfl⟩
      have hQ' : IsProbabilityMeasure (mdpCondMeasure hAss t s (π' t s)) :=
        isProbabilityMeasure_mdpCondMeasure hAss t s (π' t s)
      have hL_bdd : ∀ s', |c t s (π t s) s' - c t s (πbar t s) s'| ≤ M1 := fun s' ↦
        (hZ_bdd s').trans (le_add_of_nonneg_right (le_max_right MV 0))
      have hR_bdd : ∀ s',
          |c t s (π t s) s' + mdpValueFunction R hAss π t.succ s' -
            c t s (πbar t s) s'| ≤ M1 := fun s' ↦ by
        have h1 := (hc_bdd t s (π t s) s').trans (le_max_left B 0)
        have h2 := (hMV s').trans (le_max_left MV 0)
        have h3 := (hc_bdd t s (πbar t s) s').trans (le_max_left B 0)
        have htri : |c t s (π t s) s' + mdpValueFunction R hAss π t.succ s' -
            c t s (πbar t s) s'| ≤
            |c t s (π t s) s'| + |mdpValueFunction R hAss π t.succ s'| +
              |c t s (πbar t s) s'| :=
          (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
        refine htri.trans ?_
        linarith
      have hle_ae : (fun s' ↦ c t s (π t s) s' - c t s (πbar t s) s') ≤ᵐ[
            mdpCondMeasure hAss t s (π' t s)]
          fun s' ↦ c t s (π t s) s' + mdpValueFunction R hAss π t.succ s' -
            c t s (πbar t s) s' := ae_of_all _ fun s' ↦ by
        have hih := ih s'
        rw [mdpValueFunction_piBar_eq_zero R hAss hzero t.succ s'] at hih
        linarith
      exact (hmono t _ hQ' _ _ M1 hL_bdd hR_bdd hle_ae).trans (le_csSup hbdd_rhs ⟨π', rfl⟩)
    exact hstep_a.trans (hstep_b.trans hstep_d)

/-- **Proposition 3.1 (`\label{prop_tc_mdp}`, discrete-state form)**: when all state spaces carry
`DiscreteMeasurableSpace`, `c` is uniformly bounded, and `R t Q` satisfies `(A1)`–`(A3)` on
`boundedMeasurableRiskSpace (S t.succ)`, `V^{\bar{\pi}}_k ≡ 0` and
`V^{\bar{\pi}}_k(s) ≤ V^\pi_k(s)` for all `π`, `k`, `s` without any extra `BddAbove` or `V^π`
measurability hypotheses. -/
theorem mdp_time_consistency_discrete
    [∀ k, DiscreteMeasurableSpace (S k)]
    (R : (t : Fin T) → Measure (S t.succ) → (S t.succ → ℝ) → ℝ)
    {P : (t : Fin T) → S t.castSucc → A t → Measure (S t.succ)}
    [∀ t s a, IsProbabilityMeasure (P t s a)]
    {c : (t : Fin T) → S t.castSucc → A t → S t.succ → ℝ}
    {πbar : MarkovPolicy S A}
    (hAss : MDPNoUniformlyBetter P c πbar)
    (hR : ∀ (t : Fin T) (Q : Measure (S t.succ)), IsProbabilityMeasure Q →
      IsRiskMeasureOn Q (boundedMeasurableRiskSpace (S t.succ)) (R t Q) ∧
        IsPosHomOn (boundedMeasurableRiskSpace (S t.succ)) (R t Q))
    {B : ℝ} (hc_bdd : ∀ t s a s', |c t s a s'| ≤ B)
    (π : MarkovPolicy S A) (k : Fin (T + 1)) (s : S k) :
    mdpValueFunction R hAss πbar k s = 0 ∧
      mdpValueFunction R hAss πbar k s ≤ mdpValueFunction R hAss π k s := by
  refine mdp_time_consistency_bounded R hAss ?_ ?_ hc_bdd π k s
  · intro t Q hQ f g M hf hg hle
    exact (hR t Q hQ).1.isMonotoneOn g ⟨Measurable.of_discrete, M, hg⟩
      f ⟨Measurable.of_discrete, M, hf⟩ hle
  · intro t Q hQ b
    exact (hR t Q hQ).1.map_const_of_posHom (hR t Q hQ).2 b

/-- **Proposition 3.1 (`\label{prop_tc_mdp}`, general risk-space form)**: under axioms
`(A1)`–`(A3)` on risk spaces `Z_space t`, membership of stage costs and `V^π_{t+1}` in
`Z_space t`, and upper boundedness of the tail-risk ranges, `V^{\bar{\pi}}_k ≡ 0` and
`V^{\bar{\pi}}_k(s) ≤ V^\pi_k(s)` for all `π`, `k`, `s`. -/
theorem mdp_time_consistency
    (Z_space : (t : Fin T) → Submodule ℝ (S t.succ → ℝ))
    (R : (t : Fin T) → Measure (S t.succ) → (S t.succ → ℝ) → ℝ)
    {P : (t : Fin T) → S t.castSucc → A t → Measure (S t.succ)}
    [∀ t s a, IsProbabilityMeasure (P t s a)]
    {c : (t : Fin T) → S t.castSucc → A t → S t.succ → ℝ}
    {πbar : MarkovPolicy S A}
    (hAss : MDPNoUniformlyBetter P c πbar)
    (hR : ∀ (t : Fin T) (Q : Measure (S t.succ)), IsProbabilityMeasure Q →
      IsRiskMeasureOn Q (Z_space t) (R t Q) ∧ IsPosHomOn (Z_space t) (R t Q))
    (hc_mem : ∀ (t : Fin T) (s : S t.castSucc) (a : A t), c t s a ∈ Z_space t)
    (π : MarkovPolicy S A)
    (hV_mem : ∀ t : Fin T, mdpValueFunction R hAss π t.succ ∈ Z_space t)
    (hbdd_c : ∀ (t : Fin T) (s : S t.castSucc),
      BddAbove (Set.range fun π' : MarkovPolicy S A ↦
        R t (mdpCondMeasure hAss t s (π' t s))
          (fun s' ↦ c t s (π t s) s' - c t s (πbar t s) s')))
    (hbdd_V : ∀ (t : Fin T) (s : S t.castSucc),
      BddAbove (Set.range fun π' : MarkovPolicy S A ↦
        R t (mdpCondMeasure hAss t s (π' t s))
          (fun s' ↦ c t s (π t s) s' + mdpValueFunction R hAss π t.succ s' -
            c t s (πbar t s) s')))
    (k : Fin (T + 1)) (s : S k) :
    mdpValueFunction R hAss πbar k s = 0 ∧
      mdpValueFunction R hAss πbar k s ≤ mdpValueFunction R hAss π k s := by
  have hzero : ∀ (t : Fin T) (Q : Measure (S t.succ)), IsProbabilityMeasure Q → R t Q 0 = 0 :=
    fun t Q hQ ↦ (hR t Q hQ).2.map_zero
  refine ⟨mdpValueFunction_piBar_eq_zero R hAss hzero k s, ?_⟩
  induction k using Fin.reverseInduction with
  | last => simp
  | cast t ih =>
    rw [mdpValueFunction_piBar_eq_zero R hAss hzero t.castSucc s, mdpValueFunction_castSucc]
    have hQ : IsProbabilityMeasure (mdpCondMeasure hAss t s (π t s)) :=
      isProbabilityMeasure_mdpCondMeasure hAss t s (π t s)
    have hdiff_mem : (fun s' ↦ c t s (π t s) s' - c t s (πbar t s) s') ∈ Z_space t :=
      (Z_space t).sub_mem (hc_mem t s (π t s)) (hc_mem t s (πbar t s))
    have hsum_mem : (fun s' ↦ c t s (π t s) s' + mdpValueFunction R hAss π t.succ s' -
        c t s (πbar t s) s') ∈ Z_space t :=
      (Z_space t).sub_mem ((Z_space t).add_mem (hc_mem t s (π t s)) (hV_mem t))
        (hc_mem t s (πbar t s))
    have hstep_a : 0 ≤ R t (mdpCondMeasure hAss t s (π t s))
        (fun s' ↦ c t s (π t s) s' - c t s (πbar t s) s') := by
      rw [← hzero t _ hQ]
      exact (hR t _ hQ).1.isMonotoneOn _ hdiff_mem 0 (Z_space t).zero_mem
        ((ae_mdpCondMeasure hAss t s (π t s)).mono fun s' hs' ↦ sub_nonneg.mpr hs')
    have hstep_b : R t (mdpCondMeasure hAss t s (π t s))
          (fun s' ↦ c t s (π t s) s' - c t s (πbar t s) s') ≤
        mdpTailRisk R hAss t s (fun s' ↦ c t s (π t s) s') := by
      rw [mdpTailRisk_apply]
      exact le_csSup (hbdd_c t s) ⟨π, rfl⟩
    have hstep_d : mdpTailRisk R hAss t s (fun s' ↦ c t s (π t s) s') ≤
        mdpTailRisk R hAss t s (fun s' ↦ c t s (π t s) s' +
          mdpValueFunction R hAss π t.succ s') := by
      rw [mdpTailRisk_apply, mdpTailRisk_apply]
      refine csSup_le ⟨_, πbar, rfl⟩ ?_
      rintro _ ⟨π', rfl⟩
      have hQ' : IsProbabilityMeasure (mdpCondMeasure hAss t s (π' t s)) :=
        isProbabilityMeasure_mdpCondMeasure hAss t s (π' t s)
      have hle_ae : (fun s' ↦ c t s (π t s) s' - c t s (πbar t s) s') ≤ᵐ[
            mdpCondMeasure hAss t s (π' t s)]
          fun s' ↦ c t s (π t s) s' + mdpValueFunction R hAss π t.succ s' -
            c t s (πbar t s) s' := ae_of_all _ fun s' ↦ by
        have hih := ih s'
        rw [mdpValueFunction_piBar_eq_zero R hAss hzero t.succ s'] at hih
        linarith
      exact ((hR t _ hQ').1.isMonotoneOn _ hsum_mem _ hdiff_mem hle_ae).trans
        (le_csSup (hbdd_V t s) ⟨π', rfl⟩)
    exact hstep_a.trans (hstep_b.trans hstep_d)

end Proposition31

/-! ### History-dependent policies (lines 760–766) -/

section HistoryDependent

variable {T : ℕ} {S : Fin (T + 1) → Type*} [∀ k, MeasurableSpace (S k)] {A : Fin T → Type*}

/-- History-dependent analogue of Assumption 3.1 (lines 762–764): for every stage `t`, history
`h`, and action `a`, there is a measurable event `C ⊆ S t.succ` of positive
`P t (historyCurrentState h) a`-measure on which `πbar t h` has cost at most `a` a.e. -/
@[expose]
def MDPHistoryNoUniformlyBetter
    (P : (t : Fin T) → S t.castSucc → A t → Measure (S t.succ))
    (c : (t : Fin T) → S t.castSucc → A t → S t.succ → ℝ)
    (πbar : HistoryPolicy S A) : Prop :=
  ∀ (t : Fin T) (h : HistoryState S t) (a : A t),
    ∃ C : Set (S t.succ), MeasurableSet C ∧ 0 < P t (historyCurrentState h) a C ∧
      ∀ᵐ s' ∂((P t (historyCurrentState h) a).restrict C),
        c t (historyCurrentState h) (πbar t h) s' ≤ c t (historyCurrentState h) a s'

/-- Definitional equality for `Papers.arxiv_2611_23640.MDPHistoryNoUniformlyBetter`. -/
lemma mdpHistoryNoUniformlyBetter_def
    (P : (t : Fin T) → S t.castSucc → A t → Measure (S t.succ))
    (c : (t : Fin T) → S t.castSucc → A t → S t.succ → ℝ)
    (πbar : HistoryPolicy S A) :
    MDPHistoryNoUniformlyBetter P c πbar =
      (∀ (t : Fin T) (h : HistoryState S t) (a : A t),
        ∃ C : Set (S t.succ), MeasurableSet C ∧ 0 < P t (historyCurrentState h) a C ∧
          ∀ᵐ s' ∂((P t (historyCurrentState h) a).restrict C),
            c t (historyCurrentState h) (πbar t h) s' ≤ c t (historyCurrentState h) a s') := rfl

/-- Equivalence characterization of `Papers.arxiv_2611_23640.MDPHistoryNoUniformlyBetter`. -/
@[simp, grind =] lemma mdpHistoryNoUniformlyBetter_iff
    {P : (t : Fin T) → S t.castSucc → A t → Measure (S t.succ)}
    {c : (t : Fin T) → S t.castSucc → A t → S t.succ → ℝ}
    {πbar : HistoryPolicy S A} :
    MDPHistoryNoUniformlyBetter P c πbar ↔
      ∀ (t : Fin T) (h : HistoryState S t) (a : A t),
        ∃ C : Set (S t.succ), MeasurableSet C ∧ 0 < P t (historyCurrentState h) a C ∧
          ∀ᵐ s' ∂((P t (historyCurrentState h) a).restrict C),
            c t (historyCurrentState h) (πbar t h) s' ≤
              c t (historyCurrentState h) a s' := Iff.rfl

/-- Policy-quantified formulation of `MDPHistoryNoUniformlyBetter`. -/
theorem mdpHistoryNoUniformlyBetter_iff_forall_policy
    (P : (t : Fin T) → S t.castSucc → A t → Measure (S t.succ))
    (c : (t : Fin T) → S t.castSucc → A t → S t.succ → ℝ)
    (πbar : HistoryPolicy S A) :
    MDPHistoryNoUniformlyBetter P c πbar ↔
      ∀ (π : HistoryPolicy S A) (t : Fin T) (h : HistoryState S t),
        ∃ C : Set (S t.succ), MeasurableSet C ∧ 0 < P t (historyCurrentState h) (π t h) C ∧
          ∀ᵐ s' ∂((P t (historyCurrentState h) (π t h)).restrict C),
            c t (historyCurrentState h) (πbar t h) s' ≤
              c t (historyCurrentState h) (π t h) s' := by
  classical
  constructor
  · exact fun ass π t h ↦ ass t h (π t h)
  · intro ass t h a
    let π : HistoryPolicy S A := fun t' h' ↦ if ht : t' = t then ht ▸ a else πbar t' h'
    have hπ : π t h = a := dite_eq_left rfl
    simpa [hπ] using ass π t h

/-- Witness conditioning event `C_t(h_t, a_t)` extracted from `MDPHistoryNoUniformlyBetter`. -/
@[expose]
noncomputable def mdpHistoryWitnessSet
    {P : (t : Fin T) → S t.castSucc → A t → Measure (S t.succ)}
    {c : (t : Fin T) → S t.castSucc → A t → S t.succ → ℝ}
    {πbar : HistoryPolicy S A}
    (hAss : MDPHistoryNoUniformlyBetter P c πbar)
    (t : Fin T) (h : HistoryState S t) (a : A t) : Set (S t.succ) :=
  (hAss t h a).choose

/-- Positive measure of `mdpHistoryWitnessSet`. -/
lemma pos_measure_mdpHistoryWitnessSet
    {P : (t : Fin T) → S t.castSucc → A t → Measure (S t.succ)}
    {c : (t : Fin T) → S t.castSucc → A t → S t.succ → ℝ}
    {πbar : HistoryPolicy S A}
    (hAss : MDPHistoryNoUniformlyBetter P c πbar)
    (t : Fin T) (h : HistoryState S t) (a : A t) :
    0 < P t (historyCurrentState h) a (mdpHistoryWitnessSet hAss t h a) :=
  (hAss t h a).choose_spec.2.1

/-- Conditional transition measure `(P t (historyCurrentState h) a)[|mdpHistoryWitnessSet ...]`. -/
@[expose]
noncomputable def mdpHistoryCondMeasure
    {P : (t : Fin T) → S t.castSucc → A t → Measure (S t.succ)}
    {c : (t : Fin T) → S t.castSucc → A t → S t.succ → ℝ}
    {πbar : HistoryPolicy S A}
    (hAss : MDPHistoryNoUniformlyBetter P c πbar)
    (t : Fin T) (h : HistoryState S t) (a : A t) : Measure (S t.succ) :=
  (P t (historyCurrentState h) a)[|mdpHistoryWitnessSet hAss t h a]

/-- Definitional equality for `Papers.arxiv_2611_23640.mdpHistoryCondMeasure`. -/
lemma mdpHistoryCondMeasure_def
    {P : (t : Fin T) → S t.castSucc → A t → Measure (S t.succ)}
    {c : (t : Fin T) → S t.castSucc → A t → S t.succ → ℝ}
    {πbar : HistoryPolicy S A}
    (hAss : MDPHistoryNoUniformlyBetter P c πbar)
    (t : Fin T) (h : HistoryState S t) (a : A t) :
    mdpHistoryCondMeasure hAss t h a =
      (P t (historyCurrentState h) a)[|mdpHistoryWitnessSet hAss t h a] := rfl

/-- Each history-dependent conditional measure is a probability measure. -/
lemma isProbabilityMeasure_mdpHistoryCondMeasure
    {P : (t : Fin T) → S t.castSucc → A t → Measure (S t.succ)}
    [∀ t s a, IsProbabilityMeasure (P t s a)]
    {c : (t : Fin T) → S t.castSucc → A t → S t.succ → ℝ}
    {πbar : HistoryPolicy S A}
    (hAss : MDPHistoryNoUniformlyBetter P c πbar)
    (t : Fin T) (h : HistoryState S t) (a : A t) :
    IsProbabilityMeasure (mdpHistoryCondMeasure hAss t h a) :=
  cond_isProbabilityMeasure_of_pos (P t (historyCurrentState h) a)
    (pos_measure_mdpHistoryWitnessSet hAss t h a)

/-- Almost-everywhere cost dominance of `πbar` under `mdpHistoryCondMeasure`. -/
lemma ae_mdpHistoryCondMeasure
    {P : (t : Fin T) → S t.castSucc → A t → Measure (S t.succ)}
    {c : (t : Fin T) → S t.castSucc → A t → S t.succ → ℝ}
    {πbar : HistoryPolicy S A}
    (hAss : MDPHistoryNoUniformlyBetter P c πbar)
    (t : Fin T) (h : HistoryState S t) (a : A t) :
    ∀ᵐ s' ∂(mdpHistoryCondMeasure hAss t h a),
      c t (historyCurrentState h) (πbar t h) s' ≤ c t (historyCurrentState h) a s' :=
  Measure.ae_smul_measure (hAss t h a).choose_spec.2.2 _

/-- Constructed conditional risk measure `\widetilde{R}_t^{h_t}` for history-dependent
policies and an explicit conditioning set family `C`. -/
@[expose]
noncomputable def mdpHistoryTailRiskWith
    (R : (t : Fin T) → Measure (S t.succ) → (S t.succ → ℝ) → ℝ)
    (P : (t : Fin T) → S t.castSucc → A t → Measure (S t.succ))
    (c : (t : Fin T) → S t.castSucc → A t → S t.succ → ℝ)
    (πbar : HistoryPolicy S A)
    (C : HistoryPolicy S A → (t : Fin T) → HistoryState S t → Set (S t.succ))
    (t : Fin T) (h : HistoryState S t) (Z : S t.succ → ℝ) : ℝ :=
  sSup (Set.range fun π : HistoryPolicy S A ↦
    R t ((P t (historyCurrentState h) (π t h))[|C π t h])
      (fun s' ↦ Z s' - c t (historyCurrentState h) (πbar t h) s'))

/-- Constructed conditional risk measure `\widetilde{R}_t^{h_t}` using the witness events from
`MDPHistoryNoUniformlyBetter`. -/
@[expose]
noncomputable def mdpHistoryTailRisk
    (R : (t : Fin T) → Measure (S t.succ) → (S t.succ → ℝ) → ℝ)
    {P : (t : Fin T) → S t.castSucc → A t → Measure (S t.succ)}
    {c : (t : Fin T) → S t.castSucc → A t → S t.succ → ℝ}
    {πbar : HistoryPolicy S A}
    (hAss : MDPHistoryNoUniformlyBetter P c πbar)
    (t : Fin T) (h : HistoryState S t) (Z : S t.succ → ℝ) : ℝ :=
  mdpHistoryTailRiskWith R P c πbar (fun π t h ↦ mdpHistoryWitnessSet hAss t h (π t h)) t h Z

/-- Pointwise evaluation of `Papers.arxiv_2611_23640.mdpHistoryTailRisk`. -/
@[simp, grind =] lemma mdpHistoryTailRisk_apply
    (R : (t : Fin T) → Measure (S t.succ) → (S t.succ → ℝ) → ℝ)
    {P : (t : Fin T) → S t.castSucc → A t → Measure (S t.succ)}
    {c : (t : Fin T) → S t.castSucc → A t → S t.succ → ℝ}
    {πbar : HistoryPolicy S A}
    (hAss : MDPHistoryNoUniformlyBetter P c πbar)
    (t : Fin T) (h : HistoryState S t) (Z : S t.succ → ℝ) :
    mdpHistoryTailRisk R hAss t h Z = sSup (Set.range fun π : HistoryPolicy S A ↦
      R t (mdpHistoryCondMeasure hAss t h (π t h))
        (fun s' ↦ Z s' - c t (historyCurrentState h) (πbar t h) s')) := rfl

/-- Backward-recursive history-dependent value function for an explicit conditioning set family
`C`. -/
@[expose]
noncomputable def mdpHistoryValueFunctionWith
    (R : (t : Fin T) → Measure (S t.succ) → (S t.succ → ℝ) → ℝ)
    (P : (t : Fin T) → S t.castSucc → A t → Measure (S t.succ))
    (c : (t : Fin T) → S t.castSucc → A t → S t.succ → ℝ)
    (πbar : HistoryPolicy S A)
    (C : HistoryPolicy S A → (t : Fin T) → HistoryState S t → Set (S t.succ))
    (π : HistoryPolicy S A) (k : Fin (T + 1)) : HistoryStateAt S k → ℝ :=
  Fin.reverseInduction (fun _ ↦ 0)
    (fun t Vnext h ↦ mdpHistoryTailRiskWith R P c πbar C t h
      (fun s' ↦ c t (historyCurrentState h) (π t h) s' + Vnext (historySnoc h s'))) k

/-- Terminal boundary condition for `mdpHistoryValueFunctionWith`. -/
@[simp, grind =] lemma mdpHistoryValueFunctionWith_last
    (R : (t : Fin T) → Measure (S t.succ) → (S t.succ → ℝ) → ℝ)
    (P : (t : Fin T) → S t.castSucc → A t → Measure (S t.succ))
    (c : (t : Fin T) → S t.castSucc → A t → S t.succ → ℝ)
    (πbar : HistoryPolicy S A)
    (C : HistoryPolicy S A → (t : Fin T) → HistoryState S t → Set (S t.succ))
    (π : HistoryPolicy S A) (h : HistoryStateAt S (Fin.last T)) :
    mdpHistoryValueFunctionWith R P c πbar C π (Fin.last T) h = 0 := by
  rw [mdpHistoryValueFunctionWith, Fin.reverseInduction_last]

/-- Dynamic programming recursion for `mdpHistoryValueFunctionWith`. -/
@[simp, grind =] lemma mdpHistoryValueFunctionWith_castSucc
    (R : (t : Fin T) → Measure (S t.succ) → (S t.succ → ℝ) → ℝ)
    (P : (t : Fin T) → S t.castSucc → A t → Measure (S t.succ))
    (c : (t : Fin T) → S t.castSucc → A t → S t.succ → ℝ)
    (πbar : HistoryPolicy S A)
    (C : HistoryPolicy S A → (t : Fin T) → HistoryState S t → Set (S t.succ))
    (π : HistoryPolicy S A) (t : Fin T) (h : HistoryState S t) :
    mdpHistoryValueFunctionWith R P c πbar C π t.castSucc h =
      mdpHistoryTailRiskWith R P c πbar C t h
        (fun s' ↦ c t (historyCurrentState h) (π t h) s' +
          mdpHistoryValueFunctionWith R P c πbar C π t.succ (historySnoc h s')) := by
  rw [mdpHistoryValueFunctionWith, Fin.reverseInduction_castSucc]
  rfl

/-- Backward-recursive history-dependent value function using the witness events from
`MDPHistoryNoUniformlyBetter`. -/
@[expose]
noncomputable def mdpHistoryValueFunction
    (R : (t : Fin T) → Measure (S t.succ) → (S t.succ → ℝ) → ℝ)
    {P : (t : Fin T) → S t.castSucc → A t → Measure (S t.succ)}
    {c : (t : Fin T) → S t.castSucc → A t → S t.succ → ℝ}
    {πbar : HistoryPolicy S A}
    (hAss : MDPHistoryNoUniformlyBetter P c πbar)
    (π : HistoryPolicy S A) (k : Fin (T + 1)) : HistoryStateAt S k → ℝ :=
  mdpHistoryValueFunctionWith R P c πbar
    (fun π t h ↦ mdpHistoryWitnessSet hAss t h (π t h)) π k

/-- Terminal boundary condition for `mdpHistoryValueFunction`. -/
@[simp, grind =] lemma mdpHistoryValueFunction_last
    (R : (t : Fin T) → Measure (S t.succ) → (S t.succ → ℝ) → ℝ)
    {P : (t : Fin T) → S t.castSucc → A t → Measure (S t.succ)}
    {c : (t : Fin T) → S t.castSucc → A t → S t.succ → ℝ}
    {πbar : HistoryPolicy S A}
    (hAss : MDPHistoryNoUniformlyBetter P c πbar)
    (π : HistoryPolicy S A) (h : HistoryStateAt S (Fin.last T)) :
    mdpHistoryValueFunction R hAss π (Fin.last T) h = 0 :=
  mdpHistoryValueFunctionWith_last R P c πbar _ π h

/-- Dynamic programming recursion for `mdpHistoryValueFunction`. -/
@[simp, grind =] lemma mdpHistoryValueFunction_castSucc
    (R : (t : Fin T) → Measure (S t.succ) → (S t.succ → ℝ) → ℝ)
    {P : (t : Fin T) → S t.castSucc → A t → Measure (S t.succ)}
    {c : (t : Fin T) → S t.castSucc → A t → S t.succ → ℝ}
    {πbar : HistoryPolicy S A}
    (hAss : MDPHistoryNoUniformlyBetter P c πbar)
    (π : HistoryPolicy S A) (t : Fin T) (h : HistoryState S t) :
    mdpHistoryValueFunction R hAss π t.castSucc h =
      mdpHistoryTailRisk R hAss t h
        (fun s' ↦ c t (historyCurrentState h) (π t h) s' +
          mdpHistoryValueFunction R hAss π t.succ (historySnoc h s')) :=
  mdpHistoryValueFunctionWith_castSucc R P c πbar _ π t h

private lemma mdpHistoryTailRisk_bddAbove_and_abs_le
    (R : (t : Fin T) → Measure (S t.succ) → (S t.succ → ℝ) → ℝ)
    {P : (t : Fin T) → S t.castSucc → A t → Measure (S t.succ)}
    [∀ t s a, IsProbabilityMeasure (P t s a)]
    {c : (t : Fin T) → S t.castSucc → A t → S t.succ → ℝ}
    {πbar : HistoryPolicy S A}
    (hAss : MDPHistoryNoUniformlyBetter P c πbar)
    (hmono : ∀ (t : Fin T) (Q : Measure (S t.succ)), IsProbabilityMeasure Q →
      ∀ (f g : S t.succ → ℝ) (M : ℝ),
        (∀ s', |f s'| ≤ M) → (∀ s', |g s'| ≤ M) → f ≤ᵐ[Q] g → R t Q f ≤ R t Q g)
    (hconst : ∀ (t : Fin T) (Q : Measure (S t.succ)), IsProbabilityMeasure Q →
      ∀ b : ℝ, R t Q (fun _ ↦ b) = b)
    {B : ℝ} (hc_bdd : ∀ t s a s', |c t s a s'| ≤ B) (t : Fin T)
    (h : HistoryState S t) {g : S t.succ → ℝ} {M : ℝ} (hg : ∀ s', |g s'| ≤ M) :
    BddAbove (Set.range fun π' : HistoryPolicy S A ↦
      R t (mdpHistoryCondMeasure hAss t h (π' t h))
        (fun s' ↦ g s' - c t (historyCurrentState h) (πbar t h) s')) ∧
    |mdpHistoryTailRisk R hAss t h g| ≤ max M 0 + max B 0 := by
  let M' : ℝ := max M 0 + max B 0
  have hdiff_bdd : ∀ s',
      |g s' - c t (historyCurrentState h) (πbar t h) s'| ≤ M' := fun s' ↦ by
    have h1 := (hg s').trans (le_max_left M 0)
    have h2 := (hc_bdd t (historyCurrentState h) (πbar t h) s').trans (le_max_left B 0)
    exact (abs_sub _ _).trans (add_le_add h1 h2)
  have hterm_bdd : ∀ π' : HistoryPolicy S A,
      |R t (mdpHistoryCondMeasure hAss t h (π' t h))
        (fun s' ↦ g s' - c t (historyCurrentState h) (πbar t h) s')| ≤ M' := by
    intro π'
    have hQ : IsProbabilityMeasure (mdpHistoryCondMeasure hAss t h (π' t h)) :=
      isProbabilityMeasure_mdpHistoryCondMeasure hAss t h (π' t h)
    exact abs_risk_le_of_mono_const (hmono t _ hQ) (hconst t _ hQ) hdiff_bdd
  have hbdd : BddAbove (Set.range fun π' : HistoryPolicy S A ↦
      R t (mdpHistoryCondMeasure hAss t h (π' t h))
        (fun s' ↦ g s' - c t (historyCurrentState h) (πbar t h) s')) :=
    ⟨M', by rintro _ ⟨π', rfl⟩; exact (le_abs_self _).trans (hterm_bdd π')⟩
  refine ⟨hbdd, ?_⟩
  rw [mdpHistoryTailRisk_apply]
  refine abs_le.mpr ⟨?_, csSup_le ⟨_, πbar, rfl⟩ ?_⟩
  · have hbar := (abs_le.mp (hterm_bdd πbar)).1
    exact hbar.trans (le_csSup hbdd ⟨πbar, rfl⟩)
  · rintro _ ⟨π', rfl⟩; exact (le_abs_self _).trans (hterm_bdd π')

private lemma mdpHistoryValueFunction_bdd
    (R : (t : Fin T) → Measure (S t.succ) → (S t.succ → ℝ) → ℝ)
    {P : (t : Fin T) → S t.castSucc → A t → Measure (S t.succ)}
    [∀ t s a, IsProbabilityMeasure (P t s a)]
    {c : (t : Fin T) → S t.castSucc → A t → S t.succ → ℝ}
    {πbar : HistoryPolicy S A}
    (hAss : MDPHistoryNoUniformlyBetter P c πbar)
    (hmono : ∀ (t : Fin T) (Q : Measure (S t.succ)), IsProbabilityMeasure Q →
      ∀ (f g : S t.succ → ℝ) (M : ℝ),
        (∀ s', |f s'| ≤ M) → (∀ s', |g s'| ≤ M) → f ≤ᵐ[Q] g → R t Q f ≤ R t Q g)
    (hconst : ∀ (t : Fin T) (Q : Measure (S t.succ)), IsProbabilityMeasure Q →
      ∀ b : ℝ, R t Q (fun _ ↦ b) = b)
    {B : ℝ} (hc_bdd : ∀ t s a s', |c t s a s'| ≤ B)
    (π : HistoryPolicy S A) (k : Fin (T + 1)) :
    ∃ M : ℝ, ∀ h : HistoryStateAt S k, |mdpHistoryValueFunction R hAss π k h| ≤ M := by
  induction k using Fin.reverseInduction with
  | last => exact ⟨0, fun h ↦ by simp⟩
  | cast t ih =>
    obtain ⟨M, hM⟩ := ih
    refine ⟨max (max B 0 + max M 0) 0 + max B 0, fun h ↦ ?_⟩
    rw [mdpHistoryValueFunction_castSucc]
    have hg : ∀ s', |c t (historyCurrentState h) (π t h) s' +
        mdpHistoryValueFunction R hAss π t.succ (historySnoc h s')| ≤ max B 0 + max M 0 :=
      fun s' ↦ (abs_add_le _ _).trans (add_le_add
        ((hc_bdd t (historyCurrentState h) (π t h) s').trans (le_max_left B 0))
        ((hM (historySnoc h s')).trans (le_max_left M 0)))
    exact (mdpHistoryTailRisk_bddAbove_and_abs_le R hAss hmono hconst hc_bdd t h hg).2

private lemma mdpHistoryValueFunction_piBar_eq_zero
    (R : (t : Fin T) → Measure (S t.succ) → (S t.succ → ℝ) → ℝ)
    {P : (t : Fin T) → S t.castSucc → A t → Measure (S t.succ)}
    [∀ t s a, IsProbabilityMeasure (P t s a)]
    {c : (t : Fin T) → S t.castSucc → A t → S t.succ → ℝ}
    {πbar : HistoryPolicy S A}
    (hAss : MDPHistoryNoUniformlyBetter P c πbar)
    (hzero : ∀ (t : Fin T) (Q : Measure (S t.succ)), IsProbabilityMeasure Q → R t Q 0 = 0)
    (k : Fin (T + 1)) (h : HistoryStateAt S k) :
    mdpHistoryValueFunction R hAss πbar k h = 0 := by
  induction k using Fin.reverseInduction with
  | last => simp
  | cast t ih =>
    rw [mdpHistoryValueFunction_castSucc, mdpHistoryTailRisk_apply]
    have hconst0 : ∀ π' : HistoryPolicy S A,
        R t (mdpHistoryCondMeasure hAss t h (π' t h))
          (fun s' ↦ c t (historyCurrentState h) (πbar t h) s' +
            mdpHistoryValueFunction R hAss πbar t.succ (historySnoc h s') -
            c t (historyCurrentState h) (πbar t h) s') = 0 := fun π' ↦ by
      have hfun : (fun s' ↦ c t (historyCurrentState h) (πbar t h) s' +
          mdpHistoryValueFunction R hAss πbar t.succ (historySnoc h s') -
          c t (historyCurrentState h) (πbar t h) s') = (0 : S t.succ → ℝ) := by
        ext s'; simp [ih (historySnoc h s')]
      rw [hfun]
      exact hzero t _ (isProbabilityMeasure_mdpHistoryCondMeasure hAss t h (π' t h))
    have hrng : Set.range (fun π' : HistoryPolicy S A ↦
        R t (mdpHistoryCondMeasure hAss t h (π' t h))
          (fun s' ↦ c t (historyCurrentState h) (πbar t h) s' +
            mdpHistoryValueFunction R hAss πbar t.succ (historySnoc h s') -
            c t (historyCurrentState h) (πbar t h) s')) = {0} := by
      ext y; simp only [mem_range, mem_singleton_iff]
      exact ⟨fun ⟨π', hπ'⟩ ↦ hπ' ▸ hconst0 π',
        fun hy ↦ ⟨πbar, hy ▸ hconst0 πbar⟩⟩
    rw [hrng, csSup_singleton]

/-- **History-dependent extension of Proposition 3.1 (lines 760–766)**: under boundedness of `c`
and monotonicity + constant calibration of `R` on bounded functions, `V^{\bar{\pi}}_k ≡ 0` and
`V^{\bar{\pi}}_k(h) ≤ V^\pi_k(h)` for all history-dependent policies `π`, stages `k`, and
histories `h`. -/
theorem mdp_history_time_consistency_bounded
    (R : (t : Fin T) → Measure (S t.succ) → (S t.succ → ℝ) → ℝ)
    {P : (t : Fin T) → S t.castSucc → A t → Measure (S t.succ)}
    [∀ t s a, IsProbabilityMeasure (P t s a)]
    {c : (t : Fin T) → S t.castSucc → A t → S t.succ → ℝ}
    {πbar : HistoryPolicy S A}
    (hAss : MDPHistoryNoUniformlyBetter P c πbar)
    (hmono : ∀ (t : Fin T) (Q : Measure (S t.succ)), IsProbabilityMeasure Q →
      ∀ (f g : S t.succ → ℝ) (M : ℝ),
        (∀ s', |f s'| ≤ M) → (∀ s', |g s'| ≤ M) → f ≤ᵐ[Q] g → R t Q f ≤ R t Q g)
    (hconst : ∀ (t : Fin T) (Q : Measure (S t.succ)), IsProbabilityMeasure Q →
      ∀ b : ℝ, R t Q (fun _ ↦ b) = b)
    {B : ℝ} (hc_bdd : ∀ t s a s', |c t s a s'| ≤ B)
    (π : HistoryPolicy S A) (k : Fin (T + 1)) (h : HistoryStateAt S k) :
    mdpHistoryValueFunction R hAss πbar k h = 0 ∧
      mdpHistoryValueFunction R hAss πbar k h ≤ mdpHistoryValueFunction R hAss π k h := by
  have hzero : ∀ (t : Fin T) (Q : Measure (S t.succ)), IsProbabilityMeasure Q → R t Q 0 = 0 :=
    fun t Q hQ ↦ hconst t Q hQ 0
  refine ⟨mdpHistoryValueFunction_piBar_eq_zero R hAss hzero k h, ?_⟩
  induction k using Fin.reverseInduction with
  | last => simp
  | cast t ih =>
    rw [mdpHistoryValueFunction_piBar_eq_zero R hAss hzero t.castSucc h,
      mdpHistoryValueFunction_castSucc]
    have hQ : IsProbabilityMeasure (mdpHistoryCondMeasure hAss t h (π t h)) :=
      isProbabilityMeasure_mdpHistoryCondMeasure hAss t h (π t h)
    let M0 : ℝ := 2 * max B 0
    have h0_bdd : ∀ s' : S t.succ, |(0 : S t.succ → ℝ) s'| ≤ M0 := fun _ ↦ by
      simp [M0]
    have hZ_bdd : ∀ s' : S t.succ,
        |c t (historyCurrentState h) (π t h) s' - c t (historyCurrentState h) (πbar t h) s'| ≤
          M0 := fun s' ↦ by
      have h1 := (hc_bdd t (historyCurrentState h) (π t h) s').trans (le_max_left B 0)
      have h2 := (hc_bdd t (historyCurrentState h) (πbar t h) s').trans (le_max_left B 0)
      simpa [M0, two_mul] using (abs_sub _ _).trans (add_le_add h1 h2)
    have hstep_a : 0 ≤ R t (mdpHistoryCondMeasure hAss t h (π t h))
        (fun s' ↦ c t (historyCurrentState h) (π t h) s' -
          c t (historyCurrentState h) (πbar t h) s') := by
      rw [← hzero t _ hQ]
      exact hmono t _ hQ 0 _ M0 h0_bdd hZ_bdd
        ((ae_mdpHistoryCondMeasure hAss t h (π t h)).mono fun s' hs' ↦ sub_nonneg.mpr hs')
    have hstep_b : R t (mdpHistoryCondMeasure hAss t h (π t h))
          (fun s' ↦ c t (historyCurrentState h) (π t h) s' -
            c t (historyCurrentState h) (πbar t h) s') ≤
        mdpHistoryTailRisk R hAss t h (fun s' ↦ c t (historyCurrentState h) (π t h) s') := by
      rw [mdpHistoryTailRisk_apply]
      exact le_csSup (mdpHistoryTailRisk_bddAbove_and_abs_le R hAss hmono hconst hc_bdd t h
        (fun s' ↦ hc_bdd t (historyCurrentState h) (π t h) s')).1 ⟨π, rfl⟩
    obtain ⟨MV, hMV⟩ := mdpHistoryValueFunction_bdd R hAss hmono hconst hc_bdd π t.succ
    let M1 : ℝ := 2 * max B 0 + max MV 0
    have hstep_d : mdpHistoryTailRisk R hAss t h
          (fun s' ↦ c t (historyCurrentState h) (π t h) s') ≤
        mdpHistoryTailRisk R hAss t h (fun s' ↦ c t (historyCurrentState h) (π t h) s' +
          mdpHistoryValueFunction R hAss π t.succ (historySnoc h s')) := by
      have hbdd_rhs := (mdpHistoryTailRisk_bddAbove_and_abs_le R hAss hmono hconst hc_bdd t h
        (fun s' ↦ (abs_add_le _ _).trans (add_le_add
          ((hc_bdd t (historyCurrentState h) (π t h) s').trans (le_max_left B 0))
          ((hMV (historySnoc h s')).trans (le_max_left MV 0))))).1
      rw [mdpHistoryTailRisk_apply, mdpHistoryTailRisk_apply]
      refine csSup_le ⟨_, πbar, rfl⟩ ?_
      rintro _ ⟨π', rfl⟩
      have hQ' : IsProbabilityMeasure (mdpHistoryCondMeasure hAss t h (π' t h)) :=
        isProbabilityMeasure_mdpHistoryCondMeasure hAss t h (π' t h)
      have hL_bdd : ∀ s',
          |c t (historyCurrentState h) (π t h) s' -
            c t (historyCurrentState h) (πbar t h) s'| ≤ M1 := fun s' ↦
        (hZ_bdd s').trans (le_add_of_nonneg_right (le_max_right MV 0))
      have hR_bdd : ∀ s',
          |c t (historyCurrentState h) (π t h) s' +
            mdpHistoryValueFunction R hAss π t.succ (historySnoc h s') -
            c t (historyCurrentState h) (πbar t h) s'| ≤ M1 := fun s' ↦ by
        have h1 := (hc_bdd t (historyCurrentState h) (π t h) s').trans (le_max_left B 0)
        have h2 := (hMV (historySnoc h s')).trans (le_max_left MV 0)
        have h3 := (hc_bdd t (historyCurrentState h) (πbar t h) s').trans (le_max_left B 0)
        have htri : |c t (historyCurrentState h) (π t h) s' +
              mdpHistoryValueFunction R hAss π t.succ (historySnoc h s') -
              c t (historyCurrentState h) (πbar t h) s'| ≤
            |c t (historyCurrentState h) (π t h) s'| +
              |mdpHistoryValueFunction R hAss π t.succ (historySnoc h s')| +
              |c t (historyCurrentState h) (πbar t h) s'| :=
          (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
        refine htri.trans ?_
        linarith
      have hle_ae : (fun s' ↦ c t (historyCurrentState h) (π t h) s' -
            c t (historyCurrentState h) (πbar t h) s') ≤ᵐ[
              mdpHistoryCondMeasure hAss t h (π' t h)]
          fun s' ↦ c t (historyCurrentState h) (π t h) s' +
            mdpHistoryValueFunction R hAss π t.succ (historySnoc h s') -
            c t (historyCurrentState h) (πbar t h) s' := ae_of_all _ fun s' ↦ by
        have hih := ih (historySnoc h s')
        rw [mdpHistoryValueFunction_piBar_eq_zero R hAss hzero t.succ (historySnoc h s')] at hih
        linarith
      exact (hmono t _ hQ' _ _ M1 hL_bdd hR_bdd hle_ae).trans (le_csSup hbdd_rhs ⟨π', rfl⟩)
    exact hstep_a.trans (hstep_b.trans hstep_d)

end HistoryDependent

/-! ### Non-degenerate 2-stage MDP witness with Value-at-Risk -/

section Witness

/-- Non-Dirac uniform transition kernel on `Fin 2` for the 2-stage witness MDP. -/
@[expose]
noncomputable def witnessMdpP :
    Fin 2 → Fin 2 → Fin 2 → Measure (Fin 2) :=
  Function.const _ (Function.const _ (Function.const _ (uniformOn (Set.univ : Set (Fin 2)))))

instance witnessMDP_P_isProbabilityMeasure (t : Fin 2) (s a : Fin 2) :
    IsProbabilityMeasure (witnessMdpP t s a) :=
  isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty

/-- Transition-dependent cost function on the 2-stage witness MDP: action `0` beats action `1` at
`s' = 0` while action `1` beats action `0` at `s' = 1`, so neither action dominates globally. -/
@[expose]
def witnessMdpC : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℝ :=
  Function.const _ fun s a s' ↦ (s.1 : ℝ) +
    if a = 0 then (if s' = 0 then 0 else 2) else (if s' = 0 then 3 else 1)

/-- Reference policy `πbar ≡ 0` for the 2-stage witness MDP. -/
@[expose]
def witnessMdpPiBar :
    MarkovPolicy (fun _ : Fin 3 ↦ Fin 2) (fun _ : Fin 2 ↦ Fin 2) :=
  fun _ _ ↦ 0

/-- Stage-wise Value-at-Risk functional at confidence level `1 / 2` for the 2-stage witness MDP. -/
@[expose]
noncomputable def witnessMdpR :
    Fin 2 → Measure (Fin 2) → (Fin 2 → ℝ) → ℝ :=
  Function.const _ fun Q f ↦ rvValueAtRisk Q (1 - (1 / 2 : ℝ)) f

/-- The 2-stage witness MDP satisfies Assumption 3.1 (`MDPNoUniformlyBetter`). -/
theorem witnessMDP_noUniformlyBetter :
    MDPNoUniformlyBetter (S := fun _ : Fin 3 ↦ Fin 2) (A := fun _ : Fin 2 ↦ Fin 2)
      witnessMdpP witnessMdpC witnessMdpPiBar := by
  intro t s a
  fin_cases a
  · refine ⟨Set.univ, MeasurableSet.univ, ?_, ae_of_all _ fun s' ↦ le_rfl⟩
    simp [witnessMdpP]
  · refine ⟨{0}, measurableSet_singleton 0, ?_, ?_⟩
    · refine pos_iff_ne_zero.mpr (mt (uniformOn_eq_zero_iff Set.finite_univ).mp ?_)
      simp
    · refine ae_restrict_of_forall_mem (measurableSet_singleton 0) fun s' hs' ↦ ?_
      rcases hs' with rfl
      simp [witnessMdpC, witnessMdpPiBar]

private lemma witnessMDP_c_bdd (t s a s' : Fin 2) :
    |witnessMdpC t s a s'| ≤ 4 := by
  fin_cases s <;> fin_cases a <;> fin_cases s' <;>
    norm_num [witnessMdpC, Function.const_apply]

/-- Time consistency `0 = V^{\bar{\pi}}_0 ≤ V^\pi_0` holds for the 2-stage witness MDP with
Value-at-Risk at level `1 / 2`. -/
theorem witnessMDP_time_consistency
    (π : MarkovPolicy (fun _ : Fin 3 ↦ Fin 2) (fun _ : Fin 2 ↦ Fin 2)) (s : Fin 2) :
    0 = mdpValueFunction (S := fun _ : Fin 3 ↦ Fin 2) (A := fun _ : Fin 2 ↦ Fin 2)
        witnessMdpR witnessMDP_noUniformlyBetter witnessMdpPiBar 0 s ∧
      mdpValueFunction (S := fun _ : Fin 3 ↦ Fin 2) (A := fun _ : Fin 2 ↦ Fin 2)
        witnessMdpR witnessMDP_noUniformlyBetter witnessMdpPiBar 0 s ≤
      mdpValueFunction (S := fun _ : Fin 3 ↦ Fin 2) (A := fun _ : Fin 2 ↦ Fin 2)
        witnessMdpR witnessMDP_noUniformlyBetter π 0 s := by
  have hα : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have h := mdp_time_consistency_discrete
    (S := fun _ : Fin 3 ↦ Fin 2) (A := fun _ : Fin 2 ↦ Fin 2)
    witnessMdpR witnessMDP_noUniformlyBetter (fun t Q hQ ↦
      ⟨⟨fun f hf g hg hle ↦ isMonotoneOn_rvValueAtRisk Q hα f hf.1 g hg.1 hle,
        fun f hf b ↦ isTransEquivOn_rvValueAtRisk Q hα f hf.1 b⟩,
       fun f hf c hc ↦ isPosHomOn_rvValueAtRisk Q hα f hf.1 c hc⟩)
    witnessMDP_c_bdd π 0 s
  exact ⟨h.1.symm, h.2⟩

private lemma witnessMDP_ae_eq_zero (t : Fin 2) (s : Fin 2) :
    ∀ᵐ s' ∂(mdpCondMeasure (S := fun _ : Fin 3 ↦ Fin 2) (A := fun _ : Fin 2 ↦ Fin 2)
      witnessMDP_noUniformlyBetter t s 1), s' = 0 := by
  filter_upwards [ae_mdpCondMeasure witnessMDP_noUniformlyBetter t s 1] with s' hs'
  fin_cases s'
  · rfl
  · exfalso
    have hlt : witnessMdpC t s 1 1 < witnessMdpC t s (witnessMdpPiBar t s) 1 := by
      simp only [witnessMdpC, witnessMdpPiBar, Function.const_apply]
      norm_num
    exact hlt.not_ge hs'

private lemma witnessMDP_rvValueAtRisk_ge_eval (t s : Fin 2) (f : Fin 2 → ℝ) :
    f 0 ≤ witnessMdpR t (mdpCondMeasure witnessMDP_noUniformlyBetter t s 1) f := by
  have : IsProbabilityMeasure (mdpCondMeasure witnessMDP_noUniformlyBetter t s 1) :=
    isProbabilityMeasure_mdpCondMeasure witnessMDP_noUniformlyBetter t s 1
  have hα : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hconst : witnessMdpR t (mdpCondMeasure witnessMDP_noUniformlyBetter t s 1)
      (fun _ ↦ f 0) = f 0 :=
    (isRiskMeasureOn_rvValueAtRisk _ hα).map_const_of_posHom
      (isPosHomOn_rvValueAtRisk _ hα) (f 0)
  rw [← hconst]
  refine isMonotoneOn_rvValueAtRisk _ hα f (measurable_of_finite f)
    (fun _ ↦ f 0) measurable_const ?_
  filter_upwards [witnessMDP_ae_eq_zero t s] with s' hs'
  rw [hs']

/-- Non-triviality of the witness: the constant action-`1` policy incurs strictly positive value
`V^π_0(0) > 0`. -/
theorem witnessMDP_strict_ineq :
    ∃ (π : MarkovPolicy (fun _ : Fin 3 ↦ Fin 2) (fun _ : Fin 2 ↦ Fin 2)) (s : Fin 2),
      0 < mdpValueFunction (S := fun _ : Fin 3 ↦ Fin 2) (A := fun _ : Fin 2 ↦ Fin 2)
        witnessMdpR witnessMDP_noUniformlyBetter π 0 s := by
  let π1 : MarkovPolicy (fun _ : Fin 3 ↦ Fin 2) (fun _ : Fin 2 ↦ Fin 2) := fun _ _ ↦ 1
  refine ⟨π1, 0, ?_⟩
  have hα : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hmono : ∀ (t : Fin 2) (Q : Measure (Fin 2)), IsProbabilityMeasure Q →
      ∀ (f g : Fin 2 → ℝ) (M : ℝ),
        (∀ s', |f s'| ≤ M) → (∀ s', |g s'| ≤ M) → f ≤ᵐ[Q] g →
        witnessMdpR t Q f ≤ witnessMdpR t Q g := fun t Q hQ f g _ _ _ hle ↦
    isMonotoneOn_rvValueAtRisk Q hα g (measurable_of_finite g) f (measurable_of_finite f) hle
  have hconst : ∀ (t : Fin 2) (Q : Measure (Fin 2)), IsProbabilityMeasure Q →
      ∀ b : ℝ, witnessMdpR t Q (fun _ ↦ b) = b := fun t Q hQ b ↦
    (isRiskMeasureOn_rvValueAtRisk Q hα).map_const_of_posHom
      (isPosHomOn_rvValueAtRisk Q hα) b
  have h1_nonneg : ∀ s' : Fin 2,
      0 ≤ mdpValueFunction witnessMdpR witnessMDP_noUniformlyBetter π1 1 s' := by
    intro s'
    exact (mdp_time_consistency_bounded witnessMdpR witnessMDP_noUniformlyBetter
      hmono hconst witnessMDP_c_bdd π1 1 s').2.trans_eq'
      (mdp_time_consistency_bounded witnessMdpR witnessMDP_noUniformlyBetter
        hmono hconst witnessMDP_c_bdd π1 1 s').1
  obtain ⟨MV, hMV⟩ := mdpValueFunction_bdd witnessMdpR witnessMDP_noUniformlyBetter
    hmono hconst witnessMDP_c_bdd π1 1
  have hbdd := (mdpTailRisk_bddAbove_and_abs_le witnessMdpR witnessMDP_noUniformlyBetter
    hmono hconst witnessMDP_c_bdd 0 0 (fun s' ↦ (abs_add_le _ _).trans
      (add_le_add (witnessMDP_c_bdd 0 0 1 s') (hMV s')))).1
  change 0 < mdpValueFunction witnessMdpR witnessMDP_noUniformlyBetter π1 (0 : Fin 2).castSucc 0
  rw [mdpValueFunction_castSucc, mdpTailRisk_apply]
  have hle_sup := le_csSup hbdd ⟨π1, rfl⟩
  have hge3 : (3 : ℝ) ≤ witnessMdpR 0 (mdpCondMeasure witnessMDP_noUniformlyBetter 0 0 1)
      (fun s' ↦ witnessMdpC 0 0 1 s' +
        mdpValueFunction witnessMdpR witnessMDP_noUniformlyBetter π1 1 s' -
        witnessMdpC 0 0 (witnessMdpPiBar 0 0) s') := by
    have heval := witnessMDP_rvValueAtRisk_ge_eval 0 0
      (fun s' ↦ witnessMdpC 0 0 1 s' +
        mdpValueFunction witnessMdpR witnessMDP_noUniformlyBetter π1 1 s' -
        witnessMdpC 0 0 (witnessMdpPiBar 0 0) s')
    have hc1 : witnessMdpC 0 0 1 0 = 3 := by norm_num [witnessMdpC, Function.const_apply]
    have hc0 : witnessMdpC 0 0 (witnessMdpPiBar 0 0) 0 = 0 := by
      norm_num [witnessMdpC, witnessMdpPiBar, Function.const_apply]
    have h10 := h1_nonneg 0
    have h0_ge : (3 : ℝ) ≤ witnessMdpC 0 0 1 0 +
        mdpValueFunction witnessMdpR witnessMDP_noUniformlyBetter π1 1 0 -
        witnessMdpC 0 0 (witnessMdpPiBar 0 0) 0 := by linarith
    exact h0_ge.trans heval
  exact (by norm_num : (0 : ℝ) < 3).trans_le (hge3.trans (by simpa [π1] using hle_sup))

end Witness

end Papers.arxiv_2611_23640
