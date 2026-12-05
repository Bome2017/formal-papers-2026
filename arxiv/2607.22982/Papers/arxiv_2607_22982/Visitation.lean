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

public import Papers.arxiv_2607_22982.Defs

import Mathlib.Tactic.Linarith
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Forward State Visitation Distributions and Performance Difference Lemma

Forward-time Markov state visitation distributions $d^{h \to i, \pi}_s$ and $d^{h \to i, \pi}_\rho$
on `PMF S`, initialization and normalization identities, policy congruence across active stages, and
the finite-horizon Performance Difference Lemma (`arXiv:2607.22982v1`).

## Main declarations

- `Papers.arxiv_2607_22982.NonstationaryMDP.stepVisitation`, `stateVisitationLaw`,
  `stateVisitation`: forward state visitation `PMF` $d^{h \to i, \pi}_\rho$ and
  $d^{h \to i, \pi}_s$, linearity in the initial law, and policy congruence on active horizons.
- `Papers.arxiv_2607_22982.NonstationaryMDP.value_eq_sum_stateVisitation_reward`,
  `performanceDifference`, `performanceDifferenceLaw`, `performanceDifferenceLaw_eq_sum_qValue`:
  state-visitation expected return representation and the Performance Difference Lemma.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2607.22982v1`):
- Section `sec:prelim` (lines 311–321) and Appendix (lines 1267–1277): `eq:SVD`, initialization and
  normalization of $d^{h \to i, \pi}_s$.
- Section `sec:tabular` / `app:Tabularlem`: `lem:PDL` (`performanceDifference`).

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open ProbabilityTheory

namespace Papers.arxiv_2607_22982

namespace NonstationaryMDP

/-! ### State Visitation Distributions -/

section StateVisitationCore

variable {S A : Type*} (M : NonstationaryMDP S A)

/-- Forward-time Markov transition step on state distributions under policy `π` at horizon `j`:
if $S^j \sim \mu$, $A^j \sim \pi^j(\cdot \mid S^j)$, and $S^{j+1} \sim P^j(\cdot \mid S^j, A^j)$,
returns the law of $S^{j+1}$. -/
def stepVisitation (π : NonstationaryPolicy S A) (j : ℕ) (μ : PMF S) : PMF S :=
  μ.bind fun s ↦ (π j s).bind fun a ↦ M.transition j s a

lemma stepVisitation_def (π : NonstationaryPolicy S A) (j : ℕ) (μ : PMF S) :
    M.stepVisitation π j μ = μ.bind fun s ↦ (π j s).bind fun a ↦ M.transition j s a := by
  rfl

/-- Number-of-steps state visitation distribution starting from horizon `h` and state distribution
`ρ`: $d^{h \to h + k, \pi}_\rho$. -/
def stateVisitationSteps (π : NonstationaryPolicy S A) (h : ℕ) (ρ : PMF S) : ℕ → PMF S
  | 0 => ρ
  | k + 1 => M.stepVisitation π (h + k) (stateVisitationSteps π h ρ k)

@[simp, grind =]
lemma stateVisitationSteps_zero (π : NonstationaryPolicy S A) (h : ℕ) (ρ : PMF S) :
    M.stateVisitationSteps π h ρ 0 = ρ := by rfl

@[simp, grind =]
lemma stateVisitationSteps_succ (π : NonstationaryPolicy S A) (h : ℕ) (ρ : PMF S) (k : ℕ) :
    M.stateVisitationSteps π h ρ (k + 1) =
      M.stepVisitation π (h + k) (M.stateVisitationSteps π h ρ k) := by rfl

/-- Policy congruence for `stateVisitationSteps` along active transitions. -/
lemma stateVisitationSteps_congr {π₁ π₂ : NonstationaryPolicy S A}
    (heq : ∀ j, 1 ≤ j → j ≤ M.horizon → ∀ s, π₁ j s = π₂ j s) {h k : ℕ} (hh1 : 1 ≤ h)
    (hhk : h + k ≤ M.horizon + 1) (ρ : PMF S) :
    M.stateVisitationSteps π₁ h ρ k = M.stateVisitationSteps π₂ h ρ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [stateVisitationSteps_succ, stateVisitationSteps_succ, ih (by omega)]
      simp only [stepVisitation_def]
      congr 1
      funext s
      rw [heq (h + k) (by omega) (by omega) s]

/-- State visitation distribution `stateVisitationLaw π h i ρ = d^{h → i, π}_ρ` as a `PMF S`
(defined for $i \ge h$, returning `ρ` when $i \le h$). -/
def stateVisitationLaw (π : NonstationaryPolicy S A) (h i : ℕ) (ρ : PMF S) : PMF S :=
  M.stateVisitationSteps π h ρ (i - h)

lemma stateVisitationLaw_def (π : NonstationaryPolicy S A) (h i : ℕ) (ρ : PMF S) :
    M.stateVisitationLaw π h i ρ = M.stateVisitationSteps π h ρ (i - h) := by rfl

/-- Deterministic-start state visitation distribution `stateVisitation π h i s = d^{h → i, π}_s`. -/
def stateVisitation (π : NonstationaryPolicy S A) (h i : ℕ) (s : S) : PMF S :=
  M.stateVisitationLaw π h i (PMF.pure s)

lemma stateVisitation_def (π : NonstationaryPolicy S A) (h i : ℕ) (s : S) :
    M.stateVisitation π h i s = M.stateVisitationLaw π h i (PMF.pure s) := by rfl

/-- Policy congruence for `stateVisitationLaw`: for $1 \le h$ and $i \le H + 1$,
`M.stateVisitationLaw π h i ρ` depends only on `π j` for $1 \le j \le H$. -/
lemma stateVisitationLaw_congr {π₁ π₂ : NonstationaryPolicy S A}
    (heq : ∀ j, 1 ≤ j → j ≤ M.horizon → ∀ s, π₁ j s = π₂ j s) {h i : ℕ} (hh1 : 1 ≤ h)
    (hiH : i ≤ M.horizon + 1) (ρ : PMF S) :
    M.stateVisitationLaw π₁ h i ρ = M.stateVisitationLaw π₂ h i ρ := by
  by_cases hhi : h ≤ i
  · exact M.stateVisitationSteps_congr heq hh1 (by omega) ρ
  · have h0 : i - h = 0 := by omega
    simp [stateVisitationLaw_def, h0]

/-- Policy congruence for `stateVisitation` when $1 \le h$ and $i \le H + 1$. -/
lemma stateVisitation_congr {π₁ π₂ : NonstationaryPolicy S A}
    (heq : ∀ j, 1 ≤ j → j ≤ M.horizon → ∀ s, π₁ j s = π₂ j s) {h i : ℕ} (hh1 : 1 ≤ h)
    (hiH : i ≤ M.horizon + 1) (s : S) :
    M.stateVisitation π₁ h i s = M.stateVisitation π₂ h i s :=
  M.stateVisitationLaw_congr heq hh1 hiH (PMF.pure s)

/-- Initialization property: $d^{h \to h, \pi}_\rho = \rho$. -/
@[simp, grind =]
lemma stateVisitationLaw_self (π : NonstationaryPolicy S A) (h : ℕ) (ρ : PMF S) :
    M.stateVisitationLaw π h h ρ = ρ := by
  rw [stateVisitationLaw_def, Nat.sub_self, stateVisitationSteps_zero]

/-- Initialization property: $d^{h \to h, \pi}_s = \delta_s$. -/
@[simp, grind =]
lemma stateVisitation_self (π : NonstationaryPolicy S A) (h : ℕ) (s : S) :
    M.stateVisitation π h h s = PMF.pure s := by
  rw [stateVisitation_def, stateVisitationLaw_self]

/-- Pointwise initialization property:
$d^{h \to h, \pi}_s(\tilde{s}) = \mathbf{1}\{s = \tilde{s}\}$. -/
@[grind =]
lemma toReal_stateVisitation_self [DecidableEq S] (π : NonstationaryPolicy S A) (h : ℕ)
    (s s' : S) :
    (M.stateVisitation π h h s s').toReal = if s = s' then 1 else 0 := by
  by_cases hss : s = s' <;> simp [hss, eq_comm]

/-- Forward Chapman-Kolmogorov transition step for `stateVisitationLaw` when $h \le i$. -/
lemma stateVisitationLaw_succ (π : NonstationaryPolicy S A) {h i : ℕ} (hi : h ≤ i) (ρ : PMF S) :
    M.stateVisitationLaw π h (i + 1) ρ = M.stepVisitation π i (M.stateVisitationLaw π h i ρ) := by
  have hsub : i + 1 - h = (i - h) + 1 := by omega
  have hadd : h + (i - h) = i := by omega
  rw [stateVisitationLaw_def, hsub, stateVisitationSteps_succ, hadd, ← stateVisitationLaw_def]

end StateVisitationCore

section StateVisitationFiniteS

variable {S A : Type*} [Fintype S] (M : NonstationaryMDP S A)

/-- Normalization property: $\sum_{\tilde{s}} d^{h \to i, \pi}_\rho(\tilde{s}) = 1$. -/
lemma sum_toReal_stateVisitationLaw (π : NonstationaryPolicy S A) (h i : ℕ) (ρ : PMF S) :
    ∑ s' : S, (M.stateVisitationLaw π h i ρ s').toReal = 1 :=
  (M.stateVisitationLaw π h i ρ).sum_toReal_eq_one

/-- Normalization property: $\sum_{\tilde{s}} d^{h \to i, \pi}_s(\tilde{s}) = 1$. -/
lemma sum_toReal_stateVisitation (π : NonstationaryPolicy S A) (h i : ℕ) (s : S) :
    ∑ s' : S, (M.stateVisitation π h i s s').toReal = 1 :=
  (M.stateVisitation π h i s).sum_toReal_eq_one

end StateVisitationFiniteS

section StateVisitationFiniteSA

variable {S A : Type*} [Fintype S] [Fintype A] (M : NonstationaryMDP S A)

/-- Pointwise transition formula for `stepVisitation`. -/
@[simp, grind =]
lemma toReal_stepVisitation_apply (π : NonstationaryPolicy S A) (j : ℕ) (μ : PMF S) (s' : S) :
    (M.stepVisitation π j μ s').toReal =
      ∑ s : S, (μ s).toReal * ∑ a : A, (π j s a).toReal * (M.transition j s a s').toReal := by
  rw [stepVisitation_def, PMF.bind_apply, tsum_fintype,
    ENNReal.toReal_sum fun s _ ↦ ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [ENNReal.toReal_mul, PMF.bind_apply, tsum_fintype,
    ENNReal.toReal_sum fun a _ ↦ ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
  congr 1
  exact Finset.sum_congr rfl fun a _ ↦ ENNReal.toReal_mul

end StateVisitationFiniteSA

section StateVisitationLinearity

variable {S A : Type*} [Fintype S] (M : NonstationaryMDP S A)

/-- Linearity of `stateVisitationLaw` in the initial distribution `ρ`:
$d^{h \to i, \pi}_\rho(\tilde{s}) = \sum_s \rho(s) d^{h \to i, \pi}_s(\tilde{s})$. -/
lemma toReal_stateVisitationLaw_eq_sum [Finite A] (π : NonstationaryPolicy S A) (h i : ℕ)
    (ρ : PMF S) (s' : S) :
    (M.stateVisitationLaw π h i ρ s').toReal =
      ∑ s : S, (ρ s).toReal * (M.stateVisitation π h i s s').toReal := by
  classical
  let _ : Fintype A := Fintype.ofFinite A
  suffices hstep : ∀ k s', (M.stateVisitationSteps π h ρ k s').toReal =
      ∑ s : S, (ρ s).toReal * (M.stateVisitationSteps π h (PMF.pure s) k s').toReal by
    exact hstep (i - h) s'
  intro k
  induction k with
  | zero =>
      intro s'
      simp [PMF.pure_apply, apply_ite ENNReal.toReal]
  | succ k ih =>
      intro s'
      simp only [stateVisitationSteps_succ, toReal_stepVisitation_apply, ih]
      calc
        ∑ u : S, (∑ s : S, (ρ s).toReal *
            (M.stateVisitationSteps π h (PMF.pure s) k u).toReal) *
            ∑ a : A, (π (h + k) u a).toReal * (M.transition (h + k) u a s').toReal
          = ∑ u : S, ∑ s : S, (ρ s).toReal *
              ((M.stateVisitationSteps π h (PMF.pure s) k u).toReal *
              ∑ a : A, (π (h + k) u a).toReal * (M.transition (h + k) u a s').toReal) := by
              refine Finset.sum_congr rfl fun u _ ↦ ?_
              simp only [Finset.sum_mul, mul_assoc]
        _ = ∑ s : S, ∑ u : S, (ρ s).toReal *
              ((M.stateVisitationSteps π h (PMF.pure s) k u).toReal *
              ∑ a : A, (π (h + k) u a).toReal * (M.transition (h + k) u a s').toReal) :=
              Finset.sum_comm
        _ = ∑ s : S, (ρ s).toReal * ∑ u : S,
              (M.stateVisitationSteps π h (PMF.pure s) k u).toReal *
              ∑ a : A, (π (h + k) u a).toReal * (M.transition (h + k) u a s').toReal := by
              refine Finset.sum_congr rfl fun s _ ↦ (Finset.mul_sum _ _ _).symm

end StateVisitationLinearity

/-! ### Performance Difference Lemma -/

section StateVisitationPDL

variable {S A : Type*} [Fintype S] [Fintype A] (M : NonstationaryMDP S A)

/-- Backward Markov transition on state visitation: summing an arbitrary function against
`stepVisitation π j μ` moves one transition backward to `μ`. -/
lemma sum_stepVisitation_mul (π : NonstationaryPolicy S A) (j : ℕ) (μ : PMF S) (f : S → ℝ) :
    ∑ s' : S, (M.stepVisitation π j μ s').toReal * f s' =
      ∑ s : S, (μ s).toReal * ∑ a : A, (π j s a).toReal *
        ∑ s' : S, (M.transition j s a s').toReal * f s' := by
  simp_rw [toReal_stepVisitation_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  simp_rw [mul_assoc, ← Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine congrArg _ (Finset.sum_congr rfl fun a _ ↦ ?_)
  simp_rw [mul_assoc]
  rw [← Finset.mul_sum]

/-- One-step value telescoping identity:
$\sum_{\tilde{s}} d^{h \to i, \pi}_s(\tilde{s}) \sum_{\tilde{a}} \pi^i(\tilde{a} \mid \tilde{s})
(Q^{\pi', i}(\tilde{s}, \tilde{a}) - V^{\pi', i}(\tilde{s}))$ equals the difference between the
expected $V^{\pi', i+1}$ at step $i+1$ and $V^{\pi', i}$ at step $i$ plus stage-$i$ rewards. -/
private lemma one_step_pdl_term (π π' : NonstationaryPolicy S A) (h i : ℕ) (hi : h ≤ i)
    (s : S) :
    ∑ s' : S, (M.stateVisitation π h i s s').toReal *
      ∑ a : A, (π i s' a).toReal * M.advantage π' i s' a =
      (∑ s' : S, (M.stateVisitation π h i s s').toReal *
        ∑ a : A, (π i s' a).toReal * M.reward i s' a) +
      (∑ s'' : S, (M.stateVisitation π h (i + 1) s s'').toReal * M.value π' (i + 1) s'') -
      (∑ s' : S, (M.stateVisitation π h i s s').toReal * M.value π' i s') := by
  have hstep : ∑ s'' : S, (M.stateVisitation π h (i + 1) s s'').toReal * M.value π' (i + 1) s'' =
      ∑ s' : S, (M.stateVisitation π h i s s').toReal * ∑ a : A, (π i s' a).toReal *
        ∑ s'' : S, (M.transition i s' a s'').toReal * M.value π' (i + 1) s'' := by
    rw [stateVisitation_def, M.stateVisitationLaw_succ π hi (PMF.pure s)]
    exact M.sum_stepVisitation_mul π i (M.stateVisitation π h i s) (M.value π' (i + 1))
  rw [hstep]
  have hrhs_v : ∀ s' : S, ∑ a : A, (π i s' a).toReal * M.advantage π' i s' a =
      (∑ a : A, (π i s' a).toReal * M.reward i s' a) +
      (∑ a : A, (π i s' a).toReal *
        ∑ s'' : S, (M.transition i s' a s'').toReal * M.value π' (i + 1) s'') -
      M.value π' i s' := fun s' ↦ by
    simp only [advantage_def, qValue_def, mul_sub, mul_add, Finset.sum_sub_distrib,
      Finset.sum_add_distrib]
    rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
  simp_rw [hrhs_v, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]

/-- Multi-step expected return formula in terms of state visitation distributions:
$V^{\pi, h}(s) = \sum_{i = h}^H \sum_{\tilde{s}, \tilde{a}} d^{h \to i, \pi}_s(\tilde{s})
\pi^i(\tilde{a} \mid \tilde{s}) R^i(\tilde{s}, \tilde{a})$. -/
lemma value_eq_sum_stateVisitation_reward (π : NonstationaryPolicy S A) {h : ℕ}
    (hh : h ≤ M.horizon + 1) (s : S) :
    M.value π h s = ∑ i ∈ Finset.Icc h M.horizon, ∑ s' : S,
      (M.stateVisitation π h i s s').toReal *
        ∑ a : A, (π i s' a).toReal * M.reward i s' a := by
  have htel : ∀ i ∈ Finset.Icc h M.horizon,
      ∑ s' : S, (M.stateVisitation π h i s s').toReal *
        ∑ a : A, (π i s' a).toReal * M.reward i s' a =
      (∑ s' : S, (M.stateVisitation π h i s s').toReal * M.value π i s') -
      (∑ s'' : S, (M.stateVisitation π h (i + 1) s s'').toReal * M.value π (i + 1) s'') := by
    intro i hi
    have hhi : h ≤ i := (Finset.mem_Icc.1 hi).1
    have h0 := M.one_step_pdl_term π π h i hhi s
    have hhiH : i ≤ M.horizon := (Finset.mem_Icc.1 hi).2
    have hzero : ∑ s' : S, (M.stateVisitation π h i s s').toReal *
        ∑ a : A, (π i s' a).toReal * M.advantage π i s' a = 0 := by
      refine Finset.sum_eq_zero fun s' _ ↦ ?_
      rw [M.sum_policy_mul_advantage π hhiH s', mul_zero]
    linarith
  rw [Finset.sum_congr rfl htel]
  have hsum : ∀ n : ℕ, h ≤ n → n ≤ M.horizon + 1 →
      ∑ i ∈ Finset.Ico h n,
        ((∑ s' : S, (M.stateVisitation π h i s s').toReal * M.value π i s') -
        (∑ s'' : S, (M.stateVisitation π h (i + 1) s s'').toReal * M.value π (i + 1) s'')) =
      (∑ s' : S, (M.stateVisitation π h h s s').toReal * M.value π h s') -
      (∑ s' : S, (M.stateVisitation π h n s s').toReal * M.value π n s') := by
    intro n hhn hnH
    induction n with
    | zero =>
        obtain rfl : h = 0 := by omega
        simp
    | succ k ih =>
        by_cases hk : h ≤ k
        · rw [Finset.sum_Ico_succ_top hk, ih hk (by omega)]
          ring
        · have hkh : k + 1 = h := by omega
          rw [hkh, Finset.Ico_self, Finset.sum_empty, sub_self]
  have hIco : Finset.Icc h M.horizon = Finset.Ico h (M.horizon + 1) := rfl
  rw [hIco, hsum (M.horizon + 1) hh le_rfl]
  classical
  simp only [value_terminal, mul_zero, Finset.sum_const_zero, sub_zero,
    toReal_stateVisitation_self, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]

/-- Performance Difference Lemma: for any pair of policies $\pi, \pi'$, horizon $h \le H + 1$, and
state $s$,
$V^{\pi, h}(s) - V^{\pi', h}(s) = \sum_{i = h}^H \sum_{\tilde{s}, \tilde{a}}
d^{h \to i, \pi}_s(\tilde{s})\,\pi^i(\tilde{a} \mid \tilde{s})\,
A^{\pi', i}(\tilde{s}, \tilde{a})$. -/
theorem performanceDifference (π π' : NonstationaryPolicy S A) {h : ℕ}
    (hh : h ≤ M.horizon + 1) (s : S) :
    M.value π h s - M.value π' h s =
      ∑ i ∈ Finset.Icc h M.horizon, ∑ s' : S, ∑ a : A,
        (M.stateVisitation π h i s s').toReal * (π i s' a).toReal * M.advantage π' i s' a := by
  have hrhs : ∑ i ∈ Finset.Icc h M.horizon, ∑ s' : S, ∑ a : A,
        (M.stateVisitation π h i s s').toReal * (π i s' a).toReal * M.advantage π' i s' a =
      ∑ i ∈ Finset.Icc h M.horizon, ∑ s' : S,
        (M.stateVisitation π h i s s').toReal *
          ∑ a : A, (π i s' a).toReal * M.advantage π' i s' a := by
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun s' _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ mul_assoc _ _ _
  rw [hrhs]
  have hterm : ∀ i ∈ Finset.Icc h M.horizon,
      ∑ s' : S, (M.stateVisitation π h i s s').toReal *
        ∑ a : A, (π i s' a).toReal * M.advantage π' i s' a =
      (∑ s' : S, (M.stateVisitation π h i s s').toReal *
        ∑ a : A, (π i s' a).toReal * M.reward i s' a) +
      ((∑ s'' : S, (M.stateVisitation π h (i + 1) s s'').toReal * M.value π' (i + 1) s'') -
       (∑ s' : S, (M.stateVisitation π h i s s').toReal * M.value π' i s')) := by
    intro i hi
    have h0 := M.one_step_pdl_term π π' h i (Finset.mem_Icc.1 hi).1 s
    linarith
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib,
    ← M.value_eq_sum_stateVisitation_reward π hh s]
  have htel : ∀ n : ℕ, h ≤ n → n ≤ M.horizon + 1 →
      ∑ i ∈ Finset.Ico h n,
        ((∑ s'' : S, (M.stateVisitation π h (i + 1) s s'').toReal * M.value π' (i + 1) s'') -
         (∑ s' : S, (M.stateVisitation π h i s s').toReal * M.value π' i s')) =
      (∑ s' : S, (M.stateVisitation π h n s s').toReal * M.value π' n s') -
      (∑ s' : S, (M.stateVisitation π h h s s').toReal * M.value π' h s') := by
    intro n hhn hnH
    induction n with
    | zero =>
        obtain rfl : h = 0 := by omega
        simp
    | succ k ih =>
        by_cases hk : h ≤ k
        · rw [Finset.sum_Ico_succ_top hk, ih hk (by omega)]
          ring
        · have hkh : k + 1 = h := by omega
          rw [hkh, Finset.Ico_self, Finset.sum_empty, sub_self]
  have hIco : Finset.Icc h M.horizon = Finset.Ico h (M.horizon + 1) := rfl
  rw [hIco, htel (M.horizon + 1) hh le_rfl]
  classical
  simp only [value_terminal, mul_zero, Finset.sum_const_zero, zero_sub,
    toReal_stateVisitation_self, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]
  ring

/-- Initial-distribution form of `performanceDifference`:
$V^{\pi, h}(\rho) - V^{\pi', h}(\rho) = \sum_{i = h}^H \sum_{\tilde{s}, \tilde{a}}
d^{h \to i, \pi}_\rho(\tilde{s})\,\pi^i(\tilde{a} \mid \tilde{s})\,
A^{\pi', i}(\tilde{s}, \tilde{a})$. -/
theorem performanceDifferenceLaw (π π' : NonstationaryPolicy S A) {h : ℕ}
    (hh : h ≤ M.horizon + 1) (ρ : PMF S) :
    M.valueLaw π h ρ - M.valueLaw π' h ρ =
      ∑ i ∈ Finset.Icc h M.horizon, ∑ s' : S, ∑ a : A,
        (M.stateVisitationLaw π h i ρ s').toReal * (π i s' a).toReal *
          M.advantage π' i s' a := by
  calc
    M.valueLaw π h ρ - M.valueLaw π' h ρ
      = ∑ s : S, (ρ s).toReal * (M.value π h s - M.value π' h s) := by
          simp only [valueLaw_def, mul_sub, Finset.sum_sub_distrib]
    _ = ∑ s : S, (ρ s).toReal * ∑ i ∈ Finset.Icc h M.horizon, ∑ s' : S, ∑ a : A,
          (M.stateVisitation π h i s s').toReal * (π i s' a).toReal *
            M.advantage π' i s' a := by
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [M.performanceDifference π π' hh s]
    _ = ∑ i ∈ Finset.Icc h M.horizon, ∑ s' : S, ∑ a : A,
          (∑ s : S, (ρ s).toReal * (M.stateVisitation π h i s s').toReal) *
            (π i s' a).toReal * M.advantage π' i s' a := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun s' _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun s _ ↦ by ring
    _ = _ := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun s' _ ↦ ?_
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [M.toReal_stateVisitationLaw_eq_sum π h i ρ s']

/-- Action-difference form of `performanceDifferenceLaw`:
$V^{\pi, h}(\rho) - V^{\pi', h}(\rho) = \sum_{i = h}^H \sum_{\tilde{s}}
d^{h \to i, \pi}_\rho(\tilde{s})\, \sum_{\tilde{a}} Q^{\pi', i}(\tilde{s}, \tilde{a})
(\pi^i(\tilde{a} \mid \tilde{s}) - \pi'^i(\tilde{a} \mid \tilde{s}))$. -/
theorem performanceDifferenceLaw_eq_sum_qValue (π π' : NonstationaryPolicy S A) {h : ℕ}
    (hh : h ≤ M.horizon) (ρ : PMF S) :
    M.valueLaw π h ρ - M.valueLaw π' h ρ =
      ∑ i ∈ Finset.Icc h M.horizon, ∑ s' : S,
        (M.stateVisitationLaw π h i ρ s').toReal *
          ∑ a : A, M.qValue π' i s' a * ((π i s' a).toReal - (π' i s' a).toReal) := by
  rw [M.performanceDifferenceLaw π π' (by omega) ρ]
  refine Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun s' _ ↦ ?_
  have hiH : i ≤ M.horizon := (Finset.mem_Icc.1 hi).2
  have hAdv : ∑ a : A, (M.stateVisitationLaw π h i ρ s').toReal * (π i s' a).toReal *
      M.advantage π' i s' a =
      (M.stateVisitationLaw π h i ρ s').toReal *
        ∑ a : A, (π i s' a).toReal * M.advantage π' i s' a := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ by ring
  rw [hAdv]
  congr 1
  simp only [advantage_def, mul_sub, Finset.sum_sub_distrib]
  rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul, M.value_eq_sum_qValue π' hiH s']
  exact congrArg₂ (· - ·)
    (Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _)
    (Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _)

end StateVisitationPDL

end NonstationaryMDP

end Papers.arxiv_2607_22982

end
