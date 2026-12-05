module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Adway Girish, Andreina Patrizia Motter, and Emre Telatar, "Tail Exponents of Conditional Guesswork
via the Method of Types", arXiv:2608.17949 (v1), https://arxiv.org/abs/2608.17949. Original paper
copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2608_17949.InformationMeasures

import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Guessing Orders, Support-Generalized Tilted Calculus, and Variational Exponents

Type-level guessing orders, support-guarded variational guesswork exponents, tilted Shannon entropy
calculus (monotonicity, strict antitonicity, continuity on $(0, \infty)$, boundary limits as
$\lambda \to 0^+$ and $\lambda \to \infty$, and existence/uniqueness of $\lambda_h > 0$),
variational equivalence between type-ordered and relaxed exponents, and Remarks 1–3 from
Sections 2.3 and 3 of Girish–Motter–Telatar (`arXiv:2608.17949v1`), proved under sharp
support-containment hypotheses (`SuppLe`, `CondSuppLe`) without full-support restrictions.
All results depend only on standard Lean axioms.

## Source correspondence

In `main.tex` (`arXiv:2608.17949v1`):
- Section 2.3: unconditional, conditional, and joint guessing orders.
- Section 3 (`\label{prop: exponent}`, Remarks 1–3): tilted entropy calculus, variational
  equivalence,
  Arikan–Markov optimality, symmetric channel collapse, and two-stage marginal averaging.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped BigOperators ENNReal
open Filter InformationTheory Set

namespace Papers.arxiv_2608_17949

/-! ### 1. Guessing orders on types and support-guarded variational exponents -/

section GuessingOrdersAndExponents

variable {α β : Type*} [Fintype α]

/-- Unconditional type guessing order $Q \succeq_P Q'$. -/
def guessTypeLe (P Q Q' : PMF α) : Prop := pmfCrossEntropy2 Q P ≤ pmfCrossEntropy2 Q' P
/-- Definitional unfolding of `guessTypeLe`. -/
lemma guessTypeLe_def (P Q Q' : PMF α) :
    guessTypeLe P Q Q' = (pmfCrossEntropy2 Q P ≤ pmfCrossEntropy2 Q' P) := by rfl
/-- Characterization of `guessTypeLe`. -/
@[simp] lemma guessTypeLe_iff (P Q Q' : PMF α) :
    guessTypeLe P Q Q' ↔ pmfCrossEntropy2 Q P ≤ pmfCrossEntropy2 Q' P := Iff.rfl
/-- Decidability of `guessTypeLe`. -/
instance instDecidableGuessTypeLe (P Q Q' : PMF α) : Decidable (guessTypeLe P Q Q') := by
  classical exact inferInstance

/-- Strict unconditional type guessing order $Q \succ_P Q'$. -/
def guessTypeLt (P Q Q' : PMF α) : Prop := pmfCrossEntropy2 Q P < pmfCrossEntropy2 Q' P
/-- Definitional unfolding of `guessTypeLt`. -/
lemma guessTypeLt_def (P Q Q' : PMF α) :
    guessTypeLt P Q Q' = (pmfCrossEntropy2 Q P < pmfCrossEntropy2 Q' P) := by rfl
/-- Characterization of `guessTypeLt`. -/
@[simp] lemma guessTypeLt_iff (P Q Q' : PMF α) :
    guessTypeLt P Q Q' ↔ pmfCrossEntropy2 Q P < pmfCrossEntropy2 Q' P := Iff.rfl
/-- Decidability of `guessTypeLt`. -/
instance instDecidableGuessTypeLt (P Q Q' : PMF α) : Decidable (guessTypeLt P Q Q') := by
  classical exact inferInstance

/-- Upper-tail unconditional guesswork exponent $e_X^{>}(h)$. -/
def uncondGuessworkExpGt (P : PMF α) (h : ℝ) : ℝ :=
  sInf {r : ℝ | ∃ Q : PMF α, SuppLe Q P ∧
    h ≤ sSup (pmfEntropy2 '' {Q' : PMF α | SuppLe Q' P ∧ guessTypeLe P Q' Q}) ∧
    r = pmfKLDiv2 Q P}
/-- Definitional unfolding of `uncondGuessworkExpGt`. -/
lemma uncondGuessworkExpGt_def (P : PMF α) (h : ℝ) : uncondGuessworkExpGt P h =
    sInf {r : ℝ | ∃ Q : PMF α, SuppLe Q P ∧
      h ≤ sSup (pmfEntropy2 '' {Q' : PMF α | SuppLe Q' P ∧ guessTypeLe P Q' Q}) ∧
      r = pmfKLDiv2 Q P} := by rfl

/-- Lower-tail unconditional guesswork exponent $e_X^{<}(h)$. -/
def uncondGuessworkExpLt (P : PMF α) (h : ℝ) : ℝ :=
  sInf {r : ℝ | ∃ Q : PMF α, SuppLe Q P ∧
    sSup (pmfEntropy2 '' {Q' : PMF α | SuppLe Q' P ∧ guessTypeLe P Q' Q}) ≤ h ∧
    r = pmfKLDiv2 Q P}
/-- Definitional unfolding of `uncondGuessworkExpLt`. -/
lemma uncondGuessworkExpLt_def (P : PMF α) (h : ℝ) : uncondGuessworkExpLt P h =
    sInf {r : ℝ | ∃ Q : PMF α, SuppLe Q P ∧
      sSup (pmfEntropy2 '' {Q' : PMF α | SuppLe Q' P ∧ guessTypeLe P Q' Q}) ≤ h ∧
      r = pmfKLDiv2 Q P} := by rfl

/-- Relaxed upper-tail unconditional guesswork exponent. -/
def uncondRelaxedExpGt (P : PMF α) (h : ℝ) : ℝ :=
  sInf {r : ℝ | ∃ Q : PMF α, SuppLe Q P ∧ h ≤ pmfEntropy2 Q ∧ r = pmfKLDiv2 Q P}
/-- Definitional unfolding of `uncondRelaxedExpGt`. -/
lemma uncondRelaxedExpGt_def (P : PMF α) (h : ℝ) : uncondRelaxedExpGt P h =
    sInf {r : ℝ | ∃ Q : PMF α, SuppLe Q P ∧ h ≤ pmfEntropy2 Q ∧ r = pmfKLDiv2 Q P} := by rfl

/-- Relaxed lower-tail unconditional guesswork exponent. -/
def uncondRelaxedExpLt (P : PMF α) (h : ℝ) : ℝ :=
  sInf {r : ℝ | ∃ Q : PMF α, SuppLe Q P ∧ pmfEntropy2 Q ≤ h ∧ r = pmfKLDiv2 Q P}
/-- Definitional unfolding of `uncondRelaxedExpLt`. -/
lemma uncondRelaxedExpLt_def (P : PMF α) (h : ℝ) : uncondRelaxedExpLt P h =
    sInf {r : ℝ | ∃ Q : PMF α, SuppLe Q P ∧ pmfEntropy2 Q ≤ h ∧ r = pmfKLDiv2 Q P} := by rfl

variable [Fintype β]

/-- Conditional type guessing order $V \succeq_{W, Q_Y} V'$. -/
def condGuessTypeLe (W : β → PMF α) (Q_Y : PMF β) (V V' : β → PMF α) : Prop :=
  condCrossEntropy2 V W Q_Y ≤ condCrossEntropy2 V' W Q_Y
/-- Definitional unfolding of `condGuessTypeLe`. -/
lemma condGuessTypeLe_def (W : β → PMF α) (Q_Y : PMF β) (V V' : β → PMF α) :
    condGuessTypeLe W Q_Y V V' =
      (condCrossEntropy2 V W Q_Y ≤ condCrossEntropy2 V' W Q_Y) := by rfl
/-- Characterization of `condGuessTypeLe`. -/
@[simp] lemma condGuessTypeLe_iff (W : β → PMF α) (Q_Y : PMF β) (V V' : β → PMF α) :
    condGuessTypeLe W Q_Y V V' ↔ condCrossEntropy2 V W Q_Y ≤ condCrossEntropy2 V' W Q_Y := Iff.rfl
/-- Decidability of `condGuessTypeLe`. -/
instance instDecidableCondGuessTypeLe (W : β → PMF α) (Q_Y : PMF β) (V V' : β → PMF α) :
    Decidable (condGuessTypeLe W Q_Y V V') := by classical exact inferInstance

/-- Strict conditional type guessing order $V \succ_{W, Q_Y} V'$. -/
def condGuessTypeLt (W : β → PMF α) (Q_Y : PMF β) (V V' : β → PMF α) : Prop :=
  condCrossEntropy2 V W Q_Y < condCrossEntropy2 V' W Q_Y
/-- Definitional unfolding of `condGuessTypeLt`. -/
lemma condGuessTypeLt_def (W : β → PMF α) (Q_Y : PMF β) (V V' : β → PMF α) :
    condGuessTypeLt W Q_Y V V' =
      (condCrossEntropy2 V W Q_Y < condCrossEntropy2 V' W Q_Y) := by rfl
/-- Characterization of `condGuessTypeLt`. -/
@[simp] lemma condGuessTypeLt_iff (W : β → PMF α) (Q_Y : PMF β) (V V' : β → PMF α) :
    condGuessTypeLt W Q_Y V V' ↔ condCrossEntropy2 V W Q_Y < condCrossEntropy2 V' W Q_Y := Iff.rfl
/-- Decidability of `condGuessTypeLt`. -/
instance instDecidableCondGuessTypeLt (W : β → PMF α) (Q_Y : PMF β) (V V' : β → PMF α) :
    Decidable (condGuessTypeLt W Q_Y V V') := by classical exact inferInstance

variable [Nonempty α]

/-- Joint type guessing order $Q \succeq_{P_{XY}} Q'$. -/
def jointGuessTypeLe (P_XY Q Q' : PMF (α × β)) : Prop :=
  Q.map Prod.snd = Q'.map Prod.snd ∧
    condGuessTypeLe (condXGivenYPMF P_XY) (Q.map Prod.snd) (condXGivenYPMF Q) (condXGivenYPMF Q')
/-- Definitional unfolding of `jointGuessTypeLe`. -/
lemma jointGuessTypeLe_def (P_XY Q Q' : PMF (α × β)) : jointGuessTypeLe P_XY Q Q' =
    (Q.map Prod.snd = Q'.map Prod.snd ∧ condGuessTypeLe (condXGivenYPMF P_XY) (Q.map Prod.snd)
      (condXGivenYPMF Q) (condXGivenYPMF Q')) := by rfl
/-- Characterization of `jointGuessTypeLe`. -/
@[simp] lemma jointGuessTypeLe_iff (P_XY Q Q' : PMF (α × β)) : jointGuessTypeLe P_XY Q Q' ↔
    Q.map Prod.snd = Q'.map Prod.snd ∧ condGuessTypeLe (condXGivenYPMF P_XY) (Q.map Prod.snd)
      (condXGivenYPMF Q) (condXGivenYPMF Q') := Iff.rfl

/-- Strict joint type guessing order $Q \succ_{P_{XY}} Q'$. -/
def jointGuessTypeLt (P_XY Q Q' : PMF (α × β)) : Prop :=
  Q.map Prod.snd = Q'.map Prod.snd ∧
    condGuessTypeLt (condXGivenYPMF P_XY) (Q.map Prod.snd) (condXGivenYPMF Q) (condXGivenYPMF Q')
/-- Definitional unfolding of `jointGuessTypeLt`. -/
lemma jointGuessTypeLt_def (P_XY Q Q' : PMF (α × β)) : jointGuessTypeLt P_XY Q Q' =
    (Q.map Prod.snd = Q'.map Prod.snd ∧ condGuessTypeLt (condXGivenYPMF P_XY) (Q.map Prod.snd)
      (condXGivenYPMF Q) (condXGivenYPMF Q')) := by rfl
/-- Characterization of `jointGuessTypeLt`. -/
@[simp] lemma jointGuessTypeLt_iff (P_XY Q Q' : PMF (α × β)) : jointGuessTypeLt P_XY Q Q' ↔
    Q.map Prod.snd = Q'.map Prod.snd ∧ condGuessTypeLt (condXGivenYPMF P_XY) (Q.map Prod.snd)
      (condXGivenYPMF Q) (condXGivenYPMF Q') := Iff.rfl

/-- Upper-tail single-type conditional guesswork exponent $e_{X \mid Y}^{>}(h, Q_Y)$. -/
def singleCondGuessworkExpGt (W : β → PMF α) (Q_Y : PMF β) (h : ℝ) : ℝ :=
  sInf {r : ℝ | ∃ V : β → PMF α, CondSuppLe V W Q_Y ∧
    h ≤ sSup ((fun V' ↦ condEntropy2 (jointOfCondPMF Q_Y V')) ''
      {V' : β → PMF α | CondSuppLe V' W Q_Y ∧ condGuessTypeLe W Q_Y V' V}) ∧
    r = condKLDiv2 V W Q_Y}
/-- Definitional unfolding of `singleCondGuessworkExpGt`. -/
lemma singleCondGuessworkExpGt_def (W : β → PMF α) (Q_Y : PMF β) (h : ℝ) :
    singleCondGuessworkExpGt W Q_Y h = sInf {r : ℝ | ∃ V : β → PMF α, CondSuppLe V W Q_Y ∧
      h ≤ sSup ((fun V' ↦ condEntropy2 (jointOfCondPMF Q_Y V')) ''
        {V' : β → PMF α | CondSuppLe V' W Q_Y ∧ condGuessTypeLe W Q_Y V' V}) ∧
      r = condKLDiv2 V W Q_Y} := by rfl

/-- Lower-tail single-type conditional guesswork exponent $e_{X \mid Y}^{<}(h, Q_Y)$. -/
def singleCondGuessworkExpLt (W : β → PMF α) (Q_Y : PMF β) (h : ℝ) : ℝ :=
  sInf {r : ℝ | ∃ V : β → PMF α, CondSuppLe V W Q_Y ∧
    sSup ((fun V' ↦ condEntropy2 (jointOfCondPMF Q_Y V')) ''
      {V' : β → PMF α | CondSuppLe V' W Q_Y ∧ condGuessTypeLe W Q_Y V' V}) ≤ h ∧
    r = condKLDiv2 V W Q_Y}
/-- Definitional unfolding of `singleCondGuessworkExpLt`. -/
lemma singleCondGuessworkExpLt_def (W : β → PMF α) (Q_Y : PMF β) (h : ℝ) :
    singleCondGuessworkExpLt W Q_Y h = sInf {r : ℝ | ∃ V : β → PMF α, CondSuppLe V W Q_Y ∧
      sSup ((fun V' ↦ condEntropy2 (jointOfCondPMF Q_Y V')) ''
        {V' : β → PMF α | CondSuppLe V' W Q_Y ∧ condGuessTypeLe W Q_Y V' V}) ≤ h ∧
      r = condKLDiv2 V W Q_Y} := by rfl

/-- Relaxed upper-tail single-type conditional guesswork exponent. -/
def singleCondRelaxedExpGt (W : β → PMF α) (Q_Y : PMF β) (h : ℝ) : ℝ :=
  sInf {r : ℝ | ∃ V : β → PMF α, CondSuppLe V W Q_Y ∧
    h ≤ condEntropy2 (jointOfCondPMF Q_Y V) ∧ r = condKLDiv2 V W Q_Y}
/-- Definitional unfolding of `singleCondRelaxedExpGt`. -/
lemma singleCondRelaxedExpGt_def (W : β → PMF α) (Q_Y : PMF β) (h : ℝ) :
    singleCondRelaxedExpGt W Q_Y h = sInf {r : ℝ | ∃ V : β → PMF α, CondSuppLe V W Q_Y ∧
      h ≤ condEntropy2 (jointOfCondPMF Q_Y V) ∧ r = condKLDiv2 V W Q_Y} := by rfl

/-- Relaxed lower-tail single-type conditional guesswork exponent. -/
def singleCondRelaxedExpLt (W : β → PMF α) (Q_Y : PMF β) (h : ℝ) : ℝ :=
  sInf {r : ℝ | ∃ V : β → PMF α, CondSuppLe V W Q_Y ∧
    condEntropy2 (jointOfCondPMF Q_Y V) ≤ h ∧ r = condKLDiv2 V W Q_Y}
/-- Definitional unfolding of `singleCondRelaxedExpLt`. -/
lemma singleCondRelaxedExpLt_def (W : β → PMF α) (Q_Y : PMF β) (h : ℝ) :
    singleCondRelaxedExpLt W Q_Y h = sInf {r : ℝ | ∃ V : β → PMF α, CondSuppLe V W Q_Y ∧
      condEntropy2 (jointOfCondPMF Q_Y V) ≤ h ∧ r = condKLDiv2 V W Q_Y} := by rfl

/-- Upper-tail averaged conditional guesswork exponent $e_{X \mid Y}^{>}(h)$. -/
def condGuessworkExpGt (P_XY : PMF (α × β)) (h : ℝ) : ℝ :=
  sInf {r : ℝ | ∃ Q : PMF (α × β), SuppLe Q P_XY ∧
    h ≤ sSup (condEntropy2 '' {Q' : PMF (α × β) | SuppLe Q' P_XY ∧ jointGuessTypeLe P_XY Q' Q}) ∧
    r = pmfKLDiv2 Q P_XY}
/-- Definitional unfolding of `condGuessworkExpGt`. -/
lemma condGuessworkExpGt_def (P_XY : PMF (α × β)) (h : ℝ) : condGuessworkExpGt P_XY h =
    sInf {r : ℝ | ∃ Q : PMF (α × β), SuppLe Q P_XY ∧
      h ≤ sSup (condEntropy2 '' {Q' : PMF (α × β) | SuppLe Q' P_XY ∧ jointGuessTypeLe P_XY Q' Q}) ∧
      r = pmfKLDiv2 Q P_XY} := by rfl

/-- Lower-tail averaged conditional guesswork exponent $e_{X \mid Y}^{<}(h)$. -/
def condGuessworkExpLt (P_XY : PMF (α × β)) (h : ℝ) : ℝ :=
  sInf {r : ℝ | ∃ Q : PMF (α × β), SuppLe Q P_XY ∧
    sSup (condEntropy2 '' {Q' : PMF (α × β) | SuppLe Q' P_XY ∧ jointGuessTypeLe P_XY Q' Q}) ≤ h ∧
    r = pmfKLDiv2 Q P_XY}
/-- Definitional unfolding of `condGuessworkExpLt`. -/
lemma condGuessworkExpLt_def (P_XY : PMF (α × β)) (h : ℝ) : condGuessworkExpLt P_XY h =
    sInf {r : ℝ | ∃ Q : PMF (α × β), SuppLe Q P_XY ∧
      sSup (condEntropy2 '' {Q' : PMF (α × β) | SuppLe Q' P_XY ∧ jointGuessTypeLe P_XY Q' Q}) ≤ h ∧
      r = pmfKLDiv2 Q P_XY} := by rfl

/-- Relaxed upper-tail averaged conditional guesswork exponent. -/
def condRelaxedExpGt (P_XY : PMF (α × β)) (h : ℝ) : ℝ :=
  sInf {r : ℝ | ∃ Q : PMF (α × β), SuppLe Q P_XY ∧ h ≤ condEntropy2 Q ∧ r = pmfKLDiv2 Q P_XY}
/-- Definitional unfolding of `condRelaxedExpGt`. -/
lemma condRelaxedExpGt_def (P_XY : PMF (α × β)) (h : ℝ) : condRelaxedExpGt P_XY h =
    sInf {r : ℝ | ∃ Q : PMF (α × β), SuppLe Q P_XY ∧ h ≤ condEntropy2 Q ∧
      r = pmfKLDiv2 Q P_XY} := by rfl

/-- Relaxed lower-tail averaged conditional guesswork exponent. -/
def condRelaxedExpLt (P_XY : PMF (α × β)) (h : ℝ) : ℝ :=
  sInf {r : ℝ | ∃ Q : PMF (α × β), SuppLe Q P_XY ∧ condEntropy2 Q ≤ h ∧ r = pmfKLDiv2 Q P_XY}
/-- Definitional unfolding of `condRelaxedExpLt`. -/
lemma condRelaxedExpLt_def (P_XY : PMF (α × β)) (h : ℝ) : condRelaxedExpLt P_XY h =
    sInf {r : ℝ | ∃ Q : PMF (α × β), SuppLe Q P_XY ∧ condEntropy2 Q ≤ h ∧
      r = pmfKLDiv2 Q P_XY} := by rfl

end GuessingOrdersAndExponents

/-! ### 2. Shared analytic and variational helpers -/

private lemma sInf_exp_eq_ite {ι : Type*} {supp feat : ι → Prop} {d : ι → ℝ} {x₀ x₁ : ι}
    {cond : Prop} [Decidable cond] (hd0 : d x₀ = 0) (hd_nn : ∀ x, supp x → 0 ≤ d x)
    (hx₀ : supp x₀) (hx₁ : supp x₁) (hf₀ : ¬cond → feat x₀) (hf₁ : cond → feat x₁)
    (hmin : cond → ∀ x, supp x → feat x → d x₁ ≤ d x) :
    sInf {r : ℝ | ∃ x, supp x ∧ feat x ∧ r = d x} = if cond then d x₁ else 0 := by
  split_ifs with hc
  · exact IsLeast.csInf_eq ⟨⟨x₁, hx₁, hf₁ hc, rfl⟩, fun _ ⟨x, hs, hf, hr⟩ ↦ hr ▸ hmin hc x hs hf⟩
  · exact IsLeast.csInf_eq ⟨⟨x₀, hx₀, hf₀ hc, hd0.symm⟩, fun _ ⟨x, hs, _, hr⟩ ↦ hr ▸ hd_nn x hs⟩

private lemma continuousOn_sum_univ {ι : Type*} [Fintype ι] {s : Set ℝ} {f : ι → ℝ → ℝ}
    (hf : ∀ i, ContinuousOn (f i) s) : ContinuousOn (fun t ↦ ∑ i, f i t) s := by
  classical
  suffices ∀ t : Finset ι, ContinuousOn (fun x ↦ ∑ i ∈ t, f i x) s from this Finset.univ
  intro t; induction t using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert a t ha ih => simp_rw [Finset.sum_insert ha]; exact (hf a).add ih

private lemma tendsto_sum_univ {ι : Type*} [Fintype ι] {l : Filter ℝ} {f : ι → ℝ → ℝ} {g : ι → ℝ}
    (hf : ∀ i, Tendsto (f i) l (nhds (g i))) :
    Tendsto (fun t ↦ ∑ i, f i t) l (nhds (∑ i, g i)) := by
  classical
  suffices ∀ t : Finset ι, Tendsto (fun x ↦ ∑ i ∈ t, f i x) l (nhds (∑ i ∈ t, g i)) from
    this Finset.univ
  intro t; induction t using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert a t ha ih => simp_rw [Finset.sum_insert ha]; exact (hf a).add ih

private lemma tendsto_sum_univ_zero {ι : Type*} [Fintype ι] {l : Filter ℝ} {f : ι → ℝ → ℝ}
    (hf : ∀ i, Tendsto (f i) l (nhds 0)) : Tendsto (fun t ↦ ∑ i, f i t) l (nhds 0) := by
  simpa using tendsto_sum_univ hf

private lemma continuousOn_logb_pos {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Ioi 0))
    (hpos : ∀ lam ∈ Set.Ioi (0 : ℝ), f lam ≠ 0) :
    ContinuousOn (fun lam : ℝ ↦ Real.logb 2 (f lam)) (Set.Ioi 0) := by
  simp_rw [Real.logb]; exact (hf.log hpos).div_const _

private lemma tendsto_rpow_atTop_of_pos_of_lt_one {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    Tendsto (fun lam : ℝ ↦ r ^ lam) atTop (nhds 0) := by
  have heq : (fun lam : ℝ ↦ r ^ lam) = fun lam : ℝ ↦ Real.exp (Real.log r * lam) := by
    ext lam; exact Real.rpow_def_of_pos hr0 lam
  rw [heq]; exact Real.tendsto_exp_atBot.comp
    (Tendsto.const_mul_atTop_of_neg (Real.log_neg hr0 hr1) tendsto_id)

private lemma existsUnique_pos_eq_of_strictAntiOn {f : ℝ → ℝ} {L h : ℝ}
    (hanti : StrictAntiOn f (Set.Ioi 0)) (hcont : ContinuousOn f (Set.Ioi 0))
    (hzero : Tendsto f (nhdsWithin 0 (Set.Ioi 0)) (nhds L))
    (htop : Tendsto f atTop (nhds 0)) (hh0 : 0 < h) (hh1 : h < L) :
    ∃! lam : ℝ, 0 < lam ∧ f lam = h := by
  obtain ⟨a, ha_gt, ha_pos⟩ :=
    ((hzero.eventually (lt_mem_nhds hh1)).and self_mem_nhdsWithin).exists
  obtain ⟨M, hM⟩ := eventually_atTop.mp (htop.eventually (gt_mem_nhds hh0))
  have hsub : Set.Icc a (max M (a + 1)) ⊆ Set.Ioi 0 := fun _ hx ↦ lt_of_lt_of_le ha_pos hx.1
  obtain ⟨lam, hlam, hlam_eq⟩ := intermediate_value_Icc' (by linarith [le_max_right M (a + 1)])
    (hcont.mono hsub) ⟨(hM _ (le_max_left M (a + 1))).le, ha_gt.le⟩
  exact ⟨lam, ⟨hsub hlam, hlam_eq⟩, fun lam' ⟨h1, h2⟩ ↦
    hanti.injOn h1 (hsub hlam) (h2.trans hlam_eq.symm)⟩

private lemma lt_one_of_anti {f : ℝ → ℝ} (hf : AntitoneOn f (Set.Ioi 0)) {lam : ℝ}
    (h0 : 0 < lam) (hlt : f 1 < f lam) : lam < 1 := by
  by_contra! hge; exact not_le_of_gt hlt (hf (Set.mem_Ioi.mpr zero_lt_one) h0 hge)
private lemma one_lt_of_anti {f : ℝ → ℝ} (hf : AntitoneOn f (Set.Ioi 0)) {lam : ℝ}
    (h0 : 0 < lam) (hlt : f lam < f 1) : 1 < lam := by
  by_contra! hle; exact not_le_of_gt hlt (hf h0 (Set.mem_Ioi.mpr zero_lt_one) hle)
private lemma two_le_pmfSupportCard_of_pos_logb {α : Type*} [Fintype α] {P : PMF α}
    (hpos : 0 < Real.logb 2 (pmfSupportCard P)) : 2 ≤ pmfSupportCard P := by
  have h1 := pmfSupportCard_pos P
  by_contra hlt; have heq : pmfSupportCard P = 1 := by omega
  rw [heq, Nat.cast_one, Real.logb_one] at hpos; exact lt_irrefl 0 hpos
private lemma pmf_apply_ne_zero_of_unique_max {α : Type*} {P : PMF α} {x₀ : α}
    (hx₀ : ∀ x, x ≠ x₀ → P x < P x₀) : P x₀ ≠ 0 := by
  obtain ⟨x₁, hx₁⟩ := P.support_nonempty
  by_cases h : x₁ = x₀
  · rwa [← h]
  · exact ne_of_gt ((pos_iff_ne_zero.mpr ((P.mem_support_iff x₁).mp hx₁)).trans (hx₀ x₁ h))
private lemma continuousOn_rpow_toReal {α : Type*} (P : PMF α) (x : α) :
    ContinuousOn (fun lam : ℝ ↦ (P x).toReal ^ lam) (Set.Ioi 0) := by
  by_cases hPx : P x = 0
  · exact (continuousOn_const (c := (0 : ℝ))).congr fun lam hlam ↦ by
      simp [hPx, Real.zero_rpow (Set.mem_Ioi.mp hlam).ne']
  · exact (continuous_const.rpow continuous_id fun _ ↦
      Or.inl (ENNReal.toReal_pos hPx (P.apply_ne_top x)).ne').continuousOn
private lemma tendsto_rpow_toReal_nhdsWithin_zero {α : Type*} (P : PMF α) (x : α) :
    Tendsto (fun lam : ℝ ↦ (P x).toReal ^ lam) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (by classical exact if P x ≠ 0 then (1 : ℝ) else 0)) := by
  classical
  by_cases hPx : P x = 0
  · simp only [hPx, ne_eq, not_true_eq_false, ↓reduceIte]
    exact tendsto_const_nhds.congr' (by filter_upwards [self_mem_nhdsWithin] with lam hlam
                                        rw [ENNReal.toReal_zero, Real.zero_rpow hlam.ne'])
  · simp only [hPx, ne_eq, not_false_eq_true, ↓reduceIte]
    simpa [Real.rpow_zero] using ((continuous_const.rpow continuous_id fun _ ↦
      Or.inl (ENNReal.toReal_pos hPx (P.apply_ne_top x)).ne').tendsto (0 : ℝ)).mono_left
      nhdsWithin_le_nhds

/-! ### 3. Unconditional tilted entropy calculus and variational equivalence -/

section UnconditionalTiltedCalculus

variable {α : Type*} [Fintype α]

private lemma pmfKLDiv2_tilted_nonneg (P : PMF α) {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    0 ≤ pmfKLDiv2 (tiltedPMF P a) (tiltedPMF P b) :=
  pmfKLDiv2_nonneg_of_support (suppLe_tiltedPMF_of_suppLe (suppLe_tiltedPMF_self P ha) hb)

/-- Unconditional Pythagorean KL identity specialized to $Q = P$ for any `P` and $\lambda \ne 0$.
-/
theorem one_sub_mul_pmfEntropy2_tiltedPMF_sub (P : PMF α) {lam : ℝ} (hlam : lam ≠ 0) :
    (1 - lam) * (pmfEntropy2 (tiltedPMF P lam) - pmfEntropy2 P) =
      pmfKLDiv2 P (tiltedPMF P lam) + lam * pmfKLDiv2 (tiltedPMF P lam) P := by
  have h := mul_pmfKLDiv2_sub_tiltedPMF (SuppLe_refl P) hlam; rw [pmfKLDiv2_self] at h; linarith

/-- Symmetrized two-parameter tilted entropy difference identity for $\lambda_1, \lambda_2 \ne 0$.
-/
theorem sub_inv_mul_pmfEntropy2_tiltedPMF_sub (P : PMF α) {lam₁ lam₂ : ℝ}
    (h1 : lam₁ ≠ 0) (h2 : lam₂ ≠ 0) :
    (1 / lam₁ - 1 / lam₂) *
        (pmfEntropy2 (tiltedPMF P lam₁) - pmfEntropy2 (tiltedPMF P lam₂)) =
      (1 / lam₁) * pmfKLDiv2 (tiltedPMF P lam₂) (tiltedPMF P lam₁) +
        (1 / lam₂) * pmfKLDiv2 (tiltedPMF P lam₁) (tiltedPMF P lam₂) := by
  have hdiv : ∀ {a b : ℝ}, a ≠ 0 → b ≠ 0 →
      pmfKLDiv2 (tiltedPMF P b) P - pmfKLDiv2 (tiltedPMF P a) P =
        (1 / a) * pmfKLDiv2 (tiltedPMF P b) (tiltedPMF P a) +
          (1 / a - 1) * (pmfEntropy2 (tiltedPMF P b) - pmfEntropy2 (tiltedPMF P a)) :=
            fun {a b} ha hb ↦ by
    have hm := mul_pmfKLDiv2_sub_tiltedPMF (suppLe_tiltedPMF_self P hb) ha
    rw [← mul_div_cancel_left₀ (pmfKLDiv2 (tiltedPMF P b) P - pmfKLDiv2 (tiltedPMF P a) P) ha, hm]
    field_simp
  linarith [hdiv h1 h2, hdiv h2 h1]

private lemma sub_mul_pmfCrossEntropy2_tiltedPMF_sub (P : PMF α) {lam₁ lam₂ : ℝ}
    (h1 : lam₁ ≠ 0) (h2 : lam₂ ≠ 0) :
    (lam₂ - lam₁) *
        (pmfCrossEntropy2 (tiltedPMF P lam₁) P - pmfCrossEntropy2 (tiltedPMF P lam₂) P) =
      pmfKLDiv2 (tiltedPMF P lam₂) (tiltedPMF P lam₁) +
        pmfKLDiv2 (tiltedPMF P lam₁) (tiltedPMF P lam₂) := by
  linarith [pmfEntropy2_tiltedPMF_sub (suppLe_tiltedPMF_self P h2) h1,
    pmfEntropy2_tiltedPMF_sub (suppLe_tiltedPMF_self P h1) h2]

/-- For any `P : PMF α`, $\lambda \mapsto H(P^{(\lambda)})$ is antitone on $(0, \infty)$. -/
theorem antitoneOn_pmfEntropy2_tiltedPMF (P : PMF α) :
    AntitoneOn (fun lam : ℝ ↦ pmfEntropy2 (tiltedPMF P lam)) (Set.Ioi 0) := by
  intro a ha b hb hle; rcases eq_or_lt_of_le hle with rfl | hlt
  · exact le_rfl
  · have h1 : 0 < a := ha; have h2 : 0 < b := hb
    have hrhs := add_nonneg
      (mul_nonneg (one_div_nonneg.mpr h1.le) (pmfKLDiv2_tilted_nonneg P h2.ne' h1.ne'))
      (mul_nonneg (one_div_nonneg.mpr h2.le) (pmfKLDiv2_tilted_nonneg P h1.ne' h2.ne'))
    linarith [nonneg_of_mul_nonneg_right
      ((sub_inv_mul_pmfEntropy2_tiltedPMF_sub P h1.ne' h2.ne').symm ▸ hrhs)
      (sub_pos.mpr (one_div_lt_one_div_of_lt h1 hlt))]

/-- Cross-entropy $H(P^{(\lambda)} \Vert P)$ is antitone in $\lambda > 0$. -/
theorem antitoneOn_pmfCrossEntropy2_tiltedPMF (P : PMF α) :
    AntitoneOn (fun lam : ℝ ↦ pmfCrossEntropy2 (tiltedPMF P lam) P) (Set.Ioi 0) := by
  intro a ha b hb hle; rcases eq_or_lt_of_le hle with rfl | hlt
  · exact le_rfl
  · have h1 : 0 < a := ha; have h2 : 0 < b := hb
    have hrhs := add_nonneg (pmfKLDiv2_tilted_nonneg P h2.ne' h1.ne')
      (pmfKLDiv2_tilted_nonneg P h1.ne' h2.ne')
    linarith [nonneg_of_mul_nonneg_right
      ((sub_mul_pmfCrossEntropy2_tiltedPMF_sub P h1.ne' h2.ne').symm ▸ hrhs) (sub_pos.mpr hlt)]

/-- Distinct tilting parameters yield distinct tilted PMFs when $P$ has a unique maximizer
and support size at least 2. -/
theorem tiltedPMF_ne_of_ne_of_unique_max {P : PMF α} {x₀ : α}
    (hx₀ : ∀ x, x ≠ x₀ → P x < P x₀) (hcard : 2 ≤ pmfSupportCard P)
    {lam₁ lam₂ : ℝ} (hne : lam₁ ≠ lam₂) : tiltedPMF P lam₁ ≠ tiltedPMF P lam₂ := by
  classical
  have hex : ∃ x₁ : α, x₁ ≠ x₀ ∧ P x₁ ≠ 0 := by
    by_contra! hall
    have hsub : Finset.univ.filter (fun x : α ↦ P x ≠ 0) ⊆ {x₀} := fun x hx ↦
      Finset.mem_singleton.mpr (by by_contra hn; exact (Finset.mem_filter.mp hx).2 (hall x hn))
    have : pmfSupportCard P ≤ 1 := by
      rw [pmfSupportCard_def]; exact (Finset.card_le_card hsub).trans_eq (Finset.card_singleton x₀)
    omega
  obtain ⟨x₁, hne1, hx₁⟩ := hex
  have hP0 := ENNReal.toReal_pos (pmf_apply_ne_zero_of_unique_max hx₀) (P.apply_ne_top x₀)
  have hP1 := ENNReal.toReal_pos hx₁ (P.apply_ne_top x₁)
  have hlt := (ENNReal.toReal_lt_toReal (P.apply_ne_top x₁) (P.apply_ne_top x₀)).mpr (hx₀ x₁ hne1)
  intro heq
  have hr0 : (tiltedPMF P lam₁ x₀).toReal = (tiltedPMF P lam₂ x₀).toReal := by rw [heq]
  have hr1 : (tiltedPMF P lam₁ x₁).toReal = (tiltedPMF P lam₂ x₁).toReal := by rw [heq]
  rw [toReal_tiltedPMF_apply, toReal_tiltedPMF_apply] at hr0 hr1
  have hratio : ((P x₁).toReal / (P x₀).toReal) ^ lam₁ =
      ((P x₁).toReal / (P x₀).toReal) ^ lam₂ := by
    rw [Real.div_rpow hP1.le hP0.le, Real.div_rpow hP1.le hP0.le]
    have hdiv := congrArg₂ (· / ·) hr1 hr0
    rwa [div_div_div_cancel_right₀ (tiltPartitionPMF_pos P lam₁).ne',
      div_div_div_cancel_right₀ (tiltPartitionPMF_pos P lam₂).ne'] at hdiv
  rcases lt_or_gt_of_ne hne with h | h
  · exact (Real.rpow_lt_rpow_of_exponent_gt (div_pos hP1 hP0) ((div_lt_one hP0).mpr hlt) h).ne'
      hratio
  · exact (Real.rpow_lt_rpow_of_exponent_gt (div_pos hP1 hP0) ((div_lt_one hP0).mpr hlt) h).ne
      hratio

/-- Strict antitonicity of $\lambda \mapsto H(P^{(\lambda)})$ on $(0, \infty)$. -/
theorem strictAntiOn_pmfEntropy2_tiltedPMF_of_unique_max {P : PMF α} {x₀ : α}
    (hx₀ : ∀ x, x ≠ x₀ → P x < P x₀) (hcard : 2 ≤ pmfSupportCard P) :
    StrictAntiOn (fun lam : ℝ ↦ pmfEntropy2 (tiltedPMF P lam)) (Set.Ioi 0) := by
  intro a ha b hb hlt; have h1 : 0 < a := ha; have h2 : 0 < b := hb
  have hrhs := add_pos_of_pos_of_nonneg
    (mul_pos (one_div_pos.mpr h1) (pmfKLDiv2_pos_of_ne_of_support
      (suppLe_tiltedPMF_of_suppLe (suppLe_tiltedPMF_self P h2.ne') h1.ne')
      (tiltedPMF_ne_of_ne_of_unique_max hx₀ hcard hlt.ne')))
    (mul_nonneg (one_div_nonneg.mpr h2.le) (pmfKLDiv2_tilted_nonneg P h1.ne' h2.ne'))
  linarith [pos_of_mul_pos_right
    ((sub_inv_mul_pmfEntropy2_tiltedPMF_sub P h1.ne' h2.ne').symm ▸ hrhs)
    (sub_pos.mpr (one_div_lt_one_div_of_lt h1 hlt)).le]

/-- Strict antitonicity of $\lambda \mapsto H(P^{(\lambda)} \Vert P)$ on $(0, \infty)$. -/
theorem strictAntiOn_pmfCrossEntropy2_tiltedPMF_of_unique_max {P : PMF α} {x₀ : α}
    (hx₀ : ∀ x, x ≠ x₀ → P x < P x₀) (hcard : 2 ≤ pmfSupportCard P) :
    StrictAntiOn (fun lam : ℝ ↦ pmfCrossEntropy2 (tiltedPMF P lam) P) (Set.Ioi 0) := by
  intro a ha b hb hlt; have h1 : 0 < a := ha; have h2 : 0 < b := hb
  have hrhs := add_pos_of_pos_of_nonneg
    (pmfKLDiv2_pos_of_ne_of_support
      (suppLe_tiltedPMF_of_suppLe (suppLe_tiltedPMF_self P h2.ne') h1.ne')
      (tiltedPMF_ne_of_ne_of_unique_max hx₀ hcard hlt.ne'))
    (pmfKLDiv2_tilted_nonneg P h1.ne' h2.ne')
  linarith [pos_of_mul_pos_right
    ((sub_mul_pmfCrossEntropy2_tiltedPMF_sub P h1.ne' h2.ne').symm ▸ hrhs) (sub_pos.mpr hlt).le]

/-- The tilting partition function $\sum_x P(x)^\lambda$ is continuous on $(0, \infty)$. -/
theorem continuousOn_tiltPartitionPMF (P : PMF α) :
    ContinuousOn (fun lam : ℝ ↦ tiltPartitionPMF P lam) (Set.Ioi 0) := by
  simp_rw [tiltPartitionPMF_def]; exact continuousOn_sum_univ fun x ↦ continuousOn_rpow_toReal P x

/-- Continuity of $\lambda \mapsto H(P^{(\lambda)})$ on $(0, \infty)$ for any `P : PMF α`. -/
theorem continuousOn_pmfEntropy2_tiltedPMF (P : PMF α) :
    ContinuousOn (fun lam : ℝ ↦ pmfEntropy2 (tiltedPMF P lam)) (Set.Ioi 0) := by
  simp_rw [pmfEntropy2_eq_pmfShannonEntropyReal_div_log_two, pmfShannonEntropyReal_def,
    toReal_tiltedPMF_apply]
  exact (continuousOn_sum_univ fun x ↦ Real.continuous_negMulLog.comp_continuousOn
    ((continuousOn_rpow_toReal P x).div (continuousOn_tiltPartitionPMF P)
      fun lam _ ↦ (tiltPartitionPMF_pos P lam).ne')).div_const _

/-- Continuity of $\lambda \mapsto D(P^{(\lambda)} \Vert P)$ on $(0, \infty)$ for any `P : PMF α`.
-/
theorem continuousOn_pmfKLDiv2_tiltedPMF (P : PMF α) :
    ContinuousOn (fun lam : ℝ ↦ pmfKLDiv2 (tiltedPMF P lam) P) (Set.Ioi 0) :=
  ContinuousOn.congr ((((continuousOn_const.sub continuousOn_id).div continuousOn_id
      fun _ h ↦ (Set.mem_Ioi.mp h).ne').mul (continuousOn_pmfEntropy2_tiltedPMF P)).sub
    ((continuousOn_const.div continuousOn_id fun _ h ↦ (Set.mem_Ioi.mp h).ne').mul
      (continuousOn_logb_pos (continuousOn_tiltPartitionPMF P)
        fun lam _ ↦ (tiltPartitionPMF_pos P lam).ne')))
    fun _ hlam ↦ pmfKLDiv2_tiltedPMF_eq P (Set.mem_Ioi.mp hlam).ne'

/-- As $\lambda \to 0^+$, $\sum_x P(x)^\lambda \to |\mathrm{supp}(P)|$. -/
theorem tendsto_tiltPartitionPMF_nhdsWithin_zero (P : PMF α) :
    Tendsto (fun lam : ℝ ↦ tiltPartitionPMF P lam) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (pmfSupportCard P : ℝ)) := by
  classical
  have hsum : (pmfSupportCard P : ℝ) = ∑ x : α, if P x ≠ 0 then (1 : ℝ) else 0 := by
    rw [pmfSupportCard_def, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hsum]; simp_rw [tiltPartitionPMF_def]
  exact tendsto_sum_univ fun x ↦ tendsto_rpow_toReal_nhdsWithin_zero P x

/-- As $\lambda \to 0^+$, $H(P^{(\lambda)}) \to \log_2 |\mathrm{supp}(P)|$ for any `P : PMF α`. -/
theorem tendsto_pmfEntropy2_tiltedPMF_nhdsWithin_zero (P : PMF α) :
    Tendsto (fun lam : ℝ ↦ pmfEntropy2 (tiltedPMF P lam)) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (Real.logb 2 (pmfSupportCard P))) := by
  classical
  have hsc : (pmfSupportCard P : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (pmfSupportCard_pos P).ne'
  have hpt : ∀ x : α, Tendsto (fun lam : ℝ ↦ (tiltedPMF P lam x).toReal)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (uniformOnSupportPMF P x).toReal) := fun x ↦ by
    have hval : (uniformOnSupportPMF P x).toReal =
        (if P x ≠ 0 then (1 : ℝ) else 0) / (pmfSupportCard P : ℝ) := by
      rw [uniformOnSupportPMF_apply]; by_cases hx : P x = 0 <;> simp [hx, one_div]
    rw [hval]; simp_rw [toReal_tiltedPMF_apply]
    exact (tendsto_rpow_toReal_nhdsWithin_zero P x).div
      (tendsto_tiltPartitionPMF_nhdsWithin_zero P) hsc
  rw [← pmfEntropy2_uniformOnSupportPMF P]
  simp_rw [pmfEntropy2_eq_pmfShannonEntropyReal_div_log_two, pmfShannonEntropyReal_def]
  exact (tendsto_sum_univ fun x ↦ (Real.continuous_negMulLog.tendsto _).comp (hpt x)).div_const _

/-- Under unique maximizer $x_0$, $\lim_{\lambda \to \infty} H(P^{(\lambda)}) = 0$. -/
theorem tendsto_pmfEntropy2_tiltedPMF_atTop {P : PMF α} {x₀ : α}
    (hx₀ : ∀ x, x ≠ x₀ → P x < P x₀) :
    Tendsto (fun lam : ℝ ↦ pmfEntropy2 (tiltedPMF P lam)) atTop (nhds 0) := by
  classical
  have hPx₀ := ENNReal.toReal_pos (pmf_apply_ne_zero_of_unique_max hx₀) (P.apply_ne_top x₀)
  have hratio : ∀ y : α, Tendsto (fun lam : ℝ ↦ ((P y).toReal / (P x₀).toReal) ^ lam) atTop
      (nhds (if y = x₀ then (1 : ℝ) else 0)) := fun y ↦ by
    by_cases hy : y = x₀
    · subst hy; simp only [↓reduceIte, div_self hPx₀.ne', Real.one_rpow]; exact tendsto_const_nhds
    · simp only [hy, ↓reduceIte]
      by_cases hPy0 : P y = 0
      · exact tendsto_const_nhds.congr' (by
          filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
          rw [hPy0, ENNReal.toReal_zero, zero_div, Real.zero_rpow hlam.ne'])
      · exact tendsto_rpow_atTop_of_pos_of_lt_one
          (div_pos (ENNReal.toReal_pos hPy0 (P.apply_ne_top y)) hPx₀)
          ((div_lt_one hPx₀).mpr
            ((ENNReal.toReal_lt_toReal (P.apply_ne_top y) (P.apply_ne_top x₀)).mpr (hx₀ y hy)))
  have hsum : Tendsto (fun lam : ℝ ↦ ∑ y : α, ((P y).toReal / (P x₀).toReal) ^ lam) atTop
      (nhds 1) := by simpa using tendsto_sum_univ hratio
  have htilted : ∀ x : α, Tendsto (fun lam : ℝ ↦ (tiltedPMF P lam x).toReal) atTop
      (nhds (if x = x₀ then 1 else 0)) := fun x ↦ by
    have hfun : (fun lam : ℝ ↦ (tiltedPMF P lam x).toReal) = fun lam : ℝ ↦
        ((P x).toReal / (P x₀).toReal) ^ lam / ∑ y : α, ((P y).toReal / (P x₀).toReal) ^ lam := by
      ext lam; rw [toReal_tiltedPMF_apply, tiltPartitionPMF_def]
      simp_rw [Real.div_rpow ENNReal.toReal_nonneg hPx₀.le]
      rw [← Finset.sum_div, div_div_div_cancel_right₀ (Real.rpow_pos_of_pos hPx₀ lam).ne']
    rw [hfun, ← div_one (if x = x₀ then (1 : ℝ) else 0)]
    exact (hratio x).div hsum one_ne_zero
  simp_rw [pmfEntropy2_eq_pmfShannonEntropyReal_div_log_two, pmfShannonEntropyReal_def]
  rw [← zero_div (Real.log 2)]
  refine (tendsto_sum_univ_zero fun x ↦ ?_).div_const _
  have h0 : Real.negMulLog (if x = x₀ then 1 else 0) = 0 := by
    by_cases hx : x = x₀ <;> simp [hx, Real.negMulLog]
  simpa only [Function.comp_def, h0] using (Real.continuous_negMulLog.tendsto _).comp (htilted x)

/-- Existence and uniqueness of $\lambda_h > 0$ solving $H(P^{(\lambda_h)}) = h$. -/
theorem existsUnique_pos_pmfEntropy2_tiltedPMF_eq {P : PMF α} {x₀ : α}
    (hx₀ : ∀ x, x ≠ x₀ → P x < P x₀) {h : ℝ} (hh0 : 0 < h)
    (hh1 : h < Real.logb 2 (pmfSupportCard P)) :
    ∃! lam : ℝ, 0 < lam ∧ pmfEntropy2 (tiltedPMF P lam) = h :=
  existsUnique_pos_eq_of_strictAntiOn
    (strictAntiOn_pmfEntropy2_tiltedPMF_of_unique_max hx₀
      (two_le_pmfSupportCard_of_pos_logb (hh0.trans hh1)))
    (continuousOn_pmfEntropy2_tiltedPMF P) (tendsto_pmfEntropy2_tiltedPMF_nhdsWithin_zero P)
    (tendsto_pmfEntropy2_tiltedPMF_atTop hx₀) hh0 hh1

/-- If $\lambda > 0$ and $H(P) < H(P^{(\lambda)})$, then $\lambda < 1$. -/
theorem lt_one_of_pmfEntropy2_lt_tiltedPMF {P : PMF α} {lam : ℝ} (hlam0 : 0 < lam)
    (hlt : pmfEntropy2 P < pmfEntropy2 (tiltedPMF P lam)) : lam < 1 :=
  lt_one_of_anti (antitoneOn_pmfEntropy2_tiltedPMF P) hlam0 (by simpa [tiltedPMF_one] using hlt)

/-- If $\lambda > 0$ and $H(P^{(\lambda)}) < H(P)$, then $1 < \lambda$. -/
theorem one_lt_of_tiltedPMF_lt_pmfEntropy2 {P : PMF α} {lam : ℝ} (hlam0 : 0 < lam)
    (hlt : pmfEntropy2 (tiltedPMF P lam) < pmfEntropy2 P) : 1 < lam :=
  one_lt_of_anti (antitoneOn_pmfEntropy2_tiltedPMF P) hlam0 (by simpa [tiltedPMF_one] using hlt)

private lemma pmfEntropy2_le_sSup_guessTypeLe {Q P : PMF α} (hQP : SuppLe Q P) :
    pmfEntropy2 Q ≤ sSup (pmfEntropy2 '' {Q' : PMF α | SuppLe Q' P ∧ guessTypeLe P Q' Q}) :=
  le_csSup ⟨Real.logb 2 (Fintype.card α), by rintro _ ⟨R, _, rfl⟩; exact pmfEntropy2_le_logb_card R⟩
    ⟨Q, ⟨hQP, le_rfl⟩, rfl⟩

/-- Support-generalized type-order entropy maximization at `P`. -/
theorem sSup_pmfEntropy2_guessTypeLe_self (P : PMF α) :
    sSup (pmfEntropy2 '' {Q' : PMF α | SuppLe Q' P ∧ guessTypeLe P Q' P}) = pmfEntropy2 P := by
  refine le_antisymm (csSup_le ⟨_, P, ⟨SuppLe_refl P, le_rfl⟩, rfl⟩ ?_)
    (pmfEntropy2_le_sSup_guessTypeLe (SuppLe_refl P))
  rintro _ ⟨Q', ⟨hQ'P, hle⟩, rfl⟩
  rw [guessTypeLe_iff, pmfCrossEntropy2_eq_pmfEntropy2_add_pmfKLDiv2_of_support hQ'P,
    pmfCrossEntropy2_self] at hle; linarith [pmfKLDiv2_nonneg_of_support hQ'P]

/-- Support-generalized type-order entropy maximization at $P^{(\lambda)}$ ($\lambda > 0$). -/
theorem sSup_pmfEntropy2_guessTypeLe_tiltedPMF (P : PMF α) {lam : ℝ} (hlam : 0 < lam) :
    sSup (pmfEntropy2 '' {Q' : PMF α | SuppLe Q' P ∧ guessTypeLe P Q' (tiltedPMF P lam)}) =
      pmfEntropy2 (tiltedPMF P lam) := by
  refine le_antisymm
    (csSup_le ⟨_, tiltedPMF P lam, ⟨suppLe_tiltedPMF_self P hlam.ne', le_rfl⟩, rfl⟩ ?_)
    (pmfEntropy2_le_sSup_guessTypeLe (suppLe_tiltedPMF_self P hlam.ne'))
  rintro _ ⟨Q', ⟨hQ'P, hle⟩, rfl⟩
  linarith [pmfEntropy2_tiltedPMF_sub hQ'P hlam.ne',
    pmfKLDiv2_nonneg_of_support (suppLe_tiltedPMF_of_suppLe hQ'P hlam.ne'),
    mul_nonneg hlam.le (sub_nonneg.mpr ((guessTypeLe_iff ..).mp hle))]

private lemma pmfKLDiv2_tiltedPMF_le_of_mul_nonneg {Q P : PMF α} (hQP : SuppLe Q P) {lam : ℝ}
    (hlam : 0 < lam) (hent : 0 ≤ (1 - lam) * (pmfEntropy2 Q - pmfEntropy2 (tiltedPMF P lam))) :
    pmfKLDiv2 (tiltedPMF P lam) P ≤ pmfKLDiv2 Q P := by
  have hid := mul_pmfKLDiv2_sub_tiltedPMF hQP hlam.ne'
  have hkl := pmfKLDiv2_nonneg_of_support (suppLe_tiltedPMF_of_suppLe hQP hlam.ne')
  linarith [nonneg_of_mul_nonneg_right (hid.symm ▸ add_nonneg hkl hent) hlam]

/-- Support-generalized equality-constrained KL minimality of $P^{(\lambda)}$. -/
theorem pmfKLDiv2_tiltedPMF_le_of_pmfEntropy2_eq {Q P : PMF α} (hQP : SuppLe Q P)
    {lam h : ℝ} (hlam : 0 < lam) (hh : pmfEntropy2 (tiltedPMF P lam) = h)
    (hQ : pmfEntropy2 Q = h) : pmfKLDiv2 (tiltedPMF P lam) P ≤ pmfKLDiv2 Q P :=
  pmfKLDiv2_tiltedPMF_le_of_mul_nonneg hQP hlam (by rw [hh, hQ]; linarith)

/-- Support-generalized upper-tail KL minimality of $P^{(\lambda)}$. -/
theorem pmfKLDiv2_tiltedPMF_le_of_le_pmfEntropy2 {Q P : PMF α} (hQP : SuppLe Q P)
    {lam h : ℝ} (hlam : 0 < lam) (hh : pmfEntropy2 (tiltedPMF P lam) = h)
    (hgt : pmfEntropy2 P < h) (hQ : h ≤ pmfEntropy2 Q) :
    pmfKLDiv2 (tiltedPMF P lam) P ≤ pmfKLDiv2 Q P :=
  pmfKLDiv2_tiltedPMF_le_of_mul_nonneg hQP hlam
    (mul_nonneg (sub_nonneg.mpr (lt_one_of_pmfEntropy2_lt_tiltedPMF hlam (hh.symm ▸ hgt)).le)
      (sub_nonneg.mpr (hh.symm ▸ hQ)))

/-- Support-generalized lower-tail KL minimality of $P^{(\lambda)}$. -/
theorem pmfKLDiv2_tiltedPMF_le_of_pmfEntropy2_le {Q P : PMF α} (hQP : SuppLe Q P)
    {lam h : ℝ} (hlam : 0 < lam) (hh : pmfEntropy2 (tiltedPMF P lam) = h)
    (hlt : h < pmfEntropy2 P) (hQ : pmfEntropy2 Q ≤ h) :
    pmfKLDiv2 (tiltedPMF P lam) P ≤ pmfKLDiv2 Q P :=
  pmfKLDiv2_tiltedPMF_le_of_mul_nonneg hQP hlam
    (mul_nonneg_of_nonpos_of_nonpos
      (sub_nonpos.mpr (one_lt_of_tiltedPMF_lt_pmfEntropy2 hlam (hh.symm ▸ hlt)).le)
      (sub_nonpos.mpr (hh.symm ▸ hQ)))

/-- **Proposition 1 (Upper tail)**: evaluation of $e_X^{>}(h)$. -/
theorem uncondGuessworkExpGt_eq (P : PMF α) {lam h : ℝ} (hlam : 0 < lam)
    (hh : pmfEntropy2 (tiltedPMF P lam) = h) :
    uncondGuessworkExpGt P h = if pmfEntropy2 P < h then pmfKLDiv2 (tiltedPMF P lam) P else 0 := by
  rw [uncondGuessworkExpGt_def]
  refine sInf_exp_eq_ite (pmfKLDiv2_self P) (fun _ ↦ pmfKLDiv2_nonneg_of_support) (SuppLe_refl P)
    (suppLe_tiltedPMF_self P hlam.ne')
    (fun hle ↦ by rw [sSup_pmfEntropy2_guessTypeLe_self]; exact not_lt.mp hle)
    (fun _ ↦ by rw [sSup_pmfEntropy2_guessTypeLe_tiltedPMF P hlam, hh])
    fun hgt Q hQP hQ ↦ ?_
  have hlam1 := lt_one_of_pmfEntropy2_lt_tiltedPMF hlam (hh.symm ▸ hgt)
  have hsup : sSup (pmfEntropy2 '' {Q' : PMF α | SuppLe Q' P ∧ guessTypeLe P Q' Q}) ≤
      h + lam * (pmfCrossEntropy2 Q P - pmfCrossEntropy2 (tiltedPMF P lam) P) := by
    refine csSup_le ⟨_, Q, ⟨hQP, le_rfl⟩, rfl⟩ ?_
    rintro _ ⟨Q', ⟨hQ'P, hle⟩, rfl⟩
    linarith [pmfEntropy2_tiltedPMF_sub hQ'P hlam.ne',
      pmfKLDiv2_nonneg_of_support (suppLe_tiltedPMF_of_suppLe hQ'P hlam.ne'),
      mul_le_mul_of_nonneg_left
        (sub_le_sub_right ((guessTypeLe_iff ..).mp hle) (pmfCrossEntropy2 (tiltedPMF P lam) P))
        hlam.le]
  have hcross_nn : 0 ≤ pmfCrossEntropy2 Q P - pmfCrossEntropy2 (tiltedPMF P lam) P :=
    nonneg_of_mul_nonneg_right (by linarith) hlam
  have hidQ := pmfEntropy2_tiltedPMF_sub hQP hlam.ne'
  rw [pmfCrossEntropy2_eq_pmfEntropy2_add_pmfKLDiv2_of_support hQP,
    pmfCrossEntropy2_eq_pmfEntropy2_add_pmfKLDiv2_of_support
      (suppLe_tiltedPMF_self P hlam.ne')] at hidQ hcross_nn
  have hklQ := pmfKLDiv2_nonneg_of_support (suppLe_tiltedPMF_of_suppLe hQP hlam.ne')
  nlinarith

/-- Equivalence of the upper-tail type-ordered and relaxed unconditional exponents. -/
theorem uncondGuessworkExpGt_eq_uncondRelaxedExpGt (P : PMF α) {lam h : ℝ} (hlam : 0 < lam)
    (hh : pmfEntropy2 (tiltedPMF P lam) = h) :
    uncondGuessworkExpGt P h = uncondRelaxedExpGt P h := by
  rw [uncondGuessworkExpGt_eq P hlam hh, uncondRelaxedExpGt_def]; symm
  exact sInf_exp_eq_ite (pmfKLDiv2_self P) (fun _ ↦ pmfKLDiv2_nonneg_of_support) (SuppLe_refl P)
    (suppLe_tiltedPMF_self P hlam.ne') not_lt.mp (fun _ ↦ hh.ge)
    fun hgt _ hQP hQ ↦ pmfKLDiv2_tiltedPMF_le_of_le_pmfEntropy2 hQP hlam hh hgt hQ

/-- **Proposition 1 (Lower tail)**: evaluation of $e_X^{<}(h)$. -/
theorem uncondGuessworkExpLt_eq (P : PMF α) {lam h : ℝ} (hlam : 0 < lam)
    (hh : pmfEntropy2 (tiltedPMF P lam) = h) :
    uncondGuessworkExpLt P h = if h < pmfEntropy2 P then pmfKLDiv2 (tiltedPMF P lam) P else 0 := by
  rw [uncondGuessworkExpLt_def]
  exact sInf_exp_eq_ite (pmfKLDiv2_self P) (fun _ ↦ pmfKLDiv2_nonneg_of_support) (SuppLe_refl P)
    (suppLe_tiltedPMF_self P hlam.ne')
    (fun hle ↦ by rw [sSup_pmfEntropy2_guessTypeLe_self]; exact not_lt.mp hle)
    (fun _ ↦ by rw [sSup_pmfEntropy2_guessTypeLe_tiltedPMF P hlam, hh])
    fun hlt _ hQP hQ ↦ pmfKLDiv2_tiltedPMF_le_of_pmfEntropy2_le hQP hlam hh hlt
      ((pmfEntropy2_le_sSup_guessTypeLe hQP).trans hQ)

/-- Equivalence of the lower-tail type-ordered and relaxed unconditional exponents. -/
theorem uncondGuessworkExpLt_eq_uncondRelaxedExpLt (P : PMF α) {lam h : ℝ} (hlam : 0 < lam)
    (hh : pmfEntropy2 (tiltedPMF P lam) = h) :
    uncondGuessworkExpLt P h = uncondRelaxedExpLt P h := by
  rw [uncondGuessworkExpLt_eq P hlam hh, uncondRelaxedExpLt_def]; symm
  exact sInf_exp_eq_ite (pmfKLDiv2_self P) (fun _ ↦ pmfKLDiv2_nonneg_of_support) (SuppLe_refl P)
    (suppLe_tiltedPMF_self P hlam.ne') not_lt.mp (fun _ ↦ hh.le)
    fun hlt _ hQP hQ ↦ pmfKLDiv2_tiltedPMF_le_of_pmfEntropy2_le hQP hlam hh hlt hQ

/-- Single-letter Arikan–Markov upper-bound exponent (Remark 1). -/
def arikanMarkovExp (P : PMF α) (h ρ : ℝ) : ℝ :=
  h * ρ - (1 + ρ) * Real.logb 2 (∑ x : α, (P x).toReal ^ (1 / (1 + ρ)))
/-- Definitional unfolding of `arikanMarkovExp`. -/
lemma arikanMarkovExp_def (P : PMF α) (h ρ : ℝ) : arikanMarkovExp P h ρ =
    h * ρ - (1 + ρ) * Real.logb 2 (∑ x : α, (P x).toReal ^ (1 / (1 + ρ))) := by rfl

/-- **Remark 1**: `arikanMarkovExp` at $\rho = 1/\lambda - 1$ recovers $D(P^{(\lambda)} \Vert P)$.
-/
theorem arikanMarkovExp_eq_pmfKLDiv2_tiltedPMF (P : PMF α) {lam h : ℝ} (hlam : 0 < lam)
    (hh : pmfEntropy2 (tiltedPMF P lam) = h) :
    arikanMarkovExp P h (1 / lam - 1) = pmfKLDiv2 (tiltedPMF P lam) P := by
  have h1 : 1 + (1 / lam - 1) = 1 / lam := by ring
  have h2 : 1 / (1 + (1 / lam - 1)) = lam := by rw [h1, one_div_one_div]
  have h3 : (1 - lam) / lam = 1 / lam - 1 := by field_simp [hlam.ne']
  rw [arikanMarkovExp_def, ← tiltPartitionPMF_def, h2, h1, pmfKLDiv2_tiltedPMF_eq P hlam.ne', hh,
    h3, mul_comm h]

/-- **Remark 1**: `arikanMarkovExp P h ρ ≤ D(P^{(λ)} ‖ P)` for all $\rho > 0$. -/
theorem arikanMarkovExp_le_pmfKLDiv2_tiltedPMF (P : PMF α) {lam h ρ : ℝ} (hlam : 0 < lam)
    (hh : pmfEntropy2 (tiltedPMF P lam) = h) (hρ : 0 < ρ) :
    arikanMarkovExp P h ρ ≤ pmfKLDiv2 (tiltedPMF P lam) P := by
  let μ : ℝ := 1 / (1 + ρ)
  have h1ρ : 0 < 1 + ρ := by linarith
  have hμ : 0 < μ := one_div_pos.mpr h1ρ
  have h1μ : 1 / μ = 1 + ρ := one_div_one_div (1 + ρ)
  have hρμ : (1 - μ) / μ = ρ := by dsimp [μ]; field_simp [h1ρ.ne']; ring
  have hkl_μ := pmfKLDiv2_tiltedPMF_eq P hμ.ne'; rw [hρμ, h1μ] at hkl_μ
  have hpyth := mul_pmfKLDiv2_sub_tiltedPMF (suppLe_tiltedPMF_self P hlam.ne') hμ.ne'
  rw [hh] at hpyth
  have hdiv : pmfKLDiv2 (tiltedPMF P lam) P - pmfKLDiv2 (tiltedPMF P μ) P =
      (1 + ρ) * pmfKLDiv2 (tiltedPMF P lam) (tiltedPMF P μ) +
        ρ * (h - pmfEntropy2 (tiltedPMF P μ)) := by
    rw [← mul_div_cancel_left₀ (pmfKLDiv2 (tiltedPMF P lam) P - pmfKLDiv2 (tiltedPMF P μ) P) hμ.ne',
      hpyth, ← h1μ, ← hρμ]; ring
  have hkl_nn := mul_nonneg h1ρ.le (pmfKLDiv2_tilted_nonneg P hlam.ne' hμ.ne')
  rw [arikanMarkovExp_def, ← tiltPartitionPMF_def]
  change h * ρ - (1 + ρ) * Real.logb 2 (tiltPartitionPMF P μ) ≤ pmfKLDiv2 (tiltedPMF P lam) P
  linarith

end UnconditionalTiltedCalculus


end Papers.arxiv_2608_17949
