module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qiantan Hong, Rupanshu Soi, Yihong Zhang,
   Alex Aiken, "Rewrite System Showdown: Stochastic Search vs. EqSat", arXiv:2605.19005,
   https://arxiv.org/abs/2605.19005. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import CslibFrontier.Probability.MarkovChain.Basic
public import Papers.arxiv_2605_19005.Defs

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.ENNReal.BigOperators
import Mathlib.Basic.ENNReal.Real
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Stochastic Search: Boltzmann Kernel and Algorithm 1 Invariants

Formalization of Section 2 and Algorithm 1 (`alg:stochastic-search`, `main.tex:193-241`) of
Hong, Soi, Zhang, and Aiken, *Rewrite System Showdown: Stochastic Search vs. EqSat*
(`arXiv:2605.19005`).

## Main results

- `boltzmannPMF_apply_eq_exp_div`: cancellation of the current-state cost `C t`, showing the
  proposal probability equals `exp(-(β / 2) * C t') / ∑ u ∈ P t, exp(-(β / 2) * C u)`.
- `boltzmannPMF_zero_eq_uniformOfFinset`: at `β = 0` (soft-restart exploration phase,
  Algorithm 1 lines 4–5), `boltzmannPMF` is the exact uniform distribution on `P t`.
- `boltzmannPMF_eq_uniformOfFinset_of_const_cost`: when `C` is constant on `P t`, `boltzmannPMF`
  is uniform on `P t` for every inverse temperature `β : ℝ`.
- `boltzmannPMF_lt_of_cost_lt`: when `0 < β` (exploitation phase, Algorithm 1 lines 6–7),
  lower-cost proposals receive strictly higher probability.
- `boltzmannChain_isReversible` and `boltzmannChain_isStationary`: on a finite symmetric proposal
  graph, the Boltzmann Markov chain satisfies detailed balance and stationarity with respect to
  `boltzmannStationaryPMF`.
- `threadTrace_best_le_visited`, `threadTrace_refines`, `parallelBest_refines_of_traces`, and
  `threadTrace_length_le_of_natCost`: soundness, best-so-far monotonicity, and the exact
  `(C t₀ + 1) * nHard` hard-restart termination bound for Algorithm 1.
-/

public section

namespace Papers.arxiv_2605_19005

open scoped ENNReal BigOperators

/-! ### Boltzmann proposal distribution properties (§2 `main.tex:198-199`) -/

/-- Factoring out `exp((β / 2) * C t)` from `boltzmannWeight C β t t'`. -/
private lemma boltzmannWeight_factor {α : Type*} (C : α → ℝ) (β : ℝ) (t t' : α) :
    boltzmannWeight C β t t' = Real.exp ((β / 2) * C t) * Real.exp (-(β / 2) * C t') := by
  rw [boltzmannWeight_eq, ← Real.exp_add]
  congr 1
  ring

/-- Cancellation of `C t` in the normalized Boltzmann transition probability: for `t' ∈ P t`,
`boltzmannPMF P hP C β t t'` equals `exp(-(β / 2) * C t') / ∑ u ∈ P t, exp(-(β / 2) * C u)`. -/
public theorem boltzmannPMF_apply_eq_exp_div {α : Type*} [DecidableEq α] {P : α → Finset α}
    (hP : ∀ x, (P x).Nonempty) (C : α → ℝ) (β : ℝ) {t t' : α} (ht' : t' ∈ P t) :
    boltzmannPMF P hP C β t t' =
      ENNReal.ofReal
        (Real.exp (-(β / 2) * C t') / ∑ u ∈ P t, Real.exp (-(β / 2) * C u)) := by
  rw [boltzmannPMF_apply_of_mem hP C β ht']
  congr 1
  rw [boltzmannPartition_eq]
  have hpart :
      ∑ u ∈ P t, boltzmannWeight C β t u =
        Real.exp ((β / 2) * C t) * ∑ u ∈ P t, Real.exp (-(β / 2) * C u) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun u _ ↦ boltzmannWeight_factor C β t u
  rw [hpart, boltzmannWeight_factor C β t t',
    mul_div_mul_left _ _ (Real.exp_pos _).ne']

/-- Every candidate `t' ∈ P t` has strictly positive transition probability under `boltzmannPMF`. -/
public theorem boltzmannPMF_pos_of_mem {α : Type*} [DecidableEq α] {P : α → Finset α}
    (hP : ∀ x, (P x).Nonempty) (C : α → ℝ) (β : ℝ) {t t' : α} (ht' : t' ∈ P t) :
    0 < boltzmannPMF P hP C β t t' := by
  rw [boltzmannPMF_apply_of_mem hP C β ht']
  exact ENNReal.ofReal_pos.mpr
    (div_pos (boltzmannWeight_pos C β t t') (boltzmannPartition_pos hP C β t))

/-- The support of `boltzmannPMF P hP C β t` is exactly the proposal set `P t`. -/
public theorem support_boltzmannPMF {α : Type*} [DecidableEq α] {P : α → Finset α}
    (hP : ∀ x, (P x).Nonempty) (C : α → ℝ) (β : ℝ) (t : α) :
    (boltzmannPMF P hP C β t).support = (P t : Set α) := by
  ext t'
  rw [PMF.mem_support_iff, Finset.mem_coe]
  by_cases ht' : t' ∈ P t
  · simp [ht', (boltzmannPMF_pos_of_mem hP C β ht').ne']
  · simp [ht', boltzmannPMF_apply_of_notMem hP C β ht']

/-- **Exploration phase (`β = 0`, Algorithm 1 lines 4–5)**: when the inverse temperature is `0`,
`boltzmannPMF` reduces to the exact uniform distribution `Cslib.Probability.PMF.uniformOfFinset`
on `P t`. -/
public theorem boltzmannPMF_zero_eq_uniformOfFinset {α : Type*} [DecidableEq α] {P : α → Finset α}
    (hP : ∀ x, (P x).Nonempty) (C : α → ℝ) (t : α) :
    boltzmannPMF P hP C 0 t = Cslib.Probability.PMF.uniformOfFinset (P t) (hP t) := by
  ext t'
  rw [Cslib.Probability.PMF.uniformOfFinset_apply]
  by_cases ht' : t' ∈ P t
  · rw [boltzmannPMF_apply_eq_exp_div hP C 0 ht']
    have hcard_pos : (0 : ℝ) < (P t).card := Nat.cast_pos.mpr (hP t).card_pos
    simp only [ht', ↓reduceIte, neg_zero, zero_div, zero_mul, Real.exp_zero, Finset.sum_const,
      nsmul_eq_mul, mul_one, one_div]
    rw [ENNReal.ofReal_inv_of_pos hcard_pos, ENNReal.ofReal_natCast]
  · simp [ht', boltzmannPMF_apply_of_notMem hP C 0 ht']

/-- **Flat-cost invariance**: if all proposals in `P t` have equal cost `c`, then for *every*
inverse temperature `β : ℝ`, `boltzmannPMF` is uniform on `P t`. -/
public theorem boltzmannPMF_eq_uniformOfFinset_of_const_cost {α : Type*} [DecidableEq α]
    {P : α → Finset α} (hP : ∀ x, (P x).Nonempty) (C : α → ℝ) (β : ℝ) {t : α} {c : ℝ}
    (hconst : ∀ u ∈ P t, C u = c) :
    boltzmannPMF P hP C β t = Cslib.Probability.PMF.uniformOfFinset (P t) (hP t) := by
  ext t'
  rw [Cslib.Probability.PMF.uniformOfFinset_apply]
  by_cases ht' : t' ∈ P t
  · rw [boltzmannPMF_apply_eq_exp_div hP C β ht']
    simp only [ht', ↓reduceIte]
    have hsum :
        ∑ u ∈ P t, Real.exp (-(β / 2) * C u) =
          ((P t).card : ℝ) * Real.exp (-(β / 2) * c) := by
      calc
        ∑ u ∈ P t, Real.exp (-(β / 2) * C u)
            = ∑ _u ∈ P t, Real.exp (-(β / 2) * c) :=
          Finset.sum_congr rfl fun u hu ↦ by rw [hconst u hu]
        _ = ((P t).card : ℝ) * Real.exp (-(β / 2) * c) := by
          rw [Finset.sum_const, nsmul_eq_mul]
    rw [hconst t' ht', hsum]
    have hexp_ne : Real.exp (-(β / 2) * c) ≠ 0 := (Real.exp_pos _).ne'
    have hdiv :
        Real.exp (-(β / 2) * c) / (((P t).card : ℝ) * Real.exp (-(β / 2) * c)) =
          ((P t).card : ℝ)⁻¹ := by
      field_simp [hexp_ne]
    rw [hdiv, ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr (hP t).card_pos), ENNReal.ofReal_natCast]
  · simp [ht', boltzmannPMF_apply_of_notMem hP C β ht']

/-- **Exploitation monotonicity (`β > 0`, Algorithm 1 lines 6–7)**: at positive inverse
temperature, strictly lower-cost candidate proposals receive strictly higher probability. -/
public theorem boltzmannPMF_lt_of_cost_lt {α : Type*} [DecidableEq α] {P : α → Finset α}
    (hP : ∀ x, (P x).Nonempty) (C : α → ℝ) {β : ℝ} (hβ : 0 < β) {t t₁ t₂ : α}
    (ht₁ : t₁ ∈ P t) (ht₂ : t₂ ∈ P t) (hcost : C t₁ < C t₂) :
    boltzmannPMF P hP C β t t₂ < boltzmannPMF P hP C β t t₁ := by
  rw [boltzmannPMF_apply_eq_exp_div hP C β ht₁, boltzmannPMF_apply_eq_exp_div hP C β ht₂]
  have hZpos : 0 < ∑ u ∈ P t, Real.exp (-(β / 2) * C u) :=
    Finset.sum_pos (fun u _ ↦ Real.exp_pos _) (hP t)
  have hlt : Real.exp (-(β / 2) * C t₂) < Real.exp (-(β / 2) * C t₁) := by
    apply Real.exp_lt_exp.mpr
    nlinarith
  have hdiv_lt :
      Real.exp (-(β / 2) * C t₂) / (∑ u ∈ P t, Real.exp (-(β / 2) * C u)) <
        Real.exp (-(β / 2) * C t₁) / (∑ u ∈ P t, Real.exp (-(β / 2) * C u)) :=
    div_lt_div_of_pos_right hlt hZpos
  exact (ENNReal.ofReal_lt_ofReal_iff (div_pos (Real.exp_pos _) hZpos)).mpr hdiv_lt

/-! ### Detailed balance and stationary distribution on symmetric proposal graphs -/

/-- Unnormalized stationary weight `exp(-(β / 2) * C x) * ∑ u ∈ P x, exp(-(β / 2) * C u)`
for the Boltzmann Markov chain on a symmetric proposal graph. -/
public noncomputable def boltzmannStationaryWeight {α : Type*} (P : α → Finset α)
    (C : α → ℝ) (β : ℝ) (x : α) : ℝ :=
  Real.exp (-(β / 2) * C x) * ∑ u ∈ P x, Real.exp (-(β / 2) * C u)

/-- Positivity of `boltzmannStationaryWeight` when `P x` is nonempty. -/
public theorem boltzmannStationaryWeight_pos {α : Type*} {P : α → Finset α}
    (hP : ∀ x, (P x).Nonempty) (C : α → ℝ) (β : ℝ) (x : α) :
    0 < boltzmannStationaryWeight P C β x := by
  exact mul_pos (Real.exp_pos _) (Finset.sum_pos (fun u _ ↦ Real.exp_pos _) (hP x))

/-- Explicit stationary `PMF` for `boltzmannChain P hP C β` on a finite nonempty state space
with symmetric proposals. -/
public noncomputable def boltzmannStationaryPMF {α : Type*} [Fintype α] [Nonempty α]
    (P : α → Finset α) (hP : ∀ x, (P x).Nonempty) (C : α → ℝ) (β : ℝ) : PMF α :=
  PMF.ofFintype
    (fun x ↦ ENNReal.ofReal
      (boltzmannStationaryWeight P C β x / ∑ y : α, boltzmannStationaryWeight P C β y))
    (by
      have htot_pos : 0 < ∑ y : α, boltzmannStationaryWeight P C β y :=
        Finset.sum_pos (fun y _ ↦ boltzmannStationaryWeight_pos hP C β y) Finset.univ_nonempty
      rw [← ENNReal.ofReal_sum_of_nonneg
        (fun x _ ↦ div_nonneg (boltzmannStationaryWeight_pos hP C β x).le htot_pos.le)]
      rw [← Finset.sum_div, div_self htot_pos.ne', ENNReal.ofReal_one])

/-- Pointwise formula for `boltzmannStationaryPMF`. -/
public theorem boltzmannStationaryPMF_apply {α : Type*} [Fintype α] [Nonempty α]
    {P : α → Finset α} (hP : ∀ x, (P x).Nonempty) (C : α → ℝ) (β : ℝ) (x : α) :
    boltzmannStationaryPMF P hP C β x =
      ENNReal.ofReal
        (boltzmannStationaryWeight P C β x / ∑ y : α, boltzmannStationaryWeight P C β y) := by
  simp [boltzmannStationaryPMF]

/-- **Detailed balance (`Cslib.Probability.MarkovChain.IsReversible`)**: whenever the finite
proposal relation is symmetric (`y ∈ P x ↔ x ∈ P y`), the Boltzmann Markov chain is reversible
with respect to `boltzmannStationaryPMF P hP C β`. -/
public theorem boltzmannChain_isReversible {α : Type*} [Fintype α] [Nonempty α] [DecidableEq α]
    {P : α → Finset α} (hP : ∀ x, (P x).Nonempty)
    (hsym : ∀ x y, y ∈ P x ↔ x ∈ P y) (C : α → ℝ) (β : ℝ) :
    (boltzmannChain P hP C β).IsReversible (boltzmannStationaryPMF P hP C β) := by
  intro x y
  rw [boltzmannChain_apply, boltzmannChain_apply,
    boltzmannStationaryPMF_apply, boltzmannStationaryPMF_apply]
  by_cases hxy : y ∈ P x
  · have hyx : x ∈ P y := (hsym x y).mp hxy
    rw [boltzmannPMF_apply_eq_exp_div hP C β hxy, boltzmannPMF_apply_eq_exp_div hP C β hyx]
    have htot_pos : 0 < ∑ z : α, boltzmannStationaryWeight P C β z :=
      Finset.sum_pos (fun z _ ↦ boltzmannStationaryWeight_pos hP C β z) Finset.univ_nonempty
    have hZx : 0 < ∑ u ∈ P x, Real.exp (-(β / 2) * C u) :=
      Finset.sum_pos (fun u _ ↦ Real.exp_pos _) (hP x)
    have hZy : 0 < ∑ u ∈ P y, Real.exp (-(β / 2) * C u) :=
      Finset.sum_pos (fun u _ ↦ Real.exp_pos _) (hP y)
    rw [← ENNReal.ofReal_mul (div_nonneg (boltzmannStationaryWeight_pos hP C β x).le htot_pos.le),
      ← ENNReal.ofReal_mul (div_nonneg (boltzmannStationaryWeight_pos hP C β y).le htot_pos.le)]
    congr 1
    set Ztot := ∑ z : α, boltzmannStationaryWeight P C β z
    set ex := Real.exp (-(β / 2) * C x)
    set ey := Real.exp (-(β / 2) * C y)
    set Zx := ∑ u ∈ P x, Real.exp (-(β / 2) * C u)
    set Zy := ∑ u ∈ P y, Real.exp (-(β / 2) * C u)
    have hwx : boltzmannStationaryWeight P C β x = ex * Zx := rfl
    have hwy : boltzmannStationaryWeight P C β y = ey * Zy := rfl
    rw [hwx, hwy]
    calc
      ex * Zx / Ztot * (ey / Zx) = ex * ey / Ztot * (Zx / Zx) := by ring
      _ = ex * ey / Ztot := by rw [div_self hZx.ne', mul_one]
      _ = ey * ex / Ztot * (Zy / Zy) := by rw [div_self hZy.ne', mul_one, mul_comm ex ey]
      _ = ey * Zy / Ztot * (ex / Zy) := by ring
  · have hyx : x ∉ P y := fun h ↦ hxy ((hsym x y).mpr h)
    rw [boltzmannPMF_apply_of_notMem hP C β hxy, boltzmannPMF_apply_of_notMem hP C β hyx,
      mul_zero, mul_zero]

/-- **Stationarity (`Cslib.Probability.MarkovChain.IsStationary`)**: on any finite symmetric
proposal graph, `boltzmannStationaryPMF P hP C β` is stationary for `boltzmannChain P hP C β`. -/
public theorem boltzmannChain_isStationary {α : Type*} [Fintype α] [Nonempty α] [DecidableEq α]
    {P : α → Finset α} (hP : ∀ x, (P x).Nonempty)
    (hsym : ∀ x y, y ∈ P x ↔ x ∈ P y) (C : α → ℝ) (β : ℝ) :
    (boltzmannChain P hP C β).IsStationary (boltzmannStationaryPMF P hP C β) :=
  (boltzmannChain_isReversible hP hsym C β).isStationary

/-- At `β = 0` (high-temperature / exploration limit), `boltzmannStationaryPMF` is proportional to
the proposal degree `|(P x)|`. -/
public theorem boltzmannStationaryPMF_zero {α : Type*} [Fintype α] [Nonempty α]
    {P : α → Finset α} (hP : ∀ x, (P x).Nonempty) (C : α → ℝ) (x : α) :
    boltzmannStationaryPMF P hP C 0 x =
      ENNReal.ofReal (((P x).card : ℝ) / ∑ y : α, ((P y).card : ℝ)) := by
  rw [boltzmannStationaryPMF_apply]
  congr 1
  simp [boltzmannStationaryWeight]

/-! ### Algorithm 1 (`alg:stochastic-search`, `main.tex:217-241`) invariants and termination -/

/-- Soft-restart schedule periodicity: `tempSchedule` has period `nSoft` (`main.tex:224-228`). -/
public theorem tempSchedule_periodic (β : ℝ) {nSoft : ℕ} (exploreSteps n : ℕ) :
    tempSchedule β nSoft exploreSteps (n + nSoft) = tempSchedule β nSoft exploreSteps n := by
  by_cases h : n % nSoft < exploreSteps
  · have h' : (n + nSoft) % nSoft < exploreSteps := by rwa [Nat.add_mod_right]
    rw [tempSchedule_of_lt h', tempSchedule_of_lt h]
  · have hle : exploreSteps ≤ n % nSoft := not_lt.mp h
    have hle' : exploreSteps ≤ (n + nSoft) % nSoft := by rwa [Nat.add_mod_right]
    rw [tempSchedule_of_le hle', tempSchedule_of_le hle]

/-- A single `ThreadStep` never increases the best cost and keeps `C s'.best ≤ C s'.current`. -/
public theorem threadStep_best_cost_le {α : Type*} {P : α → Finset α} {C : α → ℝ} {nHard : ℕ}
    {s s' : ThreadState α} (h : ThreadStep P C nHard s s') :
    C s'.best ≤ C s.best ∧ C s'.best ≤ C s'.current := by
  rw [threadStep_iff] at h
  rcases h with ⟨_, t', _, rfl⟩
  by_cases hlt : C t' < C s.best
  · rw [ThreadState.advance_of_lt hlt]
    exact ⟨hlt.le, le_rfl⟩
  · have hle : C s.best ≤ C t' := not_lt.mp hlt
    rw [ThreadState.advance_of_le hle]
    exact ⟨le_rfl, hle⟩

/-- Auxiliary chain invariant propagation along a `List.IsChain (ThreadStep P C nHard)`. -/
private lemma isChain_threadStep_invariant {α : Type*} {P : α → Finset α} {C : α → ℝ}
    {nHard : ℕ} {I : ThreadState α → Prop}
    (hstep : ∀ s s', I s → ThreadStep P C nHard s s' → I s') :
    ∀ {tr : List (ThreadState α)} {s₀ : ThreadState α},
      (s₀ :: tr).IsChain (ThreadStep P C nHard) → I s₀ → ∀ s ∈ s₀ :: tr, I s := by
  intro tr
  induction tr with
  | nil =>
    intro s₀ _ hI s hs
    simp only [List.mem_singleton] at hs
    exact hs ▸ hI
  | cons s₁ rest ih =>
    intro s₀ hch hI s hs
    rw [List.isChain_cons_cons] at hch
    rcases List.mem_cons.mp hs with rfl | hs'
    · exact hI
    · exact ih hch.2 (hstep s₀ s₁ hI hch.1) s hs'

/-- Every state visited along an Algorithm 1 execution trace satisfies:
1. `C s.best ≤ C t₀` (never worse than initial term),
2. `C s.best ≤ C s.current`,
3. `Refines (fun a b ↦ b ∈ P a) t₀ s.current` (current term is directed-reachable from `t₀`),
4. `Refines (fun a b ↦ b ∈ P a) t₀ s.best` (best term is directed-reachable from `t₀`). -/
public theorem threadTrace_invariants {α : Type*} {P : α → Finset α} {C : α → ℝ} {nHard : ℕ}
    {t₀ : α} {tr : List (ThreadState α)} (htr : ThreadTrace P C nHard t₀ tr) :
    ∀ s ∈ tr,
      C s.best ≤ C t₀ ∧ C s.best ≤ C s.current ∧
      Refines (fun a b ↦ b ∈ P a) t₀ s.current ∧ Refines (fun a b ↦ b ∈ P a) t₀ s.best := by
  cases tr with
  | nil => exact False.elim ((not_threadTrace_nil P C nHard t₀) htr)
  | cons s₀ rest =>
    rw [threadTrace_cons_iff] at htr
    rcases htr with ⟨rfl, hch⟩
    refine isChain_threadStep_invariant (fun s s' hI hst ↦ ?_) hch ?_
    · rcases hI with ⟨hbest0, _, href_cur, href_best⟩
      have hcost := threadStep_best_cost_le hst
      rw [threadStep_iff] at hst
      rcases hst with ⟨_, t', ht', rfl⟩
      have hcur : Refines (fun a b ↦ b ∈ P a) t₀ (s.advance C t').current := by
        rw [ThreadState.advance_current]
        exact refines_trans href_cur (refines_single ht')
      have hbest : Refines (fun a b ↦ b ∈ P a) t₀ (s.advance C t').best := by
        by_cases hlt : C t' < C s.best
        · rw [ThreadState.advance_of_lt hlt]
          exact refines_trans href_cur (refines_single ht')
        · rw [ThreadState.advance_of_le (not_lt.mp hlt)]
          exact href_best
      exact ⟨hcost.1.trans hbest0, hcost.2, hcur, hbest⟩
    · simp only [ThreadState.init_best, ThreadState.init_current]
      exact ⟨le_rfl, le_rfl, refines_refl _ t₀, refines_refl _ t₀⟩

/-- Monotonicity of `best` cost along any suffix of a `ThreadStep` chain: the final state's best
term has cost less than or equal to every visited state's current term. -/
public theorem threadTrace_best_le_visited {α : Type*} {P : α → Finset α} {C : α → ℝ}
    {nHard : ℕ} {t₀ : α} {tr : List (ThreadState α)} (htr : ThreadTrace P C nHard t₀ tr)
    (hne : tr ≠ []) :
    ∀ s ∈ tr, C (tr.getLast hne).best ≤ C s.current := by
  have hmono : ∀ (l : List (ThreadState α)) (hl : l ≠ []),
      l.IsChain (ThreadStep P C nHard) →
      ∀ s ∈ l, C (l.getLast hl).best ≤ C s.best := by
    intro l
    induction l with
    | nil => intro hl; exact (hl rfl).elim
    | cons a rest ih =>
      intro _ hch s hs
      cases rest with
      | nil =>
        simp only [List.mem_singleton] at hs
        subst hs
        exact le_rfl
      | cons b rest' =>
        rw [List.isChain_cons_cons] at hch
        have hlast : (a :: b :: rest').getLast (List.cons_ne_nil _ _) =
            (b :: rest').getLast (List.cons_ne_nil _ _) :=
          List.getLast_cons (List.cons_ne_nil _ _)
        rw [hlast]
        rcases List.mem_cons.mp hs with rfl | hs'
        · exact (ih (List.cons_ne_nil _ _) hch.2 b (List.mem_cons_self ..)).trans
            (threadStep_best_cost_le hch.1).1
        · exact ih (List.cons_ne_nil _ _) hch.2 s hs'
  cases tr with
  | nil => exact (hne rfl).elim
  | cons s₀ rest =>
    have hinv := threadTrace_invariants htr
    rw [threadTrace_cons_iff] at htr
    intro s hs
    exact (hmono (s₀ :: rest) hne htr.2 s hs).trans (hinv s hs).2.1

/-- **Parallel Algorithm 1 Soundness (`main.tex:221, 239`)**: given `B ≥ 1` valid worker traces
starting from `t₀` and ending at states `finalState i`, the term returned by `parallelBest` is
directed-reachable from `t₀` and achieves cost at most every thread's best cost (and `C t₀`). -/
public theorem parallelBest_sound_of_traces {α : Type*} {P : α → Finset α} {C : α → ℝ}
    {nHard B : ℕ} (hB : 0 < B) {t₀ : α}
    (traces : Fin B → List (ThreadState α))
    (htr : ∀ i, ThreadTrace P C nHard t₀ (traces i))
    (hne : ∀ i, traces i ≠ []) :
    let bestTerm := parallelBest hB C (fun i ↦ ((traces i).getLast (hne i)).best)
    Refines (fun a b ↦ b ∈ P a) t₀ bestTerm ∧
      (∀ i : Fin B, C bestTerm ≤ C ((traces i).getLast (hne i)).best) ∧
      C bestTerm ≤ C t₀ := by
  intro bestTerm
  obtain ⟨i₀, hi₀⟩ := parallelBest_mem_range hB C (fun i ↦ ((traces i).getLast (hne i)).best)
  have hlast_mem : (traces i₀).getLast (hne i₀) ∈ traces i₀ := List.getLast_mem (hne i₀)
  have hinv := threadTrace_invariants (htr i₀) _ hlast_mem
  refine ⟨?_, fun i ↦ parallelBest_le hB C _ i, ?_⟩
  · rw [show bestTerm = ((traces i₀).getLast (hne i₀)).best from hi₀]
    exact hinv.2.2.2
  · rw [show bestTerm = ((traces i₀).getLast (hne i₀)).best from hi₀]
    exact hinv.1

/-- **Hard-restart termination bound for `ℕ`-valued costs (Algorithm 1 lines 2–15)**:
when costs take natural-number values `C : α → ℕ` (such as AST size or multiplication count),
every state `s` in a valid Algorithm 1 trace satisfies `s.stepCount ≤ (C t₀ + 1) * nHard`, and
the trace length is bounded by `(C t₀ + 1) * nHard + 1`. -/
public theorem threadTrace_stepCount_le_of_natCost {α : Type*} {P : α → Finset α}
    (C : α → ℕ) (nHard : ℕ) {t₀ : α} {tr : List (ThreadState α)}
    (htr : ThreadTrace P (fun x ↦ (C x : ℝ)) nHard t₀ tr) :
    ∀ s ∈ tr, s.stepCount ≤ (C t₀ + 1) * nHard := by
  cases tr with
  | nil => exact False.elim ((not_threadTrace_nil _ _ _ _) htr)
  | cons s₀ rest =>
    rw [threadTrace_cons_iff] at htr
    rcases htr with ⟨rfl, hch⟩
    have hstrong : ∀ s ∈ ThreadState.init t₀ :: rest,
        C s.best ≤ C t₀ ∧ s.stallCount ≤ nHard ∧
        s.stepCount ≤ (C t₀ - C s.best) * nHard + s.stallCount := by
      refine isChain_threadStep_invariant (fun s s' hI hst ↦ ?_) hch ?_
      · rcases hI with ⟨hble, hstle, hstep_le⟩
        rw [threadStep_iff] at hst
        rcases hst with ⟨hstall_lt, t', _, rfl⟩
        by_cases hlt : (C t' : ℝ) < (C s.best : ℝ)
        · have hltN : C t' < C s.best := Nat.cast_lt.mp hlt
          rw [ThreadState.advance_of_lt hlt]
          dsimp only
          refine ⟨by omega, Nat.zero_le nHard, ?_⟩
          have hsub : (C t₀ - C s.best + 1) ≤ C t₀ - C t' := by omega
          have hmul : (C t₀ - C s.best) * nHard + nHard ≤ (C t₀ - C t') * nHard := by
            calc
              (C t₀ - C s.best) * nHard + nHard
                  = (C t₀ - C s.best + 1) * nHard := by ring
              _ ≤ (C t₀ - C t') * nHard := Nat.mul_le_mul_right nHard hsub
          omega
        · have hle : (C s.best : ℝ) ≤ (C t' : ℝ) := not_lt.mp hlt
          rw [ThreadState.advance_of_le hle]
          dsimp only
          exact ⟨hble, by omega, by omega⟩
      · simp only [ThreadState.init_best, ThreadState.init_stallCount, ThreadState.init_stepCount]
        exact ⟨le_rfl, Nat.zero_le nHard, by simp⟩
    intro s hs
    rcases hstrong s hs with ⟨_, hstle, hstep_le⟩
    have hmul : (C t₀ - C s.best) * nHard ≤ C t₀ * nHard :=
      Nat.mul_le_mul_right nHard (Nat.sub_le _ _)
    calc
      s.stepCount ≤ (C t₀ - C s.best) * nHard + s.stallCount := hstep_le
      _ ≤ C t₀ * nHard + nHard := Nat.add_le_add hmul hstle
      _ = (C t₀ + 1) * nHard := by ring

/-- Exact trace-length bound from hard restarts: every valid trace under a natural-number cost
function has length at most `(C t₀ + 1) * nHard + 1`. -/
public theorem threadTrace_length_le_of_natCost {α : Type*} {P : α → Finset α}
    (C : α → ℕ) (nHard : ℕ) {t₀ : α} {tr : List (ThreadState α)}
    (htr : ThreadTrace P (fun x ↦ (C x : ℝ)) nHard t₀ tr) :
    tr.length ≤ (C t₀ + 1) * nHard + 1 := by
  have hstep_len : ∀ (l : List (ThreadState α)) (hl : l ≠ []),
      l.IsChain (ThreadStep P (fun x ↦ (C x : ℝ)) nHard) →
      (l.getLast hl).stepCount = (l.head hl).stepCount + l.length - 1 := by
    intro l
    induction l with
    | nil => intro hl; exact (hl rfl).elim
    | cons a rest ih =>
      intro _ hch
      cases rest with
      | nil => simp
      | cons b rest' =>
        rw [List.isChain_cons_cons] at hch
        have hlast : (a :: b :: rest').getLast (List.cons_ne_nil _ _) =
            (b :: rest').getLast (List.cons_ne_nil _ _) :=
          List.getLast_cons (List.cons_ne_nil _ _)
        rw [hlast, ih (List.cons_ne_nil _ _) hch.2]
        have hstep_b : b.stepCount = a.stepCount + 1 := by
          have hst := hch.1
          rw [threadStep_iff] at hst
          rcases hst with ⟨_, t', _, rfl⟩
          exact ThreadState.advance_stepCount _ _ _
        simp only [List.head_cons, List.length_cons, hstep_b]
        omega
  cases tr with
  | nil => exact False.elim ((not_threadTrace_nil _ _ _ _) htr)
  | cons s₀ rest =>
    have hbound := threadTrace_stepCount_le_of_natCost C nHard htr
      ((s₀ :: rest).getLast (List.cons_ne_nil _ _)) (List.getLast_mem _)
    rw [threadTrace_cons_iff] at htr
    rcases htr with ⟨rfl, hch⟩
    have hlen := hstep_len (ThreadState.init t₀ :: rest) (List.cons_ne_nil _ _) hch
    simp only [List.head_cons, ThreadState.init_stepCount, zero_add] at hlen
    omega

/-! ### Non-degenerate joint-hypothesis witness (§2) -/

/-- Non-degenerate 3-state symmetric proposal system witnessing joint satisfiability of
`boltzmannChain_isReversible`, `boltzmannChain_isStationary`, and `ThreadTrace` on a genuine
cycle graph with strictly distinct costs. -/
public theorem stochasticSearch_nonvacuity_witness :
    ∃ (P : Fin 3 → Finset (Fin 3)) (hP : ∀ x, (P x).Nonempty) (C : Fin 3 → ℝ) (β : ℝ),
      0 < β ∧ (∀ x y, y ∈ P x ↔ x ∈ P y) ∧
      (boltzmannChain P hP C β).IsReversible (boltzmannStationaryPMF P hP C β) ∧
      ∃ tr : List (ThreadState (Fin 3)),
        ThreadTrace P C 2 0 tr ∧ tr.length = 3 := by
  let P : Fin 3 → Finset (Fin 3) := fun x ↦ Finset.univ.erase x
  have hP : ∀ x : Fin 3, (P x).Nonempty := by
    intro x
    fin_cases x
    · exact ⟨1, by decide⟩
    · exact ⟨0, by decide⟩
    · exact ⟨0, by decide⟩
  have hsym : ∀ x y : Fin 3, y ∈ P x ↔ x ∈ P y := by
    intro x y
    simp only [P, Finset.mem_erase, Finset.mem_univ, and_true, ne_comm]
  let C : Fin 3 → ℝ := fun x ↦ (x.val : ℝ)
  refine ⟨P, hP, C, 2, by norm_num, hsym, boltzmannChain_isReversible hP hsym C 2, ?_⟩
  let s₀ : ThreadState (Fin 3) := ThreadState.init 0
  let s₁ : ThreadState (Fin 3) := s₀.advance C 1
  let s₂ : ThreadState (Fin 3) := s₁.advance C 2
  refine ⟨[s₀, s₁, s₂], ?_, rfl⟩
  rw [threadTrace_cons_iff]
  refine ⟨rfl, ?_⟩
  rw [List.isChain_cons_cons, List.isChain_cons_cons]
  refine ⟨?_, ?_, List.isChain_singleton _⟩
  · rw [threadStep_iff]
    refine ⟨by simp [s₀], 1, ?_, rfl⟩
    simp only [s₀, P, ThreadState.init_current]
    decide
  · have hs₁ : s₁ = ⟨1, 1, 1, 0⟩ := by
      have hle : C s₀.best ≤ C 1 := by simp [s₀, C]
      have hadv := ThreadState.advance_of_le hle
      simpa [s₁, s₀] using hadv
    rw [threadStep_iff]
    exact ⟨by rw [hs₁]; norm_num, 2, by rw [hs₁]; decide, rfl⟩

end Papers.arxiv_2605_19005

end
