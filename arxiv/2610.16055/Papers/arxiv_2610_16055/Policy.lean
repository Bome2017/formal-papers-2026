module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick Vincent Lubenia, Taposh Banerjee,
   "Robust Quickest Change Detection with Cost-Efficient Experiment Design and Unknown
   Post-Change Model", arXiv:2610.16055 (v1), https://arxiv.org/abs/2610.16055. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2610_16055.Algorithm

/-!
# Execution Trajectory, Measurability, and Causal `Policy` Packaging for `m`E-RCUSUM

This module constructs the sample-path trajectory, sub-zero reset bound, causal filtration
measurability, and `Policy m 𝓧` packaging of the `m`E-RCUSUM algorithm (`\label{alg:me-rcusum}`)
from Section 3 of Lubenia and Banerjee (`arXiv:2610.16055v1`), under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2610.16055».mercStateSeq`, `Papers.«arxiv-2610.16055».mercStat`,
  `Papers.«arxiv-2610.16055».mercAct`, `Papers.«arxiv-2610.16055».mercStopTime` — sample-path
  state evolution, test statistic `D_n`, experiment-selection law `φ_k`, and alarm time
  `τ_{mRC}`.
* `Papers.«arxiv-2610.16055».exists_top_reset_le_sojournBound`,
  `Papers.«arxiv-2610.16055».exists_top_zero_of_lvl_lt_le_sojournBound` — deterministic `K_{m-1}`
  bound on sub-zero excursion duration.
* `Papers.«arxiv-2610.16055».measurable_mercAct`, `Papers.«arxiv-2610.16055».measurable_mercStat`,
  `Papers.«arxiv-2610.16055».isStoppingTime_mercStopTime`,
  `Papers.«arxiv-2610.16055».mercPolicy`, `Papers.«arxiv-2610.16055».mercPolicyOfModel` — causal
  `Policy m 𝓧` packaging of `m`E-RCUSUM.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology BigOperators

namespace Papers.arxiv_2610_16055

/-! ### Execution Trajectory, Measurability, and Causal `Policy m 𝓧` -/

section ExecutionAndPolicy

/-- State sequence `(s_n)_{n ≥ 0}` of `m`E-RCUSUM along sample path `ω`. -/
noncomputable def mercStateSeq {m : ℕ} {𝓧 : Fin m → Type*} (hm : 2 ≤ m) (p : MERCUSUMParams m)
    (llrFn : ∀ i : Fin m, 𝓧 i → ℝ) (ω : ExpSample m 𝓧) : ℕ → MERCUSUMState m
  | 0 => mercInitState m
  | n + 1 =>
    let s := mercStateSeq hm p llrFn ω n
    stepState hm p llrFn s (stepObs (stateAction hm s) (ω n))

@[simp] theorem mercStateSeq_zero {m : ℕ} {𝓧 : Fin m → Type*} (hm : 2 ≤ m) (p : MERCUSUMParams m)
    (llrFn : ∀ i : Fin m, 𝓧 i → ℝ) (ω : ExpSample m 𝓧) :
    mercStateSeq hm p llrFn ω 0 = mercInitState m := by rw [mercStateSeq]

/-- `m`E-RCUSUM test statistic `D_n` at step `n`. -/
noncomputable def mercStat {m : ℕ} {𝓧 : Fin m → Type*} (hm : 2 ≤ m) (p : MERCUSUMParams m)
    (llrFn : ∀ i : Fin m, 𝓧 i → ℝ) (n : ℕ) (ω : ExpSample m 𝓧) : ℝ :=
  (mercStateSeq hm p llrFn ω n).stat

theorem mercStat_def {m : ℕ} {𝓧 : Fin m → Type*} (hm : 2 ≤ m) (p : MERCUSUMParams m)
    (llrFn : ∀ i : Fin m, 𝓧 i → ℝ) (n : ℕ) (ω : ExpSample m 𝓧) :
    mercStat hm p llrFn n ω = (mercStateSeq hm p llrFn ω n).stat := by rw [mercStat]

@[simp] theorem mercStat_apply {m : ℕ} {𝓧 : Fin m → Type*} (hm : 2 ≤ m) (p : MERCUSUMParams m)
    (llrFn : ∀ i : Fin m, 𝓧 i → ℝ) (n : ℕ) (ω : ExpSample m 𝓧) :
    mercStat hm p llrFn n ω = (mercStateSeq hm p llrFn ω n).stat := by rw [mercStat]

theorem mercStat_zero {m : ℕ} {𝓧 : Fin m → Type*} (hm : 2 ≤ m) (p : MERCUSUMParams m)
    (llrFn : ∀ i : Fin m, 𝓧 i → ℝ) (ω : ExpSample m 𝓧) :
    mercStat hm p llrFn 0 ω = 0 := by rw [mercStat_apply, mercStateSeq_zero, mercInitState_stat]

/-- `m`E-RCUSUM experiment-selection control law `φ_k` at 0-based step `k`. -/
noncomputable def mercAct {m : ℕ} {𝓧 : Fin m → Type*} (hm : 2 ≤ m) (p : MERCUSUMParams m)
    (llrFn : ∀ i : Fin m, 𝓧 i → ℝ) (k : ℕ) (ω : ExpSample m 𝓧) : ExpAction m :=
  stateAction hm (mercStateSeq hm p llrFn ω k)

theorem mercAct_def {m : ℕ} {𝓧 : Fin m → Type*} (hm : 2 ≤ m) (p : MERCUSUMParams m)
    (llrFn : ∀ i : Fin m, 𝓧 i → ℝ) (k : ℕ) (ω : ExpSample m 𝓧) :
    mercAct hm p llrFn k ω = stateAction hm (mercStateSeq hm p llrFn ω k) := by rw [mercAct]

@[simp] theorem mercAct_apply {m : ℕ} {𝓧 : Fin m → Type*} (hm : 2 ≤ m) (p : MERCUSUMParams m)
    (llrFn : ∀ i : Fin m, 𝓧 i → ℝ) (k : ℕ) (ω : ExpSample m 𝓧) :
    mercAct hm p llrFn k ω = stateAction hm (mercStateSeq hm p llrFn ω k) := by rw [mercAct]

theorem mercAct_zero {m : ℕ} {𝓧 : Fin m → Type*} (hm : 2 ≤ m) (p : MERCUSUMParams m)
    (llrFn : ∀ i : Fin m, 𝓧 i → ℝ) (ω : ExpSample m 𝓧) :
    mercAct hm p llrFn 0 ω = some ⟨m - 1, by omega⟩ := by
  rw [mercAct_apply, mercStateSeq_zero, stateAction_of_lvl_eq_top hm (mercInitState_lvl m)]

@[simp] theorem mercStateSeq_succ {m : ℕ} {𝓧 : Fin m → Type*} (hm : 2 ≤ m) (p : MERCUSUMParams m)
    (llrFn : ∀ i : Fin m, 𝓧 i → ℝ) (ω : ExpSample m 𝓧) (n : ℕ) :
    mercStateSeq hm p llrFn ω (n + 1) =
      stepState hm p llrFn (mercStateSeq hm p llrFn ω n) (obsAt (mercAct hm p llrFn) n ω) := by
  rw [mercStateSeq, obsAt_eq_stepObs, mercAct_apply]

/-- `m`E-RCUSUM stopping time `τ_{mRC} = inf { n ≥ 1 : D_n ≥ A }`. -/
noncomputable def mercStopTime {m : ℕ} {𝓧 : Fin m → Type*} (hm : 2 ≤ m) (p : MERCUSUMParams m)
    (llrFn : ∀ i : Fin m, 𝓧 i → ℝ) (ω : ExpSample m 𝓧) : WithTop ℕ :=
  sInf ((Nat.cast : ℕ → WithTop ℕ) '' {n : ℕ | 1 ≤ n ∧ p.A ≤ mercStat hm p llrFn n ω})

theorem mercStopTime_def {m : ℕ} {𝓧 : Fin m → Type*} (hm : 2 ≤ m) (p : MERCUSUMParams m)
    (llrFn : ∀ i : Fin m, 𝓧 i → ℝ) (ω : ExpSample m 𝓧) :
    mercStopTime hm p llrFn ω =
      sInf ((Nat.cast : ℕ → WithTop ℕ) '' {n : ℕ | 1 ≤ n ∧ p.A ≤ mercStat hm p llrFn n ω}) := by
  rw [mercStopTime]

@[simp] theorem mercStopTime_apply {m : ℕ} {𝓧 : Fin m → Type*} (hm : 2 ≤ m) (p : MERCUSUMParams m)
    (llrFn : ∀ i : Fin m, 𝓧 i → ℝ) (ω : ExpSample m 𝓧) :
    mercStopTime hm p llrFn ω =
      sInf ((Nat.cast : ℕ → WithTop ℕ) '' {n : ℕ | 1 ≤ n ∧ p.A ≤ mercStat hm p llrFn n ω}) := by
  rw [mercStopTime]

theorem validSubState_mercStateSeq {m : ℕ} {𝓧 : Fin m → Type*} (hm : 2 ≤ m)
    (p : MERCUSUMParams m) (llrFn : ∀ i : Fin m, 𝓧 i → ℝ) (ω : ExpSample m 𝓧) :
    ∀ n : ℕ, ValidSubState p (mercStateSeq hm p llrFn ω n)
  | 0 => by rw [mercStateSeq_zero]; exact validSubState_mercInitState p
  | n + 1 => by
    rw [mercStateSeq_succ]
    exact validSubState_stepState hm p llrFn (validSubState_mercStateSeq hm p llrFn ω n) _

private theorem mercStateSeq_top_obs {m : ℕ} {𝓧 : Fin m → Type*} (hm : 2 ≤ m) (p : MERCUSUMParams m)
    (llrFn : ∀ i : Fin m, 𝓧 i → ℝ) (ω : ExpSample m 𝓧) {n : ℕ}
    (hl : (mercStateSeq hm p llrFn ω n).lvl = m) :
    obsAt (mercAct hm p llrFn) n ω = some ⟨⟨m - 1, by omega⟩, ω n ⟨m - 1, by omega⟩⟩ ∧
      (mercStateSeq hm p llrFn ω n).stat +
        obsInc llrFn ⟨m - 1, by omega⟩ (obsAt (mercAct hm p llrFn) n ω) =
        mercStat hm p llrFn n ω + llrFn ⟨m - 1, by omega⟩ (ω n ⟨m - 1, by omega⟩) := by
  have hobs : obsAt (mercAct hm p llrFn) n ω =
      some ⟨⟨m - 1, by omega⟩, ω n ⟨m - 1, by omega⟩⟩ := by
    rw [obsAt_apply, mercAct_apply, stateAction_of_lvl_eq_top hm hl]
  exact ⟨hobs, by rw [hobs, obsInc_some_self, mercStat_apply]⟩

/-- Top-level step-1 recurrence when `0 ≤ D_n + llr_{m-1}(ω_n^{m-1})`. -/
theorem mercStateSeq_top_nonneg {m : ℕ} {𝓧 : Fin m → Type*} (hm : 2 ≤ m) (p : MERCUSUMParams m)
    (llrFn : ∀ i : Fin m, 𝓧 i → ℝ) (ω : ExpSample m 𝓧) {n : ℕ}
    (hl : (mercStateSeq hm p llrFn ω n).lvl = m)
    (hd : 0 ≤ mercStat hm p llrFn n ω + llrFn ⟨m - 1, by omega⟩ (ω n ⟨m - 1, by omega⟩)) :
    (mercStateSeq hm p llrFn ω (n + 1)).lvl = m ∧
      mercStat hm p llrFn (n + 1) ω =
        mercStat hm p llrFn n ω + llrFn ⟨m - 1, by omega⟩ (ω n ⟨m - 1, by omega⟩) := by
  rcases mercStateSeq_top_obs hm p llrFn ω hl with ⟨hobs, hinc⟩
  have hd' := hinc ▸ hd
  rw [mercStat_apply, mercStateSeq_succ, stepState_top_nonneg hm p llrFn hl hd', hobs]; simp

/-- Top-level undershoot transition when `D_n + llr_{m-1}(ω_n^{m-1}) < 0`. -/
theorem mercStateSeq_top_neg {m : ℕ} {𝓧 : Fin m → Type*} (hm : 2 ≤ m) (p : MERCUSUMParams m)
    (llrFn : ∀ i : Fin m, 𝓧 i → ℝ) (ω : ExpSample m 𝓧) {n : ℕ}
    (hl : (mercStateSeq hm p llrFn ω n).lvl = m)
    (hd : mercStat hm p llrFn n ω + llrFn ⟨m - 1, by omega⟩ (ω n ⟨m - 1, by omega⟩) < 0) :
    (mercStateSeq hm p llrFn ω (n + 1)).lvl = m - 1 ∧
      mercStat hm p llrFn (n + 1) ω =
        p.a ⟨m - 1, by omega⟩ *
          (mercStat hm p llrFn n ω + llrFn ⟨m - 1, by omega⟩ (ω n ⟨m - 1, by omega⟩)) := by
  rcases mercStateSeq_top_obs hm p llrFn ω hl with ⟨hobs, hinc⟩
  have hd' := hinc ▸ hd
  rw [mercStat_apply, mercStateSeq_succ, stepState_top_neg hm p llrFn hl hd', hobs]; simp

private def SubZeroInvariant {m : ℕ} (s : MERCUSUMState m) : Prop :=
  s.lvl ≤ m ∧ s.zeroLvl m = 0 ∧
    (∀ l : ℕ, s.lvl ≤ l → l < m → s.zeroLvl l < s.zeroLvl (l + 1)) ∧
    (s.lvl < m → s.stat < s.zeroLvl (s.lvl + 1))

private theorem subZeroInvariant_mercInitState (m : ℕ) : SubZeroInvariant (mercInitState m) :=
  ⟨by simp, by simp, fun _ hl hlt ↦ by simp at hl; omega, fun h ↦ by simp at h⟩

private theorem subZeroInvariant_stepState {m : ℕ} {𝓧 : Fin m → Type*} (hm : 2 ≤ m)
    (p : MERCUSUMParams m) (llrFn : ∀ i : Fin m, 𝓧 i → ℝ)
    {s : MERCUSUMState m} (hs : SubZeroInvariant s) (obs : Option ((i : Fin m) × 𝓧 i)) :
    SubZeroInvariant (stepState hm p llrFn s obs) := by
  rcases hs with ⟨hlvl_le, hzm, hz_mono, _⟩
  rw [stepState_def, stepAtLevel_def]
  split_ifs with htop hpos
  · dsimp only; split_ifs with hd
    · exact ⟨by simp, hzm, fun _ hl hlt ↦ by simp at hl; omega, fun h ↦ by simp at h⟩
    · set iTop : Fin m := ⟨m - 1, by omega⟩
      set zChild := p.a iTop * (s.stat + obsInc llrFn iTop obs)
      have hzChild_neg : zChild < 0 := mul_neg_of_pos_of_neg (p.ha iTop) (not_le.mp hd)
      simp only [SubZeroInvariant, MERCUSUMState.mk_lvl]
      refine ⟨by omega, ?_, ?_, ?_⟩
      · rw [Function.update_of_ne (by omega : m ≠ m - 1)]; exact hzm
      · intro l hl1 hl2
        have hlm : l = m - 1 := by omega
        have hlm1 : m - 1 + 1 = m := by omega
        rw [hlm, hlm1, Function.update_of_ne (by omega : m ≠ m - 1), hzm, Function.update_self]
        exact hzChild_neg
      · intro _; have hlm1 : m - 1 + 1 = m := by omega
        rw [hlm1, Function.update_of_ne (by omega : m ≠ m - 1), hzm]
        exact hzChild_neg
  · dsimp only; set l := s.lvl; set rem' := Function.update s.rem l (s.rem l - 1)
    split_ifs with hunw hstay
    · set u := unwind s.zeroLvl rem' (m - (l + 1))
      have hu_ge : l + 1 ≤ u.lvl := by
        have h1 : m - (m - (l + 1)) ≤ u.lvl := le_unwind_lvl s.zeroLvl rem' (by omega); omega
      refine ⟨unwind_lvl_le s.zeroLvl rem' _, by rw [unwind_zeroLvl]; exact hzm,
        fun j hj1 hj2 ↦ by rw [unwind_zeroLvl]; exact hz_mono j (by omega) hj2, fun hu_lt ↦ ?_⟩
      rw [unwind_zeroLvl, (unwind_sublevel_props s.zeroLvl rem' hu_lt).2]
      exact hz_mono u.lvl (by omega) hu_lt
    · simp only [SubZeroInvariant]
      exact ⟨hlvl_le, hzm, hz_mono, fun _ ↦ by push Not at hunw; exact hunw.1⟩
    · set iCur : Fin m := ⟨min (l - 1) (m - 1), by omega⟩
      set d₁ := s.stat + obsInc llrFn iCur obs; set z := s.zeroLvl l
      set zChild := z + p.a iCur * (d₁ - z)
      have hzChild_lt : zChild < z := by
        have hmul := mul_neg_of_pos_of_neg (p.ha iCur) (sub_neg.mpr (not_le.mp hstay))
        linarith
      simp only [SubZeroInvariant, MERCUSUMState.mk_lvl]
      refine ⟨by omega, by rw [Function.update_of_ne (by omega : m ≠ l - 1)]; exact hzm, ?_, ?_⟩
      · intro j hj1 hj2
        by_cases hjl1 : j = l - 1
        · have hj1_eq : l - 1 + 1 = l := by omega
          rw [hjl1, hj1_eq, Function.update_of_ne (by omega : l ≠ l - 1), Function.update_self]
          exact hzChild_lt
        · rw [Function.update_of_ne hjl1, Function.update_of_ne (by omega : j + 1 ≠ l - 1)]
          exact hz_mono j (by omega) hj2
      · intro _; have hl1_eq : l - 1 + 1 = l := by omega
        rw [hl1_eq, Function.update_of_ne (by omega : l ≠ l - 1)]; exact hzChild_lt
  · dsimp only
    have hl_zero : s.lvl = 0 := by omega
    set rem' := Function.update s.rem 0 (s.rem 0 - 1)
    split_ifs with hunw0
    · set u := unwind s.zeroLvl rem' (m - 1)
      refine ⟨unwind_lvl_le s.zeroLvl rem' _, by rw [unwind_zeroLvl]; exact hzm,
        fun j hj1 hj2 ↦ by rw [unwind_zeroLvl]; exact hz_mono j (by omega) hj2, fun hu_lt ↦ ?_⟩
      rw [unwind_zeroLvl, (unwind_sublevel_props s.zeroLvl rem' hu_lt).2]
      exact hz_mono u.lvl (by omega) hu_lt
    · simp only [SubZeroInvariant]
      exact ⟨Nat.zero_le m, hzm, fun j _ hj2 ↦ hz_mono j (by omega) hj2,
        fun _ ↦ by push Not at hunw0; exact hunw0.1⟩

private theorem subZeroInvariant_mercStateSeq {m : ℕ} {𝓧 : Fin m → Type*} (hm : 2 ≤ m)
    (p : MERCUSUMParams m) (llrFn : ∀ i : Fin m, 𝓧 i → ℝ) (ω : ExpSample m 𝓧) :
    ∀ n : ℕ, SubZeroInvariant (mercStateSeq hm p llrFn ω n)
  | 0 => by rw [mercStateSeq_zero]; exact subZeroInvariant_mercInitState m
  | n + 1 => by
    rw [mercStateSeq_succ]
    exact subZeroInvariant_stepState hm p llrFn (subZeroInvariant_mercStateSeq hm p llrFn ω n) _

private theorem zeroLvl_nonpos_of_ge {m : ℕ} {s : MERCUSUMState m} (hs : SubZeroInvariant s) :
    ∀ (d l : ℕ), m = l + d → s.lvl ≤ l → s.zeroLvl l ≤ 0
  | 0, l, hd, _ => by
    have hlm : l = m := by omega
    subst hlm; exact le_of_eq hs.2.1
  | d + 1, l, hd, hge =>
    le_trans (le_of_lt (hs.2.2.1 l hge (by omega)))
      (zeroLvl_nonpos_of_ge hs d (l + 1) (by omega) (by omega))

/-- Whenever `lvl < m`, `mercStat` is strictly negative (`< 0`). -/
theorem mercStat_neg_of_lvl_lt {m : ℕ} {𝓧 : Fin m → Type*} (hm : 2 ≤ m) (p : MERCUSUMParams m)
    (llrFn : ∀ i : Fin m, 𝓧 i → ℝ) (ω : ExpSample m 𝓧) {n : ℕ}
    (hl : (mercStateSeq hm p llrFn ω n).lvl < m) :
    mercStat hm p llrFn n ω < 0 := by
  have hinv := subZeroInvariant_mercStateSeq hm p llrFn ω n
  have hle : (mercStateSeq hm p llrFn ω n).zeroLvl ((mercStateSeq hm p llrFn ω n).lvl + 1) ≤ 0 :=
    zeroLvl_nonpos_of_ge hinv (m - ((mercStateSeq hm p llrFn ω n).lvl + 1))
      ((mercStateSeq hm p llrFn ω n).lvl + 1) (by omega) (by omega)
  exact lt_of_lt_of_le (hinv.2.2.2 hl) hle

private theorem sojournPotential_pos_of_lvl_lt {m : ℕ} (p : MERCUSUMParams m)
    {s : MERCUSUMState m} (hs : ValidSubState p s) (hl : s.lvl < m) :
    1 ≤ sojournPotential p s := by
  rcases hs.rem_bounds hl with ⟨hrem_pos, _, _⟩
  rw [sojournPotential_def]
  have hsplit : Finset.Ico s.lvl m = insert s.lvl (Finset.Ico (s.lvl + 1) m) := by
    ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
  rw [hsplit, Finset.sum_insert (by simp)]
  have hhead := Nat.mul_pos hrem_pos (levelWeight_pos p.N s.lvl); omega

private theorem stepState_stat_zero_of_lvl_lt_top {m : ℕ} {𝓧 : Fin m → Type*} (hm : 2 ≤ m)
    (p : MERCUSUMParams m) (llrFn : ∀ i : Fin m, 𝓧 i → ℝ)
    {s : MERCUSUMState m} (hl : s.lvl < m) {obs : Option ((i : Fin m) × 𝓧 i)}
    (htop : (stepState hm p llrFn s obs).lvl = m) :
    (stepState hm p llrFn s obs).stat = 0 := by
  have hne_m : s.lvl ≠ m := ne_of_lt hl
  rw [stepState_def, stepAtLevel_def] at htop ⊢
  split_ifs at htop ⊢ with h1 h2
  · exact False.elim (hne_m h1)
  · dsimp only at htop ⊢
    split_ifs at htop ⊢ with hu hs
    · exact unwind_stat_eq_zero_of_lvl_eq_top s.zeroLvl _ (by omega) htop
    · exact False.elim (hne_m htop)
    · dsimp only at htop; omega
  · dsimp only at htop ⊢
    split_ifs at htop ⊢ with hu0
    · exact unwind_stat_eq_zero_of_lvl_eq_top s.zeroLvl _ (by omega) htop
    · dsimp only at htop; omega

/-- Deterministic `K_{m-1}` sub-zero sojourn bound controlled by `sojournPotential`. -/
theorem exists_top_reset_le_sojournPotential {m : ℕ} {𝓧 : Fin m → Type*} (hm : 2 ≤ m)
    (p : MERCUSUMParams m) (llrFn : ∀ i : Fin m, 𝓧 i → ℝ) (ω : ExpSample m 𝓧) :
    ∀ (b n : ℕ),
      (mercStateSeq hm p llrFn ω n).lvl < m →
      sojournPotential p (mercStateSeq hm p llrFn ω n) ≤ b →
      ∃ k ≤ b, (mercStateSeq hm p llrFn ω (n + k)).lvl = m ∧
        mercStat hm p llrFn (n + k) ω = 0
  | 0, n, hl, hb => by
    have hpos := sojournPotential_pos_of_lvl_lt p (validSubState_mercStateSeq hm p llrFn ω n) hl
    omega
  | b + 1, n, hl, hb => by
    rcases stepState_sojournPotential_lt hm p llrFn
      (validSubState_mercStateSeq hm p llrFn ω n) hl
      (obsAt (mercAct hm p llrFn) n ω) with hdone | hdec
    · exact ⟨1, by omega, by rw [mercStateSeq_succ]; exact hdone.1,
        by rw [mercStat_apply, mercStateSeq_succ]; exact hdone.2⟩
    · rw [← mercStateSeq_succ] at hdec
      by_cases htop1 : (mercStateSeq hm p llrFn ω (n + 1)).lvl = m
      · have htop1' : (stepState hm p llrFn (mercStateSeq hm p llrFn ω n)
            (obsAt (mercAct hm p llrFn) n ω)).lvl = m := by rwa [← mercStateSeq_succ]
        have hstat0 := stepState_stat_zero_of_lvl_lt_top hm p llrFn hl htop1'
        exact ⟨1, by omega, htop1, by rw [mercStat_apply, mercStateSeq_succ]; exact hstat0⟩
      · have hl1 : (mercStateSeq hm p llrFn ω (n + 1)).lvl < m :=
          lt_of_le_of_ne (validSubState_mercStateSeq hm p llrFn ω (n + 1)).lvl_le htop1
        rcases exists_top_reset_le_sojournPotential hm p llrFn ω b (n + 1) hl1 (by omega) with
          ⟨k, hk, hlvl_k, hstat_k⟩
        have hadd : n + 1 + k = n + (k + 1) := by omega
        rw [hadd] at hlvl_k hstat_k; exact ⟨k + 1, by omega, hlvl_k, hstat_k⟩

/-- Exact sub-zero excursion reset bound (`K_{m-1}`). -/
theorem exists_top_zero_of_lvl_lt_le_sojournBound {m : ℕ} {𝓧 : Fin m → Type*} (hm : 2 ≤ m)
    (p : MERCUSUMParams m) (llrFn : ∀ i : Fin m, 𝓧 i → ℝ) (ω : ExpSample m 𝓧) {n : ℕ}
    (hl : (mercStateSeq hm p llrFn ω n).lvl < m) :
    ∃ k ≤ sojournBound p.N (m - 1),
      (mercStateSeq hm p llrFn ω (n + k)).lvl = m ∧
        mercStat hm p llrFn (n + k) ω = 0 :=
  exists_top_reset_le_sojournPotential hm p llrFn ω (sojournBound p.N (m - 1)) n hl
    (sojournPotential_le_sojournBound p (validSubState_mercStateSeq hm p llrFn ω n))

/-- From any step `n`, within at most `K_{m-1} = sojournBound p.N (m - 1)` steps the state chain
visits the top level `lvl = m`. -/
theorem exists_top_reset_le_sojournBound {m : ℕ} {𝓧 : Fin m → Type*} (hm : 2 ≤ m)
    (p : MERCUSUMParams m) (llrFn : ∀ i : Fin m, 𝓧 i → ℝ) (ω : ExpSample m 𝓧) (n : ℕ) :
    ∃ k ≤ sojournBound p.N (m - 1), (mercStateSeq hm p llrFn ω (n + k)).lvl = m := by
  by_cases htop : (mercStateSeq hm p llrFn ω n).lvl = m
  · exact ⟨0, Nat.zero_le _, by simpa using htop⟩
  · rcases exists_top_zero_of_lvl_lt_le_sojournBound hm p llrFn ω
      (lt_of_le_of_ne (validSubState_mercStateSeq hm p llrFn ω n).lvl_le htop) with
      ⟨k, hk, hlvl_k, _⟩
    exact ⟨k, hk, hlvl_k⟩

private lemma measurable_option_of_some {α : Type*} [MeasurableSpace α]
    {g : Option α → ℝ} (hsome : Measurable (fun x : α ↦ g (some x))) : Measurable g := by
  intro S hS
  by_cases hnone : g none ∈ S
  · have hpre : g ⁻¹' S = {none} ∪ Option.some '' ((fun x : α ↦ g (some x)) ⁻¹' S) := by
      ext o; cases o <;> simp [hnone]
    rw [hpre]
    exact Option.measurableSet_none.union
      (Option.measurableEmbedding_some.measurableSet_image.mpr (hsome hS))
  · have hpre : g ⁻¹' S = Option.some '' ((fun x : α ↦ g (some x)) ⁻¹' S) := by
      ext o; cases o <;> simp [hnone]
    rw [hpre]; exact Option.measurableEmbedding_some.measurableSet_image.mpr (hsome hS)

private lemma measurable_sigma_of_apply {m : ℕ} {α : Fin m → Type*} [∀ i, MeasurableSpace (α i)]
    {f : (i : Fin m) × α i → ℝ} (hf : ∀ i : Fin m, Measurable (fun x : α i ↦ f ⟨i, x⟩)) :
    Measurable f := by
  intro S hS
  have hpre : f ⁻¹' S = ⋃ i : Fin m, (Sigma.mk i) '' ((fun x : α i ↦ f ⟨i, x⟩) ⁻¹' S) := by
    ext ⟨i, x⟩
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_image]
    refine ⟨fun hx ↦ ⟨i, x, hx, rfl⟩, ?_⟩
    rintro ⟨j, y, hy, heq⟩; cases heq; exact hy
  rw [hpre]
  refine MeasurableSet.iUnion fun i ↦ ?_
  rw [Sigma.instMeasurableSpace]
  refine (MeasurableSpace.measurableSet_iInf).mpr fun j ↦ ?_
  change MeasurableSet (Sigma.mk j ⁻¹' (Sigma.mk i '' ((fun x : α i ↦ f ⟨i, x⟩) ⁻¹' S)))
  by_cases hij : j = i
  · subst hij
    rw [Set.preimage_image_eq _ sigma_mk_injective]; exact hf j hS
  · have hemp : Sigma.mk j ⁻¹' (Sigma.mk i '' ((fun x : α i ↦ f ⟨i, x⟩) ⁻¹' S)) = ∅ := by
      ext y; simp [Ne.symm hij]
    rw [hemp]; exact MeasurableSet.empty

private lemma measurable_obsInc {m : ℕ} {𝓧 : Fin m → Type*} [∀ i, MeasurableSpace (𝓧 i)]
    {llrFn : ∀ i : Fin m, 𝓧 i → ℝ} (hllr : ∀ i : Fin m, Measurable (llrFn i)) (iTarget : Fin m) :
    Measurable (obsInc llrFn iTarget) := by
  refine measurable_option_of_some (measurable_sigma_of_apply fun i ↦ ?_)
  by_cases hi : i = iTarget
  · subst hi; rw [obsInc_def]; simpa using hllr i
  · have hzero : (fun x : 𝓧 i ↦ obsInc llrFn iTarget (some ⟨i, x⟩)) = fun _ ↦ 0 := by
      funext x; rw [obsInc_def]; simp [hi]
    rw [hzero]; exact measurable_const

/-- Componentwise measurability of a `MERCUSUMState`-valued map. -/
def MeasState {m : ℕ} {Ω : Type*} (ℳ : MeasurableSpace Ω)
    (s : Ω → MERCUSUMState m) : Prop :=
  Measurable[ℳ] (fun ω ↦ (s ω).stat) ∧ Measurable[ℳ] (fun ω ↦ (s ω).lvl) ∧
  (∀ j : ℕ, Measurable[ℳ] (fun ω ↦ (s ω).zeroLvl j)) ∧
  (∀ j : ℕ, Measurable[ℳ] (fun ω ↦ (s ω).rem j))

private lemma measState_ite {m : ℕ} {Ω : Type*} {ℳ : MeasurableSpace Ω}
    {P : Ω → Prop} [DecidablePred P] (hP : MeasurableSet[ℳ] {ω | P ω})
    {s₁ s₂ : Ω → MERCUSUMState m} (h₁ : MeasState ℳ s₁) (h₂ : MeasState ℳ s₂) :
    MeasState ℳ (fun ω ↦ if P ω then s₁ ω else s₂ ω) := by
  refine ⟨?_, ?_, fun j ↦ ?_, fun j ↦ ?_⟩
  · simpa only [apply_ite MERCUSUMState.stat] using Measurable.ite hP h₁.1 h₂.1
  · simpa only [apply_ite MERCUSUMState.lvl] using Measurable.ite hP h₁.2.1 h₂.2.1
  · have hfun : (fun ω ↦ (if P ω then s₁ ω else s₂ ω).zeroLvl j) =
        fun ω ↦ if P ω then (s₁ ω).zeroLvl j else (s₂ ω).zeroLvl j := by
      funext ω; split_ifs <;> rfl
    rw [hfun]; exact Measurable.ite hP (h₁.2.2.1 j) (h₂.2.2.1 j)
  · have hfun : (fun ω ↦ (if P ω then s₁ ω else s₂ ω).rem j) =
        fun ω ↦ if P ω then (s₁ ω).rem j else (s₂ ω).rem j := by
      funext ω; split_ifs <;> rfl
    rw [hfun]; exact Measurable.ite hP (h₁.2.2.2 j) (h₂.2.2.2 j)

private lemma measState_unwind {m : ℕ} {Ω : Type*} {ℳ : MeasurableSpace Ω}
    {zeroLvl : Ω → ℕ → ℝ} {rem : Ω → ℕ → ℕ} (hzero : ∀ j : ℕ, Measurable[ℳ] (fun ω ↦ zeroLvl ω j))
    (hrem : ∀ j : ℕ, Measurable[ℳ] (fun ω ↦ rem ω j)) :
    ∀ k : ℕ, MeasState ℳ (fun ω ↦ unwind (m := m) (zeroLvl ω) (rem ω) k)
  | 0 => by
    simp only [MeasState, unwind_zero, MERCUSUMState.mk_stat, MERCUSUMState.mk_lvl]
    exact ⟨measurable_const, measurable_const, hzero, hrem⟩
  | k + 1 => by
    have hpred : MeasurableSet[ℳ] {ω | 0 < rem ω (m - (k + 1))} :=
      (hrem (m - (k + 1))) (measurableSet_Ioi : MeasurableSet (Set.Ioi (0 : ℕ)))
    have htrue : MeasState ℳ (fun ω ↦
        ({ stat := zeroLvl ω (m - (k + 1)), lvl := m - (k + 1),
           zeroLvl := zeroLvl ω, rem := rem ω } : MERCUSUMState m)) :=
      ⟨hzero (m - (k + 1)), measurable_const, hzero, hrem⟩
    simpa only [unwind_succ] using measState_ite hpred htrue (measState_unwind hzero hrem k)

private lemma measState_stepAtLevel {m : ℕ} {𝓧 : Fin m → Type*} [∀ i, MeasurableSpace (𝓧 i)]
    {Ω : Type*} {ℳ : MeasurableSpace Ω} (hm : 2 ≤ m) (p : MERCUSUMParams m)
    {llrFn : ∀ i : Fin m, 𝓧 i → ℝ} (hllr : ∀ i : Fin m, Measurable (llrFn i)) (l : ℕ)
    {s : Ω → MERCUSUMState m} (hs : MeasState ℳ s)
    {obs : Ω → Option ((i : Fin m) × 𝓧 i)} (hobs : Measurable[ℳ] obs) :
    MeasState ℳ (fun ω ↦ stepAtLevel hm p llrFn l (s ω) (obs ω)) := by
  rcases hs with ⟨hs_stat, _, hs_zero, hs_rem⟩
  have hd_i : ∀ i : Fin m, Measurable[ℳ] (fun ω ↦ (s ω).stat + obsInc llrFn i (obs ω)) :=
    fun i ↦ hs_stat.add ((measurable_obsInc hllr i).comp hobs)
  have hsub_nat : ∀ j : ℕ, Measurable[ℳ] (fun ω ↦ (s ω).rem j - 1) :=
    fun j ↦ (measurable_of_countable (fun n : ℕ ↦ n - 1)).comp (hs_rem j)
  simp only [stepAtLevel_def]; split_ifs with hlm hl1
  · set iTop : Fin m := ⟨m - 1, by omega⟩
    have hp : MeasurableSet[ℳ] {ω | 0 ≤ (s ω).stat + obsInc llrFn iTop (obs ω)} :=
      measurableSet_le measurable_const (hd_i iTop)
    have hzC : Measurable[ℳ] (fun ω ↦ p.a iTop * ((s ω).stat + obsInc llrFn iTop (obs ω))) :=
      measurable_const.mul (hd_i iTop)
    refine measState_ite hp ⟨hd_i iTop, measurable_const, hs_zero, hs_rem⟩
      ⟨hzC, measurable_const, fun j ↦ ?_, fun j ↦ ?_⟩
    · by_cases hj : j = m - 1 <;> [simpa [hj] using hzC; simpa [hj] using hs_zero j]
    · by_cases hj : j = m - 1 <;> [simp [hj]; simpa [hj] using hs_rem j]
  · set iCur : Fin m := ⟨min (l - 1) (m - 1), by omega⟩
    have hrem' : ∀ j : ℕ, Measurable[ℳ] (fun ω ↦ Function.update (s ω).rem l ((s ω).rem l - 1) j) :=
      fun j ↦ if hj : j = l then by simpa [hj] using hsub_nat l else by simpa [hj] using hs_rem j
    have hp1 : MeasurableSet[ℳ]
        {ω | (s ω).zeroLvl (l + 1) ≤ (s ω).stat + obsInc llrFn iCur (obs ω) ∨
          (s ω).rem l - 1 = 0 ∧ (s ω).zeroLvl l ≤ (s ω).stat + obsInc llrFn iCur (obs ω)} :=
      MeasurableSet.union (measurableSet_le (hs_zero (l + 1)) (hd_i iCur))
        (MeasurableSet.inter ((hsub_nat l) (measurableSet_singleton 0))
          (measurableSet_le (hs_zero l) (hd_i iCur)))
    have hp2 : MeasurableSet[ℳ] {ω | (s ω).zeroLvl l ≤ (s ω).stat + obsInc llrFn iCur (obs ω)} :=
      measurableSet_le (hs_zero l) (hd_i iCur)
    have hzC : Measurable[ℳ] (fun ω ↦ (s ω).zeroLvl l +
        p.a iCur * ((s ω).stat + obsInc llrFn iCur (obs ω) - (s ω).zeroLvl l)) :=
      (hs_zero l).add (measurable_const.mul ((hd_i iCur).sub (hs_zero l)))
    refine measState_ite hp1 (measState_unwind hs_zero hrem' (m - (l + 1)))
      (measState_ite hp2 ⟨hd_i iCur, measurable_const, hs_zero, hrem'⟩
        ⟨hzC, measurable_const, fun j ↦ ?_, fun j ↦ ?_⟩)
    · by_cases hj : j = l - 1 <;> [simpa [hj] using hzC; simpa [hj] using hs_zero j]
    · by_cases hj : j = l - 1 <;> [simp [hj]; simpa [hj] using hrem' j]
  · have hrem' : ∀ j : ℕ, Measurable[ℳ] (fun ω ↦ Function.update (s ω).rem 0 ((s ω).rem 0 - 1) j) :=
      fun j ↦ if hj : j = 0 then by simpa [hj] using hsub_nat 0 else by simpa [hj] using hs_rem j
    have hp0 : MeasurableSet[ℳ] {ω | (s ω).zeroLvl 1 ≤ (s ω).stat + p.μ ∨ (s ω).rem 0 - 1 = 0} :=
      MeasurableSet.union (measurableSet_le (hs_zero 1) (hs_stat.add measurable_const))
        ((hsub_nat 0) (measurableSet_singleton 0))
    exact measState_ite hp0 (measState_unwind hs_zero hrem' (m - 1))
      ⟨hs_stat.add measurable_const, measurable_const, hs_zero, hrem'⟩

private lemma measurable_select_nat {Ω α : Type*} {ℳ : MeasurableSpace Ω} [MeasurableSpace α]
    {idx : Ω → ℕ} (hidx : Measurable[ℳ] idx) {F : ℕ → Ω → α}
    (hF : ∀ l : ℕ, Measurable[ℳ] (F l)) : Measurable[ℳ] (fun ω ↦ F (idx ω) ω) := by
  intro S hS
  have hpre : (fun ω ↦ F (idx ω) ω) ⁻¹' S = ⋃ l : ℕ, idx ⁻¹' {l} ∩ F l ⁻¹' S := by ext ω; simp
  rw [hpre]; exact MeasurableSet.iUnion fun l ↦ (hidx (measurableSet_singleton l)).inter (hF l hS)

theorem measState_stepState {m : ℕ} {𝓧 : Fin m → Type*} [∀ i, MeasurableSpace (𝓧 i)]
    {Ω : Type*} {ℳ : MeasurableSpace Ω} (hm : 2 ≤ m) (p : MERCUSUMParams m)
    {llrFn : ∀ i : Fin m, 𝓧 i → ℝ} (hllr : ∀ i : Fin m, Measurable (llrFn i))
    {s : Ω → MERCUSUMState m} (hs : MeasState ℳ s)
    {obs : Ω → Option ((i : Fin m) × 𝓧 i)} (hobs : Measurable[ℳ] obs) :
    MeasState ℳ (fun ω ↦ stepState hm p llrFn (s ω) (obs ω)) := by
  have hl := fun l ↦ measState_stepAtLevel hm p hllr l hs hobs
  simp only [MeasState, stepState_apply]
  exact ⟨measurable_select_nat hs.2.1 (fun l ↦ (hl l).1),
    measurable_select_nat hs.2.1 (fun l ↦ (hl l).2.1),
    fun j ↦ measurable_select_nat hs.2.1 (fun l ↦ (hl l).2.2.1 j),
    fun j ↦ measurable_select_nat hs.2.1 (fun l ↦ (hl l).2.2.2 j)⟩

theorem measState_mercStateSeq {m : ℕ} {𝓧 : Fin m → Type*} [∀ i, MeasurableSpace (𝓧 i)]
    (hm : 2 ≤ m) (p : MERCUSUMParams m) {llrFn : ∀ i : Fin m, 𝓧 i → ℝ}
    (hllr : ∀ i : Fin m, Measurable (llrFn i)) :
    ∀ k : ℕ, MeasState (infoFiltrationSeq (mercAct hm p llrFn) k)
      (fun ω ↦ mercStateSeq hm p llrFn ω k)
  | 0 => by
    simp only [MeasState, mercStateSeq_zero, mercInitState_stat, mercInitState_lvl,
      mercInitState_zeroLvl, mercInitState_rem]
    exact ⟨measurable_const, measurable_const, fun _ ↦ measurable_const, fun _ ↦ measurable_const⟩
  | k + 1 => by
    rcases measState_mercStateSeq hm p hllr k with ⟨hs, hl, hz, hr⟩
    let ℳ := infoFiltrationSeq (mercAct hm p llrFn) (k + 1)
    have hle : infoFiltrationSeq (mercAct hm p llrFn) k ≤ ℳ := by
      change _ ≤ infoFiltrationSeq (mercAct hm p llrFn) (k + 1)
      rw [infoFiltrationSeq_succ]; exact le_sup_left
    have hobs : Measurable[ℳ] (obsAt (mercAct hm p llrFn) k) := by
      change Measurable[infoFiltrationSeq (mercAct hm p llrFn) (k + 1)] _
      rw [infoFiltrationSeq_succ]; exact Measurable.of_comap_le le_sup_right
    have hstep := measState_stepState (ℳ := ℳ) hm p hllr
      ⟨hs.mono hle le_rfl, hl.mono hle le_rfl,
       fun j ↦ (hz j).mono hle le_rfl, fun j ↦ (hr j).mono hle le_rfl⟩ hobs
    have hseq : (fun ω ↦ mercStateSeq hm p llrFn ω (k + 1)) =
        fun ω ↦ stepState hm p llrFn (mercStateSeq hm p llrFn ω k)
          (obsAt (mercAct hm p llrFn) k ω) := funext fun ω ↦ mercStateSeq_succ hm p llrFn ω k
    rw [hseq]; exact hstep

/-- Causality of `mercAct`: `mercAct hm p llrFn k` is measurable with respect to
`infoFiltrationSeq (mercAct hm p llrFn) k`. -/
theorem measurable_mercAct {m : ℕ} {𝓧 : Fin m → Type*} [∀ i, MeasurableSpace (𝓧 i)]
    (hm : 2 ≤ m) (p : MERCUSUMParams m)
    {llrFn : ∀ i : Fin m, 𝓧 i → ℝ} (hllr : ∀ i : Fin m, Measurable (llrFn i)) (k : ℕ) :
    Measurable[infoFiltrationSeq (mercAct hm p llrFn) k] (mercAct hm p llrFn k) := by
  have hl := (measState_mercStateSeq hm p hllr k).2.1
  have hfun : mercAct hm p llrFn k =
      (fun l : ℕ ↦ if l = 0 then (none : ExpAction m) else some ⟨min (l - 1) (m - 1), by omega⟩) ∘
        (fun ω ↦ (mercStateSeq hm p llrFn ω k).lvl) := by
    funext ω; rw [mercAct_apply, stateAction_apply]; rfl
  rw [hfun]; exact (measurable_of_countable _).comp hl

/-- Measurability of `mercStat n` with respect to `infoFiltrationSeq (mercAct hm p llrFn) n`. -/
theorem measurable_mercStat {m : ℕ} {𝓧 : Fin m → Type*} [∀ i, MeasurableSpace (𝓧 i)]
    (hm : 2 ≤ m) (p : MERCUSUMParams m)
    {llrFn : ∀ i : Fin m, 𝓧 i → ℝ} (hllr : ∀ i : Fin m, Measurable (llrFn i)) (n : ℕ) :
    Measurable[infoFiltrationSeq (mercAct hm p llrFn) n] (mercStat hm p llrFn n) := by
  have hfun : mercStat hm p llrFn n = fun ω ↦ (mercStateSeq hm p llrFn ω n).stat :=
    funext fun ω ↦ mercStat_apply hm p llrFn n ω
  rw [hfun]; exact (measState_mercStateSeq hm p hllr n).1

theorem one_le_mercStopTime {m : ℕ} {𝓧 : Fin m → Type*} (hm : 2 ≤ m) (p : MERCUSUMParams m)
    (llrFn : ∀ i : Fin m, 𝓧 i → ℝ) (ω : ExpSample m 𝓧) :
    1 ≤ mercStopTime hm p llrFn ω := by
  rw [mercStopTime_apply]
  refine le_sInf fun x hx ↦ ?_
  rcases hx with ⟨n, hn, rfl⟩; exact WithTop.coe_le_coe.mpr hn.1

theorem withTop_nat_sInf_image_le_iff {S : Set ℕ} {n : ℕ} :
    sInf ((Nat.cast : ℕ → WithTop ℕ) '' S) ≤ (n : WithTop ℕ) ↔ ∃ k ∈ S, k ≤ n := by
  refine ⟨fun h ↦ ?_, fun ⟨k, hk, hkn⟩ ↦ sInf_le_of_le ⟨k, hk, rfl⟩ (WithTop.coe_le_coe.mpr hkn)⟩
  by_contra hnone; push Not at hnone
  have hle : ((n + 1 : ℕ) : WithTop ℕ) ≤ sInf ((Nat.cast : ℕ → WithTop ℕ) '' S) := by
    refine le_sInf fun x hx ↦ ?_
    rcases hx with ⟨k, hk, rfl⟩; exact WithTop.coe_le_coe.mpr (hnone k hk)
  exact Nat.not_succ_le_self n (WithTop.coe_le_coe.mp (le_trans hle h))

theorem mercStopTime_le_iff {m : ℕ} {𝓧 : Fin m → Type*} (hm : 2 ≤ m) (p : MERCUSUMParams m)
    (llrFn : ∀ i : Fin m, 𝓧 i → ℝ) (n : ℕ) (ω : ExpSample m 𝓧) :
    mercStopTime hm p llrFn ω ≤ (n : WithTop ℕ) ↔
      ∃ k ∈ Finset.Icc 1 n, p.A ≤ mercStat hm p llrFn k ω := by
  rw [mercStopTime_apply, withTop_nat_sInf_image_le_iff]; simp only [Finset.mem_Icc]
  exact ⟨fun ⟨k, hk, hkn⟩ ↦ ⟨k, ⟨hk.1, hkn⟩, hk.2⟩,
    fun ⟨k, ⟨hk1, hkn⟩, hkA⟩ ↦ ⟨k, ⟨hk1, hkA⟩, hkn⟩⟩

theorem isStoppingTime_mercStopTime {m : ℕ} {𝓧 : Fin m → Type*} [∀ i, MeasurableSpace (𝓧 i)]
    (hm : 2 ≤ m) (p : MERCUSUMParams m)
    {llrFn : ∀ i : Fin m, 𝓧 i → ℝ} (hllr : ∀ i : Fin m, Measurable (llrFn i)) :
    IsStoppingTime
      (infoFiltration (mercAct hm p llrFn) (measurable_mercAct hm p hllr))
      (mercStopTime hm p llrFn) := by
  intro n
  change MeasurableSet[infoFiltration (mercAct hm p llrFn) (measurable_mercAct hm p hllr) n]
    {ω : ExpSample m 𝓧 | mercStopTime hm p llrFn ω ≤ (n : WithTop ℕ)}
  have heq :
      {ω : ExpSample m 𝓧 | mercStopTime hm p llrFn ω ≤ (n : WithTop ℕ)} =
        ⋃ k ∈ Finset.Icc 1 n, {ω : ExpSample m 𝓧 | p.A ≤ mercStat hm p llrFn k ω} := by
    ext ω; simp only [Set.mem_iUnion, exists_prop]; exact mercStopTime_le_iff hm p llrFn n ω
  rw [heq, infoFiltration_apply]
  refine Finset.measurableSet_biUnion _ fun k hk ↦ ?_
  simp only [Finset.mem_Icc] at hk
  have hmono : infoFiltrationSeq (mercAct hm p llrFn) k ≤
      infoFiltrationSeq (mercAct hm p llrFn) n := by
    rw [← infoFiltration_apply (mercAct hm p llrFn) (measurable_mercAct hm p hllr) k,
      ← infoFiltration_apply (mercAct hm p llrFn) (measurable_mercAct hm p hllr) n]
    exact (infoFiltration (mercAct hm p llrFn) (measurable_mercAct hm p hllr)).mono hk.2
  exact hmono _ (measurableSet_le measurable_const (measurable_mercStat hm p hllr k))

/-- Causal `Policy m 𝓧` realizing the `m`E-RCUSUM algorithm (`\label{alg:me-rcusum}`). -/
noncomputable def mercPolicy {m : ℕ} {𝓧 : Fin m → Type*} [∀ i, MeasurableSpace (𝓧 i)]
    (hm : 2 ≤ m) (p : MERCUSUMParams m)
    (llrFn : ∀ i : Fin m, 𝓧 i → ℝ) (hllr : ∀ i : Fin m, Measurable (llrFn i)) :
    Policy m 𝓧 where
  act := mercAct hm p llrFn
  act_measurable := measurable_mercAct hm p hllr
  stopTime := mercStopTime hm p llrFn
  one_le_stopTime := one_le_mercStopTime hm p llrFn
  isStoppingTime := isStoppingTime_mercStopTime hm p hllr

theorem mercPolicy_def {m : ℕ} {𝓧 : Fin m → Type*} [∀ i, MeasurableSpace (𝓧 i)]
    (hm : 2 ≤ m) (p : MERCUSUMParams m)
    (llrFn : ∀ i : Fin m, 𝓧 i → ℝ) (hllr : ∀ i : Fin m, Measurable (llrFn i)) :
    mercPolicy hm p llrFn hllr =
      { act := mercAct hm p llrFn, act_measurable := measurable_mercAct hm p hllr,
        stopTime := mercStopTime hm p llrFn, one_le_stopTime := one_le_mercStopTime hm p llrFn,
        isStoppingTime := isStoppingTime_mercStopTime hm p hllr } := by rw [mercPolicy]

@[simp] theorem mercPolicy_act {m : ℕ} {𝓧 : Fin m → Type*} [∀ i, MeasurableSpace (𝓧 i)]
    (hm : 2 ≤ m) (p : MERCUSUMParams m)
    (llrFn : ∀ i : Fin m, 𝓧 i → ℝ) (hllr : ∀ i : Fin m, Measurable (llrFn i)) :
    (mercPolicy hm p llrFn hllr).act = mercAct hm p llrFn := by rw [mercPolicy_def]

@[simp] theorem mercPolicy_stopTime {m : ℕ} {𝓧 : Fin m → Type*} [∀ i, MeasurableSpace (𝓧 i)]
    (hm : 2 ≤ m) (p : MERCUSUMParams m)
    (llrFn : ∀ i : Fin m, 𝓧 i → ℝ) (hllr : ∀ i : Fin m, Measurable (llrFn i)) :
    (mercPolicy hm p llrFn hllr).stopTime = mercStopTime hm p llrFn := by rw [mercPolicy_def]

/-- Canonical `m`E-RCUSUM policy instantiated on a `RobustQCDModel` using the LFL
log-likelihood ratios `MeasureTheory.llr (M.Gbar i) (M.F i)`. -/
noncomputable def mercPolicyOfModel {m : ℕ} {𝓧 : Fin m → Type*} [∀ i, MeasurableSpace (𝓧 i)]
    (M : RobustQCDModel m 𝓧) (p : MERCUSUMParams m) : Policy m 𝓧 :=
  mercPolicy M.hm p (fun i ↦ MeasureTheory.llr (M.Gbar i) (M.F i))
    (fun i ↦ MeasureTheory.measurable_llr (M.Gbar i) (M.F i))

theorem mercPolicyOfModel_def {m : ℕ} {𝓧 : Fin m → Type*} [∀ i, MeasurableSpace (𝓧 i)]
    (M : RobustQCDModel m 𝓧) (p : MERCUSUMParams m) :
    mercPolicyOfModel M p =
      mercPolicy M.hm p (fun i ↦ MeasureTheory.llr (M.Gbar i) (M.F i))
        (fun i ↦ MeasureTheory.measurable_llr (M.Gbar i) (M.F i)) := by rw [mercPolicyOfModel]

@[simp] theorem mercPolicyOfModel_apply {m : ℕ} {𝓧 : Fin m → Type*} [∀ i, MeasurableSpace (𝓧 i)]
    (M : RobustQCDModel m 𝓧) (p : MERCUSUMParams m) :
    mercPolicyOfModel M p =
      mercPolicy M.hm p (fun i ↦ MeasureTheory.llr (M.Gbar i) (M.F i))
        (fun i ↦ MeasureTheory.measurable_llr (M.Gbar i) (M.F i)) := by rw [mercPolicyOfModel]

end ExecutionAndPolicy

end Papers.arxiv_2610_16055
