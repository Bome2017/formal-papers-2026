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

public import Papers.arxiv_2610_16055.ARLFA

/-!
# Top-Zero Renewal Cycles and Single-Cycle Action/Length Bounds for `m`E-RCUSUM

This module develops the Markov restart equivalence (`TopZeroEq`), the first top-zero return
cycle length `mercCycleLenWT : WithTop ℕ`, and the deterministic cycle action-count and
cycle-length bounds used to prove Theorem 3 (`\label{thm:POR}`) in Lubenia and Banerjee,
*Robust Quickest Change Detection with Cost-Efficient Experiment Design and Unknown Post-Change
Model* (`arXiv:2610.16055v1`), under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2610.16055».TopZeroEq`,
  `Papers.«arxiv-2610.16055».mercStateSeq_shift_topZeroEq`,
  `Papers.«arxiv-2610.16055».mercAct_shift_of_top_zero` — Markov restart equivalence whenever
  `mercStateSeq` returns to `(lvl = m, stat = 0)`.
* `Papers.«arxiv-2610.16055».isTopZeroReturn`, `Papers.«arxiv-2610.16055».mercCycleLenWT`,
  `Papers.«arxiv-2610.16055».mercCycleLenWT_spec_of_firstNegPassage_ne_top` — `WithTop ℕ` cycle
  length and finiteness whenever the top-level random walk returns strictly negative.
* `Papers.«arxiv-2610.16055».unitUpperN`, `Papers.«arxiv-2610.16055».mercCycleActCount_bounds`,
  `Papers.«arxiv-2610.16055».mercCycleLenWT_ge_of_goodEvent` — single-cycle action-count bounds
  and lower bound `N_0 ≤ mercCycleLenWT` under unit upper-level budgets `(N_0, 1, ..., 1)`.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology BigOperators

namespace Papers.arxiv_2610_16055

/-! ### Top-Zero Markov Restart Equivalence -/

section TopZeroRestart

private theorem mercStateSeq_zeroLvl_top {m : ℕ} {𝓧 : Fin m → Type*} (hm : 2 ≤ m)
    (p : MERCUSUMParams m) (llrFn : ∀ i : Fin m, 𝓧 i → ℝ) (ω : ExpSample m 𝓧) :
    ∀ n : ℕ, (mercStateSeq hm p llrFn ω n).zeroLvl m = 0
  | 0 => by simp
  | n + 1 => by
    have ih := mercStateSeq_zeroLvl_top hm p llrFn ω n
    have hle := (validSubState_mercStateSeq hm p llrFn ω n).lvl_le
    rw [mercStateSeq_succ, stepState_def, stepAtLevel_def]
    split_ifs with htop hpos
    · dsimp only; split_ifs
      · exact ih
      · dsimp only; rw [Function.update_of_ne (by omega : m ≠ m - 1)]; exact ih
    · dsimp only; split_ifs
      · rw [unwind_zeroLvl]; exact ih
      · exact ih
      · dsimp only
        rw [Function.update_of_ne (by omega : m ≠ (mercStateSeq hm p llrFn ω n).lvl - 1)]
        exact ih
    · dsimp only; split_ifs
      · rw [unwind_zeroLvl]; exact ih
      · exact ih

/-- Observational equivalence between two `m`E-RCUSUM states sharing level, statistic, and all
active ancestor thresholds/budgets above the current level (`zeroLvl m = 0`). -/
def TopZeroEq (m : ℕ) (s₁ s₂ : MERCUSUMState m) : Prop :=
  s₁.zeroLvl m = 0 ∧ s₂.zeroLvl m = 0 ∧
    ((s₁.lvl = m ∧ s₂.lvl = m ∧ s₁.stat = s₂.stat) ∨
      (s₁.lvl < m ∧ s₁.lvl = s₂.lvl ∧ s₁.stat = s₂.stat ∧
        (∀ j : ℕ, s₁.lvl ≤ j → j ≤ m → s₁.zeroLvl j = s₂.zeroLvl j) ∧
        (∀ j : ℕ, s₁.lvl ≤ j → j < m → s₁.rem j = s₂.rem j)))

private theorem topZeroEq_of_top_zero {m : ℕ} {s : MERCUSUMState m}
    (hl : s.lvl = m) (hs : s.stat = 0) (hz : s.zeroLvl m = 0) :
    TopZeroEq m s (mercInitState m) :=
  ⟨hz, mercInitState_zeroLvl m m,
    Or.inl ⟨hl, mercInitState_lvl m, hs.trans (mercInitState_stat m).symm⟩⟩

theorem topZeroEq_lvl_eq {m : ℕ} {s₁ s₂ : MERCUSUMState m} (h : TopZeroEq m s₁ s₂) :
    s₁.lvl = s₂.lvl := by
  rcases h.2.2 with ⟨h1, h2, _⟩ | ⟨_, h1, _, _, _⟩
  · exact h1.trans h2.symm
  · exact h1

theorem topZeroEq_stat_eq {m : ℕ} {s₁ s₂ : MERCUSUMState m} (h : TopZeroEq m s₁ s₂) :
    s₁.stat = s₂.stat := by
  rcases h.2.2 with ⟨_, _, hstat⟩ | ⟨_, _, hstat, _, _⟩ <;> exact hstat

private theorem topZeroEq_unwind {m : ℕ} {z₁ z₂ : ℕ → ℝ} {r₁ r₂ : ℕ → ℕ}
    (hzm₁ : z₁ m = 0) (hzm₂ : z₂ m = 0) :
    ∀ k : ℕ, k ≤ m →
      (∀ j : ℕ, m - k ≤ j → j ≤ m → z₁ j = z₂ j) →
      (∀ j : ℕ, m - k ≤ j → j < m → r₁ j = r₂ j) →
      TopZeroEq m (unwind z₁ r₁ k) (unwind z₂ r₂ k)
  | 0, _, _, _ => by simp [TopZeroEq, unwind_zero, hzm₁, hzm₂]
  | k + 1, hk, hz, hr => by
    rw [unwind_succ, unwind_succ]
    have hidx_ge : m - (k + 1) ≤ m - (k + 1) := le_rfl
    have hidx_lt : m - (k + 1) < m := by omega
    rw [← hr (m - (k + 1)) hidx_ge hidx_lt]
    split_ifs with hpos
    · exact ⟨hzm₁, hzm₂, Or.inr ⟨hidx_lt, rfl, hz _ hidx_ge (le_of_lt hidx_lt),
        fun j hj1 hj2 ↦ hz j hj1 hj2, fun j hj1 hj2 ↦ hr j hj1 hj2⟩⟩
    · exact topZeroEq_unwind hzm₁ hzm₂ k (by omega)
        (fun j hj1 hj2 ↦ hz j (by omega) hj2)
        (fun j hj1 hj2 ↦ hr j (by omega) hj2)

private theorem topZeroEq_stepState {m : ℕ} {𝓧 : Fin m → Type*} (hm : 2 ≤ m)
    (p : MERCUSUMParams m) (llrFn : ∀ i : Fin m, 𝓧 i → ℝ)
    {s₁ s₂ : MERCUSUMState m} (hs : TopZeroEq m s₁ s₂)
    (obs : Option ((i : Fin m) × 𝓧 i)) :
    TopZeroEq m (stepState hm p llrFn s₁ obs) (stepState hm p llrFn s₂ obs) := by
  rcases hs with ⟨hzm₁, hzm₂, hbody⟩
  rw [stepState_def, stepState_def]
  rcases hbody with ⟨hl₁, hl₂, hstat⟩ | ⟨hl_lt, hl_eq, hstat, hz, hr⟩
  · rw [hl₁, hl₂, stepAtLevel_def, stepAtLevel_def]
    simp only [hstat, ↓reduceIte]
    by_cases hd : 0 ≤ s₂.stat + obsInc llrFn ⟨m - 1, by omega⟩ obs
    · simp only [hd, ↓reduceIte]
      exact ⟨hzm₁, hzm₂, Or.inl ⟨rfl, rfl, rfl⟩⟩
    · simp only [hd, ↓reduceIte, TopZeroEq]
      refine ⟨?_, ?_, Or.inr ⟨by omega, trivial, trivial, fun j hj1 hj2 ↦ ?_, fun j hj1 hj2 ↦ ?_⟩⟩
      · rw [Function.update_of_ne (by omega : m ≠ m - 1)]; exact hzm₁
      · rw [Function.update_of_ne (by omega : m ≠ m - 1)]; exact hzm₂
      · by_cases hjm : j = m - 1
        · subst hjm; simp
        · have hjm' : j = m := by omega
          rw [hjm', Function.update_of_ne (by omega : m ≠ m - 1),
            Function.update_of_ne (by omega : m ≠ m - 1), hzm₁, hzm₂]
      · have hjm : j = m - 1 := by omega
        subst hjm; simp
  · have hne_m : s₁.lvl ≠ m := ne_of_lt hl_lt
    rw [← hl_eq, stepAtLevel_def, stepAtLevel_def]
    simp only [hne_m, ↓reduceIte]
    by_cases hl1 : 1 ≤ s₁.lvl
    · have hz_l : s₁.zeroLvl s₁.lvl = s₂.zeroLvl s₁.lvl := hz s₁.lvl le_rfl (le_of_lt hl_lt)
      have hz_l1 : s₁.zeroLvl (s₁.lvl + 1) = s₂.zeroLvl (s₁.lvl + 1) :=
        hz (s₁.lvl + 1) (by omega) (by omega)
      have hr_l : s₁.rem s₁.lvl = s₂.rem s₁.lvl := hr s₁.lvl le_rfl hl_lt
      simp only [hl1, ↓reduceIte, hstat, hz_l, hz_l1, hr_l]
      by_cases hunw :
          s₂.zeroLvl (s₁.lvl + 1) ≤
              s₂.stat + obsInc llrFn ⟨min (s₁.lvl - 1) (m - 1), by omega⟩ obs ∨
            s₂.rem s₁.lvl - 1 = 0 ∧
              s₂.zeroLvl s₁.lvl ≤ s₂.stat + obsInc llrFn ⟨min (s₁.lvl - 1) (m - 1), by omega⟩ obs
      · simp only [hunw, ↓reduceIte]
        refine topZeroEq_unwind hzm₁ hzm₂ (m - (s₁.lvl + 1)) (by omega)
          (fun j hj1 hj2 ↦ hz j (by omega) hj2) (fun j hj1 hj2 ↦ ?_)
        by_cases hjl : j = s₁.lvl
        · omega
        · rw [Function.update_of_ne hjl, Function.update_of_ne hjl]
          exact hr j (by omega) hj2
      · simp only [hunw, ↓reduceIte]
        by_cases hstay :
            s₂.zeroLvl s₁.lvl ≤ s₂.stat + obsInc llrFn ⟨min (s₁.lvl - 1) (m - 1), by omega⟩ obs
        · simp only [hstay, ↓reduceIte, TopZeroEq]
          refine ⟨hzm₁, hzm₂, Or.inr ⟨hl_lt, trivial, trivial, hz, fun j hj1 hj2 ↦ ?_⟩⟩
          by_cases hjl : j = s₁.lvl
          · subst hjl; simp
          · rw [Function.update_of_ne hjl, Function.update_of_ne hjl]
            exact hr j (by omega) hj2
        · simp only [hstay, ↓reduceIte, TopZeroEq]
          refine ⟨?_, ?_,
            Or.inr ⟨by omega, trivial, trivial, fun j hj1 hj2 ↦ ?_, fun j hj1 hj2 ↦ ?_⟩⟩
          · rw [Function.update_of_ne (by omega : m ≠ s₁.lvl - 1)]; exact hzm₁
          · rw [Function.update_of_ne (by omega : m ≠ s₁.lvl - 1)]; exact hzm₂
          · by_cases hjl1 : j = s₁.lvl - 1
            · subst hjl1; simp
            · rw [Function.update_of_ne hjl1, Function.update_of_ne hjl1]
              exact hz j (by omega) hj2
          · by_cases hjl1 : j = s₁.lvl - 1
            · subst hjl1; simp
            · rw [Function.update_of_ne hjl1, Function.update_of_ne hjl1]
              by_cases hjl : j = s₁.lvl
              · subst hjl; simp
              · rw [Function.update_of_ne hjl, Function.update_of_ne hjl]
                exact hr j (by omega) hj2
    · have hl0 : s₁.lvl = 0 := by omega
      have hz_1 : s₁.zeroLvl 1 = s₂.zeroLvl 1 := hz 1 (by omega) (by omega)
      have hr_0 : s₁.rem 0 = s₂.rem 0 := hr 0 (by omega) (by omega)
      simp only [hl1, ↓reduceIte, hstat, hz_1, hr_0]
      by_cases hunw0 : s₂.zeroLvl 1 ≤ s₂.stat + p.μ ∨ s₂.rem 0 - 1 = 0
      · simp only [hunw0, ↓reduceIte]
        refine topZeroEq_unwind hzm₁ hzm₂ (m - 1) (by omega)
          (fun j hj1 hj2 ↦ hz j (by omega) hj2) (fun j hj1 hj2 ↦ ?_)
        have hj0 : j ≠ 0 := by omega
        rw [Function.update_of_ne hj0, Function.update_of_ne hj0]
        exact hr j (by omega) hj2
      · simp only [hunw0, ↓reduceIte, TopZeroEq]
        refine ⟨hzm₁, hzm₂, Or.inr ⟨hl0 ▸ hl_lt, trivial, trivial,
          fun j hj1 hj2 ↦ hz j (by omega) hj2, fun j hj1 hj2 ↦ ?_⟩⟩
        by_cases hj0 : j = 0
        · subst hj0; simp
        · rw [Function.update_of_ne hj0, Function.update_of_ne hj0]
          exact hr j (by omega) hj2

private theorem stateAction_congr_lvl {m : ℕ} (hm : 2 ≤ m) {s₁ s₂ : MERCUSUMState m}
    (hl : s₁.lvl = s₂.lvl) : stateAction hm s₁ = stateAction hm s₂ := by
  simp only [stateAction_apply, hl]

/-- Whenever `mercStateSeq` reaches `(lvl = m, stat = 0)` at step `t₀`, its subsequent trajectory
is `TopZeroEq`-equivalent to the fresh trajectory along the shifted sample path `ω (t₀ + ·)`. -/
theorem mercStateSeq_shift_topZeroEq {m : ℕ} {𝓧 : Fin m → Type*} (hm : 2 ≤ m)
    (p : MERCUSUMParams m) (llrFn : ∀ i : Fin m, 𝓧 i → ℝ) (ω : ExpSample m 𝓧) {t₀ : ℕ}
    (hl : (mercStateSeq hm p llrFn ω t₀).lvl = m)
    (hs : mercStat hm p llrFn t₀ ω = 0) :
    ∀ k : ℕ,
      TopZeroEq m
        (mercStateSeq hm p llrFn ω (t₀ + k))
        (mercStateSeq hm p llrFn (fun j ↦ ω (t₀ + j)) k)
  | 0 => by
    rw [Nat.add_zero, mercStateSeq_zero]
    exact topZeroEq_of_top_zero hl (by rwa [← mercStat_apply])
      (mercStateSeq_zeroLvl_top hm p llrFn ω t₀)
  | k + 1 => by
    have ih := mercStateSeq_shift_topZeroEq hm p llrFn ω hl hs k
    have hadd : t₀ + (k + 1) = (t₀ + k) + 1 := by omega
    have hact := stateAction_congr_lvl hm (topZeroEq_lvl_eq ih)
    rw [hadd, mercStateSeq_succ, mercStateSeq_succ, obsAt_eq_stepObs, obsAt_eq_stepObs,
      mercAct_apply, mercAct_apply, hact]
    exact topZeroEq_stepState hm p llrFn ih _

/-- Shift invariance of `mercAct` after any return to `(lvl = m, stat = 0)`. -/
theorem mercAct_shift_of_top_zero {m : ℕ} {𝓧 : Fin m → Type*} (hm : 2 ≤ m)
    (p : MERCUSUMParams m) (llrFn : ∀ i : Fin m, 𝓧 i → ℝ) (ω : ExpSample m 𝓧) {t₀ : ℕ}
    (hl : (mercStateSeq hm p llrFn ω t₀).lvl = m)
    (hs : mercStat hm p llrFn t₀ ω = 0) (k : ℕ) :
    mercAct hm p llrFn (t₀ + k) ω = mercAct hm p llrFn k (fun j ↦ ω (t₀ + j)) := by
  rw [mercAct_apply, mercAct_apply]
  exact stateAction_congr_lvl hm
    (topZeroEq_lvl_eq (mercStateSeq_shift_topZeroEq hm p llrFn ω hl hs k))

end TopZeroRestart

/-! ### Top-Zero Renewal Cycle Length (`WithTop ℕ`) and Single-Cycle Bounds -/

section CycleLengthAndBounds

/-- Predicate asserting that `m`E-RCUSUM returns to `(lvl = m, stat = 0)` at positive step
`t ≥ 1`. -/
def isTopZeroReturn {m : ℕ} {𝓧 : Fin m → Type*} (hm : 2 ≤ m)
    (p : MERCUSUMParams m) (llrFn : ∀ i : Fin m, 𝓧 i → ℝ) (y : ExpSample m 𝓧)
    (t : ℕ) : Prop :=
  1 ≤ t ∧ (mercStateSeq hm p llrFn y t).lvl = m ∧ mercStat hm p llrFn t y = 0

/-- Definitional unfolding of `isTopZeroReturn`. -/
theorem isTopZeroReturn_def {m : ℕ} {𝓧 : Fin m → Type*} (hm : 2 ≤ m)
    (p : MERCUSUMParams m) (llrFn : ∀ i : Fin m, 𝓧 i → ℝ) (y : ExpSample m 𝓧)
    (t : ℕ) :
    isTopZeroReturn hm p llrFn y t =
      (1 ≤ t ∧ (mercStateSeq hm p llrFn y t).lvl = m ∧ mercStat hm p llrFn t y = 0) := by
  rw [isTopZeroReturn]

/-- Characterization of `isTopZeroReturn`. -/
@[simp]
theorem isTopZeroReturn_iff {m : ℕ} {𝓧 : Fin m → Type*} (hm : 2 ≤ m)
    (p : MERCUSUMParams m) (llrFn : ∀ i : Fin m, 𝓧 i → ℝ) (y : ExpSample m 𝓧)
    (t : ℕ) :
    isTopZeroReturn hm p llrFn y t ↔
      1 ≤ t ∧ (mercStateSeq hm p llrFn y t).lvl = m ∧ mercStat hm p llrFn t y = 0 := by
  rw [isTopZeroReturn_def]

/-- First positive return time to `(lvl = m, stat = 0)` in `WithTop ℕ`. -/
noncomputable def mercCycleLenWT {m : ℕ} {𝓧 : Fin m → Type*} (hm : 2 ≤ m)
    (p : MERCUSUMParams m) (llrFn : ∀ i : Fin m, 𝓧 i → ℝ) (y : ExpSample m 𝓧) :
    WithTop ℕ :=
  sInf ((Nat.cast : ℕ → WithTop ℕ) '' {t : ℕ | isTopZeroReturn hm p llrFn y t})

private theorem withTop_nat_sInf_image_eq_coe_iff {S : Set ℕ} {r : ℕ} :
    sInf ((Nat.cast : ℕ → WithTop ℕ) '' S) = (r : WithTop ℕ) ↔
      r ∈ S ∧ ∀ j ∈ S, r ≤ j := by
  refine ⟨fun h ↦ ?_, fun ⟨hr, hmin⟩ ↦ le_antisymm
    (sInf_le (Set.mem_image_of_mem _ hr))
    (le_sInf fun _ ⟨j, hj, hjeq⟩ ↦ hjeq ▸ WithTop.coe_le_coe.mpr (hmin j hj))⟩
  obtain ⟨k, hk, hkr⟩ := withTop_nat_sInf_image_le_iff.mp (le_of_eq h)
  have hrk : r ≤ k := by
    have h1 : sInf ((Nat.cast : ℕ → WithTop ℕ) '' S) ≤ (k : WithTop ℕ) :=
      sInf_le (Set.mem_image_of_mem _ hk)
    rw [h] at h1
    exact WithTop.coe_le_coe.mp h1
  have hr_eq : r = k := Nat.le_antisymm hrk hkr
  subst hr_eq
  refine ⟨hk, fun j hj ↦ ?_⟩
  have h1 : sInf ((Nat.cast : ℕ → WithTop ℕ) '' S) ≤ (j : WithTop ℕ) :=
    sInf_le (Set.mem_image_of_mem _ hj)
  rw [h] at h1
  exact WithTop.coe_le_coe.mp h1

private theorem withTop_nat_sInf_image_eq_top_iff {S : Set ℕ} :
    sInf ((Nat.cast : ℕ → WithTop ℕ) '' S) = ⊤ ↔ ∀ j : ℕ, j ∉ S := by
  refine ⟨fun h j hj ↦ ?_, fun h ↦ ?_⟩
  · have h1 : sInf ((Nat.cast : ℕ → WithTop ℕ) '' S) ≤ (j : WithTop ℕ) :=
      sInf_le (Set.mem_image_of_mem _ hj)
    rw [h] at h1
    exact WithTop.coe_ne_top (top_le_iff.mp h1)
  · have hemp : S = ∅ := Set.eq_empty_iff_forall_notMem.mpr h
    simp [hemp]

theorem one_le_mercCycleLenWT {m : ℕ} {𝓧 : Fin m → Type*} (hm : 2 ≤ m)
    (p : MERCUSUMParams m) (llrFn : ∀ i : Fin m, 𝓧 i → ℝ) (y : ExpSample m 𝓧) :
    (1 : WithTop ℕ) ≤ mercCycleLenWT hm p llrFn y := by
  rw [mercCycleLenWT]
  refine le_sInf ?_
  rintro _ ⟨t, ht, rfl⟩
  exact WithTop.coe_le_coe.mpr ht.1

theorem mercCycleLenWT_eq_coe_iff {m : ℕ} {𝓧 : Fin m → Type*} (hm : 2 ≤ m)
    (p : MERCUSUMParams m) (llrFn : ∀ i : Fin m, 𝓧 i → ℝ) (y : ExpSample m 𝓧) (t : ℕ) :
    mercCycleLenWT hm p llrFn y = (t : WithTop ℕ) ↔
      isTopZeroReturn hm p llrFn y t ∧ ∀ s < t, ¬ isTopZeroReturn hm p llrFn y s := by
  rw [mercCycleLenWT, withTop_nat_sInf_image_eq_coe_iff]
  simp only [Set.mem_ofPred_eq]
  refine ⟨fun ⟨ht, hmin⟩ ↦ ⟨ht, fun s hs hts ↦ Nat.not_le.mpr hs (hmin s hts)⟩,
    fun ⟨ht, hprev⟩ ↦ ⟨ht, fun j hj ↦ ?_⟩⟩
  by_contra hlt
  push Not at hlt
  exact hprev j hlt hj

theorem mercCycleLenWT_eq_top_iff {m : ℕ} {𝓧 : Fin m → Type*} (hm : 2 ≤ m)
    (p : MERCUSUMParams m) (llrFn : ∀ i : Fin m, 𝓧 i → ℝ) (y : ExpSample m 𝓧) :
    mercCycleLenWT hm p llrFn y = ⊤ ↔ ∀ t : ℕ, ¬ isTopZeroReturn hm p llrFn y t := by
  rw [mercCycleLenWT, withTop_nat_sInf_image_eq_top_iff]
  simp only [Set.mem_ofPred_eq]

theorem mercCycleLenWT_le_iff {m : ℕ} {𝓧 : Fin m → Type*} (hm : 2 ≤ m)
    (p : MERCUSUMParams m) (llrFn : ∀ i : Fin m, 𝓧 i → ℝ) (y : ExpSample m 𝓧) (n : ℕ) :
    mercCycleLenWT hm p llrFn y ≤ (n : WithTop ℕ) ↔
      ∃ t ≤ n, isTopZeroReturn hm p llrFn y t := by
  rw [mercCycleLenWT, withTop_nat_sInf_image_le_iff]
  simp only [Set.mem_ofPred_eq]
  exact ⟨fun ⟨k, hk, hkn⟩ ↦ ⟨k, hkn, hk⟩, fun ⟨t, htn, ht⟩ ↦ ⟨t, ht, htn⟩⟩

private theorem mercStateSeq_top_of_lt_firstNegPassage {m : ℕ} {𝓧 : Fin m → Type*} (hm : 2 ≤ m)
    (p : MERCUSUMParams m) (llrFn : ∀ i : Fin m, 𝓧 i → ℝ) (y : ExpSample m 𝓧) :
    ∀ k : ℕ,
      (k : WithTop ℕ) <
          ProbabilityTheory.firstNegPassage
            (fun j z ↦ llrFn ⟨m - 1, by omega⟩ (z j ⟨m - 1, by omega⟩)) y →
        (mercStateSeq hm p llrFn y k).lvl = m ∧
          mercStat hm p llrFn k y =
            ProbabilityTheory.partialSumProcess
              (fun j z ↦ llrFn ⟨m - 1, by omega⟩ (z j ⟨m - 1, by omega⟩)) k y
  | 0, _ => by simp
  | k + 1, hk => by
    let ZTop : ℕ → ExpSample m 𝓧 → ℝ :=
      fun j z ↦ llrFn ⟨m - 1, by omega⟩ (z j ⟨m - 1, by omega⟩)
    have hk_lt : (k : WithTop ℕ) < ProbabilityTheory.firstNegPassage ZTop y :=
      lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (Nat.lt_succ_self k)) hk.le
    rcases mercStateSeq_top_of_lt_firstNegPassage hm p llrFn y k hk_lt with ⟨hlvl, hstat⟩
    have hnonneg : 0 ≤ ProbabilityTheory.partialSumProcess ZTop (k + 1) y := by
      by_contra hneg
      push Not at hneg
      have hle : ProbabilityTheory.firstNegPassage ZTop y ≤ ((k + 1 : ℕ) : WithTop ℕ) :=
        ProbabilityTheory.firstNegPassage_le_iff.mpr ⟨k + 1, le_rfl, Nat.succ_pos k, hneg⟩
      exact not_lt_of_ge hle hk
    rw [ProbabilityTheory.partialSumProcess_succ, ← hstat] at hnonneg
    rcases mercStateSeq_top_nonneg hm p llrFn y hlvl hnonneg with ⟨hlvl1, hstat1⟩
    exact ⟨hlvl1, by rw [hstat1, hstat, ProbabilityTheory.partialSumProcess_succ]⟩

private theorem mercStateSeq_firstNegPassage_lvl {m : ℕ} {𝓧 : Fin m → Type*} (hm : 2 ≤ m)
    (p : MERCUSUMParams m) (llrFn : ∀ i : Fin m, 𝓧 i → ℝ) (y : ExpSample m 𝓧)
    {σ : ℕ}
    (hσ :
      ProbabilityTheory.firstNegPassage
        (fun j z ↦ llrFn ⟨m - 1, by omega⟩ (z j ⟨m - 1, by omega⟩)) y = (σ : WithTop ℕ)) :
    (mercStateSeq hm p llrFn y σ).lvl = m - 1 := by
  let ZTop : ℕ → ExpSample m 𝓧 → ℝ :=
    fun j z ↦ llrFn ⟨m - 1, by omega⟩ (z j ⟨m - 1, by omega⟩)
  have h1 : (1 : WithTop ℕ) ≤ ProbabilityTheory.firstNegPassage ZTop y :=
    ProbabilityTheory.one_le_firstNegPassage ZTop y
  rw [hσ] at h1
  have hσ1 : 1 ≤ σ := WithTop.coe_le_coe.mp h1
  have hprev_lt : ((σ - 1 : ℕ) : WithTop ℕ) < ProbabilityTheory.firstNegPassage ZTop y := by
    rw [hσ]
    exact WithTop.coe_lt_coe.mpr (Nat.sub_lt hσ1 Nat.zero_lt_one)
  rcases mercStateSeq_top_of_lt_firstNegPassage hm p llrFn y (σ - 1) hprev_lt with ⟨hlvl, hstat⟩
  have hle_σ : ProbabilityTheory.firstNegPassage ZTop y ≤ (σ : WithTop ℕ) := hσ.le
  obtain ⟨k, hkσ, hk1, hk_neg⟩ := ProbabilityTheory.firstNegPassage_le_iff.mp hle_σ
  have hk_eq : k = σ := by
    by_contra hne
    have hlt : k < σ := lt_of_le_of_ne hkσ hne
    have hk_lt : (k : WithTop ℕ) < ProbabilityTheory.firstNegPassage ZTop y := by
      rw [hσ]; exact WithTop.coe_lt_coe.mpr hlt
    have hle_k : ProbabilityTheory.firstNegPassage ZTop y ≤ (k : WithTop ℕ) :=
      ProbabilityTheory.firstNegPassage_le_iff.mpr ⟨k, le_rfl, hk1, hk_neg⟩
    exact not_lt_of_ge hle_k hk_lt
  subst k
  have hσ_eq : σ = (σ - 1) + 1 := (Nat.sub_add_cancel hσ1).symm
  rw [hσ_eq, ProbabilityTheory.partialSumProcess_succ] at hk_neg
  have hk_neg' :
      mercStat hm p llrFn (σ - 1) y + llrFn ⟨m - 1, by omega⟩ (y (σ - 1) ⟨m - 1, by omega⟩) <
        0 := by
    rwa [← hstat] at hk_neg
  change (mercStateSeq hm p llrFn y σ).lvl = m - 1
  rw [hσ_eq]
  exact (mercStateSeq_top_neg hm p llrFn y hlvl hk_neg').1

/-- Whenever the top-experiment random walk turns strictly negative at finite step `σ`,
`mercCycleLenWT` is finite (`= (L : WithTop ℕ)`), satisfies `isTopZeroReturn` at `L`, and obeys
`1 ≤ L ≤ σ + sojournBound p.N (m - 1)`. -/
theorem mercCycleLenWT_spec_of_firstNegPassage_ne_top {m : ℕ} {𝓧 : Fin m → Type*} (hm : 2 ≤ m)
    (p : MERCUSUMParams m) (llrFn : ∀ i : Fin m, 𝓧 i → ℝ) (y : ExpSample m 𝓧)
    (hfin :
      ProbabilityTheory.firstNegPassage
        (fun j z ↦ llrFn ⟨m - 1, by omega⟩ (z j ⟨m - 1, by omega⟩)) y ≠ ⊤) :
    mercCycleLenWT hm p llrFn y ≠ ⊤ ∧
      1 ≤ (mercCycleLenWT hm p llrFn y).untopD (0 : ℕ) ∧
      isTopZeroReturn hm p llrFn y ((mercCycleLenWT hm p llrFn y).untopD (0 : ℕ)) ∧
      (mercCycleLenWT hm p llrFn y).untopD (0 : ℕ) ≤
        (ProbabilityTheory.firstNegPassage
          (fun j z ↦ llrFn ⟨m - 1, by omega⟩ (z j ⟨m - 1, by omega⟩)) y).untopD (0 : ℕ) +
          sojournBound p.N (m - 1) ∧
      ∀ t : ℕ,
        t < (mercCycleLenWT hm p llrFn y).untopD (0 : ℕ) → ¬ isTopZeroReturn hm p llrFn y t := by
  let ZTop : ℕ → ExpSample m 𝓧 → ℝ :=
    fun j z ↦ llrFn ⟨m - 1, by omega⟩ (z j ⟨m - 1, by omega⟩)
  cases hτ : ProbabilityTheory.firstNegPassage ZTop y with
  | top => exact absurd hτ hfin
  | coe σ =>
    have h1 : (1 : WithTop ℕ) ≤ ProbabilityTheory.firstNegPassage ZTop y :=
      ProbabilityTheory.one_le_firstNegPassage ZTop y
    rw [hτ] at h1
    have hσ1 : 1 ≤ σ := WithTop.coe_le_coe.mp h1
    have hlvl_σ : (mercStateSeq hm p llrFn y σ).lvl = m - 1 :=
      mercStateSeq_firstNegPassage_lvl hm p llrFn y hτ
    have hlt_σ : (mercStateSeq hm p llrFn y σ).lvl < m := by omega
    obtain ⟨k, hk, hlvl_k, hstat_k⟩ :=
      exists_top_zero_of_lvl_lt_le_sojournBound hm p llrFn y hlt_σ
    have hret : isTopZeroReturn hm p llrFn y (σ + k) := ⟨by omega, hlvl_k, hstat_k⟩
    have hle_wt : mercCycleLenWT hm p llrFn y ≤ ((σ + k : ℕ) : WithTop ℕ) :=
      (mercCycleLenWT_le_iff hm p llrFn y (σ + k)).mpr ⟨σ + k, le_rfl, hret⟩
    have hne_top : mercCycleLenWT hm p llrFn y ≠ ⊤ :=
      ne_top_of_le_ne_top WithTop.coe_ne_top hle_wt
    cases hL : mercCycleLenWT hm p llrFn y with
    | top => exact absurd hL hne_top
    | coe L =>
      obtain ⟨hL_ret, hL_min⟩ := (mercCycleLenWT_eq_coe_iff hm p llrFn y L).mp hL
      rw [hL] at hle_wt
      have hL_le : L ≤ σ + k := WithTop.coe_le_coe.mp hle_wt
      simp only [WithTop.untopD_coe, ne_eq, WithTop.coe_ne_top, not_false_eq_true, true_and]
      exact ⟨hL_ret.1, hL_ret, hL_le.trans (Nat.add_le_add_left hk σ), hL_min⟩

/-- Unit upper-truncation budgets `N_0 = N₀` and `N_1 = ... = N_{m-1} = 1`. -/
def unitUpperN {m : ℕ} (hm : 2 ≤ m) (N₀ : ℕ) : Fin m → ℕ :=
  Function.update (fun _ : Fin m ↦ 1) ⟨0, by omega⟩ N₀

theorem unitUpperN_zero {m : ℕ} (hm : 2 ≤ m) (N₀ : ℕ) :
    unitUpperN hm N₀ ⟨0, by omega⟩ = N₀ := by
  simp [unitUpperN]

theorem unitUpperN_of_pos {m : ℕ} (hm : 2 ≤ m) (N₀ : ℕ) {j : Fin m} (hj : 0 < j.val) :
    unitUpperN hm N₀ j = 1 := by
  have hne : j ≠ ⟨0, by omega⟩ := fun h ↦ by simp [h] at hj
  simp [unitUpperN, hne]

theorem sojournBound_unitUpperN {m : ℕ} (hm : 2 ≤ m) (N₀ : ℕ) :
    ∀ {j : ℕ}, j < m → sojournBound (unitUpperN hm N₀) j = j + N₀
  | 0, hj => by rw [sojournBound_zero _ hj, unitUpperN_zero hm N₀, zero_add]
  | j + 1, hj => by
    rw [sojournBound_succ _ j hj, unitUpperN_of_pos hm N₀ (by simp),
      sojournBound_unitUpperN hm N₀ (by omega)]
    ring

private theorem stepState_unitUpperN_sublevel {m : ℕ} {𝓧 : Fin m → Type*} (hm : 2 ≤ m)
    {p : MERCUSUMParams m} {N₀ : ℕ} (hN : p.N = unitUpperN hm N₀)
    (llrFn : ∀ i : Fin m, 𝓧 i → ℝ) {s : MERCUSUMState m} (hs : ValidSubState p s)
    (hl1 : 1 ≤ s.lvl) (hl2 : s.lvl < m) (obs : Option ((i : Fin m) × 𝓧 i)) :
    ((stepState hm p llrFn s obs).lvl = m ∧ (stepState hm p llrFn s obs).stat = 0) ∨
      (stepState hm p llrFn s obs).lvl + 1 = s.lvl := by
  rcases hs.rem_bounds hl2 with ⟨hrem_pos, hrem_le, hrem_above⟩
  have hN_l : p.N ⟨s.lvl, hl2⟩ = 1 := by
    rw [hN]; exact unitUpperN_of_pos hm N₀ (by simp; omega)
  have hrem_eq : s.rem s.lvl = 1 := by omega
  have hne_m : s.lvl ≠ m := ne_of_lt hl2
  rw [stepState_def, stepAtLevel_def]
  simp only [hne_m, ↓reduceIte, hl1]
  set r' := s.rem s.lvl - 1
  set rem' := Function.update s.rem s.lvl r'
  have hr'_zero : r' = 0 := by omega
  split_ifs with hunw hstay
  · set u := unwind s.zeroLvl rem' (m - (s.lvl + 1))
    by_cases hutop : u.lvl = m
    · exact Or.inl ⟨hutop, unwind_stat_eq_zero_of_lvl_eq_top s.zeroLvl rem' (by omega) hutop⟩
    · exfalso
      have hu_lt : u.lvl < m := lt_of_le_of_ne (unwind_lvl_le s.zeroLvl rem' _) hutop
      have hu_ge : s.lvl + 1 ≤ u.lvl := by
        have h1 : m - (m - (s.lvl + 1)) ≤ u.lvl := le_unwind_lvl s.zeroLvl rem' (by omega); omega
      rcases unwind_sublevel_props s.zeroLvl rem' hu_lt with ⟨hu_pos, _⟩
      dsimp only [rem'] at hu_pos
      rw [Function.update_of_ne (by omega : u.lvl ≠ s.lvl)] at hu_pos
      have habove := hrem_above u.lvl (by omega) hu_lt
      have hN_u : p.N ⟨u.lvl, hu_lt⟩ = 1 := by
        rw [hN]; exact unitUpperN_of_pos hm N₀ (by simp; omega)
      omega
  · exfalso
    exact hunw (Or.inr ⟨hr'_zero, hstay⟩)
  · right
    dsimp only
    omega

/-- Under unit upper-level truncation budgets `unitUpperN hm N₀`, within a single top-zero renewal
cycle the top experiment `m - 1` is selected at most `firstNegPassage` times and every non-top
experiment `i ≠ m - 1` is selected at most once. -/
theorem mercCycleActCount_bounds {m : ℕ} {𝓧 : Fin m → Type*} (hm : 2 ≤ m)
    {p : MERCUSUMParams m} {N₀ : ℕ} (hN : p.N = unitUpperN hm N₀)
    (llrFn : ∀ i : Fin m, 𝓧 i → ℝ) (y : ExpSample m 𝓧)
    (hfin :
      ProbabilityTheory.firstNegPassage
        (fun j z ↦ llrFn ⟨m - 1, by omega⟩ (z j ⟨m - 1, by omega⟩)) y ≠ ⊤) :
    (∑ j ∈ Finset.range ((mercCycleLenWT hm p llrFn y).untopD 0),
        (if mercAct hm p llrFn j y = some ⟨m - 1, by omega⟩ then (1 : ℝ) else 0)) ≤
      (((ProbabilityTheory.firstNegPassage
        (fun j z ↦ llrFn ⟨m - 1, by omega⟩ (z j ⟨m - 1, by omega⟩)) y).untopD 0 : ℕ) : ℝ) ∧
    ∀ i : Fin m, i ≠ ⟨m - 1, by omega⟩ →
      (∑ j ∈ Finset.range ((mercCycleLenWT hm p llrFn y).untopD 0),
        (if mercAct hm p llrFn j y = some i then (1 : ℝ) else 0)) ≤ 1 := by
  let ZTop : ℕ → ExpSample m 𝓧 → ℝ :=
    fun j z ↦ llrFn ⟨m - 1, by omega⟩ (z j ⟨m - 1, by omega⟩)
  rcases mercCycleLenWT_spec_of_firstNegPassage_ne_top hm p llrFn y hfin with
    ⟨hne_top, _, _, _, hL_min⟩
  cases hτ : ProbabilityTheory.firstNegPassage ZTop y with
  | top => exact absurd hτ hfin
  | coe σ =>
    cases hL_eq : mercCycleLenWT hm p llrFn y with
    | top => exact absurd hL_eq hne_top
    | coe L =>
      rw [hL_eq] at hL_min
      change ∀ t < L, ¬ isTopZeroReturn hm p llrFn y t at hL_min
      change (∑ j ∈ Finset.range L,
          (if mercAct hm p llrFn j y = some ⟨m - 1, by omega⟩ then (1 : ℝ) else 0)) ≤ (σ : ℝ) ∧
        ∀ i : Fin m, i ≠ ⟨m - 1, by omega⟩ →
          (∑ j ∈ Finset.range L,
            (if mercAct hm p llrFn j y = some i then (1 : ℝ) else 0)) ≤ 1
      by_cases hLσ : L ≤ σ
      · refine ⟨?_, fun i hi ↦ ?_⟩
        · calc
            ∑ j ∈ Finset.range L,
                (if mercAct hm p llrFn j y = some ⟨m - 1, by omega⟩ then (1 : ℝ) else 0)
                ≤ ∑ _ ∈ Finset.range L, (1 : ℝ) :=
                  Finset.sum_le_sum fun j _ ↦ by split_ifs <;> norm_num
            _ = (L : ℝ) := by simp
            _ ≤ (σ : ℝ) := Nat.cast_le.mpr hLσ
        · have hzero :
              ∑ j ∈ Finset.range L,
                (if mercAct hm p llrFn j y = some i then (1 : ℝ) else 0) = 0 := by
            refine Finset.sum_eq_zero fun j hj ↦ ?_
            have hjσ : (j : WithTop ℕ) < ProbabilityTheory.firstNegPassage ZTop y := by
              rw [hτ]; exact WithTop.coe_lt_coe.mpr ((Finset.mem_range.mp hj).trans_le hLσ)
            have htop := (mercStateSeq_top_of_lt_firstNegPassage hm p llrFn y j hjσ).1
            have hne : mercAct hm p llrFn j y ≠ some i := by
              rw [mercAct_apply, stateAction_of_lvl_eq_top hm htop]
              intro heq
              exact hi (Option.some.inj heq).symm
            exact ite_eq_right_iff.mpr fun h ↦ absurd h hne
          rw [hzero]; exact zero_le_one
      · push Not at hLσ
        have hlvl_σ : (mercStateSeq hm p llrFn y σ).lvl = m - 1 :=
          mercStateSeq_firstNegPassage_lvl hm p llrFn y hτ
        have hsub_lt : ∀ j : ℕ, σ ≤ j → j < L → (mercStateSeq hm p llrFn y j).lvl < m := by
          intro j hσj hjL
          obtain ⟨d, rfl⟩ : ∃ d : ℕ, j = σ + d := ⟨j - σ, by omega⟩
          induction d with
          | zero => rw [Nat.add_zero, hlvl_σ]; omega
          | succ d ih =>
            have ih' := ih (by omega) (by omega)
            by_contra hnot
            have htop : (mercStateSeq hm p llrFn y (σ + d + 1)).lvl = m :=
              le_antisymm (validSubState_mercStateSeq hm p llrFn y (σ + d + 1)).lvl_le
                (not_lt.mp hnot)
            have hstat0 := mercStat_eq_zero_of_lvl_lt_succ_top hm p llrFn y ih' htop
            exact hL_min (σ + d + 1) (by omega) ⟨by omega, htop, hstat0⟩
        refine ⟨?_, fun i hi ↦ ?_⟩
        · rw [← Finset.sum_range_add_sum_Ico _ hLσ.le]
          have htail0 :
              ∑ j ∈ Finset.Ico σ L,
                (if mercAct hm p llrFn j y = some ⟨m - 1, by omega⟩ then (1 : ℝ) else 0) = 0 := by
            refine Finset.sum_eq_zero fun j hj ↦ ?_
            simp only [Finset.mem_Ico] at hj
            have hlt := hsub_lt j hj.1 hj.2
            have hne : mercAct hm p llrFn j y ≠ some ⟨m - 1, by omega⟩ := by
              rw [mercAct_apply, stateAction_apply]
              by_cases h0 : (mercStateSeq hm p llrFn y j).lvl = 0
              · simp only [h0, ↓reduceIte]; simp
              · simp only [h0, ↓reduceIte]
                intro heq
                have hval : min ((mercStateSeq hm p llrFn y j).lvl - 1) (m - 1) = m - 1 :=
                  congrArg Fin.val (Option.some.inj heq)
                omega
            exact ite_eq_right_iff.mpr fun h ↦ absurd h hne
          rw [htail0, add_zero]
          calc
            ∑ j ∈ Finset.range σ,
                (if mercAct hm p llrFn j y = some ⟨m - 1, by omega⟩ then (1 : ℝ) else 0)
                ≤ ∑ _ ∈ Finset.range σ, (1 : ℝ) :=
                  Finset.sum_le_sum fun j _ ↦ by split_ifs <;> norm_num
            _ = (σ : ℝ) := by simp
        · rw [← Finset.sum_range_add_sum_Ico _ hLσ.le]
          have hhead0 :
              ∑ j ∈ Finset.range σ,
                (if mercAct hm p llrFn j y = some i then (1 : ℝ) else 0) = 0 := by
            refine Finset.sum_eq_zero fun j hj ↦ ?_
            have hjσ : (j : WithTop ℕ) < ProbabilityTheory.firstNegPassage ZTop y := by
              rw [hτ]; exact WithTop.coe_lt_coe.mpr (Finset.mem_range.mp hj)
            have htop := (mercStateSeq_top_of_lt_firstNegPassage hm p llrFn y j hjσ).1
            have hne : mercAct hm p llrFn j y ≠ some i := by
              rw [mercAct_apply, stateAction_of_lvl_eq_top hm htop]
              intro heq
              exact hi (Option.some.inj heq).symm
            exact ite_eq_right_iff.mpr fun h ↦ absurd h hne
          rw [hhead0, zero_add]
          have hdec :
              ∀ j : ℕ, σ ≤ j → j + 1 < L →
                1 ≤ (mercStateSeq hm p llrFn y (j + 1)).lvl →
                (mercStateSeq hm p llrFn y (j + 1)).lvl + 1 =
                  (mercStateSeq hm p llrFn y j).lvl := by
            intro j hσj hj1L hpos1
            have hlt_j := hsub_lt j hσj (by omega)
            have hpos_j : 1 ≤ (mercStateSeq hm p llrFn y j).lvl := by
              by_contra h0
              have hj0 : (mercStateSeq hm p llrFn y j).lvl = 0 := by omega
              rw [mercStateSeq_succ, stepState_zero hm p llrFn hj0] at hpos1
              dsimp only at hpos1
              split_ifs at hpos1 with hunw
              · set u := unwind (mercStateSeq hm p llrFn y j).zeroLvl _ (m - 1)
                by_cases hutop : u.lvl = m
                · have hlt1 := hsub_lt (j + 1) (by omega) hj1L
                  have htop1 : (mercStateSeq hm p llrFn y (j + 1)).lvl = m := by
                    rw [mercStateSeq_succ, stepState_zero hm p llrFn hj0]
                    dsimp only
                    simp only [hunw, ↓reduceIte]
                    exact hutop
                  exact False.elim (hlt1.ne htop1)
                · exfalso
                  have hu_lt : u.lvl < m := lt_of_le_of_ne (unwind_lvl_le _ _ _) hutop
                  have hu_ge : 1 ≤ u.lvl := by
                    have h1 : m - (m - 1) ≤ u.lvl := le_unwind_lvl _ _ (by omega); omega
                  rcases unwind_sublevel_props _ _ hu_lt with ⟨hu_pos, _⟩
                  rw [Function.update_of_ne (by omega : u.lvl ≠ 0)] at hu_pos
                  have habove := ((validSubState_mercStateSeq hm p llrFn y j).rem_bounds hlt_j).2.2
                    u.lvl (by omega) hu_lt
                  have hN_u : p.N ⟨u.lvl, hu_lt⟩ = 1 := by
                    rw [hN]; exact unitUpperN_of_pos hm N₀ (by simp; omega)
                  omega
              · simp at hpos1
            have hstep := stepState_unitUpperN_sublevel hm hN llrFn
              (validSubState_mercStateSeq hm p llrFn y j) hpos_j hlt_j
              (obsAt (mercAct hm p llrFn) j y)
            rw [← mercStateSeq_succ] at hstep
            rcases hstep with ⟨htop1, _⟩ | hsucc
            · exact False.elim ((hsub_lt (j + 1) (by omega) hj1L).ne htop1)
            · exact hsucc
          have hi_lt : i.val < m - 1 := by
            have := i.isLt
            have hne : i.val ≠ m - 1 := fun h ↦ hi (Fin.ext h)
            omega
          have hatmost :
              ∀ (a b : ℕ), σ ≤ a → a ≤ b → b ≤ L →
                (∑ j ∈ Finset.Ico a b,
                  (if mercAct hm p llrFn j y = some i then (1 : ℝ) else 0)) ≤ 1 := by
            intro a b ha hab hbL
            obtain ⟨d, rfl⟩ : ∃ d : ℕ, b = a + d := ⟨b - a, by omega⟩
            induction d with
            | zero => simp
            | succ d ih =>
              rw [← Nat.add_assoc, Finset.sum_Ico_succ_top (by omega)]
              by_cases hhit : mercAct hm p llrFn (a + d) y = some i
              · have had_lvl : (mercStateSeq hm p llrFn y (a + d)).lvl = i.val + 1 := by
                  rw [mercAct_apply, stateAction_apply] at hhit
                  by_cases h0 : (mercStateSeq hm p llrFn y (a + d)).lvl = 0
                  · simp only [h0, ↓reduceIte] at hhit; simp at hhit
                  · simp only [h0, ↓reduceIte] at hhit
                    have hval :
                        min ((mercStateSeq hm p llrFn y (a + d)).lvl - 1) (m - 1) = i.val :=
                      congrArg Fin.val (Option.some.inj hhit)
                    omega
                have hzero_prev :
                    ∑ j ∈ Finset.Ico a (a + d),
                      (if mercAct hm p llrFn j y = some i then (1 : ℝ) else 0) = 0 := by
                  refine Finset.sum_eq_zero fun j hj ↦ ?_
                  simp only [Finset.mem_Ico] at hj
                  have hstrict :
                      ∀ k : ℕ, j + k ≤ a + d →
                        (mercStateSeq hm p llrFn y (a + d)).lvl + (a + d - (j + k)) =
                          (mercStateSeq hm p llrFn y (j + k)).lvl := by
                    intro k hk
                    obtain ⟨r, hr⟩ : ∃ r : ℕ, a + d = (j + k) + r := ⟨a + d - (j + k), by omega⟩
                    induction r generalizing k with
                    | zero => simp [hr]
                    | succ r ihr =>
                      have hk1 : j + (k + 1) ≤ a + d := by omega
                      have ihr' := ihr (k + 1) hk1 (by omega)
                      have hpos_mid : 1 ≤ (mercStateSeq hm p llrFn y (j + (k + 1))).lvl := by omega
                      have hadd1 : j + k + 1 = j + (k + 1) := by omega
                      have hpos_mid' : 1 ≤ (mercStateSeq hm p llrFn y (j + k + 1)).lvl :=
                        hadd1 ▸ hpos_mid
                      have hd1 := hdec (j + k) (by omega) (by omega) hpos_mid'
                      rw [hadd1] at hd1
                      omega
                  have hgt := hstrict 0 (by omega)
                  rw [Nat.add_zero] at hgt
                  have hne : mercAct hm p llrFn j y ≠ some i := by
                    rw [mercAct_apply, stateAction_apply]
                    by_cases h0 : (mercStateSeq hm p llrFn y j).lvl = 0
                    · simp only [h0, ↓reduceIte]; simp
                    · simp only [h0, ↓reduceIte]
                      intro heq
                      have hval : min ((mercStateSeq hm p llrFn y j).lvl - 1) (m - 1) = i.val :=
                        congrArg Fin.val (Option.some.inj heq)
                      omega
                  exact ite_eq_right_iff.mpr fun h ↦ absurd h hne
                rw [hzero_prev, zero_add]; simp only [hhit, ↓reduceIte]; exact le_rfl
              · simp only [hhit, ↓reduceIte, add_zero]
                exact ih (by omega) (by omega)
          exact hatmost σ L le_rfl hLσ.le le_rfl

/-- Under unit upper-level truncation budgets `unitUpperN hm N₀` and `μ = δ / (2 N₀)`, whenever
each experiment `i` experiences an initial negative excursion `llrFn i (y (m - 1 - i) i) ≤ -δ`,
the first top-zero cycle length is finite and at least `m + N₀ ≥ N₀`. -/
theorem mercCycleLenWT_ge_of_goodEvent {m : ℕ} {𝓧 : Fin m → Type*} (hm : 2 ≤ m)
    {p : MERCUSUMParams m} {N₀ : ℕ} {δ : ℝ} (hN₀ : 1 ≤ N₀) (hδ : 0 < δ)
    (ha : p.a = fun _ ↦ 1) (hN : p.N = unitUpperN hm N₀) (hμ : p.μ = δ / (2 * (N₀ : ℝ)))
    (llrFn : ∀ i : Fin m, 𝓧 i → ℝ) (y : ExpSample m 𝓧)
    (hy : ∀ i : Fin m, llrFn i (y (m - 1 - i.val) i) ≤ -δ) :
    mercCycleLenWT hm p llrFn y ≠ ⊤ ∧
      (N₀ : ℝ) ≤ (((mercCycleLenWT hm p llrFn y).untopD 0 : ℕ) : ℝ) := by
  have hdown :
      ∀ r : ℕ, r ≤ m →
        (mercStateSeq hm p llrFn y r).lvl = m - r ∧
        mercStat hm p llrFn r y ≤ -(r : ℝ) * δ ∧
        (r < m →
          (mercStateSeq hm p llrFn y r).zeroLvl (m - r) = mercStat hm p llrFn r y ∧
          (1 ≤ r →
            (mercStateSeq hm p llrFn y r).zeroLvl (m - r) <
              (mercStateSeq hm p llrFn y r).zeroLvl (m - r + 1))) ∧
        (r = m →
          mercStat hm p llrFn m y ≤ (mercStateSeq hm p llrFn y m).zeroLvl 1 - δ ∧
          (mercStateSeq hm p llrFn y m).rem 0 = N₀) := by
    intro r hr
    induction r with
    | zero =>
      refine ⟨by simp, by simp, fun _ ↦ ⟨by simp, fun h ↦ by omega⟩, fun h ↦ by omega⟩
    | succ r ih =>
      rcases ih (by omega) with ⟨hlvl_r, hstat_r, hzero_r, _⟩
      let iCur : Fin m := ⟨m - 1 - r, by omega⟩
      have hy_i : llrFn iCur (y r iCur) ≤ -δ := by
        have hidx : m - 1 - iCur.val = r := by dsimp [iCur]; omega
        simpa [hidx] using hy iCur
      by_cases hr0 : r = 0
      · subst hr0
        have hlvl0 : (mercStateSeq hm p llrFn y 0).lvl = m := by simp
        have hidx_eq : (⟨m - 1, by omega⟩ : Fin m) = iCur := by ext; rfl
        have hd_neg :
            mercStat hm p llrFn 0 y + llrFn ⟨m - 1, by omega⟩ (y 0 ⟨m - 1, by omega⟩) < 0 := by
          simp only [mercStat_zero, zero_add]
          rw [hidx_eq]; linarith
        rcases mercStateSeq_top_neg hm p llrFn y hlvl0 hd_neg with ⟨hlvl1, hstat1⟩
        have ha1 : p.a ⟨m - 1, by omega⟩ = 1 := by rw [ha]
        rw [ha1, one_mul, mercStat_zero, zero_add] at hstat1
        have hstat1_le : mercStat hm p llrFn 1 y ≤ -((1 : ℕ) : ℝ) * δ := by
          rw [hstat1, hidx_eq]; push_cast; linarith
        have hobs0 : obsAt (mercAct hm p llrFn) 0 y =
            some ⟨⟨m - 1, by omega⟩, y 0 ⟨m - 1, by omega⟩⟩ := by
          rw [obsAt_apply, mercAct_apply, stateAction_of_lvl_eq_top hm hlvl0]
        have hd_neg' : (mercStateSeq hm p llrFn y 0).stat +
            obsInc llrFn ⟨m - 1, by omega⟩ (obsAt (mercAct hm p llrFn) 0 y) < 0 := by
          rw [hobs0, obsInc_some_self, ← mercStat_apply]
          exact hd_neg
        have hzero1 : (mercStateSeq hm p llrFn y 1).zeroLvl (m - 1) = mercStat hm p llrFn 1 y := by
          rw [mercStat_apply, mercStateSeq_succ, stepState_top_neg hm p llrFn hlvl0 hd_neg', hobs0]
          simp
        have hlt_top1 :
            (mercStateSeq hm p llrFn y 1).zeroLvl (m - 1) <
              (mercStateSeq hm p llrFn y 1).zeroLvl (m - 1 + 1) := by
          have hm1 : m - 1 + 1 = m := by omega
          rw [hzero1, hm1, mercStateSeq_zeroLvl_top]
          linarith [show -((1 : ℕ) : ℝ) * δ < 0 by push_cast; linarith]
        refine ⟨by simpa using hlvl1, hstat1_le, fun _ ↦ ⟨hzero1, fun _ ↦ hlt_top1⟩,
          fun h ↦ by omega⟩
      · rcases hzero_r (by omega) with ⟨hz_eq, hz_lt_above⟩
        have hlt_above := hz_lt_above (by omega)
        have hact_r : mercAct hm p llrFn r y = some iCur := by
          rw [mercAct_apply, stateAction_of_lvl_sub hm (by omega) (by omega)]
          congr 1; ext; dsimp [iCur]; omega
        have hobs_r : obsAt (mercAct hm p llrFn) r y = some ⟨iCur, y r iCur⟩ :=
          obsAt_eq_some hact_r
        have hd_lt_z :
            (mercStateSeq hm p llrFn y r).stat +
              obsInc llrFn iCur (obsAt (mercAct hm p llrFn) r y) <
              (mercStateSeq hm p llrFn y r).zeroLvl (m - r) := by
          rw [hobs_r, obsInc_some_self, hz_eq, mercStat_apply]; linarith
        have hd_lt_above :
            (mercStateSeq hm p llrFn y r).stat +
              obsInc llrFn iCur (obsAt (mercAct hm p llrFn) r y) <
              (mercStateSeq hm p llrFn y r).zeroLvl (m - r + 1) :=
          hd_lt_z.trans hlt_above
        have hstep_r :
            mercStateSeq hm p llrFn y (r + 1) =
              let s := mercStateSeq hm p llrFn y r
              let d₁ := s.stat + llrFn iCur (y r iCur)
              let z := s.zeroLvl (m - r)
              let r' := s.rem (m - r) - 1
              let rem' := Function.update s.rem (m - r) r'
              let zChild := z + p.a iCur * (d₁ - z)
              { stat := zChild, lvl := m - r - 1,
                zeroLvl := Function.update s.zeroLvl (m - r - 1) zChild,
                rem := Function.update rem' (m - r - 1) (p.N iCur) } := by
          have hm_r_ne : ¬ (m - r = m) := by omega
          have hm_r_pos : 1 ≤ m - r := by omega
          have hmin_eq' : (⟨min (m - r - 1) (m - 1), by omega⟩ : Fin m) = iCur := by
            ext; dsimp [iCur]; omega
          rw [mercStateSeq_succ, stepState_def, stepAtLevel_def, hlvl_r]
          simp only [hm_r_ne, hm_r_pos, ↓reduceIte]
          rw [hmin_eq', hobs_r, obsInc_some_self]
          rw [hobs_r, obsInc_some_self] at hd_lt_above hd_lt_z
          simp only [not_le_of_gt hd_lt_z, not_le_of_gt hd_lt_above,
            and_false, or_false, ↓reduceIte]
        have ha_i : p.a iCur = 1 := by rw [ha]
        have hstat_r1 :
            mercStat hm p llrFn (r + 1) y = mercStat hm p llrFn r y + llrFn iCur (y r iCur) := by
          rw [mercStat_apply, hstep_r]
          dsimp only
          rw [ha_i, one_mul, hz_eq, mercStat_apply]
          ring
        have hstat_r1_le : mercStat hm p llrFn (r + 1) y ≤ -((r + 1 : ℕ) : ℝ) * δ := by
          rw [hstat_r1]; push_cast; linarith
        refine ⟨?_, hstat_r1_le, fun hr1_lt ↦ ?_, fun hr1_eq ↦ ?_⟩
        · rw [hstep_r]; dsimp only; omega
        · have hz_r1 :
              (mercStateSeq hm p llrFn y (r + 1)).zeroLvl (m - (r + 1)) =
                mercStat hm p llrFn (r + 1) y := by
            have hm_eq : m - (r + 1) = m - r - 1 := by omega
            rw [mercStat_apply, hstep_r, hm_eq]; simp
          have hz_above_r1 :
              (mercStateSeq hm p llrFn y (r + 1)).zeroLvl (m - (r + 1) + 1) =
                (mercStateSeq hm p llrFn y r).zeroLvl (m - r) := by
            have hm_eq : m - (r + 1) + 1 = m - r := by omega
            rw [hstep_r, hm_eq]
            dsimp only
            rw [Function.update_of_ne (by omega : m - r ≠ m - r - 1)]
          refine ⟨hz_r1, fun _ ↦ ?_⟩
          rw [hz_r1, hz_above_r1, hz_eq, hstat_r1]
          linarith
        · have hm_eq1 : m - r - 1 = 0 := by omega
          have hm_eq2 : m - r = 1 := by omega
          have hz1_m :
              (mercStateSeq hm p llrFn y (r + 1)).zeroLvl 1 =
                (mercStateSeq hm p llrFn y r).zeroLvl (m - r) := by
            rw [hstep_r, hm_eq2]
            dsimp only
            rw [Function.update_of_ne (by decide : (1 : ℕ) ≠ 1 - 1)]
          have hrem0_m : (mercStateSeq hm p llrFn y (r + 1)).rem 0 = N₀ := by
            rw [hstep_r, ← hm_eq1]
            dsimp only
            rw [Function.update_self]
            have hi0 : iCur = ⟨0, by omega⟩ := by ext; dsimp [iCur]; omega
            rw [hi0, hN, unitUpperN_zero hm N₀]
          have hm_seq : mercStateSeq hm p llrFn y m = mercStateSeq hm p llrFn y (r + 1) := by
            rw [hr1_eq]
          have hm_stat : mercStat hm p llrFn m y = mercStat hm p llrFn (r + 1) y := by
            rw [mercStat_apply, mercStat_apply, hr1_eq]
          refine ⟨?_, by rwa [hm_seq]⟩
          rw [hm_seq, hm_stat, hz1_m, hz_eq, hstat_r1]
          linarith
  rcases hdown m le_rfl with ⟨hlvl_m, _, _, hm_props⟩
  rcases hm_props rfl with ⟨hstat_m_le, hrem0_m⟩
  have hstay0 :
      ∀ t : ℕ, t < N₀ →
        (mercStateSeq hm p llrFn y (m + t)).lvl = 0 ∧
        (mercStateSeq hm p llrFn y (m + t)).rem 0 = N₀ - t ∧
        mercStat hm p llrFn (m + t) y = mercStat hm p llrFn m y + (t : ℝ) * p.μ ∧
        (mercStateSeq hm p llrFn y (m + t)).zeroLvl 1 =
          (mercStateSeq hm p llrFn y m).zeroLvl 1 := by
    intro t ht
    induction t with
    | zero => exact ⟨by simpa using hlvl_m, by simpa using hrem0_m, by simp, rfl⟩
    | succ t ih =>
      rcases ih (by omega) with ⟨hlvl_t, hrem_t, hstat_t, hzero1_t⟩
      have hadd : m + (t + 1) = (m + t) + 1 := by omega
      have hrem_sub : (mercStateSeq hm p llrFn y (m + t)).rem 0 - 1 ≠ 0 := by omega
      have hN₀_pos : (0 : ℝ) < (N₀ : ℝ) := Nat.cast_pos.mpr (by omega)
      have hμ_bound : ((t + 1 : ℕ) : ℝ) * p.μ ≤ δ / 2 := by
        rw [hμ]
        have ht_le : ((t + 1 : ℕ) : ℝ) ≤ (N₀ : ℝ) := Nat.cast_le.mpr (by omega)
        calc
          ((t + 1 : ℕ) : ℝ) * (δ / (2 * (N₀ : ℝ)))
              ≤ (N₀ : ℝ) * (δ / (2 * (N₀ : ℝ))) :=
                mul_le_mul_of_nonneg_right ht_le (by positivity)
          _ = δ / 2 := by field_simp [hN₀_pos.ne']
      have hd1_lt :
          (mercStateSeq hm p llrFn y (m + t)).stat + p.μ <
            (mercStateSeq hm p llrFn y (m + t)).zeroLvl 1 := by
        rw [← mercStat_apply, hstat_t, hzero1_t]
        push_cast at hμ_bound ⊢
        linarith [hstat_m_le, hμ_bound]
      have hnot_unw :
          ¬ ((mercStateSeq hm p llrFn y (m + t)).zeroLvl 1 ≤
              (mercStateSeq hm p llrFn y (m + t)).stat + p.μ ∨
            (mercStateSeq hm p llrFn y (m + t)).rem 0 - 1 = 0) := by
        rintro (h1 | h2)
        · exact not_le_of_gt hd1_lt h1
        · exact hrem_sub h2
      rw [hadd, mercStat_apply, mercStateSeq_succ, stepState_zero hm p llrFn hlvl_t]
      dsimp only
      simp only [hnot_unw, ↓reduceIte]
      refine ⟨trivial, by simp; omega, ?_, hzero1_t⟩
      rw [← mercStat_apply, hstat_t]; push_cast; ring
  have hno_ret : ∀ s : ℕ, 1 ≤ s → s < m + N₀ → ¬ isTopZeroReturn hm p llrFn y s := by
    intro s hs1 hs_lt ⟨_, htop, _⟩
    by_cases hsm : s ≤ m
    · rw [(hdown s hsm).1] at htop; omega
    · push Not at hsm
      have ht : s - m < N₀ := by omega
      have hs_eq : m + (s - m) = s := Nat.add_sub_of_le hsm.le
      have hl0 := (hstay0 (s - m) ht).1
      rw [hs_eq] at hl0
      omega
  have hlvl_m_lt : (mercStateSeq hm p llrFn y m).lvl < m := by omega
  obtain ⟨k, _, hlvl_k, hstat_k⟩ :=
    exists_top_zero_of_lvl_lt_le_sojournBound hm p llrFn y hlvl_m_lt
  have hle_wt : mercCycleLenWT hm p llrFn y ≤ ((m + k : ℕ) : WithTop ℕ) :=
    (mercCycleLenWT_le_iff hm p llrFn y (m + k)).mpr ⟨m + k, le_rfl, ⟨by omega, hlvl_k, hstat_k⟩⟩
  have hne_top : mercCycleLenWT hm p llrFn y ≠ ⊤ :=
    ne_top_of_le_ne_top WithTop.coe_ne_top hle_wt
  cases hL : mercCycleLenWT hm p llrFn y with
  | top => exact absurd hL hne_top
  | coe L =>
    obtain ⟨hL_ret, _⟩ := (mercCycleLenWT_eq_coe_iff hm p llrFn y L).mp hL
    have hL_ge : m + N₀ ≤ L := by
      by_contra hlt
      push Not at hlt
      exact hno_ret L hL_ret.1 hlt hL_ret
    refine ⟨WithTop.coe_ne_top, ?_⟩
    change (N₀ : ℝ) ≤ (L : ℝ)
    exact Nat.cast_le.mpr (by omega)

end CycleLengthAndBounds

end Papers.arxiv_2610_16055
