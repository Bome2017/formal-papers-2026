module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qihao Zhou, "Optimal Oracle Complexity for
   Finite-Sum Monotone Inclusions", arXiv:2610.05038, https://arxiv.org/abs/2610.05038. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_05038.OperatorFacts
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.LinearAlgebra.Span.Defs
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-!
# Component-Oracle Model and Additive Information Lower Bound

Adaptive deterministic and randomized component-oracle algorithms (`G = 0`, `u₀ = 0`), linear-span
and zero-respecting restrictions, execution semantics, and the hidden-component information lower
bound (`M ≥ n / 4`) for `arXiv:2610.05038` (Section 4 and Appendices C.1--C.2).

## Main declarations

- `Papers.arxiv_2610_05038.OracleAction`, `Papers.arxiv_2610_05038.DetComponentAlg`,
  `Papers.arxiv_2610_05038.DetComponentAlg.IsLinearSpan`,
  `Papers.arxiv_2610_05038.DetComponentAlg.IsZeroRespecting`,
  `Papers.arxiv_2610_05038.DetComponentAlg.IsLinearSpan.isZeroRespecting`
- `Papers.arxiv_2610_05038.DetComponentAlg.runState`,
  `Papers.arxiv_2610_05038.DetComponentAlg.queryCount`,
  `Papers.arxiv_2610_05038.DetComponentAlg.output`,
  `Papers.arxiv_2610_05038.DetComponentAlg.transcript_agree`
- `Papers.arxiv_2610_05038.RandComponentAlg`,
  `Papers.arxiv_2610_05038.expectedCost`, `Papers.arxiv_2610_05038.expectedResidual`,
  `Papers.arxiv_2610_05038.expectedResidual_le_of_integral_le`
- `Papers.arxiv_2610_05038.hiddenOp`, `Papers.arxiv_2610_05038.mainAssumption_hiddenOp`,
  `Papers.arxiv_2610_05038.hiddenOp_mean`, `Papers.arxiv_2610_05038.hiddenOp_sign_error`,
  `Papers.arxiv_2610_05038.det_hidden_cost_residual_bound`,
  `Papers.arxiv_2610_05038.expected_hidden_cost_residual_bound`,
  `Papers.arxiv_2610_05038.expected_hidden_lower`,
  `Papers.arxiv_2610_05038.additive_lower_bound`
-/

namespace Papers.arxiv_2610_05038

open MeasureTheory MonotoneOperator
open scoped BigOperators ENNReal RealInnerProductSpace

public section

/-! ### Deterministic component-oracle model (Section 4, Appendix C.1) -/

/-- One action of a component-oracle algorithm: either terminate with an output point `out`, or
query component `idx` at `pt`. -/
inductive OracleAction (n d : ℕ) where
  /-- Terminate and return `out ∈ ℝᵈ`. -/
  | stop (out : EuclideanSpace ℝ (Fin d))
  /-- Query component `idx ∈ Fin n` at `pt ∈ ℝᵈ`. -/
  | query (idx : Fin n) (pt : EuclideanSpace ℝ (Fin d))

/-- A deterministic adaptive component-oracle algorithm in dimension `d` with `n` components,
mapping the transcript of previously queried indices and returned component vectors to the next
action. -/
structure DetComponentAlg (n d : ℕ) where
  /-- Adaptive policy deciding whether to stop or query based on the full transcript. -/
  step : List (Fin n × EuclideanSpace ℝ (Fin d)) → OracleAction n d

/-- Linear-span oracle restriction (Appendix C.1): every query point and output lies in the linear
span of previously returned component vectors (`G = 0`, `u₀ = 0`). -/
def DetComponentAlg.IsLinearSpan {n d : ℕ} (A : DetComponentAlg n d) : Prop :=
  ∀ hist, match A.step hist with
    | .stop y => y ∈ Submodule.span ℝ {v | ∃ p ∈ hist, p.2 = v}
    | .query _ x => x ∈ Submodule.span ℝ {v | ∃ p ∈ hist, p.2 = v}

theorem DetComponentAlg.isLinearSpan_def {n d : ℕ} (A : DetComponentAlg n d) :
    A.IsLinearSpan =
      (∀ hist, match A.step hist with
        | .stop y => y ∈ Submodule.span ℝ {v | ∃ p ∈ hist, p.2 = v}
        | .query _ x => x ∈ Submodule.span ℝ {v | ∃ p ∈ hist, p.2 = v}) := by
  unfold DetComponentAlg.IsLinearSpan
  rfl

@[simp]
theorem DetComponentAlg.isLinearSpan_iff {n d : ℕ} {A : DetComponentAlg n d} :
    A.IsLinearSpan ↔
      ∀ hist, match A.step hist with
        | .stop y => y ∈ Submodule.span ℝ {v | ∃ p ∈ hist, p.2 = v}
        | .query _ x => x ∈ Submodule.span ℝ {v | ∃ p ∈ hist, p.2 = v} := by
  unfold DetComponentAlg.IsLinearSpan
  rfl

/-- Zero-respecting oracle restriction (Appendix C.1): a query point or output has coordinate `j`
equal to `0` whenever coordinate `j` was `0` in every previously returned component vector. -/
def DetComponentAlg.IsZeroRespecting {n d : ℕ} (A : DetComponentAlg n d) : Prop :=
  ∀ hist (j : Fin d), (∀ p ∈ hist, p.2.ofLp j = 0) →
    match A.step hist with
    | .stop y => y.ofLp j = 0
    | .query _ x => x.ofLp j = 0

theorem DetComponentAlg.isZeroRespecting_def {n d : ℕ} (A : DetComponentAlg n d) :
    A.IsZeroRespecting =
      (∀ hist (j : Fin d), (∀ p ∈ hist, p.2.ofLp j = 0) →
        match A.step hist with
        | .stop y => y.ofLp j = 0
        | .query _ x => x.ofLp j = 0) := by
  unfold DetComponentAlg.IsZeroRespecting
  rfl

@[simp]
theorem DetComponentAlg.isZeroRespecting_iff {n d : ℕ} {A : DetComponentAlg n d} :
    A.IsZeroRespecting ↔
      ∀ hist (j : Fin d), (∀ p ∈ hist, p.2.ofLp j = 0) →
        match A.step hist with
        | .stop y => y.ofLp j = 0
        | .query _ x => x.ofLp j = 0 := by
  unfold DetComponentAlg.IsZeroRespecting
  rfl

/-- Every linear-span algorithm is zero-respecting. -/
theorem DetComponentAlg.IsLinearSpan.isZeroRespecting {n d : ℕ} {A : DetComponentAlg n d}
    (h : A.IsLinearSpan) : A.IsZeroRespecting := by
  rw [DetComponentAlg.isZeroRespecting_iff]
  intro hist j hzero
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
    { carrier := {v | v.ofLp j = 0}
      zero_mem' := rfl
      add_mem' := fun {a b} ha hb ↦ by
        change a.ofLp j + b.ofLp j = 0
        rw [ha, hb, add_zero]
      smul_mem' := fun c {a} ha ↦ by
        change c * a.ofLp j = 0
        rw [ha, mul_zero] }
  have hspan : Submodule.span ℝ {v | ∃ p ∈ hist, p.2 = v} ≤ W := by
    rw [Submodule.span_le]
    rintro v ⟨p, hp, rfl⟩
    exact hzero p hp
  have hstep := (DetComponentAlg.isLinearSpan_iff.1 h) hist
  cases hact : A.step hist with
  | stop y =>
    rw [hact] at hstep
    exact hspan hstep
  | query i x =>
    rw [hact] at hstep
    exact hspan hstep

/-! ### Execution semantics of a deterministic component-oracle algorithm -/

/-- State after `t` steps of executing `A` against component oracle `F`: either `Sum.inl hist`
(still running, having collected transcript `hist` of length `t`) or `Sum.inr (q, y)` (stopped
after `q` queries with output `y`). -/
def DetComponentAlg.runState {n d : ℕ} (A : DetComponentAlg n d)
    (F : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    ℕ → List (Fin n × EuclideanSpace ℝ (Fin d)) ⊕ (ℕ × EuclideanSpace ℝ (Fin d))
  | 0 => Sum.inl []
  | t + 1 =>
    match A.runState F t with
    | Sum.inr res => Sum.inr res
    | Sum.inl hist =>
      match A.step hist with
      | .stop y => Sum.inr (hist.length, y)
      | .query i x => Sum.inl ((i, F i x) :: hist)

@[simp]
theorem DetComponentAlg.runState_zero {n d : ℕ} (A : DetComponentAlg n d)
    (F : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    A.runState F 0 = Sum.inl [] := by
  unfold DetComponentAlg.runState
  rfl

theorem DetComponentAlg.runState_succ {n d : ℕ} (A : DetComponentAlg n d)
    (F : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    A.runState F (t + 1) =
      match A.runState F t with
      | Sum.inr res => Sum.inr res
      | Sum.inl hist =>
        match A.step hist with
        | .stop y => Sum.inr (hist.length, y)
        | .query i x => Sum.inl ((i, F i x) :: hist) := by
  conv_lhs => unfold DetComponentAlg.runState
  rfl

theorem DetComponentAlg.runState_length_of_inl {n d : ℕ} (A : DetComponentAlg n d)
    (F : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    ∀ {t : ℕ} {hist : List (Fin n × EuclideanSpace ℝ (Fin d))},
      A.runState F t = Sum.inl hist → hist.length = t
  | 0, hist, h => by
    rw [runState_zero] at h
    cases h
    rfl
  | t + 1, hist, h => by
    rw [runState_succ] at h
    cases hprev : A.runState F t with
    | inr res =>
      rw [hprev] at h
      cases h
    | inl hist' =>
      rw [hprev] at h
      dsimp only at h
      cases hstep : A.step hist' with
      | stop y =>
        rw [hstep] at h
        cases h
      | query i x =>
        rw [hstep] at h
        cases h
        simp [runState_length_of_inl A F hprev]

theorem DetComponentAlg.runState_inr_mono {n d : ℕ} (A : DetComponentAlg n d)
    (F : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {t : ℕ} {res : ℕ × EuclideanSpace ℝ (Fin d)} (h : A.runState F t = Sum.inr res) :
    ∀ {k : ℕ}, t ≤ k → A.runState F k = Sum.inr res := by
  intro k hk
  induction hk with
  | refl => exact h
  | @step m _ ih =>
    rw [runState_succ, ih]

theorem DetComponentAlg.runState_inr_eq_of_inr {n d : ℕ} (A : DetComponentAlg n d)
    (F : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {t₁ t₂ : ℕ} {res₁ res₂ : ℕ × EuclideanSpace ℝ (Fin d)}
    (h₁ : A.runState F t₁ = Sum.inr res₁) (h₂ : A.runState F t₂ = Sum.inr res₂) :
    res₁ = res₂ := by
  rcases le_total t₁ t₂ with hle | hle
  · have h := A.runState_inr_mono F h₁ hle
    rw [h₂] at h
    exact (Sum.inr.inj h).symm
  · have h := A.runState_inr_mono F h₂ hle
    rw [h₁] at h
    exact Sum.inr.inj h

theorem DetComponentAlg.runState_inr_props {n d : ℕ} (A : DetComponentAlg n d)
    (F : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    ∀ {t q : ℕ} {y : EuclideanSpace ℝ (Fin d)},
      A.runState F t = Sum.inr (q, y) →
        q < t ∧ A.runState F (q + 1) = Sum.inr (q, y) ∧
          ∀ k ≤ q, (A.runState F k).isLeft
  | 0, q, y, h => by
    rw [runState_zero] at h
    cases h
  | t + 1, q, y, h => by
    rw [runState_succ] at h
    cases hprev : A.runState F t with
    | inr res =>
      rw [hprev] at h
      have hres : res = (q, y) := Sum.inr.inj h
      subst hres
      rcases runState_inr_props A F hprev with ⟨hqt, hq1, hleft⟩
      exact ⟨Nat.lt_succ_of_lt hqt, hq1, hleft⟩
    | inl hist =>
      rw [hprev] at h
      dsimp only at h
      cases hstep : A.step hist with
      | query i x =>
        rw [hstep] at h
        cases h
      | stop y' =>
        rw [hstep] at h
        have heq := Prod.mk.inj (Sum.inr.inj h)
        have hlen : hist.length = t := A.runState_length_of_inl F hprev
        have hqt : q = t := heq.1.symm.trans hlen
        have hy : y' = y := heq.2
        subst hqt
        subst hy
        refine ⟨Nat.lt_succ_self q, ?_, ?_⟩
        · rw [runState_succ, hprev]
          dsimp only
          rw [hstep, hlen]
        · intro k hk
          cases hk_st : A.runState F k with
          | inl _ => rfl
          | inr res =>
            have hcontra := A.runState_inr_mono F hk_st hk
            rw [hprev] at hcontra
            cases hcontra

theorem DetComponentAlg.exists_inl_stop_of_runState_inr {n d : ℕ} (A : DetComponentAlg n d)
    (F : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {t q : ℕ} {y : EuclideanSpace ℝ (Fin d)} (h : A.runState F t = Sum.inr (q, y)) :
    ∃ hist, A.runState F q = Sum.inl hist ∧ hist.length = q ∧ A.step hist = .stop y := by
  rcases A.runState_inr_props F h with ⟨_, hq1, hleft⟩
  have hql := hleft q le_rfl
  cases hq : A.runState F q with
  | inr res =>
    rw [hq] at hql
    cases hql
  | inl hist =>
    refine ⟨hist, rfl, A.runState_length_of_inl F hq, ?_⟩
    rw [runState_succ, hq] at hq1
    dsimp only at hq1
    cases hstep : A.step hist with
    | query i x =>
      rw [hstep] at hq1
      cases hq1
    | stop y' =>
      rw [hstep] at hq1
      have hy : y' = y := (Prod.mk.inj (Sum.inr.inj hq1)).2
      subst hy
      rfl

/-- Total number of component queries made by `A` on `F`, or `⊤` if `A` never terminates. -/
noncomputable def DetComponentAlg.queryCount {n d : ℕ} (A : DetComponentAlg n d)
    (F : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : ℕ∞ := by
  classical
  exact if h : ∃ t, (A.runState F t).isRight then ((Nat.find h - 1 : ℕ) : ℕ∞) else ⊤

/-- Final output of `A` on `F` if it terminates, or `0` otherwise. -/
noncomputable def DetComponentAlg.output {n d : ℕ} (A : DetComponentAlg n d)
    (F : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) := by
  classical
  exact if h : ∃ t, (A.runState F t).isRight then
    match A.runState F (Nat.find h) with
    | Sum.inr (_, y) => y
    | Sum.inl _ => 0
  else 0

private theorem find_eq_of_runState_inr {n d : ℕ} (A : DetComponentAlg n d)
    (F : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {t q : ℕ} {y : EuclideanSpace ℝ (Fin d)} (h : A.runState F t = Sum.inr (q, y))
    (hex : ∃ s, (A.runState F s).isRight) :
    Nat.find hex = q + 1 := by
  rcases A.runState_inr_props F h with ⟨_, hq1, hleft⟩
  have hle : Nat.find hex ≤ q + 1 := by
    apply Nat.find_min' hex
    rw [hq1]
    rfl
  have hge : q + 1 ≤ Nat.find hex := by
    by_contra hlt
    push Not at hlt
    have hk : Nat.find hex ≤ q := Nat.lt_succ_iff.1 hlt
    have hl := hleft (Nat.find hex) hk
    have hr := Nat.find_spec hex
    cases hs : A.runState F (Nat.find hex) <;> simp [hs] at hl hr
  exact le_antisymm hle hge

theorem DetComponentAlg.queryCount_eq_of_runState_inr {n d : ℕ} (A : DetComponentAlg n d)
    (F : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {t q : ℕ} {y : EuclideanSpace ℝ (Fin d)} (h : A.runState F t = Sum.inr (q, y)) :
    A.queryCount F = (q : ℕ∞) := by
  classical
  have hex : ∃ s, (A.runState F s).isRight := ⟨t, by rw [h]; rfl⟩
  unfold DetComponentAlg.queryCount
  simp only [hex, ↓reduceDIte]
  rw [find_eq_of_runState_inr A F h hex]
  simp

theorem DetComponentAlg.output_eq_of_runState_inr {n d : ℕ} (A : DetComponentAlg n d)
    (F : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {t q : ℕ} {y : EuclideanSpace ℝ (Fin d)} (h : A.runState F t = Sum.inr (q, y)) :
    A.output F = y := by
  classical
  have hex : ∃ s, (A.runState F s).isRight := ⟨t, by rw [h]; rfl⟩
  unfold DetComponentAlg.output
  simp only [hex, ↓reduceDIte]
  rcases A.runState_inr_props F h with ⟨_, hq1, _⟩
  rw [find_eq_of_runState_inr A F h hex, hq1]

theorem DetComponentAlg.runState_eq_inr_iff {n d : ℕ} (A : DetComponentAlg n d)
    (F : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (q : ℕ) (y : EuclideanSpace ℝ (Fin d)) :
    A.runState F (q + 1) = Sum.inr (q, y) ↔
      A.queryCount F = (q : ℕ∞) ∧ A.output F = y := by
  constructor
  · intro h
    exact ⟨A.queryCount_eq_of_runState_inr F h, A.output_eq_of_runState_inr F h⟩
  · rintro ⟨hq, hy⟩
    classical
    by_cases hex : ∃ s, (A.runState F s).isRight
    · have hspec := Nat.find_spec hex
      cases hs : A.runState F (Nat.find hex) with
      | inl _ =>
        rw [hs] at hspec
        cases hspec
      | inr res =>
        rcases res with ⟨q', y'⟩
        have hq' := A.queryCount_eq_of_runState_inr F hs
        have hy' := A.output_eq_of_runState_inr F hs
        have hqq : q' = q := by
          have : (q' : ℕ∞) = (q : ℕ∞) := hq'.symm.trans hq
          exact Nat.cast_injective this
        have hyy : y' = y := hy'.symm.trans hy
        subst hqq
        subst hyy
        exact (A.runState_inr_props F hs).2.1
    · exfalso
      unfold DetComponentAlg.queryCount at hq
      simp only [hex, ↓reduceDIte] at hq
      exact ENat.top_ne_natCast q hq

theorem DetComponentAlg.queryCount_eq_top_iff {n d : ℕ} (A : DetComponentAlg n d)
    (F : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    A.queryCount F = ⊤ ↔ ∀ t, (A.runState F t).isLeft := by
  classical
  unfold DetComponentAlg.queryCount
  split_ifs with hex
  · constructor
    · intro h
      exact False.elim (ENat.natCast_ne_top _ h)
    · intro hall
      rcases hex with ⟨s, hs⟩
      have hl := hall s
      cases hst : A.runState F s <;> simp [hst] at hl hs
  · refine ⟨fun _ t ↦ ?_, fun _ ↦ rfl⟩
    cases hst : A.runState F t with
    | inl _ => rfl
    | inr _ =>
      exfalso
      exact hex ⟨t, by rw [hst]; rfl⟩

theorem DetComponentAlg.le_queryCount_of_isLeft {n d : ℕ} (A : DetComponentAlg n d)
    (F : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {t : ℕ} (hl : (A.runState F t).isLeft) :
    (t : ℕ∞) ≤ A.queryCount F := by
  classical
  by_cases hex : ∃ s, (A.runState F s).isRight
  · have hspec := Nat.find_spec hex
    cases hs : A.runState F (Nat.find hex) with
    | inl _ =>
      rw [hs] at hspec
      cases hspec
    | inr res =>
      rcases res with ⟨q, y⟩
      rw [A.queryCount_eq_of_runState_inr F hs]
      rcases A.runState_inr_props F hs with ⟨_, hq1, _⟩
      by_contra hlt
      push Not at hlt
      have hqt : q + 1 ≤ t := Nat.succ_le_of_lt (Nat.cast_lt.1 hlt)
      have hcontra := A.runState_inr_mono F hq1 hqt
      rw [hcontra] at hl
      cases hl
  · have htop : A.queryCount F = ⊤ := (A.queryCount_eq_top_iff F).2 fun s ↦ by
      cases hst : A.runState F s with
      | inl _ => rfl
      | inr _ => exact False.elim (hex ⟨s, by rw [hst]; rfl⟩)
    rw [htop]
    exact le_top

/-- Transcript agreement: if two oracles `F` and `F'` agree on every `(i, x)` queried during the
first `t` steps of `A` on `F`, then `A` has identical states on `F` and `F'` through step `t`. -/
theorem DetComponentAlg.transcript_agree {n d : ℕ} (A : DetComponentAlg n d)
    (F F' : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (t : ℕ)
    (hagree : ∀ k < t, ∀ hist i x,
      A.runState F k = Sum.inl hist → A.step hist = .query i x → F i x = F' i x) :
    ∀ k ≤ t, A.runState F k = A.runState F' k := by
  intro k hk
  induction k with
  | zero =>
    rw [runState_zero, runState_zero]
  | succ k ih =>
    have hprev := ih (Nat.le_of_succ_le hk)
    rw [runState_succ, runState_succ, ← hprev]
    cases hst : A.runState F k with
    | inr res => rfl
    | inl hist =>
      dsimp only
      cases hstep : A.step hist with
      | stop y => rfl
      | query i x =>
        dsimp only
        have heq := hagree k (Nat.lt_of_succ_le hk) hist i x hst hstep
        rw [heq]

theorem DetComponentAlg.queryCount_and_output_eq_of_agree {n d : ℕ} (A : DetComponentAlg n d)
    (F F' : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hagree : ∀ k hist i x,
      A.runState F k = Sum.inl hist → A.step hist = .query i x → F i x = F' i x) :
    A.queryCount F = A.queryCount F' ∧ A.output F = A.output F' := by
  have hall : ∀ k, A.runState F k = A.runState F' k := fun k ↦
    A.transcript_agree F F' k (fun j _ hist i x hst hstep ↦ hagree j hist i x hst hstep) k le_rfl
  constructor
  · classical
    unfold DetComponentAlg.queryCount
    simp only [hall]
  · classical
    unfold DetComponentAlg.output
    simp only [hall]

/-- The component index queried by `A` on `F` at step `k`, or `none` if `A` stops or has already
stopped. -/
def DetComponentAlg.queriedIdxAt {n d : ℕ} (A : DetComponentAlg n d)
    (F : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (k : ℕ) : Option (Fin n) :=
  match A.runState F k with
  | Sum.inr _ => none
  | Sum.inl hist =>
    match A.step hist with
    | .stop _ => none
    | .query i _ => some i

theorem DetComponentAlg.queriedIdxAt_def {n d : ℕ} (A : DetComponentAlg n d)
    (F : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    A.queriedIdxAt F k =
      match A.runState F k with
      | Sum.inr _ => none
      | Sum.inl hist =>
        match A.step hist with
        | .stop _ => none
        | .query i _ => some i := by
  unfold DetComponentAlg.queriedIdxAt
  rfl

theorem DetComponentAlg.isLeft_succ_of_queriedIdxAt_eq_some {n d : ℕ} (A : DetComponentAlg n d)
    (F : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {k : ℕ} {i : Fin n} (h : A.queriedIdxAt F k = some i) :
    (A.runState F (k + 1)).isLeft := by
  rw [queriedIdxAt_def] at h
  rw [runState_succ]
  cases hst : A.runState F k with
  | inr res =>
    rw [hst] at h
    cases h
  | inl hist =>
    rw [hst] at h
    dsimp only at h ⊢
    cases hstep : A.step hist with
    | stop y =>
      rw [hstep] at h
      cases h
    | query i' x =>
      rfl

/-! ### Randomized component-oracle algorithms (Section 4, Appendix C.1) -/

/-- A randomized component-oracle algorithm on a measurable space `Ω`, modeled as a measurable
family of deterministic adaptive component-oracle algorithms. -/
structure RandComponentAlg (Ω : Type*) [MeasurableSpace Ω] (n d : ℕ) where
  /-- Deterministic component-oracle algorithm executed for random seed `ω`. -/
  alg : Ω → DetComponentAlg n d
  /-- Stopping query count on each oracle `F` is a measurable `ℝ≥0∞`-valued random variable. -/
  measurable_queryCount :
    ∀ F : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
      Measurable fun ω ↦ ((alg ω).queryCount F : ℝ≥0∞)
  /-- Output iterate on each oracle `F` is a measurable `ℝᵈ`-valued random variable. -/
  measurable_output :
    ∀ F : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
      Measurable fun ω ↦ (alg ω).output F

/-- View any deterministic component-oracle algorithm as a constant randomized algorithm. -/
def DetComponentAlg.toRand {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ}
    (A : DetComponentAlg n d) : RandComponentAlg Ω n d where
  alg := fun _ ↦ A
  measurable_queryCount := fun _ ↦ measurable_const
  measurable_output := fun _ ↦ measurable_const

/-- Pointwise linear-span restriction on a randomized algorithm. -/
def RandComponentAlg.IsLinearSpan {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ}
    (Ralg : RandComponentAlg Ω n d) : Prop :=
  ∀ ω, (Ralg.alg ω).IsLinearSpan

theorem RandComponentAlg.isLinearSpan_def {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ}
    (Ralg : RandComponentAlg Ω n d) :
    Ralg.IsLinearSpan = (∀ ω, (Ralg.alg ω).IsLinearSpan) := by
  unfold RandComponentAlg.IsLinearSpan
  rfl

@[simp]
theorem RandComponentAlg.isLinearSpan_iff {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ}
    {Ralg : RandComponentAlg Ω n d} :
    Ralg.IsLinearSpan ↔ ∀ ω, (Ralg.alg ω).IsLinearSpan := by
  unfold RandComponentAlg.IsLinearSpan
  rfl

/-- Pointwise zero-respecting restriction on a randomized algorithm. -/
def RandComponentAlg.IsZeroRespecting {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ}
    (Ralg : RandComponentAlg Ω n d) : Prop :=
  ∀ ω, (Ralg.alg ω).IsZeroRespecting

theorem RandComponentAlg.isZeroRespecting_def {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ}
    (Ralg : RandComponentAlg Ω n d) :
    Ralg.IsZeroRespecting = (∀ ω, (Ralg.alg ω).IsZeroRespecting) := by
  unfold RandComponentAlg.IsZeroRespecting
  rfl

@[simp]
theorem RandComponentAlg.isZeroRespecting_iff {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ}
    {Ralg : RandComponentAlg Ω n d} :
    Ralg.IsZeroRespecting ↔ ∀ ω, (Ralg.alg ω).IsZeroRespecting := by
  unfold RandComponentAlg.IsZeroRespecting
  rfl

/-- Every randomized linear-span algorithm is zero-respecting. -/
theorem RandComponentAlg.IsLinearSpan.isZeroRespecting {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ}
    {Ralg : RandComponentAlg Ω n d} (h : Ralg.IsLinearSpan) : Ralg.IsZeroRespecting :=
  fun ω ↦ (h ω).isZeroRespecting

/-- Expected component-query cost `E[N(F)] ∈ [0, ∞]` of `Ralg` on oracle `F`. -/
noncomputable def expectedCost {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ}
    (μ : Measure Ω) (Ralg : RandComponentAlg Ω n d)
    (F : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : ℝ≥0∞ :=
  ∫⁻ ω, ((Ralg.alg ω).queryCount F : ℝ≥0∞) ∂μ

theorem expectedCost_def {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ}
    (μ : Measure Ω) (Ralg : RandComponentAlg Ω n d)
    (F : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    expectedCost μ Ralg F = ∫⁻ ω, ((Ralg.alg ω).queryCount F : ℝ≥0∞) ∂μ := by
  unfold expectedCost
  rfl

/-- Expected residual `E[‖F(u_out)‖] ∈ [0, ∞]` of `Ralg` on oracle `F` (for `G = 0`). -/
noncomputable def expectedResidual {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ}
    (μ : Measure Ω) (Ralg : RandComponentAlg Ω n d)
    (F : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : ℝ≥0∞ :=
  ∫⁻ ω, ENNReal.ofReal ‖meanOp F ((Ralg.alg ω).output F)‖ ∂μ

theorem expectedResidual_def {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ}
    (μ : Measure Ω) (Ralg : RandComponentAlg Ω n d)
    (F : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    expectedResidual μ Ralg F = ∫⁻ ω, ENNReal.ofReal ‖meanOp F ((Ralg.alg ω).output F)‖ ∂μ := by
  unfold expectedResidual
  rfl

/-- Bridge from Bochner expectation `∫ ω, ‖F(u_out(ω))‖ ∂μ ≤ eps` to the `ℝ≥0∞`-valued
`expectedResidual`. -/
theorem expectedResidual_le_of_integral_le {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ}
    {μ : Measure Ω} {Ralg : RandComponentAlg Ω n d}
    {F : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {eps : ℝ}
    (hint : Integrable (fun ω ↦ ‖meanOp F ((Ralg.alg ω).output F)‖) μ)
    (hle : ∫ ω, ‖meanOp F ((Ralg.alg ω).output F)‖ ∂μ ≤ eps) :
    expectedResidual μ Ralg F ≤ ENNReal.ofReal eps := by
  rw [expectedResidual_def,
    ← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)]
  exact ENNReal.ofReal_le_ofReal hle

/-! ### Hidden-component family and additive information lower bound (Appendix C.2) -/

/-- One-dimensional hidden-component hard instance (Appendix C.2):
`F_i(x) = L x - n L θ R · 1_{i = J}`. -/
noncomputable def hiddenOp (n : ℕ) (L R : ℝ) (J : Fin n) (θ : Bool)
    (i : Fin n) (x : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 1) :=
  L • x -
    (if i = J then (n : ℝ) * L * (if θ then (1 : ℝ) else -1) * R else 0) •
      EuclideanSpace.single (0 : Fin 1) (1 : ℝ)

theorem hiddenOp_def (n : ℕ) (L R : ℝ) (J : Fin n) (θ : Bool) :
    hiddenOp n L R J θ = fun i x ↦
      L • x -
        (if i = J then (n : ℝ) * L * (if θ then (1 : ℝ) else -1) * R else 0) •
          EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
  funext i x
  unfold hiddenOp
  rfl

@[simp]
theorem hiddenOp_apply (n : ℕ) (L R : ℝ) (J : Fin n) (θ : Bool)
    (i : Fin n) (x : EuclideanSpace ℝ (Fin 1)) :
    hiddenOp n L R J θ i x =
      L • x -
        (if i = J then (n : ℝ) * L * (if θ then (1 : ℝ) else -1) * R else 0) •
          EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
  unfold hiddenOp
  rfl

/-- Mean operator of the hidden-component instance: `F(x) = L (x - θ R e₀)`. -/
theorem hiddenOp_mean {n : ℕ} (hn : 0 < n) (L R : ℝ) (J : Fin n) (θ : Bool)
    (x : EuclideanSpace ℝ (Fin 1)) :
    meanOp (hiddenOp n L R J θ) x =
      L • (x - ((if θ then (1 : ℝ) else -1) * R) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  rw [meanOp_apply]
  have hsum :
      ∑ i : Fin n, hiddenOp n L R J θ i x =
        (n : ℝ) • (L • x) -
          ((n : ℝ) * L * (if θ then (1 : ℝ) else -1) * R) •
            EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
    simp only [hiddenOp_apply, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, ← Finset.sum_smul]
    have hite :
        (∑ i : Fin n, if i = J then (n : ℝ) * L * (if θ then (1 : ℝ) else -1) * R else 0) =
          (n : ℝ) * L * (if θ then (1 : ℝ) else -1) * R := by
      simp
    rw [hite, Nat.cast_smul_eq_nsmul ℝ n (L • x)]
  rw [hsum, smul_sub, smul_smul, inv_mul_cancel₀ hn_ne, one_smul, smul_smul, smul_sub, smul_smul]
  congr 2
  field_simp [hn_ne]

/-- Every hidden-component instance with `G = 0` and `u₀ = 0` satisfies standing Assumption 1. -/
theorem mainAssumption_hiddenOp {n : ℕ} {L R : ℝ} (hn : 0 < n) (hL : 0 < L) (hR : 0 < R)
    (J : Fin n) (θ : Bool) :
    MainAssumption L R (hiddenOp n L R J θ) (fun _ ↦ {0}) 0 where
  hn := hn
  hL := hL
  hR := hR
  hF_mono := by
    rw [isMonotoneOperator_iff]
    intro x y
    rw [hiddenOp_mean hn, hiddenOp_mean hn, ← smul_sub, sub_sub_sub_cancel_right,
      inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq]
    exact mul_nonneg hL.le (sq_nonneg _)
  hG_max := by
    have hG : (fun _ : EuclideanSpace ℝ (Fin 1) ↦ ({0} : Set (EuclideanSpace ℝ (Fin 1)))) =
        ofFun (0 : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)) := by
      ext x u
      simp [ofFun_def]
    rw [hG]
    exact isMaximalMonotone_zero
  hF_msl := by
    rw [isMeanSquareLipschitz_iff]
    intro x y
    have hdiff : ∀ i : Fin n, hiddenOp n L R J θ i x - hiddenOp n L R J θ i y = L • (x - y) := by
      intro i
      simp only [hiddenOp_apply, sub_sub_sub_cancel_right, smul_sub]
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
    simp only [hdiff, norm_smul, Real.norm_of_nonneg hL.le, mul_pow, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← mul_assoc, inv_mul_cancel₀ hn_ne, one_mul]
  hexists_zero := by
    let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
    let s : ℝ := if θ then 1 else -1
    refine ⟨(s * R) • e₀, ?_, ?_⟩
    · rw [mem_zeroSet_iff, mem_opAdd_iff]
      refine ⟨0, ?_, 0, Set.mem_singleton 0, add_zero 0⟩
      rw [mem_ofFun_iff, hiddenOp_mean hn]
      change 0 = L • ((s * R) • e₀ - (s * R) • e₀)
      rw [sub_self, smul_zero]
    · have he₀ : ‖e₀‖ = 1 := by
        simp [e₀]
      have hs : |s| = 1 := by
        cases θ <;> simp [s]
      rw [zero_sub, norm_neg, norm_smul, Real.norm_eq_abs, abs_mul, hs, one_mul,
        abs_of_pos hR, he₀, mul_one]

/-- Sign-ambiguity residual lower bound (`eq:hidden-error`): for any point `x`, averaging the
residuals across the two signs `θ ∈ {true, false}` is at least `L R`. -/
theorem hiddenOp_sign_error {n : ℕ} {L R : ℝ} (hn : 0 < n) (hL : 0 < L) (hR : 0 < R)
    (J : Fin n) (x : EuclideanSpace ℝ (Fin 1)) :
    L * R ≤
      (1 / 2 : ℝ) *
        (‖meanOp (hiddenOp n L R J true) x‖ + ‖meanOp (hiddenOp n L R J false) x‖) := by
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have hdiff :
      meanOp (hiddenOp n L R J false) x - meanOp (hiddenOp n L R J true) x =
        (2 * L * R) • e₀ := by
    rw [hiddenOp_mean hn, hiddenOp_mean hn]
    change L • (x - ((-1 : ℝ) * R) • e₀) - L • (x - ((1 : ℝ) * R) • e₀) = (2 * L * R) • e₀
    rw [← smul_sub, sub_sub_sub_cancel_left, one_mul, neg_one_mul, neg_smul, sub_neg_eq_add,
      ← add_smul, ← two_mul, smul_smul]
    ring_nf
  have htri :
      ‖(2 * L * R) • e₀‖ ≤
        ‖meanOp (hiddenOp n L R J false) x‖ + ‖meanOp (hiddenOp n L R J true) x‖ := by
    rw [← hdiff]
    exact norm_sub_le _ _
  rw [norm_smul, Real.norm_of_nonneg (by positivity), he₀, mul_one] at htri
  linarith

/-- Elementary lower bound for any finite set of natural numbers:
`T.card * (T.card + 1) ≤ 2 * ∑ m ∈ T, (m + 1)`. -/
private theorem sum_succ_ge_of_card :
    ∀ k : ℕ, ∀ T : Finset ℕ, T.card = k → k * (k + 1) ≤ 2 * ∑ m ∈ T, (m + 1)
  | 0, T, hcard => by
    simp
  | k + 1, T, hcard => by
    have hne : T.Nonempty := Finset.card_pos.1 (by omega)
    let M := T.max' hne
    have hM_mem : M ∈ T := Finset.max'_mem T hne
    let T' := T.erase M
    have hcard' : T'.card = k := by
      rw [Finset.card_erase_of_mem hM_mem, hcard]
      omega
    have ih := sum_succ_ge_of_card k T' hcard'
    have hsub : T' ⊆ Finset.range M := by
      intro x hx
      rw [Finset.mem_range]
      have hxT : x ∈ T := Finset.mem_of_mem_erase hx
      have hne_x : x ≠ M := Finset.ne_of_mem_erase hx
      exact lt_of_le_of_ne (Finset.le_max' T x hxT) hne_x
    have hk_le_M : k ≤ M := by
      calc k = T'.card := hcard'.symm
        _ ≤ (Finset.range M).card := Finset.card_le_card hsub
        _ = M := Finset.card_range M
    have hsum : ∑ m ∈ T, (m + 1) = (M + 1) + ∑ m ∈ T', (m + 1) := by
      rw [← Finset.add_sum_erase T (fun m ↦ m + 1) hM_mem]
    rw [hsum]
    nlinarith

/-- Deterministic pathwise trade-off between residual and query cost averaged over the
hidden-component family (Appendix C.2). Holds for every adaptive deterministic algorithm with no
span or zero-respecting restriction. -/
theorem det_hidden_cost_residual_bound {n : ℕ} {L R : ℝ} (A : DetComponentAlg n 1)
    (hn : 0 < n) (hL : 0 < L) (hR : 0 < R) :
    ENNReal.ofReal (L * R) ≤
      (2 * (n : ℝ≥0∞))⁻¹ * ∑ J : Fin n, ∑ θ : Bool,
        (ENNReal.ofReal ‖meanOp (hiddenOp n L R J θ) (A.output (hiddenOp n L R J θ))‖ +
         ENNReal.ofReal (2 * L * R / (n : ℝ)) *
           ((A.queryCount (hiddenOp n L R J θ) : ℕ∞) : ℝ≥0∞)) := by
  classical
  let H : Fin n → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun _ x ↦ L • x
  have hagree_ne : ∀ (J : Fin n) (θ : Bool) (i : Fin n) (x : EuclideanSpace ℝ (Fin 1)),
      i ≠ J → H i x = hiddenOp n L R J θ i x := by
    intro J θ i x hi
    simp [H, hiddenOp_apply, hi]
  let S : Finset (Fin n) := Finset.univ.filter fun J ↦ ∃ k, A.queriedIdxAt H k = some J
  let q : ℕ := S.card
  have hq_le : q ≤ n := by
    calc q = S.card := rfl
      _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.subset_univ S)
      _ = n := Fintype.card_fin n
  let firstTime : Fin n → ℕ := fun J ↦
    if h : ∃ k, A.queriedIdxAt H k = some J then Nat.find h else 0
  have hfirst_spec : ∀ J ∈ S, A.queriedIdxAt H (firstTime J) = some J := by
    intro J hJ
    have hex : ∃ k, A.queriedIdxAt H k = some J := (Finset.mem_filter.1 hJ).2
    simp only [firstTime, hex, ↓reduceDIte]
    exact Nat.find_spec hex
  have hfirst_min : ∀ J ∈ S, ∀ k < firstTime J, A.queriedIdxAt H k ≠ some J := by
    intro J hJ k hk
    have hex : ∃ m, A.queriedIdxAt H m = some J := (Finset.mem_filter.1 hJ).2
    simp only [firstTime, hex, ↓reduceDIte] at hk
    exact Nat.find_min hex hk
  have hfirst_inj : Set.InjOn firstTime (S : Set (Fin n)) := by
    intro J₁ hJ₁ J₂ hJ₂ heq
    have h1 := hfirst_spec J₁ hJ₁
    have h2 := hfirst_spec J₂ hJ₂
    rw [heq] at h1
    exact Option.some.inj (h1.symm.trans h2)
  have hcost_in_S : ∀ J ∈ S, ∀ θ : Bool,
      ((firstTime J + 1 : ℕ) : ℝ≥0∞) ≤ ((A.queryCount (hiddenOp n L R J θ) : ℕ∞) : ℝ≥0∞) := by
    intro J hJ θ
    have hagree : ∀ k < firstTime J, ∀ hist i x,
        A.runState H k = Sum.inl hist → A.step hist = .query i x →
          H i x = hiddenOp n L R J θ i x := by
      intro k hk hist i x hst hstep
      apply hagree_ne J θ i x
      intro hi
      subst hi
      have hqAt : A.queriedIdxAt H k = some i := by
        rw [DetComponentAlg.queriedIdxAt_def, hst]
        dsimp only
        rw [hstep]
      exact hfirst_min i hJ k hk hqAt
    have heq_st := A.transcript_agree H (hiddenOp n L R J θ) (firstTime J) hagree
      (firstTime J) le_rfl
    have hspec := hfirst_spec J hJ
    rw [DetComponentAlg.queriedIdxAt_def] at hspec
    have hleft : (A.runState (hiddenOp n L R J θ) (firstTime J + 1)).isLeft := by
      rw [DetComponentAlg.runState_succ, ← heq_st]
      cases hst : A.runState H (firstTime J) with
      | inr _ =>
        rw [hst] at hspec
        cases hspec
      | inl hist =>
        rw [hst] at hspec
        dsimp only at hspec ⊢
        cases hstep : A.step hist with
        | stop _ =>
          rw [hstep] at hspec
          cases hspec
        | query i x => rfl
    have hle_enat := A.le_queryCount_of_isLeft (hiddenOp n L R J θ) hleft
    exact_mod_cast hle_enat
  have hnoDisc_ge_q : (q : ℝ≥0∞) ≤ ((A.queryCount H : ℕ∞) : ℝ≥0∞) := by
    by_cases hq0 : q = 0
    · rw [hq0, Nat.cast_zero]
      exact zero_le
    · have hSne : S.Nonempty := Finset.card_pos.1 (Nat.pos_of_ne_zero hq0)
      let T := S.image firstTime
      have hTne : T.Nonempty := hSne.image firstTime
      have hTcard : T.card = q := Finset.card_image_of_injOn hfirst_inj
      let M := T.max' hTne
      have hM_mem : M ∈ T := Finset.max'_mem T hTne
      rcases Finset.mem_image.1 hM_mem with ⟨J₀, hJ₀, hJM⟩
      have hsub : T.erase M ⊆ Finset.range M := by
        intro m hm
        rw [Finset.mem_range]
        exact lt_of_le_of_ne (Finset.le_max' T m (Finset.mem_of_mem_erase hm))
          (Finset.ne_of_mem_erase hm)
      have hq_le_M1 : q ≤ M + 1 := by
        have h1 : q - 1 = (T.erase M).card := by
          rw [Finset.card_erase_of_mem hM_mem, hTcard]
        have h2 : (T.erase M).card ≤ M := by
          calc (T.erase M).card ≤ (Finset.range M).card := Finset.card_le_card hsub
            _ = M := Finset.card_range M
        omega
      have hleft : (A.runState H (M + 1)).isLeft := by
        rw [← hJM]
        exact A.isLeft_succ_of_queriedIdxAt_eq_some H (hfirst_spec J₀ hJ₀)
      have hle1 : ((M + 1 : ℕ) : ℝ≥0∞) ≤ ((A.queryCount H : ℕ∞) : ℝ≥0∞) := by
        exact_mod_cast A.le_queryCount_of_isLeft H hleft
      exact le_trans (by exact_mod_cast hq_le_M1) hle1
  have hmiss_eq : ∀ J ∉ S, ∀ θ : Bool,
      A.queryCount (hiddenOp n L R J θ) = A.queryCount H ∧
        A.output (hiddenOp n L R J θ) = A.output H := by
    intro J hJ θ
    have hnot : ∀ k, A.queriedIdxAt H k ≠ some J := by
      intro k hk
      exact hJ (Finset.mem_filter.2 ⟨Finset.mem_univ J, k, hk⟩)
    have hagree := A.queryCount_and_output_eq_of_agree H (hiddenOp n L R J θ)
      (fun k hist i x hst hstep ↦ by
        apply hagree_ne J θ i x
        intro hi
        subst hi
        exact hnot k (by rw [DetComponentAlg.queriedIdxAt_def, hst]; dsimp only; rw [hstep]))
    exact ⟨hagree.1.symm, hagree.2.symm⟩
  -- Residual lower bound over missed indices `J ∈ Sᶜ`
  have hres_sum :
      ENNReal.ofReal (((n - q : ℕ) : ℝ) * (2 * L * R)) ≤
        ∑ J : Fin n, ∑ θ : Bool,
          ENNReal.ofReal ‖meanOp (hiddenOp n L R J θ) (A.output (hiddenOp n L R J θ))‖ := by
    have hsub :
        ∑ J ∈ Sᶜ, ∑ θ : Bool,
          ENNReal.ofReal ‖meanOp (hiddenOp n L R J θ) (A.output (hiddenOp n L R J θ))‖ ≤
        ∑ J : Fin n, ∑ θ : Bool,
          ENNReal.ofReal ‖meanOp (hiddenOp n L R J θ) (A.output (hiddenOp n L R J θ))‖ :=
      Finset.sum_le_univ_sum_of_nonneg fun _ ↦ zero_le
    refine le_trans ?_ hsub
    have hterm : ∀ J ∈ Sᶜ, ENNReal.ofReal (2 * L * R) ≤
        ∑ θ : Bool,
          ENNReal.ofReal ‖meanOp (hiddenOp n L R J θ) (A.output (hiddenOp n L R J θ))‖ := by
      intro J hJ
      have hJ' : J ∉ S := Finset.mem_compl.1 hJ
      rw [Fintype.sum_bool, (hmiss_eq J hJ' true).2, (hmiss_eq J hJ' false).2,
        ← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
      apply ENNReal.ofReal_le_ofReal
      have herr := hiddenOp_sign_error hn hL hR J (A.output H)
      linarith
    have hcard_compl : Sᶜ.card = n - q := by
      rw [Finset.card_compl, Fintype.card_fin]
    calc ENNReal.ofReal (((n - q : ℕ) : ℝ) * (2 * L * R))
        = ((n - q : ℕ) : ℝ≥0∞) * ENNReal.ofReal (2 * L * R) := by
            rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      _ = ∑ _J ∈ Sᶜ, ENNReal.ofReal (2 * L * R) := by
            rw [Finset.sum_const, nsmul_eq_mul, hcard_compl]
      _ ≤ ∑ J ∈ Sᶜ, ∑ θ : Bool,
            ENNReal.ofReal ‖meanOp (hiddenOp n L R J θ) (A.output (hiddenOp n L R J θ))‖ :=
            Finset.sum_le_sum hterm
  -- Cost lower bound summed over all `(J, θ)`
  have hcost_sum :
      ((n * q : ℕ) : ℝ≥0∞) ≤
        ∑ J : Fin n, ∑ θ : Bool, ((A.queryCount (hiddenOp n L R J θ) : ℕ∞) : ℝ≥0∞) := by
    have hfor_θ : ∀ θ : Bool,
        (((∑ J ∈ S, (firstTime J + 1)) + (n - q) * q : ℕ) : ℝ≥0∞) ≤
          ∑ J : Fin n, ((A.queryCount (hiddenOp n L R J θ) : ℕ∞) : ℝ≥0∞) := by
      intro θ
      rw [← Finset.sum_add_sum_compl S, Nat.cast_add, Nat.cast_sum, Nat.cast_mul]
      refine add_le_add ?_ ?_
      · exact Finset.sum_le_sum fun J hJ ↦ hcost_in_S J hJ θ
      · have hcard_compl : Sᶜ.card = n - q := by
          rw [Finset.card_compl, Fintype.card_fin]
        calc ((n - q : ℕ) : ℝ≥0∞) * (q : ℝ≥0∞)
            = ∑ _J ∈ Sᶜ, (q : ℝ≥0∞) := by
                rw [Finset.sum_const, nsmul_eq_mul, hcard_compl]
          _ ≤ ∑ J ∈ Sᶜ, ((A.queryCount (hiddenOp n L R J θ) : ℕ∞) : ℝ≥0∞) := by
                refine Finset.sum_le_sum fun J hJ ↦ ?_
                rw [(hmiss_eq J (Finset.mem_compl.1 hJ) θ).1]
                exact hnoDisc_ge_q
    have hnat : n * q ≤ 2 * ((∑ J ∈ S, (firstTime J + 1)) + (n - q) * q) := by
      have himg : ∑ J ∈ S, (firstTime J + 1) = ∑ m ∈ S.image firstTime, (m + 1) :=
        (Finset.sum_image fun a ha b hb hab ↦ hfirst_inj ha hb hab).symm
      have hcard_img : (S.image firstTime).card = q := Finset.card_image_of_injOn hfirst_inj
      have htri := sum_succ_ge_of_card q (S.image firstTime) hcard_img
      rw [← himg] at htri
      have hnq : q + (n - q) = n := Nat.add_sub_of_le hq_le
      nlinarith
    calc ((n * q : ℕ) : ℝ≥0∞)
        ≤ ((2 * ((∑ J ∈ S, (firstTime J + 1)) + (n - q) * q) : ℕ) : ℝ≥0∞) := by
            exact_mod_cast hnat
      _ = (((∑ J ∈ S, (firstTime J + 1)) + (n - q) * q : ℕ) : ℝ≥0∞) +
          (((∑ J ∈ S, (firstTime J + 1)) + (n - q) * q : ℕ) : ℝ≥0∞) := by
            rw [Nat.cast_mul, Nat.cast_ofNat, two_mul]
      _ ≤ (∑ J : Fin n, ((A.queryCount (hiddenOp n L R J true) : ℕ∞) : ℝ≥0∞)) +
          (∑ J : Fin n, ((A.queryCount (hiddenOp n L R J false) : ℕ∞) : ℝ≥0∞)) :=
            add_le_add (hfor_θ true) (hfor_θ false)
      _ = ∑ θ : Bool, ∑ J : Fin n, ((A.queryCount (hiddenOp n L R J θ) : ℕ∞) : ℝ≥0∞) :=
            (Fintype.sum_bool fun θ ↦
              ∑ J : Fin n, ((A.queryCount (hiddenOp n L R J θ) : ℕ∞) : ℝ≥0∞)).symm
      _ = ∑ J : Fin n, ∑ θ : Bool, ((A.queryCount (hiddenOp n L R J θ) : ℕ∞) : ℝ≥0∞) :=
            Finset.sum_comm
  -- Combine residual and cost bounds
  have hsum_comb :
      (2 * (n : ℝ≥0∞)) * ENNReal.ofReal (L * R) ≤
        ∑ J : Fin n, ∑ θ : Bool,
          (ENNReal.ofReal ‖meanOp (hiddenOp n L R J θ) (A.output (hiddenOp n L R J θ))‖ +
           ENNReal.ofReal (2 * L * R / (n : ℝ)) *
             ((A.queryCount (hiddenOp n L R J θ) : ℕ∞) : ℝ≥0∞)) := by
    have hsplit :
        ∑ J : Fin n, ∑ θ : Bool,
          (ENNReal.ofReal ‖meanOp (hiddenOp n L R J θ) (A.output (hiddenOp n L R J θ))‖ +
           ENNReal.ofReal (2 * L * R / (n : ℝ)) *
             ((A.queryCount (hiddenOp n L R J θ) : ℕ∞) : ℝ≥0∞)) =
        (∑ J : Fin n, ∑ θ : Bool,
          ENNReal.ofReal ‖meanOp (hiddenOp n L R J θ) (A.output (hiddenOp n L R J θ))‖) +
        ENNReal.ofReal (2 * L * R / (n : ℝ)) *
          (∑ J : Fin n, ∑ θ : Bool, ((A.queryCount (hiddenOp n L R J θ) : ℕ∞) : ℝ≥0∞)) := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hsplit]
    have hcost_scaled :
        ENNReal.ofReal ((q : ℝ) * (2 * L * R)) ≤
          ENNReal.ofReal (2 * L * R / (n : ℝ)) *
            (∑ J : Fin n, ∑ θ : Bool, ((A.queryCount (hiddenOp n L R J θ) : ℕ∞) : ℝ≥0∞)) := by
      have hnq_eq : ENNReal.ofReal ((q : ℝ) * (2 * L * R)) =
          ENNReal.ofReal (2 * L * R / (n : ℝ)) * ((n * q : ℕ) : ℝ≥0∞) := by
        have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
        rw [← ENNReal.ofReal_natCast (n * q), ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        push_cast
        field_simp [hn_ne]
      rw [hnq_eq]
      gcongr
    have hlhs :
        (2 * (n : ℝ≥0∞)) * ENNReal.ofReal (L * R) =
          ENNReal.ofReal (((n - q : ℕ) : ℝ) * (2 * L * R)) +
          ENNReal.ofReal ((q : ℝ) * (2 * L * R)) := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      have hcast : (((n - q : ℕ) : ℝ) + (q : ℝ)) = (n : ℝ) := by
        exact_mod_cast Nat.sub_add_cancel hq_le
      have hreal : ((n - q : ℕ) : ℝ) * (2 * L * R) + (q : ℝ) * (2 * L * R) =
          (2 * (n : ℝ)) * (L * R) := by
        calc ((n - q : ℕ) : ℝ) * (2 * L * R) + (q : ℝ) * (2 * L * R)
            = (((n - q : ℕ) : ℝ) + (q : ℝ)) * (2 * L * R) := by ring
          _ = (n : ℝ) * (2 * L * R) := by rw [hcast]
          _ = (2 * (n : ℝ)) * (L * R) := by ring
      rw [hreal]
      symm
      calc ENNReal.ofReal (2 * (n : ℝ) * (L * R))
          = ENNReal.ofReal (2 * (n : ℝ)) * ENNReal.ofReal (L * R) :=
              ENNReal.ofReal_mul (by positivity)
        _ = (2 * (n : ℝ≥0∞)) * ENNReal.ofReal (L * R) := by
              rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat, ENNReal.ofReal_natCast]
    rw [hlhs]
    exact add_le_add hres_sum hcost_scaled
  have h2n_ne0 : (2 * (n : ℝ≥0∞)) ≠ 0 := by
    have hn0 : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast hn.ne'
    exact mul_ne_zero (by norm_num) hn0
  have h2n_top : (2 * (n : ℝ≥0∞)) ≠ ⊤ :=
    ENNReal.mul_ne_top (by norm_num) (ENNReal.natCast_ne_top n)
  calc ENNReal.ofReal (L * R)
      = (2 * (n : ℝ≥0∞))⁻¹ * ((2 * (n : ℝ≥0∞)) * ENNReal.ofReal (L * R)) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel h2n_ne0 h2n_top, one_mul]
    _ ≤ (2 * (n : ℝ≥0∞))⁻¹ * ∑ J : Fin n, ∑ θ : Bool,
          (ENNReal.ofReal ‖meanOp (hiddenOp n L R J θ) (A.output (hiddenOp n L R J θ))‖ +
           ENNReal.ofReal (2 * L * R / (n : ℝ)) *
             ((A.queryCount (hiddenOp n L R J θ) : ℕ∞) : ℝ≥0∞)) := by
          gcongr

/-- Expected residual--cost trade-off averaged over the hidden-component family for any randomized
component-oracle algorithm (no span or zero-respecting restriction required). -/
theorem expected_hidden_cost_residual_bound {Ω : Type*} [MeasurableSpace Ω]
    {n : ℕ} {L R : ℝ} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Ralg : RandComponentAlg Ω n 1) (hn : 0 < n) (hL : 0 < L) (hR : 0 < R) :
    ENNReal.ofReal (L * R) ≤
      (2 * (n : ℝ≥0∞))⁻¹ * ∑ J : Fin n, ∑ θ : Bool,
        (expectedResidual μ Ralg (hiddenOp n L R J θ) +
         ENNReal.ofReal (2 * L * R / (n : ℝ)) * expectedCost μ Ralg (hiddenOp n L R J θ)) := by
  have hmeas_res : ∀ (J : Fin n) (θ : Bool),
      Measurable fun ω ↦
        ENNReal.ofReal ‖meanOp (hiddenOp n L R J θ) ((Ralg.alg ω).output (hiddenOp n L R J θ))‖ :=
    fun J θ ↦ by
      have hcont : Continuous (meanOp (hiddenOp n L R J θ)) :=
        continuous_meanOp hn hL.le (mainAssumption_hiddenOp hn hL hR J θ).hF_msl
      exact ENNReal.continuous_ofReal.measurable.comp
        (continuous_norm.measurable.comp (hcont.measurable.comp (Ralg.measurable_output _)))
  have hmeas_cost : ∀ (J : Fin n) (θ : Bool),
      Measurable fun ω ↦
        ENNReal.ofReal (2 * L * R / (n : ℝ)) *
          (((Ralg.alg ω).queryCount (hiddenOp n L R J θ) : ℕ∞) : ℝ≥0∞) :=
    fun J θ ↦ (Ralg.measurable_queryCount _).const_mul _
  have hmeas_pair : ∀ (J : Fin n) (θ : Bool),
      Measurable fun ω ↦
        ENNReal.ofReal ‖meanOp (hiddenOp n L R J θ) ((Ralg.alg ω).output (hiddenOp n L R J θ))‖ +
          ENNReal.ofReal (2 * L * R / (n : ℝ)) *
            (((Ralg.alg ω).queryCount (hiddenOp n L R J θ) : ℕ∞) : ℝ≥0∞) :=
    fun J θ ↦ (hmeas_res J θ).add (hmeas_cost J θ)
  have hint := lintegral_mono (μ := μ) fun ω ↦
    det_hidden_cost_residual_bound (Ralg.alg ω) hn hL hR
  rw [lintegral_const, measure_univ, mul_one] at hint
  have hmeas_sum : Measurable fun ω ↦
      ∑ J : Fin n, ∑ θ : Bool,
        (ENNReal.ofReal ‖meanOp (hiddenOp n L R J θ) ((Ralg.alg ω).output (hiddenOp n L R J θ))‖ +
         ENNReal.ofReal (2 * L * R / (n : ℝ)) *
           (((Ralg.alg ω).queryCount (hiddenOp n L R J θ) : ℕ∞) : ℝ≥0∞)) :=
    Finset.measurable_sum _ fun J _ ↦ Finset.measurable_sum _ fun θ _ ↦ hmeas_pair J θ
  rw [lintegral_const_mul _ hmeas_sum] at hint
  rw [lintegral_finsetSum _ fun J _ ↦ Finset.measurable_sum _ fun θ _ ↦ hmeas_pair J θ] at hint
  have hinner :
      (∑ J : Fin n, ∫⁻ ω, ∑ θ : Bool,
        (ENNReal.ofReal ‖meanOp (hiddenOp n L R J θ) ((Ralg.alg ω).output (hiddenOp n L R J θ))‖ +
         ENNReal.ofReal (2 * L * R / (n : ℝ)) *
           (((Ralg.alg ω).queryCount (hiddenOp n L R J θ) : ℕ∞) : ℝ≥0∞)) ∂μ) =
      ∑ J : Fin n, ∑ θ : Bool,
        (expectedResidual μ Ralg (hiddenOp n L R J θ) +
         ENNReal.ofReal (2 * L * R / (n : ℝ)) * expectedCost μ Ralg (hiddenOp n L R J θ)) := by
    refine Finset.sum_congr rfl fun J _ ↦ ?_
    rw [lintegral_finsetSum _ fun θ _ ↦ hmeas_pair J θ]
    refine Finset.sum_congr rfl fun θ _ ↦ ?_
    rw [lintegral_add_left (hmeas_res J θ), lintegral_const_mul _ (Ralg.measurable_queryCount _),
      expectedResidual_def, expectedCost_def]
  rwa [hinner] at hint

/-- Expected residual lower bound (`eq:hidden-lower`): if expected cost is at most `M` on every
hidden-component instance, then the uniform average expected residual is at least
`L R (1 - 2 M / n)`. -/
theorem expected_hidden_lower {Ω : Type*} [MeasurableSpace Ω]
    {n : ℕ} {L R M : ℝ} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Ralg : RandComponentAlg Ω n 1) (hn : 0 < n) (hL : 0 < L) (hR : 0 < R) (hM : 0 ≤ M)
    (hcost : ∀ J θ, expectedCost μ Ralg (hiddenOp n L R J θ) ≤ ENNReal.ofReal M) :
    ENNReal.ofReal (L * R * (1 - 2 * M / (n : ℝ))) ≤
      (2 * (n : ℝ≥0∞))⁻¹ * ∑ J : Fin n, ∑ θ : Bool,
        expectedResidual μ Ralg (hiddenOp n L R J θ) := by
  have hbase := expected_hidden_cost_residual_bound μ Ralg hn hL hR
  have h2n_ne0 : (2 * (n : ℝ≥0∞)) ≠ 0 :=
    mul_ne_zero (by norm_num) (by exact_mod_cast hn.ne')
  have h2n_top : (2 * (n : ℝ≥0∞)) ≠ ⊤ :=
    ENNReal.mul_ne_top (by norm_num) (ENNReal.natCast_ne_top n)
  have hsplit :
      (2 * (n : ℝ≥0∞))⁻¹ * ∑ J : Fin n, ∑ θ : Bool,
        (expectedResidual μ Ralg (hiddenOp n L R J θ) +
         ENNReal.ofReal (2 * L * R / (n : ℝ)) * expectedCost μ Ralg (hiddenOp n L R J θ)) =
      ((2 * (n : ℝ≥0∞))⁻¹ * ∑ J : Fin n, ∑ θ : Bool,
        expectedResidual μ Ralg (hiddenOp n L R J θ)) +
      ((2 * (n : ℝ≥0∞))⁻¹ * ∑ J : Fin n, ∑ θ : Bool,
        ENNReal.ofReal (2 * L * R / (n : ℝ)) * expectedCost μ Ralg (hiddenOp n L R J θ)) := by
    simp only [Finset.sum_add_distrib, mul_add]
  have hcost_ub :
      (2 * (n : ℝ≥0∞))⁻¹ * ∑ J : Fin n, ∑ θ : Bool,
        ENNReal.ofReal (2 * L * R / (n : ℝ)) * expectedCost μ Ralg (hiddenOp n L R J θ) ≤
      ENNReal.ofReal (2 * L * R / (n : ℝ) * M) := by
    have hsum_le :
        ∑ J : Fin n, ∑ θ : Bool,
          ENNReal.ofReal (2 * L * R / (n : ℝ)) * expectedCost μ Ralg (hiddenOp n L R J θ) ≤
        (2 * (n : ℝ≥0∞)) * (ENNReal.ofReal (2 * L * R / (n : ℝ)) * ENNReal.ofReal M) := by
      calc ∑ J : Fin n, ∑ θ : Bool,
            ENNReal.ofReal (2 * L * R / (n : ℝ)) * expectedCost μ Ralg (hiddenOp n L R J θ)
          ≤ ∑ _J : Fin n, ∑ _θ : Bool,
              ENNReal.ofReal (2 * L * R / (n : ℝ)) * ENNReal.ofReal M := by
            refine Finset.sum_le_sum fun J _ ↦ Finset.sum_le_sum fun θ _ ↦ ?_
            have hc := hcost J θ
            gcongr
        _ = (2 * (n : ℝ≥0∞)) * (ENNReal.ofReal (2 * L * R / (n : ℝ)) * ENNReal.ofReal M) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_bool, Fintype.card_fin,
              nsmul_eq_mul, Nat.cast_ofNat]
            ring
    calc (2 * (n : ℝ≥0∞))⁻¹ * ∑ J : Fin n, ∑ θ : Bool,
            ENNReal.ofReal (2 * L * R / (n : ℝ)) * expectedCost μ Ralg (hiddenOp n L R J θ)
        ≤ (2 * (n : ℝ≥0∞))⁻¹ *
            ((2 * (n : ℝ≥0∞)) * (ENNReal.ofReal (2 * L * R / (n : ℝ)) * ENNReal.ofReal M)) := by
          gcongr
      _ = ENNReal.ofReal (2 * L * R / (n : ℝ)) * ENNReal.ofReal M := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel h2n_ne0 h2n_top, one_mul]
      _ = ENNReal.ofReal (2 * L * R / (n : ℝ) * M) :=
          (ENNReal.ofReal_mul (by positivity)).symm
  rw [hsplit] at hbase
  have hle := le_trans hbase (add_le_add le_rfl hcost_ub)
  by_cases hneg : L * R * (1 - 2 * M / (n : ℝ)) ≤ 0
  · rw [ENNReal.ofReal_eq_zero.2 hneg]
    exact zero_le
  · push Not at hneg
    have hsplit_lr :
        ENNReal.ofReal (L * R) =
          ENNReal.ofReal (L * R * (1 - 2 * M / (n : ℝ))) +
          ENNReal.ofReal (2 * L * R / (n : ℝ) * M) := by
      rw [← ENNReal.ofReal_add hneg.le (by positivity)]
      congr 1
      ring
    rw [hsplit_lr] at hle
    exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).1 hle

/-- Additive information lower bound (`eq:n-lower`): any randomized component-oracle algorithm
achieving expected residual at most `eps ≤ L R / 2` and expected cost at most `M` on every
hidden-component instance must satisfy `M ≥ n / 4`. -/
theorem additive_lower_bound {Ω : Type*} [MeasurableSpace Ω]
    {n : ℕ} {L R eps M : ℝ} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Ralg : RandComponentAlg Ω n 1) (hn : 0 < n) (hL : 0 < L) (hR : 0 < R)
    (heps_le : eps ≤ L * R / 2)
    (hres : ∀ J θ, expectedResidual μ Ralg (hiddenOp n L R J θ) ≤ ENNReal.ofReal eps)
    (hcost : ∀ J θ, expectedCost μ Ralg (hiddenOp n L R J θ) ≤ ENNReal.ofReal M) :
    (n : ℝ) / 4 ≤ M := by
  have hbase := expected_hidden_cost_residual_bound μ Ralg hn hL hR
  have h2n_ne0 : (2 * (n : ℝ≥0∞)) ≠ 0 :=
    mul_ne_zero (by norm_num) (by exact_mod_cast hn.ne')
  have h2n_top : (2 * (n : ℝ≥0∞)) ≠ ⊤ :=
    ENNReal.mul_ne_top (by norm_num) (ENNReal.natCast_ne_top n)
  have hterm : ∀ J θ,
      expectedResidual μ Ralg (hiddenOp n L R J θ) +
        ENNReal.ofReal (2 * L * R / (n : ℝ)) * expectedCost μ Ralg (hiddenOp n L R J θ) ≤
      ENNReal.ofReal (L * R / 2) +
        ENNReal.ofReal (2 * L * R / (n : ℝ)) * ENNReal.ofReal M := fun J θ ↦ by
    have hr := le_trans (hres J θ) (ENNReal.ofReal_le_ofReal heps_le)
    have hc := hcost J θ
    gcongr
  have hub :
      (2 * (n : ℝ≥0∞))⁻¹ * ∑ J : Fin n, ∑ θ : Bool,
        (expectedResidual μ Ralg (hiddenOp n L R J θ) +
         ENNReal.ofReal (2 * L * R / (n : ℝ)) * expectedCost μ Ralg (hiddenOp n L R J θ)) ≤
      ENNReal.ofReal (L * R / 2) +
        ENNReal.ofReal (2 * L * R / (n : ℝ)) * ENNReal.ofReal M := by
    have hsum :
        ∑ J : Fin n, ∑ θ : Bool,
          (expectedResidual μ Ralg (hiddenOp n L R J θ) +
           ENNReal.ofReal (2 * L * R / (n : ℝ)) * expectedCost μ Ralg (hiddenOp n L R J θ)) ≤
        (2 * (n : ℝ≥0∞)) *
          (ENNReal.ofReal (L * R / 2) +
            ENNReal.ofReal (2 * L * R / (n : ℝ)) * ENNReal.ofReal M) := by
      calc ∑ J : Fin n, ∑ θ : Bool,
            (expectedResidual μ Ralg (hiddenOp n L R J θ) +
             ENNReal.ofReal (2 * L * R / (n : ℝ)) * expectedCost μ Ralg (hiddenOp n L R J θ))
          ≤ ∑ _J : Fin n, ∑ _θ : Bool,
              (ENNReal.ofReal (L * R / 2) +
                ENNReal.ofReal (2 * L * R / (n : ℝ)) * ENNReal.ofReal M) :=
            Finset.sum_le_sum fun J _ ↦ Finset.sum_le_sum fun θ _ ↦ hterm J θ
        _ = (2 * (n : ℝ≥0∞)) *
              (ENNReal.ofReal (L * R / 2) +
                ENNReal.ofReal (2 * L * R / (n : ℝ)) * ENNReal.ofReal M) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_bool, Fintype.card_fin,
              nsmul_eq_mul, Nat.cast_ofNat]
            ring
    calc (2 * (n : ℝ≥0∞))⁻¹ * ∑ J : Fin n, ∑ θ : Bool,
            (expectedResidual μ Ralg (hiddenOp n L R J θ) +
             ENNReal.ofReal (2 * L * R / (n : ℝ)) * expectedCost μ Ralg (hiddenOp n L R J θ))
        ≤ (2 * (n : ℝ≥0∞))⁻¹ * ((2 * (n : ℝ≥0∞)) *
            (ENNReal.ofReal (L * R / 2) +
              ENNReal.ofReal (2 * L * R / (n : ℝ)) * ENNReal.ofReal M)) := by
          gcongr
      _ = ENNReal.ofReal (L * R / 2) +
            ENNReal.ofReal (2 * L * R / (n : ℝ)) * ENNReal.ofReal M := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel h2n_ne0 h2n_top, one_mul]
  have hle := le_trans hbase hub
  by_cases hM : 0 ≤ M
  · rw [← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at hle
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
    have hLR : 0 < L * R := mul_pos hL hR
    have hmul : (n : ℝ) * (L * R / 2) ≤ (n : ℝ) * (2 * L * R / (n : ℝ) * M) := by
      have : L * R / 2 ≤ 2 * L * R / (n : ℝ) * M := by linarith
      exact mul_le_mul_of_nonneg_left this hn_pos.le
    have hrhs : (n : ℝ) * (2 * L * R / (n : ℝ) * M) = 2 * (L * R) * M := by
      field_simp [hn_pos.ne']
    rw [hrhs] at hmul
    nlinarith
  · push Not at hM
    rw [ENNReal.ofReal_eq_zero.2 hM.le, mul_zero, add_zero,
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at hle
    have hLR : 0 < L * R := mul_pos hL hR
    linarith

end

end Papers.arxiv_2610_05038
