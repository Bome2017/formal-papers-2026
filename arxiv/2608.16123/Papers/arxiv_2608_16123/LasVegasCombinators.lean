module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Trevor Vaughn, "A Simple Las Vegas
   Algorithm for Sparse Nonnegative Convolution", arXiv:2608.16123,
   https://arxiv.org/abs/2608.16123. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.TimeM
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Probability.ProbabilityMassFunction.Monad

import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.Expect
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Finiteness
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Las Vegas Combinators (`repeatUntilSuccess`, `runSchedule`, `doublingScales`)

General unbounded Las Vegas retry and scheduling combinators over `PMF (TimeM ℕ α)` used in
the proof of Theorem `thm:main` (`arXiv:2608.16123`, `main.tex:864-955`).

## Main definitions

- `expectedTime`: expected operation count $\mathbb{E}[\mathrm{time}] \in [0, \infty]$.
- `repeatUntilSuccess`: exact unbounded Las Vegas retry loop for any `PMF (TimeM ℕ (Option α))`
  with positive success probability.
- `runSchedule`: sequential trial schedule with a Las Vegas fallback.
- `doublingScales`, `repeatEach`: geometric doubling scales and repetition helpers.

## Main results

- `repeatUntilSuccess_eq_bind`: exact recursive bind fixed-point equation.
- `repeatUntilSuccess_sound`, `repeatUntilSuccess_expected_time_le`,
  `repeatUntilSuccess_tail_prob_le`: soundness, expected time, and tail bounds.
- `runSchedule_sound`, `expectedTime_prefix_le`, `expectedTime_suffix_le`,
  `tail_prob_prefix_le`, `tail_prob_replicate_le`: schedule analysis lemmas.

## References

- Trevor Vaughn, *A Simple Las Vegas Algorithm for Sparse Nonnegative Convolution*,
  `arXiv:2608.16123` (2026), Proof of Theorem 1.
-/

public section

namespace Papers.arxiv_2608_16123

open Cslib.Algorithms.Lean
open scoped ENNReal

/-! ### Expected runtime and Las Vegas combinators (`repeatUntilSuccess`, `runSchedule`) -/

/-- Expected operation count $\mathbb{E}[\mathrm{time}] \in [0, \infty]$ of a randomized
`TimeM ℕ` computation. -/
noncomputable def expectedTime {α : Type} (μ : PMF (TimeM ℕ α)) : ℝ≥0∞ :=
  ∑' res : TimeM ℕ α, μ res * (res.time : ℝ≥0∞)

private theorem tsum_nat_eq_zero_add (f : ℕ → ℝ≥0∞) :
    (∑' k : ℕ, f k) = f 0 + ∑' k : ℕ, f (k + 1) := by
  rw [tsum_eq_add_tsum_ite 0]
  congr 1
  refine tsum_eq_tsum_of_ne_zero_bij (fun k ↦ k.1 + 1) ?_ ?_ ?_
  · rintro ⟨a, _⟩ ⟨b, _⟩ h; exact Subtype.ext (Nat.succ.inj h)
  · rintro (_ | k) hk
    · simp at hk
    · exact ⟨⟨k, by simpa using hk⟩, rfl⟩
  · rintro ⟨k, _⟩; simp

private theorem tsum_timeM_option {α : Type} (f : TimeM ℕ (Option α) → ℝ≥0∞) :
    (∑' x : TimeM ℕ (Option α), f x) =
      (∑' y : TimeM ℕ α, f ⟨some y.ret, y.time⟩) + (∑' t : ℕ, f ⟨none, t⟩) := by
  have hsplit : (∑' x : TimeM ℕ (Option α), f x) =
      (∑' x : TimeM ℕ (Option α), if x.ret.isSome then f x else 0) +
      (∑' x : TimeM ℕ (Option α), if x.ret.isSome then 0 else f x) := by
    rw [← tsum_add]
    refine tsum_congr fun x ↦ by split_ifs <;> simp
  rw [hsplit]
  congr 1
  · refine tsum_eq_tsum_of_ne_zero_bij (fun y ↦ ⟨some y.1.ret, y.1.time⟩) ?_ ?_ ?_
    · rintro ⟨⟨a₁, t₁⟩, _⟩ ⟨⟨a₂, t₂⟩, _⟩ h
      simp only [TimeM.mk.injEq, Option.some.injEq] at h
      exact Subtype.ext (by rcases h with ⟨rfl, rfl⟩; rfl)
    · rintro ⟨_ | a, t⟩ hx
      · simp at hx
      · exact ⟨⟨⟨a, t⟩, by simpa using hx⟩, rfl⟩
    · rintro ⟨⟨a, t⟩, _⟩; simp
  · refine tsum_eq_tsum_of_ne_zero_bij (fun t ↦ ⟨none, t.1⟩) ?_ ?_ ?_
    · rintro ⟨t₁, _⟩ ⟨t₂, _⟩ h
      simp only [TimeM.mk.injEq] at h
      exact Subtype.ext h.2
    · rintro ⟨_ | a, t⟩ hx
      · exact ⟨⟨t, by simpa using hx⟩, rfl⟩
      · simp at hx
    · rintro ⟨t, _⟩; simp

private theorem tsum_some_eq_toOuterMeasure {α : Type} (μ : PMF (TimeM ℕ (Option α))) :
    (∑' y : TimeM ℕ α, μ ⟨some y.ret, y.time⟩) = μ.toOuterMeasure {x | x.ret.isSome} := by
  rw [Cslib.Probability.PMF.toOuterMeasure_eq_tsum_mul_indicator,
    tsum_timeM_option (fun x ↦ μ x * Set.indicator {r : TimeM ℕ (Option α) | r.ret.isSome} 1 x)]
  simp

private theorem tsum_none_eq_toOuterMeasure {α : Type} (μ : PMF (TimeM ℕ (Option α))) :
    (∑' t : ℕ, μ ⟨none, t⟩) = μ.toOuterMeasure {x | x.ret.isNone} := by
  rw [Cslib.Probability.PMF.toOuterMeasure_eq_tsum_mul_indicator,
    tsum_timeM_option (fun x ↦ μ x * Set.indicator {r : TimeM ℕ (Option α) | r.ret.isNone} 1 x)]
  simp

/-- Complementary probabilities of `isSome` and `isNone` sum to 1. -/
theorem prob_isSome_add_isNone {α : Type} (μ : PMF (TimeM ℕ (Option α))) :
    μ.toOuterMeasure {x | x.ret.isSome} + μ.toOuterMeasure {x | x.ret.isNone} = 1 := by
  have hcompl : {x : TimeM ℕ (Option α) | x.ret.isSome}ᶜ = {x | x.ret.isNone} := by
    ext x; simp [Option.isSome_iff_ne_none, Option.isNone_iff_eq_none]
  have h := Cslib.Probability.PMF.toOuterMeasure_add_compl_ennreal μ {x | x.ret.isSome}
  rwa [hcompl] at h

/-- Conditional distribution of `μ` given `x.ret.isSome`. -/
noncomputable def condSucc {α : Type} (μ : PMF (TimeM ℕ (Option α)))
    (hpos : 0 < μ.toOuterMeasure {x | x.ret.isSome}) : PMF (TimeM ℕ α) :=
  ⟨fun y ↦ μ ⟨some y.ret, y.time⟩ / μ.toOuterMeasure {x | x.ret.isSome}, by
    set p := μ.toOuterMeasure {x | x.ret.isSome}
    have hp0 : p ≠ 0 := ne_of_gt hpos
    have hple1 : p ≤ 1 := by
      have h := prob_isSome_add_isNone μ; exact le_self_add.trans h.le
    have hptop : p ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hple1
    have htsum : ∑' y : TimeM ℕ α, μ ⟨some y.ret, y.time⟩ / p = 1 := by
      simp_rw [div_eq_mul_inv]
      rw [ENNReal.tsum_mul_right, tsum_some_eq_toOuterMeasure μ, ENNReal.mul_inv_cancel hp0 hptop]
    exact htsum ▸ CompleteLattice.summable.hasSum⟩

/-- Conditional distribution of failure times of `μ` given `x.ret.isNone`. -/
noncomputable def condFail {α : Type} (μ : PMF (TimeM ℕ (Option α)))
    (hq : 0 < μ.toOuterMeasure {x | x.ret.isNone}) : PMF ℕ :=
  ⟨fun t ↦ μ ⟨none, t⟩ / μ.toOuterMeasure {x | x.ret.isNone}, by
    set q := μ.toOuterMeasure {x | x.ret.isNone}
    have hq0 : q ≠ 0 := ne_of_gt hq
    have hqle1 : q ≤ 1 := by
      have h := prob_isSome_add_isNone μ; exact le_add_self.trans h.le
    have hqtop : q ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hqle1
    have htsum : ∑' t : ℕ, μ ⟨none, t⟩ / q = 1 := by
      simp_rw [div_eq_mul_inv]
      rw [ENNReal.tsum_mul_right, tsum_none_eq_toOuterMeasure μ, ENNReal.mul_inv_cancel hq0 hqtop]
    exact htsum ▸ CompleteLattice.summable.hasSum⟩

/-- Sum of `k` independent draws from a time distribution `ν : PMF ℕ`. -/
noncomputable def sumFailTimes (ν : PMF ℕ) : ℕ → PMF ℕ
  | 0 => PMF.pure 0
  | k + 1 => ν.bind fun t₁ ↦ (sumFailTimes ν k).map fun t₂ ↦ t₁ + t₂

/-- Geometric distribution on `ℕ` with failure probability `q < 1`: weight `(1 - q) * q ^ k`. -/
noncomputable def geomPMF (q : ℝ≥0∞) (hq : q < 1) : PMF ℕ :=
  ⟨fun k ↦ (1 - q) * q ^ k, by
    have h1q0 : 1 - q ≠ 0 := tsub_pos_of_lt hq |>.ne'
    have h1qtop : 1 - q ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self
    have htsum : ∑' k : ℕ, (1 - q) * q ^ k = 1 := by
      rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric q, ENNReal.mul_inv_cancel h1q0 h1qtop]
    have hsum := (CompleteLattice.summable (f := fun k : ℕ ↦ (1 - q) * q ^ k)).hasSum
    rwa [htsum] at hsum⟩

/-- Exact unbounded Las Vegas retry loop for `μ : PMF (TimeM ℕ (Option α))` with positive success
probability. -/
noncomputable def repeatUntilSuccess {α : Type} (μ : PMF (TimeM ℕ (Option α)))
    (hpos : 0 < μ.toOuterMeasure {x | x.ret.isSome}) : PMF (TimeM ℕ α) :=
  if hq : 0 < μ.toOuterMeasure {x | x.ret.isNone} then
    have hq_lt1 : μ.toOuterMeasure {x | x.ret.isNone} < 1 := by
      have hsum := prob_isSome_add_isNone μ
      by_contra hge; push Not at hge
      have hgt : 1 < μ.toOuterMeasure {x | x.ret.isSome} + μ.toOuterMeasure {x | x.ret.isNone} := by
        calc (1 : ℝ≥0∞) = 0 + 1 := (zero_add 1).symm
          _ < μ.toOuterMeasure {x | x.ret.isSome} + μ.toOuterMeasure {x | x.ret.isNone} :=
              ENNReal.add_lt_add_of_lt_of_le (by finiteness) hpos hge
      exact (ne_of_gt hgt) hsum
    (geomPMF (μ.toOuterMeasure {x | x.ret.isNone}) hq_lt1).bind fun k ↦
      (sumFailTimes (condFail μ hq) k).bind fun tFail ↦
        (condSucc μ hpos).map fun res ↦ ⟨res.ret, tFail + res.time⟩
  else
    condSucc μ hpos

/-- Exact recursive fixed-point equation of `repeatUntilSuccess`: running one trial of `μ` and
recursing on failure reproduces `repeatUntilSuccess μ hpos` identically. -/
theorem repeatUntilSuccess_eq_bind {α : Type} (μ : PMF (TimeM ℕ (Option α)))
    (hpos : 0 < μ.toOuterMeasure {x | x.ret.isSome}) :
    repeatUntilSuccess μ hpos =
      μ.bind fun res ↦
        match res.ret with
        | some a => PMF.pure (⟨a, res.time⟩ : TimeM ℕ α)
        | none => PMF.map (fun res' ↦ (⟨res'.ret, res.time + res'.time⟩ : TimeM ℕ α))
            (repeatUntilSuccess μ hpos) := by
  ext y
  set p := μ.toOuterMeasure {x | x.ret.isSome}
  set q := μ.toOuterMeasure {x | x.ret.isNone}
  have hpq : p + q = 1 := prob_isSome_add_isNone μ
  have hp0 : p ≠ 0 := ne_of_gt hpos
  have hptop : p ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (le_self_add.trans hpq.le)
  have hqtop : q ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (le_add_self.trans hpq.le)
  have hp_eq : 1 - q = p := by
    rw [← hpq, ENNReal.add_sub_cancel_right hqtop]
  -- Expand RHS at y
  have hrhs :
      (μ.bind fun res ↦
        match res.ret with
        | some a => PMF.pure ⟨a, res.time⟩
        | none => (repeatUntilSuccess μ hpos).map fun res' ↦
            ⟨res'.ret, res.time + res'.time⟩) y =
      μ ⟨some y.ret, y.time⟩ +
        ∑' t : ℕ, μ ⟨none, t⟩ *
          ((repeatUntilSuccess μ hpos).map fun res' ↦ ⟨res'.ret, t + res'.time⟩) y := by
    rw [PMF.bind_apply, tsum_timeM_option]
    congr 1
    rw [tsum_eq_single y]
    · simp [PMF.pure_apply]
    · intro z hne
      have : y ≠ z := hne.symm
      simp [PMF.pure_apply, this]
  rw [hrhs]
  by_cases hq : 0 < μ.toOuterMeasure {x | x.ret.isNone}
  · have hq0 : q ≠ 0 := ne_of_gt hq
    have hq_lt1 : q < 1 := by
      by_contra hge; push Not at hge
      have hgt : 1 < p + q := by
        calc (1 : ℝ≥0∞) = 0 + 1 := (zero_add 1).symm
          _ < p + q := ENNReal.add_lt_add_of_lt_of_le (by finiteness) hpos hge
      exact (ne_of_gt hgt) hpq
    -- Unfold LHS via tsum_eq_zero_add on k : ℕ
    have hlhs_def : ∀ z, repeatUntilSuccess μ hpos z =
        ((geomPMF q hq_lt1).bind fun k ↦
          (sumFailTimes (condFail μ hq) k).bind fun tFail ↦
            (condSucc μ hpos).map fun res ↦ ⟨res.ret, tFail + res.time⟩) z := by
      intro z; unfold repeatUntilSuccess; simp only [hq, ↓reduceDIte]; rfl
    rw [hlhs_def y, PMF.bind_apply, tsum_nat_eq_zero_add]
    congr 1
    · -- k = 0 term equals μ ⟨some y.ret, y.time⟩
      have h0 : geomPMF q hq_lt1 0 = p := by
        change (1 - q) * q ^ 0 = p
        rw [pow_zero, mul_one, hp_eq]
      rw [h0]
      simp only [sumFailTimes, PMF.pure_bind, zero_add]
      have hid : (PMF.map (fun res : TimeM ℕ α ↦ (⟨res.ret, res.time⟩ : TimeM ℕ α))
          (condSucc μ hpos)) = condSucc μ hpos := by
        have hfun : (fun res : TimeM ℕ α ↦ (⟨res.ret, res.time⟩ : TimeM ℕ α)) = id := rfl
        rw [hfun, PMF.map_id]
      rw [hid, condSucc]
      change p * (μ ⟨some y.ret, y.time⟩ / p) = μ ⟨some y.ret, y.time⟩
      rw [div_eq_mul_inv, mul_comm, mul_assoc, ENNReal.inv_mul_cancel hp0 hptop, mul_one]
    · -- k + 1 terms equal the failure recursion
      have hsucc : ∀ k : ℕ,
          geomPMF q hq_lt1 (k + 1) *
            ((sumFailTimes (condFail μ hq) (k + 1)).bind fun tFail ↦
              PMF.map (fun res : TimeM ℕ α ↦ (⟨res.ret, tFail + res.time⟩ : TimeM ℕ α))
                (condSucc μ hpos)) y =
          ∑' t : ℕ, μ ⟨none, t⟩ *
            (geomPMF q hq_lt1 k *
              (PMF.map (fun res' : TimeM ℕ α ↦ (⟨res'.ret, t + res'.time⟩ : TimeM ℕ α))
                ((sumFailTimes (condFail μ hq) k).bind fun tFail ↦
                  PMF.map (fun res : TimeM ℕ α ↦ (⟨res.ret, tFail + res.time⟩ : TimeM ℕ α))
                    (condSucc μ hpos))) y) := by
        intro k
        have hgk : geomPMF q hq_lt1 (k + 1) = q * geomPMF q hq_lt1 k := by
          simp only [geomPMF, DFunLike.coe, pow_succ']; ring
        rw [hgk, sumFailTimes, PMF.bind_bind, PMF.bind_apply, ← ENNReal.tsum_mul_left]
        refine tsum_congr fun t ↦ ?_
        have hcf : q * condFail μ hq t = μ ⟨none, t⟩ := by
          change q * (μ ⟨none, t⟩ / q) = μ ⟨none, t⟩
          rw [div_eq_mul_inv, mul_comm, mul_assoc, ENNReal.inv_mul_cancel hq0 hqtop, mul_one]
        have hshift :
            ((PMF.map (fun t₂ ↦ t + t₂) (sumFailTimes (condFail μ hq) k)).bind fun tFail ↦
              PMF.map (fun res : TimeM ℕ α ↦ (⟨res.ret, tFail + res.time⟩ : TimeM ℕ α))
                (condSucc μ hpos)) =
            PMF.map (fun res' : TimeM ℕ α ↦ (⟨res'.ret, t + res'.time⟩ : TimeM ℕ α))
              ((sumFailTimes (condFail μ hq) k).bind fun tFail ↦
                PMF.map (fun res : TimeM ℕ α ↦ (⟨res.ret, tFail + res.time⟩ : TimeM ℕ α))
                  (condSucc μ hpos)) := by
          rw [PMF.map_bind, PMF.bind_map]
          congr 1; ext tFail
          rw [PMF.map_comp]
          congr 1; ext res; simp [add_assoc]
        rw [hshift]
        set tailVal := (PMF.map (fun res' : TimeM ℕ α ↦
            (⟨res'.ret, t + res'.time⟩ : TimeM ℕ α))
          ((sumFailTimes (condFail μ hq) k).bind fun tFail ↦
            PMF.map (fun res : TimeM ℕ α ↦ (⟨res.ret, tFail + res.time⟩ : TimeM ℕ α))
              (condSucc μ hpos))) y
        calc q * geomPMF q hq_lt1 k * (condFail μ hq t * tailVal)
            = (q * condFail μ hq t) * (geomPMF q hq_lt1 k * tailVal) := by ring
          _ = μ ⟨none, t⟩ * (geomPMF q hq_lt1 k * tailVal) := by rw [hcf]
      simp_rw [hsucc]
      rw [tsum_comm]
      refine tsum_congr fun t ↦ ?_
      rw [ENNReal.tsum_mul_left]
      congr 1
      have hmap_bind :
          (PMF.map (fun res' : TimeM ℕ α ↦ (⟨res'.ret, t + res'.time⟩ : TimeM ℕ α))
            (repeatUntilSuccess μ hpos)) y =
          ∑' k : ℕ, geomPMF q hq_lt1 k *
            (PMF.map (fun res' : TimeM ℕ α ↦ (⟨res'.ret, t + res'.time⟩ : TimeM ℕ α))
              ((sumFailTimes (condFail μ hq) k).bind fun tFail ↦
                PMF.map (fun res : TimeM ℕ α ↦ (⟨res.ret, tFail + res.time⟩ : TimeM ℕ α))
                  (condSucc μ hpos))) y := by
        have hEq : repeatUntilSuccess μ hpos =
            (geomPMF q hq_lt1).bind fun k ↦
              (sumFailTimes (condFail μ hq) k).bind fun tFail ↦
                PMF.map (fun res : TimeM ℕ α ↦ (⟨res.ret, tFail + res.time⟩ : TimeM ℕ α))
                  (condSucc μ hpos) := by
          ext z; exact hlhs_def z
        rw [hEq, PMF.map_bind, PMF.bind_apply]
      rw [hmap_bind]
  · -- q = 0 case
    have hq0 : q = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hq)
    have hp1 : p = 1 := by rw [← hp_eq, hq0, tsub_zero]
    have hnone0 : ∀ t : ℕ, μ ⟨none, t⟩ = 0 := by
      intro t
      have hle : μ ⟨none, t⟩ ≤ ∑' s : ℕ, μ ⟨none, s⟩ :=
        le_tsum (fun s : ℕ ↦ μ ⟨none, s⟩) t
      rw [tsum_none_eq_toOuterMeasure] at hle
      change μ ⟨none, t⟩ ≤ q at hle
      rw [hq0] at hle
      exact nonpos_iff_eq_zero.mp hle
    unfold repeatUntilSuccess
    simp only [hq, ↓reduceDIte, hnone0, zero_mul, tsum_zero, add_zero]
    change μ ⟨some y.ret, y.time⟩ / p = μ ⟨some y.ret, y.time⟩
    rw [hp1, div_one]

/-- Soundness of `repeatUntilSuccess`: every returned value arises from some successful outcome in
`μ.support`. -/
theorem repeatUntilSuccess_sound {α : Type} {μ : PMF (TimeM ℕ (Option α))}
    (hpos : 0 < μ.toOuterMeasure {x | x.ret.isSome})
    (res : TimeM ℕ α) (hres : res ∈ (repeatUntilSuccess μ hpos).support) :
    ∃ t : ℕ, (⟨some res.ret, t⟩ : TimeM ℕ (Option α)) ∈ μ.support := by
  have hcond_supp : ∀ y ∈ (condSucc μ hpos).support,
      (⟨some y.ret, y.time⟩ : TimeM ℕ (Option α)) ∈ μ.support := by
    intro y hy
    rw [PMF.mem_support_iff] at hy ⊢
    intro h0
    apply hy
    change μ ⟨some y.ret, y.time⟩ / μ.toOuterMeasure {x | x.ret.isSome} = 0
    simp [h0]
  unfold repeatUntilSuccess at hres
  by_cases hq : 0 < μ.toOuterMeasure {x | x.ret.isNone}
  · simp only [hq, ↓reduceDIte, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hres
    obtain ⟨_, -, _, -, y, hy, rfl⟩ := hres
    exact ⟨y.time, hcond_supp y hy⟩
  · simp only [hq, ↓reduceDIte] at hres
    exact ⟨res.time, hcond_supp res hres⟩

private theorem sumFailTimes_time_le {ν : PMF ℕ} {B : ℕ}
    (hB : ∀ t ∈ ν.support, t ≤ B) (k : ℕ) :
    ∀ t ∈ (sumFailTimes ν k).support, t ≤ k * B := by
  induction k with
  | zero =>
    intro t ht; simp [sumFailTimes] at ht; omega
  | succ k ih =>
    intro t ht
    simp only [sumFailTimes, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at ht
    obtain ⟨t₁, ht₁, t₂, ht₂, rfl⟩ := ht
    have h1 := hB t₁ ht₁
    have h2 := ih t₂ ht₂
    rw [Nat.succ_mul]; omega

private theorem tsum_succ_mul_pow (q : ℝ≥0∞) :
    (∑' k : ℕ, ((k + 1 : ℕ) : ℝ≥0∞) * q ^ k) = (1 - q)⁻¹ * (1 - q)⁻¹ := by
  have h1 : ∀ k : ℕ, ((k + 1 : ℕ) : ℝ≥0∞) * q ^ k =
      ∑' j : ℕ, if j ≤ k then q ^ k else 0 := by
    intro k
    rw [tsum_eq_sum (s := Finset.range (k + 1))]
    · calc ((k + 1 : ℕ) : ℝ≥0∞) * q ^ k
          = ∑ _j ∈ Finset.range (k + 1), q ^ k := by simp
        _ = ∑ j ∈ Finset.range (k + 1), if j ≤ k then q ^ k else 0 :=
            Finset.sum_congr rfl fun j hj ↦ by
              have : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
              simp [this]
    · intro j hj
      have : ¬ j ≤ k := by simp only [Finset.mem_range] at hj; omega
      simp [this]
  simp_rw [h1]
  rw [tsum_comm]
  have h2 : ∀ j : ℕ, (∑' k : ℕ, if j ≤ k then q ^ k else 0) = q ^ j * (1 - q)⁻¹ := by
    intro j
    induction j with
    | zero => simp [ENNReal.tsum_geometric]
    | succ j ih =>
      rw [tsum_nat_eq_zero_add]
      have h0 : (if j + 1 ≤ 0 then q ^ 0 else 0) = 0 := by simp
      rw [h0, zero_add]
      have hstep : (∑' k : ℕ, if j + 1 ≤ k + 1 then q ^ (k + 1) else 0) =
          q * (∑' k : ℕ, if j ≤ k then q ^ k else 0) := by
        rw [← ENNReal.tsum_mul_left]
        refine tsum_congr fun k ↦ ?_
        by_cases hjk : j ≤ k
        · have hjk' : j + 1 ≤ k + 1 := by omega
          simp [hjk, hjk', pow_succ']
        · have hjk' : ¬ j + 1 ≤ k + 1 := by omega
          simp [hjk, hjk']
      rw [hstep, ih, pow_succ', mul_assoc]
  simp_rw [h2]
  rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric q]

/-- Expected time of `repeatUntilSuccess`: if every trial in `μ.support` takes at most `B` steps,
then `expectedTime (repeatUntilSuccess μ hpos) ≤ B / p`. -/
theorem repeatUntilSuccess_expected_time_le {α : Type} {μ : PMF (TimeM ℕ (Option α))}
    (hpos : 0 < μ.toOuterMeasure {x | x.ret.isSome}) {B : ℕ}
    (hB : ∀ x ∈ μ.support, x.time ≤ B) :
    expectedTime (repeatUntilSuccess μ hpos) ≤
      (B : ℝ≥0∞) / μ.toOuterMeasure {x | x.ret.isSome} := by
  set p := μ.toOuterMeasure {x | x.ret.isSome}
  set q := μ.toOuterMeasure {x | x.ret.isNone}
  have hpq : p + q = 1 := prob_isSome_add_isNone μ
  have hp0 : p ≠ 0 := ne_of_gt hpos
  have hptop : p ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (le_self_add.trans hpq.le)
  have hqtop : q ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (le_add_self.trans hpq.le)
  have hp_eq : 1 - q = p := by rw [← hpq, ENNReal.add_sub_cancel_right hqtop]
  have hsucc_B : ∀ y ∈ (condSucc μ hpos).support, y.time ≤ B := by
    intro y hy
    have hmem : (⟨some y.ret, y.time⟩ : TimeM ℕ (Option α)) ∈ μ.support := by
      rw [PMF.mem_support_iff] at hy ⊢
      intro h0; apply hy; change μ ⟨some y.ret, y.time⟩ / p = 0; simp [h0]
    exact hB _ hmem
  unfold expectedTime repeatUntilSuccess
  by_cases hq : 0 < μ.toOuterMeasure {x | x.ret.isNone}
  · simp only [hq, ↓reduceDIte]
    have hq_lt1 : q < 1 := by
      by_contra hge; push Not at hge
      have hgt : 1 < p + q := by
        calc (1 : ℝ≥0∞) = 0 + 1 := (zero_add 1).symm
          _ < p + q := ENNReal.add_lt_add_of_lt_of_le (by finiteness) hpos hge
      exact (ne_of_gt hgt) hpq
    have hfail_B : ∀ t ∈ (condFail μ hq).support, t ≤ B := by
      intro t ht
      have hmem : (⟨none, t⟩ : TimeM ℕ (Option α)) ∈ μ.support := by
        rw [PMF.mem_support_iff] at ht ⊢
        intro h0; apply ht; change μ ⟨none, t⟩ / q = 0; simp [h0]
      exact hB _ hmem
    rw [Cslib.Probability.PMF.tsum_bind_mul]
    have hstep : ∀ k : ℕ,
        (∑' res : TimeM ℕ α,
          ((sumFailTimes (condFail μ hq) k).bind fun tFail ↦
            PMF.map (fun r : TimeM ℕ α ↦ (⟨r.ret, tFail + r.time⟩ : TimeM ℕ α))
              (condSucc μ hpos)) res * (res.time : ℝ≥0∞)) ≤
          ((k + 1 : ℕ) : ℝ≥0∞) * (B : ℝ≥0∞) := by
      intro k
      have hle : ∀ res,
          ((sumFailTimes (condFail μ hq) k).bind fun tFail ↦
            PMF.map (fun r : TimeM ℕ α ↦ (⟨r.ret, tFail + r.time⟩ : TimeM ℕ α))
              (condSucc μ hpos)) res * (res.time : ℝ≥0∞) ≤
          ((sumFailTimes (condFail μ hq) k).bind fun tFail ↦
            PMF.map (fun r : TimeM ℕ α ↦ (⟨r.ret, tFail + r.time⟩ : TimeM ℕ α))
              (condSucc μ hpos)) res *
            (((k + 1 : ℕ) : ℝ≥0∞) * (B : ℝ≥0∞)) := by
        intro res
        by_cases hmem : res ∈ ((sumFailTimes (condFail μ hq) k).bind fun tFail ↦
            PMF.map (fun r : TimeM ℕ α ↦ (⟨r.ret, tFail + r.time⟩ : TimeM ℕ α))
              (condSucc μ hpos)).support
        · simp only [PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hmem
          obtain ⟨tFail, htFail, r, hr, rfl⟩ := hmem
          have h1 := sumFailTimes_time_le hfail_B k tFail htFail
          have h2 := hsucc_B r hr
          gcongr
          have hnat : tFail + r.time ≤ (k + 1) * B := by rw [Nat.succ_mul]; omega
          exact_mod_cast hnat
        · rw [PMF.mem_support_iff, not_not] at hmem; simp [hmem]
      calc _ ≤ ∑' res, ((sumFailTimes (condFail μ hq) k).bind fun tFail ↦
                PMF.map (fun r : TimeM ℕ α ↦ (⟨r.ret, tFail + r.time⟩ : TimeM ℕ α))
                  (condSucc μ hpos)) res *
                (((k + 1 : ℕ) : ℝ≥0∞) * (B : ℝ≥0∞)) := tsum_le_tsum hle
        _ = (∑' res, ((sumFailTimes (condFail μ hq) k).bind fun tFail ↦
                PMF.map (fun r : TimeM ℕ α ↦ (⟨r.ret, tFail + r.time⟩ : TimeM ℕ α))
                  (condSucc μ hpos)) res) *
                (((k + 1 : ℕ) : ℝ≥0∞) * (B : ℝ≥0∞)) := ENNReal.tsum_mul_right
        _ = ((k + 1 : ℕ) : ℝ≥0∞) * (B : ℝ≥0∞) := by rw [PMF.tsum_coe, one_mul]
    calc ∑' k : ℕ, geomPMF q hq_lt1 k * _
        ≤ ∑' k : ℕ, geomPMF q hq_lt1 k * (((k + 1 : ℕ) : ℝ≥0∞) * (B : ℝ≥0∞)) :=
          tsum_le_tsum fun k ↦ by gcongr; exact hstep k
      _ = (1 - q) * (∑' k : ℕ, ((k + 1 : ℕ) : ℝ≥0∞) * q ^ k) * (B : ℝ≥0∞) := by
          rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_right]
          refine tsum_congr fun k ↦ by simp only [geomPMF, DFunLike.coe]; ring
      _ = (1 - q) * ((1 - q)⁻¹ * (1 - q)⁻¹) * (B : ℝ≥0∞) := by rw [tsum_succ_mul_pow]
      _ = (B : ℝ≥0∞) / p := by
          rw [hp_eq, ← mul_assoc, ENNReal.mul_inv_cancel hp0 hptop, one_mul, div_eq_mul_inv,
            mul_comm]
  · simp only [hq, ↓reduceDIte]
    have hq0 : q = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hq)
    have hp1 : p = 1 := by rw [← hp_eq, hq0, tsub_zero]
    rw [hp1, div_one]
    calc ∑' res : TimeM ℕ α, condSucc μ hpos res * (res.time : ℝ≥0∞)
        ≤ ∑' res : TimeM ℕ α, condSucc μ hpos res * (B : ℝ≥0∞) := by
          refine tsum_le_tsum fun res ↦ ?_
          by_cases hmem : res ∈ (condSucc μ hpos).support
          · gcongr; exact_mod_cast hsucc_B res hmem
          · rw [PMF.mem_support_iff, not_not] at hmem; simp [hmem]
      _ = (∑' res, condSucc μ hpos res) * (B : ℝ≥0∞) := ENNReal.tsum_mul_right
      _ = (B : ℝ≥0∞) := by rw [PMF.tsum_coe, one_mul]

/-- Tail bound of `repeatUntilSuccess`: exceeding `k * B` steps requires at least `k` consecutive
failures, so has probability at most `q ^ k`. -/
theorem repeatUntilSuccess_tail_prob_le {α : Type} {μ : PMF (TimeM ℕ (Option α))}
    (hpos : 0 < μ.toOuterMeasure {x | x.ret.isSome}) {B : ℕ}
    (hB : ∀ x ∈ μ.support, x.time ≤ B) (k : ℕ) :
    (repeatUntilSuccess μ hpos).toOuterMeasure {res | k * B < res.time} ≤
      (μ.toOuterMeasure {x | x.ret.isNone}) ^ k := by
  induction k with
  | zero =>
    rw [pow_zero]
    exact Cslib.Probability.PMF.toOuterMeasure_le_one _ _
  | succ k ih =>
    rw [repeatUntilSuccess_eq_bind, PMF.toOuterMeasure_bind_apply]
    have hterm : ∀ x : TimeM ℕ (Option α),
        μ x * (match x.ret with
          | some a => PMF.pure (⟨a, x.time⟩ : TimeM ℕ α)
          | none => PMF.map (fun r : TimeM ℕ α ↦
              (⟨r.ret, x.time + r.time⟩ : TimeM ℕ α))
              (repeatUntilSuccess μ hpos)).toOuterMeasure {res | (k + 1) * B < res.time} ≤
        μ x * (Set.indicator {r : TimeM ℕ (Option α) | r.ret.isNone} 1 x *
          (repeatUntilSuccess μ hpos).toOuterMeasure {res | k * B < res.time}) := by
      intro x
      by_cases hmem : x ∈ μ.support
      · have hxB : x.time ≤ B := hB x hmem
        cases hx : x.ret with
        | some a =>
          have hnot : ¬ (k + 1) * B < x.time := by rw [Nat.succ_mul]; omega
          simp [PMF.toOuterMeasure_pure_apply, hnot]
        | none =>
          simp only [Set.indicator_of_mem, Set.mem_ofPred_eq, hx, Option.isNone_none, Pi.one_apply,
            one_mul]
          refine mul_le_mul_of_nonneg_left ?_ zero_le
          rw [Cslib.Probability.PMF.toOuterMeasure_eq_tsum_mul_indicator,
            Cslib.Probability.PMF.tsum_map_mul,
            Cslib.Probability.PMF.toOuterMeasure_eq_tsum_mul_indicator]
          refine tsum_le_tsum fun r ↦ ?_
          refine mul_le_mul_of_nonneg_left ?_ zero_le
          by_cases hgt : (k + 1) * B < x.time + r.time
          · have hgt' : k * B < r.time := by rw [Nat.succ_mul] at hgt; omega
            simp [hgt, hgt']
          · simp [hgt]
      · rw [PMF.mem_support_iff, not_not] at hmem; simp [hmem]
    calc ∑' x, μ x * _
        ≤ ∑' x, μ x * (Set.indicator {r : TimeM ℕ (Option α) | r.ret.isNone} 1 x *
            (repeatUntilSuccess μ hpos).toOuterMeasure {res | k * B < res.time}) :=
          tsum_le_tsum hterm
      _ = (∑' x, μ x * Set.indicator {r : TimeM ℕ (Option α) | r.ret.isNone} 1 x) *
            (repeatUntilSuccess μ hpos).toOuterMeasure {res | k * B < res.time} := by
          rw [← ENNReal.tsum_mul_right]; refine tsum_congr fun _ ↦ by ring
      _ = μ.toOuterMeasure {x | x.ret.isNone} *
            (repeatUntilSuccess μ hpos).toOuterMeasure {res | k * B < res.time} := by
          rw [← Cslib.Probability.PMF.toOuterMeasure_eq_tsum_mul_indicator]
      _ ≤ μ.toOuterMeasure {x | x.ret.isNone} * (μ.toOuterMeasure {x | x.ret.isNone}) ^ k := by
          gcongr
      _ = (μ.toOuterMeasure {x | x.ret.isNone}) ^ (k + 1) := (pow_succ' _ _).symm

/-- Sequential Las Vegas trial schedule: run each trial in `trials` in order, returning immediately
on the first `some a`, and falling back to `tail` if all finite-prefix trials fail. -/
noncomputable def runSchedule {α : Type} :
    List (PMF (TimeM ℕ (Option α))) → PMF (TimeM ℕ α) → PMF (TimeM ℕ α)
  | [], tail => tail
  | μ :: rest, tail =>
    μ.bind fun res ↦
      match res.ret with
      | some a => PMF.pure ⟨a, res.time⟩
      | none => (runSchedule rest tail).map fun res' ↦ ⟨res'.ret, res.time + res'.time⟩

/-- `runSchedule` splits cleanly over list concatenation. -/
theorem runSchedule_append {α : Type} (L₁ L₂ : List (PMF (TimeM ℕ (Option α))))
    (tail : PMF (TimeM ℕ α)) :
    runSchedule (L₁ ++ L₂) tail = runSchedule L₁ (runSchedule L₂ tail) := by
  induction L₁ with
  | nil => rfl
  | cons μ rest ih =>
    simp only [List.cons_append, runSchedule, ih]

/-- Soundness of `runSchedule`: if every trial in `trials` and `tail` returns only values
satisfying `P`, then every outcome of `runSchedule trials tail` satisfies `P`. -/
theorem runSchedule_sound {α : Type} {P : α → Prop}
    (trials : List (PMF (TimeM ℕ (Option α)))) (tail : PMF (TimeM ℕ α))
    (hT : ∀ μ ∈ trials, ∀ x ∈ μ.support, ∀ a, x.ret = some a → P a)
    (htail : ∀ y ∈ tail.support, P y.ret) :
    ∀ y ∈ (runSchedule trials tail).support, P y.ret := by
  induction trials with
  | nil => exact htail
  | cons μ rest ih =>
    intro y hy
    unfold runSchedule at hy
    rw [PMF.mem_support_bind_iff] at hy
    obtain ⟨x, hx, hcont⟩ := hy
    cases hret : x.ret with
    | some a =>
      rw [hret] at hcont
      simp only [PMF.support_pure, Set.mem_singleton_iff] at hcont
      subst hcont
      exact hT μ List.mem_cons_self x hx a hret
    | none =>
      rw [hret] at hcont
      simp only [PMF.mem_support_map_iff] at hcont
      obtain ⟨y', hy', rfl⟩ := hcont
      exact ih (fun ν hν ↦ hT ν (List.mem_cons_of_mem _ hν)) y' hy'

/-- One-step expected time recurrence for `runSchedule`. -/
theorem expectedTime_runSchedule_cons_le {α : Type} (μ : PMF (TimeM ℕ (Option α)))
    (rest : List (PMF (TimeM ℕ (Option α)))) (tail : PMF (TimeM ℕ α)) {B : ℕ}
    (hB : ∀ x ∈ μ.support, x.time ≤ B) :
    expectedTime (runSchedule (μ :: rest) tail) ≤
      (B : ℝ≥0∞) + μ.toOuterMeasure {x | x.ret.isNone} * expectedTime (runSchedule rest tail) := by
  conv_lhs => unfold expectedTime runSchedule
  rw [Cslib.Probability.PMF.tsum_bind_mul]
  have hterm : ∀ x : TimeM ℕ (Option α),
      μ x * (∑' y : TimeM ℕ α,
        (match x.ret with
          | some a => PMF.pure (⟨a, x.time⟩ : TimeM ℕ α)
          | none => PMF.map (fun r : TimeM ℕ α ↦ (⟨r.ret, x.time + r.time⟩ : TimeM ℕ α))
              (runSchedule rest tail)) y *
          (y.time : ℝ≥0∞)) ≤
      μ x * (B : ℝ≥0∞) +
        (μ x * Set.indicator {r : TimeM ℕ (Option α) | r.ret.isNone} 1 x) *
          expectedTime (runSchedule rest tail) := by
    intro x
    by_cases hmem : x ∈ μ.support
    · have hxB : (x.time : ℝ≥0∞) ≤ (B : ℝ≥0∞) := by exact_mod_cast hB x hmem
      cases hx : x.ret with
      | some a =>
        simp only [Set.indicator_of_notMem, Set.mem_ofPred_eq, hx, Option.isNone_some,
          Bool.false_eq_true, not_false_eq_true, mul_zero, zero_mul, add_zero]
        have hpure : (∑' y : TimeM ℕ α, PMF.pure (⟨a, x.time⟩ : TimeM ℕ α) y * (y.time : ℝ≥0∞)) =
            (x.time : ℝ≥0∞) := by
          rw [tsum_eq_single (⟨a, x.time⟩ : TimeM ℕ α)]
          · simp [PMF.pure_apply]
          · intro y hne; simp [PMF.pure_apply, hne]
        rw [hpure]; gcongr
      | none =>
        simp only [Set.indicator_of_mem, Set.mem_ofPred_eq, hx, Option.isNone_none, Pi.one_apply,
          mul_one]
        rw [Cslib.Probability.PMF.tsum_map_mul]
        have hmap_eq : (∑' r : TimeM ℕ α, runSchedule rest tail r * ((x.time +
          r.time : ℕ) : ℝ≥0∞)) =
            (x.time : ℝ≥0∞) + expectedTime (runSchedule rest tail) := by
          simp_rw [Nat.cast_add, mul_add]
          rw [tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
          rfl
        rw [hmap_eq, mul_add]
        gcongr
    · rw [PMF.mem_support_iff, not_not] at hmem; simp [hmem]
  calc _ ≤ ∑' x, (μ x * (B : ℝ≥0∞) +
            (μ x * Set.indicator {r : TimeM ℕ (Option α) | r.ret.isNone} 1 x) *
              expectedTime (runSchedule rest tail)) := tsum_le_tsum hterm
    _ = (∑' x, μ x * (B : ℝ≥0∞)) +
          (∑' x, (μ x * Set.indicator {r : TimeM ℕ (Option α) | r.ret.isNone} 1 x) *
            expectedTime (runSchedule rest tail)) := tsum_add
    _ = (B : ℝ≥0∞) +
      μ.toOuterMeasure {x | x.ret.isNone} * expectedTime (runSchedule rest tail) := by
        rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul, ENNReal.tsum_mul_right,
          ← Cslib.Probability.PMF.toOuterMeasure_eq_tsum_mul_indicator]

/-- One-step tail-probability recurrence for `runSchedule`. -/
theorem tail_prob_runSchedule_cons_le {α : Type} (μ : PMF (TimeM ℕ (Option α)))
    (rest : List (PMF (TimeM ℕ (Option α)))) (tail : PMF (TimeM ℕ α)) {B M : ℕ}
    (hB : ∀ x ∈ μ.support, x.time ≤ B) :
    (runSchedule (μ :: rest) tail).toOuterMeasure {res | B + M < res.time} ≤
      μ.toOuterMeasure {x | x.ret.isNone} *
        (runSchedule rest tail).toOuterMeasure {res | M < res.time} := by
  conv_lhs => unfold runSchedule
  rw [PMF.toOuterMeasure_bind_apply]
  have hterm : ∀ x : TimeM ℕ (Option α),
      μ x * (match x.ret with
        | some a => PMF.pure (⟨a, x.time⟩ : TimeM ℕ α)
        | none => PMF.map (fun r : TimeM ℕ α ↦
            (⟨r.ret, x.time + r.time⟩ : TimeM ℕ α)) (runSchedule rest tail)).toOuterMeasure
            {res | B + M < res.time} ≤
      μ x * (Set.indicator {r : TimeM ℕ (Option α) | r.ret.isNone} 1 x *
        (runSchedule rest tail).toOuterMeasure {res | M < res.time}) := by
    intro x
    by_cases hmem : x ∈ μ.support
    · have hxB : x.time ≤ B := hB x hmem
      cases hx : x.ret with
      | some a =>
        have hnot : ¬ B + M < x.time := by omega
        simp [PMF.toOuterMeasure_pure_apply, hnot]
      | none =>
        simp only [Set.indicator_of_mem, Set.mem_ofPred_eq, hx, Option.isNone_none, Pi.one_apply,
          one_mul]
        refine mul_le_mul_of_nonneg_left ?_ zero_le
        rw [Cslib.Probability.PMF.toOuterMeasure_eq_tsum_mul_indicator,
          Cslib.Probability.PMF.tsum_map_mul,
          Cslib.Probability.PMF.toOuterMeasure_eq_tsum_mul_indicator]
        refine tsum_le_tsum fun r ↦ ?_
        refine mul_le_mul_of_nonneg_left ?_ zero_le
        by_cases hgt : B + M < x.time + r.time
        · have hgt' : M < r.time := by omega
          simp [hgt, hgt']
        · simp [hgt]
    · rw [PMF.mem_support_iff, not_not] at hmem; simp [hmem]
  calc _ ≤ ∑' x, μ x * (Set.indicator {r : TimeM ℕ (Option α) | r.ret.isNone} 1 x *
            (runSchedule rest tail).toOuterMeasure {res | M < res.time}) :=
          tsum_le_tsum hterm
    _ = (∑' x, μ x * Set.indicator {r : TimeM ℕ (Option α) | r.ret.isNone} 1 x) *
          (runSchedule rest tail).toOuterMeasure {res | M < res.time} := by
        rw [← ENNReal.tsum_mul_right]; refine tsum_congr fun _ ↦ by ring
    _ = μ.toOuterMeasure {x | x.ret.isNone} *
          (runSchedule rest tail).toOuterMeasure {res | M < res.time} := by
        rw [← Cslib.Probability.PMF.toOuterMeasure_eq_tsum_mul_indicator]

/-! ### Geometric doubling schedule and Las Vegas algorithms (`main.tex:869-945`) -/

/-- Distinct geometric doubling scales `cur, 2*cur, 4*cur, ...` strictly below the cap `U`. -/
def doublingScales (cur U : ℕ) : List ℕ :=
  if h : 0 < cur ∧ cur < U then
    cur :: doublingScales (2 * cur) U
  else []
termination_by U - cur

/-- `doublingScales s U` equals `(List.range K).map (2^i * s)` with `2^(K-1)*s < U ≤ 2^K*s`. -/
theorem doublingScales_eq_map_range (s U : ℕ) (hs : 0 < s) :
    ∃ K : ℕ, doublingScales s U = (List.range K).map (fun i ↦ 2 ^ i * s) ∧
      (∀ i < K, 2 ^ i * s < U) ∧ U ≤ 2 ^ K * s := by
  revert hs
  fun_induction doublingScales s U with
  | case1 cur h ih =>
    intro _
    obtain ⟨K', hlist, hlt, hge⟩ := ih (by omega)
    refine ⟨K' + 1, ?_, ?_, ?_⟩
    · rw [List.range_succ_eq_map, List.map_cons, List.map_map, hlist]
      congr 1
      · simp
      · refine List.map_congr_left fun i _ ↦ ?_
        simp only [Function.comp, pow_succ]; ring
    · intro i hi
      cases i with
      | zero => simpa using h.2
      | succ j =>
        have hj : j < K' := by omega
        have := hlt j hj
        calc 2 ^ (j + 1) * cur = 2 ^ j * (2 * cur) := by rw [pow_succ]; ring
          _ < U := this
    · calc U ≤ 2 ^ K' * (2 * cur) := hge
        _ = 2 ^ (K' + 1) * cur := by rw [pow_succ]; ring
  | case2 cur h =>
    intro hs
    have hge : U ≤ cur := by omega
    refine ⟨0, rfl, fun i hi ↦ (Nat.not_lt_zero i hi).elim, by simpa using hge⟩

/-- Repeat every element of a list `q` times in order. -/
def repeatEach {α : Type} (q : ℕ) (xs : List α) : List α :=
  xs.flatMap (List.replicate q)

/-- Expected time of a prefix of trials bounded by `Bs` followed by `tail`. -/
theorem expectedTime_prefix_le {α : Type}
    (trials : List (PMF (TimeM ℕ (Option α)))) (Bs : List ℕ) (tail : PMF (TimeM ℕ α))
    (hB : List.Forall₂ (fun μ B ↦ ∀ x ∈ μ.support, x.time ≤ B) trials Bs) :
    expectedTime (runSchedule trials tail) ≤ (Bs.sum : ℝ≥0∞) + expectedTime tail := by
  induction hB with
  | nil => simp [runSchedule]
  | @cons μ B rest Bs' hhd _ ih =>
    have h1 := expectedTime_runSchedule_cons_le μ rest tail hhd
    have hprob1 : μ.toOuterMeasure {x | x.ret.isNone} ≤ 1 :=
      Cslib.Probability.PMF.toOuterMeasure_le_one _ _
    calc expectedTime (runSchedule (μ :: rest) tail)
        ≤ (B : ℝ≥0∞) + μ.toOuterMeasure {x | x.ret.isNone} *
            expectedTime (runSchedule rest tail) := h1
      _ ≤ (B : ℝ≥0∞) + 1 * expectedTime (runSchedule rest tail) := by gcongr
      _ = (B : ℝ≥0∞) + expectedTime (runSchedule rest tail) := by rw [one_mul]
      _ ≤ (B : ℝ≥0∞) + ((Bs'.sum : ℝ≥0∞) + expectedTime tail) := by gcongr
      _ = ((B :: Bs').sum : ℝ≥0∞) + expectedTime tail := by
          simp only [List.sum_cons, Nat.cast_add]; rw [add_assoc]

/-- Expected time of a suffix of trials with uniform failure bound `pFail` followed by `tail`. -/
theorem expectedTime_suffix_le {α : Type} (pFail : ℝ≥0∞)
    (trials : List (PMF (TimeM ℕ (Option α)))) (Bs : List ℕ) (tail : PMF (TimeM ℕ α))
    (hB : List.Forall₂ (fun μ B ↦
      (∀ x ∈ μ.support, x.time ≤ B) ∧ μ.toOuterMeasure {x | x.ret.isNone} ≤ pFail) trials Bs) :
    expectedTime (runSchedule trials tail) ≤
      (∑ j ∈ Finset.range Bs.length, pFail ^ j * ((Bs.getD j 0 : ℕ) : ℝ≥0∞)) +
        pFail ^ Bs.length * expectedTime tail := by
  induction hB with
  | nil => simp [runSchedule]
  | @cons μ B rest Bs' hhd _ ih =>
    have h1 := expectedTime_runSchedule_cons_le μ rest tail hhd.1
    have hsum_shift :
        (B : ℝ≥0∞) +
          pFail * (∑ j ∈ Finset.range Bs'.length, pFail ^ j * ((Bs'.getD j 0 : ℕ) : ℝ≥0∞)) =
        ∑ j ∈ Finset.range (B :: Bs').length, pFail ^ j * (((B :: Bs').getD j 0 : ℕ) : ℝ≥0∞) := by
      rw [List.length_cons, Finset.sum_range_succ', pow_zero, one_mul, Finset.mul_sum, add_comm]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [pow_succ', mul_assoc]; rfl
    calc expectedTime (runSchedule (μ :: rest) tail)
        ≤ (B : ℝ≥0∞) + μ.toOuterMeasure {x | x.ret.isNone} *
            expectedTime (runSchedule rest tail) := h1
      _ ≤ (B : ℝ≥0∞) + pFail * expectedTime (runSchedule rest tail) := by
          have := hhd.2; gcongr
      _ ≤ (B : ℝ≥0∞) + pFail *
            ((∑ j ∈ Finset.range Bs'.length, pFail ^ j * ((Bs'.getD j 0 : ℕ) : ℝ≥0∞)) +
              pFail ^ Bs'.length * expectedTime tail) := by gcongr
      _ = ((B : ℝ≥0∞) +
            pFail * (∑ j ∈ Finset.range Bs'.length, pFail ^ j * ((Bs'.getD j 0 : ℕ) : ℝ≥0∞))) +
            (pFail * pFail ^ Bs'.length) * expectedTime tail := by
          rw [mul_add, ← add_assoc, mul_assoc]
      _ = (∑ j ∈ Finset.range (B :: Bs').length, pFail ^ j * (((B :: Bs').getD j 0 : ℕ) : ℝ≥0∞)) +
            pFail ^ (B :: Bs').length * expectedTime tail := by
          rw [hsum_shift, ← pow_succ', List.length_cons]

/-- Tail probability after a prefix of trials bounded by `Bs`. -/
theorem tail_prob_prefix_le {α : Type}
    (trials : List (PMF (TimeM ℕ (Option α)))) (Bs : List ℕ) (tail : PMF (TimeM ℕ α)) (M : ℕ)
    (hB : List.Forall₂ (fun μ B ↦ ∀ x ∈ μ.support, x.time ≤ B) trials Bs) :
    (runSchedule trials tail).toOuterMeasure {res | Bs.sum + M < res.time} ≤
      tail.toOuterMeasure {res | M < res.time} := by
  induction hB with
  | nil => simp [runSchedule]
  | @cons μ B rest Bs' hhd _ ih =>
    rw [List.sum_cons, add_assoc]
    have h1 := tail_prob_runSchedule_cons_le μ rest tail (M := Bs'.sum + M) hhd
    have hp1 : μ.toOuterMeasure {x | x.ret.isNone} ≤ 1 :=
      Cslib.Probability.PMF.toOuterMeasure_le_one _ _
    calc (runSchedule (μ :: rest) tail).toOuterMeasure {res | B + (Bs'.sum + M) < res.time}
        ≤ μ.toOuterMeasure {x | x.ret.isNone} *
            (runSchedule rest tail).toOuterMeasure {res | Bs'.sum + M < res.time} := h1
      _ ≤ 1 * (runSchedule rest tail).toOuterMeasure {res | Bs'.sum + M < res.time} := by gcongr
      _ = (runSchedule rest tail).toOuterMeasure {res | Bs'.sum + M < res.time} := one_mul _
      _ ≤ tail.toOuterMeasure {res | M < res.time} := ih

/-- Tail probability after `q` independent copies of `μ` bounded by `B`. -/
theorem tail_prob_replicate_le {α : Type} (μ : PMF (TimeM ℕ (Option α)))
    (tail : PMF (TimeM ℕ α)) {B : ℕ} (hB : ∀ x ∈ μ.support, x.time ≤ B) (q : ℕ) :
    (runSchedule (List.replicate q μ) tail).toOuterMeasure {res | q * B < res.time} ≤
      (μ.toOuterMeasure {x | x.ret.isNone}) ^ q := by
  induction q with
  | zero =>
    rw [pow_zero]; exact Cslib.Probability.PMF.toOuterMeasure_le_one _ _
  | succ k ih =>
    rw [List.replicate_succ, Nat.succ_mul, add_comm]
    have h1 := tail_prob_runSchedule_cons_le μ (List.replicate k μ) tail (M := k * B) hB
    calc _ ≤ μ.toOuterMeasure {x | x.ret.isNone} *
            (runSchedule (List.replicate k μ) tail).toOuterMeasure {res | k * B < res.time} := h1
      _ ≤ μ.toOuterMeasure {x | x.ret.isNone} * (μ.toOuterMeasure {x | x.ret.isNone}) ^ k := by
          gcongr
      _ = (μ.toOuterMeasure {x | x.ret.isNone}) ^ (k + 1) := (pow_succ' _ _).symm


/-- Repeating each element once is the identity. -/
theorem repeatEach_one {α : Type} (xs : List α) : repeatEach 1 xs = xs := by
  unfold repeatEach; induction xs <;> simp [*]

/-- `repeatEach` distributes over list append. -/
theorem repeatEach_append {α : Type} (q : ℕ) (xs ys : List α) :
    repeatEach q (xs ++ ys) = repeatEach q xs ++ repeatEach q ys := by
  unfold repeatEach; exact List.flatMap_append

/-- `repeatEach` on a cons prepends `List.replicate q x`. -/
theorem repeatEach_cons {α : Type} (q : ℕ) (x : α) (xs : List α) :
    repeatEach q (x :: xs) = List.replicate q x ++ repeatEach q xs := by
  unfold repeatEach; exact List.flatMap_cons

/-- Membership in `repeatEach q xs` implies membership in `xs`. -/
theorem mem_of_mem_repeatEach {α : Type} {q : ℕ} {xs : List α} {x : α}
    (hx : x ∈ repeatEach q xs) : x ∈ xs := by
  unfold repeatEach at hx
  rw [List.mem_flatMap] at hx
  obtain ⟨y, hy, hrep⟩ := hx
  rw [(List.mem_replicate.mp hrep).2]
  exact hy

/-- Sum of `f` mapped over `repeatEach q xs` equals `q * (xs.map f).sum`. -/
theorem sum_map_repeatEach {α : Type} (q : ℕ) (xs : List α) (f : α → ℕ) :
    ((repeatEach q xs).map f).sum = q * (xs.map f).sum := by
  induction xs with
  | nil => simp [repeatEach]
  | cons x xs ih =>
    rw [repeatEach_cons, List.map_append, List.sum_append, List.map_replicate, List.sum_replicate,
      smul_eq_mul, ih, List.map_cons, List.sum_cons, mul_add]

end Papers.arxiv_2608_16123
