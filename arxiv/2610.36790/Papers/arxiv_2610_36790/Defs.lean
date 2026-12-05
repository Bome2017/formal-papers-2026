module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ze-Chun Hu, Renming Song, Li Wang, "Laws of
   the iterated logarithm for the range of once-reinforced random walk on $\mathbb{Z}$",
   arXiv:2610.36790 (v1), https://arxiv.org/abs/2610.36790v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Independence.InfinitePi

import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Definitions and Canonical Construction of Once-Reinforced Random Walk on `ℤ`

This module defines the once-reinforced random walk (ORRW) on `ℤ` with reinforcement parameter
`c > 0`, its running maximum `M_n`, running minimum `m_n`, range process `R_n = M_n - m_n`,
inverse range process `S_k = inf {n ≥ 0 : R_n = k}`, and inverse range increments
`T_i = S_{i+1} - S_i`. It also develops pathwise structural properties of nearest-neighbor
walks on `ℤ` and constructs an explicit canonical probability space realizing the ORRW for every
`c > 0`, all proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2610_36790.pathMax`, `Papers.arxiv_2610_36790.pathMin`,
  `Papers.arxiv_2610_36790.pathRange`, `Papers.arxiv_2610_36790.pathInvRange`:
  deterministic pathwise running extrema, range, and inverse range of a sequence `x : ℕ → ℤ`.
* `Papers.arxiv_2610_36790.runningMax`, `Papers.arxiv_2610_36790.runningMin`,
  `Papers.arxiv_2610_36790.rangeWalk`, `Papers.arxiv_2610_36790.invRange`,
  `Papers.arxiv_2610_36790.rangeIncrement`: stochastic processes `M_n`, `m_n`, `R_n`, `S_k`,
  and `T_i` associated with a walk `X : ℕ → Ω → ℤ`.
* `Papers.arxiv_2610_36790.orrwUpProb`, `Papers.arxiv_2610_36790.IsOnceReinforcedWalk`:
  transition probabilities and law specification of the once-reinforced random walk on `ℤ`.
* `Papers.arxiv_2610_36790.canonicalORRWMeasure`, `Papers.arxiv_2610_36790.canonicalORRWWalk`,
  `Papers.arxiv_2610_36790.isOnceReinforcedWalk_canonical`: canonical product-space witness
  proving that `IsOnceReinforcedWalk` is inhabited for every `c > 0`.

## Source correspondence

* Section 1, Equation `\eqref{1.1}` (`R_n := M_n - m_n`), and Equation
  `\eqref{1.2}` (`S_k := \inf\{n \ge 0 : R_n = k\}`) of `arXiv:2610.36790v1`.

## Formalization Notes

None.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2610_36790

/-! ### 1. Pathwise running extrema, range, and inverse range -/

section Pathwise

/-- Running maximum `max_{0 ≤ j ≤ n} x j` of a sequence `x : ℕ → ℤ`. -/
def pathMax (x : ℕ → ℤ) (n : ℕ) : ℤ :=
  (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one x

/-- Running minimum `min_{0 ≤ j ≤ n} x j` of a sequence `x : ℕ → ℤ`. -/
def pathMin (x : ℕ → ℤ) (n : ℕ) : ℤ :=
  (Finset.range (n + 1)).inf' Finset.nonempty_range_add_one x

/-- Pathwise range `pathMax x n - pathMin x n` of a sequence `x : ℕ → ℤ` up to time `n`. -/
def pathRange (x : ℕ → ℤ) (n : ℕ) : ℕ :=
  (pathMax x n - pathMin x n).toNat

/-- Pathwise inverse range `inf {n ≥ 0 : pathRange x n = k}` at level `k : ℕ`. -/
noncomputable def pathInvRange (x : ℕ → ℤ) (k : ℕ) : ℕ :=
  sInf {n : ℕ | pathRange x n = k}

theorem pathMax_def (x : ℕ → ℤ) (n : ℕ) :
    pathMax x n = (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one x := by rfl

theorem pathMin_def (x : ℕ → ℤ) (n : ℕ) :
    pathMin x n = (Finset.range (n + 1)).inf' Finset.nonempty_range_add_one x := by rfl

theorem pathRange_def (x : ℕ → ℤ) (n : ℕ) :
    pathRange x n = (pathMax x n - pathMin x n).toNat := by rfl

theorem pathInvRange_def (x : ℕ → ℤ) (k : ℕ) :
    pathInvRange x k = sInf {n : ℕ | pathRange x n = k} := by rfl

@[simp]
theorem pathMax_zero (x : ℕ → ℤ) : pathMax x 0 = x 0 := by
  simp [pathMax]

@[simp]
theorem pathMin_zero (x : ℕ → ℤ) : pathMin x 0 = x 0 := by
  simp [pathMin]

@[simp]
theorem pathRange_zero (x : ℕ → ℤ) : pathRange x 0 = 0 := by
  simp [pathRange]

theorem pathMax_succ (x : ℕ → ℤ) (n : ℕ) :
    pathMax x (n + 1) = max (pathMax x n) (x (n + 1)) := by
  simp only [pathMax, Finset.range_add_one]
  rw [Finset.sup'_insert]
  exact max_comm _ _

theorem pathMin_succ (x : ℕ → ℤ) (n : ℕ) :
    pathMin x (n + 1) = min (pathMin x n) (x (n + 1)) := by
  simp only [pathMin, Finset.range_add_one]
  rw [Finset.inf'_insert]
  exact min_comm _ _

theorem le_pathMax {x : ℕ → ℤ} {j n : ℕ} (hjn : j ≤ n) : x j ≤ pathMax x n :=
  Finset.le_sup' x (Finset.mem_range.mpr (Nat.lt_succ_of_le hjn))

theorem pathMin_le {x : ℕ → ℤ} {j n : ℕ} (hjn : j ≤ n) : pathMin x n ≤ x j :=
  Finset.inf'_le x (Finset.mem_range.mpr (Nat.lt_succ_of_le hjn))

theorem pathMin_le_pathMax (x : ℕ → ℤ) (n : ℕ) : pathMin x n ≤ pathMax x n :=
  (pathMin_le (Nat.zero_le n)).trans (le_pathMax (Nat.zero_le n))

theorem coe_pathRange (x : ℕ → ℤ) (n : ℕ) :
    (pathRange x n : ℤ) = pathMax x n - pathMin x n :=
  Int.toNat_of_nonneg (sub_nonneg.mpr (pathMin_le_pathMax x n))

theorem monotone_pathMax (x : ℕ → ℤ) : Monotone (pathMax x) := by
  intro m n hmn
  induction hmn with
  | refl => exact le_rfl
  | @step k _ ih => exact ih.trans (by rw [pathMax_succ]; exact le_max_left _ _)

theorem antitone_pathMin (x : ℕ → ℤ) : Antitone (pathMin x) := by
  intro m n hmn
  induction hmn with
  | refl => exact le_rfl
  | @step k _ ih =>
    have hstep : pathMin x (k + 1) ≤ pathMin x k := by
      rw [pathMin_succ]; exact min_le_left _ _
    exact hstep.trans ih

theorem monotone_pathRange (x : ℕ → ℤ) : Monotone (pathRange x) := by
  intro m n hmn
  rw [← Int.ofNat_le, coe_pathRange, coe_pathRange]
  exact sub_le_sub (monotone_pathMax x hmn) (antitone_pathMin x hmn)

/-- A deterministic trajectory `x : ℕ → ℤ` is a nearest-neighbor path started at `0` if `x 0 = 0`
and every increment `x (n + 1) - x n` lies in `{1, -1}`. -/
def IsNearestNeighborPath (x : ℕ → ℤ) : Prop :=
  x 0 = 0 ∧ ∀ n : ℕ, x (n + 1) = x n + 1 ∨ x (n + 1) = x n - 1

theorem isNearestNeighborPath_iff {x : ℕ → ℤ} :
    IsNearestNeighborPath x ↔
      x 0 = 0 ∧ ∀ n : ℕ, x (n + 1) = x n + 1 ∨ x (n + 1) = x n - 1 := Iff.rfl

theorem IsNearestNeighborPath.zero {x : ℕ → ℤ} (hx : IsNearestNeighborPath x) : x 0 = 0 := hx.1

theorem IsNearestNeighborPath.step {x : ℕ → ℤ} (hx : IsNearestNeighborPath x) (n : ℕ) :
    x (n + 1) = x n + 1 ∨ x (n + 1) = x n - 1 := hx.2 n

theorem IsNearestNeighborPath.pathRange_one {x : ℕ → ℤ} (hx : IsNearestNeighborPath x) :
    pathRange x 1 = 1 := by
  rcases hx.2 0 with h1 | h1 <;>
    simp [pathRange, pathMax_succ, pathMin_succ, hx.1, h1]

theorem IsNearestNeighborPath.pathRange_succ_eq_or_add_one {x : ℕ → ℤ}
    (hx : IsNearestNeighborPath x) (n : ℕ) :
    pathRange x (n + 1) = pathRange x n ∨ pathRange x (n + 1) = pathRange x n + 1 := by
  have hmax_le : pathMax x n ≤ pathMax x (n + 1) := monotone_pathMax x (Nat.le_succ n)
  have hmin_le : pathMin x (n + 1) ≤ pathMin x n := antitone_pathMin x (Nat.le_succ n)
  have hxn_le : x n ≤ pathMax x n := le_pathMax le_rfl
  have hmin_xn : pathMin x n ≤ x n := pathMin_le le_rfl
  rcases hx.2 n with hup | hdn
  · have hmax' : pathMax x (n + 1) ≤ pathMax x n + 1 := by
      rw [pathMax_succ, hup]; exact max_le (by omega) (by omega)
    have hmin' : pathMin x (n + 1) = pathMin x n := by
      rw [pathMin_succ, hup]; exact min_eq_left (by omega)
    have h1 : (pathRange x (n + 1) : ℤ) = pathMax x (n + 1) - pathMin x n := by
      rw [coe_pathRange, hmin']
    have h0 : (pathRange x n : ℤ) = pathMax x n - pathMin x n := coe_pathRange x n
    omega
  · have hmax' : pathMax x (n + 1) = pathMax x n := by
      rw [pathMax_succ, hdn]; exact max_eq_left (by omega)
    have hmin' : pathMin x n - 1 ≤ pathMin x (n + 1) := by
      rw [pathMin_succ, hdn]; exact le_min (by omega) (by omega)
    have h1 : (pathRange x (n + 1) : ℤ) = pathMax x n - pathMin x (n + 1) := by
      rw [coe_pathRange, hmax']
    have h0 : (pathRange x n : ℤ) = pathMax x n - pathMin x n := coe_pathRange x n
    omega

theorem IsNearestNeighborPath.pathRange_le {x : ℕ → ℤ} (hx : IsNearestNeighborPath x) (n : ℕ) :
    pathRange x n ≤ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rcases hx.pathRange_succ_eq_or_add_one n with h | h <;> omega

theorem IsNearestNeighborPath.exists_pathRange_eq {x : ℕ → ℤ}
    (hx : IsNearestNeighborPath x) {n k : ℕ} (hk : k ≤ pathRange x n) :
    ∃ m ≤ n, pathRange x m = k := by
  induction n with
  | zero =>
    rw [pathRange_zero, Nat.le_zero] at hk
    exact ⟨0, le_rfl, by rw [hk, pathRange_zero]⟩
  | succ n ih =>
    rcases eq_or_lt_of_le hk with rfl | hlt
    · exact ⟨n + 1, le_rfl, rfl⟩
    · rcases hx.pathRange_succ_eq_or_add_one n with h | h
      · rw [h] at hlt
        rcases ih hlt.le with ⟨m, hmn, hm⟩
        exact ⟨m, hmn.trans (Nat.le_succ n), hm⟩
      · have hle : k ≤ pathRange x n := by omega
        rcases ih hle with ⟨m, hmn, hm⟩
        exact ⟨m, hmn.trans (Nat.le_succ n), hm⟩

theorem IsNearestNeighborPath.pathRange_pathInvRange {x : ℕ → ℤ}
    (_hx : IsNearestNeighborPath x) {k : ℕ} (hwit : ∃ n : ℕ, pathRange x n = k) :
    pathRange x (pathInvRange x k) = k :=
  Nat.sInf_mem (s := {n : ℕ | pathRange x n = k}) hwit

theorem IsNearestNeighborPath.le_pathInvRange {x : ℕ → ℤ}
    (hx : IsNearestNeighborPath x) {k : ℕ} (hwit : ∃ n : ℕ, pathRange x n = k) :
    k ≤ pathInvRange x k := by
  have h1 := hx.pathRange_pathInvRange hwit
  have h2 := hx.pathRange_le (pathInvRange x k)
  omega

theorem IsNearestNeighborPath.pathInvRange_le_iff {x : ℕ → ℤ}
    (hx : IsNearestNeighborPath x) {k n : ℕ} (hwit : ∃ m : ℕ, pathRange x m = k) :
    pathInvRange x k ≤ n ↔ k ≤ pathRange x n := by
  constructor
  · intro hle
    calc k = pathRange x (pathInvRange x k) := (hx.pathRange_pathInvRange hwit).symm
      _ ≤ pathRange x n := monotone_pathRange x hle
  · intro hk
    rcases hx.exists_pathRange_eq hk with ⟨m, hmn, hm⟩
    exact (Nat.sInf_le hm).trans hmn

theorem IsNearestNeighborPath.at_boundary_of_pathInvRange {x : ℕ → ℤ}
    (hx : IsNearestNeighborPath x) {k : ℕ} (hk : 1 ≤ k) (hwit : ∃ n : ℕ, pathRange x n = k) :
    let s := pathInvRange x k
    x s = pathMax x s ∨ x s = pathMin x s := by
  intro s
  have hs0 : 1 ≤ s := hk.trans (hx.le_pathInvRange hwit)
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : s ≠ 0)
  have hlt : m < pathInvRange x k := by omega
  have hm_ne : pathRange x m ≠ k := fun h ↦ not_lt_of_ge (Nat.sInf_le h) hlt
  have hms : pathRange x (m + 1) = k := by
    rw [← hm]
    exact hx.pathRange_pathInvRange hwit
  rw [hm]
  rcases hx.pathRange_succ_eq_or_add_one m with hsame | _
  · exact absurd (hsame.symm.trans hms) hm_ne
  · by_contra hnot
    push Not at hnot
    rcases hnot with ⟨hnotmax, hnotmin⟩
    have hmax_eq : pathMax x (m + 1) = pathMax x m := by
      rw [pathMax_succ] at hnotmax ⊢; omega
    have hmin_eq : pathMin x (m + 1) = pathMin x m := by
      rw [pathMin_succ] at hnotmin ⊢; omega
    have hsame : pathRange x (m + 1) = pathRange x m := by
      rw [← Int.ofNat_inj, coe_pathRange, coe_pathRange, hmax_eq, hmin_eq]
    omega

end Pathwise

/-! ### 2. Stochastic processes and once-reinforced random walk specification -/

section WalkDefs

variable {Ω : Type*}

/-- Running maximum `M_n(ω) = max_{0 ≤ j ≤ n} X_j(ω)`. -/
def runningMax (X : ℕ → Ω → ℤ) (n : ℕ) (ω : Ω) : ℤ :=
  pathMax (fun j ↦ X j ω) n

/-- Running minimum `m_n(ω) = min_{0 ≤ j ≤ n} X_j(ω)`. -/
def runningMin (X : ℕ → Ω → ℤ) (n : ℕ) (ω : Ω) : ℤ :=
  pathMin (fun j ↦ X j ω) n

/-- Range process `R_n(ω) = M_n(ω) - m_n(ω)` of a walk `X` up to time `n`. -/
def rangeWalk (X : ℕ → Ω → ℤ) (n : ℕ) (ω : Ω) : ℕ :=
  pathRange (fun j ↦ X j ω) n

/-- Inverse range process `S_k(ω) = inf {n ≥ 0 : R_n(ω) = k}` of a walk `X` at level `k`. -/
noncomputable def invRange (X : ℕ → Ω → ℤ) (k : ℕ) (ω : Ω) : ℕ :=
  pathInvRange (fun j ↦ X j ω) k

/-- Increment `T_i(ω) = S_{i+1}(ω) - S_i(ω)` of the inverse range process. -/
noncomputable def rangeIncrement (X : ℕ → Ω → ℤ) (i : ℕ) (ω : Ω) : ℕ :=
  invRange X (i + 1) ω - invRange X i ω

theorem runningMax_def (X : ℕ → Ω → ℤ) (n : ℕ) (ω : Ω) :
    runningMax X n ω = pathMax (fun j ↦ X j ω) n := by rfl

theorem runningMin_def (X : ℕ → Ω → ℤ) (n : ℕ) (ω : Ω) :
    runningMin X n ω = pathMin (fun j ↦ X j ω) n := by rfl

theorem rangeWalk_def (X : ℕ → Ω → ℤ) (n : ℕ) (ω : Ω) :
    rangeWalk X n ω = pathRange (fun j ↦ X j ω) n := by rfl

theorem invRange_def (X : ℕ → Ω → ℤ) (k : ℕ) (ω : Ω) :
    invRange X k ω = pathInvRange (fun j ↦ X j ω) k := by rfl

theorem rangeIncrement_def (X : ℕ → Ω → ℤ) (i : ℕ) (ω : Ω) :
    rangeIncrement X i ω = invRange X (i + 1) ω - invRange X i ω := by rfl

@[simp]
theorem rangeWalk_zero (X : ℕ → Ω → ℤ) (ω : Ω) : rangeWalk X 0 ω = 0 :=
  pathRange_zero _

theorem monotone_rangeWalk (X : ℕ → Ω → ℤ) (ω : Ω) : Monotone (fun n ↦ rangeWalk X n ω) :=
  monotone_pathRange _

theorem measurable_runningMax [MeasurableSpace Ω] {X : ℕ → Ω → ℤ}
    (hX : ∀ n : ℕ, Measurable (X n)) (n : ℕ) :
    Measurable (runningMax X n) := by
  have h1 : runningMax X n =
      (fun x : Fin (n + 1) → ℤ ↦ Finset.univ.sup' Finset.univ_nonempty x) ∘
        (fun ω (j : Fin (n + 1)) ↦ X j.1 ω) := by
    ext ω
    simp only [Function.comp_apply, runningMax, pathMax]
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le _ _ fun j hj ↦ ?_
      exact Finset.le_sup' (fun k : Fin (n + 1) ↦ X k.1 ω)
        (Finset.mem_univ (⟨j, Finset.mem_range.mp hj⟩ : Fin (n + 1)))
    · refine Finset.sup'_le _ _ fun j _ ↦ ?_
      exact Finset.le_sup' (fun k : ℕ ↦ X k ω) (Finset.mem_range.mpr j.2)
  rw [h1]
  exact Measurable.of_discrete.comp (measurable_pi_iff.mpr fun j ↦ hX j.1)

theorem measurable_runningMin [MeasurableSpace Ω] {X : ℕ → Ω → ℤ}
    (hX : ∀ n : ℕ, Measurable (X n)) (n : ℕ) :
    Measurable (runningMin X n) := by
  have h1 : runningMin X n =
      (fun x : Fin (n + 1) → ℤ ↦ Finset.univ.inf' Finset.univ_nonempty x) ∘
        (fun ω (j : Fin (n + 1)) ↦ X j.1 ω) := by
    ext ω
    simp only [Function.comp_apply, runningMin, pathMin]
    refine le_antisymm ?_ ?_
    · refine Finset.le_inf' _ _ fun j _ ↦ ?_
      exact Finset.inf'_le (fun k : ℕ ↦ X k ω) (Finset.mem_range.mpr j.2)
    · refine Finset.le_inf' _ _ fun j hj ↦ ?_
      exact Finset.inf'_le (fun k : Fin (n + 1) ↦ X k.1 ω)
        (Finset.mem_univ (⟨j, Finset.mem_range.mp hj⟩ : Fin (n + 1)))
  rw [h1]
  exact Measurable.of_discrete.comp (measurable_pi_iff.mpr fun j ↦ hX j.1)

theorem measurable_rangeWalk [MeasurableSpace Ω] {X : ℕ → Ω → ℤ}
    (hX : ∀ n : ℕ, Measurable (X n)) (n : ℕ) :
    Measurable (rangeWalk X n) :=
  Measurable.of_discrete.comp ((measurable_runningMax hX n).sub (measurable_runningMin hX n))

private lemma nat_sInf_eq_iff {S : Set ℕ} {m : ℕ} :
    sInf S = m ↔ (m = 0 ∧ (0 ∈ S ∨ S = ∅)) ∨ (0 < m ∧ m ∈ S ∧ ∀ j < m, j ∉ S) := by
  constructor
  · intro hs
    by_cases hm : m = 0
    · left
      refine ⟨hm, ?_⟩
      rcases S.eq_empty_or_nonempty with rfl | hne
      · exact Or.inr rfl
      · left
        have hmem := Nat.sInf_mem hne
        rwa [hs, hm] at hmem
    · right
      have hmpos : 0 < m := Nat.pos_of_ne_zero hm
      have hne : S.Nonempty := by
        by_contra hemp
        rw [Set.not_nonempty_iff_eq_empty.mp hemp, Nat.sInf_empty] at hs
        omega
      refine ⟨hmpos, hs ▸ Nat.sInf_mem hne, fun j hjm hjS ↦ ?_⟩
      have hle : sInf S ≤ j := Nat.sInf_le hjS
      omega
  · rintro (⟨rfl, h0 | rfl⟩ | ⟨_, hmS, hmin⟩)
    · exact Nat.eq_zero_of_le_zero (Nat.sInf_le h0)
    · exact Nat.sInf_empty
    · refine le_antisymm (Nat.sInf_le hmS) ?_
      refine le_csInf ⟨m, hmS⟩ fun j hj ↦ ?_
      by_contra hlt
      push Not at hlt
      exact hmin j hlt hj

theorem measurable_invRange [MeasurableSpace Ω] {X : ℕ → Ω → ℤ}
    (hX : ∀ n : ℕ, Measurable (X n)) (k : ℕ) :
    Measurable (invRange X k) := by
  apply measurable_to_countable'
  intro m
  have hpre : invRange X k ⁻¹' {m} =
      if m = 0 then
        {ω | rangeWalk X 0 ω = k} ∪ ⋂ n : ℕ, {ω | rangeWalk X n ω ≠ k}
      else
        {ω | rangeWalk X m ω = k} ∩ ⋂ j ∈ Finset.range m, {ω | rangeWalk X j ω ≠ k} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff, invRange, pathInvRange]
    rw [nat_sInf_eq_iff]
    split_ifs with hm0
    · subst hm0
      simp only [true_and, Nat.lt_irrefl, false_and, or_false, Set.mem_union,
        Set.mem_ofPred_eq, Set.mem_iInter, Set.eq_empty_iff_forall_notMem]
      rfl
    · have hmpos : 0 < m := Nat.pos_of_ne_zero hm0
      simp only [hm0, false_and, false_or, hmpos, true_and, Set.mem_inter_iff,
        Set.mem_ofPred_eq, Set.mem_iInter, Finset.mem_range]
      rfl
  rw [hpre]
  split_ifs with hm0
  · refine ((measurable_rangeWalk hX 0) (measurableSet_singleton k)).union ?_
    exact MeasurableSet.iInter fun n ↦
      ((measurable_rangeWalk hX n) (measurableSet_singleton k)).compl
  · refine ((measurable_rangeWalk hX m) (measurableSet_singleton k)).inter ?_
    refine Finset.measurableSet_biInter (Finset.range m) fun j _ ↦ ?_
    exact ((measurable_rangeWalk hX j) (measurableSet_singleton k)).compl

theorem measurable_rangeIncrement [MeasurableSpace Ω] {X : ℕ → Ω → ℤ}
    (hX : ∀ n : ℕ, Measurable (X n)) (i : ℕ) :
    Measurable (rangeIncrement X i) :=
  (measurable_invRange hX (i + 1)).sub (measurable_invRange hX i)

/-- Upward step probability of the once-reinforced random walk with reinforcement parameter `c > 0`
after observing history `x : Fin (n + 1) → ℤ` (`n ≥ 1`): `1 / (1 + c)` at the running maximum,
`c / (1 + c)` at the running minimum (when distinct from the maximum), and `1 / 2` in the interior
of the visited interval. -/
noncomputable def orrwUpProb (c : ℝ) {n : ℕ} (x : Fin (n + 1) → ℤ) : ℝ :=
  let M : ℤ := Finset.univ.sup' Finset.univ_nonempty x
  let m : ℤ := Finset.univ.inf' Finset.univ_nonempty x
  if x (Fin.last n) = M then 1 / (1 + c)
  else if x (Fin.last n) = m then c / (1 + c)
  else 1 / 2

theorem orrwUpProb_def (c : ℝ) {n : ℕ} (x : Fin (n + 1) → ℤ) :
    orrwUpProb c x =
      let M : ℤ := Finset.univ.sup' Finset.univ_nonempty x
      let m : ℤ := Finset.univ.inf' Finset.univ_nonempty x
      if x (Fin.last n) = M then 1 / (1 + c)
      else if x (Fin.last n) = m then c / (1 + c)
      else 1 / 2 := by rfl

theorem orrwUpProb_nonneg {c : ℝ} (hc : 0 < c) {n : ℕ} (x : Fin (n + 1) → ℤ) :
    0 ≤ orrwUpProb c x := by
  dsimp only [orrwUpProb]
  split_ifs <;> positivity

theorem orrwUpProb_le_one {c : ℝ} (hc : 0 < c) {n : ℕ} (x : Fin (n + 1) → ℤ) :
    orrwUpProb c x ≤ 1 := by
  dsimp only [orrwUpProb]
  split_ifs
  · rw [div_le_one (by linarith)]
    linarith
  · rw [div_le_one (by linarith)]
    linarith
  · norm_num

/-- Specification of a once-reinforced random walk `X = (X_n)_{n ≥ 0}` on `ℤ` with reinforcement
parameter `c > 0` started at `0`. -/
structure IsOnceReinforcedWalk {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (c : ℝ) (X : ℕ → Ω → ℤ) : Prop where
  /-- Strictly positive reinforcement parameter `c > 0`. -/
  pos_param : 0 < c
  /-- Measurability of the position `X n` at every discrete step `n : ℕ`. -/
  measurable_walk : ∀ n : ℕ, Measurable (X n)
  /-- Almost-sure initial position `X 0 = 0`. -/
  start_zero : ∀ᵐ ω ∂P, X 0 ω = 0
  /-- First-step upward probability `ℙ(X_1 = 1) = 1 / 2`. -/
  step_one_up : P.real {ω | X 1 ω = 1} = 1 / 2
  /-- First-step downward probability `ℙ(X_1 = -1) = 1 / 2`. -/
  step_one_down : P.real {ω | X 1 ω = -1} = 1 / 2
  /-- First-step support concentrated on `{1, -1}`. -/
  step_one_support : P {ω | X 1 ω ≠ 1 ∧ X 1 ω ≠ -1} = 0
  /-- Cylinder-conditional upward step probability `orrwUpProb c x` for `n ≥ 1`. -/
  trans_up : ∀ (n : ℕ) (_ : 1 ≤ n) (x : Fin (n + 1) → ℤ),
    let E := {ω | ∀ j : Fin (n + 1), X j.1 ω = x j}
    P.real (E ∩ {ω | X (n + 1) ω = x (Fin.last n) + 1}) = orrwUpProb c x * P.real E
  /-- Cylinder-conditional downward step probability `1 - orrwUpProb c x` for `n ≥ 1`. -/
  trans_down : ∀ (n : ℕ) (_ : 1 ≤ n) (x : Fin (n + 1) → ℤ),
    let E := {ω | ∀ j : Fin (n + 1), X j.1 ω = x j}
    P.real (E ∩ {ω | X (n + 1) ω = x (Fin.last n) - 1}) = (1 - orrwUpProb c x) * P.real E
  /-- Nearest-neighbor step support `X_{n+1} ∈ {X_n + 1, X_n - 1}` for `n ≥ 1`. -/
  trans_support : ∀ (n : ℕ) (_ : 1 ≤ n) (x : Fin (n + 1) → ℤ) (y : ℤ),
    y ≠ x (Fin.last n) + 1 → y ≠ x (Fin.last n) - 1 →
    P ({ω | ∀ j : Fin (n + 1), X j.1 ω = x j} ∩ {ω | X (n + 1) ω = y}) = 0

/-- Every measure supporting an `IsOnceReinforcedWalk` is a probability measure. -/
theorem IsOnceReinforcedWalk.isProbabilityMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {c : ℝ} {X : ℕ → Ω → ℤ} (hX : IsOnceReinforcedWalk P c X) :
    IsProbabilityMeasure P := by
  let A₁ : Set Ω := {ω | X 1 ω = 1}
  let A₂ : Set Ω := {ω | X 1 ω = -1}
  let A₃ : Set Ω := {ω | X 1 ω ≠ 1 ∧ X 1 ω ≠ -1}
  have hA₁ : MeasurableSet A₁ := hX.measurable_walk 1 (measurableSet_singleton 1)
  have hA₂ : MeasurableSet A₂ := hX.measurable_walk 1 (measurableSet_singleton (-1))
  have hA₃ : MeasurableSet A₃ := hA₁.compl.inter hA₂.compl
  have hfin₁ : P A₁ ≠ ⊤ := by
    intro htop
    have h0 : P.real A₁ = 0 := by simp [Measure.real, htop]
    rw [hX.step_one_up] at h0
    norm_num at h0
  have hfin₂ : P A₂ ≠ ⊤ := by
    intro htop
    have h0 : P.real A₂ = 0 := by simp [Measure.real, htop]
    rw [hX.step_one_down] at h0
    norm_num at h0
  have hP₁ : P A₁ = ENNReal.ofReal (1 / 2) := by
    rw [← hX.step_one_up, Measure.real, ENNReal.ofReal_toReal hfin₁]
  have hP₂ : P A₂ = ENNReal.ofReal (1 / 2) := by
    rw [← hX.step_one_down, Measure.real, ENNReal.ofReal_toReal hfin₂]
  have huniv : Set.univ = (A₁ ∪ A₂) ∪ A₃ := by
    ext ω
    simp only [Set.mem_univ, Set.mem_union, Set.mem_ofPred_eq, A₁, A₂, A₃, true_iff]
    tauto
  have hd₁₂ : Disjoint A₁ A₂ := Set.disjoint_left.mpr fun ω h1 h2 ↦ by
    change X 1 ω = 1 at h1; change X 1 ω = -1 at h2; omega
  have hd₁₂₃ : Disjoint (A₁ ∪ A₂) A₃ := Set.disjoint_left.mpr fun ω h12 h3 ↦ by
    rcases h12 with h1 | h2
    · exact h3.1 h1
    · exact h3.2 h2
  refine ⟨?_⟩
  rw [huniv, measure_union hd₁₂₃ hA₃, measure_union hd₁₂ hA₂, hP₁, hP₂, hX.step_one_support,
    add_zero, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

/-- Almost every trajectory of a once-reinforced random walk is a nearest-neighbor path started at
`0`. -/
theorem IsOnceReinforcedWalk.ae_isNearestNeighborPath {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {c : ℝ} {X : ℕ → Ω → ℤ} (hX : IsOnceReinforcedWalk P c X) :
    ∀ᵐ ω ∂P, IsNearestNeighborPath (fun n ↦ X n ω) := by
  have h1 : ∀ᵐ ω ∂P, X 1 ω = 1 ∨ X 1 ω = -1 := by
    rw [ae_iff]
    convert hX.step_one_support using 2
    ext ω
    simp only [Set.mem_ofPred_eq, not_or]
  have hsucc : ∀ n : ℕ, 1 ≤ n →
      ∀ᵐ ω ∂P, X (n + 1) ω = X n ω + 1 ∨ X (n + 1) ω = X n ω - 1 := by
    intro n hn
    rw [ae_iff]
    refine measure_mono_null (t := ⋃ (x : Fin (n + 1) → ℤ) (y : ℤ)
        (_ : y ≠ x (Fin.last n) + 1 ∧ y ≠ x (Fin.last n) - 1),
        {ω | ∀ j : Fin (n + 1), X j.1 ω = x j} ∩ {ω | X (n + 1) ω = y}) ?_ ?_
    · intro ω hω
      simp only [Set.mem_ofPred_eq, not_or] at hω
      simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq, exists_prop]
      refine ⟨fun j : Fin (n + 1) ↦ X j.1 ω, X (n + 1) ω, ?_, fun _ ↦ rfl, rfl⟩
      exact hω
    · refine measure_iUnion_null fun x ↦ measure_iUnion_null fun y ↦ measure_iUnion_null fun h ↦ ?_
      exact hX.trans_support n hn x y h.1 h.2
  have hall : ∀ᵐ ω ∂P, ∀ n : ℕ, 1 ≤ n →
      X (n + 1) ω = X n ω + 1 ∨ X (n + 1) ω = X n ω - 1 :=
    ae_all_iff.mpr fun n ↦ by
      by_cases hn : 1 ≤ n
      · exact (hsucc n hn).mono fun ω hω _ ↦ hω
      · exact Eventually.of_forall fun ω h ↦ absurd h hn
  filter_upwards [hX.start_zero, h1, hall] with ω h0 h1ω hge
  refine ⟨h0, fun n ↦ ?_⟩
  rcases n with _ | n
  · rcases h1ω with h | h <;> [left; right] <;> simp [h, h0]
  · exact hge (n + 1) (by omega)

end WalkDefs

/-! ### 3. Canonical product-space construction of the ORRW on `ℤ` -/

section CanonicalWitness

/-- Unit-interval clamping of `1 / (1 + c)` for `c : ℝ`. -/
noncomputable def orrwBoundaryProb (c : ℝ) : unitInterval :=
  ⟨max 0 (min 1 (1 / (1 + c))),
    le_max_left 0 _,
    max_le zero_le_one (min_le_left 1 _)⟩

theorem coe_orrwBoundaryProb {c : ℝ} (hc : 0 < c) :
    (orrwBoundaryProb c : ℝ) = 1 / (1 + c) := by
  dsimp only [orrwBoundaryProb]
  have h1 : 0 ≤ 1 / (1 + c) := by positivity
  have h2 : 1 / (1 + c) ≤ 1 := by
    rw [div_le_one (by linarith)]
    linarith
  rw [min_eq_right h2, max_eq_right h1]

/-- Fair coin probability `1 / 2` in `unitInterval`. -/
noncomputable def halfProb : unitInterval :=
  ⟨1 / 2, by norm_num, by norm_num⟩

/-- Single-step driving measure on `Bool × Bool`: the first coordinate is a fair coin flip
(`1 / 2`), and the second coordinate is `Bernoulli (1 / (1 + c))`. -/
noncomputable def canonicalORRWStepMeasure (c : ℝ) : Measure (Bool × Bool) :=
  (bernoulliMeasure true false halfProb).prod
    (bernoulliMeasure true false (orrwBoundaryProb c))

/-- The single-step driving measure `canonicalORRWStepMeasure c` is a probability measure. -/
instance instIsProbabilityMeasureCanonicalORRWStepMeasure (c : ℝ) :
    IsProbabilityMeasure (canonicalORRWStepMeasure c) := by
  dsimp only [canonicalORRWStepMeasure]
  infer_instance

/-- Canonical infinite product probability space `ℕ → Bool × Bool` driving the ORRW with
reinforcement parameter `c`. -/
noncomputable def canonicalORRWMeasure (c : ℝ) : Measure (ℕ → Bool × Bool) :=
  Measure.infinitePi fun _ : ℕ ↦ canonicalORRWStepMeasure c

/-- The canonical product driving measure `canonicalORRWMeasure c` is a probability measure. -/
instance instIsProbabilityMeasureCanonicalORRWMeasure (c : ℝ) :
    IsProbabilityMeasure (canonicalORRWMeasure c) := by
  dsimp only [canonicalORRWMeasure]
  infer_instance

/-- One-step transition of `(X_n, M_n, m_n)` for the canonical ORRW. -/
def canonicalORRWStep (n : ℕ) (st : ℤ × ℤ × ℤ) (b : Bool × Bool) : ℤ × ℤ × ℤ :=
  let x' : ℤ :=
    if n = 0 then (if b.1 then 1 else -1)
    else if st.1 = st.2.1 then (if b.2 then st.1 + 1 else st.1 - 1)
    else if st.1 = st.2.2 then (if b.2 then st.1 - 1 else st.1 + 1)
    else (if b.1 then st.1 + 1 else st.1 - 1)
  (x', max st.2.1 x', min st.2.2 x')

/-- Auxiliary triple `(X_n, M_n, m_n)` tracking position, running maximum, and running minimum
of the canonical ORRW by structural recursion on `n : ℕ`. -/
def canonicalORRWPrefix : ℕ → (ℕ → Bool × Bool) → ℤ × ℤ × ℤ
  | 0, _ => (0, 0, 0)
  | n + 1, ω => canonicalORRWStep n (canonicalORRWPrefix n ω) (ω n)

/-- Canonical trajectory construction of the once-reinforced random walk on `ℤ` from an i.i.d.
sequence `ω : ℕ → Bool × Bool` of fair and boundary coin flips. -/
def canonicalORRWWalk (n : ℕ) (ω : ℕ → Bool × Bool) : ℤ :=
  (canonicalORRWPrefix n ω).1

theorem canonicalORRWWalk_zero (ω : ℕ → Bool × Bool) : canonicalORRWWalk 0 ω = 0 := by rfl

theorem canonicalORRWWalk_one (ω : ℕ → Bool × Bool) :
    canonicalORRWWalk 1 ω = if (ω 0).1 then 1 else -1 := by rfl

theorem canonicalORRWPrefix_max (n : ℕ) (ω : ℕ → Bool × Bool) :
    (canonicalORRWPrefix n ω).2.1 = runningMax canonicalORRWWalk n ω := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [runningMax_def, pathMax_succ, ← runningMax_def, ← ih]
    rfl

theorem canonicalORRWPrefix_min (n : ℕ) (ω : ℕ → Bool × Bool) :
    (canonicalORRWPrefix n ω).2.2 = runningMin canonicalORRWWalk n ω := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [runningMin_def, pathMin_succ, ← runningMin_def, ← ih]
    rfl

theorem canonicalORRWWalk_succ_of_pos {n : ℕ} (hn : 1 ≤ n) (ω : ℕ → Bool × Bool) :
    canonicalORRWWalk (n + 1) ω =
      let x := canonicalORRWWalk n ω
      let M := runningMax canonicalORRWWalk n ω
      let m := runningMin canonicalORRWWalk n ω
      if x = M then
        if (ω n).2 then x + 1 else x - 1
      else if x = m then
        if (ω n).2 then x - 1 else x + 1
      else
        if (ω n).1 then x + 1 else x - 1 := by
  have hn0 : n ≠ 0 := by omega
  dsimp only [canonicalORRWWalk, canonicalORRWPrefix, canonicalORRWStep]
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hn0, canonicalORRWPrefix_max, canonicalORRWPrefix_min]

theorem canonicalORRWWalk_isNearestNeighborPath (ω : ℕ → Bool × Bool) :
    IsNearestNeighborPath (fun n ↦ canonicalORRWWalk n ω) := by
  refine ⟨rfl, fun n ↦ ?_⟩
  dsimp only
  rcases n with _ | n
  · rw [canonicalORRWWalk_one, canonicalORRWWalk_zero]
    cases (ω 0).1 <;> simp
  · rw [canonicalORRWWalk_succ_of_pos (by omega)]
    dsimp only
    split_ifs <;> first | exact Or.inl rfl | exact Or.inr rfl

/-- Finite-horizon prefix `(X_n, M_n, m_n)` evaluated directly on `Fin n → Bool × Bool`. -/
def canonicalORRWPrefixFin : ∀ n : ℕ, (Fin n → Bool × Bool) → ℤ × ℤ × ℤ
  | 0, _ => (0, 0, 0)
  | n + 1, u =>
    canonicalORRWStep n (canonicalORRWPrefixFin n (fun j : Fin n ↦ u j.castSucc)) (u (Fin.last n))

theorem canonicalORRWPrefix_eq_fin (n : ℕ) (ω : ℕ → Bool × Bool) :
    canonicalORRWPrefix n ω = canonicalORRWPrefixFin n (fun j : Fin n ↦ ω j.1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    dsimp only [canonicalORRWPrefix, canonicalORRWPrefixFin]
    rw [ih]
    rfl

private lemma measurable_canonicalORRWWalk (n : ℕ) : Measurable (canonicalORRWWalk n) := by
  have heq : canonicalORRWWalk n =
      (fun u : Fin n → Bool × Bool ↦ (canonicalORRWPrefixFin n u).1) ∘
        (fun ω (j : Fin n) ↦ ω j.1) := by
    ext ω
    simp only [Function.comp_apply, canonicalORRWWalk, canonicalORRWPrefix_eq_fin]
  rw [heq]
  exact Measurable.of_discrete.comp (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply j.1)

private lemma stepMeasure_fst_eq (c : ℝ) (b : Bool) :
    (canonicalORRWStepMeasure c).real {p : Bool × Bool | p.1 = b} = 1 / 2 := by
  have hset : {p : Bool × Bool | p.1 = b} = {b} ×ˢ (Set.univ : Set Bool) := by
    ext p; simp
  rw [hset, canonicalORRWStepMeasure, Measure.real, Measure.prod_prod, measure_univ,
    ENNReal.toReal_mul, ENNReal.toReal_one, mul_one]
  cases b
  · simp [bernoulliMeasure, halfProb]; norm_num
  · simp [bernoulliMeasure, halfProb]

private lemma stepMeasure_snd_true {c : ℝ} (hc : 0 < c) :
    (canonicalORRWStepMeasure c).real {p : Bool × Bool | p.2 = true} = 1 / (1 + c) := by
  have hset : {p : Bool × Bool | p.2 = true} = (Set.univ : Set Bool) ×ˢ {true} := by
    ext p; simp
  rw [hset, canonicalORRWStepMeasure, Measure.real, Measure.prod_prod, measure_univ,
    ENNReal.toReal_mul, ENNReal.toReal_one, one_mul]
  simp [bernoulliMeasure, coe_orrwBoundaryProb hc]

private lemma stepMeasure_snd_false {c : ℝ} (hc : 0 < c) :
    (canonicalORRWStepMeasure c).real {p : Bool × Bool | p.2 = false} = c / (1 + c) := by
  have hset : {p : Bool × Bool | p.2 = false} = (Set.univ : Set Bool) ×ˢ {false} := by
    ext p; simp
  rw [hset, canonicalORRWStepMeasure, Measure.real, Measure.prod_prod, measure_univ,
    ENNReal.toReal_mul, ENNReal.toReal_one, one_mul]
  simp [bernoulliMeasure, coe_orrwBoundaryProb hc]
  have hc1 : 1 + c ≠ 0 := by linarith
  field_simp
  ring

private lemma indep_coord_prefix (c : ℝ) (n : ℕ) :
    IndepFun (fun ω : ℕ → Bool × Bool ↦ ω n) (fun ω (j : Fin n) ↦ ω j.1)
      (canonicalORRWMeasure c) := by
  have hind : iIndepFun (fun k (ω : ℕ → Bool × Bool) ↦ ω k) (canonicalORRWMeasure c) :=
    iIndepFun_infinitePi (X := fun _ (p : Bool × Bool) ↦ p) (fun _ ↦ measurable_id)
  have hdisj : Disjoint ({n} : Finset ℕ) (Finset.range n) := by
    rw [Finset.disjoint_singleton_left, Finset.mem_range]; omega
  have hST := hind.indepFun_finset {n} (Finset.range n) hdisj fun _ ↦ measurable_pi_apply _
  exact hST.comp (measurable_pi_apply (a := ⟨n, Finset.mem_singleton_self n⟩))
    (measurable_pi_iff.mpr fun j : Fin n ↦
      measurable_pi_apply (a := ⟨j.1, Finset.mem_range.mpr j.2⟩))

private lemma measure_coord_eq (c : ℝ) (n : ℕ) (A : Set (Bool × Bool)) :
    (canonicalORRWMeasure c).real {ω | ω n ∈ A} = (canonicalORRWStepMeasure c).real A := by
  have hmap : (canonicalORRWMeasure c).map (fun ω : ℕ → Bool × Bool ↦ ω n) =
      canonicalORRWStepMeasure c :=
    (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ canonicalORRWStepMeasure c) n).map_eq
  rw [Measure.real, Measure.real, ← hmap, Measure.map_apply (measurable_pi_apply n)
    MeasurableSet.of_discrete]
  rfl

private lemma canonical_cylinder_event (m : ℕ) (x : Fin (m + 2) → ℤ) :
    ∃ S : Set (Fin (m + 1) → Bool × Bool),
      {ω : ℕ → Bool × Bool | ∀ j : Fin (m + 2), canonicalORRWWalk j.1 ω = x j} =
        (fun ω (j : Fin (m + 1)) ↦ ω j.1) ⁻¹' S := by
  refine ⟨{u | ∀ j : Fin (m + 2),
    (canonicalORRWPrefixFin j.1 (fun r : Fin j.1 ↦ u ⟨r.1, by omega⟩)).1 = x j}, ?_⟩
  ext ω
  simp only [Set.mem_ofPred_eq, Set.mem_preimage, canonicalORRWWalk, canonicalORRWPrefix_eq_fin]

private lemma canonical_cylinder_extrema (m : ℕ) (x : Fin (m + 2) → ℤ)
    {ω : ℕ → Bool × Bool} (hω : ∀ j : Fin (m + 2), canonicalORRWWalk j.1 ω = x j) :
    runningMax canonicalORRWWalk (m + 1) ω = Finset.univ.sup' Finset.univ_nonempty x ∧
      runningMin canonicalORRWWalk (m + 1) ω = Finset.univ.inf' Finset.univ_nonempty x := by
  refine ⟨?_, ?_⟩
  · simp only [runningMax, pathMax]
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le _ _ fun j hj ↦ ?_
      rw [hω ⟨j, Finset.mem_range.mp hj⟩]
      exact Finset.le_sup' x (Finset.mem_univ _)
    · refine Finset.sup'_le _ _ fun j _ ↦ ?_
      rw [← hω j]
      exact Finset.le_sup' (fun k : ℕ ↦ canonicalORRWWalk k ω) (Finset.mem_range.mpr j.2)
  · simp only [runningMin, pathMin]
    refine le_antisymm ?_ ?_
    · refine Finset.le_inf' _ _ fun j _ ↦ ?_
      rw [← hω j]
      exact Finset.inf'_le (fun k : ℕ ↦ canonicalORRWWalk k ω) (Finset.mem_range.mpr j.2)
    · refine Finset.le_inf' _ _ fun j hj ↦ ?_
      rw [hω ⟨j, Finset.mem_range.mp hj⟩]
      exact Finset.inf'_le x (Finset.mem_univ _)

/-- For every `c > 0`, the canonical product-space process `canonicalORRWWalk` under
`canonicalORRWMeasure c` is a once-reinforced random walk on `ℤ` with reinforcement parameter `c`.
In particular, `IsOnceReinforcedWalk` is inhabited for every `c > 0`. -/
theorem isOnceReinforcedWalk_canonical {c : ℝ} (hc : 0 < c) :
    IsOnceReinforcedWalk (canonicalORRWMeasure c) c canonicalORRWWalk where
  pos_param := hc
  measurable_walk := measurable_canonicalORRWWalk
  start_zero := Eventually.of_forall fun _ ↦ rfl
  step_one_up := by
    have hset : {ω : ℕ → Bool × Bool | canonicalORRWWalk 1 ω = 1} =
        {ω | ω 0 ∈ {p | p.1 = true}} := by
      ext ω; simp [canonicalORRWWalk_one]
    rw [hset, measure_coord_eq, stepMeasure_fst_eq]
  step_one_down := by
    have hset : {ω : ℕ → Bool × Bool | canonicalORRWWalk 1 ω = -1} =
        {ω | ω 0 ∈ {p | p.1 = false}} := by
      ext ω; simp [canonicalORRWWalk_one]
    rw [hset, measure_coord_eq, stepMeasure_fst_eq]
  step_one_support := by
    have hempty : {ω : ℕ → Bool × Bool |
        canonicalORRWWalk 1 ω ≠ 1 ∧ canonicalORRWWalk 1 ω ≠ -1} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, canonicalORRWWalk_one]
      cases (ω 0).1 <;> simp
    rw [hempty, measure_empty]
  trans_up := by
    intro n hn x
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : n ≠ 0)
    intro E
    rcases canonical_cylinder_event m x with ⟨S, hS⟩
    let M : ℤ := Finset.univ.sup' Finset.univ_nonempty x
    let mn : ℤ := Finset.univ.inf' Finset.univ_nonempty x
    let A : Set (Bool × Bool) :=
      if x (Fin.last (m + 1)) = M then {p | p.2 = true}
      else if x (Fin.last (m + 1)) = mn then {p | p.2 = false}
      else {p | p.1 = true}
    have hinter : E ∩ {ω | canonicalORRWWalk (m + 2) ω = x (Fin.last (m + 1)) + 1} =
        ((fun ω ↦ ω (m + 1)) ⁻¹' A) ∩ E := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage]
      rw [and_comm]
      refine and_congr_left fun hωE ↦ ?_
      have hx_last : canonicalORRWWalk (m + 1) ω = x (Fin.last (m + 1)) := hωE (Fin.last (m + 1))
      rcases canonical_cylinder_extrema m x hωE with ⟨hM_eq, hm_eq⟩
      rw [canonicalORRWWalk_succ_of_pos (by omega)]
      dsimp only [A, M, mn]
      rw [hx_last, hM_eq, hm_eq]
      by_cases hM : x (Fin.last (m + 1)) = Finset.univ.sup' Finset.univ_nonempty x
      · simp only [hM, ↓reduceIte]
        cases h2 : (ω (m + 1)).2
        · simp [Set.mem_ofPred_eq, h2]; omega
        · simp [Set.mem_ofPred_eq, h2]
      · simp only [hM, ↓reduceIte]
        by_cases hm : x (Fin.last (m + 1)) = Finset.univ.inf' Finset.univ_nonempty x
        · simp only [hm, ↓reduceIte]
          cases h2 : (ω (m + 1)).2
          · simp [Set.mem_ofPred_eq, h2]
          · simp [Set.mem_ofPred_eq, h2]; omega
        · simp only [hm, ↓reduceIte]
          cases h1 : (ω (m + 1)).1
          · simp [Set.mem_ofPred_eq, h1]; omega
          · simp [Set.mem_ofPred_eq, h1]
    rw [hinter]
    change (canonicalORRWMeasure c).real
        (((fun ω ↦ ω (m + 1)) ⁻¹' A) ∩ {ω | ∀ j : Fin (m + 2), canonicalORRWWalk j.1 ω = x j}) =
      orrwUpProb c x *
        (canonicalORRWMeasure c).real {ω | ∀ j : Fin (m + 2), canonicalORRWWalk j.1 ω = x j}
    rw [hS]
    have hind := (indep_coord_prefix c (m + 1)).measure_inter_preimage_eq_mul A S
      MeasurableSet.of_discrete MeasurableSet.of_discrete
    rw [Measure.real, hind, ENNReal.toReal_mul]
    congr 1
    change (canonicalORRWMeasure c).real {ω | ω (m + 1) ∈ A} = orrwUpProb c x
    rw [measure_coord_eq]
    dsimp only [A, orrwUpProb, M, mn]
    split_ifs
    · exact stepMeasure_snd_true hc
    · exact stepMeasure_snd_false hc
    · exact stepMeasure_fst_eq c true
  trans_down := by
    intro n hn x
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : n ≠ 0)
    intro E
    rcases canonical_cylinder_event m x with ⟨S, hS⟩
    let M : ℤ := Finset.univ.sup' Finset.univ_nonempty x
    let mn : ℤ := Finset.univ.inf' Finset.univ_nonempty x
    let B : Set (Bool × Bool) :=
      if x (Fin.last (m + 1)) = M then {p | p.2 = false}
      else if x (Fin.last (m + 1)) = mn then {p | p.2 = true}
      else {p | p.1 = false}
    have hinter : E ∩ {ω | canonicalORRWWalk (m + 2) ω = x (Fin.last (m + 1)) - 1} =
        ((fun ω ↦ ω (m + 1)) ⁻¹' B) ∩ E := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage]
      rw [and_comm]
      refine and_congr_left fun hωE ↦ ?_
      have hx_last : canonicalORRWWalk (m + 1) ω = x (Fin.last (m + 1)) := hωE (Fin.last (m + 1))
      rcases canonical_cylinder_extrema m x hωE with ⟨hM_eq, hm_eq⟩
      rw [canonicalORRWWalk_succ_of_pos (by omega)]
      dsimp only [B, M, mn]
      rw [hx_last, hM_eq, hm_eq]
      by_cases hM : x (Fin.last (m + 1)) = Finset.univ.sup' Finset.univ_nonempty x
      · simp only [hM, ↓reduceIte]
        cases h2 : (ω (m + 1)).2
        · simp [Set.mem_ofPred_eq, h2]
        · simp [Set.mem_ofPred_eq, h2]; omega
      · simp only [hM, ↓reduceIte]
        by_cases hm : x (Fin.last (m + 1)) = Finset.univ.inf' Finset.univ_nonempty x
        · simp only [hm, ↓reduceIte]
          cases h2 : (ω (m + 1)).2
          · simp [Set.mem_ofPred_eq, h2]; omega
          · simp [Set.mem_ofPred_eq, h2]
        · simp only [hm, ↓reduceIte]
          cases h1 : (ω (m + 1)).1
          · simp [Set.mem_ofPred_eq, h1]
          · simp [Set.mem_ofPred_eq, h1]; omega
    rw [hinter]
    change (canonicalORRWMeasure c).real
        (((fun ω ↦ ω (m + 1)) ⁻¹' B) ∩ {ω | ∀ j : Fin (m + 2), canonicalORRWWalk j.1 ω = x j}) =
      (1 - orrwUpProb c x) *
        (canonicalORRWMeasure c).real {ω | ∀ j : Fin (m + 2), canonicalORRWWalk j.1 ω = x j}
    rw [hS]
    have hind := (indep_coord_prefix c (m + 1)).measure_inter_preimage_eq_mul B S
      MeasurableSet.of_discrete MeasurableSet.of_discrete
    rw [Measure.real, hind, ENNReal.toReal_mul]
    congr 1
    change (canonicalORRWMeasure c).real {ω | ω (m + 1) ∈ B} = 1 - orrwUpProb c x
    rw [measure_coord_eq]
    dsimp only [B, orrwUpProb, M, mn]
    have hc1 : 1 + c ≠ 0 := by linarith
    split_ifs
    · rw [stepMeasure_snd_false hc]; field_simp; ring
    · rw [stepMeasure_snd_true hc]; field_simp; ring
    · rw [stepMeasure_fst_eq c false]; norm_num
  trans_support := by
    intro n hn x y hy1 hy2
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : n ≠ 0)
    have hempty : {ω : ℕ → Bool × Bool | ∀ j : Fin (m + 2), canonicalORRWWalk j.1 ω = x j} ∩
        {ω | canonicalORRWWalk (m + 2) ω = y} = ∅ := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro hωE
      have hx_last : canonicalORRWWalk (m + 1) ω = x (Fin.last (m + 1)) := hωE (Fin.last (m + 1))
      rcases (canonicalORRWWalk_isNearestNeighborPath ω).2 (m + 1) with hup | hdn
      · change canonicalORRWWalk (m + 2) ω = canonicalORRWWalk (m + 1) ω + 1 at hup
        rw [hup, hx_last]; exact hy1.symm
      · change canonicalORRWWalk (m + 2) ω = canonicalORRWWalk (m + 1) ω - 1 at hdn
        rw [hdn, hx_last]; exact hy2.symm
    rw [hempty, measure_empty]

end CanonicalWitness

end Papers.arxiv_2610_36790
