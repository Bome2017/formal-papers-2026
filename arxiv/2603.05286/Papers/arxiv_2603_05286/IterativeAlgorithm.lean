module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chek-Manh Loi, Michael Perk, Malte
   Hoffmann, Sándor Fekete, "Drone Air Traffic Control: Tracking a Set of Moving Objects with
   Minimal Power", arXiv:2603.05286, https://arxiv.org/abs/2603.05286. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_05286.Events
import Mathlib.Basic.NNReal.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Iterative `min-max` KDC Algorithm and Finite Termination (Section 6.3, Lemma 3)

This module formalizes Section 6.3 of
Chek-Manh Loi, Michael Perk, Malte Hoffmann, and Sándor Fekete,
*Drone Air Traffic Control: Tracking a Set of Moving Objects with Minimal Power*
(`arXiv:2603.05286`, `main.tex:697-784`), including:

* **Convexity & Endpoint Maxima (`main.tex:710-711`)**: For any fixed supporting-point
  assignment `A`, the total disk area `t ↦ I.supportAreaAt A t` is an upward-opening parabola
  (convex quadratic), so on every interval `[tⱼ, tⱼ₊₁]` its maximum is attained at an endpoint.
* **Lower Envelope `ℒ` and Finite Feasible Pieces (`main.tex:756-763`)**: Using Lemma 1
  (`I.supportChangeEvents`) and pairwise quadratic cost intersections, `[0, 1]` partitions into
  finitely many subintervals on each of which a single feasible supporting-point assignment
  achieves the exact static optimum `ℒ(t)`.
* **Lemma 3 (Termination, `main.tex:751-767`)**: Every execution of the Section 6.3 iterative
  algorithm terminates in finitely many iterations — both unconditionally (`≤ m^n` iterations,
  even for heuristic static DC solvers and improved extensions) and via the paper's exact
  lower-envelope piece bound (`≤ 2 N + 1`) when an exact stationary IP solver is used.
* **Exact & Approximate Optimality at Termination (`main.tex:713-718`)**: When run with an
  exact static DC solver and optimality gap `ε ≥ 0`, the terminated solution achieves peak area
  at most `(1 + ε)` times the global `min-max` KDC optimum (exact optimality for `ε = 0`).
* **Duplicate Elimination (`main.tex:775-780`)**: Reassigning a station whose supporting point
  is already covered by another station preserves coverage and never increases total area.

## Main definitions

* `Papers.arxiv_2603_05286.KDCInstance.lowerEnvelope`: pointwise static optimum `ℒ(t)`.
* `Papers.arxiv_2603_05286.KDCInstance.IterativeTrace`: formal model of the Section 6.3
  iterative algorithm.

## Main results

* `Papers.arxiv_2603_05286.KDCInstance.convexOn_supportAreaAt` and
  `Papers.arxiv_2603_05286.KDCInstance.PiecewiseKDCSolution.areaAt_le_peakArea`: upward-opening
  parabola maximum at breakpoints (`main.tex:710-711`).
* `Papers.arxiv_2603_05286.KDCInstance.exists_lowerEnvelope_piecewiseSolution`: finite
  feasible-piece lower envelope `ℒ` (`main.tex:756-763`).
* `Papers.arxiv_2603_05286.KDCInstance.IterativeTrace.terminates` and
  `Papers.arxiv_2603_05286.KDCInstance.IterativeTrace.terminates_by_lowerEnvelope_pieces`:
  Lemma 3 (`main.tex:751-767`).
* `Papers.arxiv_2603_05286.KDCInstance.IterativeTrace.optimal_of_shouldStop`: optimality at
  termination (`main.tex:713-718`).
-/

public section

namespace Papers.arxiv_2603_05286

namespace KDCInstance

/-! ### Convexity of Interval Cost & Breakpoint Maxima (`main.tex:710-711`) -/

/-- Exact quadratic polynomial `π * ∑ i, rᵢ(t)²` for a fixed supporting-point assignment `A`. -/
noncomputable def supportAreaPoly {n m : ℕ} (I : KDCInstance n m)
    (A : StaticDCInstance.SupportingAssignment n m) : QuadPoly where
  a := Real.pi * ∑ i : Fin m, (optSqDistPoly (I.centers i) ((A i).map I.points)).a
  b := Real.pi * ∑ i : Fin m, (optSqDistPoly (I.centers i) ((A i).map I.points)).b
  c := Real.pi * ∑ i : Fin m, (optSqDistPoly (I.centers i) ((A i).map I.points)).c

theorem supportAreaPoly_eval {n m : ℕ} (I : KDCInstance n m)
    (A : StaticDCInstance.SupportingAssignment n m) (t : ℝ) :
    (I.supportAreaPoly A).eval t = I.supportAreaAt A t := by
  rw [QuadPoly.eval_eq, supportAreaAt_eq, totalArea_eq_pi_mul, squaredRadiusSum_eq_sum,
    supportRadiusAt_eq]
  unfold supportAreaPoly
  dsimp only
  have hsum :
      (∑ i : Fin m, (optSqDistPoly (I.centers i) ((A i).map I.points)).a) * t ^ 2 +
        (∑ i : Fin m, (optSqDistPoly (I.centers i) ((A i).map I.points)).b) * t +
        (∑ i : Fin m, (optSqDistPoly (I.centers i) ((A i).map I.points)).c) =
      ∑ i : Fin m, (((I.snapshot t).supportRadius A i : ℝ) ^ 2) := by
    rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    cases hAi : A i with
    | none =>
      rw [(I.snapshot t).supportRadius_none A i hAi]
      simp [optSqDistPoly_none]
    | some j =>
      rw [(I.snapshot t).supportRadius_some A i j hAi, snapshot_centers, snapshot_points]
      have h := sqDistPoly_eval (I.centers i) (I.points j) t
      rw [QuadPoly.eval_eq] at h
      simpa [optSqDistPoly_some] using h
  calc Real.pi * (∑ i : Fin m, (optSqDistPoly (I.centers i) ((A i).map I.points)).a) * t ^ 2 +
        Real.pi * (∑ i : Fin m, (optSqDistPoly (I.centers i) ((A i).map I.points)).b) * t +
        Real.pi * (∑ i : Fin m, (optSqDistPoly (I.centers i) ((A i).map I.points)).c)
      = Real.pi *
          ((∑ i : Fin m, (optSqDistPoly (I.centers i) ((A i).map I.points)).a) * t ^ 2 +
            (∑ i : Fin m, (optSqDistPoly (I.centers i) ((A i).map I.points)).b) * t +
            (∑ i : Fin m, (optSqDistPoly (I.centers i) ((A i).map I.points)).c)) := by ring
    _ = Real.pi * ∑ i : Fin m, (((I.snapshot t).supportRadius A i : ℝ) ^ 2) := by rw [hsum]

theorem supportAreaPoly_a_nonneg {n m : ℕ} (I : KDCInstance n m)
    (A : StaticDCInstance.SupportingAssignment n m) :
    0 ≤ (I.supportAreaPoly A).a := by
  unfold supportAreaPoly
  refine mul_nonneg Real.pi_pos.le (Finset.sum_nonneg fun i _ => ?_)
  cases A i with
  | none => simp [optSqDistPoly_none]
  | some j => simpa [optSqDistPoly_some] using sqDistPoly_a_nonneg (I.centers i) (I.points j)

/-- For any fixed supporting-point assignment `A`, the total disk area `t ↦ I.supportAreaAt A t`
is an upward-opening parabola (convex on `ℝ`) (`main.tex:711`). -/
theorem convexOn_supportAreaAt {n m : ℕ} (I : KDCInstance n m)
    (A : StaticDCInstance.SupportingAssignment n m) :
    ConvexOn ℝ Set.univ (I.supportAreaAt A) := by
  have heq : I.supportAreaAt A = (I.supportAreaPoly A).eval := by
    funext t
    exact (I.supportAreaPoly_eval A t).symm
  rw [heq]
  exact (I.supportAreaPoly A).convexOn_eval_of_a_nonneg (I.supportAreaPoly_a_nonneg A)

/-- By convexity, the area of a fixed supporting-point assignment on `[a, b]` is maximized at
one of the two endpoints `a` or `b` (`main.tex:710-711`). -/
theorem supportAreaAt_le_max_endpoints {n m : ℕ} (I : KDCInstance n m)
    (A : StaticDCInstance.SupportingAssignment n m) {a b t : ℝ} (hat : a ≤ t) (htb : t ≤ b) :
    I.supportAreaAt A t ≤ max (I.supportAreaAt A a) (I.supportAreaAt A b) := by
  by_cases hab : a = b
  · have hta : t = a := le_antisymm (hab ▸ htb) hat
    rw [hta]
    exact le_max_left _ _
  · have hlt : a < b := lt_of_le_of_ne (hat.trans htb) hab
    have hpos : 0 < b - a := sub_pos.mpr hlt
    let u := (b - t) / (b - a)
    let v := (t - a) / (b - a)
    have hu : 0 ≤ u := div_nonneg (sub_nonneg.mpr htb) hpos.le
    have hv : 0 ≤ v := div_nonneg (sub_nonneg.mpr hat) hpos.le
    have huv : u + v = 1 := by
      dsimp only [u, v]
      rw [← add_div]
      have : b - t + (t - a) = b - a := by ring
      rw [this, div_self hpos.ne']
    have ht_comb : u • a + v • b = t := by
      dsimp only [u, v]
      simp only [smul_eq_mul]
      have hne : b - a ≠ 0 := hpos.ne'
      calc (b - t) / (b - a) * a + (t - a) / (b - a) * b
          = ((b - t) * a + (t - a) * b) / (b - a) := by ring
        _ = (t * (b - a)) / (b - a) := by ring
        _ = t := mul_div_cancel_right₀ t hne
    have hconv := (I.convexOn_supportAreaAt A).2 (Set.mem_univ a) (Set.mem_univ b) hu hv huv
    rw [ht_comb] at hconv
    simp only [smul_eq_mul] at hconv
    have hle_max :
        u * I.supportAreaAt A a + v * I.supportAreaAt A b ≤
          u * max (I.supportAreaAt A a) (I.supportAreaAt A b) +
            v * max (I.supportAreaAt A a) (I.supportAreaAt A b) :=
      add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) hu)
        (mul_le_mul_of_nonneg_left (le_max_right _ _) hv)
    have hsum : u * max (I.supportAreaAt A a) (I.supportAreaAt A b) +
        v * max (I.supportAreaAt A a) (I.supportAreaAt A b) =
        max (I.supportAreaAt A a) (I.supportAreaAt A b) := by
      rw [← add_mul, huv, one_mul]
    linarith

/-- At every time `t` inside any interval `j` of a piecewise KDC solution `S`, the active area
is bounded above by `S.peakArea` (`main.tex:710-711`). -/
theorem PiecewiseKDCSolution.areaAt_le_peakArea {n m : ℕ} {I : KDCInstance n m}
    (S : PiecewiseKDCSolution I) (j : Fin S.numIntervals) {t : ℝ}
    (ht0 : S.breakpoints j.castSucc ≤ t) (ht1 : t ≤ S.breakpoints j.succ) :
    I.supportAreaAt (S.assignments j) t ≤ S.peakArea := by
  have h1 := I.supportAreaAt_le_max_endpoints (S.assignments j) ht0 ht1
  have h2 : max (I.supportAreaAt (S.assignments j) (S.breakpoints j.castSucc))
      (I.supportAreaAt (S.assignments j) (S.breakpoints j.succ)) ≤ S.peakArea := by
    rw [PiecewiseKDCSolution.peakArea_eq]
    exact Finset.le_sup' (f := fun k : Fin S.numIntervals =>
      max (I.supportAreaAt (S.assignments k) (S.breakpoints k.castSucc))
        (I.supportAreaAt (S.assignments k) (S.breakpoints k.succ))) (Finset.mem_univ j)
  exact h1.trans h2

/-- The peak area `S.peakArea` is attained at an endpoint of some interval of `S`
(`main.tex:710-711`). -/
theorem PiecewiseKDCSolution.exists_endpoint_eq_peakArea {n m : ℕ} {I : KDCInstance n m}
    (S : PiecewiseKDCSolution I) :
    ∃ j : Fin S.numIntervals, ∃ t ∈ [S.breakpoints j.castSucc, S.breakpoints j.succ],
      I.supportAreaAt (S.assignments j) t = S.peakArea := by
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup'
    (s := (Finset.univ : Finset (Fin S.numIntervals)))
    ⟨⟨0, S.numIntervals_pos⟩, Finset.mem_univ _⟩
    (fun k => max (I.supportAreaAt (S.assignments k) (S.breakpoints k.castSucc))
      (I.supportAreaAt (S.assignments k) (S.breakpoints k.succ)))
  rcases le_total
      (I.supportAreaAt (S.assignments j) (S.breakpoints j.castSucc))
      (I.supportAreaAt (S.assignments j) (S.breakpoints j.succ)) with h | h
  · refine ⟨j, S.breakpoints j.succ, by simp, ?_⟩
    rw [PiecewiseKDCSolution.peakArea_eq, hj, max_eq_right h]
  · refine ⟨j, S.breakpoints j.castSucc, by simp, ?_⟩
    rw [PiecewiseKDCSolution.peakArea_eq, hj, max_eq_left h]

/-! ### Pointwise Lower Envelope `ℒ` and Finite Feasible Pieces (`main.tex:756-763`) -/

/-- The lower envelope `ℒ(t)` of all extended object-to-station assignments at time `t`
(`main.tex:763`). For `m > 0`, `ℒ(t)` equals the exact optimal stationary DC area at time `t`. -/
noncomputable def lowerEnvelope {n m : ℕ} (I : KDCInstance n m) (hm : 0 < m) (t : ℝ) : ℝ :=
  (Finset.univ : Finset (Fin n → Fin m)).inf'
    ⟨fun _ => ⟨0, hm⟩, Finset.mem_univ _⟩
    fun σ => I.extendedAreaAt σ t

theorem lowerEnvelope_le_extendedAreaAt {n m : ℕ} (I : KDCInstance n m) (hm : 0 < m)
    (σ : Fin n → Fin m) (t : ℝ) :
    I.lowerEnvelope hm t ≤ I.extendedAreaAt σ t :=
  Finset.inf'_le (f := fun τ : Fin n → Fin m => I.extendedAreaAt τ t) (Finset.mem_univ σ)

theorem le_lowerEnvelope_iff {n m : ℕ} (I : KDCInstance n m) (hm : 0 < m) (t x : ℝ) :
    x ≤ I.lowerEnvelope hm t ↔ ∀ σ : Fin n → Fin m, x ≤ I.extendedAreaAt σ t := by
  unfold lowerEnvelope
  simpa using Finset.le_inf'_iff
    (s := (Finset.univ : Finset (Fin n → Fin m)))
    ⟨fun _ => ⟨0, hm⟩, Finset.mem_univ _⟩
    (f := fun τ : Fin n → Fin m => I.extendedAreaAt τ t) (a := x)

/-- At every time `t`, `ℒ(t)` is attained by an optimal object-to-station assignment `σ`. -/
theorem exists_objectAssignment_eq_lowerEnvelope {n m : ℕ} (I : KDCInstance n m) (hm : 0 < m)
    (t : ℝ) :
    ∃ σ : Fin n → Fin m, I.extendedAreaAt σ t = I.lowerEnvelope hm t := by
  obtain ⟨σ, _, hσ⟩ := Finset.exists_mem_eq_inf'
    (s := (Finset.univ : Finset (Fin n → Fin m)))
    ⟨fun _ => ⟨0, hm⟩, Finset.mem_univ _⟩
    (fun τ => I.extendedAreaAt τ t)
  exact ⟨σ, hσ.symm⟩

/-- `ℒ(t)` is a lower bound on the total area of EVERY feasible radius assignment at time `t`
(`main.tex:703`, `main.tex:763`). -/
theorem lowerEnvelope_le_of_covers {n m : ℕ} (I : KDCInstance n m) (hm : 0 < m)
    {t : ℝ} {r : Fin m → NNReal} (hr : (I.snapshot t).Covers r) :
    I.lowerEnvelope hm t ≤ totalArea r := by
  have hr' : ∀ j : Fin n, ∃ i : Fin m, ‖I.centers i - (I.points j).pos t‖ ≤ (r i : ℝ) := fun j => by
    simpa only [KDCInstance.snapshot_centers, KDCInstance.snapshot_points] using
      (StaticDCInstance.covers_iff _ _).mp hr j
  let σ : Fin n → Fin m := fun j => Classical.choose (hr' j)
  have hσle : ∀ i : Fin m, I.extendedRadiusAt σ t i ≤ r i := fun i => by
    rw [I.extendedRadiusAt_apply]
    exact @Finset.sup_le NNReal (Fin n) _ _ _ _ _ fun j hj => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      rw [← hj]
      exact Classical.choose_spec (hr' j)
  exact (I.lowerEnvelope_le_extendedAreaAt hm σ t).trans (by
    rw [I.extendedAreaAt_eq]
    exact totalArea_mono hσle)

/-- `ℒ(t)` is a valid lower bound on the peak area of EVERY piecewise KDC solution `S`
(`main.tex:703`, `main.tex:763`). -/
theorem lowerEnvelope_le_peakArea {n m : ℕ} (I : KDCInstance n m) (hm : 0 < m)
    (S : PiecewiseKDCSolution I) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    I.lowerEnvelope hm t ≤ S.peakArea := by
  obtain ⟨j, hj0, hj1⟩ := S.exists_interval ht0 ht1
  have hle := I.lowerEnvelope_le_of_covers hm (S.covers_on j t hj0 hj1)
  rw [← I.supportAreaAt_eq] at hle
  exact hle.trans (S.areaAt_le_peakArea j hj0 hj1)

/-- All pairwise cost-equality times in `[0, 1]` between pairs of supporting-point assignments
whose quadratic area polynomials are not identically equal (`main.tex:757-763`). -/
noncomputable def assignmentCrossingEvents {n m : ℕ} (I : KDCInstance n m) : List ℝ := by
  classical
  let allA : List (StaticDCInstance.SupportingAssignment n m) :=
    (Finset.univ : Finset (StaticDCInstance.SupportingAssignment n m)).toList
  exact allA.flatMap fun A₁ =>
    allA.flatMap fun A₂ =>
      ((I.supportAreaPoly A₁).sub (I.supportAreaPoly A₂)).rootsInUnit

/-- The finite set of all partition breakpoints in `[0, 1]`: `{0, 1}`, all supporting-point
change events (Lemma 1), and all pairwise supporting-assignment crossing times
(`main.tex:757-763`). -/
noncomputable def lowerEnvelopeBreakpoints {n m : ℕ} (I : KDCInstance n m) : List ℝ := by
  classical
  let raw : Finset ℝ :=
    ({0, 1} : Finset ℝ) ∪ I.supportChangeEvents.toFinset ∪ I.assignmentCrossingEvents.toFinset
  exact raw.sort (· ≤ ·)

private theorem mem_lowerEnvelopeBreakpoints_iff {n m : ℕ} (I : KDCInstance n m) (t : ℝ) :
    t ∈ I.lowerEnvelopeBreakpoints ↔
      t = 0 ∨ t = 1 ∨ t ∈ I.supportChangeEvents ∨ t ∈ I.assignmentCrossingEvents := by
  classical
  simp only [lowerEnvelopeBreakpoints, Finset.mem_sort, Finset.mem_union, Finset.mem_insert,
    Finset.mem_singleton, List.mem_toFinset]
  tauto

private theorem lowerEnvelopeBreakpoints_mem_Icc {n m : ℕ} (I : KDCInstance n m) {t : ℝ}
    (ht : t ∈ I.lowerEnvelopeBreakpoints) : 0 ≤ t ∧ t ≤ 1 := by
  rw [mem_lowerEnvelopeBreakpoints_iff] at ht
  rcases ht with rfl | rfl | hs | hc
  · exact ⟨le_rfl, zero_le_one⟩
  · exact ⟨zero_le_one, le_rfl⟩
  · exact I.supportChangeEvents_mem_Icc hs
  · classical
    simp only [assignmentCrossingEvents, List.mem_flatMap, Finset.mem_toList, Finset.mem_univ,
      true_and] at hc
    obtain ⟨_, _, hroot⟩ := hc
    exact QuadPoly.rootsInUnit_mem_Icc _ hroot

private theorem lowerEnvelopeBreakpoints_pairwise_lt {n m : ℕ} (I : KDCInstance n m) :
    I.lowerEnvelopeBreakpoints.Pairwise (· < ·) := by
  classical
  have hle : I.lowerEnvelopeBreakpoints.Pairwise (· ≤ ·) := Finset.pairwise_sort _ _
  have hnd : I.lowerEnvelopeBreakpoints.Nodup := Finset.sort_nodup _ _
  exact (List.pairwise_iff_getElem.mpr fun i j hi hj hij =>
    lt_of_le_of_ne (List.pairwise_iff_getElem.mp hle i j hi hj hij)
      (fun heq => Nat.ne_of_lt hij
        (congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hnd) (a₁ := ⟨i, hi⟩)
          (a₂ := ⟨j, hj⟩) heq))))

/-- Lower-envelope piecewise structure (`main.tex:756-763`): there exists a finite strictly
increasing partition `0 = e₀ < e₁ < ⋯ < e_N = 1` such that on every closed piece `[e_r, e_{r+1}]`,
a single feasible supporting-point assignment achieves `ℒ(t)` identically. -/
theorem exists_lowerEnvelope_piecewiseSolution {n m : ℕ} (I : KDCInstance n m) (hm : 0 < m) :
    ∃ (S : PiecewiseKDCSolution I),
      (∀ i j : Fin (S.numIntervals + 1), i < j → S.breakpoints i < S.breakpoints j) ∧
      (∀ (r : Fin S.numIntervals) (t : ℝ),
        S.breakpoints r.castSucc ≤ t → t ≤ S.breakpoints r.succ →
        I.supportAreaAt (S.assignments r) t = I.lowerEnvelope hm t) ∧
      (∀ (r : Fin S.numIntervals) (σ : Fin n → Fin m) (t₀ : ℝ),
        S.breakpoints r.castSucc < t₀ → t₀ < S.breakpoints r.succ →
        I.extendedAreaAt σ t₀ = I.lowerEnvelope hm t₀ →
        ∀ t, S.breakpoints r.castSucc ≤ t → t ≤ S.breakpoints r.succ →
          I.extendedAreaAt σ t = I.lowerEnvelope hm t) := by
  classical
  let bp := I.lowerEnvelopeBreakpoints
  have h0mem : (0 : ℝ) ∈ bp := (mem_lowerEnvelopeBreakpoints_iff I 0).mpr (Or.inl rfl)
  have h1mem : (1 : ℝ) ∈ bp := (mem_lowerEnvelopeBreakpoints_iff I 1).mpr (Or.inr (Or.inl rfl))
  have hplt : bp.Pairwise (· < ·) := lowerEnvelopeBreakpoints_pairwise_lt I
  have hlen : 2 ≤ bp.length := by
    have hnd : bp.Nodup := hplt.imp ne_of_lt
    have hcard : 2 ≤ bp.toFinset.card := by
      have hsub : ({0, 1} : Finset ℝ) ⊆ bp.toFinset := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> simp [h0mem, h1mem]
      have h2 : ({0, 1} : Finset ℝ).card = 2 := by norm_num
      exact h2 ▸ Finset.card_le_card hsub
    rwa [List.toFinset_card_of_nodup hnd] at hcard
  let N := bp.length - 1
  have hNpos : 0 < N := by omega
  have hNsucc : N + 1 = bp.length := by omega
  let e : Fin (N + 1) → ℝ := fun i => bp[i.1]'(by omega)
  have he_strict : ∀ i j : Fin (N + 1), i < j → e i < e j := fun i j hij =>
    List.pairwise_iff_getElem.mp hplt i.1 j.1 (by omega) (by omega) hij
  have he_mono : Monotone e := fun i j hij => by
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact (he_strict i j hlt).le
  have he_zero : e ⟨0, Nat.succ_pos N⟩ = 0 := by
    have hge : 0 ≤ e ⟨0, Nat.succ_pos N⟩ :=
      (lowerEnvelopeBreakpoints_mem_Icc I (List.getElem_mem _)).1
    obtain ⟨idx, hidx, hval⟩ := List.getElem_of_mem h0mem
    have hle : e ⟨0, Nat.succ_pos N⟩ ≤ 0 := by
      have := he_mono (show (⟨0, Nat.succ_pos N⟩ : Fin (N + 1)) ≤ ⟨idx, by omega⟩ from
        Fin.zero_le _)
      simpa [e, hval] using this
    exact le_antisymm hle hge
  have he_one : e ⟨N, Nat.lt_succ_self N⟩ = 1 := by
    have hle : e ⟨N, Nat.lt_succ_self N⟩ ≤ 1 :=
      (lowerEnvelopeBreakpoints_mem_Icc I (List.getElem_mem _)).2
    obtain ⟨idx, hidx, hval⟩ := List.getElem_of_mem h1mem
    have hge : 1 ≤ e ⟨N, Nat.lt_succ_self N⟩ := by
      have := he_mono (show (⟨idx, by omega⟩ : Fin (N + 1)) ≤ ⟨N, Nat.lt_succ_self N⟩ by
        simp only [Fin.le_iff_val_le_val]; omega)
      simpa [e, hval] using this
    exact le_antisymm hle hge
  -- No breakpoint in `bp` lies strictly inside `(e r.castSucc, e r.succ)`.
  have hfree_bp : ∀ (r : Fin N) (t : ℝ), e r.castSucc < t → t < e r.succ → t ∉ bp := by
    intro r t ht1 ht2 htmem
    obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem htmem
    have h1 : r.1 < idx := by
      by_contra hle
      push Not at hle
      have : e ⟨idx, by omega⟩ ≤ e r.castSucc := he_mono hle
      dsimp [e] at this ht1
      linarith
    have h2 : idx < r.1 + 1 := by
      by_contra hle
      push Not at hle
      have : e r.succ ≤ e ⟨idx, by omega⟩ := he_mono hle
      dsimp [e] at this ht2
      linarith
    omega
  -- On any open piece `(e r.castSucc, e r.succ)`, no two supporting assignments strictly cross.
  have hfree_supp : ∀ (r : Fin N) (t : ℝ),
      e r.castSucc < t → t < e r.succ → t ∉ I.supportChangeEvents :=
    fun r t ht1 ht2 h => hfree_bp r t ht1 ht2
      ((mem_lowerEnvelopeBreakpoints_iff I t).mpr (Or.inr (Or.inr (Or.inl h))))
  have hfree_cross : ∀ (r : Fin N) (t : ℝ),
      e r.castSucc < t → t < e r.succ → t ∉ I.assignmentCrossingEvents :=
    fun r t ht1 ht2 h => hfree_bp r t ht1 ht2
      ((mem_lowerEnvelopeBreakpoints_iff I t).mpr (Or.inr (Or.inr (Or.inr h))))
  have he_bounds : ∀ r : Fin N, 0 ≤ e r.castSucc ∧ e r.castSucc < e r.succ ∧ e r.succ ≤ 1 := by
    intro r
    exact ⟨(lowerEnvelopeBreakpoints_mem_Icc I (List.getElem_mem _)).1,
      he_strict r.castSucc r.succ (by simp [Fin.lt_def]),
      (lowerEnvelopeBreakpoints_mem_Icc I (List.getElem_mem _)).2⟩
  -- Compare two supporting assignments on `[e r.castSucc, e r.succ]`.
  have hcomp_A : ∀ (r : Fin N) (A₁ A₂ : StaticDCInstance.SupportingAssignment n m)
      (t₀ : ℝ), e r.castSucc < t₀ → t₀ < e r.succ →
      I.supportAreaAt A₁ t₀ ≤ I.supportAreaAt A₂ t₀ →
      ∀ t, e r.castSucc ≤ t → t ≤ e r.succ →
        I.supportAreaAt A₁ t ≤ I.supportAreaAt A₂ t := by
    intro r A₁ A₂ t₀ ht₀1 ht₀2 hle0 t ht1 ht2
    let q := (I.supportAreaPoly A₁).sub (I.supportAreaPoly A₂)
    have hqeval : ∀ s, q.eval s = I.supportAreaAt A₁ s - I.supportAreaAt A₂ s := fun s => by
      rw [QuadPoly.eval_sub, I.supportAreaPoly_eval, I.supportAreaPoly_eval]
    by_cases hident : q.IsZero
    · have := (QuadPoly.isZero_iff_forall_eval_eq_zero q).mp hident t
      rw [hqeval] at this
      linarith
    · have hnozero : ∀ s, e r.castSucc < s → s < e r.succ → q.eval s ≠ 0 := by
        intro s hs1 hs2 hqs
        apply hfree_cross r s hs1 hs2
        simp only [assignmentCrossingEvents, List.mem_flatMap, Finset.mem_toList, Finset.mem_univ,
          true_and]
        refine ⟨A₁, A₂, ?_⟩
        rw [QuadPoly.mem_rootsInUnit_iff _ hident]
        have hb := he_bounds r
        exact ⟨by linarith, by linarith, hqs⟩
      have hneg0 : q.eval t₀ < 0 :=
        lt_of_le_of_ne (by rw [hqeval]; linarith) (hnozero t₀ ht₀1 ht₀2)
      by_contra hgt
      push Not at hgt
      have hpos : 0 < q.eval t := by rw [hqeval]; linarith
      by_cases htt₀ : t < t₀
      · have hiv := intermediate_value_Ioo' htt₀.le q.continuous_eval.continuousOn ⟨hneg0, hpos⟩
        obtain ⟨c, ⟨hct, hct0⟩, hqc⟩ := hiv
        exact hnozero c (lt_of_le_of_lt ht1 hct) (lt_trans hct0 ht₀2) hqc
      · push Not at htt₀
        have hiv := intermediate_value_Ioo htt₀ q.continuous_eval.continuousOn ⟨hneg0, hpos⟩
        obtain ⟨c, ⟨hct0, hct⟩, hqc⟩ := hiv
        exact hnozero c (lt_trans ht₀1 hct0) (lt_of_lt_of_le hct ht2) hqc
  -- On piece `r`, pick the supporting assignment realizing an optimal `σ` at the midpoint.
  let mid (r : Fin N) : ℝ := (e r.castSucc + e r.succ) / 2
  have hmid_mem : ∀ r : Fin N, e r.castSucc < mid r ∧ mid r < e r.succ := fun r => by
    have hlt := (he_bounds r).2.1
    exact ⟨by dsimp [mid]; linarith, by dsimp [mid]; linarith⟩
  have hpiece : ∀ r : Fin N, ∃ A : StaticDCInstance.SupportingAssignment n m,
      (∀ t, e r.castSucc ≤ t → t ≤ e r.succ → (I.snapshot t).Covers (I.supportRadiusAt A t)) ∧
      (∀ t, e r.castSucc ≤ t → t ≤ e r.succ → I.supportAreaAt A t = I.lowerEnvelope hm t) := by
    intro r
    obtain ⟨σ₀, hσ₀⟩ := I.exists_objectAssignment_eq_lowerEnvelope hm (mid r)
    have hb := he_bounds r
    obtain ⟨A₀, hA₀eq⟩ :=
      I.exists_constant_supporting_on_eventFree_Icc hb.1 hb.2.1 hb.2.2 (hfree_supp r) σ₀
    refine ⟨A₀, ?_, ?_⟩
    · intro t ht1 ht2
      rw [hA₀eq t ht1 ht2]
      exact I.extendedRadiusAt_covers σ₀ t
    · intro t ht1 ht2
      have hge : I.lowerEnvelope hm t ≤ I.supportAreaAt A₀ t := by
        rw [I.supportAreaAt_eq]
        exact I.lowerEnvelope_le_of_covers hm (by
          rw [hA₀eq t ht1 ht2]
          exact I.extendedRadiusAt_covers σ₀ t)
      have hle : I.supportAreaAt A₀ t ≤ I.lowerEnvelope hm t := by
        obtain ⟨σt, hσt⟩ := I.exists_objectAssignment_eq_lowerEnvelope hm t
        obtain ⟨At, hAteq⟩ :=
          I.exists_constant_supporting_on_eventFree_Icc hb.1 hb.2.1 hb.2.2 (hfree_supp r) σt
        have hmid_le : I.supportAreaAt A₀ (mid r) ≤ I.supportAreaAt At (mid r) := by
          have hm1 := (hmid_mem r).1.le
          have hm2 := (hmid_mem r).2.le
          rw [supportAreaAt_eq, supportAreaAt_eq, hA₀eq (mid r) hm1 hm2, hAteq (mid r) hm1 hm2,
            ← extendedAreaAt_eq, ← extendedAreaAt_eq, hσ₀]
          exact I.lowerEnvelope_le_extendedAreaAt hm σt (mid r)
        have hcomp := hcomp_A r A₀ At (mid r) (hmid_mem r).1 (hmid_mem r).2 hmid_le t ht1 ht2
        have hAt_t : I.supportAreaAt At t = I.lowerEnvelope hm t := by
          rw [supportAreaAt_eq, hAteq t ht1 ht2, ← extendedAreaAt_eq]
          exact hσt
        linarith
      exact le_antisymm hle hge
  let chosenA : Fin N → StaticDCInstance.SupportingAssignment n m :=
    fun r => Classical.choose (hpiece r)
  have hchosenA_spec : ∀ r : Fin N,
      (∀ t, e r.castSucc ≤ t → t ≤ e r.succ →
        (I.snapshot t).Covers (I.supportRadiusAt (chosenA r) t)) ∧
      (∀ t, e r.castSucc ≤ t → t ≤ e r.succ →
        I.supportAreaAt (chosenA r) t = I.lowerEnvelope hm t) :=
    fun r => Classical.choose_spec (hpiece r)
  let S : PiecewiseKDCSolution I :=
    { numIntervals := N
      numIntervals_pos := hNpos
      breakpoints := e
      start_eq_zero := he_zero
      end_eq_one := he_one
      breakpoints_mono := he_mono
      assignments := chosenA
      covers_on := fun r t ht1 ht2 => (hchosenA_spec r).1 t ht1 ht2 }
  refine ⟨S, he_strict, fun r t ht1 ht2 => (hchosenA_spec r).2 t ht1 ht2, ?_⟩
  intro r σ t₀ ht₀1 ht₀2 hopt₀ t ht1 ht2
  have hb := he_bounds r
  obtain ⟨Aσ, hAσeq⟩ :=
    I.exists_constant_supporting_on_eventFree_Icc hb.1 hb.2.1 hb.2.2 (hfree_supp r) σ
  have hle0 : I.supportAreaAt Aσ t₀ ≤ I.supportAreaAt (chosenA r) t₀ := by
    have h1 : I.supportAreaAt Aσ t₀ = I.extendedAreaAt σ t₀ := by
      rw [supportAreaAt_eq, hAσeq t₀ ht₀1.le ht₀2.le, ← extendedAreaAt_eq]
    rw [h1, hopt₀, (hchosenA_spec r).2 t₀ ht₀1.le ht₀2.le]
  have hle_t := hcomp_A r Aσ (chosenA r) t₀ ht₀1 ht₀2 hle0 t ht1 ht2
  have h1t : I.supportAreaAt Aσ t = I.extendedAreaAt σ t := by
    rw [supportAreaAt_eq, hAσeq t ht1 ht2, ← extendedAreaAt_eq]
  rw [h1t, (hchosenA_spec r).2 t ht1 ht2] at hle_t
  exact le_antisymm hle_t (I.lowerEnvelope_le_extendedAreaAt hm σ t)

/-! ### Section 6.3 Iterative Algorithm & Lemma 3: Finite Termination (`main.tex:697-767`) -/

/-- Formal trace of the Section 6.3 iterative algorithm (`main.tex:697-767`) with optimality gap
`gap ≥ 0`. At each iteration `k`, the algorithm maintains a feasible cost envelope `curCost k`,
locates a peak time `peakTime k ∈ [0, 1]` attaining the maximum area `peakVal k`, computes a
stationary solution `staticAssign k` at `peakTime k`, stops if no improvement is possible (or
the gap condition holds), and otherwise extends `staticAssign k` (via plain extension,
handovers, duplicate elimination, or partial extension) and takes the lower envelope with
`curCost k`. -/
structure IterativeTrace {n m : ℕ} (I : KDCInstance n m) (hm : 0 < m) where
  /-- Desired relative optimality gap `ε ≥ 0` (`ε = 0` for exact optimality, `main.tex:716`). -/
  gap : ℝ
  /-- The gap parameter is nonnegative. -/
  gap_nonneg : 0 ≤ gap
  /-- Current combined feasible KDC solution area at iteration `k` and time `t`. -/
  curCost : ℕ → ℝ → ℝ
  /-- Time `tₖ ∈ [0, 1]` where `curCost k` achieves its maximum over `[0, 1]` (`main.tex:710`). -/
  peakTime : ℕ → ℝ
  /-- `peakTime k` lies in `[0, 1]`. -/
  peakTime_mem : ∀ k, 0 ≤ peakTime k ∧ peakTime k ≤ 1
  /-- `peakTime k` maximizes `curCost k` over `[0, 1]`. -/
  peakTime_max : ∀ k t, 0 ≤ t → t ≤ 1 → curCost k t ≤ curCost k (peakTime k)
  /-- `curCost k` is realized by a feasible cover, hence bounded below by `ℒ(t)`. -/
  curCost_ge_lowerEnvelope : ∀ k t, 0 ≤ t → t ≤ 1 → I.lowerEnvelope hm t ≤ curCost k t
  /-- Stationary object-to-station assignment computed at `peakTime k` (`main.tex:712`). -/
  staticAssign : ℕ → (Fin n → Fin m)
  /-- Known lower bound at iteration `k` (e.g., max stationary IP optimum seen so far,
  `main.tex:703`, `main.tex:714-716`). -/
  lowerBound : ℕ → ℝ
  /-- Lower bound validity: at every iteration `k`, `lowerBound k` does not exceed the stationary
  area at some time in `[0, 1]` (or the `min-max` optimum). -/
  lowerBound_le_opt : ∀ k (S : PiecewiseKDCSolution I), lowerBound k ≤ S.peakArea
  /-- When not stopped, the merged solution `curCost (k + 1)` is the lower envelope of
  `curCost k` and an extension of `staticAssign k` no worse than `extendedAreaAt`
  (`main.tex:720-732`). -/
  update_le : ∀ k,
    I.extendedAreaAt (staticAssign k) (peakTime k) < curCost k (peakTime k) →
    (1 + gap) * lowerBound k < curCost k (peakTime k) →
    ∀ t, 0 ≤ t → t ≤ 1 →
      curCost (k + 1) t ≤ min (curCost k t) (I.extendedAreaAt (staticAssign k) t)

namespace IterativeTrace

/-- Peak area `curCost k (peakTime k)` at iteration `k`. -/
def peakVal {n m : ℕ} {I : KDCInstance n m} {hm : 0 < m}
    (T : IterativeTrace I hm) (k : ℕ) : ℝ :=
  T.curCost k (T.peakTime k)

theorem peakVal_eq {n m : ℕ} {I : KDCInstance n m} {hm : 0 < m}
    (T : IterativeTrace I hm) (k : ℕ) :
    T.peakVal k = T.curCost k (T.peakTime k) := by
  rfl

/-- Termination condition of the Section 6.3 iterative algorithm (`main.tex:713-716`,
`main.tex:749`): either the newly computed stationary solution at `peakTime k` cannot improve
`peakVal k`, or `peakVal k` is within the desired optimality gap `gap` of `lowerBound k`. -/
def ShouldStop {n m : ℕ} {I : KDCInstance n m} {hm : 0 < m}
    (T : IterativeTrace I hm) (k : ℕ) : Prop :=
  T.peakVal k ≤ I.extendedAreaAt (T.staticAssign k) (T.peakTime k) ∨
    T.peakVal k ≤ (1 + T.gap) * T.lowerBound k

/-- Monotonicity of `curCost` while the algorithm has not yet stopped. -/
theorem curCost_antitone_before_stop {n m : ℕ} {I : KDCInstance n m} {hm : 0 < m}
    (T : IterativeTrace I hm) {j k : ℕ} (hjk : j ≤ k)
    (hnostop : ∀ i < k, ¬ T.ShouldStop i) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    T.curCost k t ≤ T.curCost j t := by
  induction k with
  | zero =>
    obtain rfl : j = 0 := Nat.eq_zero_of_le_zero hjk
    exact le_rfl
  | succ k ih =>
    rcases eq_or_lt_of_le hjk with rfl | hlt
    · exact le_rfl
    · have hle : j ≤ k := Nat.lt_succ_iff.mp hlt
      have hstep := hnostop k (Nat.lt_succ_self k)
      unfold ShouldStop peakVal at hstep
      push Not at hstep
      have hupd := T.update_le k hstep.1 hstep.2 t ht0 ht1
      exact (hupd.trans (min_le_left _ _)).trans
        (ih hle fun i hi => hnostop i (Nat.lt_succ_of_lt hi))

/-- Any iteration `j < k` before termination guarantees `curCost k t ≤ extendedAreaAt σⱼ t`
for all `t ∈ [0, 1]`. -/
theorem curCost_le_past_extension {n m : ℕ} {I : KDCInstance n m} {hm : 0 < m}
    (T : IterativeTrace I hm) {j k : ℕ} (hjk : j < k)
    (hnostop : ∀ i < k, ¬ T.ShouldStop i) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    T.curCost k t ≤ I.extendedAreaAt (T.staticAssign j) t := by
  have hjstep := hnostop j hjk
  unfold ShouldStop peakVal at hjstep
  push Not at hjstep
  have hupd := (T.update_le j hjstep.1 hjstep.2 t ht0 ht1).trans (min_le_right _ _)
  have hmono := T.curCost_antitone_before_stop (Nat.succ_le_of_lt hjk) hnostop ht0 ht1
  exact hmono.trans hupd

/-- **Lemma 3 (Termination, `main.tex:751-767`)**: Every execution of the Section 6.3 iterative
algorithm terminates in finitely many iterations — specifically at most `m^n` iterations —
regardless of whether the stationary DC solver is exact (IP) or heuristic (NN) and regardless
of whether handovers, duplicate elimination, or partial extension are enabled. -/
theorem terminates {n m : ℕ} {I : KDCInstance n m} {hm : 0 < m}
    (T : IterativeTrace I hm) :
    ∃ k ≤ m ^ n, T.ShouldStop k := by
  by_contra hno
  push Not at hno
  have hinj : Function.Injective (fun idx : Fin (m ^ n + 1) => T.staticAssign idx.1) := by
    intro a b hab
    dsimp only at hab
    by_contra hne
    wlog hlt : a.1 < b.1 generalizing a b
    · exact this hab.symm (Ne.symm hne) (by omega)
    have hnostop_b : ∀ i < b.1, ¬ T.ShouldStop i :=
      fun i hi => hno i (by omega)
    have hmem := T.peakTime_mem b.1
    have hle := T.curCost_le_past_extension hlt hnostop_b hmem.1 hmem.2
    rw [hab] at hle
    have hstop_b : T.ShouldStop b.1 := Or.inl hle
    exact hno b.1 (by omega) hstop_b
  have hcard := Fintype.card_le_of_injective _ hinj
  simp only [Fintype.card_fin, Fintype.card_fun] at hcard
  omega

/-- An exact-IP trace: at each iteration `k`, the stationary DC solver returns an optimal
static assignment achieving `ℒ(peakTime k)` (`main.tex:712`, `main.tex:764`). -/
def IsExact {n m : ℕ} {I : KDCInstance n m} {hm : 0 < m} (T : IterativeTrace I hm) : Prop :=
  ∀ k, I.extendedAreaAt (T.staticAssign k) (T.peakTime k) = I.lowerEnvelope hm (T.peakTime k)

theorem isExact_iff {n m : ℕ} {I : KDCInstance n m} {hm : 0 < m} (T : IterativeTrace I hm) :
    T.IsExact ↔
      ∀ k, I.extendedAreaAt (T.staticAssign k) (T.peakTime k) =
        I.lowerEnvelope hm (T.peakTime k) := by
  rfl

/-- **Lemma 3 via Lower-Envelope Pieces (`main.tex:756-767`)**: Following the paper's exact
lower-envelope argument, an exact-IP trace visits each breakpoint and each open piece of the
lower envelope `ℒ` at most once before terminating, yielding termination in at most `2 N + 1`
iterations where `N` is the number of pieces of `ℒ`. -/
theorem terminates_by_lowerEnvelope_pieces {n m : ℕ} {I : KDCInstance n m} {hm : 0 < m}
    (T : IterativeTrace I hm) (hexact : T.IsExact) :
    ∃ (S : PiecewiseKDCSolution I),
      (∀ (r : Fin S.numIntervals) (t : ℝ),
        S.breakpoints r.castSucc ≤ t → t ≤ S.breakpoints r.succ →
        I.supportAreaAt (S.assignments r) t = I.lowerEnvelope hm t) ∧
      ∃ k ≤ 2 * S.numIntervals + 1, T.ShouldStop k := by
  obtain ⟨S, hstrict, hSenv, hSpiece⟩ := I.exists_lowerEnvelope_piecewiseSolution hm
  refine ⟨S, hSenv, ?_⟩
  by_contra hno
  push Not at hno
  -- Classify each `peakTime k` into `Fin (S.numIntervals + 1) ⊕ Fin S.numIntervals`:
  -- `inl idx` if `peakTime k = S.breakpoints idx`, or `inr r` if `peakTime k ∈ (e_r, e_{r+1})`.
  have hloc : ∀ k : ℕ, ∃ loc : Fin (S.numIntervals + 1) ⊕ Fin S.numIntervals,
      match loc with
      | Sum.inl idx => T.peakTime k = S.breakpoints idx
      | Sum.inr r =>
        S.breakpoints r.castSucc < T.peakTime k ∧ T.peakTime k < S.breakpoints r.succ := by
    intro k
    have hmem := T.peakTime_mem k
    obtain ⟨r, hr1, hr2⟩ := S.exists_interval hmem.1 hmem.2
    rcases eq_or_lt_of_le hr1 with hleft | hlt1
    · exact ⟨Sum.inl r.castSucc, hleft.symm⟩
    · rcases eq_or_lt_of_le hr2 with hright | hlt2
      · exact ⟨Sum.inl r.succ, hright⟩
      · exact ⟨Sum.inr r, hlt1, hlt2⟩
  let cell : Fin (2 * S.numIntervals + 2) → Fin (S.numIntervals + 1) ⊕ Fin S.numIntervals :=
    fun idx => Classical.choose (hloc idx.1)
  have hcell_spec : ∀ idx : Fin (2 * S.numIntervals + 2),
      match cell idx with
      | Sum.inl b => T.peakTime idx.1 = S.breakpoints b
      | Sum.inr r =>
        S.breakpoints r.castSucc < T.peakTime idx.1 ∧ T.peakTime idx.1 < S.breakpoints r.succ :=
    fun idx => Classical.choose_spec (hloc idx.1)
  have hinj : Function.Injective cell := by
    intro a b hab
    by_contra hne
    wlog hlt : a.1 < b.1 generalizing a b
    · exact this hab.symm (Ne.symm hne) (by omega)
    have hnostop_b : ∀ i < b.1, ¬ T.ShouldStop i := fun i hi => hno i (by omega)
    have hmem_b := T.peakTime_mem b.1
    have hle_ext := T.curCost_le_past_extension hlt hnostop_b hmem_b.1 hmem_b.2
    have hspec_a := hcell_spec a
    have hspec_b := hcell_spec b
    cases hca : cell a with
    | inl bpIdx =>
      rw [hca] at hspec_a hab
      rw [← hab] at hspec_b
      have hteq : T.peakTime b.1 = T.peakTime a.1 := hspec_b.trans hspec_a.symm
      rw [hteq, hexact a.1, ← hteq, ← hexact b.1] at hle_ext
      exact hno b.1 (by omega) (Or.inl hle_ext)
    | inr r =>
      rw [hca] at hspec_a hab
      rw [← hab] at hspec_b
      have hsame := hSpiece r (T.staticAssign a.1) (T.peakTime a.1) hspec_a.1 hspec_a.2
        (hexact a.1) (T.peakTime b.1) hspec_b.1.le hspec_b.2.le
      rw [hsame, ← hexact b.1] at hle_ext
      exact hno b.1 (by omega) (Or.inl hle_ext)
  have hcard := Fintype.card_le_of_injective _ hinj
  simp only [Fintype.card_fin, Fintype.card_sum] at hcard
  omega

/-- **Optimality at Termination (`main.tex:713-718`)**: When an exact-IP trace stops at iteration
`k`, its peak area `T.peakVal k` is at most `(1 + T.gap)` times the peak area of EVERY feasible
piecewise KDC solution `S` (and exact `min-max` optimal when `T.gap = 0`). -/
theorem optimal_of_shouldStop {n m : ℕ} {I : KDCInstance n m} {hm : 0 < m}
    (T : IterativeTrace I hm) (hexact : T.IsExact) {k : ℕ} (hstop : T.ShouldStop k)
    (S : PiecewiseKDCSolution I) :
    T.peakVal k ≤ (1 + T.gap) * S.peakArea := by
  rcases hstop with hnoimp | hgap
  · rw [hexact k] at hnoimp
    have hmem := T.peakTime_mem k
    have hlb : I.lowerEnvelope hm (T.peakTime k) ≤ S.peakArea :=
      I.lowerEnvelope_le_peakArea hm S hmem.1 hmem.2
    have hSpeak_nn : 0 ≤ S.peakArea := by
      have h0 := S.areaAt_le_peakArea ⟨0, S.numIntervals_pos⟩ le_rfl
        (S.breakpoints_mono (Fin.castSucc_le_succ _))
      rw [I.supportAreaAt_eq] at h0
      exact (totalArea_nonneg _).trans h0
    have h1 : S.peakArea ≤ (1 + T.gap) * S.peakArea := by
      nlinarith [T.gap_nonneg]
    exact (hnoimp.trans hlb).trans h1
  · exact hgap.trans
      (mul_le_mul_of_nonneg_left (T.lowerBound_le_opt k S) (by linarith [T.gap_nonneg]))

theorem exact_optimal_of_shouldStop {n m : ℕ} {I : KDCInstance n m} {hm : 0 < m}
    (T : IterativeTrace I hm) (hexact : T.IsExact) (hgap0 : T.gap = 0)
    {k : ℕ} (hstop : T.ShouldStop k) (S : PiecewiseKDCSolution I) :
    T.peakVal k ≤ S.peakArea := by
  have h := T.optimal_of_shouldStop hexact hstop S
  simpa [hgap0] using h

end IterativeTrace

/-! ### Section 6.3 Improvement: Duplicate Elimination (`main.tex:775-780`) -/

/-- If the supporting point `p_k` of station `i₁` in a covering supporting-point assignment `A`
is already covered by another station `i₂ ≠ i₁`, replacing `A i₁` by the farthest remaining
point covered only by `i₁` (or `none`) preserves coverage and never increases total area
(`main.tex:775-780`). -/
theorem duplicate_elimination_improves {n m : ℕ} (I : StaticDCInstance n m)
    (A : StaticDCInstance.SupportingAssignment n m) (hcov : I.Covers (I.supportRadius A))
    {i₁ i₂ : Fin m} (hne : i₁ ≠ i₂) {k : Fin n} (hAi₁ : A i₁ = some k)
    (hdup : ‖I.centers i₂ - I.points k‖ ≤ (I.supportRadius A i₂ : ℝ)) :
    ∃ A' : StaticDCInstance.SupportingAssignment n m,
      I.Covers (I.supportRadius A') ∧
      (∀ i, i ≠ i₁ → A' i = A i) ∧
      I.supportRadius A' i₁ ≤ I.supportRadius A i₁ ∧
      totalArea (I.supportRadius A') ≤ totalArea (I.supportRadius A) := by
  classical
  let rem : Finset (Fin n) :=
    Finset.univ.filter fun j =>
      j ≠ k ∧ ‖I.centers i₁ - I.points j‖ ≤ ‖I.centers i₁ - I.points k‖
  let A' : StaticDCInstance.SupportingAssignment n m := fun i =>
    if i = i₁ then
      if h : rem.Nonempty then
        some (Classical.choose
          (Finset.exists_max_image rem (fun j => ‖I.centers i₁ - I.points j‖) h))
      else none
    else A i
  have hother : ∀ i, i ≠ i₁ → A' i = A i := fun i hi => by simp [A', hi]
  have hle₁ : I.supportRadius A' i₁ ≤ I.supportRadius A i₁ := by
    by_cases hne_rem : rem.Nonempty
    · set j' := Classical.choose
        (Finset.exists_max_image rem (fun j => ‖I.centers i₁ - I.points j‖) hne_rem)
      have hspec : j' ∈ rem ∧ ∀ y ∈ rem,
          ‖I.centers i₁ - I.points y‖ ≤ ‖I.centers i₁ - I.points j'‖ :=
        Classical.choose_spec
          (Finset.exists_max_image rem (fun j => ‖I.centers i₁ - I.points j‖) hne_rem)
      have hA'i₁ : A' i₁ = some j' := by simp [A', hne_rem, j']
      change (I.supportRadius A' i₁ : ℝ) ≤ (I.supportRadius A i₁ : ℝ)
      rw [I.supportRadius_some A' i₁ j' hA'i₁, I.supportRadius_some A i₁ k hAi₁]
      have hmem := hspec.1
      simp only [rem, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      exact hmem.2
    · have hA'i₁ : A' i₁ = none := by simp [A', hne_rem]
      rw [I.supportRadius_none A' i₁ hA'i₁]
      exact bot_le
  have hcov' : I.Covers (I.supportRadius A') := by
    rw [StaticDCInstance.covers_iff]
    intro j
    by_cases hjk : j = k
    · subst hjk
      refine ⟨i₂, ?_⟩
      have heq : I.supportRadius A' i₂ = I.supportRadius A i₂ := by
        cases hAi₂ : A i₂ with
        | none =>
          rw [I.supportRadius_none A i₂ hAi₂,
            I.supportRadius_none A' i₂ ((hother i₂ (Ne.symm hne)).trans hAi₂)]
        | some l =>
          apply NNReal.coe_injective
          rw [I.supportRadius_some A i₂ l hAi₂,
            I.supportRadius_some A' i₂ l ((hother i₂ (Ne.symm hne)).trans hAi₂)]
      rw [heq]
      exact hdup
    · obtain ⟨i, hi⟩ := (StaticDCInstance.covers_iff _ _).mp hcov j
      by_cases hii₁ : i = i₁
      · subst hii₁
        rw [I.supportRadius_some A i k hAi₁] at hi
        have hjmem : j ∈ rem := by simp [rem, hjk, hi]
        have hne_rem : rem.Nonempty := ⟨j, hjmem⟩
        set j' := Classical.choose
          (Finset.exists_max_image rem (fun l => ‖I.centers i - I.points l‖) hne_rem)
        have hspec := Classical.choose_spec
          (Finset.exists_max_image rem (fun l => ‖I.centers i - I.points l‖) hne_rem)
        have hA'i : A' i = some j' := by simp [A', hne_rem, j']
        refine ⟨i, ?_⟩
        rw [I.supportRadius_some A' i j' hA'i]
        exact hspec.2 j hjmem
      · refine ⟨i, ?_⟩
        have heq : I.supportRadius A' i = I.supportRadius A i := by
          cases hAi : A i with
          | none =>
            rw [I.supportRadius_none A i hAi,
              I.supportRadius_none A' i ((hother i hii₁).trans hAi)]
          | some l =>
            apply NNReal.coe_injective
            rw [I.supportRadius_some A i l hAi,
              I.supportRadius_some A' i l ((hother i hii₁).trans hAi)]
        rw [heq]
        exact hi
  refine ⟨A', hcov', hother, hle₁, totalArea_mono fun i => ?_⟩
  by_cases hi : i = i₁
  · subst hi; exact hle₁
  · have : I.supportRadius A' i = I.supportRadius A i := by
      cases hAi : A i with
      | none =>
        rw [I.supportRadius_none A i hAi,
          I.supportRadius_none A' i ((hother i hi).trans hAi)]
      | some l =>
        apply NNReal.coe_injective
        rw [I.supportRadius_some A i l hAi,
          I.supportRadius_some A' i l ((hother i hi).trans hAi)]
    rw [this]

end KDCInstance

end Papers.arxiv_2603_05286
