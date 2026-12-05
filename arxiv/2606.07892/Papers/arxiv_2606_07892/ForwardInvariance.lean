module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Chuanrui Jiang and Andrew Clark, "Verification Framework for the Union of Control Barrier
Functions", arXiv:2606.07892, https://arxiv.org/abs/2606.07892. Original paper copyright (c) 2026
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2606_07892.Preliminaries

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Forward Invariance Conditions for Switching Control Barrier Functions

This module formalizes Section III of Jiang and Clark,
*"Verification Framework for the Union of Control Barrier Functions"* (`arXiv:2606.07892v1`):

1. **Union safe set and switching CBF-QP controller**:
   union superlevel safe set `Papers.arxiv_2606_07892.unionSafeSet`, closedness
   `Papers.arxiv_2606_07892.isClosed_unionSafeSet`, superlevel inclusion
   `Papers.arxiv_2606_07892.cbfSuperlevelSet_subset_unionSafeSet`, and the switching CBF-QP
   feedback
   controller `Papers.arxiv_2606_07892.switchingCBFQPController`.
2. **Piecewise-constant right-continuous switching signals (`P1-1`)**:
   left-discontinuity / jump set `Papers.arxiv_2606_07892.jumpTimes`, finite-horizon switching
   partition
   predicate `Papers.arxiv_2606_07892.IsRightContinuousPiecewiseConstFiniteSwitches`, and exact
   equivalence
   `Papers.arxiv_2606_07892.isRightContinuousPiecewiseConstFiniteSwitches_iff_jumpSet` (forward
   bridge
   `Papers.arxiv_2606_07892.isRightContinuousPiecewiseConstFiniteSwitches_of_finite_jumpSet` and
   converse
   projections `.continuousWithinAt_Ici`, `.finite_jumpTimes_Ioc`, `.finite_jumpTimes_Ioo`).
3. **Active Slater safety conditions (`P1-2`), switched trajectories, and forward invariance**:
   literal safety-and-Slater predicate `Papers.arxiv_2606_07892.SatisfiesP1ActiveSafety`,
   non-tautological
   initial-and-switch-time counterpart `Papers.arxiv_2606_07892.SatisfiesP1AtSwitches`, switched
   closed-loop ODE trajectories `Papers.arxiv_2606_07892.IsSwitchedClosedLoopSol`, polyhedral
   interior and
   piecewise controller continuity lemmas
   (`Papers.arxiv_2606_07892.mem_interior_polyhedralControlSet_iff`,
   `Papers.arxiv_2606_07892.continuousWithinAt_switchingCBFQPController_of_p1`,
   `Papers.arxiv_2606_07892.continuousAt_switchingCBFQPController_of_notMem_jumpTimes`),
   active-mode
   superlevel invariance `Papers.arxiv_2606_07892.mem_cbfSuperlevelSet_active_of_p1`, recovery of
   full
   `SatisfiesP1ActiveSafety` (`Papers.arxiv_2606_07892.satisfiesP1ActiveSafety_of_at_switches`),
   and
   union-set forward invariance `Papers.arxiv_2606_07892.unionSafeSet_forwardInvariant_of_p1`.
4. **Planar switching witness**:
   non-degenerate two-dimensional two-disk switching CBF-QP trajectory witness
   `Papers.arxiv_2606_07892.exists_planar_switching_forwardInvariance_witness`.

## Main declarations

* `Papers.arxiv_2606_07892.unionSafeSet`, `Papers.arxiv_2606_07892.mem_unionSafeSet_iff`,
  `Papers.arxiv_2606_07892.cbfSuperlevelSet_subset_unionSafeSet`,
  `Papers.arxiv_2606_07892.isClosed_unionSafeSet`
* `Papers.arxiv_2606_07892.switchingCBFQPController`,
  `Papers.arxiv_2606_07892.switchingCBFQPController_apply`
* `Papers.arxiv_2606_07892.jumpTimes`,
  `Papers.arxiv_2606_07892.continuousWithinAt_Ici_iff_const_Ico`,
  `Papers.arxiv_2606_07892.IsRightContinuousPiecewiseConstFiniteSwitches`,
  `Papers.arxiv_2606_07892.isRightContinuousPiecewiseConstFiniteSwitches_of_finite_jumpSet`,
  `Papers.arxiv_2606_07892.isRightContinuousPiecewiseConstFiniteSwitches_iff_jumpSet`
* `Papers.arxiv_2606_07892.SatisfiesP1ActiveSafety`,
  `Papers.arxiv_2606_07892.SatisfiesP1AtSwitches`,
  `Papers.arxiv_2606_07892.IsSwitchedClosedLoopSol`,
  `Papers.arxiv_2606_07892.mem_interior_polyhedralControlSet_iff`,
  `Papers.arxiv_2606_07892.continuousAt_cbfQPController_of_interior_slater`,
  `Papers.arxiv_2606_07892.continuousWithinAt_switchingCBFQPController_of_p1`,
  `Papers.arxiv_2606_07892.continuousAt_switchingCBFQPController_of_notMem_jumpTimes`
* `Papers.arxiv_2606_07892.mem_cbfSuperlevelSet_active_of_p1`,
  `Papers.arxiv_2606_07892.satisfiesP1ActiveSafety_of_at_switches`,
  `Papers.arxiv_2606_07892.unionSafeSet_forwardInvariant_of_p1`
* `Papers.arxiv_2606_07892.exists_planar_switching_forwardInvariance_witness`

## Source correspondence

* `\label{sec:fi_condition}` and `\label{sec:switching-cbf-qp}`:
  `Papers.arxiv_2606_07892.unionSafeSet`, `Papers.arxiv_2606_07892.switchingCBFQPController`.
* `\label{sec:general_sufficient_condition}`,
  `\label{eq:strict_safety}` (`P1-1`, `P1-2`):
  `Papers.arxiv_2606_07892.IsRightContinuousPiecewiseConstFiniteSwitches`,
  `Papers.arxiv_2606_07892.SatisfiesP1ActiveSafety`,
  `Papers.arxiv_2606_07892.SatisfiesP1AtSwitches`,
  `Papers.arxiv_2606_07892.IsSwitchedClosedLoopSol`,
  `Papers.arxiv_2606_07892.continuousWithinAt_switchingCBFQPController_of_p1`,
  `Papers.arxiv_2606_07892.mem_cbfSuperlevelSet_active_of_p1`,
  `Papers.arxiv_2606_07892.satisfiesP1ActiveSafety_of_at_switches`,
  `Papers.arxiv_2606_07892.unionSafeSet_forwardInvariant_of_p1`.

## Formalization Notes

None.
-/

open Filter Matrix Metric Set
open scoped Topology BigOperators

namespace Papers.arxiv_2606_07892

@[expose] public section

/-! ## 1. Union Safe Set and Switching CBF-QP Controller -/

section UnionSafeSet

/-- Union safe set $\mathcal{X}_c = \bigcup_{p} \mathcal{X}_p$ formed by the zero-superlevel sets
$\mathcal{X}_p = \{x \in \mathbb{R}^{n_x} \mid h_p(x) \ge 0\}$ of a finite family of barrier
functions `h : Fin N_h → (Fin n_x → ℝ) → ℝ`. -/
def unionSafeSet {n_x N_h : ℕ} (h : Fin N_h → (Fin n_x → ℝ) → ℝ) : Set (Fin n_x → ℝ) :=
  ⋃ p : Fin N_h, cbfSuperlevelSet (h p)

theorem unionSafeSet_def {n_x N_h : ℕ} (h : Fin N_h → (Fin n_x → ℝ) → ℝ) :
    unionSafeSet h = ⋃ p : Fin N_h, cbfSuperlevelSet (h p) := rfl

@[simp, grind =]
theorem mem_unionSafeSet_iff {n_x N_h : ℕ} {h : Fin N_h → (Fin n_x → ℝ) → ℝ}
    {x : Fin n_x → ℝ} : x ∈ unionSafeSet h ↔ ∃ p : Fin N_h, 0 ≤ h p x := by
  simp [unionSafeSet_def]

/-- Each individual superlevel safe set `cbfSuperlevelSet (h p)` is contained in
`unionSafeSet h`. -/
theorem cbfSuperlevelSet_subset_unionSafeSet {n_x N_h : ℕ}
    (h : Fin N_h → (Fin n_x → ℝ) → ℝ) (p : Fin N_h) :
    cbfSuperlevelSet (h p) ⊆ unionSafeSet h := by
  rw [unionSafeSet_def]
  exact Set.subset_iUnion (fun q ↦ cbfSuperlevelSet (h q)) p

/-- The union safe set `unionSafeSet h` of a finite family of continuous barrier functions is
closed in `Fin n_x → ℝ`. -/
theorem isClosed_unionSafeSet {n_x N_h : ℕ} {h : Fin N_h → (Fin n_x → ℝ) → ℝ}
    (hh : ∀ p, Continuous (h p)) : IsClosed (unionSafeSet h) := by
  rw [unionSafeSet_def]
  exact isClosed_iUnion_of_finite fun p ↦ isClosed_cbfSuperlevelSet (hh p)

/-- Switching CBF-QP feedback controller $k_{\sigma(t)}(x)$ evaluating `cbfQPController` on the
barrier function `h (σ t)` active at time `t`. -/
noncomputable def switchingCBFQPController {m n_x n_u N_h : ℕ}
    (f : (Fin n_x → ℝ) → (Fin n_x → ℝ)) (G : (Fin n_x → ℝ) → Matrix (Fin n_x) (Fin n_u) ℝ)
    (H : (Fin n_x → ℝ) → Matrix (Fin n_u) (Fin n_u) ℝ) (cObj : (Fin n_x → ℝ) → (Fin n_u → ℝ))
    (A : Matrix (Fin m) (Fin n_u) ℝ) (c : Fin m → ℝ)
    (h : Fin N_h → (Fin n_x → ℝ) → ℝ) (κ : ℝ) (σ : ℝ → Fin N_h)
    (t : ℝ) (x : Fin n_x → ℝ) : Fin n_u → ℝ :=
  cbfQPController f G H cObj A c (h (σ t)) κ x

theorem switchingCBFQPController_def {m n_x n_u N_h : ℕ}
    (f : (Fin n_x → ℝ) → (Fin n_x → ℝ)) (G : (Fin n_x → ℝ) → Matrix (Fin n_x) (Fin n_u) ℝ)
    (H : (Fin n_x → ℝ) → Matrix (Fin n_u) (Fin n_u) ℝ) (cObj : (Fin n_x → ℝ) → (Fin n_u → ℝ))
    (A : Matrix (Fin m) (Fin n_u) ℝ) (c : Fin m → ℝ)
    (h : Fin N_h → (Fin n_x → ℝ) → ℝ) (κ : ℝ) (σ : ℝ → Fin N_h) :
    switchingCBFQPController f G H cObj A c h κ σ =
      fun t x ↦ cbfQPController f G H cObj A c (h (σ t)) κ x := rfl

@[simp, grind =]
theorem switchingCBFQPController_apply {m n_x n_u N_h : ℕ}
    (f : (Fin n_x → ℝ) → (Fin n_x → ℝ)) (G : (Fin n_x → ℝ) → Matrix (Fin n_x) (Fin n_u) ℝ)
    (H : (Fin n_x → ℝ) → Matrix (Fin n_u) (Fin n_u) ℝ) (cObj : (Fin n_x → ℝ) → (Fin n_u → ℝ))
    (A : Matrix (Fin m) (Fin n_u) ℝ) (c : Fin m → ℝ)
    (h : Fin N_h → (Fin n_x → ℝ) → ℝ) (κ : ℝ) (σ : ℝ → Fin N_h)
    (t : ℝ) (x : Fin n_x → ℝ) :
    switchingCBFQPController f G H cObj A c h κ σ t x =
      cbfQPController f G H cObj A c (h (σ t)) κ x := rfl

end UnionSafeSet

/-! ## 2. Piecewise-Constant Right-Continuous Switching Signals (`P1-1`) -/

section SwitchingSignals

/-- Positive times `t > 0` where a switching signal `σ : ℝ → Fin N_h` fails to be locally
constant on the left of `t` (i.e. every left neighborhood `(t - δ, t)` meets a value distinct from
`σ t`). -/
def jumpTimes {N_h : ℕ} (σ : ℝ → Fin N_h) : Set ℝ :=
  {t : ℝ | 0 < t ∧ ∀ δ > 0, ∃ s ∈ Ioo (t - δ) t, σ s ≠ σ t}

theorem jumpTimes_def {N_h : ℕ} (σ : ℝ → Fin N_h) :
    jumpTimes σ = {t : ℝ | 0 < t ∧ ∀ δ > 0, ∃ s ∈ Ioo (t - δ) t, σ s ≠ σ t} := rfl

@[grind =]
theorem mem_jumpTimes_iff {N_h : ℕ} {σ : ℝ → Fin N_h} {t : ℝ} :
    t ∈ jumpTimes σ ↔ 0 < t ∧ ∀ δ > 0, ∃ s ∈ Ioo (t - δ) t, σ s ≠ σ t := Iff.rfl

/-- Characterization of non-jump times: for `t > 0`, `t ∉ jumpTimes σ` iff `σ` takes the constant
value `σ t` on some left open interval `(t - δ, t)`. -/
theorem notMem_jumpTimes_iff_of_pos {N_h : ℕ} {σ : ℝ → Fin N_h} {t : ℝ} (ht : 0 < t) :
    t ∉ jumpTimes σ ↔ ∃ δ > 0, ∀ s ∈ Ioo (t - δ) t, σ s = σ t := by
  simp [mem_jumpTimes_iff, ht]

/-- Right-continuity of `σ : ℝ → Fin N_h` at `t` (`ContinuousWithinAt σ (Ici t) t`) is equivalent
to constancy on some half-open right interval `[t, t + δ)`. -/
theorem continuousWithinAt_Ici_iff_const_Ico {N_h : ℕ} {σ : ℝ → Fin N_h} {t : ℝ} :
    ContinuousWithinAt σ (Ici t) t ↔ ∃ δ > 0, ∀ s ∈ Ico t (t + δ), σ s = σ t := by
  rw [ContinuousWithinAt, nhds_discrete, tendsto_def]
  constructor
  · intro h
    have hmem : {s | σ s = σ t} ∈ 𝓝[Ici t] t := h {σ t} (mem_singleton _)
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.mp hmem
    refine ⟨δ, hδ, fun s hs ↦ ?_⟩
    refine hball ⟨?_, hs.1⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.1)]
    linarith [hs.2]
  · rintro ⟨δ, hδ, hmem⟩ U hU
    have hU' : σ t ∈ U := hU
    refine Metric.mem_nhdsWithin_iff.mpr ⟨δ, hδ, fun s ⟨hsball, hsge⟩ ↦ ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hsge)] at hsball
    change σ s ∈ U
    rwa [hmem s ⟨hsge, by linarith⟩]

/-- Right-continuous, piecewise-constant switching signals with finitely many switches on every
finite horizon `[0, T]` (`T > 0`): each half-open interval `[0, T)` admits a strictly increasing
partition `0 = t_0 < t_1 < ⋯ < t_{K+1} = T` on each subinterval `[t_k, t_{k+1})` of which `σ` is
constant. -/
def IsRightContinuousPiecewiseConstFiniteSwitches {N_h : ℕ} (σ : ℝ → Fin N_h) : Prop :=
  ∀ T > (0 : ℝ), ∃ (K : ℕ) (t : Fin (K + 2) → ℝ),
    t 0 = 0 ∧ t (Fin.last (K + 1)) = T ∧ StrictMono t ∧
      ∀ k : Fin (K + 1), ∀ s ∈ Ico (t k.castSucc) (t k.succ), σ s = σ (t k.castSucc)

theorem isRightContinuousPiecewiseConstFiniteSwitches_def {N_h : ℕ} (σ : ℝ → Fin N_h) :
    IsRightContinuousPiecewiseConstFiniteSwitches σ =
      (∀ T > (0 : ℝ), ∃ (K : ℕ) (t : Fin (K + 2) → ℝ),
        t 0 = 0 ∧ t (Fin.last (K + 1)) = T ∧ StrictMono t ∧
          ∀ k : Fin (K + 1), ∀ s ∈ Ico (t k.castSucc) (t k.succ), σ s = σ (t k.castSucc)) :=
  rfl

@[grind =]
theorem isRightContinuousPiecewiseConstFiniteSwitches_iff {N_h : ℕ} {σ : ℝ → Fin N_h} :
    IsRightContinuousPiecewiseConstFiniteSwitches σ ↔
      ∀ T > (0 : ℝ), ∃ (K : ℕ) (t : Fin (K + 2) → ℝ),
        t 0 = 0 ∧ t (Fin.last (K + 1)) = T ∧ StrictMono t ∧
          ∀ k : Fin (K + 1), ∀ s ∈ Ico (t k.castSucc) (t k.succ), σ s = σ (t k.castSucc) :=
  Iff.rfl

/-- Every constant switching signal satisfies
`IsRightContinuousPiecewiseConstFiniteSwitches`. -/
theorem isRightContinuousPiecewiseConstFiniteSwitches_const {N_h : ℕ} (p : Fin N_h) :
    IsRightContinuousPiecewiseConstFiniteSwitches (fun _ : ℝ ↦ p) := by
  intro T hT
  refine ⟨0, ![0, T], rfl, rfl, ?_, fun _ _ _ ↦ rfl⟩
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all

private lemma exists_mem_Ico_partition {K : ℕ} {t : Fin (K + 2) → ℝ} {T s : ℝ}
    (ht0 : t 0 = 0) (htlast : t (Fin.last (K + 1)) = T) (hs : s ∈ Ico 0 T) :
    ∃ k : Fin (K + 1), s ∈ Ico (t k.castSucc) (t k.succ) := by
  classical
  let S : Finset (Fin (K + 1)) := Finset.univ.filter fun k ↦ t k.castSucc ≤ s
  have h0_mem : (0 : Fin (K + 1)) ∈ S := by
    simp [S, Fin.castSucc_zero, ht0, hs.1]
  let k : Fin (K + 1) := S.max' ⟨0, h0_mem⟩
  have hk_mem : k ∈ S := S.max'_mem ⟨0, h0_mem⟩
  have hk_le : t k.castSucc ≤ s := (Finset.mem_filter.mp hk_mem).2
  refine ⟨k, hk_le, ?_⟩
  by_cases hlast : k = Fin.last K
  · rw [hlast, Fin.succ_last, htlast]
    exact hs.2
  · have hlt_K : k.val < K := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp k.isLt) fun heq ↦
      hlast (Fin.ext heq)
    let k' : Fin (K + 1) := ⟨k.val + 1, by omega⟩
    have hk_lt_k' : k < k' := Nat.lt_succ_self k.val
    have hk'_not : k' ∉ S := fun hk'_mem ↦
      not_le_of_gt hk_lt_k' (S.le_max' k' hk'_mem)
    have hsucc_eq : k.succ = k'.castSucc := Fin.ext rfl
    rw [hsucc_eq]
    by_contra hle
    push Not at hle
    exact hk'_not (Finset.mem_filter.mpr ⟨Finset.mem_univ k', hle⟩)

/-- Every signal satisfying `IsRightContinuousPiecewiseConstFiniteSwitches` is right-constant on
some `[t, t + δ)` at every `t ≥ 0`. -/
theorem IsRightContinuousPiecewiseConstFiniteSwitches.eventually_const_Ico {N_h : ℕ}
    {σ : ℝ → Fin N_h} (hσ : IsRightContinuousPiecewiseConstFiniteSwitches σ) {t : ℝ}
    (ht : 0 ≤ t) : ∃ δ > 0, ∀ s ∈ Ico t (t + δ), σ s = σ t := by
  obtain ⟨K, pts, h0, hlast, _, hconst⟩ := hσ (t + 1) (by linarith)
  obtain ⟨k, hk⟩ := exists_mem_Ico_partition h0 hlast ⟨ht, by linarith⟩
  refine ⟨pts k.succ - t, sub_pos.mpr hk.2, fun s hs ↦ ?_⟩
  have hs_mem : s ∈ Ico (pts k.castSucc) (pts k.succ) :=
    ⟨hk.1.trans hs.1, by linarith [hs.2]⟩
  rw [hconst k s hs_mem, hconst k t hk]

/-- Every signal satisfying `IsRightContinuousPiecewiseConstFiniteSwitches` is right-continuous
(`ContinuousWithinAt σ (Ici t) t`) at every `t ≥ 0`. -/
theorem IsRightContinuousPiecewiseConstFiniteSwitches.continuousWithinAt_Ici {N_h : ℕ}
    {σ : ℝ → Fin N_h} (hσ : IsRightContinuousPiecewiseConstFiniteSwitches σ) {t : ℝ}
    (ht : 0 ≤ t) : ContinuousWithinAt σ (Ici t) t :=
  continuousWithinAt_Ici_iff_const_Ico.mpr (hσ.eventually_const_Ico ht)

/-- Every signal satisfying `IsRightContinuousPiecewiseConstFiniteSwitches` has only finitely many
jump times in `(0, T]` for every `T > 0`. -/
theorem IsRightContinuousPiecewiseConstFiniteSwitches.finite_jumpTimes_Ioc {N_h : ℕ}
    {σ : ℝ → Fin N_h} (hσ : IsRightContinuousPiecewiseConstFiniteSwitches σ) {T : ℝ}
    (hT : 0 < T) : (jumpTimes σ ∩ Ioc 0 T).Finite := by
  obtain ⟨K, pts, h0, hlast, _, hconst⟩ := hσ (T + 1) (by linarith)
  refine (Set.finite_range pts).subset fun s hs ↦ ?_
  rcases hs with ⟨hs_jump, hs_pos, hs_le⟩
  obtain ⟨k, hk⟩ := exists_mem_Ico_partition h0 hlast ⟨hs_pos.le, by linarith⟩
  rcases eq_or_lt_of_le hk.1 with hleft | hlt
  · exact ⟨k.castSucc, hleft⟩
  · exfalso
    have hnot : s ∉ jumpTimes σ := by
      refine (notMem_jumpTimes_iff_of_pos hs_pos).mpr
        ⟨s - pts k.castSucc, sub_pos.mpr hlt, fun r hr ↦ ?_⟩
      have hr_mem : r ∈ Ico (pts k.castSucc) (pts k.succ) :=
        ⟨by linarith [hr.1], hr.2.le.trans_lt hk.2⟩
      rw [hconst k r hr_mem, hconst k s hk]
    exact hnot hs_jump

/-- Every signal satisfying `IsRightContinuousPiecewiseConstFiniteSwitches` has only finitely many
jump times in `(0, T)` for every `T > 0`. -/
theorem IsRightContinuousPiecewiseConstFiniteSwitches.finite_jumpTimes_Ioo {N_h : ℕ}
    {σ : ℝ → Fin N_h} (hσ : IsRightContinuousPiecewiseConstFiniteSwitches σ) {T : ℝ}
    (hT : 0 < T) : (jumpTimes σ ∩ Ioo 0 T).Finite :=
  (hσ.finite_jumpTimes_Ioc hT).subset (Set.inter_subset_inter_right _ Ioo_subset_Ioc_self)

private lemma eq_const_on_Ico_of_disjoint_jumpTimes {N_h : ℕ} {σ : ℝ → Fin N_h} {a b : ℝ}
    (ha : 0 ≤ a) (hab : a < b)
    (hrc : ∀ t ∈ Ico a b, ∃ δ > 0, ∀ s ∈ Ico t (t + δ), σ s = σ t)
    (hnj : ∀ t ∈ Ioo a b, t ∉ jumpTimes σ) :
    ∀ s ∈ Ico a b, σ s = σ a := by
  by_contra hne
  push Not at hne
  let E : Set ℝ := {s ∈ Ico a b | σ s ≠ σ a}
  have hE_ne : E.Nonempty := hne
  have hE_bdd : BddBelow E := ⟨a, fun _ hs ↦ hs.1.1⟩
  let c : ℝ := sInf E
  have hca : a ≤ c := le_csInf hE_ne fun _ hs ↦ hs.1.1
  have hcb : c < b := by
    obtain ⟨s₀, hs₀⟩ := hE_ne
    exact (csInf_le hE_bdd hs₀).trans_lt hs₀.1.2
  have hac : a < c := by
    obtain ⟨δ, hδ, hconst_a⟩ := hrc a ⟨le_rfl, hab⟩
    have hle : a + δ ≤ c := by
      refine le_csInf hE_ne fun s hs ↦ ?_
      by_contra hlt
      push Not at hlt
      exact hs.2 (hconst_a s ⟨hs.1.1, hlt⟩)
    linarith
  have hc_pos : 0 < c := ha.trans_lt hac
  have hc_nj : c ∉ jumpTimes σ := hnj c ⟨hac, hcb⟩
  obtain ⟨δ₂, hδ₂, hleft_c⟩ := (notMem_jumpTimes_iff_of_pos hc_pos).mp hc_nj
  let m : ℝ := max a (c - δ₂)
  have hm_lt : m < c := max_lt hac (by linarith)
  let s₁ : ℝ := (m + c) / 2
  have hs₁_gt_m : m < s₁ := by dsimp only [s₁]; linarith
  have hs₁_lt_c : s₁ < c := by dsimp only [s₁]; linarith
  have hs₁_Ioo : s₁ ∈ Ioo (c - δ₂) c :=
    ⟨(le_max_right a (c - δ₂)).trans_lt hs₁_gt_m, hs₁_lt_c⟩
  have hs₁_Ico : s₁ ∈ Ico a b :=
    ⟨(le_max_left a (c - δ₂)).trans hs₁_gt_m.le, hs₁_lt_c.trans hcb⟩
  have hs₁_notE : s₁ ∉ E := fun hmem ↦ not_le_of_gt hs₁_lt_c (csInf_le hE_bdd hmem)
  have hσ_s₁_a : σ s₁ = σ a := by
    by_contra hneq
    exact hs₁_notE ⟨hs₁_Ico, hneq⟩
  have hσ_ca : σ c = σ a := (hleft_c s₁ hs₁_Ioo).symm.trans hσ_s₁_a
  obtain ⟨δ₁, hδ₁, hright_c⟩ := hrc c ⟨hac.le, hcb⟩
  have hle_c : c + δ₁ ≤ c := by
    refine le_csInf hE_ne fun s hs ↦ ?_
    by_contra hlt
    push Not at hlt
    have hs_Ico : s ∈ Ico c (c + δ₁) := ⟨csInf_le hE_bdd hs, hlt⟩
    exact hs.2 ((hright_c s hs_Ico).trans hσ_ca)
  linarith

/-- **Bridge lemma for P1-1 (`jumpTimes` characterization)**: any signal `σ : ℝ → Fin N_h` that is
right-continuous on `[0, ∞)` and has only finitely many jump times in `(0, T)` for every `T > 0`
satisfies `IsRightContinuousPiecewiseConstFiniteSwitches σ`. -/
theorem isRightContinuousPiecewiseConstFiniteSwitches_of_finite_jumpSet {N_h : ℕ}
    {σ : ℝ → Fin N_h} (hrc : ∀ t ≥ (0 : ℝ), ContinuousWithinAt σ (Ici t) t)
    (hfin : ∀ T > (0 : ℝ), (jumpTimes σ ∩ Ioo 0 T).Finite) :
    IsRightContinuousPiecewiseConstFiniteSwitches σ := by
  intro T hT
  let S : Finset ℝ := (hfin T hT).toFinset
  let K : ℕ := S.card
  let e : Fin K ↪o ℝ := S.orderEmbOfFin rfl
  have he_mem : ∀ j : Fin K, e j ∈ jumpTimes σ ∩ Ioo 0 T := fun j ↦ by
    have hj : e j ∈ S := S.orderEmbOfFin_mem rfl j
    simpa [S] using hj
  let pts : Fin (K + 2) → ℝ := fun i ↦
    if h0 : i.val = 0 then 0
    else if hlast : i.val = K + 1 then T
    else e ⟨i.val - 1, by omega⟩
  have hpts0 : pts 0 = 0 := by simp [pts]
  have hptslast : pts (Fin.last (K + 1)) = T := by simp [pts]
  have hptsmono : StrictMono pts := by
    intro i j hij
    have hij_val : i.val < j.val := hij
    have hi_le : i.val ≤ K + 1 := Nat.lt_succ_iff.mp i.isLt
    have hj_le : j.val ≤ K + 1 := Nat.lt_succ_iff.mp j.isLt
    by_cases hi0 : i.val = 0
    · have hj0 : j.val ≠ 0 := by omega
      simp only [pts, hi0, ↓reduceDIte, hj0]
      by_cases hjlast : j.val = K + 1
      · simp [hjlast, hT]
      · simp only [hjlast, ↓reduceDIte]
        exact (he_mem ⟨j.val - 1, by omega⟩).2.1
    · have hj0 : j.val ≠ 0 := by omega
      have hilast : i.val ≠ K + 1 := by omega
      simp only [pts, hi0, ↓reduceDIte, hilast, hj0]
      by_cases hjlast : j.val = K + 1
      · simp only [hjlast, ↓reduceDIte]
        exact (he_mem ⟨i.val - 1, by omega⟩).2.2
      · simp only [hjlast, ↓reduceDIte]
        exact e.strictMono (by simp only [Fin.mk_lt_mk]; omega)
  refine ⟨K, pts, hpts0, hptslast, hptsmono, fun k s hs ↦ ?_⟩
  have hk_nonneg : 0 ≤ pts k.castSucc := hpts0 ▸ hptsmono.monotone (Fin.zero_le k.castSucc)
  have hk_lt : pts k.castSucc < pts k.succ := hptsmono k.castSucc_lt_succ
  have hrc_Ico : ∀ r ∈ Ico (pts k.castSucc) (pts k.succ),
      ∃ δ > 0, ∀ q ∈ Ico r (r + δ), σ q = σ r := fun r hr ↦
    continuousWithinAt_Ici_iff_const_Ico.mp (hrc r (hk_nonneg.trans hr.1))
  have hnj : ∀ r ∈ Ioo (pts k.castSucc) (pts k.succ), r ∉ jumpTimes σ := by
    intro r hr hr_jump
    have hr_Ioo : r ∈ Ioo 0 T :=
      ⟨hk_nonneg.trans_lt hr.1,
        hr.2.trans_le (hptslast ▸ hptsmono.monotone (Fin.le_last k.succ))⟩
    have hr_S : r ∈ (S : Set ℝ) := by
      simpa [S] using ⟨hr_jump, hr_Ioo⟩
    have hr_range : r ∈ Set.range e := by
      rwa [Finset.range_orderEmbOfFin]
    obtain ⟨m, hm⟩ := hr_range
    let mIdx : Fin (K + 2) := ⟨m.val + 1, by omega⟩
    have hm_eq : pts mIdx = r := by
      have hm0 : mIdx.val ≠ 0 := by dsimp only [mIdx]; omega
      have hmlast : mIdx.val ≠ K + 1 := by dsimp only [mIdx]; omega
      dsimp only [pts]
      rw [dite_eq_right hm0, dite_eq_right hmlast]
      exact hm
    have hm_gt : k.castSucc < mIdx := hptsmono.lt_iff_lt.mp (hm_eq ▸ hr.1)
    have hm_lt : mIdx < k.succ := hptsmono.lt_iff_lt.mp (hm_eq ▸ hr.2)
    change k.val < m.val + 1 at hm_gt
    change m.val + 1 < k.val + 1 at hm_lt
    omega
  exact eq_const_on_Ico_of_disjoint_jumpTimes hk_nonneg hk_lt hrc_Ico hnj s hs

/-- Variant of `isRightContinuousPiecewiseConstFiniteSwitches_of_finite_jumpSet` taking
right-constancy `∃ δ > 0, ∀ s ∈ Ico t (t + δ), σ s = σ t` directly. -/
theorem isRightContinuousPiecewiseConstFiniteSwitches_of_const_Ico_finite_jumpSet {N_h : ℕ}
    {σ : ℝ → Fin N_h}
    (hrc : ∀ t ≥ (0 : ℝ), ∃ δ > 0, ∀ s ∈ Ico t (t + δ), σ s = σ t)
    (hfin : ∀ T > (0 : ℝ), (jumpTimes σ ∩ Ioo 0 T).Finite) :
    IsRightContinuousPiecewiseConstFiniteSwitches σ :=
  isRightContinuousPiecewiseConstFiniteSwitches_of_finite_jumpSet
    (fun _ ht ↦ continuousWithinAt_Ici_iff_const_Ico.mpr (hrc _ ht)) hfin

/-- Exact characterization of `IsRightContinuousPiecewiseConstFiniteSwitches` in terms of
right-continuity on `[0, ∞)` and finiteness of `jumpTimes σ ∩ Ioo 0 T` for every `T > 0`. -/
theorem isRightContinuousPiecewiseConstFiniteSwitches_iff_jumpSet
    {N_h : ℕ} {σ : ℝ → Fin N_h} :
    IsRightContinuousPiecewiseConstFiniteSwitches σ ↔
      (∀ t ≥ (0 : ℝ), ContinuousWithinAt σ (Ici t) t) ∧
        (∀ T > (0 : ℝ), (jumpTimes σ ∩ Ioo 0 T).Finite) :=
  ⟨fun hσ ↦ ⟨fun _ ht ↦ hσ.continuousWithinAt_Ici ht, fun _ hT ↦ hσ.finite_jumpTimes_Ioo hT⟩,
    fun ⟨hrc, hfin⟩ ↦ isRightContinuousPiecewiseConstFiniteSwitches_of_finite_jumpSet hrc hfin⟩

/-- Any single-switch step signal `fun t ↦ if t < t₀ then p₀ else p₁` satisfies
`IsRightContinuousPiecewiseConstFiniteSwitches`. -/
theorem isRightContinuousPiecewiseConstFiniteSwitches_ite_lt {N_h : ℕ} (t₀ : ℝ)
    (p₀ p₁ : Fin N_h) :
    IsRightContinuousPiecewiseConstFiniteSwitches (fun t ↦ if t < t₀ then p₀ else p₁) := by
  refine isRightContinuousPiecewiseConstFiniteSwitches_of_const_Ico_finite_jumpSet ?_ ?_
  · intro t _
    by_cases ht : t < t₀
    · refine ⟨t₀ - t, sub_pos.mpr ht, fun s hs ↦ ?_⟩
      have hs_lt : s < t₀ := by linarith [hs.2]
      simp [ht, hs_lt]
    · refine ⟨1, one_pos, fun s hs ↦ ?_⟩
      have hs_ge : ¬ s < t₀ := not_lt.mpr ((not_lt.mp ht).trans hs.1)
      simp [ht, hs_ge]
  · intro T _
    refine (Set.finite_singleton t₀).subset fun s hs ↦ ?_
    rcases hs with ⟨⟨hs_pos, hs_jump⟩, _⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · obtain ⟨r, hr, hrne⟩ := hs_jump (s / 2) (half_pos hs_pos)
      have hr_lt : r < t₀ := hr.2.trans hlt
      simp [hlt, hr_lt] at hrne
    · obtain ⟨r, hr, hrne⟩ := hs_jump (s - t₀) (sub_pos.mpr hgt)
      have hr_ge : ¬ r < t₀ := not_lt.mpr (by linarith [hr.1])
      have hs_ge : ¬ s < t₀ := not_lt.mpr hgt.le
      simp [hs_ge, hr_ge] at hrne

end SwitchingSignals

/-! ## 3. Active Slater Safety Conditions (`P1-2`) and Forward Invariance -/

section ForwardInvariance

/-- **Condition P1-2**: along a trajectory `x` and switching signal `σ`, at every `t ≥ 0` the
selected barrier satisfies $h_{\sigma(t)}(x(t)) \ge 0$ and Slater's strict CBF feasibility
condition holds in the interior of `polyhedralControlSet A c`. -/
def SatisfiesP1ActiveSafety {m n_x n_u N_h : ℕ}
    (f : (Fin n_x → ℝ) → (Fin n_x → ℝ)) (G : (Fin n_x → ℝ) → Matrix (Fin n_x) (Fin n_u) ℝ)
    (A : Matrix (Fin m) (Fin n_u) ℝ) (c : Fin m → ℝ)
    (h : Fin N_h → (Fin n_x → ℝ) → ℝ) (κ : ℝ) (σ : ℝ → Fin N_h)
    (x : ℝ → Fin n_x → ℝ) : Prop :=
  ∀ t ≥ (0 : ℝ), 0 ≤ h (σ t) (x t) ∧
    ∃ u ∈ interior (polyhedralControlSet A c),
      -κ * h (σ t) (x t) <
        lieDerivDrift f (h (σ t)) (x t) + lieDerivControl G (h (σ t)) (x t) ⬝ᵥ u

theorem satisfiesP1ActiveSafety_def {m n_x n_u N_h : ℕ}
    (f : (Fin n_x → ℝ) → (Fin n_x → ℝ)) (G : (Fin n_x → ℝ) → Matrix (Fin n_x) (Fin n_u) ℝ)
    (A : Matrix (Fin m) (Fin n_u) ℝ) (c : Fin m → ℝ)
    (h : Fin N_h → (Fin n_x → ℝ) → ℝ) (κ : ℝ) (σ : ℝ → Fin N_h)
    (x : ℝ → Fin n_x → ℝ) :
    SatisfiesP1ActiveSafety f G A c h κ σ x =
      (∀ t ≥ (0 : ℝ), 0 ≤ h (σ t) (x t) ∧
        ∃ u ∈ interior (polyhedralControlSet A c),
          -κ * h (σ t) (x t) <
            lieDerivDrift f (h (σ t)) (x t) + lieDerivControl G (h (σ t)) (x t) ⬝ᵥ u) :=
  rfl

@[grind =]
theorem satisfiesP1ActiveSafety_iff {m n_x n_u N_h : ℕ}
    {f : (Fin n_x → ℝ) → (Fin n_x → ℝ)} {G : (Fin n_x → ℝ) → Matrix (Fin n_x) (Fin n_u) ℝ}
    {A : Matrix (Fin m) (Fin n_u) ℝ} {c : Fin m → ℝ}
    {h : Fin N_h → (Fin n_x → ℝ) → ℝ} {κ : ℝ} {σ : ℝ → Fin N_h}
    {x : ℝ → Fin n_x → ℝ} :
    SatisfiesP1ActiveSafety f G A c h κ σ x ↔
      ∀ t ≥ (0 : ℝ), 0 ≤ h (σ t) (x t) ∧
        ∃ u ∈ interior (polyhedralControlSet A c),
          -κ * h (σ t) (x t) <
            lieDerivDrift f (h (σ t)) (x t) + lieDerivControl G (h (σ t)) (x t) ⬝ᵥ u :=
  Iff.rfl

/-- Literal `SatisfiesP1ActiveSafety` directly implies membership in `unionSafeSet h` for all
`t ≥ 0`. -/
theorem SatisfiesP1ActiveSafety.mem_unionSafeSet {m n_x n_u N_h : ℕ}
    {f : (Fin n_x → ℝ) → (Fin n_x → ℝ)} {G : (Fin n_x → ℝ) → Matrix (Fin n_x) (Fin n_u) ℝ}
    {A : Matrix (Fin m) (Fin n_u) ℝ} {c : Fin m → ℝ}
    {h : Fin N_h → (Fin n_x → ℝ) → ℝ} {κ : ℝ} {σ : ℝ → Fin N_h}
    {x : ℝ → Fin n_x → ℝ} (hp12 : SatisfiesP1ActiveSafety f G A c h κ σ x) {t : ℝ}
    (ht : 0 ≤ t) : x t ∈ unionSafeSet h :=
  mem_unionSafeSet_iff.mpr ⟨σ t, (hp12 t ht).1⟩

/-- Non-tautological counterpart of `P1-2`: `0 ≤ h (σ t) (x t)` is required only at `t = 0` and
at switching instants `t ∈ jumpTimes σ`, while strict Slater feasibility for `h (σ t)` holds for
all `t ≥ 0`. -/
def SatisfiesP1AtSwitches {m n_x n_u N_h : ℕ}
    (f : (Fin n_x → ℝ) → (Fin n_x → ℝ)) (G : (Fin n_x → ℝ) → Matrix (Fin n_x) (Fin n_u) ℝ)
    (A : Matrix (Fin m) (Fin n_u) ℝ) (c : Fin m → ℝ)
    (h : Fin N_h → (Fin n_x → ℝ) → ℝ) (κ : ℝ) (σ : ℝ → Fin N_h)
    (x : ℝ → Fin n_x → ℝ) : Prop :=
  0 ≤ h (σ 0) (x 0) ∧
    (∀ t ∈ jumpTimes σ, 0 ≤ h (σ t) (x t)) ∧
    ∀ t ≥ (0 : ℝ), ∃ u ∈ interior (polyhedralControlSet A c),
      -κ * h (σ t) (x t) <
        lieDerivDrift f (h (σ t)) (x t) + lieDerivControl G (h (σ t)) (x t) ⬝ᵥ u

theorem satisfiesP1AtSwitches_def {m n_x n_u N_h : ℕ}
    (f : (Fin n_x → ℝ) → (Fin n_x → ℝ)) (G : (Fin n_x → ℝ) → Matrix (Fin n_x) (Fin n_u) ℝ)
    (A : Matrix (Fin m) (Fin n_u) ℝ) (c : Fin m → ℝ)
    (h : Fin N_h → (Fin n_x → ℝ) → ℝ) (κ : ℝ) (σ : ℝ → Fin N_h)
    (x : ℝ → Fin n_x → ℝ) :
    SatisfiesP1AtSwitches f G A c h κ σ x =
      (0 ≤ h (σ 0) (x 0) ∧
        (∀ t ∈ jumpTimes σ, 0 ≤ h (σ t) (x t)) ∧
        ∀ t ≥ (0 : ℝ), ∃ u ∈ interior (polyhedralControlSet A c),
          -κ * h (σ t) (x t) <
            lieDerivDrift f (h (σ t)) (x t) + lieDerivControl G (h (σ t)) (x t) ⬝ᵥ u) :=
  rfl

@[grind =]
theorem satisfiesP1AtSwitches_iff {m n_x n_u N_h : ℕ}
    {f : (Fin n_x → ℝ) → (Fin n_x → ℝ)} {G : (Fin n_x → ℝ) → Matrix (Fin n_x) (Fin n_u) ℝ}
    {A : Matrix (Fin m) (Fin n_u) ℝ} {c : Fin m → ℝ}
    {h : Fin N_h → (Fin n_x → ℝ) → ℝ} {κ : ℝ} {σ : ℝ → Fin N_h}
    {x : ℝ → Fin n_x → ℝ} :
    SatisfiesP1AtSwitches f G A c h κ σ x ↔
      0 ≤ h (σ 0) (x 0) ∧
        (∀ t ∈ jumpTimes σ, 0 ≤ h (σ t) (x t)) ∧
        ∀ t ≥ (0 : ℝ), ∃ u ∈ interior (polyhedralControlSet A c),
          -κ * h (σ t) (x t) <
            lieDerivDrift f (h (σ t)) (x t) + lieDerivControl G (h (σ t)) (x t) ⬝ᵥ u :=
  Iff.rfl

/-- Full `SatisfiesP1ActiveSafety` implies `SatisfiesP1AtSwitches`. -/
theorem SatisfiesP1ActiveSafety.at_switches {m n_x n_u N_h : ℕ}
    {f : (Fin n_x → ℝ) → (Fin n_x → ℝ)} {G : (Fin n_x → ℝ) → Matrix (Fin n_x) (Fin n_u) ℝ}
    {A : Matrix (Fin m) (Fin n_u) ℝ} {c : Fin m → ℝ}
    {h : Fin N_h → (Fin n_x → ℝ) → ℝ} {κ : ℝ} {σ : ℝ → Fin N_h}
    {x : ℝ → Fin n_x → ℝ} (hp12 : SatisfiesP1ActiveSafety f G A c h κ σ x) :
    SatisfiesP1AtSwitches f G A c h κ σ x :=
  ⟨(hp12 0 le_rfl).1, fun t ht ↦ (hp12 t ht.1.le).1, fun t ht ↦ (hp12 t ht).2⟩

/-- `SatisfiesP1AtSwitches` implies initial membership `x 0 ∈ unionSafeSet h`. -/
theorem SatisfiesP1AtSwitches.mem_unionSafeSet_zero {m n_x n_u N_h : ℕ}
    {f : (Fin n_x → ℝ) → (Fin n_x → ℝ)} {G : (Fin n_x → ℝ) → Matrix (Fin n_x) (Fin n_u) ℝ}
    {A : Matrix (Fin m) (Fin n_u) ℝ} {c : Fin m → ℝ}
    {h : Fin N_h → (Fin n_x → ℝ) → ℝ} {κ : ℝ} {σ : ℝ → Fin N_h}
    {x : ℝ → Fin n_x → ℝ} (hp12 : SatisfiesP1AtSwitches f G A c h κ σ x) :
    x 0 ∈ unionSafeSet h :=
  mem_unionSafeSet_iff.mpr ⟨σ 0, hp12.1⟩

/-- Switched closed-loop trajectory predicate for the control-affine system under
`switchingCBFQPController`: `x` is continuous on `[0, ∞)` and satisfies
$\dot{x}(t) = f(x(t)) + G(x(t)) k_{\sigma(t)}(x(t))$ at every `t > 0` outside `jumpTimes σ`. -/
def IsSwitchedClosedLoopSol {m n_x n_u N_h : ℕ}
    (f : (Fin n_x → ℝ) → (Fin n_x → ℝ)) (G : (Fin n_x → ℝ) → Matrix (Fin n_x) (Fin n_u) ℝ)
    (H : (Fin n_x → ℝ) → Matrix (Fin n_u) (Fin n_u) ℝ) (cObj : (Fin n_x → ℝ) → (Fin n_u → ℝ))
    (A : Matrix (Fin m) (Fin n_u) ℝ) (c : Fin m → ℝ)
    (h : Fin N_h → (Fin n_x → ℝ) → ℝ) (κ : ℝ) (σ : ℝ → Fin N_h)
    (x : ℝ → Fin n_x → ℝ) : Prop :=
  ContinuousOn x (Ici 0) ∧
    ∀ t > (0 : ℝ), t ∉ jumpTimes σ →
      HasDerivAt x
        (controlAffineRHS f G (x t) (switchingCBFQPController f G H cObj A c h κ σ t (x t))) t

theorem isSwitchedClosedLoopSol_def {m n_x n_u N_h : ℕ}
    (f : (Fin n_x → ℝ) → (Fin n_x → ℝ)) (G : (Fin n_x → ℝ) → Matrix (Fin n_x) (Fin n_u) ℝ)
    (H : (Fin n_x → ℝ) → Matrix (Fin n_u) (Fin n_u) ℝ) (cObj : (Fin n_x → ℝ) → (Fin n_u → ℝ))
    (A : Matrix (Fin m) (Fin n_u) ℝ) (c : Fin m → ℝ)
    (h : Fin N_h → (Fin n_x → ℝ) → ℝ) (κ : ℝ) (σ : ℝ → Fin N_h)
    (x : ℝ → Fin n_x → ℝ) :
    IsSwitchedClosedLoopSol f G H cObj A c h κ σ x =
      (ContinuousOn x (Ici 0) ∧
        ∀ t > (0 : ℝ), t ∉ jumpTimes σ →
          HasDerivAt x
            (controlAffineRHS f G (x t)
              (switchingCBFQPController f G H cObj A c h κ σ t (x t))) t) :=
  rfl

@[grind =]
theorem isSwitchedClosedLoopSol_iff {m n_x n_u N_h : ℕ}
    {f : (Fin n_x → ℝ) → (Fin n_x → ℝ)} {G : (Fin n_x → ℝ) → Matrix (Fin n_x) (Fin n_u) ℝ}
    {H : (Fin n_x → ℝ) → Matrix (Fin n_u) (Fin n_u) ℝ} {cObj : (Fin n_x → ℝ) → (Fin n_u → ℝ)}
    {A : Matrix (Fin m) (Fin n_u) ℝ} {c : Fin m → ℝ}
    {h : Fin N_h → (Fin n_x → ℝ) → ℝ} {κ : ℝ} {σ : ℝ → Fin N_h}
    {x : ℝ → Fin n_x → ℝ} :
    IsSwitchedClosedLoopSol f G H cObj A c h κ σ x ↔
      ContinuousOn x (Ici 0) ∧
        ∀ t > (0 : ℝ), t ∉ jumpTimes σ →
          HasDerivAt x
            (controlAffineRHS f G (x t)
              (switchingCBFQPController f G H cObj A c h κ σ t (x t))) t :=
  Iff.rfl

/-- Continuity projection from `IsSwitchedClosedLoopSol`. -/
theorem IsSwitchedClosedLoopSol.continuousOn {m n_x n_u N_h : ℕ}
    {f : (Fin n_x → ℝ) → (Fin n_x → ℝ)} {G : (Fin n_x → ℝ) → Matrix (Fin n_x) (Fin n_u) ℝ}
    {H : (Fin n_x → ℝ) → Matrix (Fin n_u) (Fin n_u) ℝ} {cObj : (Fin n_x → ℝ) → (Fin n_u → ℝ)}
    {A : Matrix (Fin m) (Fin n_u) ℝ} {c : Fin m → ℝ}
    {h : Fin N_h → (Fin n_x → ℝ) → ℝ} {κ : ℝ} {σ : ℝ → Fin N_h}
    {x : ℝ → Fin n_x → ℝ} (hx : IsSwitchedClosedLoopSol f G H cObj A c h κ σ x) :
    ContinuousOn x (Ici 0) := hx.1

/-- Derivative projection from `IsSwitchedClosedLoopSol` away from `jumpTimes σ`. -/
theorem IsSwitchedClosedLoopSol.hasDerivAt_of_notMem_jumpTimes {m n_x n_u N_h : ℕ}
    {f : (Fin n_x → ℝ) → (Fin n_x → ℝ)} {G : (Fin n_x → ℝ) → Matrix (Fin n_x) (Fin n_u) ℝ}
    {H : (Fin n_x → ℝ) → Matrix (Fin n_u) (Fin n_u) ℝ} {cObj : (Fin n_x → ℝ) → (Fin n_u → ℝ)}
    {A : Matrix (Fin m) (Fin n_u) ℝ} {c : Fin m → ℝ}
    {h : Fin N_h → (Fin n_x → ℝ) → ℝ} {κ : ℝ} {σ : ℝ → Fin N_h}
    {x : ℝ → Fin n_x → ℝ} (hx : IsSwitchedClosedLoopSol f G H cObj A c h κ σ x)
    {t : ℝ} (ht : 0 < t) (hnt : t ∉ jumpTimes σ) :
    HasDerivAt x
      (controlAffineRHS f G (x t) (switchingCBFQPController f G H cObj A c h κ σ t (x t))) t :=
  hx.2 t ht hnt

/-- On any interval `[a, b)` with `0 ≤ a` where `σ` is constant equal to `σ a`, a switched
closed-loop trajectory solves the single-mode closed-loop ODE for `h (σ a)` on `(a, b)`. -/
theorem IsSwitchedClosedLoopSol.hasDerivAt_on_const_Ico {m n_x n_u N_h : ℕ}
    {f : (Fin n_x → ℝ) → (Fin n_x → ℝ)} {G : (Fin n_x → ℝ) → Matrix (Fin n_x) (Fin n_u) ℝ}
    {H : (Fin n_x → ℝ) → Matrix (Fin n_u) (Fin n_u) ℝ} {cObj : (Fin n_x → ℝ) → (Fin n_u → ℝ)}
    {A : Matrix (Fin m) (Fin n_u) ℝ} {c : Fin m → ℝ}
    {h : Fin N_h → (Fin n_x → ℝ) → ℝ} {κ : ℝ} {σ : ℝ → Fin N_h}
    {x : ℝ → Fin n_x → ℝ} (hx : IsSwitchedClosedLoopSol f G H cObj A c h κ σ x)
    {a b : ℝ} (ha : 0 ≤ a) (hconst : ∀ s ∈ Ico a b, σ s = σ a) {t : ℝ} (ht : t ∈ Ioo a b) :
    HasDerivAt x
      (controlAffineRHS f G (x t) (cbfQPController f G H cObj A c (h (σ a)) κ (x t))) t := by
  have ht_pos : 0 < t := ha.trans_lt ht.1
  have ht_eq : σ t = σ a := hconst t ⟨ht.1.le, ht.2⟩
  have hnt : t ∉ jumpTimes σ := by
    refine (notMem_jumpTimes_iff_of_pos ht_pos).mpr ⟨t - a, sub_pos.mpr ht.1, fun r hr ↦ ?_⟩
    have hr_mem : r ∈ Ico a b := ⟨by linarith [hr.1], hr.2.trans ht.2⟩
    rw [hconst r hr_mem, ht_eq]
  simpa only [switchingCBFQPController_apply, ht_eq] using
    hx.hasDerivAt_of_notMem_jumpTimes ht_pos hnt

/-- For a polyhedron `polyhedralControlSet A c` whose rows `A i` are all nonzero, interior points
are characterized by strict rowwise inequalities `(A *ᵥ u) i < c i`. -/
theorem mem_interior_polyhedralControlSet_iff {m n_u : ℕ} {A : Matrix (Fin m) (Fin n_u) ℝ}
    {c : Fin m → ℝ} {u : Fin n_u → ℝ} (hA : ∀ i, A i ≠ 0) :
    u ∈ interior (polyhedralControlSet A c) ↔ ∀ i, (A *ᵥ u) i < c i := by
  refine ⟨fun hu i ↦ ?_, strict_mem_interior_polyhedralControlSet⟩
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hu)
  have hrow : ∃ j : Fin n_u, A i j ≠ 0 := by
    by_contra hzero
    push Not at hzero
    exact hA i (funext hzero)
  obtain ⟨j, hj⟩ := hrow
  let s : ℝ := if 0 < A i j then r / 2 else -(r / 2)
  let v : Fin n_u → ℝ := Function.update u j (u j + s)
  have hdist : dist v u < r := by
    rw [dist_pi_lt_iff hr]
    intro k
    by_cases hkj : k = j
    · subst hkj
      simp only [v, Function.update_self, Real.dist_eq, add_sub_cancel_left]
      dsimp only [s]
      split_ifs <;> simp [abs_of_pos (half_pos hr), hr]
    · simp [v, Function.update_of_ne hkj, hr]
  have hv_mem : (A *ᵥ v) i ≤ c i := (mem_polyhedralControlSet_iff.mp (hball hdist)) i
  have hdiff : (A *ᵥ v) i - (A *ᵥ u) i = A i j * s := by
    simp only [Matrix.mulVec, dotProduct]
    rw [← Finset.sum_sub_distrib]
    have hterm : ∀ k : Fin n_u, A i k * v k - A i k * u k =
        if k = j then A i j * s else 0 := by
      intro k
      by_cases hkj : k = j
      · subst hkj; simp [v]; ring
      · simp [v, hkj]
    simp_rw [hterm]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hpos : 0 < A i j * s := by
    by_cases hsign : 0 < A i j
    · simp only [s, hsign, ↓reduceIte]
      exact mul_pos hsign (half_pos hr)
    · have hneg : A i j < 0 := lt_of_le_of_ne (not_lt.mp hsign) hj
      simp only [s, hsign, ↓reduceIte]
      nlinarith [half_pos hr]
  linarith

/-- Spatial continuity of `cbfQPController` from `u ∈ interior (polyhedralControlSet A c)` when
every row `A i` is nonzero. -/
theorem continuousAt_cbfQPController_of_interior_slater {m n_x n_u : ℕ}
    {f : (Fin n_x → ℝ) → (Fin n_x → ℝ)} {G : (Fin n_x → ℝ) → Matrix (Fin n_x) (Fin n_u) ℝ}
    {H : (Fin n_x → ℝ) → Matrix (Fin n_u) (Fin n_u) ℝ} {cObj : (Fin n_x → ℝ) → (Fin n_u → ℝ)}
    {A : Matrix (Fin m) (Fin n_u) ℝ} {c : Fin m → ℝ} {h : (Fin n_x → ℝ) → ℝ} {κ : ℝ}
    {x₀ : Fin n_x → ℝ} (hU : IsCompact (polyhedralControlSet A c)) (hA : ∀ i, A i ≠ 0)
    (hf : ContinuousAt f x₀) (hG : ContinuousAt G x₀)
    (hH : ContinuousAt H x₀) (hH_pos : ∀ᶠ x in 𝓝 x₀, (H x).PosDef)
    (hcObj : ContinuousAt cObj x₀) (hh : ContDiff ℝ 1 h)
    (hslater : ∃ u ∈ interior (polyhedralControlSet A c),
      -κ * h x₀ < lieDerivDrift f h x₀ + lieDerivControl G h x₀ ⬝ᵥ u) :
    ContinuousAt (cbfQPController f G H cObj A c h κ) x₀ := by
  obtain ⟨u, hu_int, hstrict⟩ := hslater
  exact continuousAt_cbfQPController_of_slater hU hf hG hH hH_pos hcObj hh
    ⟨u, (mem_interior_polyhedralControlSet_iff hA).mp hu_int, hstrict⟩

/-- Under `P1-1` and `P1-2` (at switches or everywhere), the switched closed-loop feedback signal
`s ↦ switchingCBFQPController f G H cObj A c h κ σ s (x s)` is right-continuous on `[0, ∞)`. -/
theorem continuousWithinAt_switchingCBFQPController_of_p1 {m n_x n_u N_h : ℕ}
    {f : (Fin n_x → ℝ) → (Fin n_x → ℝ)} {G : (Fin n_x → ℝ) → Matrix (Fin n_x) (Fin n_u) ℝ}
    {H : (Fin n_x → ℝ) → Matrix (Fin n_u) (Fin n_u) ℝ} {cObj : (Fin n_x → ℝ) → (Fin n_u → ℝ)}
    {A : Matrix (Fin m) (Fin n_u) ℝ} {c : Fin m → ℝ}
    {h : Fin N_h → (Fin n_x → ℝ) → ℝ} {κ : ℝ} {σ : ℝ → Fin N_h}
    {x : ℝ → Fin n_x → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hU : IsCompact (polyhedralControlSet A c)) (hA : ∀ i, A i ≠ 0)
    (hf : ContinuousAt f (x t)) (hG : ContinuousAt G (x t))
    (hH : ContinuousAt H (x t)) (hH_pos : ∀ᶠ y in 𝓝 (x t), (H y).PosDef)
    (hcObj : ContinuousAt cObj (x t)) (hh : ContDiff ℝ 1 (h (σ t)))
    (hx : ContinuousOn x (Ici 0)) (hp11 : IsRightContinuousPiecewiseConstFiniteSwitches σ)
    (hp12 : SatisfiesP1AtSwitches f G A c h κ σ x) :
    ContinuousWithinAt (fun s ↦ switchingCBFQPController f G H cObj A c h κ σ s (x s))
      (Ici t) t := by
  have hk_cont : ContinuousAt (cbfQPController f G H cObj A c (h (σ t)) κ) (x t) :=
    continuousAt_cbfQPController_of_interior_slater hU hA hf hG hH hH_pos hcObj hh
      (hp12.2.2 t ht)
  have hx_right : ContinuousWithinAt x (Ici t) t :=
    (hx t ht).mono (Ici_subset_Ici.mpr ht)
  have hfixed : ContinuousWithinAt
      (fun s ↦ cbfQPController f G H cObj A c (h (σ t)) κ (x s)) (Ici t) t :=
    hk_cont.continuousWithinAt.comp hx_right (mapsTo_univ _ _)
  obtain ⟨δ, hδ, hconst⟩ := hp11.eventually_const_Ico ht
  refine hfixed.congr_of_eventuallyEq ?_ (by simp)
  rw [Filter.EventuallyEq, eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
  refine ⟨δ, hδ, fun s hsdist hsge ↦ ?_⟩
  have hs_mem : s ∈ Ico t (t + δ) := by
    refine ⟨hsge, ?_⟩
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hsge)] at hsdist
    linarith
  simp [switchingCBFQPController_apply, hconst s hs_mem]

/-- Away from `jumpTimes σ` (`t > 0`, `t ∉ jumpTimes σ`), the switched closed-loop feedback signal
`s ↦ switchingCBFQPController f G H cObj A c h κ σ s (x s)` is continuous at `t`. -/
theorem continuousAt_switchingCBFQPController_of_notMem_jumpTimes {m n_x n_u N_h : ℕ}
    {f : (Fin n_x → ℝ) → (Fin n_x → ℝ)} {G : (Fin n_x → ℝ) → Matrix (Fin n_x) (Fin n_u) ℝ}
    {H : (Fin n_x → ℝ) → Matrix (Fin n_u) (Fin n_u) ℝ} {cObj : (Fin n_x → ℝ) → (Fin n_u → ℝ)}
    {A : Matrix (Fin m) (Fin n_u) ℝ} {c : Fin m → ℝ}
    {h : Fin N_h → (Fin n_x → ℝ) → ℝ} {κ : ℝ} {σ : ℝ → Fin N_h}
    {x : ℝ → Fin n_x → ℝ} {t : ℝ} (ht : 0 < t) (hnt : t ∉ jumpTimes σ)
    (hU : IsCompact (polyhedralControlSet A c)) (hA : ∀ i, A i ≠ 0)
    (hf : ContinuousAt f (x t)) (hG : ContinuousAt G (x t))
    (hH : ContinuousAt H (x t)) (hH_pos : ∀ᶠ y in 𝓝 (x t), (H y).PosDef)
    (hcObj : ContinuousAt cObj (x t)) (hh : ContDiff ℝ 1 (h (σ t)))
    (hx : ContinuousOn x (Ici 0)) (hp11 : IsRightContinuousPiecewiseConstFiniteSwitches σ)
    (hp12 : SatisfiesP1AtSwitches f G A c h κ σ x) :
    ContinuousAt (fun s ↦ switchingCBFQPController f G H cObj A c h κ σ s (x s)) t := by
  have hk_cont : ContinuousAt (cbfQPController f G H cObj A c (h (σ t)) κ) (x t) :=
    continuousAt_cbfQPController_of_interior_slater hU hA hf hG hH hH_pos hcObj hh
      (hp12.2.2 t ht.le)
  have hx_cont : ContinuousAt x t := (hx.continuousWithinAt ht.le).continuousAt (Ici_mem_nhds ht)
  have hfixed : ContinuousAt (fun s ↦ cbfQPController f G H cObj A c (h (σ t)) κ (x s)) t :=
    hk_cont.comp hx_cont
  obtain ⟨δ₁, hδ₁, hleft⟩ := (notMem_jumpTimes_iff_of_pos ht).mp hnt
  obtain ⟨δ₂, hδ₂, hright⟩ := hp11.eventually_const_Ico ht.le
  refine hfixed.congr_of_eventuallyEq ?_
  rw [Filter.EventuallyEq, Metric.eventually_nhds_iff]
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun s hsdist ↦ ?_⟩
  rw [Real.dist_eq] at hsdist
  have hlt_left : t - δ₁ < s := by linarith [(abs_lt.mp hsdist).1, min_le_left δ₁ δ₂]
  have hlt_right : s < t + δ₂ := by linarith [(abs_lt.mp hsdist).2, min_le_right δ₁ δ₂]
  rcases lt_trichotomy s t with hst | rfl | hts
  · simp [switchingCBFQPController_apply, hleft s ⟨hlt_left, hst⟩]
  · simp [switchingCBFQPController_apply]
  · simp [switchingCBFQPController_apply, hright s ⟨hts.le, hlt_right⟩]

/-- **Active-mode superlevel invariance**: under `P1-1`, non-tautological `P1-2` at initialization
and jump times (`SatisfiesP1AtSwitches`), `C^1` regularity of each `h p`, positive definiteness
of `H (x t)`, and the switched closed-loop ODE, the active barrier satisfies `0 ≤ h (σ t) (x t)`
for all `t ≥ 0`. -/
theorem mem_cbfSuperlevelSet_active_of_p1 {m n_x n_u N_h : ℕ}
    {f : (Fin n_x → ℝ) → (Fin n_x → ℝ)} {G : (Fin n_x → ℝ) → Matrix (Fin n_x) (Fin n_u) ℝ}
    {H : (Fin n_x → ℝ) → Matrix (Fin n_u) (Fin n_u) ℝ} {cObj : (Fin n_x → ℝ) → (Fin n_u → ℝ)}
    {A : Matrix (Fin m) (Fin n_u) ℝ} {c : Fin m → ℝ}
    {h : Fin N_h → (Fin n_x → ℝ) → ℝ} {κ : ℝ} {σ : ℝ → Fin N_h}
    {x : ℝ → Fin n_x → ℝ} (hh : ∀ p, ContDiff ℝ 1 (h p))
    (hH : ∀ t ≥ (0 : ℝ), (H (x t)).PosDef)
    (hp11 : IsRightContinuousPiecewiseConstFiniteSwitches σ)
    (hp12 : SatisfiesP1AtSwitches f G A c h κ σ x)
    (hsol : IsSwitchedClosedLoopSol f G H cObj A c h κ σ x) :
    ∀ t ≥ (0 : ℝ), 0 ≤ h (σ t) (x t) := by
  intro t₀ ht₀
  obtain ⟨K, pts, h0, hlast, hmono, hconst⟩ := hp11 (t₀ + 1) (by linarith)
  have hpts_nonneg : ∀ i : Fin (K + 2), 0 ≤ pts i := fun i ↦
    h0 ▸ hmono.monotone (Fin.zero_le i)
  have hinterval : ∀ (k : Fin (K + 1)), 0 ≤ h (σ (pts k.castSucc)) (x (pts k.castSucc)) →
      ∀ s ∈ Icc (pts k.castSucc) (pts k.succ), 0 ≤ h (σ (pts k.castSucc)) (x s) := by
    intro k hk_init s hs
    let p : Fin N_h := σ (pts k.castSucc)
    have hx_cont : ContinuousOn x (Icc (pts k.castSucc) (pts k.succ)) :=
      hsol.continuousOn.mono fun r hr ↦ (hpts_nonneg k.castSucc).trans hr.1
    have hx_deriv : ∀ r ∈ Ioo (pts k.castSucc) (pts k.succ),
        HasDerivAt x (controlAffineRHS f G (x r) (cbfQPController f G H cObj A c (h p) κ (x r)))
          r := fun r hr ↦
      hsol.hasDerivAt_on_const_Ico (hpts_nonneg k.castSucc) (hconst k) hr
    have hcbf : ∀ r ∈ Ioo (pts k.castSucc) (pts k.succ),
        -κ * h p (x r) ≤
          lieDerivDrift f (h p) (x r) +
            lieDerivControl G (h p) (x r) ⬝ᵥ cbfQPController f G H cObj A c (h p) κ (x r) := by
      intro r hr
      have hr_nonneg : 0 ≤ r := (hpts_nonneg k.castSucc).trans hr.1.le
      have hr_eq : σ r = p := hconst k r ⟨hr.1.le, hr.2⟩
      obtain ⟨u_s, hu_int, hu_strict⟩ := hp12.2.2 r hr_nonneg
      rw [hr_eq] at hu_strict
      have hu_feas : IsCBFQPFeasible f G A c (h p) κ (x r) u_s :=
        isCBFQPFeasible_iff.mpr ⟨interior_subset hu_int, hu_strict.le⟩
      exact (isCBFQPFeasible_iff.mp
        (cbfQPController_spec (H := H) (cObj := cObj) (hH r hr_nonneg) ⟨u_s, hu_feas⟩).feasible).2
    exact mem_cbfSuperlevelSet_iff.mp
      (mem_cbfSuperlevelSet_on_Icc_of_cbf_constraint (hh p) hx_cont hx_deriv hk_init hcbf s hs)
  have hstep : ∀ k : ℕ, (hk : k < K + 1) →
      ∀ s ∈ Icc (pts ⟨k, Nat.lt_succ_of_lt hk⟩) (pts ⟨k + 1, Nat.succ_lt_succ hk⟩),
        0 ≤ h (σ (pts ⟨k, Nat.lt_succ_of_lt hk⟩)) (x s) := by
    intro k
    induction k with
    | zero =>
      intro hk
      refine hinterval ⟨0, hk⟩ ?_
      simpa [Fin.castSucc_zero, h0] using hp12.1
    | succ k ih =>
      intro hk
      have hk_lt : k < K + 1 := Nat.lt_of_succ_lt hk
      let kIdx : Fin (K + 1) := ⟨k, hk_lt⟩
      let k1Idx : Fin (K + 1) := ⟨k + 1, hk⟩
      have hsucc_eq : kIdx.succ = k1Idx.castSucc := Fin.ext rfl
      have hk_le : pts kIdx.castSucc ≤ pts k1Idx.castSucc :=
        hmono.monotone (hsucc_eq ▸ kIdx.castSucc_le_succ)
      have hprev : 0 ≤ h (σ (pts kIdx.castSucc)) (x (pts k1Idx.castSucc)) :=
        ih hk_lt (pts k1Idx.castSucc) ⟨hk_le, le_rfl⟩
      have h_init : 0 ≤ h (σ (pts k1Idx.castSucc)) (x (pts k1Idx.castSucc)) := by
        by_cases heq : σ (pts k1Idx.castSucc) = σ (pts kIdx.castSucc)
        · rwa [heq]
        · have hjump : pts k1Idx.castSucc ∈ jumpTimes σ := by
            have hk_lt_k1 : pts kIdx.castSucc < pts k1Idx.castSucc :=
              hmono (hsucc_eq ▸ kIdx.castSucc_lt_succ)
            refine ⟨(hpts_nonneg kIdx.castSucc).trans_lt hk_lt_k1, fun δ hδ ↦ ?_⟩
            let m : ℝ := max (pts kIdx.castSucc) (pts k1Idx.castSucc - δ)
            have hm_lt : m < pts k1Idx.castSucc := max_lt hk_lt_k1 (sub_lt_self _ hδ)
            let s : ℝ := (m + pts k1Idx.castSucc) / 2
            have hs_gt : m < s := by dsimp only [s]; linarith
            have hs_lt : s < pts k1Idx.castSucc := by dsimp only [s]; linarith
            refine ⟨s, ⟨(le_max_right _ _).trans_lt hs_gt, hs_lt⟩, ?_⟩
            have hs_mem : s ∈ Ico (pts kIdx.castSucc) (pts kIdx.succ) := by
              rw [hsucc_eq]
              exact ⟨(le_max_left _ _).trans hs_gt.le, hs_lt⟩
            rw [hconst kIdx s hs_mem]
            exact Ne.symm heq
          exact hp12.2.1 (pts k1Idx.castSucc) hjump
      exact hinterval k1Idx h_init
  obtain ⟨k, hk⟩ := exists_mem_Ico_partition h0 hlast ⟨ht₀, by linarith⟩
  have ht_Icc : t₀ ∈ Icc (pts k.castSucc) (pts k.succ) := ⟨hk.1, hk.2.le⟩
  have hval := hstep k.val k.isLt t₀ ht_Icc
  rwa [hconst k t₀ hk]

/-- Under `P1-1` and the switched closed-loop dynamics, `SatisfiesP1AtSwitches` implies full
`SatisfiesP1ActiveSafety` along the trajectory `x`. -/
theorem satisfiesP1ActiveSafety_of_at_switches {m n_x n_u N_h : ℕ}
    {f : (Fin n_x → ℝ) → (Fin n_x → ℝ)} {G : (Fin n_x → ℝ) → Matrix (Fin n_x) (Fin n_u) ℝ}
    {H : (Fin n_x → ℝ) → Matrix (Fin n_u) (Fin n_u) ℝ} {cObj : (Fin n_x → ℝ) → (Fin n_u → ℝ)}
    {A : Matrix (Fin m) (Fin n_u) ℝ} {c : Fin m → ℝ}
    {h : Fin N_h → (Fin n_x → ℝ) → ℝ} {κ : ℝ} {σ : ℝ → Fin N_h}
    {x : ℝ → Fin n_x → ℝ} (hh : ∀ p, ContDiff ℝ 1 (h p))
    (hH : ∀ t ≥ (0 : ℝ), (H (x t)).PosDef)
    (hp11 : IsRightContinuousPiecewiseConstFiniteSwitches σ)
    (hp12 : SatisfiesP1AtSwitches f G A c h κ σ x)
    (hsol : IsSwitchedClosedLoopSol f G H cObj A c h κ σ x) :
    SatisfiesP1ActiveSafety f G A c h κ σ x := fun t ht ↦
  ⟨mem_cbfSuperlevelSet_active_of_p1 hh hH hp11 hp12 hsol t ht, hp12.2.2 t ht⟩

/-- **Union-CBF forward invariance under switching (`prop:fi_switch_control`)**: for a switched
closed-loop trajectory `x` satisfying `P1-1` (`IsRightContinuousPiecewiseConstFiniteSwitches σ`)
and `SatisfiesP1AtSwitches`, `x t ∈ unionSafeSet h` for all `t ≥ 0`. -/
theorem unionSafeSet_forwardInvariant_of_p1 {m n_x n_u N_h : ℕ}
    {f : (Fin n_x → ℝ) → (Fin n_x → ℝ)} {G : (Fin n_x → ℝ) → Matrix (Fin n_x) (Fin n_u) ℝ}
    {H : (Fin n_x → ℝ) → Matrix (Fin n_u) (Fin n_u) ℝ} {cObj : (Fin n_x → ℝ) → (Fin n_u → ℝ)}
    {A : Matrix (Fin m) (Fin n_u) ℝ} {c : Fin m → ℝ}
    {h : Fin N_h → (Fin n_x → ℝ) → ℝ} {κ : ℝ} {σ : ℝ → Fin N_h}
    {x : ℝ → Fin n_x → ℝ} (hh : ∀ p, ContDiff ℝ 1 (h p))
    (hH : ∀ t ≥ (0 : ℝ), (H (x t)).PosDef)
    (hp11 : IsRightContinuousPiecewiseConstFiniteSwitches σ)
    (hp12 : SatisfiesP1AtSwitches f G A c h κ σ x)
    (hsol : IsSwitchedClosedLoopSol f G H cObj A c h κ σ x) :
    ∀ t ≥ (0 : ℝ), x t ∈ unionSafeSet h := fun t ht ↦
  mem_unionSafeSet_iff.mpr ⟨σ t, mem_cbfSuperlevelSet_active_of_p1 hh hH hp11 hp12 hsol t ht⟩

end ForwardInvariance

/-! ## 4. Concrete Two-Dimensional Switching Witness -/

section PlanarWitness

/-- Non-degenerate two-dimensional switching CBF-QP witness (`N_h = 2`, `n_x = 2`, `n_u = 2`,
`m = 4`): on the compact input box `[-1, 1]^2` with single-integrator dynamics and overlapping
unit-disk barriers $h_0(x) = 1 - (x_0 + 1/2)^2 - x_1^2$ and
$h_1(x) = 1 - (x_0 - 1/2)^2 - x_1^2$, the trajectory $x(t) = (1/2 - (5/4) e^{-t/2}, 0)$ starts
in $\mathcal{X}_0 \setminus \mathcal{X}_1$, switches from $0$ to $1$ at $t = 1$, satisfies all
hypotheses of `unionSafeSet_forwardInvariant_of_p1`, and remains in `unionSafeSet h` for all
`t ≥ 0`. -/
theorem exists_planar_switching_forwardInvariance_witness :
    ∃ (A : Matrix (Fin 4) (Fin 2) ℝ) (c : Fin 4 → ℝ)
      (f : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (G : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ)
      (H : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ) (cObj : (Fin 2 → ℝ) → (Fin 2 → ℝ))
      (h : Fin 2 → (Fin 2 → ℝ) → ℝ) (κ : ℝ) (σ : ℝ → Fin 2) (x : ℝ → Fin 2 → ℝ),
      0 < κ ∧
      IsCompact (polyhedralControlSet A c) ∧
      x 0 ∈ cbfSuperlevelSet (h 0) \ cbfSuperlevelSet (h 1) ∧
      (1 : ℝ) ∈ jumpTimes σ ∧
      (∀ p, ContDiff ℝ 1 (h p)) ∧
      (∀ t ≥ (0 : ℝ), (H (x t)).PosDef) ∧
      IsRightContinuousPiecewiseConstFiniteSwitches σ ∧
      SatisfiesP1AtSwitches f G A c h κ σ x ∧
      IsSwitchedClosedLoopSol f G H cObj A c h κ σ x ∧
      ∀ t ≥ (0 : ℝ), x t ∈ unionSafeSet h := by
  let A : Matrix (Fin 4) (Fin 2) ℝ :=
    Matrix.of fun i j ↦
      if i = 0 ∧ j = 0 then 1
      else if i = 1 ∧ j = 0 then -1
      else if i = 2 ∧ j = 1 then 1
      else if i = 3 ∧ j = 1 then -1
      else 0
  let c : Fin 4 → ℝ := fun _ ↦ 1
  let f : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun _ ↦ 0
  let G : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
  let H : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
  let cObj : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun z ↦ ![(z 0 - 1 / 2) / 2, z 1 / 2]
  let h : Fin 2 → (Fin 2 → ℝ) → ℝ := fun p z ↦
    if p = 0 then 1 - (z 0 + 1 / 2) ^ 2 - z 1 ^ 2 else 1 - (z 0 - 1 / 2) ^ 2 - z 1 ^ 2
  let κ : ℝ := 2
  let σ : ℝ → Fin 2 := fun t ↦ if t < 1 then 0 else 1
  let x : ℝ → Fin 2 → ℝ := fun t ↦ ![1 / 2 - (5 / 4 : ℝ) * Real.exp (-t / 2), 0]
  have hbox : polyhedralControlSet A c = Icc (-1 : Fin 2 → ℝ) 1 := by
    ext u
    rw [mem_polyhedralControlSet_iff, mem_Icc]
    simp_rw [Pi.le_def]
    simp only [Fin.forall_fin_succ, Fin.isValue, IsEmpty.forall_iff, and_true,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two, A, c, Matrix.of_apply, Pi.neg_apply,
      Pi.one_apply]
    norm_num
    refine ⟨fun ⟨h0, h1, h2, h3⟩ ↦ ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩,
      fun ⟨⟨h0, h1⟩, ⟨h2, h3⟩⟩ ↦ ⟨by linarith, by linarith, by linarith, by linarith⟩⟩
  have hU_compact : IsCompact (polyhedralControlSet A c) := hbox ▸ isCompact_Icc
  have hA_ne : ∀ i : Fin 4, A i ≠ 0 := by
    intro i hi
    fin_cases i
    · have h0 := congr_fun hi 0; simp [A] at h0
    · have h0 := congr_fun hi 0; simp [A] at h0
    · have h1 := congr_fun hi 1; simp [A] at h1
    · have h1 := congr_fun hi 1; simp [A] at h1
  have hh_diff : ∀ p : Fin 2, ContDiff ℝ 1 (h p) := by
    intro p
    fin_cases p
    · change ContDiff ℝ 1 (fun z : Fin 2 → ℝ ↦ (1 - (z 0 + 1 / 2) ^ 2) - z 1 ^ 2)
      exact (contDiff_const.sub
        (((contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 0).add contDiff_const).pow 2)).sub
        ((contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 1).pow 2)
    · change ContDiff ℝ 1 (fun z : Fin 2 → ℝ ↦ (1 - (z 0 - 1 / 2) ^ 2) - z 1 ^ 2)
      exact (contDiff_const.sub
        (((contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 0).sub contDiff_const).pow 2)).sub
        ((contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 1).pow 2)
  have hfderiv_h0 : ∀ (z v : Fin 2 → ℝ),
      fderiv ℝ (h 0) z v = -(2 * (z 0 + 1 / 2) * v 0) - 2 * z 1 * v 1 := by
    intro z v
    have hh0 : h 0 =
        (((fun _ : Fin 2 → ℝ ↦ (1 : ℝ)) - fun y ↦ (y 0 + 1 / 2) ^ 2) - fun y ↦ y 1 ^ 2) := by
      ext y; simp [h]
    have ha : HasFDerivAt (fun y : Fin 2 → ℝ ↦ y 0 + 1 / 2)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0) z :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).hasFDerivAt
        (x := z)).add_const (1 / 2 : ℝ)
    have hd1 : HasFDerivAt (fun y : Fin 2 → ℝ ↦ y 1 ^ 2)
        ((2 * z 1) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1) z := by
      simpa [sq] using ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).hasFDerivAt
        (x := z)).pow 2
    have hd := ((hasFDerivAt_const (1 : ℝ) z).sub (ha.pow 2)).sub hd1
    rw [hh0, hd.fderiv]
    simp only [sub_apply, zero_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
      nsmul_eq_mul, Nat.cast_ofNat]
    ring
  have hfderiv_h1 : ∀ (z v : Fin 2 → ℝ),
      fderiv ℝ (h 1) z v = -(2 * (z 0 - 1 / 2) * v 0) - 2 * z 1 * v 1 := by
    intro z v
    have hh1 : h 1 =
        (((fun _ : Fin 2 → ℝ ↦ (1 : ℝ)) - fun y ↦ (y 0 - 1 / 2) ^ 2) - fun y ↦ y 1 ^ 2) := by
      ext y; simp [h]
    have ha : HasFDerivAt (fun y : Fin 2 → ℝ ↦ y 0 - 1 / 2)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0) z :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).hasFDerivAt
        (x := z)).sub_const (1 / 2 : ℝ)
    have hd1 : HasFDerivAt (fun y : Fin 2 → ℝ ↦ y 1 ^ 2)
        ((2 * z 1) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1) z := by
      simpa [sq] using ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).hasFDerivAt
        (x := z)).pow 2
    have hd := ((hasFDerivAt_const (1 : ℝ) z).sub (ha.pow 2)).sub hd1
    rw [hh1, hd.fderiv]
    simp only [sub_apply, zero_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
      nsmul_eq_mul, Nat.cast_ofNat]
    ring
  have hH_pd : Matrix.PosDef (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos Matrix.isHermitian_one fun v hv ↦ ?_
    simp only [Matrix.one_mulVec, dotProduct, Fin.sum_univ_two, Pi.star_apply, star_trivial]
    have hne : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
      by_contra h0
      push Not at h0
      exact hv (funext fun i ↦ by fin_cases i <;> simp [h0.1, h0.2])
    rcases hne with h0 | h1
    · exact add_pos_of_pos_of_nonneg (mul_self_pos.mpr h0) (mul_self_nonneg (v 1))
    · exact add_pos_of_nonneg_of_pos (mul_self_nonneg (v 0)) (mul_self_pos.mpr h1)
  have hexp_half_lb : (1 / 2 : ℝ) < Real.exp (-(1 / 2 : ℝ)) := by
    have hlt_exp1 : Real.exp (1 / 2 : ℝ) < 2 := by
      have hpos : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
      have hsq : Real.exp (1 / 2 : ℝ) ^ 2 < 2 ^ 2 := by
        calc
          Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp (1 / 2 + 1 / 2) := by rw [sq, ← Real.exp_add]
          _ = Real.exp 1 := by norm_num
          _ < 2 ^ 2 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      nlinarith
    rw [Real.exp_neg]
    calc
      (1 / 2 : ℝ) = (2 : ℝ)⁻¹ := by norm_num
      _ < (Real.exp (1 / 2 : ℝ))⁻¹ := inv_strictAnti₀ (Real.exp_pos _) hlt_exp1
  have hexp_half_ub : Real.exp (-(1 / 2 : ℝ)) < 2 / 3 := by
    have hgt : (3 / 2 : ℝ) < Real.exp (1 / 2 : ℝ) := by
      linarith [Real.add_one_lt_exp (by norm_num : (1 / 2 : ℝ) ≠ 0)]
    rw [Real.exp_neg]
    calc
      (Real.exp (1 / 2 : ℝ))⁻¹ < (3 / 2 : ℝ)⁻¹ := inv_strictAnti₀ (by norm_num) hgt
      _ = 2 / 3 := by norm_num
  let uStar : ℝ → Fin 2 → ℝ := fun t ↦ ![((5 / 8 : ℝ) * Real.exp (-t / 2)), 0]
  have huStar_int : ∀ t ≥ (0 : ℝ), uStar t ∈ interior (polyhedralControlSet A c) := by
    intro t ht
    have hexp_pos : 0 < Real.exp (-t / 2) := Real.exp_pos _
    have hexp_le : Real.exp (-t / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    refine (mem_interior_polyhedralControlSet_iff hA_ne).mpr fun i ↦ ?_
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, A, c, Matrix.of_apply, uStar,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    fin_cases i <;> norm_num <;> linarith
  have huStar_cbf : ∀ t ≥ (0 : ℝ),
      -κ * h (σ t) (x t) <
        lieDerivDrift f (h (σ t)) (x t) + lieDerivControl G (h (σ t)) (x t) ⬝ᵥ uStar t := by
    intro t ht
    have hexp_pos : 0 < Real.exp (-t / 2) := Real.exp_pos _
    have hexp_le : Real.exp (-t / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    by_cases hlt : t < 1
    · have hσt : σ t = 0 := by simp [σ, hlt]
      have hexp_gt : (1 / 2 : ℝ) < Real.exp (-t / 2) :=
        hexp_half_lb.trans (Real.exp_lt_exp.mpr (by linarith))
      have hx0_lo : (-3 / 4 : ℝ) ≤ x t 0 := by simp [x]; linarith
      have hx0_hi : x t 0 < -1 / 8 := by simp [x]; linarith
      have hval : (3 / 4 : ℝ) < h 0 (x t) := by
        simp only [h, ↓reduceIte, x, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one]
        nlinarith
      have hdrift : lieDerivDrift f (h 0) (x t) = 0 := by simp [lieDerivDrift_apply, f]
      have hctrl0 : lieDerivControl G (h 0) (x t) 0 = -(2 * (x t 0 + 1 / 2)) := by
        rw [lieDerivControl_apply, hfderiv_h0]; simp [G]
      have hctrl1 : lieDerivControl G (h 0) (x t) 1 = 0 := by
        rw [lieDerivControl_apply, hfderiv_h0]; simp [G, x]
      rw [hσt, hdrift]
      simp only [dotProduct, Fin.sum_univ_two, hctrl0, hctrl1, uStar, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, x, κ]
      nlinarith
    · have hge : 1 ≤ t := not_lt.mp hlt
      have hσt : σ t = 1 := by simp [σ, hlt]
      have hexp_lt : Real.exp (-t / 2) < 2 / 3 :=
        (Real.exp_le_exp.mpr (by linarith)).trans_lt hexp_half_ub
      have hx0_lo : (-1 / 3 : ℝ) < x t 0 := by simp [x]; linarith
      have hx0_hi : x t 0 < 1 / 2 := by simp [x]; linarith
      have hval : (11 / 36 : ℝ) < h 1 (x t) := by
        simp only [h, Fin.isValue, one_ne_zero, ↓reduceIte, x, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one]
        nlinarith
      have hdrift : lieDerivDrift f (h 1) (x t) = 0 := by simp [lieDerivDrift_apply, f]
      have hctrl0 : lieDerivControl G (h 1) (x t) 0 = -(2 * (x t 0 - 1 / 2)) := by
        rw [lieDerivControl_apply, hfderiv_h1]; simp [G]
      have hctrl1 : lieDerivControl G (h 1) (x t) 1 = 0 := by
        rw [lieDerivControl_apply, hfderiv_h1]; simp [G, x]
      rw [hσt, hdrift]
      simp only [dotProduct, Fin.sum_univ_two, hctrl0, hctrl1, uStar, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, x, κ]
      nlinarith
  have hp11 : IsRightContinuousPiecewiseConstFiniteSwitches σ :=
    isRightContinuousPiecewiseConstFiniteSwitches_ite_lt 1 0 1
  have hj1 : (1 : ℝ) ∈ jumpTimes σ := by
    refine ⟨one_pos, fun δ hδ ↦ ?_⟩
    refine ⟨1 - min δ 1 / 2, ⟨by linarith [min_le_left δ 1], by linarith [lt_min hδ one_pos]⟩, ?_⟩
    have hlt : 1 - min δ 1 / 2 < 1 := by linarith [lt_min hδ one_pos]
    simp [σ, hlt]
  have hp12 : SatisfiesP1AtSwitches f G A c h κ σ x := by
    refine ⟨?_, ?_, fun t ht ↦ ⟨uStar t, huStar_int t ht, huStar_cbf t ht⟩⟩
    · simp [σ, h, x]; norm_num
    · intro t ht_jump
      have ht_eq : t = 1 := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · obtain ⟨r, hr, hrne⟩ := ht_jump.2 (t / 2) (half_pos ht_jump.1)
          have hr_lt : r < 1 := hr.2.trans hlt
          simp [σ, hlt, hr_lt] at hrne
        · obtain ⟨r, hr, hrne⟩ := ht_jump.2 (t - 1) (sub_pos.mpr hgt)
          have hr_ge : ¬ r < 1 := not_lt.mpr (by linarith [hr.1])
          have ht_ge : ¬ t < 1 := not_lt.mpr hgt.le
          simp [σ, ht_ge, hr_ge] at hrne
      subst ht_eq
      simp only [σ, lt_self_iff_false, ↓reduceIte, h, Fin.isValue, one_ne_zero, x,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      nlinarith [hexp_half_ub]
  have hctrl_eq : ∀ t ≥ (0 : ℝ),
      switchingCBFQPController f G H cObj A c h κ σ t (x t) = uStar t := by
    intro t ht
    rw [switchingCBFQPController_apply]
    symm
    refine eq_cbfQPController_of_isCBFQPSol hH_pd ?_
    refine isCBFQPSol_iff.mpr ⟨isCBFQPFeasible_iff.mpr
      ⟨interior_subset (huStar_int t ht), (huStar_cbf t ht).le⟩, fun v _ ↦ ?_⟩
    simp only [Optimization.qpObj_def, H, cObj, Matrix.one_mulVec, dotProduct, Fin.sum_univ_two,
      uStar, x, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have hsq0 : 0 ≤ (v 0 - 5 / 8 * Real.exp (-t / 2)) ^ 2 := sq_nonneg _
    have hsq1 : 0 ≤ v 1 ^ 2 := sq_nonneg _
    linarith
  have hsol : IsSwitchedClosedLoopSol f G H cObj A c h κ σ x := by
    refine ⟨?_, fun t ht _ ↦ ?_⟩
    · refine continuousOn_pi.mpr fun i ↦ ?_
      fin_cases i
      · exact (continuous_const.sub
          (continuous_const.mul
            (Real.continuous_exp.comp (continuous_neg.div_const (2 : ℝ))))).continuousOn
      · exact continuousOn_const
    · rw [hctrl_eq t ht.le]
      have hlin : HasDerivAt (fun s : ℝ ↦ -s / 2) (-1 / 2 : ℝ) t :=
        ((hasDerivAt_id t).neg).div_const (2 : ℝ)
      have hd_exp : HasDerivAt (fun s : ℝ ↦ Real.exp (-s / 2))
          (Real.exp (-t / 2) * (-1 / 2 : ℝ)) t := hlin.exp
      have hd0 : HasDerivAt (fun s : ℝ ↦ 1 / 2 - (5 / 4 : ℝ) * Real.exp (-s / 2))
          ((5 / 8 : ℝ) * Real.exp (-t / 2)) t := by
        convert (hasDerivAt_const t (1 / 2 : ℝ)).sub (hd_exp.const_mul (5 / 4 : ℝ)) using 1
        ring
      have hd1 : HasDerivAt (fun _ : ℝ ↦ (0 : ℝ)) 0 t := hasDerivAt_const t (0 : ℝ)
      have hvec : HasDerivAt x (uStar t) t := by
        rw [hasDerivAt_pi]
        intro i
        fin_cases i
        · simpa [x, uStar] using hd0
        · simpa [x, uStar] using hd1
      simpa [controlAffineRHS_def, f, G, Matrix.one_mulVec] using hvec
  have hinv : ∀ t ≥ (0 : ℝ), x t ∈ unionSafeSet h :=
    unionSafeSet_forwardInvariant_of_p1 hh_diff (fun _ _ ↦ hH_pd) hp11 hp12 hsol
  refine ⟨A, c, f, G, H, cObj, h, κ, σ, x, by norm_num, hU_compact, ⟨?_, ?_⟩, hj1, hh_diff,
    fun _ _ ↦ hH_pd, hp11, hp12, hsol, hinv⟩
  · simp [h, x]; norm_num
  · simp [h, x]; norm_num

end PlanarWitness

end

end Papers.arxiv_2606_07892
