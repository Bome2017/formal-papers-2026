module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Javier Enrique Aguilar, David Kohns,
   Eric Yanchenko, Shonosuke Sugasawa, Kaoru Irie, Aki Vehtari, and Paul-Christian Bürkner,
   "Proximal R2 Priors for Structured Variance Allocation", arXiv:2610.38879 (v1),
   https://arxiv.org/abs/2610.38879. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_38879.ProximalGeometry
public import TauCeti.Probability.Distributions.TruncatedNormal.HalfNormal

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.PSeries
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Dykstra's Cyclic Projection Algorithm and Projection vs. Truncation

Formalizes Appendix A.2 (`alg:dykstra`: `DykstraState`, `dykstraInit`, `dykstraUpdate`,
`dykstraStep`, `dykstraCycle`, `dykstraSeq`, `dykstraHalfspaceStep`, `dykstraHalfspaceCycle`,
`tendsto_dykstraSeq_hilbertProjection`, `tendsto_dykstraHalfspaceCycle_hilbertProjection`,
`tendsto_dykstraHalfspaceCycle_heredityConstraintSet`) and Appendix A.3
(`hilbertProjection_Ici_zero`, `gaussianReal_map_max_zero_eq`,
`gaussianReal_map_max_zero_singleton_zero`, `truncatedNormalMeasure_Ici_zero_singleton`,
`truncatedNormalMeasure_Ici_zero_eq_withDensity`, `truncatedNormalMeasure_Ici_zero_eq_chiMeasure`,
`gaussianReal_map_max_zero_ne_truncatedNormalMeasure`,
`tvDist_gaussianReal_map_max_zero_truncatedNormalMeasure`) of `arXiv:2610.38879v1`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2610_38879

private lemma mem_halfspaceSet_iff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (g : H) (h : ℝ) (s : H) : s ∈ halfspaceSet g h ↔ ⟪g, s⟫ ≤ h := Iff.rfl

private lemma halfspaceProjection_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (g : H) (h : ℝ) (t : H) :
    halfspaceProjection g h t = t - (max 0 (⟪g, t⟫ - h) / ‖g‖ ^ 2) • g := rfl

section DykstraAlgorithm

/-- State of Dykstra's cyclic projection algorithm over `m` convex sets (`alg:dykstra`). -/
@[ext]
structure DykstraState (H : Type*) (m : ℕ) where
  /-- Current primal iterate. -/
  x : H
  /-- Dual correction vectors indexed by constraint. -/
  q : Fin m → H
  /-- Most recent projected point onto each constraint set. -/
  s : Fin m → H

/-- Initial Dykstra state at `t : H` with zero corrections (`alg:dykstra`). -/
def dykstraInit {H : Type*} [Zero H] (m : ℕ) (t : H) : DykstraState H m := ⟨t, 0, fun _ ↦ t⟩

section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Single Dykstra projection update at constraint index `i : Fin m` (`alg:dykstra`). -/
def dykstraUpdate {m : ℕ} (C : Fin m → Set H) (hne : ∀ i, (C i).Nonempty)
    (hcomp : ∀ i, IsComplete (C i)) (hconv : ∀ i, Convex ℝ (C i))
    (i : Fin m) (st : DykstraState H m) : DykstraState H m :=
  let u := st.x + st.q i
  let x' := GameTheory.hilbertProjection (C i) (hne i) (hcomp i) (hconv i) u
  { x := x', q := fun j ↦ if j = i then u - x' else st.q j
    s := fun j ↦ if j = i then x' else st.s j }

/-- Cyclic Dykstra step at iteration `k : ℕ` (`alg:dykstra`). -/
def dykstraStep {m : ℕ} (hm : 0 < m) (C : Fin m → Set H) (hne : ∀ i, (C i).Nonempty)
    (hcomp : ∀ i, IsComplete (C i)) (hconv : ∀ i, Convex ℝ (C i))
    (k : ℕ) (st : DykstraState H m) : DykstraState H m :=
  dykstraUpdate C hne hcomp hconv ⟨k % m, Nat.mod_lt k hm⟩ st

/-- One full sweep of `m` sequential Dykstra updates (`alg:dykstra`). -/
def dykstraCycle {m : ℕ} (C : Fin m → Set H) (hne : ∀ i, (C i).Nonempty)
    (hcomp : ∀ i, IsComplete (C i)) (hconv : ∀ i, Convex ℝ (C i))
    (st : DykstraState H m) : DykstraState H m :=
  Fin.foldl m (fun cur i ↦ dykstraUpdate C hne hcomp hconv i cur) st

/-- Sequence of Dykstra states starting from `t : H` (`alg:dykstra`). -/
def dykstraSeq {m : ℕ} (hm : 0 < m) (C : Fin m → Set H) (hne : ∀ i, (C i).Nonempty)
    (hcomp : ∀ i, IsComplete (C i)) (hconv : ∀ i, Convex ℝ (C i))
    (t : H) : ℕ → DykstraState H m
  | 0 => dykstraInit m t
  | k + 1 => dykstraStep hm C hne hcomp hconv k (dykstraSeq hm C hne hcomp hconv t k)

/-- Explicit half-space Dykstra step at index `i : Fin m` matching Algorithm 1 (`alg:dykstra`). -/
def dykstraHalfspaceStep {m : ℕ} (g : Fin m → H) (i : Fin m)
    (st : DykstraState H m) : DykstraState H m :=
  let sTilde := st.x + st.q i; let xNext := sTilde - (max 0 ⟪g i, sTilde⟫ / ‖g i‖ ^ 2) • g i
  { x := xNext, q := fun j ↦ if j = i then sTilde - xNext else st.q j
    s := fun j ↦ if j = i then xNext else st.s j }

/-- Full sweep of `m` half-space Dykstra updates (`alg:dykstra`). -/
def dykstraHalfspaceCycle {m : ℕ} (g : Fin m → H) (st : DykstraState H m) : DykstraState H m :=
  Fin.foldl m (fun cur i ↦ dykstraHalfspaceStep g i cur) st

/-- Explicit half-space update coincides with `dykstraUpdate` on `halfspaceSet (g j) 0`. -/
theorem dykstraHalfspaceStep_eq_dykstraUpdate {m : ℕ} (g : Fin m → H)
    (hne : ∀ i, (halfspaceSet (g i) 0).Nonempty) (hcomp : ∀ i, IsComplete (halfspaceSet (g i) 0))
    (hconv : ∀ i, Convex ℝ (halfspaceSet (g i) 0)) (i : Fin m) (st : DykstraState H m) :
    dykstraHalfspaceStep g i st =
      dykstraUpdate (fun j ↦ halfspaceSet (g j) 0) hne hcomp hconv i st := by
  simp [dykstraHalfspaceStep, dykstraUpdate,
    hilbertProjection_halfspaceSet (hne i) (hcomp i) (hconv i), halfspaceProjection_eq]

/-- Explicit half-space step at `⟨k % m, Nat.mod_lt k hm⟩` coincides with `dykstraStep`. -/
theorem dykstraHalfspaceStep_eq_dykstraStep {m : ℕ} (hm : 0 < m) (g : Fin m → H)
    (hne : ∀ i, (halfspaceSet (g i) 0).Nonempty) (hcomp : ∀ i, IsComplete (halfspaceSet (g i) 0))
    (hconv : ∀ i, Convex ℝ (halfspaceSet (g i) 0)) (k : ℕ) (st : DykstraState H m) :
    dykstraHalfspaceStep g ⟨k % m, Nat.mod_lt k hm⟩ st =
      dykstraStep hm (fun j ↦ halfspaceSet (g j) 0) hne hcomp hconv k st :=
  dykstraHalfspaceStep_eq_dykstraUpdate g hne hcomp hconv ⟨k % m, Nat.mod_lt k hm⟩ st

/-- Full half-space cycle coincides with `dykstraCycle` on `halfspaceSet (g j) 0`. -/
theorem dykstraHalfspaceCycle_eq_dykstraCycle {m : ℕ} (g : Fin m → H)
    (hne : ∀ i, (halfspaceSet (g i) 0).Nonempty) (hcomp : ∀ i, IsComplete (halfspaceSet (g i) 0))
    (hconv : ∀ i, Convex ℝ (halfspaceSet (g i) 0)) (st : DykstraState H m) :
    dykstraHalfspaceCycle g st = dykstraCycle (fun j ↦ halfspaceSet (g j) 0) hne hcomp hconv st :=
  congrArg (fun f ↦ Fin.foldl m f st) (funext fun cur ↦ funext fun i ↦
    dykstraHalfspaceStep_eq_dykstraUpdate g hne hcomp hconv i cur)

private lemma dykstra_foldl_eq_dykstraSeq {m : ℕ} (hm : 0 < m) (C : Fin m → Set H)
    (hne : ∀ i, (C i).Nonempty) (hcomp : ∀ i, IsComplete (C i))
    (hconv : ∀ i, Convex ℝ (C i)) (t : H) (n r : ℕ) (hr : r ≤ m) :
    Fin.foldl r (fun cur (i : Fin r) ↦ dykstraUpdate C hne hcomp hconv
        ⟨i.1, lt_of_lt_of_le i.2 hr⟩ cur) (dykstraSeq hm C hne hcomp hconv t (n * m)) =
      dykstraSeq hm C hne hcomp hconv t (n * m + r) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Fin.foldl_succ_last]; simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih (Nat.le_of_succ_le hr), ← Nat.add_assoc, dykstraSeq.eq_2, dykstraStep]
    congr 1; exact Fin.ext (by rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod,
      Nat.mod_eq_of_lt hr] : (n * m + r) % m = r).symm

/-- Iterating `dykstraCycle` `n` times produces the `n * m`-th state of `dykstraSeq`. -/
theorem dykstraCycle_iterate_eq_dykstraSeq {m : ℕ} (hm : 0 < m) (C : Fin m → Set H)
    (hne : ∀ i, (C i).Nonempty) (hcomp : ∀ i, IsComplete (C i))
    (hconv : ∀ i, Convex ℝ (C i)) (t : H) (n : ℕ) :
    (dykstraCycle C hne hcomp hconv)^[n] (dykstraInit m t) =
      dykstraSeq hm C hne hcomp hconv t (n * m) := by
  induction n with
  | zero => simp [dykstraSeq]
  | succ n ih => rw [Function.iterate_succ_apply', ih, dykstraCycle,
      dykstra_foldl_eq_dykstraSeq hm C hne hcomp hconv t n m le_rfl, Nat.succ_mul]

end

end DykstraAlgorithm

section BoyleDykstraConvergence

private lemma sum_ite_eq_sub {M : Type*} [AddCommGroup M] {m : ℕ} (f : Fin m → M)
    (i : Fin m) (a : M) :
    (∑ j : Fin m, if j = i then a else f j) = (∑ j : Fin m, f j) - f i + a := by
  have h : (∑ j ∈ Finset.univ.erase i, if j = i then a else f j) =
      ∑ j ∈ Finset.univ.erase i, f j :=
    Finset.sum_congr rfl fun j hj ↦ by simp only [Finset.ne_of_mem_erase hj, ↓reduceIte]
  rw [← Finset.add_sum_erase _ (fun j ↦ if j = i then a else f j) (Finset.mem_univ i),
    ← Finset.add_sum_erase _ f (Finset.mem_univ i), h]
  simp only [↓reduceIte]; abel

private lemma norm_sub_le_sum_Ico {H : Type*} [NormedAddCommGroup H] (x : ℕ → H)
    {a b : ℕ} (hab : a ≤ b) : ‖x a - x b‖ ≤ ∑ r ∈ Finset.Ico a b, ‖x (r + 1) - x r‖ := by
  have htel : x b - x a = ∑ r ∈ Finset.Ico a b, (x (r + 1) - x r) := by
    induction b, hab using Nat.le_induction with
    | base => simp | succ b hle ih => rw [Finset.sum_Ico_succ_top hle, ← ih]; abel
  rw [norm_sub_rev, htel]; exact norm_sum_le _ _

private def dykstraLyapunov {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {m : ℕ} (st : DykstraState H m) (z : H) : ℝ :=
  ‖z - st.x‖ ^ 2 + 2 * ∑ j : Fin m, ⟪st.q j, st.s j - z⟫

section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {m : ℕ} (hm : 0 < m) (C : Fin m → Set H) (hne : ∀ i, (C i).Nonempty)
  (hcomp : ∀ i, IsComplete (C i)) (hconv : ∀ i, Convex ℝ (C i)) (t : H)

private lemma dykstraSeq_balance (k : ℕ) :
    t - (dykstraSeq hm C hne hcomp hconv t k).x =
      ∑ j : Fin m, (dykstraSeq hm C hne hcomp hconv t k).q j := by
  induction k with
  | zero => simp [dykstraSeq, dykstraInit]
  | succ k ih =>
    rw [dykstraSeq.eq_2, dykstraStep]; dsimp only [dykstraUpdate]; rw [sum_ite_eq_sub, ← ih]; abel

private lemma dykstraSeq_normalCone (k : ℕ) (j : Fin m) :
    (dykstraSeq hm C hne hcomp hconv t k).q j = 0 ∨
      ((dykstraSeq hm C hne hcomp hconv t k).s j ∈ C j ∧
        ∀ y ∈ C j, ⟪(dykstraSeq hm C hne hcomp hconv t k).q j,
          y - (dykstraSeq hm C hne hcomp hconv t k).s j⟫ ≤ 0) := by
  induction k with
  | zero => left; simp [dykstraSeq, dykstraInit]
  | succ k ih =>
    rw [dykstraSeq.eq_2, dykstraStep]; dsimp only [dykstraUpdate]; split_ifs with hji
    · rw [hji]; right; exact ⟨GameTheory.hilbertProjection_mem (C _) (hne _) (hcomp _) (hconv _) _,
        fun y hy ↦ GameTheory.inner_hilbertProjection_le_zero (hne _) (hcomp _) (hconv _) _ hy⟩
    · exact ih

private lemma dykstraLyapunov_ge {z : H} (hz : z ∈ ⋂ i, C i) (k : ℕ) :
    ‖z - (dykstraSeq hm C hne hcomp hconv t k).x‖ ^ 2 ≤
      dykstraLyapunov (dykstraSeq hm C hne hcomp hconv t k) z := by
  have hsum : 0 ≤ ∑ j : Fin m, ⟪(dykstraSeq hm C hne hcomp hconv t k).q j,
      (dykstraSeq hm C hne hcomp hconv t k).s j - z⟫ := Finset.sum_nonneg fun j _ ↦ by
    rcases dykstraSeq_normalCone hm C hne hcomp hconv t k j with hq | ⟨_, hvi⟩
    · simp [hq]
    · rw [← neg_sub z _, inner_neg_right]; linarith [hvi z (Set.mem_iInter.1 hz j)]
  rw [dykstraLyapunov]; linarith

private lemma dykstraLyapunov_sub_succ (z : H) (k : ℕ) :
    let st := dykstraSeq hm C hne hcomp hconv t k
    let st' := dykstraSeq hm C hne hcomp hconv t (k + 1)
    let i : Fin m := ⟨k % m, Nat.mod_lt k hm⟩
    dykstraLyapunov st z - dykstraLyapunov st' z =
        ‖st'.x - st.x‖ ^ 2 + 2 * ⟪st.q i, st.s i - st'.x⟫ ∧
      ‖st'.x - st.x‖ ^ 2 ≤ dykstraLyapunov st z - dykstraLyapunov st' z := by
  intro st st' i; have hst' : st' = dykstraUpdate C hne hcomp hconv i st := rfl
  have hnorm : ‖z - st.x‖ ^ 2 - ‖z - st'.x‖ ^ 2 =
      ‖st'.x - st.x‖ ^ 2 + 2 * ⟪st.x - st'.x, st'.x - z⟫ := by
    rw [show z - st.x = (z - st'.x) + (st'.x - st.x) by abel, norm_add_sq_real,
      ← neg_sub st'.x z, ← neg_sub st.x st'.x, inner_neg_left, inner_neg_right, neg_neg,
      real_inner_comm]; ring
  have hsum : ∑ j : Fin m, ⟪st'.q j, st'.s j - z⟫ = (∑ j : Fin m, ⟪st.q j, st.s j - z⟫) -
      ⟪st.q i, st.s i - z⟫ + (⟪st.x - st'.x, st'.x - z⟫ + ⟪st.q i, st'.x - z⟫) := by
    simp_rw [show ∀ j : Fin m, ⟪st'.q j, st'.s j - z⟫ = if j = i then
        ⟪st.x + st.q i - st'.x, st'.x - z⟫ else ⟪st.q j, st.s j - z⟫ from fun j ↦ by
      rw [hst']; dsimp only [dykstraUpdate]; split_ifs <;> rfl]
    rw [sum_ite_eq_sub _ i _, show st.x + st.q i - st'.x = st.x - st'.x + st.q i by abel,
      inner_add_left]
  have hid : dykstraLyapunov st z - dykstraLyapunov st' z =
      ‖st'.x - st.x‖ ^ 2 + 2 * ⟪st.q i, st.s i - st'.x⟫ := by
    have h2 : ⟪st.q i, st.s i - z⟫ - ⟪st.q i, st'.x - z⟫ = ⟪st.q i, st.s i - st'.x⟫ := by
      rw [← inner_sub_right, sub_sub_sub_cancel_right]
    simp only [dykstraLyapunov, hsum] at hnorm ⊢; linarith
  refine ⟨hid, ?_⟩
  rcases dykstraSeq_normalCone hm C hne hcomp hconv t k i with hq | ⟨_, hvi⟩
  · have hq' : st.q i = 0 := hq; rw [hid, hq', inner_zero_left, mul_zero, add_zero]
  · rw [← neg_sub st'.x _, inner_neg_right] at hid
    linarith [hvi st'.x (hst' ▸ GameTheory.hilbertProjection_mem (C i) (hne i) (hcomp i)
      (hconv i) _)]

private lemma dykstraLyapunov_eq_norm_sq (z : H) (k : ℕ) :
    let st := dykstraSeq hm C hne hcomp hconv t k
    ‖z - t‖ ^ 2 =
      dykstraLyapunov st z + ‖st.x - t‖ ^ 2 - 2 * ∑ j : Fin m, ⟪st.q j, st.s j - st.x⟫ := by
  intro st
  have hsum_sub : (∑ j : Fin m, ⟪st.q j, st.s j - z⟫) - ∑ j : Fin m, ⟪st.q j, st.s j - st.x⟫ =
      ⟪z - st.x, st.x - t⟫ := by
    rw [← Finset.sum_sub_distrib]; simp_rw [← inner_sub_right, sub_sub_sub_cancel_left, ← sum_inner]
    rw [show ∑ j : Fin m, st.q j = t - st.x from (dykstraSeq_balance hm C hne hcomp hconv t k).symm,
      ← neg_sub st.x t, ← neg_sub z st.x, inner_neg_left, inner_neg_right, neg_neg, real_inner_comm]
  have hnorm : ‖z - t‖ ^ 2 = ‖z - st.x‖ ^ 2 + ‖st.x - t‖ ^ 2 + 2 * ⟪z - st.x, st.x - t⟫ := by
    rw [show z - t = (z - st.x) + (st.x - t) by abel, norm_add_sq_real]; ring
  simp only [dykstraLyapunov]; linarith

private lemma dykstraSeq_q_norm_le (k : ℕ) (j : Fin m) :
    ‖(dykstraSeq hm C hne hcomp hconv t k).q j‖ ≤ ∑ r ∈ Finset.range k,
      ‖(dykstraSeq hm C hne hcomp hconv t (r + 1)).x -
        (dykstraSeq hm C hne hcomp hconv t r).x‖ := by
  induction k with
  | zero => simp [dykstraSeq, dykstraInit]
  | succ k ih =>
    rw [Finset.sum_range_succ]; set st := dykstraSeq hm C hne hcomp hconv t k
    let i : Fin m := ⟨k % m, Nat.mod_lt k hm⟩
    change ‖(dykstraUpdate C hne hcomp hconv i st).q j‖ ≤ _; dsimp only [dykstraUpdate]
    by_cases hji : j = i
    · rw [hji]; simp only [↓reduceIte]
      change ‖st.x + st.q i - (dykstraSeq hm C hne hcomp hconv t (k + 1)).x‖ ≤ _
      rw [show st.x + st.q i - (dykstraSeq hm C hne hcomp hconv t (k + 1)).x =
        st.q i - ((dykstraSeq hm C hne hcomp hconv t (k + 1)).x - st.x) by abel]
      exact (norm_sub_le _ _).trans (add_le_add (by simpa [hji] using ih) le_rfl)
    · simp only [hji, ↓reduceIte]; exact ih.trans (le_add_of_nonneg_right (norm_nonneg _))

private lemma dykstraSeq_s_mem_and_norm_le {k : ℕ} (hk : m ≤ k) (j : Fin m) :
    (dykstraSeq hm C hne hcomp hconv t k).s j ∈ C j ∧
      ‖(dykstraSeq hm C hne hcomp hconv t k).s j - (dykstraSeq hm C hne hcomp hconv t k).x‖ ≤
        ∑ r ∈ Finset.Ico (k - m) k, ‖(dykstraSeq hm C hne hcomp hconv t (r + 1)).x -
          (dykstraSeq hm C hne hcomp hconv t r).x‖ := by
  let a := (k - m) % m; let c := if a ≤ j.1 then j.1 - a else m + j.1 - a; let r := k - m + c
  have ha : a < m := Nat.mod_lt (k - m) hm; have hc : c < m := by dsimp [c]; split_ifs <;> omega
  have hr_lt : r < k := by dsimp [r]; omega
  have hrmod : r % m = j.1 := by
    dsimp [r]; rw [Nat.add_mod, show (k - m) % m = a from rfl, Nat.mod_eq_of_lt hc]; dsimp [c]
    split_ifs with h
    · rw [Nat.add_sub_cancel' h, Nat.mod_eq_of_lt j.2]
    · rw [show a + (m + j.1 - a) = m + j.1 by omega, Nat.add_mod_left, Nat.mod_eq_of_lt j.2]
  have hlast : ∀ r', r < r' → r' < k → r' % m ≠ j.1 := fun r' hrr' hr'k hmod ↦ by
    have := Nat.div_add_mod r m; have := Nat.div_add_mod r' m
    have : r / m < r' / m := by by_contra hle; have := not_lt.1 hle; nlinarith
    have hr_ge : k ≤ r + m := by dsimp [r]; omega
    nlinarith
  have hs_eq : ∀ k' : ℕ, r + 1 ≤ k' → (∀ r', r < r' → r' < k' → r' % m ≠ j.1) →
      (dykstraSeq hm C hne hcomp hconv t k').s j =
        (dykstraSeq hm C hne hcomp hconv t (r + 1)).x := fun k' hrk' hl ↦ by
    induction k', hrk' using Nat.le_induction with
    | base => simp [dykstraSeq, dykstraStep, dykstraUpdate,
        show j = ⟨r % m, Nat.mod_lt r hm⟩ from Fin.ext hrmod.symm]
    | succ k' hlt ih =>
      rw [dykstraSeq.eq_2, dykstraStep]; dsimp only [dykstraUpdate]
      have hne_ji : j ≠ ⟨k' % m, Nat.mod_lt k' hm⟩ := fun heq ↦
        hl k' hlt (Nat.lt_succ_self k') (congrArg Fin.val heq).symm
      simp only [hne_ji, ↓reduceIte]; exact ih fun r' hrr' hr'k' ↦ hl r' hrr' (by omega)
  have hsr := hs_eq k hr_lt hlast
  refine ⟨?_, hsr ▸ (norm_sub_le_sum_Ico (fun n ↦ (dykstraSeq hm C hne hcomp hconv t n).x)
      (Nat.succ_le_of_lt hr_lt)).trans (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.Ico_subset_Ico (by omega) le_rfl) fun _ _ _ ↦ norm_nonneg _)⟩
  rw [hsr, dykstraSeq, dykstraStep, dykstraUpdate,
    show (⟨r % m, Nat.mod_lt r hm⟩ : Fin m) = j from Fin.ext hrmod]
  exact GameTheory.hilbertProjection_mem (C j) (hne j) (hcomp j) (hconv j) _

end

private lemma exists_subseq_sum_mul_sum_tendsto_zero {m : ℕ} (hm : 0 < m)
    {d : ℕ → ℝ} (hd : ∀ r, 0 ≤ d r) {D : ℝ} (hD : 0 < D)
    (hbound : ∀ M : ℕ, ∑ r ∈ Finset.range M, d r ^ 2 ≤ D) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ (∀ n, m ≤ φ n) ∧
      Tendsto (fun n ↦ (∑ r ∈ Finset.range (φ n), d r) *
        (∑ r ∈ Finset.Ico (φ n - m) (φ n), d r)) atTop (𝓝 0) := by
  classical
  let S : ℕ → ℝ := fun k ↦ ∑ r ∈ Finset.range k, d r
  let W : ℕ → ℝ := fun k ↦ ∑ r ∈ Finset.Ico (k - m) k, d r
  have hex : ∀ (ε : ℝ) (N : ℕ), 0 < ε → ∃ k, N ≤ k ∧ m ≤ k ∧ S k * W k < ε := by
    intro ε N hε; by_contra hno; push Not at hno; let N₀ := max N m
    have hstep : ∀ k, N₀ ≤ k → ε ^ 2 / (D * (m : ℝ)) * (1 / (k : ℝ)) ≤
        ∑ r ∈ Finset.Ico (k - m) k, d r ^ 2 := fun k hk ↦ by
      have hkm : m ≤ k := (le_max_right N m).trans hk
      have hS2 : S k ^ 2 ≤ (k : ℝ) * D := by
        simpa [Finset.card_range] using (sq_sum_le_card_mul_sum_sq (s := Finset.range k)
          (f := d)).trans (mul_le_mul_of_nonneg_left (hbound k) (Nat.cast_nonneg _))
      have hW2 : W k ^ 2 ≤ (m : ℝ) * ∑ r ∈ Finset.Ico (k - m) k, d r ^ 2 := by
        simpa [W, show (Finset.Ico (k - m) k).card = m by rw [Nat.card_Ico]; omega] using
          sq_sum_le_card_mul_sum_sq (s := Finset.Ico (k - m) k) (f := d)
      have hprod : ε ^ 2 ≤ (D * (m : ℝ)) * (k : ℝ) * ∑ r ∈ Finset.Ico (k - m) k, d r ^ 2 :=
        (pow_le_pow_left₀ hε.le (hno k ((le_max_left N m).trans hk) hkm) 2).trans (by
          rw [mul_pow]; exact (mul_le_mul hS2 hW2 (sq_nonneg _) (by positivity)).trans_eq (by ring))
      rw [div_mul_div_comm, mul_one, div_le_iff₀
        (mul_pos (mul_pos hD (Nat.cast_pos.2 hm)) (Nat.cast_pos.2 (hm.trans_le hkm)))]
      linarith
    have hsum_ub : ∀ M : ℕ, N₀ ≤ M →
        ε ^ 2 / (D * (m : ℝ)) * ∑ k ∈ Finset.Ico N₀ M, (1 / (k : ℝ)) ≤ (m : ℝ) * D := fun M _ ↦ by
      have hm_le : ∀ k ∈ Finset.Ico N₀ M, m ≤ k :=
        fun k hk ↦ (le_max_right N m).trans (Finset.mem_Ico.1 hk).1
      rw [Finset.mul_sum]
      refine (Finset.sum_le_sum fun k hk ↦ hstep k (Finset.mem_Ico.1 hk).1).trans ?_
      rw [Finset.sum_congr rfl fun k hk ↦ by have := hm_le k hk; rw [Finset.sum_Ico_eq_sum_range,
        show k - (k - m) = m by omega, ← Fin.sum_univ_eq_sum_range], Finset.sum_comm]
      refine (Finset.sum_le_sum (g := fun _ ↦ D) fun j _ ↦ ?_).trans_eq (by simp)
      rw [← Finset.sum_image (f := fun r ↦ d r ^ 2) fun k₁ hk₁ k₂ hk₂ heq ↦ by
        have := hm_le k₁ hk₁; have := hm_le k₂ hk₂; omega]
      exact (Finset.sum_le_sum_of_subset_of_nonneg (fun r hr ↦ by
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hr; have := hm_le k hk
        exact Finset.mem_range.2 (by have := (Finset.mem_Ico.1 hk).2; omega))
        fun _ _ _ ↦ sq_nonneg _).trans (hbound M)
    let C₀ : ℝ := ∑ k ∈ Finset.range N₀, (1 / ((k : ℝ) + 1)) + (m : ℝ) * D / (ε ^ 2 / (D * m))
    obtain ⟨M₀, hM₀⟩ := eventually_atTop.1
      (Real.tendsto_sum_range_one_div_nat_succ_atTop.eventually_ge_atTop (C₀ + 1))
    have hM_ge := hM₀ (max M₀ N₀) (le_max_left M₀ N₀)
    rw [← Finset.sum_range_add_sum_Ico _ (le_max_right M₀ N₀)] at hM_ge
    have hcomp : ∑ k ∈ Finset.Ico N₀ (max M₀ N₀), (1 / ((k : ℝ) + 1)) ≤
        ∑ k ∈ Finset.Ico N₀ (max M₀ N₀), (1 / (k : ℝ)) := Finset.sum_le_sum fun k hk ↦
      one_div_le_one_div_of_le (Nat.cast_pos.2 (hm.trans_le
        ((le_max_right N m).trans (Finset.mem_Ico.1 hk).1))) (by linarith)
    have htail := (le_div_iff₀' (show 0 < ε ^ 2 / (D * (m : ℝ)) by positivity)).2
      (hsum_ub (max M₀ N₀) (le_max_right M₀ N₀))
    dsimp only [C₀] at hM_ge; linarith
  let φ : ℕ → ℕ := Nat.rec (Nat.find (hex 1 m one_pos))
    (fun n cur ↦ Nat.find (hex (1 / ((n : ℝ) + 2)) (cur + 1) (by positivity)))
  have hφ : ∀ n, m ≤ φ n ∧ S (φ n) * W (φ n) ≤ 1 / ((n : ℝ) + 1) := fun
    | 0 => have hs := (Nat.find_spec (hex 1 m one_pos)).2; ⟨hs.1, by simpa [φ] using hs.2.le⟩
    | n + 1 =>
      have hs := (Nat.find_spec (hex (1 / ((n : ℝ) + 2)) (φ n + 1) (by positivity))).2
      ⟨hs.1, hs.2.le.trans_eq (by push_cast; ring)⟩
  refine ⟨φ, strictMono_nat_of_lt_succ fun n ↦ Nat.lt_of_succ_le
    (Nat.find_spec (hex (1 / ((n : ℝ) + 2)) (φ n + 1) (by positivity))).1, fun n ↦ (hφ n).1,
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat (fun _ ↦ mul_nonneg
        (Finset.sum_nonneg fun _ _ ↦ hd _) (Finset.sum_nonneg fun _ _ ↦ hd _))
      fun n ↦ (hφ n).2⟩

/-- **Boyle--Dykstra Convergence Theorem** (`alg:dykstra`): in any finite-dimensional real inner
product space `H`, for any `0 < m` closed convex sets `C : Fin m → Set H` with nonempty
intersection, the iterates of `dykstraSeq` starting at `t` converge to the Hilbert projection of
`t` onto `⋂ i, C i`. -/
theorem tendsto_dykstraSeq_hilbertProjection {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] {m : ℕ} (hm : 0 < m)
    (C : Fin m → Set H) (hclosed : ∀ i, IsClosed (C i)) (hconv : ∀ i, Convex ℝ (C i))
    (hneInt : (⋂ i, C i).Nonempty) (t : H) :
    Tendsto (fun k ↦ (dykstraSeq hm C (fun i ↦ hneInt.mono (Set.iInter_subset C i))
        (fun i ↦ (hclosed i).isComplete) hconv t k).x)
      atTop (𝓝 (GameTheory.hilbertProjection (⋂ i, C i) hneInt
        (isClosed_iInter hclosed).isComplete (convex_iInter hconv) t)) := by
  let hne : ∀ i, (C i).Nonempty := fun i ↦ hneInt.mono (Set.iInter_subset C i)
  let hcomp : ∀ i, IsComplete (C i) := fun i ↦ (hclosed i).isComplete
  let x : ℕ → H := fun k ↦ (dykstraSeq hm C hne hcomp hconv t k).x
  let q : ℕ → Fin m → H := fun k ↦ (dykstraSeq hm C hne hcomp hconv t k).q
  let s : ℕ → Fin m → H := fun k ↦ (dykstraSeq hm C hne hcomp hconv t k).s
  let d : ℕ → ℝ := fun r ↦ ‖x (r + 1) - x r‖
  let pStar := GameTheory.hilbertProjection (⋂ i, C i) hneInt
    (isClosed_iInter hclosed).isComplete (convex_iInter hconv) t
  have hV_ge : ∀ k, ‖pStar - x k‖ ^ 2 ≤ dykstraLyapunov (dykstraSeq hm C hne hcomp hconv t k)
      pStar := fun k ↦ dykstraLyapunov_ge hm C hne hcomp hconv t
        (GameTheory.hilbertProjection_mem _ _ _ _ _) k
  have hV_anti : Antitone (fun k ↦ dykstraLyapunov (dykstraSeq hm C hne hcomp hconv t k) pStar) :=
    antitone_nat_of_succ_le fun k ↦ by
      linarith [(dykstraLyapunov_sub_succ hm C hne hcomp hconv t pStar k).2, sq_nonneg (d k)]
  have hV0 : dykstraLyapunov (dykstraSeq hm C hne hcomp hconv t 0) pStar = ‖pStar - t‖ ^ 2 := by
    simp [dykstraLyapunov, dykstraSeq, dykstraInit]
  have hd_bound : ∀ M : ℕ, ∑ r ∈ Finset.range M, d r ^ 2 ≤ ‖pStar - t‖ ^ 2 + 1 := fun M ↦ by
    have hsum := Finset.sum_le_sum fun r (_ : r ∈ Finset.range M) ↦
      (dykstraLyapunov_sub_succ hm C hne hcomp hconv t pStar r).2
    rw [Finset.sum_range_sub' (fun r ↦ dykstraLyapunov (dykstraSeq hm C hne hcomp hconv t r)
      pStar) M, hV0] at hsum; linarith [(sq_nonneg _).trans (hV_ge M)]
  have hd_zero : Tendsto d atTop (𝓝 0) := by
    simpa [Real.sqrt_zero] using
      ((summable_of_sum_range_le (fun r ↦ sq_nonneg _) hd_bound).tendsto_atTop_zero.sqrt).congr
        fun r ↦ Real.sqrt_sq (norm_nonneg _)
  obtain ⟨φ, hφ_mono, hφ_m, hφ_sw⟩ :=
    exists_subseq_sum_mul_sum_tendsto_zero hm (fun r ↦ norm_nonneg _) (by positivity) hd_bound
  have hx_ball : ∀ n, x (φ n) ∈ Metric.closedBall pStar ‖pStar - t‖ := fun n ↦ by
    rw [Metric.mem_closedBall, dist_comm, dist_eq_norm]
    have hsq := (hV_ge (φ n)).trans ((hV_anti (Nat.zero_le _)).trans hV0.le)
    nlinarith [norm_nonneg (pStar - x (φ n)), norm_nonneg (pStar - t)]
  obtain ⟨xStar, _, ψ, hψ_mono, hx_lim⟩ :=
    (isCompact_closedBall pStar ‖pStar - t‖).tendsto_subseq hx_ball
  let k' : ℕ → ℕ := φ ∘ ψ; have hk'_mono : StrictMono k' := hφ_mono.comp hψ_mono
  have hk'_m : ∀ n, m ≤ k' n := fun n ↦ hφ_m (ψ n)
  have hwin_zero : Tendsto (fun n ↦ ∑ r ∈ Finset.Ico (k' n - m) (k' n), d r) atTop (𝓝 0) := by
    have hrow : (fun n ↦ ∑ r ∈ Finset.Ico (k' n - m) (k' n), d r) =
        fun n ↦ ∑ j : Fin m, d (k' n - m + j.1) := funext fun n ↦ by
      have := hk'_m n; rw [Finset.sum_Ico_eq_sum_range,
        show k' n - (k' n - m) = m by omega, ← Fin.sum_univ_eq_sum_range]
    rw [hrow, show (0 : ℝ) = ∑ _ : Fin m, (0 : ℝ) from Finset.sum_const_zero.symm]
    exact tendsto_finsetSum Finset.univ fun j _ ↦ hd_zero.comp (tendsto_atTop_atTop.2
      fun b ↦ ⟨b + m, fun n hn ↦ by have := hn.trans (hk'_mono.id_le n); omega⟩)
  have hs_lim : ∀ j : Fin m, Tendsto (fun n ↦ s (k' n) j) atTop (𝓝 xStar) := fun j ↦ by
    have hs_sub : Tendsto (fun n ↦ s (k' n) j - x (k' n)) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.2 (tendsto_of_tendsto_of_tendsto_of_le_of_le
        tendsto_const_nhds hwin_zero (fun _ ↦ norm_nonneg _)
        fun n ↦ (dykstraSeq_s_mem_and_norm_le hm C hne hcomp hconv t (hk'_m n) j).2)
    simpa [k', add_sub_cancel] using hx_lim.add hs_sub
  have hxStar_mem : xStar ∈ ⋂ j, C j := Set.mem_iInter.2 fun j ↦ (hclosed j).mem_of_tendsto
    (hs_lim j) (Eventually.of_forall fun n ↦
      (dykstraSeq_s_mem_and_norm_le hm C hne hcomp hconv t (hk'_m n) j).1)
  have hcross_zero : Tendsto (fun n ↦ ∑ j : Fin m, ⟪q (k' n) j, s (k' n) j - x (k' n)⟫)
      atTop (𝓝 0) := by
    have hprod : Tendsto (fun n ↦ (m : ℝ) * ((∑ r ∈ Finset.range (k' n), d r) *
        (∑ r ∈ Finset.Ico (k' n - m) (k' n), d r))) atTop (𝓝 0) := by
      simpa [k', d, mul_zero] using Tendsto.const_mul (m : ℝ) (hφ_sw.comp hψ_mono.tendsto_atTop)
    refine tendsto_zero_iff_norm_tendsto_zero.2 (tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds hprod (fun _ ↦ norm_nonneg _) fun n ↦ ?_)
    rw [Real.norm_eq_abs]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ ↦
      (abs_real_inner_le_norm _ _).trans (mul_le_mul
        (dykstraSeq_q_norm_le hm C hne hcomp hconv t (k' n) j)
        (dykstraSeq_s_mem_and_norm_le hm C hne hcomp hconv t (hk'_m n) j).2 (norm_nonneg _)
        (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _))).trans_eq
      (by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; rfl))
  have hxStar_eq : xStar = pStar := by
    have hsq_le : ‖pStar - t‖ ^ 2 ≤ ‖xStar - t‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (by
      rw [norm_sub_rev pStar t, norm_sub_rev xStar t, GameTheory.norm_sub_hilbertProjection_eq_iInf]
      have hbdd : BddBelow (Set.range fun w : ↥(⋂ i, C i) ↦ ‖t - w.1‖) :=
        ⟨0, Set.forall_mem_range.2 fun _ ↦ norm_nonneg _⟩
      exact ciInf_le hbdd ⟨xStar, hxStar_mem⟩) 2
    have hle : ‖pStar - xStar‖ ^ 2 + ‖xStar - t‖ ^ 2 ≤ ‖pStar - t‖ ^ 2 := le_of_tendsto
      (by simpa [k'] using (((tendsto_const_nhds.sub hx_lim).norm.pow 2).add
        ((hx_lim.sub tendsto_const_nhds).norm.pow 2)).sub (hcross_zero.const_mul 2) :
        Tendsto (fun n ↦ ‖pStar - x (k' n)‖ ^ 2 + ‖x (k' n) - t‖ ^ 2 -
          2 * ∑ j : Fin m, ⟪q (k' n) j, s (k' n) j - x (k' n)⟫) atTop
          (𝓝 (‖pStar - xStar‖ ^ 2 + ‖xStar - t‖ ^ 2)))
      (Eventually.of_forall fun n ↦ by
        linarith [dykstraLyapunov_eq_norm_sq hm C hne hcomp hconv t pStar (k' n), hV_ge (k' n)])
    exact (sub_eq_zero.1 (norm_eq_zero.1 (by nlinarith [norm_nonneg (pStar - xStar)]))).symm
  have hV_sub_lim : Tendsto
      ((fun k ↦ dykstraLyapunov (dykstraSeq hm C hne hcomp hconv t k) pStar) ∘ φ ∘ ψ)
      atTop (𝓝 0) := by
    have hlim : Tendsto (fun n ↦ ‖pStar - t‖ ^ 2 - ‖x (k' n) - t‖ ^ 2 +
        2 * ∑ j : Fin m, ⟪q (k' n) j, s (k' n) j - x (k' n)⟫) atTop (𝓝 0) := by
      rw [show (0 : ℝ) = ‖pStar - t‖ ^ 2 - ‖xStar - t‖ ^ 2 + 2 * 0 by simp [hxStar_eq]]
      exact (((tendsto_const_nhds (x := ‖pStar - t‖ ^ 2)).sub
        ((hx_lim.sub (tendsto_const_nhds (x := t))).norm.pow 2)).add
        (hcross_zero.const_mul 2)).congr fun _ ↦ rfl
    refine hlim.congr fun n ↦ ?_
    dsimp only [Function.comp_apply, x, q, s, k']
    linarith [dykstraLyapunov_eq_norm_sq hm C hne hcomp hconv t pStar (φ (ψ n))]
  have hnorm_sq_lim : Tendsto (fun k ↦ ‖x k - pStar‖ ^ 2) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      ((tendsto_iff_tendsto_subseq_of_antitone hV_anti hk'_mono.tendsto_atTop).2 hV_sub_lim)
      (fun _ ↦ sq_nonneg _) fun k ↦ by rw [norm_sub_rev]; exact hV_ge k
  exact tendsto_iff_norm_sub_tendsto_zero.2 (by
    simpa [Real.sqrt_zero] using hnorm_sq_lim.sqrt.congr fun k ↦ Real.sqrt_sq (norm_nonneg _))

/-- Cyclic sweeps of `dykstraHalfspaceCycle` converge to the Hilbert projection onto the
intersection of the half-spaces `⟪g i, s⟫ ≤ 0` (`alg:dykstra`). -/
theorem tendsto_dykstraHalfspaceCycle_hilbertProjection {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] {m : ℕ} (hm : 0 < m)
    (g : Fin m → H) (t : H) :
    let E := ⋂ i, halfspaceSet (g i) 0
    have hne : E.Nonempty := ⟨0, Set.mem_iInter.2 fun i ↦ by simp [mem_halfspaceSet_iff]⟩
    have hcl : IsClosed E := isClosed_iInter fun i ↦ (halfspaceSet_geometry (g i) 0).2.1
    have hconv : Convex ℝ E := convex_iInter fun i ↦ (halfspaceSet_geometry (g i) 0).1
    Tendsto (fun n ↦ ((dykstraHalfspaceCycle g)^[n] (dykstraInit m t)).x) atTop
      (𝓝 (GameTheory.hilbertProjection E hne hcl.isComplete hconv t)) := by
  intro E hne hcl hconv
  have hne_i : ∀ i, (halfspaceSet (g i) 0).Nonempty := fun i ↦ hne.mono (Set.iInter_subset _ i)
  have hcl_i : ∀ i, IsClosed (halfspaceSet (g i) 0) := fun i ↦ (halfspaceSet_geometry (g i) 0).2.1
  have hconv_i : ∀ i, Convex ℝ (halfspaceSet (g i) 0) := fun i ↦ (halfspaceSet_geometry (g i) 0).1
  have hnm : Tendsto (fun n ↦ n * m) atTop atTop :=
    tendsto_atTop_atTop.2 fun b ↦ ⟨b, fun n hn ↦ by nlinarith [hm]⟩
  refine ((tendsto_dykstraSeq_hilbertProjection hm (fun i ↦ halfspaceSet (g i) 0) hcl_i hconv_i
    hne t).comp hnm).congr fun n ↦ ?_
  dsimp only [Function.comp_apply]
  rw [← dykstraCycle_iterate_eq_dykstraSeq hm (fun i ↦ halfspaceSet (g i) 0)
    hne_i (fun i ↦ (hcl_i i).isComplete) hconv_i t n]
  congr 1; induction n with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply']; rw [ih,
      dykstraHalfspaceCycle_eq_dykstraCycle g hne_i (fun i ↦ (hcl_i i).isComplete) hconv_i]

/-- For `2 ≤ p` and any enumeration `e : Fin m ≃ {jk : Fin p × Fin p // jk.1 < jk.2}`,
`dykstraHalfspaceCycle` with normal vectors `heredityConstraintVec (e i)` converges to the
Hilbert projection onto `heredityConstraintSet p` (`alg:dykstra`, `eq:latent-heredity`). -/
theorem tendsto_dykstraHalfspaceCycle_heredityConstraintSet {p m : ℕ} (hp : 2 ≤ p)
    (e : Fin m ≃ {jk : Fin p × Fin p // jk.1 < jk.2}) (η : EuclideanSpace ℝ (MainOrInter p)) :
    let hgeo := heredityConstraintSet_geometry p
    Tendsto (fun n ↦
        ((dykstraHalfspaceCycle (fun i ↦ heredityConstraintVec (e i)))^[n] (dykstraInit m η)).x)
      atTop (𝓝 (GameTheory.hilbertProjection (heredityConstraintSet p)
        ⟨0, hgeo.2.2⟩ hgeo.2.1.isComplete hgeo.1 η)) := by
  intro hgeo
  let jk0 : {jk : Fin p × Fin p // jk.1 < jk.2} :=
    ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp [Fin.lt_def]⟩
  have hE : (⋂ i : Fin m, halfspaceSet (heredityConstraintVec (e i)) 0) =
      heredityConstraintSet p := by
    ext x
    simp only [Set.mem_iInter, mem_halfspaceSet_iff, (heredityConstraintVec_properties jk0 x).2.1]
    exact ⟨fun hx jk ↦ e.apply_symm_apply jk ▸ hx (e.symm jk), fun hx i ↦ hx (e i)⟩
  simpa only [hE] using tendsto_dykstraHalfspaceCycle_hilbertProjection (Fin.pos (e.symm jk0))
    (fun i ↦ heredityConstraintVec (e i)) η

end BoyleDykstraConvergence

section ProjectionVsTruncation

/-- Hilbert projection onto `[0, ∞) ⊆ ℝ` is `s ↦ max 0 s` (Appendix A.3). -/
theorem hilbertProjection_Ici_zero (hne : (Set.Ici (0 : ℝ)).Nonempty)
    (hcomp : IsComplete (Set.Ici (0 : ℝ))) (hconv : Convex ℝ (Set.Ici (0 : ℝ))) (s : ℝ) :
    GameTheory.hilbertProjection (Set.Ici (0 : ℝ)) hne hcomp hconv s = max 0 s := by
  refine ((GameTheory.eq_hilbertProjection_iff hne hcomp hconv).2 ⟨le_max_left 0 s, fun y hy ↦ by
    rcases le_or_gt 0 s with hs | hs
    · simp [max_eq_right hs]
    · simpa [max_eq_left hs.le] using mul_nonpos_of_nonneg_of_nonpos hy hs.le⟩).symm

private lemma gaussianReal_zero_one_Iio_Ici :
    gaussianReal 0 1 (Set.Iio 0) = (2⁻¹ : ℝ≥0∞) ∧ gaussianReal 0 1 (Set.Ici 0) = (2⁻¹ : ℝ≥0∞) := by
  have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  have hIio : gaussianReal 0 1 (Set.Iio 0) = (2⁻¹ : ℝ≥0∞) := by
    have hr := TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero
    rw [cdf_eq_real, Measure.real_def] at hr
    rw [measure_congr (Iio_ae_eq_Iic (a := (0 : ℝ))), ← ENNReal.ofReal_toReal
      (measure_ne_top (gaussianReal 0 1) (Set.Iic 0)), hr, one_div,
      ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
  refine ⟨hIio, ?_⟩
  rw [← compl_Iio, measure_compl measurableSet_Iio (measure_ne_top _ _), measure_univ, hIio]
  exact ENNReal.sub_eq_of_eq_add (by simp) ENNReal.inv_two_add_inv_two.symm

/-- Exact mixture decomposition of the projected standard normal `max 0 S` into a point mass
of weight `1/2` at `0` and the half-normal truncated distribution `S | S ≥ 0` (Appendix A.3). -/
theorem gaussianReal_map_max_zero_eq :
    (gaussianReal 0 1).map (max (0 : ℝ)) =
      (2⁻¹ : ℝ≥0∞) • Measure.dirac 0 +
        (2⁻¹ : ℝ≥0∞) • TauCeti.Probability.truncatedNormalMeasure 0 1 (Set.Ici 0) := by
  classical
  obtain ⟨hIio, hIci⟩ := gaussianReal_zero_one_Iio_Ici; ext s hs
  rw [Measure.map_apply (by fun_prop : Measurable (max (0 : ℝ))) hs, add_apply, smul_apply,
    smul_apply, smul_eq_mul, smul_eq_mul, TauCeti.Probability.truncatedNormalMeasure_def,
    ProbabilityTheory.cond_apply measurableSet_Ici, hIci, inv_inv, ← mul_assoc,
    ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul, Set.inter_comm]
  have hleft : (max (0 : ℝ)) ⁻¹' s ∩ Set.Iio 0 = if 0 ∈ s then Set.Iio 0 else ∅ := by
    ext x; simp only [mem_inter_iff, mem_preimage, mem_Iio]; split_ifs with h0
    · exact ⟨fun h ↦ h.2, fun hx ↦ ⟨by simpa [max_eq_left hx.le] using h0, hx⟩⟩
    · exact ⟨fun ⟨hm, hx⟩ ↦ False.elim (h0 (by simpa [max_eq_left hx.le] using hm)), False.elim⟩
  have hright : (max (0 : ℝ)) ⁻¹' s ∩ Set.Ici 0 = s ∩ Set.Ici 0 := by
    ext x; simp only [mem_inter_iff, mem_preimage, mem_Ici]
    exact and_congr_left fun hx ↦ by simp [max_eq_right hx]
  have hdisj : Disjoint ((max (0 : ℝ)) ⁻¹' s ∩ Set.Iio 0) ((max (0 : ℝ)) ⁻¹' s ∩ Set.Ici 0) :=
    disjoint_left.2 fun _ hx1 hx2 ↦ not_le.2 hx1.2 hx2.2
  conv_lhs => rw [← Set.inter_union_compl ((max (0 : ℝ)) ⁻¹' s) (Set.Iio 0), Set.compl_Iio]
  rw [measure_union hdisj ((hs.preimage (by fun_prop)).inter measurableSet_Ici), hleft, hright,
    Measure.dirac_apply' _ hs]
  by_cases h0 : 0 ∈ s <;> simp [h0, hIio]

/-- The truncated normal `truncatedNormalMeasure 0 1 (Set.Ici 0)` has zero mass on every
singleton (Appendix A.3). -/
theorem truncatedNormalMeasure_Ici_zero_singleton (s : ℝ) :
    TauCeti.Probability.truncatedNormalMeasure 0 1 (Set.Ici 0) {s} = 0 := by
  have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  rw [TauCeti.Probability.truncatedNormalMeasure_def,
    ProbabilityTheory.cond_apply measurableSet_Ici,
    measure_mono_null Set.inter_subset_right (measure_singleton s), mul_zero]

/-- The projected standard normal `(gaussianReal 0 1).map (max 0)` places a point mass of `1/2`
at `0` (Appendix A.3). -/
theorem gaussianReal_map_max_zero_singleton_zero :
    ((gaussianReal 0 1).map (max (0 : ℝ))).real {0} = 1 / 2 := by
  rw [gaussianReal_map_max_zero_eq, Measure.real_def, add_apply, smul_apply, smul_apply,
    smul_eq_mul, smul_eq_mul, Measure.dirac_apply' _ (measurableSet_singleton 0),
    truncatedNormalMeasure_Ici_zero_singleton 0]
  simp

/-- Explicit half-normal Lebesgue density `s ↦ 2 * gaussianPDFReal 0 1 s` on `[0, ∞)` for
`truncatedNormalMeasure 0 1 (Set.Ici 0)` (Appendix A.3). -/
theorem truncatedNormalMeasure_Ici_zero_eq_withDensity :
    TauCeti.Probability.truncatedNormalMeasure 0 1 (Set.Ici 0) = volume.withDensity
        (fun s ↦ ENNReal.ofReal (if 0 ≤ s then 2 * gaussianPDFReal 0 1 s else 0)) := by
  rw [TauCeti.Probability.truncatedNormalMeasure_eq_withDensity 0 one_ne_zero measurableSet_Ici]
  congr 1; funext s; rw [TauCeti.Probability.truncatedNormalPDF_eq_ofReal]
  have hreal : (gaussianReal 0 1).real (Set.Ici 0) = 1 / 2 := by
    rw [Measure.real_def, gaussianReal_zero_one_Iio_Ici.2]; norm_num
  by_cases hs : 0 ≤ s
  · rw [TauCeti.Probability.truncatedNormalPDFReal_of_mem (mem_Ici.2 hs), hreal]
    simp only [hs, ↓reduceIte, one_div]; congr 1; ring
  · simp [hs]

/-- `truncatedNormalMeasure 0 1 (Set.Ici 0)` equals the standard half-normal distribution
`TauCeti.Probability.chiMeasure 1 1` (Appendix A.3). -/
theorem truncatedNormalMeasure_Ici_zero_eq_chiMeasure :
    TauCeti.Probability.truncatedNormalMeasure 0 1 (Set.Ici 0) =
      TauCeti.Probability.chiMeasure 1 1 := by
  simp [TauCeti.Probability.truncatedNormalMeasure_Ici_mean 0 one_ne_zero]

/-- The projected standard normal `(gaussianReal 0 1).map (max 0)` and the truncated standard
normal `truncatedNormalMeasure 0 1 (Set.Ici 0)` are distinct probability measures (Appendix A.3). -/
theorem gaussianReal_map_max_zero_ne_truncatedNormalMeasure :
    (gaussianReal 0 1).map (max (0 : ℝ)) ≠
      TauCeti.Probability.truncatedNormalMeasure 0 1 (Set.Ici 0) := by
  intro heq; have h1 := congrArg (fun μ : Measure ℝ ↦ μ.real {0}) heq
  rw [gaussianReal_map_max_zero_singleton_zero, Measure.real_def,
    truncatedNormalMeasure_Ici_zero_singleton 0, ENNReal.toReal_zero] at h1; norm_num at h1

/-- Exact total variation distance between `(gaussianReal 0 1).map (max 0)` and
`truncatedNormalMeasure 0 1 (Set.Ici 0)` (equals `1` in Mathlib's `2 * sup_A |P A - Q A|`
normalization, i.e., `sup_A |P A - Q A| = 1/2`, Appendix A.3). -/
theorem tvDist_gaussianReal_map_max_zero_truncatedNormalMeasure :
    tvDist ((gaussianReal 0 1).map (max (0 : ℝ)))
      (TauCeti.Probability.truncatedNormalMeasure 0 1 (Set.Ici 0)) = 1 := by
  classical
  let P := (gaussianReal 0 1).map (max (0 : ℝ))
  let Q := TauCeti.Probability.truncatedNormalMeasure 0 1 (Set.Ici 0)
  have hP : IsProbabilityMeasure P := (Measure.isProbabilityMeasure_map_iff
    (by fun_prop : Measurable (max (0 : ℝ))).aemeasurable).2 inferInstance
  have hQ : IsProbabilityMeasure Q :=
    TauCeti.Probability.isProbabilityMeasure_truncatedNormalMeasure
      (by rw [gaussianReal_zero_one_Iio_Ici.2]; simp)
  have huniv : P Set.univ = Q Set.univ := by simp
  have htwo : (2 : ℝ≥0∞) * 2⁻¹ = 1 := ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top
  have hle : etvDist P Q ≤ 1 := htwo ▸ (etvDist_le_two_mul_iff huniv).2 fun A hA ↦ by
    dsimp [P, Q]; rw [gaussianReal_map_max_zero_eq, add_apply, smul_apply, smul_apply,
      smul_eq_mul, smul_eq_mul, add_comm]
    exact add_le_add ((mul_le_mul_of_nonneg_right (by norm_num) bot_le).trans_eq (one_mul _))
      (mul_le_of_le_one_right bot_le (by
        by_cases h0 : 0 ∈ A <;> simp [Measure.dirac_apply' _ hA, h0]))
  have hge : 1 ≤ etvDist P Q := by
    rw [etvDist_eq_two_mul_iSup_sub huniv]
    refine htwo.symm.trans_le (mul_le_mul_of_nonneg_left ?_ bot_le)
    have hP0 : P {0} = 2⁻¹ := by
      dsimp [P]
      rw [gaussianReal_map_max_zero_eq, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
        Measure.dirac_apply' _ (measurableSet_singleton 0),
        truncatedNormalMeasure_Ici_zero_singleton 0]
      simp
    exact (show (2⁻¹ : ℝ≥0∞) = P {0} - Q {0} by
      rw [hP0, truncatedNormalMeasure_Ici_zero_singleton 0, tsub_zero]).trans_le
      (le_iSup_of_le ({0} : Set ℝ) (le_iSup_of_le (measurableSet_singleton 0) le_rfl))
  rw [tvDist, le_antisymm hle hge, ENNReal.toReal_one]

end ProjectionVsTruncation

end Papers.arxiv_2610_38879
