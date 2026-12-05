module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikita Shulga, "Nine-distance theorem and
   growth of best-approximation denominators", arXiv:2608.01443,
   https://arxiv.org/abs/2608.01443. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Module.ZLattice.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

import TauCeti.Topology.MetricSpace.DiscreteAddSubgroup

/-!
# Best Simultaneous Approximation Denominators and Nearest-Neighbour Distances

Core definitions and foundational API for Nikita Shulga,
*Nine-distance theorem and growth of best-approximation denominators* (`arXiv:2608.01443`):

- `approxErr`: the lattice approximation error $\rho(q) = \min_{p \in \mathcal{L}} \|q\alpha - p\|$,
  together with attainment, nonnegativity, periodicity, and zero-locus characterizations.
- `bestDen`, `bestDenVal`, `bestDenErr`: the 1-indexed sequence of best simultaneous
  approximation denominators $q_1 = 1 < q_2 < \cdots$ (`Option ℕ`), record-minimum property
  (`bestDen_record`), strict monotonicity, and finite-prefix verification helper
  `bestDen_eq_of_strictRecordList`.
- `nearestNeighborDist`, `numNearestNeighborDists`, `truncMinErr`: the nearest-neighbour distance
  $\delta_{n,N}$ (`1 ≤ n ≤ N`), distinct-distance count $g_N(\alpha, \mathcal{L})$, and truncated
  minimum error $\psi(m) = \min_{1 \le q \le m} \rho(q)$.
- Linear isometry invariance (`approxErr_map`, `bestDen_map`, `nearestNeighborDist_map`,
  `numNearestNeighborDists_map`) justifying reduction to `EuclideanSpace ℝ (Fin d)`.

## Main declarations

- `approxErr`, `exists_mem_approxErr_eq`, `approxErr_eq_zero_iff` (`eq:best-def`, §2)
- `bestDen`, `bestDenVal`, `bestDenErr`, `bestDen_record` (`lem:record`, §2)
- `nearestNeighborDist`, `numNearestNeighborDists`, `truncMinErr`
  (`eq:distance-def`, `eq:g-def`, §5)
- `approxErr_map`, `bestDen_map`, `nearestNeighborDist_map`,
  `numNearestNeighborDists_map` (§1 Remark)

## Source correspondence

- `9distancesShulga.tex`:
  - Section 1 (`eq:distance-def`, `eq:g-def`, `Remark`): `nearestNeighborDist`,
    `numNearestNeighborDists`, linear-isometry invariance lemmas.
  - Section 2 (`eq:best-def`, `lem:record`): `approxErr`, `bestDen`, `bestDen_record`.
  - Section 5: `truncMinErr`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_01443

open Metric Module Set Submodule
open scoped RealInnerProductSpace

section ApproximationError

variable {V : Type*} [NormedAddCommGroup V]

/-- Lattice approximation error $\rho(q) = \inf_{p \in \mathcal{L}} \|q\alpha - p\|$. -/
@[expose]
noncomputable def approxErr (L : Submodule ℤ V) (α : V) (q : ℕ) : ℝ :=
  sInf (Set.range fun p : L ↦ ‖(q : ℤ) • α - (p : V)‖)

/-- Unfolding identity for `approxErr`. -/
theorem approxErr_def (L : Submodule ℤ V) (α : V) (q : ℕ) :
    approxErr L α q = sInf (Set.range fun p : L ↦ ‖(q : ℤ) • α - (p : V)‖) := rfl

/-- `approxErr L α q` is nonnegative. -/
theorem approxErr_nonneg (L : Submodule ℤ V) (α : V) (q : ℕ) :
    0 ≤ approxErr L α q :=
  approxErr_def L α q ▸ Real.sInf_nonneg (Set.forall_mem_range.mpr fun _ ↦ norm_nonneg _)

/-- Every lattice element `p ∈ L` satisfies `approxErr L α q ≤ ‖(q : ℤ) • α - p‖`. -/
theorem approxErr_le {L : Submodule ℤ V} (α : V) (q : ℕ) {p : V} (hp : p ∈ L) :
    approxErr L α q ≤ ‖(q : ℤ) • α - p‖ := by
  rw [approxErr_def]
  exact csInf_le ⟨0, Set.forall_mem_range.mpr fun _ ↦ norm_nonneg _⟩ ⟨⟨p, hp⟩, rfl⟩

/-- `approxErr L α q` is bounded above by `‖(q : ℤ) • α‖`. -/
theorem approxErr_le_norm (L : Submodule ℤ V) (α : V) (q : ℕ) :
    approxErr L α q ≤ ‖(q : ℤ) • α‖ := by
  simpa using approxErr_le α q L.zero_mem

/-- For any discrete subgroup `L` in a finite-dimensional real inner-product space, the lattice
approximation error `approxErr L α q` is attained by some `p ∈ L`. -/
theorem exists_mem_approxErr_eq [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (L : Submodule ℤ V) [DiscreteTopology L] (α : V) (q : ℕ) :
    ∃ p ∈ L, ‖(q : ℤ) • α - p‖ = approxErr L α q := by
  classical
  let R : ℝ := ‖(q : ℤ) • α‖
  let S : Set V := closedBall (0 : V) (2 * R) ∩ (L : Set V)
  have hS_fin : S.Finite := L.toAddSubgroup.finite_inter isBounded_closedBall
  have h0S : (0 : V) ∈ S := mem_inter (mem_closedBall_self (by dsimp [R]; positivity)) L.zero_mem
  obtain ⟨p₀, hp₀S, hp₀min⟩ :=
    Set.exists_min_image S (fun p : V ↦ ‖(q : ℤ) • α - p‖) hS_fin ⟨0, h0S⟩
  refine ⟨p₀, hp₀S.2, le_antisymm ?_ (approxErr_le α q hp₀S.2)⟩
  rw [approxErr_def]
  refine le_csInf (Set.range_nonempty _) ?_
  rintro _ ⟨⟨p, hpL⟩, rfl⟩
  by_cases hpR : ‖(q : ℤ) • α - p‖ ≤ R
  · have hp_norm : ‖p‖ ≤ 2 * R := by
      calc ‖p‖ = ‖(q : ℤ) • α - ((q : ℤ) • α - p)‖ := by rw [sub_sub_cancel]
        _ ≤ ‖(q : ℤ) • α‖ + ‖(q : ℤ) • α - p‖ := norm_sub_le _ _
        _ ≤ R + R := add_le_add le_rfl hpR
        _ = 2 * R := by ring
    exact hp₀min p ⟨mem_closedBall_zero_iff.mpr hp_norm, hpL⟩
  · have h0_le : ‖(q : ℤ) • α - p₀‖ ≤ R := by
      simpa [R] using hp₀min 0 h0S
    exact h0_le.trans (le_of_not_ge hpR)

/-- `approxErr L α q = 0` if and only if `(q : ℤ) • α ∈ L`. -/
theorem approxErr_eq_zero_iff [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (L : Submodule ℤ V) [DiscreteTopology L] (α : V) (q : ℕ) :
    approxErr L α q = 0 ↔ (q : ℤ) • α ∈ L := by
  refine ⟨fun h0 ↦ ?_, fun hmem ↦ ?_⟩
  · obtain ⟨p, hpL, hpeq⟩ := exists_mem_approxErr_eq L α q
    rw [h0, norm_eq_zero, sub_eq_zero] at hpeq
    rwa [hpeq]
  · exact le_antisymm (by simpa using approxErr_le α q hmem) (approxErr_nonneg L α q)

/-- `0 < approxErr L α q` if and only if `(q : ℤ) • α ∉ L`. -/
theorem approxErr_pos_iff [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (L : Submodule ℤ V) [DiscreteTopology L] (α : V) (q : ℕ) :
    0 < approxErr L α q ↔ (q : ℤ) • α ∉ L := by
  have hnn := approxErr_nonneg L α q
  rw [← approxErr_eq_zero_iff L α q]
  exact ⟨fun h he ↦ h.ne' he, fun h ↦ lt_of_le_of_ne hnn (Ne.symm h)⟩

/-- Integer shift invariance: `approxErr L α k.natAbs ≤ ‖k • α + p‖` for any `k : ℤ` and
`p ∈ L`. -/
theorem approxErr_natAbs_le (L : Submodule ℤ V) (α : V) (k : ℤ) {p : V} (hp : p ∈ L) :
    approxErr L α k.natAbs ≤ ‖k • α + p‖ := by
  rcases Int.natAbs_eq k with hk | hk
  · have hle := approxErr_le α k.natAbs (L.neg_mem hp)
    simpa [← hk, sub_neg_eq_add] using hle
  · have hle := approxErr_le α k.natAbs hp
    have heq : ‖(k.natAbs : ℤ) • α - p‖ = ‖k • α + p‖ := by
      rw [← norm_neg]; congr 1
      conv_rhs => rw [hk, neg_zsmul]
      abel
    exact heq ▸ hle

/-- Attainment of `approxErr L α k.natAbs` in additive sign form `k • α + p`. -/
theorem exists_mem_approxErr_natAbs_eq [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (L : Submodule ℤ V) [DiscreteTopology L] (α : V) (k : ℤ) :
    ∃ p ∈ L, ‖k • α + p‖ = approxErr L α k.natAbs := by
  obtain ⟨p, hpL, hpeq⟩ := exists_mem_approxErr_eq L α k.natAbs
  rcases Int.natAbs_eq k with hk | hk
  · refine ⟨-p, L.neg_mem hpL, ?_⟩
    simpa [← hk, sub_eq_add_neg] using hpeq
  · refine ⟨p, hpL, ?_⟩
    rw [← hpeq, ← norm_neg]; congr 1
    conv_lhs => rw [hk, neg_zsmul]
    abel

/-- Lattice-periodicity upper bound: `approxErr L α q ≤ ‖(q : ℤ) • α + p‖` for any `p ∈ L`. -/
theorem approxErr_le_add (L : Submodule ℤ V) (α : V) (q : ℕ) {p : V} (hp : p ∈ L) :
    approxErr L α q ≤ ‖(q : ℤ) • α + p‖ := by
  simpa [sub_neg_eq_add] using approxErr_le α q (L.neg_mem hp)

/-- At `q = 0`, `approxErr L α 0 = 0`. -/
@[simp]
theorem approxErr_zero (L : Submodule ℤ V) (α : V) : approxErr L α 0 = 0 :=
  le_antisymm (by simpa using approxErr_le α 0 L.zero_mem) (approxErr_nonneg L α 0)

end ApproximationError

section BestApproxDenominators

variable {V : Type*} [NormedAddCommGroup V]

/-- The 1-indexed sequence of best simultaneous approximation denominators $q_1 < q_2 < \cdots$:
`bestDen L α 0 = none`, `bestDen L α 1 = some 1`, and for `n ≥ 1`, `bestDen L α (n + 1)` is the
least integer `q' > q_n` with `approxErr L α q' < approxErr L α q_n` when one exists. -/
@[expose]
noncomputable def bestDen (L : Submodule ℤ V) (α : V) : ℕ → Option ℕ
  | 0 => none
  | 1 => some 1
  | n + 2 =>
      match bestDen L α (n + 1) with
      | none => none
      | some q => by
          classical
          exact if h : ∃ q', q < q' ∧ approxErr L α q' < approxErr L α q then
            some (Nat.find h)
          else none

/-- Totalized convenience accessor returning the `n`-th best denominator (only used under an
explicit `(bestDen L α n).isSome` or `bestDen L α n = some q` hypothesis). -/
@[expose]
noncomputable def bestDenVal (L : Submodule ℤ V) (α : V) (n : ℕ) : ℕ :=
  (bestDen L α n).getD 0

/-- Error $r_n = \rho(q_n)$ at the `n`-th best approximation denominator (only used when
`bestDen L α n` is `some`). -/
@[expose]
noncomputable def bestDenErr (L : Submodule ℤ V) (α : V) (n : ℕ) : ℝ :=
  approxErr L α (bestDenVal L α n)

/-- Unfolding lemma for `bestDenVal`. -/
theorem bestDenVal_def (L : Submodule ℤ V) (α : V) (n : ℕ) :
    bestDenVal L α n = (bestDen L α n).getD 0 := rfl

/-- Unfolding lemma for `bestDenErr`. -/
theorem bestDenErr_def (L : Submodule ℤ V) (α : V) (n : ℕ) :
    bestDenErr L α n = approxErr L α (bestDenVal L α n) := rfl

/-- At index `0`, `bestDen L α 0 = none`. -/
@[simp]
theorem bestDen_zero (L : Submodule ℤ V) (α : V) : bestDen L α 0 = none := rfl

/-- At index `1`, `bestDen L α 1 = some 1` (`eq:best-def`). -/
@[simp]
theorem bestDen_one (L : Submodule ℤ V) (α : V) : bestDen L α 1 = some 1 := rfl

/-- `bestDenVal L α 1 = 1`. -/
@[simp]
theorem bestDenVal_one (L : Submodule ℤ V) (α : V) : bestDenVal L α 1 = 1 := rfl

/-- Characterization of `bestDen L α n = some (bestDenVal L α n)`. -/
theorem bestDen_eq_some_bestDenVal_iff (L : Submodule ℤ V) (α : V) (n : ℕ) :
    bestDen L α n = some (bestDenVal L α n) ↔ (bestDen L α n).isSome := by
  cases h : bestDen L α n with
  | none => simp [bestDenVal, h]
  | some q => simp [bestDenVal, h]

/-- If `bestDen L α n = some q`, then `bestDenVal L α n = q`. -/
theorem bestDenVal_eq_of_eq_some {L : Submodule ℤ V} {α : V} {n q : ℕ}
    (h : bestDen L α n = some q) : bestDenVal L α n = q := by
  simp [bestDenVal, h]

/-- Step equation for `bestDen L α (n + 1)` when `1 ≤ n`. -/
theorem bestDen_succ {L : Submodule ℤ V} {α : V} {n : ℕ} (hn : 1 ≤ n) :
    bestDen L α (n + 1) =
      match bestDen L α n with
      | none => none
      | some q => by
          classical
          exact if h : ∃ q', q < q' ∧ approxErr L α q' < approxErr L α q then
            some (Nat.find h)
          else none := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rfl

/-- If `bestDen L α (n + 1)` is defined and `1 ≤ n`, then `bestDen L α n` is defined. -/
theorem bestDen_isSome_pred {L : Submodule ℤ V} {α : V} {n : ℕ} (hn : 1 ≤ n)
    (hdef : (bestDen L α (n + 1)).isSome) : (bestDen L α n).isSome := by
  rw [bestDen_succ hn] at hdef
  cases h : bestDen L α n with
  | none => simp [h] at hdef
  | some _ => simp

/-- Downward propagation of definedness: for `1 ≤ m ≤ k`, `(bestDen L α k).isSome` implies
`(bestDen L α m).isSome`. -/
theorem bestDen_isSome_of_le {L : Submodule ℤ V} {α : V} {m k : ℕ} (hm : 1 ≤ m) (hmk : m ≤ k)
    (hk : (bestDen L α k).isSome) : (bestDen L α m).isSome := by
  induction k with
  | zero => omega
  | succ k ih =>
      rcases eq_or_lt_of_le hmk with rfl | hlt
      · exact hk
      · exact ih (Nat.lt_succ_iff.mp hlt) (bestDen_isSome_pred (by omega) hk)

/-- Specification of `bestDen L α (n + 1) = some q'`: if `bestDen L α n = some q` and `1 ≤ n`,
then `q < q'`, `approxErr L α q' < approxErr L α q`, and every `t` with `q < t < q'` has
`approxErr L α q ≤ approxErr L α t`. -/
theorem bestDen_succ_spec {L : Submodule ℤ V} {α : V} {n q q' : ℕ} (hn : 1 ≤ n)
    (h1 : bestDen L α n = some q) (h2 : bestDen L α (n + 1) = some q') :
    q < q' ∧ approxErr L α q' < approxErr L α q ∧
      ∀ t, q < t → t < q' → approxErr L α q ≤ approxErr L α t := by
  classical
  rw [bestDen_succ hn, h1] at h2
  dsimp only at h2
  split_ifs at h2 with h
  have hq' : q' = Nat.find h := Option.some.inj h2.symm
  subst hq'
  have hspec := Nat.find_spec h
  refine ⟨hspec.1, hspec.2, fun t hqt htq' ↦ ?_⟩
  by_contra hlt
  exact Nat.find_min h htq' ⟨hqt, not_le.mp hlt⟩

/-- If `bestDen L α n = some q` and `1 ≤ n`, then `1 ≤ q`. -/
theorem one_le_of_bestDen_eq_some {L : Submodule ℤ V} {α : V} :
    ∀ {n q : ℕ}, 1 ≤ n → bestDen L α n = some q → 1 ≤ q
  | 0, _, hn, _ => by omega
  | 1, q, _, h => by simp at h; omega
  | n + 2, q, _, h => by
      have hpred : (bestDen L α (n + 1)).isSome :=
        bestDen_isSome_pred (by omega) (by simp [h])
      obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp hpred
      have hp1 := one_le_of_bestDen_eq_some (by omega) hp
      have hspec := bestDen_succ_spec (by omega) hp h
      omega

/-- Strict monotonicity of best approximation denominators whenever defined. -/
theorem bestDen_lt_of_lt {L : Submodule ℤ V} {α : V} {i j qi qj : ℕ}
    (hi : 1 ≤ i) (hij : i < j) (hqi : bestDen L α i = some qi)
    (hqj : bestDen L α j = some qj) : qi < qj := by
  induction j generalizing qj with
  | zero => omega
  | succ k ih =>
      have hk1 : 1 ≤ k := by omega
      have hk_some : (bestDen L α k).isSome := bestDen_isSome_pred hk1 (by simp [hqj])
      obtain ⟨qk, hqk⟩ := Option.isSome_iff_exists.mp hk_some
      have hstep := (bestDen_succ_spec hk1 hqk hqj).1
      rcases Nat.lt_succ_iff_lt_or_eq.mp hij with hlt | rfl
      · exact (ih hlt hqk).trans hstep
      · have : qk = qi := Option.some.inj (hqk.symm.trans hqi)
        omega

/-- Strict decrease of approximation errors along best approximation denominators. -/
theorem approxErr_bestDen_gt_of_lt {L : Submodule ℤ V} {α : V} {i j qi qj : ℕ}
    (hi : 1 ≤ i) (hij : i < j) (hqi : bestDen L α i = some qi)
    (hqj : bestDen L α j = some qj) : approxErr L α qj < approxErr L α qi := by
  induction j generalizing qj with
  | zero => omega
  | succ k ih =>
      have hk1 : 1 ≤ k := by omega
      have hk_some : (bestDen L α k).isSome := bestDen_isSome_pred hk1 (by simp [hqj])
      obtain ⟨qk, hqk⟩ := Option.isSome_iff_exists.mp hk_some
      have hstep := (bestDen_succ_spec hk1 hqk hqj).2.1
      rcases Nat.lt_succ_iff_lt_or_eq.mp hij with hlt | rfl
      · exact hstep.trans (ih hlt hqk)
      · have : qk = qi := Option.some.inj (hqk.symm.trans hqi)
        rwa [← this]

/-- Record property (`lem:record` in §2): for every defined best denominator `q_n` and every
integer `q` with `1 ≤ q < q_n`, `approxErr L α q_n < approxErr L α q`. -/
theorem bestDen_record {L : Submodule ℤ V} {α : V} :
    ∀ {n qn q : ℕ}, bestDen L α n = some qn → 1 ≤ q → q < qn →
      approxErr L α qn < approxErr L α q
  | 0, _, _, h, _, _ => by simp at h
  | 1, qn, q, h, hq1, hqqn => by
      simp only [bestDen_one, Option.some.injEq] at h
      omega
  | n + 2, qn, q, h, hq1, hqqn => by
      have hpred : (bestDen L α (n + 1)).isSome :=
        bestDen_isSome_pred (by omega) (by simp [h])
      obtain ⟨qp, hqp⟩ := Option.isSome_iff_exists.mp hpred
      obtain ⟨_, hstep, hmin⟩ := bestDen_succ_spec (by omega) hqp h
      rcases lt_trichotomy q qp with hlt | rfl | hgt
      · exact hstep.trans (bestDen_record hqp hq1 hlt)
      · exact hstep
      · exact hstep.trans_le (hmin q hgt hqqn)

/-- Version of `bestDen_record` using `bestDenVal`: if `bestDen L α n` is defined and
`1 ≤ q < bestDenVal L α n`, then `bestDenErr L α n < approxErr L α q`. -/
theorem bestDenErr_lt_approxErr {L : Submodule ℤ V} {α : V} {n q : ℕ}
    (hdef : (bestDen L α n).isSome) (hq1 : 1 ≤ q) (hqlt : q < bestDenVal L α n) :
    bestDenErr L α n < approxErr L α q := by
  rw [bestDenErr_def]
  exact bestDen_record ((bestDen_eq_some_bestDenVal_iff L α n).mpr hdef) hq1 hqlt

/-- Existence of next best denominator: if `1 ≤ n`, `bestDen L α n = some q`, and there is
some `q' > q` with `approxErr L α q' < approxErr L α q`, then `bestDen L α (n + 1)` is `some`. -/
theorem bestDen_succ_isSome_iff {L : Submodule ℤ V} {α : V} {n q : ℕ} (hn : 1 ≤ n)
    (hq : bestDen L α n = some q) :
    (bestDen L α (n + 1)).isSome ↔ ∃ q', q < q' ∧ approxErr L α q' < approxErr L α q := by
  classical
  rw [bestDen_succ hn, hq]
  dsimp only
  split_ifs with h <;> simp [h]

/-- Finite-prefix recognition lemma: if `qs` is a nonempty list with head `1`, strictly increasing,
and consecutive pairs `(a, b)` satisfy `approxErr L α b < approxErr L α a` while intermediate
integers `t ∈ (a, b)` have `approxErr L α a ≤ approxErr L α t`, then for every index
`k < qs.length`, `bestDen L α (k + 1) = some qs[k]`. -/
theorem bestDen_eq_of_strictRecordList {L : Submodule ℤ V} {α : V} (qs : List ℕ)
    (hne : qs ≠ [])
    (hhead : qs[0]'(Nat.pos_of_ne_zero (List.length_pos_iff.mpr hne |> Nat.ne_zero_of_lt)) = 1)
    (hchain : ∀ i (hi : i + 1 < qs.length),
      qs[i] < qs[i + 1] ∧
      approxErr L α qs[i + 1] < approxErr L α qs[i] ∧
      ∀ t, qs[i] < t → t < qs[i + 1] → approxErr L α qs[i] ≤ approxErr L α t) :
    ∀ k (hk : k < qs.length), bestDen L α (k + 1) = some qs[k] := by
  classical
  intro k
  induction k with
  | zero =>
      intro hk
      rw [hhead]
      rfl
  | succ k ih =>
      intro hk
      have hk0 : k < qs.length := Nat.lt_of_succ_lt hk
      have ihk := ih hk0
      obtain ⟨hlt, herr, hmid⟩ := hchain k hk
      rw [bestDen_succ (by omega : 1 ≤ k + 1), ihk]
      have hex : ∃ q', qs[k] < q' ∧ approxErr L α q' < approxErr L α qs[k] :=
        ⟨qs[k + 1], hlt, herr⟩
      dsimp only
      split_ifs
      congr 1
      refine le_antisymm (Nat.find_min' hex ⟨hlt, herr⟩) ?_
      by_contra hlt_find
      have hspec := Nat.find_spec hex
      have hle := hmid (Nat.find hex) hspec.1 (not_le.mp hlt_find)
      exact (not_le_of_gt hspec.2) hle

/-- Completeness of a finite record list up to `M`: under the hypotheses of
`bestDen_eq_of_strictRecordList` plus no strict improvement in `(qs.getLast, M]`, any defined
`bestDen L α j = some q` with `q ≤ M` satisfies `j ≤ qs.length` and `q = qs[j - 1]`. -/
theorem bestDen_mem_of_strictRecordList_le {L : Submodule ℤ V} {α : V} (qs : List ℕ)
    (hne : qs ≠ [])
    (hhead : qs[0]'(Nat.pos_of_ne_zero (List.length_pos_iff.mpr hne |> Nat.ne_zero_of_lt)) = 1)
    (hchain : ∀ i (hi : i + 1 < qs.length),
      qs[i] < qs[i + 1] ∧
      approxErr L α qs[i + 1] < approxErr L α qs[i] ∧
      ∀ t, qs[i] < t → t < qs[i + 1] → approxErr L α qs[i] ≤ approxErr L α t)
    {M : ℕ} (htail : ∀ t, qs.getLast hne < t → t ≤ M →
      approxErr L α (qs.getLast hne) ≤ approxErr L α t)
    {j q : ℕ} (hj : bestDen L α j = some q) (hqM : q ≤ M) :
    1 ≤ j ∧ ∃ hjl : j - 1 < qs.length, q = qs[j - 1] := by
  have hj1 : 1 ≤ j := by
    by_contra hj0
    obtain rfl : j = 0 := by omega
    simp at hj
  refine ⟨hj1, ?_⟩
  by_cases hlt : j - 1 < qs.length
  · refine ⟨hlt, ?_⟩
    have hrec := bestDen_eq_of_strictRecordList qs hne hhead hchain (j - 1) hlt
    rw [show j - 1 + 1 = j by omega] at hrec
    exact Option.some.inj (hj.symm.trans hrec)
  · exfalso
    have hlen : qs.length ≤ j - 1 := not_lt.mp hlt
    have hlast_idx : qs.length - 1 < qs.length :=
      Nat.sub_lt (List.length_pos_iff.mpr hne) Nat.one_pos
    have hlast := bestDen_eq_of_strictRecordList qs hne hhead hchain (qs.length - 1) hlast_idx
    have hlast_eq : qs[qs.length - 1] = qs.getLast hne := (List.getLast_eq_getElem hne).symm
    rw [hlast_eq, show qs.length - 1 + 1 = qs.length by
      exact Nat.sub_add_cancel (List.length_pos_iff.mpr hne)] at hlast
    have hj_gt : qs.length < j := by omega
    have hq_gt : qs.getLast hne < q := bestDen_lt_of_lt (List.length_pos_iff.mpr hne) hj_gt hlast hj
    have herr_lt : approxErr L α q < approxErr L α (qs.getLast hne) :=
      approxErr_bestDen_gt_of_lt (List.length_pos_iff.mpr hne) hj_gt hlast hj
    exact (not_le_of_gt herr_lt) (htail q hq_gt hqM)

end BestApproxDenominators

section NearestNeighborDistances

variable {V : Type*} [NormedAddCommGroup V]

/-- The set of positive norms `‖(m - n) • α + l‖` with `1 ≤ m ≤ N` and `l ∈ L` appearing in
`eq:distance-def`. -/
@[expose]
def nnDiffSet (L : Submodule ℤ V) (α : V) (N n : ℕ) : Set ℝ :=
  {r : ℝ | ∃ m ∈ Set.Icc 1 N, ∃ l ∈ L,
    ((m : ℤ) - (n : ℤ)) • α + l ≠ 0 ∧ r = ‖((m : ℤ) - (n : ℤ)) • α + l‖}

/-- Membership characterization for `nnDiffSet`. -/
@[simp]
theorem mem_nnDiffSet_iff {L : Submodule ℤ V} {α : V} {N n : ℕ} {r : ℝ} :
    r ∈ nnDiffSet L α N n ↔ ∃ m ∈ Set.Icc 1 N, ∃ l ∈ L,
      ((m : ℤ) - (n : ℤ)) • α + l ≠ 0 ∧ r = ‖((m : ℤ) - (n : ℤ)) • α + l‖ := Iff.rfl

/-- Nearest-neighbour distance $\delta_{n,N}$ (`eq:distance-def` in §1). -/
@[expose]
noncomputable def nearestNeighborDist (L : Submodule ℤ V) (α : V) (N n : ℕ) : ℝ :=
  sInf (nnDiffSet L α N n)

/-- Unfolding identity for `nearestNeighborDist`. -/
theorem nearestNeighborDist_def (L : Submodule ℤ V) (α : V) (N n : ℕ) :
    nearestNeighborDist L α N n = sInf (nnDiffSet L α N n) := rfl

/-- Number $g_N(\alpha, \mathcal{L})$ of distinct nearest-neighbour distances among the first `N`
orbit points (`eq:g-def` in §1). -/
@[expose]
noncomputable def numNearestNeighborDists (L : Submodule ℤ V) (α : V) (N : ℕ) : ℕ :=
  ((nearestNeighborDist L α N) '' Set.Icc 1 N).ncard

/-- Unfolding identity for `numNearestNeighborDists`. -/
theorem numNearestNeighborDists_def (L : Submodule ℤ V) (α : V) (N : ℕ) :
    numNearestNeighborDists L α N = ((nearestNeighborDist L α N) '' Set.Icc 1 N).ncard := rfl

/-- Every element of `nnDiffSet` is strictly positive. -/
theorem pos_of_mem_nnDiffSet {L : Submodule ℤ V} {α : V} {N n : ℕ} {r : ℝ}
    (hr : r ∈ nnDiffSet L α N n) : 0 < r := by
  obtain ⟨_, _, _, _, hne, rfl⟩ := hr
  exact norm_pos_iff.mpr hne

/-- `nnDiffSet` is bounded below by `0`. -/
theorem bddBelow_nnDiffSet (L : Submodule ℤ V) (α : V) (N n : ℕ) :
    BddBelow (nnDiffSet L α N n) :=
  ⟨0, fun _ hr ↦ (pos_of_mem_nnDiffSet hr).le⟩

/-- When `1 ≤ Module.finrank ℝ V` and `1 ≤ n ≤ N`, `nnDiffSet L α N n` is nonempty and attains its
minimum at a strictly positive value. -/
theorem exists_mem_nearestNeighborDist_eq [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (hd : 1 ≤ Module.finrank ℝ V)
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L] (α : V) {N n : ℕ}
    (hn1 : 1 ≤ n) (hnN : n ≤ N) :
    nearestNeighborDist L α N n ∈ nnDiffSet L α N n ∧
      0 < nearestNeighborDist L α N n := by
  classical
  have : Nontrivial V := Module.finrank_pos_iff.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one hd)
  have hne_bot : L ≠ ⊥ := fun hbot ↦ by
    have hsp := IsZLattice.span_top (K := ℝ) (L := L)
    simp [hbot] at hsp
  obtain ⟨l₀, hl₀L, hl₀0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
  have hl₀_mem : ‖l₀‖ ∈ nnDiffSet L α N n :=
    ⟨n, ⟨hn1, hnN⟩, l₀, hl₀L, by simpa using hl₀0, by simp⟩
  let R : ℝ := ‖l₀‖ + (N : ℝ) * ‖α‖
  have hS_fin : (closedBall (0 : V) R ∩ (L : Set V)).Finite :=
    L.toAddSubgroup.finite_inter isBounded_closedBall
  let cand : Set ℝ :=
    {r : ℝ | ∃ m ∈ Set.Icc 1 N, ∃ l ∈ closedBall (0 : V) R ∩ (L : Set V),
      ((m : ℤ) - (n : ℤ)) • α + l ≠ 0 ∧ r = ‖((m : ℤ) - (n : ℤ)) • α + l‖}
  have hcand_fin : cand.Finite := by
    let f : ℕ × V → ℝ := fun p ↦ ‖((p.1 : ℤ) - (n : ℤ)) • α + p.2‖
    refine ((Set.finite_Icc 1 N).prod hS_fin |>.image f).subset ?_
    rintro r ⟨m, hm, l, hl, _, rfl⟩
    exact ⟨(m, l), ⟨hm, hl⟩, rfl⟩
  have hl₀_R : ‖l₀‖ ≤ R := by
    dsimp [R]
    linarith [mul_nonneg (Nat.cast_nonneg N) (norm_nonneg α)]
  have hl₀_cand : ‖l₀‖ ∈ cand :=
    ⟨n, ⟨hn1, hnN⟩, l₀, ⟨mem_closedBall_zero_iff.mpr hl₀_R, hl₀L⟩, by simpa using hl₀0, by simp⟩
  obtain ⟨r₀, hr₀cand, hr₀min⟩ := Set.exists_min_image cand id hcand_fin ⟨‖l₀‖, hl₀_cand⟩
  have hr₀_mem : r₀ ∈ nnDiffSet L α N n := by
    obtain ⟨m, hm, l, hl, hne, rfl⟩ := hr₀cand
    exact ⟨m, hm, l, hl.2, hne, rfl⟩
  have hr₀_eq : nearestNeighborDist L α N n = r₀ := by
    refine le_antisymm (csInf_le (bddBelow_nnDiffSet L α N n) hr₀_mem) ?_
    refine le_csInf ⟨‖l₀‖, hl₀_mem⟩ ?_
    rintro r ⟨m, hm, l, hlL, hne, rfl⟩
    by_cases hle : ‖((m : ℤ) - (n : ℤ)) • α + l‖ ≤ ‖l₀‖
    · have hl_norm : ‖l‖ ≤ R := by
        have hdiff_le : ‖((m : ℤ) - (n : ℤ)) • α‖ ≤ (N : ℝ) * ‖α‖ := by
          rw [← Int.cast_smul_eq_zsmul ℝ ((m : ℤ) - (n : ℤ)) α, norm_smul, Real.norm_eq_abs]
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg α)
          have hm1 : 1 ≤ m := hm.1
          have hmN : m ≤ N := hm.2
          rw [abs_le]
          push_cast
          constructor <;> linarith [show (m : ℝ) ≤ N by exact_mod_cast hmN,
            show (n : ℝ) ≤ N by exact_mod_cast hnN,
            show (1 : ℝ) ≤ m by exact_mod_cast hm1,
            show (1 : ℝ) ≤ n by exact_mod_cast hn1]
        calc ‖l‖ = ‖(((m : ℤ) - (n : ℤ)) • α + l) - ((m : ℤ) - (n : ℤ)) • α‖ := by
              rw [add_sub_cancel_left]
          _ ≤ ‖((m : ℤ) - (n : ℤ)) • α + l‖ + ‖((m : ℤ) - (n : ℤ)) • α‖ := norm_sub_le _ _
          _ ≤ ‖l₀‖ + (N : ℝ) * ‖α‖ := add_le_add hle hdiff_le
      exact hr₀min _ ⟨m, hm, l, ⟨mem_closedBall_zero_iff.mpr hl_norm, hlL⟩, hne, rfl⟩
    · exact (hr₀min _ hl₀_cand).trans (le_of_not_ge hle)
  rw [hr₀_eq]
  exact ⟨hr₀_mem, pos_of_mem_nnDiffSet hr₀_mem⟩

/-- Every admissible displacement norm bounds `nearestNeighborDist` from above. -/
theorem nearestNeighborDist_le {L : Submodule ℤ V} {α : V} {N n m : ℕ}
    (hm : m ∈ Set.Icc 1 N) {l : V} (hl : l ∈ L)
    (hne : ((m : ℤ) - (n : ℤ)) • α + l ≠ 0) :
    nearestNeighborDist L α N n ≤ ‖((m : ℤ) - (n : ℤ)) • α + l‖ :=
  csInf_le (bddBelow_nnDiffSet L α N n) ⟨m, hm, l, hl, hne, rfl⟩

/-- `nearestNeighborDist` is strictly positive for `1 ≤ n ≤ N` in positive dimension. -/
theorem nearestNeighborDist_pos [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (hd : 1 ≤ Module.finrank ℝ V)
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L] (α : V) {N n : ℕ}
    (hn1 : 1 ≤ n) (hnN : n ≤ N) :
    0 < nearestNeighborDist L α N n :=
  (exists_mem_nearestNeighborDist_eq hd L α hn1 hnN).2

/-- If `∀ x ∈ nnDiffSet L α N n, r ≤ x` and `1 ≤ n ≤ N`, `1 ≤ Module.finrank ℝ V`, then
`r ≤ nearestNeighborDist L α N n`. -/
theorem le_nearestNeighborDist [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (hd : 1 ≤ Module.finrank ℝ V)
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L] (α : V) {N n : ℕ}
    (hn1 : 1 ≤ n) (hnN : n ≤ N) {r : ℝ}
    (hr : ∀ x ∈ nnDiffSet L α N n, r ≤ x) :
    r ≤ nearestNeighborDist L α N n :=
  hr _ (exists_mem_nearestNeighborDist_eq hd L α hn1 hnN).1

/-- For `N ≥ 1`, `numNearestNeighborDists L α N ≥ 1`. -/
theorem numNearestNeighborDists_pos (L : Submodule ℤ V) (α : V) {N : ℕ} (hN : 1 ≤ N) :
    1 ≤ numNearestNeighborDists L α N := by
  rw [numNearestNeighborDists_def]
  exact Set.ncard_pos ((Set.finite_Icc 1 N).image _) |>.mpr
    ⟨_, 1, ⟨le_rfl, hN⟩, rfl⟩

/-- Truncated minimum approximation error $\psi(m) = \min_{1 \le q \le m} \rho(q)$ (§5). -/
@[expose]
noncomputable def truncMinErr (L : Submodule ℤ V) (α : V) (m : ℕ) : ℝ :=
  sInf ((approxErr L α) '' Set.Icc 1 m)

/-- Unfolding identity for `truncMinErr`. -/
theorem truncMinErr_def (L : Submodule ℤ V) (α : V) (m : ℕ) :
    truncMinErr L α m = sInf ((approxErr L α) '' Set.Icc 1 m) := rfl

/-- `truncMinErr L α m ≤ approxErr L α q` whenever `1 ≤ q ≤ m`. -/
theorem truncMinErr_le {L : Submodule ℤ V} {α : V} {m q : ℕ} (hq1 : 1 ≤ q) (hqm : q ≤ m) :
    truncMinErr L α m ≤ approxErr L α q :=
  csInf_le ⟨0, by rintro _ ⟨_, _, rfl⟩; exact approxErr_nonneg L α _⟩ ⟨q, ⟨hq1, hqm⟩, rfl⟩

/-- `truncMinErr L α m` is attained on `Set.Icc 1 m` when `1 ≤ m`. -/
theorem exists_mem_truncMinErr_eq (L : Submodule ℤ V) (α : V) {m : ℕ} (hm : 1 ≤ m) :
    ∃ q ∈ Set.Icc 1 m, approxErr L α q = truncMinErr L α m := by
  obtain ⟨q, hq, hqmin⟩ :=
    Set.exists_min_image (Set.Icc 1 m) (approxErr L α) (Set.finite_Icc 1 m) ⟨1, le_rfl, hm⟩
  refine ⟨q, hq, le_antisymm ?_ (truncMinErr_le hq.1 hq.2)⟩
  exact le_csInf ⟨approxErr L α 1, 1, ⟨le_rfl, hm⟩, rfl⟩
    (by rintro _ ⟨t, ht, rfl⟩; exact hqmin t ht)

/-- Antitonicity of `truncMinErr` for `1 ≤ m₁ ≤ m₂`. -/
theorem truncMinErr_antitone (L : Submodule ℤ V) (α : V) {m₁ m₂ : ℕ}
    (hm1 : 1 ≤ m₁) (h12 : m₁ ≤ m₂) :
    truncMinErr L α m₂ ≤ truncMinErr L α m₁ := by
  obtain ⟨q, hq, hqeq⟩ := exists_mem_truncMinErr_eq L α hm1
  rw [← hqeq]
  exact truncMinErr_le hq.1 (hq.2.trans h12)

end NearestNeighborDistances

section IsometryInvariance

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Image of a lattice `L` under a linear isometric equivalence `e : V ≃ₗᵢ[ℝ] W`. -/
noncomputable abbrev mapLattice (e : V ≃ₗᵢ[ℝ] W) (L : Submodule ℤ V) : Submodule ℤ W :=
  ZLattice.comap ℝ L (e.symm.toContinuousLinearEquiv.toLinearMap)

/-- Membership characterization for `mapLattice`. -/
theorem mem_mapLattice_iff (e : V ≃ₗᵢ[ℝ] W) (L : Submodule ℤ V) (y : W) :
    y ∈ mapLattice e L ↔ e.symm y ∈ L := Iff.rfl

/-- `mapLattice e L` is discrete whenever `L` is discrete. -/
theorem discreteTopology_mapLattice (e : V ≃ₗᵢ[ℝ] W) (L : Submodule ℤ V) [DiscreteTopology L] :
    DiscreteTopology (mapLattice e L) :=
  inferInstance

/-- `mapLattice e L` is a full-rank lattice whenever `L` is a full-rank lattice. -/
theorem isZLattice_mapLattice (e : V ≃ₗᵢ[ℝ] W) (L : Submodule ℤ V)
    [DiscreteTopology L] [IsZLattice ℝ L] :
    IsZLattice ℝ (mapLattice e L) :=
  inferInstance

/-- Linear isometry invariance of `approxErr` (§1 Remark). -/
theorem approxErr_map (e : V ≃ₗᵢ[ℝ] W) (L : Submodule ℤ V) (α : V) (q : ℕ) :
    approxErr (mapLattice e L) (e α) q = approxErr L α q := by
  rw [approxErr_def, approxErr_def]
  congr 1
  ext r
  simp only [Set.mem_range, Subtype.exists, mem_mapLattice_iff]
  constructor
  · rintro ⟨w, hw, rfl⟩
    refine ⟨e.symm w, hw, ?_⟩
    rw [← e.symm.norm_map, map_sub, map_zsmul, e.symm_apply_apply]
  · rintro ⟨v, hv, rfl⟩
    refine ⟨e v, by simpa using hv, ?_⟩
    rw [← e.norm_map, map_sub, map_zsmul]

/-- Linear isometry invariance of `bestDen` (§1 Remark). -/
theorem bestDen_map (e : V ≃ₗᵢ[ℝ] W) (L : Submodule ℤ V) (α : V) (n : ℕ) :
    bestDen (mapLattice e L) (e α) n = bestDen L α n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      rcases n with _ | _ | k
      · rfl
      · rfl
      · have hk1 : 1 ≤ k + 1 := by omega
        have hprev : bestDen (mapLattice e L) (e α) (k + 1) = bestDen L α (k + 1) :=
          ih (k + 1) (by omega)
        cases h1 : bestDen (mapLattice e L) (e α) (k + 2) with
        | none =>
            cases h2 : bestDen L α (k + 2) with
            | none => rfl
            | some q2 =>
                exfalso
                have hp2 : (bestDen L α (k + 1)).isSome :=
                  bestDen_isSome_pred hk1 (by simp [h2])
                obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp hp2
                have hq_map : bestDen (mapLattice e L) (e α) (k + 1) = some q := hprev ▸ hq
                have hex := (bestDen_succ_isSome_iff hk1 hq).mp (by simp [h2])
                obtain ⟨q', hqq', herr⟩ := hex
                rw [← approxErr_map e L α q', ← approxErr_map e L α q] at herr
                have hsome := (bestDen_succ_isSome_iff hk1 hq_map).mpr ⟨q', hqq', herr⟩
                simp [h1] at hsome
        | some q1 =>
            have hp1 : (bestDen (mapLattice e L) (e α) (k + 1)).isSome :=
              bestDen_isSome_pred hk1 (by simp [h1])
            obtain ⟨q, hq_map⟩ := Option.isSome_iff_exists.mp hp1
            have hq : bestDen L α (k + 1) = some q := hprev ▸ hq_map
            have hspec1 := bestDen_succ_spec hk1 hq_map h1
            have hex2 : ∃ q', q < q' ∧ approxErr L α q' < approxErr L α q := by
              refine ⟨q1, hspec1.1, ?_⟩
              simpa [approxErr_map] using hspec1.2.1
            have hsome2 := (bestDen_succ_isSome_iff hk1 hq).mpr hex2
            obtain ⟨q2, h2⟩ := Option.isSome_iff_exists.mp hsome2
            have hspec2 := bestDen_succ_spec hk1 hq h2
            have hq1_le_q2 : q1 ≤ q2 := by
              by_contra hlt
              have hle := hspec1.2.2 q2 hspec2.1 (not_le.mp hlt)
              simp_rw [approxErr_map] at hle
              exact (not_le_of_gt hspec2.2.1) hle
            have hq2_le_q1 : q2 ≤ q1 := by
              by_contra hlt
              have hle := hspec2.2.2 q1 hspec1.1 (not_le.mp hlt)
              have herr1 := hspec1.2.1
              simp_rw [approxErr_map] at herr1
              exact (not_le_of_gt herr1) hle
            rw [h2, Nat.le_antisymm hq1_le_q2 hq2_le_q1]

/-- Linear isometry invariance of `nearestNeighborDist` (§1 Remark). -/
theorem nearestNeighborDist_map (e : V ≃ₗᵢ[ℝ] W) (L : Submodule ℤ V) (α : V) (N n : ℕ) :
    nearestNeighborDist (mapLattice e L) (e α) N n = nearestNeighborDist L α N n := by
  rw [nearestNeighborDist_def, nearestNeighborDist_def]
  congr 1
  ext r
  simp only [mem_nnDiffSet_iff, mem_mapLattice_iff]
  constructor
  · rintro ⟨m, hm, w, hw, hne, rfl⟩
    refine ⟨m, hm, e.symm w, hw, ?_, ?_⟩
    · intro h0
      apply hne
      have := congrArg e h0
      simpa using this
    · rw [← e.symm.norm_map, map_add, map_zsmul, e.symm_apply_apply]
  · rintro ⟨m, hm, v, hv, hne, rfl⟩
    refine ⟨m, hm, e v, by simpa using hv, ?_, ?_⟩
    · intro h0
      apply hne
      have := congrArg e.symm h0
      simpa using this
    · rw [← e.norm_map, map_add, map_zsmul]

/-- Linear isometry invariance of `numNearestNeighborDists` (§1 Remark). -/
theorem numNearestNeighborDists_map (e : V ≃ₗᵢ[ℝ] W) (L : Submodule ℤ V) (α : V) (N : ℕ) :
    numNearestNeighborDists (mapLattice e L) (e α) N = numNearestNeighborDists L α N := by
  rw [numNearestNeighborDists_def, numNearestNeighborDists_def]
  simp_rw [nearestNeighborDist_map]

end IsometryInvariance

/-- Every `d`-dimensional real inner-product space admits a linear isometric equivalence to
`EuclideanSpace ℝ (Fin d)` (§1 Remark). -/
theorem nonempty_linearIsometryEquiv_euclideanSpace
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (d : ℕ) (hdim : Module.finrank ℝ V = d) :
    Nonempty (V ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) :=
  ⟨((stdOrthonormalBasis ℝ V).reindex (finCongr hdim)).repr⟩

end Papers.arxiv_2608_01443
