module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oliver Chubet, Niyathi Kukkapalli, Anvi
   Kudaraya, Donald R. Sheehy, "Product Range Search Problem", arXiv:2603.22500,
   https://arxiv.org/abs/2603.22500. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_22500.SingleTreeQueryTime

import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Pairwise
import Mathlib.Data.List.Perm.Basic
import Mathlib.Tactic

/-!
# Query Time Bounds for the `While H ≠ ∅` Single-Tree Product Range Query

Proves the asymptotic query time bound
$2^{O(\delta)} (1 + A/\varepsilon)^{O(\delta)} \log \Delta + k$ for `productRangeQueryWhile`
(the `While H ≠ ∅` algorithm without early exit or root guard), in both ball-covering
(`doublingDim`) and diameter-based (`diamDoublingDim`) doubling dimension.

## Main results

- `productRangeQueryWhile_tree_bounds`: simultaneous max-heap width, output-subtree count,
  iteration, binary-heap operation, and distance-check bounds on any `NetTree` isometric to
  `prodMetric d`.
- `productRangeQueryWhile_time_le`, `productRangeQueryWhile_time_le_maxSpread`: total query work
  $24 (576 (1 + A/\varepsilon))^{4\delta} (\log_2 \Delta + 4) + k$ for `0 < ε ≤ 1` (and
  $24 (576 (1 + A + A/\varepsilon))^{4\delta} (\log_2 \Delta + 4) + k$ unconditionally for all
  `0 < ε` in `productRangeQueryWhile_time_le_of_pos`).
- `productRangeQueryWhile_time_le_diam`, `productRangeQueryWhile_time_le_maxSpread_diam`:
  diameter-doubling versions parameterized by `δ = ∑ i, diamDoublingDim (d i)`.
-/

public section

namespace Papers.arxiv_2603_22500

/-! ### Monotonicity Helpers for `productRangeQueryWhileFuel` -/

private lemma while_maxHeapWidth_ge {P : Type*} {m : ℕ}
    (d : Fin m → MetricSpace P) (q : P) (r : Fin m → ℝ) (ε : ℝ) :
    ∀ (fuel : ℕ) (H out : List (BallTree P)) (iters maxW hOps dChecks : ℕ),
      maxW ≤ (productRangeQueryWhileFuel d q r ε fuel H out iters maxW hOps dChecks).maxHeapWidth
  | 0, H, out, iters, maxW, hOps, dChecks => by
    rw [productRangeQueryWhileFuel_zero]; exact le_max_left _ _
  | fuel + 1, H, out, iters, maxW, hOps, dChecks => by
    by_cases hHnil : H = []
    · subst hHnil; rw [productRangeQueryWhileFuel_nil]
    · obtain ⟨u, rest, hpop, _, _⟩ := popMaxRad_eq_some hHnil
      by_cases hacc : ∀ i : Fin m, @dist P (d i).toDist q u.pt ≤ (1 + ε) * r i - u.rad
      · rw [productRangeQueryWhileFuel_accept d q r ε fuel hpop hacc]
        exact (le_max_left _ _).trans
          (while_maxHeapWidth_ge d q r ε fuel rest (u :: out) _ _ _ _)
      · cases hu : u with
        | leaf p =>
          rw [productRangeQueryWhileFuel_leaf d q r ε fuel (hu ▸ hpop)
            (by simpa [hu] using hacc)]
          exact (le_max_left _ _).trans (while_maxHeapWidth_ge d q r ε fuel rest out _ _ _ _)
        | node p rd s l rt =>
          rw [productRangeQueryWhileFuel_split d q r ε fuel (hu ▸ hpop)
            (by simpa [hu] using hacc)]
          exact (le_max_left _ _).trans
            ((le_max_left _ _).trans (while_maxHeapWidth_ge d q r ε fuel _ out _ _ _ _))

private lemma while_iterations_ge {P : Type*} {m : ℕ}
    (d : Fin m → MetricSpace P) (q : P) (r : Fin m → ℝ) (ε : ℝ) :
    ∀ (fuel : ℕ) (H out : List (BallTree P)) (iters maxW hOps dChecks : ℕ),
      iters ≤ (productRangeQueryWhileFuel d q r ε fuel H out iters maxW hOps dChecks).iterations
  | 0, H, out, iters, maxW, hOps, dChecks => by
    rw [productRangeQueryWhileFuel_zero]
  | fuel + 1, H, out, iters, maxW, hOps, dChecks => by
    by_cases hHnil : H = []
    · subst hHnil; rw [productRangeQueryWhileFuel_nil]
    · obtain ⟨u, rest, hpop, _, _⟩ := popMaxRad_eq_some hHnil
      by_cases hacc : ∀ i : Fin m, @dist P (d i).toDist q u.pt ≤ (1 + ε) * r i - u.rad
      · rw [productRangeQueryWhileFuel_accept d q r ε fuel hpop hacc]
        exact Nat.le_of_succ_le (while_iterations_ge d q r ε fuel rest (u :: out) _ _ _ _)
      · cases hu : u with
        | leaf p =>
          rw [productRangeQueryWhileFuel_leaf d q r ε fuel (hu ▸ hpop)
            (by simpa [hu] using hacc)]
          exact Nat.le_of_succ_le (while_iterations_ge d q r ε fuel rest out _ _ _ _)
        | node p rd s l rt =>
          rw [productRangeQueryWhileFuel_split d q r ε fuel (hu ▸ hpop)
            (by simpa [hu] using hacc)]
          exact Nat.le_of_succ_le (while_iterations_ge d q r ε fuel _ out _ _ _ _)

private lemma while_outLength_ge {P : Type*} {m : ℕ}
    (d : Fin m → MetricSpace P) (q : P) (r : Fin m → ℝ) (ε : ℝ) :
    ∀ (fuel : ℕ) (H out : List (BallTree P)) (iters maxW hOps dChecks : ℕ),
      out.length ≤
        (productRangeQueryWhileFuel d q r ε fuel H out iters maxW hOps dChecks).outNodes.length
  | 0, H, out, iters, maxW, hOps, dChecks => by
    rw [productRangeQueryWhileFuel_zero]; simp
  | fuel + 1, H, out, iters, maxW, hOps, dChecks => by
    by_cases hHnil : H = []
    · subst hHnil; rw [productRangeQueryWhileFuel_nil]
    · obtain ⟨u, rest, hpop, _, _⟩ := popMaxRad_eq_some hHnil
      by_cases hacc : ∀ i : Fin m, @dist P (d i).toDist q u.pt ≤ (1 + ε) * r i - u.rad
      · rw [productRangeQueryWhileFuel_accept d q r ε fuel hpop hacc]
        exact Nat.le_of_succ_le
          (while_outLength_ge d q r ε fuel rest (u :: out) _ _ _ _)
      · cases hu : u with
        | leaf p =>
          rw [productRangeQueryWhileFuel_leaf d q r ε fuel (hu ▸ hpop)
            (by simpa [hu] using hacc)]
          exact while_outLength_ge d q r ε fuel rest out _ _ _ _
        | node p rd s l rt =>
          rw [productRangeQueryWhileFuel_split d q r ε fuel (hu ▸ hpop)
            (by simpa [hu] using hacc)]
          exact while_outLength_ge d q r ε fuel _ out _ _ _ _

/-! ### Base Case: Small Accepted Heap (`H.length ≤ 2`) -/

private lemma while_accept_all_le_two {P : Type*} {m : ℕ}
    (d : Fin m → MetricSpace P) (q : P) (r : Fin m → ℝ) (ε : ℝ) :
    ∀ (H : List (BallTree P)) (fuel : ℕ),
      H.length ≤ 2 → H.length ≤ fuel →
      (∀ u ∈ H, ∀ i : Fin m, @dist P (d i).toDist q u.pt ≤ (1 + ε) * r i - u.rad) →
      ∀ (out : List (BallTree P)) (iters maxW hOps dChecks : ℕ),
        let res := productRangeQueryWhileFuel d q r ε fuel H out iters maxW hOps dChecks
        res.maxHeapWidth ≤ max maxW H.length ∧
        res.outNodes.length = out.length + H.length ∧
        res.iterations = iters + H.length ∧
        res.heapOps ≤ hOps + 2 * H.length ∧
        res.distChecks = dChecks + m * H.length := by
  intro H
  have hlen_rec : ∀ n : ℕ, ∀ H : List (BallTree P), H.length = n → n ≤ 2 →
      ∀ (fuel : ℕ), H.length ≤ fuel →
      (∀ u ∈ H, ∀ i : Fin m, @dist P (d i).toDist q u.pt ≤ (1 + ε) * r i - u.rad) →
      ∀ (out : List (BallTree P)) (iters maxW hOps dChecks : ℕ),
        let res := productRangeQueryWhileFuel d q r ε fuel H out iters maxW hOps dChecks
        res.maxHeapWidth ≤ max maxW H.length ∧
        res.outNodes.length = out.length + H.length ∧
        res.iterations = iters + H.length ∧
        res.heapOps ≤ hOps + 2 * H.length ∧
        res.distChecks = dChecks + m * H.length := by
    intro n
    induction n with
    | zero =>
      intro H hlen _ fuel _ _ out iters maxW hOps dChecks
      have hnil : H = [] := List.eq_nil_of_length_eq_zero hlen
      subst hnil
      cases fuel with
      | zero =>
        rw [productRangeQueryWhileFuel_zero]
        simp
      | succ f =>
        rw [productRangeQueryWhileFuel_nil]
        simp
    | succ n ih =>
      intro H hlen hn2 fuel hfuel hacc out iters maxW hOps dChecks
      obtain ⟨f, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : fuel ≠ 0)
      have hne : H ≠ [] := by intro h; simp [h] at hlen
      obtain ⟨u, rest, hpop, hperm, _⟩ := popMaxRad_eq_some hne
      have hu_mem : u ∈ H := hperm.symm.subset (List.mem_cons_self ..)
      have hrest_sub : ∀ v ∈ rest, v ∈ H := fun v hv ↦ hperm.symm.subset (List.mem_cons_of_mem _ hv)
      have hrest_len : rest.length = n := by
        have := hperm.length_eq; simp at this; omega
      rw [productRangeQueryWhileFuel_accept d q r ε f hpop (hacc u hu_mem)]
      have hsub := ih rest hrest_len (by omega) f (by omega) (fun v hv ↦ hacc v (hrest_sub v hv))
        (u :: out) (iters + 1) (max maxW H.length)
        (hOps + (Nat.log 2 (H.length + 1) + 1)) (dChecks + m)
      have hlog_le : Nat.log 2 (H.length + 1) ≤ 1 := by
        have hlt : H.length + 1 < 2 ^ 2 := by omega
        exact Nat.lt_succ_iff.1 ((Nat.log_lt_iff_lt_pow (by omega) (by omega)).2 hlt)
      dsimp only at hsub ⊢
      refine ⟨hsub.1.trans (max_le le_rfl (le_max_of_le_right (by omega))), ?_, ?_, ?_, ?_⟩
      · rw [hsub.2.1]; simp [List.length_cons]; omega
      · rw [hsub.2.2.1]; omega
      · have := hsub.2.2.2.1; omega
      · rw [hsub.2.2.2.2, hlen, hrest_len]; ring
  exact fun fuel hle hfuel hacc out iters maxW hOps dChecks ↦
    hlen_rec H.length H rfl hle fuel hfuel hacc out iters maxW hOps dChecks

/-! ### Simultaneous Loop Complexity Invariant for `productRangeQueryWhileFuel` -/

private lemma productRangeQueryWhileFuel_complexity_aux {P : Type*} [Finite P] [Nontrivial P]
    [DecidableEq P] [DecidableEq (BallTree P)] {m : ℕ} [NeZero m]
    (d : Fin m → MetricSpace P) (dTree : MetricSpace P)
    (heq_dist : ∀ x y : P, @dist P dTree.toDist x y = @dist P (prodMetric d).toDist x y)
    {S : Finset P} (T : @NetTree P dTree S)
    (q : P) (r : Fin m → ℝ) (hr_pos : ∀ i : Fin m, 0 < r i)
    {ε : ℝ} (hε : 0 < ε)
    (elig : Finset (BallTree P))
    (helig_mem : ∀ u, u ∈ T.toBallTree.subtrees → u.isLeaf = false →
      (∀ i : Fin m, @dist P (d i).toDist q u.pt ≤ r i + u.rad) →
      (∃ i : Fin m, 2 * u.rad > ε * r i) → u ∈ elig) :
    ∀ (fuel : ℕ) (H out : List (BallTree P)) (iters maxW hOps dChecks : ℕ) (rLast : ℝ),
      (H.map BallTree.nodeCount).sum ≤ fuel →
      (∀ u ∈ H, u ∈ T.toBallTree.subtrees) →
      (∀ u ∈ out, u ∈ T.toBallTree.subtrees) →
      (H ++ out).Pairwise (fun u v ↦ Disjoint u.pts v.pts) →
      (∀ u ∈ H, ∀ i : Fin m, @dist P (d i).toDist q u.pt ≤ r i + u.rad) →
      (∀ u ∈ out, ∀ i : Fin m, @dist P (d i).toDist q u.pt ≤ (1 + ε) * r i) →
      (H.length ≤ 1 ∨
        (∀ u ∈ H, u.rad ≤ rLast ∧
          ∃ pu ∈ T.toBallTree.subtrees,
            (∃ s l rt, pu = BallTree.node pu.pt pu.rad s l rt ∧ (u = l ∨ u = rt)) ∧
            max rLast (ε * Finset.univ.inf' Finset.univ_nonempty r / 2) ≤ pu.rad)) →
      ((H ++ out).length ≤ 1 ∨
        ∀ u ∈ H ++ out,
          ∃ pu ∈ T.toBallTree.subtrees,
            (∃ s l rt, pu = BallTree.node pu.pt pu.rad s l rt ∧ (u = l ∨ u = rt)) ∧
            ε * Finset.univ.inf' Finset.univ_nonempty r / 2 ≤ pu.rad) →
      (maxW : ℝ) ≤ (256 * (1 +
        (Finset.univ.sup' Finset.univ_nonempty r / Finset.univ.inf' Finset.univ_nonempty r) / ε)) ^
        (@doublingDim P dTree) →
      let reach := (H.flatMap BallTree.subtrees).toFinset
      let res := productRangeQueryWhileFuel d q r ε fuel H out iters maxW hOps dChecks
      (res.maxHeapWidth : ℝ) ≤ (256 * (1 +
        (Finset.univ.sup' Finset.univ_nonempty r / Finset.univ.inf' Finset.univ_nonempty r) / ε)) ^
        (@doublingDim P dTree) ∧
      (res.outNodes.length : ℝ) ≤ (256 * (1 + 1 / ε) *
        (Finset.univ.sup' Finset.univ_nonempty r / Finset.univ.inf' Finset.univ_nonempty r)) ^
        (@doublingDim P dTree) ∧
      res.iterations ≤ iters + (elig ∩ reach).card + (res.outNodes.length - out.length) ∧
      res.heapOps ≤ hOps + 3 * (res.iterations - iters) * (Nat.log 2 (res.maxHeapWidth + 1) + 1) ∧
      res.distChecks ≤ dChecks + 3 * m * (res.iterations - iters) := by
  let _ : MetricSpace P := dTree
  set rMin := Finset.univ.inf' Finset.univ_nonempty r
  set rMax := Finset.univ.sup' Finset.univ_nonempty r
  set A := rMax / rMin
  set W : ℝ := (256 * (1 + A / ε)) ^ doublingDim P
  obtain ⟨hrMin_pos, hrMin_le_max, hrMax_pos, hA_pos⟩ := inf'_pos_le_sup' r hr_pos
  have hW_ge1 : 1 ≤ W := Real.one_le_rpow (by nlinarith [div_pos hA_pos hε]) (doublingDim_nonneg P)
  have hT_greedy := (BallTree.isGreedyBallTree_iff.1 T.toBallTree_isGreedyBallTree)
  have hsymm : ∀ {a b : BallTree P}, Disjoint a.pts b.pts → Disjoint b.pts a.pts :=
    fun h ↦ h.symm
  have hH_width : ∀ (H : List (BallTree P)) (rLast : ℝ),
      (∀ u ∈ H, u ∈ T.toBallTree.subtrees) →
      H.Pairwise (fun u v ↦ Disjoint u.pts v.pts) →
      (∀ u ∈ H, ∀ i : Fin m, @dist P (d i).toDist q u.pt ≤ r i + u.rad) →
      (H.length ≤ 1 ∨
        (∀ u ∈ H, u.rad ≤ rLast ∧
          ∃ pu ∈ T.toBallTree.subtrees,
            (∃ s l rt, pu = BallTree.node pu.pt pu.rad s l rt ∧ (u = l ∨ u = rt)) ∧
            max rLast (ε * rMin / 2) ≤ pu.rad)) →
      (H.length : ℝ) ≤ W := by
    intro H rLast hHsub hHpw hHfilt hHpar
    rcases hHpar with hle1 | hpar
    · exact (by exact_mod_cast hle1 : (H.length : ℝ) ≤ 1).trans hW_ge1
    · by_cases hne : H = []
      · subst hne; simp only [List.length_nil, Nat.cast_zero]; positivity
      · obtain ⟨uMax, _, _, hpm, huMax⟩ := popMaxRad_eq_some hne
        have huMax_mem : uMax ∈ H := hpm.symm.subset (List.mem_cons_self ..)
        set rStar : ℝ := max uMax.rad (ε * rMin / 2)
        have hrStar_pos : 0 < rStar := lt_of_lt_of_le (by positivity) (le_max_right _ _)
        have hH_nodup : H.Nodup := nodup_of_pairwise_disjoint hHpw
        have hH_disj : ∀ a ∈ H.toFinset, ∀ b ∈ H.toFinset, a ≠ b → Disjoint a.pts b.pts :=
          fun a ha b hb hab ↦
            pairwise_disjoint_of_mem hHpw (List.mem_toFinset.1 ha) (List.mem_toFinset.1 hb) hab
        have hX_par : ∀ u ∈ H.toFinset, ∃ pu ∈ T.toBallTree.subtrees,
            (∃ s l rt, pu = BallTree.node pu.pt pu.rad s l rt ∧ (u = l ∨ u = rt)) ∧
            rStar ≤ pu.rad := by
          intro u hu
          rw [List.mem_toFinset] at hu
          obtain ⟨_, pu, hpu_sub, hpu_ch, hpu_rad⟩ := hpar u hu
          have huMax_le : uMax.rad ≤ rLast := (hpar uMax huMax_mem).1
          exact ⟨pu, hpu_sub, hpu_ch, (max_le_max huMax_le le_rfl).trans hpu_rad⟩
        have ⟨hinj, hpack⟩ := T.toBallTree_independent_packing
          (fun u hu ↦ hHsub u (List.mem_toFinset.1 hu)) hH_disj hX_par
        have hcard_img : (H.toFinset.image BallTree.pt).card = H.length := by
          rw [Finset.card_image_of_injOn (fun a ha b hb hpt ↦ by
            by_contra hne'; exact hinj a ha b hb hne' hpt), List.toFinset_card_of_nodup hH_nodup]
        have hball : ((H.toFinset.image BallTree.pt : Finset P) : Set P) ⊆
            Metric.closedBall q (rMax + rStar) := by
          intro p hp
          rw [Finset.mem_coe, Finset.mem_image] at hp
          obtain ⟨u, hu, rfl⟩ := hp
          rw [List.mem_toFinset] at hu
          rw [Metric.mem_closedBall, dist_comm, heq_dist, dist_prodMetric_le_iff]
          intro i
          have h1 := hHfilt u hu i
          have h2 : r i ≤ rMax := Finset.le_sup' r (Finset.mem_univ i)
          have h3 : u.rad ≤ rStar := (huMax u hu).trans (le_max_left _ _)
          linarith
        have hstd := standard_packing_lemma (by positivity : 0 < rStar / 32)
          (by linarith) hpack hball
        rw [hcard_img] at hstd
        have hratio : 4 * (rMax + rStar) / (rStar / 32) ≤ 256 * (1 + A / ε) := by
          have hEq : 4 * (rMax + rStar) / (rStar / 32) = 128 + 128 * (rMax / rStar) := by
            field_simp [hrStar_pos.ne']; ring
          rw [hEq]
          have hdiv : rMax / rStar ≤ 2 * A / ε := by
            have h1 : ε * rMin / 2 ≤ rStar := le_max_right _ _
            have h2 : rMax / rStar ≤ rMax / (ε * rMin / 2) :=
              div_le_div_of_nonneg_left hrMax_pos.le (by positivity) h1
            have h3 : rMax / (ε * rMin / 2) = 2 * A / ε := by
              dsimp [A]; field_simp [hrMin_pos.ne', hε.ne']
            linarith
          have h2A : 2 * A / ε = 2 * (A / ε) := by ring
          linarith
        exact hstd.trans (Real.rpow_le_rpow (by positivity) hratio (doublingDim_nonneg P))
  intro fuel
  induction fuel with
  | zero =>
    intro H out iters maxW hOps dChecks rLast hN hHsub houtsub hpw hHfilt houtfilt hHpar hHOpar
      hmaxW
    have hHnil : H = [] := by
      cases H with
      | nil => rfl
      | cons u _ =>
        have := one_le_nodeCount u
        simp only [List.map_cons, List.sum_cons] at hN; omega
    subst hHnil
    dsimp only
    rw [productRangeQueryWhileFuel_zero]
    simp only [List.append_nil, List.length_nil, max_eq_left (Nat.zero_le _), Nat.sub_self,
      Nat.add_zero, Nat.mul_zero]
    simp only [List.nil_append] at hpw hHOpar
    exact ⟨hmaxW,
      outNodes_card_le d dTree heq_dist T q r hr_pos hε out houtsub hpw houtfilt hHOpar,
      Nat.le_add_right _ _, by omega, le_rfl⟩
  | succ fuel ih =>
    intro H out iters maxW hOps dChecks rLast hN hHsub houtsub hpw hHfilt houtfilt hHpar hHOpar
      hmaxW
    have hHpw : H.Pairwise (fun u v ↦ Disjoint u.pts v.pts) := (List.pairwise_append.1 hpw).1
    have hH_le_W : (H.length : ℝ) ≤ W := hH_width H rLast hHsub hHpw hHfilt hHpar
    have hmaxW1 : ((max maxW H.length : ℕ) : ℝ) ≤ W := by
      push_cast; exact max_le hmaxW hH_le_W
    by_cases hHnil : H = []
    · subst hHnil
      dsimp only
      rw [productRangeQueryWhileFuel_nil]
      simp only [Nat.sub_self, Nat.add_zero, Nat.mul_zero]
      simp only [List.nil_append] at hpw hHOpar
      exact ⟨hmaxW,
        outNodes_card_le d dTree heq_dist T q r hr_pos hε out houtsub hpw houtfilt hHOpar,
        Nat.le_add_right _ _, by omega, le_rfl⟩
    · obtain ⟨u, rest, hpop, hperm, hmax⟩ := popMaxRad_eq_some hHnil
      have hsum_eq : (H.map BallTree.nodeCount).sum =
          u.nodeCount + (rest.map BallTree.nodeCount).sum := by
        simpa using sum_nodeCount_perm hperm
      have hu_mem : u ∈ H := hperm.symm.subset (List.mem_cons_self ..)
      have hrest_sub : ∀ v ∈ rest, v ∈ H := fun v hv ↦
        hperm.symm.subset (List.mem_cons_of_mem _ hv)
      have hpw_perm : (u :: rest ++ out).Pairwise (fun a b ↦ Disjoint a.pts b.pts) :=
        ((hperm.append_right out).pairwise_iff hsymm).1 hpw
      have hu_disj_ro : ∀ v ∈ rest ++ out, Disjoint u.pts v.pts :=
        (List.pairwise_cons.1 hpw_perm).1
      have hpw_rest_out : (rest ++ out).Pairwise (fun a b ↦ Disjoint a.pts b.pts) :=
        (List.pairwise_cons.1 hpw_perm).2
      have hlen_H : H.length = rest.length + 1 := by simpa using hperm.length_eq
      dsimp only
      have hu_pos := one_le_nodeCount u
      by_cases hacc : ∀ i : Fin m, @dist P (d i).toDist q u.pt ≤ (1 + ε) * r i - u.rad
      · rw [productRangeQueryWhileFuel_accept d q r ε fuel hpop hacc]
        have hrest_par : rest.length ≤ 1 ∨
            (∀ v ∈ rest, v.rad ≤ u.rad ∧
              ∃ pv ∈ T.toBallTree.subtrees,
                (∃ s l rt, pv = BallTree.node pv.pt pv.rad s l rt ∧ (v = l ∨ v = rt)) ∧
                max u.rad (ε * rMin / 2) ≤ pv.rad) := by
          rcases hHpar with hle1 | hpar
          · left; omega
          · right
            intro v hv
            have hvH := hrest_sub v hv
            obtain ⟨_, pv, hpv_sub, hpv_ch, hpv_rad⟩ := hpar v hvH
            have hu_le_rL : u.rad ≤ rLast := (hpar u hu_mem).1
            exact ⟨hmax v hvH, pv, hpv_sub, hpv_ch,
              (max_le_max hu_le_rL le_rfl).trans hpv_rad⟩
        have hp2 : (H ++ out).Perm (rest ++ u :: out) :=
          (hperm.append_right out).trans (by simpa using List.perm_middle.symm)
        have hHOpar' : (rest ++ u :: out).length ≤ 1 ∨
            ∀ v ∈ rest ++ u :: out,
              ∃ pv ∈ T.toBallTree.subtrees,
                (∃ s l rt, pv = BallTree.node pv.pt pv.rad s l rt ∧ (v = l ∨ v = rt)) ∧
                ε * rMin / 2 ≤ pv.rad := by
          rcases hHOpar with hle1 | hpar
          · left; rw [← hp2.length_eq]; exact hle1
          · right; intro v hv; exact hpar v (hp2.symm.subset hv)
        have hih := ih rest (u :: out) (iters + 1) (max maxW H.length)
          (hOps + (Nat.log 2 (H.length + 1) + 1)) (dChecks + m) u.rad
          (by omega)
          (fun v hv ↦ hHsub v (hrest_sub v hv))
          (fun v hv ↦ by
            simp only [List.mem_cons] at hv
            rcases hv with hvu | hv'
            · rw [hvu]; exact hHsub u hu_mem
            · exact houtsub v hv')
          ((hp2.pairwise_iff hsymm).1 hpw)
          (fun v hv ↦ hHfilt v (hrest_sub v hv))
          (fun v hv i ↦ by
            simp only [List.mem_cons] at hv
            rcases hv with hvu | hv'
            · rw [hvu]
              have hrad0 : 0 ≤ u.rad := (hT_greedy.2 u (hHsub u hu_mem)).2.1
              linarith [hacc i]
            · exact houtfilt v hv' i)
          hrest_par hHOpar' hmaxW1
        have hreach_le : (elig ∩ (rest.flatMap BallTree.subtrees).toFinset).card ≤
            (elig ∩ (H.flatMap BallTree.subtrees).toFinset).card := by
          apply Finset.card_le_card
          intro x hx
          rw [Finset.mem_inter, List.mem_toFinset, List.mem_flatMap] at hx ⊢
          obtain ⟨he, v, hv, hxv⟩ := hx
          exact ⟨he, v, hrest_sub v hv, hxv⟩
        set res' := productRangeQueryWhileFuel d q r ε fuel rest (u :: out) (iters + 1)
          (max maxW H.length) (hOps + (Nat.log 2 (H.length + 1) + 1)) (dChecks + m)
        have hout_ge : out.length + 1 ≤ res'.outNodes.length := by
          simpa [List.length_cons] using
            while_outLength_ge d q r ε fuel rest (u :: out) (iters + 1)
              (max maxW H.length) (hOps + (Nat.log 2 (H.length + 1) + 1)) (dChecks + m)
        have hmW_ge : H.length ≤ res'.maxHeapWidth :=
          (le_max_right maxW H.length).trans
            (while_maxHeapWidth_ge d q r ε fuel rest (u :: out) _ _ _ _)
        have hit_ge : iters + 1 ≤ res'.iterations :=
          while_iterations_ge d q r ε fuel rest (u :: out) _ _ _ _
        have hlog_le : Nat.log 2 (H.length + 1) ≤ Nat.log 2 (res'.maxHeapWidth + 1) :=
          Nat.log_mono_right (Nat.add_le_add_right hmW_ge 1)
        refine ⟨hih.1, hih.2.1, ?_, ?_, ?_⟩
        · have := hih.2.2.1
          simp only [List.length_cons] at this
          omega
        · have h1 := hih.2.2.2.1
          have h2 : res'.iterations - iters = 1 + (res'.iterations - (iters + 1)) := by omega
          have h3 : 3 * (res'.iterations - iters) * (Nat.log 2 (res'.maxHeapWidth + 1) + 1) =
              3 * (Nat.log 2 (res'.maxHeapWidth + 1) + 1) +
              3 * (res'.iterations - (iters + 1)) * (Nat.log 2 (res'.maxHeapWidth + 1) + 1) := by
            rw [h2]; ring
          omega
        · have h1 := hih.2.2.2.2
          have h2 : res'.iterations - iters = 1 + (res'.iterations - (iters + 1)) := by omega
          rw [h2, Nat.mul_add, Nat.mul_one]
          omega
      · have hguard : ∃ i : Fin m, 2 * u.rad > ε * r i := by
          push Not at hacc
          obtain ⟨i, hi⟩ := hacc
          exact ⟨i, by linarith [hHfilt u hu_mem i]⟩
        have hu_rad_gt : ε * rMin / 2 < u.rad := by
          obtain ⟨i, hi⟩ := hguard
          have hle_i : rMin ≤ r i := Finset.inf'_le r (Finset.mem_univ i)
          nlinarith
        have hu_not_leaf : u.isLeaf = false := by
          cases hu : u with
          | leaf _ =>
            rw [hu, BallTree.rad_leaf] at hu_rad_gt
            have : (0 : ℝ) < ε * rMin / 2 := by positivity
            linarith
          | node _ _ _ _ _ => exact BallTree.isLeaf_node _ _ _ _ _
        have hu_elig : u ∈ elig := helig_mem u (hHsub u hu_mem) hu_not_leaf (hHfilt u hu_mem) hguard
        have hu_reach : u ∈ (H.flatMap BallTree.subtrees).toFinset :=
          List.mem_toFinset.2 (List.mem_flatMap.2 ⟨u, hu_mem, BallTree.self_mem_subtrees u⟩)
        have hu_not_in_rest : ∀ v ∈ rest, u ∉ v.subtrees := by
          intro v hv huv
          have hdisj := hu_disj_ro v (List.mem_append_left _ hv)
          have hpt_u : u.pt ∈ u.ptList := (hT_greedy.2 u (hHsub u hu_mem)).1
          have hpt_v : u.pt ∈ v.ptList := BallTree.mem_ptList_of_mem_subtrees huv hpt_u
          exact Finset.disjoint_left.1 hdisj ((BallTree.mem_pts u _).2 hpt_u)
            ((BallTree.mem_pts v _).2 hpt_v)
        cases hu : u with
        | leaf _ => rw [hu, BallTree.isLeaf_leaf] at hu_not_leaf; simp at hu_not_leaf
        | node p rd s l rt =>
          have hpop' : popMaxRad H = some (BallTree.node p rd s l rt, rest) := hu ▸ hpop
          have ha' : ¬ ∀ i : Fin m, @dist P (d i).toDist q p ≤ (1 + ε) * r i - rd := by
            rw [hu, BallTree.pt_node, BallTree.rad_node] at hacc; exact hacc
          rw [productRangeQueryWhileFuel_split d q r ε fuel hpop' ha']
          let addR : List (BallTree P) :=
            if ∀ i : Fin m, @dist P (d i).toDist q rt.pt ≤ r i + rt.rad then [rt] else []
          let addL : List (BallTree P) :=
            if ∀ i : Fin m, @dist P (d i).toDist q l.pt ≤ r i + l.rad then [l] else []
          let H' := addL ++ addR ++ rest
          let pushCost :=
            (if addR.isEmpty then 0 else Nat.log 2 ((addR ++ rest).length + 1) + 1) +
            (if addL.isEmpty then 0 else Nat.log 2 (H'.length + 1) + 1)
          have hu_sub : BallTree.node p rd s l rt ∈ T.toBallTree.subtrees := hu ▸ hHsub u hu_mem
          have hl_sub : l ∈ T.toBallTree.subtrees :=
            BallTree.subtrees_trans (by simp [BallTree.subtrees_node, BallTree.self_mem_subtrees])
              hu_sub
          have hrt_sub : rt ∈ T.toBallTree.subtrees :=
            BallTree.subtrees_trans (by simp [BallTree.subtrees_node, BallTree.self_mem_subtrees])
              hu_sub
          have hlr_disj : Disjoint l.pts rt.pts :=
            BallTree.disjoint_pts_of_nodup (BallTree.nodup_of_mem_subtrees hT_greedy.1 hu_sub)
          have hu_gr := (hT_greedy.2 (BallTree.node p rd s l rt) hu_sub).2.2.2
          have hl_rad_le : l.rad ≤ rd := hu_gr.2.2.1
          have hrt_rad_le : rt.rad ≤ rd := by
            have h0 : 0 ≤ rd := by
              simpa [BallTree.rad_node] using (hT_greedy.2 (BallTree.node p rd s l rt) hu_sub).2.1
            linarith [hu_gr.2.2.2.1]
          have haddR_nc : (addR.map BallTree.nodeCount).sum ≤ rt.nodeCount := by
            dsimp [addR]; split_ifs <;> simp
          have haddL_nc : (addL.map BallTree.nodeCount).sum ≤ l.nodeCount := by
            dsimp [addL]; split_ifs <;> simp
          have hu_nc : u.nodeCount = 1 + l.nodeCount + rt.nodeCount := by
            rw [hu, BallTree.nodeCount_node]
          have hN' : (H'.map BallTree.nodeCount).sum ≤ fuel := by
            simp only [H', List.map_append, List.sum_append]; omega
          have hmem_addL : ∀ v, v ∈ addL → v = l := fun v hv ↦ by
            dsimp [addL] at hv; split_ifs at hv
            · exact List.mem_singleton.1 hv
            · simp at hv
          have hmem_addR : ∀ v, v ∈ addR → v = rt := fun v hv ↦ by
            dsimp [addR] at hv; split_ifs at hv
            · exact List.mem_singleton.1 hv
            · simp at hv
          have hH'_sub : ∀ v ∈ H', v ∈ T.toBallTree.subtrees := by
            intro v hv
            simp only [H', List.mem_append] at hv
            rcases hv with (hvl | hvr) | hvrest
            · rw [hmem_addL v hvl]; exact hl_sub
            · rw [hmem_addR v hvr]; exact hrt_sub
            · exact hHsub v (hrest_sub v hvrest)
          have hH'_pw : (H' ++ out).Pairwise (fun a b ↦ Disjoint a.pts b.pts) := by
            have hlr_pw : (addL ++ addR).Pairwise (fun a b ↦ Disjoint a.pts b.pts) := by
              dsimp [addL, addR]; split_ifs <;> simp [hlr_disj]
            rw [show H' ++ out = (addL ++ addR) ++ (rest ++ out) by simp [H', List.append_assoc],
              List.pairwise_append]
            refine ⟨hlr_pw, hpw_rest_out, ?_⟩
            intro a ha b hb
            have hab_u : Disjoint u.pts b.pts := hu_disj_ro b hb
            rw [hu, BallTree.pts_node] at hab_u
            simp only [List.mem_append] at ha
            rcases ha with hal | har
            · rw [hmem_addL a hal]
              exact Finset.disjoint_of_subset_left Finset.subset_union_left hab_u
            · rw [hmem_addR a har]
              exact Finset.disjoint_of_subset_left Finset.subset_union_right hab_u
          have hH'_filt : ∀ v ∈ H', ∀ i : Fin m, @dist P (d i).toDist q v.pt ≤ r i + v.rad := by
            intro v hv i
            simp only [H', List.mem_append] at hv
            rcases hv with (hvl | hvr) | hvrest
            · dsimp [addL] at hvl; split_ifs at hvl with hcond
              · simp only [List.mem_singleton] at hvl; rw [hvl]; exact hcond i
              · simp at hvl
            · dsimp [addR] at hvr; split_ifs at hvr with hcond
              · simp only [List.mem_singleton] at hvr; rw [hvr]; exact hcond i
              · simp at hvr
            · exact hHfilt v (hrest_sub v hvrest) i
          have hrd_gt : ε * rMin / 2 < rd := by
            rw [hu, BallTree.rad_node] at hu_rad_gt; exact hu_rad_gt
          have hH'_par_raw : ∀ v ∈ H', v.rad ≤ rd ∧
              ∃ pv ∈ T.toBallTree.subtrees,
                (∃ s' l' rt', pv = BallTree.node pv.pt pv.rad s' l' rt' ∧
                  (v = l' ∨ v = rt')) ∧
                max rd (ε * rMin / 2) ≤ pv.rad := by
            intro v hv
            simp only [H', List.mem_append] at hv
            rcases hv with (hvl | hvr) | hvrest
            · rw [hmem_addL v hvl]
              refine ⟨hl_rad_le, BallTree.node p rd s l rt, hu_sub,
                ⟨s, l, rt, by simp [BallTree.pt_node, BallTree.rad_node], Or.inl rfl⟩, ?_⟩
              simp only [BallTree.rad_node]; exact max_le le_rfl hrd_gt.le
            · rw [hmem_addR v hvr]
              refine ⟨hrt_rad_le, BallTree.node p rd s l rt, hu_sub,
                ⟨s, l, rt, by simp [BallTree.pt_node, BallTree.rad_node], Or.inr rfl⟩, ?_⟩
              simp only [BallTree.rad_node]; exact max_le le_rfl hrd_gt.le
            · rcases hHpar with hle1 | hpar
              · have hnil_r : rest = [] := List.eq_nil_of_length_eq_zero (by omega)
                rw [hnil_r] at hvrest; simp at hvrest
              · have hvH := hrest_sub v hvrest
                obtain ⟨_, pv, hpv_sub, hpv_ch, hpv_rad⟩ := hpar v hvH
                have hu_le_rL : rd ≤ rLast := by
                  have := (hpar u hu_mem).1; rwa [hu, BallTree.rad_node] at this
                have hv_le_rd : v.rad ≤ rd := by
                  have := hmax v hvH; rwa [hu, BallTree.rad_node] at this
                exact ⟨hv_le_rd, pv, hpv_sub, hpv_ch,
                  (max_le_max hu_le_rL le_rfl).trans hpv_rad⟩
          have hHO'_par : (H' ++ out).length ≤ 1 ∨
              ∀ v ∈ H' ++ out,
                ∃ pv ∈ T.toBallTree.subtrees,
                  (∃ s' l' rt', pv = BallTree.node pv.pt pv.rad s' l' rt' ∧
                    (v = l' ∨ v = rt')) ∧
                  ε * rMin / 2 ≤ pv.rad := by
            right
            intro v hv
            simp only [List.mem_append] at hv
            rcases hv with hvH' | hvout
            · obtain ⟨_, pv, hpv_sub, hpv_ch, hpv_rad⟩ := hH'_par_raw v hvH'
              exact ⟨pv, hpv_sub, hpv_ch, (le_max_right _ _).trans hpv_rad⟩
            · rcases hHOpar with hle1 | hpar
              · have hlen_HO : (H ++ out).length = H.length + out.length := List.length_append
                have hout_pos : 1 ≤ out.length := List.length_pos_of_mem hvout
                omega
              · exact hpar v (List.mem_append_right _ hvout)
          have hH'_width : (H'.length : ℝ) ≤ W :=
            hH_width H' rd hH'_sub (List.pairwise_append.1 hH'_pw).1 hH'_filt (Or.inr hH'_par_raw)
          have hmaxW2 : ((max (max maxW H.length) H'.length : ℕ) : ℝ) ≤ W := by
            rw [Nat.cast_max]; exact max_le hmaxW1 hH'_width
          have hih := ih H' out (iters + 1) (max (max maxW H.length) H'.length)
            (hOps + (Nat.log 2 (H.length + 1) + 1) + pushCost) (dChecks + 3 * m) rd
            hN' hH'_sub houtsub hH'_pw hH'_filt houtfilt (Or.inr hH'_par_raw) hHO'_par hmaxW2
          have hreach_lt : (elig ∩ (H'.flatMap BallTree.subtrees).toFinset).card + 1 ≤
              (elig ∩ (H.flatMap BallTree.subtrees).toFinset).card := by
            have hss : elig ∩ (H'.flatMap BallTree.subtrees).toFinset ⊂
                elig ∩ (H.flatMap BallTree.subtrees).toFinset := by
              rw [Finset.ssubset_iff_subset_ne]
              refine ⟨?_, ?_⟩
              · intro x hx
                rw [Finset.mem_inter, List.mem_toFinset, List.mem_flatMap] at hx ⊢
                obtain ⟨he, v, hv, hxv⟩ := hx
                simp only [H', List.mem_append] at hv
                rcases hv with (hvl | hvr) | hvrest
                · rw [hmem_addL v hvl] at hxv
                  refine ⟨he, u, hu_mem, ?_⟩
                  rw [hu]
                  exact BallTree.subtrees_trans hxv
                    (by simp [BallTree.subtrees_node, BallTree.self_mem_subtrees])
                · rw [hmem_addR v hvr] at hxv
                  refine ⟨he, u, hu_mem, ?_⟩
                  rw [hu]
                  exact BallTree.subtrees_trans hxv
                    (by simp [BallTree.subtrees_node, BallTree.self_mem_subtrees])
                · exact ⟨he, v, hrest_sub v hvrest, hxv⟩
              · intro heq
                have hu_in : u ∈ elig ∩ (H'.flatMap BallTree.subtrees).toFinset := by
                  rw [heq]; exact Finset.mem_inter.2 ⟨hu_elig, hu_reach⟩
                rw [Finset.mem_inter, List.mem_toFinset, List.mem_flatMap] at hu_in
                obtain ⟨_, v, hv, huv⟩ := hu_in
                simp only [H', List.mem_append] at hv
                rcases hv with (hvl | hvr) | hvrest
                · rw [hmem_addL v hvl] at huv
                  have := nodeCount_le_of_mem_subtrees huv; omega
                · rw [hmem_addR v hvr] at huv
                  have := nodeCount_le_of_mem_subtrees huv; omega
                · exact hu_not_in_rest v hvrest huv
            exact Finset.card_lt_card hss
          set res' := productRangeQueryWhileFuel d q r ε fuel H' out (iters + 1)
            (max (max maxW H.length) H'.length)
            (hOps + (Nat.log 2 (H.length + 1) + 1) + pushCost) (dChecks + 3 * m)
          have hmW_ge_H : H.length ≤ res'.maxHeapWidth :=
            (le_max_right maxW H.length).trans
              ((le_max_left _ _).trans (while_maxHeapWidth_ge d q r ε fuel H' out _ _ _ _))
          have hmW_ge_H' : H'.length ≤ res'.maxHeapWidth :=
            (le_max_right _ H'.length).trans
              (while_maxHeapWidth_ge d q r ε fuel H' out _ _ _ _)
          have hpop_le : Nat.log 2 (H.length + 1) + 1 ≤ Nat.log 2 (res'.maxHeapWidth + 1) + 1 :=
            Nat.add_le_add_right (Nat.log_mono_right (Nat.add_le_add_right hmW_ge_H 1)) 1
          have hpush_le : pushCost ≤ 2 * (Nat.log 2 (res'.maxHeapWidth + 1) + 1) := by
            have hR_le : (if addR.isEmpty then 0 else Nat.log 2 ((addR ++ rest).length + 1) + 1) ≤
                Nat.log 2 (res'.maxHeapWidth + 1) + 1 := by
              split_ifs with heR
              · exact Nat.zero_le _
              · have h1 : (addR ++ rest).length ≤ H'.length := by
                  simp only [H', List.length_append]; omega
                exact Nat.add_le_add_right (Nat.log_mono_right (by omega)) 1
            have hL_le : (if addL.isEmpty then 0 else Nat.log 2 (H'.length + 1) + 1) ≤
                Nat.log 2 (res'.maxHeapWidth + 1) + 1 := by
              split_ifs with heL
              · exact Nat.zero_le _
              · exact Nat.add_le_add_right (Nat.log_mono_right (by omega)) 1
            dsimp [pushCost]; omega
          have hit_ge : iters + 1 ≤ res'.iterations :=
            while_iterations_ge d q r ε fuel H' out _ _ _ _
          refine ⟨hih.1, hih.2.1, ?_, ?_, ?_⟩
          · have := hih.2.2.1; omega
          · have h1 := hih.2.2.2.1
            have h2 : res'.iterations - iters = 1 + (res'.iterations - (iters + 1)) := by omega
            have h3 : 3 * (res'.iterations - iters) * (Nat.log 2 (res'.maxHeapWidth + 1) + 1) =
                3 * (Nat.log 2 (res'.maxHeapWidth + 1) + 1) +
                3 * (res'.iterations - (iters + 1)) * (Nat.log 2 (res'.maxHeapWidth + 1) + 1) := by
              rw [h2]; ring
            omega
          · have h1 := hih.2.2.2.2
            have h2 : res'.iterations - iters = 1 + (res'.iterations - (iters + 1)) := by omega
            rw [h2, Nat.mul_add, Nat.mul_one]
            omega

/-! ### Public Complexity Bounds for `productRangeQueryWhile` -/

/-- Simultaneous width, output-subtree count, iteration, and operation-count bounds for
`productRangeQueryWhile` on any `NetTree` built on a metric `dTree` isometric to `prodMetric d`. -/
public theorem productRangeQueryWhile_tree_bounds {P : Type*} [Fintype P] [Nontrivial P]
    {m : ℕ} [NeZero m]
    (d : Fin m → MetricSpace P) (dTree : MetricSpace P)
    (heq_dist : ∀ x y : P, @dist P dTree.toDist x y = @dist P (prodMetric d).toDist x y)
    {S : Finset P} (T : @NetTree P dTree S)
    (q : P) (r : Fin m → ℝ) (hr_pos : ∀ i : Fin m, 0 < r i)
    {ε : ℝ} (hε : 0 < ε) :
    let rMin := Finset.univ.inf' Finset.univ_nonempty r
    let rMax := Finset.univ.sup' Finset.univ_nonempty r
    let A := rMax / rMin
    let res := productRangeQueryWhile d (@NetTree.toBallTree P dTree S T) q r ε
    (res.maxHeapWidth : ℝ) ≤ (256 * (1 + A / ε)) ^ (@doublingDim P dTree) ∧
    (res.outNodes.length : ℝ) ≤ (256 * (1 + 1 / ε) * A) ^ (@doublingDim P dTree) ∧
    (res.iterations : ℝ) ≤
      1 + (288 * (1 + A / ε)) ^ (@doublingDim P dTree) *
        (Real.logb 2 (@metricSpread P dTree _ _) + 4) + (res.outNodes.length : ℝ) ∧
    res.heapOps ≤ 1 + 3 * res.iterations * (Nat.log 2 (res.maxHeapWidth + 1) + 1) ∧
    res.distChecks ≤ 3 * m * res.iterations := by
  classical
  let _ : MetricSpace P := dTree
  dsimp only
  set rMin := Finset.univ.inf' Finset.univ_nonempty r
  set rMax := Finset.univ.sup' Finset.univ_nonempty r
  set A := rMax / rMin
  obtain ⟨hrMin_pos, hrMin_le_max, _, hA_pos⟩ := inf'_pos_le_sup' r hr_pos
  have hA_ge : 1 ≤ A := (one_le_div hrMin_pos).2 hrMin_le_max
  have hdim_ge1 : 1 ≤ doublingDim P := one_le_doublingDim P
  have hdim_nonneg : 0 ≤ doublingDim P := doublingDim_nonneg P
  have hW_ge2 : (2 : ℝ) ≤ (256 * (1 + A / ε)) ^ doublingDim P := by
    have h1 : (2 : ℝ) ≤ 256 * (1 + A / ε) := by nlinarith [div_pos hA_pos hε]
    exact h1.trans ((Real.rpow_one _).symm.le.trans
      (Real.rpow_le_rpow_of_exponent_le (by linarith) hdim_ge1))
  have hWout_ge2 : (2 : ℝ) ≤ (256 * (1 + 1 / ε) * A) ^ doublingDim P := by
    have h1 : (2 : ℝ) ≤ 256 * (1 + 1 / ε) * A := by
      nlinarith [div_pos (one_pos : (0 : ℝ) < 1) hε]
    exact h1.trans ((Real.rpow_one _).symm.le.trans
      (Real.rpow_le_rpow_of_exponent_le (by linarith) hdim_ge1))
  have hlog_ge : 0 ≤ Real.logb 2 (metricSpread P) + 4 := by
    have := Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) (one_le_metricSpread P)
    linarith
  have hB_ge : (144 * (1 + 2 * A / ε)) ^ doublingDim P ≤ (288 * (1 + A / ε)) ^ doublingDim P := by
    apply Real.rpow_le_rpow (by positivity) _ hdim_nonneg
    have h2A : 2 * A / ε = 2 * (A / ε) := by ring
    linarith
  have hT_greedy := (BallTree.isGreedyBallTree_iff.1 T.toBallTree_isGreedyBallTree)
  rw [productRangeQueryWhile_eq]
  set bt := T.toBallTree
  have hnc_pos : 1 ≤ bt.nodeCount := one_le_nodeCount bt
  obtain ⟨fuel0, hfuel0⟩ : ∃ k, bt.nodeCount = k + 1 := ⟨bt.nodeCount - 1, by omega⟩
  rw [hfuel0]
  have hpop0 : popMaxRad [bt] = some (bt, []) := by
    obtain ⟨u0, rest0, hpop0', hperm0, _⟩ := popMaxRad_eq_some (List.cons_ne_nil bt [])
    have hlen0 : ([bt] : List (BallTree P)).length = (u0 :: rest0).length := hperm0.length_eq
    rw [List.length_singleton, List.length_cons] at hlen0
    have hr0 : rest0 = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hr0
    have hu0 : u0 = bt := List.mem_singleton.1 (hperm0.symm.subset (List.mem_cons_self ..))
    rwa [hu0] at hpop0'
  by_cases hacc0 : ∀ i : Fin m, @dist P (d i).toDist q bt.pt ≤ (1 + ε) * r i - bt.rad
  · rw [productRangeQueryWhileFuel_accept d q r ε fuel0 hpop0 hacc0]
    cases fuel0 with
    | zero =>
      rw [productRangeQueryWhileFuel_zero]
      dsimp only
      have hmW : max (max 1 ([bt] : List (BallTree P)).length)
          ([] : List (BallTree P)).length = 1 := by simp
      have hout : ([bt] ++ ([] : List (BallTree P))).length = 1 := by simp
      have hl1 : Nat.log 2 (([bt] : List (BallTree P)).length + 1) = 1 := by
        rw [List.length_singleton]; decide
      have hl2 : Nat.log 2 (1 + 1) = 1 := by decide
      rw [hmW, hout, hl1, hl2]
      refine ⟨?_, ?_, ?_, by omega, by omega⟩
      · simp only [Nat.cast_one]; linarith
      · simp only [Nat.cast_one]; linarith
      · have hterm : 0 ≤ (288 * (1 + A / ε)) ^ doublingDim P *
            (Real.logb 2 (metricSpread P) + 4) := by positivity
        simp only [Nat.cast_one, Nat.zero_add]; linarith
    | succ f =>
      rw [productRangeQueryWhileFuel_nil]
      dsimp only
      have hmW : max 1 ([bt] : List (BallTree P)).length = 1 := by simp
      have hout : ([bt] : List (BallTree P)).length = 1 := by simp
      have hl2 : Nat.log 2 (1 + 1) = 1 := by decide
      rw [hmW, hout, hl2]
      refine ⟨?_, ?_, ?_, by omega, by omega⟩
      · simp only [Nat.cast_one]; linarith
      · simp only [Nat.cast_one]; linarith
      · have hterm : 0 ≤ (288 * (1 + A / ε)) ^ doublingDim P *
            (Real.logb 2 (metricSpread P) + 4) := by positivity
        simp only [Nat.cast_one, Nat.zero_add]; linarith
  · cases hbt : bt with
    | leaf p =>
      have hpopL : popMaxRad [BallTree.leaf p] = some (BallTree.leaf p, []) := hbt ▸ hpop0
      have haL : ¬ ∀ i : Fin m,
          @dist P (d i).toDist q p ≤ (1 + ε) * r i - (BallTree.leaf p).rad := by
        simpa [hbt] using hacc0
      rw [productRangeQueryWhileFuel_leaf d q r ε fuel0 hpopL haL]
      cases fuel0 with
      | zero =>
        rw [productRangeQueryWhileFuel_zero]
        dsimp only
        have hmW : max (max 1 ([BallTree.leaf p] : List (BallTree P)).length)
            ([] : List (BallTree P)).length = 1 := by simp
        have hout : (([] : List (BallTree P)) ++ []).length = 0 := by simp
        have hl1 : Nat.log 2 (([BallTree.leaf p] : List (BallTree P)).length + 1) = 1 := by
          rw [List.length_singleton]; decide
        have hl2 : Nat.log 2 (1 + 1) = 1 := by decide
        rw [hmW, hout, hl1, hl2]
        refine ⟨?_, ?_, ?_, by omega, by omega⟩
        · simp only [Nat.cast_one]; linarith
        · simp only [Nat.cast_zero]; positivity
        · have hterm : 0 ≤ (288 * (1 + A / ε)) ^ doublingDim P *
              (Real.logb 2 (metricSpread P) + 4) := by positivity
          simp only [Nat.cast_zero, Nat.cast_one, Nat.zero_add]; linarith
      | succ f =>
        rw [productRangeQueryWhileFuel_nil]
        dsimp only
        have hmW : max 1 ([BallTree.leaf p] : List (BallTree P)).length = 1 := by simp
        have hout : ([] : List (BallTree P)).length = 0 := by simp
        have hl1 : Nat.log 2 (([BallTree.leaf p] : List (BallTree P)).length + 1) = 1 := by
          rw [List.length_singleton]; decide
        have hl2 : Nat.log 2 (1 + 1) = 1 := by decide
        rw [hmW, hout, hl1, hl2]
        refine ⟨?_, ?_, ?_, by omega, by omega⟩
        · simp only [Nat.cast_one]; linarith
        · simp only [Nat.cast_zero]; positivity
        · have hterm : 0 ≤ (288 * (1 + A / ε)) ^ doublingDim P *
              (Real.logb 2 (metricSpread P) + 4) := by positivity
          simp only [Nat.cast_zero, Nat.cast_one, Nat.zero_add]; linarith
    | node p rd s l rt =>
      have hbt_nc : bt.nodeCount = 1 + l.nodeCount + rt.nodeCount := by
        rw [hbt, BallTree.nodeCount_node]
      have hpop' : popMaxRad [BallTree.node p rd s l rt] = some (BallTree.node p rd s l rt, []) :=
        hbt ▸ hpop0
      have ha' : ¬ ∀ i : Fin m, @dist P (d i).toDist q p ≤ (1 + ε) * r i - rd := by
        rw [hbt, BallTree.pt_node, BallTree.rad_node] at hacc0; exact hacc0
      rw [productRangeQueryWhileFuel_split d q r ε fuel0 hpop' ha']
      have hlen_root : ([BallTree.node p rd s l rt] : List (BallTree P)).length = 1 :=
        List.length_singleton
      have hlog_root :
          Nat.log 2 (([BallTree.node p rd s l rt] : List (BallTree P)).length + 1) + 1 = 2 := by
        rw [hlen_root]; decide
      rw [hlog_root, hlen_root, max_self, show (0 : ℕ) + 1 = 1 from rfl, Nat.zero_add]
      let addR : List (BallTree P) :=
        if ∀ i : Fin m, @dist P (d i).toDist q rt.pt ≤ r i + rt.rad then [rt] else []
      let addL : List (BallTree P) :=
        if ∀ i : Fin m, @dist P (d i).toDist q l.pt ≤ r i + l.rad then [l] else []
      let H₁ := addL ++ addR ++ []
      have hH1_len : H₁.length ≤ 2 := by
        dsimp [H₁, addL, addR]; split_ifs <;> simp
      have hbt_sub : BallTree.node p rd s l rt ∈ bt.subtrees :=
        hbt ▸ BallTree.self_mem_subtrees _
      have hl_sub : l ∈ bt.subtrees :=
        BallTree.subtrees_trans (by simp [BallTree.subtrees_node, BallTree.self_mem_subtrees])
          hbt_sub
      have hrt_sub : rt ∈ bt.subtrees :=
        BallTree.subtrees_trans (by simp [BallTree.subtrees_node, BallTree.self_mem_subtrees])
          hbt_sub
      have hlr_disj : Disjoint l.pts rt.pts :=
        BallTree.disjoint_pts_of_nodup (BallTree.nodup_of_mem_subtrees hT_greedy.1 hbt_sub)
      have hbt_gr := (hT_greedy.2 (BallTree.node p rd s l rt) hbt_sub).2.2.2
      have hl_rad_le : l.rad ≤ rd := hbt_gr.2.2.1
      have hrt_rad_le : rt.rad ≤ rd := by
        have h0 : 0 ≤ rd := by
          simpa [BallTree.rad_node] using
            (hT_greedy.2 (BallTree.node p rd s l rt) hbt_sub).2.1
        linarith [hbt_gr.2.2.2.1]
      have haddR_nc : (addR.map BallTree.nodeCount).sum ≤ rt.nodeCount := by
        dsimp [addR]; split_ifs <;> simp
      have haddL_nc : (addL.map BallTree.nodeCount).sum ≤ l.nodeCount := by
        dsimp [addL]; split_ifs <;> simp
      have hH1_nc : (H₁.map BallTree.nodeCount).sum ≤ fuel0 := by
        simp only [H₁, List.append_nil, List.map_append, List.sum_append]; omega
      have hH1_le_f0 : H₁.length ≤ fuel0 := by
        have hlen_le_nc : ∀ L : List (BallTree P), L.length ≤ (L.map BallTree.nodeCount).sum := by
          intro L; induction L with
          | nil => simp
          | cons a as iha =>
            have := one_le_nodeCount a
            simp only [List.length_cons, List.map_cons, List.sum_cons]; omega
        exact (hlen_le_nc H₁).trans hH1_nc
      have hmem_H1 : ∀ u ∈ H₁,
          (u = l ∧ ∀ i : Fin m, @dist P (d i).toDist q l.pt ≤ r i + l.rad) ∨
          (u = rt ∧ ∀ i : Fin m, @dist P (d i).toDist q rt.pt ≤ r i + rt.rad) := by
        intro u hu
        simp only [H₁, List.append_nil, List.mem_append] at hu
        rcases hu with huL | huR
        · dsimp [addL] at huL
          split_ifs at huL with h
          · exact Or.inl ⟨List.mem_singleton.1 huL, h⟩
          · simp at huL
        · dsimp [addR] at huR
          split_ifs at huR with h
          · exact Or.inr ⟨List.mem_singleton.1 huR, h⟩
          · simp at huR
      have hH1_sub : ∀ u ∈ H₁, u ∈ bt.subtrees := by
        intro u hu
        rcases hmem_H1 u hu with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact hl_sub
        · exact hrt_sub
      have hH1_pw : H₁.Pairwise (fun a b ↦ Disjoint a.pts b.pts) := by
        dsimp [H₁, addL, addR]; split_ifs <;> simp [hlr_disj]
      have hH1_filt : ∀ u ∈ H₁, ∀ i : Fin m, @dist P (d i).toDist q u.pt ≤ r i + u.rad := by
        intro u hu i
        rcases hmem_H1 u hu with ⟨rfl, h⟩ | ⟨rfl, h⟩
        · exact h i
        · exact h i
      have hH1_rad : ∀ u ∈ H₁, u.rad ≤ rd := by
        intro u hu
        rcases hmem_H1 u hu with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact hl_rad_le
        · exact hrt_rad_le
      have hR_le2 :
          (if addR.isEmpty then 0 else Nat.log 2 ((addR ++ []).length + 1) + 1) ≤ 2 := by
        by_cases hcond : ∀ i : Fin m, @dist P (d i).toDist q rt.pt ≤ r i + rt.rad
        · have haR : addR = [rt] := by simp [addR, hcond]
          rw [haR]
          have he : ([rt] : List (BallTree P)).isEmpty = false := rfl
          have hl : (([rt] ++ ([] : List (BallTree P))).length : ℕ) = 1 := rfl
          rw [he, hl]; decide
        · have haR : addR = [] := by simp [addR, hcond]
          rw [haR]; simp
      have hL_le2 : (if addL.isEmpty then 0 else Nat.log 2 H₁.length.succ + 1) ≤ 2 := by
        split_ifs
        · exact Nat.zero_le _
        · have hlog3 : Nat.log 2 3 = 1 := by decide
          have := Nat.log_mono_right (b := 2) (by omega : H₁.length.succ ≤ 3)
          omega
      let hOps1 := 1 + 2 +
        ((if addR.isEmpty then 0 else Nat.log 2 ((addR ++ []).length + 1) + 1) +
        (if addL.isEmpty then 0 else Nat.log 2 H₁.length.succ + 1))
      by_cases hgt : ∃ i : Fin m, 2 * rd > ε * r i
      · have hrd_gt : ε * rMin / 2 < rd := by
          obtain ⟨i, hi⟩ := hgt
          have hle_i : rMin ≤ r i := Finset.inf'_le r (Finset.mem_univ i)
          nlinarith
        let elig := bt.subtrees.toFinset.filter fun u ↦
          u.isLeaf = false ∧
          (∀ i : Fin m, @dist P (d i).toDist q u.pt ≤ r i + u.rad) ∧
          (∃ i : Fin m, 2 * u.rad > ε * r i)
        have helig_mem : ∀ u, u ∈ bt.subtrees → u.isLeaf = false →
            (∀ i : Fin m, @dist P (d i).toDist q u.pt ≤ r i + u.rad) →
            (∃ i : Fin m, 2 * u.rad > ε * r i) → u ∈ elig := by
          intro u hu hnl hf hg
          exact Finset.mem_filter.2 ⟨List.mem_toFinset.2 hu, hnl, hf, hg⟩
        have helig_spec : ∀ u ∈ elig,
            u ∈ bt.subtrees ∧ u.isLeaf = false ∧
            (∀ i : Fin m, @dist P (d i).toDist q u.pt ≤ r i + u.rad) ∧
            (∃ i : Fin m, 2 * u.rad > ε * r i) := by
          intro u hu
          have h := Finset.mem_filter.1 hu
          exact ⟨List.mem_toFinset.1 h.1, h.2⟩
        have helig_card := eligible_internal_card_le d dTree heq_dist T q r hr_pos hε
          (by norm_num : (0 : ℝ) < 2) elig helig_spec
        have hH1_par : ∀ u ∈ H₁, u.rad ≤ rd ∧
            ∃ pu ∈ bt.subtrees,
              (∃ s' l' rt', pu = BallTree.node pu.pt pu.rad s' l' rt' ∧
                (u = l' ∨ u = rt')) ∧
              max rd (ε * rMin / 2) ≤ pu.rad := by
          intro u hu
          refine ⟨hH1_rad u hu, BallTree.node p rd s l rt, hbt_sub,
            ⟨s, l, rt, by simp [BallTree.pt_node, BallTree.rad_node], ?_⟩, ?_⟩
          · rcases hmem_H1 u hu with ⟨rfl, _⟩ | ⟨rfl, _⟩
            · exact Or.inl rfl
            · exact Or.inr rfl
          · simp only [BallTree.rad_node]; exact max_le le_rfl hrd_gt.le
        have hHO_par : (H₁ ++ []).length ≤ 1 ∨
            ∀ u ∈ H₁ ++ [],
              ∃ pu ∈ bt.subtrees,
                (∃ s' l' rt', pu = BallTree.node pu.pt pu.rad s' l' rt' ∧
                  (u = l' ∨ u = rt')) ∧
                ε * rMin / 2 ≤ pu.rad := by
          right
          intro u hu
          rw [List.append_nil] at hu
          obtain ⟨_, pu, hpu_sub, hpu_ch, hpu_rad⟩ := hH1_par u hu
          exact ⟨pu, hpu_sub, hpu_ch, (le_max_right _ _).trans hpu_rad⟩
        have hmaxW0 : ((max 1 H₁.length : ℕ) : ℝ) ≤
            (256 * (1 + A / ε)) ^ doublingDim P := by
          have hle2 : max 1 H₁.length ≤ 2 := by omega
          exact (by exact_mod_cast hle2 : ((max 1 H₁.length : ℕ) : ℝ) ≤ 2).trans hW_ge2
        have haux := productRangeQueryWhileFuel_complexity_aux d dTree heq_dist T q r hr_pos hε
          elig helig_mem fuel0 H₁ [] 1 (max 1 H₁.length) hOps1 (3 * m)
          rd hH1_nc hH1_sub (fun _ h ↦ by simp at h)
          (by simpa using hH1_pw) hH1_filt (fun _ h ↦ by simp at h)
          (Or.inr hH1_par) hHO_par hmaxW0
        dsimp only at haux
        set res := productRangeQueryWhileFuel d q r ε fuel0 H₁ [] 1 (max 1 H₁.length) hOps1
          (3 * m)
        change (res.maxHeapWidth : ℝ) ≤ _ ∧ (res.outNodes.length : ℝ) ≤ _ ∧
          res.iterations ≤ _ ∧ res.heapOps ≤ _ ∧ res.distChecks ≤ _ at haux
        have hcard_le : (elig ∩ (H₁.flatMap BallTree.subtrees).toFinset).card ≤ elig.card :=
          Finset.card_le_card Finset.inter_subset_left
        have hit_real : (res.iterations : ℝ) ≤
            1 + (288 * (1 + A / ε)) ^ doublingDim P * (Real.logb 2 (metricSpread P) + 4) +
            (res.outNodes.length : ℝ) := by
          have h1 : (res.iterations : ℝ) ≤
              1 + (elig.card : ℝ) + (res.outNodes.length : ℝ) := by
            have := haux.2.2.1
            simp only [List.length_nil, Nat.sub_zero] at this
            exact_mod_cast (by omega : res.iterations ≤ 1 + elig.card + res.outNodes.length)
          have h2 : (elig.card : ℝ) ≤
              (288 * (1 + A / ε)) ^ doublingDim P * (Real.logb 2 (metricSpread P) + 4) :=
            helig_card.trans (mul_le_mul_of_nonneg_right hB_ge hlog_ge)
          linarith
        have hpush_le' :
            (if addR.isEmpty then 0 else Nat.log 2 ((addR ++ []).length + 1) + 1) +
            (if addL.isEmpty then 0 else Nat.log 2 H₁.length.succ + 1) ≤
            2 * (Nat.log 2 (res.maxHeapWidth + 1) + 1) := by
          have hmW : H₁.length ≤ res.maxHeapWidth :=
            (le_max_right 1 H₁.length).trans
              (while_maxHeapWidth_ge d q r ε fuel0 H₁ [] 1 (max 1 H₁.length) hOps1 (3 * m))
          have hR : (if addR.isEmpty then 0 else Nat.log 2 ((addR ++ []).length + 1) + 1) ≤
              Nat.log 2 (res.maxHeapWidth + 1) + 1 := by
            split_ifs with hrE
            · exact Nat.zero_le _
            · have : (addR ++ ([] : List (BallTree P))).length ≤ H₁.length := by
                simp only [H₁, List.length_append]; omega
              exact Nat.add_le_add_right (Nat.log_mono_right (by omega)) 1
          have hL : (if addL.isEmpty then 0 else Nat.log 2 H₁.length.succ + 1) ≤
              Nat.log 2 (res.maxHeapWidth + 1) + 1 := by
            split_ifs with hlE
            · exact Nat.zero_le _
            · exact Nat.add_le_add_right (Nat.log_mono_right (by omega)) 1
          omega
        have hit_ge1 : 1 ≤ res.iterations :=
          while_iterations_ge d q r ε fuel0 H₁ [] 1 (max 1 H₁.length) hOps1 (3 * m)
        refine ⟨haux.1, haux.2.1, hit_real, ?_, ?_⟩
        · have h1 := haux.2.2.2.1
          have hmW_ge1 : 1 ≤ res.maxHeapWidth :=
            (le_max_left 1 H₁.length).trans
              (while_maxHeapWidth_ge d q r ε fuel0 H₁ [] 1 (max 1 H₁.length) hOps1 (3 * m))
          have hlw_ge2 : 2 ≤ Nat.log 2 (res.maxHeapWidth + 1) + 1 := by
            have : 1 ≤ Nat.log 2 (res.maxHeapWidth + 1) := by
              have hlog2 : Nat.log 2 2 = 1 := by decide
              exact hlog2 ▸ Nat.log_mono_right (by omega)
            omega
          have heq : res.iterations = 1 + (res.iterations - 1) := by omega
          calc res.heapOps
              ≤ hOps1 + 3 * (res.iterations - 1) * (Nat.log 2 (res.maxHeapWidth + 1) + 1) := h1
            _ ≤ 1 + 3 * (Nat.log 2 (res.maxHeapWidth + 1) + 1) +
                  3 * (res.iterations - 1) * (Nat.log 2 (res.maxHeapWidth + 1) + 1) := by
                dsimp only [hOps1]; omega
            _ = 1 + 3 * (1 + (res.iterations - 1)) * (Nat.log 2 (res.maxHeapWidth + 1) + 1) := by
                ring
            _ = 1 + 3 * res.iterations * (Nat.log 2 (res.maxHeapWidth + 1) + 1) := by
                rw [← heq]
        · have h1 := haux.2.2.2.2
          have heq : res.iterations = 1 + (res.iterations - 1) := by omega
          calc res.distChecks
              ≤ 3 * m + 3 * m * (res.iterations - 1) := h1
            _ = 3 * m * (1 + (res.iterations - 1)) := by ring
            _ = 3 * m * res.iterations := by rw [← heq]
      · push Not at hgt
        have hH1_acc : ∀ u ∈ H₁, ∀ i : Fin m,
            @dist P (d i).toDist q u.pt ≤ (1 + ε) * r i - u.rad := by
          intro u hu i
          have h1 := hH1_filt u hu i
          have h2 : 2 * u.rad ≤ 2 * rd := by linarith [hH1_rad u hu]
          have h3 : 2 * rd ≤ ε * r i := hgt i
          linarith
        set res := productRangeQueryWhileFuel d q r ε fuel0 H₁ [] 1 (max 1 H₁.length) hOps1
          (3 * m)
        have hbase := while_accept_all_le_two d q r ε H₁ fuel0 hH1_len hH1_le_f0 hH1_acc [] 1
          (max 1 H₁.length) hOps1 (3 * m)
        dsimp only at hbase
        change res.maxHeapWidth ≤ _ ∧ res.outNodes.length = _ ∧ res.iterations = _ ∧
          res.heapOps ≤ _ ∧ res.distChecks = _ at hbase
        have hmW_le2 : max 1 H₁.length ≤ 2 := by omega
        have hmW_le : res.maxHeapWidth ≤ 2 := by
          have := hbase.1; omega
        have hout_le : res.outNodes.length ≤ 2 := by
          rw [hbase.2.1, List.length_nil, Nat.zero_add]; exact hH1_len
        have hit_le : res.iterations ≤ 3 := by
          rw [hbase.2.2.1]; omega
        refine ⟨(by exact_mod_cast hmW_le : (res.maxHeapWidth : ℝ) ≤ 2).trans hW_ge2,
          (by exact_mod_cast hout_le : (res.outNodes.length : ℝ) ≤ 2).trans hWout_ge2,
          ?_, ?_, ?_⟩
        · have h1 : (res.iterations : ℝ) ≤ 3 := by exact_mod_cast hit_le
          have h2 : (2 : ℝ) ≤ (288 * (1 + A / ε)) ^ doublingDim P := by
            have : (2 : ℝ) ≤ 288 * (1 + A / ε) := by nlinarith [div_pos hA_pos hε]
            exact this.trans ((Real.rpow_one _).symm.le.trans
              (Real.rpow_le_rpow_of_exponent_le (by linarith) hdim_ge1))
          have h3 : 4 ≤ Real.logb 2 (metricSpread P) + 4 := by
            have := Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) (one_le_metricSpread P)
            linarith
          have h4 : 0 ≤ (res.outNodes.length : ℝ) := Nat.cast_nonneg _
          nlinarith
        · have hmW_ge1 : 1 ≤ res.maxHeapWidth :=
            (le_max_left 1 H₁.length).trans
              (while_maxHeapWidth_ge d q r ε fuel0 H₁ [] 1 (max 1 H₁.length) hOps1 (3 * m))
          have hlw_ge2 : 2 ≤ Nat.log 2 (res.maxHeapWidth + 1) + 1 := by
            have : 1 ≤ Nat.log 2 (res.maxHeapWidth + 1) := by
              have hlog2 : Nat.log 2 2 = 1 := by decide
              exact hlog2 ▸ Nat.log_mono_right (by omega)
            omega
          have h1 : res.iterations = 1 + H₁.length := hbase.2.2.1
          have h2 : res.heapOps ≤ hOps1 + 2 * H₁.length := hbase.2.2.2.1
          rcases Nat.eq_zero_or_pos H₁.length with h0 | hpos
          · have hR0 : addR = [] := by
              dsimp [H₁] at h0; rw [List.append_nil, List.length_append] at h0
              exact List.eq_nil_of_length_eq_zero (by omega)
            have hL0 : addL = [] := by
              dsimp [H₁] at h0; rw [List.append_nil, List.length_append] at h0
              exact List.eq_nil_of_length_eq_zero (by omega)
            have h2' : res.heapOps ≤ 3 := by
              dsimp only [hOps1] at h2
              rw [hR0, hL0, h0] at h2
              simp only [List.isEmpty_nil, ↓reduceIte] at h2
              omega
            have hit1 : res.iterations = 1 := by omega
            rw [hit1]
            nlinarith
          · rw [h1]
            have h3 : 1 + 3 * (1 + H₁.length) * 2 ≤
                1 + 3 * (1 + H₁.length) * (Nat.log 2 (res.maxHeapWidth + 1) + 1) :=
              Nat.add_le_add_left (Nat.mul_le_mul_left _ hlw_ge2) 1
            have h4 : res.heapOps ≤ 7 + 2 * H₁.length := by
              dsimp only [hOps1] at h2; omega
            have h5 : 7 + 2 * H₁.length ≤ 1 + 3 * (1 + H₁.length) * 2 := by omega
            exact h4.trans (h5.trans h3)
        · rw [hbase.2.2.2.2, hbase.2.2.1]
          nlinarith

/-- Total query work bound for `productRangeQueryWhile` parameterized by a general base factor
`C` satisfying `256 * (1 + 1 / ε) * A ≤ C` and `288 * (1 + A / ε) ≤ C`. -/
private lemma productRangeQueryWhile_time_core {P : Type*} [Fintype P] [Nontrivial P]
    [DecidableEq P] {m : ℕ} [NeZero m] (d : Fin m → MetricSpace P)
    {S : Finset P} (T : @NetTree P (prodMetric d) S)
    (q : P) (r : Fin m → ℝ) (hr_pos : ∀ i : Fin m, 0 < r i)
    {ε C : ℝ} (hε : 0 < ε)
    (hC1 : 288 * (1 + (Finset.univ.sup' Finset.univ_nonempty r /
      Finset.univ.inf' Finset.univ_nonempty r) / ε) ≤ C)
    (hC2 : 256 * (1 + 1 / ε) * (Finset.univ.sup' Finset.univ_nonempty r /
      Finset.univ.inf' Finset.univ_nonempty r) ≤ C) :
    let δ := ∑ i : Fin m, @doublingDim P (d i)
    let res := productRangeQueryWhile d (@NetTree.toBallTree P (prodMetric d) S T) q r ε
    (res.totalWork : ℝ) ≤
      24 * C ^ (4 * δ) * (Real.logb 2 (@metricSpread P (prodMetric d) _ _) + 4) +
        (res.outputPoints.card : ℝ) := by
  let _ : MetricSpace P := prodMetric d
  dsimp only
  set rMin := Finset.univ.inf' Finset.univ_nonempty r
  set rMax := Finset.univ.sup' Finset.univ_nonempty r
  set A := rMax / rMin
  set δ := ∑ i : Fin m, @doublingDim P (d i)
  set res := productRangeQueryWhile d T.toBallTree q r ε
  obtain ⟨hrMin_pos, hrMin_le_max, hrMax_pos, hA_pos⟩ := inf'_pos_le_sup' r hr_pos
  have hC_ge : 288 ≤ C := by
    have : 288 ≤ 288 * (1 + A / ε) := by nlinarith [div_pos hA_pos hε]
    linarith
  have hδ_ge_m : (m : ℝ) ≤ δ := by
    have h1 : ∀ i : Fin m, (1 : ℝ) ≤ @doublingDim P (d i) := fun i ↦ @one_le_doublingDim P (d i) _ _
    have h2 : ∑ _i : Fin m, (1 : ℝ) ≤ ∑ i : Fin m, @doublingDim P (d i) :=
      Finset.sum_le_sum fun i _ ↦ h1 i
    simpa using h2
  have hδ_nonneg : 0 ≤ δ := by linarith [Nat.cast_nonneg (α := ℝ) m]
  have hdim_le : @doublingDim P (prodMetric d) ≤ 2 * δ := doublingDim_prodMetric_le d
  have hC2_ge1 : 1 ≤ C ^ (2 * δ) := Real.one_le_rpow (by linarith) (by linarith)
  have hm_le_C2 : (m : ℝ) ≤ C ^ (2 * δ) := by
    have hm_le_2m : (m : ℝ) ≤ (2 : ℝ) ^ m := by exact_mod_cast (Nat.lt_two_pow_self (n := m)).le
    have h2m_rpow : (2 : ℝ) ^ m = (2 : ℝ) ^ (m : ℝ) := (Real.rpow_natCast 2 m).symm
    have h2_le_C : (2 : ℝ) ^ (m : ℝ) ≤ C ^ (2 * δ) :=
      (Real.rpow_le_rpow (by norm_num) (by linarith) (Nat.cast_nonneg m)).trans
        (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))
    linarith
  have hbounds :=
    productRangeQueryWhile_tree_bounds d (prodMetric d) (fun _ _ ↦ rfl) T q r hr_pos hε
  have hW_le : (res.maxHeapWidth : ℝ) ≤ C ^ (2 * δ) := by
    have h1 : (256 * (1 + A / ε)) ^ (@doublingDim P (prodMetric d)) ≤
        C ^ (@doublingDim P (prodMetric d)) :=
      Real.rpow_le_rpow (by positivity) (by linarith) (@doublingDim_nonneg P (prodMetric d) _ _)
    have h2 : C ^ (@doublingDim P (prodMetric d)) ≤ C ^ (2 * δ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) hdim_le
    exact hbounds.1.trans (h1.trans h2)
  have hout_le : (res.outNodes.length : ℝ) ≤ C ^ (2 * δ) := by
    have h1 : (256 * (1 + 1 / ε) * A) ^ (@doublingDim P (prodMetric d)) ≤
        C ^ (@doublingDim P (prodMetric d)) :=
      Real.rpow_le_rpow (by positivity) hC2 (@doublingDim_nonneg P (prodMetric d) _ _)
    have h2 : C ^ (@doublingDim P (prodMetric d)) ≤ C ^ (2 * δ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) hdim_le
    exact hbounds.2.1.trans (h1.trans h2)
  have hlog_ge4 : 4 ≤ Real.logb 2 (@metricSpread P (prodMetric d) _ _) + 4 := by
    have := Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) (@one_le_metricSpread P (prodMetric d) _ _)
    linarith
  have hI_le : (res.iterations : ℝ) ≤
      2 * C ^ (2 * δ) * (Real.logb 2 (@metricSpread P (prodMetric d) _ _) + 4) := by
    have h1 : (288 * (1 + A / ε)) ^ (@doublingDim P (prodMetric d)) ≤ C ^ (2 * δ) :=
      (Real.rpow_le_rpow (by positivity) hC1 (@doublingDim_nonneg P (prodMetric d) _ _)).trans
        (Real.rpow_le_rpow_of_exponent_le (by linarith) hdim_le)
    have h_it := hbounds.2.2.1
    have hterm1 : (288 * (1 + A / ε)) ^ (@doublingDim P (prodMetric d)) *
        (Real.logb 2 (@metricSpread P (prodMetric d) _ _) + 4) ≤
        C ^ (2 * δ) * (Real.logb 2 (@metricSpread P (prodMetric d) _ _) + 4) :=
      mul_le_mul_of_nonneg_right h1 (by linarith)
    have hterm2 : 1 + (res.outNodes.length : ℝ) ≤
        C ^ (2 * δ) * (Real.logb 2 (@metricSpread P (prodMetric d) _ _) + 4) := by
      have h2 : 1 + (res.outNodes.length : ℝ) ≤ 2 * C ^ (2 * δ) := by linarith
      nlinarith
    linarith
  have hcorr := productRangeQueryWhile_correct d T.toBallTree T.toBallTree_nodup
    (fun u hu x hx i ↦ by
      have h1 := ((BallTree.isGreedyBallTree_iff.1 T.toBallTree_isGreedyBallTree).2 u hu).2.2.1 x hx
      exact (dist_le_dist_prodMetric d i u.pt x).trans h1)
    q r (fun i ↦ (hr_pos i).le) hε.le
  have hout_eq : (res.outputSize : ℝ) = (res.outputPoints.card : ℝ) := by
    exact_mod_cast hcorr.2.2.2.symm
  have hlogW_le : ((Nat.log 2 (res.maxHeapWidth + 1) + 1 : ℕ) : ℝ) ≤ 2 * C ^ (2 * δ) := by
    have h1 : Nat.log 2 (res.maxHeapWidth + 1) ≤ res.maxHeapWidth := by
      rcases Nat.eq_zero_or_pos res.maxHeapWidth with h0 | hpos
      · simp [h0]
      · have := Nat.log_lt_self 2 (by omega : res.maxHeapWidth + 1 ≠ 0)
        omega
    have h2 : ((Nat.log 2 (res.maxHeapWidth + 1) + 1 : ℕ) : ℝ) ≤ (res.maxHeapWidth : ℝ) + 1 := by
      exact_mod_cast (by omega : Nat.log 2 (res.maxHeapWidth + 1) + 1 ≤ res.maxHeapWidth + 1)
    linarith
  have hHops_real : (res.heapOps : ℝ) ≤
      1 + 3 * (res.iterations : ℝ) * ((Nat.log 2 (res.maxHeapWidth + 1) + 1 : ℕ) : ℝ) := by
    exact_mod_cast hbounds.2.2.2.1
  have hDchk_real : (res.distChecks : ℝ) ≤ 3 * (m : ℝ) * (res.iterations : ℝ) := by
    exact_mod_cast hbounds.2.2.2.2
  have hC4 : C ^ (2 * δ) * C ^ (2 * δ) = C ^ (4 * δ) := by
    rw [← Real.rpow_add (by linarith)]; congr 1; ring
  have hprod1 : (res.iterations : ℝ) * ((Nat.log 2 (res.maxHeapWidth + 1) + 1 : ℕ) : ℝ) ≤
      4 * C ^ (4 * δ) * (Real.logb 2 (@metricSpread P (prodMetric d) _ _) + 4) := by
    calc (res.iterations : ℝ) * ((Nat.log 2 (res.maxHeapWidth + 1) + 1 : ℕ) : ℝ)
        ≤ (2 * C ^ (2 * δ) * (Real.logb 2 (@metricSpread P (prodMetric d) _ _) + 4)) *
            (2 * C ^ (2 * δ)) := mul_le_mul hI_le hlogW_le (by positivity) (by positivity)
      _ = 4 * (C ^ (2 * δ) * C ^ (2 * δ)) *
            (Real.logb 2 (@metricSpread P (prodMetric d) _ _) + 4) := by ring
      _ = 4 * C ^ (4 * δ) * (Real.logb 2 (@metricSpread P (prodMetric d) _ _) + 4) := by rw [hC4]
  have hprod2 : (m : ℝ) * (res.iterations : ℝ) ≤
      2 * C ^ (4 * δ) * (Real.logb 2 (@metricSpread P (prodMetric d) _ _) + 4) := by
    calc (m : ℝ) * (res.iterations : ℝ)
        ≤ C ^ (2 * δ) * (2 * C ^ (2 * δ) *
            (Real.logb 2 (@metricSpread P (prodMetric d) _ _) + 4)) :=
          mul_le_mul hm_le_C2 hI_le (by positivity) (by positivity)
      _ = 2 * (C ^ (2 * δ) * C ^ (2 * δ)) *
            (Real.logb 2 (@metricSpread P (prodMetric d) _ _) + 4) := by ring
      _ = 2 * C ^ (4 * δ) * (Real.logb 2 (@metricSpread P (prodMetric d) _ _) + 4) := by rw [hC4]
  have hC4_ge : C ^ (2 * δ) ≤ C ^ (4 * δ) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have hbase_le : (1 : ℝ) ≤
      C ^ (4 * δ) * (Real.logb 2 (@metricSpread P (prodMetric d) _ _) + 4) := by
    have h1 : (1 : ℝ) ≤ C ^ (4 * δ) := by linarith
    nlinarith
  have htot : (res.totalWork : ℝ) =
      (res.heapOps : ℝ) + (res.distChecks : ℝ) + (res.outputSize : ℝ) := by
    rw [QueryResult.totalWork_eq]; push_cast; ring
  rw [htot, hout_eq]
  linarith

/-- **Theorem 4.2 (`While H ≠ ∅` variant, `0 < ε ≤ 1`)**:
An `m`-metric product range query `(q, r₁, ..., r_m, ε)` with `0 < ε ≤ 1` on a single greedy tree
runs in total time
`24 * (576 * (1 + A / ε)) ^ (4 * δ) * (log₂ Δ + 4) + k = 2^{O(δ)} (1 + A / ε)^{O(δ)} log Δ + k`. -/
public theorem productRangeQueryWhile_time_le {P : Type*} [Fintype P] [Nontrivial P] [DecidableEq P]
    {m : ℕ} [NeZero m] (d : Fin m → MetricSpace P)
    {S : Finset P} (T : @NetTree P (prodMetric d) S)
    (q : P) (r : Fin m → ℝ) (hr_pos : ∀ i : Fin m, 0 < r i)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    let rMin := Finset.univ.inf' Finset.univ_nonempty r
    let rMax := Finset.univ.sup' Finset.univ_nonempty r
    let A := rMax / rMin
    let δ := ∑ i : Fin m, @doublingDim P (d i)
    let res := productRangeQueryWhile d (@NetTree.toBallTree P (prodMetric d) S T) q r ε
    (res.totalWork : ℝ) ≤
      24 * (576 * (1 + A / ε)) ^ (4 * δ) *
        (Real.logb 2 (@metricSpread P (prodMetric d) _ _) + 4) + (res.outputPoints.card : ℝ) := by
  dsimp only
  obtain ⟨hrMin_pos, hrMin_le_max, _, _⟩ := inf'_pos_le_sup' r hr_pos
  set rMin := Finset.univ.inf' Finset.univ_nonempty r
  set rMax := Finset.univ.sup' Finset.univ_nonempty r
  set A := rMax / rMin
  have hA_ge : 1 ≤ A := (one_le_div hrMin_pos).2 hrMin_le_max
  have h1_le : 1 ≤ 1 / ε := (one_le_div hε).2 hε1
  have hC1 : 288 * (1 + A / ε) ≤ 576 * (1 + A / ε) := by
    have : 0 ≤ 1 + A / ε := by positivity
    linarith
  have hC2 : 256 * (1 + 1 / ε) * A ≤ 576 * (1 + A / ε) := by
    have h1 : 1 + 1 / ε ≤ 2 * (1 / ε) := by linarith
    have h1' : 2 * (1 / ε) = 2 / ε := by ring
    have h2 : (1 + 1 / ε) * A ≤ (2 / ε) * A :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have h3 : (2 / ε) * A = 2 * (A / ε) := by ring
    nlinarith
  exact productRangeQueryWhile_time_core d T q r hr_pos hε hC1 hC2

/-- **Theorem 4.2 (`While H ≠ ∅` variant, `Δ = max_i Δ_i`, `0 < ε ≤ 1`)**:
Same query time bound with `Δ` set to the maximum coordinate spread. -/
public theorem productRangeQueryWhile_time_le_maxSpread {P : Type*} [Fintype P] [Nontrivial P]
    [DecidableEq P] {m : ℕ} [NeZero m] (d : Fin m → MetricSpace P)
    {S : Finset P} (T : @NetTree P (prodMetric d) S)
    (q : P) (r : Fin m → ℝ) (hr_pos : ∀ i : Fin m, 0 < r i)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    let rMin := Finset.univ.inf' Finset.univ_nonempty r
    let rMax := Finset.univ.sup' Finset.univ_nonempty r
    let A := rMax / rMin
    let δ := ∑ i : Fin m, @doublingDim P (d i)
    let Δ := Finset.univ.sup' Finset.univ_nonempty (fun i : Fin m ↦ @metricSpread P (d i) _ _)
    let res := productRangeQueryWhile d (@NetTree.toBallTree P (prodMetric d) S T) q r ε
    (res.totalWork : ℝ) ≤
      24 * (576 * (1 + A / ε)) ^ (4 * δ) * (Real.logb 2 Δ + 4) + (res.outputPoints.card : ℝ) := by
  dsimp only
  have hbase := productRangeQueryWhile_time_le d T q r hr_pos hε hε1
  have hsp := metricSpread_prodMetric_le_sup d
  have hpos : 0 < @metricSpread P (prodMetric d) _ _ :=
    lt_of_lt_of_le zero_lt_one (@one_le_metricSpread P (prodMetric d) _ _)
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hpos hsp
  obtain ⟨_, _, _, hA_pos⟩ := inf'_pos_le_sup' r hr_pos
  have hcoef : 0 ≤ 24 * (576 * (1 + (Finset.univ.sup' Finset.univ_nonempty r /
      Finset.univ.inf' Finset.univ_nonempty r) / ε)) ^
      (4 * ∑ i : Fin m, @doublingDim P (d i)) := by positivity
  nlinarith [mul_le_mul_of_nonneg_left (by linarith :
    Real.logb 2 (@metricSpread P (prodMetric d) _ _) + 4 ≤
      Real.logb 2 (Finset.univ.sup' Finset.univ_nonempty
        (fun i : Fin m ↦ @metricSpread P (d i) _ _)) + 4) hcoef]

/-- **Theorem 4.2 (`While H ≠ ∅` variant, unrestricted `0 < ε`)**:
For arbitrary `ε > 0`, `productRangeQueryWhile` runs in total time
`24 * (576 * (1 + A + A / ε)) ^ (4 * δ) * (log₂ Δ + 4) + k`. -/
public theorem productRangeQueryWhile_time_le_of_pos {P : Type*} [Fintype P] [Nontrivial P]
    [DecidableEq P] {m : ℕ} [NeZero m] (d : Fin m → MetricSpace P)
    {S : Finset P} (T : @NetTree P (prodMetric d) S)
    (q : P) (r : Fin m → ℝ) (hr_pos : ∀ i : Fin m, 0 < r i)
    {ε : ℝ} (hε : 0 < ε) :
    let rMin := Finset.univ.inf' Finset.univ_nonempty r
    let rMax := Finset.univ.sup' Finset.univ_nonempty r
    let A := rMax / rMin
    let δ := ∑ i : Fin m, @doublingDim P (d i)
    let res := productRangeQueryWhile d (@NetTree.toBallTree P (prodMetric d) S T) q r ε
    (res.totalWork : ℝ) ≤
      24 * (576 * (1 + A + A / ε)) ^ (4 * δ) *
        (Real.logb 2 (@metricSpread P (prodMetric d) _ _) + 4) + (res.outputPoints.card : ℝ) := by
  dsimp only
  obtain ⟨hrMin_pos, hrMin_le_max, _, hA_pos⟩ := inf'_pos_le_sup' r hr_pos
  have hC1 : 288 * (1 + (Finset.univ.sup' Finset.univ_nonempty r /
      Finset.univ.inf' Finset.univ_nonempty r) / ε) ≤
      576 * (1 + (Finset.univ.sup' Finset.univ_nonempty r /
        Finset.univ.inf' Finset.univ_nonempty r) +
        (Finset.univ.sup' Finset.univ_nonempty r /
          Finset.univ.inf' Finset.univ_nonempty r) / ε) := by
    nlinarith [div_pos hA_pos hε]
  have hC2 : 256 * (1 + 1 / ε) * (Finset.univ.sup' Finset.univ_nonempty r /
      Finset.univ.inf' Finset.univ_nonempty r) ≤
      576 * (1 + (Finset.univ.sup' Finset.univ_nonempty r /
        Finset.univ.inf' Finset.univ_nonempty r) +
        (Finset.univ.sup' Finset.univ_nonempty r /
          Finset.univ.inf' Finset.univ_nonempty r) / ε) := by
    have heq : (1 + 1 / ε) * (Finset.univ.sup' Finset.univ_nonempty r /
        Finset.univ.inf' Finset.univ_nonempty r) =
        Finset.univ.sup' Finset.univ_nonempty r / Finset.univ.inf' Finset.univ_nonempty r +
        (Finset.univ.sup' Finset.univ_nonempty r /
          Finset.univ.inf' Finset.univ_nonempty r) / ε := by
      ring
    rw [mul_assoc, heq]; nlinarith [div_pos hA_pos hε]
  exact productRangeQueryWhile_time_core d T q r hr_pos hε hC1 hC2

/-- **Theorem 4.2 (`While H ≠ ∅` variant, diameter-doubling form)**:
Same query time bound parameterized by `δ = ∑ i, diamDoublingDim (d i)`. -/
public theorem productRangeQueryWhile_time_le_diam {P : Type*} [Fintype P] [Nontrivial P]
    [DecidableEq P] {m : ℕ} [NeZero m] (d : Fin m → MetricSpace P)
    {S : Finset P} (T : @NetTree P (prodMetric d) S)
    (q : P) (r : Fin m → ℝ) (hr_pos : ∀ i : Fin m, 0 < r i)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    let rMin := Finset.univ.inf' Finset.univ_nonempty r
    let rMax := Finset.univ.sup' Finset.univ_nonempty r
    let A := rMax / rMin
    let δ := ∑ i : Fin m, @diamDoublingDim P (d i)
    let res := productRangeQueryWhile d (@NetTree.toBallTree P (prodMetric d) S T) q r ε
    (res.totalWork : ℝ) ≤
      24 * (576 * (1 + A / ε)) ^ (8 * δ) *
        (Real.logb 2 (@metricSpread P (prodMetric d) _ _) + 4) + (res.outputPoints.card : ℝ) := by
  dsimp only
  have hbase := productRangeQueryWhile_time_le d T q r hr_pos hε hε1
  obtain ⟨_, _, _, hA_pos⟩ := inf'_pos_le_sup' r hr_pos
  have hdim_sum : ∑ i : Fin m, @doublingDim P (d i) ≤
      2 * ∑ i : Fin m, @diamDoublingDim P (d i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ @doublingDim_le_two_mul_diamDoublingDim P (d i) _ _
  have hB : 1 ≤ 576 * (1 + (Finset.univ.sup' Finset.univ_nonempty r /
      Finset.univ.inf' Finset.univ_nonempty r) / ε) := by nlinarith [div_pos hA_pos hε]
  have hpow := Real.rpow_le_rpow_of_exponent_le hB (show 4 * ∑ i : Fin m, @doublingDim P (d i) ≤
    8 * ∑ i : Fin m, @diamDoublingDim P (d i) by linarith)
  have hlog : 0 ≤ Real.logb 2 (@metricSpread P (prodMetric d) _ _) + 4 := by
    have hsp :=
      Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) (@one_le_metricSpread P (prodMetric d) _ _)
    linarith
  nlinarith

/-- **Theorem 4.2 (`While H ≠ ∅` variant, diameter-doubling form, `Δ = max_i Δ_i`)**:
Same query time bound with `δ = ∑ i, diamDoublingDim (d i)` and `Δ = max_i Δ_i`. -/
public theorem productRangeQueryWhile_time_le_maxSpread_diam {P : Type*} [Fintype P] [Nontrivial P]
    [DecidableEq P] {m : ℕ} [NeZero m] (d : Fin m → MetricSpace P)
    {S : Finset P} (T : @NetTree P (prodMetric d) S)
    (q : P) (r : Fin m → ℝ) (hr_pos : ∀ i : Fin m, 0 < r i)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    let rMin := Finset.univ.inf' Finset.univ_nonempty r
    let rMax := Finset.univ.sup' Finset.univ_nonempty r
    let A := rMax / rMin
    let δ := ∑ i : Fin m, @diamDoublingDim P (d i)
    let Δ := Finset.univ.sup' Finset.univ_nonempty (fun i : Fin m ↦ @metricSpread P (d i) _ _)
    let res := productRangeQueryWhile d (@NetTree.toBallTree P (prodMetric d) S T) q r ε
    (res.totalWork : ℝ) ≤
      24 * (576 * (1 + A / ε)) ^ (8 * δ) * (Real.logb 2 Δ + 4) + (res.outputPoints.card : ℝ) := by
  dsimp only
  have hbase := productRangeQueryWhile_time_le_diam d T q r hr_pos hε hε1
  have hsp := metricSpread_prodMetric_le_sup d
  have hpos : 0 < @metricSpread P (prodMetric d) _ _ :=
    lt_of_lt_of_le zero_lt_one (@one_le_metricSpread P (prodMetric d) _ _)
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hpos hsp
  obtain ⟨_, _, _, hA_pos⟩ := inf'_pos_le_sup' r hr_pos
  have hcoef : 0 ≤ 24 * (576 * (1 + (Finset.univ.sup' Finset.univ_nonempty r /
      Finset.univ.inf' Finset.univ_nonempty r) / ε)) ^
      (8 * ∑ i : Fin m, @diamDoublingDim P (d i)) := by positivity
  nlinarith [mul_le_mul_of_nonneg_left (by linarith :
    Real.logb 2 (@metricSpread P (prodMetric d) _ _) + 4 ≤
      Real.logb 2 (Finset.univ.sup' Finset.univ_nonempty
        (fun i : Fin m ↦ @metricSpread P (d i) _ _)) + 4) hcoef]

end Papers.arxiv_2603_22500

