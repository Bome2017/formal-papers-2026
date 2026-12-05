module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saba Lepsveridze, Sam Zhang, "Graphs with
   connectivity $3/4 - \varepsilon$ are globally synchronizing", arXiv:2608.20010,
   https://arxiv.org/abs/2608.20010. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_20010.Defs

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Elimination of Exact Four-Cluster Local Minima

Formalization of Section 6 of Lepsveridze–Zhang: an exact quarter-turn four-cluster phase
configuration cannot support cross-cluster edges at a local minimum of the Kuramoto energy.
In particular, every vertex and all its neighbors lie in the same cluster, forcing the minimum
degree to be bounded above by `max_j (|B_j| - 1)`.

## Main declarations

- `Papers.arxiv_2608_20010.exact_four_cluster_exists_card_ge`: at an exact quarter-turn local
  minimum on a nonempty finite graph `G`, some cluster `B j` satisfies `G.minDegree + 1 ≤ |B j|`.
- `Papers.arxiv_2608_20010.exact_four_cluster_final_step`: every edge of `G` lies inside a
  single cluster `B j`, and `(G.minDegree : ℝ) ≤ sup'_j (|B j| - 1)`.

## Source correspondence

Corresponds to Section `\label{sec:exact-four-clusters}` of
`main.tex` (`arXiv:2608.20010`):
- `\label{lem:exact-four-cluster-final-step}`: `exact_four_cluster_final_step` and
  `exact_four_cluster_exists_card_ge`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset Filter Topology

namespace Papers.arxiv_2608_20010

/-! ### Auxiliary cluster partitioning and trigonometric identities -/

private lemma zmod4_cases (j : ZMod 4) : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by
  fin_cases j
  · left; rfl
  · right; left; rfl
  · right; right; left; rfl
  · right; right; right; rfl

private lemma sum_zmod4 {M : Type*} [AddCommMonoid M] (f : ZMod 4 → M) :
    ∑ j : ZMod 4, f j = f 0 + f 1 + f 2 + f 3 := by
  have huniv : (Finset.univ : Finset (ZMod 4)) = {0, 1, 2, 3} := by decide
  rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  abel

private lemma eq_of_mem_cluster {V : Type*} (B : ZMod 4 → Finset V)
    (hdisj : ∀ j k : ZMod 4, j ≠ k → Disjoint (B j) (B k))
    {j k : ZMod 4} {v : V} (hj : v ∈ B j) (hk : v ∈ B k) : j = k := by
  by_contra hjk
  exact Finset.disjoint_left.mp (hdisj j k hjk) hj hk

private lemma sum_univ_eq_sum_cluster {V M : Type*} [Fintype V] [AddCommMonoid M]
    (B : ZMod 4 → Finset V) (hdisj : ∀ j k : ZMod 4, j ≠ k → Disjoint (B j) (B k))
    (hcover : ∀ v : V, ∃ j : ZMod 4, v ∈ B j) (f : V → M) :
    ∑ v : V, f v = ∑ j : ZMod 4, ∑ v ∈ B j, f v := by
  classical
  have huniv : (Finset.univ : Finset V) = (Finset.univ : Finset (ZMod 4)).biUnion B := by
    ext v
    simp [hcover v]
  have hpw : Set.PairwiseDisjoint (↑(Finset.univ : Finset (ZMod 4)) : Set (ZMod 4)) B :=
    fun j _ k _ hjk ↦ hdisj j k hjk
  rw [huniv, Finset.sum_biUnion hpw]

private lemma double_sum_univ_eq_sum_cluster {V M : Type*} [Fintype V] [AddCommMonoid M]
    (B : ZMod 4 → Finset V) (hdisj : ∀ j k : ZMod 4, j ≠ k → Disjoint (B j) (B k))
    (hcover : ∀ v : V, ∃ j : ZMod 4, v ∈ B j) (g : V → V → M) :
    ∑ u : V, ∑ v : V, g u v =
      ∑ j : ZMod 4, ∑ k : ZMod 4, ∑ u ∈ B j, ∑ v ∈ B k, g u v := by
  rw [sum_univ_eq_sum_cluster B hdisj hcover]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  calc ∑ u ∈ B j, ∑ v : V, g u v
      = ∑ u ∈ B j, ∑ k : ZMod 4, ∑ v ∈ B k, g u v :=
        Finset.sum_congr rfl fun u _ ↦ sum_univ_eq_sum_cluster B hdisj hcover (g u)
    _ = ∑ k : ZMod 4, ∑ u ∈ B j, ∑ v ∈ B k, g u v := Finset.sum_comm

private lemma cos_quarterTurn_one : Real.Angle.cos (quarterTurn 1) = 0 := by
  rw [quarterTurn_one, Real.Angle.cos_coe, Real.cos_pi_div_two]

private lemma cos_quarterTurn_two : Real.Angle.cos (quarterTurn 2) = -1 := by
  rw [quarterTurn_two, Real.Angle.cos_coe, Real.cos_pi]

private lemma cos_quarterTurn_three : Real.Angle.cos (quarterTurn 3) = 0 := by
  rw [quarterTurn_three, Real.Angle.cos_coe, neg_div, Real.cos_neg, Real.cos_pi_div_two]

private lemma sin_quarterTurn_one : Real.Angle.sin (quarterTurn 1) = 1 := by
  rw [quarterTurn_one, Real.Angle.sin_coe, Real.sin_pi_div_two]

private lemma sin_quarterTurn_two : Real.Angle.sin (quarterTurn 2) = 0 := by
  rw [quarterTurn_two, Real.Angle.sin_coe, Real.sin_pi]

private lemma sin_quarterTurn_three : Real.Angle.sin (quarterTurn 3) = -1 := by
  rw [quarterTurn_three, Real.Angle.sin_coe, neg_div, Real.sin_neg, Real.sin_pi_div_two]

private lemma norm_iPow_sub_add_two_sq (j : ZMod 4) : ‖iPow j - iPow (j + 2)‖ ^ 2 = 4 := by
  rw [iPow_add, iPow_two, mul_neg_one, sub_neg_eq_add, ← two_mul, norm_mul, norm_iPow, mul_one]
  norm_num

private lemma quad_factor_quarterTurn (j k : ZMod 4) :
    Real.Angle.cos (quarterTurn j - quarterTurn k) * ‖iPow j - iPow k‖ ^ 2 =
      if k = j + 2 then -4 else 0 := by
  rw [← map_sub]
  have hne2 : ∀ a : ZMod 4, a ≠ a + 2 := by
    intro a h
    have h2 : (2 : ZMod 4) = 0 := by
      calc (2 : ZMod 4) = (a + 2) - a := by abel
        _ = a - a := by rw [← h]
        _ = 0 := sub_self a
    exact absurd h2 (by decide)
  rcases zmod4_cases (k - j) with h | h | h | h
  · have hkj : k = j := sub_eq_zero.mp h
    rw [hkj, sub_self, sub_self, norm_zero]
    split_ifs with hc
    · exact absurd hc (hne2 j)
    · simp
  · have hk : k = j + 1 := eq_add_of_sub_eq' h
    have hj : j - k = 3 := by
      calc j - k = j - (j + 1) := by rw [hk]
        _ = -1 := by abel
        _ = 3 := by decide
    rw [hj, cos_quarterTurn_three, zero_mul]
    split_ifs with hc
    · have h12 : (1 : ZMod 4) = 2 := by
        calc (1 : ZMod 4) = (j + 1) - j := by abel
          _ = k - j := by rw [hk]
          _ = (j + 2) - j := by rw [hc]
          _ = 2 := by abel
      exact absurd h12 (by decide)
    · rfl
  · have hk : k = j + 2 := eq_add_of_sub_eq' h
    have hj : j - k = 2 := by
      calc j - k = j - (j + 2) := by rw [hk]
        _ = -2 := by abel
        _ = 2 := by decide
    rw [hj, hk, cos_quarterTurn_two, norm_iPow_sub_add_two_sq]
    split_ifs with hc
    · norm_num
    · exact absurd rfl hc
  · have hk : k = j + 3 := eq_add_of_sub_eq' h
    have hj : j - k = 1 := by
      calc j - k = j - (j + 3) := by rw [hk]
        _ = -3 := by abel
        _ = 1 := by decide
    rw [hj, cos_quarterTurn_one, zero_mul]
    split_ifs with hc
    · have h32 : (3 : ZMod 4) = 2 := by
        calc (3 : ZMod 4) = (j + 3) - j := by abel
          _ = k - j := by rw [hk]
          _ = (j + 2) - j := by rw [hc]
          _ = 2 := by abel
      exact absurd h32 (by decide)
    · rfl

/-! ### Step 1: Absence of opposite-cluster edges via second-order stability -/

private lemma no_opp_adjWeight {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {θ : V → Real.Angle} (hmin : IsLocalMin (kuramotoEnergy G) θ) (B : ZMod 4 → Finset V)
    (hdisj : ∀ j k : ZMod 4, j ≠ k → Disjoint (B j) (B k))
    (hcover : ∀ v : V, ∃ j : ZMod 4, v ∈ B j)
    (hphase : ∀ j : ZMod 4, ∀ v ∈ B j, θ v = quarterTurn j) :
    ∀ j : ZMod 4, ∀ u ∈ B j, ∀ v ∈ B (j + 2), adjWeight G u v = 0 := by
  classical
  let c : V → ZMod 4 := fun v ↦ Classical.choose (hcover v)
  have hc_mem : ∀ v : V, v ∈ B (c v) := fun v ↦ Classical.choose_spec (hcover v)
  have hc_eq : ∀ {j : ZMod 4} {v : V}, v ∈ B j → c v = j :=
    fun hv ↦ eq_of_mem_cluster B hdisj (hc_mem _) hv
  let F : V → ℂ := fun v ↦ iPow (c v)
  have h2 := (isSecondOrderStable_def G θ).mp (isSecondOrderStable_of_isLocalMin G hmin) F
  have hpart :
      ∑ u : V, ∑ v : V, adjWeight G u v * Real.Angle.cos (θ u - θ v) * ‖F u - F v‖ ^ 2 =
        -4 * ∑ j : ZMod 4, ∑ u ∈ B j, ∑ v ∈ B (j + 2), adjWeight G u v := by
    rw [double_sum_univ_eq_sum_cluster B hdisj hcover]
    have hblock : ∀ j k : ZMod 4,
        (∑ u ∈ B j, ∑ v ∈ B k,
          adjWeight G u v * Real.Angle.cos (θ u - θ v) * ‖F u - F v‖ ^ 2) =
          if k = j + 2 then -4 * ∑ u ∈ B j, ∑ v ∈ B (j + 2), adjWeight G u v else 0 := by
      intro j k
      have hterm : ∀ u ∈ B j, ∀ v ∈ B k,
          adjWeight G u v * Real.Angle.cos (θ u - θ v) * ‖F u - F v‖ ^ 2 =
            adjWeight G u v * (if k = j + 2 then (-4 : ℝ) else 0) := by
        intro u hu v hv
        rw [hphase j u hu, hphase k v hv]
        change adjWeight G u v * Real.Angle.cos (quarterTurn j - quarterTurn k) *
            ‖iPow (c u) - iPow (c v)‖ ^ 2 = _
        rw [hc_eq hu, hc_eq hv, mul_assoc, quad_factor_quarterTurn]
      calc ∑ u ∈ B j, ∑ v ∈ B k,
            adjWeight G u v * Real.Angle.cos (θ u - θ v) * ‖F u - F v‖ ^ 2
          = ∑ u ∈ B j, ∑ v ∈ B k,
              adjWeight G u v * (if k = j + 2 then (-4 : ℝ) else 0) :=
            Finset.sum_congr rfl fun u hu ↦ Finset.sum_congr rfl fun v hv ↦ hterm u hu v hv
        _ = (if k = j + 2 then (-4 : ℝ) else 0) * ∑ u ∈ B j, ∑ v ∈ B k, adjWeight G u v := by
            simp_rw [← Finset.sum_mul, mul_comm _ (if k = j + 2 then (-4 : ℝ) else 0)]
        _ = if k = j + 2 then -4 * ∑ u ∈ B j, ∑ v ∈ B (j + 2), adjWeight G u v else 0 := by
            split_ifs with h
            · subst h; rfl
            · ring
    simp_rw [hblock]
    have hinner : ∀ j : ZMod 4,
        (∑ k : ZMod 4,
          if k = j + 2 then -4 * ∑ u ∈ B j, ∑ v ∈ B (j + 2), adjWeight G u v else 0) =
          -4 * ∑ u ∈ B j, ∑ v ∈ B (j + 2), adjWeight G u v := by
      intro j
      simp
    simp_rw [hinner, ← Finset.mul_sum]
  rw [hpart] at h2
  have hsum_nonneg : 0 ≤ ∑ j : ZMod 4, ∑ u ∈ B j, ∑ v ∈ B (j + 2), adjWeight G u v :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ adjWeight_nonneg G _ _
  have hsum_zero : ∑ j : ZMod 4, ∑ u ∈ B j, ∑ v ∈ B (j + 2), adjWeight G u v = 0 := by
    linarith
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ adjWeight_nonneg G _ _)] at hsum_zero
  intro j u hu v hv
  have hj0 := hsum_zero j (Finset.mem_univ j)
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ adjWeight_nonneg G _ _)] at hj0
  have hu0 := hj0 u hu
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ adjWeight_nonneg G _ _)] at hu0
  exact hu0 v hv

/-! ### Step 2: Equality of adjacent-cluster edge counts via equilibrium -/

private noncomputable def adjClusterCount {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (B : ZMod 4 → Finset V) (j : ZMod 4) : ℝ :=
  ∑ u ∈ B j, ∑ v ∈ B (j + 1), adjWeight G u v

private lemma adjClusterCount_symm {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (B : ZMod 4 → Finset V) (j : ZMod 4) :
    ∑ u ∈ B (j + 1), ∑ v ∈ B j, adjWeight G u v = adjClusterCount G B j := by
  rw [adjClusterCount, Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
  exact adjWeight_symm G u v

private lemma adjClusterCount_eq_zero_zero {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {θ : V → Real.Angle} (hmin : IsLocalMin (kuramotoEnergy G) θ)
    (B : ZMod 4 → Finset V) (hdisj : ∀ j k : ZMod 4, j ≠ k → Disjoint (B j) (B k))
    (hcover : ∀ v : V, ∃ j : ZMod 4, v ∈ B j)
    (hphase : ∀ j : ZMod 4, ∀ v ∈ B j, θ v = quarterTurn j) (j : ZMod 4) :
    adjClusterCount G B j = adjClusterCount G B 0 := by
  have heq := (isEquilibrium_def G θ).mp (isEquilibrium_of_isLocalMin G hmin)
  have hstep : ∀ k : ZMod 4, adjClusterCount G B (k - 1) = adjClusterCount G B k := by
    intro k
    have hsum :
        ∑ u ∈ B k, ∑ v : V, adjWeight G u v * Real.Angle.sin (θ u - θ v) = 0 :=
      Finset.sum_eq_zero fun u _ ↦ heq u
    have hsplit : ∀ u ∈ B k,
        ∑ v : V, adjWeight G u v * Real.Angle.sin (θ u - θ v) =
          (∑ v ∈ B (k - 1), adjWeight G u v) - (∑ v ∈ B (k + 1), adjWeight G u v) := by
      intro u hu
      rw [sum_univ_eq_sum_cluster B hdisj hcover]
      have hre : (∑ i : ZMod 4, ∑ v ∈ B i, adjWeight G u v * Real.Angle.sin (θ u - θ v)) =
          ∑ d : ZMod 4, ∑ v ∈ B (k + d), adjWeight G u v * Real.Angle.sin (θ u - θ v) :=
        (Fintype.sum_equiv (Equiv.addLeft k)
          (fun d ↦ ∑ v ∈ B (k + d), adjWeight G u v * Real.Angle.sin (θ u - θ v))
          (fun i ↦ ∑ v ∈ B i, adjWeight G u v * Real.Angle.sin (θ u - θ v))
          fun _ ↦ rfl).symm
      rw [hre, sum_zmod4]
      have h0 : ∑ v ∈ B (k + 0), adjWeight G u v * Real.Angle.sin (θ u - θ v) = 0 := by
        refine Finset.sum_eq_zero fun v hv ↦ ?_
        rw [add_zero] at hv
        rw [hphase k u hu, hphase k v hv, sub_self, Real.Angle.sin_zero, mul_zero]
      have h1 : ∑ v ∈ B (k + 1), adjWeight G u v * Real.Angle.sin (θ u - θ v) =
          -(∑ v ∈ B (k + 1), adjWeight G u v) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun v hv ↦ ?_
        rw [hphase k u hu, hphase (k + 1) v hv, ← map_sub,
          show k - (k + 1) = (3 : ZMod 4) by rw [sub_add_eq_sub_sub, sub_self, zero_sub]; decide,
          sin_quarterTurn_three]
        ring
      have h2 : ∑ v ∈ B (k + 2), adjWeight G u v * Real.Angle.sin (θ u - θ v) = 0 := by
        refine Finset.sum_eq_zero fun v hv ↦ ?_
        rw [hphase k u hu, hphase (k + 2) v hv, ← map_sub,
          show k - (k + 2) = (2 : ZMod 4) by rw [sub_add_eq_sub_sub, sub_self, zero_sub]; decide,
          sin_quarterTurn_two, mul_zero]
      have h3 : ∑ v ∈ B (k + 3), adjWeight G u v * Real.Angle.sin (θ u - θ v) =
          ∑ v ∈ B (k - 1), adjWeight G u v := by
        have hk3 : k + 3 = k - 1 := by
          calc k + 3 = k + (-1 : ZMod 4) := by rw [show (3 : ZMod 4) = -1 by decide]
            _ = k - 1 := sub_eq_add_neg k 1 |>.symm
        rw [hk3]
        refine Finset.sum_congr rfl fun v hv ↦ ?_
        rw [hphase k u hu, hphase (k - 1) v hv, ← map_sub,
          show k - (k - 1) = (1 : ZMod 4) by abel, sin_quarterTurn_one, mul_one]
      rw [h0, h1, h2, h3]
      ring
    have hsum' :
        ∑ u ∈ B k, ((∑ v ∈ B (k - 1), adjWeight G u v) -
          (∑ v ∈ B (k + 1), adjWeight G u v)) = 0 := by
      rw [← hsum]
      exact Finset.sum_congr rfl fun u hu ↦ (hsplit u hu).symm
    rw [Finset.sum_sub_distrib] at hsum'
    have hleft :
        ∑ u ∈ B k, ∑ v ∈ B (k - 1), adjWeight G u v = adjClusterCount G B (k - 1) := by
      have hk : k = (k - 1) + 1 := by abel
      nth_rw 1 [hk]
      exact adjClusterCount_symm G B (k - 1)
    rw [hleft] at hsum'
    change adjClusterCount G B (k - 1) - adjClusterCount G B k = 0 at hsum'
    linarith
  rcases zmod4_cases j with rfl | rfl | rfl | rfl
  · rfl
  · exact (hstep 1).symm
  · have h10 : adjClusterCount G B 1 = adjClusterCount G B 0 := (hstep 1).symm
    have h21 : adjClusterCount G B 2 = adjClusterCount G B 1 := (hstep 2).symm
    exact h21.trans h10
  · exact hstep 0

/-! ### Step 3–4: Cubic energy variation along the `(B 0, B 1)` perturbation -/

private noncomputable def deltaAngle (j : ZMod 4) (t : ℝ) : Real.Angle :=
  if j = 0 then (t : Real.Angle) else if j = 1 then (-t : Real.Angle) else 0

private lemma deltaAngle_idx_zero (t : ℝ) : deltaAngle 0 t = (t : Real.Angle) := by
  rw [deltaAngle]
  split_ifs with h0 h1
  · rfl
  · exact absurd rfl h0
  · exact absurd rfl h0

private lemma deltaAngle_idx_one (t : ℝ) : deltaAngle 1 t = (-t : Real.Angle) := by
  rw [deltaAngle]
  split_ifs with h0 h1
  · exact absurd h0 (by decide)
  · rfl
  · exact absurd rfl h1

private lemma deltaAngle_idx_two (t : ℝ) : deltaAngle 2 t = 0 := by
  rw [deltaAngle]
  split_ifs with h0 h1
  · exact absurd h0 (by decide)
  · exact absurd h1 (by decide)
  · rfl

private lemma deltaAngle_idx_three (t : ℝ) : deltaAngle 3 t = 0 := by
  rw [deltaAngle]
  split_ifs with h0 h1
  · exact absurd h0 (by decide)
  · exact absurd h1 (by decide)
  · rfl

private lemma cos_pert_diff_same (j : ZMod 4) (t : ℝ) :
    Real.Angle.cos (quarterTurn j - quarterTurn j) -
      Real.Angle.cos ((quarterTurn j + deltaAngle j t) - (quarterTurn j + deltaAngle j t)) = 0 := by
  simp

private lemma cos_pert_diff_01 (t : ℝ) :
    Real.Angle.cos (quarterTurn 0 - quarterTurn 1) -
      Real.Angle.cos ((quarterTurn 0 + deltaAngle 0 t) - (quarterTurn 1 + deltaAngle 1 t)) =
      -Real.sin (2 * t) := by
  have hLHS : quarterTurn 0 - quarterTurn 1 = quarterTurn 3 := by rw [← map_sub]; rfl
  have hRHS : (quarterTurn 0 + deltaAngle 0 t) - (quarterTurn 1 + deltaAngle 1 t) =
      ((2 * t - Real.pi / 2 : ℝ) : Real.Angle) := by
    rw [deltaAngle_idx_zero, deltaAngle_idx_one, quarterTurn_zero, quarterTurn_one]
    simp only [← Real.Angle.coe_zero, ← Real.Angle.coe_neg, ← Real.Angle.coe_add,
      ← Real.Angle.coe_sub]
    congr 1
    ring
  rw [hLHS, cos_quarterTurn_three, hRHS, Real.Angle.cos_coe, Real.cos_sub_pi_div_two]
  ring

private lemma cos_pert_diff_12 (t : ℝ) :
    Real.Angle.cos (quarterTurn 1 - quarterTurn 2) -
      Real.Angle.cos ((quarterTurn 1 + deltaAngle 1 t) - (quarterTurn 2 + deltaAngle 2 t)) =
      Real.sin t := by
  have hLHS : quarterTurn 1 - quarterTurn 2 = quarterTurn 3 := by rw [← map_sub]; rfl
  have hRHS : (quarterTurn 1 + deltaAngle 1 t) - (quarterTurn 2 + deltaAngle 2 t) =
      ((-(t + Real.pi / 2) : ℝ) : Real.Angle) := by
    rw [deltaAngle_idx_one, deltaAngle_idx_two, quarterTurn_one, quarterTurn_two]
    simp only [← Real.Angle.coe_zero, ← Real.Angle.coe_neg, ← Real.Angle.coe_add,
      ← Real.Angle.coe_sub]
    congr 1
    ring
  rw [hLHS, cos_quarterTurn_three, hRHS, Real.Angle.cos_coe, Real.cos_neg,
    Real.cos_add_pi_div_two]
  ring

private lemma cos_pert_diff_23 (t : ℝ) :
    Real.Angle.cos (quarterTurn 2 - quarterTurn 3) -
      Real.Angle.cos ((quarterTurn 2 + deltaAngle 2 t) - (quarterTurn 3 + deltaAngle 3 t)) = 0 := by
  rw [deltaAngle_idx_two, deltaAngle_idx_three, add_zero, add_zero, sub_self]

private lemma cos_pert_diff_30 (t : ℝ) :
    Real.Angle.cos (quarterTurn 3 - quarterTurn 0) -
      Real.Angle.cos ((quarterTurn 3 + deltaAngle 3 t) - (quarterTurn 0 + deltaAngle 0 t)) =
      Real.sin t := by
  have hLHS : quarterTurn 3 - quarterTurn 0 = quarterTurn 3 := by rw [← map_sub]; rfl
  have hRHS : (quarterTurn 3 + deltaAngle 3 t) - (quarterTurn 0 + deltaAngle 0 t) =
      ((-(t + Real.pi / 2) : ℝ) : Real.Angle) := by
    rw [deltaAngle_idx_three, deltaAngle_idx_zero, quarterTurn_three, quarterTurn_zero]
    simp only [← Real.Angle.coe_zero, ← Real.Angle.coe_add, ← Real.Angle.coe_sub]
    congr 1
    ring
  rw [hLHS, cos_quarterTurn_three, hRHS, Real.Angle.cos_coe, Real.cos_neg,
    Real.cos_add_pi_div_two]
  ring

private lemma cos_pert_diff_swap (j k : ZMod 4) (t : ℝ) :
    Real.Angle.cos (quarterTurn k - quarterTurn j) -
      Real.Angle.cos ((quarterTurn k + deltaAngle k t) - (quarterTurn j + deltaAngle j t)) =
      Real.Angle.cos (quarterTurn j - quarterTurn k) -
        Real.Angle.cos ((quarterTurn j + deltaAngle j t) - (quarterTurn k + deltaAngle k t)) := by
  rw [show quarterTurn k - quarterTurn j = -(quarterTurn j - quarterTurn k) by abel,
    show (quarterTurn k + deltaAngle k t) - (quarterTurn j + deltaAngle j t) =
      -((quarterTurn j + deltaAngle j t) - (quarterTurn k + deltaAngle k t)) by abel,
    Real.Angle.cos_neg, Real.Angle.cos_neg]

private lemma energy_pert_sub_eq {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {θ : V → Real.Angle} (hmin : IsLocalMin (kuramotoEnergy G) θ) (B : ZMod 4 → Finset V)
    (hdisj : ∀ j k : ZMod 4, j ≠ k → Disjoint (B j) (B k))
    (hcover : ∀ v : V, ∃ j : ZMod 4, v ∈ B j)
    (hphase : ∀ j : ZMod 4, ∀ v ∈ B j, θ v = quarterTurn j) (t : ℝ)
    (pert : V → Real.Angle)
    (hpert : ∀ j : ZMod 4, ∀ v ∈ B j, pert v = quarterTurn j + deltaAngle j t) :
    kuramotoEnergy G pert - kuramotoEnergy G θ =
      2 * adjClusterCount G B 0 * Real.sin t * (1 - Real.cos t) := by
  have hopp := no_opp_adjWeight hmin B hdisj hcover hphase
  have hadj_count := adjClusterCount_eq_zero_zero hmin B hdisj hcover hphase
  have hsub_term : ∀ u v : V,
      adjWeight G u v * (1 - Real.Angle.cos (pert u - pert v)) -
        adjWeight G u v * (1 - Real.Angle.cos (θ u - θ v)) =
        adjWeight G u v * (Real.Angle.cos (θ u - θ v) - Real.Angle.cos (pert u - pert v)) :=
    fun u v ↦ by ring
  rw [kuramotoEnergy_def, kuramotoEnergy_def, ← mul_sub, ← Finset.sum_sub_distrib]
  have hsum_eq :
      (∑ u : V, ((∑ v : V, adjWeight G u v * (1 - Real.Angle.cos (pert u - pert v))) -
        ∑ v : V, adjWeight G u v * (1 - Real.Angle.cos (θ u - θ v)))) =
        ∑ u : V, ∑ v : V,
          adjWeight G u v * (Real.Angle.cos (θ u - θ v) - Real.Angle.cos (pert u - pert v)) := by
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun v _ ↦ hsub_term u v
  rw [hsum_eq, double_sum_univ_eq_sum_cluster B hdisj hcover]
  let S : ZMod 4 → ZMod 4 → ℝ := fun j k ↦
    ∑ u ∈ B j, ∑ v ∈ B k,
      adjWeight G u v * (Real.Angle.cos (θ u - θ v) - Real.Angle.cos (pert u - pert v))
  have hS_const : ∀ j k : ZMod 4,
      S j k = (Real.Angle.cos (quarterTurn j - quarterTurn k) -
        Real.Angle.cos ((quarterTurn j + deltaAngle j t) - (quarterTurn k + deltaAngle k t))) *
        ∑ u ∈ B j, ∑ v ∈ B k, adjWeight G u v := by
    intro j k
    dsimp [S]
    have hterm : ∀ u ∈ B j, ∀ v ∈ B k,
        adjWeight G u v * (Real.Angle.cos (θ u - θ v) - Real.Angle.cos (pert u - pert v)) =
          adjWeight G u v * (Real.Angle.cos (quarterTurn j - quarterTurn k) -
            Real.Angle.cos ((quarterTurn j + deltaAngle j t) -
              (quarterTurn k + deltaAngle k t))) := by
      intro u hu v hv
      rw [hphase j u hu, hphase k v hv, hpert j u hu, hpert k v hv]
    calc ∑ u ∈ B j, ∑ v ∈ B k,
          adjWeight G u v * (Real.Angle.cos (θ u - θ v) - Real.Angle.cos (pert u - pert v))
        = ∑ u ∈ B j, ∑ v ∈ B k,
            adjWeight G u v * (Real.Angle.cos (quarterTurn j - quarterTurn k) -
              Real.Angle.cos ((quarterTurn j + deltaAngle j t) -
                (quarterTurn k + deltaAngle k t))) :=
          Finset.sum_congr rfl fun u hu ↦ Finset.sum_congr rfl fun v hv ↦ hterm u hu v hv
      _ = _ := by
          simp_rw [← Finset.sum_mul, mul_comm _ (Real.Angle.cos _ - Real.Angle.cos _)]
  have hS_opp : ∀ j : ZMod 4, S j (j + 2) = 0 := by
    intro j
    dsimp [S]
    refine Finset.sum_eq_zero fun u hu ↦ Finset.sum_eq_zero fun v hv ↦ ?_
    rw [hopp j u hu v hv, zero_mul]
  have hS_00 : S 0 0 = 0 := by rw [hS_const, cos_pert_diff_same, zero_mul]
  have hS_11 : S 1 1 = 0 := by rw [hS_const, cos_pert_diff_same, zero_mul]
  have hS_22 : S 2 2 = 0 := by rw [hS_const, cos_pert_diff_same, zero_mul]
  have hS_33 : S 3 3 = 0 := by rw [hS_const, cos_pert_diff_same, zero_mul]
  have hS_02 : S 0 2 = 0 := by simpa using hS_opp 0
  have hS_20 : S 2 0 = 0 := by
    simpa [show (2 : ZMod 4) + 2 = 0 by decide] using hS_opp 2
  have hS_13 : S 1 3 = 0 := by
    simpa [show (1 : ZMod 4) + 2 = 3 by decide] using hS_opp 1
  have hS_31 : S 3 1 = 0 := by
    simpa [show (3 : ZMod 4) + 2 = 1 by decide] using hS_opp 3
  have hS_01 : S 0 1 = -Real.sin (2 * t) * adjClusterCount G B 0 := by
    rw [hS_const, cos_pert_diff_01]; rfl
  have hS_10 : S 1 0 = -Real.sin (2 * t) * adjClusterCount G B 0 := by
    rw [hS_const, cos_pert_diff_swap, cos_pert_diff_01,
      show (1 : ZMod 4) = 0 + 1 by decide, adjClusterCount_symm]
  have hS_12 : S 1 2 = Real.sin t * adjClusterCount G B 0 := by
    rw [hS_const, cos_pert_diff_12, show (2 : ZMod 4) = 1 + 1 by decide, ← hadj_count 1]
    rfl
  have hS_21 : S 2 1 = Real.sin t * adjClusterCount G B 0 := by
    rw [hS_const, cos_pert_diff_swap, cos_pert_diff_12,
      show (2 : ZMod 4) = 1 + 1 by decide, adjClusterCount_symm, hadj_count 1]
  have hS_23 : S 2 3 = 0 := by rw [hS_const, cos_pert_diff_23, zero_mul]
  have hS_32 : S 3 2 = 0 := by rw [hS_const, cos_pert_diff_swap, cos_pert_diff_23, zero_mul]
  have h31 : (3 : ZMod 4) + 1 = 0 := by decide
  have hS_30 : S 3 0 = Real.sin t * adjClusterCount G B 0 := by
    rw [hS_const, cos_pert_diff_30, ← hadj_count 3, adjClusterCount, h31]
  have hS_03 : S 0 3 = Real.sin t * adjClusterCount G B 0 := by
    rw [hS_const, cos_pert_diff_swap, cos_pert_diff_30, ← hadj_count 3]
    have hswap := adjClusterCount_symm G B 3
    rw [h31] at hswap
    rw [hswap]
  change (1 / 2 : ℝ) * ∑ j : ZMod 4, ∑ k : ZMod 4, S j k = _
  simp_rw [sum_zmod4]
  rw [hS_00, hS_01, hS_02, hS_03, hS_10, hS_11, hS_12, hS_13,
    hS_20, hS_21, hS_22, hS_23, hS_30, hS_31, hS_32, hS_33, Real.sin_two_mul]
  ring

/-! ### Step 5: Elimination of adjacent-cluster edges -/

private lemma adjWeight_eq_one_of_adj {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    {u v : V} (h : G.Adj u v) : adjWeight G u v = 1 := by
  rw [adjWeight_def]
  split_ifs
  rfl

private lemma no_cross_edges_of_exact_four_cluster {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {θ : V → Real.Angle}
    (hmin : IsLocalMin (kuramotoEnergy G) θ) (B : ZMod 4 → Finset V)
    (hdisj : ∀ j k : ZMod 4, j ≠ k → Disjoint (B j) (B k))
    (hcover : ∀ v : V, ∃ j : ZMod 4, v ∈ B j)
    (hphase : ∀ j : ZMod 4, ∀ v ∈ B j, θ v = quarterTurn j) :
    ∀ u v : V, G.Adj u v → ∃ j : ZMod 4, u ∈ B j ∧ v ∈ B j := by
  classical
  let pertθ : ℝ → V → Real.Angle := fun t v ↦
    θ v + (if v ∈ B 0 then (t : Real.Angle) else if v ∈ B 1 then (-t : Real.Angle) else 0)
  have hpert : ∀ t : ℝ, ∀ j : ZMod 4, ∀ v ∈ B j,
      pertθ t v = quarterTurn j + deltaAngle j t := by
    intro t j v hv
    dsimp [pertθ]
    rw [hphase j v hv]
    rcases zmod4_cases j with rfl | rfl | rfl | rfl
    · rw [deltaAngle_idx_zero]
      split_ifs
      rfl
    · have hv0 : v ∉ B 0 := Finset.disjoint_right.mp (hdisj 0 1 (by decide)) hv
      rw [deltaAngle_idx_one]
      split_ifs
      rfl
    · have hv0 : v ∉ B 0 := Finset.disjoint_right.mp (hdisj 0 2 (by decide)) hv
      have hv1 : v ∉ B 1 := Finset.disjoint_right.mp (hdisj 1 2 (by decide)) hv
      rw [deltaAngle_idx_two]
      split_ifs
      rfl
    · have hv0 : v ∉ B 0 := Finset.disjoint_right.mp (hdisj 0 3 (by decide)) hv
      have hv1 : v ∉ B 1 := Finset.disjoint_right.mp (hdisj 1 3 (by decide)) hv
      rw [deltaAngle_idx_three]
      split_ifs
      rfl
  have hcont : Continuous pertθ := by
    refine continuous_pi fun v ↦ ?_
    dsimp [pertθ]
    split_ifs
    · exact continuous_const.add Real.Angle.continuous_coe
    · exact continuous_const.add (Real.Angle.continuous_coe.comp continuous_neg)
    · exact continuous_const
  have h0 : pertθ 0 = θ := by
    ext v
    dsimp [pertθ]
    split_ifs <;> simp
  have hmin0 : IsLocalMin (kuramotoEnergy G) (pertθ 0) := by rwa [h0]
  have hlmin : IsLocalMin (fun t ↦ kuramotoEnergy G (pertθ t)) 0 :=
    hmin0.comp_continuous (g := pertθ) hcont.continuousAt
  have hm_nonneg : 0 ≤ adjClusterCount G B 0 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ adjWeight_nonneg G _ _
  have hm_not_pos : ¬ 0 < adjClusterCount G B 0 := by
    intro hm_pos
    obtain ⟨ε, hε_pos, hε⟩ := Metric.eventually_nhds_iff.mp hlmin
    let t : ℝ := -min (ε / 2) (Real.pi / 4)
    have hmin_pos : 0 < min (ε / 2) (Real.pi / 4) := lt_min (half_pos hε_pos) (by positivity)
    have ht_neg : t < 0 := neg_lt_zero.mpr hmin_pos
    have ht_gt : -Real.pi < t := by
      have : min (ε / 2) (Real.pi / 4) ≤ Real.pi / 4 := min_le_right _ _
      linarith [Real.pi_pos]
    have hdist : dist t 0 < ε := by
      rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos hmin_pos]
      have : min (ε / 2) (Real.pi / 4) ≤ ε / 2 := min_le_left _ _
      linarith
    have hle : kuramotoEnergy G θ ≤ kuramotoEnergy G (pertθ t) := by
      simpa [h0] using hε hdist
    have hsin_neg : Real.sin t < 0 := by
      have hpos : 0 < -t := neg_pos.mpr ht_neg
      have hlt : -t < Real.pi := by linarith
      have hs := Real.sin_pos_of_pos_of_lt_pi hpos hlt
      rw [Real.sin_neg] at hs
      linarith
    have hcos_lt : Real.cos t < 1 := by
      have hmem0 : (0 : ℝ) ∈ Set.Icc 0 Real.pi := ⟨le_rfl, Real.pi_pos.le⟩
      have hmemt : -t ∈ Set.Icc 0 Real.pi := ⟨(neg_pos.mpr ht_neg).le, by linarith⟩
      have hlt := Real.strictAntiOn_cos hmem0 hmemt (neg_pos.mpr ht_neg)
      rwa [Real.cos_zero, Real.cos_neg] at hlt
    have hdiff_neg : kuramotoEnergy G (pertθ t) - kuramotoEnergy G θ < 0 := by
      rw [energy_pert_sub_eq hmin B hdisj hcover hphase t (pertθ t) (hpert t)]
      have h1 : 0 < 2 * adjClusterCount G B 0 := by positivity
      have h2 : 0 < 1 - Real.cos t := sub_pos.mpr hcos_lt
      have h12 : 2 * adjClusterCount G B 0 * Real.sin t < 0 := mul_neg_of_pos_of_neg h1 hsin_neg
      exact mul_neg_of_neg_of_pos h12 h2
    linarith
  have hm_zero : adjClusterCount G B 0 = 0 := le_antisymm (not_lt.mp hm_not_pos) hm_nonneg
  have hadj_zero : ∀ j : ZMod 4, ∀ u ∈ B j, ∀ v ∈ B (j + 1), adjWeight G u v = 0 := by
    intro j
    have hm_j : adjClusterCount G B j = 0 :=
      (adjClusterCount_eq_zero_zero hmin B hdisj hcover hphase j).trans hm_zero
    rw [adjClusterCount, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ adjWeight_nonneg G _ _)] at hm_j
    intro u hu v hv
    have hu0 := hm_j u hu
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ adjWeight_nonneg G _ _)] at hu0
    exact hu0 v hv
  have hopp_zero := no_opp_adjWeight hmin B hdisj hcover hphase
  intro u v huv
  obtain ⟨j, hu⟩ := hcover u
  obtain ⟨k, hv⟩ := hcover v
  rcases zmod4_cases (k - j) with h | h | h | h
  · have hkj : k = j := sub_eq_zero.mp h
    rw [hkj] at hv
    exact ⟨j, hu, hv⟩
  · have hk : k = j + 1 := eq_add_of_sub_eq' h
    rw [hk] at hv
    have hw := hadj_zero j u hu v hv
    rw [adjWeight_eq_one_of_adj G huv] at hw
    norm_num at hw
  · have hk : k = j + 2 := eq_add_of_sub_eq' h
    rw [hk] at hv
    have hw := hopp_zero j u hu v hv
    rw [adjWeight_eq_one_of_adj G huv] at hw
    norm_num at hw
  · have hj : j = k + 1 := by
      have hk : k = j + 3 := eq_add_of_sub_eq' h
      calc j = j + 4 := by rw [show (4 : ZMod 4) = 0 by decide, add_zero]
        _ = (j + 3) + 1 := by rw [show (4 : ZMod 4) = 3 + 1 by decide]; abel
        _ = k + 1 := by rw [← hk]
    rw [hj] at hu
    have hw := hadj_zero k v hv u hu
    rw [adjWeight_eq_one_of_adj G huv.symm] at hw
    norm_num at hw

/-! ### Step 6: Main declarations -/

/-- At an exact quarter-turn local minimum on a nonempty finite graph `G`, some cluster `B j`
contains at least `G.minDegree + 1` vertices. -/
theorem exact_four_cluster_exists_card_ge {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {θ : V → Real.Angle}
    (hmin : IsLocalMin (kuramotoEnergy G) θ) (B : ZMod 4 → Finset V)
    (hdisj : ∀ j k : ZMod 4, j ≠ k → Disjoint (B j) (B k))
    (hcover : ∀ v : V, ∃ j : ZMod 4, v ∈ B j)
    (hphase : ∀ j : ZMod 4, ∀ v ∈ B j, θ v = quarterTurn j) :
    ∃ j : ZMod 4, G.minDegree + 1 ≤ (B j).card := by
  classical
  have hsame := no_cross_edges_of_exact_four_cluster hmin B hdisj hcover hphase
  obtain ⟨v⟩ := ‹Nonempty V›
  obtain ⟨j, hv⟩ := hcover v
  refine ⟨j, ?_⟩
  have hsub : insert v (G.neighborFinset v) ⊆ B j := by
    intro w hw
    rw [Finset.mem_insert] at hw
    rcases hw with rfl | hvw
    · exact hv
    · obtain ⟨k, hvk, hwk⟩ := hsame v w ((G.mem_neighborFinset v w).mp hvw)
      have hkj : k = j := eq_of_mem_cluster B hdisj hvk hv
      rwa [hkj] at hwk
  have hcard : G.degree v + 1 ≤ (B j).card := by
    rw [← G.card_neighborFinset_eq_degree,
      ← Finset.card_insert_of_notMem (G.notMem_neighborFinset_self v)]
    exact Finset.card_le_card hsub
  exact le_trans (Nat.add_le_add_right (G.minDegree_le_degree v) 1) hcard

/-- Exact four-cluster final step: at a local minimum partitioned into four quarter-turn phase
clusters `B 0, B 1, B 2, B 3`, every edge of `G` has both endpoints in the same cluster `B j`,
and consequently `G.minDegree ≤ sup'_j (|B j| - 1)`. -/
theorem exact_four_cluster_final_step {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {θ : V → Real.Angle}
    (hmin : IsLocalMin (kuramotoEnergy G) θ) (B : ZMod 4 → Finset V)
    (hdisj : ∀ j k : ZMod 4, j ≠ k → Disjoint (B j) (B k))
    (hcover : ∀ v : V, ∃ j : ZMod 4, v ∈ B j)
    (hphase : ∀ j : ZMod 4, ∀ v ∈ B j, θ v = quarterTurn j) :
    (∀ u v : V, G.Adj u v → ∃ j : ZMod 4, u ∈ B j ∧ v ∈ B j) ∧
      (G.minDegree : ℝ) ≤
        Finset.univ.sup' Finset.univ_nonempty (fun j : ZMod 4 ↦ ((B j).card : ℝ) - 1) := by
  refine ⟨no_cross_edges_of_exact_four_cluster hmin B hdisj hcover hphase, ?_⟩
  obtain ⟨j, hj⟩ := exact_four_cluster_exists_card_ge hmin B hdisj hcover hphase
  have hjR : (G.minDegree : ℝ) + 1 ≤ ((B j).card : ℝ) := by exact_mod_cast hj
  have hsup : ((B j).card : ℝ) - 1 ≤
      Finset.univ.sup' Finset.univ_nonempty (fun k : ZMod 4 ↦ ((B k).card : ℝ) - 1) :=
    Finset.le_sup' (fun k : ZMod 4 ↦ ((B k).card : ℝ) - 1) (Finset.mem_univ j)
  linarith

end Papers.arxiv_2608_20010
