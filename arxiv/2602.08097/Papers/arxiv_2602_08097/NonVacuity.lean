module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tian Zhang, Ashwin Padaki, Jiaming Liang,
   Zack Ives, Erik Waingarten, "Prune, Don't Rebuild: Efficiently Tuning $α$-Reachable Graphs
   for Nearest Neighbor Search", arXiv:2602.08097, https://arxiv.org/abs/2602.08097. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_08097.DiskANN
public import Papers.arxiv_2602_08097.SortedEuclidean
public import Papers.arxiv_2602_08097.Unsorted

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push

/-!
# Non-Vacuity Witnesses for `arxiv-2602.08097`

This module constructs an explicit, non-degenerate four-point dataset `P ⊂ EuclideanSpace ℝ (Fin 2)`
(`P.card = 4`, `HasDoublingDim P 2`, `1 < aspectRatio P`) with `α₁ = 3`, `α₂ = 2`, beam width
`L = 2 < P.card`, accuracy `ε = 1 / 2`, and out-of-sample query `q = (1 / 2, 1) ∉ P`, and proves
unconditionally that:

* Slow-preprocessing DiskANN (`IsSlowDiskANN true G 3 ⊤`) produces a genuinely non-complete,
  non-empty directed graph `G` satisfying Lemma 2.2 (`slowDiskANN_reachability_and_degree_bound`).
* Both unsorted and sorted `RP-Tuning` (`α₂ = 2`) produce non-complete subgraphs satisfying
  Lemma 3.3 (`rpTuning_maxOutDegree_bound`), Theorem 3.1 (`unsorted_rpTuning_isAlphaReachable`),
  Theorem 3.2 Part 1 (`sorted_rpTuning_general_isSortedAlphaReachable`), and Theorem 3.2 Part 2
  (`sorted_rpTuning_euclidean_isSortedAlphaReachable`), with strict improvement
  `1 / (1 / 3 + 1 / 2) < 1 / betaEuc 3 2`.
* `GreedySearch` on the non-complete tuned graph `G_sorted` terminates with `Lset.card = 2 < 4`
  and simultaneously satisfies all four Theorem 2.3 guarantees (`greedySearch_terminal_general`,
  `greedySearch_steps_general`, `greedySearch_terminal_euclidean`,
  `greedySearch_steps_euclidean`).
-/

public section

namespace Papers.arxiv_2602_08097

section WitnessConstruction

/-- Helper embedding `(x, y) ↦ (x, y) ∈ EuclideanSpace ℝ (Fin 2)`. -/
private noncomputable def pt2 (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  x • EuclideanSpace.single 0 1 + y • EuclideanSpace.single 1 1

private theorem norm_pt2_sq (x y : ℝ) : ‖pt2 x y‖ ^ 2 = x ^ 2 + y ^ 2 := by
  have h0 : ‖(EuclideanSpace.single (0 : Fin 2) (1 : ℝ))‖ = 1 := by simp
  have h1 : ‖(EuclideanSpace.single (1 : Fin 2) (1 : ℝ))‖ = 1 := by simp
  have horth : inner ℝ (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
      (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) = 0 := by
    simp [EuclideanSpace.inner_single_left]
  rw [pt2, norm_add_sq_real, norm_smul, norm_smul, h0, h1, mul_one, mul_one,
    Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs,
    inner_smul_left, inner_smul_right, horth]
  simp

private theorem pt2_sub (x₁ y₁ x₂ y₂ : ℝ) :
    pt2 x₁ y₁ - pt2 x₂ y₂ = pt2 (x₁ - x₂) (y₁ - y₂) := by
  simp only [pt2, sub_smul]
  abel

private theorem dist_pt2_sq (x₁ y₁ x₂ y₂ : ℝ) :
    dist (pt2 x₁ y₁) (pt2 x₂ y₂) ^ 2 = (x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2 := by
  rw [dist_eq_norm, pt2_sub, norm_pt2_sq]

private theorem pt2_ne_of_dist_sq_pos {x₁ y₁ x₂ y₂ : ℝ}
    (h : 0 < (x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2) : pt2 x₁ y₁ ≠ pt2 x₂ y₂ := by
  intro heq
  have h0 : dist (pt2 x₁ y₁) (pt2 x₂ y₂) ^ 2 = 0 := by rw [heq, dist_self]; norm_num
  rw [dist_pt2_sq] at h0
  linarith

/-- End-to-end non-vacuity witness for Lemma 2.2, Lemma 3.3, Theorem 3.1, and Theorem 3.2
(Parts 1 and 2) on a non-degenerate four-point dataset in `EuclideanSpace ℝ (Fin 2)` with
`α₁ = 3`, `α₂ = 2`, `HasDoublingDim P 2`, `1 < aspectRatio P`, and genuinely non-complete,
non-empty graphs `G`, `G_unsorted`, `G_sorted`. -/
theorem nonvacuity_end_to_end_rpTuning_and_diskANN :
    ∃ (P : Finset (EuclideanSpace ℝ (Fin 2))) (G G_unsorted G_sorted : Digraph P),
      P.card = 4 ∧
      HasDoublingDim P 2 ∧
      1 < aspectRatio P ∧
      (∃ u v : P, u ≠ v ∧ G.Adj u v) ∧
      (∃ u v : P, u ≠ v ∧ ¬ G.Adj u v) ∧
      (∃ u v : P, u ≠ v ∧ ¬ G_unsorted.Adj u v) ∧
      (∃ u v : P, u ≠ v ∧ ¬ G_sorted.Adj u v) ∧
      IsSlowDiskANN true G 3 ⊤ ∧
      IsRPTuning false G G_unsorted 2 ⊤ ∧
      IsRPTuning true G G_sorted 2 ⊤ ∧
      IsSortedAlphaReachable G 3 ∧
      (maxOutDegree G : ℝ) ≤ (2 : ℝ) ^ (2 : ℝ) * (4 * 3) ^ (2 : ℝ) *
        (Real.logb 2 (aspectRatio P) + 1) ∧
      IsAlphaReachable G_unsorted ((3 * 2) / (3 + 2 + 1)) ∧
      (maxOutDegree G_unsorted : ℝ) ≤ (2 : ℝ) ^ (2 : ℝ) * (4 * 2) ^ (2 : ℝ) *
        (Real.logb 2 (aspectRatio P) + 1) ∧
      IsSortedAlphaReachable G_sorted (1 / (1 / 3 + 1 / 2)) ∧
      IsSortedAlphaReachable G_sorted (1 / betaEuc 3 2) ∧
      (1 / (1 / (3 : ℝ) + 1 / 2) < 1 / betaEuc 3 2) ∧
      (maxOutDegree G_sorted : ℝ) ≤ (2 : ℝ) ^ (2 : ℝ) * (4 * 2) ^ (2 : ℝ) *
        (Real.logb 2 (aspectRatio P) + 1) := by
  classical
  let p0 : EuclideanSpace ℝ (Fin 2) := pt2 0 0
  let p1 : EuclideanSpace ℝ (Fin 2) := pt2 3 0
  let p2 : EuclideanSpace ℝ (Fin 2) := pt2 4 0
  let p3 : EuclideanSpace ℝ (Fin 2) := pt2 0 2
  have h01 : p0 ≠ p1 := pt2_ne_of_dist_sq_pos (by norm_num)
  have h02 : p0 ≠ p2 := pt2_ne_of_dist_sq_pos (by norm_num)
  have h03 : p0 ≠ p3 := pt2_ne_of_dist_sq_pos (by norm_num)
  have h12 : p1 ≠ p2 := pt2_ne_of_dist_sq_pos (by norm_num)
  have h13 : p1 ≠ p3 := pt2_ne_of_dist_sq_pos (by norm_num)
  have h23 : p2 ≠ p3 := pt2_ne_of_dist_sq_pos (by norm_num)
  let P : Finset (EuclideanSpace ℝ (Fin 2)) := {p0, p1, p2, p3}
  have hPcard : P.card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [h01, h02, h03]),
      Finset.card_insert_of_notMem (by simp [h12, h13]),
      Finset.card_pair h23]
  let p0P : P := ⟨p0, by simp [P]⟩
  let p1P : P := ⟨p1, by simp [P]⟩
  let p2P : P := ⟨p2, by simp [P]⟩
  let p3P : P := ⟨p3, by simp [P]⟩
  have hp01 : p0P ≠ p1P := fun h ↦ h01 (congrArg Subtype.val h)
  have hp02 : p0P ≠ p2P := fun h ↦ h02 (congrArg Subtype.val h)
  have hp12 : p1P ≠ p2P := fun h ↦ h12 (congrArg Subtype.val h)
  have : Nontrivial P := ⟨⟨p0P, p1P, hp01⟩⟩
  have hdd : HasDoublingDim P 2 := by
    rw [hasDoublingDim_iff]
    intro x r hr
    refine ⟨Finset.univ, ?_, fun y _ ↦ ⟨y, Finset.mem_univ y, by simp [dist_self]; linarith⟩⟩
    have hcard_univ : (Finset.univ : Finset P).card = 4 := by simp [hPcard]
    rw [hcard_univ]
    norm_num
  have hd01 : dist p0 p1 = 3 := by
    have hsq : dist p0 p1 ^ 2 = 3 ^ 2 := by rw [dist_pt2_sq]; norm_num
    nlinarith [dist_nonneg (x := p0) (y := p1)]
  have hd02 : dist p0 p2 = 4 := by
    have hsq : dist p0 p2 ^ 2 = 4 ^ 2 := by rw [dist_pt2_sq]; norm_num
    nlinarith [dist_nonneg (x := p0) (y := p2)]
  have hd12 : dist p1 p2 = 1 := by
    have hsq : dist p1 p2 ^ 2 = 1 ^ 2 := by rw [dist_pt2_sq]; norm_num
    nlinarith [dist_nonneg (x := p1) (y := p2)]
  have hd03 : dist p0 p3 = 2 := by
    have hsq : dist p0 p3 ^ 2 = 2 ^ 2 := by rw [dist_pt2_sq]; norm_num
    nlinarith [dist_nonneg (x := p0) (y := p3)]
  have hd31_sq : dist p3 p1 ^ 2 = 13 := by rw [dist_pt2_sq]; norm_num
  have haspect : 1 < aspectRatio P := by
    have hmin_le : minPosDist P ≤ 1 := by
      have hle := minPosDist_le_dist hp12
      change minPosDist P ≤ dist p1 p2 at hle
      linarith
    have hmax_ge : 4 ≤ maxDist P := by
      have hge := dist_le_maxDist p0P p2P
      change dist p0 p2 ≤ maxDist P at hge
      linarith
    have hmin_pos : 0 < minPosDist P := minPosDist_pos (P := P)
    have hmul : aspectRatio P * minPosDist P = maxDist P := aspectRatio_mul_minPosDist (P := P)
    nlinarith
  obtain ⟨G, hSlow⟩ := isSlowDiskANN_exists (P := P) true 3
  obtain ⟨G_unsorted, hRP_uns⟩ := isRPTuning_exists false G 2
  obtain ⟨G_sorted, hRP_srt⟩ := isRPTuning_exists true G 2
  -- Show `G.Adj p0P p1P` and `¬ G.Adj p0P p2P` via `pruning_spec` and `separation`.
  obtain ⟨cand0, hcand0, hRP0⟩ := (isSlowDiskANN_iff.mp hSlow) p0P
  obtain ⟨V₀, hV₀, hrun0⟩ := isRobustPruneOut_iff.mp hRP0
  have hp1_in_V₀ : p1P ∈ V₀ := (hV₀ p1P).mpr ⟨Or.inl ((hcand0 p1P).mpr hp01.symm), hp01.symm⟩
  have hp1_adj : G.Adj p0P p1P := by
    rw [← mem_outNeighborFinset]
    rcases hrun0.pruning_spec p1P hp1_in_V₀ with hmem | ⟨x, hx_out, hprune, hord⟩
    · exact hmem
    · have hx_ne : x ≠ p0P := fun hx0 ↦ hRP0.notMem_self (hx0 ▸ hx_out)
      have hx_cases : x = p0P ∨ x = p1P ∨ x = p2P ∨ x = p3P := by
        have hmem : x.1 ∈ P := x.2
        simp only [P, Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with h | h | h | h <;>
          [left; (right; left); (right; right; left); (right; right; right)] <;>
          exact Subtype.ext h
      have hord' : dist p0P x ≤ dist p0P p1P := hord rfl
      rcases hx_cases with rfl | rfl | rfl | rfl
      · exact absurd rfl hx_ne
      · exact hx_out
      · exfalso
        change dist p0 p2 ≤ dist p0 p1 at hord'
        linarith
      · exfalso
        change 3 * dist p3 p1 ≤ dist p0 p1 at hprune
        nlinarith [dist_nonneg (x := p3) (y := p1)]
  have hp2_not_adj : ¬ G.Adj p0P p2P := by
    intro hadj2
    have hsep := hrun0.separation p1P (mem_outNeighborFinset.mpr hp1_adj)
      p2P (mem_outNeighborFinset.mpr hadj2) hp12
    change min (dist p0 p1) (dist p0 p2) < 3 * dist p1 p2 at hsep
    rw [hd01, hd02, hd12] at hsep
    norm_num at hsep
  have hSlow_res := slowDiskANN_reachability_and_degree_bound (by norm_num : (0 : ℝ) ≤ 2)
    hdd (by norm_num : (1 : ℝ) < 3) hSlow
  have hUns_reach := unsorted_rpTuning_isAlphaReachable (by norm_num : (1 : ℝ) < 2)
    (by norm_num : (2 : ℝ) ≤ 3) hSlow_res.1.toIsAlphaReachable hRP_uns
  have hUns_deg := rpTuning_maxOutDegree_bound (by norm_num : (0 : ℝ) ≤ 2)
    hdd (by norm_num : (1 : ℝ) < 2) hRP_uns
  have hSrt_gen := sorted_rpTuning_general_isSortedAlphaReachable (by norm_num : (1 : ℝ) < 2)
    (by norm_num : (2 : ℝ) ≤ 3) hSlow_res.1 hRP_srt
  have hSrt_euc := sorted_rpTuning_euclidean_isSortedAlphaReachable (by norm_num : (1 : ℝ) < 2)
    (by norm_num : (2 : ℝ) ≤ 3) hSlow_res.1 hRP_srt
  have hSrt_deg := rpTuning_maxOutDegree_bound (by norm_num : (0 : ℝ) ≤ 2)
    hdd (by norm_num : (1 : ℝ) < 2) hRP_srt
  have hstrict : 1 / (1 / (3 : ℝ) + 1 / 2) < 1 / betaEuc 3 2 :=
    one_div_lt_one_div_of_lt (betaEuc_pos (by norm_num) (by norm_num))
      (betaEuc_lt_sum_inv (by norm_num) (by norm_num))
  exact ⟨P, G, G_unsorted, G_sorted, hPcard, hdd, haspect,
    ⟨p0P, p1P, hp01, hp1_adj⟩,
    ⟨p0P, p2P, hp02, hp2_not_adj⟩,
    ⟨p0P, p2P, hp02, fun h ↦ hp2_not_adj (hRP_uns.le h)⟩,
    ⟨p0P, p2P, hp02, fun h ↦ hp2_not_adj (hRP_srt.le h)⟩,
    hSlow, hRP_uns, hRP_srt,
    hSlow_res.1, hSlow_res.2,
    hUns_reach, hUns_deg,
    hSrt_gen, hSrt_euc, hstrict, hSrt_deg⟩

/-- End-to-end non-vacuity witness for all four Theorem 2.3 (`GreedySearch`) guarantees on a
non-complete tuned graph `G_sorted` over `P ⊂ EuclideanSpace ℝ (Fin 2)` (`P.card = 4`,
`L = 2 < 4`, out-of-sample query `q ∉ P`, `ε = 1 / 2`, `β = 1 / betaEuc 3 2 > 1`). -/
theorem nonvacuity_greedySearch_on_tuned_graph :
    ∃ (P : Finset (EuclideanSpace ℝ (Fin 2))) (G_sorted : Digraph P) (s : P)
      (q : EuclideanSpace ℝ (Fin 2)) (t : ℕ) (Lset Vset : Finset P)
      (a : Fin (Finset.univ : Finset P).card ↪ P) (b : Fin Lset.card ↪ P),
      P.card = 4 ∧
      q ∉ P ∧
      (∃ u v : P, u ≠ v ∧ ¬ G_sorted.Adj u v) ∧
      IsSortedAlphaReachable G_sorted (1 / betaEuc 3 2) ∧
      GreedySearchRun G_sorted s q 2 t Lset Vset ∧
      IsGreedySearchTerminal Lset Vset ∧
      IsOrderedByDist Finset.univ q a ∧
      IsOrderedByDist Lset q b ∧
      Lset.card = 2 ∧
      (∀ (j : Fin Lset.card) (k : Fin (Finset.univ : Finset P).card), j.1 = k.1 →
        dist (b j : EuclideanSpace ℝ (Fin 2)) q ≤
          ((1 / betaEuc 3 2 + 1) / (1 / betaEuc 3 2 - 1)) *
            dist (a k : EuclideanSpace ℝ (Fin 2)) q) ∧
      (∀ (j : Fin Lset.card) (k : Fin (Finset.univ : Finset P).card), j.1 = k.1 →
        dist (b j : EuclideanSpace ℝ (Fin 2)) q ≤
          (1 / 2) + ((1 / betaEuc 3 2 + 1) / (1 / betaEuc 3 2 - 1)) *
            dist (a k : EuclideanSpace ℝ (Fin 2)) q) ∧
      (∀ (j : Fin Lset.card) (k : Fin (Finset.univ : Finset P).card), j.1 = k.1 →
        dist (b j : EuclideanSpace ℝ (Fin 2)) q ≤
          ((1 / betaEuc 3 2) / (1 / betaEuc 3 2 - 1)) *
            dist (a k : EuclideanSpace ℝ (Fin 2)) q) ∧
      (∀ (j : Fin Lset.card) (k : Fin (Finset.univ : Finset P).card), j.1 = k.1 →
        dist (b j : EuclideanSpace ℝ (Fin 2)) q ≤
          (1 / 2) + ((1 / betaEuc 3 2) / (1 / betaEuc 3 2 - 1)) *
            dist (a k : EuclideanSpace ℝ (Fin 2)) q) := by
  classical
  obtain ⟨P, -, -, G_sorted, hPcard, -, -, -, -, -, hNonComp, -, -, -, -, -, -, -, -,
    hSrt_euc, hstrict, -⟩ := nonvacuity_end_to_end_rpTuning_and_diskANN
  have hβ_gt1 : 1 < 1 / betaEuc 3 2 := by
    have h65 : (1 : ℝ) < 1 / (1 / 3 + 1 / 2) := by norm_num
    linarith
  have hPne : P.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨s_val, hs_mem⟩ := hPne
  let s : P := ⟨s_val, hs_mem⟩
  -- Pick a query `q ∉ P` (exists since `EuclideanSpace ℝ (Fin 2)` is infinite).
  have hinf : ¬ (Set.univ : Set (EuclideanSpace ℝ (Fin 2))).Finite := Set.infinite_univ
  have hq_ex : ∃ q : EuclideanSpace ℝ (Fin 2), q ∉ P := by
    by_contra hall
    push Not at hall
    exact hinf (P.finite_toSet.subset (fun x _ ↦ hall x))
  obtain ⟨q, hq_not⟩ := hq_ex
  obtain ⟨t, Lset, Vset, -, hrun, hterm⟩ := greedySearchRun_terminates_exists G_sorted s q 2
  obtain ⟨a, ha⟩ := exists_isOrderedByDist (Finset.univ : Finset P) q
  obtain ⟨b, hb⟩ := exists_isOrderedByDist Lset q
  have hterm_gen := greedySearch_terminal_general hβ_gt1 (by norm_num) (by omega)
    hSrt_euc.toIsAlphaReachable hrun hterm ha hb
  have hstep_gen := greedySearch_steps_general hβ_gt1 (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num) (by omega) hSrt_euc.toIsAlphaReachable hrun (Or.inl hterm) ha hb
  have hterm_euc := greedySearch_terminal_euclidean hβ_gt1 (by norm_num) (by omega)
    hSrt_euc hrun hterm ha hb
  have hstep_euc := greedySearch_steps_euclidean hβ_gt1 (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num) (by omega) hSrt_euc hrun (Or.inl hterm) ha hb
  exact ⟨P, G_sorted, s, q, t, Lset, Vset, a, b, hPcard, hq_not, hNonComp, hSrt_euc,
    hrun, hterm, ha, hb, hterm_gen.1, hterm_gen.2, hstep_gen.2, hterm_euc.2, hstep_euc.2⟩

end WitnessConstruction

end Papers.arxiv_2602_08097
