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

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2602_08097.Defs

import Mathlib.Tactic.Choose
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
# Section 2 & 3 Background Guarantees: DiskANN Degree and GreedySearch Bounds

This module proves unconditionally under standard Lean axioms the DiskANN structural and query
guarantees cited in Sections 2 and 3 of *Prune, Don't Rebuild: Efficiently Tuning α-Reachable
Graphs for Nearest Neighbor Search* (`arXiv:2602.08097`):

* Lemma 2.2 (`lem:degree`, `main.tex:151-155`, citing Indyk & Xu 2023 Lemmas 3.2–3.3) and
  Lemma 3.3 (`main.tex:287-289`): slow-preprocessing DiskANN produces a sorted `α`-reachable
  graph, and any `RobustPrune` / `UnsortedRobustPrune` output has out-degree at most
  `2 ^ (lam * ⌈log₂ (4 * α)⌉) * (log₂ Δ + 1) ≤ 2 ^ lam * (4 * α) ^ lam * (log₂ Δ + 1)`.
* Theorem 2.3 (`thm:sortbeforeprune`, `main.tex:159-167`, citing Gollapudi et al. 2025
  Theorem 1.1):
  - General metrics (`IsAlphaReachable G α`): `GreedySearch` achieves approximation factor
    `(α + 1) / (α - 1)` at termination, and additive-`ε` approximation `ε + ((α + 1) / (α - 1))`
    within `⌈log_α (maxDist P / ε)⌉ + L` steps.
  - Euclidean / real inner product spaces (`IsSortedAlphaReachable G α`): `GreedySearch` achieves
    tightened factor `α / (α - 1)` at termination, and additive-`ε` approximation
    `ε + (α / (α - 1))` within `⌈log_α ((α * maxDist P) ^ 2 / ε ^ 2)⌉ + L` steps.
  - Counterexample (`greedySearch_euclidean_counterexample_without_sorted`): shows that the
    tightened Euclidean factor `α / (α - 1)` fails under unsorted `α`-reachability alone
    (confirming the necessity of sorted `α`-reachability in Theorem 2.3).
-/

public section

namespace Papers.arxiv_2602_08097

section DegreeBounds

/-- Lemma 2.2, Part 1 (`lem:degree`, `main.tex:151-155`): slow-preprocessing DiskANN
`RobustPrune(p, P \ {p}, α, ∞)` produces a sorted `α`-reachable graph. -/
theorem slowDiskANN_isSortedAlphaReachable {P : Type*} [MetricSpace P] [Fintype P]
    {G' : Digraph P} {α : ℝ} (h : IsSlowDiskANN true G' α ⊤) :
    IsSortedAlphaReachable G' α := by
  rw [isSortedAlphaReachable_iff]
  intro p q hpq
  rw [isSortedAlphaReachableFrom_iff]
  obtain ⟨cand, hcand, hRP⟩ := (isSlowDiskANN_iff.mp h) p
  obtain ⟨V₀, hV₀, hrun⟩ := isRobustPruneOut_iff.mp hRP
  have hqV₀ : q ∈ V₀ := (hV₀ q).mpr ⟨Or.inl ((hcand q).mpr hpq.symm), hpq.symm⟩
  rcases hrun.pruning_spec q hqV₀ with hq_out | ⟨x, hx_out, hdist, hord⟩
  · exact Or.inl (mem_outNeighborFinset.mp hq_out)
  · exact Or.inr ⟨x, mem_outNeighborFinset.mp hx_out, hord rfl, hdist⟩

/-- Slow-preprocessing DiskANN (sorted or unsorted) produces an `α`-reachable graph. -/
theorem slowDiskANN_isAlphaReachable {P : Type*} [MetricSpace P] [Fintype P]
    {sorted : Bool} {G' : Digraph P} {α : ℝ} (h : IsSlowDiskANN sorted G' α ⊤) :
    IsAlphaReachable G' α := by
  rw [isAlphaReachable_iff]
  intro p q hpq
  rw [isAlphaReachableFrom_iff]
  obtain ⟨cand, hcand, hRP⟩ := (isSlowDiskANN_iff.mp h) p
  obtain ⟨V₀, hV₀, hrun⟩ := isRobustPruneOut_iff.mp hRP
  have hqV₀ : q ∈ V₀ := (hV₀ q).mpr ⟨Or.inl ((hcand q).mpr hpq.symm), hpq.symm⟩
  rcases hrun.pruning_spec q hqV₀ with hq_out | ⟨x, hx_out, hdist, -⟩
  · exact Or.inl (mem_outNeighborFinset.mp hq_out)
  · exact Or.inr ⟨x, mem_outNeighborFinset.mp hx_out, hdist⟩

/-- Iterated doubling covering: if `P` has doubling dimension at most `lam`, then any closed ball
of radius `r > 0` is covered by at most `(2 ^ lam) ^ m` closed balls of radius `r / 2 ^ m`. -/
theorem hasDoublingDim_cover_iter {P : Type*} [MetricSpace P] {lam : ℝ}
    (hd : HasDoublingDim P lam) (x : P) {r : ℝ} (hr : 0 < r) (m : ℕ) :
    ∃ C : Finset P, (C.card : ℝ) ≤ ((2 : ℝ) ^ lam) ^ m ∧
      ∀ y : P, dist x y ≤ r → ∃ c ∈ C, dist c y ≤ r / (2 : ℝ) ^ m := by
  classical
  induction m with
  | zero =>
      refine ⟨{x}, by simp, fun y hy ↦ ⟨x, Finset.mem_singleton_self x, by simpa using hy⟩⟩
  | succ m ih =>
      obtain ⟨C, hCcard, hCcov⟩ := ih
      have hrm : 0 < r / (2 : ℝ) ^ m := div_pos hr (by positivity)
      have hstep : ∀ c : P, ∃ s : Finset P, (s.card : ℝ) ≤ (2 : ℝ) ^ lam ∧
          ∀ y : P, dist c y ≤ r / (2 : ℝ) ^ m → ∃ c' ∈ s, dist c' y ≤ (r / (2 : ℝ) ^ m) / 2 :=
        fun c ↦ (hasDoublingDim_iff.mp hd) c (r / (2 : ℝ) ^ m) hrm
      choose f hfcard hfcov using hstep
      refine ⟨C.biUnion f, ?_, ?_⟩
      · have hle1 : ((C.biUnion f).card : ℝ) ≤ ∑ c ∈ C, ((f c).card : ℝ) := by
          exact_mod_cast Finset.card_biUnion_le
        have hle2 : ∑ c ∈ C, ((f c).card : ℝ) ≤ ∑ _c ∈ C, (2 : ℝ) ^ lam :=
          Finset.sum_le_sum fun c _ ↦ hfcard c
        rw [Finset.sum_const, nsmul_eq_mul] at hle2
        have hpow_nn : 0 ≤ (2 : ℝ) ^ lam := by positivity
        calc
          ((C.biUnion f).card : ℝ) ≤ (C.card : ℝ) * (2 : ℝ) ^ lam := le_trans hle1 hle2
          _ ≤ ((2 : ℝ) ^ lam) ^ m * (2 : ℝ) ^ lam := mul_le_mul_of_nonneg_right hCcard hpow_nn
          _ = ((2 : ℝ) ^ lam) ^ (m + 1) := by rw [pow_succ]
      · intro y hy
        obtain ⟨c, hcC, hcy⟩ := hCcov y hy
        obtain ⟨c', hc'f, hc'y⟩ := hfcov c y hcy
        refine ⟨c', Finset.mem_biUnion.mpr ⟨c, hcC, hc'f⟩, ?_⟩
        rw [div_div, ← pow_succ] at hc'y
        exact hc'y

/-- Core out-degree bound for `RobustPrune` and `UnsortedRobustPrune` (Indyk & Xu 2023 Lemma 3.3,
cited at `main.tex:151-155, 287-289`): on a nontrivial finite metric space `P` of doubling
dimension `lam ≥ 0` and aspect ratio `Δ = aspectRatio P`, any pruning output `out` with
parameter `α > 1` satisfies
`out.card ≤ 2 ^ lam * (4 * α) ^ lam * (log₂ Δ + 1)`. -/
theorem robustPruneOut_card_bound {P : Type*} [MetricSpace P] [Fintype P] [Nontrivial P]
    {lam α : ℝ} (hlam : 0 ≤ lam) (hd : HasDoublingDim P lam) (hα : 1 < α)
    {sorted : Bool} {G : Digraph P} {p : P} {cand : Finset P} {R : ℕ∞} {out : Finset P}
    (hRP : IsRobustPruneOut sorted G p cand α R out) :
    (out.card : ℝ) ≤ (2 : ℝ) ^ lam * (4 * α) ^ lam * (Real.logb 2 (aspectRatio P) + 1) := by
  classical
  have hα_pos : 0 < α := by linarith
  have hdmin_pos : 0 < minPosDist P := minPosDist_pos (P := P)
  have hΔ_ge : 1 ≤ aspectRatio P := one_le_aspectRatio (P := P)
  have hΔ_pos : 0 < aspectRatio P := lt_of_lt_of_le zero_lt_one hΔ_ge
  have hlogΔ_nn : 0 ≤ Real.logb 2 (aspectRatio P) :=
    Real.logb_nonneg (by norm_num) hΔ_ge
  let K : ℕ := Nat.floor (Real.logb 2 (aspectRatio P))
  have hK_le : (K : ℝ) ≤ Real.logb 2 (aspectRatio P) := Nat.floor_le hlogΔ_nn
  have hlogΔ_lt : Real.logb 2 (aspectRatio P) < (K : ℝ) + 1 := Nat.lt_floor_add_one _
  have hΔ_lt_pow : aspectRatio P < (2 : ℝ) ^ (K + 1) := by
    have hrpow : (2 : ℝ) ^ Real.logb 2 (aspectRatio P) = aspectRatio P :=
      Real.rpow_logb (by norm_num) (by norm_num) hΔ_pos
    rw [← hrpow]
    have hnat : ((2 : ℝ) ^ (K + 1) : ℝ) = (2 : ℝ) ^ ((K + 1 : ℕ) : ℝ) :=
      (Real.rpow_natCast 2 (K + 1)).symm
    rw [hnat]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by push_cast; exact hlogΔ_lt)
  -- Partition `out` into `K + 1` dyadic shells around `p`.
  let S : ℕ → Finset P := fun i ↦
    out.filter (fun v ↦ (2 : ℝ) ^ i * minPosDist P ≤ dist p v ∧
      dist p v < (2 : ℝ) ^ (i + 1) * minPosDist P)
  have hout_sub : out ⊆ (Finset.range (K + 1)).biUnion S := by
    intro v hv
    have hvp : v ≠ p := fun heq ↦ hRP.notMem_self (heq ▸ hv)
    have hlo : minPosDist P ≤ dist p v := minPosDist_le_dist hvp.symm
    have hhi : dist p v < (2 : ℝ) ^ (K + 1) * minPosDist P := by
      calc
        dist p v ≤ maxDist P := dist_le_maxDist p v
        _ = aspectRatio P * minPosDist P := (aspectRatio_mul_minPosDist (P := P)).symm
        _ < (2 : ℝ) ^ (K + 1) * minPosDist P :=
          mul_lt_mul_of_pos_right hΔ_lt_pow hdmin_pos
    have hq_ge : 1 ≤ dist p v / minPosDist P := (one_le_div hdmin_pos).mpr hlo
    have hq_pos : 0 < dist p v / minPosDist P := lt_of_lt_of_le zero_lt_one hq_ge
    have hq_lt : dist p v / minPosDist P < (2 : ℝ) ^ (K + 1) := (div_lt_iff₀ hdmin_pos).mpr hhi
    have hlog_nn : 0 ≤ Real.logb 2 (dist p v / minPosDist P) :=
      Real.logb_nonneg (by norm_num) hq_ge
    have hlog_lt : Real.logb 2 (dist p v / minPosDist P) < (K + 1 : ℕ) := by
      rw [Real.logb_lt_iff_lt_rpow (by norm_num) hq_pos, Real.rpow_natCast]
      exact hq_lt
    let i : ℕ := Nat.floor (Real.logb 2 (dist p v / minPosDist P))
    have hi_lt : i < K + 1 := (Nat.floor_lt hlog_nn).mpr hlog_lt
    have hi_lo : (2 : ℝ) ^ i ≤ dist p v / minPosDist P := by
      rw [← Real.rpow_natCast, ← Real.le_logb_iff_rpow_le (by norm_num) hq_pos]
      exact Nat.floor_le hlog_nn
    have hi_hi : dist p v / minPosDist P < (2 : ℝ) ^ (i + 1) := by
      rw [← Real.rpow_natCast, ← Real.logb_lt_iff_lt_rpow (by norm_num) hq_pos]
      push_cast
      exact Nat.lt_floor_add_one _
    refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr hi_lt, ?_⟩
    exact Finset.mem_filter.mpr ⟨hv, (le_div_iff₀ hdmin_pos).mp hi_lo,
      (div_lt_iff₀ hdmin_pos).mp hi_hi⟩
  -- Bound each shell `S i` by `((2 : ℝ) ^ lam) ^ m` with `m = ⌈log₂ (4 * α)⌉`.
  let m : ℕ := Nat.ceil (Real.logb 2 (4 * α))
  have h4α_ge : 1 ≤ 4 * α := by linarith
  have h4α_pos : 0 < 4 * α := by linarith
  have hlog4α_nn : 0 ≤ Real.logb 2 (4 * α) := Real.logb_nonneg (by norm_num) h4α_ge
  have h4α_le_pow : 4 * α ≤ (2 : ℝ) ^ m := by
    rw [← Real.rpow_natCast, ← Real.logb_le_iff_le_rpow (by norm_num) h4α_pos]
    exact Nat.le_ceil _
  obtain ⟨V₀, -, hrun⟩ := isRobustPruneOut_iff.mp hRP
  have hsep := hrun.separation
  have hshell_bound : ∀ i : ℕ, ((S i).card : ℝ) ≤ ((2 : ℝ) ^ lam) ^ m := by
    intro i
    have hr_pos : 0 < (2 : ℝ) ^ (i + 1) * minPosDist P := by positivity
    obtain ⟨C, hCcard, hCcov⟩ := hasDoublingDim_cover_iter hd p hr_pos m
    have hex : ∀ v : S i, ∃ c : C,
        dist (c : P) (v : P) ≤ (2 : ℝ) ^ (i + 1) * minPosDist P / (2 : ℝ) ^ m := by
      intro v
      have hv_spec := Finset.mem_filter.mp v.2
      obtain ⟨c, hcC, hcv⟩ := hCcov v.1 hv_spec.2.2.le
      exact ⟨⟨c, hcC⟩, hcv⟩
    choose g hg using hex
    have hginj : Function.Injective g := by
      intro u v huv
      by_contra hne
      have hne' : u.1 ≠ v.1 := fun h ↦ hne (Subtype.ext h)
      have hu_spec := Finset.mem_filter.mp u.2
      have hv_spec := Finset.mem_filter.mp v.2
      have h1 := hg u
      have h2 := hg v
      rw [huv] at h1
      have htri : dist u.1 v.1 ≤
          2 * ((2 : ℝ) ^ (i + 1) * minPosDist P / (2 : ℝ) ^ m) := by
        have ht := dist_triangle u.1 (g v).1 v.1
        rw [dist_comm u.1 (g v).1] at ht
        linarith
      have hrad : 2 * ((2 : ℝ) ^ (i + 1) * minPosDist P / (2 : ℝ) ^ m) ≤
          (2 : ℝ) ^ i * minPosDist P / α := by
        rw [le_div_iff₀ hα_pos]
        have hpow_pos : 0 < (2 : ℝ) ^ m := by positivity
        have h2pow : (2 : ℝ) ^ (i + 1) = 2 * (2 : ℝ) ^ i := by rw [pow_succ]; ring
        rw [h2pow]
        have hstep : 2 * (2 * (2 : ℝ) ^ i * minPosDist P / (2 : ℝ) ^ m) * α =
            ((2 : ℝ) ^ i * minPosDist P) * (4 * α / (2 : ℝ) ^ m) := by ring
        rw [hstep]
        have hratio : 4 * α / (2 : ℝ) ^ m ≤ 1 := (div_le_one hpow_pos).mpr h4α_le_pow
        have hnn : 0 ≤ (2 : ℝ) ^ i * minPosDist P := by positivity
        nlinarith
      have hduv : α * dist u.1 v.1 ≤ (2 : ℝ) ^ i * minPosDist P := by
        have hle := le_trans htri hrad
        have hmul := (le_div_iff₀ hα_pos).mp hle
        linarith
      have hmin_ge : (2 : ℝ) ^ i * minPosDist P ≤ min (dist p u.1) (dist p v.1) :=
        le_min hu_spec.2.1 hv_spec.2.1
      have hstrict := hsep u.1 hu_spec.1 v.1 hv_spec.1 hne'
      linarith
    have hcard_le : (S i).card ≤ C.card := by
      have := Fintype.card_le_of_injective g hginj
      simpa using this
    exact le_trans (by exact_mod_cast hcard_le) hCcard
  -- Combine all shells and bound `((2 : ℝ) ^ lam) ^ m ≤ 2 ^ lam * (4 * α) ^ lam`.
  have hout_card : (out.card : ℝ) ≤ (K + 1 : ℝ) * ((2 : ℝ) ^ lam) ^ m := by
    have h1 : (out.card : ℝ) ≤ (((Finset.range (K + 1)).biUnion S).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hout_sub
    have h2 : (((Finset.range (K + 1)).biUnion S).card : ℝ) ≤
        ∑ i ∈ Finset.range (K + 1), ((S i).card : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    have h3 : ∑ i ∈ Finset.range (K + 1), ((S i).card : ℝ) ≤
        ∑ _i ∈ Finset.range (K + 1), ((2 : ℝ) ^ lam) ^ m :=
      Finset.sum_le_sum fun i _ ↦ hshell_bound i
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at h3
    exact le_trans (le_trans h1 h2) h3
  have hm_lt : (m : ℝ) ≤ Real.logb 2 (4 * α) + 1 := (Nat.ceil_lt_add_one hlog4α_nn).le
  have hpow_bound : ((2 : ℝ) ^ lam) ^ m ≤ (2 : ℝ) ^ lam * (4 * α) ^ lam := by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ lam) m, ← Real.rpow_mul (by norm_num)]
    have hexp : lam * (m : ℝ) ≤ lam + Real.logb 2 (4 * α) * lam := by nlinarith
    calc
      (2 : ℝ) ^ (lam * (m : ℝ)) ≤ (2 : ℝ) ^ (lam + Real.logb 2 (4 * α) * lam) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
      _ = (2 : ℝ) ^ lam * (2 : ℝ) ^ (Real.logb 2 (4 * α) * lam) :=
        Real.rpow_add (by norm_num) _ _
      _ = (2 : ℝ) ^ lam * ((2 : ℝ) ^ Real.logb 2 (4 * α)) ^ lam := by
        rw [Real.rpow_mul (by norm_num)]
      _ = (2 : ℝ) ^ lam * (4 * α) ^ lam := by
        rw [Real.rpow_logb (by norm_num) (by norm_num) h4α_pos]
  have hK1_le : (K + 1 : ℝ) ≤ Real.logb 2 (aspectRatio P) + 1 := by linarith
  calc
    (out.card : ℝ) ≤ (K + 1 : ℝ) * ((2 : ℝ) ^ lam) ^ m := hout_card
    _ ≤ (Real.logb 2 (aspectRatio P) + 1) * ((2 : ℝ) ^ lam * (4 * α) ^ lam) :=
      mul_le_mul hK1_le hpow_bound (by positivity) (by linarith)
    _ = (2 : ℝ) ^ lam * (4 * α) ^ lam * (Real.logb 2 (aspectRatio P) + 1) := by ring

/-- Lemma 2.2 (`lem:degree`, `main.tex:151-155`, citing Indyk & Xu 2023 Lemmas 3.2 and 3.3):
applying `RobustPrune(p, P \ {p}, α, ∞)` at every vertex `p ∈ P` yields a sorted `α`-reachable
graph whose maximum out-degree is at most `2 ^ lam * (4 * α) ^ lam * (log₂ Δ + 1)`. -/
theorem slowDiskANN_reachability_and_degree_bound {P : Type*} [MetricSpace P] [Fintype P]
    [Nontrivial P] {lam α : ℝ} (hlam : 0 ≤ lam) (hd : HasDoublingDim P lam) (hα : 1 < α)
    {G' : Digraph P} (h : IsSlowDiskANN true G' α ⊤) :
    IsSortedAlphaReachable G' α ∧
      (maxOutDegree G' : ℝ) ≤
        (2 : ℝ) ^ lam * (4 * α) ^ lam * (Real.logb 2 (aspectRatio P) + 1) := by
  refine ⟨slowDiskANN_isSortedAlphaReachable h, ?_⟩
  obtain ⟨p, hp⟩ := exists_maxOutDegree_eq_outDegree G'
  rw [hp, outDegree_eq_card]
  obtain ⟨cand, -, hRP⟩ := (isSlowDiskANN_iff.mp h) p
  exact robustPruneOut_card_bound hlam hd hα hRP

/-- Lemma 3.3 (`main.tex:287-289`, citing Indyk & Xu 2023 Lemma 3.3): applying
`RobustPrune(p, N_out(p), α, ∞)` (or `UnsortedRobustPrune`) at every vertex `p ∈ P` guarantees
maximum out-degree at most `2 ^ lam * (4 * α) ^ lam * (log₂ Δ + 1)`. -/
theorem rpTuning_maxOutDegree_bound {P : Type*} [MetricSpace P] [Fintype P] [Nontrivial P]
    {lam α : ℝ} (hlam : 0 ≤ lam) (hd : HasDoublingDim P lam) (hα : 1 < α)
    {sorted : Bool} {G G' : Digraph P} (hRP : IsRPTuning sorted G G' α ⊤) :
    (maxOutDegree G' : ℝ) ≤
      (2 : ℝ) ^ lam * (4 * α) ^ lam * (Real.logb 2 (aspectRatio P) + 1) := by
  obtain ⟨p, hp⟩ := exists_maxOutDegree_eq_outDegree G'
  rw [hp, outDegree_eq_card]
  exact robustPruneOut_card_bound hlam hd hα ((isRPTuning_iff.mp hRP) p)

end DegreeBounds

section GreedySearchStepAlgebra

/-- General-metric one-step excess contraction: if `α * dist p' a ≤ dist u a` (`α > 1`), then
`dist p' q - ((α + 1) / (α - 1)) * dist a q` contracts by at least `1 / α`. -/
theorem general_step_excess_le {X : Type*} [MetricSpace X] {α : ℝ} (hα : 1 < α)
    {u p' a q : X} (hdist : α * dist p' a ≤ dist u a) :
    dist p' q - ((α + 1) / (α - 1)) * dist a q ≤
      (1 / α) * (dist u q - ((α + 1) / (α - 1)) * dist a q) := by
  have hα_pos : 0 < α := by linarith
  have hα1_pos : 0 < α - 1 := by linarith
  have h1 : dist p' q ≤ dist p' a + dist a q := dist_triangle p' a q
  have h2 : dist u a ≤ dist u q + dist a q := by
    simpa [dist_comm q a] using dist_triangle u q a
  have h3 : dist p' a ≤ (dist u q + dist a q) / α := by
    rw [le_div_iff₀ hα_pos]
    linarith
  have h4 : dist p' q ≤ (dist u q + dist a q) / α + dist a q := by linarith
  have halg : (dist u q + dist a q) / α + dist a q - ((α + 1) / (α - 1)) * dist a q =
      (1 / α) * (dist u q - ((α + 1) / (α - 1)) * dist a q) := by
    field_simp
    ring
  linarith

/-- Sorted Euclidean one-step quadratic contraction (exact five-term sum-of-squares identity):
in any real inner product space `E`, if `1 < α`, `dist u p' ≤ dist u a`, and
`α * dist p' a ≤ dist u a`, then `dist p' q ^ 2 - ((α / (α - 1)) * dist a q) ^ 2` contracts by at
least `1 / α`. -/
theorem sorted_euclid_step_sq_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {α : ℝ} (hα : 1 < α) {u p' a q : E}
    (hord : dist u p' ≤ dist u a) (hdist : α * dist p' a ≤ dist u a) :
    dist p' q ^ 2 - ((α / (α - 1)) * dist a q) ^ 2 ≤
      (1 / α) * (dist u q ^ 2 - ((α / (α - 1)) * dist a q) ^ 2) := by
  have hα_pos : 0 < α := by linarith
  have hα1_pos : 0 < α - 1 := by linarith
  let s : ℝ := 1 / α
  have hs_pos : 0 < s := by positivity
  have hs_lt : s < 1 := (div_lt_one hα_pos).mpr hα
  have h1s_pos : 0 < 1 - s := by linarith
  have h2s_pos : 0 < 2 - s := by linarith
  let K : ℝ := s * (2 - s) / (1 - s)
  have hK_pos : 0 < K := by positivity
  let w : E := q - u
  let a' : E := a - u
  let v : E := p' - u
  have hw_norm : ‖w‖ = dist u q := by rw [dist_comm, dist_eq_norm]
  have hwa_norm : ‖w - a'‖ = dist a q := by
    have hsub : w - a' = q - a := by simp only [w, a']; abel
    rw [hsub, dist_comm, dist_eq_norm]
  have hwv_norm : ‖w - v‖ = dist p' q := by
    have hsub : w - v = q - p' := by simp only [w, v]; abel
    rw [hsub, dist_comm, dist_eq_norm]
  have hv_le : ‖v‖ ≤ ‖a'‖ := by
    have h1 : ‖v‖ = dist u p' := by rw [dist_comm, dist_eq_norm]
    have h2 : ‖a'‖ = dist u a := by rw [dist_comm, dist_eq_norm]
    linarith
  have hav_le : ‖a' - v‖ ≤ s * ‖a'‖ := by
    have hsub : a' - v = a - p' := by simp only [a', v]; abel
    have h1 : ‖a' - v‖ = dist p' a := by rw [hsub, dist_comm, dist_eq_norm]
    have h2 : ‖a'‖ = dist u a := by rw [dist_comm, dist_eq_norm]
    rw [h1, h2]
    change dist p' a ≤ (1 / α) * dist u a
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hα_pos]
    linarith
  -- Exact sum-of-squares expansion of `s * ‖w‖^2 + (1 / (1 - s)) * ‖w - a'‖^2 - ‖w - v‖^2`.
  have hvec : ‖K • w - ((1 / (1 - s)) • a' - v)‖ ^ 2 =
      K ^ 2 * ‖w‖ ^ 2 + (1 / (1 - s)) ^ 2 * ‖a'‖ ^ 2 + ‖v‖ ^ 2 -
        2 * K * (1 / (1 - s)) * inner ℝ w a' + 2 * K * inner ℝ w v -
        2 * (1 / (1 - s)) * inner ℝ a' v := by
    rw [norm_sub_sq_real, norm_sub_sq_real, inner_sub_right,
      norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      mul_pow, mul_pow, sq_abs, sq_abs,
      inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_left]
    simp only [conj_trivial]
    ring
  have hinner_av : 2 * inner ℝ a' v = ‖a'‖ ^ 2 + ‖v‖ ^ 2 - ‖a' - v‖ ^ 2 := by
    linarith [norm_sub_sq_real a' v]
  have hid : s * ‖w‖ ^ 2 + (1 / (1 - s)) * ‖w - a'‖ ^ 2 - ‖w - v‖ ^ 2 =
      (1 / K) * ‖K • w - ((1 / (1 - s)) • a' - v)‖ ^ 2 +
        (1 / (s * (2 - s))) * (s ^ 2 * ‖a'‖ ^ 2 - ‖a' - v‖ ^ 2) +
        ((1 - s) / (2 - s)) * (‖a'‖ ^ 2 - ‖v‖ ^ 2) := by
    rw [norm_sub_sq_real w a', norm_sub_sq_real w v, hvec]
    have hK_ne : K ≠ 0 := ne_of_gt hK_pos
    have hs_ne : s ≠ 0 := ne_of_gt hs_pos
    have h1s_ne : 1 - s ≠ 0 := ne_of_gt h1s_pos
    have h2s_ne : 2 - s ≠ 0 := ne_of_gt h2s_pos
    have hK_def : K = s * (2 - s) / (1 - s) := rfl
    rw [hK_def]
    field_simp
    linear_combination (1 - s) * hinner_av
  have hterm1 : 0 ≤ (1 / K) * ‖K • w - ((1 / (1 - s)) • a' - v)‖ ^ 2 := by positivity
  have hterm2 : 0 ≤ (1 / (s * (2 - s))) * (s ^ 2 * ‖a'‖ ^ 2 - ‖a' - v‖ ^ 2) := by
    have hsq : ‖a' - v‖ ^ 2 ≤ (s * ‖a'‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hav_le 2
    rw [mul_pow] at hsq
    exact mul_nonneg (by positivity) (sub_nonneg.mpr hsq)
  have hterm3 : 0 ≤ ((1 - s) / (2 - s)) * (‖a'‖ ^ 2 - ‖v‖ ^ 2) := by
    have hsq : ‖v‖ ^ 2 ≤ ‖a'‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hv_le 2
    exact mul_nonneg (by positivity) (sub_nonneg.mpr hsq)
  have hcore : dist p' q ^ 2 ≤ s * dist u q ^ 2 + (1 / (1 - s)) * dist a q ^ 2 := by
    rw [← hwv_norm, ← hw_norm, ← hwa_norm]
    linarith
  have h1s_eq : 1 / (1 - s) = α / (α - 1) := by
    simp only [s]
    field_simp
  have hcore' : dist p' q ^ 2 ≤ (1 / α) * dist u q ^ 2 + (α / (α - 1)) * dist a q ^ 2 := by
    rw [h1s_eq] at hcore
    exact hcore
  have halg : (1 / α) * dist u q ^ 2 + (α / (α - 1)) * dist a q ^ 2 -
      ((α / (α - 1)) * dist a q) ^ 2 =
      (1 / α) * (dist u q ^ 2 - ((α / (α - 1)) * dist a q) ^ 2) := by
    field_simp
    ring
  linarith

end GreedySearchStepAlgebra

section GreedySearchEngine

variable {X : Type*} [MetricSpace X]

/-- Invariant property: vertex `v` is either currently in `Lset` or was outranked by a full beam
of `L` vertices at least as close to `q` as `v`. -/
private def EvictedOrIn {P : Finset X} (Lset : Finset P) (q : X) (L : ℕ) (v : P) : Prop :=
  v ∈ Lset ∨ (Lset.card = L ∧ ∀ w ∈ Lset, dist (w : X) q ≤ dist (v : X) q)

/-- Every `GreedySearchStep` preserves `EvictedOrIn`. -/
private theorem greedySearchStep_preserves_evictedOrIn {P : Finset X} {G : Digraph P} {q : X}
    {L : ℕ} {Lset Vset Lset' Vset' : Finset P}
    (hstep : GreedySearchStep G q L Lset Vset Lset' Vset')
    {v : P} (hv : EvictedOrIn Lset q L v) :
    EvictedOrIn Lset' q L v := by
  obtain ⟨pStar, -, -, -, -, Lcand, hLcand, hsub, hcard, hclose⟩ := greedySearchStep_iff.mp hstep
  rcases hv with hvL | ⟨hLcard, hall⟩
  · by_cases hv' : v ∈ Lset'
    · exact Or.inl hv'
    · right
      have hv_cand : v ∈ Lcand := (hLcand v).mpr (Or.inl hvL)
      have hcard_eq : Lset'.card = L := by
        by_contra hne
        have hlt : Lcand.card < L := by omega
        have hcard_cand : Lset'.card = Lcand.card := by omega
        have heq : Lset' = Lcand := Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard_cand.symm)
        exact hv' (heq ▸ hv_cand)
      exact ⟨hcard_eq, fun w hw ↦ hclose w hw v hv_cand hv'⟩
  · right
    have hLset_sub : Lset ⊆ Lcand := fun u hu ↦ (hLcand u).mpr (Or.inl hu)
    have hL_le : L ≤ Lcand.card := hLcard ▸ Finset.card_le_card hLset_sub
    have hcard_eq : Lset'.card = L := by rw [hcard, min_eq_right hL_le]
    refine ⟨hcard_eq, fun w hw ↦ ?_⟩
    by_contra hgt
    push Not at hgt
    have hsub_all : Lset ⊆ Lset' := by
      intro u hu
      by_contra hunot
      have hwu := hclose w hw u (hLset_sub hu) hunot
      have huv := hall u hu
      linarith
    have heq : Lset = Lset' := Finset.eq_of_subset_of_card_le hsub_all (by omega)
    have hwL : w ∈ Lset := heq ▸ hw
    linarith [hall w hwL]

/-- `GreedySearchStep` maintains beam size `Lset.card ≤ L` and `1 ≤ Lset.card` (when `1 ≤ L`). -/
private theorem greedySearchRun_card_bounds {P : Finset X} {G : Digraph P} {s : P} {q : X}
    {L t : ℕ} {Lset Vset : Finset P} (hL : 1 ≤ L)
    (hrun : GreedySearchRun G s q L t Lset Vset) :
    1 ≤ Lset.card ∧ Lset.card ≤ L := by
  induction hrun with
  | zero => simp [hL]
  | step hprev hstep ih =>
      obtain ⟨pStar, hpStarL, -, -, -, Lcand, hLcand, -, hcard, -⟩ :=
        greedySearchStep_iff.mp hstep
      have hcand_pos : 1 ≤ Lcand.card :=
        Finset.card_pos.mpr ⟨pStar, (hLcand pStar).mpr (Or.inl hpStarL)⟩
      rw [hcard]
      exact ⟨le_min hcand_pos hL, Nat.min_le_right _ _⟩

/-- Every vertex in `Vset` and every out-neighbor of a visited vertex satisfies `EvictedOrIn`. -/
private theorem greedySearchRun_invariants {P : Finset X} {G : Digraph P} {s : P} {q : X}
    {L t : ℕ} {Lset Vset : Finset P}
    (hrun : GreedySearchRun G s q L t Lset Vset) :
    (∀ u ∈ Vset, EvictedOrIn Lset q L u) ∧
    (∀ u ∈ Vset, ∀ v : P, G.Adj u v → EvictedOrIn Lset q L v) := by
  induction hrun with
  | zero =>
      exact ⟨fun _ hu ↦ absurd hu (Finset.notMem_empty _),
        fun _ hu ↦ absurd hu (Finset.notMem_empty _)⟩
  | @step t Lset Vset Lset' Vset' hprev hstep ih =>
      obtain ⟨pStar, hpStarL, -, -, hVset', Lcand, hLcand, hsub, hcard, hclose⟩ :=
        greedySearchStep_iff.mp hstep
      have hcand_ev : ∀ v ∈ Lcand, EvictedOrIn Lset' q L v := by
        intro v hv
        by_cases hv' : v ∈ Lset'
        · exact Or.inl hv'
        · right
          have hcard_eq : Lset'.card = L := by
            by_contra hne
            have hlt : Lcand.card < L := by omega
            have hcard_cand : Lset'.card = Lcand.card := by omega
            have heq := Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard_cand.symm)
            exact hv' (heq ▸ hv)
          exact ⟨hcard_eq, fun w hw ↦ hclose w hw v hv hv'⟩
      constructor
      · intro u hu
        rcases (hVset' u).mp hu with rfl | huV
        · exact hcand_ev u ((hLcand u).mpr (Or.inl hpStarL))
        · exact greedySearchStep_preserves_evictedOrIn hstep (ih.1 u huV)
      · intro u hu v huv
        rcases (hVset' u).mp hu with rfl | huV
        · exact hcand_ev v ((hLcand v).mpr (Or.inr huv))
        · exact greedySearchStep_preserves_evictedOrIn hstep (ih.2 u huV v huv)

/-- `countWithin Lset q r` is monotone nondecreasing across any `GreedySearchStep` whenever
`Lset.card ≤ L`. -/
private theorem greedySearchStep_countWithin_le {P : Finset X} {G : Digraph P} {q : X}
    {L : ℕ} {Lset Vset Lset' Vset' : Finset P}
    (hLcard : Lset.card ≤ L)
    (hstep : GreedySearchStep G q L Lset Vset Lset' Vset') (r : ℝ) :
    countWithin Lset q r ≤ countWithin Lset' q r := by
  obtain ⟨T, hTmem, hTcard⟩ := exists_finset_within Lset q r
  obtain ⟨T', hT'mem, hT'card⟩ := exists_finset_within Lset' q r
  rw [← hTcard, ← hT'card]
  by_cases hsub : T ⊆ T'
  · exact Finset.card_le_card hsub
  · obtain ⟨u, huT, huNotT'⟩ := Finset.not_subset.mp hsub
    have huL : u ∈ Lset := (hTmem u).mp huT |>.1
    have hur : dist (u : X) q ≤ r := (hTmem u).mp huT |>.2
    have huNotL' : u ∉ Lset' := fun hmem ↦ huNotT' ((hT'mem u).mpr ⟨hmem, hur⟩)
    rcases greedySearchStep_preserves_evictedOrIn hstep (Or.inl huL) with hmem | ⟨hcard', hall⟩
    · exact absurd hmem huNotL'
    · have hL'sub : Lset' ⊆ T' := fun w hw ↦ (hT'mem w).mpr ⟨hw, le_trans (hall w hw) hur⟩
      have hT_le_L : T.card ≤ L := le_trans (Finset.card_le_card (fun w hw ↦ (hTmem w).mp hw |>.1))
        hLcard
      have hL_le_T' : L ≤ T'.card := hcard' ▸ Finset.card_le_card hL'sub
      exact le_trans hT_le_L hL_le_T'

/-- Key Phase-2 lemma: under the unified excess contraction axioms, whenever
`1 ≤ countWithin Lset q R` and `countWithin Lset q R < j + 1` (with `j + 1 ≤ L ≤ P.card`), there
must exist an unvisited vertex in `Lset` within distance `R` of `q`. -/
private theorem exists_unvisited_within {P : Finset X} {G : Digraph P} {s : P} {q : X}
    {L t j : ℕ} {Lset Vset : Finset P} {α R eps' : ℝ}
    (hα : 1 < α) (hjL : j + 1 ≤ L) (hLP : L ≤ P.card)
    (heps' : 0 ≤ eps')
    {a : Fin (Finset.univ : Finset P).card ↪ P}
    {Phi : P → ℝ}
    (hPhi_iff : ∀ u : P, Phi u ≤ eps' ↔ dist (u : X) q ≤ R)
    (hPhi_ai : ∀ i : Fin (Finset.univ : Finset P).card, i.1 ≤ j → Phi (a i) ≤ 0)
    (hPhi_step : ∀ i : Fin (Finset.univ : Finset P).card, i.1 ≤ j → ∀ u : P, u ≠ a i →
      G.Adj u (a i) ∨ ∃ p' : P, G.Adj u p' ∧ dist p' (a i) < dist u (a i) ∧
        Phi p' ≤ (1 / α) * Phi u)
    (hrun : GreedySearchRun G s q L t Lset Vset)
    (hpos : 1 ≤ countWithin Lset q R)
    (hlt : countWithin Lset q R < j + 1) :
    ∃ u ∈ Lset, dist (u : X) q ≤ R ∧ u ∉ Vset := by
  classical
  have hcardP : (Finset.univ : Finset P).card = P.card := by simp
  have hα_pos : 0 < α := by linarith
  obtain ⟨B, hBmem, hBcard⟩ := exists_finset_within Lset q R
  by_contra hall_vis
  push Not at hall_vis
  have hBsubV : B ⊆ Vset := fun u hu ↦ hall_vis u ((hBmem u).mp hu).1 ((hBmem u).mp hu).2
  -- By pigeonhole, some `a i` (`i ≤ j`) is not in `B`.
  let I : Finset (Fin (Finset.univ : Finset P).card) := Finset.univ.filter (fun i ↦ i.1 ≤ j)
  have hIcard : I.card = j + 1 := by
    have hjP : j < (Finset.univ : Finset P).card := by omega
    let jFin : Fin (Finset.univ : Finset P).card := ⟨j, hjP⟩
    have hIeq : I = Finset.Iic jFin := by
      ext i
      simp only [I, jFin, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iic]
      exact Iff.rfl
    rw [hIeq, Fin.card_Iic]
  have hnot_sub : ¬ (I.image a ⊆ B) := by
    intro hsub
    have := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ a.injective, hIcard, hBcard] at this
    omega
  obtain ⟨v, hv_img, hv_notB⟩ := Finset.not_subset.mp hnot_sub
  rcases Finset.mem_image.mp hv_img with ⟨i, hiI, rfl⟩
  have hij : i.1 ≤ j := (Finset.mem_filter.mp hiI).2
  -- Pick `u ∈ B` closest to `a i`.
  have hBne : B.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨u, huB, humin⟩ := B.exists_min_image (fun w : P ↦ dist w (a i)) hBne
  have huV : u ∈ Vset := hBsubV huB
  have huPhi : Phi u ≤ eps' := (hPhi_iff u).mpr ((hBmem u).mp huB).2
  have hua_ne : u ≠ a i := fun heq ↦ hv_notB (heq ▸ huB)
  have hinv := (greedySearchRun_invariants hrun).2 u huV
  rcases hPhi_step i hij u hua_ne with hadj | ⟨p', hadj, hcloser, hPhi_p'⟩
  · have haR : dist (a i : X) q ≤ R := (hPhi_iff (a i)).mp (le_trans (hPhi_ai i hij) heps')
    rcases hinv (a i) hadj with haL | ⟨hLcard, hall⟩
    · exact hv_notB ((hBmem (a i)).mpr ⟨haL, haR⟩)
    · have hLsubB : Lset ⊆ B := fun w hw ↦ (hBmem w).mpr ⟨hw, le_trans (hall w hw) haR⟩
      have hcard_ge : L ≤ B.card := hLcard ▸ Finset.card_le_card hLsubB
      omega
  · have hp'Phi : Phi p' ≤ eps' := by
      have hinv_le : (1 / α) * Phi u ≤ eps' := by
        by_cases hu0 : 0 ≤ Phi u
        · have h1 : 1 / α ≤ 1 := (div_le_one hα_pos).mpr hα.le
          nlinarith
        · push Not at hu0
          have h1 : (1 / α) * Phi u ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hu0.le
          linarith
      exact le_trans hPhi_p' hinv_le
    have hp'R : dist (p' : X) q ≤ R := (hPhi_iff p').mp hp'Phi
    rcases hinv p' hadj with hp'L | ⟨hLcard, hall⟩
    · have hp'B : p' ∈ B := (hBmem p').mpr ⟨hp'L, hp'R⟩
      linarith [humin p' hp'B]
    · have hLsubB : Lset ⊆ B := fun w hw ↦ (hBmem w).mpr ⟨hw, le_trans (hall w hw) hp'R⟩
      have hcard_ge : L ≤ B.card := hLcard ▸ Finset.card_le_card hLsubB
      omega

/-- Unified terminal theorem for `GreedySearch`: at termination (`Lset ⊆ Vset`),
`j + 1 ≤ countWithin Lset q R` whenever `Phi u ≤ 0 ↔ dist u q ≤ R` satisfies the contraction
axioms. -/
private theorem greedySearch_master_terminal {P : Finset X} {G : Digraph P} {s : P} {q : X}
    {L t j : ℕ} {Lset Vset : Finset P} {α R : ℝ}
    (hα : 1 < α) (hL : 1 ≤ L) (hjL : j + 1 ≤ L) (hLP : L ≤ P.card)
    {a : Fin (Finset.univ : Finset P).card ↪ P}
    {Phi : P → ℝ}
    (hPhi_mono : ∀ u v : P, dist (u : X) q ≤ dist (v : X) q → Phi u ≤ Phi v)
    (hPhi_iff : ∀ u : P, Phi u ≤ 0 ↔ dist (u : X) q ≤ R)
    (hPhi_ai : ∀ i : Fin (Finset.univ : Finset P).card, i.1 ≤ j → Phi (a i) ≤ 0)
    (hPhi_step : ∀ i : Fin (Finset.univ : Finset P).card, i.1 ≤ j → ∀ u : P, u ≠ a i →
      G.Adj u (a i) ∨ ∃ p' : P, G.Adj u p' ∧ dist p' (a i) < dist u (a i) ∧
        Phi p' ≤ (1 / α) * Phi u)
    (hrun : GreedySearchRun G s q L t Lset Vset)
    (hterm : IsGreedySearchTerminal Lset Vset) :
    j + 1 ≤ countWithin Lset q R := by
  classical
  have hcardP : (Finset.univ : Finset P).card = P.card := by simp
  have hsubV : Lset ⊆ Vset := isGreedySearchTerminal_iff.mp hterm
  have hLne : Lset.Nonempty := Finset.card_pos.mp (greedySearchRun_card_bounds hL hrun).1
  -- First show `1 ≤ countWithin Lset q R` (the closest vertex in `Lset` must have `Phi u ≤ 0`).
  have hpos : 1 ≤ countWithin Lset q R := by
    obtain ⟨u, huL, humin⟩ := Lset.exists_min_image (fun w : P ↦ dist (w : X) q) hLne
    have huPhi : Phi u ≤ 0 := by
      by_contra hgt
      push Not at hgt
      have hi0 : 0 < (Finset.univ : Finset P).card := by omega
      let i0 : Fin (Finset.univ : Finset P).card := ⟨0, hi0⟩
      have ha0 : Phi (a i0) ≤ 0 := hPhi_ai i0 (Nat.zero_le j)
      have hua : u ≠ a i0 := fun heq ↦ by rw [heq] at hgt; linarith
      have hinv := (greedySearchRun_invariants hrun).2 u (hsubV huL)
      rcases hPhi_step i0 (Nat.zero_le j) u hua with hadj | ⟨p', hadj, -, hPhi_p'⟩
      · rcases hinv (a i0) hadj with haL | ⟨-, hall⟩
        · linarith [hPhi_mono u (a i0) (humin (a i0) haL)]
        · linarith [hPhi_mono u (a i0) (hall u huL)]
      · have hlt_u : Phi p' < Phi u := by
          have h1 : 1 / α < 1 := (div_lt_one (by linarith)).mpr hα
          nlinarith
        rcases hinv p' hadj with hp'L | ⟨-, hall⟩
        · linarith [hPhi_mono u p' (humin p' hp'L)]
        · linarith [hPhi_mono u p' (hall u huL)]
    exact countWithin_pos_iff.mpr ⟨u, huL, (hPhi_iff u).mp huPhi⟩
  by_contra hlt
  push Not at hlt
  obtain ⟨u, huL, -, huNotV⟩ := exists_unvisited_within hα hjL hLP le_rfl (a := a) hPhi_iff hPhi_ai
    hPhi_step hrun hpos hlt
  exact huNotV (hsubV huL)

/-- Unified step-bounded theorem for `GreedySearch`: after at most `T₁ + j` steps (where
`(1 / α) ^ T₁ * Phi s ≤ eps'`), we have `j + 1 ≤ countWithin Lset q R`. -/
private theorem greedySearch_master_steps {P : Finset X} {G : Digraph P} {s : P} {q : X}
    {L t T₁ j : ℕ} {Lset Vset : Finset P} {α R eps' : ℝ}
    (hα : 1 < α) (hL : 1 ≤ L) (hjL : j + 1 ≤ L) (hLP : L ≤ P.card)
    (heps' : 0 < eps')
    {a : Fin (Finset.univ : Finset P).card ↪ P}
    {Phi : P → ℝ}
    (hT₁ : (1 / α) ^ T₁ * Phi s ≤ eps')
    (hPhi_mono : ∀ u v : P, dist (u : X) q ≤ dist (v : X) q → Phi u ≤ Phi v)
    (hPhi_iff : ∀ u : P, Phi u ≤ eps' ↔ dist (u : X) q ≤ R)
    (hPhi_ai : ∀ i : Fin (Finset.univ : Finset P).card, i.1 ≤ j → Phi (a i) ≤ 0)
    (hPhi_step : ∀ i : Fin (Finset.univ : Finset P).card, i.1 ≤ j → ∀ u : P, u ≠ a i →
      G.Adj u (a i) ∨ ∃ p' : P, G.Adj u p' ∧ dist p' (a i) < dist u (a i) ∧
        Phi p' ≤ (1 / α) * Phi u)
    (hrun : GreedySearchRun G s q L t Lset Vset)
    (ht : T₁ + j ≤ t) :
    j + 1 ≤ countWithin Lset q R := by
  classical
  have hcardP : (Finset.univ : Finset P).card = P.card := by simp
  have hα_pos : 0 < α := by linarith
  -- Track BOTH Phase-1 geometric decay and Phase-2 count of visited vertices within `R`.
  have hcombined : ∀ {k : ℕ} {Lk Vk : Finset P},
      GreedySearchRun G s q L k Lk Vk →
      (∃ u ∈ Lk, Phi u ≤ (1 / α) ^ k * Phi s) ∨ 1 ≤ countWithin Lk q R := by
    intro k Lk Vk hk
    induction hk with
    | zero =>
        left
        exact ⟨s, Finset.mem_singleton_self s, by simp⟩
    | @step k Lk Vk Lk' Vk' hprev hstep ih =>
        have hLk_le : Lk.card ≤ L := (greedySearchRun_card_bounds hL hprev).2
        by_cases hpos : 1 ≤ countWithin Lk q R
        · exact Or.inr (le_trans hpos (greedySearchStep_countWithin_le hLk_le hstep R))
        · have hzero : countWithin Lk q R = 0 := by omega
          rcases ih with ⟨u0, hu0L, hu0Phi⟩ | hpos'
          · -- Every vertex in `Lk` has `Phi > eps' > 0`.
            have hLk_ne : Lk.Nonempty := ⟨u0, hu0L⟩
            obtain ⟨u, huL, humin⟩ := Lk.exists_min_image (fun w : P ↦ dist (w : X) q) hLk_ne
            have huPhi_gt : eps' < Phi u := by
              by_contra hle
              push Not at hle
              have h1 : 0 < countWithin Lk q R :=
                countWithin_pos_iff.mpr ⟨u, huL, (hPhi_iff u).mp hle⟩
              omega
            have huPhi_le : Phi u ≤ (1 / α) ^ k * Phi s :=
              le_trans (hPhi_mono u u0 (humin u0 hu0L)) hu0Phi
            -- `u` cannot have been visited yet!
            have huNotV : u ∉ Vk := by
              intro huV
              have hi0 : 0 < (Finset.univ : Finset P).card := by omega
              let i0 : Fin (Finset.univ : Finset P).card := ⟨0, hi0⟩
              have ha0 : Phi (a i0) ≤ 0 := hPhi_ai i0 (Nat.zero_le j)
              have hua : u ≠ a i0 := fun heq ↦ by rw [heq] at huPhi_gt; linarith
              have hinv := (greedySearchRun_invariants hprev).2 u huV
              rcases hPhi_step i0 (Nat.zero_le j) u hua with hadj | ⟨p', hadj, -, hPhi_p'⟩
              · rcases hinv (a i0) hadj with haL | ⟨-, hall⟩
                · linarith [hPhi_mono u (a i0) (humin (a i0) haL)]
                · linarith [hPhi_mono u (a i0) (hall u huL)]
              · have hlt_u : Phi p' < Phi u := by
                  have h1 : 1 / α < 1 := (div_lt_one hα_pos).mpr hα
                  nlinarith
                rcases hinv p' hadj with hp'L | ⟨-, hall⟩
                · linarith [hPhi_mono u p' (humin p' hp'L)]
                · linarith [hPhi_mono u p' (hall u huL)]
            -- Thus `pStar` chosen by `hstep` satisfies `dist pStar q ≤ dist u q`.
            obtain ⟨pStar, hpStarL, -, hpStarMin, -, Lcand, hLcand, -, -, hclose⟩ :=
              greedySearchStep_iff.mp hstep
            have hpStarPhi : Phi pStar ≤ Phi u := hPhi_mono pStar u (hpStarMin u huL huNotV)
            have hi0 : 0 < (Finset.univ : Finset P).card := by omega
            let i0 : Fin (Finset.univ : Finset P).card := ⟨0, hi0⟩
            have ha0 : Phi (a i0) ≤ 0 := hPhi_ai i0 (Nat.zero_le j)
            have hpStar_gt : eps' < Phi pStar := by
              by_contra hle
              push Not at hle
              have h1 : 0 < countWithin Lk q R :=
                countWithin_pos_iff.mpr ⟨pStar, hpStarL, (hPhi_iff pStar).mp hle⟩
              omega
            have hpStar_ne : pStar ≠ a i0 := fun heq ↦ by rw [heq] at hpStar_gt; linarith
            -- Find neighbor `w0 ∈ Lcand` with `Phi w0 ≤ (1 / α) * Phi pStar`.
            have hw0_ex : ∃ w0 ∈ Lcand, Phi w0 ≤ (1 / α) ^ (k + 1) * Phi s := by
              have hpow_step : (1 / α) ^ (k + 1) * Phi s = (1 / α) * ((1 / α) ^ k * Phi s) := by
                rw [pow_succ']
                ring
              rcases hPhi_step i0 (Nat.zero_le j) pStar hpStar_ne with
                  hadj | ⟨p', hadj, -, hPhi_p'⟩
              · refine ⟨a i0, (hLcand (a i0)).mpr (Or.inr hadj), ?_⟩
                have hPhi_s_pos : 0 < (1 / α) ^ (k + 1) * Phi s := by
                  have h1 : 0 < (1 / α) ^ k * Phi s := by linarith
                  rw [hpow_step]
                  exact mul_pos (by positivity) h1
                linarith
              · refine ⟨p', (hLcand p').mpr (Or.inr hadj), ?_⟩
                rw [hpow_step]
                exact le_trans hPhi_p'
                  (mul_le_mul_of_nonneg_left (le_trans hpStarPhi huPhi_le) (by positivity))
            obtain ⟨w0, hw0_cand, hw0_Phi⟩ := hw0_ex
            left
            by_cases hw0L' : w0 ∈ Lk'
            · exact ⟨w0, hw0L', hw0_Phi⟩
            · have hLk'_ne : Lk'.Nonempty :=
                Finset.card_pos.mp (greedySearchRun_card_bounds hL (.step hprev hstep)).1
              obtain ⟨w1, hw1L'⟩ := hLk'_ne
              exact ⟨w1, hw1L',
                le_trans (hPhi_mono w1 w0 (hclose w1 hw1L' w0 hw0_cand hw0L')) hw0_Phi⟩
          · exact absurd hpos' hpos
  -- Now prove Phase-2 invariant by induction on `k`:
  -- for all `k`, either `j + 1 ≤ countWithin Lk q R`, or `k ≤ T₁ + countWithin Vk q R`.
  have hphase2 : ∀ {k : ℕ} {Lk Vk : Finset P},
      GreedySearchRun G s q L k Lk Vk →
      j + 1 ≤ countWithin Lk q R ∨ k ≤ T₁ + countWithin Vk q R := by
    intro k Lk Vk hk
    induction hk with
    | zero => exact Or.inr (Nat.zero_le _)
    | @step k Lk Vk Lk' Vk' hprev hstep ih =>
        have hLk_le : Lk.card ≤ L := (greedySearchRun_card_bounds hL hprev).2
        by_cases hdone : j + 1 ≤ countWithin Lk q R
        · exact Or.inl (le_trans hdone (greedySearchStep_countWithin_le hLk_le hstep R))
        · push Not at hdone
          have hih : k ≤ T₁ + countWithin Vk q R := ih.resolve_left (not_le.mpr hdone)
          by_cases hkT₁ : k < T₁
          · exact Or.inr (by omega)
          · push Not at hkT₁
            -- Since `T₁ ≤ k`, Phase 1 already guarantees `1 ≤ countWithin Lk q R`.
            have hpos : 1 ≤ countWithin Lk q R := by
              rcases hcombined hprev with ⟨u, huL, huPhi⟩ | h1
              · by_cases hPhis : 0 ≤ Phi s
                · have hdec : (1 / α) ^ k ≤ (1 / α) ^ T₁ :=
                    pow_le_pow_of_le_one (by positivity) ((div_le_one hα_pos).mpr hα.le) hkT₁
                  have hle : Phi u ≤ eps' :=
                    le_trans huPhi (le_trans (mul_le_mul_of_nonneg_right hdec hPhis) hT₁)
                  exact countWithin_pos_iff.mpr ⟨u, huL, (hPhi_iff u).mp hle⟩
                · push Not at hPhis
                  have hle : Phi u ≤ eps' := by
                    have hneg : (1 / α) ^ k * Phi s ≤ 0 :=
                      mul_nonpos_of_nonneg_of_nonpos (by positivity) hPhis.le
                    linarith
                  exact countWithin_pos_iff.mpr ⟨u, huL, (hPhi_iff u).mp hle⟩
              · exact h1
            -- By `exists_unvisited_within`, `Lk \ Vk` contains a vertex within distance `R`,
            -- so `pStar` satisfies `dist pStar q ≤ R`, increasing `countWithin Vk q R` by 1.
            obtain ⟨u, huL, huR, huNotV⟩ := exists_unvisited_within hα hjL hLP heps'.le (a := a)
              hPhi_iff hPhi_ai hPhi_step hprev hpos hdone
            obtain ⟨pStar, -, hpStarNotV, hpStarMin, hVset', -, -, -, -, -⟩ :=
              greedySearchStep_iff.mp hstep
            have hpStarR : dist (pStar : X) q ≤ R :=
              le_trans (hpStarMin u huL huNotV) huR
            obtain ⟨TV, hTVmem, hTVcard⟩ := exists_finset_within Vk q R
            obtain ⟨TV', hTV'mem, hTV'card⟩ := exists_finset_within Vk' q R
            have hTV'_eq : TV' = insert pStar TV := by
              ext w
              simp only [hTV'mem, hTVmem, hVset', Finset.mem_insert]
              constructor
              · rintro ⟨rfl | hwV, hwR⟩
                · exact Or.inl rfl
                · exact Or.inr ⟨hwV, hwR⟩
              · rintro (rfl | ⟨hwV, hwR⟩)
                · exact ⟨Or.inl rfl, hpStarR⟩
                · exact ⟨Or.inr hwV, hwR⟩
            have hpStarNotTV : pStar ∉ TV := fun hmem ↦ hpStarNotV ((hTVmem pStar).mp hmem).1
            have hVcard_inc : countWithin Vk' q R = countWithin Vk q R + 1 := by
              rw [← hTV'card, ← hTVcard, hTV'_eq, Finset.card_insert_of_notMem hpStarNotTV]
            exact Or.inr (by omega)
  -- Finally, combine `hphase2 hrun` with the fact that if `countWithin Lset q R < j + 1`,
  -- every vertex in `Vset` within `R` must still lie in `Lset`, AND one more unvisited vertex
  -- lies in `Lset` within `R`, giving `countWithin Vset q R + 1 ≤ countWithin Lset q R`!
  rcases hphase2 hrun with hdone | htle
  · exact hdone
  · by_contra hlt
    push Not at hlt
    -- First show `1 ≤ countWithin Lset q R` since `T₁ ≤ t`.
    have hpos : 1 ≤ countWithin Lset q R := by
      rcases hcombined hrun with ⟨u, huL, huPhi⟩ | h1
      · by_cases hPhis : 0 ≤ Phi s
        · have hdec : (1 / α) ^ t ≤ (1 / α) ^ T₁ :=
            pow_le_pow_of_le_one (by positivity) ((div_le_one hα_pos).mpr hα.le) (by omega)
          have hle : Phi u ≤ eps' :=
            le_trans huPhi (le_trans (mul_le_mul_of_nonneg_right hdec hPhis) hT₁)
          exact countWithin_pos_iff.mpr ⟨u, huL, (hPhi_iff u).mp hle⟩
        · push Not at hPhis
          have hle : Phi u ≤ eps' := by
            have hneg : (1 / α) ^ t * Phi s ≤ 0 :=
              mul_nonpos_of_nonneg_of_nonpos (by positivity) hPhis.le
            linarith
          exact countWithin_pos_iff.mpr ⟨u, huL, (hPhi_iff u).mp hle⟩
      · exact h1
    obtain ⟨u, huL, huR, huNotV⟩ := exists_unvisited_within hα hjL hLP heps'.le (a := a)
      hPhi_iff hPhi_ai hPhi_step hrun hpos hlt
    obtain ⟨B, hBmem, hBcard⟩ := exists_finset_within Lset q R
    obtain ⟨TV, hTVmem, hTVcard⟩ := exists_finset_within Vset q R
    have hTV_sub_B : TV ⊆ B := by
      intro w hw
      have hwV : w ∈ Vset := ((hTVmem w).mp hw).1
      have hwR : dist (w : X) q ≤ R := ((hTVmem w).mp hw).2
      rcases (greedySearchRun_invariants hrun).1 w hwV with hwL | ⟨hLcard, hall⟩
      · exact (hBmem w).mpr ⟨hwL, hwR⟩
      · exfalso
        have hLsubB : Lset ⊆ B := fun v hv ↦ (hBmem v).mpr ⟨hv, le_trans (hall v hv) hwR⟩
        have hcard_ge : L ≤ B.card := hLcard ▸ Finset.card_le_card hLsubB
        omega
    have huB : u ∈ B := (hBmem u).mpr ⟨huL, huR⟩
    have huNotTV : u ∉ TV := fun hmem ↦ huNotV ((hTVmem u).mp hmem).1
    have hcard_lt : TV.card < B.card :=
      Finset.card_lt_card ⟨hTV_sub_B, fun hsub ↦ huNotTV (hsub huB)⟩
    omega

/-- Convert per-rank `countWithin` bounds into exact beam cardinality `Lset.card = L` and
distance-ordered beam bounds `dist (b j) q ≤ f k` for `j.1 = k.1`. -/
private theorem greedySearch_extract_order_bounds {P : Finset X} {G : Digraph P} {s : P} {q : X}
    {L t : ℕ} {Lset Vset : Finset P}
    (hL : 1 ≤ L) (hLP : L ≤ P.card) (hrun : GreedySearchRun G s q L t Lset Vset)
    {b : Fin Lset.card ↪ P} (hb : IsOrderedByDist Lset q b)
    {f : Fin (Finset.univ : Finset P).card → ℝ}
    (hcount : ∀ (k : Fin (Finset.univ : Finset P).card), k.1 < L →
      k.1 + 1 ≤ countWithin Lset q (f k)) :
    Lset.card = L ∧
      ∀ (j : Fin Lset.card) (k : Fin (Finset.univ : Finset P).card), j.1 = k.1 →
        dist (b j : X) q ≤ f k := by
  have hcardP : (Finset.univ : Finset P).card = P.card := by simp
  have hcard : Lset.card = L := by
    have hle := (greedySearchRun_card_bounds hL hrun).2
    let k0 : Fin (Finset.univ : Finset P).card := ⟨L - 1, by omega⟩
    have hk0 : k0.1 < L := by dsimp [k0]; omega
    have hge := le_trans (hcount k0 hk0) (countWithin_le_card Lset q _)
    change L - 1 + 1 ≤ Lset.card at hge
    omega
  refine ⟨hcard, fun j k hjk ↦ ?_⟩
  have hk : k.1 < L := by omega
  exact (dist_le_iff_countWithin_ge hb j _).mpr (hjk ▸ hcount k hk)

end GreedySearchEngine

section TheoremSortBeforePrune

/-- Theorem 2.3 (`thm:sortbeforeprune`, `main.tex:159-167`), general metric terminal guarantee:
for any `α`-reachable graph `G` (`α > 1`), `1 ≤ L ≤ P.card`, and any terminal `GreedySearch`
output `Lset`, `Lset.card = L` and the `j`-th closest point `b j` in `Lset` satisfies
`dist b_j q ≤ ((α + 1) / (α - 1)) * dist a_j q`. -/
theorem greedySearch_terminal_general {X : Type*} [MetricSpace X] {P : Finset X}
    {G : Digraph P} {s : P} {q : X} {α : ℝ} {L t : ℕ} {Lset Vset : Finset P}
    (hα : 1 < α) (hL : 1 ≤ L) (hLP : L ≤ P.card)
    (hG : IsAlphaReachable G α)
    (hrun : GreedySearchRun G s q L t Lset Vset)
    (hterm : IsGreedySearchTerminal Lset Vset)
    {a : Fin (Finset.univ : Finset P).card ↪ P} (ha : IsOrderedByDist Finset.univ q a)
    {b : Fin Lset.card ↪ P} (hb : IsOrderedByDist Lset q b) :
    Lset.card = L ∧
      ∀ (j : Fin Lset.card) (k : Fin (Finset.univ : Finset P).card), j.1 = k.1 →
        dist (b j : X) q ≤ ((α + 1) / (α - 1)) * dist (a k : X) q := by
  have hα_pos : 0 < α := by linarith
  have hα1_pos : 0 < α - 1 := by linarith
  have hcount : ∀ (k : Fin (Finset.univ : Finset P).card), k.1 < L →
      k.1 + 1 ≤ countWithin Lset q (((α + 1) / (α - 1)) * dist (a k : X) q) := by
    intro k hk
    let rj : ℝ := dist (a k : X) q
    let R : ℝ := ((α + 1) / (α - 1)) * rj
    let Phi : P → ℝ := fun u ↦ dist (u : X) q - R
    refine greedySearch_master_terminal hα hL (by omega) hLP (a := a)
      (Phi := Phi) (R := R)
      (fun u v huv ↦ by simp only [Phi]; linarith)
      (fun u ↦ by simp only [Phi]; constructor <;> intro h <;> linarith)
      (fun i hij ↦ ?_) (fun i hij u hua ↦ ?_) hrun hterm
    · have hi_le : dist (a i : X) q ≤ rj :=
        (isOrderedByDist_iff.mp ha).2 (show i ≤ k from hij)
      have hratio : 1 ≤ (α + 1) / (α - 1) := (one_le_div hα1_pos).mpr (by linarith)
      simp only [Phi, R]
      nlinarith [dist_nonneg (x := (a i : X)) (y := q)]
    · rcases isAlphaReachableFrom_iff.mp (isAlphaReachable_iff.mp hG u (a i) hua) with
          hadj | ⟨p', hadj, hdist⟩
      · exact Or.inl hadj
      · refine Or.inr ⟨p', hadj, ?_, ?_⟩
        · have hpos : 0 < dist u (a i) := dist_pos.mpr hua
          nlinarith
        · have hstep := general_step_excess_le hα (q := q) hdist
          have hi_le : dist (a i : X) q ≤ rj :=
            (isOrderedByDist_iff.mp ha).2 (show i ≤ k from hij)
          have hcoeff_nn : 0 ≤ (1 - 1 / α) * ((α + 1) / (α - 1)) := by
            have : 0 ≤ 1 - 1 / α := by
              have : 1 / α ≤ 1 := (div_le_one hα_pos).mpr hα.le
              linarith
            positivity
          simp only [Phi, R]
          nlinarith
  exact greedySearch_extract_order_bounds hL hLP hrun hb hcount

/-- Theorem 2.3 (`thm:sortbeforeprune`, `main.tex:159-167`), general metric step-bounded
`ε > 0` guarantee: after at most `⌈log_α (maxDist P / ε)⌉ + L` steps (or upon termination if
earlier), the beam `Lset` has size `L` and satisfies
`dist b_j q ≤ ε + ((α + 1) / (α - 1)) * dist a_j q` for every `j < L`. -/
theorem greedySearch_steps_general {X : Type*} [MetricSpace X] {P : Finset X}
    {G : Digraph P} {s : P} {q : X} {α ε : ℝ} {L t : ℕ} {Lset Vset : Finset P}
    (hα : 1 < α) (hε : 0 < ε) (hL : 1 ≤ L) (hLP : L ≤ P.card)
    (hG : IsAlphaReachable G α)
    (hrun : GreedySearchRun G s q L t Lset Vset)
    (hstop : IsGreedySearchTerminal Lset Vset ∨
      Nat.ceil (Real.logb α (maxDist P / ε)) + L ≤ t)
    {a : Fin (Finset.univ : Finset P).card ↪ P} (ha : IsOrderedByDist Finset.univ q a)
    {b : Fin Lset.card ↪ P} (hb : IsOrderedByDist Lset q b) :
    Lset.card = L ∧
      ∀ (j : Fin Lset.card) (k : Fin (Finset.univ : Finset P).card), j.1 = k.1 →
        dist (b j : X) q ≤ ε + ((α + 1) / (α - 1)) * dist (a k : X) q := by
  have hα_pos : 0 < α := by linarith
  have hα1_pos : 0 < α - 1 := by linarith
  rcases hstop with hterm | ht
  · obtain ⟨hcard, hbound⟩ := greedySearch_terminal_general hα hL hLP hG hrun hterm ha hb
    exact ⟨hcard, fun j k hjk ↦ le_trans (hbound j k hjk) (by linarith)⟩
  · let T₁ : ℕ := Nat.ceil (Real.logb α (maxDist P / ε))
    have hcount : ∀ (k : Fin (Finset.univ : Finset P).card), k.1 < L →
        k.1 + 1 ≤ countWithin Lset q
          (ε + ((α + 1) / (α - 1)) * dist (a k : X) q) := by
      intro k hk
      let aj : P := a k
      let rj : ℝ := dist (aj : X) q
      let R : ℝ := ε + ((α + 1) / (α - 1)) * rj
      let Phi : P → ℝ := fun u ↦ dist (u : X) q - ((α + 1) / (α - 1)) * rj
      have hPhis_le : Phi s ≤ maxDist P := by
        have htri : dist (s : X) q ≤ dist (s : X) (aj : X) + rj := dist_triangle _ _ _
        have hsaj : dist (s : X) (aj : X) ≤ maxDist P := dist_le_maxDist s aj
        have hratio : 1 ≤ (α + 1) / (α - 1) := (one_le_div hα1_pos).mpr (by linarith)
        simp only [Phi]
        nlinarith [dist_nonneg (x := (aj : X)) (y := q)]
      have hT₁_bound : (1 / α) ^ T₁ * Phi s ≤ ε := by
        by_cases hmd : maxDist P ≤ 0
        · have h1 : Phi s ≤ 0 := by linarith
          have h2 : (1 / α) ^ T₁ * Phi s ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (by positivity) h1
          linarith
        · push Not at hmd
          have hpow : maxDist P / ε ≤ α ^ T₁ := by
            rw [← Real.rpow_natCast, ← Real.logb_le_iff_le_rpow hα (by positivity)]
            exact Nat.le_ceil _
          have hinv : (1 / α) ^ T₁ * maxDist P ≤ ε := by
            rw [one_div, inv_pow, inv_mul_le_iff₀ (by positivity)]
            have h1 := (div_le_iff₀ hε).mp hpow
            linarith
          exact le_trans (mul_le_mul_of_nonneg_left hPhis_le (by positivity)) hinv
      refine greedySearch_master_steps hα hL (by omega) hLP hε (a := a)
        (Phi := Phi) (R := R) hT₁_bound
        (fun u v huv ↦ by simp only [Phi]; linarith)
        (fun u ↦ by simp only [Phi, R]; constructor <;> intro h <;> linarith)
        (fun i hij ↦ ?_) (fun i hij u hua ↦ ?_) hrun (by omega)
      · have hi_le : dist (a i : X) q ≤ rj :=
          (isOrderedByDist_iff.mp ha).2 (show i ≤ k from hij)
        have hratio : 1 ≤ (α + 1) / (α - 1) := (one_le_div hα1_pos).mpr (by linarith)
        simp only [Phi]
        nlinarith [dist_nonneg (x := (a i : X)) (y := q)]
      · rcases isAlphaReachableFrom_iff.mp (isAlphaReachable_iff.mp hG u (a i) hua) with
            hadj | ⟨p', hadj, hdist⟩
        · exact Or.inl hadj
        · refine Or.inr ⟨p', hadj, ?_, ?_⟩
          · have hpos : 0 < dist u (a i) := dist_pos.mpr hua
            nlinarith
          · have hstep := general_step_excess_le hα (q := q) hdist
            have hi_le : dist (a i : X) q ≤ rj :=
              (isOrderedByDist_iff.mp ha).2 (show i ≤ k from hij)
            have hcoeff_nn : 0 ≤ (1 - 1 / α) * ((α + 1) / (α - 1)) := by
              have : 0 ≤ 1 - 1 / α := by
                have : 1 / α ≤ 1 := (div_le_one hα_pos).mpr hα.le
                linarith
              positivity
            simp only [Phi]
            nlinarith
    exact greedySearch_extract_order_bounds hL hLP hrun hb hcount

/-- Theorem 2.3 (`thm:sortbeforeprune`, `main.tex:159-167`), sorted Euclidean terminal guarantee
(repaired with `IsSortedAlphaReachable G α`): in any real inner product space `E`, for any sorted
`α`-reachable graph `G` (`α > 1`), `1 ≤ L ≤ P.card`, and any terminal `GreedySearch` output
`Lset`, `Lset.card = L` and `dist b_j q ≤ (α / (α - 1)) * dist a_j q` for every `j < L`. -/
theorem greedySearch_terminal_euclidean {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {P : Finset E} {G : Digraph P} {s : P} {q : E} {α : ℝ} {L t : ℕ} {Lset Vset : Finset P}
    (hα : 1 < α) (hL : 1 ≤ L) (hLP : L ≤ P.card)
    (hG : IsSortedAlphaReachable G α)
    (hrun : GreedySearchRun G s q L t Lset Vset)
    (hterm : IsGreedySearchTerminal Lset Vset)
    {a : Fin (Finset.univ : Finset P).card ↪ P} (ha : IsOrderedByDist Finset.univ q a)
    {b : Fin Lset.card ↪ P} (hb : IsOrderedByDist Lset q b) :
    Lset.card = L ∧
      ∀ (j : Fin Lset.card) (k : Fin (Finset.univ : Finset P).card), j.1 = k.1 →
        dist (b j : E) q ≤ (α / (α - 1)) * dist (a k : E) q := by
  have hα_pos : 0 < α := by linarith
  have hα1_pos : 0 < α - 1 := by linarith
  have hcount : ∀ (k : Fin (Finset.univ : Finset P).card), k.1 < L →
      k.1 + 1 ≤ countWithin Lset q ((α / (α - 1)) * dist (a k : E) q) := by
    intro k hk
    let rj : ℝ := dist (a k : E) q
    let R : ℝ := (α / (α - 1)) * rj
    have hR_nn : 0 ≤ R := mul_nonneg (by positivity) dist_nonneg
    let Phi : P → ℝ := fun u ↦ dist (u : E) q ^ 2 - R ^ 2
    refine greedySearch_master_terminal hα hL (by omega) hLP (a := a)
      (Phi := Phi) (R := R)
      (fun u v huv ↦ by
        simp only [Phi]
        have := pow_le_pow_left₀ dist_nonneg huv 2
        linarith)
      (fun u ↦ by
        simp only [Phi]
        constructor
        · intro h
          nlinarith [dist_nonneg (x := (u : E)) (y := q), hR_nn]
        · intro h
          have := pow_le_pow_left₀ dist_nonneg h 2
          linarith)
      (fun i hij ↦ ?_) (fun i hij u hua ↦ ?_) hrun hterm
    · have hi_le : dist (a i : E) q ≤ rj :=
        (isOrderedByDist_iff.mp ha).2 (show i ≤ k from hij)
      have hratio : 1 ≤ α / (α - 1) := (one_le_div hα1_pos).mpr (by linarith)
      have h1 : dist (a i : E) q ≤ R := by
        simp only [R]
        nlinarith [dist_nonneg (x := (a i : E)) (y := q)]
      simp only [Phi]
      have := pow_le_pow_left₀ dist_nonneg h1 2
      linarith
    · rcases isSortedAlphaReachableFrom_iff.mp (isSortedAlphaReachable_iff.mp hG u (a i) hua) with
          hadj | ⟨p', hadj, hord, hdist⟩
      · exact Or.inl hadj
      · refine Or.inr ⟨p', hadj, ?_, ?_⟩
        · have hpos : 0 < dist u (a i) := dist_pos.mpr hua
          nlinarith
        · have hstep := sorted_euclid_step_sq_le hα (q := q) hord hdist
          have hi_le : dist (a i : E) q ≤ rj :=
            (isOrderedByDist_iff.mp ha).2 (show i ≤ k from hij)
          have hsq_le : ((α / (α - 1)) * dist (a i : E) q) ^ 2 ≤ R ^ 2 := by
            have hmul : (α / (α - 1)) * dist (a i : E) q ≤ R :=
              mul_le_mul_of_nonneg_left hi_le (by positivity)
            exact pow_le_pow_left₀ (mul_nonneg (by positivity) dist_nonneg) hmul 2
          have hcoeff_nn : 0 ≤ 1 - 1 / α := by
            have : 1 / α ≤ 1 := (div_le_one hα_pos).mpr hα.le
            linarith
          simp only [Phi]
          nlinarith
  exact greedySearch_extract_order_bounds hL hLP hrun hb hcount

/-- Theorem 2.3 (`thm:sortbeforeprune`, `main.tex:159-167`), sorted Euclidean step-bounded
`ε > 0` guarantee (repaired with `IsSortedAlphaReachable G α`): after at most
`⌈log_α ((α * maxDist P) ^ 2 / ε ^ 2)⌉ + L` steps (or upon termination if earlier), the beam
`Lset` has size `L` and satisfies `dist b_j q ≤ ε + (α / (α - 1)) * dist a_j q` for every
`j < L`. -/
theorem greedySearch_steps_euclidean {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {P : Finset E} {G : Digraph P} {s : P} {q : E} {α ε : ℝ} {L t : ℕ} {Lset Vset : Finset P}
    (hα : 1 < α) (hε : 0 < ε) (hL : 1 ≤ L) (hLP : L ≤ P.card)
    (hG : IsSortedAlphaReachable G α)
    (hrun : GreedySearchRun G s q L t Lset Vset)
    (hstop : IsGreedySearchTerminal Lset Vset ∨
      Nat.ceil (Real.logb α ((α * maxDist P) ^ 2 / ε ^ 2)) + L ≤ t)
    {a : Fin (Finset.univ : Finset P).card ↪ P} (ha : IsOrderedByDist Finset.univ q a)
    {b : Fin Lset.card ↪ P} (hb : IsOrderedByDist Lset q b) :
    Lset.card = L ∧
      ∀ (j : Fin Lset.card) (k : Fin (Finset.univ : Finset P).card), j.1 = k.1 →
        dist (b j : E) q ≤ ε + (α / (α - 1)) * dist (a k : E) q := by
  have hα_pos : 0 < α := by linarith
  have hα1_pos : 0 < α - 1 := by linarith
  rcases hstop with hterm | ht
  · obtain ⟨hcard, hbound⟩ := greedySearch_terminal_euclidean hα hL hLP hG hrun hterm ha hb
    exact ⟨hcard, fun j k hjk ↦ le_trans (hbound j k hjk) (by linarith)⟩
  · let T₁ : ℕ := Nat.ceil (Real.logb α ((α * maxDist P) ^ 2 / ε ^ 2))
    have hcount : ∀ (k : Fin (Finset.univ : Finset P).card), k.1 < L →
        k.1 + 1 ≤ countWithin Lset q
          (ε + (α / (α - 1)) * dist (a k : E) q) := by
      intro k hk
      let aj : P := a k
      let rj : ℝ := dist (aj : E) q
      let C : ℝ := (α / (α - 1)) * rj
      have hC_nn : 0 ≤ C := mul_nonneg (by positivity) dist_nonneg
      let R : ℝ := Real.sqrt (C ^ 2 + ε ^ 2)
      have hR_le : R ≤ ε + C := by
        have hsq : R ^ 2 ≤ (ε + C) ^ 2 := by
          rw [Real.sq_sqrt (by positivity)]
          nlinarith
        nlinarith [Real.sqrt_nonneg (C ^ 2 + ε ^ 2)]
      let Phi : P → ℝ := fun u ↦ dist (u : E) q ^ 2 - C ^ 2
      have hPhis_le : Phi s ≤ (α * maxDist P) ^ 2 := by
        have hsaj : dist (s : E) (aj : E) ≤ maxDist P := dist_le_maxDist s aj
        have htri : dist (s : E) q ≤ maxDist P + rj :=
          le_trans (dist_triangle (s : E) (aj : E) q) (by linarith)
        by_cases hcase : (α - 1) * maxDist P ≤ rj
        · have hsC : dist (s : E) q ≤ C := by
            have h1 : maxDist P ≤ rj / (α - 1) := (le_div_iff₀ hα1_pos).mpr (by linarith)
            have halg : rj / (α - 1) + rj = C := by
              simp only [C]
              field_simp
              ring
            linarith
          have hsq : dist (s : E) q ^ 2 ≤ C ^ 2 := pow_le_pow_left₀ dist_nonneg hsC 2
          have hnn : 0 ≤ (α * maxDist P) ^ 2 := sq_nonneg _
          simp only [Phi]
          linarith
        · push Not at hcase
          have hslt : dist (s : E) q ≤ α * maxDist P := by linarith
          have hsq : dist (s : E) q ^ 2 ≤ (α * maxDist P) ^ 2 :=
            pow_le_pow_left₀ dist_nonneg hslt 2
          simp only [Phi]
          nlinarith [sq_nonneg C]
      have hT₁_bound : (1 / α) ^ T₁ * Phi s ≤ ε ^ 2 := by
        by_cases hmd : maxDist P ≤ 0
        · have hmd0 : maxDist P = 0 := le_antisymm hmd (maxDist_nonneg (P := P))
          have hPhis0 : Phi s ≤ 0 := by simpa [hmd0] using hPhis_le
          have hneg : (1 / α) ^ T₁ * Phi s ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (by positivity) hPhis0
          nlinarith
        · push Not at hmd
          have hpow : (α * maxDist P) ^ 2 / ε ^ 2 ≤ α ^ T₁ := by
            rw [← Real.rpow_natCast α T₁, ← Real.logb_le_iff_le_rpow hα (by positivity)]
            exact Nat.le_ceil _
          have hinv : (1 / α) ^ T₁ * (α * maxDist P) ^ 2 ≤ ε ^ 2 := by
            rw [one_div, inv_pow, inv_mul_le_iff₀ (by positivity)]
            have h1 := (div_le_iff₀ (by positivity : 0 < ε ^ 2)).mp hpow
            linarith
          exact le_trans (mul_le_mul_of_nonneg_left hPhis_le (by positivity)) hinv
      have hcntR : k.1 + 1 ≤ countWithin Lset q R := by
        refine greedySearch_master_steps hα hL (by omega) hLP (by positivity : 0 < ε ^ 2)
          (a := a) (Phi := Phi) (R := R) hT₁_bound
          (fun u v huv ↦ by
            simp only [Phi]
            have := pow_le_pow_left₀ dist_nonneg huv 2
            linarith)
          (fun u ↦ by
            simp only [Phi, R]
            constructor
            · intro h
              have hsq : dist (u : E) q ^ 2 ≤ Real.sqrt (C ^ 2 + ε ^ 2) ^ 2 := by
                rw [Real.sq_sqrt (by positivity)]
                linarith
              nlinarith [dist_nonneg (x := (u : E)) (y := q), Real.sqrt_nonneg (C ^ 2 + ε ^ 2)]
            · intro h
              have hsq : dist (u : E) q ^ 2 ≤ Real.sqrt (C ^ 2 + ε ^ 2) ^ 2 :=
                pow_le_pow_left₀ dist_nonneg h 2
              rw [Real.sq_sqrt (by positivity)] at hsq
              linarith)
          (fun i hij ↦ ?_) (fun i hij u hua ↦ ?_) hrun (by omega)
        · have hi_le : dist (a i : E) q ≤ rj :=
            (isOrderedByDist_iff.mp ha).2 (show i ≤ k from hij)
          have hratio : 1 ≤ α / (α - 1) := (one_le_div hα1_pos).mpr (by linarith)
          have h1 : dist (a i : E) q ≤ C := by
            simp only [C]
            nlinarith [dist_nonneg (x := (a i : E)) (y := q)]
          simp only [Phi]
          have := pow_le_pow_left₀ dist_nonneg h1 2
          linarith
        · rcases isSortedAlphaReachableFrom_iff.mp
              (isSortedAlphaReachable_iff.mp hG u (a i) hua) with
              hadj | ⟨p', hadj, hord, hdist⟩
          · exact Or.inl hadj
          · refine Or.inr ⟨p', hadj, ?_, ?_⟩
            · have hpos : 0 < dist u (a i) := dist_pos.mpr hua
              nlinarith
            · have hstep := sorted_euclid_step_sq_le hα (q := q) hord hdist
              have hi_le : dist (a i : E) q ≤ rj :=
                (isOrderedByDist_iff.mp ha).2 (show i ≤ k from hij)
              have hsq_le : ((α / (α - 1)) * dist (a i : E) q) ^ 2 ≤ C ^ 2 := by
                have hmul : (α / (α - 1)) * dist (a i : E) q ≤ C :=
                  mul_le_mul_of_nonneg_left hi_le (by positivity)
                exact pow_le_pow_left₀ (mul_nonneg (by positivity) dist_nonneg) hmul 2
              have hcoeff_nn : 0 ≤ 1 - 1 / α := by
                have : 1 / α ≤ 1 := (div_le_one hα_pos).mpr hα.le
                linarith
              simp only [Phi]
              nlinarith
      exact le_trans hcntR (countWithin_mono_radius Lset q hR_le)
    exact greedySearch_extract_order_bounds hL hLP hrun hb hcount

/-- Counterexample to the literal unsorted-graph `ℓ₂` bound in Theorem 2.3
(`thm:sortbeforeprune`, `main.tex:159-167`): on a four-point dataset in
`EuclideanSpace ℝ (Fin 1)` with `α = 2`, `q = 0`, `L = 2`, and `ε = 1 / 10`, there exists an
(unsorted) `2`-reachable graph `G` and a terminal `GreedySearch` run whose closest returned
point `b_0` satisfies `dist b_0 q = 14 / 5 > 1 / 10 + (2 / (2 - 1)) * dist a_0 q`. -/
theorem greedySearch_euclidean_counterexample_without_sorted :
    ∃ (P : Finset (EuclideanSpace ℝ (Fin 1))) (G : Digraph P) (s : P)
      (Lset Vset : Finset P),
      IsAlphaReachable G 2 ∧
      GreedySearchRun G s 0 2 2 Lset Vset ∧
      IsGreedySearchTerminal Lset Vset ∧
      Lset.card = 2 ∧
      (∀ u ∈ Lset, ∀ a ∈ (Finset.univ : Finset P),
        (∀ w : P, dist (a : EuclideanSpace ℝ (Fin 1)) 0 ≤ dist (w : EuclideanSpace ℝ (Fin 1)) 0) →
        (1 / 10 : ℝ) + (2 / (2 - 1)) * dist (a : EuclideanSpace ℝ (Fin 1)) 0 <
          dist (u : EuclideanSpace ℝ (Fin 1)) 0) := by
  classical
  let e0 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have he0 : ‖e0‖ = 1 := by simp [e0]
  have hdist_smul : ∀ c₁ c₂ : ℝ, dist (c₁ • e0) (c₂ • e0) = |c₁ - c₂| := by
    intro c₁ c₂
    rw [dist_eq_norm, ← sub_smul, norm_smul, he0, mul_one, Real.norm_eq_abs]
  have hdist0 : ∀ c : ℝ, dist (c • e0) 0 = |c| := by
    intro c
    simpa [zero_smul] using hdist_smul c 0
  have hne_smul : ∀ {c₁ c₂ : ℝ}, c₁ ≠ c₂ → c₁ • e0 ≠ c₂ • e0 := by
    intro c₁ c₂ hne heq
    have h0 : dist (c₁ • e0) (c₂ • e0) = 0 := by rw [heq, dist_self]
    rw [hdist_smul, abs_eq_zero, sub_eq_zero] at h0
    exact hne h0
  let pa : EuclideanSpace ℝ (Fin 1) := (1 : ℝ) • e0
  let ps1 : EuclideanSpace ℝ (Fin 1) := (-(14 / 5) : ℝ) • e0
  let ps2 : EuclideanSpace ℝ (Fin 1) := (-(57 / 20) : ℝ) • e0
  let pp' : EuclideanSpace ℝ (Fin 1) := (143 / 50 : ℝ) • e0
  let P : Finset (EuclideanSpace ℝ (Fin 1)) := {pa, ps1, ps2, pp'}
  let aP : P := ⟨pa, by simp [P]⟩
  let s1P : P := ⟨ps1, by simp [P]⟩
  let s2P : P := ⟨ps2, by simp [P]⟩
  let p'P : P := ⟨pp', by simp [P]⟩
  have hs12 : s1P ≠ s2P := fun h ↦
    hne_smul (by norm_num : -(14 / 5 : ℝ) ≠ -(57 / 20)) (congrArg Subtype.val h)
  have hs1p' : s1P ≠ p'P := fun h ↦
    hne_smul (by norm_num : -(14 / 5 : ℝ) ≠ 143 / 50) (congrArg Subtype.val h)
  have hs2p' : s2P ≠ p'P := fun h ↦
    hne_smul (by norm_num : -(57 / 20 : ℝ) ≠ 143 / 50) (congrArg Subtype.val h)
  let G : Digraph P :=
    ⟨fun u v ↦
      (u = s1P ∧ (v = s2P ∨ v = p'P)) ∨
      (u = s2P ∧ (v = s1P ∨ v = p'P)) ∨
      (u ≠ s1P ∧ u ≠ s2P ∧ u ≠ v)⟩
  have hG : IsAlphaReachable G 2 := by
    rw [isAlphaReachable_iff]
    intro u v huv
    rw [isAlphaReachableFrom_iff]
    have hv_cases : v = aP ∨ v = s1P ∨ v = s2P ∨ v = p'P := by
      have hmem : v.1 ∈ P := v.2
      simp only [P, Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h1 | h2 | h3 | h4 <;>
        [left; (right; left); (right; right; left); (right; right; right)] <;>
        exact Subtype.ext ‹_›
    by_cases hu1 : u = s1P
    · subst hu1
      rcases hv_cases with rfl | rfl | rfl | rfl
      · refine Or.inr ⟨p'P, Or.inl ⟨rfl, Or.inr rfl⟩, ?_⟩
        change 2 * dist pp' pa ≤ dist ps1 pa
        rw [hdist_smul, hdist_smul]
        norm_num
      · exact absurd rfl huv
      · exact Or.inl (Or.inl ⟨rfl, Or.inl rfl⟩)
      · exact Or.inl (Or.inl ⟨rfl, Or.inr rfl⟩)
    · by_cases hu2 : u = s2P
      · subst hu2
        rcases hv_cases with rfl | rfl | rfl | rfl
        · refine Or.inr ⟨p'P, Or.inr (Or.inl ⟨rfl, Or.inr rfl⟩), ?_⟩
          change 2 * dist pp' pa ≤ dist ps2 pa
          rw [hdist_smul, hdist_smul]
          norm_num
        · exact Or.inl (Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩))
        · exact absurd rfl huv
        · exact Or.inl (Or.inr (Or.inl ⟨rfl, Or.inr rfl⟩))
      · exact Or.inl (Or.inr (Or.inr ⟨hu1, hu2, huv⟩))
  have hstep1 : GreedySearchStep G 0 2 {s1P} ∅ {s1P, s2P} {s1P} := by
    rw [greedySearchStep_iff]
    refine ⟨s1P, Finset.mem_singleton_self s1P, Finset.notMem_empty s1P,
      fun u hu _ ↦ by rw [Finset.mem_singleton.mp hu],
      fun u ↦ by simp,
      {s1P, s2P, p'P}, ?_, ?_, ?_, ?_⟩
    · intro u
      simp only [Finset.mem_insert, Finset.mem_singleton, G, true_and, ne_eq, not_true_eq_false,
        false_and, or_false]
      constructor
      · rintro (rfl | rfl | rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inl (Or.inl rfl))
        · exact Or.inr (Or.inl (Or.inr rfl))
      · rintro (rfl | (h1 | ⟨h2, -⟩))
        · exact Or.inl rfl
        · rcases h1 with rfl | rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
        · exact absurd h2 hs12
    · intro u hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu ⊢
      rcases hu with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
    · rw [Finset.card_pair hs12, Finset.card_insert_of_notMem (by simp [hs12, hs1p']),
        Finset.card_pair hs2p']
      norm_num
    · intro u hu v hv hvnot
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
      have hvp' : v = p'P := by
        rcases hv with rfl | rfl | rfl
        · exact absurd (Finset.mem_insert_self s1P {s2P}) hvnot
        · exact absurd (Finset.mem_insert_of_mem (Finset.mem_singleton_self s2P)) hvnot
        · rfl
      subst hvp'
      rcases hu with rfl | rfl
      · change dist ps1 0 ≤ dist pp' 0; rw [hdist0, hdist0]; norm_num
      · change dist ps2 0 ≤ dist pp' 0; rw [hdist0, hdist0]; norm_num
  have hstep2 : GreedySearchStep G 0 2 {s1P, s2P} {s1P} {s1P, s2P} {s1P, s2P} := by
    rw [greedySearchStep_iff]
    refine ⟨s2P, by simp, by simp [hs12.symm], ?_, ?_, {s1P, s2P, p'P}, ?_, ?_, ?_, ?_⟩
    · intro u hu huV
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu huV
      rcases hu with rfl | rfl
      · exact absurd rfl huV
      · exact le_rfl
    · intro u
      simp only [Finset.mem_insert, Finset.mem_singleton]
      tauto
    · intro u
      simp only [Finset.mem_insert, Finset.mem_singleton, G, ne_eq, not_true_eq_false,
        false_and, and_false, or_false]
      constructor
      · rintro (rfl | rfl | rfl)
        · exact Or.inl (Or.inl rfl)
        · exact Or.inl (Or.inr rfl)
        · exact Or.inr (Or.inr ⟨trivial, Or.inr rfl⟩)
      · rintro ((rfl | rfl) | (⟨h1, -⟩ | ⟨-, rfl | rfl⟩))
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact absurd h1 hs12.symm
        · exact Or.inl rfl
        · exact Or.inr (Or.inr rfl)
    · intro u hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu ⊢
      rcases hu with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
    · rw [Finset.card_pair hs12, Finset.card_insert_of_notMem (by simp [hs12, hs1p']),
        Finset.card_pair hs2p']
      norm_num
    · intro u hu v hv hvnot
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
      have hvp' : v = p'P := by
        rcases hv with rfl | rfl | rfl
        · exact absurd (Finset.mem_insert_self s1P {s2P}) hvnot
        · exact absurd (Finset.mem_insert_of_mem (Finset.mem_singleton_self s2P)) hvnot
        · rfl
      subst hvp'
      rcases hu with rfl | rfl
      · change dist ps1 0 ≤ dist pp' 0; rw [hdist0, hdist0]; norm_num
      · change dist ps2 0 ≤ dist pp' 0; rw [hdist0, hdist0]; norm_num
  have hrun : GreedySearchRun G s1P 0 2 2 {s1P, s2P} {s1P, s2P} :=
    GreedySearchRun.step (GreedySearchRun.step GreedySearchRun.zero hstep1) hstep2
  refine ⟨P, G, s1P, {s1P, s2P}, {s1P, s2P}, hG, hrun,
    isGreedySearchTerminal_iff.mpr Finset.Subset.rfl, Finset.card_pair hs12, ?_⟩
  intro u hu a _ hamin
  have ha_le : dist (a : EuclideanSpace ℝ (Fin 1)) 0 ≤ 1 := by
    have h1 := hamin aP
    change dist (a : EuclideanSpace ℝ (Fin 1)) 0 ≤ dist pa 0 at h1
    rw [hdist0] at h1
    exact le_trans h1 (by norm_num)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu
  rw [dist_zero_right] at ha_le
  rcases hu with rfl | rfl
  · change (1 / 10 : ℝ) + (2 / (2 - 1)) * dist (a : EuclideanSpace ℝ (Fin 1)) 0 < dist ps1 0
    rw [hdist0]
    norm_num
    linarith
  · change (1 / 10 : ℝ) + (2 / (2 - 1)) * dist (a : EuclideanSpace ℝ (Fin 1)) 0 < dist ps2 0
    rw [hdist0]
    norm_num
    linarith

end TheoremSortBeforePrune

end Papers.arxiv_2602_08097
