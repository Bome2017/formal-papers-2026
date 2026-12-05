module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sujoy Bhore, Jonathan Conroy, Arnold
   Filtser, "Dynamic Light Spanners in Doubling Metrics", arXiv:2603.23490,
   https://arxiv.org/abs/2603.23490. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.SymmDiff
public import Papers.arxiv_2603_23490.MetricDefs

import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Net Hierarchies, Net-Tree Spanners, and Dynamic Maintenance

This module formalizes Section 2.1 of Sujoy Bhore, Jonathan Conroy, and Arnold Filtser,
*Dynamic Light Spanners in Doubling Metrics* (`arXiv:2603.23490`):

* `IsDeltaNet`, `NetHierarchy`, covering radius `≤ 2 ^ (i + 1) - 2`, and `realScale` / `edgeScale`
  (assigning scale `i` to distances in `(2^(i-1), 2^i]` with `realScale r ≤ i ↔ r ≤ 2^i`).
* `netTreeSpanner` (the `ε`-net-tree spanner with constant `c_ε = 4 + 16 / ε`) and **Lemma 2.2**
  (`lem:net-spanner`, [GGN04, Theorem 3.2]): `netTreeSpanner_isMetricSpanner`.
* Explicit dynamic net-tree data structure `NetTreeDS` storing levels, parent pointers, child
  lists, and radius-`c · 2^i` neighbor lists, with explicit cost-tracked operations:
  `topDownBallQuery`, `witnessBallQuery`, `insertPoint` (`fig:sparse-insert`), and `deletePoint`
  (`fig:sparse-delete`).
* **Lemma 2.3 (`lem:deformable`, [GGN04, Theorem 4.2])**: `lemma_deformable`.
* **Lemma 2.4 (`lem:net-delete-local`)**: `NetTreeDS.insertPoint_local` and
  `NetTreeDS.deletePoint_local`.
* **Claim 2.5 (`clm:fast-ball`)** and **Corollary 2.6 (`cor:expanded-fast-ball`)**:
  `claim_fast_ball` and `corollary_expanded_fast_ball`.
-/

public section

open scoped BigOperators ENNReal

namespace Papers.arxiv_2603_23490

/-! ### Scales and Δ-Nets -/

section ScaleAndNets

variable {X : Type*} [MetricSpace X]

/-- Scale of a nonnegative real distance `r`: `realScale r = Nat.clog 2 ⌈r⌉₊`, satisfying
`realScale r ≤ i ↔ r ≤ 2 ^ i` for all `i : ℕ`. -/
noncomputable def realScale (r : ℝ) : ℕ :=
  Nat.clog 2 ⌈r⌉₊

/-- Scale of a pair of points `(u, v)` in `(X, dist)`. -/
noncomputable def edgeScale (u v : X) : ℕ :=
  realScale (dist u v)

theorem edgeScale_comm (u v : X) : edgeScale u v = edgeScale v u := by
  simp [edgeScale, dist_comm]

theorem realScale_le_iff {r : ℝ} {i : ℕ} : realScale r ≤ i ↔ r ≤ (2 : ℝ) ^ i := by
  unfold realScale
  rw [Nat.clog_le_iff_le_pow (by norm_num : 1 < 2)]
  have hcast : ((2 ^ i : ℕ) : ℝ) = (2 : ℝ) ^ i := by norm_cast
  rw [← hcast]
  exact Nat.ceil_le

theorem lt_realScale_iff {r : ℝ} {i : ℕ} : i < realScale r ↔ (2 : ℝ) ^ i < r := by
  rw [← not_le, realScale_le_iff, not_le]

theorem realScale_eq_zero_iff {r : ℝ} : realScale r = 0 ↔ r ≤ 1 := by
  rw [← Nat.le_zero, realScale_le_iff, pow_zero]

theorem realScale_pos_iff {r : ℝ} : 0 < realScale r ↔ 1 < r := by
  rw [Nat.pos_iff_ne_zero, ne_eq, realScale_eq_zero_iff, not_le]

theorem dist_le_two_pow_edgeScale (u v : X) :
    dist u v ≤ (2 : ℝ) ^ edgeScale u v :=
  realScale_le_iff.mp le_rfl

theorem two_pow_pred_lt_dist_of_pos {u v : X} (h : 0 < edgeScale u v) :
    (2 : ℝ) ^ (edgeScale u v - 1) < dist u v := by
  rw [← lt_realScale_iff]
  change edgeScale u v - 1 < edgeScale u v
  omega

theorem half_two_pow_edgeScale_lt_dist {u v : X} (h1 : 1 ≤ dist u v) :
    (2 : ℝ) ^ edgeScale u v / 2 < dist u v := by
  by_cases h0 : edgeScale u v = 0
  · rw [h0, pow_zero]; linarith
  · have hpos : 0 < edgeScale u v := Nat.pos_of_ne_zero h0
    have hlt := two_pow_pred_lt_dist_of_pos hpos
    have hpow : (2 : ℝ) ^ edgeScale u v / 2 = (2 : ℝ) ^ (edgeScale u v - 1) := by
      have heq : edgeScale u v = (edgeScale u v - 1) + 1 := by omega
      conv_lhs => rw [heq, pow_succ]
      ring
    rwa [hpow]

theorem edgeScale_lt_iff {u v : X} {i : ℕ} (hi : 0 < i) :
    edgeScale u v < i ↔ dist u v ≤ (2 : ℝ) ^ (i - 1) := by
  have : edgeScale u v < i ↔ edgeScale u v ≤ i - 1 := by omega
  rw [this]
  exact realScale_le_iff

/-- A `Δ`-net `N` of a finite point set `P` satisfies `N ⊆ P`, covering within distance `Δ`,
and strict pairwise separation `dist u v > Δ` (Section 2.1). -/
@[expose] def IsDeltaNet (P N : Finset X) (Δ : ℝ) : Prop :=
  N ⊆ P ∧
    (∀ x ∈ P, ∃ y ∈ N, dist x y ≤ Δ) ∧
    (∀ u ∈ N, ∀ v ∈ N, u ≠ v → Δ < dist u v)

end ScaleAndNets

/-- A net hierarchy `(N_0, N_1, ..., N_k)` of a finite point set `points`, where `N_0 = points`
and `N_{i+1}` is a `2^(i+1)`-net of `N_i` for every `i < k` (Section 2.1). -/
@[ext]
structure NetHierarchy (X : Type*) [MetricSpace X] (k : ℕ) where
  /-- Active point set `X`. -/
  points : Finset X
  /-- Net `N_i` at each scale `i ∈ {0, ..., k}`. -/
  level : Fin (k + 1) → Finset X
  /-- Bottom net equals the full point set (`N_0 = X`). -/
  level_zero : level 0 = points
  /-- Each level `i + 1` is a `2^(i+1)`-net of level `i`. -/
  isDeltaNet : ∀ i : Fin k, IsDeltaNet (level i.castSucc) (level i.succ) ((2 : ℝ) ^ (i.1 + 1))

section NetSpannerSection

variable {X : Type*} [MetricSpace X]

namespace NetHierarchy

variable {k : ℕ} (N : NetHierarchy X k)

/-- Nesting of nets: `N_j ⊆ N_i` whenever `i ≤ j`. -/
theorem level_subset_of_le {i j : Fin (k + 1)} (hij : i ≤ j) : N.level j ⊆ N.level i := by
  obtain ⟨i, hi⟩ := i
  obtain ⟨j, hj⟩ := j
  have hij' : i ≤ j := hij
  induction j with
  | zero =>
    have : i = 0 := by omega
    subst this
    exact Finset.Subset.rfl
  | succ j ih =>
    by_cases h : i = j + 1
    · subst h; exact Finset.Subset.rfl
    · have hij_le : i ≤ j := by omega
      have hstep : N.level ⟨j + 1, hj⟩ ⊆ N.level ⟨j, by omega⟩ :=
        (N.isDeltaNet ⟨j, by omega⟩).1
      exact hstep.trans (ih (by omega) hij_le hij_le)

/-- Every net level is contained in `N.points`. -/
theorem level_subset_points (i : Fin (k + 1)) : N.level i ⊆ N.points := by
  rw [← N.level_zero]
  exact N.level_subset_of_le (Fin.zero_le i)

/-- Pairwise separation at level `i`: under `(1, Φ)`-boundedness, distinct points in `N_i` are at
distance at least `2^i` (and strictly greater than `2^i` when `i ≥ 1`). -/
theorem level_sep {Φ : ℝ} (hbnd : IsBoundedPointSet N.points 1 Φ) (i : Fin (k + 1)) :
    ∀ u ∈ N.level i, ∀ v ∈ N.level i, u ≠ v → (2 : ℝ) ^ i.1 ≤ dist u v := by
  intro u hu v hv hne
  obtain ⟨i, hi⟩ := i
  cases i with
  | zero =>
    rw [pow_zero]
    exact hbnd.1 u (N.level_subset_points ⟨0, hi⟩ hu) v (N.level_subset_points ⟨0, hi⟩ hv) hne
  | succ j =>
    exact ((N.isDeltaNet ⟨j, by omega⟩).2.2 u hu v hv hne).le

/-- Covering bound by geometric series (Section 2.1): every point `x ∈ N.points` is within
distance `2^(i+1) - 2` of some net point `y ∈ N.level i`. -/
theorem exists_mem_level_dist_le (i : Fin (k + 1)) {x : X} (hx : x ∈ N.points) :
    ∃ y ∈ N.level i, dist x y ≤ (2 : ℝ) ^ (i.1 + 1) - 2 := by
  obtain ⟨i, hi⟩ := i
  induction i with
  | zero =>
    refine ⟨x, by rw [show (⟨0, hi⟩ : Fin (k + 1)) = 0 from rfl, N.level_zero]; exact hx, ?_⟩
    simp
  | succ j ih =>
    obtain ⟨y, hy, hxy⟩ := ih (by omega)
    obtain ⟨z, hz, hyz⟩ := (N.isDeltaNet ⟨j, by omega⟩).2.1 y hy
    refine ⟨z, hz, ?_⟩
    have htri := dist_triangle x y z
    have hpow : (2 : ℝ) ^ (j + 1 + 1) = (2 : ℝ) ^ (j + 1) + (2 : ℝ) ^ (j + 1) := by
      rw [pow_succ]; ring
    linarith

/-- At the top level `k ≥ 1`, any `(1, 2^k)`-bounded point set has at most one point in `N_k`. -/
theorem top_level_card_le_one (hk : 1 ≤ k)
    (hbnd : IsBoundedPointSet N.points 1 ((2 : ℝ) ^ k)) :
    (N.level ⟨k, Nat.lt_succ_self k⟩).card ≤ 1 := by
  refine Finset.card_le_one.mpr fun u hu v hv ↦ ?_
  by_contra hne
  have hgt : (2 : ℝ) ^ k < dist u v := by
    have hnet := (N.isDeltaNet ⟨k - 1, by omega⟩).2.2
    have hidx : (⟨k - 1, by omega⟩ : Fin k).succ = ⟨k, Nat.lt_succ_self k⟩ := by
      ext; dsimp; omega
    have hpow : k - 1 + 1 = k := by omega
    rw [hidx, hpow] at hnet
    exact hnet u hu v hv hne
  have hle : dist u v ≤ (2 : ℝ) ^ k :=
    hbnd.2 u (N.level_subset_points _ hu) v (N.level_subset_points _ hv)
  linarith

end NetHierarchy

/-! ### Net-Tree Spanner and Lemma 2.2 (`lem:net-spanner`) -/

/-- Radius multiplier `c_ε = 4 + 16 / ε` of the `ε`-net-tree spanner (Section 2.1). -/
@[expose] noncomputable def netSpannerConst (ε : ℝ) : ℝ :=
  4 + 16 / ε

theorem netSpannerConst_eq (ε : ℝ) : netSpannerConst ε = 4 + 16 / ε :=
  rfl

theorem netSpannerConst_pos {ε : ℝ} (hε : 0 < ε) : 0 < netSpannerConst ε := by
  unfold netSpannerConst
  positivity

theorem four_lt_netSpannerConst {ε : ℝ} (hε : 0 < ε) : 4 < netSpannerConst ε := by
  unfold netSpannerConst
  have : 0 < 16 / ε := by positivity
  linarith

theorem netSpannerConst_anti {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hle : ε₁ ≤ ε₂) :
    netSpannerConst ε₂ ≤ netSpannerConst ε₁ := by
  unfold netSpannerConst
  have : 16 / ε₂ ≤ 16 / ε₁ := div_le_div_of_nonneg_left (by norm_num) hε₁ hle
  linarith

/-- The `ε`-net-tree spanner `S` of a net hierarchy `N` (Section 2.1): an undirected edge
connects distinct `u, v` iff there exists a scale `i ∈ {0, ..., k}` with `u, v ∈ N_i` and
`dist u v ≤ (4 + 16 / ε) · 2^i`. -/
@[expose] def netTreeSpanner {k : ℕ} (N : NetHierarchy X k) (ε : ℝ) : SimpleGraph X where
  Adj u v := u ≠ v ∧
    ∃ i : Fin (k + 1), u ∈ N.level i ∧ v ∈ N.level i ∧
      dist u v ≤ netSpannerConst ε * (2 : ℝ) ^ i.1
  symm := ⟨fun _ _ ⟨hne, i, hu, hv, hdist⟩ ↦ ⟨hne.symm, i, hv, hu, by rwa [dist_comm]⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

theorem netTreeSpanner_mono_eps {k : ℕ} (N : NetHierarchy X k) {ε₁ ε₂ : ℝ}
    (hε₁ : 0 < ε₁) (hle : ε₁ ≤ ε₂) :
    netTreeSpanner N ε₂ ≤ netTreeSpanner N ε₁ := by
  rintro u v ⟨hne, i, hu, hv, hdist⟩
  refine ⟨hne, i, hu, hv, hdist.trans ?_⟩
  exact mul_le_mul_of_nonneg_right (netSpannerConst_anti hε₁ hle) (by positivity)

theorem netTreeSpanner_adj_mem_points {k : ℕ} (N : NetHierarchy X k) {ε : ℝ}
    {u v : X} (h : (netTreeSpanner N ε).Adj u v) : u ∈ N.points ∧ v ∈ N.points := by
  obtain ⟨_, i, hu, hv, _⟩ := h
  exact ⟨N.level_subset_points i hu, N.level_subset_points i hv⟩

/-- Every point `x ∈ N.points` has a path in `netTreeSpanner N ε` to a net point `y ∈ N.level i`
of length at most `2^(i+1) - 2`. -/
theorem exists_mem_level_geoDist_le {k : ℕ} (N : NetHierarchy X k) {ε : ℝ} (hε : 0 < ε)
    (i : Fin (k + 1)) {x : X} (hx : x ∈ N.points) :
    ∃ y ∈ N.level i,
      geoDist (netTreeSpanner N ε) x y ≤ ENNReal.ofReal ((2 : ℝ) ^ (i.1 + 1) - 2) := by
  obtain ⟨i, hi⟩ := i
  induction i with
  | zero =>
    refine ⟨x, by rw [show (⟨0, hi⟩ : Fin (k + 1)) = 0 from rfl, N.level_zero]; exact hx, ?_⟩
    simp
  | succ j ih =>
    obtain ⟨y, hy, hxy⟩ := ih (by omega)
    obtain ⟨z, hz, hyz⟩ := (N.isDeltaNet ⟨j, by omega⟩).2.1 y hy
    refine ⟨z, hz, ?_⟩
    have hyz_geo : geoDist (netTreeSpanner N ε) y z ≤ ENNReal.ofReal ((2 : ℝ) ^ (j + 1)) := by
      by_cases heq : y = z
      · subst heq; simp
      · have hadj : (netTreeSpanner N ε).Adj y z := by
          refine ⟨heq, ⟨j, by omega⟩, hy, (N.isDeltaNet ⟨j, by omega⟩).1 hz, ?_⟩
          have hc : (2 : ℝ) ≤ netSpannerConst ε := by
            have := four_lt_netSpannerConst hε; linarith
          calc
            dist y z ≤ (2 : ℝ) ^ (j + 1) := hyz
            _ = 2 * (2 : ℝ) ^ j := by rw [pow_succ]; ring
            _ ≤ netSpannerConst ε * (2 : ℝ) ^ j :=
              mul_le_mul_of_nonneg_right hc (by positivity)
        have hstep := graphDist_adj_le (G := netTreeSpanner N ε)
          (fun e ↦ ENNReal.ofReal (distWeight e)) hadj
        exact hstep.trans (by rw [distWeight_mk]; exact ENNReal.ofReal_le_ofReal hyz)
    have htri : geoDist (netTreeSpanner N ε) x z ≤
        geoDist (netTreeSpanner N ε) x y + geoDist (netTreeSpanner N ε) y z :=
      graphDist_triangle (netTreeSpanner N ε) (fun e ↦ ENNReal.ofReal (distWeight e)) x y z
    refine htri.trans ((add_le_add hxy hyz_geo).trans ?_)
    have hnn1 : 0 ≤ (2 : ℝ) ^ (j + 1) - 2 := by
      have : (2 : ℝ) ≤ (2 : ℝ) ^ (j + 1) := by
        calc
          (2 : ℝ) = (2 : ℝ) ^ 1 := by norm_num
          _ ≤ (2 : ℝ) ^ (j + 1) :=
            pow_le_pow_right₀ (by norm_num) (Nat.succ_le_succ (Nat.zero_le j))
      linarith
    rw [← ENNReal.ofReal_add hnn1 (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [pow_succ (2 : ℝ) (j + 1)]
    ring_nf
    rfl

/-- **Lemma 2.2 (`lem:net-spanner`, [GGN04, Theorem 3.2])**:
For any `ε > 0` and any net hierarchy `N` of a `(1, 2^k)`-bounded point set, the `ε`-net-tree
spanner `netTreeSpanner N ε` is a `(1 + ε)`-spanner of `N.points`. -/
theorem netTreeSpanner_isMetricSpanner {k : ℕ} (N : NetHierarchy X k) {ε : ℝ} (hε : 0 < ε)
    (hbnd : IsBoundedPointSet N.points 1 ((2 : ℝ) ^ k)) :
    IsMetricSpanner N.points (1 + ε) (netTreeSpanner N ε) := by
  refine ⟨fun _ _ h ↦ netTreeSpanner_adj_mem_points N h, fun u hu v hv ↦ ?_⟩
  by_cases huv : u = v
  · subst huv; simp
  · have hpos : 0 < dist u v := dist_pos.mpr huv
    by_cases hsmall : dist u v ≤ 8 / ε
    · have hadj : (netTreeSpanner N ε).Adj u v := by
        refine ⟨huv, 0, by rwa [N.level_zero], by rwa [N.level_zero], ?_⟩
        rw [Fin.val_zero, pow_zero, mul_one]
        unfold netSpannerConst
        have h16 : 16 / ε = 2 * (8 / ε) := by ring
        linarith [div_pos (by norm_num : (0 : ℝ) < 8) hε]
      have hstep := graphDist_adj_le (G := netTreeSpanner N ε)
        (fun e ↦ ENNReal.ofReal (distWeight e)) hadj
      exact hstep.trans (by
        rw [distWeight_mk]
        exact ENNReal.ofReal_le_ofReal (by nlinarith))
    · push Not at hsmall
      let Sidx : Finset (Fin (k + 1)) :=
        Finset.univ.filter fun i : Fin (k + 1) ↦ (8 / ε) * (2 : ℝ) ^ i.1 < dist u v
      have h0mem : (0 : Fin (k + 1)) ∈ Sidx := by
        simp [Sidx, hsmall]
      obtain ⟨i, hi_mem, hi_max⟩ := Finset.exists_max_image Sidx Fin.val ⟨0, h0mem⟩
      have hi_lt : (8 / ε) * (2 : ℝ) ^ i.1 < dist u v := (Finset.mem_filter.mp hi_mem).2
      have h8i_lt : 8 * (2 : ℝ) ^ i.1 < ε * dist u v := by
        have h := mul_lt_mul_of_pos_left hi_lt hε
        have hne : ε ≠ 0 := hε.ne'
        have heq : ε * (8 / ε * (2 : ℝ) ^ i.1) = 8 * (2 : ℝ) ^ i.1 := by field_simp
        linarith
      obtain ⟨u', hu', hdu'⟩ := exists_mem_level_geoDist_le N hε i hu
      obtain ⟨v', hv', hdv'⟩ := exists_mem_level_geoDist_le N hε i hv
      have hdu'_dist : dist u u' ≤ (2 : ℝ) ^ (i.1 + 1) := by
        have h1 := (ofReal_dist_le_geoDist (netTreeSpanner N ε) u u').trans hdu'
        have h2 : dist u u' ≤ (2 : ℝ) ^ (i.1 + 1) - 2 :=
          (ENNReal.ofReal_le_ofReal_iff (by
            have : (2 : ℝ) ≤ (2 : ℝ) ^ (i.1 + 1) := by
              calc (2 : ℝ) = (2 : ℝ) ^ 1 := by norm_num
                _ ≤ (2 : ℝ) ^ (i.1 + 1) :=
                  pow_le_pow_right₀ (by norm_num) (Nat.succ_le_succ (Nat.zero_le _))
            linarith)).mp h1
        linarith
      have hdv'_dist : dist v v' ≤ (2 : ℝ) ^ (i.1 + 1) := by
        have h1 := (ofReal_dist_le_geoDist (netTreeSpanner N ε) v v').trans hdv'
        have h2 : dist v v' ≤ (2 : ℝ) ^ (i.1 + 1) - 2 :=
          (ENNReal.ofReal_le_ofReal_iff (by
            have : (2 : ℝ) ≤ (2 : ℝ) ^ (i.1 + 1) := by
              calc (2 : ℝ) = (2 : ℝ) ^ 1 := by norm_num
                _ ≤ (2 : ℝ) ^ (i.1 + 1) :=
                  pow_le_pow_right₀ (by norm_num) (Nat.succ_le_succ (Nat.zero_le _))
            linarith)).mp h1
        linarith
      have hdu'v'_geo :
          geoDist (netTreeSpanner N ε) u' v' ≤ ENNReal.ofReal (dist u v + 4 * (2 : ℝ) ^ i.1) := by
        by_cases heq : u' = v'
        · subst heq; simp
        · by_cases hik : i.1 < k
          · have hnot : (⟨i.1 + 1, by omega⟩ : Fin (k + 1)) ∉ Sidx := by
              intro hmem
              have := hi_max ⟨i.1 + 1, by omega⟩ hmem
              dsimp at this
              omega
            have hle_next : dist u v ≤ (8 / ε) * (2 : ℝ) ^ (i.1 + 1) := by
              simpa [Sidx] using hnot
            have hdist_u'v' : dist u' v' ≤ dist u v + 4 * (2 : ℝ) ^ i.1 := by
              have h1 := dist_triangle u' u v
              have h2 := dist_triangle u' v v'
              have hpow : (2 : ℝ) ^ (i.1 + 1) = 2 * (2 : ℝ) ^ i.1 := by rw [pow_succ]; ring
              rw [dist_comm u' u] at h1
              linarith
            have hadj : (netTreeSpanner N ε).Adj u' v' := by
              refine ⟨heq, i, hu', hv', ?_⟩
              have hpow : (2 : ℝ) ^ (i.1 + 1) = 2 * (2 : ℝ) ^ i.1 := by rw [pow_succ]; ring
              rw [hpow] at hle_next
              unfold netSpannerConst
              have heq1 : (8 / ε) * (2 * (2 : ℝ) ^ i.1) = (16 / ε) * (2 : ℝ) ^ i.1 := by ring
              linarith
            have hstep := graphDist_adj_le (G := netTreeSpanner N ε)
              (fun e ↦ ENNReal.ofReal (distWeight e)) hadj
            exact hstep.trans (by rw [distWeight_mk]; exact ENNReal.ofReal_le_ofReal hdist_u'v')
          · have hik_eq : i.1 = k := by omega
            by_cases hk0 : k = 0
            · have hi0 : i = 0 := by ext; omega
              have hadj : (netTreeSpanner N ε).Adj u' v' := by
                refine ⟨heq, i, hu', hv', ?_⟩
                rw [hi0, Fin.val_zero, pow_zero, mul_one]
                have hle1 : dist u' v' ≤ 1 := by
                  simpa [hk0] using hbnd.2 u' (N.level_subset_points i hu')
                    v' (N.level_subset_points i hv')
                linarith [four_lt_netSpannerConst hε]
              have hdist_u'v' : dist u' v' ≤ dist u v + 4 * (2 : ℝ) ^ i.1 := by
                have h1 := dist_triangle u' u v
                have h2 := dist_triangle u' v v'
                have hpow : (2 : ℝ) ^ (i.1 + 1) = 2 * (2 : ℝ) ^ i.1 := by rw [pow_succ]; ring
                rw [dist_comm u' u] at h1
                linarith
              have hstep := graphDist_adj_le (G := netTreeSpanner N ε)
                (fun e ↦ ENNReal.ofReal (distWeight e)) hadj
              exact hstep.trans (by rw [distWeight_mk]; exact ENNReal.ofReal_le_ofReal hdist_u'v')
            · have hcard := N.top_level_card_le_one (by omega) hbnd
              have hi_top : i = ⟨k, Nat.lt_succ_self k⟩ := by ext; exact hik_eq
              rw [hi_top] at hu' hv'
              exact (heq (Finset.card_le_one.mp hcard u' hu' v' hv')).elim
      have htri1 : geoDist (netTreeSpanner N ε) u v ≤
          geoDist (netTreeSpanner N ε) u u' + geoDist (netTreeSpanner N ε) u' v :=
        graphDist_triangle (netTreeSpanner N ε) _ u u' v
      have htri2 : geoDist (netTreeSpanner N ε) u' v ≤
          geoDist (netTreeSpanner N ε) u' v' + geoDist (netTreeSpanner N ε) v' v :=
        graphDist_triangle (netTreeSpanner N ε) _ u' v' v
      have hv'v : geoDist (netTreeSpanner N ε) v' v = geoDist (netTreeSpanner N ε) v v' :=
        graphDist_comm _ _ _ _
      have hdu'_le : geoDist (netTreeSpanner N ε) u u' ≤ ENNReal.ofReal ((2 : ℝ) ^ (i.1 + 1)) :=
        hdu'.trans (ENNReal.ofReal_le_ofReal (by linarith))
      have hdv'_le : geoDist (netTreeSpanner N ε) v v' ≤ ENNReal.ofReal ((2 : ℝ) ^ (i.1 + 1)) :=
        hdv'.trans (ENNReal.ofReal_le_ofReal (by linarith))
      calc
        geoDist (netTreeSpanner N ε) u v
            ≤ geoDist (netTreeSpanner N ε) u u' +
                (geoDist (netTreeSpanner N ε) u' v' + geoDist (netTreeSpanner N ε) v' v) :=
          htri1.trans (add_le_add le_rfl htri2)
        _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (i.1 + 1)) +
              (ENNReal.ofReal (dist u v + 4 * (2 : ℝ) ^ i.1) +
                ENNReal.ofReal ((2 : ℝ) ^ (i.1 + 1))) := by
          rw [hv'v]
          exact add_le_add hdu'_le (add_le_add hdu'v'_geo hdv'_le)
        _ = ENNReal.ofReal
              ((2 : ℝ) ^ (i.1 + 1) + ((dist u v + 4 * (2 : ℝ) ^ i.1) + (2 : ℝ) ^ (i.1 + 1))) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
        _ ≤ ENNReal.ofReal ((1 + ε) * dist u v) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hpow : (2 : ℝ) ^ (i.1 + 1) = 2 * (2 : ℝ) ^ i.1 := by rw [pow_succ]; ring
          linarith

/-! ### Net-Level Containment and Edge Counting in Balls -/

/-- Any edge `(u, v)` of `netTreeSpanner N ε` has both endpoints in every net level `i'` with
`i' = 0` or `c_ε * 2^{i' - 1} < dist u v`. -/
theorem netTreeSpanner_adj_mem_level_of_mul_lt {k : ℕ} (N : NetHierarchy X k) {ε : ℝ}
    {u v : X} (h : (netTreeSpanner N ε).Adj u v) {i' : Fin (k + 1)}
    (hlt : i'.1 = 0 ∨ netSpannerConst ε * (2 : ℝ) ^ (i'.1 - 1) < dist u v) :
    u ∈ N.level i' ∧ v ∈ N.level i' := by
  obtain ⟨huv_ne, r, hu, hv, hdist⟩ := h
  rcases hlt with hi0 | hlt
  · have : i' = 0 := Fin.ext hi0
    subst this
    exact ⟨N.level_subset_of_le (Fin.zero_le r) hu, N.level_subset_of_le (Fin.zero_le r) hv⟩
  · have hr_ge : i' ≤ r := by
      by_contra hnot
      have hr_lt : r.1 < i'.1 := by
        change ¬ i'.1 ≤ r.1 at hnot
        omega
      have hr_le : r.1 ≤ i'.1 - 1 := by omega
      have hpow : (2 : ℝ) ^ r.1 ≤ (2 : ℝ) ^ (i'.1 - 1) :=
        pow_le_pow_right₀ (by norm_num) hr_le
      have hpos_c : 0 ≤ netSpannerConst ε := by
        by_contra hneg
        push Not at hneg
        have hle0 : netSpannerConst ε * (2 : ℝ) ^ r.1 ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg hneg.le (by positivity)
        have hpos_d : 0 < dist u v := dist_pos.mpr huv_ne
        linarith
      have := mul_le_mul_of_nonneg_left hpow hpos_c
      linarith
    exact ⟨N.level_subset_of_le hr_ge hu, N.level_subset_of_le hr_ge hv⟩

/-- For any `ε > 0`, `r ≥ 1`, and scale `s ≤ k`, every scale-`s` edge of `netTreeSpanner N ε`
with both endpoints in `B(x, r · 2^s)` has both endpoints in a finite set `V_s` of size at most
`(32 * r * netSpannerConst ε) ^ d`. -/
theorem card_scale_edges_endpoints_le {d k : ℕ} (hd : HasDoublingDim X d)
    (N : NetHierarchy X k) {ε r : ℝ} (hε : 0 < ε) (hr : 1 ≤ r)
    (hbnd : IsBoundedPointSet N.points 1 ((2 : ℝ) ^ k))
    (x : X) (s : ℕ) (hs : s ≤ k) :
    ∃ V_s : Finset X,
      (∀ ⦃u v : X⦄, (netTreeSpanner N ε).Adj u v → edgeScale u v = s →
        dist u x ≤ r * (2 : ℝ) ^ s → dist v x ≤ r * (2 : ℝ) ^ s → u ∈ V_s ∧ v ∈ V_s) ∧
      (V_s.card : ℝ) ≤ (32 * r * netSpannerConst ε) ^ d := by
  classical
  set c : ℝ := netSpannerConst ε
  have hc_pos : 0 < c := netSpannerConst_pos hε
  have hc_gt4 : 4 < c := four_lt_netSpannerConst hε
  let j : ℕ := Nat.clog 2 ⌈2 * c⌉₊
  let i₀_nat : ℕ := s - j
  have hi₀_le : i₀_nat ≤ k := le_trans (Nat.sub_le s j) hs
  let i₀ : Fin (k + 1) := ⟨i₀_nat, Nat.lt_succ_of_le hi₀_le⟩
  refine ⟨(N.level i₀).filter fun y ↦ dist y x ≤ r * (2 : ℝ) ^ s, ?_, ?_⟩
  · intro u v hadj hscale hux hvx
    have hmem : u ∈ N.level i₀ ∧ v ∈ N.level i₀ := by
      refine netTreeSpanner_adj_mem_level_of_mul_lt N hadj ?_
      by_cases hi0 : i₀.1 = 0
      · exact Or.inl hi0
      · right
        have hj_lt : j < s := by dsimp [i₀, i₀_nat] at hi0; omega
        have hdist_gt : (2 : ℝ) ^ s / 2 < dist u v := by
          rw [← hscale]
          exact half_two_pow_edgeScale_lt_dist (hbnd.1 u (netTreeSpanner_adj_mem_points N hadj).1
            v (netTreeSpanner_adj_mem_points N hadj).2 hadj.1)
        have h2j : 2 * c ≤ (2 : ℝ) ^ j := by
          have h1 : 2 * c ≤ (⌈2 * c⌉₊ : ℝ) := Nat.le_ceil _
          have h2 : (⌈2 * c⌉₊ : ℝ) ≤ (2 : ℝ) ^ j := by
            exact_mod_cast Nat.le_pow_clog (by norm_num : 1 < 2) ⌈2 * c⌉₊
          linarith
        have hpow_eq : (2 : ℝ) ^ j * (2 : ℝ) ^ (i₀.1 - 1) = (2 : ℝ) ^ s / 2 := by
          have hexp : j + (i₀.1 - 1) + 1 = s := by dsimp [i₀, i₀_nat]; omega
          rw [← pow_add]
          have : (2 : ℝ) ^ s = (2 : ℝ) ^ (j + (i₀.1 - 1)) * 2 := by rw [← hexp, pow_succ]
          linarith
        have hmul : c * (2 : ℝ) ^ (i₀.1 - 1) ≤ (2 : ℝ) ^ s / 2 := by
          have h1 := mul_le_mul_of_nonneg_right h2j (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (i₀.1 - 1))
          have h2 : c * (2 : ℝ) ^ (i₀.1 - 1) ≤ 2 * c * (2 : ℝ) ^ (i₀.1 - 1) := by
            have : (0 : ℝ) ≤ c * (2 : ℝ) ^ (i₀.1 - 1) := by positivity
            linarith
          linarith
        linarith
    exact ⟨Finset.mem_filter.mpr ⟨hmem.1, hux⟩, Finset.mem_filter.mpr ⟨hmem.2, hvx⟩⟩
  · have hsep := N.level_sep hbnd i₀
    have hα_ge : 1 ≤ r * (2 : ℝ) ^ (s - i₀.1) := by
      have : (1 : ℝ) ≤ (2 : ℝ) ^ (s - i₀.1) := one_le_pow₀ (by norm_num)
      nlinarith
    have hrad : r * (2 : ℝ) ^ s = (r * (2 : ℝ) ^ (s - i₀.1)) * (2 : ℝ) ^ i₀.1 := by
      rw [mul_assoc, ← pow_add, Nat.sub_add_cancel (Nat.sub_le s j)]
    rw [hrad]
    have hpack := packing_bound hd (N.level i₀) (by positivity : (0 : ℝ) < (2 : ℝ) ^ i₀.1)
      hα_ge hsep x
    refine hpack.trans (pow_le_pow_left₀ (by positivity) ?_ d)
    have hsub_le : s - i₀.1 ≤ j := by dsimp [i₀, i₀_nat]; omega
    have hpow_le : (2 : ℝ) ^ (s - i₀.1) ≤ (2 : ℝ) ^ j :=
      pow_le_pow_right₀ (by norm_num) hsub_le
    have h2j_lt : (2 : ℝ) ^ j ≤ 4 * c := by
      have hceil_gt1 : 1 < ⌈2 * c⌉₊ := by
        have h1 : (8 : ℝ) < 2 * c := by linarith
        have h2 : (8 : ℝ) < (⌈2 * c⌉₊ : ℝ) := h1.trans_le (Nat.le_ceil _)
        have h3 : 8 < ⌈2 * c⌉₊ := by exact_mod_cast h2
        omega
      have hpred := Nat.pow_pred_clog_lt_self (b := 2) hceil_gt1
      have hj_pos : 1 ≤ j := Nat.one_le_iff_ne_zero.mpr (by
        intro h0
        have hle := Nat.le_pow_clog (by norm_num : 1 < 2) ⌈2 * c⌉₊
        change ⌈2 * c⌉₊ ≤ 2 ^ j at hle
        rw [h0, pow_zero] at hle
        omega)
      have hle_pred : 2 ^ (j - 1) ≤ ⌈2 * c⌉₊ - 1 := Nat.le_sub_one_of_lt hpred
      have h1 : ((⌈2 * c⌉₊ - 1 : ℕ) : ℝ) < 2 * c := by
        rw [Nat.cast_sub (by omega : 1 ≤ ⌈2 * c⌉₊), Nat.cast_one]
        linarith [Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ 2 * c)]
      have h2 : (2 : ℝ) ^ (j - 1) ≤ 2 * c := by
        have : ((2 ^ (j - 1) : ℕ) : ℝ) ≤ 2 * c := (Nat.cast_le.mpr hle_pred).trans h1.le
        simpa using this
      have heq : j = (j - 1) + 1 := by omega
      conv_lhs => rw [heq, pow_succ]
      linarith
    have : 8 * (r * (2 : ℝ) ^ (s - i₀.1)) ≤ 8 * (r * (4 * c)) := by
      have hr0 : 0 ≤ r := by linarith
      nlinarith
    linarith

end NetSpannerSection

/-! ### Explicit Dynamic Net-Tree Data Structure (Lemma 2.3, Lemma 2.4, Claim 2.5) -/

/-- Explicit dynamic net-tree data structure ([GGN04, Theorem 4.2]) maintaining a net hierarchy
`hier`, parent pointers `parent`, child lists `children`, and radius-`c · 2^i` neighbor lists
`nbrs` at every scale `i ∈ {0, ..., k}`. -/
structure NetTreeDS (X : Type*) [MetricSpace X] (k : ℕ) (c : ℝ) where
  /-- Underlying net hierarchy `(N_0, ..., N_k)`. -/
  hier : NetHierarchy X k
  /-- Parent pointer from `N_i` to `N_{i+1}` (`dist u p ≤ 2^(i+1)`). -/
  parent : Fin k → X → Option X
  /-- Children of `p ∈ N_{i+1}` inside `N_i`. -/
  children : Fin k → X → Finset X
  /-- Stored level-`i` neighbor list `N_i ∩ B(p, c · 2^i)` for `p ∈ N_i`. -/
  nbrs : Fin (k + 1) → X → Finset X

section NetTreeDSSection

variable {X : Type*} [MetricSpace X]

namespace NetTreeDS

variable {k : ℕ} {c : ℝ}

/-- Structural validity invariant of `NetTreeDS`: `(1, 2^k)`-bounded point set, exact parent
pointers, exact child lists, and exact radius-`c · 2^i` neighbor lists. -/
@[expose] def Valid (ds : NetTreeDS X k c) : Prop :=
  IsBoundedPointSet ds.hier.points 1 ((2 : ℝ) ^ k) ∧
    (∀ (i : Fin k) (u : X), u ∈ ds.hier.level i.castSucc →
      ∃ p ∈ ds.hier.level i.succ, ds.parent i u = some p ∧ dist u p ≤ (2 : ℝ) ^ (i.1 + 1)) ∧
    (∀ (i : Fin k) (p : X), p ∈ ds.hier.level i.succ →
      ∀ u : X, u ∈ ds.children i p ↔ u ∈ ds.hier.level i.castSucc ∧ ds.parent i u = some p) ∧
    (∀ (i : Fin (k + 1)) (p : X), p ∈ ds.hier.level i →
      ∀ q : X, q ∈ ds.nbrs i p ↔ q ∈ ds.hier.level i ∧ dist q p ≤ c * (2 : ℝ) ^ i.1)

/-- Empty `NetTreeDS` on `∅` (initial state of `DS`). -/
def empty (k : ℕ) (c : ℝ) : NetTreeDS X k c where
  hier :=
    { points := ∅
      level := fun _ ↦ ∅
      level_zero := rfl
      isDeltaNet := fun _ ↦ ⟨Finset.Subset.rfl, fun _ h ↦ (Finset.notMem_empty _ h).elim,
        fun _ h ↦ (Finset.notMem_empty _ h).elim⟩ }
  parent := fun _ _ ↦ none
  children := fun _ _ ↦ ∅
  nbrs := fun _ _ ↦ ∅

theorem empty_points (k : ℕ) (c : ℝ) : (empty (X := X) k c).hier.points = ∅ := by rfl

theorem valid_empty (k : ℕ) (c : ℝ) : (empty (X := X) k c).Valid := by
  refine ⟨⟨fun _ h ↦ (Finset.notMem_empty _ h).elim, fun _ h ↦ (Finset.notMem_empty _ h).elim⟩,
    fun _ _ h ↦ (Finset.notMem_empty _ h).elim, fun _ _ h ↦ (Finset.notMem_empty _ h).elim,
    fun _ _ h ↦ (Finset.notMem_empty _ h).elim⟩

/-- **Claim 2.5 (`clm:fast-ball`)** & **Corollary 2.6 (`cor:expanded-fast-ball`)**:
Given a level `i`, query point `x`, radius multiplier `r`, and a witness `p ∈ N_i ∩ B(x, r · 2^i)`
(when `2 * r ≤ c`), scanning `ds.nbrs i p` finds the exact ball `N_i ∩ B(x, r · 2^i)` and
reports the exact scan cost `|ds.nbrs i p| + 1`. -/
noncomputable def witnessBallQuery (ds : NetTreeDS X k c) (i : Fin (k + 1))
    (x p : X) (r : ℝ) : Finset X × ℕ := by
  classical
  exact ((ds.nbrs i p).filter fun y ↦ dist y x ≤ r * (2 : ℝ) ^ i.1, (ds.nbrs i p).card + 1)

theorem witnessBallQuery_correct {ds : NetTreeDS X k c} (hval : ds.Valid)
    (i : Fin (k + 1)) {x p : X} (hp : p ∈ ds.hier.level i) {r : ℝ}
    (hr : 2 * r ≤ c) (hpx : dist p x ≤ r * (2 : ℝ) ^ i.1) :
    ∀ y : X, y ∈ (ds.witnessBallQuery i x p r).1 ↔
      y ∈ ds.hier.level i ∧ dist y x ≤ r * (2 : ℝ) ^ i.1 := by
  classical
  intro y
  unfold witnessBallQuery
  dsimp only
  rw [Finset.mem_filter, hval.2.2.2 i p hp y]
  constructor
  · rintro ⟨⟨hy, _⟩, hyx⟩; exact ⟨hy, hyx⟩
  · rintro ⟨hy, hyx⟩
    refine ⟨⟨hy, ?_⟩, hyx⟩
    have htri : dist y p ≤ dist y x + dist p x := by
      simpa [dist_comm] using dist_triangle y x p
    have hmul : (2 * r) * (2 : ℝ) ^ i.1 ≤ c * (2 : ℝ) ^ i.1 :=
      mul_le_mul_of_nonneg_right hr (by positivity)
    linarith

theorem witnessBallQuery_cost {d : ℕ} (hd : HasDoublingDim X d)
    {ds : NetTreeDS X k c} (hval : ds.Valid) (hc : 1 ≤ c)
    (i : Fin (k + 1)) (x : X) {p : X} (hp : p ∈ ds.hier.level i) (r : ℝ) :
    ((ds.witnessBallQuery i x p r).2 : ℝ) ≤ (8 * c) ^ d + 1 := by
  classical
  unfold witnessBallQuery
  dsimp only
  have heq : ds.nbrs i p = (ds.hier.level i).filter fun q ↦ dist q p ≤ c * (2 : ℝ) ^ i.1 := by
    ext q
    rw [Finset.mem_filter]
    exact hval.2.2.2 i p hp q
  rw [heq]
  push_cast
  gcongr
  exact packing_bound hd (ds.hier.level i) (by positivity : (0 : ℝ) < (2 : ℝ) ^ i.1)
    hc (ds.hier.level_sep hval.1 i) p

/-- Top-down recursive ball query across all levels `k, k - 1, ..., 0`: given `r ≥ 2`, computes
`A_i = N_i ∩ B(x, r · 2^i)` for all `i ∈ {0, ..., k}` using only parent-to-child expansions. -/
noncomputable def topDownBallQueryAux (ds : NetTreeDS X k c) (x : X) (r : ℝ) :
    (m : ℕ) → (hm : m ≤ k) → Finset X × ℕ
  | 0, _ => by
    classical
    let top := ds.hier.level ⟨k, Nat.lt_succ_self k⟩
    exact (top.filter fun y ↦ dist y x ≤ r * (2 : ℝ) ^ k, top.card + 1)
  | m + 1, hm => by
    classical
    let prev := ds.topDownBallQueryAux x r m (by omega)
    let lvl : Fin k := ⟨k - (m + 1), by omega⟩
    let cand : Finset X := prev.1.biUnion fun p ↦ ds.children lvl p
    let res : Finset X := cand.filter fun y ↦ dist y x ≤ r * (2 : ℝ) ^ lvl.1
    exact (res, prev.2 + cand.card + 1)

/-- Full top-down ball query returning `i ↦ N_i ∩ B(x, r · 2^i)` and total step count. -/
noncomputable def topDownBallQuery (ds : NetTreeDS X k c) (x : X) (r : ℝ) :
    (Fin (k + 1) → Finset X) × ℕ :=
  (fun i ↦ (ds.topDownBallQueryAux x r (k - i.1) (Nat.sub_le k i.1)).1,
    (ds.topDownBallQueryAux x r k le_rfl).2)

private theorem topDownBallQueryAux_correct {ds : NetTreeDS X k c} (hval : ds.Valid)
    (x : X) {r : ℝ} (hr : 2 ≤ r) :
    ∀ (m : ℕ) (hm : m ≤ k) (y : X),
      y ∈ (ds.topDownBallQueryAux x r m hm).1 ↔
        y ∈ ds.hier.level ⟨k - m, by omega⟩ ∧ dist y x ≤ r * (2 : ℝ) ^ (k - m)
  | 0, _, y => by
    classical
    simp [topDownBallQueryAux]
  | m + 1, hm, y => by
    classical
    have ih := topDownBallQueryAux_correct hval x hr m (by omega)
    unfold topDownBallQueryAux
    dsimp only
    rw [Finset.mem_filter, Finset.mem_biUnion]
    let lvl : Fin k := ⟨k - (m + 1), by omega⟩
    have hsucc : lvl.succ = ⟨k - m, by omega⟩ := by ext; dsimp [lvl]; omega
    constructor
    · rintro ⟨⟨p, hp, hy_ch⟩, hyx⟩
      have hp_mem : p ∈ ds.hier.level lvl.succ := by
        rw [hsucc]; exact (ih p).mp hp |>.1
      exact ⟨((hval.2.2.1 lvl p hp_mem y).mp hy_ch).1, hyx⟩
    · rintro ⟨hy_mem, hyx⟩
      obtain ⟨p, hp_mem, hpar, hdist_yp⟩ := hval.2.1 lvl y hy_mem
      refine ⟨⟨p, (ih p).mpr ⟨?_, ?_⟩, (hval.2.2.1 lvl p hp_mem y).mpr ⟨hy_mem, hpar⟩⟩, hyx⟩
      · rwa [← hsucc]
      · have htri : dist p x ≤ dist y p + dist y x := by
          simpa [dist_comm] using dist_triangle p y x
        have hexp : k - m = lvl.1 + 1 := by dsimp [lvl]; omega
        rw [hexp, pow_succ]
        have h2 : (2 : ℝ) ^ (lvl.1 + 1) = (2 : ℝ) ^ lvl.1 * 2 := by rw [pow_succ]
        have hpos : (0 : ℝ) < (2 : ℝ) ^ lvl.1 := by positivity
        nlinarith

theorem topDownBallQuery_mem {ds : NetTreeDS X k c} (hval : ds.Valid)
    (x : X) {r : ℝ} (hr : 2 ≤ r) (i : Fin (k + 1)) (y : X) :
    y ∈ (ds.topDownBallQuery x r).1 i ↔
      y ∈ ds.hier.level i ∧ dist y x ≤ r * (2 : ℝ) ^ i.1 := by
  unfold topDownBallQuery
  dsimp only
  have h := topDownBallQueryAux_correct hval x hr (k - i.1) (Nat.sub_le k i.1) y
  have heq : k - (k - i.1) = i.1 := by omega
  simpa [heq] using h

private theorem card_children_le {d : ℕ} (hd : HasDoublingDim X d)
    {ds : NetTreeDS X k c} (hval : ds.Valid) (i : Fin k) {p : X}
    (hp : p ∈ ds.hier.level i.succ) :
    ((ds.children i p).card : ℝ) ≤ (16 : ℝ) ^ d := by
  classical
  have hsub : ds.children i p ⊆
      (ds.hier.level i.castSucc).filter fun u ↦ dist u p ≤ 2 * (2 : ℝ) ^ i.1 := by
    intro u hu
    obtain ⟨hu_lvl, hpar⟩ := (hval.2.2.1 i p hp u).mp hu
    rw [Finset.mem_filter]
    refine ⟨hu_lvl, ?_⟩
    obtain ⟨p', _, hpar', hdist⟩ := hval.2.1 i u hu_lvl
    rw [hpar] at hpar'
    have heq : p = p' := Option.some.inj hpar'
    subst heq
    have hpow : (2 : ℝ) ^ (i.1 + 1) = 2 * (2 : ℝ) ^ i.1 := by rw [pow_succ]; ring
    linarith
  have hle : (ds.children i p).card ≤
      ((ds.hier.level i.castSucc).filter fun u ↦ dist u p ≤ 2 * (2 : ℝ) ^ i.1).card :=
    Finset.card_le_card hsub
  have hpack := packing_bound hd (ds.hier.level i.castSucc)
    (by positivity : (0 : ℝ) < (2 : ℝ) ^ i.1) (by norm_num : (1 : ℝ) ≤ 2)
    (ds.hier.level_sep hval.1 i.castSucc) p
  have h16 : (8 : ℝ) * 2 = 16 := by norm_num
  rw [h16] at hpack
  exact (Nat.cast_le.mpr hle).trans hpack

private theorem topDownBallQueryAux_card_le {d : ℕ} (hd : HasDoublingDim X d)
    {ds : NetTreeDS X k c} (hval : ds.Valid) (x : X) {r : ℝ} (hr : 2 ≤ r)
    (m : ℕ) (hm : m ≤ k) :
    ((ds.topDownBallQueryAux x r m hm).1.card : ℝ) ≤ (8 * r) ^ d := by
  classical
  have heq : (ds.topDownBallQueryAux x r m hm).1 =
      (ds.hier.level ⟨k - m, by omega⟩).filter fun y ↦ dist y x ≤ r * (2 : ℝ) ^ (k - m) := by
    ext y
    rw [Finset.mem_filter]
    exact topDownBallQueryAux_correct hval x hr m hm y
  rw [heq]
  exact packing_bound hd (ds.hier.level ⟨k - m, by omega⟩)
    (by positivity : (0 : ℝ) < (2 : ℝ) ^ (k - m)) (by linarith)
    (ds.hier.level_sep hval.1 ⟨k - m, by omega⟩) x

private theorem topDownBallQueryAux_cost {d : ℕ} (hd : HasDoublingDim X d)
    {ds : NetTreeDS X k c} (hval : ds.Valid) (x : X) {r : ℝ} (hr : 2 ≤ r) :
    ∀ (m : ℕ) (hm : m ≤ k),
      ((ds.topDownBallQueryAux x r m hm).2 : ℝ) ≤
        ((m + 1 : ℕ) : ℝ) * ((128 * r) ^ d + 1)
  | 0, _ => by
    classical
    unfold topDownBallQueryAux
    dsimp only
    push_cast
    rw [one_mul]
    gcongr
    have htop : ((ds.hier.level ⟨k, Nat.lt_succ_self k⟩).card : ℝ) ≤ (8 : ℝ) ^ d := by
      by_cases hne : (ds.hier.level ⟨k, Nat.lt_succ_self k⟩).Nonempty
      · obtain ⟨p₀, hp₀⟩ := hne
        have heq : ds.hier.level ⟨k, Nat.lt_succ_self k⟩ =
            (ds.hier.level ⟨k, Nat.lt_succ_self k⟩).filter fun y ↦
              dist y p₀ ≤ 1 * (2 : ℝ) ^ k := by
          ext y
          rw [Finset.mem_filter, one_mul]
          exact ⟨fun hy ↦ ⟨hy, hval.1.2 y (ds.hier.level_subset_points _ hy)
            p₀ (ds.hier.level_subset_points _ hp₀)⟩, fun h ↦ h.1⟩
        rw [heq]
        simpa using packing_bound hd (ds.hier.level ⟨k, Nat.lt_succ_self k⟩)
          (by positivity : (0 : ℝ) < (2 : ℝ) ^ k) le_rfl
          (ds.hier.level_sep hval.1 ⟨k, Nat.lt_succ_self k⟩) p₀
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
        simp
    refine htop.trans (pow_le_pow_left₀ (by norm_num) ?_ d)
    linarith
  | m + 1, hm => by
    classical
    have ih := topDownBallQueryAux_cost hd hval x hr m (by omega)
    have hcorr := topDownBallQueryAux_correct hval x hr m (by omega)
    unfold topDownBallQueryAux
    dsimp only
    let lvl : Fin k := ⟨k - (m + 1), by omega⟩
    have hsucc : lvl.succ = ⟨k - m, by omega⟩ := by ext; dsimp [lvl]; omega
    have hcand : (((ds.topDownBallQueryAux x r m (by omega)).1.biUnion
        fun p ↦ ds.children lvl p).card : ℝ) ≤ (128 * r) ^ d := by
      have h1 : (((ds.topDownBallQueryAux x r m (by omega)).1.biUnion
          fun p ↦ ds.children lvl p).card : ℝ) ≤
          ∑ p ∈ (ds.topDownBallQueryAux x r m (by omega)).1,
            ((ds.children lvl p).card : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
      have h2 : ∑ p ∈ (ds.topDownBallQueryAux x r m (by omega)).1,
            ((ds.children lvl p).card : ℝ) ≤
          ∑ _p ∈ (ds.topDownBallQueryAux x r m (by omega)).1, (16 : ℝ) ^ d := by
        refine Finset.sum_le_sum fun p hp ↦ ?_
        have hp_mem : p ∈ ds.hier.level lvl.succ := by
          rw [hsucc]; exact (hcorr p).mp hp |>.1
        exact card_children_le hd hval lvl hp_mem
      have h3 := topDownBallQueryAux_card_le hd hval x hr m (by omega)
      calc
        (((ds.topDownBallQueryAux x r m (by omega)).1.biUnion
            fun p ↦ ds.children lvl p).card : ℝ)
            ≤ ((ds.topDownBallQueryAux x r m (by omega)).1.card : ℝ) * (16 : ℝ) ^ d := by
          simpa using h1.trans h2
        _ ≤ (8 * r) ^ d * (16 : ℝ) ^ d := mul_le_mul_of_nonneg_right h3 (by positivity)
        _ = (128 * r) ^ d := by rw [← mul_pow]; congr 1; ring
    have hcast_lhs : (((ds.topDownBallQueryAux x r m (by omega)).2 +
        ((ds.topDownBallQueryAux x r m (by omega)).1.biUnion
          fun p ↦ ds.children lvl p).card + 1 : ℕ) : ℝ) =
        ((ds.topDownBallQueryAux x r m (by omega)).2 : ℝ) +
        (((ds.topDownBallQueryAux x r m (by omega)).1.biUnion
          fun p ↦ ds.children lvl p).card : ℝ) + 1 := by push_cast; ring
    have hcast_rhs : ((m + 1 + 1 : ℕ) : ℝ) * ((128 * r) ^ d + 1) =
        ((m + 1 : ℕ) : ℝ) * ((128 * r) ^ d + 1) + ((128 * r) ^ d + 1) := by
      push_cast; ring
    rw [hcast_lhs, hcast_rhs]
    linarith

theorem topDownBallQuery_cost {d : ℕ} (hd : HasDoublingDim X d)
    {ds : NetTreeDS X k c} (hval : ds.Valid) (x : X) {r : ℝ} (hr : 2 ≤ r) :
    ((ds.topDownBallQuery x r).2 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) * ((128 * r) ^ d + 1) :=
  topDownBallQueryAux_cost hd hval x hr k le_rfl

/-- Rebuild parent, children, and neighbor lists from a net hierarchy `H` and radius `c`. -/
noncomputable def ofHierarchy (H : NetHierarchy X k) (c : ℝ) : NetTreeDS X k c := by
  classical
  let par : Fin k → X → Option X := fun i u ↦
    if hu : u ∈ H.level i.castSucc then
      some ((H.isDeltaNet i).2.1 u hu).choose
    else none
  exact
    { hier := H
      parent := par
      children := fun i p ↦ (H.level i.castSucc).filter fun u ↦ par i u = some p
      nbrs := fun i p ↦ (H.level i).filter fun q ↦ dist q p ≤ c * (2 : ℝ) ^ i.1 }

theorem valid_ofHierarchy {H : NetHierarchy X k} {c : ℝ}
    (hbnd : IsBoundedPointSet H.points 1 ((2 : ℝ) ^ k)) :
    (ofHierarchy H c).Valid := by
  classical
  refine ⟨hbnd, ?_, ?_, ?_⟩
  · intro i u hu
    have hu' : u ∈ H.level i.castSucc := hu
    let spec := ((H.isDeltaNet i).2.1 u hu').choose_spec
    exact ⟨((H.isDeltaNet i).2.1 u hu').choose, spec.1, by simp [ofHierarchy, hu'], spec.2⟩
  · intro i p _ u
    simp [ofHierarchy]
  · intro i p _ q
    simp [ofHierarchy]

/-- Explicit net-hierarchy insertion (`fig:sparse-insert`, Section 2.1). -/
noncomputable def insertHierarchy [DecidableEq X] (N : NetHierarchy X k) (x : X) :
    NetHierarchy X k := by
  classical
  let covSet : Finset (Fin (k + 1)) :=
    Finset.univ.filter fun i : Fin (k + 1) ↦
      1 ≤ i.1 ∧ ∃ y ∈ N.level i, dist x y ≤ (2 : ℝ) ^ i.1
  let i₀ : ℕ :=
    if hne : covSet.Nonempty then (covSet.min' hne).1 else k + 1
  let newLevel : Fin (k + 1) → Finset X := fun i ↦
    if i.1 < i₀ then insert x (N.level i) else N.level i
  have hi₀_pos : 1 ≤ i₀ := by
    dsimp [i₀]
    split_ifs with hne
    · exact (Finset.mem_filter.mp (Finset.min'_mem covSet hne)).2.1
    · omega
  refine
    { points := insert x N.points
      level := newLevel
      level_zero := by
        dsimp [newLevel]
        have h0 : 0 < i₀ := by omega
        simp [h0, N.level_zero]
      isDeltaNet := fun i ↦ ?_ }
  have hsub : newLevel i.succ ⊆ newLevel i.castSucc := by
    dsimp [newLevel]
    split_ifs with h1 h2 h2
    · exact Finset.insert_subset_insert x (N.isDeltaNet i).1
    · exfalso; omega
    · exact (N.isDeltaNet i).1.trans (Finset.subset_insert x _)
    · exact (N.isDeltaNet i).1
  have hcov : ∀ z ∈ newLevel i.castSucc,
      ∃ y ∈ newLevel i.succ, dist z y ≤ (2 : ℝ) ^ (i.1 + 1) := by
    intro z hz
    dsimp [newLevel] at hz ⊢
    split_ifs at hz ⊢ with h1 h2 h2
    · rcases Finset.mem_insert.mp hz with rfl | hz'
      · exact ⟨z, Finset.mem_insert_self _ _, by rw [dist_self]; positivity⟩
      · obtain ⟨y, hy, hzy⟩ := (N.isDeltaNet i).2.1 z hz'
        exact ⟨y, Finset.mem_insert_of_mem hy, hzy⟩
    · exfalso; omega
    · rcases Finset.mem_insert.mp hz with rfl | hz'
      · have hi_eq : i.1 + 1 = i₀ := by omega
        have hne : covSet.Nonempty := by
          by_contra hempty
          have : i₀ = k + 1 := by simp [i₀, hempty]
          omega
        have hmin_eq : covSet.min' hne = i.succ := by
          ext
          have : (covSet.min' hne).1 = i₀ := by simp [i₀, hne]
          dsimp
          omega
        have hmem : i.succ ∈ covSet := hmin_eq ▸ Finset.min'_mem covSet hne
        exact (Finset.mem_filter.mp hmem).2.2
      · exact (N.isDeltaNet i).2.1 z hz'
    · exact (N.isDeltaNet i).2.1 z hz
  have hsep : ∀ u ∈ newLevel i.succ, ∀ v ∈ newLevel i.succ,
      u ≠ v → (2 : ℝ) ^ (i.1 + 1) < dist u v := by
    intro u hu v hv hne
    dsimp [newLevel] at hu hv
    split_ifs at hu hv with h1
    · have hnot : i.succ ∉ covSet := by
        intro hmem
        have hne' : covSet.Nonempty := ⟨i.succ, hmem⟩
        have hle : (covSet.min' hne').1 ≤ i.succ.1 := Finset.min'_le covSet i.succ hmem
        have hi₀_eq : i₀ = (covSet.min' hne').1 := by simp [i₀, hne']
        have hsucc_val : i.succ.1 = i.1 + 1 := rfl
        omega
      have hfar : ∀ y ∈ N.level i.succ, (2 : ℝ) ^ (i.1 + 1) < dist x y := by
        intro y hy
        by_contra hle
        push Not at hle
        exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, ⟨y, hy, hle⟩⟩)
      rcases Finset.mem_insert.mp hu with rfl | hu' <;>
        rcases Finset.mem_insert.mp hv with rfl | hv'
      · exact (hne rfl).elim
      · exact hfar v hv'
      · rw [dist_comm]; exact hfar u hu'
      · exact (N.isDeltaNet i).2.2 u hu' v hv' hne
    · exact (N.isDeltaNet i).2.2 u hu v hv hne
  exact ⟨hsub, hcov, hsep⟩

/-- **Explicit dynamic insertion** (`fig:sparse-insert`, Lemma 2.3). -/
noncomputable def insertPoint [DecidableEq X] (ds : NetTreeDS X k c) (x : X) :
    NetTreeDS X k c × ℕ :=
  let q := ds.topDownBallQuery x (max c 2)
  let newDS := ofHierarchy (insertHierarchy ds.hier x) c
  let updateCost := ∑ i : Fin (k + 1), ((q.1 i).card + 1)
  (newDS, q.2 + updateCost)

theorem insertPoint_valid [DecidableEq X] {ds : NetTreeDS X k c} {x : X}
    (hbnd : IsBoundedPointSet (insert x ds.hier.points) 1 ((2 : ℝ) ^ k)) :
    (ds.insertPoint x).1.Valid :=
  valid_ofHierarchy hbnd

theorem insertPoint_points [DecidableEq X] {ds : NetTreeDS X k c} {x : X} :
    (ds.insertPoint x).1.hier.points = insert x ds.hier.points := by
  simp [insertPoint, ofHierarchy, insertHierarchy]

private theorem insertHierarchy_level_cases [DecidableEq X] (N : NetHierarchy X k) (x : X)
    (i : Fin (k + 1)) :
    (insertHierarchy N x).level i = insert x (N.level i) ∨
      (insertHierarchy N x).level i = N.level i := by
  dsimp [insertHierarchy]
  split_ifs <;> simp

/-- **Lemma 2.4 (`lem:net-delete-local`, insertion half)**: every point in `N_i ∆ N_i^old`
after inserting `x` satisfies `dist y x ≤ 2^i` (in fact `y = x`). -/
theorem insertPoint_local [DecidableEq X] {ds : NetTreeDS X k c} {x : X}
    (i : Fin (k + 1)) {y : X}
    (hy : y ∈ symmDiff ((ds.insertPoint x).1.hier.level i) (ds.hier.level i)) :
    dist y x ≤ (2 : ℝ) ^ i.1 := by
  have hy_eq : y = x := by
    change y ∈ symmDiff ((insertHierarchy ds.hier x).level i) (ds.hier.level i) at hy
    rcases insertHierarchy_level_cases ds.hier x i with h | h <;> rw [h] at hy
    · rw [Finset.mem_symmDiff] at hy
      rcases hy with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact (Finset.mem_insert.mp h1).resolve_right h2
      · exact (h2 (Finset.mem_insert_of_mem h1)).elim
    · simp at hy
  subst hy_eq
  rw [dist_self]
  positivity

/-- After insertion, `N_i^old ⊆ N_i` at every scale `i`. -/
theorem insertPoint_level_subset [DecidableEq X] {ds : NetTreeDS X k c} {x : X}
    (i : Fin (k + 1)) :
    ds.hier.level i ⊆ (ds.insertPoint x).1.hier.level i := by
  change ds.hier.level i ⊆ (insertHierarchy ds.hier x).level i
  rcases insertHierarchy_level_cases ds.hier x i with h | h <;> rw [h]
  exact Finset.subset_insert _ _

theorem insertPoint_cost [DecidableEq X] {d : ℕ} (hd : HasDoublingDim X d)
    {ds : NetTreeDS X k c} (hval : ds.Valid) (x : X) :
    ((ds.insertPoint x).2 : ℝ) ≤
      2 * ((k + 1 : ℕ) : ℝ) * ((128 * max c 2) ^ d + 1) := by
  unfold insertPoint
  dsimp only
  have hr2 : (2 : ℝ) ≤ max c 2 := le_max_right c 2
  have hq := topDownBallQuery_cost hd hval x hr2
  have hupd : ((∑ i : Fin (k + 1), (((ds.topDownBallQuery x (max c 2)).1 i).card + 1) : ℕ) : ℝ) ≤
      ((k + 1 : ℕ) : ℝ) * ((128 * max c 2) ^ d + 1) := by
    rw [Nat.cast_sum]
    calc
      ∑ i : Fin (k + 1), ((((ds.topDownBallQuery x (max c 2)).1 i).card + 1 : ℕ) : ℝ)
          ≤ ∑ _i : Fin (k + 1), ((128 * max c 2) ^ d + 1) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        push_cast
        have hcard := topDownBallQueryAux_card_le hd hval x hr2 (k - i.1) (Nat.sub_le k i.1)
        have hle : (8 * max c 2) ^ d ≤ (128 * max c 2) ^ d :=
          pow_le_pow_left₀ (by positivity) (by linarith) d
        have hsub : ((ds.topDownBallQuery x (max c 2)).1 i).card =
            (ds.topDownBallQueryAux x (max c 2) (k - i.1) (Nat.sub_le k i.1)).1.card := rfl
        rw [hsub]
        linarith
      _ = ((k + 1 : ℕ) : ℝ) * ((128 * max c 2) ^ d + 1) := by
        simp [Finset.sum_const]
        ring
  rw [Nat.cast_add]
  linarith

/-- Greedy net repair for a single level (`fig:sparse-delete`, line 262). -/
noncomputable def greedyRepairList [DecidableEq X] (Δ : ℝ) : List X → Finset X → Finset X
  | [], S => S
  | y :: ys, S => by
    classical
    exact greedyRepairList Δ ys (if ∀ z ∈ S, Δ < dist y z then insert y S else S)

private theorem greedyRepairList_subset_union [DecidableEq X] (Δ : ℝ) (L : List X) (S : Finset X) :
    ∀ y ∈ greedyRepairList Δ L S, y ∈ S ∨ y ∈ L := by
  induction L generalizing S with
  | nil => intro y hy; exact Or.inl hy
  | cons a ys ih =>
    classical
    intro y hy
    rcases ih _ y hy with hS' | hys
    · split_ifs at hS' with hfar
      · rcases Finset.mem_insert.mp hS' with rfl | hS
        · exact Or.inr List.mem_cons_self
        · exact Or.inl hS
      · exact Or.inl hS'
    · exact Or.inr (List.mem_cons_of_mem a hys)

private theorem subset_greedyRepairList [DecidableEq X] (Δ : ℝ) (L : List X) (S : Finset X) :
    S ⊆ greedyRepairList Δ L S := by
  induction L generalizing S with
  | nil => exact Finset.Subset.rfl
  | cons a ys ih =>
    classical
    unfold greedyRepairList
    split_ifs
    · exact (Finset.subset_insert a S).trans (ih _)
    · exact ih S

private theorem greedyRepairList_sep [DecidableEq X] (Δ : ℝ) (L : List X) (S : Finset X)
    (hS : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → Δ < dist u v) :
    ∀ u ∈ greedyRepairList Δ L S, ∀ v ∈ greedyRepairList Δ L S, u ≠ v → Δ < dist u v := by
  induction L generalizing S with
  | nil => exact hS
  | cons a ys ih =>
    classical
    unfold greedyRepairList
    refine ih _ ?_
    split_ifs with hfar
    · intro u hu v hv hne
      rcases Finset.mem_insert.mp hu with rfl | hu' <;>
        rcases Finset.mem_insert.mp hv with rfl | hv'
      · exact (hne rfl).elim
      · exact hfar v hv'
      · rw [dist_comm]; exact hfar u hu'
      · exact hS u hu' v hv' hne
    · exact hS

private theorem greedyRepairList_cov [DecidableEq X] {Δ : ℝ} (hΔ : 0 ≤ Δ)
    (L : List X) (S : Finset X) :
    ∀ b ∈ L, ∃ z ∈ greedyRepairList Δ L S, dist b z ≤ Δ := by
  induction L generalizing S with
  | nil => intro _ h; cases h
  | cons a ys ih =>
    classical
    intro b hb
    unfold greedyRepairList
    rcases List.mem_cons.mp hb with rfl | hbys
    · by_cases hfar : ∀ z ∈ S, Δ < dist b z
      · refine ⟨b, subset_greedyRepairList Δ ys _ ?_, by simpa using hΔ⟩
        split_ifs
        exact Finset.mem_insert_self _ _
      · push Not at hfar
        obtain ⟨z, hzS, haz⟩ := hfar
        refine ⟨z, subset_greedyRepairList Δ ys _ ?_, haz⟩
        split_ifs
        · exact Finset.mem_insert_of_mem hzS
        · exact hzS
    · exact ih _ b hbys

private theorem greedyRepairList_added_far [DecidableEq X] (Δ : ℝ) (L : List X) (S : Finset X) :
    ∀ y ∈ greedyRepairList Δ L S, y ∉ S → ∀ z ∈ S, Δ < dist y z := by
  induction L generalizing S with
  | nil => intro y hy hnot; exact (hnot hy).elim
  | cons a ys ih =>
    classical
    intro y hy hyS z hzS
    unfold greedyRepairList at hy
    split_ifs at hy with hfar
    · by_cases hy' : y ∈ insert a S
      · rcases Finset.mem_insert.mp hy' with rfl | h
        · exact hfar z hzS
        · exact (hyS h).elim
      · exact ih _ y hy hy' z (Finset.mem_insert_of_mem hzS)
    · exact ih S y hy hyS z hzS

/-- Bottom-up net-hierarchy deletion (`fig:sparse-delete`, Section 2.1). -/
private noncomputable def deleteLevels [DecidableEq X] (N : NetHierarchy X k) (x : X) :
    (i : ℕ) → (hi : i ≤ k) → Finset X
  | 0, _ => N.points.erase x
  | i + 1, hi =>
    let prev := deleteLevels N x i (by omega)
    let base := (N.level ⟨i + 1, Nat.lt_succ_of_le hi⟩).erase x
    greedyRepairList ((2 : ℝ) ^ (i + 1)) prev.toList base

private theorem deleteLevels_props [DecidableEq X] (N : NetHierarchy X k) (x : X) :
    ∀ (i : ℕ) (hi : i ≤ k),
      ((N.level ⟨i, Nat.lt_succ_of_le hi⟩).erase x ⊆ deleteLevels N x i hi) ∧
      (∀ y ∈ deleteLevels N x i hi, y ∉ N.level ⟨i, Nat.lt_succ_of_le hi⟩ →
        dist y x ≤ (2 : ℝ) ^ i) ∧
      (∀ (hpos : 0 < i),
        IsDeltaNet (deleteLevels N x (i - 1) (by omega)) (deleteLevels N x i hi) ((2 : ℝ) ^ i))
  | 0, _ => by
    refine ⟨by simp [deleteLevels, N.level_zero], ?_, fun h ↦ (Nat.not_lt_zero 0 h).elim⟩
    intro y hy hnot
    simp only [deleteLevels, Finset.mem_erase] at hy
    have : y ∈ N.level 0 := by rw [N.level_zero]; exact hy.2
    exact (hnot this).elim
  | i + 1, hi => by
    obtain ⟨ih_sub, ih_loc, _⟩ := deleteLevels_props N x i (by omega)
    let prev := deleteLevels N x i (by omega)
    let base := (N.level ⟨i + 1, Nat.lt_succ_of_le hi⟩).erase x
    have hbase_sub : base ⊆ prev := by
      have h1 : base ⊆ (N.level ⟨i, by omega⟩).erase x :=
        Finset.erase_subset_erase x (N.isDeltaNet ⟨i, by omega⟩).1
      exact h1.trans ih_sub
    have hsub_base : base ⊆ deleteLevels N x (i + 1) hi :=
      subset_greedyRepairList _ _ _
    have hsub_prev : deleteLevels N x (i + 1) hi ⊆ prev := by
      intro y hy
      rcases greedyRepairList_subset_union _ _ _ y hy with hb | hl
      · exact hbase_sub hb
      · exact Finset.mem_toList.mp hl
    have hbase_sep : ∀ u ∈ base, ∀ v ∈ base, u ≠ v → (2 : ℝ) ^ (i + 1) < dist u v := by
      intro u hu v hv hne
      exact (N.isDeltaNet ⟨i, by omega⟩).2.2 u (Finset.mem_of_mem_erase hu)
        v (Finset.mem_of_mem_erase hv) hne
    have hsep : ∀ u ∈ deleteLevels N x (i + 1) hi, ∀ v ∈ deleteLevels N x (i + 1) hi,
        u ≠ v → (2 : ℝ) ^ (i + 1) < dist u v :=
      greedyRepairList_sep _ _ _ hbase_sep
    have hcov : ∀ z ∈ prev, ∃ y ∈ deleteLevels N x (i + 1) hi, dist z y ≤ (2 : ℝ) ^ (i + 1) :=
      fun z hz ↦ greedyRepairList_cov (by positivity) prev.toList base z (Finset.mem_toList.mpr hz)
    have hloc : ∀ y ∈ deleteLevels N x (i + 1) hi,
        y ∉ N.level ⟨i + 1, Nat.lt_succ_of_le hi⟩ → dist y x ≤ (2 : ℝ) ^ (i + 1) := by
      intro y hy hnot
      have hy_not_base : y ∉ base := fun hb ↦ hnot (Finset.mem_of_mem_erase hb)
      have hfar : ∀ z ∈ base, (2 : ℝ) ^ (i + 1) < dist y z :=
        greedyRepairList_added_far _ _ _ y hy hy_not_base
      have hy_prev : y ∈ prev := hsub_prev hy
      by_cases hy_old : y ∈ N.level ⟨i, by omega⟩
      · obtain ⟨z, hz, hyz⟩ := (N.isDeltaNet ⟨i, by omega⟩).2.1 y hy_old
        by_cases hzx : z = x
        · subst hzx; exact hyz
        · have hz_base : z ∈ base := Finset.mem_erase.mpr ⟨hzx, hz⟩
          linarith [hfar z hz_base]
      · have h1 := ih_loc y hy_prev hy_old
        have hpow : (2 : ℝ) ^ i ≤ (2 : ℝ) ^ (i + 1) :=
          pow_le_pow_right₀ (by norm_num) (Nat.le_succ i)
        linarith
    refine ⟨hsub_base, hloc, fun _ ↦ ⟨hsub_prev, hcov, hsep⟩⟩

/-- Net hierarchy produced by deleting `x` via `fig:sparse-delete`. -/
noncomputable def deleteHierarchy [DecidableEq X] (N : NetHierarchy X k) (x : X) :
    NetHierarchy X k where
  points := N.points.erase x
  level := fun i ↦ deleteLevels N x i.1 (Nat.lt_succ_iff.mp i.2)
  level_zero := rfl
  isDeltaNet := fun i ↦ (deleteLevels_props N x (i.1 + 1) (by omega)).2.2 (Nat.succ_pos _)

/-- **Explicit dynamic deletion** (`fig:sparse-delete`, Lemma 2.3). -/
noncomputable def deletePoint [DecidableEq X] (ds : NetTreeDS X k c) (x : X) :
    NetTreeDS X k c × ℕ :=
  let r := max c 2 + 4
  let q := ds.topDownBallQuery x r
  let newDS := ofHierarchy (deleteHierarchy ds.hier x) c
  let updateCost := ∑ i : Fin (k + 1), ((q.1 i).card * (q.1 i).card + 1)
  (newDS, q.2 + updateCost)

theorem deletePoint_valid [DecidableEq X] {ds : NetTreeDS X k c} (hval : ds.Valid) (x : X) :
    (ds.deletePoint x).1.Valid := by
  refine valid_ofHierarchy ⟨fun u hu v hv hne ↦ ?_, fun u hu v hv ↦ ?_⟩
  · exact hval.1.1 u (Finset.mem_of_mem_erase hu) v (Finset.mem_of_mem_erase hv) hne
  · exact hval.1.2 u (Finset.mem_of_mem_erase hu) v (Finset.mem_of_mem_erase hv)

theorem deletePoint_points [DecidableEq X] {ds : NetTreeDS X k c} (x : X) :
    (ds.deletePoint x).1.hier.points = ds.hier.points.erase x := by
  simp [deletePoint, ofHierarchy, deleteHierarchy]

/-- After deleting `x`, every point `y ≠ x` in `N_i^old` remains in `N_i`. -/
theorem deletePoint_erase_subset [DecidableEq X] {ds : NetTreeDS X k c} (x : X)
    (i : Fin (k + 1)) :
    (ds.hier.level i).erase x ⊆ (ds.deletePoint x).1.hier.level i :=
  (deleteLevels_props ds.hier x i.1 (Nat.lt_succ_iff.mp i.2)).1

/-- **Lemma 2.4 (`lem:net-delete-local`, deletion half)**: every point `y` in the symmetric
difference `N_i ∆ N_i^old` after deleting `x` satisfies `dist y x ≤ 2^i`. -/
theorem deletePoint_local [DecidableEq X] {ds : NetTreeDS X k c} (x : X) (i : Fin (k + 1))
    {y : X} (hy : y ∈ symmDiff ((ds.deletePoint x).1.hier.level i) (ds.hier.level i)) :
    dist y x ≤ (2 : ℝ) ^ i.1 := by
  rw [Finset.mem_symmDiff] at hy
  rcases hy with ⟨hnew, hold⟩ | ⟨hold, hnew⟩
  · exact (deleteLevels_props ds.hier x i.1 (Nat.lt_succ_iff.mp i.2)).2.1 y hnew hold
  · by_cases hyx : y = x
    · subst hyx; rw [dist_self]; positivity
    · exact (hnew (deletePoint_erase_subset x i (Finset.mem_erase.mpr ⟨hyx, hold⟩))).elim

theorem deletePoint_cost [DecidableEq X] {d : ℕ} (hd : HasDoublingDim X d)
    {ds : NetTreeDS X k c} (hval : ds.Valid) (x : X) :
    ((ds.deletePoint x).2 : ℝ) ≤
      2 * ((k + 1 : ℕ) : ℝ) * ((128 * (max c 2 + 4)) ^ (2 * d) + 1) := by
  unfold deletePoint
  dsimp only
  set r : ℝ := max c 2 + 4
  have hr2 : 2 ≤ r := by dsimp [r]; linarith [le_max_right c 2]
  have h128 : 1 ≤ 128 * r := by linarith
  have hq := topDownBallQuery_cost hd hval x hr2
  have hq_le : ((ds.topDownBallQuery x r).2 : ℝ) ≤
      ((k + 1 : ℕ) : ℝ) * ((128 * r) ^ (2 * d) + 1) := by
    refine hq.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have hpow_le : (128 * r) ^ d ≤ (128 * r) ^ (2 * d) :=
      pow_le_pow_right₀ h128 (by omega : d ≤ 2 * d)
    linarith
  have hupd :
      ((∑ i : Fin (k + 1),
          (((ds.topDownBallQuery x r).1 i).card * ((ds.topDownBallQuery x r).1 i).card + 1) : ℕ) :
        ℝ) ≤ ((k + 1 : ℕ) : ℝ) * ((128 * r) ^ (2 * d) + 1) := by
    rw [Nat.cast_sum]
    calc
      ∑ i : Fin (k + 1),
          ((((ds.topDownBallQuery x r).1 i).card * ((ds.topDownBallQuery x r).1 i).card + 1 : ℕ) :
            ℝ)
          ≤ ∑ _i : Fin (k + 1), ((128 * r) ^ (2 * d) + 1) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        push_cast
        have hcard_raw := topDownBallQueryAux_card_le hd hval x hr2 (k - i.1) (Nat.sub_le k i.1)
        have hle : (8 * r) ^ d ≤ (128 * r) ^ d :=
          pow_le_pow_left₀ (by positivity) (by linarith) d
        have hcard : (((ds.topDownBallQuery x r).1 i).card : ℝ) ≤ (128 * r) ^ d :=
          hcard_raw.trans hle
        have hsq : (((ds.topDownBallQuery x r).1 i).card : ℝ) *
            (((ds.topDownBallQuery x r).1 i).card : ℝ) ≤ (128 * r) ^ (2 * d) := by
          have hpow : (128 * r) ^ d * (128 * r) ^ d = (128 * r) ^ (2 * d) := by
            rw [← pow_add, two_mul]
          rw [← hpow]
          exact mul_le_mul hcard hcard (by positivity) (by positivity)
        linarith
      _ = ((k + 1 : ℕ) : ℝ) * ((128 * r) ^ (2 * d) + 1) := by
        simp [Finset.sum_const]
        ring
  rw [Nat.cast_add]
  linarith

end NetTreeDS

/-! ### Explicit Statements for Lemma 2.3, Claim 2.5, and Corollary 2.6 -/

/-- **Lemma 2.3 (`lem:deformable`, [GGN04, Theorem 4.2])**: `NetTreeDS` dynamically maintains a
net hierarchy `(N_0, ..., N_k)` and its `ε`-net-tree spanner (and simultaneously any second
`ε₂`-net-tree spanner on the same hierarchy when `c ≥ max c_{ε₁} c_{ε₂}`), with insertion and
deletion running in `O((k + 1) · (128 · (max c 2 + 4))^{2d})` steps (`ε^{-O(d)} log Φ`). -/
theorem lemma_deformable [DecidableEq X] {d k : ℕ} (hd : HasDoublingDim X d)
    {ε : ℝ} (hε : 0 < ε) (ds : NetTreeDS X k (netSpannerConst ε)) (hval : ds.Valid) (x : X) :
    (IsBoundedPointSet (insert x ds.hier.points) 1 ((2 : ℝ) ^ k) →
      (ds.insertPoint x).1.Valid ∧
        IsMetricSpanner (insert x ds.hier.points) (1 + ε)
          (netTreeSpanner (ds.insertPoint x).1.hier ε) ∧
        ((ds.insertPoint x).2 : ℝ) ≤
          2 * ((k + 1 : ℕ) : ℝ) * ((128 * max (netSpannerConst ε) 2) ^ d + 1)) ∧
    ((ds.deletePoint x).1.Valid ∧
      IsMetricSpanner (ds.hier.points.erase x) (1 + ε)
        (netTreeSpanner (ds.deletePoint x).1.hier ε) ∧
      ((ds.deletePoint x).2 : ℝ) ≤
        2 * ((k + 1 : ℕ) : ℝ) * ((128 * (max (netSpannerConst ε) 2 + 4)) ^ (2 * d) + 1)) := by
  refine ⟨fun hbnd ↦ ?_, ?_⟩
  · have hvalid := ds.insertPoint_valid hbnd
    refine ⟨hvalid, ?_, ds.insertPoint_cost hd hval x⟩
    have hsp := netTreeSpanner_isMetricSpanner (ds.insertPoint x).1.hier hε hvalid.1
    rwa [ds.insertPoint_points] at hsp
  · have hvalid := ds.deletePoint_valid hval x
    refine ⟨hvalid, ?_, ds.deletePoint_cost hd hval x⟩
    have hsp := netTreeSpanner_isMetricSpanner (ds.deletePoint x).1.hier hε hvalid.1
    rwa [ds.deletePoint_points] at hsp

/-- **Claim 2.5 (`clm:fast-ball`)**: given a valid `NetTreeDS` maintaining radius `2 · c_ε`
neighbor lists, a scale `i`, and a witness `p ∈ N_i ∩ B(x, c_ε · 2^i)`, `witnessBallQuery`
returns `N_i ∩ B(x, c_ε · 2^i)` in at most `(16 · c_ε)^d + 1` steps (`ε^{-O(d)}`). -/
theorem claim_fast_ball {d k : ℕ} (hd : HasDoublingDim X d) {ε : ℝ} (hε : 0 < ε)
    {ds : NetTreeDS X k (2 * netSpannerConst ε)} (hval : ds.Valid)
    (i : Fin (k + 1)) {x p : X} (hp : p ∈ ds.hier.level i)
    (hpx : dist p x ≤ netSpannerConst ε * (2 : ℝ) ^ i.1) :
    (∀ y : X, y ∈ (ds.witnessBallQuery i x p (netSpannerConst ε)).1 ↔
      y ∈ ds.hier.level i ∧ dist y x ≤ netSpannerConst ε * (2 : ℝ) ^ i.1) ∧
    ((ds.witnessBallQuery i x p (netSpannerConst ε)).2 : ℝ) ≤
      (16 * netSpannerConst ε) ^ d + 1 := by
  refine ⟨ds.witnessBallQuery_correct hval i hp le_rfl hpx, ?_⟩
  have h1 : 1 ≤ 2 * netSpannerConst ε := by linarith [four_lt_netSpannerConst hε]
  have hcost := ds.witnessBallQuery_cost hd hval h1 i x hp (netSpannerConst ε)
  have heq : 8 * (2 * netSpannerConst ε) = 16 * netSpannerConst ε := by ring
  rwa [heq] at hcost

/-- **Corollary 2.6 (`cor:expanded-fast-ball`)**: maintaining the `NetTreeDS` with parameter
`ε / 20` allows finding `N_i ∩ B(x, 10 · c_ε · 2^i)` from a witness `p ∈ N_i ∩ B(x, 10 · c_ε · 2^i)`
in `ε^{-O(d)}` steps. -/
theorem corollary_expanded_fast_ball {d k : ℕ} (hd : HasDoublingDim X d)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    {ds : NetTreeDS X k (2 * netSpannerConst (ε / 20))} (hval : ds.Valid)
    (i : Fin (k + 1)) {x p : X} (hp : p ∈ ds.hier.level i)
    (hpx : dist p x ≤ (10 * netSpannerConst ε) * (2 : ℝ) ^ i.1) :
    (∀ y : X, y ∈ (ds.witnessBallQuery i x p (10 * netSpannerConst ε)).1 ↔
      y ∈ ds.hier.level i ∧ dist y x ≤ (10 * netSpannerConst ε) * (2 : ℝ) ^ i.1) ∧
    ((ds.witnessBallQuery i x p (10 * netSpannerConst ε)).2 : ℝ) ≤
      (16 * netSpannerConst (ε / 20)) ^ d + 1 := by
  have hmul : 2 * (10 * netSpannerConst ε) ≤ 2 * netSpannerConst (ε / 20) := by
    unfold netSpannerConst
    have hinv : (1 : ℝ) ≤ 1 / ε := (one_le_div hε).mpr hε1
    have h160 : (160 : ℝ) ≤ 160 / ε := by
      have h1 := mul_le_mul_of_nonneg_left hinv (by norm_num : (0 : ℝ) ≤ 160)
      have h2 : 160 * (1 / ε) = 160 / ε := by ring
      linarith
    have hL : 2 * (10 * (4 + 16 / ε)) = 80 + 2 * (160 / ε) := by ring
    have hR : 2 * (4 + 16 / (ε / 20)) = 8 + 4 * (160 / ε) := by ring
    linarith
  refine ⟨ds.witnessBallQuery_correct hval i hp hmul hpx, ?_⟩
  have h1 : 1 ≤ 2 * netSpannerConst (ε / 20) := by
    linarith [four_lt_netSpannerConst (by positivity : 0 < ε / 20)]
  have hcost := ds.witnessBallQuery_cost hd hval h1 i x hp (10 * netSpannerConst ε)
  have heq : 8 * (2 * netSpannerConst (ε / 20)) = 16 * netSpannerConst (ε / 20) := by ring
  rwa [heq] at hcost

end NetTreeDSSection

end Papers.arxiv_2603_23490
