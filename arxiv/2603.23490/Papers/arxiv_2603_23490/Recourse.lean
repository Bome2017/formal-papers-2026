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

public import Papers.arxiv_2603_23490.DelayedGreedy

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Light Spanner with Worst-Case Recourse Bounds (Section 3)

This module formalizes Section 3 of Sujoy Bhore, Jonathan Conroy, and Arnold Filtser,
*Dynamic Light Spanners in Doubling Metrics* (`arXiv:2603.23490`):

* `deleteIncident`, `updateScaleEdges`, `LocalDiffAt`: generic scale-by-scale recomputation
  primitives and locality predicates reused in both Section 3 and Section 4.
* `netTreeSpanner_diff_local` and `geoDist_edgesBelowScale_unchanged`: unified geometric
  locality theorems covering both `S` and `S_small` under both insertion and deletion.
* `RecourseDS`, `RecourseDS.insert` (`fig:insert-recourse`), `RecourseDS.delete`
  (`fig:delete-recourse`).
* **Lemma 3.1 (`lem:insert-invariants`)**: `RecourseDS.insert_valid`.
* **Lemma 3.2 (`lem:delete-invariants`)**: `RecourseDS.delete_valid`.
* **Lemma 3.3 (`lem:dist-unchanged`)**: `lemma_dist_unchanged_insert` and
  `lemma_dist_unchanged_delete`.
* Worst-case recourse bounds `RecourseDS.insert_recourse_le` and `RecourseDS.delete_recourse_le`
  (`ε^{-O(d)} · (k + 1)`).
-/

public section

open scoped BigOperators ENNReal

namespace Papers.arxiv_2603_23490

section LocalityPrimitives

variable {X : Type*} [MetricSpace X]

/-- Remove all edges incident to `x` from a simple graph `L`. -/
@[expose] def deleteIncident (L : SimpleGraph X) (x : X) : SimpleGraph X where
  Adj u v := L.Adj u v ∧ u ≠ x ∧ v ≠ x
  symm := ⟨fun _ _ ⟨h1, h2, h3⟩ ↦ ⟨h1.symm, h3, h2⟩⟩
  loopless := ⟨fun _ ⟨h1, _⟩ ↦ h1.ne rfl⟩

omit [MetricSpace X] in
theorem deleteIncident_adj_iff (L : SimpleGraph X) (x u v : X) :
    (deleteIncident L x).Adj u v ↔ L.Adj u v ∧ u ≠ x ∧ v ≠ x :=
  Iff.rfl

/-- Single scale-`i` update step: for every scale-`i` edge `(u, v)` of `S` with both endpoints
in `B(x, 4 · 2^i)`, include `(u, v)` iff `est u v > (1 + ε) · dist u v`, leaving all other
edges unchanged (`fig:insert-recourse` / `fig:recompute-fast`). -/
noncomputable def updateScaleEdges (S L : SimpleGraph X) (x : X) (i : ℕ) (ε : ℝ)
    (est : X → X → ℝ≥0∞) (hest : ∀ u v, est u v = est v u) : SimpleGraph X where
  Adj u v :=
    ((S.Adj u v ∧ edgeScale u v = i ∧ dist u x ≤ 4 * (2 : ℝ) ^ i ∧ dist v x ≤ 4 * (2 : ℝ) ^ i) ∧
      ENNReal.ofReal ((1 + ε) * dist u v) < est u v) ∨
    (¬ (S.Adj u v ∧ edgeScale u v = i ∧ dist u x ≤ 4 * (2 : ℝ) ^ i ∧ dist v x ≤ 4 * (2 : ℝ) ^ i) ∧
      L.Adj u v)
  symm := ⟨fun u v h ↦ by
    have hcond : (S.Adj u v ∧ edgeScale u v = i ∧ dist u x ≤ 4 * (2 : ℝ) ^ i ∧
        dist v x ≤ 4 * (2 : ℝ) ^ i) ↔
      (S.Adj v u ∧ edgeScale v u = i ∧ dist v x ≤ 4 * (2 : ℝ) ^ i ∧
        dist u x ≤ 4 * (2 : ℝ) ^ i) := by
      rw [S.adj_comm, edgeScale_comm]; tauto
    rcases h with ⟨hc, hgt⟩ | ⟨hnc, hL⟩
    · left
      refine ⟨hcond.mp hc, ?_⟩
      rwa [dist_comm v u, hest v u]
    · right
      exact ⟨fun h' ↦ hnc (hcond.mpr h'), hL.symm⟩⟩
  loopless := ⟨fun u h ↦ by
    rcases h with ⟨hc, _⟩ | ⟨_, hL⟩
    · exact hc.1.ne rfl
    · exact hL.ne rfl⟩

theorem updateScaleEdges_adj_iff (S L : SimpleGraph X) (x : X) (i : ℕ) (ε : ℝ)
    (est : X → X → ℝ≥0∞) (hest : ∀ u v, est u v = est v u) (u v : X)
    [Decidable (S.Adj u v ∧ edgeScale u v = i ∧
      dist u x ≤ 4 * (2 : ℝ) ^ i ∧ dist v x ≤ 4 * (2 : ℝ) ^ i)] :
    (updateScaleEdges S L x i ε est hest).Adj u v ↔
      if S.Adj u v ∧ edgeScale u v = i ∧ dist u x ≤ 4 * (2 : ℝ) ^ i ∧ dist v x ≤ 4 * (2 : ℝ) ^ i
      then ENNReal.ofReal ((1 + ε) * dist u v) < est u v
      else L.Adj u v := by
  by_cases hc : S.Adj u v ∧ edgeScale u v = i ∧
      dist u x ≤ 4 * (2 : ℝ) ^ i ∧ dist v x ≤ 4 * (2 : ℝ) ^ i
  · simp only [updateScaleEdges, hc, true_and, not_true_eq_false, false_and, or_false, ↓reduceIte]
  · simp only [updateScaleEdges, hc, false_and, not_false_eq_true, true_and, false_or, ↓reduceIte]

theorem updateScaleEdges_le {S L : SimpleGraph X} (hLS : L ≤ S) (x : X) (i : ℕ) (ε : ℝ)
    (est : X → X → ℝ≥0∞) (hest : ∀ u v, est u v = est v u) :
    updateScaleEdges S L x i ε est hest ≤ S := by
  classical
  intro u v huv
  rw [updateScaleEdges_adj_iff] at huv
  split_ifs at huv with hc
  · exact hc.1
  · exact hLS huv

theorem edgesBelowScale_updateScaleEdges_eq (S L : SimpleGraph X) (x : X) (i j : ℕ) (hji : j ≤ i)
    (ε : ℝ) (est : X → X → ℝ≥0∞) (hest : ∀ u v, est u v = est v u) :
    edgesBelowScale (updateScaleEdges S L x i ε est hest) j = edgesBelowScale L j := by
  classical
  ext u v
  simp only [edgesBelowScale_adj_iff, updateScaleEdges_adj_iff]
  constructor
  · rintro ⟨h1, hsc⟩
    have hne : edgeScale u v ≠ i := by omega
    simp only [hne, false_and, and_false, ↓reduceIte] at h1
    exact ⟨h1, hsc⟩
  · rintro ⟨h1, hsc⟩
    have hne : edgeScale u v ≠ i := by omega
    refine ⟨?_, hsc⟩
    simp only [hne, false_and, and_false, ↓reduceIte]
    exact h1

/-- Locality predicate: two graphs `L₁` and `L₂` differ only on edges whose endpoints both lie
in `B(x, 4 · 2^{edgeScale})` or that are incident to `x`. -/
@[expose] def LocalDiffAt (L₁ L₂ : SimpleGraph X) (x : X) : Prop :=
  ∀ ⦃a b : X⦄, ¬ (L₁.Adj a b ↔ L₂.Adj a b) →
    (dist a x ≤ 4 * (2 : ℝ) ^ edgeScale a b ∧ dist b x ≤ 4 * (2 : ℝ) ^ edgeScale a b) ∨
      a = x ∨ b = x

theorem localDiffAt_refl (L : SimpleGraph X) (x : X) : LocalDiffAt L L x :=
  fun _ _ h ↦ (h Iff.rfl).elim

theorem localDiffAt_symm {L₁ L₂ : SimpleGraph X} {x : X} (h : LocalDiffAt L₁ L₂ x) :
    LocalDiffAt L₂ L₁ x :=
  fun _ _ hne ↦ h fun hiff ↦ hne hiff.symm

theorem localDiffAt_trans {L₁ L₂ L₃ : SimpleGraph X} {x : X}
    (h12 : LocalDiffAt L₁ L₂ x) (h23 : LocalDiffAt L₂ L₃ x) : LocalDiffAt L₁ L₃ x := by
  intro a b h13
  by_cases h1 : L₁.Adj a b ↔ L₂.Adj a b
  · exact h23 fun h2 ↦ h13 (h1.trans h2)
  · exact h12 h1

theorem localDiffAt_deleteIncident (L : SimpleGraph X) (x : X) :
    LocalDiffAt L (deleteIncident L x) x := by
  intro a b hne
  by_cases hax : a = x
  · exact Or.inr (Or.inl hax)
  · by_cases hbx : b = x
    · exact Or.inr (Or.inr hbx)
    · exfalso; apply hne
      simp [deleteIncident, hax, hbx]

theorem localDiffAt_updateScaleEdges (S L : SimpleGraph X) (x : X) (i : ℕ) (ε : ℝ)
    (est : X → X → ℝ≥0∞) (hest : ∀ u v, est u v = est v u) :
    LocalDiffAt L (updateScaleEdges S L x i ε est hest) x := by
  classical
  intro a b hne
  by_cases hc : S.Adj a b ∧ edgeScale a b = i ∧
      dist a x ≤ 4 * (2 : ℝ) ^ i ∧ dist b x ≤ 4 * (2 : ℝ) ^ i
  · left
    rw [hc.2.1]; exact ⟨hc.2.2.1, hc.2.2.2⟩
  · exfalso; apply hne
    rw [updateScaleEdges_adj_iff]
    simp only [hc, ↓reduceIte]

/-- **Net-tree spanner diff locality**: whenever every newly added net point `y ∈ N_new.level r \
N_old.level r` satisfies `dist y x ≤ 2^r` (Lemma 2.4 for both insert and delete), every new edge
`(u, v) ∈ S_new \ S_old` of `netTreeSpanner` (for any `ε > 0`) has both endpoints inside
`B(x, 4 · 2^{edgeScale u v})`. -/
theorem netTreeSpanner_diff_local {k : ℕ} {N_old N_new : NetHierarchy X k} {x : X} {ε : ℝ}
    (hε : 0 < ε) (hbnd : IsBoundedPointSet N_new.points 1 ((2 : ℝ) ^ k))
    (hloc : ∀ (r : Fin (k + 1)) (y : X), y ∈ N_new.level r → y ∉ N_old.level r →
      dist y x ≤ (2 : ℝ) ^ r.1)
    {u v : X} (hnew : (netTreeSpanner N_new ε).Adj u v)
    (hold : ¬ (netTreeSpanner N_old ε).Adj u v) :
    dist u x ≤ 4 * (2 : ℝ) ^ edgeScale u v ∧ dist v x ≤ 4 * (2 : ℝ) ^ edgeScale u v := by
  obtain ⟨hne, r, hu_r, hv_r, hdist_r⟩ := hnew
  have hu_pts : u ∈ N_new.points := N_new.level_subset_points r hu_r
  have hv_pts : v ∈ N_new.points := N_new.level_subset_points r hv_r
  have hsc_le_k : edgeScale u v ≤ k := edgeScale_le_iff.mpr (hbnd.2 u hu_pts v hv_pts)
  let sFin : Fin (k + 1) := ⟨edgeScale u v, Nat.lt_succ_of_le hsc_le_k⟩
  let r₀ : Fin (k + 1) := min r sFin
  have hr₀_le_r : r₀ ≤ r := min_le_left _ _
  have hr₀_le_s : r₀.1 ≤ edgeScale u v := min_le_right _ _
  have hu_r₀ : u ∈ N_new.level r₀ := N_new.level_subset_of_le hr₀_le_r hu_r
  have hv_r₀ : v ∈ N_new.level r₀ := N_new.level_subset_of_le hr₀_le_r hv_r
  have hdist_r₀ : dist u v ≤ netSpannerConst ε * (2 : ℝ) ^ r₀.1 := by
    by_cases hle : r ≤ sFin
    · have : r₀ = r := min_eq_left hle
      rwa [this]
    · have : r₀ = sFin := min_eq_right (le_of_not_ge hle)
      rw [this]
      have h1 : dist u v ≤ (2 : ℝ) ^ edgeScale u v := dist_le_two_pow_edgeScale u v
      have hc : (1 : ℝ) ≤ netSpannerConst ε := by linarith [four_lt_netSpannerConst hε]
      have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ edgeScale u v := by positivity
      exact h1.trans (le_mul_of_one_le_left hpos hc)
  have hnot_both : ¬ (u ∈ N_old.level r₀ ∧ v ∈ N_old.level r₀) := fun ⟨huo, hvo⟩ ↦
    hold ⟨hne, r₀, huo, hvo, hdist_r₀⟩
  have hpow_le : (2 : ℝ) ^ r₀.1 ≤ (2 : ℝ) ^ edgeScale u v :=
    pow_le_pow_right₀ (by norm_num) hr₀_le_s
  have hduv : dist u v ≤ (2 : ℝ) ^ edgeScale u v := dist_le_two_pow_edgeScale u v
  have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ edgeScale u v := by positivity
  by_cases huo : u ∈ N_old.level r₀
  · have hvo : v ∉ N_old.level r₀ := fun h ↦ hnot_both ⟨huo, h⟩
    have hvx : dist v x ≤ (2 : ℝ) ^ r₀.1 := hloc r₀ v hv_r₀ hvo
    have htri := dist_triangle u v x
    constructor <;> linarith
  · have hux : dist u x ≤ (2 : ℝ) ^ r₀.1 := hloc r₀ u hu_r₀ huo
    have htri := dist_triangle v u x
    rw [dist_comm v u] at htri
    constructor <;> linarith

/-- **Unified Distance-Unchanged Theorem (core of Lemma 3.3 `lem:dist-unchanged`)**:
if `L₁` and `L₂` differ only locally around `x` (`LocalDiffAt L₁ L₂ x`), and `(u, v)` satisfies
`dist u v ≤ 2^i` with at least one endpoint outside `B(x, 4 · 2^i)`, then either
`δ_{L₁[i]}(u, v) = δ_{L₂[i]}(u, v)` or both distances strictly exceed `2 · dist u v`. -/
theorem geoDist_edgesBelowScale_unchanged {L₁ L₂ : SimpleGraph X} {P₁ P₂ : Finset X}
    (hP₁ : ∀ ⦃a b : X⦄, L₁.Adj a b → a ∈ P₁ ∧ b ∈ P₁)
    (hP₂ : ∀ ⦃a b : X⦄, L₂.Adj a b → a ∈ P₂ ∧ b ∈ P₂)
    {x : X} (hdiff : LocalDiffAt L₁ L₂ x) {i : ℕ} {u v : X}
    (hduv : dist u v ≤ (2 : ℝ) ^ i)
    (hout : 4 * (2 : ℝ) ^ i < dist u x ∨ 4 * (2 : ℝ) ^ i < dist v x) :
    geoDist (edgesBelowScale L₁ i) u v = geoDist (edgesBelowScale L₂ i) u v ∨
      (ENNReal.ofReal (2 * dist u v) < geoDist (edgesBelowScale L₁ i) u v ∧
       ENNReal.ofReal (2 * dist u v) < geoDist (edgesBelowScale L₂ i) u v) := by
  -- Helper: if `geoDist (edgesBelowScale A i) u v ≤ 2 · dist u v`, then it is `≥` the other side.
  have hle_of_short : ∀ (A B : SimpleGraph X) (PA : Finset X),
      (∀ ⦃a b : X⦄, A.Adj a b → a ∈ PA ∧ b ∈ PA) →
      LocalDiffAt A B x →
      geoDist (edgesBelowScale A i) u v ≤ ENNReal.ofReal (2 * dist u v) →
      geoDist (edgesBelowScale B i) u v ≤ geoDist (edgesBelowScale A i) u v := by
    intro A B PA hPA hAB hshort
    rcases Nat.eq_zero_or_pos i with rfl | hi_pos
    · rw [edgesBelowScale_zero, edgesBelowScale_zero]
    have hreach : (edgesBelowScale A i).Reachable u v := by
      rw [← graphDist_lt_top_iff_reachable (w := fun e ↦ ENNReal.ofReal (distWeight e))
        (fun _ _ ↦ ENNReal.ofReal_ne_top)]
      exact lt_of_le_of_lt hshort ENNReal.ofReal_lt_top
    obtain ⟨p, -, hp_eq⟩ := exists_isPath_walkWeightENN_eq_graphDist
      (G := edgesBelowScale A i) (P := PA) (fun _ _ h ↦ hPA h.1)
      (fun _ _ _ ↦ distWeight_nonneg _) hreach
    have hp_len : SimpleGraph.walkLength distWeight p ≤ 2 * dist u v := by
      have h1 := walkWeightENN_ofReal_eq (w := distWeight) (fun _ _ _ ↦ distWeight_nonneg _) p
      rw [hp_eq] at h1
      have h2 : ENNReal.ofReal (SimpleGraph.walkLength distWeight p) ≤
          ENNReal.ofReal (2 * dist u v) := h1.symm ▸ hshort
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h2
    -- Every vertex `z ∈ p.support` lies within `2 · dist u v` of both `u` and `v`.
    have hsupp_dist : ∀ {c d : X} (q : (edgesBelowScale A i).Walk c d) (z : X),
        z ∈ q.support →
        dist c z ≤ SimpleGraph.walkLength distWeight q ∧
          dist d z ≤ SimpleGraph.walkLength distWeight q := by
      intro c d q z hz
      induction q with
      | @nil c₀ =>
        have hzc : z = c₀ := by simpa using hz
        subst hzc; simp
      | @cons a b e hab rest ih =>
        rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
        rw [SimpleGraph.walkLength_cons, distWeight_mk]
        have hnn := SimpleGraph.walkLength_nonneg distWeight
          (fun _ _ _ ↦ distWeight_nonneg _) rest
        rcases hz with hza | hrest
        · subst hza
          refine ⟨by rw [dist_self]; positivity, ?_⟩
          have h1 := dist_le_walkLength_distWeight rest
          have htri := dist_triangle e b z
          rw [dist_comm e b, dist_comm b z] at htri
          linarith
        · obtain ⟨h1, h2⟩ := ih hrest
          have htri := dist_triangle a b z
          exact ⟨by linarith, by linarith [dist_nonneg (x := a) (y := b)]⟩
    -- Every edge `(a, b)` of `p` also belongs to `edgesBelowScale B i`!
    have hlift : ∀ {c d : X} (q : (edgesBelowScale A i).Walk c d),
        (∀ z ∈ q.support, dist u z ≤ 2 * (2 : ℝ) ^ i ∧ dist v z ≤ 2 * (2 : ℝ) ^ i) →
        ∃ q' : (edgesBelowScale B i).Walk c d,
          walkWeightENN (fun e ↦ ENNReal.ofReal (distWeight e)) q' =
            walkWeightENN (fun e ↦ ENNReal.ofReal (distWeight e)) q := by
      intro c d q hq
      induction q with
      | nil => exact ⟨SimpleGraph.Walk.nil, by simp⟩
      | @cons a b e hab rest ih =>
        have hB_adj : (edgesBelowScale B i).Adj a b := by
          refine ⟨?_, hab.2⟩
          by_contra hnotB
          have hne_iff : ¬ (A.Adj a b ↔ B.Adj a b) := fun h ↦ hnotB (h.mp hab.1)
          have hsc_lt : edgeScale a b < i := hab.2
          have hsc_le : edgeScale a b ≤ i - 1 := by omega
          have hpow_half : (2 : ℝ) ^ (i - 1) * 2 = (2 : ℝ) ^ i := by
            have heq : i = (i - 1) + 1 := by omega
            conv_rhs => rw [heq, pow_succ]
          have hpow_ab : (2 : ℝ) ^ edgeScale a b ≤ (2 : ℝ) ^ (i - 1) :=
            pow_le_pow_right₀ (by norm_num) hsc_le
          have hpow_pos : (0 : ℝ) ≤ (2 : ℝ) ^ i := by positivity
          have hax_le : dist a x ≤ 2 * (2 : ℝ) ^ i := by
            rcases hAB hne_iff with ⟨h1, _⟩ | rfl | rfl
            · linarith
            · rw [dist_self]; positivity
            · have h1 := dist_le_two_pow_edgeScale a b; linarith
          have ha_supp : a ∈ (SimpleGraph.Walk.cons hab rest).support := by simp
          obtain ⟨hua, hva⟩ := hq a ha_supp
          rcases hout with hux | hvx
          · have htri := dist_triangle u a x; linarith
          · have htri := dist_triangle v a x; linarith
        obtain ⟨q', hq'⟩ := ih fun z hz ↦ hq z (List.mem_cons_of_mem _ hz)
        exact ⟨SimpleGraph.Walk.cons hB_adj q', by simp [hq']⟩
    obtain ⟨p', hp'⟩ := hlift p fun z hz ↦ by
      obtain ⟨h1, h2⟩ := hsupp_dist p z hz
      exact ⟨by linarith, by linarith⟩
    change graphDist (edgesBelowScale B i) (fun e ↦ ENNReal.ofReal (distWeight e)) u v ≤
      graphDist (edgesBelowScale A i) (fun e ↦ ENNReal.ofReal (distWeight e)) u v
    rw [← hp_eq, ← hp']
    exact graphDist_le_walkWeightENN _ p'
  by_cases h1 : geoDist (edgesBelowScale L₁ i) u v ≤ ENNReal.ofReal (2 * dist u v)
  · left
    have h21 := hle_of_short L₁ L₂ P₁ hP₁ hdiff h1
    have h12 := hle_of_short L₂ L₁ P₂ hP₂ (localDiffAt_symm hdiff) (h21.trans h1)
    exact le_antisymm h12 h21
  · by_cases h2 : geoDist (edgesBelowScale L₂ i) u v ≤ ENNReal.ofReal (2 * dist u v)
    · left
      have h12 := hle_of_short L₂ L₁ P₂ hP₂ (localDiffAt_symm hdiff) h2
      exact (h1 (h12.trans h2)).elim
    · right
      push Not at h1 h2
      exact ⟨h1, h2⟩

end LocalityPrimitives

section RecourseAlgorithm

/-- Exact delayed-greedy dynamic light spanner data structure of Section 3 (`\DS`): maintains a
dynamic net tree `net` and a delayed-greedy light spanner `light ≤ netTreeSpanner net.hier ε`. -/
structure RecourseDS (X : Type*) [MetricSpace X] (k : ℕ) (ε : ℝ) where
  /-- Dynamic net tree `DS.N` supporting `ε`-net-tree spanner maintenance. -/
  net : NetTreeDS X k (netSpannerConst ε)
  /-- Maintained delayed-greedy light spanner `DS.L`. -/
  light : SimpleGraph X

variable {X : Type*} [MetricSpace X]

namespace RecourseDS

variable {k : ℕ} {ε : ℝ}

/-- Underlying active point set `DS.X`. -/
@[expose] def points (ds : RecourseDS X k ε) : Finset X :=
  ds.net.hier.points

/-- Underlying `ε`-net-tree spanner `DS.S`. -/
@[expose] def sparse (ds : RecourseDS X k ε) : SimpleGraph X :=
  netTreeSpanner ds.net.hier ε

/-- Validity invariant of `RecourseDS` (Section 3, lines 363–368): valid net tree, `L ≤ S`,
Invariant 2.7 (`InvStretch`), and Invariant 2.8 (`InvLight`). -/
@[expose] def Valid (ds : RecourseDS X k ε) : Prop :=
  ds.net.Valid ∧
    ds.light ≤ ds.sparse ∧
    InvStretch ds.sparse ds.light ε ∧
    InvLight ds.light ε

/-- Initial empty `RecourseDS` (`X = ∅, L = ⊥`). -/
noncomputable def empty (k : ℕ) (ε : ℝ) : RecourseDS X k ε where
  net := NetTreeDS.empty k (netSpannerConst ε)
  light := ⊥

theorem valid_empty (k : ℕ) (ε : ℝ) : (empty (X := X) k ε).Valid := by
  refine ⟨NetTreeDS.valid_empty k _, bot_le, ?_, ?_⟩
  · intro u v hadj _
    exfalso
    have hu := (netTreeSpanner_adj_mem_points _ hadj).1
    rw [show (empty (X := X) k ε).net.hier.points = ∅ from NetTreeDS.empty_points k _] at hu
    exact Finset.notMem_empty u hu
  · intro u v hadj; exact hadj.elim

/-- Exact scale-by-scale recomputation loop `DS.Recompute(x)` (`fig:insert-recourse`), processing
scales `0, 1, ..., m - 1` in increasing order. -/
noncomputable def recomputeAux (S : SimpleGraph X) (x : X) (ε : ℝ) (L₀ : SimpleGraph X) :
    ℕ → SimpleGraph X
  | 0 => L₀
  | i + 1 =>
    let L_prev := recomputeAux S x ε L₀ i
    updateScaleEdges S L_prev x i ε (distStar L_prev) (distStar_comm L_prev)

/-- Full recomputation `DS.Recompute(x)` over scales `0, 1, ..., k`. -/
noncomputable def recompute (S : SimpleGraph X) (x : X) (ε : ℝ) (L₀ : SimpleGraph X)
    (k : ℕ) : SimpleGraph X :=
  recomputeAux S x ε L₀ (k + 1)

theorem recomputeAux_le {S L₀ : SimpleGraph X} (hL₀S : L₀ ≤ S) (x : X) (ε : ℝ) (m : ℕ) :
    recomputeAux S x ε L₀ m ≤ S := by
  induction m with
  | zero => exact hL₀S
  | succ i ih =>
    exact updateScaleEdges_le ih x i ε (distStar (recomputeAux S x ε L₀ i)) (distStar_comm _)

theorem edgesBelowScale_recomputeAux_eq (S L₀ : SimpleGraph X) (x : X) (ε : ℝ) {i j : ℕ}
    (hij : i ≤ j) :
    edgesBelowScale (recomputeAux S x ε L₀ j) i = edgesBelowScale (recomputeAux S x ε L₀ i) i := by
  induction hij with
  | refl => rfl
  | @step m hm ih =>
    have hm' : i ≤ m := hm
    change edgesBelowScale (updateScaleEdges S (recomputeAux S x ε L₀ m) x m ε
      (distStar (recomputeAux S x ε L₀ m)) (distStar_comm _)) i = _
    rw [edgesBelowScale_updateScaleEdges_eq S (recomputeAux S x ε L₀ m) x m i hm', ih]

theorem recomputeAux_adj_of_ge (S L₀ : SimpleGraph X) (x : X) (ε : ℝ) {i j : ℕ} (hij : i < j)
    {u v : X} (hscale : edgeScale u v = i) :
    (recomputeAux S x ε L₀ j).Adj u v ↔ (recomputeAux S x ε L₀ (i + 1)).Adj u v := by
  classical
  have hle : i + 1 ≤ j := hij
  induction hle with
  | refl => rfl
  | @step m hm ih =>
    have hm' : i + 1 ≤ m := hm
    change (updateScaleEdges S (recomputeAux S x ε L₀ m) x m ε
      (distStar (recomputeAux S x ε L₀ m)) (distStar_comm _)).Adj u v ↔ _
    rw [updateScaleEdges_adj_iff]
    have hne : edgeScale u v ≠ m := by omega
    simp only [hne, false_and, and_false, ↓reduceIte]
    exact ih (by omega)

theorem recomputeAux_localDiffAt (S L₀ : SimpleGraph X) (x : X) (ε : ℝ) (m : ℕ) :
    LocalDiffAt L₀ (recomputeAux S x ε L₀ m) x := by
  induction m with
  | zero => exact localDiffAt_refl L₀ x
  | succ i ih =>
    exact localDiffAt_trans ih (localDiffAt_updateScaleEdges S (recomputeAux S x ε L₀ i) x i ε
      (distStar (recomputeAux S x ε L₀ i)) (distStar_comm _))

theorem recomputeAux_diff_mem_ball (S L₀ : SimpleGraph X) (x : X) (ε : ℝ) (m : ℕ)
    {u v : X} (hdiff : ¬ ((recomputeAux S x ε L₀ m).Adj u v ↔ L₀.Adj u v)) :
    S.Adj u v ∧ edgeScale u v < m ∧
      dist u x ≤ 4 * (2 : ℝ) ^ edgeScale u v ∧ dist v x ≤ 4 * (2 : ℝ) ^ edgeScale u v := by
  classical
  induction m with
  | zero => exact (hdiff Iff.rfl).elim
  | succ i ih =>
    change ¬ ((updateScaleEdges S (recomputeAux S x ε L₀ i) x i ε
      (distStar (recomputeAux S x ε L₀ i)) (distStar_comm _)).Adj u v ↔ L₀.Adj u v) at hdiff
    by_cases hc : S.Adj u v ∧ edgeScale u v = i ∧
        dist u x ≤ 4 * (2 : ℝ) ^ i ∧ dist v x ≤ 4 * (2 : ℝ) ^ i
    · have hsc : edgeScale u v = i := hc.2.1
      rw [← hsc] at hc
      exact ⟨hc.1, by omega, hc.2.2.1, hc.2.2.2⟩
    · have hsame : (updateScaleEdges S (recomputeAux S x ε L₀ i) x i ε
          (distStar (recomputeAux S x ε L₀ i)) (distStar_comm _)).Adj u v ↔
          (recomputeAux S x ε L₀ i).Adj u v := by
        rw [updateScaleEdges_adj_iff]
        simp only [hc, ↓reduceIte]
      obtain ⟨hS, hlt, hux, hvx⟩ := ih fun h ↦ hdiff (hsame.trans h)
      exact ⟨hS, Nat.lt_succ_of_lt hlt, hux, hvx⟩

/-- **Exact insertion procedure** `DS.Insert(x)` (`fig:insert-recourse`). -/
noncomputable def insert [DecidableEq X] (ds : RecourseDS X k ε) (x : X) : RecourseDS X k ε :=
  let net' := (ds.net.insertPoint x).1
  let S' := netTreeSpanner net'.hier ε
  { net := net'
    light := recompute S' x ε ds.light k }

/-- **Exact deletion procedure** `DS.Delete(x)` (`fig:delete-recourse`). -/
noncomputable def delete [DecidableEq X] (ds : RecourseDS X k ε) (x : X) : RecourseDS X k ε :=
  let net' := (ds.net.deletePoint x).1
  let S' := netTreeSpanner net'.hier ε
  let L₀ := deleteIncident ds.light x
  { net := net'
    light := recompute S' x ε L₀ k }

theorem insert_points [DecidableEq X] (ds : RecourseDS X k ε) (x : X) :
    (ds.insert x).points = Insert.insert x ds.points :=
  ds.net.insertPoint_points

theorem delete_points [DecidableEq X] (ds : RecourseDS X k ε) (x : X) :
    (ds.delete x).points = ds.points.erase x :=
  ds.net.deletePoint_points x

/-- Shared invariant-maintenance core for both `insert` and `delete`. -/
private theorem recompute_maintains_invariants {N_old N_new : NetHierarchy X k}
    {L_old L₀ : SimpleGraph X} {x : X} {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hbnd_new : IsBoundedPointSet N_new.points 1 ((2 : ℝ) ^ k))
    (hLold_S : L_old ≤ netTreeSpanner N_old ε)
    (hL₀_S : L₀ ≤ netTreeSpanner N_new ε)
    (hL₀_diff : LocalDiffAt L_old L₀ x)
    (hL₀_outside : ∀ ⦃u v : X⦄, (netTreeSpanner N_new ε).Adj u v →
      ¬ (dist u x ≤ 4 * (2 : ℝ) ^ edgeScale u v ∧ dist v x ≤ 4 * (2 : ℝ) ^ edgeScale u v) →
      (L₀.Adj u v ↔ L_old.Adj u v))
    (hS_diff : ∀ ⦃u v : X⦄, (netTreeSpanner N_new ε).Adj u v →
      ¬ (netTreeSpanner N_old ε).Adj u v →
      dist u x ≤ 4 * (2 : ℝ) ^ edgeScale u v ∧ dist v x ≤ 4 * (2 : ℝ) ^ edgeScale u v)
    (hstretch_old : InvStretch (netTreeSpanner N_old ε) L_old ε)
    (hlight_old : InvLight L_old ε) :
    let S_new := netTreeSpanner N_new ε
    let L_new := recompute S_new x ε L₀ k
    L_new ≤ S_new ∧ InvStretch S_new L_new ε ∧ InvLight L_new ε := by
  intro S_new L_new
  have hLS : L_new ≤ S_new := recomputeAux_le hL₀_S x ε (k + 1)
  have hdiff_all : LocalDiffAt L_old L_new x :=
    localDiffAt_trans hL₀_diff (recomputeAux_localDiffAt S_new L₀ x ε (k + 1))
  have hP_old : ∀ ⦃a b : X⦄, L_old.Adj a b → a ∈ N_old.points ∧ b ∈ N_old.points := fun _ _ h ↦
    netTreeSpanner_adj_mem_points N_old (hLold_S h)
  have hP_new : ∀ ⦃a b : X⦄, L_new.Adj a b → a ∈ N_new.points ∧ b ∈ N_new.points := fun _ _ h ↦
    netTreeSpanner_adj_mem_points N_new (hLS h)
  -- Helper: check both invariants on any edge `S_new.Adj u v`.
  have hboth : ∀ ⦃u v : X⦄, S_new.Adj u v →
      (¬ L_new.Adj u v → distStar L_new u v ≤ ENNReal.ofReal ((1 + ε) * dist u v)) ∧
      (L_new.Adj u v → ENNReal.ofReal ((1 + ε / 3) * dist u v) < distStar L_new u v) := by
    intro u v huv_S
    obtain ⟨hu_pts, hv_pts⟩ := netTreeSpanner_adj_mem_points N_new huv_S
    let i := edgeScale u v
    have hi_le : i ≤ k := edgeScale_le_iff.mpr (hbnd_new.2 u hu_pts v hv_pts)
    have hstar_eq : distStar L_new u v = distStar (recomputeAux S_new x ε L₀ i) u v := by
      rw [distStar_eq_geoDist, distStar_eq_geoDist]
      change geoDist (edgesBelowScale (recomputeAux S_new x ε L₀ (k + 1)) i) u v =
        geoDist (edgesBelowScale (recomputeAux S_new x ε L₀ i) i) u v
      rw [edgesBelowScale_recomputeAux_eq S_new L₀ x ε (by omega : i ≤ k + 1)]
    by_cases hin : dist u x ≤ 4 * (2 : ℝ) ^ i ∧ dist v x ≤ 4 * (2 : ℝ) ^ i
    · have hiff : L_new.Adj u v ↔
          ENNReal.ofReal ((1 + ε) * dist u v) < distStar (recomputeAux S_new x ε L₀ i) u v := by
        classical
        change (recomputeAux S_new x ε L₀ (k + 1)).Adj u v ↔ _
        rw [recomputeAux_adj_of_ge S_new L₀ x ε (by omega : i < k + 1) rfl]
        change (updateScaleEdges S_new (recomputeAux S_new x ε L₀ i) x i ε
          (distStar (recomputeAux S_new x ε L₀ i)) (distStar_comm _)).Adj u v ↔ _
        rw [updateScaleEdges_adj_iff]
        have hc : S_new.Adj u v ∧ edgeScale u v = i ∧
            dist u x ≤ 4 * (2 : ℝ) ^ i ∧ dist v x ≤ 4 * (2 : ℝ) ^ i := ⟨huv_S, rfl, hin.1, hin.2⟩
        simp only [hc, and_self, ↓reduceIte]
      rw [← hstar_eq] at hiff
      constructor
      · intro hnot
        have hle := not_lt.mp (fun h ↦ hnot (hiff.mpr h))
        exact hle
      · intro hL
        have hgt := hiff.mp hL
        have h13 : ENNReal.ofReal ((1 + ε / 3) * dist u v) ≤
            ENNReal.ofReal ((1 + ε) * dist u v) :=
          ENNReal.ofReal_le_ofReal (by nlinarith [dist_nonneg (x := u) (y := v)])
        exact lt_of_le_of_lt h13 hgt
    · -- Outside `B(x, 4 · 2^i)`: `(u, v) ∈ S_old`, membership matches `L_old`, and apply Lemma 3.3.
      have huv_Sold : (netTreeSpanner N_old ε).Adj u v := by
        by_contra hnotS
        exact hin (hS_diff huv_S hnotS)
      have hL_same : L_new.Adj u v ↔ L_old.Adj u v := by
        have h1 : L_new.Adj u v ↔ L₀.Adj u v := by
          by_contra hne
          obtain ⟨_, _, hux, hvx⟩ := recomputeAux_diff_mem_ball S_new L₀ x ε (k + 1) hne
          exact hin ⟨hux, hvx⟩
        exact h1.trans (hL₀_outside huv_S hin)
      have hout : 4 * (2 : ℝ) ^ i < dist u x ∨ 4 * (2 : ℝ) ^ i < dist v x := by
        rw [not_and_or, not_le, not_le] at hin; exact hin
      have hunch := geoDist_edgesBelowScale_unchanged hP_old hP_new hdiff_all
        (dist_le_two_pow_edgeScale u v) hout
      have hduv_pos : 0 < dist u v := dist_pos.mpr huv_S.ne
      constructor
      · intro hnot
        have hnot_old : ¬ L_old.Adj u v := fun h ↦ hnot (hL_same.mpr h)
        have hold_le : distStar L_old u v ≤ ENNReal.ofReal ((1 + ε) * dist u v) :=
          hstretch_old huv_Sold hnot_old
        rcases hunch with heq | ⟨hgt_old, _⟩
        · change geoDist (edgesBelowScale L_new i) u v ≤ _
          rw [← heq]; exact hold_le
        · have hlt2 : ENNReal.ofReal ((1 + ε) * dist u v) ≤ ENNReal.ofReal (2 * dist u v) :=
            ENNReal.ofReal_le_ofReal (by nlinarith)
          exact (not_lt_of_ge (hold_le.trans hlt2) hgt_old).elim
      · intro hL
        have hL_old : L_old.Adj u v := hL_same.mp hL
        have hold_gt : ENNReal.ofReal ((1 + ε / 3) * dist u v) < distStar L_old u v :=
          hlight_old hL_old
        rcases hunch with heq | ⟨_, hgt_new⟩
        · change _ < geoDist (edgesBelowScale L_new i) u v
          rw [← heq]; exact hold_gt
        · have hlt2 : ENNReal.ofReal ((1 + ε / 3) * dist u v) ≤ ENNReal.ofReal (2 * dist u v) :=
            ENNReal.ofReal_le_ofReal (by nlinarith)
          exact lt_of_le_of_lt hlt2 hgt_new
  exact ⟨hLS, fun _ _ hS hnot ↦ (hboth hS).1 hnot, fun _ _ hL ↦ (hboth (hLS hL)).2 hL⟩

/-- **Lemma 3.1 (`lem:insert-invariants`)**: `DS.Insert(x)` maintains a valid `RecourseDS`
whenever the updated point set remains `(1, 2^k)`-bounded. -/
theorem insert_valid [DecidableEq X] {ds : RecourseDS X k ε} {x : X}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hval : ds.Valid)
    (hbnd : IsBoundedPointSet (Insert.insert x ds.points) 1 ((2 : ℝ) ^ k)) :
    (ds.insert x).Valid := by
  have hnet' : (ds.net.insertPoint x).1.Valid := ds.net.insertPoint_valid hbnd
  have hS_mono : ds.sparse ≤ (ds.insert x).sparse := by
    intro u v ⟨hne, r, hu, hv, hd⟩
    exact ⟨hne, r, ds.net.insertPoint_level_subset r hu, ds.net.insertPoint_level_subset r hv, hd⟩
  have hS_diff : ∀ ⦃u v : X⦄, (ds.insert x).sparse.Adj u v → ¬ ds.sparse.Adj u v →
      dist u x ≤ 4 * (2 : ℝ) ^ edgeScale u v ∧ dist v x ≤ 4 * (2 : ℝ) ^ edgeScale u v :=
    fun _ _ hnew hold ↦ netTreeSpanner_diff_local hε0 hnet'.1
      (fun r y hy hnot ↦ ds.net.insertPoint_local r (Finset.mem_symmDiff.mpr (Or.inl ⟨hy, hnot⟩)))
      hnew hold
  have hcore := recompute_maintains_invariants hε0 hε1 hnet'.1 hval.2.1
    (hval.2.1.trans hS_mono) (localDiffAt_refl ds.light x) (fun _ _ _ _ ↦ Iff.rfl) hS_diff
    hval.2.2.1 hval.2.2.2
  exact ⟨hnet', hcore⟩

/-- **Lemma 3.2 (`lem:delete-invariants`)**: `DS.Delete(x)` maintains a valid `RecourseDS`. -/
theorem delete_valid [DecidableEq X] {ds : RecourseDS X k ε} {x : X}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hval : ds.Valid) :
    (ds.delete x).Valid := by
  have hnet' : (ds.net.deletePoint x).1.Valid := ds.net.deletePoint_valid hval.1 x
  have hL₀_S : deleteIncident ds.light x ≤ (ds.delete x).sparse := by
    intro u v ⟨huv_L, hux, hvx⟩
    obtain ⟨hne, r, hu, hv, hd⟩ := hval.2.1 huv_L
    exact ⟨hne, r, ds.net.deletePoint_erase_subset x r (Finset.mem_erase.mpr ⟨hux, hu⟩),
      ds.net.deletePoint_erase_subset x r (Finset.mem_erase.mpr ⟨hvx, hv⟩), hd⟩
  have hL₀_outside : ∀ ⦃u v : X⦄, (ds.delete x).sparse.Adj u v →
      ¬ (dist u x ≤ 4 * (2 : ℝ) ^ edgeScale u v ∧ dist v x ≤ 4 * (2 : ℝ) ^ edgeScale u v) →
      ((deleteIncident ds.light x).Adj u v ↔ ds.light.Adj u v) := by
    intro u v _ hout
    have hux : u ≠ x := by
      intro rfl
      apply hout
      refine ⟨by rw [dist_self]; positivity, ?_⟩
      have := dist_le_two_pow_edgeScale u v
      have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ edgeScale u v := by positivity
      rw [dist_comm]; linarith
    have hvx : v ≠ x := by
      intro rfl
      apply hout
      refine ⟨?_, by rw [dist_self]; positivity⟩
      have := dist_le_two_pow_edgeScale u v
      have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ edgeScale u v := by positivity
      linarith
    simp [deleteIncident, hux, hvx]
  have hS_diff : ∀ ⦃u v : X⦄, (ds.delete x).sparse.Adj u v → ¬ ds.sparse.Adj u v →
      dist u x ≤ 4 * (2 : ℝ) ^ edgeScale u v ∧ dist v x ≤ 4 * (2 : ℝ) ^ edgeScale u v :=
    fun _ _ hnew hold ↦ netTreeSpanner_diff_local hε0 hnet'.1
      (fun r y hy hnot ↦ ds.net.deletePoint_local x r (Finset.mem_symmDiff.mpr (Or.inl ⟨hy, hnot⟩)))
      hnew hold
  have hcore := recompute_maintains_invariants hε0 hε1 hnet'.1 hval.2.1 hL₀_S
    (localDiffAt_deleteIncident ds.light x) hL₀_outside hS_diff hval.2.2.1 hval.2.2.2
  exact ⟨hnet', hcore⟩

/-- **Lemma 3.3 (`lem:dist-unchanged`, insertion half)**: for any scale-`i` edge `(u, v)` of
`S_new` with some endpoint outside `B(x, 4 · 2^i)`, `(u, v) ∈ S_old` and either
`δ_{L_new[i]}(u, v) = δ_{L_old[i]}(u, v)` or both exceed `2 · dist u v`. -/
theorem lemma_dist_unchanged_insert [DecidableEq X] {ds : RecourseDS X k ε} {x : X}
    (hε0 : 0 < ε) (hval : ds.Valid)
    (hbnd : IsBoundedPointSet (Insert.insert x ds.points) 1 ((2 : ℝ) ^ k))
    {u v : X} (huv : (ds.insert x).sparse.Adj u v)
    (hout : 4 * (2 : ℝ) ^ edgeScale u v < dist u x ∨ 4 * (2 : ℝ) ^ edgeScale u v < dist v x) :
    ds.sparse.Adj u v ∧
      (distStar (ds.insert x).light u v = distStar ds.light u v ∨
        (ENNReal.ofReal (2 * dist u v) < distStar (ds.insert x).light u v ∧
         ENNReal.ofReal (2 * dist u v) < distStar ds.light u v)) := by
  have hnet' := ds.net.insertPoint_valid hbnd
  have hS_old : ds.sparse.Adj u v := by
    by_contra hnot
    have hloc := netTreeSpanner_diff_local hε0 hnet'.1
      (fun r y hy hnot' ↦ ds.net.insertPoint_local r (Finset.mem_symmDiff.mpr (Or.inl ⟨hy, hnot'⟩)))
      huv hnot
    rcases hout with h | h <;> linarith
  have hS_mono : ds.sparse ≤ (ds.insert x).sparse := fun _ _ ⟨hne, r, hu, hv, hd⟩ ↦
    ⟨hne, r, ds.net.insertPoint_level_subset r hu, ds.net.insertPoint_level_subset r hv, hd⟩
  have hLnew_le : (ds.insert x).light ≤ (ds.insert x).sparse :=
    recomputeAux_le (hval.2.1.trans hS_mono) x ε (k + 1)
  have hdiff : LocalDiffAt (ds.insert x).light ds.light x :=
    localDiffAt_symm (recomputeAux_localDiffAt _ _ _ _ _)
  have hunch := geoDist_edgesBelowScale_unchanged
    (fun _ _ h ↦ netTreeSpanner_adj_mem_points _ (hLnew_le h))
    (fun _ _ h ↦ netTreeSpanner_adj_mem_points _ (hval.2.1 h))
    hdiff (dist_le_two_pow_edgeScale u v) hout
  exact ⟨hS_old, hunch⟩

/-- **Lemma 3.3 (`lem:dist-unchanged`, deletion half)**. -/
theorem lemma_dist_unchanged_delete [DecidableEq X] {ds : RecourseDS X k ε} {x : X}
    (hε0 : 0 < ε) (hval : ds.Valid)
    {u v : X} (huv : (ds.delete x).sparse.Adj u v)
    (hout : 4 * (2 : ℝ) ^ edgeScale u v < dist u x ∨ 4 * (2 : ℝ) ^ edgeScale u v < dist v x) :
    ds.sparse.Adj u v ∧
      (distStar (ds.delete x).light u v = distStar ds.light u v ∨
        (ENNReal.ofReal (2 * dist u v) < distStar (ds.delete x).light u v ∧
         ENNReal.ofReal (2 * dist u v) < distStar ds.light u v)) := by
  have hnet' := ds.net.deletePoint_valid hval.1 x
  have hS_old : ds.sparse.Adj u v := by
    by_contra hnot
    have hloc := netTreeSpanner_diff_local hε0 hnet'.1
      (fun r y hy hnot' ↦
        ds.net.deletePoint_local x r (Finset.mem_symmDiff.mpr (Or.inl ⟨hy, hnot'⟩)))
      huv hnot
    rcases hout with h | h <;> linarith
  have hL₀_S : deleteIncident ds.light x ≤ (ds.delete x).sparse := by
    intro a b ⟨hab, hax, hbx⟩
    obtain ⟨hne, r, ha, hb, hd⟩ := hval.2.1 hab
    exact ⟨hne, r, ds.net.deletePoint_erase_subset x r (Finset.mem_erase.mpr ⟨hax, ha⟩),
      ds.net.deletePoint_erase_subset x r (Finset.mem_erase.mpr ⟨hbx, hb⟩), hd⟩
  have hLnew_le : (ds.delete x).light ≤ (ds.delete x).sparse :=
    recomputeAux_le hL₀_S x ε (k + 1)
  have hdiff : LocalDiffAt (ds.delete x).light ds.light x :=
    localDiffAt_symm (localDiffAt_trans (localDiffAt_deleteIncident ds.light x)
      (recomputeAux_localDiffAt _ _ _ _ _))
  have hunch := geoDist_edgesBelowScale_unchanged
    (fun _ _ h ↦ netTreeSpanner_adj_mem_points _ (hLnew_le h))
    (fun _ _ h ↦ netTreeSpanner_adj_mem_points _ (hval.2.1 h))
    hdiff (dist_le_two_pow_edgeScale u v) hout
  exact ⟨hS_old, hunch⟩

/-! ### Worst-Case Recourse Bounds (`main.tex`, lines 432 and 437) -/

/-- Helper: count all edges of `netTreeSpanner N ε` across scales `0, ..., k` whose endpoints both
lie inside `B(x, 4 · 2^{edgeScale})` (`≤ (k + 1) · (128 · c_ε)^{2d}`). -/
theorem card_local_netTreeSpanner_edges_le {d : ℕ} (hd : HasDoublingDim X d)
    (N : NetHierarchy X k) {ε : ℝ} (hε : 0 < ε)
    (hbnd : IsBoundedPointSet N.points 1 ((2 : ℝ) ^ k)) (x : X) :
    ∃ E_loc : Finset (Sym2 X),
      (∀ ⦃u v : X⦄, (netTreeSpanner N ε).Adj u v →
        dist u x ≤ 4 * (2 : ℝ) ^ edgeScale u v →
        dist v x ≤ 4 * (2 : ℝ) ^ edgeScale u v → s(u, v) ∈ E_loc) ∧
      (E_loc.card : ℝ) ≤ ((k + 1 : ℕ) : ℝ) * (128 * netSpannerConst ε) ^ (2 * d) := by
  classical
  have hper_s : ∀ s : Fin (k + 1), ∃ E_s : Finset (Sym2 X),
      (∀ ⦃u v : X⦄, (netTreeSpanner N ε).Adj u v → edgeScale u v = s.1 →
        dist u x ≤ 4 * (2 : ℝ) ^ s.1 → dist v x ≤ 4 * (2 : ℝ) ^ s.1 → s(u, v) ∈ E_s) ∧
      (E_s.card : ℝ) ≤ (128 * netSpannerConst ε) ^ (2 * d) := by
    intro s
    obtain ⟨V_s, hVs_mem, hVs_card⟩ :=
      card_scale_edges_endpoints_le hd N hε (by norm_num : (1 : ℝ) ≤ 4) hbnd x s.1
        (Nat.lt_succ_iff.mp s.2)
    refine ⟨(V_s ×ˢ V_s).image fun p ↦ s(p.1, p.2), ?_, ?_⟩
    · intro u v hadj hsc hux hvx
      obtain ⟨hu, hv⟩ := hVs_mem hadj hsc hux hvx
      exact Finset.mem_image.mpr ⟨(u, v), Finset.mem_product.mpr ⟨hu, hv⟩, rfl⟩
    · have h1 : (((V_s ×ˢ V_s).image fun p ↦ s(p.1, p.2)).card : ℝ) ≤
          (V_s.card : ℝ) * (V_s.card : ℝ) := by
        have hnat : ((V_s ×ˢ V_s).image fun p ↦ s(p.1, p.2)).card ≤ V_s.card * V_s.card :=
          Finset.card_image_le.trans (by simp [Finset.card_product])
        exact_mod_cast hnat
      have h128 : 32 * 4 * netSpannerConst ε = 128 * netSpannerConst ε := by ring
      rw [h128] at hVs_card
      have hc0 : (0 : ℝ) ≤ 128 * netSpannerConst ε := by linarith [four_lt_netSpannerConst hε]
      calc
        (((V_s ×ˢ V_s).image fun p ↦ s(p.1, p.2)).card : ℝ)
          ≤ (V_s.card : ℝ) * (V_s.card : ℝ) := h1
        _ ≤ (128 * netSpannerConst ε) ^ d * (128 * netSpannerConst ε) ^ d :=
          mul_le_mul hVs_card hVs_card (by positivity) (by positivity)
        _ = (128 * netSpannerConst ε) ^ (2 * d) := by rw [← pow_add, two_mul]
  choose E_s hEs_mem hEs_card using hper_s
  refine ⟨Finset.univ.biUnion E_s, ?_, ?_⟩
  · intro u v hadj hux hvx
    obtain ⟨hu, hv⟩ := netTreeSpanner_adj_mem_points N hadj
    have hsc : edgeScale u v ≤ k := edgeScale_le_iff.mpr (hbnd.2 u hu v hv)
    let s : Fin (k + 1) := ⟨edgeScale u v, Nat.lt_succ_of_le hsc⟩
    exact Finset.mem_biUnion.mpr ⟨s, Finset.mem_univ _, hEs_mem s hadj rfl hux hvx⟩
  · have hnat : (Finset.univ.biUnion E_s).card ≤ ∑ s : Fin (k + 1), (E_s s).card :=
      Finset.card_biUnion_le
    have hr : ((Finset.univ.biUnion E_s).card : ℝ) ≤ ∑ s : Fin (k + 1), ((E_s s).card : ℝ) := by
      exact_mod_cast hnat
    calc
      ((Finset.univ.biUnion E_s).card : ℝ)
        ≤ ∑ s : Fin (k + 1), ((E_s s).card : ℝ) := hr
      _ ≤ ∑ _s : Fin (k + 1), (128 * netSpannerConst ε) ^ (2 * d) :=
        Finset.sum_le_sum fun s _ ↦ hEs_card s
      _ = ((k + 1 : ℕ) : ℝ) * (128 * netSpannerConst ε) ^ (2 * d) := by
        simp [Finset.sum_const]

/-- **Worst-case insertion recourse bound (Section 3.1)**: `DS.Insert(x)` changes at most
`(k + 1) · (128 · c_ε)^{2d}` edges (`ε^{-O(d)} · log Φ`) in `DS.L`. -/
theorem insert_recourse_le [DecidableEq X] {d : ℕ} (hd : HasDoublingDim X d)
    {ds : RecourseDS X k ε} {x : X} (hε : 0 < ε)
    (hbnd : IsBoundedPointSet (Insert.insert x ds.points) 1 ((2 : ℝ) ^ k)) :
    ∃ E_chg : Finset (Sym2 X),
      (∀ u v : X, ¬ ((ds.insert x).light.Adj u v ↔ ds.light.Adj u v) → s(u, v) ∈ E_chg) ∧
      (E_chg.card : ℝ) ≤ ((k + 1 : ℕ) : ℝ) * (128 * netSpannerConst ε) ^ (2 * d) := by
  have hnet' := ds.net.insertPoint_valid hbnd
  obtain ⟨E_loc, hloc_mem, hloc_card⟩ :=
    card_local_netTreeSpanner_edges_le hd (ds.insert x).net.hier hε hnet'.1 x
  refine ⟨E_loc, fun u v hne ↦ ?_, hloc_card⟩
  obtain ⟨hS, _, hux, hvx⟩ := recomputeAux_diff_mem_ball _ _ _ _ _ hne
  exact hloc_mem hS hux hvx

/-- **Worst-case deletion recourse bound (Section 3.2)**: `DS.Delete(x)` changes at most
`2 · (k + 1) · (128 · c_ε)^{2d}` edges (`ε^{-O(d)} · log Φ`) in `DS.L`. -/
theorem delete_recourse_le [DecidableEq X] {d : ℕ} (hd : HasDoublingDim X d)
    {ds : RecourseDS X k ε} {x : X} (hε : 0 < ε) (hval : ds.Valid) :
    ∃ E_chg : Finset (Sym2 X),
      (∀ u v : X, ¬ ((ds.delete x).light.Adj u v ↔ ds.light.Adj u v) → s(u, v) ∈ E_chg) ∧
      (E_chg.card : ℝ) ≤ 2 * ((k + 1 : ℕ) : ℝ) * (128 * netSpannerConst ε) ^ (2 * d) := by
  classical
  have hnet' := ds.net.deletePoint_valid hval.1 x
  obtain ⟨E_new, hnew_mem, hnew_card⟩ :=
    card_local_netTreeSpanner_edges_le hd (ds.delete x).net.hier hε hnet'.1 x
  obtain ⟨E_old, hold_mem, hold_card⟩ :=
    card_local_netTreeSpanner_edges_le hd ds.net.hier hε hval.1.1 x
  refine ⟨E_new ∪ E_old, fun u v hne ↦ ?_, ?_⟩
  · by_cases h1 : (ds.delete x).light.Adj u v ↔ (deleteIncident ds.light x).Adj u v
    · have h2 : ¬ ((deleteIncident ds.light x).Adj u v ↔ ds.light.Adj u v) :=
        fun h ↦ hne (h1.trans h)
      have hL : ds.light.Adj u v := by
        by_contra hnot
        exact h2 ⟨fun h ↦ h.1, fun h ↦ (hnot h).elim⟩
      have hS : ds.sparse.Adj u v := hval.2.1 hL
      have hinc : u = x ∨ v = x := by
        by_contra hneither; push Not at hneither
        exact h2 (by simp [deleteIncident, hneither.1, hneither.2])
      have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ edgeScale u v := by positivity
      refine Finset.mem_union_right _ (hold_mem hS ?_ ?_)
      · rcases hinc with rfl | rfl
        · rw [dist_self]; positivity
        · have := dist_le_two_pow_edgeScale u v; linarith
      · rcases hinc with rfl | rfl
        · have := dist_le_two_pow_edgeScale u v; rw [dist_comm]; linarith
        · rw [dist_self]; positivity
    · obtain ⟨hS, _, hux, hvx⟩ := recomputeAux_diff_mem_ball _ _ _ _ _ h1
      exact Finset.mem_union_left _ (hnew_mem hS hux hvx)
  · have hnat : (E_new ∪ E_old).card ≤ E_new.card + E_old.card := Finset.card_union_le _ _
    have hr : ((E_new ∪ E_old).card : ℝ) ≤ (E_new.card : ℝ) + (E_old.card : ℝ) := by
      exact_mod_cast hnat
    linarith

end RecourseDS

end RecourseAlgorithm

end Papers.arxiv_2603_23490
