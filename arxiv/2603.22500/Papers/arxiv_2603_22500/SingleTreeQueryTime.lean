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

public import Papers.arxiv_2603_22500.SingleTreeQuery

import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Pairwise
import Mathlib.Data.List.Perm.Basic
import Mathlib.Tactic

/-!
# Query Time Bounds for Single-Tree Product Range Search (Theorem 4.2)

Section 4.2 (`main.tex`, lines 537–579, `arXiv:2603.22500`):
width, output-subtree count (free of $\log \Delta$), iteration count, and total query-time
analysis (**Theorem 4.2**) for `productRangeQuery`, together with its single-metric ($m = 1$)
specialization (`main.tex:366-367`) used in the greedy range tree query analysis (Section 3.2).

## Main results

- `productRangeQuery_tree_bounds`: simultaneous max-heap width, output-subtree count, iteration,
  binary-heap operation, and distance-check bounds on any `NetTree` isometric to `prodMetric d`.
- `productRangeQuery_time_le`, `productRangeQuery_time_le_maxSpread` (**Theorem 4.2**,
  `main.tex:547-560`): total query work
  $12 (288 (1 + A/\varepsilon))^{4\delta} (\log_2 \Delta + 4) + k$.
- `singleMetricQuery_bounds`: single-metric ($m = 1$) output-subtree count
  $(256 (1 + 1/\varepsilon))^{\delta_0}$ and search work
  $12 (288 (1 + 1/\varepsilon))^{2\delta_0} (\log_2 \Delta_0 + 4)$ (`main.tex:366-367`).
-/

public section

namespace Papers.arxiv_2603_22500

/-! ### Internal-Subtree Bijection with Non-Root Net-Tree Points -/

/-- Exact subtree characterization of internal nodes in `T.toBallTree`: `rt.pt` is a non-root
point of `S` whose integer level gives `u.rad = 32 * 2 ^ (T.intLevel rt.pt)` and whose parent
is `u.pt`. -/
private lemma internal_subtree_spec {P : Type*} [MetricSpace P] {S : Finset P} (T : NetTree S)
    {u : BallTree P} (hu : u ∈ T.toBallTree.subtrees) (hnl : u.isLeaf = false) :
    ∃ (p : P) (s : ℤ) (l rt : BallTree P),
      u = BallTree.node p (32 * (2 : ℝ) ^ s) s l rt ∧
      rt.pt ∈ S ∧ rt.pt ≠ T.root ∧
      T.intLevel rt.pt = s ∧
      T.parent rt.pt = p ∧
      dist p rt.pt < 4 * (2 : ℝ) ^ s := by
  rw [T.toBallTree_eq_aux] at hu
  obtain ⟨q, hq, rem, hrem, _, hu_aux⟩ :=
    T.subtrees_toBallTreeAux_spec T.root T.root_mem (T.children T.root)
      (fun _ h ↦ h) (T.children_sorted T.root T.root_mem) hu
  cases rem with
  | nil =>
    rw [T.toBallTreeAux_eq_leaf_of_nil q hq [] hrem rfl] at hu_aux
    rw [hu_aux, BallTree.isLeaf_leaf] at hnl
    simp at hnl
  | cons c cs =>
    have hc_ch : c ∈ T.children q := hrem c (List.mem_cons_self ..)
    have hc_mem := (T.mem_children_iff q hq c).1 hc_ch
    have hc_S : c ∈ S := hc_mem.1
    have hcons := T.toBallTreeAux_eq_node_of_cons q hq (c :: cs) hrem rfl
    rw [hcons] at hu_aux
    refine ⟨q, T.intLevel c,
      T.toBallTreeAux q hq cs (fun x hx ↦ hrem x (List.mem_cons_of_mem _ hx)),
      T.toBallTreeAux c hc_S (T.children c) (fun _ h ↦ h), hu_aux, ?_, ?_, ?_, ?_, ?_⟩
    · rw [T.toBallTreeAux_pt]; exact hc_S
    · rw [T.toBallTreeAux_pt]; exact hc_mem.2.1
    · rw [T.toBallTreeAux_pt]
    · rw [T.toBallTreeAux_pt]; exact hc_mem.2.2
    · rw [T.toBallTreeAux_pt, dist_comm]
      have hd := T.dist_parent_lt c hc_S hc_mem.2.1 (T.intLevel c)
        (T.coe_intLevel hc_S hc_mem.2.1).symm
      rwa [hc_mem.2.2] at hd

/-- Two suffixes of a `Nodup` list sharing the same head have equal tails. -/
private lemma suffix_eq_of_head_eq {α : Type*} {L : List α} (hnd : L.Nodup)
    {c : α} {cs₁ cs₂ : List α} (h1 : (c :: cs₁) <:+ L) (h2 : (c :: cs₂) <:+ L) :
    cs₁ = cs₂ := by
  induction L with
  | nil =>
    obtain ⟨t, ht⟩ := h1
    simp at ht
  | cons a as ih =>
    rw [List.nodup_cons] at hnd
    obtain ⟨t₁, ht1⟩ := h1
    obtain ⟨t₂, ht2⟩ := h2
    cases t₁ with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at ht1
      obtain ⟨rfl, rfl⟩ := ht1
      cases t₂ with
      | nil =>
        simp only [List.nil_append, List.cons.injEq] at ht2
        exact ht2.2.symm
      | cons b bs =>
        simp only [List.cons_append, List.cons.injEq] at ht2
        have hmem : c ∈ cs₁ := by
          rw [← ht2.2]; exact List.mem_append_right _ (List.mem_cons_self ..)
        exact absurd hmem hnd.1
    | cons b₁ bs₁ =>
      cases t₂ with
      | nil =>
        simp only [List.nil_append, List.cons.injEq] at ht2
        obtain ⟨rfl, rfl⟩ := ht2
        simp only [List.cons_append, List.cons.injEq] at ht1
        have hmem : c ∈ cs₂ := by
          rw [← ht1.2]; exact List.mem_append_right _ (List.mem_cons_self ..)
        exact absurd hmem hnd.1
      | cons b₂ bs₂ =>
        simp only [List.cons_append, List.cons.injEq] at ht1 ht2
        exact ih hnd.2 ⟨bs₁, ht1.2⟩ ⟨bs₂, ht2.2⟩

/-- Every subtree of `T.toBallTreeAux q hq rem hrem` arises from a suffix of `T.children q'`
(proved by induction on `nodeCount`). -/
private lemma subtrees_toBallTreeAux_suffix {P : Type*} [MetricSpace P] {S : Finset P}
    (T : NetTree S) :
    ∀ (N : ℕ) (q : P) (hq : q ∈ S) (rem : List P) (hrem : ∀ c ∈ rem, c ∈ T.children q),
      (T.toBallTreeAux q hq rem hrem).nodeCount ≤ N →
      rem <:+ T.children q →
      ∀ {u : BallTree P}, u ∈ (T.toBallTreeAux q hq rem hrem).subtrees →
        ∃ (q' : P) (hq' : q' ∈ S) (rem' : List P) (hrem' : ∀ c ∈ rem', c ∈ T.children q'),
          rem' <:+ T.children q' ∧ u = T.toBallTreeAux q' hq' rem' hrem' := by
  intro N
  induction N with
  | zero =>
    intro q hq rem hrem hN _ _ _
    have := one_le_nodeCount (T.toBallTreeAux q hq rem hrem)
    omega
  | succ N ih =>
    intro q hq rem hrem hN hsuf u hu
    cases rem with
    | nil =>
      rw [T.toBallTreeAux_eq_leaf_of_nil q hq [] hrem rfl, BallTree.subtrees_leaf,
        List.mem_singleton] at hu
      exact ⟨q, hq, [], hrem, hsuf,
        hu.trans (T.toBallTreeAux_eq_leaf_of_nil q hq [] hrem rfl).symm⟩
    | cons c cs =>
      have hcons := T.toBallTreeAux_eq_node_of_cons q hq (c :: cs) hrem rfl
      have hnc : (T.toBallTreeAux q hq (c :: cs) hrem).nodeCount =
          1 + (T.toBallTreeAux q hq cs
            (fun x hx ↦ hrem x (List.mem_cons_of_mem _ hx))).nodeCount +
          (T.toBallTreeAux c ((T.mem_children_iff q hq c).1 (hrem c (List.mem_cons_self ..))).1
            (T.children c) (fun _ h ↦ h)).nodeCount := by
        rw [hcons, BallTree.nodeCount_node]
      rw [hcons, BallTree.subtrees_node, List.mem_cons, List.mem_append] at hu
      rcases hu with rfl | hl | hr
      · exact ⟨q, hq, c :: cs, hrem, hsuf, hcons.symm⟩
      · have hsuf' : cs <:+ T.children q := (List.suffix_cons c cs).trans hsuf
        exact ih q hq cs (fun x hx ↦ hrem x (List.mem_cons_of_mem _ hx)) (by omega) hsuf' hl
      · have hc_ch : c ∈ T.children q := hrem c (List.mem_cons_self ..)
        have hc_mem := (T.mem_children_iff q hq c).1 hc_ch
        exact ih c hc_mem.1 (T.children c) (fun _ h ↦ h) (by omega) (List.suffix_refl _) hr

/-- Right-child center of an internal ball tree node (`u.pt` for leaves). -/
private def rightCenter {P : Type*} : BallTree P → P
  | .leaf p => p
  | .node _ _ _ _ rt => rt.pt

/-- `rightCenter` is injective on the internal subtrees of `T.toBallTree`. -/
private lemma rightCenter_inj_on_internal {P : Type*} [MetricSpace P] {S : Finset P}
    (T : NetTree S) {u₁ u₂ : BallTree P}
    (hu1 : u₁ ∈ T.toBallTree.subtrees) (hl1 : u₁.isLeaf = false)
    (hu2 : u₂ ∈ T.toBallTree.subtrees) (hl2 : u₂.isLeaf = false)
    (heq : rightCenter u₁ = rightCenter u₂) : u₁ = u₂ := by
  rw [T.toBallTree_eq_aux] at hu1 hu2
  obtain ⟨q₁, hq1, rem₁, hrem1, hsuf1, hu1_eq⟩ :=
    subtrees_toBallTreeAux_suffix T _ T.root T.root_mem (T.children T.root)
      (fun _ h ↦ h) le_rfl (List.suffix_refl _) hu1
  obtain ⟨q₂, hq2, rem₂, hrem2, hsuf2, hu2_eq⟩ :=
    subtrees_toBallTreeAux_suffix T _ T.root T.root_mem (T.children T.root)
      (fun _ h ↦ h) le_rfl (List.suffix_refl _) hu2
  cases rem₁ with
  | nil =>
    rw [T.toBallTreeAux_eq_leaf_of_nil q₁ hq1 [] hrem1 rfl] at hu1_eq
    rw [hu1_eq, BallTree.isLeaf_leaf] at hl1; simp at hl1
  | cons c₁ cs₁ =>
    cases rem₂ with
    | nil =>
      rw [T.toBallTreeAux_eq_leaf_of_nil q₂ hq2 [] hrem2 rfl] at hu2_eq
      rw [hu2_eq, BallTree.isLeaf_leaf] at hl2; simp at hl2
    | cons c₂ cs₂ =>
      have hc1_ch : c₁ ∈ T.children q₁ := hrem1 c₁ (List.mem_cons_self ..)
      have hc2_ch : c₂ ∈ T.children q₂ := hrem2 c₂ (List.mem_cons_self ..)
      have hc1_mem := (T.mem_children_iff q₁ hq1 c₁).1 hc1_ch
      have hc2_mem := (T.mem_children_iff q₂ hq2 c₂).1 hc2_ch
      rw [T.toBallTreeAux_eq_node_of_cons q₁ hq1 (c₁ :: cs₁) hrem1 rfl] at hu1_eq
      rw [T.toBallTreeAux_eq_node_of_cons q₂ hq2 (c₂ :: cs₂) hrem2 rfl] at hu2_eq
      have hrc1 : rightCenter u₁ = c₁ := by
        rw [hu1_eq]; dsimp [rightCenter]; exact T.toBallTreeAux_pt c₁ hc1_mem.1 (T.children c₁) _
      have hrc2 : rightCenter u₂ = c₂ := by
        rw [hu2_eq]; dsimp [rightCenter]; exact T.toBallTreeAux_pt c₂ hc2_mem.1 (T.children c₂) _
      have hc_eq : c₁ = c₂ := hrc1.symm.trans (heq.trans hrc2)
      subst hc_eq
      have hq_eq : q₁ = q₂ := hc1_mem.2.2.symm.trans hc2_mem.2.2
      subst hq_eq
      have hcs_eq : cs₁ = cs₂ := suffix_eq_of_head_eq (T.children_nodup q₁ hq1) hsuf1 hsuf2
      subst hcs_eq
      rw [hu1_eq, hu2_eq]

/-! ### Level-by-Level Packing Bound on Eligible Internal Subtrees -/

/-- Every ball tree has a nonempty point set. -/
public theorem ballTree_pts_nonempty {P : Type*} [DecidableEq P] (a : BallTree P) :
    a.pts.Nonempty := by
  induction a with
  | leaf p => exact ⟨p, by rw [BallTree.pts_leaf]; exact Finset.mem_singleton_self p⟩
  | node _ _ _ l _ ihl _ =>
    obtain ⟨x, hx⟩ := ihl
    exact ⟨x, by rw [BallTree.pts_node]; exact Finset.mem_union_left _ hx⟩

/-- A list of ball trees with pairwise-disjoint point sets is `Nodup`. -/
public theorem nodup_of_pairwise_disjoint {P : Type*} [DecidableEq P] {L : List (BallTree P)}
    (hpw : L.Pairwise (fun u v ↦ Disjoint u.pts v.pts)) : L.Nodup :=
  hpw.imp fun {a b} hd hab ↦ by
    subst hab
    obtain ⟨x, hx⟩ := ballTree_pts_nonempty a
    exact Finset.disjoint_left.1 hd hx hx

/-- Extract disjointness for any two distinct members of a pairwise-disjoint ball-tree list. -/
public theorem pairwise_disjoint_of_mem {P : Type*} [DecidableEq P] {L : List (BallTree P)}
    (hpw : L.Pairwise (fun a b ↦ Disjoint a.pts b.pts))
    {a b : BallTree P} (ha : a ∈ L) (hb : b ∈ L) (hab : a ≠ b) :
    Disjoint a.pts b.pts := by
  induction hpw with
  | nil => simp at ha
  | @cons x xs hx _ ih =>
    rcases List.mem_cons.1 ha with rfl | ha' <;> rcases List.mem_cons.1 hb with rfl | hb'
    · exact absurd rfl hab
    · exact hx b hb'
    · exact (hx a ha').symm
    · exact ih ha' hb'

/-- Basic positivity and ordering properties for `rMin = inf' r`, `rMax = sup' r`, and
`A = rMax / rMin` when all query radii `r i` are positive. -/
public theorem inf'_pos_le_sup' {m : ℕ} [NeZero m] (r : Fin m → ℝ)
    (hr_pos : ∀ i : Fin m, 0 < r i) :
    let rMin := Finset.univ.inf' Finset.univ_nonempty r
    let rMax := Finset.univ.sup' Finset.univ_nonempty r
    0 < rMin ∧ rMin ≤ rMax ∧ 0 < rMax ∧ 0 < rMax / rMin := by
  dsimp only
  have hrMin_pos : 0 < Finset.univ.inf' Finset.univ_nonempty r := by
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty r
    rw [hi]; exact hr_pos i
  have hrMin_le_max :
      Finset.univ.inf' Finset.univ_nonempty r ≤ Finset.univ.sup' Finset.univ_nonempty r :=
    (Finset.inf'_le r (Finset.mem_univ (0 : Fin m))).trans
      (Finset.le_sup' r (Finset.mem_univ (0 : Fin m)))
  have hrMax_pos : 0 < Finset.univ.sup' Finset.univ_nonempty r :=
    lt_of_lt_of_le hrMin_pos hrMin_le_max
  exact ⟨hrMin_pos, hrMin_le_max, hrMax_pos, div_pos hrMax_pos hrMin_pos⟩

/-- Bound the number of eligible internal subtrees of `T.toBallTree` (`u` internal, passing the
distance filter, and with `scale * u.rad > ε * r_min`) via level-by-level packing. -/
public theorem eligible_internal_card_le {P : Type*} [Fintype P] [Nontrivial P]
    {m : ℕ} [NeZero m]
    (d : Fin m → MetricSpace P) (dTree : MetricSpace P)
    (heq_dist : ∀ x y : P, @dist P dTree.toDist x y = @dist P (prodMetric d).toDist x y)
    {S : Finset P} (T : @NetTree P dTree S)
    (q : P) (r : Fin m → ℝ) (hr_pos : ∀ i : Fin m, 0 < r i)
    {ε scale : ℝ} (hε : 0 < ε) (hscale : 0 < scale)
    (elig : Finset (BallTree P))
    (helig_spec : ∀ u ∈ elig,
      u ∈ T.toBallTree.subtrees ∧
      u.isLeaf = false ∧
      (∀ i : Fin m, @dist P (d i).toDist q u.pt ≤ r i + u.rad) ∧
      (∃ i : Fin m, scale * u.rad > ε * r i)) :
    let rMin := Finset.univ.inf' Finset.univ_nonempty r
    let rMax := Finset.univ.sup' Finset.univ_nonempty r
    let A := rMax / rMin
    (elig.card : ℝ) ≤
      (144 * (1 + scale * A / ε)) ^ (@doublingDim P dTree) *
        (Real.logb 2 (@metricSpread P dTree _ _) + 4) := by
  classical
  let _ : MetricSpace P := dTree
  dsimp only
  set rMin := Finset.univ.inf' Finset.univ_nonempty r
  set rMax := Finset.univ.sup' Finset.univ_nonempty r
  set A := rMax / rMin
  obtain ⟨hrMin_pos, hrMin_le_max, _, _⟩ := inf'_pos_le_sup' r hr_pos
  have hmin_pos : 0 < minPairwiseDist P := minPairwiseDist_pos P
  have hdiam_pos : 0 < metricDiam P := lt_of_lt_of_le hmin_pos (minPairwiseDist_le_metricDiam P)
  let kMax : ℤ := Int.ceil (Real.logb 2 (metricDiam P))
  let kMin : ℤ := Int.floor (Real.logb 2 (minPairwiseDist P)) - 1
  have hlevel_bounds : ∀ c ∈ S, c ≠ T.root → kMin ≤ T.intLevel c ∧ T.intLevel c ≤ kMax := by
    intro c hc hne
    constructor
    · by_contra hlt
      push Not at hlt
      have hdist_lt := T.dist_parent_lt c hc hne (T.intLevel c) (T.coe_intLevel hc hne).symm
      have hne_par : c ≠ T.parent c := fun h ↦ by
        have := T.level_lt_parent c hc hne; rw [← h] at this; exact lt_irrefl _ this
      have hmin_le : minPairwiseDist P ≤ dist c (T.parent c) := minPairwiseDist_le_dist hne_par
      have hk_le : T.intLevel c + 2 ≤ Int.floor (Real.logb 2 (minPairwiseDist P)) := by omega
      have hpow_le : (2 : ℝ) ^ (T.intLevel c + 2) ≤ minPairwiseDist P := by
        have h1 : ((T.intLevel c + 2 : ℤ) : ℝ) ≤ Real.logb 2 (minPairwiseDist P) :=
          (by exact_mod_cast hk_le : ((T.intLevel c + 2 : ℤ) : ℝ) ≤
              (Int.floor (Real.logb 2 (minPairwiseDist P)) : ℝ)).trans (Int.floor_le _)
        have h2 := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) h1
        rw [Real.rpow_logb (by norm_num) (by norm_num) hmin_pos, Real.rpow_intCast] at h2
        exact h2
      have h4 : (2 : ℝ) ^ (T.intLevel c + 2) = 4 * (2 : ℝ) ^ (T.intLevel c) := by
        rw [zpow_add₀ (by norm_num)]; norm_num; ring
      linarith
    · by_contra hgt
      push Not at hgt
      have hpack := T.packing c hc T.root T.root_mem hne (T.intLevel c)
        (by rw [T.coe_intLevel hc hne]) (by rw [T.level_root]; exact le_top)
      have hdiam_le : dist c T.root ≤ metricDiam P := dist_le_metricDiam c T.root
      have h1 : Real.logb 2 (metricDiam P) < ((T.intLevel c : ℤ) : ℝ) := by
        have hceil := Int.le_ceil (Real.logb 2 (metricDiam P))
        have hlt' : (kMax : ℝ) < (T.intLevel c : ℝ) := by
          exact_mod_cast (by omega : kMax < T.intLevel c)
        linarith
      have h2 := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) h1
      rw [Real.rpow_logb (by norm_num) (by norm_num) hdiam_pos, Real.rpow_intCast] at h2
      linarith
  have hkMin_le_kMax : kMin ≤ kMax := by
    have hle_dm : minPairwiseDist P ≤ metricDiam P := minPairwiseDist_le_metricDiam P
    have hlog_le : Real.logb 2 (minPairwiseDist P) ≤ Real.logb 2 (metricDiam P) :=
      Real.logb_le_logb_of_le (by norm_num) hmin_pos hle_dm
    have h1 : (Int.floor (Real.logb 2 (minPairwiseDist P)) : ℝ) ≤ (kMax : ℝ) :=
      (Int.floor_le _).trans (hlog_le.trans (Int.le_ceil _))
    have h2 : Int.floor (Real.logb 2 (minPairwiseDist P)) ≤ kMax := by exact_mod_cast h1
    omega
  have hinj : Set.InjOn rightCenter (elig : Set (BallTree P)) := by
    intro u₁ h1 u₂ h2 heq
    have hf1 := helig_spec u₁ h1
    have hf2 := helig_spec u₂ h2
    exact rightCenter_inj_on_internal T hf1.1 hf1.2.1 hf2.1 hf2.2.1 heq
  let C : Finset P := elig.image rightCenter
  have hC_card : C.card = elig.card := Finset.card_image_of_injOn hinj
  have hC_spec : ∀ c ∈ C, c ∈ S ∧ c ≠ T.root ∧
      kMin ≤ T.intLevel c ∧ T.intLevel c ≤ kMax ∧
      ε * rMin < scale * (32 * (2 : ℝ) ^ (T.intLevel c)) ∧
      dist q c ≤ rMax + 36 * (2 : ℝ) ^ (T.intLevel c) := by
    intro c hc
    obtain ⟨u, hu, hrc⟩ := Finset.mem_image.1 hc
    have hfu := helig_spec u hu
    obtain ⟨p, s, l, rt, hu_eq, hrtS, hrt_ne, hrt_lvl, _, hdist_p⟩ :=
      internal_subtree_spec T hfu.1 hfu.2.1
    have hc_eq : rt.pt = c := by rw [← hrc, hu_eq]; rfl
    subst hc_eq
    have hbounds := hlevel_bounds rt.pt hrtS hrt_ne
    have hguard_min : ε * rMin < scale * (32 * (2 : ℝ) ^ (T.intLevel rt.pt)) := by
      obtain ⟨i, hi⟩ := hfu.2.2.2
      rw [hu_eq, BallTree.rad_node, ← hrt_lvl] at hi
      have hle_i : rMin ≤ r i := Finset.inf'_le r (Finset.mem_univ i)
      nlinarith
    have hdist_q : dist q rt.pt ≤ rMax + 36 * (2 : ℝ) ^ (T.intLevel rt.pt) := by
      have hqp : dist q p ≤ rMax + 32 * (2 : ℝ) ^ (T.intLevel rt.pt) := by
        rw [heq_dist, dist_prodMetric_le_iff]
        intro i
        have h1 := hfu.2.2.1 i
        rw [hu_eq, BallTree.pt_node, BallTree.rad_node, ← hrt_lvl] at h1
        have hri : r i ≤ rMax := Finset.le_sup' r (Finset.mem_univ i)
        linarith
      have htri := dist_triangle q p rt.pt
      rw [hrt_lvl] at hqp ⊢
      linarith
    exact ⟨hrtS, hrt_ne, hbounds.1, hbounds.2, hguard_min, hdist_q⟩
  let levels : Finset ℤ := Finset.Icc kMin kMax
  let Ck (k : ℤ) : Finset P := C.filter (fun c ↦ T.intLevel c = k)
  have hcover : C ⊆ levels.biUnion Ck := by
    intro c hc
    have hs := hC_spec c hc
    exact Finset.mem_biUnion.2 ⟨T.intLevel c, Finset.mem_Icc.2 ⟨hs.2.2.1, hs.2.2.2.1⟩,
      Finset.mem_filter.2 ⟨hc, rfl⟩⟩
  have hrMax_pos : 0 < rMax := lt_of_lt_of_le hrMin_pos hrMin_le_max
  have hA_pos : 0 < A := div_pos hrMax_pos hrMin_pos
  have hCk_le : ∀ k ∈ levels,
      ((Ck k).card : ℝ) ≤ (144 * (1 + scale * A / ε)) ^ doublingDim P := by
    intro k _
    by_cases hemp : (Ck k).Nonempty
    · obtain ⟨c₀, hc0⟩ := hemp
      have hs0 := hC_spec c₀ (Finset.mem_filter.1 hc0).1
      have hk0 : T.intLevel c₀ = k := (Finset.mem_filter.1 hc0).2
      have hguard_k : ε * rMin < scale * (32 * (2 : ℝ) ^ k) := hk0 ▸ hs0.2.2.2.2.1
      have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
      have hpack : IsRPacked ((2 : ℝ) ^ k) (Ck k) := by
        rw [isRPacked_iff]
        intro a ha b hb hab
        have hsa := hC_spec a (Finset.mem_filter.1 ha).1
        have hsb := hC_spec b (Finset.mem_filter.1 hb).1
        have hla : T.level a = (k : WithTop ℤ) := by
          rw [← (Finset.mem_filter.1 ha).2]; exact (T.coe_intLevel hsa.1 hsa.2.1).symm
        have hlb : T.level b = (k : WithTop ℤ) := by
          rw [← (Finset.mem_filter.1 hb).2]; exact (T.coe_intLevel hsb.1 hsb.2.1).symm
        exact T.packing a hsa.1 b hsb.1 hab k (hla ▸ le_rfl) (hlb ▸ le_rfl)
      have hball : ((Ck k : Finset P) : Set P) ⊆
          Metric.closedBall q (rMax + 36 * (2 : ℝ) ^ k) := by
        intro c hc
        rw [Finset.mem_coe] at hc
        have hs := hC_spec c (Finset.mem_filter.1 hc).1
        have hk : T.intLevel c = k := (Finset.mem_filter.1 hc).2
        rw [Metric.mem_closedBall, dist_comm]
        exact hk ▸ hs.2.2.2.2.2
      have hstd := standard_packing_lemma h2k_pos (by linarith) hpack hball
      have hratio : 4 * (rMax + 36 * (2 : ℝ) ^ k) / (2 : ℝ) ^ k ≤
          144 * (1 + scale * A / ε) := by
        have hstep1 : rMax / (2 : ℝ) ^ k ≤ 32 * scale * A / ε := by
          have h1 : ε * rMin < (32 * scale) * (2 : ℝ) ^ k := by linarith
          have h2 : rMax * (ε * rMin) ≤ rMax * ((32 * scale) * (2 : ℝ) ^ k) :=
            mul_le_mul_of_nonneg_left h1.le hrMax_pos.le
          rw [div_le_div_iff₀ h2k_pos hε]
          have hA_mul : A * rMin = rMax := div_mul_cancel₀ rMax hrMin_pos.ne'
          nlinarith
        have hEq : 4 * (rMax + 36 * (2 : ℝ) ^ k) / (2 : ℝ) ^ k =
            144 + 4 * (rMax / (2 : ℝ) ^ k) := by field_simp [h2k_pos.ne']; ring
        have hstep2 : 32 * scale * A / ε = 32 * (scale * A / ε) := by ring
        rw [hEq]
        have hA_nonneg : 0 ≤ scale * A / ε := by positivity
        linarith
      exact hstd.trans (Real.rpow_le_rpow (by positivity) hratio (doublingDim_nonneg P))
    · rw [Finset.not_nonempty_iff_eq_empty.1 hemp]
      simp only [Finset.card_empty, Nat.cast_zero]
      positivity
  have hlevels_card : (levels.card : ℝ) ≤ Real.logb 2 (metricSpread P) + 4 := by
    have hcard_eq : levels.card = (kMax - kMin).toNat + 1 := by
      dsimp [levels]; rw [Int.card_Icc]; omega
    have hnonneg : (0 : ℤ) ≤ kMax - kMin := by omega
    have hcast : ((kMax - kMin).toNat : ℝ) = ((kMax - kMin : ℤ) : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg hnonneg
    have hceil : (kMax : ℝ) < Real.logb 2 (metricDiam P) + 1 := Int.ceil_lt_add_one _
    have hfloor : Real.logb 2 (minPairwiseDist P) - 1 <
        (Int.floor (Real.logb 2 (minPairwiseDist P)) : ℝ) := Int.sub_one_lt_floor _
    have hkMin_cast : (kMin : ℝ) = (Int.floor (Real.logb 2 (minPairwiseDist P)) : ℝ) - 1 := by
      dsimp [kMin]; push_cast; ring
    have hlog_div : Real.logb 2 (metricSpread P) =
        Real.logb 2 (metricDiam P) - Real.logb 2 (minPairwiseDist P) := by
      rw [metricSpread_eq]; exact Real.logb_div hdiam_pos.ne' hmin_pos.ne'
    rw [hcard_eq]; push_cast; rw [hcast, Int.cast_sub, hkMin_cast, hlog_div]; linarith
  have hsum_nat : elig.card ≤ ∑ k ∈ levels, (Ck k).card := by
    rw [← hC_card]
    exact (Finset.card_le_card hcover).trans Finset.card_biUnion_le
  have hsum_real : (elig.card : ℝ) ≤ ∑ k ∈ levels, ((Ck k).card : ℝ) := by exact_mod_cast hsum_nat
  calc (elig.card : ℝ)
      ≤ ∑ k ∈ levels, ((Ck k).card : ℝ) := hsum_real
    _ ≤ ∑ _k ∈ levels, (144 * (1 + scale * A / ε)) ^ doublingDim P := Finset.sum_le_sum hCk_le
    _ = (levels.card : ℝ) * (144 * (1 + scale * A / ε)) ^ doublingDim P := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (Real.logb 2 (metricSpread P) + 4) * (144 * (1 + scale * A / ε)) ^ doublingDim P :=
        mul_le_mul_of_nonneg_right hlevels_card (by positivity)
    _ = (144 * (1 + scale * A / ε)) ^ doublingDim P * (Real.logb 2 (metricSpread P) + 4) := by
        ring

/-! ### Monotonicity Helpers and Output-Node Packing Bound -/

private lemma fuel_maxHeapWidth_ge {P : Type*} {m : ℕ}
    (scale : ℝ) (d : Fin m → MetricSpace P) (q : P) (r : Fin m → ℝ) (ε : ℝ) :
    ∀ (fuel : ℕ) (H out : List (BallTree P)) (iters maxW hOps dChecks : ℕ),
      maxW ≤
        (productRangeQueryFuel scale d q r ε fuel H out iters maxW hOps dChecks).maxHeapWidth := by
  intro fuel
  induction fuel with
  | zero =>
    intro H out iters maxW hOps dChecks
    rw [productRangeQueryFuel_zero]; exact le_max_left _ _
  | succ fuel ih =>
    intro H out iters maxW hOps dChecks
    by_cases hnil : H = []
    · subst hnil; rw [productRangeQueryFuel_nil]
    · obtain ⟨u, rest, hpop, _, _⟩ := popMaxRad_eq_some hnil
      by_cases hg : ∃ i : Fin m, scale * u.rad > ε * r i
      · by_cases ha : ∀ i : Fin m, @dist P (d i).toDist q u.pt ≤ (1 + ε) * r i - u.rad
        · rw [productRangeQueryFuel_accept scale d q r ε fuel hpop hg ha]
          exact (le_max_left _ _).trans (ih rest (u :: out) _ _ _ _)
        · cases hu : u with
          | leaf p =>
            rw [hu] at hpop hg ha; rw [BallTree.pt_leaf] at ha
            rw [productRangeQueryFuel_leaf scale d q r ε fuel hpop hg ha]
            exact (le_max_left _ _).trans (ih rest out _ _ _ _)
          | node p rd s l rt =>
            rw [hu] at hpop hg ha
            rw [BallTree.rad_node] at hg; rw [BallTree.pt_node, BallTree.rad_node] at ha
            rw [productRangeQueryFuel_split scale d q r ε fuel hpop hg ha]
            exact (le_max_left _ _).trans ((le_max_left _ _).trans (ih _ out _ _ _ _))
      · rw [productRangeQueryFuel_stop scale d q r ε fuel hpop hg]
        exact le_max_left _ _

private lemma fuel_iterations_ge {P : Type*} {m : ℕ}
    (scale : ℝ) (d : Fin m → MetricSpace P) (q : P) (r : Fin m → ℝ) (ε : ℝ) :
    ∀ (fuel : ℕ) (H out : List (BallTree P)) (iters maxW hOps dChecks : ℕ),
      iters ≤
        (productRangeQueryFuel scale d q r ε fuel H out iters maxW hOps dChecks).iterations := by
  intro fuel
  induction fuel with
  | zero =>
    intro H out iters maxW hOps dChecks
    rw [productRangeQueryFuel_zero]
  | succ fuel ih =>
    intro H out iters maxW hOps dChecks
    by_cases hnil : H = []
    · subst hnil; rw [productRangeQueryFuel_nil]
    · obtain ⟨u, rest, hpop, _, _⟩ := popMaxRad_eq_some hnil
      by_cases hg : ∃ i : Fin m, scale * u.rad > ε * r i
      · by_cases ha : ∀ i : Fin m, @dist P (d i).toDist q u.pt ≤ (1 + ε) * r i - u.rad
        · rw [productRangeQueryFuel_accept scale d q r ε fuel hpop hg ha]
          exact (Nat.le_succ _).trans (ih rest (u :: out) _ _ _ _)
        · cases hu : u with
          | leaf p =>
            rw [hu] at hpop hg ha; rw [BallTree.pt_leaf] at ha
            rw [productRangeQueryFuel_leaf scale d q r ε fuel hpop hg ha]
            exact (Nat.le_succ _).trans (ih rest out _ _ _ _)
          | node p rd s l rt =>
            rw [hu] at hpop hg ha
            rw [BallTree.rad_node] at hg; rw [BallTree.pt_node, BallTree.rad_node] at ha
            rw [productRangeQueryFuel_split scale d q r ε fuel hpop hg ha]
            exact (Nat.le_succ _).trans (ih _ out _ _ _ _)
      · rw [productRangeQueryFuel_stop scale d q r ε fuel hpop hg]

/-- Packing bound for any pairwise-disjoint list `L` of output subtrees within distance
`(1 + ε) * rMax` of `q` whose parents all have radius at least `ε * rMin / 2`. -/
public theorem outNodes_card_le {P : Type*} [Finite P] [Nonempty P] [DecidableEq P]
    {m : ℕ} [NeZero m]
    (d : Fin m → MetricSpace P) (dTree : MetricSpace P)
    (heq_dist : ∀ x y : P, @dist P dTree.toDist x y = @dist P (prodMetric d).toDist x y)
    {S : Finset P} (T : @NetTree P dTree S)
    (q : P) (r : Fin m → ℝ) (hr_pos : ∀ i : Fin m, 0 < r i)
    {ε : ℝ} (hε : 0 < ε) (L : List (BallTree P))
    (hsub : ∀ u ∈ L, u ∈ T.toBallTree.subtrees)
    (hpw : L.Pairwise (fun u v ↦ Disjoint u.pts v.pts))
    (hdist : ∀ u ∈ L, ∀ i : Fin m, @dist P (d i).toDist q u.pt ≤ (1 + ε) * r i)
    (hpar : L.length ≤ 1 ∨
      ∀ u ∈ L, ∃ pu ∈ T.toBallTree.subtrees,
        (∃ s l rt, pu = BallTree.node pu.pt pu.rad s l rt ∧ (u = l ∨ u = rt)) ∧
        ε * Finset.univ.inf' Finset.univ_nonempty r / 2 ≤ pu.rad) :
    (L.length : ℝ) ≤
      (256 * (1 + 1 / ε) *
        (Finset.univ.sup' Finset.univ_nonempty r / Finset.univ.inf' Finset.univ_nonempty r)) ^
        (@doublingDim P dTree) := by
  classical
  let _ : MetricSpace P := dTree
  set rMin := Finset.univ.inf' Finset.univ_nonempty r
  set rMax := Finset.univ.sup' Finset.univ_nonempty r
  set A := rMax / rMin
  obtain ⟨hrMin_pos, hrMin_le_max, _, _⟩ := inf'_pos_le_sup' r hr_pos
  have hA_ge : 1 ≤ A := (one_le_div hrMin_pos).2 hrMin_le_max
  have hWout_ge1 : (1 : ℝ) ≤ (256 * (1 + 1 / ε) * A) ^ doublingDim P :=
    Real.one_le_rpow (by nlinarith [div_pos (by norm_num : (0 : ℝ) < 1) hε]) (doublingDim_nonneg P)
  rcases hpar with hle1 | hpar
  · exact (by exact_mod_cast hle1 : (L.length : ℝ) ≤ 1).trans hWout_ge1
  · have hnd : L.Nodup := nodup_of_pairwise_disjoint hpw
    have hdisj : ∀ a ∈ L.toFinset, ∀ b ∈ L.toFinset, a ≠ b → Disjoint a.pts b.pts :=
      fun a ha b hb hab ↦ pairwise_disjoint_of_mem hpw
        (List.mem_toFinset.1 ha) (List.mem_toFinset.1 hb) hab
    have ⟨hinj, hpack⟩ := T.toBallTree_independent_packing
      (fun u hu ↦ hsub u (List.mem_toFinset.1 hu)) hdisj
      (fun u hu ↦ hpar u (List.mem_toFinset.1 hu))
    have hcard_img : (L.toFinset.image BallTree.pt).card = L.length := by
      rw [Finset.card_image_of_injOn (fun a ha b hb hpt ↦ by
        by_contra hne'; exact hinj a ha b hb hne' hpt), List.toFinset_card_of_nodup hnd]
    have hball : ((L.toFinset.image BallTree.pt : Finset P) : Set P) ⊆
        Metric.closedBall q ((1 + ε) * rMax) := by
      intro p hp
      rw [Finset.mem_coe, Finset.mem_image] at hp
      obtain ⟨u, hu, rfl⟩ := hp
      rw [List.mem_toFinset] at hu
      rw [Metric.mem_closedBall, dist_comm, heq_dist, dist_prodMetric_le_iff]
      intro i
      have h1 := hdist u hu i
      have h2 : r i ≤ rMax := Finset.le_sup' r (Finset.mem_univ i)
      nlinarith
    have hstd := standard_packing_lemma (by positivity) (by nlinarith) hpack hball
    rw [hcard_img] at hstd
    have hratio : 4 * ((1 + ε) * rMax) / (ε * rMin / 2 / 32) = 256 * (1 + 1 / ε) * A := by
      dsimp [A]; field_simp [hrMin_pos.ne', hε.ne']; ring
    rw [hratio] at hstd
    exact hstd

/-- Subtree `nodeCount` monotonicity: any subtree has `nodeCount ≤` the parent tree. -/
public theorem nodeCount_le_of_mem_subtrees {P : Type*} {A B : BallTree P}
    (hAB : A ∈ B.subtrees) : A.nodeCount ≤ B.nodeCount := by
  induction B with
  | leaf _ =>
    rw [BallTree.subtrees_leaf, List.mem_singleton] at hAB
    rw [hAB]
  | node _ _ _ bl br ihl ihr =>
    rw [BallTree.subtrees_node, List.mem_cons, List.mem_append] at hAB
    rw [BallTree.nodeCount_node]
    rcases hAB with rfl | hl | hr
    · rw [BallTree.nodeCount_node]
    · have := ihl hl; omega
    · have := ihr hr; omega

/-! ### Simultaneous Loop Complexity Invariant -/

/-- Loop trace invariant bounding `maxHeapWidth`, `outNodes.length`, `iterations`, `heapOps`,
and `distChecks` simultaneously on `productRangeQueryFuel`. -/
private lemma productRangeQueryFuel_complexity_aux {P : Type*} [Finite P] [Nontrivial P]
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
      let res := productRangeQueryFuel 2 d q r ε fuel H out iters maxW hOps dChecks
      (res.maxHeapWidth : ℝ) ≤ (256 * (1 +
        (Finset.univ.sup' Finset.univ_nonempty r / Finset.univ.inf' Finset.univ_nonempty r) / ε)) ^
        (@doublingDim P dTree) ∧
      (res.outNodes.length : ℝ) ≤ (256 * (1 + 1 / ε) *
        (Finset.univ.sup' Finset.univ_nonempty r / Finset.univ.inf' Finset.univ_nonempty r)) ^
        (@doublingDim P dTree) ∧
      res.iterations ≤ iters + (elig ∩ reach).card ∧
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
  -- Width bound for any heap `H` satisfying the heap invariants.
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
    rw [productRangeQueryFuel_zero]
    simp only [List.append_nil, List.length_nil, max_eq_left (Nat.zero_le _), Nat.sub_self,
      Nat.mul_zero, Nat.zero_mul, Nat.add_zero]
    simp only [List.nil_append] at hpw hHOpar
    exact ⟨hmaxW,
      outNodes_card_le d dTree heq_dist T q r hr_pos hε out houtsub hpw houtfilt hHOpar,
      Nat.le_add_right _ _, le_rfl, le_rfl⟩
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
      rw [productRangeQueryFuel_nil]
      simp only [Nat.sub_self, Nat.mul_zero, Nat.zero_mul, Nat.add_zero]
      simp only [List.nil_append] at hpw hHOpar
      exact ⟨hmaxW,
        outNodes_card_le d dTree heq_dist T q r hr_pos hε out houtsub hpw houtfilt hHOpar,
        Nat.le_add_right _ _, le_rfl, le_rfl⟩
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
      by_cases hguard : ∃ i : Fin m, 2 * u.rad > ε * r i
      · have hu_pos := one_le_nodeCount u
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
        by_cases hacc : ∀ i : Fin m, @dist P (d i).toDist q u.pt ≤ (1 + ε) * r i - u.rad
        · rw [productRangeQueryFuel_accept 2 d q r ε fuel hpop hguard hacc]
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
          have hreach_lt : (elig ∩ (rest.flatMap BallTree.subtrees).toFinset).card + 1 ≤
              (elig ∩ (H.flatMap BallTree.subtrees).toFinset).card := by
            have hss : elig ∩ (rest.flatMap BallTree.subtrees).toFinset ⊂
                elig ∩ (H.flatMap BallTree.subtrees).toFinset := by
              rw [Finset.ssubset_iff_subset_ne]
              refine ⟨?_, ?_⟩
              · intro x hx
                rw [Finset.mem_inter, List.mem_toFinset, List.mem_flatMap] at hx ⊢
                obtain ⟨he, v, hv, hxv⟩ := hx
                exact ⟨he, v, hrest_sub v hv, hxv⟩
              · intro heq
                have hu_in : u ∈ elig ∩ (rest.flatMap BallTree.subtrees).toFinset := by
                  rw [heq]; exact Finset.mem_inter.2 ⟨hu_elig, hu_reach⟩
                rw [Finset.mem_inter, List.mem_toFinset, List.mem_flatMap] at hu_in
                obtain ⟨_, v, hv, huv⟩ := hu_in
                exact hu_not_in_rest v hv huv
            exact Finset.card_lt_card hss
          set res' := productRangeQueryFuel 2 d q r ε fuel rest (u :: out) (iters + 1)
            (max maxW H.length) (hOps + (Nat.log 2 (H.length + 1) + 1)) (dChecks + m)
          have hmW_ge : H.length ≤ res'.maxHeapWidth :=
            (le_max_right maxW H.length).trans
              (fuel_maxHeapWidth_ge 2 d q r ε fuel rest (u :: out) _ _ _ _)
          have hit_ge : iters + 1 ≤ res'.iterations :=
            fuel_iterations_ge 2 d q r ε fuel rest (u :: out) _ _ _ _
          have hlog_le : Nat.log 2 (H.length + 1) ≤ Nat.log 2 (res'.maxHeapWidth + 1) :=
            Nat.log_mono_right (Nat.add_le_add_right hmW_ge 1)
          refine ⟨hih.1, hih.2.1, by omega, ?_, ?_⟩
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
        · cases hu : u with
          | leaf _ => rw [hu, BallTree.isLeaf_leaf] at hu_not_leaf; simp at hu_not_leaf
          | node p rd s l rt =>
            have hpop' : popMaxRad H = some (BallTree.node p rd s l rt, rest) := hu ▸ hpop
            have hg' : ∃ i : Fin m, 2 * rd > ε * r i := by
              rw [hu, BallTree.rad_node] at hguard; exact hguard
            have ha' : ¬ ∀ i : Fin m, @dist P (d i).toDist q p ≤ (1 + ε) * r i - rd := by
              rw [hu, BallTree.pt_node, BallTree.rad_node] at hacc; exact hacc
            rw [productRangeQueryFuel_split 2 d q r ε fuel hpop' hg' ha']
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
            set res' := productRangeQueryFuel 2 d q r ε fuel H' out (iters + 1)
              (max (max maxW H.length) H'.length)
              (hOps + (Nat.log 2 (H.length + 1) + 1) + pushCost) (dChecks + 3 * m)
            have hmW_ge_H : H.length ≤ res'.maxHeapWidth :=
              (le_max_right maxW H.length).trans
                ((le_max_left _ _).trans (fuel_maxHeapWidth_ge 2 d q r ε fuel H' out _ _ _ _))
            have hmW_ge_H' : H'.length ≤ res'.maxHeapWidth :=
              (le_max_right _ H'.length).trans
                (fuel_maxHeapWidth_ge 2 d q r ε fuel H' out _ _ _ _)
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
              fuel_iterations_ge 2 d q r ε fuel H' out _ _ _ _
            refine ⟨hih.1, hih.2.1, by omega, ?_, ?_⟩
            · have h1 := hih.2.2.2.1
              have h2 : res'.iterations - iters = 1 + (res'.iterations - (iters + 1)) := by omega
              have h3 : 3 * (res'.iterations - iters) * (Nat.log 2 (res'.maxHeapWidth + 1) + 1) =
                  3 * (Nat.log 2 (res'.maxHeapWidth + 1) + 1) +
                  3 * (res'.iterations - (iters + 1)) * (Nat.log 2 (res'.maxHeapWidth + 1) + 1) :=
                by rw [h2]; ring
              omega
            · have h1 := hih.2.2.2.2
              have h2 : res'.iterations - iters = 1 + (res'.iterations - (iters + 1)) := by omega
              rw [h2, Nat.mul_add, Nat.mul_one]
              omega
      · rw [productRangeQueryFuel_stop 2 d q r ε fuel hpop hguard]
        push Not at hguard
        simp only [Nat.sub_self, Nat.mul_zero, Nat.zero_mul, Nat.add_zero]
        have hpw_oh : (out ++ H).Pairwise (fun a b ↦ Disjoint a.pts b.pts) :=
          (List.perm_append_comm.pairwise_iff hsymm).1 hpw
        have hoh_sub : ∀ v ∈ out ++ H, v ∈ T.toBallTree.subtrees := fun v hv ↦ by
          rcases List.mem_append.1 hv with hvo | hvH
          · exact houtsub v hvo
          · exact hHsub v hvH
        have hoh_dist : ∀ v ∈ out ++ H, ∀ i : Fin m,
            @dist P (d i).toDist q v.pt ≤ (1 + ε) * r i := by
          intro v hv i
          rcases List.mem_append.1 hv with hvo | hvH
          · exact houtfilt v hvo i
          · have h1 := hHfilt v hvH i
            have h2 : v.rad ≤ u.rad := hmax v hvH
            have h3 : 2 * u.rad ≤ ε * r i := hguard i
            nlinarith [hr_pos i, hε]
        have hoh_par : (out ++ H).length ≤ 1 ∨
            ∀ v ∈ out ++ H, ∃ pv ∈ T.toBallTree.subtrees,
              (∃ s l rt, pv = BallTree.node pv.pt pv.rad s l rt ∧ (v = l ∨ v = rt)) ∧
              ε * rMin / 2 ≤ pv.rad := by
          rcases hHOpar with hle1 | hpar
          · left; simpa [List.length_append, Nat.add_comm] using hle1
          · right; intro v hv; exact hpar v (List.mem_append.2 (List.mem_append.1 hv).symm)
        exact ⟨hmaxW1, outNodes_card_le d dTree heq_dist T q r hr_pos hε (out ++ H)
            hoh_sub hpw_oh hoh_dist hoh_par,
          Nat.le_add_right _ _, le_rfl, le_rfl⟩

/-! ### Public Complexity Bounds: Theorem 4.2 and Single-Metric (`m = 1`) Specialization -/

/-- Combined width, output-subtree count, iteration, and operation-count bounds for
`productRangeQuery` on any `NetTree` built on a metric `dTree` isometric to `prodMetric d`. -/
public theorem productRangeQuery_tree_bounds {P : Type*} [Fintype P] [Nontrivial P]
    {m : ℕ} [NeZero m]
    (d : Fin m → MetricSpace P) (dTree : MetricSpace P)
    (heq_dist : ∀ x y : P, @dist P dTree.toDist x y = @dist P (prodMetric d).toDist x y)
    {S : Finset P} (T : @NetTree P dTree S)
    (q : P) (r : Fin m → ℝ) (hr_pos : ∀ i : Fin m, 0 < r i)
    {ε : ℝ} (hε : 0 < ε) :
    let rMin := Finset.univ.inf' Finset.univ_nonempty r
    let rMax := Finset.univ.sup' Finset.univ_nonempty r
    let A := rMax / rMin
    let res := productRangeQuery d (@NetTree.toBallTree P dTree S T) q r ε
    (res.maxHeapWidth : ℝ) ≤ (256 * (1 + A / ε)) ^ (@doublingDim P dTree) ∧
    (res.outNodes.length : ℝ) ≤ (256 * (1 + 1 / ε) * A) ^ (@doublingDim P dTree) ∧
    (res.iterations : ℝ) ≤
      (288 * (1 + A / ε)) ^ (@doublingDim P dTree) *
        (Real.logb 2 (@metricSpread P dTree _ _) + 4) ∧
    res.heapOps ≤ 1 + 3 * res.iterations * (Nat.log 2 (res.maxHeapWidth + 1) + 1) ∧
    res.distChecks ≤ m + 3 * m * res.iterations := by
  classical
  let _ : MetricSpace P := dTree
  dsimp only
  set rMin := Finset.univ.inf' Finset.univ_nonempty r
  set rMax := Finset.univ.sup' Finset.univ_nonempty r
  set A := rMax / rMin
  obtain ⟨hrMin_pos, hrMin_le_max, hrMax_pos, hA_pos⟩ := inf'_pos_le_sup' r hr_pos
  have hW_ge1 : (1 : ℝ) ≤ (256 * (1 + A / ε)) ^ doublingDim P :=
    Real.one_le_rpow (by nlinarith [div_pos hA_pos hε]) (doublingDim_nonneg P)
  let elig : Finset (BallTree P) :=
    (T.toBallTree.subtrees.toFinset).filter fun u ↦
      u.isLeaf = false ∧
      (∀ i : Fin m, @dist P (d i).toDist q u.pt ≤ r i + u.rad) ∧
      (∃ i : Fin m, 2 * u.rad > ε * r i)
  have helig := eligible_internal_card_le d dTree heq_dist T q r hr_pos hε
    (by norm_num : (0 : ℝ) < 2) elig fun u hu ↦ by
      have hf := Finset.mem_filter.1 hu
      exact ⟨List.mem_toFinset.1 hf.1, hf.2⟩
  have h288 : (144 * (1 + 2 * A / ε)) ^ doublingDim P ≤ (288 * (1 + A / ε)) ^ doublingDim P := by
    have hbase : 144 * (1 + 2 * A / ε) ≤ 288 * (1 + A / ε) := by
      have h2A : 2 * A / ε = 2 * (A / ε) := by ring
      linarith
    exact Real.rpow_le_rpow (by positivity) hbase (doublingDim_nonneg P)
  have hlog_ge : 0 ≤ Real.logb 2 (metricSpread P) + 4 := by
    have := Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) (one_le_metricSpread P)
    linarith
  by_cases hroot : ∀ i : Fin m, @dist P (d i).toDist q T.toBallTree.pt ≤ r i + T.toBallTree.rad
  · rw [productRangeQuery_eq_of_root d T.toBallTree q r ε hroot]
    have hloop := productRangeQueryFuel_complexity_aux d dTree heq_dist T q r hr_pos hε elig
      (fun u hu hnl hf hg ↦ Finset.mem_filter.2 ⟨List.mem_toFinset.2 hu, hnl, hf, hg⟩)
      T.toBallTree.nodeCount [T.toBallTree] [] 0 1 1 m 0
      (by simp)
      (fun u hu ↦ by
        simp only [List.mem_singleton] at hu; rw [hu]; exact BallTree.self_mem_subtrees _)
      (fun _ hu ↦ by simp at hu)
      (by simp)
      (fun u hu i ↦ by simp only [List.mem_singleton] at hu; rw [hu]; exact hroot i)
      (fun _ hu ↦ by simp at hu)
      (Or.inl le_rfl) (Or.inl le_rfl) (by exact_mod_cast hW_ge1)
    refine ⟨hloop.1, hloop.2.1, ?_, by simpa using hloop.2.2.2.1, by simpa using hloop.2.2.2.2⟩
    have hit_le : ((productRangeQueryFuel 2 d q r ε T.toBallTree.nodeCount
        [T.toBallTree] [] 0 1 1 m).iterations : ℝ) ≤ (elig.card : ℝ) := by
      have h1 : (productRangeQueryFuel 2 d q r ε T.toBallTree.nodeCount
          [T.toBallTree] [] 0 1 1 m).iterations ≤
          (elig ∩ ([T.toBallTree].flatMap BallTree.subtrees).toFinset).card := by
        simpa using hloop.2.2.1
      exact_mod_cast h1.trans (Finset.card_le_card Finset.inter_subset_left)
    exact hit_le.trans (helig.trans (mul_le_mul_of_nonneg_right h288 hlog_ge))
  · rw [productRangeQuery_eq_of_not_root d T.toBallTree q r ε hroot]
    dsimp only
    simp only [List.length_nil, Nat.cast_zero]
    exact ⟨by positivity, by positivity, mul_nonneg (by positivity) hlog_ge, by omega, by omega⟩

/-- **Theorem 4.2 (`main.tex:547-560`)**:
An `m`-metric product range query `(q, r₁, ..., r_m, ε)` on a single greedy tree built under
`prodMetric d` runs in total time
`12 * (288 * (1 + A / ε)) ^ (4 * δ) * (log₂ Δ + 4) + k = 2^{O(δ)} (1 + A / ε)^{O(δ)} log Δ + k`,
where `δ = ∑ i, δ_i`, `A = r_max / r_min`, `Δ = metricSpread (prodMetric d)`, and `k` is the
exact output size `outputPoints.card`. -/
public theorem productRangeQuery_time_le {P : Type*} [Fintype P] [Nontrivial P] [DecidableEq P]
    {m : ℕ} [NeZero m] (d : Fin m → MetricSpace P)
    {S : Finset P} (T : @NetTree P (prodMetric d) S)
    (q : P) (r : Fin m → ℝ) (hr_pos : ∀ i : Fin m, 0 < r i)
    {ε : ℝ} (hε : 0 < ε) :
    let rMin := Finset.univ.inf' Finset.univ_nonempty r
    let rMax := Finset.univ.sup' Finset.univ_nonempty r
    let A := rMax / rMin
    let δ := ∑ i : Fin m, @doublingDim P (d i)
    let res := productRangeQuery d (@NetTree.toBallTree P (prodMetric d) S T) q r ε
    (res.totalWork : ℝ) ≤
      12 * (288 * (1 + A / ε)) ^ (4 * δ) *
        (Real.logb 2 (@metricSpread P (prodMetric d) _ _) + 4) + (res.outputPoints.card : ℝ) := by
  let _ : MetricSpace P := prodMetric d
  dsimp only
  set rMin := Finset.univ.inf' Finset.univ_nonempty r
  set rMax := Finset.univ.sup' Finset.univ_nonempty r
  set A := rMax / rMin
  set δ := ∑ i : Fin m, @doublingDim P (d i)
  set B : ℝ := 288 * (1 + A / ε)
  set res := productRangeQuery d T.toBallTree q r ε
  obtain ⟨hrMin_pos, hrMin_le_max, hrMax_pos, hA_pos⟩ := inf'_pos_le_sup' r hr_pos
  have hB_ge : 288 ≤ B := by dsimp [B]; nlinarith [div_pos hA_pos hε]
  have hδ_ge_m : (m : ℝ) ≤ δ := by
    have h1 : ∀ i : Fin m, (1 : ℝ) ≤ @doublingDim P (d i) := fun i ↦ @one_le_doublingDim P (d i) _ _
    have h2 : ∑ _i : Fin m, (1 : ℝ) ≤ ∑ i : Fin m, @doublingDim P (d i) :=
      Finset.sum_le_sum fun i _ ↦ h1 i
    simpa using h2
  have hδ_nonneg : 0 ≤ δ := by linarith [Nat.cast_nonneg (α := ℝ) m]
  have hdim_le : @doublingDim P (prodMetric d) ≤ 2 * δ := doublingDim_prodMetric_le d
  have hB2_ge1 : 1 ≤ B ^ (2 * δ) := Real.one_le_rpow (by linarith) (by linarith)
  have hm_le_B2 : (m : ℝ) ≤ B ^ (2 * δ) := by
    have hm_le_2m : (m : ℝ) ≤ (2 : ℝ) ^ m := by exact_mod_cast (Nat.lt_two_pow_self (n := m)).le
    have h2m_rpow : (2 : ℝ) ^ m = (2 : ℝ) ^ (m : ℝ) := (Real.rpow_natCast 2 m).symm
    have h2_le_B : (2 : ℝ) ^ (m : ℝ) ≤ B ^ (2 * δ) :=
      (Real.rpow_le_rpow (by norm_num) (by linarith) (Nat.cast_nonneg m)).trans
        (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))
    linarith
  have hbounds := productRangeQuery_tree_bounds d (prodMetric d) (fun _ _ ↦ rfl) T q r hr_pos hε
  have hW_le : (res.maxHeapWidth : ℝ) ≤ B ^ (2 * δ) := by
    have h1 : (256 * (1 + A / ε)) ^ (@doublingDim P (prodMetric d)) ≤
        B ^ (@doublingDim P (prodMetric d)) :=
      Real.rpow_le_rpow (by positivity) (by dsimp [B]; nlinarith [div_pos hA_pos hε])
        (@doublingDim_nonneg P (prodMetric d) _ _)
    have h2 : B ^ (@doublingDim P (prodMetric d)) ≤ B ^ (2 * δ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) hdim_le
    exact hbounds.1.trans (h1.trans h2)
  have hlog_ge4 : 4 ≤ Real.logb 2 (@metricSpread P (prodMetric d) _ _) + 4 := by
    have := Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) (@one_le_metricSpread P (prodMetric d) _ _)
    linarith
  have hI_le : (res.iterations : ℝ) ≤
      B ^ (2 * δ) * (Real.logb 2 (@metricSpread P (prodMetric d) _ _) + 4) := by
    have h1 : B ^ (@doublingDim P (prodMetric d)) ≤ B ^ (2 * δ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) hdim_le
    exact hbounds.2.2.1.trans (mul_le_mul_of_nonneg_right h1 (by linarith))
  have hcorr := productRangeQuery_correct d T.toBallTree T.toBallTree_nodup
    (fun u hu x hx i ↦ by
      have h1 := ((BallTree.isGreedyBallTree_iff.1 T.toBallTree_isGreedyBallTree).2 u hu).2.2.1 x hx
      exact (dist_le_dist_prodMetric d i u.pt x).trans h1)
    q r (fun i ↦ (hr_pos i).le) hε.le
  have hout_eq : (res.outputSize : ℝ) = (res.outputPoints.card : ℝ) := by
    exact_mod_cast hcorr.2.2.2.symm
  have hlogW_le : ((Nat.log 2 (res.maxHeapWidth + 1) + 1 : ℕ) : ℝ) ≤ 2 * B ^ (2 * δ) := by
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
  have hDchk_real : (res.distChecks : ℝ) ≤ (m : ℝ) + 3 * (m : ℝ) * (res.iterations : ℝ) := by
    exact_mod_cast hbounds.2.2.2.2
  have hB4 : B ^ (2 * δ) * B ^ (2 * δ) = B ^ (4 * δ) := by
    rw [← Real.rpow_add (by linarith)]; congr 1; ring
  have hprod1 : (res.iterations : ℝ) * ((Nat.log 2 (res.maxHeapWidth + 1) + 1 : ℕ) : ℝ) ≤
      2 * B ^ (4 * δ) * (Real.logb 2 (@metricSpread P (prodMetric d) _ _) + 4) := by
    calc (res.iterations : ℝ) * ((Nat.log 2 (res.maxHeapWidth + 1) + 1 : ℕ) : ℝ)
        ≤ (B ^ (2 * δ) * (Real.logb 2 (@metricSpread P (prodMetric d) _ _) + 4)) *
            (2 * B ^ (2 * δ)) := mul_le_mul hI_le hlogW_le (by positivity) (by positivity)
      _ = 2 * (B ^ (2 * δ) * B ^ (2 * δ)) *
            (Real.logb 2 (@metricSpread P (prodMetric d) _ _) + 4) := by ring
      _ = 2 * B ^ (4 * δ) * (Real.logb 2 (@metricSpread P (prodMetric d) _ _) + 4) := by rw [hB4]
  have hprod2 : (m : ℝ) * (res.iterations : ℝ) ≤
      B ^ (4 * δ) * (Real.logb 2 (@metricSpread P (prodMetric d) _ _) + 4) := by
    calc (m : ℝ) * (res.iterations : ℝ)
        ≤ B ^ (2 * δ) * (B ^ (2 * δ) * (Real.logb 2 (@metricSpread P (prodMetric d) _ _) + 4)) :=
          mul_le_mul hm_le_B2 hI_le (by positivity) (by positivity)
      _ = (B ^ (2 * δ) * B ^ (2 * δ)) *
            (Real.logb 2 (@metricSpread P (prodMetric d) _ _) + 4) := by ring
      _ = B ^ (4 * δ) * (Real.logb 2 (@metricSpread P (prodMetric d) _ _) + 4) := by rw [hB4]
  have hB4_ge : B ^ (2 * δ) ≤ B ^ (4 * δ) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have hbase_le : 1 + (m : ℝ) ≤
      2 * B ^ (4 * δ) * (Real.logb 2 (@metricSpread P (prodMetric d) _ _) + 4) := by
    have h1 : 1 + (m : ℝ) ≤ 2 * B ^ (4 * δ) := by linarith
    have h2 : 0 ≤ B ^ (4 * δ) := by positivity
    nlinarith
  have htot : (res.totalWork : ℝ) =
      (res.heapOps : ℝ) + (res.distChecks : ℝ) + (res.outputSize : ℝ) := by
    rw [QueryResult.totalWork_eq]; push_cast; ring
  rw [htot, hout_eq]
  linarith

/-- **Theorem 4.2 (`main.tex:547-560`, in terms of `Δ = max_i Δ_i`)**:
Same query time bound with `Δ` set to the maximum coordinate spread. -/
public theorem productRangeQuery_time_le_maxSpread {P : Type*} [Fintype P] [Nontrivial P]
    [DecidableEq P] {m : ℕ} [NeZero m] (d : Fin m → MetricSpace P)
    {S : Finset P} (T : @NetTree P (prodMetric d) S)
    (q : P) (r : Fin m → ℝ) (hr_pos : ∀ i : Fin m, 0 < r i)
    {ε : ℝ} (hε : 0 < ε) :
    let rMin := Finset.univ.inf' Finset.univ_nonempty r
    let rMax := Finset.univ.sup' Finset.univ_nonempty r
    let A := rMax / rMin
    let δ := ∑ i : Fin m, @doublingDim P (d i)
    let Δ := Finset.univ.sup' Finset.univ_nonempty (fun i : Fin m ↦ @metricSpread P (d i) _ _)
    let res := productRangeQuery d (@NetTree.toBallTree P (prodMetric d) S T) q r ε
    (res.totalWork : ℝ) ≤
      12 * (288 * (1 + A / ε)) ^ (4 * δ) * (Real.logb 2 Δ + 4) + (res.outputPoints.card : ℝ) := by
  dsimp only
  have hbase := productRangeQuery_time_le d T q r hr_pos hε
  have hsp := metricSpread_prodMetric_le_sup d
  have hpos : 0 < @metricSpread P (prodMetric d) _ _ :=
    lt_of_lt_of_le zero_lt_one (@one_le_metricSpread P (prodMetric d) _ _)
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hpos hsp
  have hrMin_pos : 0 < Finset.univ.inf' Finset.univ_nonempty r := by
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty r
    exact hi ▸ hr_pos i
  have hrMax_pos : 0 < Finset.univ.sup' Finset.univ_nonempty r :=
    lt_of_lt_of_le hrMin_pos ((Finset.inf'_le r (Finset.mem_univ (0 : Fin m))).trans
      (Finset.le_sup' r (Finset.mem_univ (0 : Fin m))))
  have hA_pos : 0 < Finset.univ.sup' Finset.univ_nonempty r /
      Finset.univ.inf' Finset.univ_nonempty r := div_pos hrMax_pos hrMin_pos
  have hcoef : 0 ≤ 12 * (288 * (1 + (Finset.univ.sup' Finset.univ_nonempty r /
      Finset.univ.inf' Finset.univ_nonempty r) / ε)) ^
      (4 * ∑ i : Fin m, @doublingDim P (d i)) := by positivity
  have hmul := mul_le_mul_of_nonneg_left (by linarith :
    Real.logb 2 (@metricSpread P (prodMetric d) _ _) + 4 ≤
      Real.logb 2 (Finset.univ.sup' Finset.univ_nonempty
        (fun i : Fin m ↦ @metricSpread P (d i) _ _)) + 4) hcoef
  linarith

/-- **Theorem 4.2 (`main.tex:547-560`, diameter-doubling form)**:
Same query time bound parameterized by `δ = ∑ i, diamDoublingDim (d i)`. -/
public theorem productRangeQuery_time_le_diam {P : Type*} [Fintype P] [Nontrivial P]
    [DecidableEq P] {m : ℕ} [NeZero m] (d : Fin m → MetricSpace P)
    {S : Finset P} (T : @NetTree P (prodMetric d) S)
    (q : P) (r : Fin m → ℝ) (hr_pos : ∀ i : Fin m, 0 < r i)
    {ε : ℝ} (hε : 0 < ε) :
    let rMin := Finset.univ.inf' Finset.univ_nonempty r
    let rMax := Finset.univ.sup' Finset.univ_nonempty r
    let A := rMax / rMin
    let δ := ∑ i : Fin m, @diamDoublingDim P (d i)
    let res := productRangeQuery d (@NetTree.toBallTree P (prodMetric d) S T) q r ε
    (res.totalWork : ℝ) ≤
      12 * (288 * (1 + A / ε)) ^ (8 * δ) *
        (Real.logb 2 (@metricSpread P (prodMetric d) _ _) + 4) + (res.outputPoints.card : ℝ) := by
  dsimp only
  have hbase := productRangeQuery_time_le d T q r hr_pos hε
  obtain ⟨_, _, _, hA_pos⟩ := inf'_pos_le_sup' r hr_pos
  have hdim_sum : ∑ i : Fin m, @doublingDim P (d i) ≤
      2 * ∑ i : Fin m, @diamDoublingDim P (d i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ @doublingDim_le_two_mul_diamDoublingDim P (d i) _ _
  have hB : 1 ≤ 288 * (1 + (Finset.univ.sup' Finset.univ_nonempty r /
      Finset.univ.inf' Finset.univ_nonempty r) / ε) := by nlinarith [div_pos hA_pos hε]
  have hpow := Real.rpow_le_rpow_of_exponent_le hB (show 4 * ∑ i : Fin m, @doublingDim P (d i) ≤
    8 * ∑ i : Fin m, @diamDoublingDim P (d i) by linarith)
  have hlog : 0 ≤ Real.logb 2 (@metricSpread P (prodMetric d) _ _) + 4 := by
    have hsp :=
      Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) (@one_le_metricSpread P (prodMetric d) _ _)
    linarith
  nlinarith

/-- **Theorem 4.2 (diameter-doubling form, `Δ = max_i Δ_i`)**:
Same query time bound with `δ = ∑ i, diamDoublingDim (d i)` and `Δ = max_i Δ_i`. -/
public theorem productRangeQuery_time_le_maxSpread_diam {P : Type*} [Fintype P] [Nontrivial P]
    [DecidableEq P] {m : ℕ} [NeZero m] (d : Fin m → MetricSpace P)
    {S : Finset P} (T : @NetTree P (prodMetric d) S)
    (q : P) (r : Fin m → ℝ) (hr_pos : ∀ i : Fin m, 0 < r i)
    {ε : ℝ} (hε : 0 < ε) :
    let rMin := Finset.univ.inf' Finset.univ_nonempty r
    let rMax := Finset.univ.sup' Finset.univ_nonempty r
    let A := rMax / rMin
    let δ := ∑ i : Fin m, @diamDoublingDim P (d i)
    let Δ := Finset.univ.sup' Finset.univ_nonempty (fun i : Fin m ↦ @metricSpread P (d i) _ _)
    let res := productRangeQuery d (@NetTree.toBallTree P (prodMetric d) S T) q r ε
    (res.totalWork : ℝ) ≤
      12 * (288 * (1 + A / ε)) ^ (8 * δ) * (Real.logb 2 Δ + 4) + (res.outputPoints.card : ℝ) := by
  dsimp only
  have hbase := productRangeQuery_time_le_diam d T q r hr_pos hε
  have hsp := metricSpread_prodMetric_le_sup d
  have hpos : 0 < @metricSpread P (prodMetric d) _ _ :=
    lt_of_lt_of_le zero_lt_one (@one_le_metricSpread P (prodMetric d) _ _)
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hpos hsp
  obtain ⟨_, _, _, hA_pos⟩ := inf'_pos_le_sup' r hr_pos
  have hcoef : 0 ≤ 12 * (288 * (1 + (Finset.univ.sup' Finset.univ_nonempty r /
      Finset.univ.inf' Finset.univ_nonempty r) / ε)) ^
      (8 * ∑ i : Fin m, @diamDoublingDim P (d i)) := by positivity
  nlinarith [mul_le_mul_of_nonneg_left (by linarith :
    Real.logb 2 (@metricSpread P (prodMetric d) _ _) + 4 ≤
      Real.logb 2 (Finset.univ.sup' Finset.univ_nonempty
        (fun i : Fin m ↦ @metricSpread P (d i) _ _)) + 4) hcoef]

/-! ### Single-Metric (`m = 1`) Specialization for Section 3 (`main.tex:366-367`) -/

/-- **Single-metric range search bounds (`main.tex:366-367`, `m = 1`)**:
Querying a single greedy tree `T : @NetTree P d₀ S` with `(q, r₀, ε)` returns a pairwise-disjoint
collection of at most `(256 * (1 + 1 / ε)) ^ δ₀` subtrees of `T.toBallTree` covering
`exactProductRange` and contained in `approxProductRange`, in search time
`res.heapOps + res.distChecks ≤ 12 * (288 * (1 + 1 / ε)) ^ (2 * δ₀) * (log₂ Δ₀ + 4)`. -/
public theorem singleMetricQuery_bounds {P : Type*} [Fintype P] [Nontrivial P] [DecidableEq P]
    (d₀ : MetricSpace P) {S : Finset P} (T : @NetTree P d₀ S)
    (q : P) {r₀ ε : ℝ} (hr₀ : 0 < r₀) (hε : 0 < ε) :
    let res := productRangeQuery (fun _ : Fin 1 ↦ d₀) (@NetTree.toBallTree P d₀ S T)
      q (fun _ ↦ r₀) ε
    (∀ u ∈ res.outNodes, u ∈ (@NetTree.toBallTree P d₀ S T).subtrees) ∧
    res.outNodes.Pairwise (fun u v ↦ Disjoint u.pts v.pts) ∧
    IsApproxProductRangeOutput (fun _ : Fin 1 ↦ d₀) S q (fun _ ↦ r₀) ε res.outputPoints ∧
    res.outputPoints.card = res.outputSize ∧
    (res.outNodes.length : ℝ) ≤ (256 * (1 + 1 / ε)) ^ (@doublingDim P d₀) ∧
    ((res.heapOps + res.distChecks : ℕ) : ℝ) ≤
      12 * (288 * (1 + 1 / ε)) ^ (2 * @doublingDim P d₀) *
        (Real.logb 2 (@metricSpread P d₀ _ _) + 4) := by
  let _ : MetricSpace P := d₀
  dsimp only
  have heq_dist : ∀ x y : P,
      @dist P d₀.toDist x y = @dist P (prodMetric (fun _ : Fin 1 ↦ d₀)).toDist x y := by
    intro x y
    rw [dist_prodMetric_eq_sup']
    simp
  have hcorr := productRangeQuery_correct (fun _ : Fin 1 ↦ d₀) T.toBallTree T.toBallTree_nodup
    (fun u hu x hx _ ↦
      ((BallTree.isGreedyBallTree_iff.1 T.toBallTree_isGreedyBallTree).2 u hu).2.2.1 x hx)
    q (fun _ ↦ r₀) (fun _ ↦ hr₀.le) hε.le
  rw [T.toBallTree_pts] at hcorr
  have htr := productRangeQuery_tree_bounds (fun _ : Fin 1 ↦ d₀) d₀ heq_dist T q (fun _ ↦ r₀)
    (fun _ ↦ hr₀) hε
  have hinf : Finset.univ.inf' Finset.univ_nonempty (fun _ : Fin 1 ↦ r₀) = r₀ := by simp
  have hsup : Finset.univ.sup' Finset.univ_nonempty (fun _ : Fin 1 ↦ r₀) = r₀ := by simp
  have hA1 : Finset.univ.sup' Finset.univ_nonempty (fun _ : Fin 1 ↦ r₀) /
      Finset.univ.inf' Finset.univ_nonempty (fun _ : Fin 1 ↦ r₀) = 1 := by
    rw [hinf, hsup, div_self hr₀.ne']
  simp only [hA1, mul_one] at htr
  refine ⟨hcorr.1, hcorr.2.1, hcorr.2.2.1, hcorr.2.2.2, htr.2.1, ?_⟩
  set B : ℝ := 288 * (1 + 1 / ε)
  set δ₀ : ℝ := doublingDim P
  set res := productRangeQuery (fun _ : Fin 1 ↦ d₀) T.toBallTree q (fun _ ↦ r₀) ε
  have hB_ge : 288 ≤ B := by dsimp [B]; nlinarith [div_pos (by norm_num : (0 : ℝ) < 1) hε]
  have hδ₀_nonneg : 0 ≤ δ₀ := doublingDim_nonneg P
  have hB_ge1 : 1 ≤ B ^ δ₀ := Real.one_le_rpow (by linarith) hδ₀_nonneg
  have hW_le : (res.maxHeapWidth : ℝ) ≤ B ^ δ₀ := by
    have h1 : (256 * (1 + 1 / ε)) ^ δ₀ ≤ B ^ δ₀ :=
      Real.rpow_le_rpow (by positivity)
        (by dsimp [B]; nlinarith [div_pos (by norm_num : (0 : ℝ) < 1) hε]) hδ₀_nonneg
    exact htr.1.trans h1
  have hlog_ge4 : 4 ≤ Real.logb 2 (metricSpread P) + 4 := by
    have := Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) (one_le_metricSpread P)
    linarith
  have hlogW_le : ((Nat.log 2 (res.maxHeapWidth + 1) + 1 : ℕ) : ℝ) ≤ 2 * B ^ δ₀ := by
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
    exact_mod_cast htr.2.2.2.1
  have hDchk_real : (res.distChecks : ℝ) ≤ 1 + 3 * (res.iterations : ℝ) := by
    have h1 : res.distChecks ≤ 1 + 3 * res.iterations := by
      have := htr.2.2.2.2; omega
    exact_mod_cast h1
  have hB2 : B ^ δ₀ * B ^ δ₀ = B ^ (2 * δ₀) := by
    rw [← Real.rpow_add (by linarith)]; congr 1; ring
  have hB2_ge : B ^ δ₀ ≤ B ^ (2 * δ₀) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have hprod : (res.iterations : ℝ) * ((Nat.log 2 (res.maxHeapWidth + 1) + 1 : ℕ) : ℝ) ≤
      2 * B ^ (2 * δ₀) * (Real.logb 2 (metricSpread P) + 4) := by
    calc (res.iterations : ℝ) * ((Nat.log 2 (res.maxHeapWidth + 1) + 1 : ℕ) : ℝ)
        ≤ (B ^ δ₀ * (Real.logb 2 (metricSpread P) + 4)) * (2 * B ^ δ₀) :=
          mul_le_mul htr.2.2.1 hlogW_le (by positivity) (by positivity)
      _ = 2 * (B ^ δ₀ * B ^ δ₀) * (Real.logb 2 (metricSpread P) + 4) := by ring
      _ = 2 * B ^ (2 * δ₀) * (Real.logb 2 (metricSpread P) + 4) := by rw [hB2]
  have hI_le2 : (res.iterations : ℝ) ≤ B ^ (2 * δ₀) * (Real.logb 2 (metricSpread P) + 4) :=
    htr.2.2.1.trans (mul_le_mul_of_nonneg_right hB2_ge (by linarith))
  have h2_le : (2 : ℝ) ≤ 2 * B ^ (2 * δ₀) * (Real.logb 2 (metricSpread P) + 4) := by
    have h0 : 0 ≤ B ^ (2 * δ₀) := by positivity
    nlinarith
  push_cast
  linarith

end Papers.arxiv_2603_22500
