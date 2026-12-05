module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Indraveni Chebolu, Arnab Mallick, Ch A S
   Murty, Seema Pangal, B S Rajpurohit, Harmesh Rana, "Adaptive Black-Box Exactness Barriers for
   Nearest-Source Girth Estimation in CONGEST", arXiv:2608.17358,
   https://arxiv.org/abs/2608.17358. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_17358.HardFamily

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-!
# Exact Witnesses, Antipodal Crowding, and 2-Core on `H_t`

This module formalizes Section 3.2, Section 3.3 (Lemma 3), and Remark 1 of arXiv:2608.17358:

- **Lemma 2 (`lem:unique-witness`)**: for every source `s` and every valid BFS tree on `H_t`,
  every non-antipodal edge is a parent-child edge, while the antipodal edge `e_i` is not a
  parent-child edge and yields witness value `g_t + 2 δ(s)`.
- **Corollary 1 (`cor:cycle-source`)**: `Estimate(H_t, S, k) = g_t` if and only if some cycle
  vertex `c_i ∈ S` is retained at both endpoints of its antipodal edge `e_i`.
- **Lemma 3 (`lem:crowding`)**: at either antipodal endpoint `x` of a cycle vertex `s = c_i`,
  at least `N_t = (4t - 1) 2^t ≥ n_t / 3` vertices are strictly closer to `x` than `s`.
- **Remark 1 (`rem:notgeneral`)**: the 2-core of `H_t` is precisely the unique cycle `C_t`.
-/

public section

namespace Papers.arxiv_2608_17358

open SimpleGraph

/-! ### Lemma 2 & Corollary 1: Unique witness edge and exact cycle-source characterization -/

section UniqueWitness

private def inTreeSubtree (r u : ℕ) : Prop :=
  ∃ k : ℕ, u / 2 ^ k = r

private lemma inTreeSubtree_self (r : ℕ) : inTreeSubtree r r :=
  ⟨0, by simp⟩

private lemma not_inTreeSubtree_zero {r : ℕ} (hr : 1 ≤ r) : ¬ inTreeSubtree r 0 := by
  rintro ⟨k, hk⟩
  simp at hk
  omega

private lemma inTreeSubtree_div_two_iff {r u : ℕ} (hne : u ≠ r) :
    inTreeSubtree r u ↔ inTreeSubtree r (u / 2) := by
  constructor
  · rintro ⟨k, hk⟩
    cases k with
    | zero =>
      simp only [pow_zero, Nat.div_one] at hk
      exact absurd hk hne
    | succ k =>
      refine ⟨k, ?_⟩
      rw [Nat.div_div_eq_div_mul, ← pow_succ']
      exact hk
  · rintro ⟨k, hk⟩
    refine ⟨k + 1, ?_⟩
    rw [pow_succ', ← Nat.div_div_eq_div_mul]
    exact hk

private lemma not_inTreeSubtree_parent {r : ℕ} (hr : 1 ≤ r) :
    ¬ inTreeSubtree r (r / 2) := by
  rintro ⟨k, hk⟩
  have hle : (r / 2) / 2 ^ k ≤ r / 2 := Nat.div_le_self _ _
  omega

private lemma tree_edge_cut {t : ℕ} (j : Fin (8 * t + 1)) (r : Fin (2 ^ t)) (hr : 1 ≤ r.val) :
    let u : HardVertex t := ⟨j, ⟨r.val / 2, lt_of_le_of_lt (Nat.div_le_self _ _) r.isLt⟩⟩
    let v : HardVertex t := ⟨j, r⟩
    let S : Set (HardVertex t) := {w | w.anchor = j ∧ inTreeSubtree r.val w.treeIdx.val}
    v ∈ S ∧ u ∉ S ∧
      ∀ a b : HardVertex t, (hardGraph t).Adj a b →
        ((a ∈ S ∧ b ∉ S) → a = v ∧ b = u) := by
  intro u v S
  refine ⟨⟨rfl, inTreeSubtree_self r.val⟩, fun h ↦ not_inTreeSubtree_parent hr h.2, ?_⟩
  intro a b hadj ⟨haS, hbS⟩
  rw [hardGraph_adj_iff] at hadj
  rcases hadj with ⟨ha0, _, _⟩ | ⟨hanc, ⟨_, h2⟩ | ⟨_, h2⟩⟩
  · exact absurd (ha0 ▸ haS.2) (not_inTreeSubtree_zero hr)
  · by_cases har : a.treeIdx.val = r.val
    · have ha_eq : a = v := HardVertex.ext haS.1 (Fin.ext har)
      have hb_eq : b = u :=
        HardVertex.ext (hanc.symm.trans haS.1) (Fin.ext (h2.symm.trans (by rw [har])))
      exact ⟨ha_eq, hb_eq⟩
    · exfalso
      have hb_sub : inTreeSubtree r.val b.treeIdx.val := by
        rw [← h2]
        exact (inTreeSubtree_div_two_iff har).mp haS.2
      exact hbS ⟨hanc.symm.trans haS.1, hb_sub⟩
  · exfalso
    by_cases hbr : b.treeIdx.val = r.val
    · exact hbS ⟨hanc.symm.trans haS.1, hbr ▸ inTreeSubtree_self r.val⟩
    · have hb_sub : inTreeSubtree r.val b.treeIdx.val :=
        (inTreeSubtree_div_two_iff hbr).mpr (h2 ▸ haS.2)
      exact hbS ⟨hanc.symm.trans haS.1, hb_sub⟩

private lemma walk_crosses_cut {V : Type*} {G : SimpleGraph V} {S : Set V} {u v : V}
    (hcut : ∀ a b, G.Adj a b → a ∈ S → b ∉ S → a = v ∧ b = u) :
    ∀ {x y : V} (w : G.Walk x y), x ∈ S → y ∉ S →
      ∃ (w₁ : G.Walk x v) (w₂ : G.Walk u y), w₁.length + 1 + w₂.length = w.length := by
  intro x y w
  induction w with
  | nil => intro hx hy; exact absurd hx hy
  | @cons a b z hadj tail ih =>
    intro ha hz
    by_cases hb : b ∈ S
    · obtain ⟨w₁, w₂, hlen⟩ := ih hb hz
      exact ⟨Walk.cons hadj w₁, w₂, by simp only [Walk.length_cons]; omega⟩
    · obtain ⟨rfl, rfl⟩ := hcut a b hadj ha hb
      exact ⟨Walk.nil, tail, by simp only [Walk.length_nil, Walk.length_cons]; omega⟩

/-- Every tree edge of `H_t` is a parent-child edge in every valid BFS tree rooted at `s`. -/
lemma hardGraph_tree_edge_is_parent {t : ℕ} (ht : 1 ≤ t) (p : BFSParents (hardGraph t))
    (s : HardVertex t) (j : Fin (8 * t + 1)) (r : Fin (2 ^ t)) (hr : 1 ≤ r.val) :
    let u : HardVertex t := ⟨j, ⟨r.val / 2, lt_of_le_of_lt (Nat.div_le_self _ _) r.isLt⟩⟩
    let v : HardVertex t := ⟨j, r⟩
    p.parent s u = some v ∨ p.parent s v = some u := by
  intro u v
  let S : Set (HardVertex t) := {w | w.anchor = j ∧ inTreeSubtree r.val w.treeIdx.val}
  have ⟨hvS, huS, hcut⟩ := tree_edge_cut j r hr
  have hcut' : ∀ a b, (hardGraph t).Adj a b → a ∈ S → b ∉ S → a = v ∧ b = u :=
    fun a b hadj ha hb ↦ hcut a b hadj ⟨ha, hb⟩
  have hcut_rev : ∀ a b, (hardGraph t).Adj a b → a ∈ Sᶜ → b ∉ Sᶜ → a = u ∧ b = v := by
    intro a b hadj ha hb
    have hbS : b ∈ S := not_not.mp hb
    have ⟨h1, h2⟩ := hcut b a hadj.symm ⟨hbS, ha⟩
    exact ⟨h2, h1⟩
  by_cases hsS : s ∈ S
  · left
    have hus : u ≠ s := by intro h; rw [← h] at hsS; exact huS hsS
    refine p.parent_eq_some_of_unique_pred ((hardGraph_connected ht) s u) hus ?_
    intro w hadj hdist
    have hdw : (hardGraph t).dist s w + 1 = (hardGraph t).dist s u := by
      have h1 := ((hardGraph_connected ht) s w).coe_dist_eq_edist
      have h2 := ((hardGraph_connected ht) s u).coe_dist_eq_edist
      rw [← h1, ← h2] at hdist
      exact_mod_cast hdist
    by_cases hwS : w ∈ S
    · exact (hcut' w u hadj hwS huS).1
    · obtain ⟨p_sw, hp_sw⟩ := (hardGraph_connected ht).exists_walk_length_eq_dist s w
      obtain ⟨p₁, p₂, hlen⟩ := walk_crosses_cut hcut' p_sw hsS hwS
      have hdu_le : (hardGraph t).dist s u ≤ p₁.length + 1 := by
        have hadj_vu : (hardGraph t).Adj v u := (hardGraph_adj_tree_parent j r hr).symm
        have := dist_le (p₁.concat hadj_vu)
        rwa [Walk.length_concat] at this
      have hp2_pos : 0 < p₂.length := by
        cases p₂ with
        | nil => exact absurd rfl hadj.ne
        | cons _ _ => simp
      omega
  · right
    have hvs : v ≠ s := by intro h; rw [← h] at hsS; exact hsS hvS
    refine p.parent_eq_some_of_unique_pred ((hardGraph_connected ht) s v) hvs ?_
    intro w hadj hdist
    have hdw : (hardGraph t).dist s w + 1 = (hardGraph t).dist s v := by
      have h1 := ((hardGraph_connected ht) s w).coe_dist_eq_edist
      have h2 := ((hardGraph_connected ht) s v).coe_dist_eq_edist
      rw [← h1, ← h2] at hdist
      exact_mod_cast hdist
    by_cases hwS : w ∈ S
    · obtain ⟨p_sw, hp_sw⟩ := (hardGraph_connected ht).exists_walk_length_eq_dist s w
      obtain ⟨p₁, p₂, hlen⟩ := walk_crosses_cut hcut_rev p_sw hsS (not_not.mpr hwS)
      have hdv_le : (hardGraph t).dist s v ≤ p₁.length + 1 := by
        have hadj_uv : (hardGraph t).Adj u v := hardGraph_adj_tree_parent j r hr
        have := dist_le (p₁.concat hadj_uv)
        rwa [Walk.length_concat] at this
      have hp2_pos : 0 < p₂.length := by
        cases p₂ with
        | nil => exact absurd rfl hadj.ne
        | cons _ _ => simp
      omega
    · exact (hcut_rev w v hadj hwS (not_not.mpr hvS)).1

private lemma cycleGraph_unique_pred {t : ℕ} (ht : 1 ≤ t) (i j : Fin (8 * t + 1)) (hji : j ≠ i) :
    ∃ u : Fin (8 * t + 1), (cycleGraph (8 * t + 1)).Adj u j ∧
      cycleDist t i u + 1 = cycleDist t i j ∧
      ∀ u' : Fin (8 * t + 1), (cycleGraph (8 * t + 1)).Adj u' j →
        cycleDist t i u' + 1 = cycleDist t i j → u' = u := by
  have h1 : (1 : Fin (8 * t + 1)).val = 1 := fin_one_val ht
  have hsub_ne : j - i ≠ 0 := sub_ne_zero.mpr hji
  let m := (j - i).val
  have hm_pos : 1 ≤ m := Nat.pos_of_ne_zero (fun h ↦ hsub_ne (Fin.ext h))
  have hm_lt : m < 8 * t + 1 := (j - i).isLt
  have hcd_eq : ∀ x : Fin (8 * t + 1),
      cycleDist t i x = min (x - i).val (if x = i then 0 else 8 * t + 1 - (x - i).val) := by
    intro x
    rw [cycleDist_eq]
    by_cases hx : x = i
    · subst hx; simp
    · have hne : x - i ≠ 0 := sub_ne_zero.mpr hx
      have hneg : i - x = -(x - i) := (neg_sub x i).symm
      rw [hneg, fin_val_neg_of_ne_zero hne]
      simp [hx]
  have hval_prev : ((j - 1) - i).val = m - 1 := by
    have hEq : (j - 1) - i = (j - i) - 1 := by abel
    rw [hEq, Fin.val_sub_one_of_ne_zero hsub_ne]
  have hval_next : ((j + 1) - i).val = if m = 8 * t then 0 else m + 1 := by
    have hEq : (j + 1) - i = (j - i) + 1 := by abel
    rw [hEq, Fin.val_add, h1]
    change (m + 1) % (8 * t + 1) = if m = 8 * t then 0 else m + 1
    split_ifs with hm
    · rw [hm, Nat.mod_self]
    · exact Nat.mod_eq_of_lt (by omega)
  by_cases hm4 : m ≤ 4 * t
  · have hj_dist : cycleDist t i j = m := by
      rw [hcd_eq j]; simp only [hji, ↓reduceIte]
      exact min_eq_left (by omega)
    have hprev_dist : cycleDist t i (j - 1) = m - 1 := by
      rw [hcd_eq (j - 1), hval_prev]
      by_cases hjm1 : j - 1 = i
      · simp only [hjm1, ↓reduceIte]
        have : m - 1 = 0 := by rw [← hval_prev, hjm1, sub_self]; rfl
        omega
      · simp only [hjm1, ↓reduceIte]
        exact min_eq_left (by omega)
    have hnext_ne : cycleDist t i (j + 1) + 1 ≠ cycleDist t i j := by
      rw [hcd_eq (j + 1), hval_next, hj_dist]
      have hne_top : m ≠ 8 * t := by omega
      simp only [hne_top, ↓reduceIte]
      have hjp1 : j + 1 ≠ i := by
        intro hc
        have : ((j + 1) - i).val = 0 := by rw [hc, sub_self]; rfl
        rw [hval_next] at this; simp only [hne_top, ↓reduceIte] at this
        omega
      simp only [hjp1, ↓reduceIte]
      omega
    refine ⟨j - 1, (cycleGraph_adj_iff_add_sub ht _ _).mpr (Or.inr rfl), by omega, ?_⟩
    intro u' hadj' hdist'
    rcases (cycleGraph_adj_iff_add_sub ht u' j).mp hadj' with rfl | rfl
    · exact absurd hdist' hnext_ne
    · rfl
  · have hj_dist : cycleDist t i j = 8 * t + 1 - m := by
      rw [hcd_eq j]; simp only [hji, ↓reduceIte]
      exact min_eq_right (by omega)
    have hnext_dist : cycleDist t i (j + 1) = 8 * t - m := by
      rw [hcd_eq (j + 1), hval_next]
      by_cases hmtop : m = 8 * t
      · simp [hmtop]
      · simp only [hmtop, ↓reduceIte]
        have hjp1 : j + 1 ≠ i := by
          intro hc
          have : ((j + 1) - i).val = 0 := by rw [hc, sub_self]; rfl
          rw [hval_next] at this; simp only [hmtop, ↓reduceIte] at this
          omega
        simp only [hjp1, ↓reduceIte]
        have := min_eq_right (a := m + 1) (b := 8 * t + 1 - (m + 1)) (by omega)
        omega
    have hprev_ne : cycleDist t i (j - 1) + 1 ≠ cycleDist t i j := by
      rw [hcd_eq (j - 1), hval_prev, hj_dist]
      have hjm1 : j - 1 ≠ i := by
        intro hc
        have : ((j - 1) - i).val = 0 := by rw [hc, sub_self]; rfl
        rw [hval_prev] at this
        omega
      simp only [hjm1, ↓reduceIte]
      omega
    refine ⟨j + 1, (cycleGraph_adj_iff_add_sub ht _ _).mpr (Or.inl rfl), by omega, ?_⟩
    intro u' hadj' hdist'
    rcases (cycleGraph_adj_iff_add_sub ht u' j).mp hadj' with rfl | rfl
    · rfl
    · exact absurd hdist' hprev_ne

/-- **Lemma 2 (`lem:unique-witness`)**: Fix a source `s ∈ V(H_t)` with cycle anchor `i = s.anchor`
and distance `δ(s) = treeDepth s` to `c_i`. For every valid BFS parent assignment `p` on `H_t`:
1. Every edge `{x, y}` other than the antipodal edge `e_i = {c_{i+4t}, c_{i+4t+1}}` is a
   parent-child edge (`p.parent s x = some y ∨ p.parent s y = some x`).
2. Neither endpoint of `e_i` is the other's BFS parent.
3. The witness candidate of `e_i` is exactly `g_t + 2 δ(s)`. -/
theorem hardGraph_unique_witness_edge {t : ℕ} (ht : 1 ≤ t) (p : BFSParents (hardGraph t))
    (s : HardVertex t) :
    (∀ x y : HardVertex t, (hardGraph t).Adj x y →
      s(x, y) ≠ s(antipodalLeft t s.anchor, antipodalRight t s.anchor) →
      p.parent s x = some y ∨ p.parent s y = some x) ∧
    p.parent s (antipodalLeft t s.anchor) ≠ some (antipodalRight t s.anchor) ∧
    p.parent s (antipodalRight t s.anchor) ≠ some (antipodalLeft t s.anchor) ∧
    (hardGraph t).dist s (antipodalLeft t s.anchor) +
      (hardGraph t).dist s (antipodalRight t s.anchor) + 1 =
      hardGirth t + 2 * treeDepth s := by
  have hanti_dist := cycleDist_antipodal_vals ht s.anchor
  have hdl : (hardGraph t).dist s (antipodalLeft t s.anchor) = treeDepth s + 4 * t := by
    rw [antipodalLeft_eq, hardGraph_dist_cycleVertex ht, hanti_dist.1]
  have hdr : (hardGraph t).dist s (antipodalRight t s.anchor) = treeDepth s + 4 * t := by
    rw [antipodalRight_eq ht, hardGraph_dist_cycleVertex ht, hanti_dist.2]
  have heq_edist : (hardGraph t).edist s (antipodalLeft t s.anchor) =
      (hardGraph t).edist s (antipodalRight t s.anchor) := by
    rw [← ((hardGraph_connected ht) s _).coe_dist_eq_edist,
        ← ((hardGraph_connected ht) s _).coe_dist_eq_edist, hdl, hdr]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y hadj hne_anti
    rw [hardGraph_adj_iff] at hadj
    rcases hadj with ⟨hx0, hy0, hcyc⟩ | ⟨hanc, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · have hx_eq : x = cycleVertex t x.anchor :=
        HardVertex.ext (cycleVertex_anchor _).symm
          (Fin.ext (hx0.trans (cycleVertex_treeIdx_val _).symm))
      have hy_eq : y = cycleVertex t y.anchor :=
        HardVertex.ext (cycleVertex_anchor _).symm
          (Fin.ext (hy0.trans (cycleVertex_treeIdx_val _).symm))
      rw [hx_eq, hy_eq] at hne_anti ⊢
      have hcd_ne : cycleDist t s.anchor x.anchor ≠ cycleDist t s.anchor y.anchor := by
        intro hEq
        have h1 : (1 : Fin (8 * t + 1)).val = 1 := fin_one_val ht
        have hstep := (cycleGraph_adj_iff_add_sub ht x.anchor y.anchor).mp hcyc
        have hcheck : ∀ a b : Fin (8 * t + 1), b = a + 1 →
            cycleDist t s.anchor a = cycleDist t s.anchor b →
            a = s.anchor + ⟨4 * t, by omega⟩ ∧ b = s.anchor + ⟨4 * t + 1, by omega⟩ := by
          intro a b hb_eq hcd
          have h1ne0 : (1 : Fin (8 * t + 1)) ≠ 0 := by
            intro hc; have := congrArg Fin.val hc; rw [h1] at this; simp at this
          have ha_ne : a ≠ s.anchor := by
            intro ha_eq
            rw [ha_eq, cycleDist_self] at hcd
            have hb_eq_s : b = s.anchor := (cycleDist_eq_zero_iff.mp hcd.symm).symm
            have : (1 : Fin (8 * t + 1)) = 0 := by
              calc (1 : Fin (8 * t + 1)) = (a + 1) - a := by abel
                _ = b - a := by rw [hb_eq]
                _ = 0 := by rw [hb_eq_s, ha_eq, sub_self]
            exact h1ne0 this
          have hb_ne : b ≠ s.anchor := by
            intro hb_eq_s
            rw [hb_eq_s, cycleDist_self] at hcd
            have ha_eq : a = s.anchor := (cycleDist_eq_zero_iff.mp hcd).symm
            have : (1 : Fin (8 * t + 1)) = 0 := by
              calc (1 : Fin (8 * t + 1)) = (a + 1) - a := by abel
                _ = b - a := by rw [hb_eq]
                _ = 0 := by rw [hb_eq_s, ha_eq, sub_self]
            exact h1ne0 this
          let m := (a - s.anchor).val
          have hm_pos : 1 ≤ m :=
            Nat.pos_of_ne_zero (fun h ↦ sub_ne_zero.mpr ha_ne (Fin.ext h))
          have hm_lt : m < 8 * t + 1 := (a - s.anchor).isLt
          have hba_m : (b - s.anchor).val = m + 1 := by
            have hba : b - s.anchor = (a - s.anchor) + 1 := by rw [hb_eq]; abel
            rw [hba, Fin.val_add, h1]
            change (m + 1) % (8 * t + 1) = m + 1
            have hm_top : m ≠ 8 * t := by
              intro htop
              have : (b - s.anchor).val = 0 := by
                rw [hba, Fin.val_add, h1]; change (m + 1) % (8 * t + 1) = 0
                rw [htop, Nat.mod_self]
              exact sub_ne_zero.mpr hb_ne (Fin.ext this)
            exact Nat.mod_eq_of_lt (by omega)
          have hda : cycleDist t s.anchor a = min m (8 * t + 1 - m) := by
            rw [cycleDist_eq]
            have hneg : s.anchor - a = -(a - s.anchor) := (neg_sub a s.anchor).symm
            rw [hneg, fin_val_neg_of_ne_zero (sub_ne_zero.mpr ha_ne)]
          have hdb : cycleDist t s.anchor b = min (m + 1) (8 * t + 1 - (m + 1)) := by
            rw [cycleDist_eq]
            have hneg : s.anchor - b = -(b - s.anchor) := (neg_sub b s.anchor).symm
            rw [hneg, fin_val_neg_of_ne_zero (sub_ne_zero.mpr hb_ne), hba_m]
          rw [hda, hdb] at hcd
          have hm4t : m = 4 * t := by omega
          have ha_fin : a = s.anchor + ⟨4 * t, by omega⟩ := by
            have hsub : a - s.anchor = ⟨4 * t, by omega⟩ := Fin.ext hm4t
            have := eq_add_of_sub_eq hsub
            calc a = ⟨4 * t, by omega⟩ + s.anchor := this
              _ = s.anchor + ⟨4 * t, by omega⟩ := by abel
          have hb_fin : b = s.anchor + ⟨4 * t + 1, by omega⟩ := by
            rw [hb_eq, ha_fin, add_assoc]
            congr 1; ext
            change (4 * t + (1 : Fin (8 * t + 1)).val) % (8 * t + 1) = 4 * t + 1
            rw [h1]
            exact Nat.mod_eq_of_lt (by omega)
          exact ⟨ha_fin, hb_fin⟩
        rcases hstep with hxy1 | hyx1
        · obtain ⟨hyf, hxf⟩ := hcheck y.anchor x.anchor hxy1 hEq.symm
          apply hne_anti
          rw [antipodalLeft_eq, antipodalRight_eq ht, ← hxf, ← hyf, Sym2.eq_swap]
        · have hyx1' : y.anchor = x.anchor + 1 := by rw [hyx1]; abel
          obtain ⟨hxf, hyf⟩ := hcheck x.anchor y.anchor hyx1' hEq
          apply hne_anti
          rw [antipodalLeft_eq, antipodalRight_eq ht, ← hxf, ← hyf]
      have hle1 : cycleDist t s.anchor y.anchor ≤ cycleDist t s.anchor x.anchor + 1 :=
        cycleDist_adj_le ht hcyc
      have hle2 : cycleDist t s.anchor x.anchor ≤ cycleDist t s.anchor y.anchor + 1 :=
        cycleDist_adj_le ht hcyc.symm
      have huniq_cycle_bfs : ∀ a b : Fin (8 * t + 1), (cycleGraph (8 * t + 1)).Adj a b →
          cycleDist t s.anchor a + 1 = cycleDist t s.anchor b →
          p.parent s (cycleVertex t b) = some (cycleVertex t a) := by
        intro a b hab hcd_add
        have hbs : cycleVertex t b ≠ s := by
          intro hEq
          have hb_anc : b = s.anchor := by
            have := congrArg HardVertex.anchor hEq
            rwa [cycleVertex_anchor] at this
          rw [hb_anc, cycleDist_self] at hcd_add
          omega
        have hb_ne : b ≠ s.anchor := by
          rintro rfl
          rw [cycleDist_self] at hcd_add
          omega
        obtain ⟨u, hu_adj, hu_dist, hu_uniq⟩ := cycleGraph_unique_pred ht s.anchor b hb_ne
        have hua : u = a := (hu_uniq a hab hcd_add).symm
        subst hua
        refine p.parent_eq_some_of_unique_pred ((hardGraph_connected ht) s (cycleVertex t b)) hbs ?_
        intro w hadj_wb hdist_wb
        have hdw : (hardGraph t).dist s w + 1 = (hardGraph t).dist s (cycleVertex t b) := by
          have h1 := ((hardGraph_connected ht) s w).coe_dist_eq_edist
          have h2 := ((hardGraph_connected ht) s (cycleVertex t b)).coe_dist_eq_edist
          rw [← h1, ← h2] at hdist_wb
          exact_mod_cast hdist_wb
        rw [hardGraph_adj_iff] at hadj_wb
        rcases hadj_wb with ⟨hw0, _, hcyc_wb⟩ | ⟨hanc_wb, ⟨hw1, _⟩ | ⟨hb1, _⟩⟩
        · have hw_eq : w = cycleVertex t w.anchor :=
            HardVertex.ext (cycleVertex_anchor _).symm
              (Fin.ext (hw0.trans (cycleVertex_treeIdx_val _).symm))
          rw [hw_eq, hardGraph_dist_cycleVertex ht, hardGraph_dist_cycleVertex ht] at hdw
          rw [cycleVertex_anchor] at hcyc_wb
          have hcd_w : cycleDist t s.anchor w.anchor + 1 = cycleDist t s.anchor b := by omega
          rw [hw_eq, hu_uniq w.anchor hcyc_wb hcd_w]
        · have hne_sw : s.anchor ≠ w.anchor := by
            rw [hanc_wb, cycleVertex_anchor]; exact hb_ne.symm
          rw [hardGraph_dist_of_ne_anchor ht hne_sw, hardGraph_dist_cycleVertex ht, hanc_wb,
            cycleVertex_anchor] at hdw
          omega
        · rw [cycleVertex_treeIdx_val] at hb1; omega
      rcases lt_or_gt_of_ne hcd_ne with hlt | hgt
      · right
        exact huniq_cycle_bfs x.anchor y.anchor hcyc (by omega)
      · left
        exact huniq_cycle_bfs y.anchor x.anchor hcyc.symm (by omega)
    · have h := hardGraph_tree_edge_is_parent ht p s x.anchor x.treeIdx h1
      have hy_eq : y = ⟨x.anchor, ⟨x.treeIdx.val / 2,
          lt_of_le_of_lt (Nat.div_le_self _ _) x.treeIdx.isLt⟩⟩ :=
        HardVertex.ext hanc.symm (Fin.ext h2.symm)
      rw [hy_eq]
      exact h.symm
    · have h := hardGraph_tree_edge_is_parent ht p s y.anchor y.treeIdx h1
      have hx_eq : x = ⟨y.anchor, ⟨y.treeIdx.val / 2,
          lt_of_le_of_lt (Nat.div_le_self _ _) y.treeIdx.isLt⟩⟩ :=
        HardVertex.ext hanc (Fin.ext h2.symm)
      rw [hx_eq]
      exact h
  · exact p.parent_ne_some_of_edist_le ((hardGraph_connected ht) s _) (le_of_eq heq_edist)
  · exact p.parent_ne_some_of_edist_le ((hardGraph_connected ht) s _) (le_of_eq heq_edist.symm)
  · rw [hdl, hdr, hardGirth_eq]
    omega

/-- **Corollary 1 (`cor:cycle-source`)**: A call `Estimate(H_t, S, k)` outputs the true girth
`g_t` if and only if there exists a cycle vertex `c_i` that is retained at both endpoints of its
antipodal edge `e_i`. -/
theorem estimate_hardGraph_eq_girth_iff {t : ℕ} (ht : 1 ≤ t) (p : BFSParents (hardGraph t))
    (S : Finset (HardVertex t)) (k : ℕ) :
    estimate (hardGraph t) p S k = (hardGirth t : ℕ∞) ↔
      ∃ i : Fin (8 * t + 1),
        cycleVertex t i ∈ nearestSources (hardGraph t) S k (antipodalLeft t i) ∧
        cycleVertex t i ∈ nearestSources (hardGraph t) S k (antipodalRight t i) := by
  constructor
  · intro hEst
    have hne : estimate (hardGraph t) p S k ≠ ⊤ := by rw [hEst]; exact ENat.natCast_ne_top _
    obtain ⟨s, x, y, hw, hval⟩ := exists_isWitnessEdge_of_estimate_ne_top hne
    have huniq := hardGraph_unique_witness_edge ht p s
    have hanti : s(x, y) = s(antipodalLeft t s.anchor, antipodalRight t s.anchor) := by
      by_contra hne_a
      rcases huniq.1 x y hw.adj hne_a with h1 | h2
      · exact hw.notParentLeft h1
      · exact hw.notParentRight h2
    have hdist_sum : (hardGraph t).dist s x + (hardGraph t).dist s y + 1 =
        hardGirth t + 2 * treeDepth s := by
      rcases Sym2.eq_iff.mp hanti with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact huniq.2.2.2
      · rw [add_comm ((hardGraph t).dist s _)]
        exact huniq.2.2.2
    have hEq_nat : hardGirth t = hardGirth t + 2 * treeDepth s := by
      have h1 : (hardGirth t : ℕ∞) =
          ((hardGraph t).dist s x + (hardGraph t).dist s y + 1 : ℕ) := by
        rw [← hEst, hval]
        rw [Nat.cast_add, Nat.cast_add, Nat.cast_one,
            hw.reachLeft.coe_dist_eq_edist, hw.reachRight.coe_dist_eq_edist]
      have h2 := Nat.cast_injective h1
      omega
    have hdepth0 : treeDepth s = 0 := by omega
    have hs_cyc : s = cycleVertex t s.anchor := by
      rw [← anchorVertex_eq]
      exact (treeDepth_eq_zero_iff s).mp hdepth0
    refine ⟨s.anchor, ?_⟩
    rcases Sym2.eq_iff.mp hanti with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨hs_cyc ▸ hw.retLeft, hs_cyc ▸ hw.retRight⟩
    · exact ⟨hs_cyc ▸ hw.retRight, hs_cyc ▸ hw.retLeft⟩
  · rintro ⟨i, hL, hR⟩
    refine le_antisymm ?_ ?_
    · have huniq := hardGraph_unique_witness_edge ht p (cycleVertex t i)
      have hw : IsWitnessEdge (hardGraph t) p S k (cycleVertex t i)
          (antipodalLeft t i) (antipodalRight t i) :=
        ⟨hardGraph_adj_antipodal ht i, hL, hR,
         (hardGraph_connected ht) _ _, (hardGraph_connected ht) _ _,
         by simpa [cycleVertex_anchor] using huniq.2.1,
         by simpa [cycleVertex_anchor] using huniq.2.2.1⟩
      calc
        estimate (hardGraph t) p S k
            ≤ (hardGraph t).edist (cycleVertex t i) (antipodalLeft t i) +
              (hardGraph t).edist (cycleVertex t i) (antipodalRight t i) + 1 :=
              estimate_le_of_isWitnessEdge hw
        _ = (hardGirth t : ℕ∞) := by
          rw [← ((hardGraph_connected ht) _ _).coe_dist_eq_edist,
              ← ((hardGraph_connected ht) _ _).coe_dist_eq_edist]
          have hsum : (hardGraph t).dist (cycleVertex t i) (antipodalLeft t i) +
              (hardGraph t).dist (cycleVertex t i) (antipodalRight t i) + 1 = hardGirth t := by
            have h := huniq.2.2.2
            rw [cycleVertex_anchor, treeDepth_cycleVertex, mul_zero, add_zero] at h
            exact h
          exact_mod_cast hsum
    · rw [← hardGraph_egirth ht]
      exact egirth_le_estimate (hardGraph t) p S k

end UniqueWitness

/-! ### Lemma 3: Linear antipodal crowding (`lem:crowding`) and 2-core (Remark 1) -/

section Crowding

/-- The set of vertices in `H_t` whose cycle anchor is within cycle distance `2t - 1` of `x`. -/
def crowdingCluster (t : ℕ) (xAnchor : Fin (8 * t + 1)) : Finset (HardVertex t) :=
  Finset.univ.filter fun v : HardVertex t ↦ cycleDist t xAnchor v.anchor ≤ 2 * t - 1

lemma card_crowdingCluster {t : ℕ} (ht : 1 ≤ t) (xAnchor : Fin (8 * t + 1)) :
    (crowdingCluster t xAnchor).card = crowdingCount t := by
  let anchors : Finset (Fin (8 * t + 1)) :=
    Finset.univ.filter fun j : Fin (8 * t + 1) ↦ cycleDist t xAnchor j ≤ 2 * t - 1
  have hcard_eq : (crowdingCluster t xAnchor).card = anchors.card * 2 ^ t := by
    have hbij : (crowdingCluster t xAnchor).card =
        (anchors ×ˢ (Finset.univ : Finset (Fin (2 ^ t)))).card := by
      refine Finset.card_bij (fun v _ ↦ (v.anchor, v.treeIdx)) ?_ ?_ ?_
      · intro v hv
        simp only [crowdingCluster, Finset.mem_filter, Finset.mem_univ, true_and] at hv
        simp [anchors, hv]
      · intro a _ b _ hEq
        exact HardVertex.ext (congrArg Prod.fst hEq) (congrArg Prod.snd hEq)
      · rintro ⟨j, u⟩ hju
        simp only [Finset.mem_product, anchors, Finset.mem_filter, Finset.mem_univ,
          true_and, and_true] at hju
        exact ⟨⟨j, u⟩, by simp [crowdingCluster, hju], rfl⟩
    rw [hbij, Finset.card_product, Finset.card_univ, Fintype.card_fin]
  have hanchors : anchors.card = 4 * t - 1 := by
    let f : Fin (4 * t - 1) → Fin (8 * t + 1) := fun k ↦
      xAnchor + ⟨k.val, by omega⟩ - ⟨2 * t - 1, by omega⟩
    have hf_inj : Function.Injective f := by
      intro a b hEq
      have hsub : (⟨a.val, by omega⟩ : Fin (8 * t + 1)) = ⟨b.val, by omega⟩ :=
        add_left_cancel (sub_left_inj.mp hEq)
      have hval : a.val = b.val := by
        simpa using congrArg Fin.val hsub
      exact Fin.ext hval
    have himg : Finset.univ.image f = anchors := by
      ext j
      simp only [Finset.mem_image, Finset.mem_univ, true_and, anchors, Finset.mem_filter]
      constructor
      · rintro ⟨k, rfl⟩
        have hdiff : f k - xAnchor =
            (⟨k.val, by omega⟩ : Fin (8 * t + 1)) - ⟨2 * t - 1, by omega⟩ := by
          simp only [f]; abel
        have hcd : cycleDist t xAnchor (f k) =
            cycleDist t ⟨2 * t - 1, by omega⟩ ⟨k.val, by omega⟩ := by
          rw [cycleDist_eq, cycleDist_eq]
          have hdiff' : xAnchor - f k =
              (⟨2 * t - 1, by omega⟩ : Fin (8 * t + 1)) - ⟨k.val, by omega⟩ := by
            simp only [f]; abel
          rw [hdiff, hdiff']
        rw [hcd, cycleDist_eq]
        by_cases hk : 2 * t - 1 ≤ k.val
        · have hsub : ((⟨k.val, by omega⟩ : Fin (8 * t + 1)) - ⟨2 * t - 1, by omega⟩).val =
              k.val - (2 * t - 1) := by
            rw [Fin.val_sub]
            have : (8 * t + 1 - (2 * t - 1)) + k.val = (k.val - (2 * t - 1)) + (8 * t + 1) := by
              omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          exact le_trans (min_le_left _ _) (by rw [hsub]; omega)
        · have hsub : ((⟨2 * t - 1, by omega⟩ : Fin (8 * t + 1)) - ⟨k.val, by omega⟩).val =
              (2 * t - 1) - k.val := by
            rw [Fin.val_sub]
            have : (8 * t + 1 - k.val) + (2 * t - 1) = ((2 * t - 1) - k.val) + (8 * t + 1) := by
              omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          exact le_trans (min_le_right _ _) (by rw [hsub]; omega)
      · intro hcd
        rw [cycleDist_eq] at hcd
        rcases min_le_iff.mp hcd with h1 | h2
        · refine ⟨⟨(2 * t - 1) + (j - xAnchor).val, by omega⟩, ?_⟩
          simp only [f]
          have hfin : (⟨(2 * t - 1) + (j - xAnchor).val, by omega⟩ : Fin (8 * t + 1)) =
              ⟨2 * t - 1, by omega⟩ + (j - xAnchor) := by
            ext
            rw [Fin.val_add]
            exact (Nat.mod_eq_of_lt (by omega)).symm
          rw [hfin]; abel
        · refine ⟨⟨(2 * t - 1) - (xAnchor - j).val, by omega⟩, ?_⟩
          simp only [f]
          have hfin : (⟨(2 * t - 1) - (xAnchor - j).val, by omega⟩ : Fin (8 * t + 1)) +
              (xAnchor - j) = ⟨2 * t - 1, by omega⟩ := by
            ext
            rw [Fin.val_add]
            have hadd : (2 * t - 1) - (xAnchor - j).val + (xAnchor - j).val = 2 * t - 1 := by omega
            rw [hadd, Nat.mod_eq_of_lt (by omega)]
          have hfin' : (⟨(2 * t - 1) - (xAnchor - j).val, by omega⟩ : Fin (8 * t + 1)) -
              ⟨2 * t - 1, by omega⟩ = -(xAnchor - j) := by
            rw [← hfin]; abel
          calc xAnchor + ⟨2 * t - 1 - (xAnchor - j).val, by omega⟩ - ⟨2 * t - 1, by omega⟩
              = xAnchor + (⟨2 * t - 1 - (xAnchor - j).val, by omega⟩ -
                  ⟨2 * t - 1, by omega⟩) := by abel
            _ = xAnchor + -(xAnchor - j) := by rw [hfin']
            _ = j := by abel
    rw [← himg, Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]
  rw [hcard_eq, hanchors, crowdingCount_eq]

/-- **Lemma 3 (`lem:crowding`)**, first part: every vertex in `crowdingCluster t x.anchor` is
strictly closer to the antipodal endpoint `x` than the cycle source `s = c_i` is. -/
theorem crowdingCluster_strictly_closer {t : ℕ} (ht : 1 ≤ t) (i : Fin (8 * t + 1))
    {x : HardVertex t} (hx : x = antipodalLeft t i ∨ x = antipodalRight t i) :
    ∀ v ∈ crowdingCluster t x.anchor,
      (hardGraph t).edist v x < (hardGraph t).edist (cycleVertex t i) x := by
  intro v hv
  simp only [crowdingCluster, Finset.mem_filter, Finset.mem_univ, true_and] at hv
  rw [← ((hardGraph_connected ht) v x).coe_dist_eq_edist,
      ← ((hardGraph_connected ht) (cycleVertex t i) x).coe_dist_eq_edist]
  norm_cast
  have hx_cyc : x = cycleVertex t x.anchor := by
    rcases hx with rfl | rfl
    · rw [antipodalLeft_eq, cycleVertex_anchor]
    · rw [antipodalRight_eq ht, cycleVertex_anchor]
  have hd_s : (hardGraph t).dist (cycleVertex t i) x = 4 * t := by
    rcases hx with rfl | rfl
    · rw [antipodalLeft_eq, hardGraph_dist_cycleVertex ht, treeDepth_cycleVertex, zero_add,
        cycleVertex_anchor]
      exact (cycleDist_antipodal_vals ht i).1
    · rw [antipodalRight_eq ht, hardGraph_dist_cycleVertex ht, treeDepth_cycleVertex, zero_add,
        cycleVertex_anchor]
      exact (cycleDist_antipodal_vals ht i).2
  have hd_v : (hardGraph t).dist v x ≤ 3 * t - 1 := by
    rw [hx_cyc, hardGraph_dist_cycleVertex ht, cycleDist_comm]
    have htd := treeDepth_le v
    omega
  omega

/-- **Lemma 3 (`lem:crowding`)**: At either antipodal endpoint `x` of a cycle vertex `s = c_i`,
at least `N_t = (4t - 1) 2^t` vertices of `H_t` are strictly closer to `x` than `s` is. -/
theorem hardGraph_antipodal_crowding {t : ℕ} (ht : 1 ≤ t) (i : Fin (8 * t + 1))
    {x : HardVertex t} (hx : x = antipodalLeft t i ∨ x = antipodalRight t i) :
    crowdingCount t ≤
      (Finset.univ.filter fun v : HardVertex t ↦
        (hardGraph t).edist v x < (hardGraph t).edist (cycleVertex t i) x).card := by
  classical
  rw [← card_crowdingCluster ht x.anchor]
  refine Finset.card_le_card ?_
  intro v hv
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, crowdingCluster_strictly_closer ht i hx v hv⟩

/-- **Lemma 3 (`lem:crowding`)**, Equation (7): `N_t ≥ n_t / 3` for every `t ≥ 1`. -/
theorem crowdingCount_ge_third {t : ℕ} (ht : 1 ≤ t) :
    (hardOrder t : ℝ) / 3 ≤ (crowdingCount t : ℝ) := by
  have hnat : hardOrder t ≤ 3 * crowdingCount t := by
    rw [hardOrder_eq, crowdingCount_eq]
    have hlin : 8 * t + 1 ≤ 3 * (4 * t - 1) := by omega
    calc (8 * t + 1) * 2 ^ t ≤ 3 * (4 * t - 1) * 2 ^ t := Nat.mul_le_mul_right _ hlin
      _ = 3 * ((4 * t - 1) * 2 ^ t) := by ring
  have hr : (hardOrder t : ℝ) ≤ 3 * (crowdingCount t : ℝ) := by exact_mod_cast hnat
  linarith

/-- **Remark 1 (`rem:notgeneral`)**: The 2-core of `H_t` is precisely the cycle vertex set
`{v | v.treeIdx = 0}`: every cycle vertex has two cycle neighbors, and every subset `S` in which
each vertex has at least two neighbors in `S` is contained in `{v | v.treeIdx = 0}`. -/
theorem hardGraph_two_core {t : ℕ} (ht : 1 ≤ t) :
    (∀ i : Fin (8 * t + 1),
      2 ≤ (Finset.univ.filter fun v : HardVertex t ↦
        v.treeIdx.val = 0 ∧ (hardGraph t).Adj (cycleVertex t i) v).card) ∧
    (∀ S : Finset (HardVertex t),
      (∀ v ∈ S, 2 ≤ (S.filter fun w ↦ (hardGraph t).Adj v w).card) →
      ∀ v ∈ S, v.treeIdx.val = 0) := by
  constructor
  · intro i
    have h1 : (1 : Fin (8 * t + 1)).val = 1 := fin_one_val ht
    have hne : cycleVertex t (i - 1) ≠ cycleVertex t (i + 1) := by
      intro hEq
      have ha : i - 1 = i + 1 := by
        have := congrArg HardVertex.anchor hEq
        rwa [cycleVertex_anchor, cycleVertex_anchor] at this
      have h2 : (1 : Fin (8 * t + 1)) + 1 = 0 := by
        calc (1 : Fin (8 * t + 1)) + 1 = (i + 1) - (i - 1) := by abel
          _ = 0 := by rw [ha, sub_self]
      have h2val : ((1 : Fin (8 * t + 1)) + 1).val = 2 := by
        rw [Fin.val_add, h1]; exact Nat.mod_eq_of_lt (by omega)
      have := congrArg Fin.val h2
      rw [h2val] at this; simp at this
    have hsub : ({cycleVertex t (i - 1), cycleVertex t (i + 1)} : Finset (HardVertex t)) ⊆
        Finset.univ.filter fun v : HardVertex t ↦
          v.treeIdx.val = 0 ∧ (hardGraph t).Adj (cycleVertex t i) v := by
      intro v hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hv with rfl | rfl
      · refine ⟨cycleVertex_treeIdx_val _, hardGraph_adj_cycle ?_⟩
        rw [cycleGraph_adj_iff_add_sub ht]; left; abel
      · refine ⟨cycleVertex_treeIdx_val _, hardGraph_adj_cycle ?_⟩
        rw [cycleGraph_adj_iff_add_sub ht]; right; abel
    calc 2 = ({cycleVertex t (i - 1), cycleVertex t (i + 1)} : Finset (HardVertex t)).card :=
        (Finset.card_pair hne).symm
      _ ≤ _ := Finset.card_le_card hsub
  · intro S hdeg
    by_contra h
    push Not at h
    rcases h with ⟨v, hvS, hvne⟩
    obtain ⟨m, hmS, hm_max⟩ := Finset.exists_max_image S (fun z ↦ z.treeIdx.val) ⟨v, hvS⟩
    have hm_pos : 1 ≤ m.treeIdx.val := by
      have := hm_max v hvS; omega
    let p : HardVertex t :=
      ⟨m.anchor, ⟨m.treeIdx.val / 2, lt_of_le_of_lt (Nat.div_le_self _ _) m.treeIdx.isLt⟩⟩
    have hsub : (S.filter fun w ↦ (hardGraph t).Adj m w) ⊆ {p} := by
      intro w hw
      rcases Finset.mem_filter.mp hw with ⟨hwS, hadj⟩
      have hw_le : w.treeIdx.val ≤ m.treeIdx.val := hm_max w hwS
      simp only [Finset.mem_singleton]
      rw [hardGraph_adj_iff] at hadj
      rcases hadj with ⟨hm0, _, _⟩ | ⟨hanc, ⟨_, h2⟩ | ⟨_, h2⟩⟩
      · omega
      · exact HardVertex.ext hanc.symm (Fin.ext h2.symm)
      · omega
    have hle1 : (S.filter fun w ↦ (hardGraph t).Adj m w).card ≤ 1 :=
      (Finset.card_le_card hsub).trans (by simp)
    have hge2 := hdeg m hmS
    omega

end Crowding

end Papers.arxiv_2608_17358

end
