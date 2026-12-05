module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Krauthgamer, Asaf Petruschka, Nir
   Petruschka, "Fast Metric Decompositions in High Dimension", arXiv:2608.22488,
   https://arxiv.org/abs/2608.22488. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_22488.Defs

import Mathlib.Logic.Relation
import Mathlib.Tactic.Linarith

/-!
# Deterministic Balanced Cluster Split in $\ell_1^m$ (Supporting Theorem 3.2)

Deterministic threshold-component balanced cluster decomposition used by the centroid tree in
`DetNNS`: any finite dataset $S \subseteq \ell_1^m$ with $|S| \ge 16$ admits a scale $R^* > 0$ and
a balanced subset $U \subseteq S$ ($\frac{1}{3}|S| \le |U| \le \frac{2}{3}|S|$) with inter-cluster
separation $\mathrm{dist}(U, S \setminus U) \ge R^*$ and diameter
$\mathrm{diam}(U) \le |S| \cdot R^*$.

## Main results

- `exists_balanced_cluster_split`: existence of a separated balanced cluster split $(R^*, U)$ for
  every finite $S \subseteq \ell_1^m$ with $|S| \ge 16$.
-/

public section

namespace Papers.arxiv_2608_22488

/-- Adjacency within `S` using edges of length `≤ r`. -/
private def threshAdj {m : ℕ} (S : Finset (L1 m)) (r : ℝ) (x y : L1 m) : Prop :=
  x ∈ S ∧ y ∈ S ∧ dist x y ≤ r

/-- Reachability within `S` using edges of length `≤ r`. -/
private def threshReach {m : ℕ} (S : Finset (L1 m)) (r : ℝ) : L1 m → L1 m → Prop :=
  Relation.ReflTransGen (threshAdj S r)

private theorem threshReach_symm {m : ℕ} {S : Finset (L1 m)} {r : ℝ} {x y : L1 m}
    (h : threshReach S r x y) : threshReach S r y x := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
    have hrev : threshAdj S r _ _ := ⟨hstep.2.1, hstep.1, by rw [dist_comm]; exact hstep.2.2⟩
    exact Relation.ReflTransGen.head hrev ih

/-- Edge-wise proof of `dist x y ≤ |comp| * r` for `threshReach S r x y`. -/
private theorem dist_le_card_mul_threshReach {m : ℕ} {S : Finset (L1 m)} {r : ℝ}
    (hr : 0 ≤ r) {x y : L1 m} (hx : x ∈ S) (hxy : threshReach S r x y)
    [DecidablePred (fun z => threshReach S r x z)] :
    dist x y ≤ ((S.filter (fun z => threshReach S r x z)).card : ℝ) * r := by
  classical
  set C : Finset (L1 m) := S.filter (fun z => threshReach S r x z)
  have hex_walk : ∃ l : List (L1 m), l.Nodup ∧ (∀ z ∈ l, z ∈ C) ∧
      l ≠ [] ∧ l.head? = some x ∧ l.getLast? = some y ∧
      ∀ k : ℕ, (hk : k + 1 < l.length) → dist (l[k]'(by omega)) (l[k + 1]'hk) ≤ r := by
    induction hxy with
    | refl =>
      refine ⟨[x], by simp, fun z hz => ?_, by simp, rfl, rfl, fun k hk => by simp at hk⟩
      rw [List.mem_singleton.1 hz]
      exact Finset.mem_filter.2 ⟨hx, Relation.ReflTransGen.refl⟩
    | @tail b c hxb hbc ih =>
      obtain ⟨l, hnodup, hlC, hne, hhead, hlast, hedge⟩ := ih
      have hcC : c ∈ C :=
        Finset.mem_filter.2 ⟨hbc.2.1, Relation.ReflTransGen.tail hxb hbc⟩
      by_cases hc_mem : c ∈ l
      · obtain ⟨i, hi, hic⟩ := List.mem_iff_getElem.1 hc_mem
        let l' : List (L1 m) := l.take (i + 1)
        have hlen' : l'.length = i + 1 := by
          simp [l', Nat.min_eq_left (by omega : i + 1 ≤ l.length)]
        have hl'_ne : l' ≠ [] := by intro h; rw [h] at hlen'; simp at hlen'
        refine ⟨l', hnodup.sublist (List.take_sublist _ _),
          fun z hz => hlC z (List.mem_of_mem_take hz), hl'_ne, ?_, ?_, ?_⟩
        · cases hlist : l with
          | nil => exact absurd hlist hne
          | cons hd tl =>
            simp only [hlist, List.head?_cons, Option.some.injEq] at hhead
            simp [l', hlist, hhead]
        · rw [List.getLast?_eq_some_getLast hl'_ne, List.getLast_eq_getElem hl'_ne]
          congr 1
          have : l'[l'.length - 1]'(by omega) = l[i]'hi := by simp [l', hlen']
          rw [this, hic]
        · intro k hk
          have hk_l : k + 1 < l.length := by omega
          have h1 : l'[k]'(by omega) = l[k]'(by omega) := by simp [l']
          have h2 : l'[k + 1]'hk = l[k + 1]'hk_l := by simp [l']
          rw [h1, h2]
          exact hedge k hk_l
      · refine ⟨l ++ [c], List.nodup_append.2 ⟨hnodup, List.nodup_singleton c,
            fun a ha b hb h => hc_mem (by rwa [← List.mem_singleton.1 hb, ← h])⟩, fun z hz => by
            rcases List.mem_append.1 hz with h1 | h2
            · exact hlC z h1
            · rw [List.mem_singleton.1 h2]; exact hcC,
          by simp, by rw [List.head?_append_of_ne_nil _ hne]; exact hhead, by simp, ?_⟩
        intro k hk
        simp only [List.length_append, List.length_singleton] at hk
        by_cases hk_lt : k + 1 < l.length
        · have h1 : (l ++ [c])[k]'(by omega) = l[k]'(by omega) :=
            List.getElem_append_left (by omega)
          have h2 : (l ++ [c])[k + 1]'(by simp; omega) = l[k + 1]'hk_lt :=
            List.getElem_append_left hk_lt
          rw [h1, h2]
          exact hedge k hk_lt
        · have hk_eq : k = l.length - 1 := by omega
          have hpos : 0 < l.length := List.length_pos_of_ne_nil hne
          have h1 : (l ++ [c])[k]'(by omega) = b := by
            rw [List.getElem_append_left (by omega)]
            have hgl : l.getLast hne = b := by
              rw [List.getLast?_eq_some_getLast hne] at hlast
              exact Option.some.inj hlast
            rw [← hgl, List.getLast_eq_getElem hne]
            congr 1
          have h2 : (l ++ [c])[k + 1]'(by simp; omega) = c := by
            rw [List.getElem_append_right (by omega)]
            simp [show k + 1 - l.length = 0 by omega]
          rw [h1, h2]
          exact hbc.2.2
  obtain ⟨l, hnodup, hlC, hne, hhead, hlast, hedge⟩ := hex_walk
  have hwalk_dist : ∀ (n : ℕ) (hn : n < l.length),
      dist (l[0]'(List.length_pos_of_ne_nil hne)) (l[n]'hn) ≤ (n : ℝ) * r := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have h1 := ih (by omega)
      have h2 := hedge k hk
      have htri := dist_triangle (l[0]'(List.length_pos_of_ne_nil hne)) (l[k]'(by omega))
        (l[k + 1]'hk)
      push_cast
      linarith
  have h0_eq : l[0]'(List.length_pos_of_ne_nil hne) = x := by
    rw [← List.head_eq_getElem_zero hne]
    rw [List.head?_eq_some_head hne] at hhead
    exact Option.some.inj hhead
  have hlast_eq : l[l.length - 1]'(by have := List.length_pos_of_ne_nil hne; omega) = y := by
    rw [← List.getLast_eq_getElem hne]
    rw [List.getLast?_eq_some_getLast hne] at hlast
    exact Option.some.inj hlast
  have hdist_l := hwalk_dist (l.length - 1) (by have := List.length_pos_of_ne_nil hne; omega)
  rw [h0_eq, hlast_eq] at hdist_l
  have hlen_le : l.length ≤ C.card := by
    have h1 : l.toFinset.card = l.length := List.toFinset_card_of_nodup hnodup
    have h2 : l.toFinset ⊆ C := fun z hz => hlC z (List.mem_toFinset.1 hz)
    rw [← h1]; exact Finset.card_le_card h2
  have hle_r : ((l.length - 1 : ℕ) : ℝ) ≤ (C.card : ℝ) := by
    exact_mod_cast (by omega : l.length - 1 ≤ C.card)
  exact hdist_l.trans (mul_le_mul_of_nonneg_right hle_r hr)

/-- Deterministic balanced cluster split on any finite dataset `S : Finset (L1 m)` with
`16 ≤ S.card`: produces a threshold `R* > 0` and subset `U ⊆ S` with
`S.card / 3 ≤ U.card ≤ 2 * S.card / 3`, separation `dist(U, S \ U) ≥ R*`, and diameter
`diam(U) ≤ |S| * R*`. -/
theorem exists_balanced_cluster_split {m : ℕ} (S : Finset (L1 m)) (hS : 16 ≤ S.card) :
    ∃ (Rstar : ℝ) (U : Finset (L1 m)),
      0 < Rstar ∧ U ⊆ S ∧ S.card ≤ 3 * U.card ∧ 3 * U.card ≤ 2 * S.card ∧
      (∀ u ∈ U, ∀ v ∈ S \ U, Rstar ≤ dist u v) ∧
      (∀ u ∈ U, ∀ v ∈ U, dist u v ≤ (S.card : ℝ) * Rstar) := by
  classical
  have hSne : S.Nonempty := Finset.card_pos.1 (by omega)
  set Dset : Finset ℝ := (S ×ˢ S).image (fun p => dist p.1 p.2)
  have hDne : Dset.Nonempty := (hSne.product hSne).image _
  set GoodR : Finset ℝ :=
    Dset.filter (fun r => ∃ x ∈ S, S.card ≤ 3 * (S.filter (fun y => threshReach S r x y)).card)
  have hGoodR_ne : GoodR.Nonempty := by
    set rmax := Dset.max' hDne
    have hrmax_mem : rmax ∈ Dset := Finset.max'_mem Dset hDne
    refine ⟨rmax, Finset.mem_filter.2 ⟨hrmax_mem, hSne.choose, hSne.choose_spec, ?_⟩⟩
    have hall : S.filter (fun y => threshReach S rmax hSne.choose y) = S := by
      ext y
      simp only [Finset.mem_filter, and_iff_left_iff_imp]
      intro hy
      have hdist_le : dist hSne.choose y ≤ rmax :=
        Finset.le_max' Dset _ (Finset.mem_image.2
          ⟨(hSne.choose, y), Finset.mem_product.2 ⟨hSne.choose_spec, hy⟩, rfl⟩)
      exact Relation.ReflTransGen.single ⟨hSne.choose_spec, hy, hdist_le⟩
    rw [hall]; omega
  set Rstar : ℝ := GoodR.min' hGoodR_ne
  have hRstar_mem : Rstar ∈ GoodR := Finset.min'_mem GoodR hGoodR_ne
  have hRstar_D : Rstar ∈ Dset := (Finset.mem_filter.1 hRstar_mem).1
  have hRstar_nn : 0 ≤ Rstar := by
    obtain ⟨p, _, hp⟩ := Finset.mem_image.1 hRstar_D
    rw [← hp]; exact dist_nonneg
  have hRstar_pos : 0 < Rstar := by
    rcases eq_or_lt_of_le hRstar_nn with h0 | hpos
    · exfalso
      obtain ⟨x, hxS, hcard⟩ := (Finset.mem_filter.1 hRstar_mem).2
      have hsub : S.filter (fun y => threshReach S Rstar x y) ⊆ {x} := by
        intro y hy
        rw [Finset.mem_singleton]
        have hr : threshReach S Rstar x y := (Finset.mem_filter.1 hy).2
        clear hy
        induction hr with
        | refl => rfl
        | @tail b c _ hbc ih =>
          have hd0 : dist b c = 0 := le_antisymm (by linarith [hbc.2.2]) dist_nonneg
          exact (dist_eq_zero.1 hd0).symm.trans ih
      have hle1 : (S.filter (fun y => threshReach S Rstar x y)).card ≤ 1 :=
        (Finset.card_le_card hsub).trans (by simp)
      omega
    · exact hpos
  obtain ⟨x0, hx0S, hx0_card⟩ := (Finset.mem_filter.1 hRstar_mem).2
  set C : Finset (L1 m) := S.filter (fun y => threshReach S Rstar x0 y)
  have hC_sub : C ⊆ S := Finset.filter_subset _ _
  have hC_diam : ∀ u ∈ C, ∀ v ∈ C, dist u v ≤ (S.card : ℝ) * Rstar := by
    intro u hu v hv
    have huS : u ∈ S := (Finset.mem_filter.1 hu).1
    have huv : threshReach S Rstar u v :=
      (threshReach_symm (Finset.mem_filter.1 hu).2).trans (Finset.mem_filter.1 hv).2
    have h1 := dist_le_card_mul_threshReach hRstar_pos.le huS huv
    have h2 : ((S.filter (fun z => threshReach S Rstar u z)).card : ℝ) ≤ (S.card : ℝ) := by
      exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
    exact h1.trans (mul_le_mul_of_nonneg_right h2 hRstar_pos.le)
  have hC_sep : ∀ u ∈ C, ∀ v ∈ S \ C, Rstar < dist u v := by
    intro u hu v hv
    by_contra hle
    push Not at hle
    have hreach : threshReach S Rstar x0 v :=
      Relation.ReflTransGen.tail (Finset.mem_filter.1 hu).2
        ⟨(Finset.mem_filter.1 hu).1, (Finset.mem_sdiff.1 hv).1, hle⟩
    exact (Finset.mem_sdiff.1 hv).2 (Finset.mem_filter.2 ⟨(Finset.mem_sdiff.1 hv).1, hreach⟩)
  by_cases hC_bal : 3 * C.card ≤ 2 * S.card
  · exact ⟨Rstar, C, hRstar_pos, hC_sub, hx0_card, hC_bal,
      fun u hu v hv => (hC_sep u hu v hv).le, hC_diam⟩
  · -- `3 * C.card > 2 * S.card`: refine `C` using strict-below threshold `rprev < Rstar`.
    push Not at hC_bal
    set Below : Finset ℝ := Dset.filter (fun r => r < Rstar)
    have hBelow_ne : Below.Nonempty := by
      refine ⟨0, Finset.mem_filter.2 ⟨?_, hRstar_pos⟩⟩
      exact Finset.mem_image.2 ⟨(x0, x0), Finset.mem_product.2 ⟨hx0S, hx0S⟩, dist_self x0⟩
    set rprev : ℝ := Below.max' hBelow_ne
    have hrprev_mem : rprev ∈ Below := Finset.max'_mem Below hBelow_ne
    have hrprev_D : rprev ∈ Dset := (Finset.mem_filter.1 hrprev_mem).1
    have hrprev_lt : rprev < Rstar := (Finset.mem_filter.1 hrprev_mem).2
    have hnot_good : rprev ∉ GoodR := fun h => not_lt_of_ge (Finset.min'_le GoodR rprev h) hrprev_lt
    have hcomp_small : ∀ x ∈ S,
        3 * (S.filter (fun y => threshReach S rprev x y)).card < S.card := by
      intro x hx
      by_contra hge
      push Not at hge
      exact hnot_good (Finset.mem_filter.2 ⟨hrprev_D, x, hx, hge⟩)
    let comp : L1 m → Finset (L1 m) := fun x => S.filter (fun y => threshReach S rprev x y)
    have hcomp_in_C : ∀ x ∈ C, comp x ⊆ C := by
      intro x hx y hy
      have hyS : y ∈ S := (Finset.mem_filter.1 hy).1
      have hreach_prev : threshReach S rprev x y := (Finset.mem_filter.1 hy).2
      have hreach_R : threshReach S Rstar x y := by
        clear hy hyS
        induction hreach_prev with
        | refl => exact Relation.ReflTransGen.refl
        | tail _ hstep ih =>
          exact Relation.ReflTransGen.tail ih ⟨hstep.1, hstep.2.1, hstep.2.2.trans hrprev_lt.le⟩
      exact Finset.mem_filter.2 ⟨hyS, (Finset.mem_filter.1 hx).2.trans hreach_R⟩
    have hcomp_closed : ∀ x ∈ C, ∀ u ∈ comp x, ∀ v ∈ S \ comp x, Rstar ≤ dist u v := by
      intro x _ u hu v hv
      by_contra hlt
      push Not at hlt
      have hd_mem : dist u v ∈ Below := Finset.mem_filter.2
        ⟨Finset.mem_image.2 ⟨(u, v), Finset.mem_product.2
          ⟨(Finset.mem_filter.1 hu).1, (Finset.mem_sdiff.1 hv).1⟩, rfl⟩, hlt⟩
      have hd_le : dist u v ≤ rprev := Finset.le_max' Below _ hd_mem
      have hreach : threshReach S rprev x v :=
        Relation.ReflTransGen.tail (Finset.mem_filter.1 hu).2
          ⟨(Finset.mem_filter.1 hu).1, (Finset.mem_sdiff.1 hv).1, hd_le⟩
      exact (Finset.mem_sdiff.1 hv).2 (Finset.mem_filter.2 ⟨(Finset.mem_sdiff.1 hv).1, hreach⟩)
    have hex_union : ∀ (T : Finset (L1 m)), T ⊆ C →
        (∀ x ∈ T, comp x ⊆ T) → 2 * S.card < 3 * T.card →
        ∃ U ⊆ T, (∀ x ∈ U, comp x ⊆ U) ∧ S.card ≤ 3 * U.card ∧ 3 * U.card ≤ 2 * S.card := by
      intro T
      induction T using Finset.strongInduction with
      | H T ih =>
        intro hTC hTclosed hTbig
        have hTne : T.Nonempty := Finset.card_pos.1 (by omega)
        set x := hTne.choose
        have hxT : x ∈ T := hTne.choose_spec
        set T' := T \ comp x
        have hcx_sub : comp x ⊆ T := hTclosed x hxT
        have hcx_ne : (comp x).Nonempty :=
          ⟨x, Finset.mem_filter.2 ⟨hC_sub (hTC hxT), Relation.ReflTransGen.refl⟩⟩
        have hT'_ssub : T' ⊂ T :=
          Finset.sdiff_ssubset hcx_sub hcx_ne
        have hT'_card : T'.card + (comp x).card = T.card := by
          have := Finset.card_sdiff_add_card_eq_card hcx_sub
          simpa [T'] using this
        have hcx_small : 3 * (comp x).card < S.card := hcomp_small x (hC_sub (hTC hxT))
        have hT'_closed : ∀ z ∈ T', comp z ⊆ T' := by
          intro z hz w hw
          have hzT : z ∈ T := (Finset.mem_sdiff.1 hz).1
          have hwT : w ∈ T := hTclosed z hzT hw
          refine Finset.mem_sdiff.2 ⟨hwT, fun hwx => ?_⟩
          have hzx : threshReach S rprev x z :=
            (Finset.mem_filter.1 hwx).2.trans (threshReach_symm (Finset.mem_filter.1 hw).2)
          exact (Finset.mem_sdiff.1 hz).2 (Finset.mem_filter.2 ⟨hC_sub (hTC hzT), hzx⟩)
        by_cases hT'_le : 3 * T'.card ≤ 2 * S.card
        · exact ⟨T', Finset.sdiff_subset, hT'_closed, by omega, hT'_le⟩
        · push Not at hT'_le
          obtain ⟨U, hUT', hUcl, hUlo, hUhi⟩ := ih T' hT'_ssub (Finset.sdiff_subset.trans hTC)
            hT'_closed hT'_le
          exact ⟨U, hUT'.trans Finset.sdiff_subset, hUcl, hUlo, hUhi⟩
    obtain ⟨U, hUC, hUcl, hUlo, hUhi⟩ := hex_union C Finset.Subset.rfl hcomp_in_C hC_bal
    refine ⟨Rstar, U, hRstar_pos, hUC.trans hC_sub, hUlo, hUhi, ?_, ?_⟩
    · intro u hu v hv
      have huC : u ∈ C := hUC hu
      have hu_in_cu : u ∈ comp u :=
        Finset.mem_filter.2 ⟨hC_sub huC, Relation.ReflTransGen.refl⟩
      have hv_not_cu : v ∈ S \ comp u :=
        Finset.mem_sdiff.2 ⟨(Finset.mem_sdiff.1 hv).1, fun h =>
          (Finset.mem_sdiff.1 hv).2 (hUcl u hu h)⟩
      exact hcomp_closed u huC u hu_in_cu v hv_not_cu
    · intro u hu v hv
      exact hC_diam u (hUC hu) v (hUC hv)

end Papers.arxiv_2608_22488
