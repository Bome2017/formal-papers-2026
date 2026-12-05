module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Aboulker, Martin Milanič, Peter
   Muršič, Miguel A. Pizaña, "There are no nontrivial chordal square-complementary graphs",
   arXiv:2609.28702, https://arxiv.org/abs/2609.28702. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_28702.Defs
public import Mathlib.Combinatorics.SimpleGraph.Diam

import PaperLib.Combinatorics.VertexSpan.Metric
import Mathlib.Tactic.FinCases

/-!
# Connectivity, Radius, and Diameter of Square-Complementary Graphs

Direct formalization under standard Lean axioms of Theorem 2.1 from
`chordal-squco.tex` (`arXiv:2609.28702`): every nontrivial
square-complementary simple graph is connected with radius `3` and diameter in `{3, 4}`.

## Main declarations

- `Papers.arxiv_2609_28702.IsSquco.connected`: every nonempty squco graph is connected.
- `Papers.arxiv_2609_28702.IsSquco.three_le_radius`: every nontrivial squco graph has
  `3 ≤ G.radius`.
- `Papers.arxiv_2609_28702.IsSquco.ediam_le_four`: every nontrivial squco graph has
  `G.ediam ≤ 4`.
- `Papers.arxiv_2609_28702.IsSquco.radius_eq_three`,
  `Papers.arxiv_2609_28702.IsSquco.radius_toNat_eq_three`,
  `Papers.arxiv_2609_28702.IsSquco.ediam_eq_three_or_four`,
  `Papers.arxiv_2609_28702.IsSquco.diam_eq_three_or_four`,
  `Papers.arxiv_2609_28702.IsSquco.connected_radius_ediam`,
  `Papers.arxiv_2609_28702.IsSquco.connected_radius_diam`:
  full radius and diameter characterization of nontrivial squco graphs.
- `Papers.arxiv_2609_28702.radius_cycleGraph_seven`,
  `Papers.arxiv_2609_28702.ediam_cycleGraph_seven`,
  `Papers.arxiv_2609_28702.diam_cycleGraph_seven`: concrete non-vacuity evaluations on `C₇`.

## Source correspondence

- `chordal-squco.tex` (Section 2, lines 159–164).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_28702

open SimpleGraph

section RadiusDiameter

variable {V : Type*}

private lemma edist_compl_graphPower_two_le_one {G : SimpleGraph V} {u v : V}
    (h : (3 : ℕ∞) ≤ G.edist u v) : ((G.graphPower 2)ᶜ).edist u v ≤ 1 :=
  (edist_eq_one_iff_adj.mpr (compl_graphPower_two_adj_iff.mpr h)).le

private lemma edist_compl_graphPower_two_le_two {G : SimpleGraph V} {u w v : V}
    (huw : (3 : ℕ∞) ≤ G.edist u w) (hwv : (3 : ℕ∞) ≤ G.edist w v) :
    ((G.graphPower 2)ᶜ).edist u v ≤ 2 := by
  have h1 : ((G.graphPower 2)ᶜ).Adj u w := compl_graphPower_two_adj_iff.mpr huw
  have h2 : ((G.graphPower 2)ᶜ).Adj w v := compl_graphPower_two_adj_iff.mpr hwv
  have hlen := (Walk.cons h1 (Walk.cons h2 Walk.nil) : ((G.graphPower 2)ᶜ).Walk u v).edist_le
  simpa [one_add_one_eq_two] using hlen

private lemma three_le_or_three_le_of_five_le_add {a b : ℕ∞} (h : (5 : ℕ∞) ≤ a + b) :
    (3 : ℕ∞) ≤ a ∨ (3 : ℕ∞) ≤ b := by
  cases a with
  | top => exact Or.inl le_top
  | coe m =>
    cases b with
    | top => exact Or.inr le_top
    | coe n =>
      norm_cast at h ⊢
      omega

private lemma le_of_lt_succ_enat {n : ℕ} {a : ℕ∞} (h : a < ((n + 1 : ℕ) : ℕ∞)) :
    a ≤ (n : ℕ∞) := by
  cases a with
  | top => exact absurd h (not_lt_of_ge le_top)
  | coe m =>
    rw [Nat.cast_lt] at h
    exact Nat.cast_le.mpr (Nat.lt_succ_iff.mp h)

private lemma succ_le_of_lt_enat {n : ℕ} {a : ℕ∞} (h : (n : ℕ∞) < a) :
    ((n + 1 : ℕ) : ℕ∞) ≤ a := by
  cases a with
  | top => exact le_top
  | coe m =>
    rw [Nat.cast_lt] at h
    exact Nat.cast_le.mpr h

private lemma not_le_two_of_three_le {a : ℕ∞} (h3 : (3 : ℕ∞) ≤ a) : ¬ a ≤ 2 :=
  fun h2 ↦ absurd (h3.trans h2) (by decide)

private lemma eq_four_of_three_le_of_le_four_of_ne_three {a : ℕ∞}
    (h3 : (3 : ℕ∞) ≤ a) (h4 : a ≤ 4) (hne : a ≠ 3) : a = 4 := by
  rcases lt_or_eq_of_le h4 with hlt | rfl
  · exact absurd (le_antisymm (le_of_lt_succ_enat (n := 3) hlt) h3) hne
  · rfl

/-- Every nonempty square-complementary graph is connected. -/
theorem IsSquco.connected [Nonempty V] {G : SimpleGraph V} (hG : IsSquco G) : G.Connected := by
  by_contra hnc
  obtain ⟨e⟩ := isSquco_iff_iso_compl_graphPower.mp hG
  have hnot_pre : ¬ G.Preconnected := fun hp ↦ hnc ((connected_iff _).mpr ⟨hp, inferInstance⟩)
  rw [Preconnected] at hnot_pre
  push Not at hnot_pre
  obtain ⟨x, y, hnxy⟩ := hnot_pre
  let H := (G.graphPower 2)ᶜ
  have hreach_x : ∀ z : V, H.Reachable x z := by
    intro z
    by_cases hxz : G.Reachable x z
    · have hnzy : ¬ G.Reachable y z := fun hyz ↦ hnxy (hxz.trans hyz.symm)
      have hxy_adj : H.Adj x y := by
        refine compl_graphPower_two_adj_iff.mpr ?_
        rw [edist_eq_top_of_not_reachable hnxy]
        exact le_top
      have hyz_adj : H.Adj y z := by
        refine compl_graphPower_two_adj_iff.mpr ?_
        rw [edist_eq_top_of_not_reachable hnzy]
        exact le_top
      exact hxy_adj.reachable.trans hyz_adj.reachable
    · have hxz_adj : H.Adj x z := by
        refine compl_graphPower_two_adj_iff.mpr ?_
        rw [edist_eq_top_of_not_reachable hxz]
        exact le_top
      exact hxz_adj.reachable
  have hHconn : H.Connected :=
    (connected_iff _).mpr ⟨fun a b ↦ (hreach_x a).symm.trans (hreach_x b), ⟨x⟩⟩
  exact hnc (e.connected_iff.mpr hHconn)

/-- Every nontrivial square-complementary graph has radius at least `3`. -/
theorem IsSquco.three_le_radius [Nontrivial V] {G : SimpleGraph V} (hG : IsSquco G) :
    (3 : ℕ∞) ≤ G.radius := by
  obtain ⟨e⟩ := isSquco_iff_iso_compl_graphPower.mp hG
  have hconn : G.Connected := hG.connected
  by_contra! hlt
  have hle2 : G.radius ≤ 2 := le_of_lt_succ_enat (n := 2) hlt
  obtain ⟨u, hu⟩ := G.exists_eccent_eq_radius
  have hu2 : ∀ v : V, G.edist u v ≤ 2 := fun v ↦ edist_le_eccent.trans (hu.symm ▸ hle2)
  let H := (G.graphPower 2)ᶜ
  have hHconn : H.Connected := e.connected_iff.mp hconn
  obtain ⟨w, hwu⟩ := exists_ne u
  obtain ⟨v, huv⟩ := (hHconn u w).nonempty_neighborSet_left hwu.symm
  have h3 : (3 : ℕ∞) ≤ G.edist u v := compl_graphPower_two_adj_iff.mp huv
  exact not_le_two_of_three_le h3 (hu2 v)

/-- Every nontrivial square-complementary graph has extended diameter at most `4`. -/
theorem IsSquco.ediam_le_four [Nontrivial V] {G : SimpleGraph V} (hG : IsSquco G) :
    G.ediam ≤ 4 := by
  obtain ⟨e⟩ := isSquco_iff_iso_compl_graphPower.mp hG
  by_contra! hgt
  rw [ediam_eq_iSup_iSup_edist] at hgt
  obtain ⟨a, ha⟩ := lt_iSup_iff.mp hgt
  obtain ⟨b, hab⟩ := lt_iSup_iff.mp ha
  have h5 : (5 : ℕ∞) ≤ G.edist a b := succ_le_of_lt_enat (n := 4) hab
  have h3ab : (3 : ℕ∞) ≤ G.edist a b := le_trans (by decide : (3 : ℕ∞) ≤ 5) h5
  let H := (G.graphPower 2)ᶜ
  have hHecc : H.eccent a ≤ 2 := by
    rw [eccent_le_iff]
    intro z
    have htri : (5 : ℕ∞) ≤ G.edist a z + G.edist z b := h5.trans G.edist_triangle
    rcases three_le_or_three_le_of_five_le_add htri with haz | hzb
    · exact (edist_compl_graphPower_two_le_one haz).trans (by decide)
    · have hbz : (3 : ℕ∞) ≤ G.edist b z := G.edist_comm.symm ▸ hzb
      exact edist_compl_graphPower_two_le_two h3ab hbz
  have hHrad : H.radius ≤ 2 := radius_le_eccent.trans hHecc
  have hGrad : G.radius ≤ 2 := e.radius_eq ▸ hHrad
  exact not_le_two_of_three_le hG.three_le_radius hGrad

/-- Every nontrivial square-complementary graph has radius equal to `3`. -/
theorem IsSquco.radius_eq_three [Nontrivial V] {G : SimpleGraph V} (hG : IsSquco G) :
    G.radius = 3 := by
  have h3 : (3 : ℕ∞) ≤ G.radius := hG.three_le_radius
  have h4 : G.ediam ≤ 4 := hG.ediam_le_four
  have hr4 : G.radius ≤ 4 := radius_le_ediam.trans h4
  by_contra hne
  have hr_eq4 : G.radius = 4 := eq_four_of_three_le_of_le_four_of_ne_three h3 hr4 hne
  have hed_eq4 : G.ediam = 4 := le_antisymm h4 (hr_eq4 ▸ radius_le_ediam)
  obtain ⟨u, v, huv⟩ := G.exists_edist_eq_ediam_of_ne_top (by rw [hed_eq4]; decide)
  rw [hed_eq4] at huv
  obtain ⟨e⟩ := isSquco_iff_iso_compl_graphPower.mp hG
  let H := (G.graphPower 2)ᶜ
  have hHrad : H.radius = 4 := e.radius_eq.trans hr_eq4
  have hHu : (3 : ℕ∞) < H.eccent u := by
    have h4u : (4 : ℕ∞) ≤ H.eccent u := hHrad ▸ radius_le_eccent
    exact lt_of_lt_of_le (by decide : (3 : ℕ∞) < 4) h4u
  rw [eccent_def] at hHu
  obtain ⟨w, hw⟩ := lt_iSup_iff.mp hHu
  have h4uw : (4 : ℕ∞) ≤ H.edist u w := succ_le_of_lt_enat (n := 3) hw
  have hwecc : G.eccent w ≤ 3 := by
    rw [eccent_le_iff]
    intro y
    by_contra! hy3
    have h4wy : (4 : ℕ∞) ≤ G.edist w y := succ_le_of_lt_enat (n := 3) hy3
    have h3wy : (3 : ℕ∞) ≤ G.edist w y := le_trans (by decide : (3 : ℕ∞) ≤ 4) h4wy
    have hHyw : H.edist y w ≤ 1 := edist_compl_graphPower_two_le_one (G.edist_comm.symm ▸ h3wy)
    have h3Huy : (3 : ℕ∞) ≤ H.edist u y := by
      by_contra! hlt
      have h2Huy : H.edist u y ≤ 2 := le_of_lt_succ_enat (n := 2) hlt
      have h3Huw : H.edist u w ≤ 3 := by
        calc H.edist u w ≤ H.edist u y + H.edist y w := H.edist_triangle
          _ ≤ 2 + 1 := add_le_add h2Huy hHyw
          _ = 3 := by norm_num
      exact absurd (h4uw.trans h3Huw) (by decide)
    have hGuy : G.edist u y ≤ 2 := by
      by_contra! hgt
      have h3Guy : (3 : ℕ∞) ≤ G.edist u y := succ_le_of_lt_enat (n := 2) hgt
      have h1Huy : H.edist u y ≤ 1 := edist_compl_graphPower_two_le_one h3Guy
      exact absurd (h3Huy.trans h1Huy) (by decide)
    have h_or : ∀ z : V, G.edist u z ≤ 2 ∨ G.edist y z ≤ 2 := by
      intro z
      by_contra! hnot
      have h3uz : (3 : ℕ∞) ≤ G.edist u z := succ_le_of_lt_enat (n := 2) hnot.1
      have h3zy : (3 : ℕ∞) ≤ G.edist z y :=
        succ_le_of_lt_enat (n := 2) (G.edist_comm.symm ▸ hnot.2)
      have h2Huy : H.edist u y ≤ 2 := edist_compl_graphPower_two_le_two h3uz h3zy
      exact not_le_two_of_three_le h3Huy h2Huy
    have hGyv : G.edist y v ≤ 2 := by
      rcases h_or v with huv2 | hyv2
      · exact absurd (huv ▸ huv2) (by decide)
      · exact hyv2
    rcases edist_le_two_iff.mp hGyv with rfl | hyadj | ⟨b, hyb, hbv⟩
    · exact absurd (huv ▸ hGuy) (by decide)
    · have h4le3 : (4 : ℕ∞) ≤ 3 := by
        calc (4 : ℕ∞) = G.edist u v := huv.symm
          _ ≤ G.edist u y + G.edist y v := G.edist_triangle
          _ ≤ 2 + 1 := add_le_add hGuy (edist_eq_one_iff_adj.mpr hyadj).le
          _ = 3 := by norm_num
      exact absurd h4le3 (by decide)
    · have h3ub : (3 : ℕ∞) ≤ G.edist u b := by
        have htri : (4 : ℕ∞) ≤ G.edist u b + 1 := by
          calc (4 : ℕ∞) = G.edist u v := huv.symm
            _ ≤ G.edist u b + G.edist b v := G.edist_triangle
            _ ≤ G.edist u b + 1 := add_le_add_right (edist_eq_one_iff_adj.mpr hbv).le _
        have hlt : (2 : ℕ∞) < G.edist u b := by
          by_contra! h2
          have h3 : (4 : ℕ∞) ≤ 3 := htri.trans (add_le_add h2 le_rfl |>.trans (by norm_num))
          exact absurd h3 (by decide)
        exact succ_le_of_lt_enat (n := 2) hlt
      have h3bw : (3 : ℕ∞) ≤ G.edist b w := by
        have hby1 : G.edist b y ≤ 1 := (edist_eq_one_iff_adj.mpr hyb.symm).le
        have htri : (4 : ℕ∞) ≤ G.edist w b + 1 := by
          calc (4 : ℕ∞) ≤ G.edist w y := h4wy
            _ ≤ G.edist w b + G.edist b y := G.edist_triangle
            _ ≤ G.edist w b + 1 := add_le_add_right hby1 _
        have hlt : (2 : ℕ∞) < G.edist w b := by
          by_contra! h2
          have h3 : (4 : ℕ∞) ≤ 3 := htri.trans (add_le_add h2 le_rfl |>.trans (by norm_num))
          exact absurd h3 (by decide)
        exact G.edist_comm.symm ▸ succ_le_of_lt_enat (n := 2) hlt
      have h2Huw : H.edist u w ≤ 2 := edist_compl_graphPower_two_le_two h3ub h3bw
      exact absurd (h4uw.trans h2Huw) (by decide)
  have hGrad3 : G.radius ≤ 3 := radius_le_eccent.trans hwecc
  exact absurd (hr_eq4 ▸ hGrad3) (by decide)

/-- Every nontrivial square-complementary graph has natural-number radius `3`. -/
theorem IsSquco.radius_toNat_eq_three [Nontrivial V] {G : SimpleGraph V} (hG : IsSquco G) :
    G.radius.toNat = 3 := by
  rw [hG.radius_eq_three]
  rfl

/-- Every nontrivial square-complementary graph has extended diameter equal to `3` or `4`. -/
theorem IsSquco.ediam_eq_three_or_four [Nontrivial V] {G : SimpleGraph V} (hG : IsSquco G) :
    G.ediam = 3 ∨ G.ediam = 4 := by
  have h3 : (3 : ℕ∞) ≤ G.ediam := hG.radius_eq_three ▸ radius_le_ediam
  have h4 : G.ediam ≤ 4 := hG.ediam_le_four
  by_cases h : G.ediam = 3
  · exact Or.inl h
  · exact Or.inr (eq_four_of_three_le_of_le_four_of_ne_three h3 h4 h)

/-- Every nontrivial square-complementary graph has finite diameter equal to `3` or `4`. -/
theorem IsSquco.diam_eq_three_or_four [Nontrivial V] {G : SimpleGraph V} (hG : IsSquco G) :
    G.diam = 3 ∨ G.diam = 4 := by
  rcases hG.ediam_eq_three_or_four with h3 | h4
  · exact Or.inl (by rw [diam, h3]; rfl)
  · exact Or.inr (by rw [diam, h4]; rfl)

/-- Every nontrivial square-complementary graph is connected with extended radius `3` and extended
diameter in `{3, 4}`. -/
theorem IsSquco.connected_radius_ediam [Nontrivial V] {G : SimpleGraph V} (hG : IsSquco G) :
    G.Connected ∧ G.radius = 3 ∧ (G.ediam = 3 ∨ G.ediam = 4) :=
  ⟨hG.connected, hG.radius_eq_three, hG.ediam_eq_three_or_four⟩

/-- Every nontrivial square-complementary graph is connected with radius `3` and diameter in
`{3, 4}`. -/
theorem IsSquco.connected_radius_diam [Nontrivial V] {G : SimpleGraph V} (hG : IsSquco G) :
    G.Connected ∧ G.radius.toNat = 3 ∧ (G.diam = 3 ∨ G.diam = 4) :=
  ⟨hG.connected, hG.radius_toNat_eq_three, hG.diam_eq_three_or_four⟩

/-- Concrete witness check: `cycleGraph 7` is connected. -/
theorem connected_cycleGraph_seven : (cycleGraph 7).Connected :=
  isSquco_cycleGraph_seven.connected

/-- Concrete witness check: `cycleGraph 7` has radius `3`. -/
theorem radius_cycleGraph_seven : (cycleGraph 7).radius = 3 :=
  isSquco_cycleGraph_seven.radius_eq_three

/-- Concrete witness check: `cycleGraph 7` has extended diameter `3`. -/
theorem ediam_cycleGraph_seven : (cycleGraph 7).ediam = 3 := by
  have hle : (cycleGraph 7).ediam ≤ 3 := by
    refine ediam_le_of_edist_le fun u v ↦ ?_
    have hstep : ∀ x y : Fin 7, x = y ∨ (cycleGraph 7).Adj x y ∨
        (∃ w : Fin 7, (cycleGraph 7).Adj x w ∧ (cycleGraph 7).Adj w y) ∨
        (∃ w₁ w₂ : Fin 7, (cycleGraph 7).Adj x w₁ ∧ (cycleGraph 7).Adj w₁ w₂ ∧
          (cycleGraph 7).Adj w₂ y) := by
      decide
    rcases hstep u v with rfl | huv | ⟨w, huw, hwv⟩ | ⟨w₁, w₂, h1, h2, h3⟩
    · simp
    · exact (edist_eq_one_iff_adj.mpr huv).le.trans (by norm_num)
    · exact (Walk.cons huw (Walk.cons hwv Walk.nil)).edist_le.trans (by norm_num)
    · exact (Walk.cons h1 (Walk.cons h2 (Walk.cons h3 Walk.nil))).edist_le.trans (by norm_num)
  exact le_antisymm hle (radius_cycleGraph_seven ▸ radius_le_ediam)

/-- Concrete witness check: `cycleGraph 7` has diameter `3`. -/
theorem diam_cycleGraph_seven : (cycleGraph 7).diam = 3 := by
  rw [diam, ediam_cycleGraph_seven]
  rfl

end RadiusDiameter

end Papers.arxiv_2609_28702
