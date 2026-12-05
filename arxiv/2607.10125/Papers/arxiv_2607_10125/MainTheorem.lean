module

public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Papers.arxiv_2607_10125.LeastSquares

import PaperLib.Combinatorics.SimpleGraph.OddGirth
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions

/-!
# Finite Three-Colourable `(0,2)`-Graphs Are Bipartite

This module formalizes Sections 4 and 5, the main bipartiteness theorem, and the chromatic-number
corollary of Christopher Williamson, *Finite Three-Colourable $(0,2)$-Graphs Are Bipartite*
(`arXiv:2607.10125v1`, `final02__1_.tex`, lines 58–60 and 277–342),
together with intended-domain non-vacuity and hypothesis-sharpness witnesses.

Given a proper vertex colouring `c : G.Coloring (ZMod 3)`, the integer edge-sign
`Papers.arxiv_2607_10125.coloringEdgeSign` and real edge-label
`Papers.arxiv_2607_10125.coloringEdgeLabel` assign `+1` to oriented edges `x → y` satisfying
`c y = c x + 1` and `-1` otherwise (equivalently, when `c y = c x - 1`). Modulo `3`,
`coloringEdgeSign` agrees with `c y - c x`, so its sum around any closed walk is divisible by `3`.
Along a closed walk of length `4`, the sum of four `±1` signs lies in `{-4, -2, 0, 2, 4}`; the
unique residue-`0` multiple of `3` in this range is `0`, making `coloringEdgeLabel` square-closed.

On a finite `(0,2)`-graph, the least-squares exactness theorem expresses `coloringEdgeLabel` as a
discrete gradient `edgeGrad G F`. Consequently the walk sum of `coloringEdgeLabel` vanishes around
every closed walk, forcing every closed walk and cycle of a finite `3`-colourable `(0,2)`-graph to
have even length. Combining this with König's odd-cycle characterization of bipartiteness
(`SimpleGraph.isBipartite_iff_not_exists_odd_isCycle` from
`PaperLib.Combinatorics.SimpleGraph.OddGirth`) yields that every finite `3`-colourable
`(0,2)`-graph is bipartite, so no finite `(0,2)`-graph has chromatic number equal to `3`.

## Main declarations

* Colouring edge-sign, real edge-label `η`, mod-`3` telescoping, and square-closedness:
  `coloringEdgeSign`, `coloringEdgeSign_def`, `coloringEdgeSign_symm`,
  `coloringEdgeSign_eq_one_of_eq_add_one`, `coloringEdgeSign_eq_neg_one_of_eq_sub_one`,
  `coloringEdgeSign_eq_one_or_neg_one`, `cast_coloringEdgeSign_zmod_three`,
  `coloringEdgeLabel`, `coloringEdgeLabel_def`, `coloringEdgeLabel_apply`,
  `coloringEdgeLabel_eq_cast_coloringEdgeSign`, `coloringEdgeLabel_eval_of_eq_add_one`,
  `coloringEdgeLabel_eval_of_eq_sub_one`, `coloringEdgeLabel_apply_eq_one_or_neg_one`,
  `abs_coloringEdgeLabel_apply`, `coloringEdgeLabel_walkSum_eq_cast_sum`,
  `cast_sum_map_coloringEdgeSign_zmod_three`, `dvd_sum_map_coloringEdgeSign_closed`,
  `even_sum_map_coloringEdgeSign_iff`, `abs_sum_map_coloringEdgeSign_le`,
  `coloringEdgeLabel_walkSum_eq_zero_of_length_four`, `isSquareClosed_coloringEdgeLabel`,
  `IsZeroTwoGraph.exists_edgeGrad_eq_coloringEdgeLabel`.
* Closed-walk parity, main theorem, and chromatic-number exclusion:
  `IsZeroTwoGraph.even_length_walk_of_colorable_three`,
  `IsZeroTwoGraph.not_odd_length_isCycle_of_colorable_three`,
  `IsZeroTwoGraph.isBipartite_of_colorable_three`,
  `IsZeroTwoGraph.colorable_three_iff_isBipartite`,
  `IsZeroTwoGraph.chromaticNumber_ne_three`,
  `not_exists_isZeroTwoGraph_chromaticNumber_eq_three`,
  `IsZeroTwoGraph.chromaticNumber_le_two_or_four_le`.
* Intended-domain non-vacuity (`Q₃`) and hypothesis-sharpness witnesses (`K₄`, `C₅`):
  `threeCubeGraph`, `threeCubeGraph_def`, `isZeroTwoGraph_threeCubeGraph`,
  `colorable_three_threeCubeGraph`, `isBipartite_threeCubeGraph`,
  `chromaticNumber_threeCubeGraph`, `encard_commonNeighbors_threeCubeGraph_eq_two`,
  `commonNeighbors_threeCubeGraph_eq_empty`, `encard_commonNeighbors_threeCubeGraph_eq_zero`,
  `isZeroTwoGraph_top_fin_four`, `isZeroTwoGraph_top_fin_four_sharpness`,
  `not_isZeroTwoGraph_cycleGraph_five`, `not_isZeroTwoGraph_cycleGraph_five_sharpness`.

## Source correspondence

* Section 4, definition of the colouring edge-label $\eta$ and mod-$3$ congruence
  (`final02__1_.tex`, lines 281–309):
  `coloringEdgeSign`, `cast_coloringEdgeSign_zmod_three`, `coloringEdgeLabel`,
  `coloringEdgeLabel_walkSum_eq_cast_sum`, `cast_sum_map_coloringEdgeSign_zmod_three`,
  `dvd_sum_map_coloringEdgeSign_closed`.
* Section 4, Lemma 7 (`lem:eta-square-closed`, lines 291–315):
  `coloringEdgeLabel_walkSum_eq_zero_of_length_four`, `isSquareClosed_coloringEdgeLabel`.
* Section 4, Equation (3) (`eq:eta-gradient`, lines 317–320):
  `IsZeroTwoGraph.exists_edgeGrad_eq_coloringEdgeLabel`.
* Section 5, odd-cycle exclusion (`final02__1_.tex`, lines 324–333, using
  `SimpleGraph.isBipartite_iff_not_exists_odd_isCycle` from
  `PaperLib.Combinatorics.SimpleGraph.OddGirth`):
  `IsZeroTwoGraph.even_length_walk_of_colorable_three`,
  `IsZeroTwoGraph.not_odd_length_isCycle_of_colorable_three`.
* Section 1 & Section 5, Theorem 2 (`thm:main`, lines 58–60 and 333):
  `IsZeroTwoGraph.isBipartite_of_colorable_three`,
  `IsZeroTwoGraph.colorable_three_iff_isBipartite`.
* Section 1 & Section 5, Corollary 8 (`final02__1_.tex`, lines 59–60 and 335–341):
  `IsZeroTwoGraph.chromaticNumber_ne_three`,
  `not_exists_isZeroTwoGraph_chromaticNumber_eq_three`,
  `IsZeroTwoGraph.chromaticNumber_le_two_or_four_le`.
-/

@[expose] public section

open Finset SimpleGraph

namespace Papers.arxiv_2607_10125

/-! ### 1. The Colouring Edge-Label `η` and Square-Closedness -/

section ColoringEdgeLabel

variable {V : Type*} {G : SimpleGraph V}

/-- Integer sign (`±1`) assigned to an oriented dart `d` of `G` by a proper `ZMod 3`-colouring `c`:
`+1` when `c d.snd = c d.fst + 1` and `-1` otherwise (equivalently, when
`c d.snd = c d.fst - 1`). -/
def coloringEdgeSign (G : SimpleGraph V) (c : G.Coloring (ZMod 3)) (d : G.Dart) : ℤ :=
  if c d.snd = c d.fst + 1 then 1 else -1

/-- Definitional expansion of `coloringEdgeSign`. -/
theorem coloringEdgeSign_def (G : SimpleGraph V) (c : G.Coloring (ZMod 3)) (d : G.Dart) :
    coloringEdgeSign G c d = if c d.snd = c d.fst + 1 then 1 else -1 :=
  rfl

/-- Reversing the orientation of a dart negates `coloringEdgeSign`. -/
@[simp, grind =]
theorem coloringEdgeSign_symm (c : G.Coloring (ZMod 3)) (d : G.Dart) :
    coloringEdgeSign G c d.symm = -coloringEdgeSign G c d := by
  have hne : c d.fst ≠ c d.snd := c.valid d.adj
  have hcases :
      ∀ a b : ZMod 3, a ≠ b →
        (if a = b + 1 then (1 : ℤ) else -1) = -(if b = a + 1 then (1 : ℤ) else -1) := by
    decide
  have hfst : d.symm.fst = d.snd := rfl
  have hsnd : d.symm.snd = d.fst := rfl
  rw [coloringEdgeSign_def, coloringEdgeSign_def, hfst, hsnd]
  exact hcases (c d.fst) (c d.snd) hne

/-- If `c d.snd = c d.fst + 1`, then `coloringEdgeSign G c d = 1`. -/
theorem coloringEdgeSign_eq_one_of_eq_add_one (c : G.Coloring (ZMod 3)) {d : G.Dart}
    (h : c d.snd = c d.fst + 1) :
    coloringEdgeSign G c d = 1 := by
  simp [coloringEdgeSign_def, h]

/-- If `c d.snd = c d.fst - 1`, then `coloringEdgeSign G c d = -1`. -/
theorem coloringEdgeSign_eq_neg_one_of_eq_sub_one (c : G.Coloring (ZMod 3)) {d : G.Dart}
    (h : c d.snd = c d.fst - 1) :
    coloringEdgeSign G c d = -1 := by
  have hne : c d.snd ≠ c d.fst + 1 := by
    have hdistinct : ∀ a : ZMod 3, a + 1 ≠ a - 1 := by decide
    exact fun hadd ↦ hdistinct (c d.fst) (hadd.symm.trans h)
  simp [coloringEdgeSign_def, hne]

/-- For every dart `d`, `coloringEdgeSign G c d` is either `1` or `-1`. -/
theorem coloringEdgeSign_eq_one_or_neg_one (c : G.Coloring (ZMod 3)) (d : G.Dart) :
    coloringEdgeSign G c d = 1 ∨ coloringEdgeSign G c d = -1 := by
  rw [coloringEdgeSign_def]
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- Modulo `3`, the integer sign `coloringEdgeSign G c d` represents the colour difference
`c d.snd - c d.fst` in `ZMod 3`. -/
@[simp]
theorem cast_coloringEdgeSign_zmod_three (c : G.Coloring (ZMod 3)) (d : G.Dart) :
    (coloringEdgeSign G c d : ZMod 3) = c d.snd - c d.fst := by
  rcases eq_add_one_or_eq_sub_one_of_adj c d.adj with h | h
  · rw [coloringEdgeSign_eq_one_of_eq_add_one c h, h, Int.cast_one]
    ring
  · rw [coloringEdgeSign_eq_neg_one_of_eq_sub_one c h, h, Int.cast_neg, Int.cast_one]
    ring

/-- Real edge-label `η` induced by a proper `ZMod 3`-colouring `c` of `G`, assigning `+1` to
oriented edges `x → y` with `c y = c x + 1` and `-1` when `c y = c x - 1`. -/
def coloringEdgeLabel (G : SimpleGraph V) (c : G.Coloring (ZMod 3)) : EdgeLabel G where
  toFun d := if c d.snd = c d.fst + 1 then 1 else -1
  map_symm' d := by
    have hcast : ∀ d' : G.Dart,
        (if c d'.snd = c d'.fst + 1 then (1 : ℝ) else -1) = (coloringEdgeSign G c d' : ℝ) := by
      intro d'
      rw [coloringEdgeSign_def]
      split_ifs <;> simp
    rw [hcast d.symm, hcast d, coloringEdgeSign_symm, Int.cast_neg]

/-- Definitional expansion of `coloringEdgeLabel`. -/
theorem coloringEdgeLabel_def (G : SimpleGraph V) (c : G.Coloring (ZMod 3)) :
    coloringEdgeLabel G c =
      ⟨fun d ↦ if c d.snd = c d.fst + 1 then 1 else -1, (coloringEdgeLabel G c).map_symm'⟩ :=
  rfl

@[grind =]
theorem coloringEdgeLabel_apply (c : G.Coloring (ZMod 3)) (d : G.Dart) :
    coloringEdgeLabel G c d = if c d.snd = c d.fst + 1 then 1 else -1 :=
  rfl

/-- Each real value of `coloringEdgeLabel G c` is the integer cast of `coloringEdgeSign G c`. -/
theorem coloringEdgeLabel_eq_cast_coloringEdgeSign (c : G.Coloring (ZMod 3)) (d : G.Dart) :
    coloringEdgeLabel G c d = (coloringEdgeSign G c d : ℝ) := by
  rw [coloringEdgeLabel_apply, coloringEdgeSign_def]
  split_ifs <;> simp

/-- On an edge `h : G.Adj x y` with `c y = c x + 1`, `(coloringEdgeLabel G c).eval h = 1`. -/
theorem coloringEdgeLabel_eval_of_eq_add_one (c : G.Coloring (ZMod 3)) {x y : V} (h : G.Adj x y)
    (hc : c y = c x + 1) :
    (coloringEdgeLabel G c).eval h = 1 := by
  simp [EdgeLabel.eval_def, coloringEdgeLabel_apply, hc]

/-- On an edge `h : G.Adj x y` with `c y = c x - 1`, `(coloringEdgeLabel G c).eval h = -1`. -/
theorem coloringEdgeLabel_eval_of_eq_sub_one (c : G.Coloring (ZMod 3)) {x y : V} (h : G.Adj x y)
    (hc : c y = c x - 1) :
    (coloringEdgeLabel G c).eval h = -1 := by
  rw [EdgeLabel.eval_def, coloringEdgeLabel_eq_cast_coloringEdgeSign,
    coloringEdgeSign_eq_neg_one_of_eq_sub_one c hc, Int.cast_neg, Int.cast_one]

/-- Every oriented edge receives label `1` or `-1` under `coloringEdgeLabel`. -/
theorem coloringEdgeLabel_apply_eq_one_or_neg_one (c : G.Coloring (ZMod 3)) (d : G.Dart) :
    coloringEdgeLabel G c d = 1 ∨ coloringEdgeLabel G c d = -1 := by
  rw [coloringEdgeLabel_apply]
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

@[simp, grind =]
theorem abs_coloringEdgeLabel_apply (c : G.Coloring (ZMod 3)) (d : G.Dart) :
    |coloringEdgeLabel G c d| = 1 := by
  rcases coloringEdgeLabel_apply_eq_one_or_neg_one c d with h | h <;> simp [h]

/-- The real walk sum of `coloringEdgeLabel G c` along any walk `W` equals the cast of the integer
sum of `coloringEdgeSign G c` along `W.darts`. -/
theorem coloringEdgeLabel_walkSum_eq_cast_sum (c : G.Coloring (ZMod 3)) {u v : V}
    (W : G.Walk u v) :
    (coloringEdgeLabel G c).walkSum W = (((W.darts.map (coloringEdgeSign G c)).sum : ℤ) : ℝ) := by
  induction W with
  | nil => simp
  | cons h p ih =>
    rw [EdgeLabel.walkSum_cons, coloringEdgeLabel_eq_cast_coloringEdgeSign, ih, Walk.darts_cons,
      List.map_cons, List.sum_cons, Int.cast_add]

/-- Along any walk `W` from `u` to `v`, the integer sum of `coloringEdgeSign G c` reduces modulo
`3` to the endpoint colour difference `c v - c u`. -/
theorem cast_sum_map_coloringEdgeSign_zmod_three (c : G.Coloring (ZMod 3)) {u v : V}
    (W : G.Walk u v) :
    (((W.darts.map (coloringEdgeSign G c)).sum : ℤ) : ZMod 3) = c v - c u := by
  induction W with
  | nil => simp
  | cons h p ih =>
    rw [Walk.darts_cons, List.map_cons, List.sum_cons, Int.cast_add,
      cast_coloringEdgeSign_zmod_three, ih]
    ring

/-- Around any closed walk `W`, the integer sum of `coloringEdgeSign G c` is divisible by `3`. -/
theorem dvd_sum_map_coloringEdgeSign_closed (c : G.Coloring (ZMod 3)) {u : V}
    (W : G.Walk u u) :
    (3 : ℤ) ∣ (W.darts.map (coloringEdgeSign G c)).sum := by
  have hz : (((W.darts.map (coloringEdgeSign G c)).sum : ℤ) : ZMod 3) = 0 := by
    rw [cast_sum_map_coloringEdgeSign_zmod_three, sub_self]
  simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp hz

/-- The integer sum of `coloringEdgeSign G c` along any walk `W` is even if and only if `W.length`
is even, since every dart contributes `±1`. -/
theorem even_sum_map_coloringEdgeSign_iff (c : G.Coloring (ZMod 3)) {u v : V}
    (W : G.Walk u v) :
    Even (W.darts.map (coloringEdgeSign G c)).sum ↔ Even W.length := by
  induction W with
  | nil => simp
  | cons h p ih =>
    rw [Walk.darts_cons, List.map_cons, List.sum_cons, Walk.length_cons, Int.even_add,
      Nat.even_add_one]
    have hnot_even : ¬ Even (coloringEdgeSign G c ⟨(_, _), h⟩) := by
      rcases coloringEdgeSign_eq_one_or_neg_one c ⟨(_, _), h⟩ with hs | hs <;> simp [hs]
    rw [iff_false_left hnot_even, ← ih]

/-- The absolute value of the integer sum of `coloringEdgeSign G c` along `W` is at most
`W.length`. -/
theorem abs_sum_map_coloringEdgeSign_le (c : G.Coloring (ZMod 3)) {u v : V}
    (W : G.Walk u v) :
    |(W.darts.map (coloringEdgeSign G c)).sum| ≤ W.length := by
  induction W with
  | nil => simp
  | cons h p ih =>
    rw [Walk.darts_cons, List.map_cons, List.sum_cons, Walk.length_cons, Nat.cast_add,
      Nat.cast_one]
    have habs : |coloringEdgeSign G c ⟨(_, _), h⟩| = 1 := by
      rcases coloringEdgeSign_eq_one_or_neg_one c ⟨(_, _), h⟩ with hs | hs <;> simp [hs]
    have htri := abs_add_le (coloringEdgeSign G c ⟨(_, _), h⟩)
      (p.darts.map (coloringEdgeSign G c)).sum
    linarith

/-- The walk sum of `coloringEdgeLabel G c` around any closed walk `W` of length `4` vanishes. -/
theorem coloringEdgeLabel_walkSum_eq_zero_of_length_four (c : G.Coloring (ZMod 3)) {u : V}
    (W : G.Walk u u) (hW : W.length = 4) :
    (coloringEdgeLabel G c).walkSum W = 0 := by
  rw [coloringEdgeLabel_walkSum_eq_cast_sum, Int.cast_eq_zero]
  let s : ℤ := (W.darts.map (coloringEdgeSign G c)).sum
  change s = 0
  have hdvd : (3 : ℤ) ∣ s := dvd_sum_map_coloringEdgeSign_closed c W
  have heven : Even s :=
    (even_sum_map_coloringEdgeSign_iff c W).mpr (by rw [hW]; decide)
  have habs : |s| ≤ 4 := by
    simpa only [hW, Nat.cast_ofNat] using abs_sum_map_coloringEdgeSign_le c W
  obtain ⟨k, hk⟩ := hdvd
  obtain ⟨m, hm⟩ := heven
  rw [abs_le] at habs
  omega

/-- For any proper `ZMod 3`-colouring `c` of `G`, the induced real edge-label
`coloringEdgeLabel G c` has sum zero around every `4`-cycle. -/
theorem isSquareClosed_coloringEdgeLabel (c : G.Coloring (ZMod 3)) :
    (coloringEdgeLabel G c).IsSquareClosed := by
  rw [EdgeLabel.isSquareClosed_def]
  intro _ C _ hlen
  exact coloringEdgeLabel_walkSum_eq_zero_of_length_four c C hlen

end ColoringEdgeLabel

section ColoringEdgeLabelGradient

variable {V : Type*} [Finite V] {G : SimpleGraph V}

/-- On any finite `(0,2)`-graph `G`, the colouring edge-label `coloringEdgeLabel G c` induced by a
proper `ZMod 3`-colouring `c` is the discrete gradient `edgeGrad G F` of a vertex function
`F : V → ℝ`. -/
theorem IsZeroTwoGraph.exists_edgeGrad_eq_coloringEdgeLabel (hG : IsZeroTwoGraph G)
    (c : G.Coloring (ZMod 3)) :
    ∃ F : V → ℝ, coloringEdgeLabel G c = edgeGrad G F :=
  exists_edgeGrad_eq_of_isSquareClosed hG (isSquareClosed_coloringEdgeLabel c)

end ColoringEdgeLabelGradient

/-! ### 2. Main Theorem and Chromatic-Number Corollary -/

section MainTheorem

variable {V : Type*} [Finite V] {G : SimpleGraph V}

/-- In a finite `3`-colourable `(0,2)`-graph, every closed walk has even length. -/
theorem IsZeroTwoGraph.even_length_walk_of_colorable_three (hG : IsZeroTwoGraph G)
    (hc : G.Colorable 3) {u : V} (W : G.Walk u u) :
    Even W.length := by
  obtain ⟨c⟩ := colorable_three_iff_nonempty_coloring_zmod_three.mp hc
  obtain ⟨F, hF⟩ := hG.exists_edgeGrad_eq_coloringEdgeLabel c
  have hsum : (coloringEdgeLabel G c).walkSum W = 0 := by
    rw [hF]
    exact edgeGrad_walkSum_closed F W
  rw [coloringEdgeLabel_walkSum_eq_cast_sum c W, Int.cast_eq_zero] at hsum
  exact (even_sum_map_coloringEdgeSign_iff c W).mp (by simp [hsum])

/-- A finite `3`-colourable `(0,2)`-graph contains no cycle of odd length. -/
theorem IsZeroTwoGraph.not_odd_length_isCycle_of_colorable_three (hG : IsZeroTwoGraph G)
    (hc : G.Colorable 3) {u : V} (C : G.Walk u u) (hC : C.IsCycle) :
    ¬ Odd C.length := by
  have hn : C.length - 3 + 3 = C.length := Nat.sub_add_cancel hC.three_le_length
  obtain ⟨f⟩ := (cycleGraph_isContained_iff (by omega : 2 < C.length - 3 + 3)).mpr
    ⟨u, C, hC, hn.symm⟩
  have heven :=
    hG.even_length_walk_of_colorable_three hc ((cycleGraph.cycle (C.length - 3)).map f.toHom)
  rw [Walk.length_map, cycleGraph.length_cycle, hn] at heven
  exact Nat.not_odd_iff_even.mpr heven

/-- Every finite `3`-colourable `(0,2)`-graph is bipartite. -/
theorem IsZeroTwoGraph.isBipartite_of_colorable_three (hG : IsZeroTwoGraph G)
    (hc : G.Colorable 3) :
    G.IsBipartite :=
  isBipartite_iff_not_exists_odd_isCycle.mpr
    fun ⟨_, C, hC, hodd⟩ ↦ hG.not_odd_length_isCycle_of_colorable_three hc C hC hodd

/-- On a finite `(0,2)`-graph, `3`-colourability is equivalent to bipartiteness. -/
theorem IsZeroTwoGraph.colorable_three_iff_isBipartite (hG : IsZeroTwoGraph G) :
    G.Colorable 3 ↔ G.IsBipartite :=
  ⟨hG.isBipartite_of_colorable_three, fun h ↦ h.mono (by decide)⟩

/-- No finite `(0,2)`-graph has chromatic number equal to `3`. -/
theorem IsZeroTwoGraph.chromaticNumber_ne_three (hG : IsZeroTwoGraph G) :
    G.chromaticNumber ≠ 3 := by
  intro hchi
  have hc3 : G.Colorable 3 :=
    (chromaticNumber_le_iff_colorable (n := 3)).mp (by simp [hchi])
  have hle2 : G.chromaticNumber ≤ 2 :=
    chromaticNumber_le_two_iff_isBipartite.mpr (hG.isBipartite_of_colorable_three hc3)
  rw [hchi] at hle2
  exact absurd hle2 (by decide)

/-- On any finite vertex type `V`, there is no `(0,2)`-graph with chromatic number `3`. -/
theorem not_exists_isZeroTwoGraph_chromaticNumber_eq_three :
    ¬ ∃ G : SimpleGraph V, IsZeroTwoGraph G ∧ G.chromaticNumber = 3 := by
  rintro ⟨G, hG, hchi⟩
  exact hG.chromaticNumber_ne_three hchi

/-- Every finite `(0,2)`-graph has chromatic number at most `2` or at least `4`. -/
theorem IsZeroTwoGraph.chromaticNumber_le_two_or_four_le (hG : IsZeroTwoGraph G) :
    G.chromaticNumber ≤ 2 ∨ 4 ≤ G.chromaticNumber := by
  by_cases hc3 : G.Colorable 3
  · exact Or.inl (chromaticNumber_le_two_iff_isBipartite.mpr
      (hG.isBipartite_of_colorable_three hc3))
  · refine Or.inr ?_
    have h4 : ((4 : ℕ) : ℕ∞) ≤ G.chromaticNumber :=
      le_chromaticNumber_iff_colorable.mpr fun m hm ↦ by
        by_contra hm4
        exact hc3 (hm.mono (by omega))
    exact h4

end MainTheorem

/-! ### 3. Intended-Domain Non-Vacuity and Hypothesis-Sharpness Witnesses -/

section Witnesses

/-- The `3`-dimensional hypercube graph `Q₃ = (K₂ □ K₂) □ K₂` on `(Bool × Bool) × Bool`. -/
def threeCubeGraph : SimpleGraph ((Bool × Bool) × Bool) :=
  ((⊤ : SimpleGraph Bool) □ (⊤ : SimpleGraph Bool)) □ (⊤ : SimpleGraph Bool)

/-- Definitional expansion of `threeCubeGraph`. -/
theorem threeCubeGraph_def :
    threeCubeGraph = ((⊤ : SimpleGraph Bool) □ (⊤ : SimpleGraph Bool)) □ (⊤ : SimpleGraph Bool) :=
  rfl

/-- The `3`-cube graph `Q₃` is a `(0,2)`-graph. -/
theorem isZeroTwoGraph_threeCubeGraph : IsZeroTwoGraph threeCubeGraph := by
  rw [threeCubeGraph_def]
  exact (isZeroTwoGraph_top_bool.boxProd isZeroTwoGraph_top_bool).boxProd isZeroTwoGraph_top_bool

/-- The `3`-cube graph `Q₃` is `3`-colourable, witnessed by Hamming weight modulo `3`. -/
theorem colorable_three_threeCubeGraph : threeCubeGraph.Colorable 3 := by
  refine colorable_three_iff_nonempty_coloring_zmod_three.mpr
    ⟨Coloring.mk (fun v ↦
      (if v.1.1 then 1 else 0) + (if v.1.2 then 1 else 0) + (if v.2 then 1 else 0)) ?_⟩
  rintro ⟨⟨a₁, b₁⟩, c₁⟩ ⟨⟨a₂, b₂⟩, c₂⟩ hadj
  rw [threeCubeGraph_def] at hadj
  cases a₁ <;> cases b₁ <;> cases c₁ <;> cases a₂ <;> cases b₂ <;> cases c₂ <;>
    simp_all

/-- The `3`-cube graph `Q₃` is bipartite (derived from
`IsZeroTwoGraph.isBipartite_of_colorable_three` applied to its `ZMod 3` Hamming-weight
colouring). -/
theorem isBipartite_threeCubeGraph : threeCubeGraph.IsBipartite :=
  isZeroTwoGraph_threeCubeGraph.isBipartite_of_colorable_three colorable_three_threeCubeGraph

/-- The `3`-cube graph `Q₃` has chromatic number `2`. -/
theorem chromaticNumber_threeCubeGraph : threeCubeGraph.chromaticNumber = 2 := by
  refine chromaticNumber_eq_two_iff.mpr ⟨isBipartite_threeCubeGraph, ?_⟩
  intro hbot
  have hadj : threeCubeGraph.Adj ((false, false), false) ((false, false), true) := by
    rw [threeCubeGraph_def]
    exact Or.inr ⟨by decide, rfl⟩
  rw [hbot] at hadj
  exact hadj

/-- Non-degeneracy witness on `Q₃`: the vertices `((false, false), false)` and
`((true, true), false)` at distance `2` have exactly `2` common neighbours. -/
theorem encard_commonNeighbors_threeCubeGraph_eq_two :
    (threeCubeGraph.commonNeighbors ((false, false), false) ((true, true), false)).encard = 2 := by
  have hset :
      threeCubeGraph.commonNeighbors ((false, false), false) ((true, true), false) =
        {((true, false), false), ((false, true), false)} := by
    ext ⟨⟨a, b⟩, c⟩
    cases a <;> cases b <;> cases c <;> simp [threeCubeGraph_def, mem_commonNeighbors]
  rw [hset, Set.encard_pair (by decide)]

/-- Non-degeneracy witness on `Q₃`: the antipodal vertices `((false, false), false)` and
`((true, true), true)` share `0` common neighbours. -/
theorem commonNeighbors_threeCubeGraph_eq_empty :
    threeCubeGraph.commonNeighbors ((false, false), false) ((true, true), true) = ∅ := by
  ext ⟨⟨a, b⟩, c⟩
  cases a <;> cases b <;> cases c <;> simp [threeCubeGraph_def, mem_commonNeighbors]

/-- Extended-cardinality form of `commonNeighbors_threeCubeGraph_eq_empty`. -/
theorem encard_commonNeighbors_threeCubeGraph_eq_zero :
    (threeCubeGraph.commonNeighbors ((false, false), false) ((true, true), true)).encard = 0 := by
  rw [commonNeighbors_threeCubeGraph_eq_empty, Set.encard_empty]

/-- Sharpness of `Colorable 3`: the complete graph `K₄` on `Fin 4` is a finite `(0,2)`-graph,
since every two distinct vertices share the remaining `2` vertices as common neighbours. -/
theorem isZeroTwoGraph_top_fin_four : IsZeroTwoGraph (⊤ : SimpleGraph (Fin 4)) := by
  rw [isZeroTwoGraph_iff]
  intro x y hxy
  right
  let s : Finset (Fin 4) := (univ.erase x).erase y
  have hcoe : (s : Set (Fin 4)) = (⊤ : SimpleGraph (Fin 4)).commonNeighbors x y := by
    ext z
    simp [s, mem_commonNeighbors, ne_comm]
  have hcard : #s = 2 := by
    fin_cases x <;> fin_cases y <;> simp_all [s]
  rw [← hcoe, Set.encard_coe_eq_coe_finsetCard, hcard]
  rfl

private lemma chromaticNumber_top_fin_four : (⊤ : SimpleGraph (Fin 4)).chromaticNumber = 4 := by
  simp

private lemma not_colorable_three_top_fin_four : ¬ (⊤ : SimpleGraph (Fin 4)).Colorable 3 := by
  intro hc
  have hle : (⊤ : SimpleGraph (Fin 4)).chromaticNumber ≤ 3 := hc.chromaticNumber_le
  rw [chromaticNumber_top_fin_four] at hle
  exact absurd hle (by decide)

private lemma not_isBipartite_top_fin_four : ¬ (⊤ : SimpleGraph (Fin 4)).IsBipartite := by
  intro hbip
  exact not_colorable_three_top_fin_four (hbip.mono (by decide))

/-- Sharpness of `Colorable 3` in `IsZeroTwoGraph.isBipartite_of_colorable_three` and attainment of
the `4 ≤ G.chromaticNumber` branch in `IsZeroTwoGraph.chromaticNumber_le_two_or_four_le`: `K₄` on
`Fin 4` is a finite `(0,2)`-graph with chromatic number `4` that is neither `3`-colourable nor
bipartite. -/
theorem isZeroTwoGraph_top_fin_four_sharpness :
    IsZeroTwoGraph (⊤ : SimpleGraph (Fin 4)) ∧
      (⊤ : SimpleGraph (Fin 4)).chromaticNumber = 4 ∧
      ¬ (⊤ : SimpleGraph (Fin 4)).Colorable 3 ∧
      ¬ (⊤ : SimpleGraph (Fin 4)).IsBipartite :=
  ⟨isZeroTwoGraph_top_fin_four,
    chromaticNumber_top_fin_four,
    not_colorable_three_top_fin_four,
    not_isBipartite_top_fin_four⟩

private lemma cliqueFree_three_cycleGraph_five : (cycleGraph 5).CliqueFree 3 := by
  intro s hs
  obtain ⟨a, b, c, hab, hac, hbc, -⟩ := is3Clique_iff.mp hs
  revert a b c hab hac hbc
  decide

private lemma colorable_three_cycleGraph_five : (cycleGraph 5).Colorable 3 := by
  refine ⟨Coloring.mk (fun i : Fin 5 ↦ if i = 4 then 2 else if i.1 % 2 = 0 then 0 else 1) ?_⟩
  intro a b hab
  revert a b hab
  decide

private lemma chromaticNumber_cycleGraph_five : (cycleGraph 5).chromaticNumber = 3 :=
  chromaticNumber_cycleGraph_of_odd 5 (by decide) (by decide)

/-- Sharpness of `IsZeroTwoGraph`: the `5`-cycle `cycleGraph 5` is not a `(0,2)`-graph, since
vertices `0` and `2` have `{1}` as their unique common neighbour. -/
theorem not_isZeroTwoGraph_cycleGraph_five : ¬ IsZeroTwoGraph (cycleGraph 5) := by
  rw [isZeroTwoGraph_iff]
  intro hG
  have h02 := hG (show (0 : Fin 5) ≠ 2 by decide)
  have hset : (cycleGraph 5).commonNeighbors 0 2 = {1} := by
    ext z
    simp only [mem_commonNeighbors, Set.mem_singleton_iff]
    revert z
    decide
  rw [hset, Set.encard_singleton] at h02
  rcases h02 with h | h
  · exact one_ne_zero h
  · exact (by decide : (1 : ℕ∞) ≠ 2) h

private lemma not_isBipartite_cycleGraph_five : ¬ (cycleGraph 5).IsBipartite := by
  intro hbip
  have hle : (cycleGraph 5).chromaticNumber ≤ 2 :=
    chromaticNumber_le_two_iff_isBipartite.mpr hbip
  rw [chromaticNumber_cycleGraph_five] at hle
  exact absurd hle (by decide)

/-- Sharpness of `IsZeroTwoGraph` in `IsZeroTwoGraph.isBipartite_of_colorable_three` and
`IsZeroTwoGraph.chromaticNumber_ne_three`: `cycleGraph 5` is a finite triangle-free `3`-colourable
graph with chromatic number `3` that is neither a `(0,2)`-graph nor bipartite. -/
theorem not_isZeroTwoGraph_cycleGraph_five_sharpness :
    (cycleGraph 5).CliqueFree 3 ∧
      (cycleGraph 5).Colorable 3 ∧
      (cycleGraph 5).chromaticNumber = 3 ∧
      ¬ IsZeroTwoGraph (cycleGraph 5) ∧
      ¬ (cycleGraph 5).IsBipartite :=
  ⟨cliqueFree_three_cycleGraph_five,
    colorable_three_cycleGraph_five,
    chromaticNumber_cycleGraph_five,
    not_isZeroTwoGraph_cycleGraph_five,
    not_isBipartite_cycleGraph_five⟩

end Witnesses

end Papers.arxiv_2607_10125
