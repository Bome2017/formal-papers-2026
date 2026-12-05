module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aryan Sanghi, Anubhav Dhar, Sudeshna Kolay,
   "On Euler Paths and the Maximum Degree Growth of Iterated Higher Order Line Graphs",
   arXiv:2602.09585 (v1), https://arxiv.org/abs/2602.09585v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_09585.Defs
public import Papers.arxiv_2602_09585.ConcreteGraphs

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Maximum Degree Growth Tools and Finiteness of MDGPI on Iterated Line Graphs

This module establishes the line-graph degree identities, `Δ`-cycle and triangle growth formulas,
and the Hartke–Higgins finiteness theorem for the Maximum Degree Growth Property Index (`mdgpi`)
from Section 3.1 of Aryan Sanghi, Anubhav Dhar, and Sudeshna Kolay,
*"On Euler Paths and the Maximum Degree Growth of Iterated Higher Order Line Graphs"*
(`arXiv:2602.09585v1`), in Lean with standard Lean axioms.

## Main declarations

- **Line graph degrees & prolific invariance**: `degree_lineGraph_edge`,
  `degree_lineGraph_edge_int`, `lineGraph_maxDegree_le`, `satisfiesMDGP_of_adj_delta`,
  `eq_maxDegree_of_lineGraph_degree_eq`, `isProlific_lineGraph`, `isProlific_iterLineGraph`,
  `maxDegree_iterLineGraph_mono_of_isProlific`.
- **MDGP formula, `Δ`-cycles, and triangles**: `observation_mdgp_formula`,
  `hasDeltaCycle_lineGraph_of_hasDeltaCycle`, `isMDGPIndexBound_of_hasDeltaCycle`,
  `theorem_mdgpi_le_of_hasDeltaCycle`, `observation_direct_formula`,
  `lemma_delta_or_more_triangle`.
- **Hartke–Higgins finiteness of MDGPI**: `exists_minDegree_ge_three_of_isProlific`,
  `exists_hasDeltaCycle_of_isProlific`, `exists_hasDeltaCycle_of_not_isPathGraph`,
  `exists_isMDGPIndexBound_of_not_isPathGraph`.

## Source correspondence

- `Introduction.tex` (line 38) and `Maximum_degree.tex` (`\label{subsec:toolsmaxdeg}`, lines 9–61):
  `Formula`, `MDGPIDeltaCycle`, `DirectFormula`, `lem:DeltaOrMoreTriangle`, and existence of a
  `Δ`-cycle and finite `MDGPI` on iterated line graphs.
-/

public section

namespace Papers.arxiv_2602_09585

open SimpleGraph

/-! ### 1. Line Graph Degrees and Maximum Degree Bounds -/

section LineGraphDegrees

universe u v

variable {V : Type u} {W : Type v}

/-- Every endpoint of an edge in `H` has degree at least `1`. -/
private lemma one_le_degree_of_adj {H : SimpleGraph W} [Fintype W] [DecidableRel H.Adj]
    {u v : W} (huv : H.Adj u v) : 1 ≤ H.degree u := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  exact Finset.card_pos.mpr ⟨v, (SimpleGraph.mem_neighborFinset H u v).mpr huv⟩

private lemma edge_mk_ne {H : SimpleGraph W} {u a b : W} (hab : a ≠ b)
    (hua : H.Adj u a) (hub : H.Adj u b) :
    (⟨s(u, a), hua⟩ : H.edgeSet) ≠ ⟨s(u, b), hub⟩ := fun h ↦ by
  rcases Sym2.eq_iff.mp (congrArg Subtype.val h) with ⟨_, h2⟩ | ⟨h1, _⟩
  · exact hab h2
  · exact hub.ne h1

private lemma lineGraph_adj_mk_left {H : SimpleGraph W} {u a b : W} (hab : a ≠ b)
    (hua : H.Adj u a) (hub : H.Adj u b) :
    H.lineGraph.Adj ⟨s(u, a), hua⟩ ⟨s(u, b), hub⟩ :=
  lineGraph_adj_iff_exists.mpr
    ⟨edge_mk_ne hab hua hub, u, Sym2.mem_mk_left _ _, Sym2.mem_mk_left _ _⟩

/-- The degree in `H.lineGraph` of the vertex corresponding to an edge `s(u, v)` of `H` is
`H.degree u + H.degree v - 2`. -/
theorem degree_lineGraph_edge {H : SimpleGraph W} [Fintype W] [DecidableEq W] [DecidableRel H.Adj]
    {u v : W} (huv : H.Adj u v) :
    H.lineGraph.degree ⟨s(u, v), huv⟩ = H.degree u + H.degree v - 2 := by
  classical
  let e : H.edgeSet := ⟨s(u, v), huv⟩
  let A := {w : W // w ∈ H.neighborFinset u \ {v}}
  let B := {w : W // w ∈ H.neighborFinset v \ {u}}
  let mkAdj : ∀ {x y : W}, H.Adj x y → x ∈ (e : Sym2 W) → y ≠ (if x = u then v else u) →
      {f : H.edgeSet // f ∈ H.lineGraph.neighborFinset e} := fun {x y} hxy hx hy ↦
    ⟨⟨s(x, y), hxy⟩, (SimpleGraph.mem_neighborFinset _ _ _).mpr <|
      lineGraph_adj_iff_exists.mpr ⟨fun heq ↦ by
        rcases Sym2.eq_iff.mp (congrArg Subtype.val heq) with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rcases Sym2.mem_iff.mp hx with rfl | rfl
          · exact hy (by simp [h2])
          · exact huv.ne h1
        · rcases Sym2.mem_iff.mp hx with rfl | rfl
          · exact hxy.ne h1
          · exact hy (by rw [ite_eq_right_iff.mpr fun h ↦ (huv.ne.symm h).elim]; exact h1.symm),
              x, hx, Sym2.mem_mk_left x y⟩⟩
  let φ : A ⊕ B → {f : H.edgeSet // f ∈ H.lineGraph.neighborFinset e}
    | .inl ⟨w, hw⟩ =>
      let hw' := Finset.mem_sdiff.mp hw
      mkAdj ((SimpleGraph.mem_neighborFinset H u w).mp hw'.1) (Sym2.mem_mk_left u v)
        (by simp [Finset.notMem_singleton.mp hw'.2])
    | .inr ⟨w, hw⟩ =>
      let hw' := Finset.mem_sdiff.mp hw
      mkAdj ((SimpleGraph.mem_neighborFinset H v w).mp hw'.1) (Sym2.mem_mk_right u v)
        (by simp [huv.ne.symm, Finset.notMem_singleton.mp hw'.2])
  have hφ_inj : Function.Injective φ := fun x y hxy ↦ by
    have hv := congrArg (fun z ↦ (z.1 : Sym2 W)) hxy
    rcases x with ⟨w₁, hw₁⟩ | ⟨w₁, hw₁⟩ <;> rcases y with ⟨w₂, hw₂⟩ | ⟨w₂, hw₂⟩ <;>
      simp only [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset, Finset.mem_singleton] at hw₁ hw₂
    · rcases Sym2.eq_iff.mp hv with ⟨_, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact (hw₁.1.ne rfl).elim
    · rcases Sym2.eq_iff.mp hv with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact (huv.ne h1).elim
      · exact (hw₁.2 h2).elim
    · rcases Sym2.eq_iff.mp hv with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact (huv.ne h1.symm).elim
      · exact (hw₂.2 h1.symm).elim
    · rcases Sym2.eq_iff.mp hv with ⟨_, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact (hw₁.1.ne rfl).elim
  have hφ_surj : Function.Surjective φ := by
    rintro ⟨⟨f, hf⟩, hmem⟩
    obtain ⟨hne, z, hze, hzf⟩ :=
      lineGraph_adj_iff_exists.mp ((SimpleGraph.mem_neighborFinset _ _ _).mp hmem)
    induction f using Sym2.ind with | _ a b =>
      rw [SimpleGraph.mem_edgeSet] at hf
      have mnot : s(a, b) ≠ s(u, v) := fun h ↦ hne (Subtype.ext h.symm)
      rcases Sym2.mem_iff.mp hze with rfl | rfl <;> rcases Sym2.mem_iff.mp hzf with rfl | rfl
      · exact ⟨.inl ⟨b, Finset.mem_sdiff.mpr ⟨(SimpleGraph.mem_neighborFinset H _ _).mpr hf,
          Finset.notMem_singleton.mpr fun h ↦ mnot (by rw [h])⟩⟩, Subtype.ext (Subtype.ext rfl)⟩
      · exact ⟨.inl ⟨a, Finset.mem_sdiff.mpr ⟨(SimpleGraph.mem_neighborFinset H _ _).mpr hf.symm,
          Finset.notMem_singleton.mpr fun h ↦ mnot (by rw [h, Sym2.eq_swap])⟩⟩,
          Subtype.ext (Subtype.ext Sym2.eq_swap)⟩
      · exact ⟨.inr ⟨b, Finset.mem_sdiff.mpr ⟨(SimpleGraph.mem_neighborFinset H _ _).mpr hf,
          Finset.notMem_singleton.mpr fun h ↦ mnot (by rw [h, Sym2.eq_swap])⟩⟩,
          Subtype.ext (Subtype.ext rfl)⟩
      · exact ⟨.inr ⟨a, Finset.mem_sdiff.mpr ⟨(SimpleGraph.mem_neighborFinset H _ _).mpr hf.symm,
          Finset.notMem_singleton.mpr fun h ↦ mnot (by rw [h])⟩⟩,
          Subtype.ext (Subtype.ext Sym2.eq_swap)⟩
  have hcard := Fintype.card_of_bijective ⟨hφ_inj, hφ_surj⟩
  simp only [Fintype.card_sum, Fintype.card_coe, SimpleGraph.card_neighborFinset_eq_degree, A,
    B] at hcard
  rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr
      ((SimpleGraph.mem_neighborFinset H u v).mpr huv)),
    Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr
      ((SimpleGraph.mem_neighborFinset H v u).mpr huv.symm)),
    Finset.card_singleton, Finset.card_singleton, SimpleGraph.card_neighborFinset_eq_degree,
    SimpleGraph.card_neighborFinset_eq_degree] at hcard
  have := one_le_degree_of_adj huv; have := one_le_degree_of_adj huv.symm
  change H.lineGraph.degree e = H.degree u + H.degree v - 2; omega

/-- Integer form of `degree_lineGraph_edge`. -/
theorem degree_lineGraph_edge_int {H : SimpleGraph W} [Fintype W] [DecidableEq W]
    [DecidableRel H.Adj] {u v : W} (huv : H.Adj u v) :
    (H.lineGraph.degree ⟨s(u, v), huv⟩ : ℤ) = (H.degree u : ℤ) + (H.degree v : ℤ) - 2 := by
  have := one_le_degree_of_adj huv; have := one_le_degree_of_adj huv.symm
  have := degree_lineGraph_edge huv; omega

/-- Upper bound `Δ(L(H)) ≤ 2 * Δ(H) - 2` when `1 ≤ Δ(H)`. -/
theorem lineGraph_maxDegree_le {H : SimpleGraph W} [Fintype W] [DecidableEq W]
    [DecidableRel H.Adj] (hpos : 1 ≤ H.maxDegree) :
    H.lineGraph.maxDegree ≤ 2 * H.maxDegree - 2 :=
  H.lineGraph.maxDegree_le_of_forall_degree_le _ fun ⟨f, hf⟩ ↦ by
    induction f using Sym2.ind with | _ u v =>
      rw [SimpleGraph.mem_edgeSet] at hf; rw [degree_lineGraph_edge hf]
      have := H.degree_le_maxDegree u; have := H.degree_le_maxDegree v; omega

/-- Integer upper bound `Δ(L(H)) ≤ 2 * Δ(H) - 2` when `1 ≤ Δ(H)`. -/
theorem lineGraph_maxDegree_le_int {H : SimpleGraph W} [Fintype W] [DecidableEq W]
    [DecidableRel H.Adj] (hpos : 1 ≤ H.maxDegree) :
    (H.lineGraph.maxDegree : ℤ) ≤ 2 * (H.maxDegree : ℤ) - 2 := by
  have := lineGraph_maxDegree_le hpos; omega

/-- If `H` has two adjacent `Δ`-vertices (and `1 ≤ Δ(H)`), then `H` satisfies MDGP. -/
theorem satisfiesMDGP_of_adj_delta {H : SimpleGraph W} [Fintype W] [DecidableEq W]
    [DecidableRel H.Adj] (hpos : 1 ≤ H.maxDegree) {u v : W} (huv : H.Adj u v)
    (hu : H.degree u = H.maxDegree) (hv : H.degree v = H.maxDegree) : SatisfiesMDGP H := by
  rw [satisfiesMDGP_def]; have := lineGraph_maxDegree_le_int hpos
  have := H.lineGraph.degree_le_maxDegree ⟨s(u, v), huv⟩; have := degree_lineGraph_edge_int huv
  omega

/-- If an edge `s(u, v)` attains degree `2 * Δ(H) - 2` in `H.lineGraph`, then both `u` and `v`
have degree `Δ(H)`. -/
theorem eq_maxDegree_of_lineGraph_degree_eq {H : SimpleGraph W} [Fintype W] [DecidableEq W]
    [DecidableRel H.Adj] (hpos : 1 ≤ H.maxDegree) {u v : W} (huv : H.Adj u v)
    (heq : H.lineGraph.degree ⟨s(u, v), huv⟩ = 2 * H.maxDegree - 2) :
    H.degree u = H.maxDegree ∧ H.degree v = H.maxDegree := by
  rw [degree_lineGraph_edge huv] at heq
  have := H.degree_le_maxDegree u; have := H.degree_le_maxDegree v
  have := one_le_degree_of_adj huv; have := one_le_degree_of_adj huv.symm; omega

/-- Any vertex of degree at least `3` in a claw-free graph has at most one neighbor of degree `1`,
and hence at least one neighbor of degree at least `2`. -/
theorem exists_adj_two_le_degree_of_isClawFree {H : SimpleGraph W} [Fintype W] [DecidableRel H.Adj]
    (hcf : H.IsClawFree) {v : W} (hv : 3 ≤ H.degree v) :
    ∃ u : W, H.Adj v u ∧ 2 ≤ H.degree u := by
  classical
  by_contra hall; push Not at hall
  have hsub : H.neighborFinset v ⊆ {w ∈ H.neighborFinset v | H.degree w = 1} := fun w hw ↦ by
    have hadj := (SimpleGraph.mem_neighborFinset H v w).mp hw
    have := hall w hadj; have := one_le_degree_of_adj hadj.symm
    simp [hw, show H.degree w = 1 by omega]
  have hcard3 : 3 ≤ ({w ∈ H.neighborFinset v | H.degree w = 1}).card := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree] at hv
    exact hv.trans (Finset.card_le_card hsub)
  obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hcard3
  rw [isClawFree_iff] at hcf
  refine hcf v S (fun w hw ↦
    (SimpleGraph.mem_neighborFinset H v w).mp (Finset.mem_filter.mp (hSsub hw)).1) ⟨?_, hScard⟩
  intro x hx y hy _ hadj
  have hx' := Finset.mem_filter.mp (hSsub hx); have hy' := Finset.mem_filter.mp (hSsub hy)
  have hxv := (SimpleGraph.mem_neighborFinset H v x).mp hx'.1
  have hvy := (SimpleGraph.mem_neighborFinset H v y).mp hy'.1
  have hsubx : ({v, y} : Finset W) ⊆ H.neighborFinset x := fun z hz ↦ by
    rcases Finset.mem_insert.mp hz with rfl | hz'
    · exact (SimpleGraph.mem_neighborFinset H x z).mpr hxv.symm
    · rw [Finset.mem_singleton.mp hz']; exact (SimpleGraph.mem_neighborFinset H x y).mpr hadj
  have hcard2 := Finset.card_le_card hsubx
  rw [Finset.card_pair hvy.ne, SimpleGraph.card_neighborFinset_eq_degree, hx'.2] at hcard2; omega

/-- In a claw-free graph with `3 ≤ H.maxDegree`, `H.maxDegree ≤ H.lineGraph.maxDegree`. -/
theorem maxDegree_le_lineGraph_of_isClawFree {H : SimpleGraph W} [Fintype W] [DecidableEq W]
    [DecidableRel H.Adj] (hcf : H.IsClawFree) (hdeg : 3 ≤ H.maxDegree) :
    H.maxDegree ≤ H.lineGraph.maxDegree := by
  have : Nonempty W := by
    by_contra hempty; have : IsEmpty W := not_nonempty_iff.mp hempty
    simp [SimpleGraph.maxDegree_of_subsingleton] at hdeg
  obtain ⟨v, _⟩ := H.exists_maximal_degree_vertex
  obtain ⟨u, hvu, _⟩ := exists_adj_two_le_degree_of_isClawFree hcf (by omega : 3 ≤ H.degree v)
  have hd := H.lineGraph.degree_le_maxDegree ⟨s(v, u), hvu⟩
  rw [degree_lineGraph_edge hvu] at hd; omega

/-- Helper: a walk starting in a finset `S` and ending outside `S` must cross an edge from `S`
to `Sᶜ`. -/
private lemma walk_exists_exit {U : Type*} {G : SimpleGraph U} (S : Finset U)
    {x y : U} (p : G.Walk x y) (hx : x ∈ S) (hy : y ∉ S) :
    ∃ f ∉ S, ∃ g ∈ S, G.Adj g f := by
  classical
  induction p with
  | nil => exact (hy hx).elim
  | @cons a b _ hab _ ih => exact if hb : b ∈ S then ih hb hy else ⟨b, hb, a, hx, hab⟩

private lemma exists_fourth_edge {H : SimpleGraph W} [Fintype W] [DecidableEq W]
    [DecidableRel H.Adj] (hedge4 : 4 ≤ H.edgeFinset.card) {v u₁ u₂ u₃ : W}
    (hv1 : H.Adj v u₁) (hv2 : H.Adj v u₂) (hv3 : H.Adj v u₃) :
    ∃ e₄ ∈ H.edgeFinset, e₄ ∉ ({s(v, u₁), s(v, u₂), s(v, u₃)} : Finset (Sym2 W)) := by
  have hsub3 : ({s(v, u₁), s(v, u₂), s(v, u₃)} : Finset (Sym2 W)) ⊆ H.edgeFinset := fun x hx ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> exact SimpleGraph.mem_edgeFinset.mpr ‹_›
  have hle3 : ({s(v, u₁), s(v, u₂), s(v, u₃)} : Finset (Sym2 W)).card ≤ 3 :=
    (Finset.card_insert_le _ _).trans (Nat.add_le_add_right (Finset.card_insert_le _ _) 1)
  obtain ⟨e₄, he₄⟩ := Finset.card_pos.mp (show 0 < (H.edgeFinset \ _).card by
    rw [Finset.card_sdiff_of_subset hsub3]; omega)
  exact ⟨e₄, (Finset.mem_sdiff.mp he₄).1, (Finset.mem_sdiff.mp he₄).2⟩

/-- Prolificness is preserved by taking the line graph. -/
theorem isProlific_lineGraph {H : SimpleGraph W} [Fintype W] [DecidableEq W] [DecidableRel H.Adj]
    (hprof : IsProlific H) : IsProlific H.lineGraph := by
  classical
  rw [isProlific_iff] at hprof ⊢; rcases hprof with ⟨hconn, hdeg3, hedge4⟩
  have hne_edge : Nonempty H.edgeSet :=
    let ⟨e, he⟩ := Finset.card_pos.mp (by omega : 0 < H.edgeFinset.card)
    ⟨⟨e, SimpleGraph.mem_edgeFinset.mp he⟩⟩
  refine ⟨connected_lineGraph hconn, ?_, ?_⟩
  · by_cases hcf : H.IsClawFree
    · exact hdeg3.trans (maxDegree_le_lineGraph_of_isClawFree hcf hdeg3)
    · rw [isClawFree_iff] at hcf; push Not at hcf
      obtain ⟨v, S, hSsub, _, hScard⟩ := hcf
      obtain ⟨u₁, u₂, u₃, _, _, _, hSeq⟩ := Finset.card_eq_three.mp hScard
      have hv_adj : ∀ u ∈ S, H.Adj v u := fun u hu ↦ hSsub (Finset.mem_coe.mpr hu)
      have hv1 : H.Adj v u₁ := hv_adj u₁ (by simp [hSeq])
      have hv2 : H.Adj v u₂ := hv_adj u₂ (by simp [hSeq])
      have hv3 : H.Adj v u₃ := hv_adj u₃ (by simp [hSeq])
      by_cases hex : ∃ u, H.Adj v u ∧ (4 ≤ H.degree v ∨ 2 ≤ H.degree u)
      · obtain ⟨u, hvu, h⟩ := hex; have hd := H.lineGraph.degree_le_maxDegree ⟨s(v, u), hvu⟩
        rw [degree_lineGraph_edge hvu] at hd; have := one_le_degree_of_adj hvu.symm
        have : 3 ≤ H.degree v := by
          rw [← SimpleGraph.card_neighborFinset_eq_degree, ← hScard]
          exact Finset.card_le_card
            fun w hw ↦ (SimpleGraph.mem_neighborFinset H v w).mpr (hv_adj w hw)
        omega
      · push Not at hex
        have hnbr_eq : S = H.neighborFinset v :=
          Finset.eq_of_subset_of_card_le
            (fun w hw ↦ (SimpleGraph.mem_neighborFinset H v w).mpr (hv_adj w hw))
            (by rw [SimpleGraph.card_neighborFinset_eq_degree, hScard]
                have := (hex u₁ hv1).1; omega)
        obtain ⟨e₄, he₄_mem, he₄_not⟩ := exists_fourth_edge hedge4 hv1 hv2 hv3
        induction e₄ using Sym2.ind with | _ a b =>
          have hab : H.Adj a b := SimpleGraph.mem_edgeFinset.mp he₄_mem
          have hnot_v : ∀ x y, H.Adj x y → s(x, y) ∉ ({s(v, u₁), s(v, u₂), s(v, u₃)} :
              Finset (Sym2 W)) → x ≠ v := fun x y hxy hnot hxv ↦ by
            subst hxv
            have hyS : y ∈ S := hnbr_eq ▸ (SimpleGraph.mem_neighborFinset H x y).mpr hxy
            rw [hSeq] at hyS; simp only [Finset.mem_insert, Finset.mem_singleton] at hyS hnot; tauto
          have ha_ne : a ≠ v := hnot_v a b hab he₄_not
          have hb_ne : b ≠ v :=
            hnot_v b a hab.symm fun hm ↦ he₄_not (by simpa [Sym2.eq_swap] using hm)
          obtain ⟨p₀⟩ := hconn v a
          have hp : p₀.bypass.IsPath := p₀.bypass_isPath; generalize p₀.bypass = p at hp
          cases p with
          | nil => exact (ha_ne rfl).elim
          | @cons _ w _ hvw q =>
            have hdegw1 : H.degree w = 1 :=
              le_antisymm (by have := (hex w hvw).2; omega) (one_le_degree_of_adj hvw.symm)
            obtain ⟨_, -, huniq⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hdegw1
            have hnbr_w : ∀ z, H.Adj w z → z = v :=
              fun z hwz ↦ (huniq z hwz).trans (huniq v hvw.symm).symm
            cases q with
            | nil => exact (hb_ne (hnbr_w b hab)).elim
            | @cons _ z' _ hwz' q' =>
              have hnotmem := ((Walk.cons_isPath_iff hvw (Walk.cons hwz' q')).mp hp).2
              rw [← hnbr_w z' hwz', Walk.support_cons] at hnotmem
              exact (hnotmem (List.mem_cons_of_mem _ q'.start_mem_support)).elim
  · have : Nonempty W := hconn.nonempty
    obtain ⟨v, hv⟩ := H.exists_maximal_degree_vertex
    obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq
      (show 3 ≤ (H.neighborFinset v).card by rw [SimpleGraph.card_neighborFinset_eq_degree]; omega)
    obtain ⟨u₁, u₂, u₃, hu12, hu13, hu23, hTeq⟩ := Finset.card_eq_three.mp hTcard
    have hv1 : H.Adj v u₁ := (SimpleGraph.mem_neighborFinset H v u₁).mp (hTsub (by simp [hTeq]))
    have hv2 : H.Adj v u₂ := (SimpleGraph.mem_neighborFinset H v u₂).mp (hTsub (by simp [hTeq]))
    have hv3 : H.Adj v u₃ := (SimpleGraph.mem_neighborFinset H v u₃).mp (hTsub (by simp [hTeq]))
    let e₁ : H.edgeSet := ⟨s(v, u₁), hv1⟩; let e₂ : H.edgeSet := ⟨s(v, u₂), hv2⟩
    let e₃ : H.edgeSet := ⟨s(v, u₃), hv3⟩
    let S3 : Finset (Sym2 H.edgeSet) := {s(e₁, e₂), s(e₁, e₃), s(e₂, e₃)}
    have hS3sub : S3 ⊆ H.lineGraph.edgeFinset := by
      have hadj12 := lineGraph_adj_mk_left hu12 hv1 hv2
      have hadj13 := lineGraph_adj_mk_left hu13 hv1 hv3
      have hadj23 := lineGraph_adj_mk_left hu23 hv2 hv3
      intro x hx; simp only [S3, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> exact SimpleGraph.mem_edgeFinset.mpr ‹_›
    have hS3card : S3.card = 3 := by
      have := edge_mk_ne hu12 hv1 hv2; have := edge_mk_ne hu13 hv1 hv3
      have := edge_mk_ne hu23 hv2 hv3
      simp only [S3]; rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_singleton] <;> simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff]
        <;> tauto
    obtain ⟨e₄raw, he₄_mem, he₄_not⟩ := exists_fourth_edge hedge4 hv1 hv2 hv3
    let e₄ : H.edgeSet := ⟨e₄raw, SimpleGraph.mem_edgeFinset.mp he₄_mem⟩
    have he₄_ne : e₄ ∉ ({e₁, e₂, e₃} : Finset H.edgeSet) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro (h | h | h) <;> exact he₄_not (by
        have h' := congrArg Subtype.val h; dsimp [e₄, e₁, e₂, e₃] at h'; simp [h'])
    obtain ⟨f, hf_not, g, _, hgf⟩ :=
      walk_exists_exit {e₁, e₂, e₃} ((connected_lineGraph hconn) e₁ e₄).some (by simp) he₄_ne
    have hsf_not : s(g, f) ∉ S3 := fun hmem ↦ by
      simp only [S3, Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff] at hmem
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hf_not; tauto
    have hc4 := Finset.card_le_card
      (Finset.insert_subset (SimpleGraph.mem_edgeFinset.mpr (H.lineGraph.mem_edgeSet.mpr hgf))
        hS3sub)
    rwa [Finset.card_insert_of_notMem hsf_not, hS3card] at hc4

/-- Prolificness is preserved across all iterated line graphs `iterLineGraph G k`. -/
theorem isProlific_iterLineGraph {G : SimpleGraph V} [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (hprof : IsProlific G) (k : ℕ) : IsProlific (iterLineGraph G k) := by
  induction k with
  | zero => exact hprof
  | succ k ih => exact (iso_isProlific_iff (iterLineGraphSuccIso G k)).mpr (isProlific_lineGraph ih)

/-- Every iterated line graph of a prolific graph has maximum degree at least `3`. -/
theorem three_le_maxDegree_iterLineGraph_of_isProlific {G : SimpleGraph V} [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] (hprof : IsProlific G) (k : ℕ) :
    3 ≤ (iterLineGraph G k).maxDegree :=
  ((isProlific_iff.mp (isProlific_iterLineGraph hprof k)).2).1

/-- Monotonicity of `(iterLineGraph G k).maxDegree` for `1 ≤ a ≤ b` when `IsProlific G`. -/
theorem maxDegree_iterLineGraph_mono_of_isProlific {G : SimpleGraph V} [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (hprof : IsProlific G) {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    (iterLineGraph G a).maxDegree ≤ (iterLineGraph G b).maxDegree := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab; clear hab
  induction d with
  | zero => exact le_rfl
  | succ d ih =>
    obtain ⟨m', hm'⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ a + d)
    refine ih.trans ?_; rw [← add_assoc, hm', (iterLineGraphSuccIso G (m' + 1)).maxDegree_eq]
    exact maxDegree_le_lineGraph_of_isClawFree (isClawFree_iterLineGraph_succ G m')
      (three_le_maxDegree_iterLineGraph_of_isProlific hprof (m' + 1))

end LineGraphDegrees

/-! ### 2. MDGP Formula, `Δ`-Cycles, and `Δ`-Triangles -/

section MDGPFormulaAndCycles

universe u v

variable {V : Type u} {W : Type v}

/-- **Observation `Formula`**: if `IsMDGPIndexBound G K`, then for all `k ≥ K`,
`Δ(L^k(G)) = (Δ(L^K(G)) - 2) * 2^{k - K} + 2` in `ℤ`. -/
theorem observation_mdgp_formula {G : SimpleGraph V} [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {K : ℕ} (hK : IsMDGPIndexBound G K) {k : ℕ} (hk : K ≤ k) :
    ((iterLineGraph G k).maxDegree : ℤ) =
      (((iterLineGraph G K).maxDegree : ℤ) - 2) * (2 : ℤ) ^ (k - K) + 2 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk; clear hk
  induction d with
  | zero => simp
  | succ d ih =>
    have hstep := hK (K + d + 1) (by omega)
    rw [show K + d + 1 - 1 = K + d by omega, ih] at hstep
    rw [← add_assoc, show K + d + 1 - K = (K + d - K) + 1 by omega, pow_succ]; linarith

/-- Build a simple cycle `c : G.Walk u u` of length `L ≥ 3` from an injective cyclic vertex
sequence `f : Fin L → U`. -/
private lemma exists_cycle_of_injective_chain {U : Type*} {G : SimpleGraph U} {L : ℕ} (hL : 3 ≤ L)
    (f : Fin L → U) (hf_inj : Function.Injective f)
    (hf_adj : ∀ (i : ℕ) (hi : i + 1 < L), G.Adj (f ⟨i, by omega⟩) (f ⟨i + 1, hi⟩))
    (hf_close : G.Adj (f ⟨L - 1, by omega⟩) (f ⟨0, by omega⟩)) :
    ∃ (u : U) (c : G.Walk u u),
      c.IsCycle ∧ c.length = L ∧ ∀ v ∈ c.support, ∃ i : Fin L, f i = v := by
  have : NeZero L := ⟨by omega⟩
  have h1val : (1 : Fin L).val = 1 := Nat.mod_eq_of_lt (by omega : 1 < L)
  let hom : SimpleGraph.cycleGraph L →g G :=
    { toFun := f
      map_rel' := fun {a b} hab ↦ by
        rw [SimpleGraph.cycleGraph_adj'] at hab
        have step : ∀ {x y : Fin L}, (y - x).val = 1 → G.Adj (f x) (f y) := fun {x y} h ↦ by
          have hyx : y = x + 1 :=
            calc y = (y - x) + x := (sub_add_cancel y x).symm
              _ = x + 1 := by rw [Fin.ext (h.trans h1val.symm), add_comm]
          by_cases hx : x.1 + 1 < L
          · rw [show y = ⟨x.1 + 1, hx⟩ from
              Fin.ext (by rw [hyx, Fin.val_add, h1val, Nat.mod_eq_of_lt hx])]; exact hf_adj x.1 hx
          · have hx_val : x.1 = L - 1 := by have := x.2; omega
            rw [show x = ⟨L - 1, by omega⟩ from Fin.ext hx_val, show y = ⟨0, by omega⟩ from
              Fin.ext (by rw [hyx, Fin.val_add, h1val, hx_val]; dsimp
                          rw [show L - 1 + 1 = L by omega, Nat.mod_self])]
            exact hf_close
        exact hab.elim (fun h ↦ (step h).symm) step }
  obtain ⟨u₀, c₀, hc₀, hlen₀⟩ :=
    (SimpleGraph.cycleGraph_isContained_iff (G := SimpleGraph.cycleGraph L) (by omega : 2 < L)).mp
      ⟨SimpleGraph.Copy.id (SimpleGraph.cycleGraph L)⟩
  refine ⟨f u₀, c₀.map hom, hc₀.map hf_inj, by simpa using hlen₀, fun v hv ↦ ?_⟩
  rw [Walk.support_map, List.mem_map] at hv; obtain ⟨i, -, rfl⟩ := hv; exact ⟨i, rfl⟩

/-- Every cycle `c` in `H` has all vertices of degree at least `2` and lifts to a cycle of the same
length in `H.lineGraph` whose vertices are edges with both endpoints on `c`. -/
private lemma exists_cycle_lineGraph_of_cycle {H : SimpleGraph W} {u : W} {c : H.Walk u u}
    (hc : c.IsCycle) :
    (∀ v ∈ c.support, ∃ x ∈ c.support, ∃ y ∈ c.support, x ≠ y ∧ H.Adj v x ∧ H.Adj v y) ∧
      ∃ (e₀ : H.edgeSet) (c' : H.lineGraph.Walk e₀ e₀),
        c'.IsCycle ∧ c'.length = c.length ∧
          ∀ e ∈ c'.support, ∃ x ∈ c.support, ∃ y ∈ c.support, ∃ hxy : H.Adj x y,
            e = ⟨s(x, y), hxy⟩ := by
  have hL : 3 ≤ c.length := hc.three_le_length
  let L := c.length; let g : Fin L → W := fun i ↦ c.getVert i.1
  have hg_mem : ∀ i : Fin L, g i ∈ c.support := fun i ↦ c.getVert_mem_support i.1
  have hg_inj : Function.Injective g := fun ⟨i_val, hi⟩ ⟨j_val, hj⟩ hij ↦ by
    dsimp [g] at hij; dsimp [L] at hi hj
    cases c with
    | nil => exact (hc.ne_nil rfl).elim
    | @cons _ w _ huw q =>
      rw [Walk.cons_isCycle_iff] at hc; rw [Walk.length_cons] at hi hj
      have h0 : (Walk.cons huw q).getVert 0 = q.getVert q.length := by simp
      rcases i_val with _ | i' <;> rcases j_val with _ | j'
      · rfl
      · rw [h0] at hij; have := hc.1.getVert_injOn (show q.length ≤ q.length from le_rfl)
          (show j' ≤ q.length by omega) hij; omega
      · rw [h0] at hij; have := hc.1.getVert_injOn (show i' ≤ q.length by omega)
          (show q.length ≤ q.length from le_rfl) hij; omega
      · have := hc.1.getVert_injOn (show i' ≤ q.length by omega)
          (show j' ≤ q.length by omega) hij; exact Fin.ext (by dsimp; omega)
  have hg_surj_supp : ∀ v ∈ c.support, ∃ i : Fin L, g i = v := fun v hv ↦ by
    obtain ⟨k, rfl, hk⟩ := Walk.mem_support_iff_exists_getVert.mp hv
    exact if hkL : k < L then ⟨⟨k, hkL⟩, rfl⟩
      else ⟨⟨0, by omega⟩, by simp [g, show k = L by omega, L]⟩
  have hg_adj : ∀ i : Fin L, H.Adj (g i) (g ⟨(i.1 + 1) % L, Nat.mod_lt _ (by omega)⟩) := fun i ↦ by
    by_cases hi1 : i.1 + 1 < L
    · simpa [g, Nat.mod_eq_of_lt hi1] using c.adj_getVert_succ i.2
    · have hi_eq : i.1 + 1 = L := by omega
      have hadj := c.adj_getVert_succ i.2; rw [hi_eq, Walk.getVert_length] at hadj
      simpa [g, hi_eq] using hadj
  refine ⟨fun v hv ↦ ?_, ?_⟩
  · obtain ⟨i, rfl⟩ := hg_surj_supp v hv
    let n₁ : Fin L := ⟨(i.1 + 1) % L, Nat.mod_lt _ (by omega)⟩
    let n₂ : Fin L := ⟨(i.1 + L - 1) % L, Nat.mod_lt _ (by omega)⟩
    have hprev : (n₂.1 + 1) % L = i.1 := by
      dsimp [n₂]; by_cases hi0 : i.1 = 0
      · simp [hi0, Nat.mod_eq_of_lt (by omega : L - 1 < L), show L - 1 + 1 = L by omega]
      · rw [show i.1 + L - 1 = L + (i.1 - 1) by omega, Nat.add_mod_left,
          Nat.mod_eq_of_lt (by omega : i.1 - 1 < L), show i.1 - 1 + 1 = i.1 by omega,
          Nat.mod_eq_of_lt i.2]
    have hadj2 : H.Adj (g i) (g n₂) := by
      have h := (hg_adj n₂).symm
      rwa [show (⟨(n₂.1 + 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = i from Fin.ext hprev] at h
    have hne12 : g n₁ ≠ g n₂ := hg_inj.ne fun h ↦ by
      have hv_eq := Fin.val_eq_of_eq h; dsimp [n₁, n₂] at hv_eq
      by_cases hi0 : i.1 = 0
      · simp [hi0, Nat.mod_eq_of_lt (by omega : 1 < L),
          Nat.mod_eq_of_lt (by omega : L - 1 < L)] at hv_eq; omega
      · by_cases hilast : i.1 + 1 = L
        · rw [hilast, Nat.mod_self, show i.1 + L - 1 = L + (L - 2) by omega, Nat.add_mod_left,
            Nat.mod_eq_of_lt (by omega)] at hv_eq; omega
        · rw [Nat.mod_eq_of_lt (by omega), show i.1 + L - 1 = L + (i.1 - 1) by omega,
            Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hv_eq; omega
    exact ⟨g n₁, hg_mem n₁, g n₂, hg_mem n₂, hne12, hg_adj i, hadj2⟩
  · let e : Fin L → H.edgeSet := fun i ↦
      ⟨s(g i, g ⟨(i.1 + 1) % L, Nat.mod_lt _ (by omega)⟩), hg_adj i⟩
    have he_inj : Function.Injective e := fun i j hij ↦ by
      rcases Sym2.eq_iff.mp (congrArg Subtype.val hij) with ⟨h1, _⟩ | ⟨h1, h2⟩
      · exact hg_inj h1
      · have := i.2; have := j.2
        have hv1 := Fin.val_eq_of_eq (hg_inj h1); have hv2 := Fin.val_eq_of_eq (hg_inj h2)
        dsimp at hv1 hv2; exfalso
        by_cases hj1 : j.1 + 1 < L <;> by_cases hi1 : i.1 + 1 < L
        · rw [Nat.mod_eq_of_lt hj1] at hv1; rw [Nat.mod_eq_of_lt hi1] at hv2; omega
        · rw [Nat.mod_eq_of_lt hj1] at hv1; rw [show i.1 + 1 = L by omega, Nat.mod_self] at hv2
          omega
        · rw [show j.1 + 1 = L by omega, Nat.mod_self] at hv1; rw [Nat.mod_eq_of_lt hi1] at hv2
          omega
        · rw [show j.1 + 1 = L by omega, Nat.mod_self] at hv1; omega
    obtain ⟨e₀, c', hc'_cyc, hc'_len, hc'_supp⟩ := exists_cycle_of_injective_chain hL e he_inj
      (fun i hi ↦ lineGraph_adj_iff_exists.mpr ⟨he_inj.ne (Fin.ne_of_val_ne (by dsimp; omega)),
        g ⟨i + 1, hi⟩, by
          change g ⟨i + 1, hi⟩ ∈ s(g ⟨i, by omega⟩, g ⟨(i + 1) % L, Nat.mod_lt _ (by omega)⟩)
          rw [show (⟨(i + 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = ⟨i + 1, hi⟩ from
            Fin.ext (Nat.mod_eq_of_lt hi)]
          exact Sym2.mem_mk_right _ _, Sym2.mem_mk_left _ _⟩)
      (lineGraph_adj_iff_exists.mpr ⟨he_inj.ne (Fin.ne_of_val_ne (by dsimp; omega)),
        g ⟨0, by omega⟩, by
          change g ⟨0, by omega⟩ ∈
            s(g ⟨L - 1, by omega⟩, g ⟨(L - 1 + 1) % L, Nat.mod_lt _ (by omega)⟩)
          rw [show (⟨(L - 1 + 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = ⟨0, by omega⟩ from
            Fin.ext (by dsimp; rw [show L - 1 + 1 = L by omega, Nat.mod_self])]
          exact Sym2.mem_mk_right _ _, Sym2.mem_mk_left _ _⟩)
    refine ⟨e₀, c', hc'_cyc, hc'_len, fun f hf ↦ ?_⟩; obtain ⟨i, rfl⟩ := hc'_supp f hf
    exact ⟨g i, hg_mem i, g ⟨(i.1 + 1) % L, Nat.mod_lt _ (by omega)⟩, hg_mem _, hg_adj i, rfl⟩

/-- If `H` contains a `Δ`-cycle, then `2 ≤ H.maxDegree`, `SatisfiesMDGP H`, and `H.lineGraph`
also contains a `Δ`-cycle. -/
theorem hasDeltaCycle_lineGraph_of_hasDeltaCycle {H : SimpleGraph W} [Fintype W] [DecidableEq W]
    [DecidableRel H.Adj] (h : HasDeltaCycle H) :
    2 ≤ H.maxDegree ∧ SatisfiesMDGP H ∧ HasDeltaCycle H.lineGraph := by
  rw [hasDeltaCycle_def] at h; obtain ⟨u, c, hc, hdeg⟩ := h
  obtain ⟨hnbr2, e₀, c', hc'_cyc, _, hc'_supp⟩ := exists_cycle_lineGraph_of_cycle hc
  have hmax2 : 2 ≤ H.maxDegree := by
    obtain ⟨x, _, y, _, hxy, hux, huy⟩ := hnbr2 u c.start_mem_support
    rw [← hdeg u c.start_mem_support, ← SimpleGraph.card_neighborFinset_eq_degree,
      ← Finset.card_pair hxy]
    refine Finset.card_le_card fun z hz ↦ ?_
    rcases Finset.mem_insert.mp hz with rfl | hz'
    · exact (SimpleGraph.mem_neighborFinset H _ _).mpr hux
    · rw [Finset.mem_singleton.mp hz']; exact (SimpleGraph.mem_neighborFinset H _ _).mpr huy
  obtain ⟨x₀, hx₀, y₀, hy₀, hxy₀, _⟩ := hc'_supp e₀ c'.start_mem_support
  have hmdgp : SatisfiesMDGP H :=
    satisfiesMDGP_of_adj_delta (by omega) hxy₀ (hdeg x₀ hx₀) (hdeg y₀ hy₀)
  have hlmax : H.lineGraph.maxDegree = 2 * H.maxDegree - 2 := by
    have hm := satisfiesMDGP_def H ▸ hmdgp; omega
  refine ⟨hmax2, hmdgp, (hasDeltaCycle_def H.lineGraph).symm ▸ ⟨e₀, c', hc'_cyc, fun e he ↦ ?_⟩⟩
  obtain ⟨x, hx, y, hy, hxy, rfl⟩ := hc'_supp e he
  rw [degree_lineGraph_edge hxy, hdeg x hx, hdeg y hy, hlmax]; omega

/-- If `iterLineGraph G k` contains a `Δ`-cycle, then `IsMDGPIndexBound G k`. -/
theorem isMDGPIndexBound_of_hasDeltaCycle {G : SimpleGraph V} [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {k : ℕ} (h : HasDeltaCycle (iterLineGraph G k)) :
    IsMDGPIndexBound G k := by
  have hall : ∀ d : ℕ, HasDeltaCycle (iterLineGraph G (k + d)) ∧
      SatisfiesMDGP (iterLineGraph G (k + d)) := fun d ↦ by
    induction d with
    | zero => exact ⟨h, (hasDeltaCycle_lineGraph_of_hasDeltaCycle h).2.1⟩
    | succ d ih =>
      obtain ⟨_, _, hcyc_next⟩ := hasDeltaCycle_lineGraph_of_hasDeltaCycle ih.1
      have hcyc' : HasDeltaCycle (iterLineGraph G (k + (d + 1))) := by
        rw [← add_assoc]
        exact (iso_hasDeltaCycle_iff (iterLineGraphSuccIso G (k + d))).mpr hcyc_next
      exact ⟨hcyc', (hasDeltaCycle_lineGraph_of_hasDeltaCycle hcyc').2.1⟩
  rw [isMDGPIndexBound_iff_forall_satisfiesMDGP]
  intro r hr; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hr; exact (hall d).2

/-- **Theorem `MDGPIDeltaCycle`**: if `L^k(G)` contains a `Δ`-cycle, then `mdgpi G ≤ k`
(and an MDGP index bound exists for `G`). -/
theorem theorem_mdgpi_le_of_hasDeltaCycle {G : SimpleGraph V} [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {k : ℕ} (h : HasDeltaCycle (iterLineGraph G k)) :
    mdgpi G ≤ k ∧ ∃ K, IsMDGPIndexBound G K :=
  have hk := isMDGPIndexBound_of_hasDeltaCycle h; ⟨(mdgpi_le_iff ⟨k, hk⟩).mpr hk, ⟨k, hk⟩⟩

/-- **Observation `DirectFormula`**: if `L^k(G)` contains a `Δ`-triangle, then for all `r ≥ k`,
`Δ(L^r(G)) = (Δ(L^k(G)) - 2) * 2^{r - k} + 2` in `ℤ`. -/
theorem observation_direct_formula {G : SimpleGraph V} [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {k : ℕ} (h : HasDeltaTriangle (iterLineGraph G k)) {r : ℕ}
    (hr : k ≤ r) :
    ((iterLineGraph G r).maxDegree : ℤ) =
      (((iterLineGraph G k).maxDegree : ℤ) - 2) * (2 : ℤ) ^ (r - k) + 2 :=
  observation_mdgp_formula (isMDGPIndexBound_of_hasDeltaCycle h.hasDeltaCycle) hr

/-- **Lemma `lem:DeltaOrMoreTriangle`**: if `L^k(G)` contains a triangle `a, b, c` whose vertices
all have degree at least `d`, then for all `r ≥ k`, `L^r(G)` contains a triangle `a', b', c'`
whose vertices all have degree at least `(d - 2) * 2^{r - k} + 2` (in `ℤ`), and consequently
`Δ(L^r(G)) ≥ (d - 2) * 2^{r - k} + 2`. -/
theorem lemma_delta_or_more_triangle {G : SimpleGraph V} [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {k d : ℕ} {a b c : iterVerts G k}
    (hab : (iterLineGraph G k).Adj a b) (hbc : (iterLineGraph G k).Adj b c)
    (hca : (iterLineGraph G k).Adj c a)
    (ha : d ≤ (iterLineGraph G k).degree a) (hb : d ≤ (iterLineGraph G k).degree b)
    (hc : d ≤ (iterLineGraph G k).degree c) {r : ℕ} (hr : k ≤ r) :
    (∃ a' b' c' : iterVerts G r,
      (iterLineGraph G r).Adj a' b' ∧ (iterLineGraph G r).Adj b' c' ∧
        (iterLineGraph G r).Adj c' a' ∧
        ((d : ℤ) - 2) * (2 : ℤ) ^ (r - k) + 2 ≤ ((iterLineGraph G r).degree a' : ℤ) ∧
        ((d : ℤ) - 2) * (2 : ℤ) ^ (r - k) + 2 ≤ ((iterLineGraph G r).degree b' : ℤ) ∧
        ((d : ℤ) - 2) * (2 : ℤ) ^ (r - k) + 2 ≤ ((iterLineGraph G r).degree c' : ℤ)) ∧
      ((d : ℤ) - 2) * (2 : ℤ) ^ (r - k) + 2 ≤ ((iterLineGraph G r).maxDegree : ℤ) := by
  refine (and_iff_left_of_imp fun ⟨a', _, _, _, _, _, ha', _, _⟩ ↦
    ha'.trans (Int.ofNat_le.mpr ((iterLineGraph G r).degree_le_maxDegree a'))).mpr ?_
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hr; clear hr
  induction m with
  | zero => refine ⟨a, b, c, hab, hbc, hca, ?_, ?_, ?_⟩ <;> simp <;> omega
  | succ m ih =>
    obtain ⟨a', b', c', hab', hbc', hca', ha', hb', hc'⟩ := ih
    let e₁ : (iterLineGraph G (k + m)).edgeSet := ⟨s(a', b'), hab'⟩
    let e₂ : (iterLineGraph G (k + m)).edgeSet := ⟨s(b', c'), hbc'⟩
    let e₃ : (iterLineGraph G (k + m)).edgeSet := ⟨s(c', a'), hca'⟩
    have tri_ne : ∀ {x y z : iterVerts G (k + m)} (hxy : (iterLineGraph G (k + m)).Adj x y)
        (hyz : (iterLineGraph G (k + m)).Adj y z) (hzx : (iterLineGraph G (k + m)).Adj z x),
        (⟨s(x, y), hxy⟩ : (iterLineGraph G (k + m)).edgeSet) ≠ ⟨s(y, z), hyz⟩ :=
      fun hxy _ hzx h ↦ by
        rcases Sym2.eq_iff.mp (congrArg Subtype.val h) with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact hxy.ne h1
        · exact hzx.ne h1.symm
    have hd1 := degree_lineGraph_edge_int hab'; have hd2 := degree_lineGraph_edge_int hbc'
    have hd3 := degree_lineGraph_edge_int hca'
    have hpow : k + (m + 1) - k = (k + m - k) + 1 := by omega
    refine ⟨e₁, e₂, e₃,
      lineGraph_adj_iff_exists.mpr ⟨tri_ne hab' hbc' hca', b', Sym2.mem_mk_right _ _,
        Sym2.mem_mk_left _ _⟩,
      lineGraph_adj_iff_exists.mpr ⟨tri_ne hbc' hca' hab', c', Sym2.mem_mk_right _ _,
        Sym2.mem_mk_left _ _⟩,
      lineGraph_adj_iff_exists.mpr ⟨tri_ne hca' hab' hbc', a', Sym2.mem_mk_right _ _,
        Sym2.mem_mk_left _ _⟩, ?_, ?_, ?_⟩ <;>
      · change _ ≤ ((iterLineGraph G (k + m)).lineGraph.degree _ : ℤ); rw [hpow, pow_succ]; linarith

end MDGPFormulaAndCycles

/-! ### 3. Hartke–Higgins Finiteness of MDGPI -/

section HartkeHigginsFiniteness

universe u v

variable {V : Type u} {W : Type v}

private lemma exists_eq_mk_right_of_mem {U : Type*} {e : Sym2 U} {w : U} (hw : w ∈ e) :
    ∃ x : U, e = s(x, w) := by
  induction e using Sym2.ind with | _ a b =>
    exact (Sym2.mem_iff.mp hw).elim (fun h ↦ h ▸ ⟨b, Sym2.eq_swap⟩) (fun h ↦ h ▸ ⟨a, rfl⟩)

private lemma exists_eq_mk_left_of_mem {U : Type*} {e : Sym2 U} {w : U} (hw : w ∈ e) :
    ∃ y : U, e = s(w, y) := by
  induction e using Sym2.ind with | _ a b =>
    exact (Sym2.mem_iff.mp hw).elim (fun h ↦ h ▸ ⟨b, rfl⟩) (fun h ↦ h ▸ ⟨a, Sym2.eq_swap⟩)

/-- Every vertex of a prolific graph has degree at least `1`. -/
private lemma one_le_degree_of_isProlific {H : SimpleGraph W} [Fintype W] [DecidableRel H.Adj]
    (hprof : IsProlific H) (v : W) : 1 ≤ H.degree v := by
  rw [isProlific_iff] at hprof; rcases hprof with ⟨hconn, _, hedge4⟩
  obtain ⟨e, he⟩ := Finset.card_pos.mp (by omega : 0 < H.edgeFinset.card)
  induction e using Sym2.ind with | _ a b =>
    have hab : H.Adj a b := SimpleGraph.mem_edgeFinset.mp he
    by_cases hva : v = a
    · exact hva ▸ one_le_degree_of_adj hab
    · obtain ⟨p⟩ := hconn v a
      cases p with
      | nil => exact (hva rfl).elim
      | @cons _ _ _ hvw _ => exact one_le_degree_of_adj hvw

private lemma adj_of_edge_eq {U : Type*} {G : SimpleGraph U} {e : G.edgeSet} {a b : U}
    (h : (e : Sym2 U) = s(a, b)) : G.Adj a b := by
  have hm := e.2; rwa [h, SimpleGraph.mem_edgeSet] at hm

/-- A prolific graph contains no cycle whose vertices all have degree at most `2`. -/
private lemma not_exists_cycle_degree_le_two_of_isProlific {H : SimpleGraph W} [Fintype W]
    [DecidableRel H.Adj] (hprof : IsProlific H) {u : W} {c : H.Walk u u} (hc : c.IsCycle)
    (hdeg : ∀ x ∈ c.support, H.degree x ≤ 2) : False := by
  classical
  rw [isProlific_iff] at hprof; rcases hprof with ⟨hconn, hmax3, _⟩
  let S : Finset W := c.support.toFinset
  by_cases hall : ∀ y : W, y ∈ S
  · have := H.maxDegree_le_of_forall_degree_le 2 fun y ↦ hdeg y (List.mem_toFinset.mp (hall y))
    omega
  · push Not at hall; obtain ⟨y, hy⟩ := hall
    obtain ⟨f', hfS', g', hgS', hgf'⟩ :=
      walk_exists_exit S (hconn u y).some (List.mem_toFinset.mpr c.start_mem_support) hy
    obtain ⟨x, hx, z, hz, hxz, hgx, hgz⟩ :=
      (exists_cycle_lineGraph_of_cycle hc).1 g' (List.mem_toFinset.mp hgS')
    have hxf : x ≠ f' := fun h ↦ hfS' (h ▸ List.mem_toFinset.mpr hx)
    have hzf : z ≠ f' := fun h ↦ hfS' (h ▸ List.mem_toFinset.mpr hz)
    have hsub : ({x, z, f'} : Finset W) ⊆ H.neighborFinset g' := fun r hr ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl | rfl <;> exact (SimpleGraph.mem_neighborFinset H _ _).mpr ‹_›
    have hc3 := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem (by simp [hxz, hxf]),
      Finset.card_insert_of_notMem (by simp [hzf]), Finset.card_singleton,
      SimpleGraph.card_neighborFinset_eq_degree] at hc3
    have := hdeg g' (List.mem_toFinset.mp hgS'); omega

/-- No vertex of degree at most `2` can belong to three distinct edges. -/
private lemma no_three_edges_of_degree_le_two {H : SimpleGraph W} [Fintype W] [DecidableRel H.Adj]
    {v : W} (hv : H.degree v ≤ 2) {e₁ e₂ e₃ : H.edgeSet} (h12 : e₁ ≠ e₂) (h13 : e₁ ≠ e₃)
    (h23 : e₂ ≠ e₃) (hm1 : v ∈ (e₁ : Sym2 W)) (hm2 : v ∈ (e₂ : Sym2 W))
    (hm3 : v ∈ (e₃ : Sym2 W)) : False := by
  classical
  obtain ⟨y₁, hy₁⟩ := exists_eq_mk_left_of_mem hm1; obtain ⟨y₂, hy₂⟩ := exists_eq_mk_left_of_mem hm2
  obtain ⟨y₃, hy₃⟩ := exists_eq_mk_left_of_mem hm3
  have ha1 := adj_of_edge_eq hy₁; have ha2 := adj_of_edge_eq hy₂; have ha3 := adj_of_edge_eq hy₃
  have hne12 : y₁ ≠ y₂ := fun h ↦ h12 (Subtype.ext (by rw [hy₁, hy₂, h]))
  have hne13 : y₁ ≠ y₃ := fun h ↦ h13 (Subtype.ext (by rw [hy₁, hy₃, h]))
  have hne23 : y₂ ≠ y₃ := fun h ↦ h23 (Subtype.ext (by rw [hy₂, hy₃, h]))
  have hsub : ({y₁, y₂, y₃} : Finset W) ⊆ H.neighborFinset v := fun z hz ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl <;> exact (SimpleGraph.mem_neighborFinset H _ _).mpr ‹_›
  have hle := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem (by simp [hne12, hne13]),
    Finset.card_insert_of_notMem (by simp [hne23]), Finset.card_singleton,
    SimpleGraph.card_neighborFinset_eq_degree] at hle; omega

/-- Lift an injective edge path `f : Fin (n + 1) → G.edgeSet` in `G.lineGraph` whose endpoints
satisfy `P` (with no three edges sharing a vertex and no `P`-cycle) to `u : Fin (n + 2) → U`. -/
private lemma lift_lineGraph_chain {U : Type*} {G : SimpleGraph U} {P : U → Prop} :
    (n : ℕ) → ∀ (f : Fin (n + 1) → G.edgeSet), Function.Injective f →
      (∀ (i : ℕ) (hi : i < n), G.lineGraph.Adj (f ⟨i, by omega⟩) (f ⟨i + 1, by omega⟩)) →
      (∀ (i : Fin (n + 1)) (x : U), x ∈ (f i : Sym2 U) → P x) →
      (∀ (v : U) (i j l : Fin (n + 1)), i ≠ j → i ≠ l → j ≠ l →
        ¬ (v ∈ (f i : Sym2 U) ∧ v ∈ (f j : Sym2 U) ∧ v ∈ (f l : Sym2 U))) →
      (∀ (v : U) (c : G.Walk v v), c.IsCycle → ¬ ∀ x ∈ c.support, P x) →
      ∃ u : Fin (n + 2) → U, Function.Injective u ∧ (∀ j : Fin (n + 2), P (u j)) ∧
        ∀ (i : ℕ) (hi : i < n + 1),
          (f ⟨i, hi⟩ : Sym2 U) = s(u ⟨i, by omega⟩, u ⟨i + 1, by omega⟩)
  | 0, f, _, _, hf_end, _, _ => by
    rcases h0 : f ⟨0, by omega⟩ with ⟨e₀, he₀⟩
    induction e₀ using Sym2.ind with | _ a b =>
      have hab : G.Adj a b := by rwa [SimpleGraph.mem_edgeSet] at he₀
      let u : Fin 2 → U := fun j ↦ if j.1 = 0 then a else b
      refine ⟨u, fun j₁ j₂ hj ↦ ?_, fun j ↦ ?_, fun i hi ↦ ?_⟩
      · fin_cases j₁ <;> fin_cases j₂ <;> simp [u, hab.ne, hab.symm.ne] at hj ⊢
      · dsimp [u]; split_ifs
        · exact hf_end ⟨0, by omega⟩ a (by rw [h0]; exact Sym2.mem_mk_left a b)
        · exact hf_end ⟨0, by omega⟩ b (by rw [h0]; exact Sym2.mem_mk_right a b)
      · rcases i with _ | _
        · change (f ⟨0, by omega⟩ : Sym2 U) = s(u ⟨0, by omega⟩, u ⟨1, by omega⟩); rw [h0]; rfl
        · omega
  | 1, f, _, hf_adj, hf_end, _, _ => by
    obtain ⟨hne01, w, hw0, hw1⟩ := lineGraph_adj_iff_exists.mp (hf_adj 0 (by omega))
    obtain ⟨u₀, hu₀⟩ := exists_eq_mk_right_of_mem hw0
    obtain ⟨u₂, hu₂⟩ := exists_eq_mk_left_of_mem hw1
    have hadj_0w := adj_of_edge_eq hu₀; have hadj_w2 := adj_of_edge_eq hu₂
    have hne_02 : u₀ ≠ u₂ := fun h ↦ hne01 (Subtype.ext (by rw [hu₀, hu₂, h, Sym2.eq_swap]))
    let u : Fin 3 → U := fun j ↦ if j.1 = 0 then u₀ else if j.1 = 1 then w else u₂
    refine ⟨u, fun j₁ j₂ hj ↦ ?_, fun j ↦ ?_, fun i hi ↦ ?_⟩
    · fin_cases j₁ <;> fin_cases j₂ <;>
        simp [u, hadj_0w.ne, hadj_0w.symm.ne, hadj_w2.ne, hadj_w2.symm.ne, hne_02,
          hne_02.symm] at hj ⊢
    · fin_cases j
      · exact hf_end ⟨0, by omega⟩ u₀ (hu₀ ▸ Sym2.mem_mk_left u₀ w)
      · exact hf_end ⟨0, by omega⟩ w (hu₀ ▸ Sym2.mem_mk_right u₀ w)
      · exact hf_end ⟨1, by omega⟩ u₂ (hu₂ ▸ Sym2.mem_mk_right w u₂)
    · rcases i with _ | _ | _
      · exact hu₀
      · change (f ⟨1, by omega⟩ : Sym2 U) = s(u ⟨1, by omega⟩, u ⟨2, by omega⟩); exact hu₂
      · omega
  | m + 2, f, hf_inj, hf_adj, hf_end, hno_star, hno_cycle => by
    let f' : Fin (m + 2) → G.edgeSet := fun i ↦ f ⟨i.1, by omega⟩
    have hf'_inj : Function.Injective f' := fun i j hij ↦
      Fin.ext (by have := Fin.val_eq_of_eq (hf_inj hij); dsimp at this; exact this)
    obtain ⟨u', hu'_inj, hu'_P, hu'_edge⟩ := lift_lineGraph_chain (m + 1) f' hf'_inj
      (fun i hi ↦ hf_adj i (by omega)) (fun i x hx ↦ hf_end ⟨i.1, by omega⟩ x hx)
      (fun v i j l hij hil hjl hmem ↦ hno_star v ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ ⟨l.1, by omega⟩
        (fun h ↦ hij (Fin.ext (congrArg (Fin.val : Fin (m + 3) → ℕ) h)))
        (fun h ↦ hil (Fin.ext (congrArg (Fin.val : Fin (m + 3) → ℕ) h)))
        (fun h ↦ hjl (Fin.ext (congrArg (Fin.val : Fin (m + 3) → ℕ) h))) hmem) hno_cycle
    obtain ⟨hne_last, w, hw_prev, hw_last⟩ :=
      lineGraph_adj_iff_exists.mp (hf_adj (m + 1) (by omega))
    have hprev_eq := hu'_edge (m + 1) (by omega); have hpprev_eq := hu'_edge m (by omega)
    change (f ⟨m + 1, by omega⟩ : Sym2 U) =
      s(u' ⟨m + 1, by omega⟩, u' ⟨m + 2, by omega⟩) at hprev_eq
    change (f ⟨m, by omega⟩ : Sym2 U) = s(u' ⟨m, by omega⟩, u' ⟨m + 1, by omega⟩) at hpprev_eq
    rw [hprev_eq, Sym2.mem_iff] at hw_prev
    have hw_eq : w = u' ⟨m + 2, by omega⟩ :=
      hw_prev.elim (fun h ↦ (hno_star (u' ⟨m + 1, by omega⟩) ⟨m, by omega⟩ ⟨m + 1, by omega⟩
        ⟨m + 2, by omega⟩ (Fin.ne_of_val_ne (by dsimp; omega)) (Fin.ne_of_val_ne (by dsimp; omega))
        (Fin.ne_of_val_ne (by dsimp; omega))
        ⟨hpprev_eq ▸ Sym2.mem_mk_right _ _, hprev_eq ▸ Sym2.mem_mk_left _ _, h ▸ hw_last⟩).elim) id
    rw [hw_eq] at hw_last
    obtain ⟨z, hz_eq⟩ := exists_eq_mk_left_of_mem hw_last; have hadj_uz := adj_of_edge_eq hz_eq
    have hz_ne : ∀ k : Fin (m + 3), u' k ≠ z := fun k hk_eq ↦ by
      by_cases hk2 : k.1 = m + 2
      · rw [show k = ⟨m + 2, by omega⟩ from Fin.ext hk2] at hk_eq; exact hadj_uz.ne hk_eq
      · by_cases hk1 : k.1 = m + 1
        · rw [show k = ⟨m + 1, by omega⟩ from Fin.ext hk1] at hk_eq
          exact hne_last (Subtype.ext (by rw [hprev_eq, hz_eq, ← hk_eq, Sym2.eq_swap]))
        · obtain ⟨u_c, c, hc_cyc, _, hc_supp⟩ := exists_cycle_of_injective_chain
            (by have := k.2; omega : 3 ≤ m + 3 - k.1) (fun t ↦ u' ⟨k.1 + t.1, by omega⟩)
            (fun t₁ t₂ ht ↦ Fin.ext (by
              have := Fin.val_eq_of_eq (hu'_inj ht); dsimp at this; omega))
            (fun i hi ↦ by
              simpa [Nat.add_assoc] using adj_of_edge_eq (hu'_edge (k.1 + i) (by omega)))
            (by have h1 : u' ⟨k.1 + (m + 3 - k.1 - 1), by omega⟩ = u' ⟨m + 2, by omega⟩ :=
                  congrArg u' (Fin.ext (by dsimp; omega))
                have h0 : u' ⟨k.1 + 0, by omega⟩ = u' k := congrArg u' (Fin.ext (by dsimp))
                rw [h1, h0, hk_eq]; exact hadj_uz)
          exact hno_cycle u_c c hc_cyc fun x hx ↦ let ⟨t, ht⟩ := hc_supp x hx; ht ▸ hu'_P _
    let u : Fin (m + 4) → U := fun j ↦ if hj : j.1 < m + 3 then u' ⟨j.1, hj⟩ else z
    refine ⟨u, fun j₁ j₂ hj ↦ ?_, fun j ↦ ?_, fun i hi ↦ ?_⟩
    · dsimp [u] at hj; split_ifs at hj with h1 h2 h2
      · exact Fin.ext (by have := Fin.val_eq_of_eq (hu'_inj hj); dsimp at this; exact this)
      · exact (hz_ne _ hj).elim
      · exact (hz_ne _ hj.symm).elim
      · exact Fin.ext (by have := j₁.2; have := j₂.2; omega)
    · dsimp [u]; split_ifs with hj
      · exact hu'_P ⟨j.1, hj⟩
      · exact hf_end ⟨m + 2, by omega⟩ z (hz_eq ▸ Sym2.mem_mk_right _ _)
    · by_cases him : i < m + 2
      · rw [show u ⟨i, by omega⟩ = u' ⟨i, by omega⟩ from
          dite_eq_left_of_eq_true (eq_true (by dsimp; omega)),
          show u ⟨i + 1, by omega⟩ = u' ⟨i + 1, by omega⟩ from
          dite_eq_left_of_eq_true (eq_true (by dsimp; omega))]
        exact hu'_edge i him
      · obtain rfl : i = m + 2 := by omega
        rw [show u ⟨m + 2, by omega⟩ = u' ⟨m + 2, by omega⟩ from
          dite_eq_left_of_eq_true (eq_true (by dsimp; omega)),
          show u ⟨m + 3, by omega⟩ = z from dite_eq_right_of_eq_false (eq_false (by dsimp; omega))]
        exact hz_eq

private lemma natCard_neighborSet_eq_degree {H : SimpleGraph W} [Fintype W] [DecidableRel H.Adj]
    (v : W) : Nat.card (H.neighborSet v) = H.degree v := by
  rw [Nat.card_eq_fintype_card, SimpleGraph.card_neighborSet_eq_degree]

private def HasHangingPath (H : SimpleGraph W) (n : ℕ) : Prop :=
  ∃ u : Fin (n + 1) → W, Function.Injective u ∧ Nat.card (H.neighborSet (u ⟨0, by omega⟩)) = 1 ∧
    (∀ j : Fin (n + 1), 0 < j.1 → Nat.card (H.neighborSet (u j)) = 2) ∧
    ∀ (i : ℕ) (hi : i < n), H.Adj (u ⟨i, by omega⟩) (u ⟨i + 1, by omega⟩)

private lemma hasHangingPath_of_lineGraph {H : SimpleGraph W} [Fintype W] [DecidableRel H.Adj]
    (hprof : IsProlific H) {n : ℕ} (h : HasHangingPath H.lineGraph n) :
    HasHangingPath H (n + 1) := by
  classical
  obtain ⟨f, hf_inj, hf_deg0, hf_deg_pos, hf_adj⟩ := h
  rw [natCard_neighborSet_eq_degree] at hf_deg0
  have hf_deg_pos' : ∀ j : Fin (n + 1), 0 < j.1 → H.lineGraph.degree (f j) = 2 := fun j hj ↦ by
    rw [← natCard_neighborSet_eq_degree]; exact hf_deg_pos j hj
  have hf_end : ∀ (i : Fin (n + 1)) (x : W), x ∈ (f i : Sym2 W) → H.degree x ≤ 2 := by
    intro ⟨i, hi⟩; induction i with
    | zero =>
      intro x hx; rcases h0 : f ⟨0, hi⟩ with ⟨e₀, he₀⟩; rw [h0] at hx hf_deg0
      induction e₀ using Sym2.ind with | _ a b =>
        have hab : H.Adj a b := by rwa [SimpleGraph.mem_edgeSet] at he₀
        have := degree_lineGraph_edge hab; have := one_le_degree_of_isProlific hprof a
        have := one_le_degree_of_isProlific hprof b
        rcases Sym2.mem_iff.mp hx with rfl | rfl <;> omega
    | succ i ih =>
      intro x hx
      obtain ⟨hne_i, w, hw_prev, hw_curr⟩ := lineGraph_adj_iff_exists.mp (hf_adj i (by omega))
      have hw_le2 : H.degree w ≤ 2 := ih (by omega) w hw_prev
      obtain ⟨y₁, hy₁⟩ := exists_eq_mk_left_of_mem hw_prev
      obtain ⟨y₂, hy₂⟩ := exists_eq_mk_left_of_mem hw_curr
      have ha1 := adj_of_edge_eq hy₁; have ha2 := adj_of_edge_eq hy₂
      have hy12 : y₁ ≠ y₂ := fun heq ↦ hne_i (Subtype.ext (by rw [hy₁, hy₂, heq]))
      have hw_ge2 : 2 ≤ H.degree w := by
        have hc := Finset.card_le_card (show ({y₁, y₂} : Finset W) ⊆ H.neighborFinset w from
          fun z hz ↦ (Finset.mem_insert.mp hz).elim
            (fun h ↦ h ▸ (SimpleGraph.mem_neighborFinset H _ _).mpr ha1)
            (fun h ↦ Finset.mem_singleton.mp h ▸ (SimpleGraph.mem_neighborFinset H _ _).mpr ha2))
        rwa [Finset.card_pair hy12, SimpleGraph.card_neighborFinset_eq_degree] at hc
      have hw_eq2 : H.degree w = 2 := by omega
      have hd_curr : H.lineGraph.degree ⟨s(w, y₂), ha2⟩ = 2 := by
        rw [show (⟨s(w, y₂), ha2⟩ : H.edgeSet) = f ⟨i + 1, hi⟩ from Subtype.ext hy₂.symm]
        exact hf_deg_pos' ⟨i + 1, hi⟩ (by dsimp; omega)
      rw [degree_lineGraph_edge ha2, hw_eq2] at hd_curr; rw [hy₂, Sym2.mem_iff] at hx
      rcases hx with rfl | rfl <;> omega
  obtain ⟨u, hu_inj, hu_le2, hu_edge⟩ := lift_lineGraph_chain n f hf_inj hf_adj hf_end
    (fun v i j l hij hil hjl ⟨hm1, hm2, hm3⟩ ↦
      no_three_edges_of_degree_le_two (hf_end i v hm1) (hf_inj.ne hij) (hf_inj.ne hil)
        (hf_inj.ne hjl) hm1 hm2 hm3)
    (fun _ c hc hdeg ↦ not_exists_cycle_degree_le_two_of_isProlific hprof hc hdeg)
  have hu_adj : ∀ (i : ℕ) (hi : i < n + 1), H.Adj (u ⟨i, by omega⟩) (u ⟨i + 1, by omega⟩) :=
    fun i hi ↦ adj_of_edge_eq (hu_edge i hi)
  rcases n with _ | m
  · have hadj0 := hu_adj 0 (by omega)
    rw [show f ⟨0, by omega⟩ = ⟨s(u ⟨0, by omega⟩, u ⟨1, by omega⟩), hadj0⟩ from
      Subtype.ext (hu_edge 0 (by omega)), degree_lineGraph_edge hadj0] at hf_deg0
    have h10 := one_le_degree_of_isProlific hprof (u ⟨0, by omega⟩)
    have h11 := one_le_degree_of_isProlific hprof (u ⟨1, by omega⟩)
    have hle0 := hu_le2 ⟨0, by omega⟩; have hle1 := hu_le2 ⟨1, by omega⟩
    have hf0 : H.degree (u ⟨0, by omega⟩) + H.degree (u ⟨1, by omega⟩) - 2 = 1 := hf_deg0
    by_cases hd0 : H.degree (u ⟨0, by omega⟩) = 1
    · refine ⟨u, hu_inj, by rw [natCard_neighborSet_eq_degree]; exact hd0, fun j _ ↦ ?_, hu_adj⟩
      rw [natCard_neighborSet_eq_degree,
        show j = ⟨1, by omega⟩ from Fin.ext (by have := j.2; dsimp; omega)]
      change H.degree (u ⟨1, by omega⟩) = 2; omega
    · let u' : Fin 2 → W := fun j ↦ if j.1 = 0 then u ⟨1, by omega⟩ else u ⟨0, by omega⟩
      refine ⟨u', fun j₁ j₂ hj' ↦ ?_, ?_, fun j _ ↦ ?_, fun i hi ↦ ?_⟩
      · fin_cases j₁ <;> fin_cases j₂
        · rfl
        · exact absurd (hu_inj (by simpa [u'] using hj'.symm)) (by decide)
        · exact absurd (hu_inj (by simpa [u'] using hj')) (by decide)
        · rfl
      · rw [natCard_neighborSet_eq_degree]; change H.degree (u ⟨1, by omega⟩) = 1; omega
      · rw [natCard_neighborSet_eq_degree,
          show j = ⟨1, by omega⟩ from Fin.ext (by have := j.2; dsimp; omega)]
        change H.degree (u ⟨0, by omega⟩) = 2; omega
      · obtain rfl : i = 0 := by omega
        change H.Adj (u' ⟨0, by omega⟩) (u' ⟨1, by omega⟩); exact hadj0.symm
  · have hadj0 := hu_adj 0 (by omega); have hadj1 := hu_adj 1 (by omega)
    have hne02 : u ⟨0, by omega⟩ ≠ u ⟨2, by omega⟩ := hu_inj.ne (Fin.ne_of_val_ne (by dsimp; omega))
    have hdeg_u1 : H.degree (u ⟨1, by omega⟩) = 2 := by
      refine le_antisymm (hu_le2 ⟨1, by omega⟩) ?_
      have hc := Finset.card_le_card (show ({u ⟨0, by omega⟩, u ⟨2, by omega⟩} : Finset W) ⊆
          H.neighborFinset (u ⟨1, by omega⟩) from fun z hz ↦ (Finset.mem_insert.mp hz).elim
            (fun h ↦ h ▸ (SimpleGraph.mem_neighborFinset H _ _).mpr hadj0.symm)
            (fun h ↦ Finset.mem_singleton.mp h ▸ (SimpleGraph.mem_neighborFinset H _ _).mpr hadj1))
      rwa [Finset.card_pair hne02, SimpleGraph.card_neighborFinset_eq_degree] at hc
    rw [show f ⟨0, by omega⟩ = ⟨s(u ⟨0, by omega⟩, u ⟨1, by omega⟩), hadj0⟩ from
      Subtype.ext (hu_edge 0 (by omega)), degree_lineGraph_edge hadj0, hdeg_u1] at hf_deg0
    have h10 := one_le_degree_of_isProlific hprof (u ⟨0, by omega⟩)
    have hdeg_all : ∀ k : ℕ, (hk : k < m + 3) → 1 ≤ k → H.degree (u ⟨k, hk⟩) = 2 := by
      intro k hk hk1; induction k with
      | zero => omega
      | succ k' ih =>
        by_cases hk'0 : k' = 0
        · exact hk'0 ▸ hdeg_u1
        · have hk'_deg2 := ih (by omega) (by omega); have hadjk := hu_adj k' (by omega)
          have hfk := hf_deg_pos' ⟨k', by omega⟩ (by dsimp; omega)
          rw [show f ⟨k', by omega⟩ = ⟨s(u ⟨k', by omega⟩, u ⟨k' + 1, hk⟩), hadjk⟩ from
            Subtype.ext (hu_edge k' (by omega)), degree_lineGraph_edge hadjk, hk'_deg2] at hfk
          have := one_le_degree_of_isProlific hprof (u ⟨k' + 1, hk⟩); omega
    refine ⟨u, hu_inj, ?_, fun j hj ↦ ?_, hu_adj⟩
    · rw [natCard_neighborSet_eq_degree]; change H.degree (u ⟨0, by omega⟩) = 1; omega
    · rw [natCard_neighborSet_eq_degree]; exact hdeg_all j.1 j.2 hj

private def HasDeg2Path (H : SimpleGraph W) (n : ℕ) : Prop :=
  ∃ u : Fin (n + 1) → W, Function.Injective u ∧
    (∀ j : Fin (n + 1), Nat.card (H.neighborSet (u j)) = 2) ∧
    ∀ (i : ℕ) (hi : i < n), H.Adj (u ⟨i, by omega⟩) (u ⟨i + 1, by omega⟩)

private lemma hasDeg2Path_of_lineGraph {H : SimpleGraph W} [Fintype W] [DecidableRel H.Adj]
    (hprof : IsProlific H) (hmin2 : ∀ v : W, 2 ≤ H.degree v) {n : ℕ}
    (h : HasDeg2Path H.lineGraph n) : HasDeg2Path H (n + 1) := by
  classical
  obtain ⟨f, hf_inj, hf_deg, hf_adj⟩ := h
  have hf_end : ∀ (i : Fin (n + 1)) (x : W), x ∈ (f i : Sym2 W) → H.degree x = 2 := by
    intro i x hx; have hdi : H.lineGraph.degree (f i) = 2 := by
      rw [← natCard_neighborSet_eq_degree]; exact hf_deg i
    rcases hi : f i with ⟨ei, hei⟩; rw [hi] at hx hdi
    induction ei using Sym2.ind with | _ a b =>
      have hab : H.Adj a b := by rwa [SimpleGraph.mem_edgeSet] at hei
      rw [degree_lineGraph_edge hab] at hdi; have := hmin2 a; have := hmin2 b
      rcases Sym2.mem_iff.mp hx with rfl | rfl <;> omega
  obtain ⟨u, hu_inj, hu_deg2, hu_edge⟩ := lift_lineGraph_chain n f hf_inj hf_adj hf_end
    (fun v i j l hij hil hjl ⟨hm1, hm2, hm3⟩ ↦
      no_three_edges_of_degree_le_two (by rw [hf_end i v hm1]) (hf_inj.ne hij) (hf_inj.ne hil)
        (hf_inj.ne hjl) hm1 hm2 hm3)
    (fun _ c hc hdeg ↦ not_exists_cycle_degree_le_two_of_isProlific hprof hc
      fun x hx ↦ by rw [hdeg x hx])
  refine ⟨u, hu_inj, fun j ↦ ?_, fun i hi ↦ adj_of_edge_eq (hu_edge i hi)⟩
  rw [natCard_neighborSet_eq_degree]; exact hu_deg2 j

private lemma min2_iter {H : SimpleGraph W} [Fintype W] [DecidableEq W] [DecidableRel H.Adj]
    (hmin2 : ∀ v : W, 2 ≤ H.degree v) :
    ∀ d : ℕ, ∀ w : iterVerts H d, 2 ≤ (iterLineGraph H d).degree w
  | 0 => hmin2
  | d + 1 => fun ⟨f, hf⟩ ↦ by
    induction f using Sym2.ind with | _ a b =>
      have hab : (iterLineGraph H d).Adj a b := by rwa [SimpleGraph.mem_edgeSet] at hf
      change 2 ≤ (iterLineGraph H d).lineGraph.degree ⟨s(a, b), hab⟩
      rw [degree_lineGraph_edge hab]; have := min2_iter hmin2 d a; have := min2_iter hmin2 d b
      omega

private lemma deg2Path_iter {H : SimpleGraph W} [Fintype W] [DecidableRel H.Adj]
    (hprof : IsProlific H) (hmin2 : ∀ v : W, 2 ≤ H.degree v) :
    ∀ k m : ℕ, HasDeg2Path (iterLineGraph H k) m → HasDeg2Path H (k + m)
  | 0, m, hm => by rwa [Nat.zero_add]
  | k + 1, m, hm => by
    classical
    rw [show k + 1 + m = k + (m + 1) by omega]
    exact deg2Path_iter hprof hmin2 k (m + 1)
      (hasDeg2Path_of_lineGraph (isProlific_iterLineGraph hprof k) (min2_iter hmin2 k) hm)

private lemma exists_minDegree_ge_three_of_minDegree_ge_two {H : SimpleGraph W} [Fintype W]
    [DecidableEq W] [DecidableRel H.Adj] (hprof : IsProlific H) (hmin2 : ∀ v : W, 2 ≤ H.degree v) :
    ∃ k₂ : ℕ, ∀ v : iterVerts H k₂, 3 ≤ (iterLineGraph H k₂).degree v := by
  let k₂ := Fintype.card W; refine ⟨k₂, fun v ↦ ?_⟩
  have hge2 := min2_iter hmin2 k₂ v; by_contra hlt3
  obtain ⟨u, hu_inj, _, _⟩ := deg2Path_iter hprof hmin2 k₂ 0
    ⟨fun _ ↦ v, fun i j _ ↦ Fin.ext (by have := i.2; have := j.2; omega),
      fun _ ↦ by rw [natCard_neighborSet_eq_degree]; dsimp; omega, fun _ hi ↦ by omega⟩
  have hcard := Fintype.card_le_of_injective u hu_inj; simp [k₂] at hcard

private lemma hangingPath_iter {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    (hprof : IsProlific G) :
    ∀ k m : ℕ, HasHangingPath (iterLineGraph G k) m → HasHangingPath G (k + m)
  | 0, m, hm => by rwa [Nat.zero_add]
  | k + 1, m, hm => by
    classical
    rw [show k + 1 + m = k + (m + 1) by omega]
    exact hangingPath_iter hprof k (m + 1)
      (hasHangingPath_of_lineGraph (isProlific_iterLineGraph hprof k) hm)

/-- **Hartke–Higgins Step 1**: for every prolific finite graph `G`, some iterated line graph
`iterLineGraph G k₀` has minimum degree at least `3`. -/
theorem exists_minDegree_ge_three_of_isProlific {G : SimpleGraph V} [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (hprof : IsProlific G) :
    ∃ k₀ : ℕ, ∀ v : iterVerts G k₀, 3 ≤ (iterLineGraph G k₀).degree v := by
  let k₁ := Fintype.card V
  have hmin2_k1 : ∀ v : iterVerts G k₁, 2 ≤ (iterLineGraph G k₁).degree v := by
    intro v; have h1 := one_le_degree_of_isProlific (isProlific_iterLineGraph hprof k₁) v
    by_contra hlt2
    obtain ⟨u, hu_inj, _, _, _⟩ := hangingPath_iter hprof k₁ 0
      ⟨fun _ ↦ v, fun i j _ ↦ Fin.ext (by have := i.2; have := j.2; omega),
        by rw [natCard_neighborSet_eq_degree]; dsimp; omega,
        fun j hj ↦ by have := j.2; omega, fun _ hi ↦ by omega⟩
    have hcard := Fintype.card_le_of_injective u hu_inj; simp [k₁] at hcard
  obtain ⟨k₂, hk₂⟩ := exists_minDegree_ge_three_of_minDegree_ge_two
    (isProlific_iterLineGraph hprof k₁) hmin2_k1
  refine ⟨k₁ + k₂, fun v ↦ ?_⟩; rw [← (iterLineGraphAddIso G k₁ k₂).degree_eq v]; exact hk₂ _

private def vertWeight (H : SimpleGraph W) [Fintype W] [DecidableRel H.Adj] (u : W) : ℕ :=
  H.degree u - 2

private lemma vertWeight_lineGraph {H : SimpleGraph W} [Fintype W] [DecidableEq W]
    [DecidableRel H.Adj] (hmin : ∀ x : W, 3 ≤ H.degree x) {u v : W} (huv : H.Adj u v) :
    vertWeight H.lineGraph ⟨s(u, v), huv⟩ = vertWeight H u + vertWeight H v := by
  dsimp [vertWeight]; rw [degree_lineGraph_edge huv]; have := hmin u; have := hmin v; omega

private lemma min3_lineGraph {H : SimpleGraph W} [Fintype W] [DecidableEq W] [DecidableRel H.Adj]
    (hmin : ∀ x : W, 3 ≤ H.degree x) (e : H.edgeSet) : 3 ≤ H.lineGraph.degree e := by
  rcases e with ⟨f, hf⟩; induction f using Sym2.ind with | _ a b =>
    have hab : H.Adj a b := by rwa [SimpleGraph.mem_edgeSet] at hf
    rw [degree_lineGraph_edge hab]; have := hmin a; have := hmin b; omega

private def goodNbrs (H : SimpleGraph W) [Fintype W] [DecidableRel H.Adj] (u : W) (r : ℕ) :
    Finset W := (H.neighborFinset u).filter fun x ↦ vertWeight H u ≤ vertWeight H x + r

private abbrev HasSurplus (H : SimpleGraph W) [Fintype W] [DecidableRel H.Adj] (u : W) (r : ℕ) :
    Prop := r + 3 ≤ (goodNbrs H u r).card

private lemma hasSurplus_self {H : SimpleGraph W} [Fintype W] [DecidableRel H.Adj]
    (hmin : ∀ x : W, 3 ≤ H.degree x) (u : W) : HasSurplus H u (vertWeight H u - 1) := by
  dsimp [HasSurplus, goodNbrs]
  rw [Finset.filter_true_of_mem fun x _ ↦ by have := hmin x; dsimp [vertWeight]; omega,
    SimpleGraph.card_neighborFinset_eq_degree]
  have := hmin u; dsimp [vertWeight]; omega

private noncomputable def surplus (H : SimpleGraph W) [Fintype W] [DecidableRel H.Adj]
    (hmin : ∀ x : W, 3 ≤ H.degree x) (u : W) : ℕ :=
  Nat.find (⟨vertWeight H u - 1, hasSurplus_self hmin u⟩ : ∃ r, HasSurplus H u r)

private lemma surplus_spec {H : SimpleGraph W} [Fintype W] [DecidableRel H.Adj]
    (hmin : ∀ x : W, 3 ≤ H.degree x) (u : W) :
    surplus H hmin u + 3 ≤ (goodNbrs H u (surplus H hmin u)).card :=
  Nat.find_spec (⟨vertWeight H u - 1, hasSurplus_self hmin u⟩ : ∃ r, HasSurplus H u r)

private lemma surplus_le_of_hasSurplus {H : SimpleGraph W} [Fintype W] [DecidableRel H.Adj]
    (hmin : ∀ x : W, 3 ≤ H.degree x) {u : W} {r : ℕ} (hr : HasSurplus H u r) :
    surplus H hmin u ≤ r :=
  Nat.find_min' (⟨vertWeight H u - 1, hasSurplus_self hmin u⟩ : ∃ r, HasSurplus H u r) hr

private lemma card_sub_one_le_card_sdiff {U : Type*} [DecidableEq U] (A : Finset U) (v : U) :
    A.card - 1 ≤ (A \ {v}).card := by
  have hsub : A ⊆ insert v (A \ {v}) := fun x hx ↦ by by_cases hxv : x = v <;> simp [hx, hxv]
  have := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _); omega

private lemma image_goodNbrs_subset {H : SimpleGraph W} [Fintype W] [DecidableEq W]
    [DecidableRel H.Adj] (hmin : ∀ x : W, 3 ≤ H.degree x) {u v : W} (huv : H.Adj u v)
    (S : Finset W) (hS : S ⊆ H.neighborFinset u \ {v}) (r' : ℕ)
    (hwt : ∀ x ∈ S, vertWeight H v ≤ vertWeight H x + r') :
    ∃ T : Finset H.edgeSet, T.card = S.card ∧ T ⊆ goodNbrs H.lineGraph ⟨s(u, v), huv⟩ r' ∧
      ∀ f ∈ T, u ∈ (f : Sym2 W) ∧ v ∉ (f : Sym2 W) := by
  let emb : {x : W // x ∈ S} ↪ H.edgeSet :=
    ⟨fun ⟨x, hx⟩ ↦
      ⟨s(u, x), (SimpleGraph.mem_neighborFinset H u x).mp (Finset.mem_sdiff.mp (hS hx)).1⟩,
      fun ⟨x₁, hx₁⟩ ⟨x₂, _⟩ heq ↦ by
        have hux₁ := (SimpleGraph.mem_neighborFinset H u x₁).mp (Finset.mem_sdiff.mp (hS hx₁)).1
        exact (Sym2.eq_iff.mp (congrArg Subtype.val heq)).elim
          (fun ⟨_, h2⟩ ↦ Subtype.ext h2) (fun ⟨_, h2⟩ ↦ (hux₁.ne h2.symm).elim)⟩
  refine ⟨S.attach.map emb, by simp, fun f hf ↦ ?_, fun f hf ↦ ?_⟩
  · obtain ⟨⟨x, hx⟩, -, rfl⟩ := Finset.mem_map.mp hf
    have hx' := Finset.mem_sdiff.mp (hS hx)
    have hux := (SimpleGraph.mem_neighborFinset H u x).mp hx'.1
    have hxv : x ≠ v := Finset.notMem_singleton.mp hx'.2
    have hne : (⟨s(u, x), hux⟩ : H.edgeSet) ≠ ⟨s(u, v), huv⟩ := fun h ↦
      (Sym2.eq_iff.mp (congrArg Subtype.val h)).elim
        (fun ⟨_, h2⟩ ↦ hxv h2) (fun ⟨h1, _⟩ ↦ huv.ne h1)
    refine Finset.mem_filter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr
      (lineGraph_adj_iff_exists.mpr ⟨hne.symm, u, Sym2.mem_mk_left _ _, Sym2.mem_mk_left _ _⟩), ?_⟩
    change vertWeight H.lineGraph ⟨s(u, v), huv⟩ ≤ vertWeight H.lineGraph ⟨s(u, x), hux⟩ + r'
    rw [vertWeight_lineGraph hmin huv, vertWeight_lineGraph hmin hux]; have := hwt x hx; omega
  · obtain ⟨⟨x, hx⟩, -, rfl⟩ := Finset.mem_map.mp hf
    have hxv : x ≠ v := Finset.notMem_singleton.mp (Finset.mem_sdiff.mp (hS hx)).2
    exact ⟨Sym2.mem_mk_left u x, fun hmem ↦
      (Sym2.mem_iff.mp hmem).elim (fun h ↦ huv.ne h.symm) (fun h ↦ hxv h.symm)⟩

private lemma surplus_lineGraph_lt {H : SimpleGraph W} [Fintype W] [DecidableEq W]
    [DecidableRel H.Adj] (hmin : ∀ x : W, 3 ≤ H.degree x) {u v : W} (huv : H.Adj u v)
    (hwt : vertWeight H v < vertWeight H u) :
    surplus H.lineGraph (min3_lineGraph hmin) ⟨s(u, v), huv⟩ ≤ surplus H hmin u ∧
      (1 ≤ surplus H hmin u →
        surplus H.lineGraph (min3_lineGraph hmin) ⟨s(u, v), huv⟩ < surplus H hmin u) := by
  let ru := surplus H hmin u; have hru : ru + 3 ≤ (goodNbrs H u ru).card := surplus_spec hmin u
  have hsub : goodNbrs H u ru \ {v} ⊆ H.neighborFinset u \ {v} :=
    Finset.sdiff_subset_sdiff (Finset.filter_subset _ _) Finset.Subset.rfl
  by_cases hru0 : ru = 0
  · have hv_not : v ∉ goodNbrs H u 0 := fun hv ↦ by have := (Finset.mem_filter.mp hv).2; omega
    have heq := Finset.sdiff_eq_self_of_disjoint (Finset.disjoint_singleton_right.mpr hv_not)
    obtain ⟨T, hTc, hTsub, _⟩ := image_goodNbrs_subset hmin huv (goodNbrs H u 0 \ {v})
      (hru0 ▸ hsub) 0 fun x hx ↦ by have := (Finset.mem_filter.mp (Finset.sdiff_subset hx)).2; omega
    have hle0 := surplus_le_of_hasSurplus (min3_lineGraph hmin) (u := ⟨s(u, v), huv⟩) (r := 0)
      (by have := Finset.card_le_card hTsub; rw [hTc, heq] at this; rw [hru0] at hru; omega)
    change _ ≤ ru ∧ _; omega
  · let r' := ru - (vertWeight H u - vertWeight H v)
    have hsc := card_sub_one_le_card_sdiff (goodNbrs H u ru) v
    obtain ⟨T, hTc, hTsub, _⟩ := image_goodNbrs_subset hmin huv (goodNbrs H u ru \ {v})
      hsub r' fun x hx ↦ by have := (Finset.mem_filter.mp (Finset.sdiff_subset hx)).2; omega
    have hler' := surplus_le_of_hasSurplus (min3_lineGraph hmin) (u := ⟨s(u, v), huv⟩) (r := r')
      (by have := Finset.card_le_card hTsub; omega)
    change _ ≤ ru ∧ _; omega

private lemma surplus_lineGraph_eq {H : SimpleGraph W} [Fintype W] [DecidableEq W]
    [DecidableRel H.Adj] (hmin : ∀ x : W, 3 ≤ H.degree x) {u v : W} (huv : H.Adj u v)
    (hwt : vertWeight H u = vertWeight H v) :
    surplus H.lineGraph (min3_lineGraph hmin) ⟨s(u, v), huv⟩ ≤
      max (surplus H hmin u) (surplus H hmin v) := by
  let ru := surplus H hmin u; let rv := surplus H hmin v; let r' := max ru rv
  have hru' : ru + 3 ≤ (goodNbrs H u ru).card := surplus_spec hmin u
  have hrv' : rv + 3 ≤ (goodNbrs H v rv).card := surplus_spec hmin v
  have hsc1 := card_sub_one_le_card_sdiff (goodNbrs H u ru) v
  have hsc2 := card_sub_one_le_card_sdiff (goodNbrs H v rv) u
  obtain ⟨T₁, hTc₁, hTsub₁, hTmem₁⟩ := image_goodNbrs_subset hmin huv (goodNbrs H u ru \ {v})
    (Finset.sdiff_subset_sdiff (Finset.filter_subset _ _) Finset.Subset.rfl) r' fun x hx ↦ by
      have := (Finset.mem_filter.mp (Finset.sdiff_subset hx)).2; have := le_max_left ru rv; omega
  obtain ⟨T₂, hTc₂, hTsub₂, hTmem₂⟩ := image_goodNbrs_subset hmin huv.symm (goodNbrs H v rv \ {u})
    (Finset.sdiff_subset_sdiff (Finset.filter_subset _ _) Finset.Subset.rfl) r' fun y hy ↦ by
      have := (Finset.mem_filter.mp (Finset.sdiff_subset hy)).2; have := le_max_right ru rv; omega
  rw [show (⟨s(v, u), huv.symm⟩ : H.edgeSet) = ⟨s(u, v), huv⟩ from
    Subtype.ext Sym2.eq_swap] at hTsub₂
  have hdisj : Disjoint T₁ T₂ :=
    Finset.disjoint_left.mpr fun f hf1 hf2 ↦ (hTmem₁ f hf1).2 (hTmem₂ f hf2).1
  have hcard := Finset.card_le_card (Finset.union_subset hTsub₁ hTsub₂)
  rw [Finset.card_union_of_disjoint hdisj, hTc₁, hTc₂] at hcard
  have hle_r' : r' + 3 ≤ (goodNbrs H.lineGraph ⟨s(u, v), huv⟩ r').card := by
    have : ru ≤ r' := le_max_left ru rv; have : rv ≤ r' := le_max_right ru rv; omega
  exact surplus_le_of_hasSurplus (min3_lineGraph hmin) (r := r') hle_r'

private lemma min3_iter {H₀ : SimpleGraph W} [Fintype W] [DecidableEq W] [DecidableRel H₀.Adj]
    (hmin₀ : ∀ v : W, 3 ≤ H₀.degree v) :
    ∀ k : ℕ, ∀ u : iterVerts H₀ k, 3 ≤ (iterLineGraph H₀ k).degree u
  | 0 => hmin₀
  | k + 1 => fun u ↦ min3_lineGraph (min3_iter hmin₀ k) u

private lemma exists_hasDeltaCycle_of_minDegree_ge_three {H₀ : SimpleGraph W} [Fintype W]
    [DecidableEq W] [DecidableRel H₀.Adj] (hprof₀ : IsProlific H₀)
    (hmin₀ : ∀ v : W, 3 ≤ H₀.degree v) : ∃ k : ℕ, HasDeltaCycle (iterLineGraph H₀ k) := by
  classical
  by_contra hno_all; push Not at hno_all; let hmin3 := min3_iter hmin₀
  let HasCWC (k w : ℕ) : Prop := ∃ (u : iterVerts H₀ k) (c : (iterLineGraph H₀ k).Walk u u),
    c.IsCycle ∧ ∀ x ∈ c.support, vertWeight (iterLineGraph H₀ k) x = w
  let C (k : ℕ) : ℕ :=
    ((Finset.range ((iterLineGraph H₀ k).maxDegree - 2)).filter (HasCWC k)).sup id
  have hM_pos : ∀ k, 0 < (iterLineGraph H₀ k).maxDegree - 2 := fun k ↦ by
    have := three_le_maxDegree_iterLineGraph_of_isProlific hprof₀ k; omega
  have hC_lt : ∀ k, C k < (iterLineGraph H₀ k).maxDegree - 2 := fun k ↦
    (Finset.sup_lt_iff (hM_pos k)).mpr fun _ hw ↦ Finset.mem_range.mp (Finset.mem_filter.mp hw).1
  have hle_C : ∀ k w, HasCWC k w → w ≤ C k := fun k w hw ↦ by
    refine Finset.le_sup (f := id) (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, hw⟩)
    obtain ⟨u, c, hc, hsupp⟩ := hw; have hu_wt := hsupp u c.start_mem_support
    have := (iterLineGraph H₀ k).degree_le_maxDegree u; have := hmin3 k u; by_contra hge
    have hw_eq : w = (iterLineGraph H₀ k).maxDegree - 2 := by dsimp [vertWeight] at hu_wt; omega
    refine hno_all k ((hasDeltaCycle_def (iterLineGraph H₀ k)).symm ▸ ⟨u, c, hc, fun x hx ↦ ?_⟩)
    have hx_wt := hsupp x hx; have := hmin3 k x; have := (iterLineGraph H₀ k).degree_le_maxDegree x
    dsimp [vertWeight] at hx_wt; omega
  have hC_step : ∀ k, 2 * C k ≤ C (k + 1) := fun k ↦ by
    by_cases h0 : C k = 0; · omega
    let S := (Finset.range ((iterLineGraph H₀ k).maxDegree - 2)).filter (HasCWC k)
    have hCk_eq : C k = S.sup id := rfl
    have hne : S.Nonempty := by
      by_contra hem; rw [Finset.not_nonempty_iff_eq_empty.mp hem] at hCk_eq
      exact h0 (by simpa using hCk_eq)
    obtain ⟨w, hw_mem, hw_eq⟩ := Finset.exists_mem_eq_sup' hne id
    rw [Finset.sup'_eq_sup] at hw_eq
    obtain ⟨u, c, hc, hsupp⟩ := (Finset.mem_filter.mp hw_mem).2
    obtain ⟨_, e₀, c', hc'_cyc, _, hc'_supp⟩ := exists_cycle_lineGraph_of_cycle hc
    rw [hCk_eq.trans hw_eq]; refine hle_C (k + 1) (2 * w) ⟨e₀, c', hc'_cyc, fun e he ↦ ?_⟩
    obtain ⟨x, hx, y, hy, hxy, rfl⟩ := hc'_supp e he
    change vertWeight (iterLineGraph H₀ k).lineGraph ⟨s(x, y), hxy⟩ = 2 * w
    rw [vertWeight_lineGraph (hmin3 k) hxy, hsupp x hx, hsupp y hy]; omega
  let instZ (k : ℕ) : DecidablePred (fun u ↦ C k < vertWeight (iterLineGraph H₀ k) u) :=
    fun _ ↦ Nat.decLt _ _
  let Z (k : ℕ) : Finset (iterVerts H₀ k) := @Finset.filter _ _ (instZ k) Finset.univ
  have hZ_mem : ∀ k (u : iterVerts H₀ k), u ∈ Z k ↔ C k < vertWeight (iterLineGraph H₀ k) u :=
    fun k u ↦ (@Finset.mem_filter _ _ (instZ k) Finset.univ u).trans (by simp)
  have hZ_ne : ∀ k, (Z k).Nonempty := fun k ↦ by
    have : Nonempty (iterVerts H₀ k) :=
      (isProlific_iff.mp (isProlific_iterLineGraph hprof₀ k)).1.nonempty
    obtain ⟨u, _⟩ := (iterLineGraph H₀ k).exists_maximal_degree_vertex
    exact ⟨u, (hZ_mem k u).mpr (by have := hC_lt k; dsimp [vertWeight]; omega)⟩
  let R (k : ℕ) : ℕ := (Z k).sup' (hZ_ne k) (surplus (iterLineGraph H₀ k) (hmin3 k))
  have hlt_side : ∀ k {a b : iterVerts H₀ k} (hab : (iterLineGraph H₀ k).Adj a b),
      vertWeight (iterLineGraph H₀ k) b < vertWeight (iterLineGraph H₀ k) a →
        C (k + 1) < vertWeight (iterLineGraph H₀ k) a + vertWeight (iterLineGraph H₀ k) b →
        surplus (iterLineGraph H₀ k).lineGraph (min3_lineGraph (hmin3 k)) ⟨s(a, b), hab⟩ ≤ R k ∧
          (1 ≤ R k →
            surplus (iterLineGraph H₀ k).lineGraph (min3_lineGraph (hmin3 k)) ⟨s(a, b), hab⟩ ≠
              R k) := fun k {a b} hab hba he_wt ↦ by
    have hc2 := hC_step k
    have hra_le : surplus (iterLineGraph H₀ k) (hmin3 k) a ≤ R k :=
      Finset.le_sup' _ ((hZ_mem k a).mpr (by omega))
    have hlt_step := surplus_lineGraph_lt (hmin3 k) hab hba
    refine ⟨hlt_step.1.trans hra_le, fun hR1 heR ↦ ?_⟩
    have h2 := hlt_step.2 (by omega)
    change surplus (iterLineGraph H₀ k).lineGraph (min3_lineGraph (hmin3 k)) ⟨s(a, b), hab⟩ <
        surplus (iterLineGraph H₀ k) (hmin3 k) a at h2
    have h3 : surplus (iterLineGraph H₀ k).lineGraph (min3_lineGraph (hmin3 k)) ⟨s(a, b), hab⟩ <
        R k := h2.trans_le hra_le
    rw [heR] at h3; exact Nat.lt_irrefl _ h3
  have hedge_step : ∀ k (u v : iterVerts H₀ k) (huv : (iterLineGraph H₀ k).Adj u v),
      (⟨s(u, v), huv⟩ : iterVerts H₀ (k + 1)) ∈ Z (k + 1) →
        surplus (iterLineGraph H₀ (k + 1)) (hmin3 (k + 1)) ⟨s(u, v), huv⟩ ≤ R k ∧
          (1 ≤ R k → surplus (iterLineGraph H₀ (k + 1)) (hmin3 (k + 1)) ⟨s(u, v), huv⟩ = R k →
            vertWeight (iterLineGraph H₀ k) u = vertWeight (iterLineGraph H₀ k) v ∧
              (surplus (iterLineGraph H₀ k) (hmin3 k) u = R k ∨
                surplus (iterLineGraph H₀ k) (hmin3 k) v = R k)) := fun k u v huv heZ ↦ by
    have he_wt : C (k + 1) < vertWeight (iterLineGraph H₀ k) u +
        vertWeight (iterLineGraph H₀ k) v := by
      have hmem := (hZ_mem (k + 1) ⟨s(u, v), huv⟩).mp heZ
      change C (k + 1) < vertWeight (iterLineGraph H₀ k).lineGraph ⟨s(u, v), huv⟩ at hmem
      rwa [vertWeight_lineGraph (hmin3 k) huv] at hmem
    have hc2 := hC_step k
    rcases lt_trichotomy (vertWeight (iterLineGraph H₀ k) u)
      (vertWeight (iterLineGraph H₀ k) v) with hlt | heq | hgt
    · have hs := hlt_side k huv.symm hlt (by omega)
      have he_swap : (⟨s(u, v), huv⟩ : (iterLineGraph H₀ k).edgeSet) = ⟨s(v, u), huv.symm⟩ :=
        Subtype.ext Sym2.eq_swap
      have hs' : surplus (iterLineGraph H₀ (k + 1)) (hmin3 (k + 1)) ⟨s(u, v), huv⟩ ≤ R k ∧
          (1 ≤ R k → surplus (iterLineGraph H₀ (k + 1)) (hmin3 (k + 1)) ⟨s(u, v), huv⟩ ≠ R k) :=
        he_swap ▸ hs
      exact ⟨hs'.1, fun hR1 heR ↦ (hs'.2 hR1 heR).elim⟩
    · have hru_le : surplus (iterLineGraph H₀ k) (hmin3 k) u ≤ R k :=
        Finset.le_sup' _ ((hZ_mem k u).mpr (by omega))
      have hrv_le : surplus (iterLineGraph H₀ k) (hmin3 k) v ≤ R k :=
        Finset.le_sup' _ ((hZ_mem k v).mpr (by omega))
      have heq_step := surplus_lineGraph_eq (hmin3 k) huv heq
      change surplus (iterLineGraph H₀ (k + 1)) (hmin3 (k + 1)) ⟨s(u, v), huv⟩ ≤
        max (surplus (iterLineGraph H₀ k) (hmin3 k) u)
          (surplus (iterLineGraph H₀ k) (hmin3 k) v) at heq_step
      refine ⟨heq_step.trans (max_le hru_le hrv_le), fun _ heR ↦ ⟨heq, ?_⟩⟩
      rcases le_total (surplus (iterLineGraph H₀ k) (hmin3 k) u)
          (surplus (iterLineGraph H₀ k) (hmin3 k) v) with hle | hle
      · rw [max_eq_right hle] at heq_step; right; exact le_antisymm hrv_le (heR ▸ heq_step)
      · rw [max_eq_left hle] at heq_step; left; exact le_antisymm hru_le (heR ▸ heq_step)
    · have hs := hlt_side k huv hgt he_wt; exact ⟨hs.1, fun hR1 heR ↦ (hs.2 hR1 heR).elim⟩
  have hR_mono : ∀ k, R (k + 1) ≤ R k := fun k ↦
    (Finset.sup'_le_iff (hZ_ne (k + 1)) _).mpr fun ⟨f, hf⟩ heZ ↦ by
      induction f using Sym2.ind with | _ u v =>
        exact (hedge_step k u v (by rwa [SimpleGraph.mem_edgeSet] at hf) heZ).1
  have hR_add : ∀ k t, R (k + t) ≤ R k := fun k t ↦ by
    induction t with | zero => exact le_rfl | succ t ih => exact (hR_mono (k + t)).trans ih
  have hstab : ∀ n k₀, R k₀ ≤ n → ∃ kstar, ∀ t, R (kstar + t) = R kstar := fun n ↦ by
    induction n with
    | zero => intro k₀ _; exact ⟨k₀, fun t ↦ by have := hR_add k₀ t; omega⟩
    | succ n ih =>
      intro k₀ _; by_cases hall : ∀ t, R (k₀ + t) = R k₀; · exact ⟨k₀, hall⟩
      push Not at hall; obtain ⟨t, _⟩ := hall; have := hR_add k₀ t; exact ih (k₀ + t) (by omega)
  obtain ⟨kstar, hkstar⟩ := hstab (R 0) 0 le_rfl
  by_cases hR0 : R kstar = 0
  · have : Nonempty (iterVerts H₀ kstar) :=
      (isProlific_iff.mp (isProlific_iterLineGraph hprof₀ kstar)).1.nonempty
    obtain ⟨u, _⟩ := (iterLineGraph H₀ kstar).exists_maximal_degree_vertex
    have huZ : u ∈ Z kstar :=
      (hZ_mem kstar u).mpr (by have := hC_lt kstar; dsimp [vertWeight]; omega)
    have hsu0 : surplus (iterLineGraph H₀ kstar) (hmin3 kstar) u = 0 := by
      have hle := Finset.le_sup' (surplus (iterLineGraph H₀ kstar) (hmin3 kstar)) huZ
      change _ ≤ R kstar at hle; omega
    obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq
      (show 3 ≤ (goodNbrs (iterLineGraph H₀ kstar) u 0).card by
        have hsp := surplus_spec (hmin3 kstar) u; rw [hsu0] at hsp; omega)
    obtain ⟨x₁, x₂, x₃, hx12, hx13, hx23, rfl⟩ := Finset.card_eq_three.mp hScard
    have mem_info : ∀ x ∈ ({x₁, x₂, x₃} : Finset _), (iterLineGraph H₀ kstar).Adj u x ∧
        (iterLineGraph H₀ kstar).degree x = (iterLineGraph H₀ kstar).maxDegree := fun x hx ↦ by
      have hx' := Finset.mem_filter.mp (hSsub hx)
      have := (iterLineGraph H₀ kstar).degree_le_maxDegree x
      have := hmin3 kstar u; have := hmin3 kstar x; dsimp [vertWeight] at hx'
      exact ⟨(SimpleGraph.mem_neighborFinset _ _ _).mp hx'.1, by omega⟩
    obtain ⟨hu1, hd1⟩ := mem_info x₁ (by simp); obtain ⟨hu2, hd2⟩ := mem_info x₂ (by simp)
    obtain ⟨hu3, hd3⟩ := mem_info x₃ (by simp)
    have hmax_le := lineGraph_maxDegree_le
      (by have := hmin3 kstar u; omega : 1 ≤ (iterLineGraph H₀ kstar).maxDegree)
    have he_deg : ∀ {a : iterVerts H₀ kstar} (hua : (iterLineGraph H₀ kstar).Adj u a),
        (iterLineGraph H₀ kstar).degree a = (iterLineGraph H₀ kstar).maxDegree →
          (iterLineGraph H₀ kstar).lineGraph.degree ⟨s(u, a), hua⟩ =
            (iterLineGraph H₀ kstar).lineGraph.maxDegree := fun {a} hua hda ↦ by
      have := (iterLineGraph H₀ kstar).lineGraph.degree_le_maxDegree ⟨s(u, a), hua⟩
      have := degree_lineGraph_edge hua; have := hmin3 kstar u; omega
    exact hno_all (kstar + 1) (HasDeltaTriangle.hasDeltaCycle
      (hasDeltaTriangle_iff_exists_triple.mpr ⟨⟨s(u, x₁), hu1⟩, ⟨s(u, x₂), hu2⟩, ⟨s(u, x₃), hu3⟩,
        lineGraph_adj_mk_left hx12 hu1 hu2, lineGraph_adj_mk_left hx23 hu2 hu3,
        lineGraph_adj_mk_left hx13.symm hu3 hu1, he_deg hu1 hd1, he_deg hu2 hd2, he_deg hu3 hd3⟩))
  · have hR1 : 1 ≤ R kstar := by omega
    let SPath (k m : ℕ) : Prop :=
      ∃ (w : ℕ) (f : Fin (m + 1) → iterVerts H₀ k), C k < w ∧ Function.Injective f ∧
        (∀ (i : ℕ) (hi : i < m), (iterLineGraph H₀ k).Adj (f ⟨i, by omega⟩) (f ⟨i + 1, by omega⟩)) ∧
        (∀ i : Fin (m + 1), vertWeight (iterLineGraph H₀ k) (f i) = w) ∧
        ∃ i₀ : Fin (m + 1), surplus (iterLineGraph H₀ k) (hmin3 k) (f i₀) = R kstar
    have hSPath_step : ∀ k m, R k = R kstar → SPath (k + 1) m → SPath k (m + 1) := by
      rintro k m hRk ⟨W₁, f, hCW₁, hf_inj, hf_adj, hf_wt, ⟨i₀, hi₀_surp⟩⟩
      have hfi₀Z : f i₀ ∈ Z (k + 1) := (hZ_mem (k + 1) (f i₀)).mpr (by rw [hf_wt i₀]; exact hCW₁)
      change Fin (m + 1) → (iterLineGraph H₀ k).edgeSet at f
      rcases hfi₀ : f i₀ with ⟨e₀, he₀⟩
      induction e₀ using Sym2.ind with | _ a₀ b₀ =>
        have hab₀ : (iterLineGraph H₀ k).Adj a₀ b₀ := by rwa [SimpleGraph.mem_edgeSet] at he₀
        have hstep₀ := (hedge_step k a₀ b₀ hab₀ (hfi₀ ▸ hfi₀Z)).2 (hRk ▸ hR1)
          (hRk ▸ (hfi₀ ▸ hi₀_surp))
        let w := vertWeight (iterLineGraph H₀ k) a₀
        have hW₁_2w : W₁ = 2 * w := by
          have h1 := hf_wt i₀; rw [hfi₀] at h1; have h2 := vertWeight_lineGraph (hmin3 k) hab₀
          change vertWeight (iterLineGraph H₀ k).lineGraph ⟨s(a₀, b₀), hab₀⟩ = W₁ at h1
          have := hstep₀.1; dsimp [w]; omega
        have hCw : C k < w := by have := hC_step k; omega
        have prop_adj : ∀ {e₁ e₂ : (iterLineGraph H₀ k).edgeSet},
            (iterLineGraph H₀ k).lineGraph.Adj e₁ e₂ →
              vertWeight (iterLineGraph H₀ k).lineGraph e₂ = 2 * w →
              (∀ x ∈ (e₁ : Sym2 _), vertWeight (iterLineGraph H₀ k) x = w) →
              ∀ x ∈ (e₂ : Sym2 _), vertWeight (iterLineGraph H₀ k) x = w := by
          intro e₁ e₂ hadj he₂_wt he₁_end x hx
          obtain ⟨_, v', hv1, hv2⟩ := lineGraph_adj_iff_exists.mp hadj
          obtain ⟨z, hz⟩ := exists_eq_mk_left_of_mem hv2; have hvz := adj_of_edge_eq hz
          have he₂_eq : e₂ = ⟨s(v', z), hvz⟩ := Subtype.ext hz
          rw [he₂_eq, vertWeight_lineGraph (hmin3 k) hvz, he₁_end v' hv1] at he₂_wt
          rw [hz] at hx
          exact (Sym2.mem_iff.mp hx).elim
            (fun hxv ↦ by rw [hxv]; exact he₁_end v' hv1) (fun hxz ↦ by rw [hxz]; omega)
        have hi₀_end : ∀ x ∈ ((f i₀ : (iterLineGraph H₀ k).edgeSet) : Sym2 _),
            vertWeight (iterLineGraph H₀ k) x = w := fun x hx ↦ by
          rw [hfi₀] at hx
          exact (Sym2.mem_iff.mp hx).elim (fun hxa ↦ by rw [hxa])
            (fun hxb ↦ by rw [hxb]; exact hstep₀.1.symm)
        have hup : ∀ (d : ℕ) (hd : i₀.1 + d < m + 1) (x : iterVerts H₀ k),
            x ∈ ((f ⟨i₀.1 + d, hd⟩ : (iterLineGraph H₀ k).edgeSet) : Sym2 _) →
              vertWeight (iterLineGraph H₀ k) x = w := fun d ↦ by
          induction d with
          | zero => intro _ x hx; simpa using hi₀_end x hx
          | succ d ih =>
            intro hd x hx; exact prop_adj (hf_adj (i₀.1 + d) (by omega))
              (by rw [← hW₁_2w]; exact hf_wt _) (ih (by omega)) x
              (by simpa [Nat.add_assoc] using hx)
        have hdn : ∀ (d : ℕ), d ≤ i₀.1 →
            ∀ x ∈ ((f ⟨i₀.1 - d, by omega⟩ : (iterLineGraph H₀ k).edgeSet) : Sym2 _),
              vertWeight (iterLineGraph H₀ k) x = w := fun d ↦ by
          induction d with
          | zero => intro _ x hx; simpa using hi₀_end x hx
          | succ d ih =>
            intro hd x hx; have hadj := (hf_adj (i₀.1 - (d + 1)) (by omega)).symm
            rw [show (⟨i₀.1 - (d + 1) + 1, by omega⟩ : Fin (m + 1)) = ⟨i₀.1 - d, by omega⟩ from
              Fin.ext (by dsimp; omega)] at hadj
            exact prop_adj hadj (by rw [← hW₁_2w]; exact hf_wt _) (ih (by omega)) x hx
        have hf_end : ∀ (i : Fin (m + 1)) (x : iterVerts H₀ k),
            x ∈ ((f i : (iterLineGraph H₀ k).edgeSet) : Sym2 _) →
              vertWeight (iterLineGraph H₀ k) x = w := fun i x hx ↦ by
          by_cases hle : i₀.1 ≤ i.1
          · exact hup (i.1 - i₀.1) (by omega) x (by
              rwa [show (⟨i₀.1 + (i.1 - i₀.1), by omega⟩ : Fin (m + 1)) = i from
                Fin.ext (by dsimp; omega)])
          · exact hdn (i₀.1 - i.1) (by omega) x (by
              rwa [show (⟨i₀.1 - (i₀.1 - i.1), by omega⟩ : Fin (m + 1)) = i from
                Fin.ext (by dsimp; omega)])
        obtain ⟨u, hu_inj, hu_wt, hu_edge⟩ := lift_lineGraph_chain m f hf_inj hf_adj hf_end
          (fun v' i j l hij hil hjl ⟨hvi, hvj, hvl⟩ ↦ by
            have hij' := lineGraph_adj_iff_exists.mpr ⟨hf_inj.ne hij, v', hvi, hvj⟩
            have hjl' := lineGraph_adj_iff_exists.mpr ⟨hf_inj.ne hjl, v', hvj, hvl⟩
            have hli' := lineGraph_adj_iff_exists.mpr ⟨hf_inj.ne hil.symm, v', hvl, hvi⟩
            let c3 : (iterLineGraph H₀ k).lineGraph.Walk (f i) (f i) :=
              Walk.cons hij' (Walk.cons hjl' (Walk.cons hli' Walk.nil))
            have hc3 : c3.IsCycle := by
              change (Walk.cons hij' (Walk.cons hjl' (Walk.cons hli' Walk.nil))).IsCycle
              rw [Walk.cons_isCycle_iff]
              refine ⟨?_, ?_⟩ <;> simp [hij'.ne, hjl'.ne, hli'.ne, Ne.symm]
            have hle := hle_C (k + 1) W₁ ⟨f i, c3, hc3, fun e he ↦ by
              change e ∈ (Walk.cons hij' (Walk.cons hjl' (Walk.cons hli' Walk.nil))).support at he
              rw [Walk.support_cons, Walk.support_cons, Walk.support_cons, Walk.support_nil] at he
              rcases List.mem_cons.mp he with rfl | he1
              · exact hf_wt _
              · rcases List.mem_cons.mp he1 with rfl | he2
                · exact hf_wt _
                · rcases List.mem_cons.mp he2 with rfl | he3
                  · exact hf_wt _
                  · rw [List.mem_singleton.mp he3]; exact hf_wt _⟩
            omega)
          (fun v' c hc hsupp ↦ by have := hle_C k w ⟨v', c, hc, hsupp⟩; omega)
        refine ⟨w, u, hCw, hu_inj, fun i hi ↦ adj_of_edge_eq (hu_edge i hi), hu_wt, ?_⟩
        have heq_s : s(a₀, b₀) = s(u ⟨i₀.1, by omega⟩, u ⟨i₀.1 + 1, by omega⟩) := by
          rw [← hu_edge i₀.1 i₀.2, show (⟨i₀.1, i₀.2⟩ : Fin (m + 1)) = i₀ from rfl, hfi₀]
        have hi0_lt : i₀.1 < m + 2 := by omega
        have hi1_lt : i₀.1 + 1 < m + 2 := by omega
        rw [hRk] at hstep₀; rcases hstep₀.2 with haR | hbR
        · exact (Sym2.eq_iff.mp heq_s).elim
            (fun h ↦ ⟨⟨i₀.1, hi0_lt⟩, by rw [← h.1]; exact haR⟩)
            (fun h ↦ ⟨⟨i₀.1 + 1, hi1_lt⟩, by rw [← h.1]; exact haR⟩)
        · exact (Sym2.eq_iff.mp heq_s).elim
            (fun h ↦ ⟨⟨i₀.1 + 1, hi1_lt⟩, by rw [← h.2]; exact hbR⟩)
            (fun h ↦ ⟨⟨i₀.1, hi0_lt⟩, by rw [← h.2]; exact hbR⟩)
    have hSPath_iter : ∀ d m, SPath (kstar + d) m → SPath kstar (d + m) := fun d ↦ by
      induction d with
      | zero => intro m hm; rwa [Nat.zero_add]
      | succ d ih =>
        intro m hm; rw [show d + 1 + m = d + (m + 1) by omega]
        exact ih (m + 1) (hSPath_step (kstar + d) m (hkstar d) (Nat.add_assoc .. ▸ hm))
    let N := Fintype.card (iterVerts H₀ kstar)
    obtain ⟨x₀, hx₀Z, hx₀R⟩ :=
      Finset.exists_mem_eq_sup' (hZ_ne (kstar + N)) (surplus _ (hmin3 (kstar + N)))
    have hbase : SPath (kstar + N) 0 := ⟨vertWeight _ x₀, fun _ ↦ x₀,
      (hZ_mem (kstar + N) x₀).mp hx₀Z,
      fun i j _ ↦ Fin.ext (by have := i.2; have := j.2; omega), fun _ hi ↦ by omega,
      fun _ ↦ rfl, ⟨⟨0, by omega⟩, hx₀R.symm.trans (hkstar N)⟩⟩
    obtain ⟨_, fN, _, hfN_inj, _, _, _⟩ := hSPath_iter N 0 hbase
    have hcard := Fintype.card_le_of_injective fN hfN_inj; simp [N] at hcard

/-- **Hartke–Higgins Theorem (prolific graphs)**: every prolific finite graph `G` eventually
develops a `Δ`-cycle in some iterated line graph `iterLineGraph G K`. -/
theorem exists_hasDeltaCycle_of_isProlific {G : SimpleGraph V} [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (hprof : IsProlific G) : ∃ K : ℕ, HasDeltaCycle (iterLineGraph G K) := by
  obtain ⟨k₀, hmin₀⟩ := exists_minDegree_ge_three_of_isProlific hprof
  obtain ⟨k, hk⟩ := exists_hasDeltaCycle_of_minDegree_ge_three
    (isProlific_iterLineGraph hprof k₀) hmin₀
  exact ⟨k₀ + k, (iso_hasDeltaCycle_iff (iterLineGraphAddIso G k₀ k)).mpr hk⟩

/-- Every connected finite non-path graph `G` has a `Δ`-cycle in some iterated line graph
`iterLineGraph G K` (`K = 0` for cycles, `K = 1` for claws, and via Hartke–Higgins for prolific
graphs). -/
theorem exists_hasDeltaCycle_of_not_isPathGraph {G : SimpleGraph V} [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (hconn : G.Connected) (hnpath : ¬ IsPathGraph G) :
    ∃ K : ℕ, HasDeltaCycle (iterLineGraph G K) := by
  by_cases hcyc : IsCycleGraph G
  · obtain ⟨n, hn, ⟨iso⟩⟩ := hcyc; obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    have hdeg2 : ∀ i : Fin (m + 3), (SimpleGraph.cycleGraph (m + 3)).degree i = 2 :=
      fun _ ↦ SimpleGraph.cycleGraph_degree_three_le
    have hmax2 : (SimpleGraph.cycleGraph (m + 3)).maxDegree = 2 :=
      le_antisymm ((SimpleGraph.cycleGraph (m + 3)).maxDegree_le_of_forall_degree_le 2
        fun i ↦ le_of_eq (hdeg2 i))
        (hdeg2 0 ▸ (SimpleGraph.cycleGraph (m + 3)).degree_le_maxDegree 0)
    obtain ⟨u₀, c, hc, _⟩ := (SimpleGraph.cycleGraph_isContained_iff
      (G := SimpleGraph.cycleGraph (m + 3)) (by omega : 2 < m + 3)).mp
        ⟨SimpleGraph.Copy.id (SimpleGraph.cycleGraph (m + 3))⟩
    exact ⟨0, (iso_hasDeltaCycle_iff iso).mpr
      ((hasDeltaCycle_def (SimpleGraph.cycleGraph (m + 3))).symm ▸
        ⟨u₀, c, hc, fun x _ ↦ by rw [hdeg2 x, hmax2]⟩)⟩
  · by_cases hclaw : IsClawGraph G
    · obtain ⟨iso⟩ := hclaw
      let e : Fin 3 → (SimpleGraph.clawGraph 3).edgeSet := fun i ↦ ⟨s(none, some i), by simp⟩
      have hd_none : (SimpleGraph.clawGraph 3).degree none = 3 := by decide
      have hd_some : ∀ i : Fin 3, (SimpleGraph.clawGraph 3).degree (some i) = 1 := by decide
      have hdeg_e : ∀ i : Fin 3, (SimpleGraph.clawGraph 3).lineGraph.degree (e i) = 2 := fun i ↦ by
        rw [degree_lineGraph_edge (by simp : (SimpleGraph.clawGraph 3).Adj none (some i)),
          hd_none, hd_some i]
      have hlmax2 : (SimpleGraph.clawGraph 3).lineGraph.maxDegree = 2 := by
        refine le_antisymm ((SimpleGraph.clawGraph 3).lineGraph.maxDegree_le_of_forall_degree_le 2
          fun ⟨f, hf⟩ ↦ ?_) (hdeg_e 0 ▸ (SimpleGraph.clawGraph 3).lineGraph.degree_le_maxDegree _)
        induction f using Sym2.ind with | _ a b =>
          have hab : (SimpleGraph.clawGraph 3).Adj a b := by rwa [SimpleGraph.mem_edgeSet] at hf
          rw [degree_lineGraph_edge hab]; rcases a with _ | i <;> rcases b with _ | j
          · simp at hab
          · rw [hd_none, hd_some j]
          · rw [hd_some i, hd_none]
          · simp at hab
      have htri : HasDeltaTriangle (SimpleGraph.clawGraph 3).lineGraph :=
        hasDeltaTriangle_iff_exists_triple.mpr ⟨e 0, e 1, e 2,
          lineGraph_adj_mk_left (by decide) _ _, lineGraph_adj_mk_left (by decide) _ _,
          lineGraph_adj_mk_left (by decide) _ _,
          by rw [hdeg_e 0, hlmax2], by rw [hdeg_e 1, hlmax2], by rw [hdeg_e 2, hlmax2]⟩
      exact ⟨1, (iso_hasDeltaCycle_iff (isoIterLineGraph iso 1)).mpr htri.hasDeltaCycle⟩
    · exact exists_hasDeltaCycle_of_isProlific
        (isProlific_iff_connected_and_not_path_cycle_claw.mpr ⟨hconn, hnpath, hcyc, hclaw⟩)

/-- **Finiteness of MDGPI**: every connected finite non-path graph `G` admits a finite MDGP index
bound `K` (`IsMDGPIndexBound G K`, and in particular `IsMDGPIndexBound G (mdgpi G)`). -/
theorem exists_isMDGPIndexBound_of_not_isPathGraph {G : SimpleGraph V} [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (hconn : G.Connected) (hnpath : ¬ IsPathGraph G) :
    ∃ K : ℕ, IsMDGPIndexBound G K := by
  obtain ⟨K, hK⟩ := exists_hasDeltaCycle_of_not_isPathGraph hconn hnpath
  exact ⟨K, isMDGPIndexBound_of_hasDeltaCycle hK⟩

end HartkeHigginsFiniteness

end Papers.arxiv_2602_09585
