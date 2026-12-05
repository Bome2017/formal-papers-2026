module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhongyi Zhang, Yixin Cao, "Minimum Sum Set
   Cover: Structures and Algorithm", arXiv:2605.21920, https://arxiv.org/abs/2605.21920.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_21920.GraphLowerBound.Prefix

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 4 (Part 2b): Lemma 4.3 (`lem:main`) and Optimal Prefix-Block Decomposition

This module proves Lemma 4.3 (`lem:main`) and the resulting exact prefix-block decomposition of
optimal minimum sum vertex covers of `G_{p, q} = p B_q` from Section 4 of Zhongyi Zhang and
Yixin Cao, *"Minimum Sum Set Cover: Structures and Algorithm"* (`arXiv:2605.21920`).

## Main results

- `Papers.«arxiv-2605.21920».isMinSumSetCover_disjointCopies_main` (Lemma 4.3 / `lem:main`):
  every optimal ordering of `G_{p, q}` starts each copy `B_q^c` with either all of `R_q^c` or
  all of `L^c`.
- `Papers.«arxiv-2605.21920».disjointCopies_opt_prefix_blocks`: exact prefix-block structure and
  effective coverage values of any optimal ordering of `G_{p, q}`.
-/

public section

namespace Papers.arxiv_2605_21920

open Finset
open scoped Hypergraph

section DisjointCopiesStructure

/-- **Lemma 4.3 (`lem:main`, `main.tex:589-591, 785-861`)**: in any minimum sum vertex cover `σ`
of `G_{p, q}` (`2 ≤ n`, `1 ≤ q`), for every copy `c : Fin p`, the induced subsequence `σ^c` starts
with either all of `R_q^c` or all of `L^c`. -/
theorem isMinSumSetCover_disjointCopies_main {n p q : ℕ} (hn : 2 ≤ n) (hq : 1 ≤ q)
    {σ : VertexOrdering (disjointCopies n p q).toHypergraph}
    (hσ : IsMinSumSetCover (disjointCopies n p q).toHypergraph σ) (c : Fin p) :
    (∀ w x : BVertex n q, w.isRightTop → ¬ x.isRightTop →
      (σ ⟨(c, w), trivial⟩).1 < (σ ⟨(c, x), trivial⟩).1) ∨
    (∀ u x : BVertex n q, u.isLeft → ¬ x.isLeft →
      (σ ⟨(c, u), trivial⟩).1 < (σ ⟨(c, x), trivial⟩).1) := by
  classical
  let G := disjointCopies n p q
  have hV := toHypergraph_finite_vertexSet G
  have hne := toHypergraph_hasNonemptyEdges G
  rcases isMinSumSetCover_disjointCopies_prefix hn hq hσ c with hcase1 | hcase2
  · exact Or.inl hcase1
  · change VertexOrdering G.toHypergraph at σ
    change IsMinSumSetCover G.toHypergraph σ at hσ
    by_cases hallL : ∀ u x : BVertex n q, u.isLeft → ¬ x.isLeft →
        (σ ⟨(c, u), trivial⟩).1 < (σ ⟨(c, x), trivial⟩).1
    · exact Or.inr hallL
    · have hex_w1 : ∃ w₁ : BVertex n q, w₁.isRightTop ∧
          ∀ u : BVertex n q, u.isLeft → (σ ⟨(c, w₁), trivial⟩).1 < (σ ⟨(c, u), trivial⟩).1 := by
        push Not at hallL
        rcases hallL with ⟨u₀, w₁, hu₀L, hw₁L, hle⟩
        have hw₁Top : w₁.isRightTop := by
          by_contra hnotTop
          have := hcase2 u₀ w₁ hu₀L hw₁L (Or.inl hnotTop)
          omega
        refine ⟨w₁, hw₁Top, fun u huL => ?_⟩
        by_contra hge; push Not at hge
        have hne_uw : u ≠ w₁ := fun h => hw₁L (h ▸ huL)
        have hlt : (σ ⟨(c, u), trivial⟩).1 < (σ ⟨(c, w₁), trivial⟩).1 :=
          lt_of_le_of_ne hge fun heq =>
            hne_uw (congrArg Prod.snd (congrArg Subtype.val (σ.injective (Fin.ext heq))))
        have := hcase2 u₀ w₁ hu₀L hw₁L (Or.inr ⟨u, huL, hlt⟩)
        omega
      by_cases hex_w2 : ∃ w₂ : BVertex n q, w₂.isRightTop ∧
          ∀ u : BVertex n q, u.isLeft → (σ ⟨(c, u), trivial⟩).1 < (σ ⟨(c, w₂), trivial⟩).1
      · exfalso
        obtain ⟨w₁, hw₁Top, hw₁_before⟩ := hex_w1
        obtain ⟨w₂, hw₂Top, hw₂_after⟩ := hex_w2
        have hu0 : (BVertex.left (fun _ => ⟨0, by omega⟩) 0 : BVertex n q).isLeft := trivial
        have hord := toHypergraph_order G
        have hN_pos : 0 < G.toHypergraph.order := by
          have := (σ ⟨(c, w₂), trivial⟩).2; omega
        have hcov_w2 : effCov G.toHypergraph σ (σ ⟨(c, w₂), trivial⟩) = 0 := by
          rw [effCov_toHypergraph_eq_card_laterNeighbors, Equiv.symm_apply_apply,
            Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro ⟨c', u⟩ hu
          rw [SimpleGraph.mem_neighborFinset] at hu
          dsimp only [G] at hu; rw [disjointCopies_adj_iff] at hu
          rcases hu with ⟨rfl, hadj⟩
          have hw₂L : ¬ w₂.isLeft := BVertex.not_isLeft_of_isRightTop hw₂Top
          have huL : u.isLeft := by
            by_contra hnotL; exact BGraph_not_adj_right_right hw₂L hnotL hadj
          exact not_lt.mpr (le_of_lt (hw₂_after u huL))
        have hedge_lt_w2 : ∀ u v : Fin p × BVertex n q, G.Adj u v →
            min (σ ⟨u, trivial⟩).1 (σ ⟨v, trivial⟩).1 < (σ ⟨(c, w₂), trivial⟩).1 := by
          intro u v huv
          by_contra hge; push Not at hge
          have hanti := effCov_antitone_of_isMinSumSetCover hV hne hσ
          have hne_pos : (σ ⟨u, trivial⟩).1 ≠ (σ ⟨v, trivial⟩).1 := fun heq =>
            huv.ne (congrArg Subtype.val (σ.injective (Fin.ext heq)))
          rcases lt_or_gt_of_ne hne_pos with hlt | hgt
          · have hcov_pos : 0 < effCov G.toHypergraph σ (σ ⟨u, trivial⟩) := by
              rw [effCov_toHypergraph_eq_card_laterNeighbors, Equiv.symm_apply_apply,
                Finset.card_pos]
              exact ⟨v, Finset.mem_filter.mpr ⟨(SimpleGraph.mem_neighborFinset G u v).mpr huv, hlt⟩⟩
            have hle0 := hanti (show (σ ⟨(c, w₂), trivial⟩).1 ≤ (σ ⟨u, trivial⟩).1 by omega)
            omega
          · have hcov_pos : 0 < effCov G.toHypergraph σ (σ ⟨v, trivial⟩) := by
              rw [effCov_toHypergraph_eq_card_laterNeighbors, Equiv.symm_apply_apply,
                Finset.card_pos]
              exact ⟨u, Finset.mem_filter.mpr
                ⟨(SimpleGraph.mem_neighborFinset G v u).mpr huv.symm, hgt⟩⟩
            have hle0 := hanti (show (σ ⟨(c, w₂), trivial⟩).1 ≤ (σ ⟨v, trivial⟩).1 by omega)
            omega
        let lastIdx : Fin G.toHypergraph.order := ⟨G.toHypergraph.order - 1, by omega⟩
        let v_last : ↥V(G.toHypergraph) := σ.symm lastIdx
        let σ₁ : VertexOrdering G.toHypergraph :=
          (Equiv.swap (⟨(c, w₂), trivial⟩ : ↥V(G.toHypergraph)) v_last).trans σ
        have hpos_last : (σ v_last).1 = G.toHypergraph.order - 1 := by
          dsimp only [v_last]
          rw [Equiv.apply_symm_apply]
        have hpos₁_pres : ∀ x : Fin p × BVertex n q,
            (σ ⟨x, trivial⟩).1 < (σ ⟨(c, w₂), trivial⟩).1 →
            (σ₁ ⟨x, trivial⟩).1 = (σ ⟨x, trivial⟩).1 := by
          intro x hx
          have h1 : (⟨x, trivial⟩ : ↥V(G.toHypergraph)) ≠ ⟨(c, w₂), trivial⟩ := fun h => by
            rw [h] at hx; omega
          have h2 : (⟨x, trivial⟩ : ↥V(G.toHypergraph)) ≠ v_last := fun h => by
            have := (σ ⟨(c, w₂), trivial⟩).2
            rw [h, hpos_last] at hx; omega
          dsimp only [σ₁, Equiv.trans_apply]; rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
        have hσ₁_cost : sumCoverCost G.toHypergraph σ₁ = sumCoverCost G.toHypergraph σ := by
          rw [sumCoverCost_toHypergraph_eq_sum_edgeFinset G σ₁,
            sumCoverCost_toHypergraph_eq_sum_edgeFinset G σ]
          refine Finset.sum_congr rfl fun e he => ?_
          induction e using Sym2.ind with
          | _ a b =>
            have hab : G.Adj a b := SimpleGraph.mem_edgeFinset.mp he
            have hset : (s(a, b) : Set (Fin p × BVertex n q)) = {a, b} := by ext z; simp
            rw [hset, edgeCoverPos_toHypergraph_pair G σ₁ hab,
              edgeCoverPos_toHypergraph_pair G σ hab]
            have hmin_lt := hedge_lt_w2 a b hab
            have hpos_other_ge : ∀ x : Fin p × BVertex n q,
                (σ ⟨(c, w₂), trivial⟩).1 ≤ (σ ⟨x, trivial⟩).1 →
                (σ ⟨(c, w₂), trivial⟩).1 ≤ (σ₁ ⟨x, trivial⟩).1 := by
              intro x hx
              by_cases h1 : (⟨x, trivial⟩ : ↥V(G.toHypergraph)) = ⟨(c, w₂), trivial⟩
              · rw [h1]; dsimp only [σ₁, Equiv.trans_apply]; rw [Equiv.swap_apply_left, hpos_last]
                have := (σ ⟨(c, w₂), trivial⟩).2; omega
              · by_cases h2 : (⟨x, trivial⟩ : ↥V(G.toHypergraph)) = v_last
                · rw [h2]; dsimp only [σ₁, Equiv.trans_apply]; rw [Equiv.swap_apply_right]
                · dsimp only [σ₁, Equiv.trans_apply]; rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
                  exact hx
            rcases le_total (σ ⟨a, trivial⟩).1 (σ ⟨b, trivial⟩).1 with hle | hle
            · have ha_lt : (σ ⟨a, trivial⟩).1 < (σ ⟨(c, w₂), trivial⟩).1 := by
                rwa [min_eq_left hle] at hmin_lt
              rw [min_eq_left hle, hpos₁_pres a ha_lt]
              by_cases hb_lt : (σ ⟨b, trivial⟩).1 < (σ ⟨(c, w₂), trivial⟩).1
              · rw [hpos₁_pres b hb_lt, min_eq_left hle]
              · have := hpos_other_ge b (not_lt.mp hb_lt)
                rw [min_eq_left (by omega)]
            · have hb_lt : (σ ⟨b, trivial⟩).1 < (σ ⟨(c, w₂), trivial⟩).1 := by
                rwa [min_eq_right hle] at hmin_lt
              rw [min_eq_right hle, hpos₁_pres b hb_lt]
              by_cases ha_lt : (σ ⟨a, trivial⟩).1 < (σ ⟨(c, w₂), trivial⟩).1
              · rw [hpos₁_pres a ha_lt, min_eq_right hle]
              · have := hpos_other_ge a (not_lt.mp ha_lt)
                rw [min_eq_right (by omega)]
        let N := G.toHypergraph.order
        let p₁ := (σ₁ ⟨(c, w₁), trivial⟩).1
        have hpos₁_w2 : (σ₁ ⟨(c, w₂), trivial⟩).1 = N - 1 := by
          dsimp only [σ₁, Equiv.trans_apply]; rw [Equiv.swap_apply_left]; exact hpos_last
        have hpos₁_L : ∀ u : BVertex n q, u.isLeft →
            p₁ < (σ₁ ⟨(c, u), trivial⟩).1 ∧ (σ₁ ⟨(c, u), trivial⟩).1 < N - 1 := by
          intro u huL
          have hu_lt_w2 : (σ ⟨(c, u), trivial⟩).1 < (σ ⟨(c, w₂), trivial⟩).1 := hw₂_after u huL
          have hw1_lt_w2 : (σ ⟨(c, w₁), trivial⟩).1 < (σ ⟨(c, w₂), trivial⟩).1 :=
            lt_trans (hw₁_before u huL) hu_lt_w2
          have hp1_eq : p₁ = (σ ⟨(c, w₁), trivial⟩).1 := hpos₁_pres (c, w₁) hw1_lt_w2
          have hu_eq : (σ₁ ⟨(c, u), trivial⟩).1 = (σ ⟨(c, u), trivial⟩).1 :=
            hpos₁_pres (c, u) hu_lt_w2
          have hw2_lt_N : (σ ⟨(c, w₂), trivial⟩).1 < N := (σ ⟨(c, w₂), trivial⟩).2
          have hu_lt_N1 : (σ ⟨(c, u), trivial⟩).1 < N - 1 := by omega
          exact ⟨by rw [hp1_eq, hu_eq]; exact hw₁_before u huL, by rw [hu_eq]; exact hu_lt_N1⟩
        have hp1_lt_N1 : p₁ + 1 < N - 1 := by
          have := hpos₁_L (BVertex.left (fun _ => ⟨0, by omega⟩) 0) hu0
          omega
        let rotR : Fin N ≃ Fin N :=
          { toFun := fun i =>
              if h1 : i.1 ≤ p₁ then i
              else if h2 : i.1 = N - 1 then ⟨p₁ + 1, by omega⟩
              else ⟨i.1 + 1, by have := i.2; omega⟩
            invFun := fun j =>
              if h1 : j.1 ≤ p₁ then j
              else if h2 : j.1 = p₁ + 1 then ⟨N - 1, by omega⟩
              else ⟨j.1 - 1, by have := j.2; omega⟩
            left_inv := fun i => by
              apply Fin.ext
              dsimp only
              by_cases h1 : i.1 ≤ p₁
              · simp [h1]
              · simp only [h1, ↓reduceDIte]
                by_cases h2 : i.1 = N - 1
                · simp only [h2, ↓reduceDIte]
                  have h3 : ¬ p₁ + 1 ≤ p₁ := by omega
                  simp [h3]
                · simp only [h2, ↓reduceDIte]
                  have h3 : ¬ i.1 + 1 ≤ p₁ := by omega
                  have h4 : ¬ i.1 = p₁ := by omega
                  simp [h3, h4]
            right_inv := fun j => by
              apply Fin.ext
              dsimp only
              by_cases h1 : j.1 ≤ p₁
              · simp [h1]
              · simp only [h1, ↓reduceDIte]
                by_cases h2 : j.1 = p₁ + 1
                · simp only [h2, ↓reduceDIte]
                  have h3 : ¬ N - 1 ≤ p₁ := by omega
                  simp [h3]
                · simp only [h2, ↓reduceDIte]
                  have h3 : ¬ j.1 - 1 ≤ p₁ := by omega
                  have h4 : ¬ j.1 - 1 = N - 1 := by have := j.2; omega
                  simp only [h3, h4, ↓reduceDIte]
                  omega }
        let rotL : Fin N ≃ Fin N :=
          { toFun := fun i =>
              if h1 : i.1 < p₁ then i
              else if h2 : i.1 = p₁ then ⟨N - 1, by omega⟩
              else ⟨i.1 - 1, by have := i.2; omega⟩
            invFun := fun j =>
              if h1 : j.1 < p₁ then j
              else if h2 : j.1 = N - 1 then ⟨p₁, by omega⟩
              else ⟨j.1 + 1, by have := j.2; omega⟩
            left_inv := fun i => by
              apply Fin.ext
              dsimp only
              by_cases h1 : i.1 < p₁
              · simp [h1]
              · simp only [h1, ↓reduceDIte]
                by_cases h2 : i.1 = p₁
                · simp only [h2, ↓reduceDIte]
                  have h3 : ¬ N - 1 < p₁ := by omega
                  simp [h3]
                · simp only [h2, ↓reduceDIte]
                  have h3 : ¬ i.1 - 1 < p₁ := by omega
                  have h4 : ¬ i.1 - 1 = N - 1 := by have := i.2; omega
                  simp only [h3, h4, ↓reduceDIte]
                  omega
            right_inv := fun j => by
              apply Fin.ext
              dsimp only
              by_cases h1 : j.1 < p₁
              · simp [h1]
              · simp only [h1, ↓reduceDIte]
                by_cases h2 : j.1 = N - 1
                · simp only [h2, ↓reduceDIte]
                  simp
                · simp only [h2, ↓reduceDIte]
                  have h3 : ¬ j.1 + 1 < p₁ := by omega
                  have h4 : ¬ j.1 + 1 = p₁ := by omega
                  simp [h3, h4] }
        let σR : VertexOrdering G.toHypergraph := σ₁.trans rotR
        let σL : VertexOrdering G.toHypergraph := σ₁.trans rotL
        let Lfin : Finset (BVertex n q) := Finset.univ.filter (fun v => v.isLeft)
        have hLfin_card : Lfin.card = 2 * n ^ q := by
          rw [← Set.ncard_coe_finset]
          convert leftSet_ncard n q
          ext v; simp only [Lfin, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
            mem_leftSet_iff]
        let E1 : Finset (Sym2 (Fin p × BVertex n q)) :=
          Lfin.image (fun u => s((c, w₁), (c, u)))
        let E2 : Finset (Sym2 (Fin p × BVertex n q)) :=
          Lfin.image (fun u => s((c, w₂), (c, u)))
        let Eother : Finset (Sym2 (Fin p × BVertex n q)) :=
          G.edgeFinset.filter (fun e => (c, w₁) ∉ e ∧ (c, w₂) ∉ e)
        have hw1_adj_L : ∀ u ∈ Lfin, G.Adj (c, w₁) (c, u) := by
          intro u hu
          have huL : u.isLeft := (Finset.mem_filter.mp hu).2
          dsimp only [G]; rw [disjointCopies_adj_iff]
          refine ⟨rfl, ?_⟩
          cases u with
          | left x b =>
            cases w₁ with
            | left _ _ => cases hw₁Top
            | right0 _ _ => cases hw₁Top
            | rightPos i y =>
              have hi : i = ⟨q - 1, by omega⟩ := Fin.ext (by
                have : i.1 + 1 = q := hw₁Top; dsimp; omega)
              rw [hi]
              exact (BGraph_adj_left_top hq x y b).symm
          | right0 _ _ => cases huL
          | rightPos _ _ => cases huL
        have hw2_adj_L : ∀ u ∈ Lfin, G.Adj (c, w₂) (c, u) := by
          intro u hu
          have huL : u.isLeft := (Finset.mem_filter.mp hu).2
          dsimp only [G]; rw [disjointCopies_adj_iff]
          refine ⟨rfl, ?_⟩
          cases u with
          | left x b =>
            cases w₂ with
            | left _ _ => cases hw₂Top
            | right0 _ _ => cases hw₂Top
            | rightPos i y =>
              have hi : i = ⟨q - 1, by omega⟩ := Fin.ext (by
                have : i.1 + 1 = q := hw₂Top; dsimp; omega)
              rw [hi]
              exact (BGraph_adj_left_top hq x y b).symm
          | right0 _ _ => cases huL
          | rightPos _ _ => cases huL
        have hw1_ne_w2 : w₁ ≠ w₂ := by
          intro h; subst h
          have := hpos₁_L (BVertex.left (fun _ => ⟨0, by omega⟩) 0) hu0
          omega
        have hw1L : ¬ w₁.isLeft := BVertex.not_isLeft_of_isRightTop hw₁Top
        have hw2L : ¬ w₂.isLeft := BVertex.not_isLeft_of_isRightTop hw₂Top
        have hpart : G.edgeFinset = E1 ∪ E2 ∪ Eother := by
          ext e
          induction e using Sym2.ind with
          | _ a b =>
            simp only [SimpleGraph.mem_edgeFinset, Finset.mem_union, E1, E2, Eother,
              Finset.mem_image, Finset.mem_filter, Sym2.mem_iff, not_or]
            constructor
            · intro hab
              have hab' : a.1 = b.1 ∧ (BGraph n q).Adj a.2 b.2 :=
                (disjointCopies_adj_iff (n := n) (p := p) (q := q)).mp hab
              by_cases ha1 : a = (c, w₁)
              · subst ha1
                have hbL : b.2.isLeft := by
                  by_contra hnotL; exact BGraph_not_adj_right_right hw1L hnotL hab'.2
                left; left
                refine ⟨b.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbL⟩, ?_⟩
                have hcb : (c, b.2) = b := Prod.ext hab'.1 rfl
                rw [hcb]
              · by_cases hb1 : b = (c, w₁)
                · subst hb1
                  have haL : a.2.isLeft := by
                    by_contra hnotL; exact BGraph_not_adj_right_right hnotL hw1L hab'.2
                  left; left
                  refine ⟨a.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, haL⟩, ?_⟩
                  have hca : (c, a.2) = a := Prod.ext hab'.1.symm rfl
                  rw [hca, Sym2.eq_swap]
                · by_cases ha2 : a = (c, w₂)
                  · subst ha2
                    have hbL : b.2.isLeft := by
                      by_contra hnotL; exact BGraph_not_adj_right_right hw2L hnotL hab'.2
                    left; right
                    refine ⟨b.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbL⟩, ?_⟩
                    have hcb : (c, b.2) = b := Prod.ext hab'.1 rfl
                    rw [hcb]
                  · by_cases hb2 : b = (c, w₂)
                    · subst hb2
                      have haL : a.2.isLeft := by
                        by_contra hnotL; exact BGraph_not_adj_right_right hnotL hw2L hab'.2
                      left; right
                      refine ⟨a.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, haL⟩, ?_⟩
                      have hca : (c, a.2) = a := Prod.ext hab'.1.symm rfl
                      rw [hca, Sym2.eq_swap]
                    · right; exact ⟨hab, ⟨Ne.symm ha1, Ne.symm hb1⟩, ⟨Ne.symm ha2, Ne.symm hb2⟩⟩
            · rintro ((⟨u, hu, h⟩ | ⟨u, hu, h⟩) | ⟨hab, -⟩)
              · rw [← h]; exact hw1_adj_L u hu
              · rw [← h]; exact hw2_adj_L u hu
              · exact hab
        have hdisj12 : Disjoint E1 E2 := by
          rw [Finset.disjoint_left]
          intro e h1 h2
          rcases Finset.mem_image.mp h1 with ⟨u₁, hu₁, rfl⟩
          rcases Finset.mem_image.mp h2 with ⟨u₂, -, heq⟩
          rw [Sym2.eq_iff] at heq
          rcases heq with ⟨h, -⟩ | ⟨h, -⟩
          · exact hw1_ne_w2 (congrArg Prod.snd h).symm
          · have hu₁L : u₁.isLeft := (Finset.mem_filter.mp hu₁).2
            have hw2u1 : w₂ = u₁ := congrArg Prod.snd h
            rw [← hw2u1] at hu₁L
            exact hw2L hu₁L
        have hdisj12_other : Disjoint (E1 ∪ E2) Eother := by
          rw [Finset.disjoint_left]
          intro e h1 h2
          have ⟨hn1, hn2⟩ := (Finset.mem_filter.mp h2).2
          rcases Finset.mem_union.mp h1 with he1 | he2
          · rcases Finset.mem_image.mp he1 with ⟨u, -, rfl⟩; exact hn1 (by simp)
          · rcases Finset.mem_image.mp he2 with ⟨u, -, rfl⟩; exact hn2 (by simp)
        have hsum_other :
            ∑ e ∈ Eother, edgeCoverPos G.toHypergraph σR (e : Set _) +
            ∑ e ∈ Eother, edgeCoverPos G.toHypergraph σL (e : Set _) =
            2 * ∑ e ∈ Eother, edgeCoverPos G.toHypergraph σ₁ (e : Set _) := by
          rw [← Finset.sum_add_distrib, Finset.mul_sum]
          refine Finset.sum_congr rfl fun e he => ?_
          have ⟨heG, hn1, hn2⟩ := Finset.mem_filter.mp he
          induction e using Sym2.ind with
          | _ a b =>
            have hab : G.Adj a b := SimpleGraph.mem_edgeFinset.mp heG
            have hset : (s(a, b) : Set (Fin p × BVertex n q)) = {a, b} := by ext z; simp
            rw [hset, edgeCoverPos_toHypergraph_pair G σR hab,
              edgeCoverPos_toHypergraph_pair G σL hab,
              edgeCoverPos_toHypergraph_pair G σ₁ hab]
            have ha_ne1 : (σ₁ ⟨a, trivial⟩).1 ≠ p₁ := fun h =>
              hn1 (by
                have : a = (c, w₁) := congrArg Subtype.val (σ₁.injective (Fin.ext h))
                simp [this])
            have hb_ne1 : (σ₁ ⟨b, trivial⟩).1 ≠ p₁ := fun h =>
              hn1 (by
                have : b = (c, w₁) := congrArg Subtype.val (σ₁.injective (Fin.ext h))
                simp [this])
            have ha_ne2 : (σ₁ ⟨a, trivial⟩).1 ≠ N - 1 := fun h =>
              hn2 (by
                have : a = (c, w₂) :=
                  congrArg Subtype.val (σ₁.injective (Fin.ext (h.trans hpos₁_w2.symm)))
                simp [this])
            have hb_ne2 : (σ₁ ⟨b, trivial⟩).1 ≠ N - 1 := fun h =>
              hn2 (by
                have : b = (c, w₂) :=
                  congrArg Subtype.val (σ₁.injective (Fin.ext (h.trans hpos₁_w2.symm)))
                simp [this])
            have hposR : ∀ x : Fin p × BVertex n q,
                (σ₁ ⟨x, trivial⟩).1 ≠ p₁ → (σ₁ ⟨x, trivial⟩).1 ≠ N - 1 →
                (σR ⟨x, trivial⟩).1 =
                  if (σ₁ ⟨x, trivial⟩).1 < p₁ then (σ₁ ⟨x, trivial⟩).1
                  else (σ₁ ⟨x, trivial⟩).1 + 1 := by
              intro x hx1 hx2
              dsimp only [σR, Equiv.trans_apply, rotR, Equiv.coe_fn_mk]
              split_ifs <;> (try simp only) <;> omega
            have hposL : ∀ x : Fin p × BVertex n q,
                (σ₁ ⟨x, trivial⟩).1 ≠ p₁ → (σ₁ ⟨x, trivial⟩).1 ≠ N - 1 →
                (σL ⟨x, trivial⟩).1 =
                  if (σ₁ ⟨x, trivial⟩).1 < p₁ then (σ₁ ⟨x, trivial⟩).1
                  else (σ₁ ⟨x, trivial⟩).1 - 1 := by
              intro x hx1 _
              dsimp only [σL, Equiv.trans_apply, rotL, Equiv.coe_fn_mk]
              split_ifs <;> simp only
            rw [hposR a ha_ne1 ha_ne2, hposR b hb_ne1 hb_ne2,
              hposL a ha_ne1 ha_ne2, hposL b hb_ne1 hb_ne2]
            split_ifs <;> omega
        have hinj1 : Function.Injective (fun u : BVertex n q => s((c, w₁), (c, u))) := by
          intro u₁ u₂ h; rw [Sym2.eq_iff] at h
          rcases h with ⟨-, h⟩ | ⟨h1, h2⟩
          · exact congrArg Prod.snd h
          · exact (congrArg Prod.snd h2).trans (congrArg Prod.snd h1)
        have hinj2 : Function.Injective (fun u : BVertex n q => s((c, w₂), (c, u))) := by
          intro u₁ u₂ h; rw [Sym2.eq_iff] at h
          rcases h with ⟨-, h⟩ | ⟨h1, h2⟩
          · exact congrArg Prod.snd h
          · exact (congrArg Prod.snd h2).trans (congrArg Prod.snd h1)
        have hsum_12 :
            (∑ e ∈ E1, edgeCoverPos G.toHypergraph σR (e : Set _) +
              ∑ e ∈ E2, edgeCoverPos G.toHypergraph σR (e : Set _)) +
            (∑ e ∈ E1, edgeCoverPos G.toHypergraph σL (e : Set _) +
              ∑ e ∈ E2, edgeCoverPos G.toHypergraph σL (e : Set _)) + Lfin.card =
            2 * (∑ e ∈ E1, edgeCoverPos G.toHypergraph σ₁ (e : Set _) +
              ∑ e ∈ E2, edgeCoverPos G.toHypergraph σ₁ (e : Set _)) := by
          have hE1_eq : ∀ τ : VertexOrdering G.toHypergraph,
              ∑ e ∈ E1, edgeCoverPos G.toHypergraph τ (e : Set _) =
              ∑ u ∈ Lfin, (min (τ ⟨(c, w₁), trivial⟩).1 (τ ⟨(c, u), trivial⟩).1 + 1) := fun τ => by
            rw [Finset.sum_image (fun _ _ _ _ h => hinj1 h)]
            refine Finset.sum_congr rfl fun u hu => ?_
            have hset : (s((c, w₁), (c, u)) : Set (Fin p × BVertex n q)) = {(c, w₁), (c, u)} := by
              ext z; simp
            rw [hset, edgeCoverPos_toHypergraph_pair G τ (hw1_adj_L u hu)]
          have hE2_eq : ∀ τ : VertexOrdering G.toHypergraph,
              ∑ e ∈ E2, edgeCoverPos G.toHypergraph τ (e : Set _) =
              ∑ u ∈ Lfin, (min (τ ⟨(c, w₂), trivial⟩).1 (τ ⟨(c, u), trivial⟩).1 + 1) := fun τ => by
            rw [Finset.sum_image (fun _ _ _ _ h => hinj2 h)]
            refine Finset.sum_congr rfl fun u hu => ?_
            have hset : (s((c, w₂), (c, u)) : Set (Fin p × BVertex n q)) = {(c, w₂), (c, u)} := by
              ext z; simp
            rw [hset, edgeCoverPos_toHypergraph_pair G τ (hw2_adj_L u hu)]
          rw [hE1_eq σR, hE2_eq σR, hE1_eq σL, hE2_eq σL, hE1_eq σ₁, hE2_eq σ₁]
          rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
            ← Finset.sum_add_distrib, Finset.mul_sum]
          have hcard_sum : Lfin.card = ∑ _u ∈ Lfin, (1 : ℕ) := by simp
          rw [hcard_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun u hu => ?_
          have ⟨hgt, hlt⟩ := hpos₁_L u (Finset.mem_filter.mp hu).2
          have hR_w1 : (σR ⟨(c, w₁), trivial⟩).1 = p₁ := by
            dsimp only [σR, Equiv.trans_apply, rotR, Equiv.coe_fn_mk]
            split_ifs <;> (try simp only) <;> omega
          have hR_w2 : (σR ⟨(c, w₂), trivial⟩).1 = p₁ + 1 := by
            dsimp only [σR, Equiv.trans_apply, rotR, Equiv.coe_fn_mk]
            split_ifs <;> (try simp only); omega
          have hR_u : (σR ⟨(c, u), trivial⟩).1 = (σ₁ ⟨(c, u), trivial⟩).1 + 1 := by
            dsimp only [σR, Equiv.trans_apply, rotR, Equiv.coe_fn_mk]
            split_ifs <;> (try simp only) <;> omega
          have hL_w1 : (σL ⟨(c, w₁), trivial⟩).1 = N - 1 := by
            dsimp only [σL, Equiv.trans_apply, rotL, Equiv.coe_fn_mk]
            split_ifs <;> (try simp only) <;> omega
          have hL_w2 : (σL ⟨(c, w₂), trivial⟩).1 = N - 2 := by
            dsimp only [σL, Equiv.trans_apply, rotL, Equiv.coe_fn_mk]
            split_ifs <;> (try simp only) <;> omega
          have hL_u : (σL ⟨(c, u), trivial⟩).1 = (σ₁ ⟨(c, u), trivial⟩).1 - 1 := by
            dsimp only [σL, Equiv.trans_apply, rotL, Equiv.coe_fn_mk]
            split_ifs <;> (try simp only) <;> omega
          rw [hR_w1, hR_w2, hR_u, hL_w1, hL_w2, hL_u, hpos₁_w2]
          change ((min p₁ ((σ₁ ⟨(c, u), trivial⟩).1 + 1) + 1) +
            (min (p₁ + 1) ((σ₁ ⟨(c, u), trivial⟩).1 + 1) + 1)) +
            ((min (N - 1) ((σ₁ ⟨(c, u), trivial⟩).1 - 1) + 1) +
            (min (N - 2) ((σ₁ ⟨(c, u), trivial⟩).1 - 1) + 1)) + 1 =
            2 * ((min p₁ (σ₁ ⟨(c, u), trivial⟩).1 + 1) +
              (min (N - 1) (σ₁ ⟨(c, u), trivial⟩).1 + 1))
          omega
        have htotal :
            sumCoverCost G.toHypergraph σR + sumCoverCost G.toHypergraph σL + Lfin.card =
            2 * sumCoverCost G.toHypergraph σ := by
          rw [← hσ₁_cost,
            sumCoverCost_toHypergraph_eq_sum_edgeFinset G σR,
            sumCoverCost_toHypergraph_eq_sum_edgeFinset G σL,
            sumCoverCost_toHypergraph_eq_sum_edgeFinset G σ₁, hpart,
            Finset.sum_union hdisj12_other, Finset.sum_union hdisj12,
            Finset.sum_union hdisj12_other, Finset.sum_union hdisj12,
            Finset.sum_union hdisj12_other, Finset.sum_union hdisj12]
          omega
        have hpos_L : 0 < Lfin.card := by
          rw [hLfin_card]
          have := Nat.one_le_pow q n (by omega); omega
        have hoptR := hσ.le σR
        have hoptL := hσ.le σL
        omega
      · left
        push Not at hex_w2
        have hall_before_L : ∀ w : BVertex n q, w.isRightTop →
            ∀ u : BVertex n q, u.isLeft →
            (σ ⟨(c, w), trivial⟩).1 < (σ ⟨(c, u), trivial⟩).1 := by
          intro w hwTop u huL
          obtain ⟨u₀, hu₀L, hle⟩ := hex_w2 w hwTop
          have hwL : ¬ w.isLeft := BVertex.not_isLeft_of_isRightTop hwTop
          by_contra hge; push Not at hge
          have hne_uw : u ≠ w := fun h => hwL (h ▸ huL)
          have hlt : (σ ⟨(c, u), trivial⟩).1 < (σ ⟨(c, w), trivial⟩).1 :=
            lt_of_le_of_ne hge fun heq =>
              hne_uw (congrArg Prod.snd (congrArg Subtype.val (σ.injective (Fin.ext heq))))
          have := hcase2 u₀ w hu₀L hwL (Or.inr ⟨u, huL, hlt⟩)
          omega
        intro w x hwTop hxTop
        by_cases hxL : x.isLeft
        · exact hall_before_L w hwTop x hxL
        · let u₀ : BVertex n q := BVertex.left (fun _ => ⟨0, by omega⟩) 0
          have hu₀L : u₀.isLeft := trivial
          exact lt_trans (hall_before_L w hwTop u₀ hu₀L) (hcase2 u₀ x hu₀L hxL (Or.inl hxTop))

/-- Exact prefix-block structure of any optimal minimum sum vertex cover `σ` of `G_{p, q}`
(`2 ≤ n`, `1 ≤ q`): letting `A` be the set of copies starting with `R_q^c` (`a = |A|`),
1. the first `a * n ^ q` vertices are precisely `{(c, w) | c ∈ A ∧ w.isRightTop}`, each with
   effective coverage `2 * n ^ q`;
2. the next `2 * (p - a) * n ^ q` vertices are precisely `{(c, u) | c ∉ A ∧ u.isLeft}`, each with
   effective coverage `geomSum n q`;
3. therefore `prefixSet G.toHypergraph σ ((2 * p - a) * n ^ q)` equals
   `{ u | (u.1 ∈ A ∧ u.2.isRightTop) ∨ (u.1 ∉ A ∧ u.2.isLeft) }`. -/
theorem disjointCopies_opt_prefix_blocks {n p q : ℕ} (hn : 2 ≤ n) (hq : 1 ≤ q)
    {σ : VertexOrdering (disjointCopies n p q).toHypergraph}
    (hσ : IsMinSumSetCover (disjointCopies n p q).toHypergraph σ) :
    ∃ A : Finset (Fin p),
      let a := A.card
      (∀ i : Fin (disjointCopies n p q).toHypergraph.order,
        i.1 < a * n ^ q → effCov (disjointCopies n p q).toHypergraph σ i = 2 * n ^ q) ∧
      (∀ i : Fin (disjointCopies n p q).toHypergraph.order,
        a * n ^ q ≤ i.1 → i.1 < (2 * p - a) * n ^ q →
        effCov (disjointCopies n p q).toHypergraph σ i = geomSum n q) ∧
      prefixSet (disjointCopies n p q).toHypergraph σ ((2 * p - a) * n ^ q) =
        { u | (u.1 ∈ A ∧ u.2.isRightTop) ∨ (u.1 ∉ A ∧ u.2.isLeft) } := by
  classical
  let G := disjointCopies n p q
  have hV := toHypergraph_finite_vertexSet G
  have hne := toHypergraph_hasNonemptyEdges G
  have hmain := fun c => isMinSumSetCover_disjointCopies_main hn hq hσ c
  change VertexOrdering G.toHypergraph at σ
  change IsMinSumSetCover G.toHypergraph σ at hσ
  have hanti := effCov_antitone_of_isMinSumSetCover hV hne hσ
  have hord : G.toHypergraph.order = p * ((q + 4) * n ^ q) := by
    rw [toHypergraph_order, disjointCopies_card]
  let A : Finset (Fin p) := Finset.univ.filter fun c : Fin p =>
    ∀ w x : BVertex n q, w.isRightTop → ¬ x.isRightTop →
      (σ ⟨(c, w), trivial⟩).1 < (σ ⟨(c, x), trivial⟩).1
  set a := A.card
  have ha_le : a ≤ p := by
    calc a ≤ (Finset.univ : Finset (Fin p)).card := Finset.card_filter_le _ _
      _ = p := Fintype.card_fin p
  have hnotA : ∀ c : Fin p, c ∉ A →
      ∀ u x : BVertex n q, u.isLeft → ¬ x.isLeft →
        (σ ⟨(c, u), trivial⟩).1 < (σ ⟨(c, x), trivial⟩).1 := by
    intro c hc
    have hnot : ¬ (∀ w x : BVertex n q, w.isRightTop → ¬ x.isRightTop →
        (σ ⟨(c, w), trivial⟩).1 < (σ ⟨(c, x), trivial⟩).1) := fun h =>
      hc (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    exact (hmain c).resolve_left hnot
  let B1 : Finset (Fin p × BVertex n q) :=
    Finset.univ.filter (fun u => u.1 ∈ A ∧ u.2.isRightTop)
  let B2 : Finset (Fin p × BVertex n q) :=
    Finset.univ.filter (fun u => u.1 ∉ A ∧ u.2.isLeft)
  have hB1_card : B1.card = a * n ^ q := by
    have hbij : B1 = A ×ˢ (Finset.univ.filter (fun v : BVertex n q => v.isRightTop)) := by
      ext ⟨c, v⟩; simp [B1]
    rw [hbij, Finset.card_product]
    congr 1
    rw [← Set.ncard_coe_finset]
    convert topSet_ncard n q hq
    ext v; simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, mem_topSet_iff]
  have hB2_card : B2.card = 2 * (p - a) * n ^ q := by
    have hbij : B2 =
        (Finset.univ \ A) ×ˢ (Finset.univ.filter (fun v : BVertex n q => v.isLeft)) := by
      ext ⟨c, v⟩; simp [B2]
    rw [hbij, Finset.card_product, Finset.card_sdiff_of_subset (Finset.subset_univ A),
      Finset.card_univ, Fintype.card_fin]
    have hL : (Finset.univ.filter (fun v : BVertex n q => v.isLeft)).card = 2 * n ^ q := by
      rw [← Set.ncard_coe_finset]
      convert leftSet_ncard n q
      ext v; simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
        mem_leftSet_iff]
    rw [hL]
    ring
  have hB12_disj : Disjoint B1 B2 := by
    rw [Finset.disjoint_left]
    intro u h1 h2
    exact (Finset.mem_filter.mp h2).2.1 (Finset.mem_filter.mp h1).2.1
  have hcov_B1 : ∀ u ∈ B1, effCov G.toHypergraph σ (σ ⟨u, trivial⟩) = 2 * n ^ q := by
    rintro ⟨c, w⟩ hw
    have ⟨hcA, hwTop⟩ := (Finset.mem_filter.mp hw).2
    have hA_c := (Finset.mem_filter.mp hcA).2
    rw [effCov_toHypergraph_eq_card_laterNeighbors, Equiv.symm_apply_apply]
    have hall : (G.neighborFinset (c, w)).filter
        (fun x => (σ ⟨(c, w), trivial⟩).1 < (σ ⟨x, trivial⟩).1) = G.neighborFinset (c, w) := by
      rw [Finset.filter_eq_self]
      intro ⟨c', v⟩ hv
      rw [SimpleGraph.mem_neighborFinset] at hv
      dsimp only [G] at hv; rw [disjointCopies_adj_iff] at hv
      rcases hv with ⟨rfl, hadj⟩
      have hvNotTop : ¬ v.isRightTop := by
        intro hvTop
        exact BGraph_not_adj_right_right (BVertex.not_isLeft_of_isRightTop hwTop)
          (BVertex.not_isLeft_of_isRightTop hvTop) hadj
      exact hA_c w v hwTop hvNotTop
    rw [hall]
    change G.degree (c, w) = 2 * n ^ q
    dsimp only [G]; rw [disjointCopies_degree]
    cases w with
    | left _ _ => cases hwTop
    | right0 _ _ => cases hwTop
    | rightPos i y =>
      have hi : i = ⟨q - 1, by omega⟩ := Fin.ext (by
        have : i.1 + 1 = q := hwTop; dsimp; omega)
      rw [hi]
      exact BGraph_degree_top n q hq y
  have hcov_B2 : ∀ u ∈ B2, effCov G.toHypergraph σ (σ ⟨u, trivial⟩) = geomSum n q := by
    rintro ⟨c, u⟩ hu
    have ⟨hcNotA, huL⟩ := (Finset.mem_filter.mp hu).2
    rw [effCov_toHypergraph_eq_card_laterNeighbors, Equiv.symm_apply_apply]
    have hall : (G.neighborFinset (c, u)).filter
        (fun x => (σ ⟨(c, u), trivial⟩).1 < (σ ⟨x, trivial⟩).1) = G.neighborFinset (c, u) := by
      rw [Finset.filter_eq_self]
      intro ⟨c', v⟩ hv
      rw [SimpleGraph.mem_neighborFinset] at hv
      dsimp only [G] at hv; rw [disjointCopies_adj_iff] at hv
      rcases hv with ⟨rfl, hadj⟩
      have hvNotL : ¬ v.isLeft := fun hvL => BGraph_not_adj_of_isLeft huL hvL hadj
      exact hnotA c hcNotA u v huL hvNotL
    rw [hall]
    change G.degree (c, u) = geomSum n q
    dsimp only [G]; rw [disjointCopies_degree]
    cases u with
    | left x b => exact BGraph_degree_left n q x b
    | right0 _ _ => cases huL
    | rightPos _ _ => cases huL
  have hcov_rest_lt : ∀ u : Fin p × BVertex n q, u ∉ B1 → u ∉ B2 →
      effCov G.toHypergraph σ (σ ⟨u, trivial⟩) < geomSum n q := by
    rintro ⟨c, v⟩ h1 h2
    by_cases hcA : c ∈ A
    · have hvNotTop : ¬ v.isRightTop := fun htop =>
        h1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcA, htop⟩)
      have hA_c := (Finset.mem_filter.mp hcA).2
      cases v with
      | left x b =>
        rw [effCov_toHypergraph_eq_card_laterNeighbors, Equiv.symm_apply_apply]
        have hdeg : (G.neighborFinset (c, .left x b)).card = geomSum n q := by
          change G.degree (c, .left x b) = geomSum n q
          dsimp only [G]; rw [disjointCopies_degree, BGraph_degree_left]
        let w₀ : BVertex n q := .rightPos ⟨q - 1, by omega⟩ (fun _ => ⟨0, by omega⟩)
        have hw₀_top : w₀.isRightTop := BVertex.isRightTop_rightPos_top hq _
        have hw₀_adj : G.Adj (c, .left x b) (c, w₀) :=
          disjointCopies_adj_iff.mpr ⟨rfl, BGraph_adj_left_top hq x _ b⟩
        have hw₀_not : (c, w₀) ∉ (G.neighborFinset (c, .left x b)).filter
            (fun y => (σ ⟨(c, .left x b), trivial⟩).1 < (σ ⟨y, trivial⟩).1) := by
          simp only [Finset.mem_filter, not_and, not_lt]
          intro _
          exact le_of_lt (hA_c w₀ (.left x b) hw₀_top id)
        have hlt_card : ((G.neighborFinset (c, .left x b)).filter
            (fun y => (σ ⟨(c, .left x b), trivial⟩).1 < (σ ⟨y, trivial⟩).1)).card <
            (G.neighborFinset (c, .left x b)).card :=
          Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
            ⟨Finset.filter_subset _ _, fun heq => by
              have hmem := (SimpleGraph.mem_neighborFinset G _ _).mpr hw₀_adj
              rw [← heq] at hmem
              exact hw₀_not hmem⟩)
        rw [hdeg] at hlt_card
        exact hlt_card
      | right0 x b =>
        have hle := effCov_le_degree hV hne σ (σ ⟨(c, .right0 x b), trivial⟩)
        rw [Equiv.symm_apply_apply, toHypergraph_degree_eq] at hle
        have hdeg : G.degree (c, .right0 x b) = 1 := by
          dsimp only [G]; rw [disjointCopies_degree, BGraph_degree_right0]
        rw [hdeg] at hle
        have hge := geomSum_ge_add_pow n q hq
        have hpow1 : 2 ≤ n ^ q := by
          calc 2 ≤ n := hn
            _ = n ^ 1 := (pow_one n).symm
            _ ≤ n ^ q := Nat.pow_le_pow_right (by omega) hq
        omega
      | rightPos i y =>
        have hle := effCov_le_degree hV hne σ (σ ⟨(c, .rightPos i y), trivial⟩)
        rw [Equiv.symm_apply_apply, toHypergraph_degree_eq] at hle
        have hdeg : G.degree (c, .rightPos i y) = 2 * n ^ (i.1 + 1) := by
          dsimp only [G]; rw [disjointCopies_degree, BGraph_degree_rightPos]
        rw [hdeg] at hle
        have hilt : i.1 + 1 ≤ q - 1 := by
          have hne' : i.1 + 1 ≠ q := hvNotTop
          have := i.2; omega
        have hpow_le : n ^ (i.1 + 1) ≤ n ^ (q - 1) := Nat.pow_le_pow_right (by omega) hilt
        have hge := geomSum_ge_add_pow n q hq
        have hpow_step : 2 * n ^ (q - 1) ≤ n ^ q := by
          have hq_eq : q = (q - 1) + 1 := by omega
          conv_rhs => rw [hq_eq, pow_succ, mul_comm]
          exact Nat.mul_le_mul_right _ hn
        have hpow_pos : 0 < n ^ (q - 1) := Nat.pow_pos (by omega)
        omega
    · have hvNotL : ¬ v.isLeft := fun hL =>
        h2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcA, hL⟩)
      have hzero : effCov G.toHypergraph σ (σ ⟨(c, v), trivial⟩) = 0 := by
        rw [effCov_toHypergraph_eq_card_laterNeighbors, Equiv.symm_apply_apply,
          Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro ⟨c', u⟩ hu
        rw [SimpleGraph.mem_neighborFinset] at hu
        dsimp only [G] at hu; rw [disjointCopies_adj_iff] at hu
        rcases hu with ⟨rfl, hadj⟩
        have huL : u.isLeft := by
          by_contra hnotL; exact BGraph_not_adj_right_right hvNotL hnotL hadj
        exact not_lt.mpr (le_of_lt (hnotA c hcA u v huL hvNotL))
      rw [hzero]
      exact geomSum_pos n q
  have hgeom_lt : geomSum n q < 2 * n ^ q := geomSum_lt_two_mul_pow n q hn
  have hB1_lt_notB1 : ∀ u ∈ B1, ∀ v ∉ B1, (σ ⟨u, trivial⟩).1 < (σ ⟨v, trivial⟩).1 := by
    intro u hu v hv
    by_contra hge; push Not at hge
    have hle := hanti hge
    rw [hcov_B1 u hu] at hle
    by_cases hv2 : v ∈ B2
    · rw [hcov_B2 v hv2] at hle; omega
    · have := hcov_rest_lt v hv hv2; omega
  have hB12_lt_rest : ∀ u ∈ B1 ∪ B2, ∀ v ∉ B1 ∪ B2, (σ ⟨u, trivial⟩).1 < (σ ⟨v, trivial⟩).1 := by
    intro u hu v hv
    by_contra hge; push Not at hge
    have hle := hanti hge
    have hv1 : v ∉ B1 := fun h => hv (Finset.mem_union_left B2 h)
    have hv2 : v ∉ B2 := fun h => hv (Finset.mem_union_right B1 h)
    have hlt_v := hcov_rest_lt v hv1 hv2
    rcases Finset.mem_union.mp hu with hu1 | hu2
    · rw [hcov_B1 u hu1] at hle; omega
    · rw [hcov_B2 u hu2] at hle; omega
  have hprefix_iff_of_lt : ∀ S : Finset (Fin p × BVertex n q),
      (∀ u ∈ S, ∀ v ∉ S, (σ ⟨u, trivial⟩).1 < (σ ⟨v, trivial⟩).1) →
      ∀ u : Fin p × BVertex n q, u ∈ S ↔ (σ ⟨u, trivial⟩).1 < S.card := by
    intro S hlt
    have himg_eq : S.image (fun x => σ ⟨x, trivial⟩) =
        Finset.univ.filter (fun i : Fin G.toHypergraph.order => i.1 < S.card) := by
      have hcard_S : (S.image (fun x => σ ⟨x, trivial⟩)).card = S.card :=
        Finset.card_image_of_injective _ (fun x y h => congrArg Subtype.val (σ.injective h))
      have hS_le : S.card ≤ G.toHypergraph.order := by
        rw [toHypergraph_order]; exact Finset.card_le_univ S
      have hcard_lt : (Finset.univ.filter (fun i : Fin G.toHypergraph.order => i.1 < S.card)).card =
          S.card := by
        have hbij : Finset.univ.filter (fun i : Fin G.toHypergraph.order => i.1 < S.card) =
            (Finset.range S.card).attach.image
              (fun x => ⟨x.1, lt_of_lt_of_le (Finset.mem_range.mp x.2) hS_le⟩) := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
            Finset.mem_attach, Subtype.exists, Finset.mem_range]
          constructor
          · intro hi; exact ⟨i.1, hi, rfl⟩
          · rintro ⟨x, hx, hxi⟩; have := congrArg Fin.val hxi; dsimp at this; omega
        rw [hbij, Finset.card_image_of_injective]
        · simp
        · intro a b hab; exact Subtype.ext (congrArg Fin.val hab)
      refine Finset.eq_of_subset_of_card_le ?_ (by rw [hcard_S, hcard_lt])
      intro i hi
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      by_contra hge; push Not at hge
      rcases Finset.mem_image.mp hi with ⟨u, huS, rfl⟩
      have hnot_sub : ¬ Finset.univ.filter (fun j : Fin G.toHypergraph.order => j.1 < S.card) ⊆
          S.image (fun x => σ ⟨x, trivial⟩) := by
        intro hsub
        have hlt_sub : Finset.univ.filter (fun j : Fin G.toHypergraph.order => j.1 < S.card) ⊂
            S.image (fun x => σ ⟨x, trivial⟩) :=
          Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq => by
            have := Finset.mem_filter.mp (heq ▸ hi)
            omega⟩
        have := Finset.card_lt_card hlt_sub
        omega
      rw [Finset.not_subset] at hnot_sub
      rcases hnot_sub with ⟨j, hj_lt, hj_not⟩
      have hsub_j : (⟨(σ.symm j : Fin p × BVertex n q), trivial⟩ : ↥V(G.toHypergraph)) =
          σ.symm j := Subtype.ext rfl
      have hv_notS : (σ.symm j : Fin p × BVertex n q) ∉ S := fun hvS =>
        hj_not (Finset.mem_image.mpr ⟨(σ.symm j : Fin p × BVertex n q), hvS, by
          rw [hsub_j, Equiv.apply_symm_apply]⟩)
      have hlt_uv := hlt u huS (σ.symm j : Fin p × BVertex n q) hv_notS
      have hσj : (σ ⟨(σ.symm j : Fin p × BVertex n q), trivial⟩).1 = j.1 := by
        rw [hsub_j, Equiv.apply_symm_apply]
      rw [hσj] at hlt_uv
      have := (Finset.mem_filter.mp hj_lt).2
      omega
    intro u
    have hmem_iff : u ∈ S ↔ σ ⟨u, trivial⟩ ∈ S.image (fun x => σ ⟨x, trivial⟩) := by
      rw [Finset.mem_image]
      exact ⟨fun hu => ⟨u, hu, rfl⟩, fun ⟨x, hx, h⟩ => by
        have hxu : x = u := congrArg Subtype.val (σ.injective h)
        rwa [← hxu]⟩
    rw [hmem_iff, himg_eq, Finset.mem_filter]
    simp
  have hB1_iff := hprefix_iff_of_lt B1 hB1_lt_notB1
  have hB12_iff := hprefix_iff_of_lt (B1 ∪ B2) hB12_lt_rest
  have hB12_card : (B1 ∪ B2).card = (2 * p - a) * n ^ q := by
    rw [Finset.card_union_of_disjoint hB12_disj, hB1_card, hB2_card]
    have hsub : 2 * (p - a) + a = 2 * p - a := by omega
    calc a * n ^ q + 2 * (p - a) * n ^ q = (2 * (p - a) + a) * n ^ q := by ring
      _ = (2 * p - a) * n ^ q := by rw [hsub]
  refine ⟨A, ?_, ?_, ?_⟩
  · intro i hi
    have hsub_i : (⟨(σ.symm i : Fin p × BVertex n q), trivial⟩ : ↥V(G.toHypergraph)) =
        σ.symm i := Subtype.ext rfl
    have huB1 : (σ.symm i : Fin p × BVertex n q) ∈ B1 := by
      rw [hB1_iff, hB1_card, hsub_i, Equiv.apply_symm_apply]
      exact hi
    have hcov := hcov_B1 _ huB1
    rwa [hsub_i, Equiv.apply_symm_apply] at hcov
  · intro i hi1 hi2
    have hsub_i : (⟨(σ.symm i : Fin p × BVertex n q), trivial⟩ : ↥V(G.toHypergraph)) =
        σ.symm i := Subtype.ext rfl
    have huNotB1 : (σ.symm i : Fin p × BVertex n q) ∉ B1 := by
      rw [hB1_iff, hB1_card, hsub_i, Equiv.apply_symm_apply]
      exact not_lt.mpr hi1
    have huB12 : (σ.symm i : Fin p × BVertex n q) ∈ B1 ∪ B2 := by
      rw [hB12_iff, hB12_card, hsub_i, Equiv.apply_symm_apply]
      exact hi2
    have huB2 : (σ.symm i : Fin p × BVertex n q) ∈ B2 :=
      (Finset.mem_union.mp huB12).resolve_left huNotB1
    have hcov := hcov_B2 _ huB2
    rwa [hsub_i, Equiv.apply_symm_apply] at hcov
  · ext u
    change u ∈ prefixSet G.toHypergraph σ ((2 * p - a) * n ^ q) ↔ _
    rw [← hB12_card]
    have hpref : u ∈ prefixSet G.toHypergraph σ (B1 ∪ B2).card ↔
        (σ ⟨u, trivial⟩).1 < (B1 ∪ B2).card :=
      mem_prefixSet_iff (H := G.toHypergraph) (σ := σ) (k := (B1 ∪ B2).card) (v := ⟨u, trivial⟩)
    rw [hpref, ← hB12_iff u]
    simp [B1, B2]

end DisjointCopiesStructure

end Papers.arxiv_2605_21920
