module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qingcheng Zeng, Yumei Xue, Cheng Zeng,
   Dehui Wang, "Secure Domination in Odd-order Sierpinski Graphs", arXiv:2610.28222 (v1),
   https://arxiv.org/abs/2610.28222. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_28222.LocalInequalities
public import PaperLib.Combinatorics.GraphFactor.TwoFactorDecomposition

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Ring
import Papers.arxiv_2610_28222.SierpinskiCodes

/-!
# Secure Domination Number of $S_k^n$ for $k \equiv 1 \pmod 4$

This module formalizes Section 4.1 (`\label{lem:petersen}` and `\label{thm:k1}`) of
`Sierpinski_graph_odd_k.tex` (`arXiv:2610.28222v1`), showing that
for $k \equiv 1 \pmod 4$ with $k \ge 5$ and $n \ge 3$,
$\gamma_s(S_k^n) = (k^n + 1) / 2$.

## Main declarations

- `lem_petersen`: Petersen's $2$-factorization theorem for finite loopless $(2d)$-regular
  multigraphs (recalled from `Graph.exists_isTwoFactorization_of_isRegularOfDegree_two_mul`).
- `thm_k1`: exact formula `(sierpinskiGraph k n).secureDominationNumber = (k ^ n + 1) / 2` for
  `k % 4 = 1`, `5 ≤ k`, and `3 ≤ n`.

## Source correspondence

`Sierpinski_graph_odd_k.tex` (`arXiv:2610.28222v1`, Section 4.1):
- `\label{lem:petersen}`: `lem_petersen`.
- `\label{thm:k1}`: `thm_k1`.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2610_28222

/-! ### 1. Generic Clique-Bridging Construction and Factor Extraction -/

private theorem not_isExtremeVertex_bridgeEndpoint {k m : ℕ} {u v : Fin m → Fin k}
    (huv : (sierpinskiGraph k m).Adj u v) :
    ¬ IsExtremeVertex k (m + 1) (bridgeEndpoint huv) := by
  refine (not_isExtremeVertex_iff_exists_adj_not_mem_terminalClique _).mpr
    ⟨bridgeEndpoint huv.symm, ?_, bridgeEndpoint_adj_swap huv⟩
  rw [init_bridgeEndpoint, mem_terminalClique_iff, init_bridgeEndpoint]
  exact huv.ne'

private theorem outNeighbor_bridgeEndpoint {k m : ℕ} {u v : Fin m → Fin k}
    (huv : (sierpinskiGraph k m).Adj u v) :
    outNeighbor (not_isExtremeVertex_bridgeEndpoint huv) = bridgeEndpoint huv.symm := by
  refine (eq_outNeighbor_of_adj (not_isExtremeVertex_bridgeEndpoint huv) ?_
    (bridgeEndpoint_adj_swap huv)).symm
  rw [init_bridgeEndpoint, mem_terminalClique_iff, init_bridgeEndpoint]
  exact huv.ne'

private noncomputable def bridgeSetOfFinset {k m : ℕ} (u : Fin m → Fin k)
    (T : Finset (Fin m → Fin k)) (hT : ∀ v ∈ T, (sierpinskiGraph k m).Adj u v) :
    Finset (Fin (m + 1) → Fin k) :=
  T.attach.image fun v ↦ bridgeEndpoint (hT v.1 v.2)

private theorem mem_bridgeSetOfFinset {k m : ℕ} {u : Fin m → Fin k}
    {T : Finset (Fin m → Fin k)} {hT : ∀ v ∈ T, (sierpinskiGraph k m).Adj u v}
    {x : Fin (m + 1) → Fin k} :
    x ∈ bridgeSetOfFinset u T hT ↔
      ∃ (v : Fin m → Fin k) (hv : v ∈ T), x = bridgeEndpoint (hT v hv) := by
  simp only [bridgeSetOfFinset, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
  exact ⟨fun ⟨v, hv, h⟩ ↦ ⟨v, hv, h.symm⟩, fun ⟨v, hv, h⟩ ↦ ⟨v, hv, h.symm⟩⟩

private theorem bridgeSetOfFinset_subset_terminalClique {k m : ℕ} {u : Fin m → Fin k}
    {T : Finset (Fin m → Fin k)} {hT : ∀ v ∈ T, (sierpinskiGraph k m).Adj u v} :
    bridgeSetOfFinset u T hT ⊆ terminalClique k m u := by
  intro x hx
  obtain ⟨v, hv, rfl⟩ := mem_bridgeSetOfFinset.mp hx
  exact bridgeEndpoint_mem (hT v hv)

private theorem card_bridgeSetOfFinset {k m : ℕ} {u : Fin m → Fin k}
    {T : Finset (Fin m → Fin k)} {hT : ∀ v ∈ T, (sierpinskiGraph k m).Adj u v} :
    (bridgeSetOfFinset u T hT).card = T.card := by
  rw [bridgeSetOfFinset, Finset.card_image_of_injective, Finset.card_attach]
  intro v₁ v₂ heq
  exact Subtype.ext (bridgeEndpoint_inj_right (hT v₁.1 v₁.2) (hT v₂.1 v₂.2) heq)

private theorem disjoint_bridgeSetOfFinset {k m : ℕ} {u : Fin m → Fin k}
    {T₁ T₂ : Finset (Fin m → Fin k)}
    {hT₁ : ∀ v ∈ T₁, (sierpinskiGraph k m).Adj u v}
    {hT₂ : ∀ v ∈ T₂, (sierpinskiGraph k m).Adj u v}
    (hdisj : Disjoint T₁ T₂) :
    Disjoint (bridgeSetOfFinset u T₁ hT₁) (bridgeSetOfFinset u T₂ hT₂) := by
  rw [Finset.disjoint_left]
  intro x hx₁ hx₂
  obtain ⟨v₁, hv₁, rfl⟩ := mem_bridgeSetOfFinset.mp hx₁
  obtain ⟨v₂, hv₂, heq⟩ := mem_bridgeSetOfFinset.mp hx₂
  have hveq : v₁ = v₂ := bridgeEndpoint_inj_right (hT₁ v₁ hv₁) (hT₂ v₂ hv₂) heq
  exact Finset.disjoint_left.mp hdisj hv₁ (hveq ▸ hv₂)

private theorem extremeSnoc_spec {k m : ℕ} (hm : 1 ≤ m) {u : Fin m → Fin k}
    (hu : IsExtremeVertex k m u) :
    Fin.snoc u (u ⟨0, by omega⟩) ∈ terminalClique k m u ∧
      IsExtremeVertex k (m + 1) (Fin.snoc u (u ⟨0, by omega⟩)) := by
  refine ⟨snoc_mem_terminalClique k m u _, ?_⟩
  obtain ⟨t, rfl⟩ := (isExtremeVertex_iff k m u).mp hu
  simp only [extremeVertex_apply]
  rw [← extremeVertex_succ_eq_snoc]
  exact isExtremeVertex_extremeVertex k (m + 1) t

private theorem cliqueConstruct_spec {k m r : ℕ} (hk : k = 2 * r + 1)
    (E : Finset (Fin m → Fin k))
    (hind : (sierpinskiGraph k m).IsIndepSet (E : Set (Fin m → Fin k)))
    (hnoext : ∀ u ∈ E, ¬ IsExtremeVertex k m u)
    (F : SimpleGraph {u // u ∉ E}) [DecidableRel F.Adj]
    (hFJ : ∀ {u' v' : {u // u ∉ E}}, F.Adj u' v' → (sierpinskiGraph k m).Adj u'.1 v'.1)
    (extra : {u // u ∉ E} → Finset (Fin (m + 1) → Fin k))
    (hextra_mem : ∀ u', extra u' ⊆ terminalClique k m u'.1)
    (hextra_disj1 : ∀ u', ∀ x ∈ extra u', ∀ v ∈ E,
      ∀ huv : (sierpinskiGraph k m).Adj u'.1 v, x ≠ bridgeEndpoint huv)
    (hextra_disj2 : ∀ u', ∀ x ∈ extra u', ∀ v' : {u // u ∉ E}, F.Adj u' v' →
      ∀ huv : (sierpinskiGraph k m).Adj u'.1 v'.1, x ≠ bridgeEndpoint huv)
    (hcount : ∀ u' : {u // u ∉ E},
      r + 1 ≤ ((sierpinskiGraph k m).neighborFinset u'.1 ∩ E).card + F.degree u' +
        (extra u').card)
    (hcap : ∀ u' : {u // u ∉ E},
      (2 * r + 1) + ((sierpinskiGraph k m).neighborFinset u'.1 ∩ E).card +
        ((extra u').filter fun x ↦ ¬ IsExtremeVertex k (m + 1) x).card ≤
          2 * (((sierpinskiGraph k m).neighborFinset u'.1 ∩ E).card + F.degree u' +
            (extra u').card)) :
    ∃ D : Finset (Fin (m + 1) → Fin k),
      (sierpinskiGraph k (m + 1)).IsSecureDominatingSet (D : Set (Fin (m + 1) → Fin k)) ∧
      D.card = ∑ u' : {u // u ∉ E},
        (((sierpinskiGraph k m).neighborFinset u'.1 ∩ E).card +
          F.degree u' + (extra u').card) := by
  let T₁ : (Fin m → Fin k) → Finset (Fin m → Fin k) := fun u ↦
    (sierpinskiGraph k m).neighborFinset u ∩ E
  have hT₁ : ∀ u, ∀ v ∈ T₁ u, (sierpinskiGraph k m).Adj u v := fun u v hv ↦
    (SimpleGraph.mem_neighborFinset (sierpinskiGraph k m) u v).mp (Finset.mem_inter.mp hv).1
  let T₂ : {u // u ∉ E} → Finset (Fin m → Fin k) := fun u' ↦
    (F.neighborFinset u').image Subtype.val
  have hT₂ : ∀ u', ∀ v ∈ T₂ u', (sierpinskiGraph k m).Adj u'.1 v := by
    intro u' v hv
    obtain ⟨v', hv', rfl⟩ := Finset.mem_image.mp hv
    exact hFJ ((SimpleGraph.mem_neighborFinset F u' v').mp hv')
  let B₁ : {u // u ∉ E} → Finset (Fin (m + 1) → Fin k) := fun u' ↦
    bridgeSetOfFinset u'.1 (T₁ u'.1) (hT₁ u'.1)
  let B₂ : {u // u ∉ E} → Finset (Fin (m + 1) → Fin k) := fun u' ↦
    bridgeSetOfFinset u'.1 (T₂ u') (hT₂ u')
  let S : {u // u ∉ E} → Finset (Fin (m + 1) → Fin k) := fun u' ↦
    B₁ u' ∪ B₂ u' ∪ extra u'
  let D : Finset (Fin (m + 1) → Fin k) := Finset.univ.biUnion S
  have hS_sub : ∀ u', S u' ⊆ terminalClique k m u'.1 := by
    intro u' x hx
    rcases Finset.mem_union.mp hx with hx12 | hx3
    · rcases Finset.mem_union.mp hx12 with hx1 | hx2
      · exact bridgeSetOfFinset_subset_terminalClique hx1
      · exact bridgeSetOfFinset_subset_terminalClique hx2
    · exact hextra_mem u' hx3
  have hS_disj_pairs :
      ((Finset.univ : Finset {u // u ∉ E}) : Set {u // u ∉ E}).PairwiseDisjoint S := by
    intro u' _ v' _ huv
    refine (terminalClique_disjoint ?_).mono (hS_sub u') (hS_sub v')
    intro heq
    exact huv (Subtype.ext heq)
  have hD_inter : ∀ u' : {u // u ∉ E}, D ∩ terminalClique k m u'.1 = S u' := by
    intro u'
    ext x
    rw [Finset.mem_inter, Finset.mem_biUnion]
    constructor
    · rintro ⟨⟨v', -, hxv'⟩, hxu'⟩
      have hinit := ((mem_terminalClique_iff k m v'.1 x).mp (hS_sub v' hxv')).symm.trans
        ((mem_terminalClique_iff k m u'.1 x).mp hxu')
      obtain rfl : v' = u' := Subtype.ext hinit
      exact hxv'
    · intro hx
      exact ⟨⟨u', Finset.mem_univ u', hx⟩, hS_sub u' hx⟩
  have hD_inter_E : ∀ u ∈ E, D ∩ terminalClique k m u = ∅ := by
    intro u hu
    rw [Finset.eq_empty_iff_forall_notMem]
    intro x hx
    rw [Finset.mem_inter, Finset.mem_biUnion] at hx
    obtain ⟨⟨v', -, hxv'⟩, hxu⟩ := hx
    have heq : v'.1 = u :=
      ((mem_terminalClique_iff k m v'.1 x).mp (hS_sub v' hxv')).symm.trans
        ((mem_terminalClique_iff k m u x).mp hxu)
    exact v'.2 (heq ▸ hu)
  have hB_disj12 : ∀ u', Disjoint (B₁ u') (B₂ u') := by
    intro u'
    refine disjoint_bridgeSetOfFinset ?_
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    obtain ⟨v', -, rfl⟩ := Finset.mem_image.mp hv₂
    exact v'.2 (Finset.mem_inter.mp hv₁).2
  have hB_disj13 : ∀ u', Disjoint (B₁ u') (extra u') := by
    intro u'
    rw [Finset.disjoint_left]
    intro x hx₁ hx₃
    obtain ⟨v, hv, rfl⟩ := mem_bridgeSetOfFinset.mp hx₁
    exact hextra_disj1 u' _ hx₃ v (Finset.mem_inter.mp hv).2 (hT₁ u'.1 v hv) rfl
  have hB_disj23 : ∀ u', Disjoint (B₂ u') (extra u') := by
    intro u'
    rw [Finset.disjoint_left]
    intro x hx₂ hx₃
    obtain ⟨v, hv, rfl⟩ := mem_bridgeSetOfFinset.mp hx₂
    obtain ⟨v', hv', rfl⟩ := Finset.mem_image.mp hv
    have hadj : F.Adj u' v' := (SimpleGraph.mem_neighborFinset F u' v').mp hv'
    exact hextra_disj2 u' _ hx₃ v' hadj (hT₂ u' v'.1 hv) rfl
  have hS_card : ∀ u',
      (S u').card = ((sierpinskiGraph k m).neighborFinset u'.1 ∩ E).card +
        F.degree u' + (extra u').card := by
    intro u'
    have hdisj123 : Disjoint (B₁ u' ∪ B₂ u') (extra u') :=
      Finset.disjoint_union_left.mpr ⟨hB_disj13 u', hB_disj23 u'⟩
    rw [Finset.card_union_of_disjoint hdisj123, Finset.card_union_of_disjoint (hB_disj12 u')]
    have hc1 : (B₁ u').card = ((sierpinskiGraph k m).neighborFinset u'.1 ∩ E).card :=
      card_bridgeSetOfFinset
    have hc2 : (B₂ u').card = F.degree u' := by
      rw [card_bridgeSetOfFinset, Finset.card_image_of_injective _ Subtype.val_injective,
        SimpleGraph.card_neighborFinset_eq_degree]
    rw [hc1, hc2]
  have hfree : freeCliques k m D = E := by
    ext u
    rw [mem_freeCliques, cliqueCount_def]
    by_cases hu : u ∈ E
    · simp [hD_inter_E u hu, hu]
    · let u' : {u // u ∉ E} := ⟨u, hu⟩
      have hcnt := hcount u'
      have hcard : (D ∩ terminalClique k m u).card =
          ((sierpinskiGraph k m).neighborFinset u'.1 ∩ E).card + F.degree u' +
            (extra u').card := by
        have h1 : D ∩ terminalClique k m u = S u' := hD_inter u'
        rw [h1, hS_card u']
      have hpos : (D ∩ terminalClique k m u).card ≠ 0 := by omega
      simp [hpos, hu]
  have hdom : (sierpinskiGraph k (m + 1)).IsDominatingSet (D : Set (Fin (m + 1) → Fin k)) := by
    rw [SimpleGraph.isDominatingSet_iff]
    intro w hwD
    by_cases hu : Fin.init w ∈ E
    · have hnw : ¬ IsExtremeVertex k (m + 1) w := fun hwe ↦
        hnoext (Fin.init w) hu (isExtremeVertex_init_of_isExtremeVertex hwe)
      let x := outNeighbor hnw
      have hwx : (sierpinskiGraph k (m + 1)).Adj w x := adj_outNeighbor hnw
      have huv : (sierpinskiGraph k m).Adj (Fin.init w) (Fin.init x) :=
        init_adj_init_outNeighbor hnw
      have hv_not : Fin.init x ∉ E := fun hvE ↦
        hind (Finset.mem_coe.mpr hu) (Finset.mem_coe.mpr hvE) huv.ne huv
      let v' : {u // u ∉ E} := ⟨Fin.init x, hv_not⟩
      have hx_br : x = bridgeEndpoint huv.symm :=
        eq_bridgeEndpoint_right_of_adj huv (by simp) (by simp) hwx
      have hu_mem : Fin.init w ∈ T₁ v'.1 := Finset.mem_inter.mpr
        ⟨(SimpleGraph.mem_neighborFinset (sierpinskiGraph k m) v'.1 (Fin.init w)).mpr
          huv.symm, hu⟩
      have hx_in_B₁ : x ∈ B₁ v' := mem_bridgeSetOfFinset.mpr ⟨Fin.init w, hu_mem, hx_br⟩
      have hxD : x ∈ D := Finset.mem_biUnion.mpr ⟨v', Finset.mem_univ v',
        Finset.mem_union_left _ (Finset.mem_union_left _ hx_in_B₁)⟩
      exact ⟨x, Finset.mem_coe.mpr hxD, hwx⟩
    · let u' : {u // u ∉ E} := ⟨Fin.init w, hu⟩
      have hne : (D ∩ terminalClique k m u'.1).Nonempty := by
        rw [← Finset.card_pos, hD_inter u', hS_card u']
        have := hcount u'
        omega
      obtain ⟨x, hx⟩ := hne
      obtain ⟨hxD, hxQ⟩ := Finset.mem_inter.mp hx
      have hne_wx : w ≠ x := fun heq ↦ hwD (heq ▸ hxD)
      exact ⟨x, Finset.mem_coe.mpr hxD,
        terminalClique_isClique k m u'.1 (by simp [u']) hxQ hne_wx⟩
  have hhigh : ∀ u ∉ freeCliques k m D,
      r + 1 ≤ cliqueCount k m D u ∧ 0 ≤ cliqueCapacity k m D u := by
    intro u hu_free
    rw [hfree] at hu_free
    let u' : {u // u ∉ E} := ⟨u, hu_free⟩
    have hcc : cliqueCount k m D u =
        ((sierpinskiGraph k m).neighborFinset u'.1 ∩ E).card + F.degree u' +
          (extra u').card := by
      rw [cliqueCount_def]
      have h1 : D ∩ terminalClique k m u = S u' := hD_inter u'
      rw [h1, hS_card u']
    have hout_sub : outUnselectedSet k m D u ⊆
        B₁ u' ∪ (extra u').filter fun x ↦ ¬ IsExtremeVertex k (m + 1) x := by
      intro x hx
      obtain ⟨hxD, hxQ, hx_ne, houtD⟩ := (mem_outUnselectedSet k m D u x).mp hx
      have hxS : x ∈ S u' := by
        have hxQ' : x ∈ terminalClique k m u'.1 := hxQ
        rw [← hD_inter u']
        exact Finset.mem_inter.mpr ⟨hxD, hxQ'⟩
      rcases Finset.mem_union.mp hxS with hx12 | hx3
      · rcases Finset.mem_union.mp hx12 with hx1 | hx2
        · exact Finset.mem_union_left _ hx1
        · exfalso
          obtain ⟨v, hv, rfl⟩ := mem_bridgeSetOfFinset.mp hx2
          obtain ⟨v', hv', rfl⟩ := Finset.mem_image.mp hv
          have hadjF : F.Adj u' v' := (SimpleGraph.mem_neighborFinset F u' v').mp hv'
          have hadjH := hT₂ u' v'.1 hv
          have hout_eq : outNeighbor hx_ne = bridgeEndpoint hadjH.symm :=
            outNeighbor_bridgeEndpoint hadjH
          have hu_mem : u'.1 ∈ T₂ v' := Finset.mem_image.mpr
            ⟨u', (SimpleGraph.mem_neighborFinset F v' u').mpr hadjF.symm, rfl⟩
          have hout_B₂ : outNeighbor hx_ne ∈ B₂ v' := by
            rw [hout_eq]
            exact mem_bridgeSetOfFinset.mpr ⟨u'.1, hu_mem, rfl⟩
          have hout_in_D : outNeighbor hx_ne ∈ D :=
            Finset.mem_biUnion.mpr ⟨v', Finset.mem_univ v',
              Finset.mem_union_left _ (Finset.mem_union_right _ hout_B₂)⟩
          exact houtD hout_in_D
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx3, hx_ne⟩)
    have hout_le : outUnselectedCount k m D u ≤
        ((sierpinskiGraph k m).neighborFinset u'.1 ∩ E).card +
          ((extra u').filter fun x ↦ ¬ IsExtremeVertex k (m + 1) x).card := by
      rw [outUnselectedCount_def]
      refine (Finset.card_le_card hout_sub).trans (Finset.card_union_le _ _ |>.trans ?_)
      rw [card_bridgeSetOfFinset]
    have hcnt_u := hcount u'
    have hcap_u := hcap u'
    refine ⟨by omega, ?_⟩
    rw [cliqueCapacity_def, hcc]
    omega
  refine ⟨D, prop_suff_high hk hdom hhigh, ?_⟩
  rw [Finset.card_biUnion hS_disj_pairs]
  exact Finset.sum_congr rfl fun u' _ ↦ hS_card u'

/-- **Lemma 10** (`\label{lem:petersen}` in `Sierpinski_graph_odd_k.tex`, Petersen's Theorem):
Every finite loopless $(2d)$-regular multigraph admits a decomposition into $d$ pairwise
edge-disjoint $2$-factors. -/
theorem lem_petersen {α β : Type*} {G : Graph α β} {d : ℕ} [Finite G.vertexSet]
    (hloop : G.Loopless) (hd : G.IsRegularOfDegree (2 * d)) :
    ∃ F : Fin d → Graph α β, G.IsTwoFactorization F :=
  G.exists_isTwoFactorization_of_isRegularOfDegree_two_mul hloop hd

private theorem exists_restrict_isRegularOfDegree {α β : Type*} {G : Graph α β} {r : ℕ}
    [Finite G.vertexSet] (hloop : G.Loopless) (hr : Even r)
    (hreg : G.IsRegularOfDegree (2 * r)) :
    ∃ F : Graph α β, F ≤ G ∧ F.vertexSet = G.vertexSet ∧ F.IsRegularOfDegree r := by
  obtain ⟨F_arr, hF_fac⟩ := lem_petersen hloop hreg
  let s : Finset (Fin r) := Finset.univ.filter fun i : Fin r ↦ i.1 < r / 2
  have hscard : s.card = r / 2 := by
    have hs : s = Finset.univ.map ⟨Fin.castLE (Nat.div_le_self r 2),
        Fin.castLE_injective _⟩ := by
      ext i
      simp only [s, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Function.Embedding.coeFn_mk, Fin.ext_iff, Fin.val_castLE]
      exact ⟨fun h ↦ ⟨⟨i.1, h⟩, rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.2⟩
    rw [hs, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have h2s : 2 * s.card = r := by
    rw [hscard]
    obtain ⟨t, rfl⟩ := hr
    omega
  refine ⟨G.restrict (⋃ i ∈ s, (F_arr i).edgeSet), Graph.restrict_le, rfl, ?_⟩
  have hreg' := hF_fac.isRegularOfDegree_restrict_biUnion s
  rwa [h2s] at hreg'

/-! ### 2. Case 1: Even $m = n - 1$ -/

private theorem thm_k1_even {k m r : ℕ} (hm : 2 ≤ m) (heven : Even m) (hr : Even r) (hr2 : 2 ≤ r)
    (hk : k = 2 * r + 1) :
    ∃ D : Finset (Fin (m + 1) → Fin k),
      (sierpinskiGraph k (m + 1)).IsSecureDominatingSet (D : Set (Fin (m + 1) → Fin k)) ∧
      D.card = (k ^ (m + 1) + 1) / 2 := by
  have : NeZero k := ⟨by omega⟩
  have : NeZero m := ⟨by omega⟩
  have hm1 : 1 ≤ m := by omega
  let H := sierpinskiGraph k m
  let a := extremeVertex k m (0 : Fin k)
  let E := evenAlmostCode k m (0 : Fin k)
  have hE_code : IsOneCode H (E : Set (Fin m → Fin k)) := evenAlmostCode_isOneCode hm1 heven 0
  have hE_ind : H.IsIndepSet (E : Set (Fin m → Fin k)) := hE_code.isIndepSet
  have hE_noext : ∀ u ∈ E, ¬ IsExtremeVertex k m u := fun u hu ↦
    not_isExtremeVertex_of_mem_evenAlmostCode hm1 heven 0 hu
  have hE_cov : E.biUnion H.closedNeighborFinset = Finset.univ.erase a :=
    biUnion_closedNeighborFinset_evenAlmostCode hm1 heven 0
  have heCount_a : (H.neighborFinset a ∩ E).card = 0 := by
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro v hv
    rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hv
    have ha_cov : a ∈ E.biUnion H.closedNeighborFinset :=
      Finset.mem_biUnion.mpr ⟨v, hv.2, (H.mem_closedNeighborFinset v a).mpr (Or.inr hv.1.symm)⟩
    rw [hE_cov, Finset.mem_erase] at ha_cov
    exact ha_cov.1 rfl
  have heCount_ne : ∀ u ∉ E, u ≠ a → (H.neighborFinset u ∩ E).card = 1 := by
    intro u huE hua
    have hu_mem : u ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hua, Finset.mem_univ u⟩
    obtain ⟨c, ⟨hcE, huc⟩, huniq⟩ := existsUnique_closedNeighborFinset_of_isOneCode_biUnion
      (sierpinskiGraph_connected k m) hE_code hE_cov hu_mem
    have hcu : c ≠ u := fun heq ↦ huE (heq ▸ hcE)
    have hadj : H.Adj u c := by
      rcases (H.mem_closedNeighborFinset c u).mp huc with rfl | hac
      · exact absurd rfl hcu
      · exact hac.symm
    have heq : H.neighborFinset u ∩ E = {c} := by
      ext v
      rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
      refine ⟨fun ⟨huv, hvE⟩ ↦
        huniq v ⟨hvE, (H.mem_closedNeighborFinset v u).mpr (Or.inr huv.symm)⟩,
        fun hvc ↦ hvc ▸ ⟨hadj, hcE⟩⟩
    rw [heq, Finset.card_singleton]
  let V_J := {u : Fin m → Fin k // u ∉ E}
  let J_simple : SimpleGraph V_J := H.comap Subtype.val
  have hJ_deg : ∀ u' : V_J,
      J_simple.degree u' =
        if IsExtremeVertex k m u'.1 ∧ u'.1 ≠ a then 2 * r - 1 else 2 * r := by
    intro u'
    have himg : (J_simple.neighborFinset u').image Subtype.val = H.neighborFinset u'.1 \ E := by
      ext v
      simp only [Finset.mem_image, SimpleGraph.mem_neighborFinset, Finset.mem_sdiff,
        J_simple, SimpleGraph.comap_adj]
      exact ⟨fun ⟨w, hwu, hweq⟩ ↦ hweq ▸ ⟨hwu, w.2⟩, fun ⟨huv, hvE⟩ ↦ ⟨⟨v, hvE⟩, huv, rfl⟩⟩
    have hdeg_sum : J_simple.degree u' + (H.neighborFinset u'.1 ∩ E).card = H.degree u'.1 := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree,
        ← Finset.card_image_of_injective _ Subtype.val_injective, himg,
        Finset.card_sdiff_add_card_inter, SimpleGraph.card_neighborFinset_eq_degree]
    split_ifs with hcond
    · have hHd : H.degree u'.1 = k - 1 := degree_of_isExtremeVertex hm1 hcond.1
      have hec : (H.neighborFinset u'.1 ∩ E).card = 1 := heCount_ne u'.1 u'.2 hcond.2
      omega
    · by_cases hua : u'.1 = a
      · have hHd : H.degree u'.1 = k - 1 :=
          degree_of_isExtremeVertex hm1 (hua ▸ isExtremeVertex_extremeVertex k m 0)
        have hec : (H.neighborFinset u'.1 ∩ E).card = 0 := hua ▸ heCount_a
        omega
      · have hne : ¬ IsExtremeVertex k m u'.1 := fun hex ↦ hcond ⟨hex, hua⟩
        have hHd : H.degree u'.1 = k := degree_of_not_isExtremeVertex hm1 hne
        have hec : (H.neighborFinset u'.1 ∩ E).card = 1 := heCount_ne u'.1 u'.2 hua
        omega
  classical
  let JPlus_simple : SimpleGraph (Option V_J) :=
    { Adj := fun x y ↦ match x, y with
        | some u, some v => H.Adj u.1 v.1
        | none, some u => IsExtremeVertex k m u.1 ∧ u.1 ≠ a
        | some u, none => IsExtremeVertex k m u.1 ∧ u.1 ≠ a
        | none, none => False
      symm := ⟨by rintro (_ | u) (_ | v) h <;> simp_all [H.adj_comm]⟩
      loopless := ⟨by
        rintro (_ | u) h
        · exact h
        · exact h.ne rfl⟩ }
  have hJPlus_simple_reg : JPlus_simple.IsRegularOfDegree (2 * r) := by
    intro x
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    rcases x with _ | u'
    · have himg : JPlus_simple.neighborFinset none =
          (Finset.univ.erase (0 : Fin k)).image fun t ↦
            some ⟨extremeVertex k m t,
              fun htE ↦ hE_noext _ htE (isExtremeVertex_extremeVertex k m t)⟩ := by
        ext y
        simp only [SimpleGraph.mem_neighborFinset, Finset.mem_image, Finset.mem_erase,
          Finset.mem_univ, and_true]
        constructor
        · intro hy
          rcases y with _ | v'
          · exact False.elim hy
          · obtain ⟨t, ht⟩ := (isExtremeVertex_iff k m v'.1).mp hy.1
            have ht0 : t ≠ 0 := fun h0 ↦ hy.2 (ht.trans (by rw [h0]))
            exact ⟨t, ht0, congrArg some (Subtype.ext ht.symm)⟩
        · rintro ⟨t, ht0, rfl⟩
          refine ⟨isExtremeVertex_extremeVertex k m t, fun heq ↦ ht0 ?_⟩
          exact (extremeVertex_inj_iff k m t 0).mp heq
      have hinj : Function.Injective (fun t : Fin k ↦
          (some ⟨extremeVertex k m t,
            fun htE ↦ hE_noext _ htE (isExtremeVertex_extremeVertex k m t)⟩ : Option V_J)) := by
        intro t₁ t₂ heq
        exact extremeVertex_injective k m (congrArg Subtype.val (Option.some_injective _ heq))
      rw [himg, Finset.card_image_of_injective _ hinj,
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      omega
    · by_cases hcond : IsExtremeVertex k m u'.1 ∧ u'.1 ≠ a
      · have heq : JPlus_simple.neighborFinset (some u') =
            insert none ((J_simple.neighborFinset u').image some) := by
          ext y
          simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_image]
          rcases y with _ | v'
          · exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ hcond⟩
          · refine ⟨fun h ↦ Or.inr ⟨v', h, rfl⟩, ?_⟩
            rintro (h | ⟨w, hw, heqw⟩)
            · cases h
            · obtain rfl := Option.some_injective _ heqw
              exact hw
        have hnot : none ∉ (J_simple.neighborFinset u').image some := by
          simp
        rw [heq, Finset.card_insert_of_notMem hnot,
          Finset.card_image_of_injective _ (Option.some_injective _),
          SimpleGraph.card_neighborFinset_eq_degree, hJ_deg u']
        split_ifs
        omega
      · have heq : JPlus_simple.neighborFinset (some u') =
            (J_simple.neighborFinset u').image some := by
          ext y
          simp only [SimpleGraph.mem_neighborFinset, Finset.mem_image]
          rcases y with _ | v'
          · exact ⟨fun h ↦ absurd h hcond, by rintro ⟨_, _, h⟩; cases h⟩
          · exact ⟨fun h ↦ ⟨v', h, rfl⟩, fun ⟨w, hw, heqw⟩ ↦ (Option.some_injective _ heqw) ▸ hw⟩
        rw [heq, Finset.card_image_of_injective _ (Option.some_injective _),
          SimpleGraph.card_neighborFinset_eq_degree, hJ_deg u']
        split_ifs
        rfl
  let JPlus := Graph.ofSimpleGraph JPlus_simple
  have hJPlus_reg : JPlus.IsRegularOfDegree (2 * r) :=
    Graph.isRegularOfDegree_ofSimpleGraph_iff.mpr hJPlus_simple_reg
  obtain ⟨FPlus, hFPlus_le, hFPlus_V, hFPlus_reg⟩ :=
    exists_restrict_isRegularOfDegree (G := JPlus) inferInstance hr hJPlus_reg
  have hFPlus_loop : FPlus.Loopless := Graph.Loopless.anti hFPlus_le
  let F : SimpleGraph V_J :=
    { Adj := fun u' v' ↦ FPlus.Adj (some u') (some v')
      symm := ⟨fun _ _ h ↦ h.symm⟩
      loopless := ⟨fun u' h ↦ Graph.not_adj_self FPlus (some u') h⟩ }
  have hFJ : ∀ {u' v' : V_J}, F.Adj u' v' → H.Adj u'.1 v'.1 := by
    intro u' v' huv
    have hJ : JPlus.Adj (some u') (some v') := huv.mono hFPlus_le
    exact (Graph.ofSimpleGraph_adj_iff (some u') (some v')).mp hJ
  have hF_deg : ∀ u' : V_J,
      F.degree u' + (if FPlus.Adj (some u') none then 1 else 0) = r := by
    intro u'
    let S₁ : Finset (Sym2 (Option V_J)) :=
      (F.neighborFinset u').image fun v' ↦ s(some u', some v')
    let S₂ : Finset (Sym2 (Option V_J)) :=
      if FPlus.Adj (some u') none then {s(some u', none)} else ∅
    have hdisj : Disjoint S₁ S₂ := by
      rw [Finset.disjoint_left]
      intro e he₁ he₂
      obtain ⟨v', _, rfl⟩ := Finset.mem_image.mp he₁
      dsimp only [S₂] at he₂
      split_ifs at he₂ with hadj
      · rw [Finset.mem_singleton, Sym2.eq_iff] at he₂
        rcases he₂ with ⟨_, h⟩ | ⟨h, _⟩ <;> exact Option.some_ne_none _ h
      · exact Finset.notMem_empty _ he₂
    have hS₁_card : S₁.card = F.degree u' := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      refine Finset.card_image_of_injOn fun v₁ hv₁ v₂ hv₂ heq ↦ ?_
      have hne : u' ≠ v₁ := ((SimpleGraph.mem_neighborFinset F u' v₁).mp hv₁).ne
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨_, h⟩ | ⟨_, h'⟩
      · exact Option.some_injective _ h
      · exact absurd (Option.some_injective _ h').symm hne
    have hS₂_card : S₂.card = if FPlus.Adj (some u') none then 1 else 0 := by
      by_cases hadj : FPlus.Adj (some u') none <;> simp [S₂, hadj]
    have hset : ((S₁ ∪ S₂ : Finset (Sym2 (Option V_J))) : Set (Sym2 (Option V_J))) =
        FPlus.incidenceSet (some u') := by
      ext e
      simp only [Finset.mem_coe, Finset.mem_union, Graph.mem_incidenceSet]
      constructor
      · rintro (he₁ | he₂)
        · obtain ⟨v', hv', rfl⟩ := Finset.mem_image.mp he₁
          obtain ⟨e', he'⟩ := (SimpleGraph.mem_neighborFinset F u' v').mp hv'
          have hJ : JPlus.IsLink e' (some u') (some v') := he'.mono hFPlus_le
          have heq : e' = s(some u', some v') := ((Graph.ofSimpleGraph_isLink ..).mp hJ).1
          exact heq ▸ he'.inc_left
        · dsimp only [S₂] at he₂
          split_ifs at he₂ with hadj
          · rw [Finset.mem_singleton.mp he₂]
            obtain ⟨e', he'⟩ := hadj
            have hJ : JPlus.IsLink e' (some u') none := he'.mono hFPlus_le
            have heq : e' = s(some u', none) := ((Graph.ofSimpleGraph_isLink ..).mp hJ).1
            exact heq ▸ he'.inc_left
          · exact False.elim (Finset.notMem_empty _ he₂)
      · intro hinc
        obtain ⟨y, hy⟩ := hinc
        have hJ : JPlus.IsLink e (some u') y := hy.mono hFPlus_le
        have heq : e = s(some u', y) := ((Graph.ofSimpleGraph_isLink ..).mp hJ).1
        rcases y with _ | v'
        · refine Or.inr ?_
          have hadj : FPlus.Adj (some u') none := ⟨e, hy⟩
          simp [S₂, hadj, heq]
        · refine Or.inl (Finset.mem_image.mpr ⟨v', ?_, heq.symm⟩)
          exact (SimpleGraph.mem_neighborFinset F u' v').mpr ⟨e, hy⟩
    have hmemV : some u' ∈ FPlus.vertexSet := by
      rw [hFPlus_V, Graph.vertexSet_ofSimpleGraph]
      exact Set.mem_univ _
    have henc := Graph.isRegularOfDegree_def.mp hFPlus_reg (some u') hmemV
    rw [← hset, Set.encard_coe_eq_coe_finsetCard, Nat.cast_inj] at henc
    rw [Finset.card_union_of_disjoint hdisj, hS₁_card, hS₂_card] at henc
    exact henc
  have hF_none_ext : ∀ u' : V_J, FPlus.Adj (some u') none →
      IsExtremeVertex k m u'.1 ∧ u'.1 ≠ a := by
    intro u' hadj
    have hJ : JPlus.Adj (some u') none := hadj.mono hFPlus_le
    exact (Graph.ofSimpleGraph_adj_iff (some u') none).mp hJ
  let i0 : Fin m := ⟨0, by omega⟩
  let extra : V_J → Finset (Fin (m + 1) → Fin k) := fun u' ↦
    if u'.1 = a ∨ FPlus.Adj (some u') none then {Fin.snoc u'.1 (u'.1 i0)} else ∅
  have hextra_ext : ∀ u' : V_J, IsExtremeVertex k m u'.1 →
      Fin.snoc u'.1 (u'.1 i0) ∈ terminalClique k m u'.1 ∧
        IsExtremeVertex k (m + 1) (Fin.snoc u'.1 (u'.1 i0)) :=
    fun u' hu ↦ extremeSnoc_spec hm1 hu
  have hextra_is_ext : ∀ u', ∀ x ∈ extra u',
      x ∈ terminalClique k m u'.1 ∧ IsExtremeVertex k (m + 1) x := by
    intro u' x hx
    dsimp only [extra] at hx
    split_ifs at hx with hcond
    · rw [Finset.mem_singleton.mp hx]
      have hu_ext : IsExtremeVertex k m u'.1 := by
        rcases hcond with hua | hadj
        · exact hua ▸ isExtremeVertex_extremeVertex k m 0
        · exact (hF_none_ext u' hadj).1
      exact hextra_ext u' hu_ext
    · exact False.elim (Finset.notMem_empty _ hx)
  have hcount_eq : ∀ u' : V_J,
      (H.neighborFinset u'.1 ∩ E).card + F.degree u' + (extra u').card = r + 1 := by
    intro u'
    have hFd := hF_deg u'
    by_cases hua : u'.1 = a
    · have hnot : ¬ FPlus.Adj (some u') none := fun h ↦ (hF_none_ext u' h).2 hua
      have hif : (if FPlus.Adj (some u') none then 1 else 0) = 0 := by simp [hnot]
      have hec : (H.neighborFinset u'.1 ∩ E).card = 0 := hua ▸ heCount_a
      have hex_c : (extra u').card = 1 := by simp [extra, hua]
      omega
    · have hec : (H.neighborFinset u'.1 ∩ E).card = 1 := heCount_ne u'.1 u'.2 hua
      have hex_c : (extra u').card = if FPlus.Adj (some u') none then 1 else 0 := by
        dsimp only [extra]
        simp only [hua, false_or]
        split_ifs <;> simp
      omega
  obtain ⟨D, hD_sec, hD_card⟩ := cliqueConstruct_spec hk E hE_ind hE_noext F hFJ extra
    (fun u' x hx ↦ (hextra_is_ext u' x hx).1)
    (fun u' x hx v _ huv heq ↦
      not_isExtremeVertex_bridgeEndpoint huv (heq ▸ (hextra_is_ext u' x hx).2))
    (fun u' x hx v' _ huv heq ↦
      not_isExtremeVertex_bridgeEndpoint huv (heq ▸ (hextra_is_ext u' x hx).2))
    (fun u' ↦ by rw [hcount_eq u'])
    (fun u' ↦ by
      have hfilt : (extra u').filter (fun x ↦ ¬ IsExtremeVertex k (m + 1) x) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro x hx
        rw [Finset.mem_filter] at hx
        exact hx.2 (hextra_is_ext u' x hx.1).2
      rw [hfilt, Finset.card_empty, hcount_eq u']
      dsimp only [H] at heCount_a heCount_ne
      by_cases hua : u'.1 = a
      · have hec : ((sierpinskiGraph k m).neighborFinset u'.1 ∩ E).card = 0 := hua ▸ heCount_a
        omega
      · have hec : ((sierpinskiGraph k m).neighborFinset u'.1 ∩ E).card = 1 :=
          heCount_ne u'.1 u'.2 hua
        omega)
  refine ⟨D, hD_sec, ?_⟩
  have hsum : D.card = (k ^ m - E.card) * (r + 1) := by
    rw [hD_card]
    dsimp only [H] at hcount_eq
    simp_rw [hcount_eq]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_subtype_compl, Fintype.card_coe,
      Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, smul_eq_mul]
  have hE_card := (evenAlmostCode_card hm1 heven (0 : Fin k)).1
  have hpow : 1 ≤ k ^ m := Nat.one_le_pow m k (by omega)
  have h2D : 2 * D.card = k ^ (m + 1) + 1 := by
    have h2r : 2 * (r + 1) = k + 1 := by omega
    calc 2 * D.card
        = (k ^ m - E.card) * (2 * (r + 1)) := by rw [hsum]; ring
      _ = (k ^ m - E.card) * (k + 1) := by rw [h2r]
      _ = k ^ m * (k + 1) - E.card * (k + 1) := Nat.sub_mul _ _ _
      _ = k ^ m * (k + 1) - (k ^ m - 1) := by rw [mul_comm E.card (k + 1), hE_card]
      _ = k ^ (m + 1) + 1 := by
          have hkpow : k ^ m * (k + 1) = k ^ (m + 1) + k ^ m := by rw [pow_succ]; ring
          rw [hkpow]
          omega
  omega

/-! ### 3. Case 2: Odd $m = n - 1$ -/

private theorem thm_k1_odd {k m r : ℕ} (hm3 : 3 ≤ m) (hodd : Odd m) (hr : Even r) (hr2 : 2 ≤ r)
    (hk : k = 2 * r + 1) :
    ∃ D : Finset (Fin (m + 1) → Fin k),
      (sierpinskiGraph k (m + 1)).IsSecureDominatingSet (D : Set (Fin (m + 1) → Fin k)) ∧
      D.card = (k ^ (m + 1) + 1) / 2 := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 3 := ⟨m - 3, by omega⟩
  have : NeZero k := ⟨by omega⟩
  have hm1 : 1 ≤ m' + 3 := by omega
  let H := sierpinskiGraph k (m' + 3)
  let j0 : Fin k := 0
  let j1 : Fin k := ⟨1, by omega⟩
  have h01 : j0 ≠ j1 := by
    intro h
    have hv := congrArg Fin.val h
    simp [j0, j1] at hv
  let a := extremeVertex k (m' + 3) j0
  let x : Fin (m' + 3) → Fin k := Fin.snoc (extremeVertex k (m' + 2) j0) j1
  let y : Fin (m' + 3) → Fin k := Fin.snoc (Fin.snoc (extremeVertex k (m' + 1) j0) j1) j0
  have hx_nonext : ¬ IsExtremeVertex k (m' + 3) x := by
    rw [isExtremeVertex_snoc_extremeVertex_iff (by omega : 1 ≤ m' + 2)]
    exact h01.symm
  have hy_nonext : ¬ IsExtremeVertex k (m' + 3) y := by
    rw [isExtremeVertex_iff]
    rintro ⟨t, ht⟩
    have hlast : y (Fin.last (m' + 2)) = t := by simpa using congrFun ht (Fin.last (m' + 2))
    have hmid : y (Fin.last (m' + 1)).castSucc = t := by
      simpa using congrFun ht (Fin.last (m' + 1)).castSucc
    have h0 : y (Fin.last (m' + 2)) = j0 := by simp [y]
    have h1 : y (Fin.last (m' + 1)).castSucc = j1 := by simp [y]
    exact h01 (h0.symm.trans (hlast.trans hmid.symm |>.trans h1))
  have hyx : y ≠ x := by
    intro heq
    have h0 : y (Fin.last (m' + 2)) = j0 := by simp [y]
    have h1 : x (Fin.last (m' + 2)) = j1 := by simp [x]
    exact h01 (h0.symm.trans ((congrFun heq (Fin.last (m' + 2))).trans h1))
  have hxa : x ≠ a := fun h ↦ hx_nonext (h ▸ isExtremeVertex_extremeVertex k (m' + 3) j0)
  have hya : y ≠ a := fun h ↦ hy_nonext (h ▸ isExtremeVertex_extremeVertex k (m' + 3) j0)
  have hax : H.Adj a x := by
    refine terminalClique_isClique k (m' + 2) (extremeVertex k (m' + 2) j0) ?_ ?_ hxa.symm
    · rw [Finset.mem_coe, mem_terminalClique_iff, init_extremeVertex]
    · rw [Finset.mem_coe]
      exact snoc_mem_terminalClique k (m' + 2) (extremeVertex k (m' + 2) j0) j1
  have hxy : H.Adj x y := by
    dsimp only [H, x, y]
    rw [sierpinskiGraph_snoc_adj_iff]
    refine Or.inr ⟨Fin.last (m' + 1), fun t ht ↦ ?_, ?_, fun t ht ↦ ?_, ?_, ?_⟩
    · obtain ⟨t₀, rfl⟩ := Fin.exists_castSucc_eq.mpr (Fin.ne_last_of_lt ht)
      simp
    · simp [h01]
    · exact absurd ht (not_lt_of_ge (Fin.le_last t))
    · simp
    · simp
  have hNa_eq : H.closedNeighborFinset a =
      terminalClique k (m' + 2) (extremeVertex k (m' + 2) j0) := by
    ext w
    rw [H.mem_closedNeighborFinset, ← H.mem_neighborFinset, neighborFinset_extremeVertex,
      Finset.mem_erase, mem_terminalClique_iff]
    constructor
    · rintro (rfl | ⟨_, hw⟩)
      · exact init_extremeVertex k (m' + 2) j0
      · exact hw
    · intro hw
      by_cases hwa : w = a
      · exact Or.inl hwa
      · exact Or.inr ⟨hwa, hw⟩
  have hy_not_init_x : y ∉ terminalClique k (m' + 2) (Fin.init x) := by
    rw [mem_terminalClique_iff]
    intro heq
    have hc := congrFun heq (Fin.last (m' + 1))
    simp only [x, y, Fin.init_snoc, Fin.snoc_last, extremeVertex_apply] at hc
    exact h01.symm hc
  have hNx_eq : H.closedNeighborFinset x = insert y (H.closedNeighborFinset a) := by
    have hout : outNeighbor hx_nonext = y :=
      (eq_outNeighbor_of_adj hx_nonext hy_not_init_x hxy).symm
    have hinit_x : Fin.init x = extremeVertex k (m' + 2) j0 := by simp [x]
    ext w
    rw [Finset.mem_insert, H.mem_closedNeighborFinset, ← H.mem_neighborFinset,
      neighborFinset_of_not_isExtremeVertex hx_nonext, Finset.mem_insert, Finset.mem_erase,
      hout, hinit_x, hNa_eq]
    constructor
    · rintro (rfl | rfl | ⟨_, hw⟩)
      · exact Or.inr (by simp [x])
      · exact Or.inl rfl
      · exact Or.inr hw
    · rintro (rfl | hw)
      · exact Or.inr (Or.inl rfl)
      · by_cases hwx : w = x
        · exact Or.inl hwx
        · exact Or.inr (Or.inr ⟨hwx, hw⟩)
  have hy_not_Na : y ∉ H.closedNeighborFinset a := by
    rw [hNa_eq]
    simpa [x] using hy_not_init_x
  let P := oddPerfectCode k (m' + 3) j0
  have hP_code : IsOnePerfectCode H (P : Set (Fin (m' + 3) → Fin k)) :=
    oddPerfectCode_isOnePerfectCode hodd j0
  have hP_oneCode : IsOneCode H (P : Set (Fin (m' + 3) → Fin k)) :=
    (isOneCode_iff_isTwoPacking (sierpinskiGraph_connected k (m' + 3)) _).mpr hP_code.isTwoPacking
  have ha_P : a ∈ P := extremeVertex_mem_oddPerfectCode hodd j0
  have hP_ext : ∀ u ∈ P, IsExtremeVertex k (m' + 3) u → u = a :=
    fun u hu hext ↦ eq_extremeVertex_of_mem_oddPerfectCode hodd j0 hu hext
  have hx_not_P : x ∉ P := fun hxP ↦
    hP_oneCode.isIndepSet (Finset.mem_coe.mpr ha_P) (Finset.mem_coe.mpr hxP) hxa.symm hax
  have hy_not_P : y ∉ P := by
    intro hyP
    have hdisj := disjoint_closedNeighborFinset_of_isOneCode
      (sierpinskiGraph_connected k (m' + 3)) hP_oneCode ha_P hyP hya.symm
    exact Finset.disjoint_left.mp hdisj
      ((H.mem_closedNeighborFinset a x).mpr (Or.inr hax))
      ((H.mem_closedNeighborFinset y x).mpr (Or.inr hxy.symm))
  let E := insert x (P.erase a)
  have hE_ind : H.IsIndepSet (E : Set (Fin (m' + 3) → Fin k)) := by
    intro u hu v hv hne hadj
    rw [Finset.mem_coe, Finset.mem_insert, Finset.mem_erase] at hu hv
    have hx_not_adj : ∀ c ∈ P.erase a, ¬ H.Adj x c := by
      intro c hc hadj_xc
      rw [Finset.mem_erase] at hc
      have hdisj := disjoint_closedNeighborFinset_of_isOneCode
        (sierpinskiGraph_connected k (m' + 3)) hP_oneCode ha_P hc.2 hc.1.symm
      exact Finset.disjoint_left.mp hdisj
        ((H.mem_closedNeighborFinset a x).mpr (Or.inr hax))
        ((H.mem_closedNeighborFinset c x).mpr (Or.inr hadj_xc.symm))
    rcases hu with rfl | ⟨hu_ne, huP⟩ <;> rcases hv with rfl | ⟨hv_ne, hvP⟩
    · exact hne rfl
    · exact hx_not_adj v (Finset.mem_erase.mpr ⟨hv_ne, hvP⟩) hadj
    · exact hx_not_adj u (Finset.mem_erase.mpr ⟨hu_ne, huP⟩) hadj.symm
    · exact hP_oneCode.isIndepSet (Finset.mem_coe.mpr huP) (Finset.mem_coe.mpr hvP) hne hadj
  have hE_noext : ∀ u ∈ E, ¬ IsExtremeVertex k (m' + 3) u := by
    intro u hu hex
    rw [Finset.mem_insert, Finset.mem_erase] at hu
    rcases hu with rfl | ⟨hua, huP⟩
    · exact hx_nonext hex
    · exact hua (hP_ext u huP hex)
  have heCount_y : (H.neighborFinset y ∩ E).card = 2 := by
    obtain ⟨c, ⟨hcP, hyc⟩, huniq⟩ :=
      (isOnePerfectCode_iff_existsUnique P).mp hP_code y
    have hyc' : y ∈ H.closedNeighborFinset c := by
      rw [SimpleGraph.mem_closedNeighborSet] at hyc
      exact (H.mem_closedNeighborFinset c y).mpr hyc
    have hca : c ≠ a := fun heq ↦ hy_not_Na (heq ▸ hyc')
    have hcy : c ≠ y := fun heq ↦ hy_not_P (heq ▸ hcP)
    have hadj_yc : H.Adj y c := by
      rcases (H.mem_closedNeighborFinset c y).mp hyc' with rfl | hcy_adj
      · exact absurd rfl hcy
      · exact hcy_adj.symm
    have hcx : c ≠ x := fun heq ↦ hx_not_P (heq ▸ hcP)
    have heq : H.neighborFinset y ∩ E = {x, c} := by
      ext v
      rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_erase,
        Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hyv, rfl | ⟨_, hvP⟩⟩
        · exact Or.inl rfl
        · refine Or.inr (huniq v ⟨hvP, ?_⟩)
          rw [SimpleGraph.mem_closedNeighborSet]
          exact Or.inr hyv.symm
      · rintro (rfl | rfl)
        · exact ⟨hxy.symm, Or.inl rfl⟩
        · exact ⟨hadj_yc, Or.inr ⟨hca, hcP⟩⟩
    rw [heq, Finset.card_pair hcx.symm]
  have heCount_ne : ∀ u ∉ E, u ≠ y → (H.neighborFinset u ∩ E).card = 1 := by
    intro u huE huy
    have hu_not_P_erase : u ∉ P.erase a := fun h ↦ huE (Finset.mem_insert_of_mem h)
    have hux_ne : u ≠ x := fun h ↦ huE (h ▸ Finset.mem_insert_self x _)
    by_cases hux : H.Adj u x
    · have hu_Na : u ∈ H.closedNeighborFinset a := by
        have hu_Nx : u ∈ H.closedNeighborFinset x :=
          (H.mem_closedNeighborFinset x u).mpr (Or.inr hux.symm)
        rw [hNx_eq, Finset.mem_insert] at hu_Nx
        exact hu_Nx.resolve_left huy
      have huniq_a : ∀ c ∈ P.erase a, ¬ H.Adj u c := by
        intro c hc huc
        rw [Finset.mem_erase] at hc
        have hdisj := disjoint_closedNeighborFinset_of_isOneCode
          (sierpinskiGraph_connected k (m' + 3)) hP_oneCode ha_P hc.2 hc.1.symm
        exact Finset.disjoint_left.mp hdisj hu_Na
          ((H.mem_closedNeighborFinset c u).mpr (Or.inr huc.symm))
      have heq : H.neighborFinset u ∩ E = {x} := by
        ext v
        rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · rintro ⟨huv, rfl | hvP⟩
          · rfl
          · exact absurd huv (huniq_a v hvP)
        · rintro rfl
          exact ⟨hux, Or.inl rfl⟩
      rw [heq, Finset.card_singleton]
    · have hu_not_Na : u ∉ H.closedNeighborFinset a := by
        intro hu_Na
        have hu_Nx : u ∈ H.closedNeighborFinset x := by
          rw [hNx_eq, Finset.mem_insert]
          exact Or.inr hu_Na
        rcases (H.mem_closedNeighborFinset x u).mp hu_Nx with heq | hxu
        · exact hux_ne heq
        · exact hux hxu.symm
      obtain ⟨c, ⟨hcP, huc⟩, huniq⟩ :=
        (isOnePerfectCode_iff_existsUnique P).mp hP_code u
      have huc' : u ∈ H.closedNeighborFinset c := by
        rw [SimpleGraph.mem_closedNeighborSet] at huc
        exact (H.mem_closedNeighborFinset c u).mpr huc
      have hca : c ≠ a := fun heq ↦ hu_not_Na (heq ▸ huc')
      have hcu : c ≠ u := fun heq ↦ hu_not_P_erase (Finset.mem_erase.mpr ⟨heq ▸ hca, heq ▸ hcP⟩)
      have hadj_uc : H.Adj u c := by
        rcases (H.mem_closedNeighborFinset c u).mp huc' with rfl | hcu_adj
        · exact absurd rfl hcu
        · exact hcu_adj.symm
      have heq : H.neighborFinset u ∩ E = {c} := by
        ext v
        rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_insert,
          Finset.mem_erase, Finset.mem_singleton]
        constructor
        · rintro ⟨huv, rfl | ⟨_, hvP⟩⟩
          · exact absurd huv hux
          · refine huniq v ⟨hvP, ?_⟩
            rw [SimpleGraph.mem_closedNeighborSet]
            exact Or.inr huv.symm
        · rintro rfl
          exact ⟨hadj_uc, Or.inr ⟨hca, hcP⟩⟩
      rw [heq, Finset.card_singleton]
  have hy_not_E : y ∉ E := by
    intro hyE
    rw [Finset.mem_insert, Finset.mem_erase] at hyE
    rcases hyE with heq | ⟨_, hyP⟩
    · exact hyx heq
    · exact hy_not_P hyP
  let V_J := {u : Fin (m' + 3) → Fin k // u ∉ E}
  let J_simple : SimpleGraph V_J := H.comap Subtype.val
  have hJ_deg : ∀ u' : V_J,
      J_simple.degree u' =
        if u'.1 = y ∨ IsExtremeVertex k (m' + 3) u'.1 then 2 * r - 1 else 2 * r := by
    intro u'
    have himg : (J_simple.neighborFinset u').image Subtype.val = H.neighborFinset u'.1 \ E := by
      ext v
      simp only [Finset.mem_image, SimpleGraph.mem_neighborFinset, Finset.mem_sdiff,
        J_simple, SimpleGraph.comap_adj]
      exact ⟨fun ⟨w, hwu, hweq⟩ ↦ hweq ▸ ⟨hwu, w.2⟩, fun ⟨huv, hvE⟩ ↦ ⟨⟨v, hvE⟩, huv, rfl⟩⟩
    have hdeg_sum : J_simple.degree u' + (H.neighborFinset u'.1 ∩ E).card = H.degree u'.1 := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree,
        ← Finset.card_image_of_injective _ Subtype.val_injective, himg,
        Finset.card_sdiff_add_card_inter, SimpleGraph.card_neighborFinset_eq_degree]
    split_ifs with hcond
    · rcases hcond with huy | hext
      · have hHd : H.degree u'.1 = k :=
          degree_of_not_isExtremeVertex hm1 (huy ▸ hy_nonext)
        have hec : (H.neighborFinset u'.1 ∩ E).card = 2 := huy ▸ heCount_y
        omega
      · have huy : u'.1 ≠ y := fun h ↦ hy_nonext (h ▸ hext)
        have hHd : H.degree u'.1 = k - 1 := degree_of_isExtremeVertex hm1 hext
        have hec : (H.neighborFinset u'.1 ∩ E).card = 1 := heCount_ne u'.1 u'.2 huy
        omega
    · rw [not_or] at hcond
      have hHd : H.degree u'.1 = k := degree_of_not_isExtremeVertex hm1 hcond.2
      have hec : (H.neighborFinset u'.1 ∩ E).card = 1 := heCount_ne u'.1 u'.2 hcond.1
      omega
  let W : Finset V_J := Finset.univ.filter fun u' : V_J ↦
    u'.1 = y ∨ IsExtremeVertex k (m' + 3) u'.1
  let y' : V_J := ⟨y, hy_not_E⟩
  have hW_card : W.card = 2 * (r + 1) := by
    let extF : Finset V_J := Finset.univ.image fun t : Fin k ↦
      ⟨extremeVertex k (m' + 3) t,
        fun hmem ↦ hE_noext _ hmem (isExtremeVertex_extremeVertex k _ t)⟩
    have hW_eq : W = insert y' extF := by
      ext u'
      simp only [W, extF, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_image, isExtremeVertex_iff]
      constructor
      · rintro (hyu | ⟨t, ht⟩)
        · exact Or.inl (Subtype.ext hyu)
        · exact Or.inr ⟨t, Subtype.ext ht.symm⟩
      · rintro (rfl | ⟨t, ht⟩)
        · exact Or.inl rfl
        · exact Or.inr ⟨t, congrArg Subtype.val ht.symm⟩
    have hy_not_extF : y' ∉ extF := by
      simp only [extF, Finset.mem_image, Finset.mem_univ, true_and]
      rintro ⟨t, ht⟩
      exact hy_nonext ((isExtremeVertex_iff k (m' + 3) y).mpr ⟨t, congrArg Subtype.val ht.symm⟩)
    have hinj : Function.Injective fun t : Fin k ↦
        (⟨extremeVertex k (m' + 3) t,
          fun hmem ↦ hE_noext _ hmem (isExtremeVertex_extremeVertex k _ t)⟩ : V_J) := by
      intro t₁ t₂ heq
      exact extremeVertex_injective k (m' + 3) (congrArg Subtype.val heq)
    rw [hW_eq, Finset.card_insert_of_notMem hy_not_extF, Finset.card_image_of_injective _ hinj,
      Finset.card_univ, Fintype.card_fin]
    omega
  let ePair : Fin (r + 1) × Fin 2 ≃ W :=
    Fintype.equivOfCardEq (by simp [Fintype.card_coe, hW_card]; ring)
  let p0 : Fin (r + 1) → V_J := fun idx ↦ (ePair (idx, 0)).1
  let p1 : Fin (r + 1) → V_J := fun idx ↦ (ePair (idx, 1)).1
  have hp_ne : ∀ idx, p0 idx ≠ p1 idx := by
    intro idx heq
    have h01' : (idx, (0 : Fin 2)) = (idx, (1 : Fin 2)) :=
      ePair.injective (Subtype.ext heq)
    exact absurd (congrArg Prod.snd h01') (by simp)
  have hp_mem : ∀ u' : V_J, ∀ idx, u' = p0 idx ∨ u' = p1 idx ↔
      ∃ hW : u' ∈ W, (ePair.symm ⟨u', hW⟩).1 = idx := by
    intro u' idx
    constructor
    · rintro (rfl | rfl)
      · exact ⟨(ePair (idx, 0)).2, by simp [p0]⟩
      · exact ⟨(ePair (idx, 1)).2, by simp [p1]⟩
    · rintro ⟨hW, hidx⟩
      have heq := ePair.apply_symm_apply ⟨u', hW⟩
      have hp2 : (ePair.symm ⟨u', hW⟩).2.1 = 0 ∨ (ePair.symm ⟨u', hW⟩).2.1 = 1 := by omega
      rcases hp2 with hb | hb
      · refine Or.inl ?_
        have hp : ePair.symm ⟨u', hW⟩ = (idx, 0) := Prod.ext hidx (Fin.ext hb)
        rw [hp] at heq
        exact congrArg Subtype.val heq.symm
      · refine Or.inr ?_
        have hp : ePair.symm ⟨u', hW⟩ = (idx, 1) := Prod.ext hidx (Fin.ext hb)
        rw [hp] at heq
        exact congrArg Subtype.val heq.symm
  let JPlus : Graph V_J (Sym2 V_J ⊕ Fin (r + 1)) :=
    { vertexSet := Set.univ
      edgeSet := (Sum.inl '' J_simple.edgeSet) ∪ Set.range Sum.inr
      IsLink := fun e u v ↦ match e with
        | Sum.inl s => (Graph.ofSimpleGraph J_simple).IsLink s u v
        | Sum.inr idx => s(u, v) = s(p0 idx, p1 idx)
      isLink_symm := by
        rintro (s | idx) _
        · refine ⟨fun u v huv ↦ ?_⟩
          exact ((Graph.ofSimpleGraph J_simple).isLink_comm).mp huv
        · refine ⟨fun u v huv ↦ ?_⟩
          exact Sym2.eq_swap.trans huv
      eq_or_eq_of_isLink_of_isLink := by
        rintro (s | idx) x y v w hxy hvw
        · exact (Graph.ofSimpleGraph J_simple).eq_or_eq_of_isLink_of_isLink hxy hvw
        · have heq : s(x, y) = s(v, w) := hxy.trans hvw.symm
          rw [Sym2.eq_iff] at heq
          rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inl rfl
          · exact Or.inr rfl
      edge_mem_iff_exists_isLink := by
        rintro (s | idx)
        · simp only [Set.mem_union, Set.mem_image, Set.mem_range, Sum.inl.injEq,
            exists_eq_right, reduceCtorEq, exists_false, or_false]
          exact ⟨fun hs ↦ (Graph.ofSimpleGraph J_simple).exists_isLink_of_mem_edgeSet
            ((Graph.edgeSet_ofSimpleGraph J_simple).symm ▸ hs),
            fun ⟨u, v, huv⟩ ↦ (Graph.edgeSet_ofSimpleGraph J_simple) ▸ huv.edge_mem⟩
        · exact ⟨fun _ ↦ ⟨p0 idx, p1 idx, rfl⟩, fun _ ↦ Or.inr ⟨idx, rfl⟩⟩
      left_mem_of_isLink := fun _ _ _ _ ↦ Set.mem_univ _ }
  have hJPlus_loop : JPlus.Loopless := by
    refine ⟨fun e u h ↦ ?_⟩
    rcases e with s | idx
    · exact Graph.not_isLoopAt (Graph.ofSimpleGraph J_simple) s u h
    · change s(u, u) = s(p0 idx, p1 idx) at h
      rw [Sym2.eq_iff] at h
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hp_ne idx (h1.symm.trans h2)
      · exact hp_ne idx (h1.symm.trans h2).symm
  have hJPlus_reg : JPlus.IsRegularOfDegree (2 * r) := by
    rw [Graph.isRegularOfDegree_def]
    intro u' _
    let S₁ : Finset (Sym2 V_J ⊕ Fin (r + 1)) :=
      (J_simple.neighborFinset u').image fun v' ↦ Sum.inl s(u', v')
    let S₂ : Finset (Sym2 V_J ⊕ Fin (r + 1)) :=
      if hW : u' ∈ W then {Sum.inr (ePair.symm ⟨u', hW⟩).1} else ∅
    have hdisj : Disjoint S₁ S₂ := by
      rw [Finset.disjoint_left]
      intro e he₁ he₂
      obtain ⟨v', _, rfl⟩ := Finset.mem_image.mp he₁
      dsimp only [S₂] at he₂
      split_ifs at he₂ with hW
      · rw [Finset.mem_singleton] at he₂; cases he₂
      · exact Finset.notMem_empty _ he₂
    have hS₁_card : S₁.card = J_simple.degree u' := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      refine Finset.card_image_of_injOn fun v₁ hv₁ v₂ hv₂ heq ↦ ?_
      have hne : u' ≠ v₁ := ((SimpleGraph.mem_neighborFinset J_simple u' v₁).mp hv₁).ne
      rw [Sum.inl.injEq, Sym2.eq_iff] at heq
      rcases heq with ⟨_, h⟩ | ⟨_, h'⟩
      · exact h
      · exact absurd h'.symm hne
    have hS₂_card : S₂.card = if u' ∈ W then 1 else 0 := by
      by_cases hW : u' ∈ W <;> simp [S₂, hW]
    have hset : ((S₁ ∪ S₂ : Finset _) : Set (Sym2 V_J ⊕ Fin (r + 1))) =
        JPlus.incidenceSet u' := by
      ext e
      simp only [Finset.mem_coe, Finset.mem_union, Graph.mem_incidenceSet]
      constructor
      · rintro (he₁ | he₂)
        · obtain ⟨v', hv', rfl⟩ := Finset.mem_image.mp he₁
          refine ⟨v', ?_⟩
          exact (Graph.ofSimpleGraph_isLink J_simple s(u', v') u' v').mpr
            ⟨rfl, (SimpleGraph.mem_neighborFinset J_simple u' v').mp hv'⟩
        · dsimp only [S₂] at he₂
          split_ifs at he₂ with hW
          · rw [Finset.mem_singleton.mp he₂]
            set idx₀ := (ePair.symm ⟨u', hW⟩).1
            obtain h0 | h1 := (hp_mem u' idx₀).mpr ⟨hW, rfl⟩
            · refine ⟨p1 idx₀, ?_⟩
              change s(u', p1 idx₀) = s(p0 idx₀, p1 idx₀)
              rw [h0]
            · refine ⟨p0 idx₀, ?_⟩
              change s(u', p0 idx₀) = s(p0 idx₀, p1 idx₀)
              rw [h1, Sym2.eq_swap]
          · exact False.elim (Finset.notMem_empty _ he₂)
      · rintro ⟨v', hv'⟩
        rcases e with s | idx
        · obtain ⟨rfl, hadj⟩ := (Graph.ofSimpleGraph_isLink J_simple s u' v').mp hv'
          exact Or.inl (Finset.mem_image.mpr
            ⟨v', (SimpleGraph.mem_neighborFinset J_simple u' v').mpr hadj, rfl⟩)
        · change s(u', v') = s(p0 idx, p1 idx) at hv'
          rw [Sym2.eq_iff] at hv'
          have hor : u' = p0 idx ∨ u' = p1 idx := by
            rcases hv' with ⟨h1, _⟩ | ⟨h1, _⟩
            · exact Or.inl h1
            · exact Or.inr h1
          obtain ⟨hW, rfl⟩ := (hp_mem u' idx).mp hor
          exact Or.inr (by simp only [S₂, hW, ↓reduceDIte, Finset.mem_singleton])
    rw [← hset, Set.encard_coe_eq_coe_finsetCard, Nat.cast_inj,
      Finset.card_union_of_disjoint hdisj, hS₁_card, hS₂_card, hJ_deg u']
    by_cases hW : u' ∈ W
    · have h1 : u'.1 = y ∨ IsExtremeVertex k (m' + 3) u'.1 := (Finset.mem_filter.mp hW).2
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hW h, ite_eq_left_iff.mpr fun h ↦ absurd h1 h]
      omega
    · have h1 : ¬ (u'.1 = y ∨ IsExtremeVertex k (m' + 3) u'.1) := fun h ↦
        hW (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hW, ite_eq_right_iff.mpr fun h ↦ absurd h h1]
      rfl
  obtain ⟨FPlus, hFPlus_le, hFPlus_V, hFPlus_reg⟩ :=
    exists_restrict_isRegularOfDegree (G := JPlus) hJPlus_loop hr hJPlus_reg
  classical
  have hFPlus_loop : FPlus.Loopless := Graph.Loopless.anti hFPlus_le
  let F : SimpleGraph V_J :=
    { Adj := fun u' v' ↦ ∃ s : Sym2 V_J, FPlus.IsLink (Sum.inl s) u' v'
      symm := ⟨fun _ _ ⟨s, hs⟩ ↦ ⟨s, hs.symm⟩⟩
      loopless := ⟨fun u' ⟨s, hs⟩ ↦ Graph.not_isLoopAt FPlus (Sum.inl s) u' hs⟩ }
  have hFJ_sub : F ≤ J_simple := by
    intro u' v' ⟨s, hs⟩
    have hJ : JPlus.IsLink (Sum.inl s) u' v' := hs.mono hFPlus_le
    exact (Graph.ofSimpleGraph_adj_iff u' v').mp ⟨s, hJ⟩
  have hFJ : ∀ {u' v' : V_J}, F.Adj u' v' → H.Adj u'.1 v'.1 :=
    fun huv ↦ hFJ_sub huv
  have hF_deg : ∀ u' : V_J,
      F.degree u' +
        (if hW : u' ∈ W then
          if Sum.inr (ePair.symm ⟨u', hW⟩).1 ∈ FPlus.edgeSet then 1 else 0
        else 0) = r := by
    intro u'
    let S₁ : Finset (Sym2 V_J ⊕ Fin (r + 1)) :=
      (F.neighborFinset u').image fun v' ↦ Sum.inl s(u', v')
    let S₂ : Finset (Sym2 V_J ⊕ Fin (r + 1)) :=
      if hW : u' ∈ W then
        if Sum.inr (ePair.symm ⟨u', hW⟩).1 ∈ FPlus.edgeSet then
          {Sum.inr (ePair.symm ⟨u', hW⟩).1}
        else ∅
      else ∅
    have hdisj : Disjoint S₁ S₂ := by
      rw [Finset.disjoint_left]
      intro e he₁ he₂
      obtain ⟨v', _, rfl⟩ := Finset.mem_image.mp he₁
      dsimp only [S₂] at he₂
      split_ifs at he₂ with hW hemem
      · rw [Finset.mem_singleton] at he₂; cases he₂
      · exact Finset.notMem_empty _ he₂
      · exact Finset.notMem_empty _ he₂
    have hS₁_card : S₁.card = F.degree u' := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      refine Finset.card_image_of_injOn fun v₁ hv₁ v₂ hv₂ heq ↦ ?_
      have hne : u' ≠ v₁ := ((SimpleGraph.mem_neighborFinset F u' v₁).mp hv₁).ne
      rw [Sum.inl.injEq, Sym2.eq_iff] at heq
      rcases heq with ⟨_, h⟩ | ⟨_, h'⟩
      · exact h
      · exact absurd h'.symm hne
    have hS₂_card : S₂.card =
        if hW : u' ∈ W then
          if Sum.inr (ePair.symm ⟨u', hW⟩).1 ∈ FPlus.edgeSet then 1 else 0
        else 0 := by
      by_cases hW : u' ∈ W
      · by_cases hemem : Sum.inr (ePair.symm ⟨u', hW⟩).1 ∈ FPlus.edgeSet <;>
          simp [S₂, hW, hemem]
      · simp [S₂, hW]
    have hset : ((S₁ ∪ S₂ : Finset _) : Set (Sym2 V_J ⊕ Fin (r + 1))) =
        FPlus.incidenceSet u' := by
      ext e
      simp only [Finset.mem_coe, Finset.mem_union, Graph.mem_incidenceSet]
      constructor
      · rintro (he₁ | he₂)
        · obtain ⟨v', hv', rfl⟩ := Finset.mem_image.mp he₁
          obtain ⟨s, hs⟩ := (SimpleGraph.mem_neighborFinset F u' v').mp hv'
          have hJ : JPlus.IsLink (Sum.inl s) u' v' := hs.mono hFPlus_le
          obtain ⟨rfl, -⟩ := (Graph.ofSimpleGraph_isLink J_simple s u' v').mp hJ
          exact hs.inc_left
        · dsimp only [S₂] at he₂
          split_ifs at he₂ with hW hemem
          · rw [Finset.mem_singleton.mp he₂]
            set idx₀ := (ePair.symm ⟨u', hW⟩).1
            have hincJ : JPlus.Inc (Sum.inr idx₀) u' := by
              obtain h0 | h1 := (hp_mem u' idx₀).mpr ⟨hW, rfl⟩
              · refine ⟨p1 idx₀, ?_⟩
                change s(u', p1 idx₀) = s(p0 idx₀, p1 idx₀)
                rw [h0]
              · refine ⟨p0 idx₀, ?_⟩
                change s(u', p0 idx₀) = s(p0 idx₀, p1 idx₀)
                rw [h1, Sym2.eq_swap]
            exact (Graph.IsSubgraph.inc_congr hFPlus_le hemem).mpr hincJ
          · exact False.elim (Finset.notMem_empty _ he₂)
          · exact False.elim (Finset.notMem_empty _ he₂)
      · intro hinc
        obtain ⟨v', hv'⟩ := hinc
        rcases e with s | idx
        · have hJ : JPlus.IsLink (Sum.inl s) u' v' := hv'.mono hFPlus_le
          obtain ⟨rfl, -⟩ := (Graph.ofSimpleGraph_isLink J_simple s u' v').mp hJ
          exact Or.inl (Finset.mem_image.mpr
            ⟨v', (SimpleGraph.mem_neighborFinset F u' v').mpr ⟨s(u', v'), hv'⟩, rfl⟩)
        · have hJ : JPlus.IsLink (Sum.inr idx) u' v' := hv'.mono hFPlus_le
          change s(u', v') = s(p0 idx, p1 idx) at hJ
          rw [Sym2.eq_iff] at hJ
          have hor : u' = p0 idx ∨ u' = p1 idx := by
            rcases hJ with ⟨h1, _⟩ | ⟨h1, _⟩
            · exact Or.inl h1
            · exact Or.inr h1
          obtain ⟨hW, rfl⟩ := (hp_mem u' idx).mp hor
          exact Or.inr (by simp only [S₂, hW, hv'.edge_mem, ↓reduceDIte, ↓reduceIte,
            Finset.mem_singleton])
    have hmemV : u' ∈ FPlus.vertexSet := by rw [hFPlus_V]; exact Set.mem_univ _
    have henc := Graph.isRegularOfDegree_def.mp hFPlus_reg u' hmemV
    rw [← hset, Set.encard_coe_eq_coe_finsetCard, Nat.cast_inj] at henc
    rw [Finset.card_union_of_disjoint hdisj, hS₁_card, hS₂_card] at henc
    exact henc
  have hyW : y' ∈ W := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl⟩
  let idx_y := (ePair.symm ⟨y', hyW⟩).1
  have hy_nonempty : Sum.inr idx_y ∈ FPlus.edgeSet →
      (J_simple.neighborFinset y' \ F.neighborFinset y').Nonempty := by
    intro hemem
    rw [← Finset.card_pos]
    have hsub : F.neighborFinset y' ⊆ J_simple.neighborFinset y' := by
      intro z' hz'
      rw [SimpleGraph.mem_neighborFinset] at hz' ⊢
      exact hFJ_sub hz'
    have hcard_F : (F.neighborFinset y').card = r - 1 := by
      have hfd := hF_deg y'
      dsimp only [idx_y] at hemem
      simp only [hyW, ↓reduceDIte, hemem, ↓reduceIte,
        ← SimpleGraph.card_neighborFinset_eq_degree] at hfd
      omega
    have hcard_J : (J_simple.neighborFinset y').card = 2 * r - 1 := by
      rw [SimpleGraph.card_neighborFinset_eq_degree, hJ_deg y']
      simp [y']
    rw [Finset.card_sdiff_of_subset hsub, hcard_J, hcard_F]
    omega
  let extraY : Finset (Fin (m' + 4) → Fin k) :=
    if hemem : Sum.inr idx_y ∈ FPlus.edgeSet then
      let z' := (hy_nonempty hemem).choose
      have hz' : z' ∈ J_simple.neighborFinset y' \ F.neighborFinset y' :=
        (hy_nonempty hemem).choose_spec
      have hyz : H.Adj y z'.1 := by
        rw [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset] at hz'
        exact hz'.1
      {bridgeEndpoint hyz}
    else ∅
  let i0 : Fin (m' + 3) := ⟨0, by omega⟩
  let extra : V_J → Finset (Fin (m' + 4) → Fin k) := fun u' ↦
    if hW : u' ∈ W then
      if IsExtremeVertex k (m' + 3) u'.1 then
        if Sum.inr (ePair.symm ⟨u', hW⟩).1 ∈ FPlus.edgeSet then {Fin.snoc u'.1 (u'.1 i0)} else ∅
      else extraY
    else ∅
  have hextra_mem : ∀ u', extra u' ⊆ terminalClique k (m' + 3) u'.1 := by
    intro u' w hw
    dsimp only [extra] at hw
    split_ifs at hw with hW hext hemem
    · rw [Finset.mem_singleton.mp hw]
      exact snoc_mem_terminalClique k (m' + 3) u'.1 _
    · exact False.elim (Finset.notMem_empty _ hw)
    · have huy : u'.1 = y := ((Finset.mem_filter.mp hW).2).resolve_right hext
      dsimp only [extraY] at hw
      split_ifs at hw with hy_mem
      · rw [Finset.mem_singleton.mp hw, huy]
        exact bridgeEndpoint_mem _
      · exact False.elim (Finset.notMem_empty _ hw)
    · exact False.elim (Finset.notMem_empty _ hw)
  have hextra_disj1 : ∀ u', ∀ w ∈ extra u', ∀ v ∈ E,
      ∀ huv : H.Adj u'.1 v, w ≠ bridgeEndpoint huv := by
    intro u' w hw v hvE huv heq
    dsimp only [extra] at hw
    split_ifs at hw with hW hext hemem
    · rw [Finset.mem_singleton.mp hw] at heq
      exact not_isExtremeVertex_bridgeEndpoint huv (heq ▸ (extremeSnoc_spec hm1 hext).2)
    · exact False.elim (Finset.notMem_empty _ hw)
    · have hu'y : u' = y' := Subtype.ext (((Finset.mem_filter.mp hW).2).resolve_right hext)
      subst hu'y
      dsimp only [extraY] at hw
      split_ifs at hw with hy_mem
      · rw [Finset.mem_singleton.mp hw] at heq
        let z' := (hy_nonempty hy_mem).choose
        have hz' := (hy_nonempty hy_mem).choose_spec
        have hyz : H.Adj y z'.1 :=
          (SimpleGraph.mem_neighborFinset J_simple y' z').mp (Finset.mem_sdiff.mp hz').1
        have hveq : z'.1 = v := bridgeEndpoint_inj_right hyz huv heq
        exact z'.2 (hveq ▸ hvE)
      · exact False.elim (Finset.notMem_empty _ hw)
    · exact False.elim (Finset.notMem_empty _ hw)
  have hextra_disj2 : ∀ u', ∀ w ∈ extra u', ∀ v' : V_J, F.Adj u' v' →
      ∀ huv : H.Adj u'.1 v'.1, w ≠ bridgeEndpoint huv := by
    intro u' w hw v' hadjF huv heq
    dsimp only [extra] at hw
    split_ifs at hw with hW hext hemem
    · rw [Finset.mem_singleton.mp hw] at heq
      exact not_isExtremeVertex_bridgeEndpoint huv (heq ▸ (extremeSnoc_spec hm1 hext).2)
    · exact False.elim (Finset.notMem_empty _ hw)
    · have hu'y : u' = y' := Subtype.ext (((Finset.mem_filter.mp hW).2).resolve_right hext)
      subst hu'y
      dsimp only [extraY] at hw
      split_ifs at hw with hy_mem
      · rw [Finset.mem_singleton.mp hw] at heq
        let z' := (hy_nonempty hy_mem).choose
        have hz' := (hy_nonempty hy_mem).choose_spec
        have hnotF : ¬ F.Adj y' z' := fun h ↦
          (Finset.mem_sdiff.mp hz').2 ((SimpleGraph.mem_neighborFinset F y' z').mpr h)
        have hyz : H.Adj y z'.1 :=
          (SimpleGraph.mem_neighborFinset J_simple y' z').mp (Finset.mem_sdiff.mp hz').1
        have hveq : z'.1 = v'.1 := bridgeEndpoint_inj_right hyz huv heq
        have hzu' : z' = v' := Subtype.ext hveq
        exact hnotF (hzu' ▸ hadjF)
      · exact False.elim (Finset.notMem_empty _ hw)
    · exact False.elim (Finset.notMem_empty _ hw)
  have hsum_deg_extra : ∀ u' : V_J, F.degree u' + (extra u').card = r := by
    intro u'
    have hfd := hF_deg u'
    dsimp only [extra]
    by_cases hW : u' ∈ W
    · simp only [hW, ↓reduceDIte] at hfd ⊢
      by_cases hext : IsExtremeVertex k (m' + 3) u'.1
      · simp only [hext, ↓reduceIte]
        split_ifs at hfd ⊢ <;> simp <;> omega
      · have huy : u' = y' := Subtype.ext (((Finset.mem_filter.mp hW).2).resolve_right hext)
        subst huy
        simp only [hext, ↓reduceIte]
        dsimp only [extraY]
        split_ifs at hfd ⊢ <;> simp <;> omega
    · simp only [hW, ↓reduceDIte] at hfd ⊢
      rw [Finset.card_empty]
      omega
  have hcount : ∀ u' : V_J,
      r + 1 ≤ (H.neighborFinset u'.1 ∩ E).card + F.degree u' + (extra u').card := by
    intro u'
    have hde := hsum_deg_extra u'
    by_cases huy : u'.1 = y
    · have hec : (H.neighborFinset u'.1 ∩ E).card = 2 := huy ▸ heCount_y
      omega
    · have hec : (H.neighborFinset u'.1 ∩ E).card = 1 := heCount_ne u'.1 u'.2 huy
      omega
  have hcap : ∀ u' : V_J,
      (2 * r + 1) + (H.neighborFinset u'.1 ∩ E).card +
        ((extra u').filter fun w ↦ ¬ IsExtremeVertex k (m' + 4) w).card ≤
          2 * ((H.neighborFinset u'.1 ∩ E).card + F.degree u' + (extra u').card) := by
    intro u'
    have hde := hsum_deg_extra u'
    by_cases huy : u'.1 = y
    · have hec : (H.neighborFinset u'.1 ∩ E).card = 2 := huy ▸ heCount_y
      have hfilt_le :
          ((extra u').filter fun w ↦ ¬ IsExtremeVertex k (m' + 4) w).card ≤ (extra u').card :=
        Finset.card_filter_le _ _
      have hex_le : (extra u').card ≤ 1 := by
        have huy' : u' = y' := Subtype.ext huy
        subst huy'
        have hy_ext : ¬ IsExtremeVertex k (m' + 3) y'.1 := hy_nonext
        simp only [extra, hyW, ↓reduceDIte, hy_ext, ↓reduceIte, extraY]
        split_ifs <;> simp
      omega
    · have hec : (H.neighborFinset u'.1 ∩ E).card = 1 := heCount_ne u'.1 u'.2 huy
      have hfilt : (extra u').filter (fun w ↦ ¬ IsExtremeVertex k (m' + 4) w) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro w hw
        rw [Finset.mem_filter] at hw
        dsimp only [extra] at hw
        split_ifs at hw with hW hext hemem
        · rw [Finset.mem_singleton.mp hw.1] at hw
          exact hw.2 (extremeSnoc_spec hm1 hext).2
        · exact Finset.notMem_empty _ hw.1
        · exact huy (((Finset.mem_filter.mp hW).2).resolve_right hext)
        · exact Finset.notMem_empty _ hw.1
      rw [hfilt, Finset.card_empty]
      omega
  obtain ⟨D, hD_sec, hD_card⟩ := cliqueConstruct_spec hk E hE_ind hE_noext F hFJ extra
    hextra_mem hextra_disj1 hextra_disj2 hcount hcap
  refine ⟨D, hD_sec, ?_⟩
  have hE_eq_P : E.card = P.card := by
    have hx_not_er : x ∉ P.erase a := fun h ↦ hx_not_P (Finset.mem_of_mem_erase h)
    rw [Finset.card_insert_of_notMem hx_not_er, Finset.card_erase_of_mem ha_P]
    have hP_pos : 1 ≤ P.card := Finset.card_pos.mpr ⟨a, ha_P⟩
    omega
  have hP_card := (oddPerfectCode_card hodd j0).1
  have hpow : 1 ≤ k ^ (m' + 3) := Nat.one_le_pow (m' + 3) k (by omega)
  have hsum : D.card = (k ^ (m' + 3) - E.card) * (r + 1) + 1 := by
    change D.card = ∑ u' : V_J,
      ((H.neighborFinset u'.1 ∩ E).card + F.degree u' + (extra u').card) at hD_card
    rw [hD_card]
    have hsplit := Finset.add_sum_erase Finset.univ
      (fun u' : V_J ↦ (H.neighborFinset u'.1 ∩ E).card + F.degree u' + (extra u').card)
      (Finset.mem_univ y')
    have hy_term : (H.neighborFinset y'.1 ∩ E).card + F.degree y' + (extra y').card = r + 2 := by
      have hde := hsum_deg_extra y'
      have hec : (H.neighborFinset y'.1 ∩ E).card = 2 := heCount_y
      omega
    have hrest : ∑ u' ∈ (Finset.univ : Finset V_J).erase y',
        ((H.neighborFinset u'.1 ∩ E).card + F.degree u' + (extra u').card) =
        ∑ _u' ∈ (Finset.univ : Finset V_J).erase y', (r + 1) := by
      refine Finset.sum_congr rfl fun u' hu' ↦ ?_
      have huy : u'.1 ≠ y := fun h ↦ (Finset.mem_erase.mp hu').1 (Subtype.ext h)
      have hec : (H.neighborFinset u'.1 ∩ E).card = 1 := heCount_ne u'.1 u'.2 huy
      have hde := hsum_deg_extra u'
      omega
    rw [← hsplit, hy_term, hrest, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_fin, smul_eq_mul]
    have hlt : E.card < k ^ (m' + 3) := by
      by_contra hle
      push Not at hle
      nlinarith [hk, hr2]
    have hpos : 1 ≤ k ^ (m' + 3) - E.card := Nat.sub_pos_of_lt hlt
    calc r + 2 + (k ^ (m' + 3) - E.card - 1) * (r + 1)
        = (k ^ (m' + 3) - E.card - 1 + 1) * (r + 1) + 1 := by ring
      _ = (k ^ (m' + 3) - E.card) * (r + 1) + 1 := by rw [Nat.sub_add_cancel hpos]
  have h2D : 2 * D.card = k ^ (m' + 4) + 1 := by
    have h2r : 2 * (r + 1) = k + 1 := by omega
    calc 2 * D.card
        = (k ^ (m' + 3) - E.card) * (2 * (r + 1)) + 2 := by rw [hsum]; ring
      _ = (k ^ (m' + 3) - E.card) * (k + 1) + 2 := by rw [h2r]
      _ = k ^ (m' + 3) * (k + 1) - E.card * (k + 1) + 2 := by rw [Nat.sub_mul]
      _ = k ^ (m' + 3) * (k + 1) - (k ^ (m' + 3) + 1) + 2 := by
          rw [mul_comm E.card (k + 1), hE_eq_P, hP_card]
      _ = k ^ (m' + 4) + 1 := by
          have hkpow : k ^ (m' + 3) * (k + 1) = k ^ (m' + 4) + k ^ (m' + 3) := by
            rw [pow_succ]; ring
          have hpow4 : 1 ≤ k ^ (m' + 4) := Nat.one_le_pow (m' + 4) k (by omega)
          rw [hkpow]
          omega
  have hpow_eq : k ^ (m' + 4) = k ^ (m' + 3 + 1) := congrArg (k ^ ·) (by ring)
  rw [hpow_eq] at h2D
  omega

/-! ### 4. Main Theorem (`thm:k1`) -/

/-- Theorem `thm:k1`: for $k \equiv 1 \pmod 4$ with $k \ge 5$ and $n \ge 3$,
$\gamma_s(S_k^n) = (k^n + 1) / 2$. -/
theorem thm_k1 {k n : ℕ} (hk4 : k % 4 = 1) (hk : 5 ≤ k) (hn : 3 ≤ n) :
    (sierpinskiGraph k n).secureDominationNumber = (k ^ n + 1) / 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm : 2 ≤ m := by omega
  let r := (k - 1) / 2
  have hk_eq : k = 2 * r + 1 := by omega
  have hr : Even r := by
    refine ⟨(k - 1) / 4, ?_⟩
    omega
  have hr2 : 2 ≤ r := by omega
  have hlower : (k ^ (m + 1) + 1) / 2 ≤ (sierpinskiGraph k (m + 1)).secureDominationNumber := by
    have hhalf := lem_half (sierpinskiGraph k (m + 1))
    simpa [Fintype.card_fun, Fintype.card_fin] using hhalf
  have hupper_ex : ∃ D : Finset (Fin (m + 1) → Fin k),
      (sierpinskiGraph k (m + 1)).IsSecureDominatingSet (D : Set (Fin (m + 1) → Fin k)) ∧
      D.card = (k ^ (m + 1) + 1) / 2 := by
    rcases Nat.even_or_odd m with heven | hodd
    · exact thm_k1_even hm heven hr hr2 hk_eq
    · have hm3 : 3 ≤ m := by rcases hodd with ⟨t, rfl⟩; omega
      exact thm_k1_odd hm3 hodd hr hr2 hk_eq
  obtain ⟨D, hD_sec, hD_card⟩ := hupper_ex
  have hupper : (sierpinskiGraph k (m + 1)).secureDominationNumber ≤ (k ^ (m + 1) + 1) / 2 :=
    hD_card ▸
      (sierpinskiGraph k (m + 1)).secureDominationNumber_le_of_isSecureDominatingSet hD_sec
  exact le_antisymm hupper hlower

end Papers.arxiv_2610_28222
