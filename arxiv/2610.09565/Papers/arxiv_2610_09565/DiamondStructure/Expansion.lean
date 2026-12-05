module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan Gutierrez, Grover Ugarte, "Dynamic
   Coloring and Graph Squares of Regular Graphs", arXiv:2610.09565,
   https://arxiv.org/abs/2610.09565. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_09565.DiamondStructure
public import Papers.arxiv_2610_09565.DiamondStructure.Local
public import Papers.arxiv_2610_09565.DiamondStructure.Ring
public import TauCeti.Combinatorics.Graph.Regular

import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Papers.arxiv_2610_09565.DiamondStructure.BoundaryWalk
import Papers.arxiv_2610_09565.DiamondStructure.PortContraction
import TauCeti.Combinatorics.Graph.Connectivity.Component

/-!
# Triangle--Diamond Expansion Case of the Extended Oum Decomposition

This module proves Case 3 of the extended Oum decomposition (`expansion_of_exists_triangle_block`):
if a finite connected claw-free `3`-regular graph `G ≇ K₄` has at least one triangle block in
`triGraph G`, then `G` is a triangle--diamond expansion of a finite connected cubic multigraph `H`
whose loops are replaced by nonempty strings of diamonds.

## Main declarations

- `Papers.arxiv_2610_09565.expansion_of_exists_triangle_block`: triangle--diamond contraction case
  of `prop:oum-extended`.

## Source correspondence

Corresponds to the contraction construction in
`sections/cubic.tex` (lines 168--183).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_09565

open SimpleGraph
open scoped Graph

section ExpansionCase

open Internal

private lemma expansion_of_portContractData {V : Type*} {G : SimpleGraph V}
    (hconn : G.Connected) (hHasTri : ∃ C : (triGraph G).ConnectedComponent, C.supp.ncard = 3)
    (d : PortContractData G) :
    ∃ (α β : Type) (H : Graph α β)
      (srcPort tgtPort : E(H) → V(H) × Fin 3) (diamondCount : E(H) → ℕ),
      Finite V(H) ∧ Finite E(H) ∧ H.Connected ∧ (∀ x ∈ V(H), H.degree x = 3) ∧
        IsTriangleDiamondExpansion G H srcPort tgtPort diamondCount := by
  classical
  have hstep_flip : ∀ k y, d.step^[k] (flipEnd y) = flipEnd (d.stepInv^[k] y) := fun k y ↦ by
    induction k generalizing y with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
        show d.step (flipEnd y) = flipEnd (d.stepInv y) by simp [PortContractData.step,
          PortContractData.stepInv], ih]
  have hinv_step_cancel : ∀ k y, d.stepInv^[k] (d.step^[k] y) = y := fun k y ↦ by
    induction k generalizing y with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply, ih, d.hstepInv_left]
  have hconj_ret : ∀ x : DiaComp G × Bool,
      let y0 : Boundary G := .inr (x.1, !x.2)
      let k := d.retLen y0
      ∃ q : TriComp G × Fin 3,
        d.step^[k] y0 = .inl q ∧
        d.step^[k] (.inl q) = .inr x ∧
        (∀ j, 1 ≤ j → j < k → ¬ (d.step^[j] (.inl q)).isLeft) := by
    intro x
    let y0 : Boundary G := .inr (x.1, !x.2)
    let k := d.retLen y0
    have hL : (d.step^[k] y0).isLeft := d.hretLen_left y0
    cases hq : d.step^[k] y0 with
    | inr _ => rw [hq] at hL; simp at hL
    | inl q =>
      refine ⟨q, hq, ?_, fun j hj1 hjk hLj ↦ ?_⟩
      · have h1 := hstep_flip k (.inl q)
        have h3 : d.stepInv^[k] (.inl q) = y0 := by rw [← hq]; exact hinv_step_cancel k y0
        change d.step^[k] (.inl q) = flipEnd (d.stepInv^[k] (.inl q)) at h1
        rw [h3] at h1; simpa [y0, flipEnd] using h1
      · change j < k at hjk
        have h1 : d.step^[j] (.inl q) = flipEnd (d.step^[k - j] y0) := by
          have hsp : d.step^[k] y0 = d.step^[j] (d.step^[k - j] y0) := by
            rw [← Function.iterate_add_apply, show j + (k - j) = k by omega]
          rw [hq] at hsp
          have h4 : d.stepInv^[j] (.inl q) = d.step^[k - j] y0 := by
            rw [hsp, hinv_step_cancel]
          have h5 : d.step^[j] (.inl q) = flipEnd (d.stepInv^[j] (.inl q)) := by
            simpa [flipEnd] using hstep_flip j (.inl q)
          rw [h5, h4]
        rw [h1] at hLj
        have hnot : ¬ (d.step^[k - j] y0).isLeft := d.hretLen_min y0 (k - j) (by omega) (by omega)
        cases hval : d.step^[k - j] y0 with
        | inl _ => rw [hval] at hnot; simp at hnot
        | inr _ => simp [hval, flipEnd] at hLj
  have hex_chain_of_dia : ∀ x : DiaComp G × Bool,
      ∃! pk : (TriComp G × Fin 3) × ℕ,
        1 ≤ pk.2 ∧ pk.2 < d.retLen (.inl pk.1) ∧ d.step^[pk.2] (.inl pk.1) = .inr x := by
    intro x
    obtain ⟨q, _, hq_d, hq_min⟩ := hconj_ret x
    let k := d.retLen (.inr (x.1, !x.2))
    have hk_pos : 0 < k := d.hretLen_pos (.inr (x.1, !x.2))
    have hk_lt : k < d.retLen (.inl q) := by
      by_contra hle; push Not at hle
      rcases lt_or_eq_of_le hle with hlt | heq
      · exact (hq_min (d.retLen (.inl q)) (d.hretLen_pos (.inl q)) hlt) (d.hretLen_left (.inl q))
      · have hL : (d.step^[d.retLen (.inl q)] (.inl q)).isLeft := d.hretLen_left (.inl q)
        rw [heq, hq_d] at hL; simp at hL
    refine ⟨⟨q, k⟩, ⟨hk_pos, hk_lt, hq_d⟩, ?_⟩
    rintro ⟨p', k'⟩ ⟨hk'1, hk'lt, hp'⟩
    have huniq_step : ∀ a b p₁ p₂,
        1 ≤ a → a < d.retLen (.inl p₁) → 1 ≤ b → b < d.retLen (.inl p₂) →
        d.step^[a] (.inl p₁) = d.step^[b] (.inl p₂) → p₁ = p₂ ∧ a = b := by
      intro a b p₁ p₂ ha1 halt hb1 hblt hab
      wlog hle : a ≤ b generalizing a b p₁ p₂
      · obtain ⟨h1, h2⟩ := this b a p₂ p₁ hb1 hblt ha1 halt hab.symm (le_of_not_ge hle)
        exact ⟨h1.symm, h2.symm⟩
      by_cases heq : a = b
      · subst heq
        exact ⟨Sum.inl.inj ((Function.Injective.iterate d.hstep_inj a) hab), rfl⟩
      · have hsplit : d.step^[b] (.inl p₂) = d.step^[a] (d.step^[b - a] (.inl p₂)) := by
          rw [← Function.iterate_add_apply, show a + (b - a) = b by omega]
        rw [hsplit] at hab
        have hinj := (Function.Injective.iterate d.hstep_inj a) hab
        have hnot : ¬ (d.step^[b - a] (.inl p₂)).isLeft :=
          d.hretLen_min (.inl p₂) (b - a) (by omega) (by omega)
        rw [← hinj] at hnot; simp at hnot
    obtain ⟨h1, h2⟩ := huniq_step k k' q p' hk_pos hk_lt hk'1 hk'lt (hq_d.trans hp'.symm)
    exact Prod.ext h1.symm h2.symm
  have hdia_pair_chain : ∀ D : DiaComp G,
      let pk1 := (hex_chain_of_dia (D, false)).choose
      let pk2 := (hex_chain_of_dia (D, true)).choose
      pk2.1 = d.portEnd pk1.1 ∧ pk1.2 + pk2.2 = d.retLen (.inl pk1.1) := by
    intro D
    let pk1 := (hex_chain_of_dia (D, false)).choose
    have h1 : 1 ≤ pk1.2 ∧ pk1.2 < d.retLen (.inl pk1.1) ∧
        d.step^[pk1.2] (.inl pk1.1) = .inr (D, false) :=
      (hex_chain_of_dia (D, false)).choose_spec.1
    have hrev : d.step^[d.retLen (.inl pk1.1) - pk1.2] (.inl (d.portEnd pk1.1)) =
        flipEnd (d.step^[d.retLen (.inl pk1.1) - (d.retLen (.inl pk1.1) - pk1.2)] (.inl pk1.1)) :=
      (d.hchain_rev pk1.1).2 (d.retLen (.inl pk1.1) - pk1.2) (by omega) (by omega)
    rw [show d.retLen (.inl pk1.1) - (d.retLen (.inl pk1.1) - pk1.2) = pk1.2 by omega,
      h1.2.2] at hrev
    have h2_mem : 1 ≤ d.retLen (.inl pk1.1) - pk1.2 ∧
        d.retLen (.inl pk1.1) - pk1.2 < d.retLen (.inl (d.portEnd pk1.1)) ∧
        d.step^[d.retLen (.inl pk1.1) - pk1.2] (.inl (d.portEnd pk1.1)) = .inr (D, true) := by
      rw [d.hportEnd_retLen]; exact ⟨by omega, by omega, by simpa [flipEnd] using hrev⟩
    have h2_eq := (hex_chain_of_dia (D, true)).choose_spec.2
      (d.portEnd pk1.1, d.retLen (.inl pk1.1) - pk1.2) h2_mem
    change (hex_chain_of_dia (D, true)).choose.1 = d.portEnd pk1.1 ∧
      pk1.2 + (hex_chain_of_dia (D, true)).choose.2 = d.retLen (.inl pk1.1)
    rw [← h2_eq]; exact ⟨rfl, by omega⟩
  have hidx_succ_lt : ∀ n : TriangleDiamondNode d.H d.diamondCount,
      n.idx + 1 < d.retLen (.inl (d.srcRaw n.edge)) := fun n ↦ by
    have := n.idx_lt; dsimp only [PortContractData.diamondCount] at this; omega
  let edgeNodeToDia : TriangleDiamondNode d.H d.diamondCount → DiaComp G × Bool := fun node ↦
    ((d.hchain_rev (d.srcRaw node.edge)).1 (node.idx + 1) (by omega) (hidx_succ_lt node)).choose
  have hedgeNodeToDia_spec : ∀ node : TriangleDiamondNode d.H d.diamondCount,
      d.step^[node.idx + 1] (.inl (d.srcRaw node.edge)) = .inr (edgeNodeToDia node) := fun node ↦
    ((d.hchain_rev (d.srcRaw node.edge)).1 (node.idx + 1) (by omega)
      (hidx_succ_lt node)).choose_spec
  have hnode_eq_of_eq : ∀ n₁ n₂ : TriangleDiamondNode d.H d.diamondCount,
      n₁.edge = n₂.edge → n₁.idx = n₂.idx → edgeNodeToDia n₁ = edgeNodeToDia n₂ :=
    fun n₁ n₂ he hi ↦ by
      have h1 := hedgeNodeToDia_spec n₁
      have h2 := hedgeNodeToDia_spec n₂
      rw [he, hi] at h1
      exact Sum.inr.inj (h1.symm.trans h2)
  let φV : (V(d.H) × Fin 3) ⊕ TriangleDiamondNode d.H d.diamondCount → V := Sum.elim
    (fun ⟨C, i⟩ ↦ d.triVert (d.eTri C.1) i)
    (fun node ↦ let p := edgeNodeToDia node; d.diaVert p.1 (diaBoolVert p.2 node.vert))
  have hmk_comp : ∀ v C, v ∈ (C : (triGraph G).ConnectedComponent).supp →
      (triGraph G).connectedComponentMk v = C := fun _ _ h ↦
    (ConnectedComponent.mem_supp_iff _ _).mp h
  have hnode_comp_inj : ∀ n₁ n₂ : TriangleDiamondNode d.H d.diamondCount,
      (edgeNodeToDia n₁).1 = (edgeNodeToDia n₂).1 →
      n₁.edge = n₂.edge ∧ n₁.idx = n₂.idx := by
    intro n₁ n₂ hD
    let D := (edgeNodeToDia n₁).1
    have hs1 := hedgeNodeToDia_spec n₁
    have hs2 := hedgeNodeToDia_spec n₂
    have hn1_lt : n₁.idx + 1 < d.retLen (.inl (d.srcRaw n₁.edge)) := by
      have := n₁.idx_lt; dsimp only [PortContractData.diamondCount] at this; omega
    have hn2_lt : n₂.idx + 1 < d.retLen (.inl (d.srcRaw n₂.edge)) := by
      have := n₂.idx_lt; dsimp only [PortContractData.diamondCount] at this; omega
    by_cases hb : (edgeNodeToDia n₁).2 = (edgeNodeToDia n₂).2
    · have hd_eq : edgeNodeToDia n₁ = edgeNodeToDia n₂ := Prod.ext hD hb
      have heq1 := (hex_chain_of_dia (edgeNodeToDia n₁)).choose_spec.2
        (d.srcRaw n₁.edge, n₁.idx + 1) ⟨by dsimp only; omega, hn1_lt, hs1⟩
      have heq2 := (hex_chain_of_dia (edgeNodeToDia n₁)).choose_spec.2
        (d.srcRaw n₂.edge, n₂.idx + 1) ⟨by dsimp only; omega, hn2_lt, by rw [hs2, hd_eq]⟩
      have hpair := heq1.trans heq2.symm
      have hsrc : d.srcRaw n₁.edge = d.srcRaw n₂.edge := congrArg Prod.fst hpair
      have hidx : n₁.idx = n₂.idx := by have := congrArg Prod.snd hpair; omega
      exact ⟨d.hsrcRaw_inj n₁.edge n₂.edge hsrc, hidx⟩
    · exfalso
      have hd2_eq : edgeNodeToDia n₂ = (D, !(edgeNodeToDia n₁).2) := by
        ext1; · exact hD.symm
        · cases b1 : (edgeNodeToDia n₁).2 <;> cases b2 : (edgeNodeToDia n₂).2
          exacts [absurd (b1.trans b2.symm) hb, rfl, rfl, absurd (b1.trans b2.symm) hb]
      have hpc := hdia_pair_chain D
      have hu1 : (d.srcRaw n₁.edge, n₁.idx + 1) =
          (hex_chain_of_dia (D, (edgeNodeToDia n₁).2)).choose :=
        (hex_chain_of_dia (D, (edgeNodeToDia n₁).2)).choose_spec.2
          (d.srcRaw n₁.edge, n₁.idx + 1) ⟨by dsimp only; omega, hn1_lt, by simpa [D] using hs1⟩
      have hu2 : (d.srcRaw n₂.edge, n₂.idx + 1) =
          (hex_chain_of_dia (D, !(edgeNodeToDia n₁).2)).choose :=
        (hex_chain_of_dia (D, !(edgeNodeToDia n₁).2)).choose_spec.2
          (d.srcRaw n₂.edge, n₂.idx + 1) ⟨by dsimp only; omega, hn2_lt, by simpa [hd2_eq] using hs2⟩
      cases hb1 : (edgeNodeToDia n₁).2
      · rw [hb1] at hu1 hu2
        have heq_src : d.srcRaw n₂.edge = d.portEnd (d.srcRaw n₁.edge) := by
          have hpc1 := hpc.1; rw [← hu1, ← hu2] at hpc1; exact hpc1
        exact d.hsrc_ne_tgtRaw n₂.edge n₁.edge heq_src
      · rw [hb1] at hu1 hu2
        have heq_src : d.srcRaw n₁.edge = d.portEnd (d.srcRaw n₂.edge) := by
          have hpc1 := hpc.1; rw [← hu1, ← hu2] at hpc1; exact hpc1
        exact d.hsrc_ne_tgtRaw n₁.edge n₂.edge heq_src
  have hφV_inj : Function.Injective φV := by
    intro x y hxy
    have hcomp_eq : (triGraph G).connectedComponentMk (φV x) =
        (triGraph G).connectedComponentMk (φV y) := by rw [hxy]
    rcases x with ⟨⟨cx, _⟩, ix⟩ | nx <;> rcases y with ⟨⟨cy, _⟩, iy⟩ | ny
    · have hx := hmk_comp _ _ (d.htri_mem (d.eTri cx) ix)
      have hy := hmk_comp _ _ (d.htri_mem (d.eTri cy) iy)
      have hcx : cx = cy := d.eTri.injective (Subtype.ext (hx.symm.trans (hcomp_eq.trans hy)))
      subst hcx
      have hixy : ix = iy := d.htri_inj (d.eTri cx) hxy
      subst hixy; rfl
    · exfalso
      have hx := hmk_comp _ _ (d.htri_mem (d.eTri cx) ix)
      have hy := hmk_comp _ _
        (d.hdia_mem (edgeNodeToDia ny).1 (diaBoolVert (edgeNodeToDia ny).2 ny.vert))
      exact (edgeNodeToDia ny).1.2 ((hx.symm.trans (hcomp_eq.trans hy)) ▸ (d.eTri cx).2)
    · exfalso
      have hx := hmk_comp _ _
        (d.hdia_mem (edgeNodeToDia nx).1 (diaBoolVert (edgeNodeToDia nx).2 nx.vert))
      have hy := hmk_comp _ _ (d.htri_mem (d.eTri cy) iy)
      exact (edgeNodeToDia nx).1.2 ((hx.symm.trans (hcomp_eq.trans hy)).symm ▸ (d.eTri cy).2)
    · have hD : (edgeNodeToDia nx).1 = (edgeNodeToDia ny).1 := by
        have hx := hmk_comp _ _
          (d.hdia_mem (edgeNodeToDia nx).1 (diaBoolVert (edgeNodeToDia nx).2 nx.vert))
        have hy := hmk_comp _ _
          (d.hdia_mem (edgeNodeToDia ny).1 (diaBoolVert (edgeNodeToDia ny).2 ny.vert))
        exact Subtype.ext (hx.symm.trans (hcomp_eq.trans hy))
      obtain ⟨he, hidx⟩ := hnode_comp_inj nx ny hD
      have hd_eq := hnode_eq_of_eq nx ny he hidx
      have hv : nx.vert = ny.vert := by
        change d.diaVert (edgeNodeToDia nx).1 (diaBoolVert (edgeNodeToDia nx).2 nx.vert) =
          d.diaVert (edgeNodeToDia ny).1 (diaBoolVert (edgeNodeToDia ny).2 ny.vert) at hxy
        rw [hd_eq] at hxy
        have hdv := d.hdia_inj (edgeNodeToDia ny).1 hxy
        rw [← congrArg Prod.snd hd_eq] at hdv
        exact diaBoolVert_inj _ hdv
      exact congrArg Sum.inr (TriangleDiamondNode.ext he hidx hv)
  have hφV_surj : Function.Surjective φV := by
    intro v
    let C := (triGraph G).connectedComponentMk v
    have hvC : v ∈ C.supp := (ConnectedComponent.mem_supp_iff _ _).mpr rfl
    by_cases hC : C.supp.ncard = 3
    · let C' : TriComp G := ⟨C, hC⟩
      have hv' : v ∈ ({(d.triData C hC).v0, (d.triData C hC).v1,
          (d.triData C hC).v2} : Set V) := (d.triData C hC).supp_eq ▸ hvC
      have hfind : ∃ i : Fin 3, d.triVert C' i = v := by
        rcases hv' with h0 | h1 | h2
        exacts [⟨0, h0.symm⟩, ⟨1, h1.symm⟩, ⟨2, h2.symm⟩]
      obtain ⟨i, hi⟩ := hfind
      exact ⟨.inl (⟨d.eTri.symm C', Set.mem_univ _⟩, i), by
        change d.triVert (d.eTri (d.eTri.symm C')) i = v
        rw [d.eTri.apply_symm_apply]; exact hi⟩
    · let D' : DiaComp G := ⟨C, hC⟩
      let pk1 := (hex_chain_of_dia (D', false)).choose
      let pk2 := (hex_chain_of_dia (D', true)).choose
      have hpc : pk2.1 = d.portEnd pk1.1 ∧ pk1.2 + pk2.2 = d.retLen (.inl pk1.1) :=
        hdia_pair_chain D'
      have h1 : 1 ≤ pk1.2 ∧ pk1.2 < d.retLen (.inl pk1.1) ∧
          d.step^[pk1.2] (.inl pk1.1) = .inr (D', false) :=
        (hex_chain_of_dia (D', false)).choose_spec.1
      have h2 : 1 ≤ pk2.2 ∧ pk2.2 < d.retLen (.inl pk2.1) ∧
          d.step^[pk2.2] (.inl pk2.1) = .inr (D', true) :=
        (hex_chain_of_dia (D', true)).choose_spec.1
      have hpk_node : ∃ (node0 : TriangleDiamondNode d.H d.diamondCount) (b0 : Bool),
          edgeNodeToDia node0 = (D', b0) ∧ node0.vert = 0 := by
        obtain ⟨e, he⟩ := (d.hport_unique_edge pk1.1).exists
        rcases he with hp1 | hp1
        · have hlt1 : pk1.2 - 1 < d.diamondCount e := by
            dsimp only [PortContractData.diamondCount]; rw [← hp1]; omega
          refine ⟨⟨e, pk1.2 - 1, 0, hlt1⟩, false, ?_, rfl⟩
          have hs := hedgeNodeToDia_spec ⟨e, pk1.2 - 1, 0, hlt1⟩
          rw [show pk1.2 - 1 + 1 = pk1.2 by omega, ← hp1, h1.2.2] at hs
          exact Sum.inr.inj hs.symm
        · have hp2 : pk2.1 = d.srcRaw e := by
            rw [hpc.1, hp1]; exact d.portEnd_invol (d.srcRaw e)
          have hlt2 : pk2.2 - 1 < d.diamondCount e := by
            dsimp only [PortContractData.diamondCount]; rw [← hp2]; omega
          refine ⟨⟨e, pk2.2 - 1, 0, hlt2⟩, true, ?_, rfl⟩
          have hs := hedgeNodeToDia_spec ⟨e, pk2.2 - 1, 0, hlt2⟩
          rw [show pk2.2 - 1 + 1 = pk2.2 by omega, ← hp2, h2.2.2] at hs
          exact Sum.inr.inj hs.symm
      obtain ⟨⟨e, idx, _, hlt⟩, b0, hnode_eq, _⟩ := hpk_node
      have hv' : v ∈ ({(d.diaData D'.1 D'.2).d0, (d.diaData D'.1 D'.2).d1,
          (d.diaData D'.1 D'.2).d2, (d.diaData D'.1 D'.2).d3} : Set V) :=
        (d.diaData D'.1 D'.2).supp_eq ▸ hvC
      have hfind : ∃ vert : Fin 4, d.diaVert D' (diaBoolVert b0 vert) = v := by
        cases b0
        · rcases hv' with h0 | h1 | h2 | h3
          exacts [⟨0, h0.symm⟩, ⟨1, h1.symm⟩, ⟨2, h2.symm⟩, ⟨3, h3.symm⟩]
        · rcases hv' with h0 | h1 | h2 | h3
          exacts [⟨3, h0.symm⟩, ⟨1, h1.symm⟩, ⟨2, h2.symm⟩, ⟨0, h3.symm⟩]
      obtain ⟨vert, hvert⟩ := hfind
      refine ⟨.inr ⟨e, idx, vert, hlt⟩, ?_⟩
      have hnd := hnode_eq_of_eq ⟨e, idx, vert, hlt⟩ ⟨e, idx, 0, hlt⟩ rfl rfl
      change d.diaVert (edgeNodeToDia ⟨e, idx, vert, hlt⟩).1
        (diaBoolVert (edgeNodeToDia ⟨e, idx, vert, hlt⟩).2 vert) = v
      rw [hnd, hnode_eq]; exact hvert
  have hend_of_adj_not : ∀ (n : TriangleDiamondNode d.H d.diamondCount) (w : V),
      w ∉ (edgeNodeToDia n).1.1.supp → G.Adj (φV (.inr n)) w → n.vert = 0 ∨ n.vert = 3 := by
    intro n w hw hadj
    by_contra hmid
    have h12 := diaBoolVert_mid (edgeNodeToDia n).2 (fun h ↦ hmid (Or.inl h))
      (fun h ↦ hmid (Or.inr h))
    exact hw (d.hdia_mid_no_ext (edgeNodeToDia n).1 _ _ h12 hadj)
  have hmap_inl_inr : ∀ (c : Fin d.N) (i : Fin 3) (ny : TriangleDiamondNode d.H d.diamondCount),
      (triangleDiamondGraph d.H d.srcPort d.tgtPort d.diamondCount).Adj
        (.inl (⟨c, Set.mem_univ _⟩, i)) (.inr ny) ↔
        G.Adj (φV (.inl (⟨c, Set.mem_univ _⟩, i))) (φV (.inr ny)) := by
    intro c i ny
    let C := d.eTri c
    rw [triangleDiamondGraph_adj_inl_inr]
    constructor
    · rintro (⟨hp, h0, hv0⟩ | ⟨hp, hlast, hv3⟩)
      · have h1 : C = (d.srcRaw ny.edge).1 :=
          congrArg d.eTri (Subtype.ext_iff.mp (congrArg Prod.fst hp))
        have h2 : i = (d.srcRaw ny.edge).2 := congrArg Prod.snd hp
        have hs := hedgeNodeToDia_spec ny
        rw [h0, zero_add, Function.iterate_one] at hs
        change d.mate (.inl (d.srcRaw ny.edge)) = .inr (edgeNodeToDia ny) at hs
        have hadj := d.hextV_adj (.inl (d.srcRaw ny.edge))
        rw [← d.hmate_toV, hs] at hadj
        have hvert : diaBoolVert (edgeNodeToDia ny).2 ny.vert =
            diaEndIdx (edgeNodeToDia ny).2 := by rw [hv0]; cases (edgeNodeToDia ny).2 <;> rfl
        change G.Adj (d.triVert C i)
          (d.diaVert (edgeNodeToDia ny).1 (diaBoolVert (edgeNodeToDia ny).2 ny.vert))
        rw [h1, h2, hvert]; exact hadj
      · have h1 : C = (d.tgtRaw ny.edge).1 := by
          have hc := Subtype.ext_iff.mp (congrArg Prod.fst hp)
          rw [d.tgtRaw_eq]; exact congrArg d.eTri hc
        have h2 : i = (d.tgtRaw ny.edge).2 := by
          have hi := congrArg Prod.snd hp; rw [d.tgtRaw_eq]; exact hi
        have hstep_last : d.step (.inr (edgeNodeToDia ny)) = .inl (d.tgtRaw ny.edge) := by
          have hs := hedgeNodeToDia_spec ny
          have hr : ny.idx + 1 + 1 = d.retLen (.inl (d.srcRaw ny.edge)) := by
            dsimp only [PortContractData.diamondCount] at hlast; omega
          have hm : d.step^[d.retLen (.inl (d.srcRaw ny.edge))] (.inl (d.srcRaw ny.edge)) =
              .inl (d.portEnd (d.srcRaw ny.edge)) := d.hportEnd_inl (d.srcRaw ny.edge)
          rw [← hr, Function.iterate_succ_apply', hs] at hm
          exact hm
        change d.mate (.inr ((edgeNodeToDia ny).1, !(edgeNodeToDia ny).2)) =
          .inl (d.tgtRaw ny.edge) at hstep_last
        have hadj := d.hextV_adj (.inr ((edgeNodeToDia ny).1, !(edgeNodeToDia ny).2))
        rw [← d.hmate_toV, hstep_last] at hadj
        have hvert : diaBoolVert (edgeNodeToDia ny).2 ny.vert =
            diaEndIdx (!(edgeNodeToDia ny).2) := by rw [hv3]; cases (edgeNodeToDia ny).2 <;> rfl
        change G.Adj (d.triVert C i)
          (d.diaVert (edgeNodeToDia ny).1 (diaBoolVert (edgeNodeToDia ny).2 ny.vert))
        rw [h1, h2, hvert]; exact hadj.symm
    · intro hadj
      have hnot : d.toV (.inl (C, i)) ∉ (edgeNodeToDia ny).1.1.supp := fun hmem ↦
        (edgeNodeToDia ny).1.2
          (((hmk_comp _ _ hmem).symm.trans (hmk_comp _ _ (d.htri_mem C i))) ▸ C.2)
      rcases hend_of_adj_not ny _ hnot hadj.symm with hv0 | hv3
      · have hvert : diaBoolVert (edgeNodeToDia ny).2 ny.vert =
            diaEndIdx (edgeNodeToDia ny).2 := by rw [hv0]; cases (edgeNodeToDia ny).2 <;> rfl
        have hadj' : G.Adj (d.toV (.inr (edgeNodeToDia ny))) (d.toV (.inl (C, i))) := by
          change G.Adj (φV (.inl (⟨c, Set.mem_univ _⟩, i)))
            (d.diaVert (edgeNodeToDia ny).1 (diaBoolVert (edgeNodeToDia ny).2 ny.vert)) at hadj
          rw [hvert] at hadj; exact hadj.symm
        have hnot_c : d.toV (.inr (edgeNodeToDia ny)) ∉ C.1.supp := fun hmem ↦ by
          have h2 := hmk_comp _ _ (d.hdia_mem (edgeNodeToDia ny).1
            (diaEndIdx (edgeNodeToDia ny).2))
          exact (edgeNodeToDia ny).1.2 ((h2.symm.trans (hmk_comp _ _ hmem)) ▸ C.2)
        have hmate : d.mate (.inr (edgeNodeToDia ny)) = .inl (C, i) :=
          d.hmate_eq_of_toV_extV
            (d.hextDia_uniq (edgeNodeToDia ny).1 (edgeNodeToDia ny).2 _ hadj' hnot)
            (d.hextTri_uniq C i _ hadj'.symm hnot_c).symm
        have hprev : flipEnd (d.step^[ny.idx] (.inl (d.srcRaw ny.edge))) = .inl (C, i) := by
          have hs := hedgeNodeToDia_spec ny; rw [Function.iterate_succ_apply'] at hs
          simpa [PortContractData.step, stepOf, d.hmate_invol] using
            (congrArg d.mate hs).trans hmate
        have hidx0 : ny.idx = 0 := by
          by_contra hpos
          have hlt : ny.idx < d.retLen (.inl (d.srcRaw ny.edge)) := by
            have := ny.idx_lt; dsimp only [PortContractData.diamondCount] at this; omega
          obtain ⟨_, hd'⟩ : ∃ x, d.step^[ny.idx] (.inl (d.srcRaw ny.edge)) = .inr x :=
            (d.hchain_rev (d.srcRaw ny.edge)).1 ny.idx (Nat.pos_of_ne_zero hpos) hlt
          rw [hd'] at hprev; simp [flipEnd] at hprev
        rw [hidx0, Function.iterate_zero_apply] at hprev
        have hsrc_c : (C, i) = d.srcRaw ny.edge := (Sum.inl.inj hprev).symm
        have h1 : c = (d.srcFin ny.edge).1 := d.eTri.injective (congrArg Prod.fst hsrc_c)
        have h2 := congrArg Prod.snd hsrc_c
        exact Or.inl ⟨Prod.ext (Subtype.ext h1) h2, hidx0, hv0⟩
      · have hvert : diaBoolVert (edgeNodeToDia ny).2 ny.vert =
            diaEndIdx (!(edgeNodeToDia ny).2) := by rw [hv3]; cases (edgeNodeToDia ny).2 <;> rfl
        have hadj' : G.Adj (d.toV (.inr ((edgeNodeToDia ny).1, !(edgeNodeToDia ny).2)))
            (d.toV (.inl (C, i))) := by
          change G.Adj (φV (.inl (⟨c, Set.mem_univ _⟩, i)))
            (d.diaVert (edgeNodeToDia ny).1 (diaBoolVert (edgeNodeToDia ny).2 ny.vert)) at hadj
          rw [hvert] at hadj; exact hadj.symm
        have hnot_c : d.toV (.inr ((edgeNodeToDia ny).1, !(edgeNodeToDia ny).2)) ∉ C.1.supp :=
          fun hmem ↦ by
            have h2 := hmk_comp _ _ (d.hdia_mem (edgeNodeToDia ny).1
              (diaEndIdx (!(edgeNodeToDia ny).2)))
            exact (edgeNodeToDia ny).1.2 ((h2.symm.trans (hmk_comp _ _ hmem)) ▸ C.2)
        have hmate : d.mate (.inr ((edgeNodeToDia ny).1, !(edgeNodeToDia ny).2)) = .inl (C, i) :=
          d.hmate_eq_of_toV_extV
            (d.hextDia_uniq (edgeNodeToDia ny).1 (!(edgeNodeToDia ny).2) _ hadj' hnot)
            (d.hextTri_uniq C i _ hadj'.symm hnot_c).symm
        have hnext : d.step^[ny.idx + 2] (.inl (d.srcRaw ny.edge)) = .inl (C, i) := by
          rw [Function.iterate_succ_apply', hedgeNodeToDia_spec ny]; exact hmate
        have hret_eq : d.retLen (.inl (d.srcRaw ny.edge)) = ny.idx + 2 :=
          Nat.le_antisymm
            (d.hretLen_find_min _ _ (by omega)
              (by change (d.step^[ny.idx + 2] _).isLeft; rw [hnext]; simp))
            (by have := ny.idx_lt; dsimp only [PortContractData.diamondCount] at this; omega)
        have htgt_eq : (C, i) = d.tgtRaw ny.edge := by
          have hm : d.step^[d.retLen (.inl (d.srcRaw ny.edge))] (.inl (d.srcRaw ny.edge)) =
              .inl (d.tgtRaw ny.edge) := d.hportEnd_inl (d.srcRaw ny.edge)
          rw [hret_eq, hnext] at hm
          exact Sum.inl.inj hm
        rw [d.tgtRaw_eq] at htgt_eq
        have h1 : c = (d.tgtFin ny.edge).1 := d.eTri.injective (congrArg Prod.fst htgt_eq)
        have h2 := congrArg Prod.snd htgt_eq
        exact Or.inr ⟨Prod.ext (Subtype.ext h1) h2,
          by dsimp only [PortContractData.diamondCount]; omega, hv3⟩
  have hmap_adj : ∀ x y, (triangleDiamondGraph d.H d.srcPort d.tgtPort d.diamondCount).Adj x y ↔
      G.Adj (φV x) (φV y) := by
    have hdia_adj_iff : ∀ D b u v, diamondGraph.Adj u v ↔
        G.Adj (d.diaVert D (diaBoolVert b u)) (d.diaVert D (diaBoolVert b v)) := fun D b u v ↦
      diamond_adj_bool_iff (d.diaData D.1 D.2).a01 (d.diaData D.1 D.2).a02
        (d.diaData D.1 D.2).a12 (d.diaData D.1 D.2).a13 (d.diaData D.1 D.2).a23
        (d.diaData D.1 D.2).na03 b u v
    intro x y
    rcases x with ⟨⟨cx, _⟩, ix⟩ | nx <;> rcases y with ⟨⟨cy, _⟩, iy⟩ | ny
    · rw [triangleDiamondGraph_adj_inl_inl]
      have hadj_zero : ∀ e : E(d.H), d.diamondCount e = 0 →
          G.Adj (d.triVert (d.srcRaw e).1 (d.srcRaw e).2)
            (d.triVert (d.tgtRaw e).1 (d.tgtRaw e).2) := fun e he0 ↦ by
        have hr1 : d.retLen (.inl (d.srcRaw e)) = 1 := by
          have := d.hretLen_pos (.inl (d.srcRaw e))
          dsimp only [PortContractData.diamondCount] at he0; omega
        have hm := d.hportEnd_inl (d.srcRaw e); rw [hr1, Function.iterate_one] at hm
        change d.mate (.inl (d.srcRaw e)) = .inl (d.portEnd (d.srcRaw e)) at hm
        have hadj := d.hextV_adj (.inl (d.srcRaw e)); rw [← d.hmate_toV, hm] at hadj
        exact hadj
      constructor
      · rintro ⟨_, ⟨hC, hi⟩ | ⟨e, he0, ⟨hs, ht⟩ | ⟨ht, hs⟩⟩⟩
        · have hCeq : cx = cy := Subtype.ext_iff.mp hC
          subst hCeq
          let C := d.eTri cx
          fin_cases ix <;> fin_cases iy <;> simp at hi <;>
            simp only [φV, Sum.elim_inl, PortContractData.triVert, triVertOf]
          exacts [(d.triData C.1 C.2).a01, (d.triData C.1 C.2).a02,
            (d.triData C.1 C.2).a01.symm, (d.triData C.1 C.2).a12,
            (d.triData C.1 C.2).a02.symm, (d.triData C.1 C.2).a12.symm]
        · have hcx : d.eTri cx = (d.srcRaw e).1 :=
            congrArg d.eTri (Subtype.ext_iff.mp (congrArg Prod.fst hs))
          have hcy : d.eTri cy = (d.tgtRaw e).1 := by
            have := Subtype.ext_iff.mp (congrArg Prod.fst ht)
            rw [d.tgtRaw_eq]; exact congrArg d.eTri this
          have hix : ix = (d.srcRaw e).2 := congrArg Prod.snd hs
          have hiy : iy = (d.tgtRaw e).2 := by
            have := congrArg Prod.snd ht; rw [d.tgtRaw_eq]; exact this
          change G.Adj (d.triVert (d.eTri cx) ix) (d.triVert (d.eTri cy) iy)
          rw [hcx, hcy, hix, hiy]; exact hadj_zero e he0
        · have hcx : d.eTri cx = (d.tgtRaw e).1 := by
            have := Subtype.ext_iff.mp (congrArg Prod.fst ht)
            rw [d.tgtRaw_eq]; exact congrArg d.eTri this
          have hcy : d.eTri cy = (d.srcRaw e).1 :=
            congrArg d.eTri (Subtype.ext_iff.mp (congrArg Prod.fst hs))
          have hix : ix = (d.tgtRaw e).2 := by
            have := congrArg Prod.snd ht; rw [d.tgtRaw_eq]; exact this
          have hiy : iy = (d.srcRaw e).2 := congrArg Prod.snd hs
          change G.Adj (d.triVert (d.eTri cx) ix) (d.triVert (d.eTri cy) iy)
          rw [hcx, hcy, hix, hiy]; exact (hadj_zero e he0).symm
      · intro hadj
        have hne : ((⟨cx, Set.mem_univ _⟩, ix) : V(d.H) × Fin 3) ≠
            (⟨cy, Set.mem_univ _⟩, iy) := fun h ↦
          hadj.ne (congrArg (fun p ↦ φV (.inl p)) h)
        refine ⟨hne, ?_⟩
        by_cases hC : cx = cy
        · subst hC; exact Or.inl ⟨rfl, fun h ↦ hne (Prod.ext rfl h)⟩
        · have hC' : d.eTri cx ≠ d.eTri cy := fun h ↦ hC (d.eTri.injective h)
          have hnot : d.triVert (d.eTri cy) iy ∉ (d.eTri cx).1.supp := fun hmem ↦
            hC' (Subtype.ext ((hmk_comp _ _ hmem).symm.trans
              (hmk_comp _ _ (d.htri_mem (d.eTri cy) iy))))
          have hmate : d.mate (.inl (d.eTri cx, ix)) = .inl (d.eTri cy, iy) :=
            d.hmate_eq_of_toV_extV (d.hextTri_uniq (d.eTri cx) ix _ hadj hnot)
              (d.hextTri_uniq (d.eTri cy) iy _ hadj.symm fun hmem ↦
                hC' (Subtype.ext ((hmk_comp _ _ (d.htri_mem (d.eTri cx) ix)).symm.trans
                  (hmk_comp _ _ hmem)))).symm
          obtain ⟨e, he⟩ := (d.hport_unique_edge (d.eTri cx, ix)).exists
          have hr1 : d.retLen (.inl (d.eTri cx, ix)) = 1 := Nat.le_antisymm
            (d.hretLen_find_min _ 1 Nat.one_pos (by
              rw [Function.iterate_one]; change (d.mate (.inl (d.eTri cx, ix))).isLeft
              rw [hmate]; simp))
            (d.hretLen_pos (.inl (d.eTri cx, ix)))
          have hpe : d.portEnd (d.eTri cx, ix) = (d.eTri cy, iy) := by
            have := d.hportEnd_inl (d.eTri cx, ix); rw [hr1, Function.iterate_one] at this
            change d.mate (.inl (d.eTri cx, ix)) = .inl (d.portEnd (d.eTri cx, ix)) at this
            rw [hmate] at this; exact (Sum.inl.inj this).symm
          have mkPort_eq : ∀ (a : Fin d.N) (k : Fin 3) (p : Fin d.N × Fin 3),
              (d.eTri a, k) = (d.eTri p.1, p.2) →
              ((⟨a, Set.mem_univ _⟩, k) : V(d.H) × Fin 3) = (⟨p.1, Set.mem_univ _⟩, p.2) :=
            fun a k p h ↦ by
              have h1 : a = p.1 := d.eTri.injective (congrArg Prod.fst h)
              have h2 := congrArg Prod.snd h
              exact Prod.ext (Subtype.ext h1) h2
          rcases he with hsrc | htgt
          · refine Or.inr ⟨e, by dsimp only [PortContractData.diamondCount]; rw [← hsrc]; omega,
              Or.inl ⟨mkPort_eq cx ix (d.srcFin e) hsrc, ?_⟩⟩
            have ht1 : d.tgtRaw e = (d.eTri cy, iy) := by
              change d.portEnd (d.srcRaw e) = _; rw [← hsrc, hpe]
            rw [d.tgtRaw_eq] at ht1
            exact mkPort_eq cy iy (d.tgtFin e) ht1.symm
          · have he0 : d.diamondCount e = 0 := by
              have hret := d.hportEnd_retLen (d.srcRaw e)
              change d.retLen (.inl (d.tgtRaw e)) = d.retLen (.inl (d.srcRaw e)) at hret
              dsimp only [PortContractData.diamondCount]; rw [← hret, ← htgt, hr1]
            have hsrc2 : d.srcRaw e = (d.eTri cy, iy) := by
              simpa [PortContractData.tgtRaw, d.portEnd_invol, hpe] using
                (congrArg d.portEnd htgt).symm
            rw [d.tgtRaw_eq] at htgt
            exact Or.inr ⟨e, he0, Or.inr ⟨mkPort_eq cx ix (d.tgtFin e) htgt,
              mkPort_eq cy iy (d.srcFin e) hsrc2.symm⟩⟩
    · exact hmap_inl_inr cx ix ny
    · rw [SimpleGraph.adj_comm, SimpleGraph.adj_comm (G := G)]; exact hmap_inl_inr cy iy nx
    · rw [triangleDiamondGraph_adj_inr_inr]
      constructor
      · rintro ⟨he, ⟨hidx, hadjD⟩ | ⟨hnext, hv3, hv0⟩ | ⟨hprev, hv0, hv3⟩⟩
        · have hnd := hnode_eq_of_eq ny nx he.symm hidx.symm
          change G.Adj (d.diaVert (edgeNodeToDia nx).1 (diaBoolVert (edgeNodeToDia nx).2 nx.vert))
            (d.diaVert (edgeNodeToDia ny).1 (diaBoolVert (edgeNodeToDia ny).2 ny.vert))
          rw [hnd]; exact (hdia_adj_iff _ _ nx.vert ny.vert).mp hadjD
        · have hstep : d.step (.inr (edgeNodeToDia nx)) = .inr (edgeNodeToDia ny) := by
            have hs1 := hedgeNodeToDia_spec nx; have hs2 := hedgeNodeToDia_spec ny
            rw [← hs2, ← he, ← hnext, Function.iterate_succ_apply', hs1]
          change d.mate (.inr ((edgeNodeToDia nx).1, !(edgeNodeToDia nx).2)) =
            .inr (edgeNodeToDia ny) at hstep
          have hadj := d.hextV_adj (.inr ((edgeNodeToDia nx).1, !(edgeNodeToDia nx).2))
          rw [← d.hmate_toV, hstep] at hadj
          have hvx : diaBoolVert (edgeNodeToDia nx).2 nx.vert =
              diaEndIdx (!(edgeNodeToDia nx).2) := by rw [hv3]; cases (edgeNodeToDia nx).2 <;> rfl
          have hvy : diaBoolVert (edgeNodeToDia ny).2 ny.vert =
              diaEndIdx (edgeNodeToDia ny).2 := by rw [hv0]; cases (edgeNodeToDia ny).2 <;> rfl
          change G.Adj (d.diaVert (edgeNodeToDia nx).1 (diaBoolVert (edgeNodeToDia nx).2 nx.vert))
            (d.diaVert (edgeNodeToDia ny).1 (diaBoolVert (edgeNodeToDia ny).2 ny.vert))
          rw [hvx, hvy]; exact hadj
        · have hstep : d.step (.inr (edgeNodeToDia ny)) = .inr (edgeNodeToDia nx) := by
            have hs1 := hedgeNodeToDia_spec nx; have hs2 := hedgeNodeToDia_spec ny
            rw [← hs1, he, ← hprev, Function.iterate_succ_apply', hs2]
          change d.mate (.inr ((edgeNodeToDia ny).1, !(edgeNodeToDia ny).2)) =
            .inr (edgeNodeToDia nx) at hstep
          have hadj := d.hextV_adj (.inr ((edgeNodeToDia ny).1, !(edgeNodeToDia ny).2))
          rw [← d.hmate_toV, hstep] at hadj
          have hvy : diaBoolVert (edgeNodeToDia ny).2 ny.vert =
              diaEndIdx (!(edgeNodeToDia ny).2) := by rw [hv0]; cases (edgeNodeToDia ny).2 <;> rfl
          have hvx : diaBoolVert (edgeNodeToDia nx).2 nx.vert =
              diaEndIdx (edgeNodeToDia nx).2 := by rw [hv3]; cases (edgeNodeToDia nx).2 <;> rfl
          change G.Adj (d.diaVert (edgeNodeToDia nx).1 (diaBoolVert (edgeNodeToDia nx).2 nx.vert))
            (d.diaVert (edgeNodeToDia ny).1 (diaBoolVert (edgeNodeToDia ny).2 ny.vert))
          rw [hvx, hvy]; exact hadj.symm
      · intro hadj
        by_cases hD : (edgeNodeToDia nx).1 = (edgeNodeToDia ny).1
        · obtain ⟨he, hidx⟩ := hnode_comp_inj nx ny hD
          have hnd := hnode_eq_of_eq ny nx he.symm hidx.symm
          change G.Adj (d.diaVert (edgeNodeToDia nx).1 (diaBoolVert (edgeNodeToDia nx).2 nx.vert))
            (d.diaVert (edgeNodeToDia ny).1 (diaBoolVert (edgeNodeToDia ny).2 ny.vert)) at hadj
          rw [hnd] at hadj
          exact ⟨he, Or.inl ⟨hidx, (hdia_adj_iff _ _ nx.vert ny.vert).mpr hadj⟩⟩
        · have hnot : φV (.inr ny) ∉ (edgeNodeToDia nx).1.1.supp := fun hmem ↦ by
            have h2 := hmk_comp _ _ (d.hdia_mem (edgeNodeToDia ny).1
              (diaBoolVert (edgeNodeToDia ny).2 ny.vert))
            exact hD (Subtype.ext ((hmk_comp _ _ hmem).symm.trans h2))
          have hnot_x : φV (.inr nx) ∉ (edgeNodeToDia ny).1.1.supp := fun hmem ↦ by
            have h2 := hmk_comp _ _ (d.hdia_mem (edgeNodeToDia nx).1
              (diaBoolVert (edgeNodeToDia nx).2 nx.vert))
            exact hD (Subtype.ext (h2.symm.trans (hmk_comp _ _ hmem)))
          have hx_end := hend_of_adj_not nx _ hnot hadj
          have hy_end := hend_of_adj_not ny _ hnot_x hadj.symm
          let bx : Bool := if nx.vert = 0 then (edgeNodeToDia nx).2 else !(edgeNodeToDia nx).2
          let by_ : Bool := if ny.vert = 0 then (edgeNodeToDia ny).2 else !(edgeNodeToDia ny).2
          have hvx : diaBoolVert (edgeNodeToDia nx).2 nx.vert = diaEndIdx bx := by
            rcases hx_end with h0 | h3
            · dsimp only [bx]; rw [h0]; cases (edgeNodeToDia nx).2 <;> rfl
            · dsimp only [bx]; rw [h3]; cases (edgeNodeToDia nx).2 <;> rfl
          have hvy : diaBoolVert (edgeNodeToDia ny).2 ny.vert = diaEndIdx by_ := by
            rcases hy_end with h0 | h3
            · dsimp only [by_]; rw [h0]; cases (edgeNodeToDia ny).2 <;> rfl
            · dsimp only [by_]; rw [h3]; cases (edgeNodeToDia ny).2 <;> rfl
          have hmate : d.mate (.inr ((edgeNodeToDia nx).1, bx)) =
              .inr ((edgeNodeToDia ny).1, by_) := by
            change G.Adj (d.diaVert (edgeNodeToDia nx).1 (diaBoolVert (edgeNodeToDia nx).2 nx.vert))
              (d.diaVert (edgeNodeToDia ny).1 (diaBoolVert (edgeNodeToDia ny).2 ny.vert)) at hadj
            change d.diaVert (edgeNodeToDia ny).1 (diaBoolVert (edgeNodeToDia ny).2 ny.vert) ∉
              (edgeNodeToDia nx).1.1.supp at hnot
            change d.diaVert (edgeNodeToDia nx).1 (diaBoolVert (edgeNodeToDia nx).2 nx.vert) ∉
              (edgeNodeToDia ny).1.1.supp at hnot_x
            rw [hvx] at hadj hnot_x; rw [hvy] at hadj hnot
            exact d.hmate_eq_of_toV_extV
              (d.hextDia_uniq (edgeNodeToDia nx).1 bx _ hadj hnot)
              (d.hextDia_uniq (edgeNodeToDia ny).1 by_ _ hadj.symm hnot_x).symm
          rcases hx_end with hx0 | hx3 <;> rcases hy_end with hy0 | hy3
          · exfalso
            have hbx : bx = (edgeNodeToDia nx).2 := by simp [bx, hx0]
            have hby : by_ = (edgeNodeToDia ny).2 := by simp [by_, hy0]
            rw [hbx, hby] at hmate
            have hprev_x : flipEnd (d.step^[nx.idx] (.inl (d.srcRaw nx.edge))) =
                .inr (edgeNodeToDia ny) := by
              have hs := hedgeNodeToDia_spec nx; rw [Function.iterate_succ_apply'] at hs
              simpa [PortContractData.step, stepOf, d.hmate_invol] using
                (congrArg d.mate hs).trans hmate
            by_cases hx_pos : nx.idx = 0
            · rw [hx_pos, Function.iterate_zero_apply] at hprev_x; simp [flipEnd] at hprev_x
            · have hprev_x' : d.step^[nx.idx] (.inl (d.srcRaw nx.edge)) =
                  .inr ((edgeNodeToDia ny).1, !(edgeNodeToDia ny).2) := by
                have h := congrArg flipEnd hprev_x
                rw [flipEnd_flipEnd] at h
                exact h
              have hlt1 : nx.idx - 1 < d.diamondCount nx.edge := by have := nx.idx_lt; omega
              have hs := hedgeNodeToDia_spec ⟨nx.edge, nx.idx - 1, 0, hlt1⟩
              rw [show nx.idx - 1 + 1 = nx.idx by omega, hprev_x'] at hs
              have hc := hnode_comp_inj ⟨nx.edge, nx.idx - 1, 0, hlt1⟩ ny
                (congrArg Prod.fst (Sum.inr.inj hs)).symm
              have hhs : (edgeNodeToDia ⟨nx.edge, nx.idx - 1, 0, hlt1⟩).2 =
                  !(edgeNodeToDia ny).2 := (congrArg Prod.snd (Sum.inr.inj hs)).symm
              rw [hnode_eq_of_eq _ ny hc.1 hc.2] at hhs
              exact (Bool.eq_not_self (edgeNodeToDia ny).2).mp hhs
          · have hbx : bx = (edgeNodeToDia nx).2 := by simp [bx, hx0]
            have hby : by_ = !(edgeNodeToDia ny).2 := by simp [by_, hy3]
            rw [hbx, hby] at hmate
            have hstep_y : d.step (.inr (edgeNodeToDia ny)) = .inr (edgeNodeToDia nx) := by
              change d.mate (.inr ((edgeNodeToDia ny).1, !(edgeNodeToDia ny).2)) =
                .inr (edgeNodeToDia nx)
              simpa [d.hmate_invol] using (congrArg d.mate hmate).symm
            have hnext_y : d.step^[ny.idx + 2] (.inl (d.srcRaw ny.edge)) =
                .inr (edgeNodeToDia nx) := by
              rw [Function.iterate_succ_apply', hedgeNodeToDia_spec ny, hstep_y]
            have hy_lt2 : ny.idx + 2 < d.retLen (.inl (d.srcRaw ny.edge)) := by
              by_contra hge
              have hle : ny.idx + 2 = d.retLen (.inl (d.srcRaw ny.edge)) := by
                have := hidx_succ_lt ny; omega
              have hL : (d.step^[d.retLen (.inl (d.srcRaw ny.edge))]
                (.inl (d.srcRaw ny.edge))).isLeft := d.hretLen_left (.inl (d.srcRaw ny.edge))
              rw [← hle, hnext_y] at hL; simp at hL
            have heq1 := (hex_chain_of_dia (edgeNodeToDia nx)).choose_spec.2
              (d.srcRaw nx.edge, nx.idx + 1) ⟨by dsimp only; omega, hidx_succ_lt nx,
                hedgeNodeToDia_spec nx⟩
            have heq2 := (hex_chain_of_dia (edgeNodeToDia nx)).choose_spec.2
              (d.srcRaw ny.edge, ny.idx + 2) ⟨by dsimp only; omega, hy_lt2, hnext_y⟩
            have hpair := heq1.trans heq2.symm
            have hsrc : d.srcRaw nx.edge = d.srcRaw ny.edge := congrArg Prod.fst hpair
            have hidx : ny.idx + 1 = nx.idx := by have := congrArg Prod.snd hpair; omega
            exact ⟨d.hsrcRaw_inj nx.edge ny.edge hsrc, Or.inr (Or.inr ⟨hidx, hy3, hx0⟩)⟩
          · have hbx : bx = !(edgeNodeToDia nx).2 := by simp [bx, hx3]
            have hby : by_ = (edgeNodeToDia ny).2 := by simp [by_, hy0]
            rw [hbx, hby] at hmate
            have hnext_x : d.step^[nx.idx + 2] (.inl (d.srcRaw nx.edge)) =
                .inr (edgeNodeToDia ny) := by
              rw [Function.iterate_succ_apply', hedgeNodeToDia_spec nx]; exact hmate
            have hx_lt2 : nx.idx + 2 < d.retLen (.inl (d.srcRaw nx.edge)) := by
              by_contra hlt
              have heq : nx.idx + 2 = d.retLen (.inl (d.srcRaw nx.edge)) := by
                have := hidx_succ_lt nx; omega
              have hL : (d.step^[d.retLen (.inl (d.srcRaw nx.edge))]
                (.inl (d.srcRaw nx.edge))).isLeft := d.hretLen_left (.inl (d.srcRaw nx.edge))
              rw [← heq, hnext_x] at hL; simp at hL
            have heq1 := (hex_chain_of_dia (edgeNodeToDia ny)).choose_spec.2
              (d.srcRaw nx.edge, nx.idx + 2) ⟨by dsimp only; omega, hx_lt2, hnext_x⟩
            have heq2 := (hex_chain_of_dia (edgeNodeToDia ny)).choose_spec.2
              (d.srcRaw ny.edge, ny.idx + 1) ⟨by dsimp only; omega, hidx_succ_lt ny,
                hedgeNodeToDia_spec ny⟩
            have hpair := heq1.trans heq2.symm
            have hsrc : d.srcRaw nx.edge = d.srcRaw ny.edge := congrArg Prod.fst hpair
            have hidx : nx.idx + 1 = ny.idx := by have := congrArg Prod.snd hpair; omega
            exact ⟨d.hsrcRaw_inj nx.edge ny.edge hsrc, Or.inr (Or.inl ⟨hidx, hx3, hy0⟩)⟩
          · exfalso
            have hbx : bx = !(edgeNodeToDia nx).2 := by simp [bx, hx3]
            have hby : by_ = !(edgeNodeToDia ny).2 := by simp [by_, hy3]
            rw [hbx, hby] at hmate
            have hnext_x : d.step^[nx.idx + 2] (.inl (d.srcRaw nx.edge)) =
                .inr ((edgeNodeToDia ny).1, !(edgeNodeToDia ny).2) := by
              rw [Function.iterate_succ_apply', hedgeNodeToDia_spec nx]; exact hmate
            have hlt1 : nx.idx + 1 < d.diamondCount nx.edge := by
              have hlt_nx := nx.idx_lt; dsimp only [PortContractData.diamondCount] at hlt_nx ⊢
              by_contra hge
              have heq : nx.idx + 2 = d.retLen (.inl (d.srcRaw nx.edge)) := by omega
              have hL : (d.step^[d.retLen (.inl (d.srcRaw nx.edge))]
                (.inl (d.srcRaw nx.edge))).isLeft := d.hretLen_left (.inl (d.srcRaw nx.edge))
              rw [← heq, hnext_x] at hL; simp at hL
            have hs := hedgeNodeToDia_spec ⟨nx.edge, nx.idx + 1, 0, hlt1⟩
            rw [hnext_x] at hs
            have hc := hnode_comp_inj ⟨nx.edge, nx.idx + 1, 0, hlt1⟩ ny
              (congrArg Prod.fst (Sum.inr.inj hs)).symm
            have hhs := congrArg Prod.snd (Sum.inr.inj hs)
            rw [hnode_eq_of_eq _ ny hc.1 hc.2] at hhs
            exact (Bool.eq_not_self (edgeNodeToDia ny).2).mp hhs.symm
  let isoG : G ≃g triangleDiamondGraph d.H d.srcPort d.tgtPort d.diamondCount :=
    RelIso.symm ⟨Equiv.ofBijective φV ⟨hφV_inj, hφV_surj⟩, fun {x y} ↦ (hmap_adj x y).symm⟩
  have hH_conn : d.H.Connected := by
    obtain ⟨C₀, hC₀⟩ := hHasTri
    exact connected_of_triangleDiamondGraph_connected
      ⟨d.eTri.symm ⟨C₀, hC₀⟩, Set.mem_univ _⟩ d.hIsLink_ports ((Iso.connected_iff isoG).mp hconn)
  have hH_deg : ∀ x ∈ V(d.H), d.H.degree x = 3 := fun C _ ↦
    portContractGraph_degree d.portEndFin d.portEndFin_invol d.portEndFin_ne C
  exact ⟨Fin d.N, Sym2 (Fin d.N × Fin 3), d.H, d.srcPort, d.tgtPort, d.diamondCount,
    inferInstance, inferInstance, hH_conn, hH_deg,
    ⟨d.hIsLink_ports, d.hsrc_ne_tgt, d.hsrc_inj, d.htgt_inj, d.hsrc_ne_tgt2,
      d.hloop_nonempty, ⟨isoG⟩⟩⟩

/-- Case 3 of the extended Oum decomposition: if a finite connected claw-free `3`-regular graph
`G ≇ K₄` has at least one triangle component in `triGraph G`, then `G` is a triangle--diamond
expansion of a finite connected `3`-regular multigraph `H`. -/
theorem expansion_of_exists_triangle_block {V : Type*} [Finite V] {G : SimpleGraph V}
    [G.LocallyFinite] (hconn : G.Connected) (hcf : G.IsClawFree) (hreg : G.IsRegularOfDegree 3)
    (hK4 : ¬ Nonempty (G ≃g (⊤ : SimpleGraph (Fin 4))))
    (hHasTri : ∃ C : (triGraph G).ConnectedComponent, C.supp.ncard = 3) :
    ∃ (α β : Type) (H : Graph α β)
      (srcPort tgtPort : E(H) → V(H) × Fin 3) (diamondCount : E(H) → ℕ),
      Finite V(H) ∧ Finite E(H) ∧ H.Connected ∧ (∀ x ∈ V(H), H.degree x = 3) ∧
        IsTriangleDiamondExpansion G H srcPort tgtPort diamondCount :=
  expansion_of_portContractData hconn hHasTri
    (mkPortContractData hconn hcf hreg hK4 hHasTri)

end ExpansionCase

end Papers.arxiv_2610_09565
