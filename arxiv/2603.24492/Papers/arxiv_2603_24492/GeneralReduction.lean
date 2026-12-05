module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefan Kratsch, "A faster polynomial-space
   algorithm for Hamiltonian cycle parameterized by treedepth", arXiv:2603.24492v1,
   https://arxiv.org/abs/2603.24492v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_24492.MonteCarlo
public import Papers.arxiv_2603_24492.Subdivision
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeOptionPrimitives

/-!
# Encoded Edge Subdivision and General-Graph Partial Cycle Cover

This module implements the polynomial-time edge-subdivision reduction on encoded elimination
forests (**Lemma `lemma:reducetobipartite`**, `main.tex:616-626`) and composes it with
`bipartitePccCert` to prove **Corollary (`main.tex:665-667`)** and
**Theorem `theorem:main:partialcyclecover`** (`main.tex:162-165`).

## Main definitions

* `Papers.arxiv_2603_24492.subdivideUGraph`, `subdivideInput`: polynomial-time encoded edge
  subdivision reducing arbitrary graphs to bipartite graphs while increasing elimination-forest
  depth by at most `1`.
* `Papers.arxiv_2603_24492.generalPccVerifier`, `generalPccCert`: deterministic seeded verifier
  and native Turing-machine certificate for general graphs.

## Main results

* `Papers.arxiv_2603_24492.subdivideInput_spec`, `subdivideInput_polyTime`: semantic
  correctness, bipartiteness, depth bound `τ' ≤ τ + 1`, and polynomial-time computability.
* `Papers.arxiv_2603_24492.generalPccCert_factorTimePolySpace`, `generalPccVerifier_sound`:
  `4 ^ τ · poly(|input|)` time, polynomial space, zero false positives, and `≥ 1 / 2` acceptance.
* `Papers.arxiv_2603_24492.corollary_partialcyclecover_general` and
  `Papers.arxiv_2603_24492.theorem_main_partialcyclecover`: **Corollary (`main.tex:665-667`)**
  and **Theorem `theorem:main:partialcyclecover`** (`main.tex:162-165`).
-/

public section

namespace Papers.arxiv_2603_24492

open Cslib Cslib.Complexity Cslib.GenericRAM
open Turing Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-- File-local decidable adjacency instance for `UGraphInstance.graph`. -/
local instance instDecidableRelUGraphGR (G : UGraphInstance) : DecidableRel G.graph.Adj :=
  ugraphDecidableAdj G

/-! ### Encoded edge subdivision (`Lemma lemma:reducetobipartite`) -/

/-- Encoded edge-subdivision graph `G'` on `n + |E|` vertices (`0..n-1` are original vertices;
`n + idx` subdivides `(edgesList G)[idx]`). -/
@[expose]
def subdivideUGraph (G : UGraphInstance) : UGraphInstance where
  n := G.n + (edgesList G).length
  adj i j :=
    let es := edgesList G
    if i.1 < G.n && decide (G.n ≤ j.1) then
      let e := es.getD (j.1 - G.n) (0, 0)
      (i.1 == e.1) || (i.1 == e.2)
    else if j.1 < G.n && decide (G.n ≤ i.1) then
      let e := es.getD (i.1 - G.n) (0, 0)
      (j.1 == e.1) || (j.1 == e.2)
    else false
  symm i j := by
    by_cases h1 : i.1 < G.n ∧ G.n ≤ j.1
    · have h2 : ¬(j.1 < G.n ∧ G.n ≤ i.1) := by omega
      simp [h1.1, h1.2, show ¬(j.1 < G.n) by omega]
    · by_cases h2 : j.1 < G.n ∧ G.n ≤ i.1
      · simp [h2.1, h2.2, show ¬(i.1 < G.n) by omega]
      · have h1' : (decide (i.1 < G.n) && decide (G.n ≤ j.1)) = false := by
          simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
        have h2' : (decide (j.1 < G.n) && decide (G.n ≤ i.1)) = false := by
          simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
        simp [h1', h2']
  loopless i := by
    have h : (decide (i.1 < G.n) && decide (G.n ≤ i.1)) = false := by
      simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
    simp [h]

/-- Encoded edge-subdivision reduction mapping `(ef, k, ℓ)` to `(ef', k, 2 * ℓ)` with `ef'` valid
on a bipartite graph and `tauEst ef' ≤ tauEst ef + 1`. Malformed inputs map to a trivial valid
0-vertex NO-instance so the depth bound holds unconditionally. -/
@[expose]
def subdivideInput (x : PartialCycleCoverInput) : PartialCycleCoverInput :=
  if isValidElimForestBool x.ef then
    let G := x.ef.graph
    let es := edgesList G
    let G' := subdivideUGraph G
    let par' : List ℕ :=
      (List.range G.n).map (fun i => x.ef.parent.getD i i) ++
      es.map (fun e => if distEst x.ef e.1 < distEst x.ef e.2 then e.2 else e.1)
    ⟨⟨G', par'⟩, x.k, 2 * x.ℓ⟩
  else ⟨emptyElimForest, 0, 1⟩

/-- The subdivided elimination forest `(subdivideInput x).ef` depends only on `x.ef`, not on `x.k`
or `x.ℓ`. -/
theorem subdivideInput_ef_eq (ef : ElimForestInput) (k₁ ℓ₁ k₂ ℓ₂ : ℕ) :
    (subdivideInput ⟨ef, k₁, ℓ₁⟩).ef = (subdivideInput ⟨ef, k₂, ℓ₂⟩).ef := by
  unfold subdivideInput
  split_ifs <;> rfl

theorem subdivideUGraph_isBipartite (G : UGraphInstance) :
    (subdivideUGraph G).graph.IsBipartite := by
  refine ⟨⟨fun i => if i.1 < G.n then 0 else 1, ?_⟩⟩
  intro i j hij
  change (subdivideUGraph G).adj i j = true at hij
  unfold subdivideUGraph at hij
  dsimp only at hij
  by_cases hi : i.1 < G.n <;> by_cases hj : j.1 < G.n
  · have h1 : ¬(G.n ≤ j.1) := by omega
    have h2 : ¬(G.n ≤ i.1) := by omega
    simp [hi, hj, h1, h2] at hij
  · simp [hi, hj]
  · simp [hi, hj]
  · simp [hi, hj] at hij

/-- Explicit isomorphism between `(subdivideUGraph G).graph` and `subdivideGraph G.graph`. -/
noncomputable def subdivideUGraph_iso (G : UGraphInstance) :
    (subdivideUGraph G).graph ≃g subdivideGraph G.graph := by
  let es := edgesList G
  let edgeOfIdx : Fin es.length → {e : Sym2 (Fin G.n) // e ∈ G.graph.edgeFinset} := fun idx =>
    let p := es[idx.1]'idx.isLt
    have hmem := (mem_edgesList_iff G p.1 p.2).mp (List.getElem_mem idx.isLt)
    ⟨s(⟨p.1, hmem.1⟩, ⟨p.2, hmem.2.1⟩),
      SimpleGraph.mem_edgeFinset.mpr ((adjN_eq_true_iff_adj G hmem.1 hmem.2.1).mp hmem.2.2.2)⟩
  have hbij : Function.Bijective edgeOfIdx := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun i j hij => ?_, ?_⟩
    · have hval := congrArg Subtype.val hij
      set pi := es[i.1]'i.isLt
      set pj := es[j.1]'j.isLt
      have hi := (mem_edgesList_iff G pi.1 pi.2).mp (List.getElem_mem i.isLt)
      have hj := (mem_edgesList_iff G pj.1 pj.2).mp (List.getElem_mem j.isLt)
      have hpeq : pi = pj := by
        rcases Sym2.eq_iff.mp hval with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · exact Prod.ext (congrArg Fin.val ha) (congrArg Fin.val hb)
        · have ha' : pi.1 = pj.2 := congrArg Fin.val ha
          have hb' : pi.2 = pj.1 := congrArg Fin.val hb
          omega
      exact Fin.ext ((List.Nodup.getElem_inj_iff (edgesList_nodup G)).mp hpeq)
    · rw [Fintype.card_fin, Fintype.card_coe]
      exact edgesList_length_eq_card_edgeFinset G
  let eEdge := Equiv.ofBijective edgeOfIdx hbij
  let eVert : Fin (G.n + es.length) ≃ Fin G.n ⊕ {e : Sym2 (Fin G.n) // e ∈ G.graph.edgeFinset} :=
    finSumFinEquiv.symm.trans (Equiv.sumCongr (Equiv.refl _) eEdge)
  refine ⟨eVert, ?_⟩
  intro i j
  change (subdivideGraph G.graph).Adj (eVert i) (eVert j) ↔ (subdivideUGraph G).adj i j = true
  have heVert_lt : ∀ (x : Fin (G.n + es.length)) (hx : x.1 < G.n),
      eVert x = Sum.inl ⟨x.1, hx⟩ := by
    intro x hx
    have hcast : x = Fin.castAdd es.length ⟨x.1, hx⟩ := by ext; rfl
    conv_lhs => rw [hcast]
    simp only [eVert, Equiv.trans_apply, finSumFinEquiv_symm_apply_castAdd, Equiv.sumCongr_apply,
      Sum.map_inl, Equiv.refl_apply]
  have heVert_ge : ∀ (x : Fin (G.n + es.length)) (hx : G.n ≤ x.1),
      eVert x = Sum.inr (edgeOfIdx ⟨x.1 - G.n, by have := x.isLt; omega⟩) := by
    intro x hx
    have hsub : x = Fin.natAdd G.n ⟨x.1 - G.n, by have := x.isLt; omega⟩ := by
      ext; simp [Fin.natAdd]; omega
    conv_lhs => rw [hsub]
    simp only [eVert, Equiv.trans_apply, finSumFinEquiv_symm_apply_natAdd, Equiv.sumCongr_apply,
      Sum.map_inr, eEdge, Equiv.ofBijective_apply]
  by_cases hi : i.1 < G.n <;> by_cases hj : j.1 < G.n
  · rw [heVert_lt i hi, heVert_lt j hj]
    unfold subdivideUGraph
    have hni : ¬(G.n ≤ i.1) := by omega
    have hnj : ¬(G.n ≤ j.1) := by omega
    simp [not_subdivideGraph_adj_inl_inl, hi, hj, hni, hnj]
  · have hge : G.n ≤ j.1 := Nat.le_of_not_lt hj
    have hj_lt : j.1 < G.n + es.length := j.isLt
    have hlt' : j.1 - G.n < es.length := by omega
    rw [heVert_lt i hi, heVert_ge j hge]
    unfold subdivideUGraph
    dsimp only
    have hget : (edgesList G).getD (j.1 - G.n) (0, 0) = es[j.1 - G.n]'hlt' := by
      change es.getD (j.1 - G.n) (0, 0) = es[j.1 - G.n]'hlt'
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt']; rfl
    simp only [hi, hge, decide_true, Bool.and_self, ↓reduceIte, hget, Bool.or_eq_true, beq_iff_eq,
      subdivideGraph_adj_inl_inr, edgeOfIdx, Sym2.mem_iff, Fin.ext_iff]
  · have hge : G.n ≤ i.1 := Nat.le_of_not_lt hi
    have hi_lt : i.1 < G.n + es.length := i.isLt
    have hlt' : i.1 - G.n < es.length := by omega
    rw [heVert_ge i hge, heVert_lt j hj]
    unfold subdivideUGraph
    dsimp only
    have hget : (edgesList G).getD (i.1 - G.n) (0, 0) = es[i.1 - G.n]'hlt' := by
      change es.getD (i.1 - G.n) (0, 0) = es[i.1 - G.n]'hlt'
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt']; rfl
    simp only [hi, hj, hge, decide_true, decide_false, Bool.false_and, Bool.and_self,
      Bool.false_eq_true, ↓reduceIte, hget, Bool.or_eq_true, beq_iff_eq,
      subdivideGraph_adj_inr_inl, edgeOfIdx, Sym2.mem_iff, Fin.ext_iff]
  · have hgei : G.n ≤ i.1 := Nat.le_of_not_lt hi
    have hgej : G.n ≤ j.1 := Nat.le_of_not_lt hj
    rw [heVert_ge i hgei, heVert_ge j hgej]
    unfold subdivideUGraph
    simp [not_subdivideGraph_adj_inr_inr, hi, hj]

theorem subdivideInput_spec {x : PartialCycleCoverInput} (hef : x.ef.IsValid) :
    (subdivideInput x).ef.IsValid ∧
    (subdivideInput x).ef.graph.graph.IsBipartite ∧
    tauEst (subdivideInput x).ef ≤ tauEst x.ef + 1 ∧
    (HasPartialCycleCover (subdivideInput x).ef.graph.graph (subdivideInput x).k
      (subdivideInput x).ℓ ↔ HasPartialCycleCover x.ef.graph.graph x.k x.ℓ) := by
  have hval : isValidElimForestBool x.ef = true := (isValidElimForestBool_iff x.ef).mpr hef
  set G := x.ef.graph
  set es := edgesList G
  set par' : List ℕ :=
    (List.range G.n).map (fun i => x.ef.parent.getD i i) ++
    es.map (fun e => if distEst x.ef e.1 < distEst x.ef e.2 then e.2 else e.1)
  set ef' : ElimForestInput := ⟨subdivideUGraph G, par'⟩
  have hsub_eq : subdivideInput x = ⟨ef', x.k, 2 * x.ℓ⟩ := by
    unfold subdivideInput
    simp only [hval, ↓reduceIte]
    rfl
  rw [hsub_eq]
  dsimp only
  set T := x.ef.elimForest hef
  have hpar'_len : ef'.parent.length = ef'.graph.n := by
    change par'.length = G.n + es.length
    simp only [par', List.length_append, List.length_map, List.length_range]
  have hpar_lt : ∀ i < G.n, ef'.parent.getD i 0 = x.ef.parent.getD i 0 := by
    intro i hi
    have hi_len : i < x.ef.parent.length := hef.1.symm ▸ hi
    change par'.getD i 0 = x.ef.parent.getD i 0
    rw [List.getD_eq_getElem?_getD,
      List.getElem?_append_left (by simp [hi]),
      List.getElem?_eq_getElem (by simp [hi]), Option.getD_some]
    simp only [List.getElem_map, List.getElem_range]
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hi_len, Option.getD_some, Option.getD_some]
  have hpar_ge : ∀ idx (hidx : idx < es.length),
      ef'.parent.getD (G.n + idx) 0 =
        let e := es[idx]'hidx
        if distEst x.ef e.1 < distEst x.ef e.2 then e.2 else e.1 := by
    intro idx hidx
    change par'.getD (G.n + idx) 0 = _
    rw [List.getD_eq_getElem?_getD,
      List.getElem?_append_right (by simp), List.length_map, List.length_range,
      Nat.add_sub_cancel_left, List.getElem?_eq_getElem (by simp [hidx]), Option.getD_some]
    simp
  let liftV : Fin G.n → Fin (subdivideUGraph G).n := fun v =>
    ⟨v.1, Nat.lt_add_right (edgesList G).length v.isLt⟩
  let parFn : Fin (subdivideUGraph G).n → Fin (subdivideUGraph G).n := fun i =>
    if hi : i.1 < G.n then
      liftV (T.parent ⟨i.1, hi⟩)
    else
      have hidx : i.1 - G.n < es.length :=
        Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hi) i.isLt
      let e := es[i.1 - G.n]'hidx
      have hmem := (mem_edgesList_iff G e.1 e.2).mp (List.getElem_mem hidx)
      if distEst x.ef e.1 < distEst x.ef e.2 then
        liftV ⟨e.2, hmem.2.1⟩
      else
        liftV ⟨e.1, hmem.1⟩
  have hparFn_lt : ∀ (v : Fin G.n), parFn (liftV v) = liftV (T.parent v) := by
    intro v; simp [parFn, liftV, v.isLt]
  have hiter_lt : ∀ (k : ℕ) (v : Fin G.n), parFn^[k] (liftV v) = liftV (T.parent^[k] v) := by
    intro k v
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply', hparFn_lt]
  have hparFn_eq : ∀ i : Fin (subdivideUGraph G).n, (parFn i).1 = ef'.parent.getD i.1 0 := by
    intro i
    by_cases hi : i.1 < G.n
    · rw [hpar_lt i.1 hi]
      have hTpar : (T.parent ⟨i.1, hi⟩).1 = x.ef.parent.getD i.1 0 :=
        x.ef.elimForest_parent hef ⟨i.1, hi⟩
      simpa [parFn, liftV, hi] using hTpar
    · have hge : G.n ≤ i.1 := Nat.le_of_not_lt hi
      have hidx : i.1 - G.n < es.length := Nat.sub_lt_left_of_lt_add hge i.isLt
      have hi_eq : G.n + (i.1 - G.n) = i.1 := by omega
      have hpg := hpar_ge (i.1 - G.n) hidx
      rw [hi_eq] at hpg
      rw [hpg]
      simp only [parFn, liftV, hi, ↓reduceDIte]
      split_ifs <;> rfl
  let T' : EliminationForest (subdivideUGraph G).graph :=
    { parent := parFn
      reachesRoot := fun i => by
        by_cases hi : i.1 < G.n
        · obtain ⟨k, hk⟩ := T.reachesRoot ⟨i.1, hi⟩
          refine ⟨k, ?_⟩
          have hi' : i = liftV ⟨i.1, hi⟩ := rfl
          rw [hi', hiter_lt k ⟨i.1, hi⟩, hparFn_lt]
          exact congrArg liftV hk
        · have hge : G.n ≤ i.1 := Nat.le_of_not_lt hi
          have hidx : i.1 - G.n < es.length := Nat.sub_lt_left_of_lt_add hge i.isLt
          let e := es[i.1 - G.n]'hidx
          have hmem := (mem_edgesList_iff G e.1 e.2).mp (List.getElem_mem hidx)
          set d : Fin G.n :=
            if distEst x.ef e.1 < distEst x.ef e.2 then ⟨e.2, hmem.2.1⟩ else ⟨e.1, hmem.1⟩
          have hstep : parFn i = liftV d := by
            ext; simp only [parFn, liftV, hi, ↓reduceDIte, d]; split_ifs <;> rfl
          obtain ⟨k, hk⟩ := T.reachesRoot d
          refine ⟨k + 1, ?_⟩
          rw [Function.iterate_succ_apply, hstep, hiter_lt k d, hparFn_lt]
          exact congrArg liftV hk
      adj_comparable := fun {i j} hij => by
        have hanc_sub : ∀ (a b : Fin (subdivideUGraph G).n), a.1 < G.n → G.n ≤ b.1 →
            (subdivideUGraph G).graph.Adj a b → ∃ k : ℕ, parFn^[k] b = a := by
          intro a b ha hge hab
          have hidx : b.1 - G.n < es.length := Nat.sub_lt_left_of_lt_add hge b.isLt
          set e := es[b.1 - G.n]'hidx
          have hmem := (mem_edgesList_iff G e.1 e.2).mp (List.getElem_mem hidx)
          have hget : (edgesList G).getD (b.1 - G.n) (0, 0) = e := by
            change es.getD (b.1 - G.n) (0, 0) = e
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; rfl
          have hab' : (subdivideUGraph G).adj a b = true := hab
          unfold subdivideUGraph at hab'
          simp only [ha, hge, decide_true, Bool.and_self, ↓reduceIte, hget, Bool.or_eq_true,
            beq_iff_eq] at hab'
          set d : Fin G.n :=
            if distEst x.ef e.1 < distEst x.ef e.2 then ⟨e.2, hmem.2.1⟩ else ⟨e.1, hmem.1⟩
          have hstep : parFn b = liftV d := by
            ext; simp only [parFn, liftV, show ¬(b.1 < G.n) by omega, ↓reduceDIte, d]
            split_ifs <;> rfl
          have hadjG : G.graph.Adj ⟨e.1, hmem.1⟩ ⟨e.2, hmem.2.1⟩ :=
            (adjN_eq_true_iff_adj G hmem.1 hmem.2.1).mp hmem.2.2.2
          have hanc : T.IsAncestor ⟨a.1, ha⟩ d := by
            have hd1 : distEst x.ef e.1 = T.distToRoot ⟨e.1, hmem.1⟩ :=
              distEst_eq_distToRoot hef ⟨e.1, hmem.1⟩
            have hd2 : distEst x.ef e.2 = T.distToRoot ⟨e.2, hmem.2.1⟩ :=
              distEst_eq_distToRoot hef ⟨e.2, hmem.2.1⟩
            rcases hab' with ha1 | ha2
            · have ha_eq : (⟨a.1, ha⟩ : Fin G.n) = ⟨e.1, hmem.1⟩ := Fin.ext ha1
              by_cases hlt : distEst x.ef e.1 < distEst x.ef e.2
              · have hd_eq : d = ⟨e.2, hmem.2.1⟩ := by simp [d, hlt]
                rw [hd_eq, ha_eq]
                rcases T.adj_comparable hadjG with h12 | h21
                · exact h12
                · exfalso
                  have hlt2 := h21.distToRoot_lt_of_ne hadjG.ne.symm
                  omega
              · have hd_eq : d = ⟨e.1, hmem.1⟩ := by simp [d, hlt]
                rw [hd_eq, ha_eq]
                exact T.isAncestor_refl _
            · have ha_eq : (⟨a.1, ha⟩ : Fin G.n) = ⟨e.2, hmem.2.1⟩ := Fin.ext ha2
              by_cases hlt : distEst x.ef e.1 < distEst x.ef e.2
              · have hd_eq : d = ⟨e.2, hmem.2.1⟩ := by simp [d, hlt]
                rw [hd_eq, ha_eq]
                exact T.isAncestor_refl _
              · have hd_eq : d = ⟨e.1, hmem.1⟩ := by simp [d, hlt]
                rw [hd_eq, ha_eq]
                rcases T.adj_comparable hadjG with h12 | h21
                · exfalso
                  have hlt1 := h12.distToRoot_lt_of_ne hadjG.ne
                  omega
                · exact h21
          obtain ⟨k, hk⟩ := hanc
          refine ⟨k + 1, ?_⟩
          rw [Function.iterate_succ_apply, hstep, hiter_lt k d]
          exact congrArg liftV hk
        by_cases hi : i.1 < G.n <;> by_cases hj : j.1 < G.n
        · exfalso
          have hij' : (subdivideUGraph G).adj i j = true := hij
          unfold subdivideUGraph at hij'
          simp [hi, hj, show ¬(G.n ≤ j.1) by omega, show ¬(G.n ≤ i.1) by omega] at hij'
        · exact Or.inl (hanc_sub i j hi (Nat.le_of_not_lt hj) hij)
        · exact Or.inr (hanc_sub j i hj (Nat.le_of_not_lt hi) hij.symm)
        · exfalso
          have hij' : (subdivideUGraph G).adj i j = true := hij
          unfold subdivideUGraph at hij'
          simp [hi, hj] at hij' }
  have hef' : ef'.IsValid := ⟨hpar'_len, ⟨T', hparFn_eq⟩⟩
  have hdepth' : T'.depth ≤ T.depth + 1 := by
    rw [RootedForest.depth_le_iff]
    intro i
    rw [RootedForest.depthOf_eq]
    by_cases hi : i.1 < G.n
    · have hle : T'.distToRoot i ≤ T.distToRoot ⟨i.1, hi⟩ := by
        refine T'.distToRoot_le_of_iterate_eq ?_
        set v : Fin G.n := ⟨i.1, hi⟩
        have hi' : i = liftV v := rfl
        change parFn (parFn^[T.distToRoot v] i) = parFn^[T.distToRoot v] i
        rw [hi', hiter_lt, hparFn_lt]
        have hrt := T.parent_rootOf v
        rw [T.rootOf_eq] at hrt
        exact congrArg liftV hrt
      have hd := T.depthOf_le_depth ⟨i.1, hi⟩
      rw [RootedForest.depthOf_eq] at hd
      omega
    · have hge : G.n ≤ i.1 := Nat.le_of_not_lt hi
      have hidx : i.1 - G.n < es.length := Nat.sub_lt_left_of_lt_add hge i.isLt
      let e := es[i.1 - G.n]'hidx
      have hmem := (mem_edgesList_iff G e.1 e.2).mp (List.getElem_mem hidx)
      set d : Fin G.n :=
        if distEst x.ef e.1 < distEst x.ef e.2 then ⟨e.2, hmem.2.1⟩ else ⟨e.1, hmem.1⟩
      have hstep : parFn i = liftV d := by
        ext; simp only [parFn, liftV, hi, ↓reduceDIte, d]; split_ifs <;> rfl
      have hle : T'.distToRoot i ≤ T.distToRoot d + 1 := by
        refine T'.distToRoot_le_of_iterate_eq ?_
        change parFn (parFn^[T.distToRoot d + 1] i) = parFn^[T.distToRoot d + 1] i
        rw [Function.iterate_succ_apply, hstep, hiter_lt, hparFn_lt]
        have hrt := T.parent_rootOf d
        rw [T.rootOf_eq] at hrt
        exact congrArg liftV hrt
      have hd := T.depthOf_le_depth d
      rw [RootedForest.depthOf_eq] at hd
      omega
  have htau' : tauEst ef' ≤ tauEst x.ef + 1 := by
    rw [tauEst_eq_depth hef', tauEst_eq_depth hef]
    have huniq : T' = ef'.elimForest hef' := ef'.elimForest_unique hef' T' hparFn_eq
    rw [← huniq]
    exact hdepth'
  have hbip' : ef'.graph.graph.IsBipartite := subdivideUGraph_isBipartite G
  have hpcc' : HasPartialCycleCover ef'.graph.graph x.k (2 * x.ℓ) ↔
      HasPartialCycleCover G.graph x.k x.ℓ := by
    change HasPartialCycleCover (subdivideUGraph G).graph x.k (2 * x.ℓ) ↔ _
    rw [hasPartialCycleCover_iff_of_iso (subdivideUGraph_iso G) x.k (2 * x.ℓ)]
    exact (hasPartialCycleCover_subdivideGraph_iff G.graph x.k x.ℓ).symm
  exact ⟨hef', hbip', htau', hpcc'⟩

theorem tauEst_subdivideInput_le (x : PartialCycleCoverInput) :
    tauEst (subdivideInput x).ef ≤ tauEst x.ef + 1 := by
  by_cases hv : isValidElimForestBool x.ef = true
  · exact (subdivideInput_spec ((isValidElimForestBool_iff x.ef).mp hv)).2.2.1
  · have hsub : (subdivideInput x).ef = emptyElimForest := by
      unfold subdivideInput; simp [Bool.eq_false_iff.mpr hv]
    rw [hsub, tauEst_emptyElimForest]
    omega

theorem subdivideUGraph_polyTime :
    ComputableInPolyTime subdivideUGraph encUGraph encUGraph := by
  refine ugraphBuild_polyTime (g := fun G i j =>
    let es := edgesList G
    if i < G.n && decide (G.n ≤ j) then
      let e := es.getD (j - G.n) (0, 0)
      (i == e.1) || (i == e.2)
    else if j < G.n && decide (G.n ≤ i) then
      let e := es.getD (i - G.n) (0, 0)
      (j == e.1) || (j == e.2)
    else false) ?_ ?_ ?_
  · exact (unary_add.comp (ugraphN_polyTime.prod
      ((length_list (encPair encUnary encUnary)).comp edgesList_polyTime))).of_enc_eq fun _ => by
        simp only [Function.comp_apply, subdivideUGraph]
  · let enc := encPair (encPair encUGraph encUnary) encUnary
    have hG : ComputableInPolyTime (fun q : (UGraphInstance × ℕ) × ℕ => q.1.1) enc encUGraph :=
      (fst _ _).fst'
    have hi : ComputableInPolyTime (fun q : (UGraphInstance × ℕ) × ℕ => q.1.2) enc encUnary :=
      (fst _ _).snd'
    have hj : ComputableInPolyTime (fun q : (UGraphInstance × ℕ) × ℕ => q.2) enc encUnary :=
      snd _ _
    have hn := ugraphN_polyTime.comp hG
    have hes := edgesList_polyTime.comp hG
    have hc1 := bool_and' (unary_lt' hi hn) (unary_le' hn hj)
    have hc2 := bool_and' (unary_lt' hj hn) (unary_le' hn hi)
    have he1 := listGetDWithInput hes (unary_sub.comp (hj.prod hn)) (0, 0)
    have he2 := listGetDWithInput hes (unary_sub.comp (hi.prod hn)) (0, 0)
    have hb1 := bool_or' (unary_beq hi he1.fst') (unary_beq hi he1.snd')
    have hb2 := bool_or' (unary_beq hj he2.fst') (unary_beq hj he2.snd')
    exact (hc1.ite' hb1 (hc2.ite' hb2 (const (encOut := encBool) false))).of_enc_eq fun _ => by
      simp only [Function.comp_apply]
  · intro G i j
    rfl

theorem subdivideInput_polyTime :
    ComputableInPolyTime subdivideInput encPartialCycleCoverInput encPartialCycleCoverInput := by
  have hef := pccInput_ef_polyTime
  have hk := pccInput_k_polyTime
  have hl := pccInput_l_polyTime
  have hG := elimForestInput_graph_polyTime.comp hef
  have hpar := elimForestInput_parent_polyTime.comp hef
  have hn := ugraphN_polyTime.comp hG
  have hes := edgesList_polyTime.comp hG
  have hvalid := isValidElimForestBool_polyTime.comp hef
  have hG' := subdivideUGraph_polyTime.comp hG
  have hpar1 : ComputableInPolyTime
      (fun x : PartialCycleCoverInput =>
        (List.range x.ef.graph.n).map fun i => x.ef.parent.getD i i)
      encPartialCycleCoverInput (encList encNat) := by
    refine mapWithInput (range.comp hn) ?_
    have hx := fst encPartialCycleCoverInput encUnary
    have hi := snd encPartialCycleCoverInput encUnary
    exact (optionGetDWithInput (getElem? (hpar.comp hx) hi) (unary_to_binary.comp hi)).of_enc_eq
      fun q => by simp only [Function.comp_apply, List.getD_eq_getElem?_getD]
  have hpar2 : ComputableInPolyTime
      (fun x : PartialCycleCoverInput =>
        (edgesList x.ef.graph).map fun e =>
          if distEst x.ef e.1 < distEst x.ef e.2 then e.2 else e.1)
      encPartialCycleCoverInput (encList encNat) := by
    refine mapWithInput hes ?_
    have hx := fst encPartialCycleCoverInput (encPair encUnary encUnary)
    have he := snd encPartialCycleCoverInput (encPair encUnary encUnary)
    have hd1 := distEst_polyTime.comp ((hef.comp hx).prod he.fst')
    have hd2 := distEst_polyTime.comp ((hef.comp hx).prod he.snd')
    exact ((unary_lt' hd1 hd2).ite' (unary_to_binary.comp he.snd')
      (unary_to_binary.comp he.fst')).of_enc_eq fun q => by
        simp only [Function.comp_apply, decide_eq_true_eq]
  have hpar' := (listAppend encNat).comp (hpar1.prod hpar2)
  have hef' : ComputableInPolyTime
      (fun x : PartialCycleCoverInput =>
        (⟨subdivideUGraph x.ef.graph,
          (List.range x.ef.graph.n).map (fun i => x.ef.parent.getD i i) ++
          (edgesList x.ef.graph).map (fun e =>
            if distEst x.ef e.1 < distEst x.ef e.2 then e.2 else e.1)⟩ : ElimForestInput))
      encPartialCycleCoverInput encElimForestInput :=
    (hG'.prod hpar').of_enc_eq fun _ => by
      simp only [Function.comp_apply, encElimForestInput_apply]
  have hl2 := binary_mul' (const (encOut := encNat) 2) hl
  have hyes : ComputableInPolyTime
      (fun x : PartialCycleCoverInput =>
        (⟨⟨subdivideUGraph x.ef.graph,
          (List.range x.ef.graph.n).map (fun i => x.ef.parent.getD i i) ++
          (edgesList x.ef.graph).map (fun e =>
            if distEst x.ef e.1 < distEst x.ef e.2 then e.2 else e.1)⟩,
          x.k, 2 * x.ℓ⟩ : PartialCycleCoverInput))
      encPartialCycleCoverInput encPartialCycleCoverInput :=
    (hef'.prod (hk.prod hl2)).of_enc_eq fun _ => by
      simp only [encPartialCycleCoverInput_apply]
  exact (hvalid.ite' hyes
    (const (encOut := encPartialCycleCoverInput) ⟨emptyElimForest, 0, 1⟩)).of_enc_eq fun _ => by
      simp only [Function.comp_apply, subdivideInput]

/-! ### General-graph verifier and main theorems -/

/-- Deterministic seeded verifier for general graphs (`main.tex:665-671`), obtained by composing
`subdivideInput` with `bipartitePccVerifier`. -/
@[expose]
def generalPccVerifier (p : PartialCycleCoverInput × List Bool) : Bool :=
  bipartitePccVerifier (subdivideInput p.1, p.2)

/-- Native certificate for `generalPccVerifier`. -/
noncomputable def generalPccCert :
    NativeCertificate generalPccVerifier (encPair encPartialCycleCoverInput encBits) encBool :=
  bipartitePccCert.comp (NativeCertificate.ofPolyTime
    ((subdivideInput_polyTime.comp (fst encPartialCycleCoverInput encBits)).prod
      (snd encPartialCycleCoverInput encBits)))

theorem generalPccCert_factorTimePolySpace :
    generalPccCert.FactorTimePolySpace (fun p => 4 ^ tauEst p.1.ef) := by
  unfold generalPccCert
  have h1 := bipartitePccCert_factorTimePolySpace.comp_polyPre
    (K₂ := fun q : PartialCycleCoverInput × List Bool => 4 ^ tauEst q.1.ef)
    ((subdivideInput_polyTime.comp (fst encPartialCycleCoverInput encBits)).prod
      (snd encPartialCycleCoverInput encBits))
    (fun _ => Nat.one_le_pow _ _ (by omega))
  exact h1.mono_const 4 fun p => by
    have htau := tauEst_subdivideInput_le p.1
    calc 4 ^ tauEst (subdivideInput p.1).ef
        ≤ 4 ^ (tauEst p.1.ef + 1) := Nat.pow_le_pow_right (by omega) htau
      _ = 4 * 4 ^ tauEst p.1.ef := by rw [pow_succ, Nat.mul_comm]

/-- Soundness of `generalPccVerifier` on arbitrary valid graphs. -/
theorem generalPccVerifier_sound {x : PartialCycleCoverInput} (hef : x.ef.IsValid) :
    (¬HasPartialCycleCover x.ef.graph.graph x.k x.ℓ →
      ∀ randBits : List Bool, generalPccVerifier (x, randBits) = false) ∧
    (HasPartialCycleCover x.ef.graph.graph x.k x.ℓ →
      (1 / 2 : ENNReal) ≤
        ((Cslib.BitString.uniformList (randBitCount (subdivideInput x).ef.graph)).map
          fun w => [generalPccVerifier (x, w)]) [true]) := by
  obtain ⟨hef', hbip', _, hpcc'⟩ := subdivideInput_spec hef
  have hsound := bipartitePccVerifier_sound hef' hbip'
  exact ⟨fun hno bits => hsound.1 (mt hpcc'.mp hno) bits,
    fun hyes => hsound.2 (hpcc'.mpr hyes)⟩

/-- **Corollary (`main.tex:665-667`)** and **Theorem `theorem:main:partialcyclecover`**
(`main.tex:162-165`):
There is a fair-coin multi-tape probabilistic Turing machine that, given any encoded graph `G`,
numbers `k, ℓ ∈ ℕ`, and an elimination forest of depth `τ` for `G`, solves `Partial Cycle Cover`
in worst-case halting time `C · 4 ^ τ · (|input| + 1) ^ E` and all-branch workspace
`C · (|input| + 1) ^ E` (`toNTM.RunsInSpace`), making **zero false positives** and at most `1 / 2`
false-negative probability. -/
theorem corollary_partialcyclecover_general :
    ∃ (C E k : ℕ) (State : Type) (_ : Finite State) (machine : MultiTapePTM k Bool State),
      ∀ (x : PartialCycleCoverInput),
        let Tbound := C * 4 ^ tauEst x.ef * ((encPartialCycleCoverInput x).length + 1) ^ E
        let Sbound := C * ((encPartialCycleCoverInput x).length + 1) ^ E
        (∀ final ∈ (ProbComp.eval (machine.runClosedConfigFrom Tbound
          (machine.initialConfig (encPartialCycleCoverInput x)))).support,
            final.tapes.state = none) ∧
        machine.toNTM.RunsInSpace (encPartialCycleCoverInput x) Sbound ∧
        ∀ (hef : x.ef.IsValid),
          tauEst x.ef = (x.ef.elimForest hef).depth ∧
          (¬HasPartialCycleCover x.ef.graph.graph x.k x.ℓ →
            ProbComp.eval (machine.runClosed Tbound (encPartialCycleCoverInput x)) =
              PMF.pure [false]) ∧
          (HasPartialCycleCover x.ef.graph.graph x.k x.ℓ →
            (1 / 2 : ENNReal) ≤
              ProbComp.eval (machine.runClosed Tbound (encPartialCycleCoverInput x)) [true]) := by
  have hℓ_poly : ComputableInPolyTime
      (fun x : PartialCycleCoverInput => randBitCount (subdivideInput x).ef.graph)
      encPartialCycleCoverInput encUnary :=
    randBitCount_polyTime.comp
      (elimForestInput_graph_polyTime.comp (pccInput_ef_polyTime.comp subdivideInput_polyTime))
  obtain ⟨C, E, k, State, hFin, machine, hmach⟩ :=
    exists_monteCarlo_of_verifier (tau := fun x : PartialCycleCoverInput => tauEst x.ef)
      hℓ_poly generalPccCert_factorTimePolySpace
  refine ⟨C, E, k, State, hFin, machine, fun x => ?_⟩
  obtain ⟨hhalt, hspace, heval⟩ := hmach x
  refine ⟨hhalt, hspace, fun hef => ⟨tauEst_eq_depth hef, ?_, ?_⟩⟩
  · intro hno
    rw [heval]
    have hconst :
        (fun w : List Bool => [generalPccVerifier (x, w)]) = Function.const _ [false] := by
      funext w
      rw [(generalPccVerifier_sound hef).1 hno w]
      rfl
    rw [hconst, PMF.map_const]
  · intro hyes
    rw [heval]
    exact (generalPccVerifier_sound hef).2 hyes

/-- **Theorem `theorem:main:partialcyclecover`** (`main.tex:162-165`):
Headline theorem from the introduction of `arXiv:2603.24492`, proved directly from
`corollary_partialcyclecover_general`. -/
theorem theorem_main_partialcyclecover :
    ∃ (C E k : ℕ) (State : Type) (_ : Finite State) (machine : MultiTapePTM k Bool State),
      ∀ (x : PartialCycleCoverInput),
        let Tbound := C * 4 ^ tauEst x.ef * ((encPartialCycleCoverInput x).length + 1) ^ E
        let Sbound := C * ((encPartialCycleCoverInput x).length + 1) ^ E
        (∀ final ∈ (ProbComp.eval (machine.runClosedConfigFrom Tbound
          (machine.initialConfig (encPartialCycleCoverInput x)))).support,
            final.tapes.state = none) ∧
        machine.toNTM.RunsInSpace (encPartialCycleCoverInput x) Sbound ∧
        ∀ (hef : x.ef.IsValid),
          tauEst x.ef = (x.ef.elimForest hef).depth ∧
          (¬HasPartialCycleCover x.ef.graph.graph x.k x.ℓ →
            ProbComp.eval (machine.runClosed Tbound (encPartialCycleCoverInput x)) =
              PMF.pure [false]) ∧
          (HasPartialCycleCover x.ef.graph.graph x.k x.ℓ →
            (1 / 2 : ENNReal) ≤
              ProbComp.eval (machine.runClosed Tbound (encPartialCycleCoverInput x)) [true]) :=
  corollary_partialcyclecover_general

end Papers.arxiv_2603_24492
