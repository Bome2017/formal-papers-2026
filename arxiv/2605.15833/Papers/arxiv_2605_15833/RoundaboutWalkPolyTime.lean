module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Lahtin, Viktor Zamaraev, "Exploration
   of $k$-edge-deficient temporal graphs in linear time", arXiv:2605.15833 (v1),
   https://arxiv.org/abs/2605.15833v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_15833.RoundaboutSimPolyTime

import Mathlib.Tactic.Ring

/-!
# Polynomial-Time Single-Agent Roundabout Walk Reconstruction

This module formalizes the deterministic polynomial-time `Turing.FinTM2` reconstruction of a
single virtual agent's temporal walk along a DFS tour during `t` roundabout snapshots for Ivan
Lahtin and Viktor Zamaraev, *"Exploration of $k$-edge-deficient temporal graphs in linear time"*
(`arXiv:2605.15833v1`), proved under standard Lean axioms:

* `simAgentWalkLen`, `simAgentWalkVertBits`, `simAgentWalkTimeBits`, their parameterized
  `ComputableInPolyTime` combinators, and `simAgentWalk_spec`: polynomial-time reconstruction of
  `p.length`, `walkVertexBits I.1 p.length p.vertices`, and
  `walkTimeBits I.2.lifetime p.length p.times` for an agent starting at `tour.vertex i`.

## Source correspondence

* `main.tex`, Section 2.3
  and Section 3.1 (`\label{subsec:efficient-given-tree}`, lines 584–594): single-agent roundabout
  schedule reconstruction supporting `\label{lem:known-span-exploration}`, and
  `\label{cor:k-deficient-always-connected}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_15833

open SimpleGraph Computability Turing TemporalGraph

private abbrev PBool := (id : List Bool → List Bool)
private lemma pfst {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ] {ea : α → List αΓ}
    {eb : β → List βΓ} : ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst :=
  computableInPolyTime_fst ea eb
private lemma psnd {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ] {ea : α → List αΓ}
    {eb : β → List βΓ} : ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd :=
  computableInPolyTime_snd ea eb
private lemma finite_of_poly {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
    {f : α → β} (h : ComputableInPolyTime ea eb f) : Finite αΓ := by
  rcases computableInPolyTime_iff.mp h with ⟨M⟩; let _ := M.tm.Γk₀Fin
  exact Finite.of_equiv _ M.inputAlphabet
private lemma pconst {α β αΓ βΓ : Type} [Finite αΓ] (ea : α → List αΓ)
    (eb : β → List βΓ) (c : β) : ComputableInPolyTime ea eb (fun _ ↦ c) :=
  computableInPolyTime_const ea eb c
private lemma padd {α αΓ : Type} {ea : α → List αΓ} {fa fb : α → ℕ}
    (ha : ComputableInPolyTime ea unaryUnit fa) (hb : ComputableInPolyTime ea unaryUnit fb) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ fa x + fb x) :=
  (ha.prodMk hb).comp computableInPolyTime_add_unary
private lemma psub {α αΓ : Type} {ea : α → List αΓ} {fa fb : α → ℕ}
    (ha : ComputableInPolyTime ea unaryUnit fa) (hb : ComputableInPolyTime ea unaryUnit fb) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ fa x - fb x) :=
  (ha.prodMk hb).comp computableInPolyTime_sub_unary
private lemma pmul {α αΓ : Type} {ea : α → List αΓ} {fa fb : α → ℕ}
    (ha : ComputableInPolyTime ea unaryUnit fa) (hb : ComputableInPolyTime ea unaryUnit fb) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ fa x * fb x) :=
  (ha.prodMk hb).comp computableInPolyTime_mul_unary
private lemma pmod {α αΓ : Type} {ea : α → List αΓ} {fa fb : α → ℕ}
    (ha : ComputableInPolyTime ea unaryUnit fa) (hb : ComputableInPolyTime ea unaryUnit fb) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ fa x % fb x) :=
  (ha.prodMk hb).comp computableInPolyTime_mod_unary
private lemma psucc {α αΓ : Type} {ea : α → List αΓ} {fa : α → ℕ}
    (ha : ComputableInPolyTime ea unaryUnit fa) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ fa x + 1) :=
  ha.comp computableInPolyTime_succ_unary
private lemma pgetD {α αΓ : Type} {ea : α → List αΓ} {fl : α → List Bool} {fi : α → ℕ}
    (hl : ComputableInPolyTime ea PBool fl) (hi : ComputableInPolyTime ea unaryUnit fi) :
    ComputableInPolyTime ea encodeBool (fun x ↦ (fl x).getD (fi x) false) :=
  (hl.prodMk hi).comp computableInPolyTime_list_getD
private lemma papp {α αΓ : Type} {ea : α → List αΓ} {fl₁ fl₂ : α → List Bool}
    (h₁ : ComputableInPolyTime ea PBool fl₁) (h₂ : ComputableInPolyTime ea PBool fl₂) :
    ComputableInPolyTime ea PBool (fun x ↦ fl₁ x ++ fl₂ x) :=
  (h₁.prodMk h₂).comp computableInPolyTime_list_append
private lemma prep {α αΓ : Type} {ea : α → List αΓ} {fn : α → ℕ} {fb : α → Bool}
    (hn : ComputableInPolyTime ea unaryUnit fn) (hb : ComputableInPolyTime ea encodeBool fb) :
    ComputableInPolyTime ea PBool (fun x ↦ List.replicate (fn x) (fb x)) :=
  (hn.prodMk hb).comp computableInPolyTime_list_replicate

private def sliceBool (off len : ℕ) (st : List Bool) : List Bool :=
  (List.range len).map (fun k ↦ st.getD (off + k) false)

@[simp] private lemma length_sliceBool (off len : ℕ) (st : List Bool) :
    (sliceBool off len st).length = len := by simp [sliceBool]

private lemma sliceBool_mid (A B C : List Bool) :
    sliceBool A.length B.length (A ++ B ++ C) = B := by
  refine List.ext_getElem (by simp) fun k hk₁ hk₂ ↦ ?_
  simp only [sliceBool, List.length_map, List.length_range] at hk₁
  simp only [sliceBool, List.getElem_map, List.getElem_range]
  rw [List.append_assoc, List.getD_eq_getElem _ _ (by simp; omega),
    List.getElem_append_right (Nat.le_add_right _ _)]
  simp [List.getElem_append_left hk₂]

private lemma poly_sliceBool {α αΓ : Type} {ea : α → List αΓ} {foff flen : α → ℕ}
    {fst : α → List Bool} (hoff : ComputableInPolyTime ea unaryUnit foff)
    (hlen : ComputableInPolyTime ea unaryUnit flen) (hst : ComputableInPolyTime ea PBool fst) :
    ComputableInPolyTime ea PBool (fun x ↦ sliceBool (foff x) (flen x) (fst x)) := by
  have : Finite αΓ := finite_of_poly hoff
  exact hlen.build_bool_list (pgetD (pfst.comp hst) (padd (pfst.comp hoff) psnd))

private lemma flatMap_finRange_eq_range {β : Type*} (M : ℕ) (f : ℕ → List β) :
    ((List.finRange M).flatMap fun k ↦ f k.1) = (List.range M).flatMap f := by
  have hm : (List.finRange M).map Fin.val = List.range M :=
    List.ext_getElem (by simp) fun _ _ _ ↦ by simp
  rw [← hm, List.flatMap_map]

private lemma length_flatMap_range_of_eq {β : Type*} (M W : ℕ) (f : ℕ → List β)
    (hf : ∀ i < M, (f i).length = W) : ((List.range M).flatMap f).length = M * W := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.length_append, ih fun i hi ↦ hf i (by omega),
      hf M (Nat.lt_succ_self M), Nat.add_one_mul]

private lemma natArrayRead_flatMap_range_natCellEncode (M W : ℕ) (f : ℕ → ℕ)
    {i : ℕ} (hi : i < M) :
    natArrayRead ((List.range M).flatMap fun k ↦ natCellEncode W (f k)) W i = min (f i) W := by
  rw [← flatMap_finRange_eq_range]
  exact natArrayRead_flatMap_natCellEncode (fun k : Fin M ↦ f k.1) ⟨i, hi⟩

private lemma natArrayRead_natCellEncode_zero (W v : ℕ) :
    natArrayRead (natCellEncode W v) W 0 = min v W := by
  simpa using natArrayRead_flatMap_range_natCellEncode 1 W (fun _ ↦ v) Nat.one_pos

private lemma getD_flatMap_range_of_eq (M W : ℕ) (f : ℕ → List Bool)
    (hf : ∀ i < M, (f i).length = W) {i : ℕ} (hi : i < M) {k : ℕ} (hk : k < W) (d : Bool) :
    ((List.range M).flatMap f).getD (i * W + k) d = (f i).getD k d := by
  induction M with
  | zero => simp at hi
  | succ M ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil]
    have hpre : ((List.range M).flatMap f).length = M * W :=
      length_flatMap_range_of_eq M W f fun j hj ↦ hf j (Nat.lt_succ_of_lt hj)
    have htot : ((List.range M).flatMap f ++ f M).length = (M + 1) * W := by
      rw [List.length_append, hpre, hf M (Nat.lt_succ_self M), Nat.add_one_mul]
    have hlt_tot : i * W + k < ((List.range M).flatMap f ++ f M).length := by
      rw [htot]
      exact (by rw [Nat.add_one_mul]; omega : i * W + k < (i + 1) * W).trans_le
        (Nat.mul_le_mul_right W hi)
    by_cases him : i < M
    · have hlt : i * W + k < ((List.range M).flatMap f).length := by
        rw [hpre]
        exact (by rw [Nat.add_one_mul]; omega : i * W + k < (i + 1) * W).trans_le
          (Nat.mul_le_mul_right W him)
      rw [List.getD_eq_getElem _ _ hlt_tot, List.getElem_append_left hlt,
        ← List.getD_eq_getElem _ d hlt]
      exact ih (fun j hj ↦ hf j (Nat.lt_succ_of_lt hj)) him
    · have hieq : i = M := by omega
      subst hieq
      have hge : ((List.range i).flatMap f).length ≤ i * W + k := by rw [hpre]; omega
      have hltf : k < (f i).length := by rw [hf i hi]; exact hk
      rw [List.getD_eq_getElem _ _ hlt_tot, List.getElem_append_right hge,
        List.getD_eq_getElem _ _ hltf]
      congr 1; omega

/-! ### Single-Agent Simulation Walk Reconstruction (`simAgentWalk`) -/

private noncomputable def simWalkInit
    (p : (((FinTemporalGraph × List Bool) × List Bool) × ℕ) × ℕ) : List Bool :=
  let I := p.1.1.1.1; let tourBits := p.1.1.1.2; let t := p.1.2; let i := p.2
  natCellEncode (t + 1) 0 ++
    ((natCellEncode I.1 (natArrayRead tourBits I.1 (i % (2 * (I.1 - 1)))) ++
      List.replicate (t * I.1) false) ++
      List.replicate (t * I.2.lifetime) false)

private lemma length_simWalkInit (I : FinTemporalGraph) (tourBits snapsBits : List Bool)
    (t i : ℕ) :
    (simWalkInit ((((I, tourBits), snapsBits), t), i)).length =
      (t + 1) + (t + 1) * I.1 + t * I.2.lifetime := by
  simp only [simWalkInit, List.length_append, length_natCellEncode, List.length_replicate]
  rw [Nat.add_one_mul]; omega

private noncomputable def simWalkStep
    (q : (((((FinTemporalGraph × List Bool) × List Bool) × ℕ) × ℕ) × ℕ) × List Bool) :
    List Bool :=
  let I := q.1.1.1.1.1.1; let tourBits := q.1.1.1.1.1.2; let snapsBits := q.1.1.1.1.2
  let t := q.1.1.1.2; let i := q.1.1.2; let s := q.1.2; let st := q.2
  let n := I.1; let L := I.2.lifetime; let N := 2 * (n - 1); let Wm := t + 1
  let mCell := sliceBool 0 Wm st
  let vertsArr := sliceBool Wm (Wm * n) st
  let timesArr := sliceBool (Wm + Wm * n) (t * L) st
  let m := natArrayRead mCell Wm 0
  let cur := (i + m) % N; let nxt := (cur + 1) % N
  let u := natArrayRead tourBits n cur; let v := natArrayRead tourBits n nxt
  let snapIdx := natArrayRead snapsBits (L + 1) s
  if temporalAdjBool I snapIdx u v then
    natCellEncode Wm (m + 1) ++
      natArrayWrite vertsArr Wm n (m + 1) v ++
      natArrayWrite timesArr t L m snapIdx
  else
    mCell ++ vertsArr ++ timesArr

private lemma simWalkStep_apply (I : FinTemporalGraph) (tourBits snapsBits : List Bool)
    (t i s : ℕ) (st : List Bool) :
    simWalkStep ((((((I, tourBits), snapsBits), t), i), s), st) =
      let n := I.1; let L := I.2.lifetime; let N := 2 * (n - 1); let Wm := t + 1
      let mCell := sliceBool 0 Wm st
      let vertsArr := sliceBool Wm (Wm * n) st
      let timesArr := sliceBool (Wm + Wm * n) (t * L) st
      let m := natArrayRead mCell Wm 0
      let cur := (i + m) % N; let nxt := (cur + 1) % N
      let u := natArrayRead tourBits n cur; let v := natArrayRead tourBits n nxt
      let snapIdx := natArrayRead snapsBits (L + 1) s
      if temporalAdjBool I snapIdx u v then
        natCellEncode Wm (m + 1) ++
          natArrayWrite vertsArr Wm n (m + 1) v ++
          natArrayWrite timesArr t L m snapIdx
      else
        mCell ++ vertsArr ++ timesArr := rfl

private lemma length_simWalkStep (I : FinTemporalGraph) (tourBits snapsBits : List Bool)
    (t i s : ℕ) (st : List Bool) :
    (simWalkStep ((((((I, tourBits), snapsBits), t), i), s), st)).length =
      (t + 1) + (t + 1) * I.1 + t * I.2.lifetime := by
  rw [simWalkStep_apply]; dsimp only
  split_ifs <;> simp only [List.length_append, length_natCellEncode, length_natArrayWrite,
    length_sliceBool]

private noncomputable def simWalkFinal (I : FinTemporalGraph) (tourBits snapsBits : List Bool)
    (t i : ℕ) : List Bool :=
  iterUnary simWalkStep simWalkInit ((((I, tourBits), snapsBits), t), i) t

/-- Number of steps of the reconstructed temporal walk for agent `i`. -/
noncomputable def simAgentWalkLen (I : FinTemporalGraph) (tourBits snapsBits : List Bool)
    (t i : ℕ) : ℕ :=
  natArrayRead (sliceBool 0 (t + 1) (simWalkFinal I tourBits snapsBits t i)) (t + 1) 0

/-- Encoded vertex array (`walkVertexBits`) of the reconstructed temporal walk for agent `i`. -/
noncomputable def simAgentWalkVertBits (I : FinTemporalGraph) (tourBits snapsBits : List Bool)
    (t i : ℕ) : List Bool :=
  sliceBool (t + 1) ((simAgentWalkLen I tourBits snapsBits t i + 1) * I.1)
    (simWalkFinal I tourBits snapsBits t i)

/-- Encoded timestamp array (`walkTimeBits`) of the reconstructed temporal walk for agent `i`. -/
noncomputable def simAgentWalkTimeBits (I : FinTemporalGraph) (tourBits snapsBits : List Bool)
    (t i : ℕ) : List Bool :=
  sliceBool (t + 1 + (t + 1) * I.1)
    (simAgentWalkLen I tourBits snapsBits t i * I.2.lifetime)
    (simWalkFinal I tourBits snapsBits t i)

private lemma poly_simWalkFinal {α αΓ : Type} {ea : α → List αΓ}
    {fI : α → FinTemporalGraph} {ftour fsnaps : α → List Bool} {ft fi : α → ℕ}
    (hI : ComputableInPolyTime ea encodeFinTemporalGraph fI)
    (htour : ComputableInPolyTime ea (id : List Bool → List Bool) ftour)
    (hsnaps : ComputableInPolyTime ea (id : List Bool → List Bool) fsnaps)
    (ht : ComputableInPolyTime ea unaryUnit ft)
    (hi : ComputableInPolyTime ea unaryUnit fi) :
    ComputableInPolyTime ea PBool
      (fun a ↦ simWalkFinal (fI a) (ftour a) (fsnaps a) (ft a) (fi a)) := by
  have : Finite αΓ := finite_of_poly hI
  let enc0 := encodeProdList (encodeProdList (encodeProdList (encodeProdList
    encodeFinTemporalGraph PBool) PBool) unaryUnit) unaryUnit
  have hI0 : ComputableInPolyTime enc0 encodeFinTemporalGraph (fun p ↦ p.1.1.1.1) :=
    ((pfst.comp pfst).comp pfst).comp pfst
  have htour0 : ComputableInPolyTime enc0 PBool (fun p ↦ p.1.1.1.2) :=
    ((pfst.comp pfst).comp pfst).comp psnd
  have hsnaps0 : ComputableInPolyTime enc0 PBool (fun p ↦ p.1.1.2) := (pfst.comp pfst).comp psnd
  have ht0 : ComputableInPolyTime enc0 unaryUnit (fun p ↦ p.1.2) := pfst.comp psnd
  have hi0 : ComputableInPolyTime enc0 unaryUnit (fun p ↦ p.2) := psnd
  have hn0 := (hI0.comp computableInPolyTime_numVerts).of_eq fun p ↦ numVerts_def p.1.1.1.1
  have hL0 := (hI0.comp computableInPolyTime_lifetime).of_eq fun p ↦ lifetime_def p.1.1.1.1
  have hN0 := pmul (pconst enc0 unaryUnit 2) (psub hn0 (pconst enc0 unaryUnit 1))
  have hWm0 := psucc ht0
  have hv0 := computableInPolyTime_natArrayRead_of htour0 hn0 (pmod hi0 hN0)
  have hinit : ComputableInPolyTime enc0 PBool simWalkInit :=
    (papp (computableInPolyTime_natCellEncode_of hWm0 (pconst enc0 unaryUnit 0))
      (papp (papp (computableInPolyTime_natCellEncode_of hn0 hv0)
        (prep (pmul ht0 hn0) (pconst enc0 encodeBool false)))
        (prep (pmul ht0 hL0) (pconst enc0 encodeBool false)))).of_eq fun _ ↦ rfl
  let encS := encodeProdList (encodeProdList enc0 unaryUnit) PBool
  have hpS : ComputableInPolyTime encS enc0 (fun q ↦ q.1.1) := pfst.comp pfst
  have hIS := hpS.comp hI0; have hnS := hpS.comp hn0; have hLS := hpS.comp hL0
  have hNS := hpS.comp hN0; have hWmS := hpS.comp hWm0; have htS := hpS.comp ht0
  have hiS := hpS.comp hi0; have htourS := hpS.comp htour0; have hsnapsS := hpS.comp hsnaps0
  have hsS : ComputableInPolyTime encS unaryUnit (fun q ↦ q.1.2) := pfst.comp psnd
  have hmCellS := poly_sliceBool (pconst encS unaryUnit 0) hWmS psnd
  have hvertsS := poly_sliceBool hWmS (pmul hWmS hnS) psnd
  have htimesS := poly_sliceBool (padd hWmS (pmul hWmS hnS)) (pmul htS hLS) psnd
  have hmS := computableInPolyTime_natArrayRead_of hmCellS hWmS (pconst encS unaryUnit 0)
  have hcurS := pmod (padd hiS hmS) hNS
  have hnxtS := pmod (psucc hcurS) hNS
  have huS := computableInPolyTime_natArrayRead_of htourS hnS hcurS
  have hvS := computableInPolyTime_natArrayRead_of htourS hnS hnxtS
  have hsnapS := computableInPolyTime_natArrayRead_of hsnapsS (psucc hLS) hsS
  have hadjS := computableInPolyTime_temporalAdjBool_of hIS hsnapS huS hvS
  have hbr1 := papp (papp (computableInPolyTime_natCellEncode_of hWmS (psucc hmS))
    (computableInPolyTime_natArrayWrite_of hvertsS hWmS hnS (psucc hmS) hvS))
    (computableInPolyTime_natArrayWrite_of htimesS htS hLS hmS hsnapS)
  have hbr2 := papp (papp hmCellS hvertsS) htimesS
  have hstep : ComputableInPolyTime encS PBool simWalkStep :=
    (ComputableInPolyTime.ite hadjS hbr1 hbr2).of_eq fun _ ↦ rfl
  let S : Polynomial ℕ :=
    (Polynomial.X + 1) + (Polynomial.X + 1) * Polynomial.X + Polynomial.X * Polynomial.X
  have hiter := ht0.iterate_unary hinit hstep S fun p j _ ↦ by
    have hlen : ∀ k, (iterUnary simWalkStep simWalkInit p k).length =
        (p.1.2 + 1) + (p.1.2 + 1) * p.1.1.1.1.1 + p.1.2 * p.1.1.1.1.2.lifetime := fun k ↦ by
      cases k with
      | zero => rw [iterUnary_zero]; exact length_simWalkInit _ _ _ _ _
      | succ k => rw [iterUnary_succ]; exact length_simWalkStep _ _ _ _ _ _ _
    rw [hlen j]
    have ht_le : p.1.2 ≤ (enc0 p).length := by simp [enc0]; omega
    have hn_le : p.1.1.1.1.1 ≤ (enc0 p).length := by
      simp [enc0, encodeFinTemporalGraph_def]; omega
    have hL_le : p.1.1.1.1.2.lifetime ≤ (enc0 p).length := by
      simp [enc0, encodeFinTemporalGraph_def]; omega
    simp only [S, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_one]
    exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_right ht_le 1)
      (Nat.mul_le_mul (Nat.add_le_add_right ht_le 1) hn_le)) (Nat.mul_le_mul ht_le hL_le)
  exact ((((hI.prodMk htour).prodMk hsnaps).prodMk ht).prodMk hi).comp hiter

/-- Parameterized polynomial-time combinator for `simAgentWalkLen`. -/
theorem computableInPolyTime_simAgentWalkLen_of {α αΓ : Type} {ea : α → List αΓ}
    {fI : α → FinTemporalGraph} {ftour fsnaps : α → List Bool} {ft fi : α → ℕ}
    (hI : ComputableInPolyTime ea encodeFinTemporalGraph fI)
    (htour : ComputableInPolyTime ea (id : List Bool → List Bool) ftour)
    (hsnaps : ComputableInPolyTime ea (id : List Bool → List Bool) fsnaps)
    (ht : ComputableInPolyTime ea unaryUnit ft) (hi : ComputableInPolyTime ea unaryUnit fi) :
    ComputableInPolyTime ea unaryUnit
      (fun a ↦ simAgentWalkLen (fI a) (ftour a) (fsnaps a) (ft a) (fi a)) := by
  have : Finite αΓ := finite_of_poly hI
  exact computableInPolyTime_natArrayRead_of
    (poly_sliceBool (pconst ea unaryUnit 0) (psucc ht) (poly_simWalkFinal hI htour hsnaps ht hi))
    (psucc ht) (pconst ea unaryUnit 0)

/-- Parameterized polynomial-time combinator for `simAgentWalkVertBits`. -/
theorem computableInPolyTime_simAgentWalkVertBits_of {α αΓ : Type} {ea : α → List αΓ}
    {fI : α → FinTemporalGraph} {ftour fsnaps : α → List Bool} {ft fi : α → ℕ}
    (hI : ComputableInPolyTime ea encodeFinTemporalGraph fI)
    (htour : ComputableInPolyTime ea (id : List Bool → List Bool) ftour)
    (hsnaps : ComputableInPolyTime ea (id : List Bool → List Bool) fsnaps)
    (ht : ComputableInPolyTime ea unaryUnit ft) (hi : ComputableInPolyTime ea unaryUnit fi) :
    ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun a ↦ simAgentWalkVertBits (fI a) (ftour a) (fsnaps a) (ft a) (fi a)) := by
  have : Finite αΓ := finite_of_poly hI
  have hn := (hI.comp computableInPolyTime_numVerts).of_eq fun a ↦ numVerts_def (fI a)
  have hlen := computableInPolyTime_simAgentWalkLen_of hI htour hsnaps ht hi
  exact poly_sliceBool (psucc ht) (pmul (psucc hlen) hn) (poly_simWalkFinal hI htour hsnaps ht hi)

/-- Parameterized polynomial-time combinator for `simAgentWalkTimeBits`. -/
theorem computableInPolyTime_simAgentWalkTimeBits_of {α αΓ : Type} {ea : α → List αΓ}
    {fI : α → FinTemporalGraph} {ftour fsnaps : α → List Bool} {ft fi : α → ℕ}
    (hI : ComputableInPolyTime ea encodeFinTemporalGraph fI)
    (htour : ComputableInPolyTime ea (id : List Bool → List Bool) ftour)
    (hsnaps : ComputableInPolyTime ea (id : List Bool → List Bool) fsnaps)
    (ht : ComputableInPolyTime ea unaryUnit ft) (hi : ComputableInPolyTime ea unaryUnit fi) :
    ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun a ↦ simAgentWalkTimeBits (fI a) (ftour a) (fsnaps a) (ft a) (fi a)) := by
  have : Finite αΓ := finite_of_poly hI
  have hn := (hI.comp computableInPolyTime_numVerts).of_eq fun a ↦ numVerts_def (fI a)
  have hL := (hI.comp computableInPolyTime_lifetime).of_eq fun a ↦ lifetime_def (fI a)
  have hlen := computableInPolyTime_simAgentWalkLen_of hI htour hsnaps ht hi
  exact poly_sliceBool (padd (psucc ht) (pmul (psucc ht) hn)) (pmul hlen hL)
    (poly_simWalkFinal hI htour hsnaps ht hi)

private lemma natArrayWrite_flatMap_natCellEncode (M W idx val : ℕ) (f : ℕ → ℕ) :
    natArrayWrite ((List.range M).flatMap fun k ↦ natCellEncode W (f k)) M W idx val =
      (List.range M).flatMap fun k ↦ natCellEncode W (if k = idx then val else f k) := by
  refine List.ext_getElem (by
      rw [length_natArrayWrite,
        length_flatMap_range_of_eq _ _ _ fun _ _ ↦ length_natCellEncode _ _])
    fun pos hpos₁ hpos₂ ↦ ?_
  rw [length_natArrayWrite] at hpos₁
  by_cases hW0 : W = 0
  · subst hW0; simp at hpos₁
  · have hWpos : 0 < W := Nat.pos_of_ne_zero hW0
    let k := pos / W; let r := pos % W
    have hkM : k < M := (Nat.div_lt_iff_lt_mul hWpos).mpr hpos₁
    have hrW : r < W := Nat.mod_lt pos hWpos
    have hpos_eq : k * W + r = pos := by
      dsimp only [k, r]; rw [Nat.mul_comm (pos / W) W]; exact Nat.div_add_mod pos W
    have hlt_kw : k * W + r < M * W := hpos_eq.symm ▸ hpos₁
    rw [← List.getD_eq_getElem _ false (by simpa [length_natArrayWrite] using hpos₁),
      ← List.getD_eq_getElem _ false hpos₂, ← hpos_eq]
    rw [getD_flatMap_range_of_eq M W _ (fun _ _ ↦ length_natCellEncode _ _) hkM hrW false]
    conv_rhs =>
      rw [natCellEncode_def, List.getD_eq_getElem _ _ (by simp [hrW]),
        List.getElem_map, List.getElem_range]
    rw [natArrayWrite_def, List.getD_eq_getElem _ _ (by simp [hlt_kw]),
      List.getElem_map, List.getElem_range]
    have hk_div : (k * W + r) / W = k := by
      rw [Nat.mul_comm k W, Nat.mul_add_div hWpos, Nat.div_eq_of_lt hrW, Nat.add_zero]
    have hr_mod : (k * W + r) % W = r := by
      rw [Nat.mul_comm k W, Nat.mul_add_mod, Nat.mod_eq_of_lt hrW]
    rw [hk_div, hr_mod]
    by_cases hki : k = idx
    · simp [hki]
    · simp only [beq_iff_eq, hki, ↓reduceIte]
      rw [getD_flatMap_range_of_eq M W _ (fun _ _ ↦ length_natCellEncode _ _) hkM hrW false,
        natCellEncode_def, List.getD_eq_getElem _ _ (by simp [hrW]), List.getElem_map,
        List.getElem_range]

private lemma sliceBool_flatMap_prefix (m M W : ℕ) (f : ℕ → List Bool)
    (hf : ∀ k < M, (f k).length = W) (hm : m ≤ M) :
    sliceBool 0 (m * W) ((List.range M).flatMap f) = (List.range m).flatMap f := by
  have hsplit : List.range M = List.range m ++ (List.range (M - m)).map (m + ·) := by
    rw [← List.range_add, show m + (M - m) = M by omega]
  rw [hsplit, List.flatMap_append]
  have hlen : ((List.range m).flatMap f).length = m * W :=
    length_flatMap_range_of_eq m W f fun k hk ↦ hf k (lt_of_lt_of_le hk hm)
  simpa [hlen] using sliceBool_mid ([] : List Bool) ((List.range m).flatMap f)
    (((List.range (M - m)).map (m + ·)).flatMap f)

private lemma flatMap_range_replicate_false (m W : ℕ) :
    (List.range m).flatMap (fun _ ↦ natCellEncode W 0) = List.replicate (m * W) false := by
  have h0 : natCellEncode W 0 = List.replicate W false := by
    rw [natCellEncode_eq_replicate_append]; simp
  rw [List.flatMap_congr fun _ _ ↦ h0]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, ih, Nat.succ_mul, List.replicate_add]

private lemma sliceBool_prefix_slice (off m M : ℕ) (hm : m ≤ M) (L : List Bool) :
    sliceBool off m L = sliceBool 0 m (sliceBool off M L) := by
  refine List.ext_getElem (by simp) fun pos h1 h2 ↦ ?_
  rw [length_sliceBool] at h1
  rw [← List.getD_eq_getElem _ false (by simp [h1]), ← List.getD_eq_getElem _ false h2]
  conv_lhs =>
    dsimp only [sliceBool]
    rw [List.getD_eq_getElem _ false (by simp only [List.length_map, List.length_range]; exact h1)]
    simp only [List.getElem_map, List.getElem_range]
  conv_rhs =>
    dsimp only [sliceBool]
    rw [List.getD_eq_getElem _ false (by simp only [List.length_map, List.length_range]; exact h1)]
    simp only [List.getElem_map, List.getElem_range, Nat.zero_add]
    rw [List.getD_eq_getElem _ false
      (by simp only [List.length_map, List.length_range]; omega)]
    simp only [List.getElem_map, List.getElem_range]

private lemma sliceBool_three_0 {A B C S : List Bool} {a : ℕ}
    (hS : S = A ++ (B ++ C)) (ha : A.length = a) : sliceBool 0 a S = A := by
  rw [hS, ← ha, ← List.append_assoc]; simpa using sliceBool_mid ([] : List Bool) A (B ++ C)

private lemma sliceBool_three_1 {A B C S : List Bool} {a b : ℕ}
    (hS : S = A ++ (B ++ C)) (ha : A.length = a) (hb : B.length = b) :
    sliceBool a b S = B := by
  rw [hS, ← ha, ← hb, ← List.append_assoc]; exact sliceBool_mid A B C

private lemma sliceBool_three_2 {A B C S : List Bool} {a b c : ℕ}
    (hS : S = A ++ (B ++ C)) (ha : A.length = a) (hb : B.length = b) (hc : C.length = c) :
    sliceBool (a + b) c S = C := by
  rw [hS, ← List.append_assoc]
  have h := sliceBool_mid (A ++ B) C ([] : List Bool)
  rwa [List.length_append, ha, hb, hc, List.append_nil] at h

/-- Exact specification of `simAgentWalkLen`, `simAgentWalkVertBits`, and `simAgentWalkTimeBits`:
there exists a valid temporal walk `p` in `I.2` from `tour.vertex i` to
`tour.vertex (agentState tour snap i t)` whose length, vertex bits, and timestamp bits match the
reconstructed outputs, whose timestamps come from `τ`, and whose visited vertices contain
`{tour.vertex q | q ∈ visitedStates tour snap i t}`. -/
theorem simAgentWalk_spec (I : FinTemporalGraph) (tourBits snapsBits : List Bool) {t : ℕ}
    (_hn : 2 ≤ I.1) {T : SimpleGraph (Fin I.1)} (tour : DFSTour T (2 * (I.1 - 1)))
    (htour : ∀ j : Fin (2 * (I.1 - 1)), (tour.vertex j).1 = natArrayRead tourBits I.1 j.1)
    (τ : Fin t → Fin I.2.lifetime) (hτ : StrictMono τ)
    (hsnaps : ∀ s : Fin t, natArrayRead snapsBits (I.2.lifetime + 1) s.1 = (τ s).1)
    (i : Fin (2 * (I.1 - 1))) :
    let snap : ℕ → SimpleGraph (Fin I.1) :=
      fun s ↦ if hs : s < t then I.2.snapshot (τ ⟨s, hs⟩) else ⊥
    ∃ p : I.2.TemporalWalk (tour.vertex i) (tour.vertex (agentState tour snap i t)),
      p.length = simAgentWalkLen I tourBits snapsBits t i.1 ∧
      walkVertexBits I.1 p.length p.vertices = simAgentWalkVertBits I tourBits snapsBits t i.1 ∧
      walkTimeBits I.2.lifetime p.length p.times =
        simAgentWalkTimeBits I tourBits snapsBits t i.1 ∧
      (∀ r : Fin p.length, ∃ s : Fin t, p.times r = τ s) ∧
      (∀ q ∈ visitedStates tour snap i t, tour.vertex q ∈ p.visitedSet) := by
  classical
  let n := I.1; let L := I.2.lifetime; let N := 2 * (n - 1); let Wm := t + 1
  let snap : ℕ → SimpleGraph (Fin I.1) :=
    fun s ↦ if hs : s < t then I.2.snapshot (τ ⟨s, hs⟩) else ⊥
  let fn :=
    fun s ↦ iterUnary simWalkStep simWalkInit ((((I, tourBits), snapsBits), t), i.1) s
  let vEnc {u : Fin n} (p : I.2.TemporalWalk (tour.vertex i) u) : List Bool :=
    (List.range Wm).flatMap fun k ↦
      natCellEncode n
        (if hk : k ≤ p.length then (p.vertices ⟨k, Nat.lt_succ_of_le hk⟩).1 else 0)
  let tEnc {u : Fin n} (p : I.2.TemporalWalk (tour.vertex i) u) : List Bool :=
    (List.range t).flatMap fun k ↦
      natCellEncode L (if hk : k < p.length then (p.times ⟨k, hk⟩).1 else 0)
  have hinv : ∀ s ≤ t,
      ∃ p : I.2.TemporalWalk (tour.vertex i) (tour.vertex (agentState tour snap i s)),
        p.length = agentMoves tour snap i s ∧
        (∀ r : Fin p.length, ∃ s' : Fin t, s'.1 < s ∧ p.times r = τ s') ∧
        (∀ q ∈ visitedStates tour snap i s, tour.vertex q ∈ p.visitedSet) ∧
        fn s = natCellEncode Wm p.length ++ (vEnc p ++ tEnc p) := by
    intro s hs; induction s with
    | zero =>
      let p₀ := (TemporalGraph.TemporalWalk.nil I.2 (tour.vertex i)).castEnd
        (congrArg tour.vertex (agentState_zero tour snap i).symm)
      refine ⟨p₀, by simp [p₀], fun r ↦ Fin.elim0 r, fun q hq ↦ ?_, ?_⟩
      · rw [visitedStates_zero, Finset.mem_singleton] at hq; subst hq; exact p₀.start_mem_visitedSet
      · rw [show fn 0 = simWalkInit ((((I, tourBits), snapsBits), t), i.1) from
          iterUnary_zero _ _ _]
        simp only [simWalkInit, Nat.mod_eq_of_lt i.2, ← htour i, p₀,
          TemporalGraph.TemporalWalk.castEnd_length, TemporalGraph.TemporalWalk.nil_length]
        congr 1; congr 1
        · dsimp only [vEnc]
          rw [show Wm = t + 1 by rfl, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
          have ht0 : natCellEncode n (if h : 0 ≤ ((TemporalWalk.nil I.2 (tour.vertex i)).castEnd
              (congrArg tour.vertex (agentState_zero tour snap i).symm)).length then
              (((TemporalWalk.nil I.2 (tour.vertex i)).castEnd
                (congrArg tour.vertex (agentState_zero tour snap i).symm)).vertices
                ⟨0, Nat.lt_succ_of_le h⟩).1 else 0) = natCellEncode n (tour.vertex i).1 := by
            have h0 : 0 ≤ ((TemporalWalk.nil I.2 (tour.vertex i)).castEnd
                (congrArg tour.vertex (agentState_zero tour snap i).symm)).length := le_rfl
            simp only [h0, ↓reduceDIte]; rfl
          have hneg : ∀ x ∈ List.range t, (if h : x.succ ≤
              ((TemporalWalk.nil I.2 (tour.vertex i)).castEnd
                (congrArg tour.vertex (agentState_zero tour snap i).symm)).length then
              (((TemporalWalk.nil I.2 (tour.vertex i)).castEnd
                (congrArg tour.vertex (agentState_zero tour snap i).symm)).vertices
                ⟨x.succ, Nat.lt_succ_of_le h⟩).1 else 0) = 0 := fun x _ ↦ by
            have hnot : ¬ (x.succ ≤ ((TemporalWalk.nil I.2 (tour.vertex i)).castEnd
                (congrArg tour.vertex (agentState_zero tour snap i).symm)).length) := by
              change ¬ (x + 1 ≤ 0); omega
            exact dite_eq_right_iff.mpr fun h ↦ (hnot h).elim
          rw [ht0, List.flatMap_congr fun x hx ↦ congrArg (natCellEncode n) (hneg x hx),
            flatMap_range_replicate_false t n]
        · dsimp only [tEnc]
          have hnegT : ∀ k ∈ List.range t, (if h : k <
              ((TemporalWalk.nil I.2 (tour.vertex i)).castEnd
                (congrArg tour.vertex (agentState_zero tour snap i).symm)).length then
              (((TemporalWalk.nil I.2 (tour.vertex i)).castEnd
                (congrArg tour.vertex (agentState_zero tour snap i).symm)).times
                ⟨k, h⟩).1 else 0) = 0 := fun k _ ↦ by
            have hnot : ¬ (k < ((TemporalWalk.nil I.2 (tour.vertex i)).castEnd
                (congrArg tour.vertex (agentState_zero tour snap i).symm)).length) := by
              change ¬ (k < 0); omega
            exact dite_eq_right_iff.mpr fun h ↦ (hnot h).elim
          rw [List.flatMap_congr fun k hk ↦ congrArg (natCellEncode L) (hnegT k hk),
            flatMap_range_replicate_false t L]
    | succ s ih =>
      obtain ⟨pm, hlen_m, htimes_m, hvis_m, hfn_m⟩ := ih (Nat.le_of_lt hs)
      let mCell := sliceBool 0 Wm (fn s); let vertsArr := sliceBool Wm (Wm * n) (fn s)
      let timesArr := sliceBool (Wm + Wm * n) (t * L) (fn s)
      have hmLen : (natCellEncode Wm pm.length).length = Wm := length_natCellEncode _ _
      have hvLen : (vEnc pm).length = Wm * n :=
        length_flatMap_range_of_eq _ _ _ fun _ _ ↦ length_natCellEncode _ _
      have htLen : (tEnc pm).length = t * L :=
        length_flatMap_range_of_eq _ _ _ fun _ _ ↦ length_natCellEncode _ _
      have hmCell_eq : mCell = natCellEncode Wm pm.length := sliceBool_three_0 hfn_m hmLen
      have hverts_eq : vertsArr = vEnc pm := sliceBool_three_1 hfn_m hmLen hvLen
      have htimes_eq : timesArr = tEnc pm := sliceBool_three_2 hfn_m hmLen hvLen htLen
      have hm_le_s : pm.length ≤ s := hlen_m ▸ agentMoves_le tour snap i s
      have hm_lt_Wm : pm.length < Wm := by omega
      have hm_read : natArrayRead mCell Wm 0 = pm.length := by
        rw [hmCell_eq, natArrayRead_natCellEncode_zero]; exact min_eq_left (le_of_lt hm_lt_Wm)
      let q := agentState tour snap i s
      have hcur : (i.1 + pm.length) % N = q.1 := by
        dsimp only [q]
        conv_rhs => rw [agentState_def, advanceState_val]
        rw [hlen_m]
      have hnxt : (q.1 + 1) % N = (nextState q).1 := (nextState_val q).symm
      have hsnap_idx : natArrayRead snapsBits (L + 1) s = (τ ⟨s, hs⟩).1 := hsnaps ⟨s, hs⟩
      have hsnap_s : snap s = I.2.snapshot (τ ⟨s, hs⟩) := by
        dsimp only [snap]; split_ifs with hlt <;> [rfl; omega]
      have hfn_succ : fn (s + 1) =
          simWalkStep ((((((I, tourBits), snapsBits), t), i.1), s), fn s) :=
        iterUnary_succ _ _ _ s
      have hta : temporalAdjBool I (τ ⟨s, hs⟩).1 (tour.vertex q).1
          (tour.vertex (nextState q)).1 = true ↔
          (snap s).Adj (tour.vertex q) (tour.vertex (nextState q)) := by
        rw [temporalAdjBool_fin I (τ ⟨s, hs⟩) (tour.vertex q) (tour.vertex (nextState q)), hsnap_s]
        let _ := Classical.decRel (I.2.snapshot (τ ⟨s, hs⟩)).Adj; exact decide_eq_true_iff
      by_cases hadj : (snap s).Adj (tour.vertex q) (tour.vertex (nextState q))
      · have hadj_G : (I.2.snapshot (τ ⟨s, hs⟩)).Adj (tour.vertex q)
            (tour.vertex (nextState q)) := by rwa [← hsnap_s]
        let stepWalk := TemporalGraph.TemporalWalk.single I.2 (τ ⟨s, hs⟩) hadj_G
        have hlt_time : ∀ (k₁ : Fin pm.length) (k₂ : Fin stepWalk.length),
            pm.times k₁ < stepWalk.times k₂ := fun k₁ _ ↦ by
          rcases htimes_m k₁ with ⟨s', hs'_lt, hs'_eq⟩; rw [hs'_eq]; exact hτ hs'_lt
        have hstate_succ : nextState q = agentState tour snap i (s + 1) := by
          rw [agentState_succ]; simp [q, hadj]
        let p' := (pm.append stepWalk hlt_time).castEnd (congrArg tour.vertex hstate_succ)
        have hmoves_succ : agentMoves tour snap i (s + 1) = agentMoves tour snap i s + 1 := by
          rw [agentMoves_succ]; simp [q, hadj]
        refine ⟨p', by change pm.length + 1 = _; omega, fun r ↦ ?_, fun x hx ↦ ?_, ?_⟩
        · have hcast_r : p'.times r = (pm.append stepWalk hlt_time).times r :=
            TemporalGraph.TemporalWalk.castEnd_times (pm.append stepWalk hlt_time)
              (congrArg tour.vertex hstate_succ) r
          rcases TemporalGraph.TemporalWalk.append_times_mem pm stepWalk hlt_time r with
            ⟨i₁, hi₁⟩ | ⟨j₁, hj₁⟩
          · rcases htimes_m i₁ with ⟨s', hs'_lt, hs'_eq⟩
            exact ⟨s', lt_trans hs'_lt (Nat.lt_succ_self s), hcast_r.trans (hi₁.trans hs'_eq)⟩
          · exact ⟨⟨s, hs⟩, Nat.lt_succ_self s,
              hcast_r.trans (hj₁.trans (TemporalWalk.single_times I.2 (τ ⟨s, hs⟩) hadj_G j₁))⟩
        · dsimp only [p']; rw [TemporalGraph.TemporalWalk.castEnd_visitedSet]
          rw [mem_visitedStates_iff, hmoves_succ] at hx
          rcases hx with ⟨d, hd, rfl⟩
          by_cases hd_last : d = agentMoves tour snap i s + 1
          · rw [hd_last, advanceState_succ,
              show advanceState i (agentMoves tour snap i s) = q from
                (agentState_def tour snap i s).symm]
            exact TemporalWalk.visitedSet_subset_append_right pm stepWalk hlt_time
              (TemporalWalk.mem_single_visitedSet_right I.2 (τ ⟨s, hs⟩) hadj_G)
          · refine TemporalWalk.visitedSet_subset_append_left pm stepWalk hlt_time (hvis_m _ ?_)
            rw [mem_visitedStates_iff]; exact ⟨d, by omega, rfl⟩
        · rw [hfn_succ, simWalkStep_apply]; dsimp only
          rw [hm_read, hcur, hnxt, ← htour q, ← htour (nextState q), hsnap_idx, hta.mpr hadj,
            ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim), List.append_assoc]
          congr 1; congr 1
          · change natArrayWrite vertsArr Wm n (pm.length + 1) (tour.vertex (nextState q)).1 = _
            rw [hverts_eq, natArrayWrite_flatMap_natCellEncode Wm n (pm.length + 1)
              (tour.vertex (nextState q)).1]
            refine List.flatMap_congr fun k _ ↦ congrArg (natCellEncode n) ?_
            by_cases hkeq : k = pm.length + 1
            · subst hkeq
              have hle' : pm.length + 1 ≤ p'.length := by change pm.length + 1 ≤ pm.length + 1; rfl
              simp only [↓reduceIte, hle', ↓reduceDIte]
              dsimp [p', TemporalWalk.castEnd, TemporalWalk.append]
              have hnot : ¬ (pm.length + 1 ≤ pm.length) := Nat.not_succ_le_self _
              simp only [hnot, ↓reduceDIte, stepWalk, TemporalWalk.single]
              rw [ite_eq_right_iff.mpr (by omega)]
            · rw [ite_eq_right_iff.mpr fun h ↦ (hkeq h).elim]
              by_cases hk_le : k ≤ pm.length
              · have hk_le' : k ≤ p'.length := by change k ≤ pm.length + 1; omega
                simp only [hk_le, ↓reduceDIte, hk_le']
                dsimp [p', TemporalWalk.castEnd, TemporalWalk.append]
                simp only [hk_le, ↓reduceDIte]
              · have hnot : ¬ (k ≤ p'.length) := by change ¬ (k ≤ pm.length + 1); omega
                simp only [hk_le, ↓reduceDIte, hnot]
          · change natArrayWrite timesArr t L pm.length (τ ⟨s, hs⟩).1 = _
            rw [htimes_eq, natArrayWrite_flatMap_natCellEncode t L pm.length (τ ⟨s, hs⟩).1]
            refine List.flatMap_congr fun k _ ↦ congrArg (natCellEncode L) ?_
            by_cases hkeq : k = pm.length
            · subst hkeq
              have hlt' : pm.length < p'.length := by change pm.length < pm.length + 1; omega
              simp only [↓reduceIte, hlt', ↓reduceDIte]
              dsimp [p', TemporalWalk.castEnd, TemporalWalk.append]
              have hnot : ¬ (pm.length < pm.length) := lt_irrefl _
              simp only [hnot, ↓reduceDIte]; rfl
            · rw [ite_eq_right_iff.mpr fun h ↦ (hkeq h).elim]
              by_cases hk_lt : k < pm.length
              · have hlt' : k < p'.length := by change k < pm.length + 1; omega
                simp only [hk_lt, ↓reduceDIte, hlt']
                dsimp [p', TemporalWalk.castEnd, TemporalWalk.append]
                simp only [hk_lt, ↓reduceDIte]
              · have hnot : ¬ (k < p'.length) := by change ¬ (k < pm.length + 1); omega
                simp only [hk_lt, ↓reduceDIte, hnot]
      · have hstate_succ : q = agentState tour snap i (s + 1) := by
          rw [agentState_succ]; simp [q, hadj]
        have hmoves_succ : agentMoves tour snap i (s + 1) = agentMoves tour snap i s := by
          rw [agentMoves_succ]; simp [q, hadj]
        have hvis_succ : visitedStates tour snap i (s + 1) ⊆ visitedStates tour snap i s := by
          intro x hx; rw [mem_visitedStates_iff, hmoves_succ] at hx
          rcases hx with ⟨d, hd, rfl⟩; rw [mem_visitedStates_iff]; exact ⟨d, hd, rfl⟩
        let p' := pm.castEnd (congrArg tour.vertex hstate_succ)
        refine ⟨p', by rw [TemporalGraph.TemporalWalk.castEnd_length, hlen_m, hmoves_succ],
          fun r ↦ ?_, fun x hx ↦ ?_, ?_⟩
        · rcases htimes_m r with ⟨s', hs'_lt, hs'_eq⟩
          exact ⟨s', lt_trans hs'_lt (Nat.lt_succ_self s),
            (TemporalGraph.TemporalWalk.castEnd_times pm (congrArg tour.vertex hstate_succ) r).trans
              hs'_eq⟩
        · dsimp only [p']; rw [TemporalGraph.TemporalWalk.castEnd_visitedSet]
          exact hvis_m x (hvis_succ hx)
        · rw [hfn_succ, simWalkStep_apply]; dsimp only
          have htf : temporalAdjBool I (τ ⟨s, hs⟩).1 (tour.vertex q).1
              (tour.vertex (nextState q)).1 = false := Bool.eq_false_iff.mpr (mt hta.mp hadj)
          rw [hm_read, hcur, hnxt, ← htour q, ← htour (nextState q), hsnap_idx, htf,
            ite_eq_right_iff.mpr fun h ↦ (Bool.false_ne_true h).elim]
          change mCell ++ vertsArr ++ timesArr = _
          rw [hmCell_eq, hverts_eq, htimes_eq, List.append_assoc]; rfl
  obtain ⟨p, hp_len, hp_times, hp_vis, hfn_t⟩ := hinv t le_rfl
  have hmLen : (natCellEncode Wm p.length).length = Wm := length_natCellEncode _ _
  have hvLen : (vEnc p).length = Wm * n :=
    length_flatMap_range_of_eq _ _ _ fun _ _ ↦ length_natCellEncode _ _
  have htLen : (tEnc p).length = t * L :=
    length_flatMap_range_of_eq _ _ _ fun _ _ ↦ length_natCellEncode _ _
  have hp_le_t : p.length ≤ t := hp_len ▸ agentMoves_le tour snap i t
  have hsim_len : simAgentWalkLen I tourBits snapsBits t i.1 = p.length := by
    dsimp only [simAgentWalkLen, simWalkFinal]
    change natArrayRead (sliceBool 0 Wm (fn t)) Wm 0 = p.length
    rw [sliceBool_three_0 hfn_t hmLen, natArrayRead_natCellEncode_zero]
    exact min_eq_left (by change p.length ≤ t + 1; omega)
  have hsim_verts : simAgentWalkVertBits I tourBits snapsBits t i.1 =
      walkVertexBits I.1 p.length p.vertices := by
    dsimp only [simAgentWalkVertBits, simWalkFinal]
    rw [hsim_len]; change sliceBool Wm ((p.length + 1) * n) (fn t) = _
    rw [sliceBool_prefix_slice Wm ((p.length + 1) * n) (Wm * n)
        (Nat.mul_le_mul_right n (by omega)) (fn t),
      sliceBool_three_1 hfn_t hmLen hvLen, sliceBool_flatMap_prefix (p.length + 1) Wm n _
        (fun _ _ ↦ length_natCellEncode _ _) (by omega),
      walkVertexBits_eq_flatMap_natCellEncode, ← flatMap_finRange_eq_range]
    exact List.flatMap_congr fun k _ ↦ by simp [Nat.lt_succ_iff.mp k.2, n]
  have hsim_times : simAgentWalkTimeBits I tourBits snapsBits t i.1 =
      walkTimeBits I.2.lifetime p.length p.times := by
    dsimp only [simAgentWalkTimeBits, simWalkFinal]
    rw [hsim_len]; change sliceBool (Wm + Wm * n) (p.length * L) (fn t) = _
    rw [sliceBool_prefix_slice (Wm + Wm * n) (p.length * L) (t * L)
        (Nat.mul_le_mul_right L hp_le_t) (fn t),
      sliceBool_three_2 hfn_t hmLen hvLen htLen, sliceBool_flatMap_prefix p.length t L _
        (fun _ _ ↦ length_natCellEncode _ _) hp_le_t,
      walkTimeBits_eq_flatMap_natCellEncode, ← flatMap_finRange_eq_range]
    exact List.flatMap_congr fun k _ ↦ by simp [k.2, L]
  exact ⟨p, hsim_len.symm, hsim_verts.symm, hsim_times.symm,
    fun r ↦ let ⟨s, _, hs⟩ := hp_times r; ⟨s, hs⟩, hp_vis⟩

end Papers.arxiv_2605_15833
