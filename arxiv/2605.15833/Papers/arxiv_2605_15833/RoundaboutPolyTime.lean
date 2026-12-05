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

public import Papers.arxiv_2605_15833.SubroutinesPolyTime

import Mathlib.Tactic.Linarith

/-!
# Polynomial-Time $k$-Edge-Deficiency Test and Greedy Multi-Epoch Partition

This module formalizes the deterministic polynomial-time `Turing.FinTM2` snapshot deficiency test
and greedy timeline partitioning used in Section 3.1 of Ivan Lahtin and Viktor Zamaraev,
*"Exploration of $k$-edge-deficient temporal graphs in linear time"* (`arXiv:2605.15833v1`),
proved under standard Lean axioms:

* `missingTreeEdgesCount` and `isKEdgeDeficientSnapBool`: polynomial-time $k$-edge-deficiency
  snapshot test with exact equivalence to `IsKEdgeDeficientSnapshot`.
* `greedyEpochCount`, `greedyEpochStart`, `greedyEpochEnd`, `greedyEpochSnap`, and
  `greedyEpochs_spec`: linear-scan polynomial-time constructor of a `MultiEpochPartition`.

## Source correspondence

* `main.tex`, Section 3.1 (`\label{subsec:efficient-given-tree}`,
  lines 566–573): polynomial-time $k$-edge-deficiency test and greedy epoch partitioning
  supporting `\label{lem:known-span-exploration}`, and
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
private lemma pdiv {α αΓ : Type} {ea : α → List αΓ} {fa fb : α → ℕ}
    (ha : ComputableInPolyTime ea unaryUnit fa) (hb : ComputableInPolyTime ea unaryUnit fb) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ fa x / fb x) :=
  (ha.prodMk hb).comp computableInPolyTime_div_unary
private lemma pmod {α αΓ : Type} {ea : α → List αΓ} {fa fb : α → ℕ}
    (ha : ComputableInPolyTime ea unaryUnit fa) (hb : ComputableInPolyTime ea unaryUnit fb) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ fa x % fb x) :=
  (ha.prodMk hb).comp computableInPolyTime_mod_unary
private lemma psucc {α αΓ : Type} {ea : α → List αΓ} {fa : α → ℕ}
    (ha : ComputableInPolyTime ea unaryUnit fa) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ fa x + 1) :=
  ha.comp computableInPolyTime_succ_unary
private lemma peq {α αΓ : Type} {ea : α → List αΓ} {fa fb : α → ℕ}
    (ha : ComputableInPolyTime ea unaryUnit fa) (hb : ComputableInPolyTime ea unaryUnit fb) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (fa x = fb x)) :=
  (ha.prodMk hb).comp computableInPolyTime_eq_unary
private lemma plt {α αΓ : Type} {ea : α → List αΓ} {fa fb : α → ℕ}
    (ha : ComputableInPolyTime ea unaryUnit fa) (hb : ComputableInPolyTime ea unaryUnit fb) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (fa x < fb x)) :=
  (ha.prodMk hb).comp computableInPolyTime_lt_unary
private lemma ple {α αΓ : Type} {ea : α → List αΓ} {fa fb : α → ℕ}
    (ha : ComputableInPolyTime ea unaryUnit fa) (hb : ComputableInPolyTime ea unaryUnit fb) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (fa x ≤ fb x)) :=
  (ha.prodMk hb).comp computableInPolyTime_le_unary
private lemma pgetD {α αΓ : Type} {ea : α → List αΓ} {fl : α → List Bool} {fi : α → ℕ}
    (hl : ComputableInPolyTime ea PBool fl) (hi : ComputableInPolyTime ea unaryUnit fi) :
    ComputableInPolyTime ea encodeBool (fun x ↦ (fl x).getD (fi x) false) :=
  (hl.prodMk hi).comp computableInPolyTime_list_getD
private lemma pset {α αΓ : Type} {ea : α → List αΓ} {fl : α → List Bool} {fi : α → ℕ}
    {fb : α → Bool} (hl : ComputableInPolyTime ea PBool fl)
    (hi : ComputableInPolyTime ea unaryUnit fi) (hb : ComputableInPolyTime ea encodeBool fb) :
    ComputableInPolyTime ea PBool (fun x ↦ (fl x).set (fi x) (fb x)) :=
  ((hl.prodMk hi).prodMk hb).comp computableInPolyTime_list_set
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

private lemma length_flatMap_range_of_eq {β : Type*} (M W : ℕ) (f : ℕ → List β)
    (hf : ∀ i < M, (f i).length = W) : ((List.range M).flatMap f).length = M * W := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.length_append, ih fun i hi ↦ hf i (by omega),
      hf M (Nat.lt_succ_self M), Nat.add_one_mul]

private lemma natArrayRead_flatMap_range_natCellEncode (M W : ℕ) (f : ℕ → ℕ) {i : ℕ} (hi : i < M) :
    natArrayRead ((List.range M).flatMap fun k ↦ natCellEncode W (f k)) W i = min (f i) W := by
  have hm : (List.finRange M).map Fin.val = List.range M :=
    List.ext_getElem (by simp) fun _ _ _ ↦ by simp
  rw [← hm, List.flatMap_map]
  exact natArrayRead_flatMap_natCellEncode (fun k : Fin M ↦ f k.1) ⟨i, hi⟩

private lemma natArrayRead_natCellEncode_zero (W v : ℕ) :
    natArrayRead (natCellEncode W v) W 0 = min v W := by
  simpa using natArrayRead_flatMap_range_natCellEncode 1 W (fun _ ↦ v) Nat.one_pos

private lemma pfirst {α αΓ : Type} {ea : α → List αΓ} {fM : α → ℕ} (fQ : α → ℕ → Bool)
    (hM : ComputableInPolyTime ea unaryUnit fM)
    (hQ : ComputableInPolyTime (encodeProdList ea unaryUnit) encodeBool (fun p ↦ fQ p.1 p.2)) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ firstTrueLt (fM x) (fQ x)) :=
  computableInPolyTime_firstTrueLt_of hM hQ

/-! ### 1. Polynomial-Time Snapshot $k$-Edge-Deficiency Test -/

/-- Number of edges of `decodeBitMatrixGraph n treeBits` missing from snapshot `t` of `I`. -/
noncomputable def missingTreeEdgesCount (n : ℕ) (treeBits : List Bool) (I : FinTemporalGraph)
    (t : ℕ) : ℕ :=
  ((List.range (n * n)).filter fun idx ↦
    let u := idx / n; let v := idx % n
    decide (u < v) && bitMatrixAdjBool n treeBits u v && !(temporalAdjBool I t u v)).length

theorem missingTreeEdgesCount_def (n : ℕ) (treeBits : List Bool) (I : FinTemporalGraph) (t : ℕ) :
    missingTreeEdgesCount n treeBits I t =
      ((List.range (n * n)).filter fun idx ↦
        let u := idx / n; let v := idx % n
        decide (u < v) && bitMatrixAdjBool n treeBits u v && !(temporalAdjBool I t u v)).length :=
  by rfl

/-- Boolean test checking whether snapshot `t` of `I` is `k`-edge-deficient with respect to
`decodeBitMatrixGraph n treeBits`. -/
noncomputable def isKEdgeDeficientSnapBool (n : ℕ) (treeBits : List Bool) (I : FinTemporalGraph)
    (t k : ℕ) : Bool :=
  decide (missingTreeEdgesCount n treeBits I t ≤ k)

theorem isKEdgeDeficientSnapBool_def (n : ℕ) (treeBits : List Bool) (I : FinTemporalGraph)
    (t k : ℕ) :
    isKEdgeDeficientSnapBool n treeBits I t k =
      decide (missingTreeEdgesCount n treeBits I t ≤ k) := by rfl

private lemma missingTreeEdgesCount_eq_ncard {n : ℕ} (treeBits : List Bool)
    (G : TemporalGraph (Fin n)) (t : Fin G.lifetime) :
    missingTreeEdgesCount n treeBits ⟨n, G⟩ t.1 =
      ((decodeBitMatrixGraph n treeBits).edgeSet \ (G.snapshot t).edgeSet).ncard := by
  classical
  let T := decodeBitMatrixGraph n treeBits
  let S : Finset ℕ := (Finset.range (n * n)).filter fun idx ↦
    decide (idx / n < idx % n) && bitMatrixAdjBool n treeBits (idx / n) (idx % n) &&
      !(temporalAdjBool ⟨n, G⟩ t.1 (idx / n) (idx % n))
  have hlen : missingTreeEdgesCount n treeBits ⟨n, G⟩ t.1 = S.card := by
    rw [missingTreeEdgesCount_def, ← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
    congr 1; ext idx; simp [S]
  let E := (T.edgeSet \ (G.snapshot t).edgeSet).toFinset
  have hncard : (T.edgeSet \ (G.snapshot t).edgeSet).ncard = E.card := by
    rw [← Set.ncard_coe_finset E]; simp [E]
  let f (idx : ℕ) (hidx : idx ∈ S) : Sym2 (Fin n) :=
    have hlt := Finset.mem_range.mp (Finset.mem_filter.mp hidx).1
    have hn : 0 < n := by by_contra! h0; simp [Nat.le_zero.mp h0] at hlt
    s(⟨idx / n, (Nat.div_lt_iff_lt_mul hn).mpr hlt⟩, ⟨idx % n, Nat.mod_lt idx hn⟩)
  rw [hlen, hncard]
  refine Finset.card_bij f (fun idx hidx ↦ ?_) (fun a ha b hb heq ↦ ?_) (fun e he ↦ ?_)
  · simp only [S, Finset.mem_filter, Finset.mem_range, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_true_eq] at hidx
    rcases hidx with ⟨hlt, ⟨huv, hadjT⟩, hnotG⟩
    have hn : 0 < n := by by_contra! h0; simp [Nat.le_zero.mp h0] at hlt
    let u : Fin n := ⟨idx / n, (Nat.div_lt_iff_lt_mul hn).mpr hlt⟩
    let v : Fin n := ⟨idx % n, Nat.mod_lt idx hn⟩
    rw [Set.mem_toFinset, Set.mem_sdiff, SimpleGraph.mem_edgeSet, SimpleGraph.mem_edgeSet]
    refine ⟨(bitMatrixAdjBool_fin_eq_true_iff treeBits u v).mp hadjT, fun hadjG ↦ ?_⟩
    have ht := (temporalAdjBool_eq_true_iff ⟨n, G⟩ t.1 u.1 v.1).mpr ⟨t.2, u.2, v.2, hadjG⟩
    exact Bool.false_ne_true (hnotG.symm.trans ht)
  · simp only [S, Finset.mem_filter, Finset.mem_range, Bool.and_eq_true, decide_eq_true_eq] at ha hb
    have hna : 0 < n := by by_contra! h0; simp [Nat.le_zero.mp h0] at ha
    have hnb : 0 < n := by by_contra! h0; simp [Nat.le_zero.mp h0] at hb
    dsimp only [f] at heq; rw [Sym2.eq_iff] at heq
    rcases heq with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · have hu' : a / n = b / n := congrArg Fin.val hu
      have hv' : a % n = b % n := congrArg Fin.val hv
      rw [← Nat.div_add_mod a n, ← Nat.div_add_mod b n, hu', hv']
    · have hu' : a / n = b % n := congrArg Fin.val hu
      have hv' : a % n = b / n := congrArg Fin.val hv
      omega
  · rw [Set.mem_toFinset, Set.mem_sdiff] at he
    rcases he with ⟨heT, heG⟩
    induction e using Sym2.inductionOn with
    | _ x y =>
      rw [SimpleGraph.mem_edgeSet] at heT heG
      have hxy : x ≠ y := heT.ne
      have hstep : ∀ (u v : Fin n), u.1 < v.1 → T.Adj u v → ¬ (G.snapshot t).Adj u v →
          s(u, v) = s(x, y) → ∃ a, ∃ ha : a ∈ S, f a ha = s(x, y) := fun u v huv hT hG hs ↦ by
        obtain ⟨hlt, hdiv, hmod⟩ := fin_pair_idx_props u v
        have haS : u.1 * n + v.1 ∈ S := by
          simp only [S, Finset.mem_filter, Finset.mem_range, hdiv, hmod, Bool.and_eq_true,
            Bool.not_eq_true', decide_eq_true_eq]
          refine ⟨hlt, ⟨⟨huv, (bitMatrixAdjBool_fin_eq_true_iff treeBits u v).mpr hT⟩, ?_⟩⟩
          rw [Bool.eq_false_iff, ne_eq, temporalAdjBool_eq_true_iff]
          rintro ⟨_, _, _, hadjG⟩; exact hG hadjG
        refine ⟨u.1 * n + v.1, haS, ?_⟩
        rw [← hs]; dsimp only [f]; congr 1
        · ext; exact hdiv
        · ext; exact hmod
      rcases lt_or_gt_of_ne (fun h : x.1 = y.1 ↦ hxy (Fin.ext h)) with hlt | hgt
      · exact hstep x y hlt heT heG rfl
      · exact hstep y x hgt heT.symm (fun h ↦ heG h.symm) Sym2.eq_swap

/-- Exact equivalence between `isKEdgeDeficientSnapBool` and `IsKEdgeDeficientSnapshot`. -/
@[simp] theorem isKEdgeDeficientSnapBool_eq_true_iff {n : ℕ} (treeBits : List Bool)
    (G : TemporalGraph (Fin n)) (t : Fin G.lifetime) (k : ℕ) :
    isKEdgeDeficientSnapBool n treeBits ⟨n, G⟩ t.1 k = true ↔
      IsKEdgeDeficientSnapshot k (decodeBitMatrixGraph n treeBits) (G.snapshot t) := by
  rw [isKEdgeDeficientSnapBool_def, decide_eq_true_eq, missingTreeEdgesCount_eq_ncard,
    isKEdgeDeficientSnapshot_iff]

private lemma bitMatrixAdjBool_eq_expr {n : ℕ} (adjBits : List Bool) {u v : ℕ}
    (hu : u < n) (hv : v < n) :
    bitMatrixAdjBool n adjBits u v =
      (decide (u < n) && decide (v < n) && !decide (u = v) &&
        (adjBits.getD (u * n + v) false || adjBits.getD (v * n + u) false)) := by
  apply Bool.eq_iff_iff.mpr
  rw [bitMatrixAdjBool_fin_eq_true_iff adjBits ⟨u, hu⟩ ⟨v, hv⟩, decodeBitMatrixGraph_adj]
  simp [hu, hv, Fin.ext_iff]

/-- Parameterized polynomial-time combinator for `isKEdgeDeficientSnapBool`. -/
theorem computableInPolyTime_isKEdgeDeficientSnapBool_of {α αΓ : Type} {ea : α → List αΓ}
    {fn ft fk : α → ℕ} {ftree : α → List Bool} {fI : α → FinTemporalGraph}
    (hn : ComputableInPolyTime ea unaryUnit fn)
    (htree : ComputableInPolyTime ea (id : List Bool → List Bool) ftree)
    (hI : ComputableInPolyTime ea encodeFinTemporalGraph fI)
    (ht : ComputableInPolyTime ea unaryUnit ft) (hk : ComputableInPolyTime ea unaryUnit fk) :
    ComputableInPolyTime ea encodeBool
      (fun x ↦ isKEdgeDeficientSnapBool (fn x) (ftree x) (fI x) (ft x) (fk x)) := by
  have : Finite αΓ := finite_of_poly hn
  have hnn := pmul hn hn
  have pfstP : ComputableInPolyTime (encodeProdList ea unaryUnit) ea Prod.fst := pfst
  have psndP : ComputableInPolyTime (encodeProdList ea unaryUnit) unaryUnit Prod.snd := psnd
  have hnP := pfstP.comp hn
  have hdiv := pdiv psndP hnP; have hmod := pmod psndP hnP
  have hu := plt hdiv hmod
  have hbm := (((plt hdiv hnP).and (plt hmod hnP)).and (peq hdiv hmod).not).and
    ((pgetD (pfstP.comp htree) (padd (pmul hdiv hnP) hmod)).or
      (pgetD (pfstP.comp htree) (padd (pmul hmod hnP) hdiv)))
  have hta := (computableInPolyTime_temporalAdjBool_of (pfstP.comp hI) (pfstP.comp ht)
    hdiv hmod).not
  have hm := hnn.count_lt ((hu.and hbm).and hta)
  exact (ple hm hk).of_eq fun x ↦ by
    rw [isKEdgeDeficientSnapBool_def, missingTreeEdgesCount_def]
    refine congrArg (fun L : List ℕ ↦ decide (L.length ≤ fk x))
      (List.filter_congr fun idx hidx ↦ ?_)
    dsimp only [Function.comp_apply]
    rw [List.mem_range] at hidx
    have hn_pos : 0 < fn x := by by_contra! h0; simp [Nat.le_zero.mp h0] at hidx
    rw [bitMatrixAdjBool_eq_expr _ ((Nat.div_lt_iff_lt_mul hn_pos).mpr hidx)
      (Nat.mod_lt idx hn_pos)]

/-! ### 2. Linear-Scan Polynomial-Time Greedy Multi-Epoch Partition -/

private def greedyScanInit (L : ℕ) : List Bool :=
  List.replicate ((3 + 3 * L) * (L + 1)) false

private noncomputable def greedyScanStep
    (st : (((((FinTemporalGraph × List Bool) × ℕ) × ℕ) × ℕ) × ℕ) × List Bool) :
    List Bool :=
  let I := st.1.1.1.1.1.1; let treeBits := st.1.1.1.1.1.2
  let k := st.1.1.1.1.2; let Δ := st.1.1.1.2; let t := st.1.1.2
  let pos := st.1.2; let arr := st.2
  let n := I.1; let L := I.2.lifetime; let M := 3 + 3 * L; let W := L + 1
  let epochIdx := natArrayRead arr W 0
  let curStart := natArrayRead arr W 1
  let snapIdx := natArrayRead arr W 2
  if decide (curStart + Δ ≤ pos) && isKEdgeDeficientSnapBool n treeBits I pos k then
    let slot := 3 + 2 * L + (epochIdx * t + snapIdx)
    let arr1 := natArrayWrite arr M W slot pos
    if decide (snapIdx + 1 = t) then
      let arr2 := natArrayWrite arr1 M W (3 + epochIdx) curStart
      let arr3 := natArrayWrite arr2 M W (3 + L + epochIdx) (pos + 1)
      let arr4 := natArrayWrite arr3 M W 0 (epochIdx + 1)
      let arr5 := natArrayWrite arr4 M W 1 (pos + 1)
      natArrayWrite arr5 M W 2 0
    else
      natArrayWrite arr1 M W 2 (snapIdx + 1)
  else arr

private lemma greedyScanStep_eq_finish {n : ℕ} (G : TemporalGraph (Fin n)) (treeBits : List Bool)
    (k Δ t pos : ℕ) (arr : List Bool)
    (h1 : natArrayRead arr (G.lifetime + 1) 1 + Δ ≤ pos)
    (h2 : isKEdgeDeficientSnapBool n treeBits ⟨n, G⟩ pos k = true)
    (hdone : natArrayRead arr (G.lifetime + 1) 2 + 1 = t) :
    greedyScanStep ((((((⟨n, G⟩, treeBits), k), Δ), t), pos), arr) =
      let L := G.lifetime; let M := 3 + 3 * L; let W := L + 1
      let ec := natArrayRead arr W 0; let cs := natArrayRead arr W 1
      let sc := natArrayRead arr W 2
      let arr1 := natArrayWrite arr M W (3 + 2 * L + (ec * t + sc)) pos
      let arr2 := natArrayWrite arr1 M W (3 + ec) cs
      let arr3 := natArrayWrite arr2 M W (3 + L + ec) (pos + 1)
      let arr4 := natArrayWrite arr3 M W 0 (ec + 1)
      let arr5 := natArrayWrite arr4 M W 1 (pos + 1)
      natArrayWrite arr5 M W 2 0 := by
  dsimp only [greedyScanStep]
  have hc1 : (decide (natArrayRead arr (G.lifetime + 1) 1 + Δ ≤ pos) &&
      isKEdgeDeficientSnapBool n treeBits ⟨n, G⟩ pos k) = true :=
    Bool.and_eq_true_iff.mpr ⟨decide_eq_true h1, h2⟩
  have hc2 : decide (natArrayRead arr (G.lifetime + 1) 2 + 1 = t) = true := decide_eq_true hdone
  rw [hc1, hc2]; rfl

private lemma greedyScanStep_eq_cont {n : ℕ} (G : TemporalGraph (Fin n)) (treeBits : List Bool)
    (k Δ t pos : ℕ) (arr : List Bool)
    (h1 : natArrayRead arr (G.lifetime + 1) 1 + Δ ≤ pos)
    (h2 : isKEdgeDeficientSnapBool n treeBits ⟨n, G⟩ pos k = true)
    (hdone : natArrayRead arr (G.lifetime + 1) 2 + 1 ≠ t) :
    greedyScanStep ((((((⟨n, G⟩, treeBits), k), Δ), t), pos), arr) =
      let L := G.lifetime; let M := 3 + 3 * L; let W := L + 1
      let ec := natArrayRead arr W 0; let sc := natArrayRead arr W 2
      let arr1 := natArrayWrite arr M W (3 + 2 * L + (ec * t + sc)) pos
      natArrayWrite arr1 M W 2 (sc + 1) := by
  dsimp only [greedyScanStep]
  have hc1 : (decide (natArrayRead arr (G.lifetime + 1) 1 + Δ ≤ pos) &&
      isKEdgeDeficientSnapBool n treeBits ⟨n, G⟩ pos k) = true :=
    Bool.and_eq_true_iff.mpr ⟨decide_eq_true h1, h2⟩
  have hc2 : decide (natArrayRead arr (G.lifetime + 1) 2 + 1 = t) = false := decide_eq_false hdone
  rw [hc1, hc2]; rfl

private lemma greedyScanStep_eq_self {n : ℕ} (G : TemporalGraph (Fin n)) (treeBits : List Bool)
    (k Δ t pos : ℕ) (arr : List Bool)
    (hneg : ¬ (natArrayRead arr (G.lifetime + 1) 1 + Δ ≤ pos ∧
      isKEdgeDeficientSnapBool n treeBits ⟨n, G⟩ pos k = true)) :
    greedyScanStep ((((((⟨n, G⟩, treeBits), k), Δ), t), pos), arr) = arr := by
  dsimp only [greedyScanStep]
  have hc1 : (decide (natArrayRead arr (G.lifetime + 1) 1 + Δ ≤ pos) &&
      isKEdgeDeficientSnapBool n treeBits ⟨n, G⟩ pos k) = false := by
    rw [Bool.eq_false_iff]; intro h; rw [Bool.and_eq_true, decide_eq_true_eq] at h; exact hneg h
  rw [hc1]; rfl

private noncomputable def greedyScanFinal (I : FinTemporalGraph) (treeBits : List Bool)
    (k Δ t : ℕ) : List Bool :=
  iterUnary greedyScanStep (fun p ↦ greedyScanInit p.1.1.1.1.2.lifetime)
    ((((I, treeBits), k), Δ), t) I.2.lifetime

/-- Number of disjoint `(Δ, t)`-epochs found greedily in `I` with `k`-deficient snapshots wrt
`decodeBitMatrixGraph I.1 treeBits`. -/
noncomputable def greedyEpochCount (I : FinTemporalGraph) (treeBits : List Bool)
    (k Δ t : ℕ) : ℕ :=
  if t = 0 then (if Δ = 0 then 0 else I.2.lifetime / Δ)
  else natArrayRead (greedyScanFinal I treeBits k Δ t) (I.2.lifetime + 1) 0

/-- Inclusive start index of the `j`-th greedy epoch. -/
noncomputable def greedyEpochStart (I : FinTemporalGraph) (treeBits : List Bool)
    (k Δ t j : ℕ) : ℕ :=
  if t = 0 then j * Δ
  else natArrayRead (greedyScanFinal I treeBits k Δ t) (I.2.lifetime + 1) (3 + j)

/-- Exclusive end index of the `j`-th greedy epoch. -/
noncomputable def greedyEpochEnd (I : FinTemporalGraph) (treeBits : List Bool)
    (k Δ t j : ℕ) : ℕ :=
  if t = 0 then (j + 1) * Δ
  else natArrayRead (greedyScanFinal I treeBits k Δ t) (I.2.lifetime + 1) (3 + I.2.lifetime + j)

/-- The `s`-th selected roundabout snapshot index in the `j`-th greedy epoch. -/
noncomputable def greedyEpochSnap (I : FinTemporalGraph) (treeBits : List Bool)
    (k Δ t j s : ℕ) : ℕ :=
  if t = 0 then 0
  else natArrayRead (greedyScanFinal I treeBits k Δ t) (I.2.lifetime + 1)
    (3 + 2 * I.2.lifetime + (j * t + s))

private lemma length_iterUnary_greedyScanStep (I : FinTemporalGraph) (treeBits : List Bool)
    (k Δ t p : ℕ) :
    (iterUnary greedyScanStep (fun q ↦ greedyScanInit q.1.1.1.1.2.lifetime)
      ((((I, treeBits), k), Δ), t) p).length = (3 + 3 * I.2.lifetime) * (I.2.lifetime + 1) := by
  induction p with
  | zero => simp [iterUnary_zero, greedyScanInit]
  | succ p ih =>
    rw [iterUnary_succ]; dsimp only [greedyScanStep]
    split_ifs <;> simp [ih]

private lemma poly_greedyScanFinal {α αΓ : Type} {ea : α → List αΓ}
    {fI : α → FinTemporalGraph} {ftree : α → List Bool} {fk fΔ ft : α → ℕ}
    (hI : ComputableInPolyTime ea encodeFinTemporalGraph fI)
    (htree : ComputableInPolyTime ea PBool ftree)
    (hk : ComputableInPolyTime ea unaryUnit fk)
    (hΔ : ComputableInPolyTime ea unaryUnit fΔ)
    (ht : ComputableInPolyTime ea unaryUnit ft) :
    ComputableInPolyTime ea PBool
      (fun x ↦ greedyScanFinal (fI x) (ftree x) (fk x) (fΔ x) (ft x)) := by
  have : Finite αΓ := finite_of_poly hI
  let enc0 := encodeProdList (encodeProdList (encodeProdList (encodeProdList
    encodeFinTemporalGraph PBool) unaryUnit) unaryUnit) unaryUnit
  have hI0 : ComputableInPolyTime enc0 encodeFinTemporalGraph (fun p ↦ p.1.1.1.1) :=
    ((pfst.comp pfst).comp pfst).comp pfst
  have hL0 := (hI0.comp computableInPolyTime_lifetime).of_eq fun p ↦ lifetime_def p.1.1.1.1
  have hW0 := psucc hL0
  have hM0 := padd (pconst enc0 unaryUnit 3) (pmul (pconst enc0 unaryUnit 3) hL0)
  have hinit : ComputableInPolyTime enc0 PBool (fun p ↦ greedyScanInit p.1.1.1.1.2.lifetime) :=
    prep (pmul hM0 hW0) (pconst enc0 encodeBool false)
  let encS := encodeProdList (encodeProdList enc0 unaryUnit) PBool
  have hp0S : ComputableInPolyTime encS enc0 (fun s ↦ s.1.1) := pfst.comp pfst
  have hIS := hp0S.comp hI0
  have hnS := (hIS.comp computableInPolyTime_numVerts).of_eq fun s ↦ numVerts_def s.1.1.1.1.1.1
  have hLS := hp0S.comp hL0; have hWS := hp0S.comp hW0; have hMS := hp0S.comp hM0
  have htreeS : ComputableInPolyTime encS PBool (fun s ↦ s.1.1.1.1.1.2) :=
    hp0S.comp (((pfst.comp pfst).comp pfst).comp psnd)
  have hkS : ComputableInPolyTime encS unaryUnit (fun s ↦ s.1.1.1.1.2) :=
    hp0S.comp ((pfst.comp pfst).comp psnd)
  have hΔS : ComputableInPolyTime encS unaryUnit (fun s ↦ s.1.1.1.2) := hp0S.comp (pfst.comp psnd)
  have htS : ComputableInPolyTime encS unaryUnit (fun s ↦ s.1.1.2) := hp0S.comp psnd
  have hposS : ComputableInPolyTime encS unaryUnit (fun s ↦ s.1.2) := pfst.comp psnd
  have heS := computableInPolyTime_natArrayRead_of psnd hWS (pconst encS unaryUnit 0)
  have hcS := computableInPolyTime_natArrayRead_of psnd hWS (pconst encS unaryUnit 1)
  have hsS := computableInPolyTime_natArrayRead_of psnd hWS (pconst encS unaryUnit 2)
  have hcond := (ple (padd hcS hΔS) hposS).and
    (computableInPolyTime_isKEdgeDeficientSnapBool_of hnS htreeS hIS hposS hkS)
  have hslot := padd (padd (pconst encS unaryUnit 3) (pmul (pconst encS unaryUnit 2) hLS))
    (padd (pmul heS htS) hsS)
  have harr1 := computableInPolyTime_natArrayWrite_of psnd hMS hWS hslot hposS
  have harr2 := computableInPolyTime_natArrayWrite_of harr1 hMS hWS
    (padd (pconst encS unaryUnit 3) heS) hcS
  have harr3 := computableInPolyTime_natArrayWrite_of harr2 hMS hWS
    (padd (padd (pconst encS unaryUnit 3) hLS) heS) (psucc hposS)
  have harr4 := computableInPolyTime_natArrayWrite_of harr3 hMS hWS
    (pconst encS unaryUnit 0) (psucc heS)
  have harr5 := computableInPolyTime_natArrayWrite_of harr4 hMS hWS
    (pconst encS unaryUnit 1) (psucc hposS)
  have harr6 := computableInPolyTime_natArrayWrite_of harr5 hMS hWS (pconst encS unaryUnit 2)
    (pconst encS unaryUnit 0)
  have hbrElse := computableInPolyTime_natArrayWrite_of harr1 hMS hWS (pconst encS unaryUnit 2)
    (psucc hsS)
  have hstep : ComputableInPolyTime encS PBool greedyScanStep :=
    ComputableInPolyTime.ite hcond
      (ComputableInPolyTime.ite (peq (psucc hsS) htS) harr6 hbrElse) psnd
  let S : Polynomial ℕ := (Polynomial.C 3 + Polynomial.C 3 * Polynomial.X) * (Polynomial.X + 1)
  have hbase := hL0.iterate_unary hinit hstep S fun ⟨⟨⟨⟨I, tb⟩, k⟩, Δ⟩, t⟩ _ _ ↦ by
    rw [length_iterUnary_greedyScanStep]
    have hL_le : I.2.lifetime ≤ (enc0 ((((I, tb), k), Δ), t)).length := by
      simp [enc0, encodeFinTemporalGraph_def]; omega
    simp only [S, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_one]
    exact Nat.mul_le_mul (Nat.add_le_add_left (Nat.mul_le_mul_left 3 hL_le) 3)
      (Nat.add_le_add_right hL_le 1)
  exact ((((hI.prodMk htree).prodMk hk).prodMk hΔ).prodMk ht).comp hbase

/-- Parameterized polynomial-time combinator for `greedyEpochCount`. -/
theorem computableInPolyTime_greedyEpochCount_of {α αΓ : Type} {ea : α → List αΓ}
    {fI : α → FinTemporalGraph} {ftree : α → List Bool} {fk fΔ ft : α → ℕ}
    (hI : ComputableInPolyTime ea encodeFinTemporalGraph fI)
    (htree : ComputableInPolyTime ea (id : List Bool → List Bool) ftree)
    (hk : ComputableInPolyTime ea unaryUnit fk) (hΔ : ComputableInPolyTime ea unaryUnit fΔ)
    (ht : ComputableInPolyTime ea unaryUnit ft) :
    ComputableInPolyTime ea unaryUnit
      (fun x ↦ greedyEpochCount (fI x) (ftree x) (fk x) (fΔ x) (ft x)) := by
  have : Finite αΓ := finite_of_poly hI
  have hL := (hI.comp computableInPolyTime_lifetime).of_eq fun x ↦ lifetime_def (fI x)
  exact (ComputableInPolyTime.ite (peq ht (pconst ea unaryUnit 0))
    (ComputableInPolyTime.ite (peq hΔ (pconst ea unaryUnit 0)) (pconst ea unaryUnit 0)
      (pdiv hL hΔ))
    (computableInPolyTime_natArrayRead_of (poly_greedyScanFinal hI htree hk hΔ ht) (psucc hL)
      (pconst ea unaryUnit 0))).of_eq fun x ↦ by
    dsimp only [greedyEpochCount]; split_ifs <;> simp_all

/-- Parameterized polynomial-time combinator for `greedyEpochStart`. -/
theorem computableInPolyTime_greedyEpochStart_of {α αΓ : Type} {ea : α → List αΓ}
    {fI : α → FinTemporalGraph} {ftree : α → List Bool} {fk fΔ ft fj : α → ℕ}
    (hI : ComputableInPolyTime ea encodeFinTemporalGraph fI)
    (htree : ComputableInPolyTime ea (id : List Bool → List Bool) ftree)
    (hk : ComputableInPolyTime ea unaryUnit fk) (hΔ : ComputableInPolyTime ea unaryUnit fΔ)
    (ht : ComputableInPolyTime ea unaryUnit ft) (hj : ComputableInPolyTime ea unaryUnit fj) :
    ComputableInPolyTime ea unaryUnit
      (fun x ↦ greedyEpochStart (fI x) (ftree x) (fk x) (fΔ x) (ft x) (fj x)) := by
  have : Finite αΓ := finite_of_poly hI
  have hL := (hI.comp computableInPolyTime_lifetime).of_eq fun x ↦ lifetime_def (fI x)
  exact (ComputableInPolyTime.ite (peq ht (pconst ea unaryUnit 0)) (pmul hj hΔ)
    (computableInPolyTime_natArrayRead_of (poly_greedyScanFinal hI htree hk hΔ ht) (psucc hL)
      (padd (pconst ea unaryUnit 3) hj))).of_eq fun x ↦ by
    dsimp only [greedyEpochStart]; split_ifs <;> simp_all

/-- Parameterized polynomial-time combinator for `greedyEpochEnd`. -/
theorem computableInPolyTime_greedyEpochEnd_of {α αΓ : Type} {ea : α → List αΓ}
    {fI : α → FinTemporalGraph} {ftree : α → List Bool} {fk fΔ ft fj : α → ℕ}
    (hI : ComputableInPolyTime ea encodeFinTemporalGraph fI)
    (htree : ComputableInPolyTime ea (id : List Bool → List Bool) ftree)
    (hk : ComputableInPolyTime ea unaryUnit fk) (hΔ : ComputableInPolyTime ea unaryUnit fΔ)
    (ht : ComputableInPolyTime ea unaryUnit ft) (hj : ComputableInPolyTime ea unaryUnit fj) :
    ComputableInPolyTime ea unaryUnit
      (fun x ↦ greedyEpochEnd (fI x) (ftree x) (fk x) (fΔ x) (ft x) (fj x)) := by
  have : Finite αΓ := finite_of_poly hI
  have hL := (hI.comp computableInPolyTime_lifetime).of_eq fun x ↦ lifetime_def (fI x)
  exact (ComputableInPolyTime.ite (peq ht (pconst ea unaryUnit 0)) (pmul (psucc hj) hΔ)
    (computableInPolyTime_natArrayRead_of (poly_greedyScanFinal hI htree hk hΔ ht) (psucc hL)
      (padd (padd (pconst ea unaryUnit 3) hL) hj))).of_eq fun x ↦ by
    dsimp only [greedyEpochEnd]; split_ifs <;> simp_all

/-- Parameterized polynomial-time combinator for `greedyEpochSnap`. -/
theorem computableInPolyTime_greedyEpochSnap_of {α αΓ : Type} {ea : α → List αΓ}
    {fI : α → FinTemporalGraph} {ftree : α → List Bool} {fk fΔ ft fj fs : α → ℕ}
    (hI : ComputableInPolyTime ea encodeFinTemporalGraph fI)
    (htree : ComputableInPolyTime ea (id : List Bool → List Bool) ftree)
    (hk : ComputableInPolyTime ea unaryUnit fk) (hΔ : ComputableInPolyTime ea unaryUnit fΔ)
    (ht : ComputableInPolyTime ea unaryUnit ft) (hj : ComputableInPolyTime ea unaryUnit fj)
    (hs : ComputableInPolyTime ea unaryUnit fs) :
    ComputableInPolyTime ea unaryUnit
      (fun x ↦ greedyEpochSnap (fI x) (ftree x) (fk x) (fΔ x) (ft x) (fj x) (fs x)) := by
  have : Finite αΓ := finite_of_poly hI
  have hL := (hI.comp computableInPolyTime_lifetime).of_eq fun x ↦ lifetime_def (fI x)
  exact (ComputableInPolyTime.ite (peq ht (pconst ea unaryUnit 0)) (pconst ea unaryUnit 0)
    (computableInPolyTime_natArrayRead_of (poly_greedyScanFinal hI htree hk hΔ ht) (psucc hL)
      (padd (padd (pconst ea unaryUnit 3) (pmul (pconst ea unaryUnit 2) hL))
        (padd (pmul hj ht) hs)))).of_eq fun x ↦ by
    dsimp only [greedyEpochSnap]; split_ifs <;> simp_all

private lemma count_lt_isKEdgeDeficient {n : ℕ} (treeBits : List Bool)
    (G : TemporalGraph (Fin n)) (k : ℕ) :
    ((List.range G.lifetime).filter fun p ↦ isKEdgeDeficientSnapBool n treeBits ⟨n, G⟩ p k).length =
      G.kDeficientSnapshotCount k (decodeBitMatrixGraph n treeBits) := by
  classical
  rw [TemporalGraph.kDeficientSnapshotCount_def]
  let A := (Finset.range G.lifetime).filter fun p ↦
    isKEdgeDeficientSnapBool n treeBits ⟨n, G⟩ p k = true
  have hlen : ((List.range G.lifetime).filter fun p ↦
      isKEdgeDeficientSnapBool n treeBits ⟨n, G⟩ p k).length = A.card := by
    rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
    congr 1; ext p; simp [A]
  rw [hlen]
  refine Finset.card_bij (fun p hp ↦ ⟨p, Finset.mem_range.mp (Finset.mem_filter.mp hp).1⟩)
    (fun p hp ↦ ?_) (fun a _ b _ h ↦ congrArg Fin.val h) (fun x hx ↦ ?_)
  · rw [TemporalGraph.mem_kDeficientSnapshotSet_iff, ← isKEdgeDeficientSnapBool_eq_true_iff]
    exact (Finset.mem_filter.mp hp).2
  · rw [TemporalGraph.mem_kDeficientSnapshotSet_iff, ← isKEdgeDeficientSnapBool_eq_true_iff] at hx
    exact ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr x.2, hx⟩, rfl⟩

/-- Specification of the greedy multi-epoch scanner: if `I = ⟨n, G⟩` has `0 < Δ` (or `0 < t`) and
at least `ρ * (Δ + t)` snapshots `k`-deficient wrt `T = decodeBitMatrixGraph n treeBits`, then
`ρ ≤ greedyEpochCount` and `greedyEpochStart`/`greedyEpochEnd`/`greedyEpochSnap` form a valid
`MultiEpochPartition G Δ t (greedyEpochCount ...)` with all roundabout snapshots `k`-deficient. -/
theorem greedyEpochs_spec {n : ℕ} {G : TemporalGraph (Fin n)} (treeBits : List Bool)
    {k Δ t ρ : ℕ} (hΔ_or_t : 0 < Δ ∨ 0 < t)
    (hcount : ρ * (Δ + t) ≤ G.kDeficientSnapshotCount k (decodeBitMatrixGraph n treeBits)) :
    let m := greedyEpochCount ⟨n, G⟩ treeBits k Δ t
    ρ ≤ m ∧
    ∃ E : MultiEpochPartition G Δ t m,
      (∀ j : Fin m, E.epochStart j = greedyEpochStart ⟨n, G⟩ treeBits k Δ t j.1) ∧
      (∀ j : Fin m, E.epochEnd j = greedyEpochEnd ⟨n, G⟩ treeBits k Δ t j.1) ∧
      (∀ (j : Fin m) (s : Fin t),
        (E.roundaboutSnaps j s).1 = greedyEpochSnap ⟨n, G⟩ treeBits k Δ t j.1 s.1) ∧
      (∀ (j : Fin m) (s : Fin t),
        IsKEdgeDeficientSnapshot k (decodeBitMatrixGraph n treeBits)
          (G.snapshot (E.roundaboutSnaps j s))) := by
  classical
  let I : FinTemporalGraph := ⟨n, G⟩; let L := G.lifetime; let T := decodeBitMatrixGraph n treeBits
  by_cases ht0 : t = 0
  · subst ht0
    have hΔ : 0 < Δ := hΔ_or_t.resolve_right (lt_irrefl 0)
    have hρL : ρ * Δ ≤ L := by
      simpa using hcount.trans (G.kDeficientSnapshotCount_le_lifetime k T)
    have hdiv : ρ ≤ L / Δ := (Nat.le_div_iff_mul_le hΔ).mpr hρL
    have hm_eq : greedyEpochCount I treeBits k Δ 0 = L / Δ := by
      simp [greedyEpochCount, Nat.ne_of_gt hΔ, I, L]
    refine ⟨hm_eq ▸ hdiv, ?_⟩
    refine ⟨{
      epochStart := fun j ↦ j.1 * Δ
      epochEnd := fun j ↦ (j.1 + 1) * Δ
      reposition_le := fun j ↦ by rw [Nat.add_one_mul]
      epochEnd_le_next := fun {j₁ j₂} hj ↦
        Nat.mul_le_mul_right Δ (Nat.succ_le_of_lt hj)
      epochEnd_le_lifetime := fun j ↦ by
        have hj1 : j.1 + 1 ≤ L / Δ := hm_eq ▸ j.2
        exact (Nat.mul_le_mul_right Δ hj1).trans (Nat.div_mul_le_self L Δ)
      roundaboutSnaps := fun _ s ↦ Fin.elim0 s
      roundaboutSnaps_strictMono := fun _ s ↦ Fin.elim0 s
      roundaboutSnaps_ge := fun _ s ↦ Fin.elim0 s
      roundaboutSnaps_lt := fun _ s ↦ Fin.elim0 s
    }, fun j ↦ by simp [greedyEpochStart], fun j ↦ by simp [greedyEpochEnd],
      fun _ s ↦ Fin.elim0 s, fun _ s ↦ Fin.elim0 s⟩
  · have ht_pos : 0 < t := Nat.pos_of_ne_zero ht0
    let M := 3 + 3 * L; let W := L + 1
    let fn := fun p ↦ iterUnary greedyScanStep (fun q ↦ greedyScanInit q.1.1.1.1.2.lifetime)
      ((((I, treeBits), k), Δ), t) p
    let bad := fun q ↦ isKEdgeDeficientSnapBool n treeBits I q k
    have hcnt_le : ∀ (p cs ec sc : ℕ),
        ((List.range cs).filter bad).length ≤ ec * (Δ + t) →
        ((List.range p).filter (fun q ↦ decide (cs + Δ ≤ q) && bad q)).length ≤ sc →
        ((List.range p).filter bad).length ≤ ec * (Δ + t) + Δ + sc := by
      intro p cs ec sc h1 h2
      have hcard_eq : ∀ (m : ℕ) (P : ℕ → Bool),
          ((List.range m).filter P).length =
            ((Finset.range m).filter (fun q ↦ P q = true)).card := fun m P ↦ by
        rw [← List.toFinset_card_of_nodup (List.nodup_range.filter P)]
        congr 1; ext q; simp
      have hsub : (Finset.range p).filter (fun q ↦ bad q = true) ⊆
          (Finset.range cs).filter (fun q ↦ bad q = true) ∪
            (Finset.Ico cs (cs + Δ) ∪
              (Finset.range p).filter (fun q ↦ (decide (cs + Δ ≤ q) && bad q) = true)) := by
        intro q hq; simp only [Finset.mem_filter, Finset.mem_range] at hq
        by_cases hq1 : q < cs
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hq1, hq.2⟩)
        · refine Finset.mem_union_right _ ?_
          by_cases hq2 : q < cs + Δ
          · exact Finset.mem_union_left _ (Finset.mem_Ico.mpr ⟨by omega, hq2⟩)
          · exact Finset.mem_union_right _
              (Finset.mem_filter.mpr
                ⟨Finset.mem_range.mpr hq.1, by simp [(by omega : cs + Δ ≤ q), hq.2]⟩)
      rw [hcard_eq]
      calc ((Finset.range p).filter (fun q ↦ bad q = true)).card
          ≤ ((Finset.range cs).filter (fun q ↦ bad q = true) ∪ (Finset.Ico cs (cs + Δ) ∪
              (Finset.range p).filter (fun q ↦ (decide (cs + Δ ≤ q) && bad q) = true))).card :=
            Finset.card_le_card hsub
        _ ≤ ((Finset.range cs).filter (fun q ↦ bad q = true)).card +
              ((Finset.Ico cs (cs + Δ)).card +
                ((Finset.range p).filter
                  (fun q ↦ (decide (cs + Δ ≤ q) && bad q) = true)).card) :=
            (Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_union_le _ _) _)
        _ ≤ ec * (Δ + t) + Δ + sc := by
            rw [← hcard_eq cs bad, ← hcard_eq p (fun q ↦ decide (cs + Δ ≤ q) && bad q),
              Nat.card_Ico, show cs + Δ - cs = Δ by omega]
            omega
    have hinv : ∀ p ≤ L,
        let arr := fn p
        let ec := natArrayRead arr W 0
        let cs := natArrayRead arr W 1
        let sc := natArrayRead arr W 2
        ec * t + sc ≤ p ∧ cs ≤ p ∧ sc < t ∧
        (∀ j < ec,
          let es := natArrayRead arr W (3 + j)
          let ee := natArrayRead arr W (3 + L + j)
          es + Δ ≤ ee ∧ ee ≤ cs ∧ (∀ j' < j, natArrayRead arr W (3 + L + j') ≤ es) ∧
          (∀ s₁ s₂ : ℕ, s₁ < s₂ → s₂ < t →
            natArrayRead arr W (3 + 2 * L + (j * t + s₁)) <
              natArrayRead arr W (3 + 2 * L + (j * t + s₂))) ∧
          (∀ s < t, es + Δ ≤ natArrayRead arr W (3 + 2 * L + (j * t + s)) ∧
            natArrayRead arr W (3 + 2 * L + (j * t + s)) < ee ∧
            bad (natArrayRead arr W (3 + 2 * L + (j * t + s))) = true)) ∧
        (∀ s < sc,
          cs + Δ ≤ natArrayRead arr W (3 + 2 * L + (ec * t + s)) ∧
          natArrayRead arr W (3 + 2 * L + (ec * t + s)) < p ∧
          (∀ s' < s, natArrayRead arr W (3 + 2 * L + (ec * t + s')) <
            natArrayRead arr W (3 + 2 * L + (ec * t + s))) ∧
          bad (natArrayRead arr W (3 + 2 * L + (ec * t + s))) = true) ∧
        ((List.range cs).filter bad).length ≤ ec * (Δ + t) ∧
        ((List.range p).filter (fun q ↦ decide (cs + Δ ≤ q) && bad q)).length ≤ sc := by
      intro p hp; induction p with
      | zero =>
        simp only [fn, iterUnary_zero, greedyScanInit, natArrayRead_replicate_false]
        exact ⟨by simp, le_rfl, ht_pos, fun j hj ↦ (Nat.not_lt_zero j hj).elim,
          fun s hs ↦ (Nat.not_lt_zero s hs).elim, by simp, by simp⟩
      | succ p ih =>
        obtain ⟨hec_mul, hcs_le, hsc_lt, hepochs, hcur, hcnt_cs, hcnt_p⟩ := ih (Nat.le_of_lt hp)
        set arr := fn p
        set ec := natArrayRead arr W 0
        set cs := natArrayRead arr W 1
        set sc := natArrayRead arr W 2
        have hec_lt : ec < L := by
          have := Nat.le_mul_of_pos_right ec ht_pos; omega
        have hslot_lt : 3 + 2 * L + (ec * t + sc) < M := by omega
        have hlen_fn : fn (p + 1) = greedyScanStep ((((((I, treeBits), k), Δ), t), p), arr) :=
          iterUnary_succ _ _ _ p
        rw [hlen_fn]
        by_cases hcond : cs + Δ ≤ p ∧ bad p = true
        · let slot := 3 + 2 * L + (ec * t + sc)
          let arr1 := natArrayWrite arr M W slot p
          have hp_min : min p W = p := min_eq_left (by omega)
          have hcs_min : min cs W = cs := min_eq_left (by omega)
          have hp1_min : min (p + 1) W = p + 1 := min_eq_left (by omega)
          have hec1_min : min (ec + 1) W = ec + 1 := min_eq_left (by omega)
          have hr_arr1 : ∀ idx < M, natArrayRead arr1 W idx =
              if idx = slot then p else natArrayRead arr W idx := fun idx hidx ↦ by
            rw [natArrayRead_natArrayWrite _ M W _ _ _ hidx]
            rcases eq_or_ne idx slot with rfl | hne
            · simp [hp_min]
            · simp [hne]
          by_cases hdone : sc + 1 = t
          · let arr2 := natArrayWrite arr1 M W (3 + ec) cs
            let arr3 := natArrayWrite arr2 M W (3 + L + ec) (p + 1)
            let arr4 := natArrayWrite arr3 M W 0 (ec + 1)
            let arr5 := natArrayWrite arr4 M W 1 (p + 1)
            let arr6 := natArrayWrite arr5 M W 2 0
            rw [show greedyScanStep ((((((I, treeBits), k), Δ), t), p), arr) = arr6 from
              greedyScanStep_eq_finish G treeBits k Δ t p arr hcond.1 hcond.2 hdone]
            have hget6 : ∀ idx < M, natArrayRead arr6 W idx =
                if idx = 2 then 0
                else if idx = 1 then p + 1
                else if idx = 0 then ec + 1
                else if idx = 3 + L + ec then p + 1
                else if idx = 3 + ec then cs
                else if idx = slot then p
                else natArrayRead arr W idx := fun idx hidx ↦ by
              dsimp only [arr6, arr5, arr4, arr3, arr2]
              rw [natArrayRead_natArrayWrite _ M W _ _ _ hidx]
              by_cases h2 : idx = 2; · simp [h2]
              simp only [h2, ↓reduceIte, natArrayRead_natArrayWrite _ M W _ _ _ hidx]
              by_cases h1 : idx = 1; · simp [h1, hp1_min]
              simp only [h1, ↓reduceIte]
              by_cases h0 : idx = 0; · simp [h0, hec1_min]
              simp only [h0, ↓reduceIte]
              by_cases h3 : idx = 3 + L + ec; · simp [h3, hp1_min]
              simp only [h3, ↓reduceIte]
              by_cases h4 : idx = 3 + ec; · simp [h4, hcs_min]
              simp only [h4, ↓reduceIte]; exact hr_arr1 idx hidx
            have hec' : natArrayRead arr6 W 0 = ec + 1 := by rw [hget6 0 (by omega)]; simp
            have hcs' : natArrayRead arr6 W 1 = p + 1 := by rw [hget6 1 (by omega)]; simp
            have hsc' : natArrayRead arr6 W 2 = 0 := by rw [hget6 2 (by omega)]; simp
            dsimp only; rw [hec', hcs', hsc']
            refine ⟨by rw [Nat.add_one_mul]; omega, le_rfl, ht_pos, fun j hj ↦ ?_,
              fun s hs ↦ (Nat.not_lt_zero s hs).elim, ?_, ?_⟩
            · by_cases hje : j < ec
              · have hrs : natArrayRead arr6 W (3 + j) = natArrayRead arr W (3 + j) := by
                  rw [hget6 (3 + j) (by omega)]
                  repeat (rw [ite_eq_right_iff.mpr (fun h ↦ by omega)])
                have hre : natArrayRead arr6 W (3 + L + j) =
                    natArrayRead arr W (3 + L + j) := by
                  rw [hget6 (3 + L + j) (by omega)]
                  repeat (rw [ite_eq_right_iff.mpr (fun h ↦ by omega)])
                have hrsn : ∀ s < t, natArrayRead arr6 W (3 + 2 * L + (j * t + s)) =
                    natArrayRead arr W (3 + 2 * L + (j * t + s)) := fun s hs ↦ by
                  have hlt : 3 + 2 * L + (j * t + s) < M := by
                    have : (j + 1) * t ≤ ec * t := Nat.mul_le_mul_right t hje
                    rw [Nat.add_one_mul] at this; omega
                  have hne_slot : 3 + 2 * L + (j * t + s) ≠ slot := by
                    intro h; have h1 : j * t + s = ec * t + sc := by omega
                    have : (j + 1) * t ≤ ec * t := Nat.mul_le_mul_right t hje
                    rw [Nat.add_one_mul] at this; omega
                  rw [hget6 _ hlt]
                  repeat (rw [ite_eq_right_iff.mpr (fun h ↦ by omega)])
                obtain ⟨h1, h2, h3, h4, h5⟩ := hepochs j hje
                refine ⟨by rwa [hrs, hre], by rw [hre]; omega, fun j' hj' ↦ ?_,
                  fun s₁ s₂ h12 h2t ↦ by
                    rw [hrsn s₁ (lt_trans h12 h2t), hrsn s₂ h2t]; exact h4 s₁ s₂ h12 h2t,
                  fun s hs ↦ by rw [hrs, hre, hrsn s hs]; exact h5 s hs⟩
                have hre' : natArrayRead arr6 W (3 + L + j') =
                    natArrayRead arr W (3 + L + j') := by
                  rw [hget6 (3 + L + j') (by omega)]
                  repeat (rw [ite_eq_right_iff.mpr (fun h ↦ by omega)])
                rw [hrs, hre']; exact h3 j' hj'
              · have hjeq : j = ec := by omega
                subst hjeq
                have hrs : natArrayRead arr6 W (3 + ec) = cs := by
                  rw [hget6 (3 + ec) (by omega)]
                  repeat (rw [ite_eq_right_iff.mpr (fun h ↦ by omega)])
                  simp
                have hre : natArrayRead arr6 W (3 + L + ec) = p + 1 := by
                  rw [hget6 (3 + L + ec) (by omega)]
                  repeat (rw [ite_eq_right_iff.mpr (fun h ↦ by omega)])
                  simp
                have hrsn : ∀ s < t, natArrayRead arr6 W (3 + 2 * L + (ec * t + s)) =
                    if s = sc then p else natArrayRead arr W (3 + 2 * L + (ec * t + s)) :=
                  fun s hs ↦ by
                    rw [hget6 _ (by omega)]
                    by_cases hss : s = sc
                    · have heq_slot : 3 + 2 * L + (ec * t + s) = slot := by rw [hss]
                      rw [ite_eq_right_iff.mpr (fun h ↦ by omega),
                        ite_eq_right_iff.mpr (fun h ↦ by omega),
                        ite_eq_right_iff.mpr (fun h ↦ by omega),
                        ite_eq_right_iff.mpr (fun h ↦ by omega),
                        ite_eq_right_iff.mpr (fun h ↦ by omega),
                        ite_eq_left_iff.mpr (fun h ↦ absurd heq_slot h),
                        ite_eq_left_iff.mpr (fun h ↦ absurd hss h)]
                    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hss)]
                      repeat (rw [ite_eq_right_iff.mpr (fun h ↦ by omega)])
                refine ⟨by rw [hrs, hre]; omega, by rw [hre], fun j' hj' ↦ ?_,
                  fun s₁ s₂ h12 h2t ↦ ?_, fun s hs ↦ ?_⟩
                · have hre' : natArrayRead arr6 W (3 + L + j') =
                      natArrayRead arr W (3 + L + j') := by
                    rw [hget6 (3 + L + j') (by omega)]
                    repeat (rw [ite_eq_right_iff.mpr (fun h ↦ by omega)])
                  rw [hrs, hre']; exact (hepochs j' hj').2.1
                · rw [hrsn s₁ (lt_trans h12 h2t), hrsn s₂ h2t]
                  have hs1_ne : s₁ ≠ sc := by omega
                  simp only [hs1_ne, ↓reduceIte]
                  split_ifs with hs2
                  · exact (hcur s₁ (by omega)).2.1
                  · exact (hcur s₂ (by omega)).2.2.1 s₁ h12
                · rw [hrs, hre, hrsn s hs]; split_ifs with hss
                  · exact ⟨hcond.1, Nat.lt_succ_self p, hcond.2⟩
                  · obtain ⟨ha, hb, _, hbd⟩ := hcur s (by omega)
                    exact ⟨ha, lt_trans hb (Nat.lt_succ_self p), hbd⟩
            · rw [List.range_succ, List.filter_append, List.length_append]
              have hfilt : (List.filter bad [p]).length ≤ 1 :=
                (List.length_filter_le _ _).trans (by simp)
              have htot := hcnt_le p cs ec sc hcnt_cs hcnt_p
              rw [Nat.add_one_mul]; omega
            · rw [List.filter_eq_nil_iff.mpr]
              · simp
              · intro q hq; rw [List.mem_range] at hq
                simp [Nat.not_le.mpr (by omega : q < p + 1 + Δ)]
          · let arr2 := natArrayWrite arr1 M W 2 (sc + 1)
            rw [show greedyScanStep ((((((I, treeBits), k), Δ), t), p), arr) = arr2 from
              greedyScanStep_eq_cont G treeBits k Δ t p arr hcond.1 hcond.2 hdone]
            have hsc1_min : min (sc + 1) W = sc + 1 := by
              have : sc + 1 ≤ p + 1 := by
                have := Nat.le_mul_of_pos_right ec ht_pos; omega
              exact min_eq_left (by omega)
            have hget2 : ∀ idx < M, natArrayRead arr2 W idx =
                if idx = 2 then sc + 1
                else if idx = slot then p
                else natArrayRead arr W idx := fun idx hidx ↦ by
              dsimp only [arr2]
              rw [natArrayRead_natArrayWrite _ M W _ _ _ hidx]
              by_cases h2 : idx = 2; · simp [h2, hsc1_min]
              simp only [h2, ↓reduceIte]; exact hr_arr1 idx hidx
            have hec' : natArrayRead arr2 W 0 = ec := by
              rw [hget2 0 (by omega)]; repeat (rw [ite_eq_right_iff.mpr (fun h ↦ by omega)])
            have hcs' : natArrayRead arr2 W 1 = cs := by
              rw [hget2 1 (by omega)]; repeat (rw [ite_eq_right_iff.mpr (fun h ↦ by omega)])
            have hsc' : natArrayRead arr2 W 2 = sc + 1 := by rw [hget2 2 (by omega)]; simp
            have hrsn2 : ∀ s < sc + 1, natArrayRead arr2 W (3 + 2 * L + (ec * t + s)) =
                if s = sc then p else natArrayRead arr W (3 + 2 * L + (ec * t + s)) :=
              fun s hs ↦ by
                rw [hget2 _ (by omega)]
                by_cases hss : s = sc
                · have heq_slot : 3 + 2 * L + (ec * t + s) = slot := by rw [hss]
                  rw [ite_eq_right_iff.mpr (fun h ↦ by omega),
                    ite_eq_left_iff.mpr (fun h ↦ absurd heq_slot h),
                    ite_eq_left_iff.mpr (fun h ↦ absurd hss h)]
                · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hss)]
                  repeat (rw [ite_eq_right_iff.mpr (fun h ↦ by omega)])
            dsimp only; rw [hec', hcs', hsc']
            refine ⟨by omega, Nat.le_succ_of_le hcs_le, by omega, fun j hj ↦ ?_,
              fun s hs ↦ ?_, hcnt_cs, ?_⟩
            · have hrs : natArrayRead arr2 W (3 + j) = natArrayRead arr W (3 + j) := by
                rw [hget2 (3 + j) (by omega)]; repeat (rw [ite_eq_right_iff.mpr (fun h ↦ by omega)])
              have hre : natArrayRead arr2 W (3 + L + j) = natArrayRead arr W (3 + L + j) := by
                rw [hget2 (3 + L + j) (by omega)]
                repeat (rw [ite_eq_right_iff.mpr (fun h ↦ by omega)])
              have hrsn : ∀ s < t, natArrayRead arr2 W (3 + 2 * L + (j * t + s)) =
                  natArrayRead arr W (3 + 2 * L + (j * t + s)) := fun s hs ↦ by
                have hlt : 3 + 2 * L + (j * t + s) < M := by
                  have : (j + 1) * t ≤ ec * t := Nat.mul_le_mul_right t hj
                  rw [Nat.add_one_mul] at this; omega
                have hne_slot : 3 + 2 * L + (j * t + s) ≠ slot := by
                  intro h; have h1 : j * t + s = ec * t + sc := by omega
                  have : (j + 1) * t ≤ ec * t := Nat.mul_le_mul_right t hj
                  rw [Nat.add_one_mul] at this; omega
                rw [hget2 _ hlt]; repeat (rw [ite_eq_right_iff.mpr (fun h ↦ by omega)])
              obtain ⟨h1, h2, h3, h4, h5⟩ := hepochs j hj
              refine ⟨by rwa [hrs, hre], by rwa [hre], fun j' hj' ↦ ?_,
                fun s₁ s₂ h12 h2t ↦ by
                  rw [hrsn s₁ (lt_trans h12 h2t), hrsn s₂ h2t]; exact h4 s₁ s₂ h12 h2t,
                fun s hs ↦ by rw [hrs, hre, hrsn s hs]; exact h5 s hs⟩
              have hre' : natArrayRead arr2 W (3 + L + j') = natArrayRead arr W (3 + L + j') := by
                rw [hget2 (3 + L + j') (by omega)]
                repeat (rw [ite_eq_right_iff.mpr (fun h ↦ by omega)])
              rw [hrs, hre']; exact h3 j' hj'
            · have hlt_sc1 : ∀ s' < sc, natArrayRead arr2 W (3 + 2 * L + (ec * t + s')) =
                  natArrayRead arr W (3 + 2 * L + (ec * t + s')) := fun s' hs' ↦ by
                rw [hrsn2 s' (by omega), ite_eq_right_iff.mpr (fun h ↦ by omega)]
              rw [hrsn2 s hs]; by_cases hss : s = sc
              · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hss h)]
                exact ⟨hcond.1, Nat.lt_succ_self p, fun s' hs' ↦ by
                  rw [hlt_sc1 s' (by omega)]; exact (hcur s' (by omega)).2.1, hcond.2⟩
              · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hss)]
                obtain ⟨ha, hb, hc, hd⟩ := hcur s (by omega)
                exact ⟨ha, lt_trans hb (Nat.lt_succ_self p), fun s' hs' ↦ by
                  rw [hlt_sc1 s' (by omega)]; exact hc s' hs', hd⟩
            · rw [List.range_succ, List.filter_append, List.length_append]
              have hfilt : (List.filter (fun q ↦ decide (cs + Δ ≤ q) && bad q) [p]).length ≤ 1 :=
                (List.length_filter_le _ _).trans (by simp)
              omega
        · rw [greedyScanStep_eq_self G treeBits k Δ t p arr hcond]
          refine ⟨by omega, Nat.le_succ_of_le hcs_le, hsc_lt, hepochs, fun s hs ↦ ?_, hcnt_cs, ?_⟩
          · obtain ⟨ha, hb, hc, hd⟩ := hcur s hs
            exact ⟨ha, lt_trans hb (Nat.lt_succ_self p), hc, hd⟩
          · have hcondF : (decide (cs + Δ ≤ p) && bad p) = false := by
              rw [Bool.eq_false_iff]; intro h; rw [Bool.and_eq_true, decide_eq_true_eq] at h
              exact hcond h
            rw [List.range_succ, List.filter_append, List.length_append,
              show List.filter (fun q ↦ decide (cs + Δ ≤ q) && bad q) [p] = [] by
                rw [List.filter_cons, hcondF]; simp]
            simpa using hcnt_p
    obtain ⟨_, hcs_le, hsc_lt, hepochs, _, hcnt_cs, hcnt_p⟩ := hinv L le_rfl
    let m := greedyEpochCount I treeBits k Δ t
    have hm_eq : m = natArrayRead (fn L) W 0 := by
      dsimp only [m, greedyEpochCount, greedyScanFinal]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h ht0]
    have hcnt_eq : G.kDeficientSnapshotCount k T = ((List.range L).filter bad).length :=
      (count_lt_isKEdgeDeficient treeBits G k).symm
    have hcount_lt : G.kDeficientSnapshotCount k T < (m + 1) * (Δ + t) := by
      rw [hcnt_eq]
      have htot := hcnt_le L _ _ _ hcnt_cs hcnt_p
      have hsc' : natArrayRead (fn L) W 2 + 1 ≤ t := Nat.succ_le_of_lt hsc_lt
      rw [hm_eq, Nat.add_one_mul]; omega
    have hρ_le : ρ ≤ m := by
      change ρ * (Δ + t) ≤ G.kDeficientSnapshotCount k T at hcount
      by_contra! hgt
      have hmul : (m + 1) * (Δ + t) ≤ ρ * (Δ + t) := Nat.mul_le_mul_right (Δ + t) hgt
      omega
    refine ⟨hρ_le, ?_⟩
    let E : MultiEpochPartition G Δ t m := {
      epochStart := fun j ↦ greedyEpochStart I treeBits k Δ t j.1
      epochEnd := fun j ↦ greedyEpochEnd I treeBits k Δ t j.1
      reposition_le := fun j ↦ by
        simp only [greedyEpochStart, greedyEpochEnd, ht0, ↓reduceIte]
        exact (hepochs j.1 (hm_eq ▸ j.2)).1
      epochEnd_le_next := fun {j₁ j₂} hj ↦ by
        simp only [greedyEpochStart, greedyEpochEnd, ht0, ↓reduceIte]
        exact (hepochs j₂.1 (hm_eq ▸ j₂.2)).2.2.1 j₁.1 hj
      epochEnd_le_lifetime := fun j ↦ by
        simp only [greedyEpochEnd, ht0, ↓reduceIte]
        exact (hepochs j.1 (hm_eq ▸ j.2)).2.1.trans hcs_le
      roundaboutSnaps := fun j s ↦
        ⟨greedyEpochSnap I treeBits k Δ t j.1 s.1, by
          simp only [greedyEpochSnap, ht0, ↓reduceIte]
          have hj := hepochs j.1 (hm_eq ▸ j.2)
          exact lt_of_lt_of_le (hj.2.2.2.2 s.1 s.2).2.1 (hj.2.1.trans hcs_le)⟩
      roundaboutSnaps_strictMono := fun j s₁ s₂ hs ↦ by
        simp only [greedyEpochSnap, ht0, ↓reduceIte]
        exact (hepochs j.1 (hm_eq ▸ j.2)).2.2.2.1 s₁.1 s₂.1 hs s₂.2
      roundaboutSnaps_ge := fun j s ↦ by
        simp only [greedyEpochStart, greedyEpochSnap, ht0, ↓reduceIte]
        exact ((hepochs j.1 (hm_eq ▸ j.2)).2.2.2.2 s.1 s.2).1
      roundaboutSnaps_lt := fun j s ↦ by
        simp only [greedyEpochEnd, greedyEpochSnap, ht0, ↓reduceIte]
        exact ((hepochs j.1 (hm_eq ▸ j.2)).2.2.2.2 s.1 s.2).2.1
    }
    refine ⟨E, fun _ ↦ rfl, fun _ ↦ rfl, fun _ _ ↦ rfl, fun j s ↦ ?_⟩
    rw [← isKEdgeDeficientSnapBool_eq_true_iff treeBits G (E.roundaboutSnaps j s) k]
    simp only [E, greedyEpochSnap, ht0, ↓reduceIte]
    exact ((hepochs j.1 (hm_eq ▸ j.2)).2.2.2.2 s.1 s.2).2.2


end Papers.arxiv_2605_15833
