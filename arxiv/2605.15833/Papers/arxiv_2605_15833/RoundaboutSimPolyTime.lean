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

public import Papers.arxiv_2605_15833.RoundaboutPolyTime

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Polynomial-Time Roundabout Simulator, Multi-Epoch Wrapper, and Walk Reconstruction

This module formalizes the deterministic polynomial-time `Turing.FinTM2` roundabout exploration
simulator, multi-epoch active-agent and movement array builders, covering-tuple checker, and
single-agent simulation walk reconstruction for Ivan Lahtin and Viktor Zamaraev, *"Exploration of
$k$-edge-deficient temporal graphs in linear time"* (`arXiv:2605.15833v1`), proved under standard
Lean axioms:

* `nthTrueLt`, `computableInPolyTime_nthTrueLt_of`, `nthTrueLt_spec`, `nthTrueLt_injOn`, and
  `nthTrueLt_bijOn`: polynomial-time indexed lookup into Boolean masks.
* `visitedCellBool`, `isRedundantCellBool`, `elimActiveFlags`, `elimActiveFlags_eq`,
  `roundaboutMovesArr`, `roundaboutActiveFlags`, and `roundaboutSim_spec`: polynomial-time
  simulation of `t` roundabout steps on `N = 2(n - 1)` agents with exact equivalence to
  `agentMoves` and `activeAgents`.
* `epochSnapBits`, `epochActiveCountArr`, `epochActiveFlagsArr`, `epochMovesArr`,
  `tupleCoversAllBool`, and `tupleCoversAllBool_eq_true_iff`: multi-epoch array builders and
  covering-tuple verification.
* `simAgentWalkLen`, `simAgentWalkVertBits`, `simAgentWalkTimeBits`, and `simAgentWalk_spec`:
  polynomial-time single-agent roundabout temporal walk reconstruction matching `walkVertexBits`
  and `walkTimeBits`.

## Source correspondence

* `main.tex`, Section 2.1,
  Section 2.3, and Section 3.1
  (`\label{subsec:efficient-given-tree}`, lines 566–594): polynomial-time roundabout simulation and
  walk reconstruction supporting `\label{lem:known-span-exploration}`, and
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
private lemma pfirst {α αΓ : Type} {ea : α → List αΓ} {fM : α → ℕ} (fQ : α → ℕ → Bool)
    (hM : ComputableInPolyTime ea unaryUnit fM)
    (hQ : ComputableInPolyTime (encodeProdList ea unaryUnit) encodeBool (fun p ↦ fQ p.1 p.2)) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ firstTrueLt (fM x) (fQ x)) :=
  computableInPolyTime_firstTrueLt_of hM hQ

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

/-- Helper valid-partition corollary of `greedyEpochs_spec` with `ρ = 0`, establishing that
`greedyEpochCount`, `greedyEpochStart`, `greedyEpochEnd`, and `greedyEpochSnap` always yield a
valid `MultiEpochPartition` whose roundabout snapshots are `k`-edge-deficient. -/
theorem greedyEpochs_valid {n : ℕ} {G : TemporalGraph (Fin n)} (treeBits : List Bool)
    {k Δ t : ℕ} (hΔ_or_t : 0 < Δ ∨ 0 < t) :
    let m := greedyEpochCount ⟨n, G⟩ treeBits k Δ t
    ∃ E : MultiEpochPartition G Δ t m,
      (∀ j : Fin m, E.epochStart j = greedyEpochStart ⟨n, G⟩ treeBits k Δ t j.1) ∧
      (∀ j : Fin m, E.epochEnd j = greedyEpochEnd ⟨n, G⟩ treeBits k Δ t j.1) ∧
      (∀ (j : Fin m) (s : Fin t),
        (E.roundaboutSnaps j s).1 = greedyEpochSnap ⟨n, G⟩ treeBits k Δ t j.1 s.1) ∧
      (∀ (j : Fin m) (s : Fin t),
        IsKEdgeDeficientSnapshot k (decodeBitMatrixGraph n treeBits)
          (G.snapshot (E.roundaboutSnaps j s))) :=
  (greedyEpochs_spec (ρ := 0) treeBits hΔ_or_t (by simp)).2

/-! ### 1. `nthTrueLt` Indexing into Boolean Masks -/

/-- Index of the `idx`-th `true` entry of `P` strictly below `M` (`0`-indexed), or `M` if fewer
than `idx + 1` entries below `M` are `true`. -/
def nthTrueLt (M : ℕ) (P : ℕ → Bool) (idx : ℕ) : ℕ :=
  firstTrueLt M fun i ↦ P i && decide (((List.range i).filter P).length = idx)

theorem nthTrueLt_def (M : ℕ) (P : ℕ → Bool) (idx : ℕ) :
    nthTrueLt M P idx =
      firstTrueLt M fun i ↦ P i && decide (((List.range i).filter P).length = idx) := by
  rfl

/-- Parameterized polynomial-time combinator for `nthTrueLt`. -/
theorem computableInPolyTime_nthTrueLt_of {α αΓ : Type} {ea : α → List αΓ}
    {fM fidx : α → ℕ} {fP : α → ℕ → Bool}
    (hM : ComputableInPolyTime ea unaryUnit fM)
    (hP : ComputableInPolyTime (encodeProdList ea unaryUnit) encodeBool (fun p ↦ fP p.1 p.2))
    (hidx : ComputableInPolyTime ea unaryUnit fidx) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ nthTrueLt (fM x) (fP x) (fidx x)) := by
  have : Finite αΓ := finite_of_poly hM
  have hcnt : ComputableInPolyTime (encodeProdList ea unaryUnit) unaryUnit
      (fun p : α × ℕ ↦ ((List.range p.2).filter (fP p.1)).length) :=
    psnd.count_lt (((pfst.comp pfst).prodMk psnd).comp hP)
  exact pfirst (fun x i ↦ fP x i && decide (((List.range i).filter (fP x)).length = fidx x))
    hM (hP.and (peq hcnt (pfst.comp hidx)))

private lemma count_range_mono (P : ℕ → Bool) {a b : ℕ} (hab : a ≤ b) :
    ((List.range a).filter P).length ≤ ((List.range b).filter P).length := by
  induction hab with
  | refl => exact le_rfl
  | @step m _ ih =>
    rw [List.range_succ, List.filter_append, List.length_append]
    exact ih.trans (Nat.le_add_right _ _)

private lemma count_range_succ_of_true (P : ℕ → Bool) {r : ℕ} (hr : P r = true) :
    ((List.range (r + 1)).filter P).length = ((List.range r).filter P).length + 1 := by
  rw [List.range_succ, List.filter_append, List.length_append, List.filter_cons, hr]
  simp

private lemma exists_lt_count_eq (M : ℕ) (P : ℕ → Bool) {idx : ℕ}
    (hidx : idx < ((List.range M).filter P).length) :
    ∃ r < M, P r = true ∧ ((List.range r).filter P).length = idx := by
  induction M with
  | zero => simp at hidx
  | succ M ih =>
    rw [List.range_succ, List.filter_append, List.length_append] at hidx
    by_cases hM : P M = true
    · simp only [List.filter_cons, hM, ↓reduceIte, List.filter_nil, List.length_cons,
        List.length_nil] at hidx
      by_cases hlt : idx < ((List.range M).filter P).length
      · obtain ⟨r, hrM, hPr, hcnt⟩ := ih hlt
        exact ⟨r, Nat.lt_succ_of_lt hrM, hPr, hcnt⟩
      · exact ⟨M, Nat.lt_succ_self M, hM, by omega⟩
    · have hMf : P M = false := Bool.eq_false_iff.mpr hM
      rw [List.filter_cons, hMf] at hidx
      simp only [Bool.false_eq_true, ↓reduceIte, List.filter_nil, List.length_nil,
        Nat.add_zero] at hidx
      obtain ⟨r, hrM, hPr, hcnt⟩ := ih hidx
      exact ⟨r, Nat.lt_succ_of_lt hrM, hPr, hcnt⟩

/-- When `idx` is below the count of `true` entries of `P` in `[0, M)`, `nthTrueLt M P idx`
returns the unique index `r < M` with `P r = true` and `((List.range r).filter P).length = idx`.
-/
theorem nthTrueLt_spec {M : ℕ} {P : ℕ → Bool} {idx : ℕ}
    (hidx : idx < ((List.range M).filter P).length) :
    nthTrueLt M P idx < M ∧ P (nthTrueLt M P idx) = true ∧
      ((List.range (nthTrueLt M P idx)).filter P).length = idx := by
  obtain ⟨r, hrM, hPr, hcnt⟩ := exists_lt_count_eq M P hidx
  obtain ⟨hlt, hQ, _⟩ := firstTrueLt_spec (M := M)
    (Q := fun i ↦ P i && decide (((List.range i).filter P).length = idx))
    ⟨r, hrM, Bool.and_eq_true_iff.mpr ⟨hPr, decide_eq_true hcnt⟩⟩
  rw [Bool.and_eq_true, decide_eq_true_eq] at hQ
  exact ⟨hlt, hQ.1, hQ.2⟩

/-- `nthTrueLt M P` is injective on `{idx | idx < ((List.range M).filter P).length}`. -/
theorem nthTrueLt_injOn (M : ℕ) (P : ℕ → Bool) :
    Set.InjOn (nthTrueLt M P) {idx | idx < ((List.range M).filter P).length} := by
  intro a ha b hb heq
  have ha_cnt := (nthTrueLt_spec ha).2.2
  have hb_cnt := (nthTrueLt_spec hb).2.2
  rw [← ha_cnt, ← hb_cnt, heq]

/-- Every `i : Fin M` with `P i.1 = true` is hit by `nthTrueLt M P` at
`idx = ((List.range i.1).filter P).length`. -/
theorem nthTrueLt_surj {M : ℕ} {P : ℕ → Bool} (i : Fin M) (hi : P i.1 = true) :
    ∃ idx < ((List.range M).filter P).length, nthTrueLt M P idx = i.1 := by
  let idx := ((List.range i.1).filter P).length
  have hlt : idx < ((List.range M).filter P).length := by
    have hle := (count_range_succ_of_true P hi).symm ▸ count_range_mono P i.2
    exact Nat.lt_of_lt_of_le (Nat.lt_succ_self idx) hle
  obtain ⟨_, hPr, hcnt⟩ := nthTrueLt_spec hlt
  refine ⟨idx, hlt, ?_⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt_r | hgt_r
  · have := (count_range_succ_of_true P hPr).symm ▸ count_range_mono P hlt_r
    omega
  · have := (count_range_succ_of_true P hi).symm ▸ count_range_mono P hgt_r
    omega

/-- `nthTrueLt M P` gives a bijection from `Fin ((List.range M).filter P).length` onto
`{i : Fin M | P i.1 = true}`. -/
theorem nthTrueLt_bijOn (M : ℕ) (P : ℕ → Bool) :
    Set.BijOn
      (fun idx : Fin ((List.range M).filter P).length ↦
        (⟨nthTrueLt M P idx.1, (nthTrueLt_spec idx.2).1⟩ : Fin M))
      Set.univ {i : Fin M | P i.1 = true} := by
  refine ⟨fun idx _ ↦ (nthTrueLt_spec idx.2).2.1, fun a _ b _ h ↦ ?_, fun i hi ↦ ?_⟩
  · exact Fin.ext (nthTrueLt_injOn M P a.2 b.2 (congrArg Fin.val h))
  · obtain ⟨idx, hlt, heq⟩ := nthTrueLt_surj i hi
    exact ⟨⟨idx, hlt⟩, Set.mem_univ _, Fin.ext heq⟩

/-! ### 2. Single-Epoch Roundabout Simulator -/

/-- Boolean test checking whether agent `i` has visited state `x` according to unary move array
`movesArr` (cell width `Wm`, cycle length `N`). -/
def visitedCellBool (movesArr : List Bool) (Wm N i x : ℕ) : Bool :=
  (List.range Wm).any fun d ↦
    decide (d ≤ natArrayRead movesArr Wm i) && decide ((i + d) % N = x)

theorem visitedCellBool_def (movesArr : List Bool) (Wm N i x : ℕ) :
    visitedCellBool movesArr Wm N i x =
      (List.range Wm).any fun d ↦
        decide (d ≤ natArrayRead movesArr Wm i) && decide ((i + d) % N = x) := by rfl

/-- Parameterized polynomial-time combinator for `visitedCellBool`. -/
theorem computableInPolyTime_visitedCellBool_of {α αΓ : Type} {ea : α → List αΓ}
    {fmoves : α → List Bool} {fWm fN fi fx : α → ℕ}
    (hmoves : ComputableInPolyTime ea (id : List Bool → List Bool) fmoves)
    (hWm : ComputableInPolyTime ea unaryUnit fWm)
    (hN : ComputableInPolyTime ea unaryUnit fN)
    (hi : ComputableInPolyTime ea unaryUnit fi)
    (hx : ComputableInPolyTime ea unaryUnit fx) :
    ComputableInPolyTime ea encodeBool
      (fun a ↦ visitedCellBool (fmoves a) (fWm a) (fN a) (fi a) (fx a)) := by
  have : Finite αΓ := finite_of_poly hWm
  let pfstX : ComputableInPolyTime (encodeProdList ea unaryUnit) ea Prod.fst := pfst
  let psndX : ComputableInPolyTime (encodeProdList ea unaryUnit) unaryUnit Prod.snd := psnd
  have hm := computableInPolyTime_natArrayRead_of (pfstX.comp hmoves) (pfstX.comp hWm)
    (pfstX.comp hi)
  have hmod := pmod (padd (pfstX.comp hi) psndX) (pfstX.comp hN)
  exact hWm.exists_lt ((ple psndX hm).and (peq hmod (pfstX.comp hx)))

/-- Boolean test checking whether active agent `i` is redundant with respect to `active` and
`movesArr`. -/
def isRedundantCellBool (movesArr active : List Bool) (Wm N i : ℕ) : Bool :=
  (List.range N).all fun x ↦
    !(visitedCellBool movesArr Wm N i x) ||
      (List.range N).any fun j ↦
        decide (j ≠ i) && active.getD j false && visitedCellBool movesArr Wm N j x

theorem isRedundantCellBool_def (movesArr active : List Bool) (Wm N i : ℕ) :
    isRedundantCellBool movesArr active Wm N i =
      (List.range N).all fun x ↦
        !(visitedCellBool movesArr Wm N i x) ||
          (List.range N).any fun j ↦
            decide (j ≠ i) && active.getD j false && visitedCellBool movesArr Wm N j x := by rfl

/-- Parameterized polynomial-time combinator for `isRedundantCellBool`. -/
theorem computableInPolyTime_isRedundantCellBool_of {α αΓ : Type} {ea : α → List αΓ}
    {fmoves factive : α → List Bool} {fWm fN fi : α → ℕ}
    (hmoves : ComputableInPolyTime ea (id : List Bool → List Bool) fmoves)
    (hactive : ComputableInPolyTime ea (id : List Bool → List Bool) factive)
    (hWm : ComputableInPolyTime ea unaryUnit fWm)
    (hN : ComputableInPolyTime ea unaryUnit fN)
    (hi : ComputableInPolyTime ea unaryUnit fi) :
    ComputableInPolyTime ea encodeBool
      (fun a ↦ isRedundantCellBool (fmoves a) (factive a) (fWm a) (fN a) (fi a)) := by
  have : Finite αΓ := finite_of_poly hWm
  let pfstX : ComputableInPolyTime (encodeProdList ea unaryUnit) ea Prod.fst := pfst
  let psndX : ComputableInPolyTime (encodeProdList ea unaryUnit) unaryUnit Prod.snd := psnd
  have hvisI := computableInPolyTime_visitedCellBool_of (pfstX.comp hmoves) (pfstX.comp hWm)
    (pfstX.comp hN) (pfstX.comp hi) psndX
  have hN_x := pfstX.comp hN
  have hinner := hN_x.exists_lt <|
    (((peq psnd (pfst.comp (pfstX.comp hi))).not).and
      (pgetD (pfst.comp (pfstX.comp hactive)) psnd)).and
      (computableInPolyTime_visitedCellBool_of (pfst.comp (pfstX.comp hmoves))
        (pfst.comp (pfstX.comp hWm)) (pfst.comp hN_x) psnd (pfst.comp psndX))
  exact hN.forall_lt (hvisI.not.or hinner)

private def elimStep (q : (((ℕ × ℕ) × List Bool) × ℕ) × List Bool) : List Bool :=
  let N := q.1.1.1.1; let Wm := q.1.1.1.2; let movesArr := q.1.1.2; let active := q.2
  let r := firstTrueLt N fun i ↦
    active.getD i false && isRedundantCellBool movesArr active Wm N i
  if decide (r < N) then active.set r false else active

/-- Iteratively eliminate redundant active flags (lowest index first) for up to `N` rounds. -/
def elimActiveFlags (N Wm : ℕ) (movesArr activeInit : List Bool) : List Bool :=
  iterUnary elimStep (fun _ ↦ activeInit) ((N, Wm), movesArr) N

theorem elimActiveFlags_def (N Wm : ℕ) (movesArr activeInit : List Bool) :
    elimActiveFlags N Wm movesArr activeInit =
      iterUnary (fun q : (((ℕ × ℕ) × List Bool) × ℕ) × List Bool ↦
          let N := q.1.1.1.1; let Wm := q.1.1.1.2; let movesArr := q.1.1.2; let active := q.2
          let r := firstTrueLt N fun i ↦
            active.getD i false && isRedundantCellBool movesArr active Wm N i
          if decide (r < N) then active.set r false else active)
        (fun _ ↦ activeInit) ((N, Wm), movesArr) N := by rfl

private lemma length_iterUnary_elimStep (N Wm : ℕ) (movesArr activeInit : List Bool) (j : ℕ) :
    (iterUnary elimStep (fun _ ↦ activeInit) ((N, Wm), movesArr) j).length =
      activeInit.length := by
  induction j with
  | zero => simp [iterUnary_zero]
  | succ j ih =>
    rw [iterUnary_succ]; dsimp only [elimStep]
    split_ifs <;> simp [ih]

private lemma length_elimActiveFlags (N Wm : ℕ) (movesArr activeInit : List Bool) :
    (elimActiveFlags N Wm movesArr activeInit).length = activeInit.length :=
  length_iterUnary_elimStep N Wm movesArr activeInit N

/-- Parameterized polynomial-time combinator for `elimActiveFlags`. -/
theorem computableInPolyTime_elimActiveFlags_of {α αΓ : Type} {ea : α → List αΓ}
    {fN fWm : α → ℕ} {fmoves factive : α → List Bool}
    (hN : ComputableInPolyTime ea unaryUnit fN)
    (hWm : ComputableInPolyTime ea unaryUnit fWm)
    (hmoves : ComputableInPolyTime ea (id : List Bool → List Bool) fmoves)
    (hactive : ComputableInPolyTime ea (id : List Bool → List Bool) factive) :
    ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun a ↦ elimActiveFlags (fN a) (fWm a) (fmoves a) (factive a)) := by
  have : Finite αΓ := finite_of_poly hN
  let enc0 := encodeProdList (encodeProdList unaryUnit unaryUnit) PBool
  let encInit := encodeProdList enc0 PBool
  have hN0 : ComputableInPolyTime encInit unaryUnit (fun p ↦ p.1.1.1) :=
    (pfst.comp pfst).comp pfst
  have hWm0 : ComputableInPolyTime encInit unaryUnit (fun p ↦ p.1.1.2) :=
    (pfst.comp pfst).comp psnd
  have hm0 : ComputableInPolyTime encInit PBool (fun p ↦ p.1.2) := pfst.comp psnd
  have ha0 : ComputableInPolyTime encInit PBool (fun p ↦ p.2) := psnd
  let encS := encodeProdList (encodeProdList encInit unaryUnit) PBool
  have hpS : ComputableInPolyTime encS encInit (fun q ↦ q.1.1) := pfst.comp pfst
  have hNS := hpS.comp hN0; have hWmS := hpS.comp hWm0; have hmS := hpS.comp hm0
  have hrS := pfirst (fun q i ↦
      q.2.getD i false && isRedundantCellBool q.1.1.1.2 q.2 q.1.1.1.1.2 q.1.1.1.1.1 i)
    hNS ((pgetD (pfst.comp psnd) psnd).and
      (computableInPolyTime_isRedundantCellBool_of (pfst.comp hmS) (pfst.comp psnd)
        (pfst.comp hWmS) (pfst.comp hNS) psnd))
  have hstep : ComputableInPolyTime encS PBool
      (fun q ↦ elimStep (((q.1.1.1.1, q.1.1.1.2), q.1.2), q.2)) :=
    (ComputableInPolyTime.ite (plt hrS hNS) (pset psnd hrS (pconst encS encodeBool false))
      psnd).of_eq fun _ ↦ rfl
  have hiter := hN0.iterate_unary ha0 hstep Polynomial.X fun p j _ ↦ by
    have hlen : ∀ k, (iterUnary (fun q ↦ elimStep (((q.1.1.1.1, q.1.1.1.2), q.1.2), q.2))
        (fun p ↦ p.2) p k).length = p.2.length := fun k ↦ by
      induction k with
      | zero => simp [iterUnary_zero]
      | succ k ih =>
        rw [iterUnary_succ]
        have hstep_len : ∀ q : ((((ℕ × ℕ) × List Bool) × List Bool) × ℕ) × List Bool,
            (elimStep (((q.1.1.1.1, q.1.1.1.2), q.1.2), q.2)).length = q.2.length := fun q ↦ by
          dsimp only [elimStep]
          split_ifs <;> simp
        exact (hstep_len _).trans ih
    rw [hlen j]; simpa using (by simp [encInit] : p.2.length ≤ (encInit p).length)
  refine ((((hN.prodMk hWm).prodMk hmoves).prodMk hactive).comp hiter).of_eq fun a ↦ ?_
  dsimp only [Function.comp_apply, elimActiveFlags]
  suffices h : ∀ j,
      iterUnary (fun q ↦ elimStep (((q.1.1.1.1, q.1.1.1.2), q.1.2), q.2))
        (fun p ↦ p.2) (((fN a, fWm a), fmoves a), factive a) j =
      iterUnary elimStep (fun _ ↦ factive a) ((fN a, fWm a), fmoves a) j from h (fN a)
  intro j; induction j with
  | zero => simp [iterUnary_zero]
  | succ j ih => rw [iterUnary_succ, iterUnary_succ, ih]

private lemma isRedundantCellBool_eq_true_iff {N Wm : ℕ} {movesArr active : List Bool}
    {D : Fin N → Finset (Fin N)} {S : Finset (Fin N)}
    (hD : ∀ i x : Fin N, visitedCellBool movesArr Wm N i.1 x.1 = true ↔ x ∈ D i)
    (hS : ∀ j : Fin N, active.getD j.1 false = true ↔ j ∈ S) (i : Fin N) :
    isRedundantCellBool movesArr active Wm N i.1 = true ↔ IsRedundantIn D S i := by
  rw [isRedundantCellBool_def, isRedundantIn_iff, List.all_eq_true]
  simp only [Bool.or_eq_true, Bool.not_eq_true', List.any_eq_true, Bool.and_eq_true,
    decide_eq_true_eq, List.mem_range, Finset.subset_iff, Finset.mem_biUnion, Finset.mem_erase]
  constructor
  · intro h x hx
    have hx' := h x.1 x.2
    rw [Bool.eq_false_iff] at hx'
    rcases hx' with hnot | ⟨j, hjN, ⟨hji, hjA⟩, hjx⟩
    · exact (hnot ((hD i x).mpr hx)).elim
    · exact ⟨⟨j, hjN⟩, ⟨fun heq ↦ hji (congrArg Fin.val heq), (hS ⟨j, hjN⟩).mp hjA⟩,
        (hD ⟨j, hjN⟩ x).mp hjx⟩
  · intro h x hxN
    by_cases hxi : visitedCellBool movesArr Wm N i.1 x = true
    · rcases h ((hD i ⟨x, hxN⟩).mp hxi) with ⟨j, ⟨hji, hjS⟩, hjx⟩
      exact Or.inr ⟨j.1, j.2, ⟨fun heq ↦ hji (Fin.ext heq), (hS j).mpr hjS⟩,
        (hD j ⟨x, hxN⟩).mpr hjx⟩
    · exact Or.inl (Bool.eq_false_iff.mpr hxi)

/-- Exact equivalence between `elimActiveFlags` and `eliminateRedundant` on `Fin N`. -/
theorem elimActiveFlags_eq {N Wm : ℕ} {movesArr activeInit : List Bool}
    {D : Fin N → Finset (Fin N)} {S_init : Finset (Fin N)}
    (hlen : activeInit.length = N)
    (hD : ∀ i x : Fin N, visitedCellBool movesArr Wm N i.1 x.1 = true ↔ x ∈ D i)
    (hinit : ∀ j : Fin N, activeInit.getD j.1 false = true ↔ j ∈ S_init) :
    ∀ i : Fin N,
      (elimActiveFlags N Wm movesArr activeInit).getD i.1 false = true ↔
        i ∈ eliminateRedundant D S_init := by
  let step : (((ℕ × ℕ) × List Bool) × ℕ) × List Bool → List Bool := fun q ↦
    let N := q.1.1.1.1; let Wm := q.1.1.1.2; let movesArr := q.1.1.2; let active := q.2
    let r := firstTrueLt N fun i ↦
      active.getD i false && isRedundantCellBool movesArr active Wm N i
    if decide (r < N) then active.set r false else active
  let fn := fun k ↦ iterUnary step (fun _ ↦ activeInit) ((N, Wm), movesArr) k
  have hinv : ∀ k ≤ N, ∃ S : Finset (Fin N),
      (fn k).length = N ∧
      (∀ j : Fin N, (fn k).getD j.1 false = true ↔ j ∈ S) ∧
      eliminateRedundant D S = eliminateRedundant D S_init ∧
      (S.card + k ≤ S_init.card ∨ S.filter (IsRedundantIn D S) = ∅) := by
    intro k hk; induction k with
    | zero =>
      refine ⟨S_init, by simp [fn, iterUnary_zero, hlen], fun j ↦ ?_, rfl, Or.inl (by simp)⟩
      simpa [fn, iterUnary_zero] using hinit j
    | succ k ih =>
      obtain ⟨S, hlen_k, hS_k, helim_k, hprog_k⟩ := ih (Nat.le_of_lt hk)
      let Q : ℕ → Bool := fun i ↦
        (fn k).getD i false && isRedundantCellBool movesArr (fn k) Wm N i
      have hQ_iff : ∀ j : Fin N, Q j.1 = true ↔ j ∈ S.filter (IsRedundantIn D S) := fun j ↦ by
        simp only [Q, Bool.and_eq_true, Finset.mem_filter, hS_k j,
          isRedundantCellBool_eq_true_iff hD hS_k j]
      by_cases hred : (S.filter (IsRedundantIn D S)).Nonempty
      · have hex : ∃ i < N, Q i = true := by
          obtain ⟨j, hj⟩ := hred; exact ⟨j.1, j.2, (hQ_iff j).mpr hj⟩
        obtain ⟨hr_lt, hr_true, hr_min⟩ := firstTrueLt_spec hex
        let r : Fin N := ⟨firstTrueLt N Q, hr_lt⟩
        have hr_mem : r ∈ S.filter (IsRedundantIn D S) := (hQ_iff r).mp hr_true
        have hr_eq : r = (S.filter (IsRedundantIn D S)).min' hred := by
          refine le_antisymm ?_ (Finset.min'_le _ r hr_mem)
          by_contra! hlt
          have hmin_mem := Finset.min'_mem (S.filter (IsRedundantIn D S)) hred
          have hmin_true := (hQ_iff _).mpr hmin_mem
          exact Bool.false_ne_true ((hr_min _ hlt).symm.trans hmin_true)
        have hrS : r ∈ S := (Finset.mem_filter.mp hr_mem).1
        have hstep_eq : fn (k + 1) = (fn k).set r.1 false := by
          change iterUnary step (fun _ ↦ activeInit) ((N, Wm), movesArr) (k + 1) = _
          rw [iterUnary_succ]; dsimp only [step]
          rw [decide_eq_true hr_lt]; rfl
        refine ⟨S.erase r, by simp [hstep_eq, hlen_k], fun j ↦ ?_, ?_, Or.inl ?_⟩
        · rw [hstep_eq, List.getD_eq_getElem _ _ (by simp [hlen_k, j.2]), List.getElem_set]
          by_cases hjr : r.1 = j.1
          · have hj_eq : j = r := Fin.ext hjr.symm; subst hj_eq; simp
          · have hj_ne : j ≠ r := fun h ↦ hjr (congrArg Fin.val h).symm
            rw [ite_eq_right_iff.mpr fun h ↦ absurd h hjr,
              ← List.getD_eq_getElem _ false (by omega : j.1 < (fn k).length), hS_k j,
              Finset.mem_erase]
            simp [hj_ne]
        · rw [← helim_k]; symm
          rw [eliminateRedundant_def]; dsimp only; split_ifs; rw [← hr_eq]
        · have hcard : S.card + k ≤ S_init.card := hprog_k.resolve_right fun h0 ↦ by
            obtain ⟨j, hj⟩ := hred; rw [h0] at hj; exact Finset.notMem_empty j hj
          have hcard_e := Finset.card_erase_lt_of_mem hrS
          omega
      · have h_all_false : ∀ i < N, Q i = false := fun i hi ↦ Bool.eq_false_iff.mpr fun hQi ↦
          hred ⟨⟨i, hi⟩, (hQ_iff ⟨i, hi⟩).mp hQi⟩
        have hr_eq : firstTrueLt N Q = N := firstTrueLt_eq_of_forall_false h_all_false
        have hstep_eq : fn (k + 1) = fn k := by
          change iterUnary step (fun _ ↦ activeInit) ((N, Wm), movesArr) (k + 1) = _
          rw [iterUnary_succ]; dsimp only [step]
          rw [hr_eq, decide_eq_false (lt_irrefl N)]; rfl
        refine ⟨S, hstep_eq ▸ hlen_k, fun j ↦ hstep_eq ▸ hS_k j, helim_k, Or.inr ?_⟩
        exact Finset.not_nonempty_iff_eq_empty.mp hred
  obtain ⟨S, _, hS_N, helim_N, hprog_N⟩ := hinv N le_rfl
  have hred_empty : S.filter (IsRedundantIn D S) = ∅ := by
    rcases hprog_N with hcard | h0
    · have hle : S_init.card ≤ N := by simpa using Finset.card_le_univ S_init
      have hS0 : S.card = 0 := by omega
      rw [Finset.card_eq_zero.mp hS0]; simp
    · exact h0
  have hnot_red : ¬ (S.filter (IsRedundantIn D S)).Nonempty := by
    rw [hred_empty]; exact Finset.not_nonempty_empty
  have helim_id : eliminateRedundant D S = S := by
    rw [eliminateRedundant_def]; dsimp only; split_ifs; rfl
  intro i
  rw [show elimActiveFlags N Wm movesArr activeInit = fn N from rfl, hS_N i, ← helim_N, helim_id]

private lemma visitedCellBool_eq_true_iff {movesArr : List Bool} {Wm N : ℕ}
    {i x : Fin N} {m : ℕ} (hm_read : natArrayRead movesArr Wm i.1 = m) (hm_lt : m < Wm) :
    visitedCellBool movesArr Wm N i.1 x.1 = true ↔ ∃ d ≤ m, advanceState i d = x := by
  rw [visitedCellBool_def, List.any_eq_true]
  simp only [List.mem_range, Bool.and_eq_true, decide_eq_true_eq, hm_read]
  constructor
  · rintro ⟨d, _, hd_le, hmod⟩
    exact ⟨d, hd_le, Fin.ext (by rw [advanceState_val]; exact hmod)⟩
  · rintro ⟨d, hd_le, rfl⟩
    exact ⟨d, lt_of_le_of_lt hd_le hm_lt, hd_le, (advanceState_val i d).symm⟩

private noncomputable def roundaboutSimInit
    (p : ((FinTemporalGraph × List Bool) × List Bool) × ℕ) : List Bool :=
  List.replicate (2 * (p.1.1.1.1 - 1) * (p.2 + 1)) false ++
    List.replicate (2 * (p.1.1.1.1 - 1)) true

private noncomputable def roundaboutSimStep
    (q : ((((FinTemporalGraph × List Bool) × List Bool) × ℕ) × ℕ) × List Bool) : List Bool :=
  let I := q.1.1.1.1.1; let tourBits := q.1.1.1.1.2; let snapsBits := q.1.1.1.2
  let t := q.1.1.2; let s := q.1.2; let st := q.2
  let N := 2 * (I.1 - 1); let Wm := t + 1
  let moves := sliceBool 0 (N * Wm) st
  let active := sliceBool (N * Wm) N st
  let snapIdx := natArrayRead snapsBits (I.2.lifetime + 1) s
  let moves' := (List.range N).flatMap fun i ↦
    let m := natArrayRead moves Wm i
    let cur := (i + m) % N; let nxt := (cur + 1) % N
    let u := natArrayRead tourBits I.1 cur; let v := natArrayRead tourBits I.1 nxt
    natCellEncode Wm (if temporalAdjBool I snapIdx u v then m + 1 else m)
  moves' ++ elimActiveFlags N Wm moves' active

private lemma roundaboutSimStep_apply
    (q : ((((FinTemporalGraph × List Bool) × List Bool) × ℕ) × ℕ) × List Bool) :
    roundaboutSimStep q =
      let I := q.1.1.1.1.1; let tourBits := q.1.1.1.1.2; let snapsBits := q.1.1.1.2
      let t := q.1.1.2; let s := q.1.2; let st := q.2
      let N := 2 * (I.1 - 1); let Wm := t + 1
      let moves := sliceBool 0 (N * Wm) st
      let active := sliceBool (N * Wm) N st
      let snapIdx := natArrayRead snapsBits (I.2.lifetime + 1) s
      let moves' := (List.range N).flatMap fun i ↦
        let m := natArrayRead moves Wm i
        let cur := (i + m) % N; let nxt := (cur + 1) % N
        let u := natArrayRead tourBits I.1 cur; let v := natArrayRead tourBits I.1 nxt
        natCellEncode Wm (if temporalAdjBool I snapIdx u v then m + 1 else m)
      moves' ++ elimActiveFlags N Wm moves' active := rfl

/-- Final state `movesArr ++ activeFlags` produced by `t` steps of roundabout simulation on `I`
with DFS tour `tourBits` and snapshot schedule `snapsBits`. -/
noncomputable def roundaboutSimFinal (I : FinTemporalGraph) (tourBits snapsBits : List Bool)
    (t : ℕ) : List Bool :=
  iterUnary roundaboutSimStep roundaboutSimInit (((I, tourBits), snapsBits), t) t

private lemma roundaboutSimFinal_eq_iter (I : FinTemporalGraph) (tourBits snapsBits : List Bool)
    (t : ℕ) :
    roundaboutSimFinal I tourBits snapsBits t =
      iterUnary roundaboutSimStep roundaboutSimInit (((I, tourBits), snapsBits), t) t := rfl

/-- Unary array of final agent move counts extracted from `roundaboutSimFinal`. -/
noncomputable def roundaboutMovesArr (I : FinTemporalGraph) (tourBits snapsBits : List Bool)
    (t : ℕ) : List Bool :=
  (List.range (2 * (I.1 - 1) * (t + 1))).map
    (fun k ↦ (roundaboutSimFinal I tourBits snapsBits t).getD k false)

theorem roundaboutMovesArr_def (I : FinTemporalGraph) (tourBits snapsBits : List Bool) (t : ℕ) :
    roundaboutMovesArr I tourBits snapsBits t =
      (List.range (2 * (I.1 - 1) * (t + 1))).map
        (fun k ↦ (roundaboutSimFinal I tourBits snapsBits t).getD k false) := by rfl

private lemma roundaboutMovesArr_eq_slice (I : FinTemporalGraph) (tourBits snapsBits : List Bool)
    (t : ℕ) :
    roundaboutMovesArr I tourBits snapsBits t =
      sliceBool 0 (2 * (I.1 - 1) * (t + 1)) (roundaboutSimFinal I tourBits snapsBits t) := by
  simp [roundaboutMovesArr, sliceBool]

@[simp] theorem length_roundaboutMovesArr (I : FinTemporalGraph) (tourBits snapsBits : List Bool)
    (t : ℕ) : (roundaboutMovesArr I tourBits snapsBits t).length = 2 * (I.1 - 1) * (t + 1) := by
  simp [roundaboutMovesArr]

/-- Boolean active-agent mask extracted from `roundaboutSimFinal`. -/
noncomputable def roundaboutActiveFlags (I : FinTemporalGraph) (tourBits snapsBits : List Bool)
    (t : ℕ) : List Bool :=
  (List.range (2 * (I.1 - 1))).map
    (fun k ↦ (roundaboutSimFinal I tourBits snapsBits t).getD (2 * (I.1 - 1) * (t + 1) + k) false)

theorem roundaboutActiveFlags_def (I : FinTemporalGraph) (tourBits snapsBits : List Bool)
    (t : ℕ) :
    roundaboutActiveFlags I tourBits snapsBits t =
      (List.range (2 * (I.1 - 1))).map
        (fun k ↦ (roundaboutSimFinal I tourBits snapsBits t).getD
          (2 * (I.1 - 1) * (t + 1) + k) false) := by rfl

private lemma roundaboutActiveFlags_eq_slice (I : FinTemporalGraph)
    (tourBits snapsBits : List Bool) (t : ℕ) :
    roundaboutActiveFlags I tourBits snapsBits t =
      sliceBool (2 * (I.1 - 1) * (t + 1)) (2 * (I.1 - 1))
        (roundaboutSimFinal I tourBits snapsBits t) := rfl

@[simp] theorem length_roundaboutActiveFlags (I : FinTemporalGraph)
    (tourBits snapsBits : List Bool) (t : ℕ) :
    (roundaboutActiveFlags I tourBits snapsBits t).length = 2 * (I.1 - 1) := by
  simp [roundaboutActiveFlags]

private lemma length_iterUnary_roundaboutSimStep
    (p : ((FinTemporalGraph × List Bool) × List Bool) × ℕ) (k : ℕ) :
    (iterUnary roundaboutSimStep roundaboutSimInit p k).length =
      2 * (p.1.1.1.1 - 1) * (p.2 + 1) + 2 * (p.1.1.1.1 - 1) := by
  cases k with
  | zero => simp [iterUnary_zero, roundaboutSimInit]
  | succ k =>
    rw [iterUnary_succ, roundaboutSimStep_apply]; dsimp only
    rw [List.length_append, length_flatMap_range_of_eq _ _ _ fun _ _ ↦ length_natCellEncode _ _,
      length_elimActiveFlags, length_sliceBool]

private lemma poly_roundaboutSimFinal {α αΓ : Type} {ea : α → List αΓ}
    {fI : α → FinTemporalGraph} {ftour fsnaps : α → List Bool} {ft : α → ℕ}
    (hI : ComputableInPolyTime ea encodeFinTemporalGraph fI)
    (htour : ComputableInPolyTime ea (id : List Bool → List Bool) ftour)
    (hsnaps : ComputableInPolyTime ea (id : List Bool → List Bool) fsnaps)
    (ht : ComputableInPolyTime ea unaryUnit ft) :
    ComputableInPolyTime ea PBool
      (fun a ↦ roundaboutSimFinal (fI a) (ftour a) (fsnaps a) (ft a)) := by
  have : Finite αΓ := finite_of_poly hI
  let enc0 := encodeProdList (encodeProdList (encodeProdList encodeFinTemporalGraph PBool) PBool)
    unaryUnit
  have hI0 : ComputableInPolyTime enc0 encodeFinTemporalGraph (fun p ↦ p.1.1.1) :=
    (pfst.comp pfst).comp pfst
  have htour0 : ComputableInPolyTime enc0 PBool (fun p ↦ p.1.1.2) := (pfst.comp pfst).comp psnd
  have hsnaps0 : ComputableInPolyTime enc0 PBool (fun p ↦ p.1.2) := pfst.comp psnd
  have ht0 : ComputableInPolyTime enc0 unaryUnit (fun p ↦ p.2) := psnd
  have hn0 := (hI0.comp computableInPolyTime_numVerts).of_eq fun p ↦ numVerts_def p.1.1.1
  have hL0 := (hI0.comp computableInPolyTime_lifetime).of_eq fun p ↦ lifetime_def p.1.1.1
  have hN0 := pmul (pconst enc0 unaryUnit 2) (psub hn0 (pconst enc0 unaryUnit 1))
  have hWm0 := psucc ht0; have hNW0 := pmul hN0 hWm0
  have hinit : ComputableInPolyTime enc0 PBool roundaboutSimInit :=
    (papp (prep hNW0 (pconst enc0 encodeBool false))
      (prep hN0 (pconst enc0 encodeBool true))).of_eq fun _ ↦ rfl
  let encS := encodeProdList (encodeProdList enc0 unaryUnit) PBool
  have hpS : ComputableInPolyTime encS enc0 (fun q ↦ q.1.1) := pfst.comp pfst
  have hIS := hpS.comp hI0; have hnS := hpS.comp hn0; have hLS := hpS.comp hL0
  have hNS := hpS.comp hN0; have hWmS := hpS.comp hWm0; have hNWS := hpS.comp hNW0
  have htourS := hpS.comp htour0; have hsnapsS := hpS.comp hsnaps0
  have hsS : ComputableInPolyTime encS unaryUnit (fun q ↦ q.1.2) := pfst.comp psnd
  have hmovesS := poly_sliceBool (pconst encS unaryUnit 0) hNWS psnd
  have hactiveS := poly_sliceBool hNWS hNS psnd
  have hsnapIdxS := computableInPolyTime_natArrayRead_of hsnapsS (psucc hLS) hsS
  have hmoves'S := hNS.build_flatMap_bool <| by
    let pfstI : ComputableInPolyTime (encodeProdList encS unaryUnit) encS Prod.fst := pfst
    let psndI : ComputableInPolyTime (encodeProdList encS unaryUnit) unaryUnit Prod.snd := psnd
    have hmI := computableInPolyTime_natArrayRead_of (pfstI.comp hmovesS) (pfstI.comp hWmS) psndI
    have hcurI := pmod (padd psndI hmI) (pfstI.comp hNS)
    have hnxtI := pmod (psucc hcurI) (pfstI.comp hNS)
    have huI := computableInPolyTime_natArrayRead_of (pfstI.comp htourS) (pfstI.comp hnS) hcurI
    have hvI := computableInPolyTime_natArrayRead_of (pfstI.comp htourS) (pfstI.comp hnS) hnxtI
    have hadjI := computableInPolyTime_temporalAdjBool_of (pfstI.comp hIS) (pfstI.comp hsnapIdxS)
      huI hvI
    exact computableInPolyTime_natCellEncode_of (pfstI.comp hWmS)
      (ComputableInPolyTime.ite hadjI (psucc hmI) hmI)
  have hactive'S := computableInPolyTime_elimActiveFlags_of hNS hWmS hmoves'S hactiveS
  have hstep : ComputableInPolyTime encS PBool roundaboutSimStep :=
    (papp hmoves'S hactive'S).of_eq fun _ ↦ rfl
  let S : Polynomial ℕ :=
    Polynomial.C 2 * Polynomial.X * (Polynomial.X + 1) + Polynomial.C 2 * Polynomial.X
  have hiter := ht0.iterate_unary hinit hstep S fun p _ _ ↦ by
    rw [length_iterUnary_roundaboutSimStep]
    have hn_le : 2 * (p.1.1.1.1 - 1) ≤ 2 * (enc0 p).length := by
      have : p.1.1.1.1 ≤ (enc0 p).length := by simp [enc0, encodeFinTemporalGraph_def]; omega
      exact Nat.mul_le_mul_left 2 ((Nat.sub_le _ _).trans this)
    have ht_le : p.2 ≤ (enc0 p).length := by simp [enc0]
    simp only [S, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_one]
    exact Nat.add_le_add (Nat.mul_le_mul hn_le (Nat.add_le_add_right ht_le 1)) hn_le
  exact ((((hI.prodMk htour).prodMk hsnaps).prodMk ht).comp hiter).of_eq fun a ↦
    (roundaboutSimFinal_eq_iter (fI a) (ftour a) (fsnaps a) (ft a)).symm

/-- Parameterized polynomial-time combinator for `roundaboutMovesArr`. -/
theorem computableInPolyTime_roundaboutMovesArr_of {α αΓ : Type} {ea : α → List αΓ}
    {fI : α → FinTemporalGraph} {ftour fsnaps : α → List Bool} {ft : α → ℕ}
    (hI : ComputableInPolyTime ea encodeFinTemporalGraph fI)
    (htour : ComputableInPolyTime ea (id : List Bool → List Bool) ftour)
    (hsnaps : ComputableInPolyTime ea (id : List Bool → List Bool) fsnaps)
    (ht : ComputableInPolyTime ea unaryUnit ft) :
    ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun a ↦ roundaboutMovesArr (fI a) (ftour a) (fsnaps a) (ft a)) := by
  have : Finite αΓ := finite_of_poly hI
  have hn := (hI.comp computableInPolyTime_numVerts).of_eq fun a ↦ numVerts_def (fI a)
  have hN := pmul (pconst ea unaryUnit 2) (psub hn (pconst ea unaryUnit 1))
  exact (poly_sliceBool (pconst ea unaryUnit 0) (pmul hN (psucc ht))
    (poly_roundaboutSimFinal hI htour hsnaps ht)).of_eq fun a ↦
      (roundaboutMovesArr_eq_slice (fI a) (ftour a) (fsnaps a) (ft a)).symm

/-- Parameterized polynomial-time combinator for `roundaboutActiveFlags`. -/
theorem computableInPolyTime_roundaboutActiveFlags_of {α αΓ : Type} {ea : α → List αΓ}
    {fI : α → FinTemporalGraph} {ftour fsnaps : α → List Bool} {ft : α → ℕ}
    (hI : ComputableInPolyTime ea encodeFinTemporalGraph fI)
    (htour : ComputableInPolyTime ea (id : List Bool → List Bool) ftour)
    (hsnaps : ComputableInPolyTime ea (id : List Bool → List Bool) fsnaps)
    (ht : ComputableInPolyTime ea unaryUnit ft) :
    ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun a ↦ roundaboutActiveFlags (fI a) (ftour a) (fsnaps a) (ft a)) := by
  have : Finite αΓ := finite_of_poly hI
  have hn := (hI.comp computableInPolyTime_numVerts).of_eq fun a ↦ numVerts_def (fI a)
  have hN := pmul (pconst ea unaryUnit 2) (psub hn (pconst ea unaryUnit 1))
  exact (poly_sliceBool (pmul hN (psucc ht)) hN
    (poly_roundaboutSimFinal hI htour hsnaps ht)).of_eq fun a ↦
      (roundaboutActiveFlags_eq_slice (fI a) (ftour a) (fsnaps a) (ft a)).symm

/-- Exact equivalence between the polynomial-time roundabout simulator (`roundaboutMovesArr` and
`roundaboutActiveFlags`) and the abstract roundabout process (`agentMoves` and `activeAgents`). -/
theorem roundaboutSim_spec (I : FinTemporalGraph) (tourBits snapsBits : List Bool) {t : ℕ}
    (_hn : 2 ≤ I.1) {T : SimpleGraph (Fin I.1)} (tour : DFSTour T (2 * (I.1 - 1)))
    (htour : ∀ i : Fin (2 * (I.1 - 1)), (tour.vertex i).1 = natArrayRead tourBits I.1 i.1)
    (τ : Fin t → Fin I.2.lifetime)
    (hsnaps : ∀ s : Fin t, natArrayRead snapsBits (I.2.lifetime + 1) s.1 = (τ s).1) :
    let N := 2 * (I.1 - 1)
    let snap : ℕ → SimpleGraph (Fin I.1) :=
      fun s ↦ if hs : s < t then I.2.snapshot (τ ⟨s, hs⟩) else ⊥
    (∀ i : Fin N,
      natArrayRead (roundaboutMovesArr I tourBits snapsBits t) (t + 1) i.1 =
        agentMoves tour snap i t) ∧
    (∀ i : Fin N,
      (roundaboutActiveFlags I tourBits snapsBits t).getD i.1 false = true ↔
        i ∈ activeAgents tour snap t) ∧
    ((List.range N).filter (fun i ↦
      (roundaboutActiveFlags I tourBits snapsBits t).getD i false)).length =
        (activeAgents tour snap t).card := by
  classical
  let N := 2 * (I.1 - 1); let Wm := t + 1
  let snap : ℕ → SimpleGraph (Fin I.1) :=
    fun s ↦ if hs : s < t then I.2.snapshot (τ ⟨s, hs⟩) else ⊥
  let fn :=
    fun s ↦ iterUnary roundaboutSimStep roundaboutSimInit (((I, tourBits), snapsBits), t) s
  have hinv : ∀ s ≤ t, ∃ moves active : List Bool,
      fn s = moves ++ active ∧ moves.length = N * Wm ∧ active.length = N ∧
      (∀ i : Fin N, natArrayRead moves Wm i.1 = agentMoves tour snap i s) ∧
      (∀ i : Fin N, active.getD i.1 false = true ↔ i ∈ activeAgents tour snap s) := by
    intro s hs; induction s with
    | zero =>
      refine ⟨List.replicate (N * Wm) false, List.replicate N true,
        by simp [fn, iterUnary_zero, roundaboutSimInit, N, Wm], by simp, by simp,
        fun i ↦ by simp, fun i ↦ ?_⟩
      rw [List.getD_eq_getElem _ _ (by simp [i.2])]
      simp [activeAgents_zero]
    | succ s ih =>
      obtain ⟨moves, active, hfn_s, hmlen, halen, hmoves_s, hactive_s⟩ := ih (Nat.le_of_lt hs)
      have hsM : sliceBool 0 (N * Wm) (fn s) = moves := by
        rw [hfn_s]; simpa [hmlen] using sliceBool_mid ([] : List Bool) moves active
      have hsA : sliceBool (N * Wm) N (fn s) = active := by
        rw [hfn_s]; simpa [hmlen, halen] using sliceBool_mid moves active ([] : List Bool)
      let snapIdx := natArrayRead snapsBits (I.2.lifetime + 1) s
      have hsnap_eq : snapIdx = (τ ⟨s, hs⟩).1 := hsnaps ⟨s, hs⟩
      let moves' := (List.range N).flatMap fun i ↦
        let m := natArrayRead moves Wm i
        let cur := (i + m) % N; let nxt := (cur + 1) % N
        let u := natArrayRead tourBits I.1 cur; let v := natArrayRead tourBits I.1 nxt
        natCellEncode Wm (if temporalAdjBool I snapIdx u v then m + 1 else m)
      have hfn_succ : fn (s + 1) = moves' ++ elimActiveFlags N Wm moves' active := by
        change iterUnary roundaboutSimStep roundaboutSimInit (((I, tourBits), snapsBits), t)
          (s + 1) = _
        rw [iterUnary_succ, roundaboutSimStep_apply]; dsimp only
        rw [hsM, hsA]
      have hm'_len : moves'.length = N * Wm :=
        length_flatMap_range_of_eq _ _ _ fun _ _ ↦ length_natCellEncode _ _
      have ha'_len : (elimActiveFlags N Wm moves' active).length = N :=
        (length_elimActiveFlags _ _ _ _).trans halen
      have hmoves' : ∀ i : Fin N, natArrayRead moves' Wm i.1 = agentMoves tour snap i (s + 1) :=
        fun i ↦ by
          dsimp only [moves']
          rw [natArrayRead_flatMap_range_natCellEncode N Wm _ i.2, hmoves_s i]
          have hm_le : agentMoves tour snap i s ≤ s := agentMoves_le tour snap i s
          let q := agentState tour snap i s
          have hcur : (i.1 + agentMoves tour snap i s) % N = q.1 := by
            dsimp only [q]; rw [agentState_def, advanceState_val]
          have hnxt : (q.1 + 1) % N = (nextState q).1 := (nextState_val q).symm
          rw [hcur, hnxt, ← htour q, ← htour (nextState q), hsnap_eq]
          have hsnap_s : snap s = I.2.snapshot (τ ⟨s, hs⟩) := by
            dsimp only [snap]; split_ifs with hlt <;> [rfl; omega]
          have hta : temporalAdjBool I (τ ⟨s, hs⟩).1 (tour.vertex q).1
              (tour.vertex (nextState q)).1 = true ↔
              (snap s).Adj (tour.vertex q) (tour.vertex (nextState q)) := by
            rw [temporalAdjBool_fin I (τ ⟨s, hs⟩) (tour.vertex q) (tour.vertex (nextState q)),
              hsnap_s]
            let _ := Classical.decRel (I.2.snapshot (τ ⟨s, hs⟩)).Adj
            exact decide_eq_true_iff
          rw [agentMoves_succ]
          by_cases hadj : (snap s).Adj (tour.vertex q) (tour.vertex (nextState q))
          · have ht_true := hta.mpr hadj
            simp only [ht_true, ↓reduceIte, hadj, q]
            exact min_eq_left (by omega)
          · have ht_false : temporalAdjBool I (τ ⟨s, hs⟩).1 (tour.vertex q).1
                (tour.vertex (nextState q)).1 = false := Bool.eq_false_iff.mpr (mt hta.mp hadj)
            simp only [ht_false, Bool.false_eq_true, ↓reduceIte, hadj, q]
            exact min_eq_left (by omega)
      have hD' : ∀ i x : Fin N, visitedCellBool moves' Wm N i.1 x.1 = true ↔
          x ∈ visitedStates tour snap i (s + 1) := fun i x ↦ by
        have hm_lt : agentMoves tour snap i (s + 1) < Wm :=
          lt_of_le_of_lt (agentMoves_le tour snap i (s + 1)) (by omega)
        rw [visitedCellBool_eq_true_iff (hmoves' i) hm_lt, mem_visitedStates_iff]
      have hactive' : ∀ i : Fin N,
          (elimActiveFlags N Wm moves' active).getD i.1 false = true ↔
            i ∈ activeAgents tour snap (s + 1) := by
        rw [activeAgents_succ]
        exact elimActiveFlags_eq halen hD' hactive_s
      exact ⟨moves', elimActiveFlags N Wm moves' active, hfn_succ, hm'_len, ha'_len,
        hmoves', hactive'⟩
  obtain ⟨moves, active, hfn_t, hmlen, halen, hmoves_t, hactive_t⟩ := hinv t le_rfl
  have hm_eq : roundaboutMovesArr I tourBits snapsBits t = moves := by
    rw [roundaboutMovesArr_eq_slice, roundaboutSimFinal_eq_iter]
    change sliceBool 0 (N * Wm) (fn t) = moves
    rw [hfn_t]; simpa [hmlen] using sliceBool_mid ([] : List Bool) moves active
  have ha_eq : roundaboutActiveFlags I tourBits snapsBits t = active := by
    rw [roundaboutActiveFlags_eq_slice, roundaboutSimFinal_eq_iter]
    change sliceBool (N * Wm) N (fn t) = active
    rw [hfn_t]; simpa [hmlen, halen] using sliceBool_mid moves active ([] : List Bool)
  refine ⟨fun i ↦ hm_eq ▸ hmoves_t i, fun i ↦ ha_eq ▸ hactive_t i, ?_⟩
  have hcard : ((List.range N).filter (fun i ↦ active.getD i false)).length =
      ((Finset.range N).filter (fun i ↦ active.getD i false = true)).card := by
    rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
    congr 1; ext i; simp
  rw [ha_eq, hcard]
  refine Finset.card_bij (fun i hi ↦ ⟨i, Finset.mem_range.mp (Finset.mem_filter.mp hi).1⟩)
    (fun i hi ↦ (hactive_t ⟨i, Finset.mem_range.mp (Finset.mem_filter.mp hi).1⟩).mp
      (Finset.mem_filter.mp hi).2)
    (fun _ _ _ _ h ↦ congrArg Fin.val h)
    (fun i hi ↦ ⟨i.1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr i.2, (hactive_t i).mpr hi⟩,
      rfl⟩)

/-! ### 3. Multi-Epoch Simulation Wrapper and Tuple Coverage Checker -/

/-- Fixed-width unary array of the `t` roundabout snapshot indices for greedy epoch `j`. -/
noncomputable def epochSnapBits (I : FinTemporalGraph) (treeBits : List Bool)
    (k Δ t j : ℕ) : List Bool :=
  (List.range t).flatMap fun s ↦
    natCellEncode (I.2.lifetime + 1) (greedyEpochSnap I treeBits k Δ t j s)

theorem epochSnapBits_def (I : FinTemporalGraph) (treeBits : List Bool) (k Δ t j : ℕ) :
    epochSnapBits I treeBits k Δ t j =
      (List.range t).flatMap fun s ↦
        natCellEncode (I.2.lifetime + 1) (greedyEpochSnap I treeBits k Δ t j s) := by rfl

@[simp] theorem length_epochSnapBits (I : FinTemporalGraph) (treeBits : List Bool)
    (k Δ t j : ℕ) : (epochSnapBits I treeBits k Δ t j).length = t * (I.2.lifetime + 1) :=
  length_flatMap_range_of_eq _ _ _ fun _ _ ↦ length_natCellEncode _ _

/-- Parameterized polynomial-time combinator for `epochSnapBits`. -/
theorem computableInPolyTime_epochSnapBits_of {α αΓ : Type} {ea : α → List αΓ}
    {fI : α → FinTemporalGraph} {ftree : α → List Bool} {fk fΔ ft fj : α → ℕ}
    (hI : ComputableInPolyTime ea encodeFinTemporalGraph fI)
    (htree : ComputableInPolyTime ea (id : List Bool → List Bool) ftree)
    (hk : ComputableInPolyTime ea unaryUnit fk) (hΔ : ComputableInPolyTime ea unaryUnit fΔ)
    (ht : ComputableInPolyTime ea unaryUnit ft) (hj : ComputableInPolyTime ea unaryUnit fj) :
    ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun a ↦ epochSnapBits (fI a) (ftree a) (fk a) (fΔ a) (ft a) (fj a)) := by
  have : Finite αΓ := finite_of_poly hI
  have hL := (hI.comp computableInPolyTime_lifetime).of_eq fun a ↦ lifetime_def (fI a)
  exact ht.build_flatMap_bool <| computableInPolyTime_natCellEncode_of (psucc (pfst.comp hL))
    (computableInPolyTime_greedyEpochSnap_of (pfst.comp hI) (pfst.comp htree) (pfst.comp hk)
      (pfst.comp hΔ) (pfst.comp ht) (pfst.comp hj) psnd)

/-- Unary array (width `2 * (I.1 - 1)`) of active-agent counts `|S^(j)|` across `j < ρ`. -/
noncomputable def epochActiveCountArr (I : FinTemporalGraph) (treeBits tourBits : List Bool)
    (k Δ t ρ : ℕ) : List Bool :=
  let N := 2 * (I.1 - 1)
  (List.range ρ).flatMap fun j ↦
    let flags := roundaboutActiveFlags I tourBits (epochSnapBits I treeBits k Δ t j) t
    natCellEncode N ((List.range N).filter (fun i ↦ flags.getD i false)).length

theorem epochActiveCountArr_def (I : FinTemporalGraph) (treeBits tourBits : List Bool)
    (k Δ t ρ : ℕ) :
    epochActiveCountArr I treeBits tourBits k Δ t ρ =
      let N := 2 * (I.1 - 1)
      (List.range ρ).flatMap fun j ↦
        let flags := roundaboutActiveFlags I tourBits (epochSnapBits I treeBits k Δ t j) t
        natCellEncode N ((List.range N).filter (fun i ↦ flags.getD i false)).length := by rfl

@[simp] theorem length_epochActiveCountArr (I : FinTemporalGraph) (treeBits tourBits : List Bool)
    (k Δ t ρ : ℕ) :
    (epochActiveCountArr I treeBits tourBits k Δ t ρ).length = ρ * (2 * (I.1 - 1)) :=
  length_flatMap_range_of_eq _ _ _ fun _ _ ↦ length_natCellEncode _ _

/-- Parameterized polynomial-time combinator for `epochActiveCountArr`. -/
theorem computableInPolyTime_epochActiveCountArr_of {α αΓ : Type} {ea : α → List αΓ}
    {fI : α → FinTemporalGraph} {ftree ftour : α → List Bool} {fk fΔ ft fρ : α → ℕ}
    (hI : ComputableInPolyTime ea encodeFinTemporalGraph fI)
    (htree : ComputableInPolyTime ea (id : List Bool → List Bool) ftree)
    (htour : ComputableInPolyTime ea (id : List Bool → List Bool) ftour)
    (hk : ComputableInPolyTime ea unaryUnit fk) (hΔ : ComputableInPolyTime ea unaryUnit fΔ)
    (ht : ComputableInPolyTime ea unaryUnit ft) (hρ : ComputableInPolyTime ea unaryUnit fρ) :
    ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun a ↦ epochActiveCountArr (fI a) (ftree a) (ftour a) (fk a) (fΔ a) (ft a) (fρ a)) := by
  have : Finite αΓ := finite_of_poly hI
  have hn := (hI.comp computableInPolyTime_numVerts).of_eq fun a ↦ numVerts_def (fI a)
  have hN := pmul (pconst ea unaryUnit 2) (psub hn (pconst ea unaryUnit 1))
  have hfl := computableInPolyTime_roundaboutActiveFlags_of (pfst.comp hI) (pfst.comp htour)
    (computableInPolyTime_epochSnapBits_of (pfst.comp hI) (pfst.comp htree) (pfst.comp hk)
      (pfst.comp hΔ) (pfst.comp ht) psnd) (pfst.comp ht)
  have hcnt := (pfst.comp hN).count_lt
    (pgetD ((pfst : ComputableInPolyTime (encodeProdList (encodeProdList ea unaryUnit) unaryUnit)
      (encodeProdList ea unaryUnit) Prod.fst).comp hfl) psnd)
  exact (hρ.build_flatMap_bool <| computableInPolyTime_natCellEncode_of (pfst.comp hN) hcnt).of_eq
    fun _ ↦ rfl

/-- Concatenated Boolean active-agent masks (each length `2 * (I.1 - 1)`) across `j < ρ`. -/
noncomputable def epochActiveFlagsArr (I : FinTemporalGraph) (treeBits tourBits : List Bool)
    (k Δ t ρ : ℕ) : List Bool :=
  (List.range ρ).flatMap fun j ↦
    roundaboutActiveFlags I tourBits (epochSnapBits I treeBits k Δ t j) t

theorem epochActiveFlagsArr_def (I : FinTemporalGraph) (treeBits tourBits : List Bool)
    (k Δ t ρ : ℕ) :
    epochActiveFlagsArr I treeBits tourBits k Δ t ρ =
      (List.range ρ).flatMap fun j ↦
        roundaboutActiveFlags I tourBits (epochSnapBits I treeBits k Δ t j) t := by rfl

@[simp] theorem length_epochActiveFlagsArr (I : FinTemporalGraph) (treeBits tourBits : List Bool)
    (k Δ t ρ : ℕ) :
    (epochActiveFlagsArr I treeBits tourBits k Δ t ρ).length = ρ * (2 * (I.1 - 1)) :=
  length_flatMap_range_of_eq _ _ _ fun _ _ ↦ length_roundaboutActiveFlags _ _ _ _

/-- Parameterized polynomial-time combinator for `epochActiveFlagsArr`. -/
theorem computableInPolyTime_epochActiveFlagsArr_of {α αΓ : Type} {ea : α → List αΓ}
    {fI : α → FinTemporalGraph} {ftree ftour : α → List Bool} {fk fΔ ft fρ : α → ℕ}
    (hI : ComputableInPolyTime ea encodeFinTemporalGraph fI)
    (htree : ComputableInPolyTime ea (id : List Bool → List Bool) ftree)
    (htour : ComputableInPolyTime ea (id : List Bool → List Bool) ftour)
    (hk : ComputableInPolyTime ea unaryUnit fk) (hΔ : ComputableInPolyTime ea unaryUnit fΔ)
    (ht : ComputableInPolyTime ea unaryUnit ft) (hρ : ComputableInPolyTime ea unaryUnit fρ) :
    ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun a ↦ epochActiveFlagsArr (fI a) (ftree a) (ftour a) (fk a) (fΔ a) (ft a) (fρ a)) := by
  have : Finite αΓ := finite_of_poly hI
  exact hρ.build_flatMap_bool <| computableInPolyTime_roundaboutActiveFlags_of (pfst.comp hI)
    (pfst.comp htour) (computableInPolyTime_epochSnapBits_of (pfst.comp hI) (pfst.comp htree)
      (pfst.comp hk) (pfst.comp hΔ) (pfst.comp ht) psnd) (pfst.comp ht)

/-- Concatenated unary move arrays (each length `2 * (I.1 - 1) * (t + 1)`) across `j < ρ`. -/
noncomputable def epochMovesArr (I : FinTemporalGraph) (treeBits tourBits : List Bool)
    (k Δ t ρ : ℕ) : List Bool :=
  (List.range ρ).flatMap fun j ↦
    roundaboutMovesArr I tourBits (epochSnapBits I treeBits k Δ t j) t

theorem epochMovesArr_def (I : FinTemporalGraph) (treeBits tourBits : List Bool)
    (k Δ t ρ : ℕ) :
    epochMovesArr I treeBits tourBits k Δ t ρ =
      (List.range ρ).flatMap fun j ↦
        roundaboutMovesArr I tourBits (epochSnapBits I treeBits k Δ t j) t := by rfl

@[simp] theorem length_epochMovesArr (I : FinTemporalGraph) (treeBits tourBits : List Bool)
    (k Δ t ρ : ℕ) :
    (epochMovesArr I treeBits tourBits k Δ t ρ).length = ρ * (2 * (I.1 - 1) * (t + 1)) :=
  length_flatMap_range_of_eq _ _ _ fun _ _ ↦ length_roundaboutMovesArr _ _ _ _

/-- Parameterized polynomial-time combinator for `epochMovesArr`. -/
theorem computableInPolyTime_epochMovesArr_of {α αΓ : Type} {ea : α → List αΓ}
    {fI : α → FinTemporalGraph} {ftree ftour : α → List Bool} {fk fΔ ft fρ : α → ℕ}
    (hI : ComputableInPolyTime ea encodeFinTemporalGraph fI)
    (htree : ComputableInPolyTime ea (id : List Bool → List Bool) ftree)
    (htour : ComputableInPolyTime ea (id : List Bool → List Bool) ftour)
    (hk : ComputableInPolyTime ea unaryUnit fk) (hΔ : ComputableInPolyTime ea unaryUnit fΔ)
    (ht : ComputableInPolyTime ea unaryUnit ft) (hρ : ComputableInPolyTime ea unaryUnit fρ) :
    ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun a ↦ epochMovesArr (fI a) (ftree a) (ftour a) (fk a) (fΔ a) (ft a) (fρ a)) := by
  have : Finite αΓ := finite_of_poly hI
  exact hρ.build_flatMap_bool <| computableInPolyTime_roundaboutMovesArr_of (pfst.comp hI)
    (pfst.comp htour) (computableInPolyTime_epochSnapBits_of (pfst.comp hI) (pfst.comp htree)
      (pfst.comp hk) (pfst.comp hΔ) (pfst.comp ht) psnd) (pfst.comp ht)

/-- Boolean test checking whether the agent tuple stored in `tupArr` (width `N`) covers every
state `x < N` across the `ρ` epochs whose move arrays are packed in `movesArr`. -/
def tupleCoversAllBool (N ρ t : ℕ) (movesArr tupArr : List Bool) : Bool :=
  (List.range N).all fun x ↦
    (List.range ρ).any fun j ↦
      let block := (List.range (N * (t + 1))).map
        (fun k ↦ movesArr.getD (j * (N * (t + 1)) + k) false)
      visitedCellBool block (t + 1) N (natArrayRead tupArr N j) x

theorem tupleCoversAllBool_def (N ρ t : ℕ) (movesArr tupArr : List Bool) :
    tupleCoversAllBool N ρ t movesArr tupArr =
      (List.range N).all fun x ↦
        (List.range ρ).any fun j ↦
          let block := (List.range (N * (t + 1))).map
            (fun k ↦ movesArr.getD (j * (N * (t + 1)) + k) false)
          visitedCellBool block (t + 1) N (natArrayRead tupArr N j) x := by rfl

/-- Parameterized polynomial-time combinator for `tupleCoversAllBool`. -/
theorem computableInPolyTime_tupleCoversAllBool_of {α αΓ : Type} {ea : α → List αΓ}
    {fN fρ ft : α → ℕ} {fmoves ftup : α → List Bool}
    (hN : ComputableInPolyTime ea unaryUnit fN)
    (hρ : ComputableInPolyTime ea unaryUnit fρ)
    (ht : ComputableInPolyTime ea unaryUnit ft)
    (hmoves : ComputableInPolyTime ea (id : List Bool → List Bool) fmoves)
    (htup : ComputableInPolyTime ea (id : List Bool → List Bool) ftup) :
    ComputableInPolyTime ea encodeBool
      (fun a ↦ tupleCoversAllBool (fN a) (fρ a) (ft a) (fmoves a) (ftup a)) := by
  have : Finite αΓ := finite_of_poly hN
  let pfstX : ComputableInPolyTime (encodeProdList ea unaryUnit) ea Prod.fst := pfst
  let psndX : ComputableInPolyTime (encodeProdList ea unaryUnit) unaryUnit Prod.snd := psnd
  let pfstJ : ComputableInPolyTime (encodeProdList (encodeProdList ea unaryUnit) unaryUnit)
      (encodeProdList ea unaryUnit) Prod.fst := pfst
  let psndJ : ComputableInPolyTime (encodeProdList (encodeProdList ea unaryUnit) unaryUnit)
      unaryUnit Prod.snd := psnd
  have hN_xj := pfstJ.comp (pfstX.comp hN)
  have hWm_xj := psucc (pfstJ.comp (pfstX.comp ht))
  have hNW_xj := pmul hN_xj hWm_xj
  have hsliceJ := poly_sliceBool (pmul psndJ hNW_xj) hNW_xj (pfstJ.comp (pfstX.comp hmoves))
  have hagentJ := computableInPolyTime_natArrayRead_of (pfstJ.comp (pfstX.comp htup)) hN_xj psndJ
  have hvisJ := computableInPolyTime_visitedCellBool_of hsliceJ hWm_xj hN_xj hagentJ
    (pfstJ.comp psndX)
  exact (hN.forall_lt ((pfstX.comp hρ).exists_lt hvisJ)).of_eq fun _ ↦ rfl

/-- Equivalence between `tupleCoversAllBool` and full tour coverage
`⋃ j, visitedStates = univ`. -/
theorem tupleCoversAllBool_eq_true_iff (I : FinTemporalGraph) (treeBits tourBits : List Bool)
    {k Δ t ρ : ℕ} (hn : 2 ≤ I.1) {T : SimpleGraph (Fin I.1)}
    (tour : DFSTour T (2 * (I.1 - 1)))
    (htour : ∀ i : Fin (2 * (I.1 - 1)), (tour.vertex i).1 = natArrayRead tourBits I.1 i.1)
    (E : MultiEpochPartition I.2 Δ t ρ)
    (hE_snap : ∀ (j : Fin ρ) (s : Fin t),
      (E.roundaboutSnaps j s).1 = greedyEpochSnap I treeBits k Δ t j.1 s.1)
    (_ht_lt : t ≤ I.2.lifetime) {tupArr : List Bool} {tup : Fin ρ → Fin (2 * (I.1 - 1))}
    (htup : ∀ j : Fin ρ, natArrayRead tupArr (2 * (I.1 - 1)) j.1 = (tup j).1) :
    tupleCoversAllBool (2 * (I.1 - 1)) ρ t
        (epochMovesArr I treeBits tourBits k Δ t ρ) tupArr = true ↔
      Finset.univ.biUnion (fun j : Fin ρ ↦ epochVisitedStates E tour j (tup j)) =
        Finset.univ := by
  let N := 2 * (I.1 - 1); let Wm := t + 1
  have hslice_epoch : ∀ j : Fin ρ,
      sliceBool (j.1 * (N * Wm)) (N * Wm) (epochMovesArr I treeBits tourBits k Δ t ρ) =
        roundaboutMovesArr I tourBits (epochSnapBits I treeBits k Δ t j.1) t := fun j ↦ by
    refine List.ext_getElem (by simp [N, Wm]) fun r hr₁ hr₂ ↦ ?_
    simp only [length_sliceBool] at hr₁
    rw [← List.getD_eq_getElem _ false (by simp [hr₁]), ← List.getD_eq_getElem _ false hr₂]
    dsimp only [sliceBool]
    rw [List.getD_eq_getElem _ false (by simp [hr₁])]
    simp only [List.getElem_map, List.getElem_range, epochMovesArr_def]
    exact getD_flatMap_range_of_eq ρ (N * Wm)
      (fun j' ↦ roundaboutMovesArr I tourBits (epochSnapBits I treeBits k Δ t j') t)
      (fun j' _ ↦ length_roundaboutMovesArr I tourBits _ t) j.2 hr₁ false
  have hvis_epoch : ∀ (j : Fin ρ) (x : Fin N),
      visitedCellBool
          (sliceBool (j.1 * (N * Wm)) (N * Wm) (epochMovesArr I treeBits tourBits k Δ t ρ))
          Wm N (natArrayRead tupArr N j.1) x.1 = true ↔
        x ∈ epochVisitedStates E tour j (tup j) := fun j x ↦ by
    have hsnaps : ∀ s : Fin t,
        natArrayRead (epochSnapBits I treeBits k Δ t j.1) (I.2.lifetime + 1) s.1 =
          (E.roundaboutSnaps j s).1 := fun s ↦ by
      rw [epochSnapBits_def, natArrayRead_flatMap_range_natCellEncode t (I.2.lifetime + 1) _ s.2,
        hE_snap j s]
      have hlt_L : greedyEpochSnap I treeBits k Δ t j.1 s.1 < I.2.lifetime := by
        rw [← hE_snap]; exact (E.roundaboutSnaps j s).2
      exact min_eq_left (Nat.le_trans (Nat.le_of_lt hlt_L) (Nat.le_succ _))
    obtain ⟨hmoves_j, _, _⟩ := roundaboutSim_spec I tourBits (epochSnapBits I treeBits k Δ t j.1)
      hn tour htour (E.roundaboutSnaps j) hsnaps
    have hm_read : natArrayRead
        (sliceBool (j.1 * (N * Wm)) (N * Wm) (epochMovesArr I treeBits tourBits k Δ t ρ))
        Wm (tup j).1 = agentMoves tour (epochSnap E j) (tup j) t := by
      rw [hslice_epoch j]
      have h_eq := hmoves_j (tup j)
      rwa [show (fun s ↦ if hs : s < t then I.2.snapshot (E.roundaboutSnaps j ⟨s, hs⟩) else ⊥) =
          epochSnap E j from funext fun s ↦ by rw [epochSnap_def]] at h_eq
    have hm_lt : agentMoves tour (epochSnap E j) (tup j) t < Wm :=
      lt_of_le_of_lt (agentMoves_le tour (epochSnap E j) (tup j) t) (by omega)
    have hst_eq : natArrayRead tupArr N j.1 = (tup j).1 := htup j
    rw [hst_eq, visitedCellBool_eq_true_iff hm_read hm_lt, epochVisitedStates_def,
      mem_visitedStates_iff]
  rw [tupleCoversAllBool_def, List.all_eq_true]
  simp only [List.mem_range, List.any_eq_true, Finset.eq_univ_iff_forall, Finset.mem_biUnion,
    Finset.mem_univ, true_and]
  constructor
  · intro hall x
    obtain ⟨j, hjρ, hv⟩ := hall x.1 x.2
    exact ⟨⟨j, hjρ⟩, (hvis_epoch ⟨j, hjρ⟩ x).mp hv⟩
  · intro hcov x hxN
    obtain ⟨j, hjv⟩ := hcov ⟨x, hxN⟩
    exact ⟨j.1, j.2, (hvis_epoch j ⟨x, hxN⟩).mpr hjv⟩

end Papers.arxiv_2605_15833
