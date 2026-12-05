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

public import Papers.arxiv_2605_15833.CoinSampling
public import Papers.arxiv_2605_15833.TupleParamPolyTime

import Mathlib.Tactic.Ring

/-!
# Active-Agent Tuple Decoding, Sampling Hit-Rate, and Mixed-Radix Enumeration

This module formalizes active-agent tuple decoding (`decodeTupleFromFlags`), the `1/24`
near-uniform covering-tuple hit-rate bound for modular Horner coin sampling
(`card_filter_sampleTupleCoords_covering_ge`), and deterministic mixed-radix tuple enumeration
(`mixedRadixCoords`, `exists_idx_lt_pow_coveringTuple`) for Ivan Lahtin and Viktor Zamaraev,
*"Exploration of $k$-edge-deficient temporal graphs in linear time"* (`arXiv:2605.15833v1`),
proved under standard Lean axioms.

## Main declarations

* `decodeTupleFromFlags`, `length_decodeTupleFromFlags`, `natArrayRead_decodeTupleFromFlags`, and
  `computableInPolyTime_decodeTupleFromFlags_of`: polynomial-time decoding from active-agent
  indices to DFS tour states via `nthTrueLt`.
* `natArrayRead_epochActiveCountArr`, `getD_epochActiveFlagsArr_eq_true_iff`, and
  `card_filter_sampleTupleCoords_covering_ge`: bridge from `sampleTupleCoords` and
  `epochActiveCountArr`/`epochActiveFlagsArr` to `coveringTuples`, yielding the `1/24` coin hit
  bound under `isGoodRatioBool k ρ = true`.
* `mixedRadixCoords`, `length_mixedRadixCoords`, `computableInPolyTime_mixedRadixCoords_of`,
  `exists_idx_lt_prod_mixedRadixCoords`, and `exists_idx_lt_pow_coveringTuple`: polynomial-time
  mixed-radix coordinate decoding and existence of a covering-tuple index below `(6 * k) ^ ρ`.

## Source correspondence

* `main.tex`, Section 3.1 (`\label{subsec:efficient-given-tree}`, lines 574–594): randomized and
  deterministic tuple
  sampling/enumeration supporting `\label{th:k-def-exploration-alg}` and
  `\label{cor:k-deficient-always-connected}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_15833

open SimpleGraph Computability Turing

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
    (hf : ∀ i < M, (f i).length = W) {i : ℕ} (hi : i < M) {k : ℕ} (hk : k < W) :
    ((List.range M).flatMap f).getD (i * W + k) false = (f i).getD k false := by
  have hgen : ∀ (L : List ℕ), (∀ x ∈ L, (f x).length = W) → ∀ {i : ℕ} (hi : i < L.length),
      (L.flatMap f).getD (i * W + k) false = (f L[i]).getD k false := by
    intro L; induction L with
    | nil => intro _ i hi; simp at hi
    | cons x xs ih =>
      intro hL i hi
      have hfx := hL x List.mem_cons_self
      cases i with
      | zero => simp [List.getD, List.getElem?_append_left (by omega : k < (f x).length)]
      | succ j =>
        have hge : (f x).length ≤ (j + 1) * W + k := by rw [hfx, Nat.add_one_mul]; omega
        have hsub : (j + 1) * W + k - (f x).length = j * W + k := by
          rw [hfx, Nat.add_one_mul]; omega
        simp only [List.flatMap_cons, List.getD, List.getElem?_append_right hge, hsub,
          List.getElem_cons_succ]
        exact ih (fun y hy ↦ hL y (List.mem_cons_of_mem x hy)) (by simpa using hi)
  exact (hgen (List.range M) (fun x hx ↦ hf x (List.mem_range.mp hx)) (by simpa using hi)).trans
    (by simp)

/-! ### 1. Active-Agent Tuple Decoding (`decodeTupleFromFlags`) -/

/-- Decode a `ρ`-element coordinate vector `coords` (unary cells of width `N`) against concatenated
epoch active-agent masks `flagsArr` into a `ρ`-element DFS-state tuple array (width `N`). -/
def decodeTupleFromFlags (N ρ : ℕ) (flagsArr coords : List Bool) : List Bool :=
  (List.range ρ).flatMap fun j ↦
    natCellEncode N
      (nthTrueLt N (fun i ↦ flagsArr.getD (j * N + i) false) (natArrayRead coords N j))

theorem decodeTupleFromFlags_def (N ρ : ℕ) (flagsArr coords : List Bool) :
    decodeTupleFromFlags N ρ flagsArr coords =
      (List.range ρ).flatMap fun j ↦
        natCellEncode N
          (nthTrueLt N (fun i ↦ flagsArr.getD (j * N + i) false) (natArrayRead coords N j)) := by
  rfl

@[simp] theorem length_decodeTupleFromFlags (N ρ : ℕ) (flagsArr coords : List Bool) :
    (decodeTupleFromFlags N ρ flagsArr coords).length = ρ * N :=
  length_flatMap_range_of_eq _ _ _ fun _ _ ↦ length_natCellEncode _ _

/-- Reading entry `j < ρ` from `decodeTupleFromFlags` yields the `coords[j]`-th active state. -/
@[simp] theorem natArrayRead_decodeTupleFromFlags {N ρ : ℕ} (flagsArr coords : List Bool)
    {j : ℕ} (hj : j < ρ) :
    natArrayRead (decodeTupleFromFlags N ρ flagsArr coords) N j =
      nthTrueLt N (fun i ↦ flagsArr.getD (j * N + i) false) (natArrayRead coords N j) := by
  rw [decodeTupleFromFlags_def, natArrayRead_flatMap_range_natCellEncode ρ N _ hj, nthTrueLt_def]
  exact min_eq_left (firstTrueLt_le N _)

/-- Parameterized polynomial-time combinator for `decodeTupleFromFlags`. -/
theorem computableInPolyTime_decodeTupleFromFlags_of {α αΓ : Type} {ea : α → List αΓ}
    {fN fρ : α → ℕ} {fflags fcoords : α → List Bool}
    (hN : ComputableInPolyTime ea unaryUnit fN)
    (hρ : ComputableInPolyTime ea unaryUnit fρ)
    (hflags : ComputableInPolyTime ea (id : List Bool → List Bool) fflags)
    (hcoords : ComputableInPolyTime ea (id : List Bool → List Bool) fcoords) :
    ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun a ↦ decodeTupleFromFlags (fN a) (fρ a) (fflags a) (fcoords a)) := by
  have : Finite αΓ := finite_of_poly hN
  let encJ := encodeProdList ea unaryUnit
  have pfstJ : ComputableInPolyTime encJ ea Prod.fst := pfst
  have psndJ : ComputableInPolyTime encJ unaryUnit Prod.snd := psnd
  let encI := encodeProdList encJ unaryUnit
  have pfstI : ComputableInPolyTime encI encJ Prod.fst := pfst
  have psndI : ComputableInPolyTime encI unaryUnit Prod.snd := psnd
  have hN_j := pfstJ.comp hN
  have hP := pgetD ((pfstI.comp pfstJ).comp hflags)
    (padd (pmul (pfstI.comp psndJ) (pfstI.comp hN_j)) psndI)
  have hidx := computableInPolyTime_natArrayRead_of (pfstJ.comp hcoords) hN_j psndJ
  have hnth := computableInPolyTime_nthTrueLt_of
    (fP := fun q i ↦ (fflags q.1).getD (q.2 * fN q.1 + i) false)
    hN_j (hP.of_eq fun _ ↦ rfl) hidx
  exact (hρ.build_flatMap_bool (computableInPolyTime_natCellEncode_of hN_j hnth)).of_eq fun _ ↦
    rfl

/-! ### 2. Active-Count Bridge and Near-Uniform Covering-Tuple Sampling Hit Rate -/

private lemma natArrayRead_epochSnapBits (I : FinTemporalGraph) (treeBits : List Bool)
    {Δ t ρ k : ℕ} (E : MultiEpochPartition I.2 Δ t ρ)
    (hE_snap : ∀ (j : Fin ρ) (s : Fin t),
      (E.roundaboutSnaps j s).1 = greedyEpochSnap I treeBits k Δ t j.1 s.1)
    (j : Fin ρ) (s : Fin t) :
    natArrayRead (epochSnapBits I treeBits k Δ t j.1) (I.2.lifetime + 1) s.1 =
      (E.roundaboutSnaps j s).1 := by
  rw [epochSnapBits_def, natArrayRead_flatMap_range_natCellEncode t (I.2.lifetime + 1) _ s.2,
    hE_snap j s]
  have hlt : greedyEpochSnap I treeBits k Δ t j.1 s.1 < I.2.lifetime := by
    rw [← hE_snap]; exact (E.roundaboutSnaps j s).2
  exact min_eq_left (Nat.le_trans (Nat.le_of_lt hlt) (Nat.le_succ _))

/-- Reading entry `j` of `epochActiveCountArr` gives `(epochActiveSet E tour j).card`. -/
theorem natArrayRead_epochActiveCountArr (I : FinTemporalGraph) (treeBits tourBits : List Bool)
    {k Δ t ρ : ℕ} (hn : 2 ≤ I.1) {T : SimpleGraph (Fin I.1)}
    (tour : DFSTour T (2 * (I.1 - 1)))
    (htour : ∀ i : Fin (2 * (I.1 - 1)), (tour.vertex i).1 = natArrayRead tourBits I.1 i.1)
    (E : MultiEpochPartition I.2 Δ t ρ)
    (hE_snap : ∀ (j : Fin ρ) (s : Fin t),
      (E.roundaboutSnaps j s).1 = greedyEpochSnap I treeBits k Δ t j.1 s.1)
    (j : Fin ρ) :
    natArrayRead (epochActiveCountArr I treeBits tourBits k Δ t ρ) (2 * (I.1 - 1)) j.1 =
      (epochActiveSet E tour j).card := by
  let N := 2 * (I.1 - 1)
  rw [epochActiveCountArr_def, natArrayRead_flatMap_range_natCellEncode ρ N _ j.2]
  obtain ⟨_, _, hcard⟩ := roundaboutSim_spec I tourBits (epochSnapBits I treeBits k Δ t j.1) hn
    tour htour (E.roundaboutSnaps j) (natArrayRead_epochSnapBits I treeBits E hE_snap j)
  have hcard' : ((List.range N).filter fun i ↦
      (roundaboutActiveFlags I tourBits (epochSnapBits I treeBits k Δ t j.1) t).getD i false).length
        = (epochActiveSet E tour j).card := by
    rw [hcard, epochActiveSet_def]
    congr 1; apply congrFun (congrArg (activeAgents tour) _); ext s
    rw [epochSnap_def]
  rw [hcard']
  exact min_eq_left (le_trans (Finset.card_le_univ _) (by simp [N]))

/-- Bit `(j, i)` of `epochActiveFlagsArr` is `true` iff `i ∈ epochActiveSet E tour j`. -/
theorem getD_epochActiveFlagsArr_eq_true_iff (I : FinTemporalGraph) (treeBits tourBits : List Bool)
    {k Δ t ρ : ℕ} (hn : 2 ≤ I.1) {T : SimpleGraph (Fin I.1)}
    (tour : DFSTour T (2 * (I.1 - 1)))
    (htour : ∀ i : Fin (2 * (I.1 - 1)), (tour.vertex i).1 = natArrayRead tourBits I.1 i.1)
    (E : MultiEpochPartition I.2 Δ t ρ)
    (hE_snap : ∀ (j : Fin ρ) (s : Fin t),
      (E.roundaboutSnaps j s).1 = greedyEpochSnap I treeBits k Δ t j.1 s.1)
    (j : Fin ρ) (i : Fin (2 * (I.1 - 1))) :
    (epochActiveFlagsArr I treeBits tourBits k Δ t ρ).getD
        (j.1 * (2 * (I.1 - 1)) + i.1) false = true ↔
      i ∈ epochActiveSet E tour j := by
  let N := 2 * (I.1 - 1)
  have hget : (epochActiveFlagsArr I treeBits tourBits k Δ t ρ).getD (j.1 * N + i.1) false =
      (roundaboutActiveFlags I tourBits (epochSnapBits I treeBits k Δ t j.1) t).getD i.1 false := by
    rw [epochActiveFlagsArr_def]
    exact getD_flatMap_range_of_eq ρ N _ (fun _ _ ↦ length_roundaboutActiveFlags _ _ _ _) j.2 i.2
  rw [hget]
  obtain ⟨_, hact, _⟩ := roundaboutSim_spec I tourBits (epochSnapBits I treeBits k Δ t j.1) hn
    tour htour (E.roundaboutSnaps j) (natArrayRead_epochSnapBits I treeBits E hE_snap j)
  rw [hact i, epochActiveSet_def]
  have hsnap : (fun s ↦ if hs : s < t then I.2.snapshot (E.roundaboutSnaps j ⟨s, hs⟩) else ⊥) =
      epochSnap E j := funext fun s ↦ by rw [epochSnap_def]
  rw [hsnap]

private lemma filter_range_epochActiveFlagsArr_length (I : FinTemporalGraph)
    (treeBits tourBits : List Bool) {k Δ t ρ : ℕ} (hn : 2 ≤ I.1) {T : SimpleGraph (Fin I.1)}
    (tour : DFSTour T (2 * (I.1 - 1)))
    (htour : ∀ i : Fin (2 * (I.1 - 1)), (tour.vertex i).1 = natArrayRead tourBits I.1 i.1)
    (E : MultiEpochPartition I.2 Δ t ρ)
    (hE_snap : ∀ (j : Fin ρ) (s : Fin t),
      (E.roundaboutSnaps j s).1 = greedyEpochSnap I treeBits k Δ t j.1 s.1)
    (j : Fin ρ) :
    ((List.range (2 * (I.1 - 1))).filter
      (fun i ↦ (epochActiveFlagsArr I treeBits tourBits k Δ t ρ).getD
        (j.1 * (2 * (I.1 - 1)) + i) false)).length =
      (epochActiveSet E tour j).card := by
  let N := 2 * (I.1 - 1)
  have hcongr : ∀ i ∈ List.range N,
      (epochActiveFlagsArr I treeBits tourBits k Δ t ρ).getD (j.1 * N + i) false =
        (roundaboutActiveFlags I tourBits (epochSnapBits I treeBits k Δ t j.1) t).getD i false :=
    fun i hi ↦ by
      rw [epochActiveFlagsArr_def]
      exact getD_flatMap_range_of_eq ρ N _
        (fun _ _ ↦ length_roundaboutActiveFlags _ _ _ _) j.2 (List.mem_range.mp hi)
  rw [List.filter_congr hcongr]
  obtain ⟨_, _, hcard⟩ := roundaboutSim_spec I tourBits (epochSnapBits I treeBits k Δ t j.1) hn
    tour htour (E.roundaboutSnaps j) (natArrayRead_epochSnapBits I treeBits E hE_snap j)
  rw [hcard, epochActiveSet_def]
  congr 1; apply congrFun (congrArg (activeAgents tour) _); ext s
  rw [epochSnap_def]

/-- Under `isGoodRatioBool k ρ = true`, sampling `ρ * (ρ + N + 2)` fair coins via
`sampleTupleCoords` followed by `decodeTupleFromFlags` yields a covering tuple with probability
at least `1 / 24`. -/
theorem card_filter_sampleTupleCoords_covering_ge
    (I : FinTemporalGraph) (treeBits tourBits : List Bool) {k Δ t ρ : ℕ}
    (hn : 2 ≤ I.1) (hk : 0 < k) (hρ : 0 < ρ) (ht : t = roundaboutSteps (2 * (I.1 - 1)) k)
    (hratio : isGoodRatioBool k ρ = true)
    {T : SimpleGraph (Fin I.1)} (tour : DFSTour T (2 * (I.1 - 1)))
    (htour : ∀ i : Fin (2 * (I.1 - 1)), (tour.vertex i).1 = natArrayRead tourBits I.1 i.1)
    (E : MultiEpochPartition I.2 Δ t ρ)
    (hE_snap : ∀ (j : Fin ρ) (s : Fin t),
      (E.roundaboutSnaps j s).1 = greedyEpochSnap I treeBits k Δ t j.1 s.1)
    (hdef : ∀ (j : Fin ρ) (s : Fin t),
      IsKEdgeDeficientSnapshot k T (I.2.snapshot (E.roundaboutSnaps j s))) :
    let N := 2 * (I.1 - 1)
    let B := ρ + N + 2
    let countsArr := epochActiveCountArr I treeBits tourBits k Δ t ρ
    let flagsArr := epochActiveFlagsArr I treeBits tourBits k Δ t ρ
    let movesArr := epochMovesArr I treeBits tourBits k Δ t ρ
    2 ^ (ρ * B) ≤ 24 * (Finset.univ.filter fun f : Fin (ρ * B) → Bool ↦
      let coords := sampleTupleCoords ρ B N countsArr (List.ofFn f)
      let tupArr := decodeTupleFromFlags N ρ flagsArr coords
      ((List.range ρ).all (fun j ↦ decide (natArrayRead tupArr N j < N))) &&
        tupleCoversAllBool N ρ t movesArr tupArr).card := by
  classical
  let N := 2 * (I.1 - 1); let B := ρ + N + 2
  let countsArr := epochActiveCountArr I treeBits tourBits k Δ t ρ
  let flagsArr := epochActiveFlagsArr I treeBits tourBits k Δ t ρ
  let movesArr := epochMovesArr I treeBits tourBits k Δ t ρ
  have hN_pos : 0 < N := by dsimp [N]; omega
  let P (j : Fin ρ) (i : ℕ) : Bool := flagsArr.getD (j.1 * N + i) false
  let s : Fin ρ → ℕ := fun j ↦ (epochActiveSet E tour j).card
  have hs_pos : ∀ j : Fin ρ, 0 < s j := fun j ↦
    Finset.card_pos.mpr (epochActiveSet_nonempty E tour j)
  have hs_le : ∀ j : Fin ρ, s j ≤ N := fun j ↦
    le_trans (Finset.card_le_univ _) (by simp [N])
  have hs_read : ∀ j : Fin ρ, natArrayRead countsArr N j.1 = s j := fun j ↦
    natArrayRead_epochActiveCountArr I treeBits tourBits hn tour htour E hE_snap j
  have hcnt : ∀ j : Fin ρ, ((List.range N).filter (P j)).length = s j := fun j ↦
    filter_range_epochActiveFlagsArr_length I treeBits tourBits hn tour htour E hE_snap j
  let decodeFin (c : Fin ρ → ℕ) (j : Fin ρ) : Fin N :=
    ⟨(nthTrueLt N (P j) (c j)) % N, Nat.mod_lt _ hN_pos⟩
  let good : Finset (Fin ρ → ℕ) :=
    (Fintype.piFinset fun j : Fin ρ ↦ Finset.range (s j)).filter
      (fun c ↦ decodeFin c ∈ coveringTuples E tour)
  have hgood_lt : ∀ c ∈ good, ∀ j : Fin ρ, c j < s j := fun c hc j ↦
    Finset.mem_range.mp (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hc).1 j)
  have hgood_card : good.card = (coveringTuples E tour).card := by
    refine Finset.card_bij (fun c _ ↦ decodeFin c) (fun c hc ↦ (Finset.mem_filter.mp hc).2)
      (fun c₁ hc₁ c₂ hc₂ heq ↦ funext fun j ↦ ?_) (fun tup htup ↦ ?_)
    · have h1 := hgood_lt c₁ hc₁ j; have h2 := hgood_lt c₂ hc₂ j
      have hn1 := (nthTrueLt_spec (hcnt j ▸ h1)).1
      have hn2 := (nthTrueLt_spec (hcnt j ▸ h2)).1
      have hv := congrArg (fun g : Fin ρ → Fin N ↦ (g j).1) heq
      dsimp only [decodeFin] at hv
      rw [Nat.mod_eq_of_lt hn1, Nat.mod_eq_of_lt hn2] at hv
      exact nthTrueLt_injOn N (P j) (hcnt j ▸ h1) (hcnt j ▸ h2) hv
    · have htup_all := ((mem_coveringTuples_iff E tour tup).mp htup).1
      have hex : ∀ j : Fin ρ, ∃ idx < s j, nthTrueLt N (P j) idx = (tup j).1 := fun j ↦ by
        have hPj := (getD_epochActiveFlagsArr_eq_true_iff I treeBits tourBits hn tour htour E
          hE_snap j (tup j)).mpr ((mem_allActiveTuples_iff E tour tup).mp htup_all j)
        have hsurj := nthTrueLt_surj (M := N) (P := P j) (tup j) hPj
        rwa [hcnt j] at hsurj
      choose c hc_lt hc_eq using hex
      have hdec : decodeFin c = tup := funext fun j ↦ Fin.ext <| by
        dsimp only [decodeFin]; rw [hc_eq j]; exact Nat.mod_eq_of_lt (tup j).2
      exact ⟨c, Finset.mem_filter.mpr
        ⟨Fintype.mem_piFinset.mpr fun j ↦ Finset.mem_range.mpr (hc_lt j), hdec ▸ htup⟩, hdec⟩
  have hcard12 : (∏ j : Fin ρ, s j) ≤ 12 * good.card := by
    rw [hgood_card, ← card_allActiveTuples E tour]
    exact card_coveringTuples_ge_one_twelfth_of_goodRatio E tour hk hρ ht hratio hdef
  have hsample := card_sampleTupleCoords_mem_ge_one_twentyFourth hρ hs_pos hs_le hs_read
    (two_mul_le_two_pow_add ρ N) hgood_lt hcard12
  refine hsample.trans (Nat.mul_le_mul_left 24 (Finset.card_le_card fun f hf ↦ ?_))
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
  let c : Fin ρ → ℕ := fun j ↦ natArrayRead (sampleTupleCoords ρ B N countsArr (List.ofFn f)) N j.1
  let coords := sampleTupleCoords ρ B N countsArr (List.ofFn f)
  let tupArr := decodeTupleFromFlags N ρ flagsArr coords
  have hc_lt : ∀ j : Fin ρ, c j < s j := hgood_lt c hf
  have hnth_lt : ∀ j : Fin ρ, nthTrueLt N (P j) (c j) < N := fun j ↦
    (nthTrueLt_spec (hcnt j ▸ hc_lt j)).1
  have htup_read : ∀ j : Fin ρ, natArrayRead tupArr N j.1 = (decodeFin c j).1 := fun j ↦ by
    dsimp only [tupArr, decodeFin]
    rw [natArrayRead_decodeTupleFromFlags flagsArr coords j.2]
    exact (Nat.mod_eq_of_lt (hnth_lt j)).symm
  have hall_lt : (List.range ρ).all (fun j ↦ decide (natArrayRead tupArr N j < N)) = true := by
    rw [List.all_eq_true]; intro j hj
    rw [decide_eq_true_eq, htup_read ⟨j, List.mem_range.mp hj⟩]
    exact (decodeFin c ⟨j, List.mem_range.mp hj⟩).2
  have hdec_cov := (mem_coveringTuples_iff E tour (decodeFin c)).mp (Finset.mem_filter.mp hf).2
  have ht_le : t ≤ I.2.lifetime := by
    have hinj := (E.roundaboutSnaps_strictMono ⟨0, hρ⟩).injective
    simpa using Fintype.card_le_of_injective _ hinj
  have hcov_univ := biUnion_epochVisitedStates_eq_univ_of_isIntervalCoveringTuple E tour hρ
    hdec_cov.1 hdec_cov.2
  have hcov_bool := (tupleCoversAllBool_eq_true_iff I treeBits tourBits hn tour htour E hE_snap
    ht_le htup_read).mpr hcov_univ
  exact Bool.and_eq_true_iff.mpr ⟨hall_lt, hcov_bool⟩

/-! ### 3. Deterministic Mixed-Radix Tuple Enumeration (`mixedRadixCoords`) -/

private abbrev MRInput : Type := ((ℕ × ℕ) × List Bool) × ℕ

private def mrInit (p : MRInput) : List Bool :=
  natCellEncode (p.2 + 1) p.2 ++ List.replicate (p.1.1.1 * p.1.1.2) false

private def mrStep (q : (MRInput × ℕ) × List Bool) : List Bool :=
  let p := q.1.1; let j := q.1.2; let st := q.2
  let ρ := p.1.1.1; let W := p.1.1.2; let sizesBits := p.1.2; let idx := p.2
  let rem := natArrayRead (sliceBool 0 (idx + 1) st) (idx + 1) 0
  let coords := sliceBool (idx + 1) (ρ * W) st
  let sj := natArrayRead sizesBits W j
  natCellEncode (idx + 1) (rem / sj) ++ natArrayWrite coords ρ W j (rem % sj)

/-- Mixed-radix coordinate decoder returning a `ρ`-cell unary array of width `W` encoding the
`idx`-th tuple in `∏ j < ρ, [0, sizes[j])`. -/
def mixedRadixCoords (ρ W : ℕ) (sizesBits : List Bool) (idx : ℕ) : List Bool :=
  sliceBool (idx + 1) (ρ * W) (iterUnary mrStep mrInit (((ρ, W), sizesBits), idx) ρ)

private lemma mixedRadixCoords_def (ρ W : ℕ) (sizesBits : List Bool) (idx : ℕ) :
    mixedRadixCoords ρ W sizesBits idx =
      sliceBool (idx + 1) (ρ * W) (iterUnary mrStep mrInit (((ρ, W), sizesBits), idx) ρ) := by
  rfl

/-- `mixedRadixCoords ρ W sizesBits idx` always has length `ρ * W`. -/
@[simp] theorem length_mixedRadixCoords (ρ W : ℕ) (sizesBits : List Bool) (idx : ℕ) :
    (mixedRadixCoords ρ W sizesBits idx).length = ρ * W := by simp [mixedRadixCoords]

private lemma length_iterUnary_mrStep (p : MRInput) (m : ℕ) :
    (iterUnary mrStep mrInit p m).length = (p.2 + 1) + p.1.1.1 * p.1.1.2 := by
  cases m with
  | zero => simp [iterUnary_zero, mrInit]
  | succ m => rw [iterUnary_succ]; simp [mrStep]

/-- Parameterized polynomial-time combinator for `mixedRadixCoords`. -/
theorem computableInPolyTime_mixedRadixCoords_of {α αΓ : Type} {ea : α → List αΓ}
    {fρ fW fidx : α → ℕ} {fsizes : α → List Bool}
    (hρ : ComputableInPolyTime ea unaryUnit fρ)
    (hW : ComputableInPolyTime ea unaryUnit fW)
    (hsizes : ComputableInPolyTime ea (id : List Bool → List Bool) fsizes)
    (hidx : ComputableInPolyTime ea unaryUnit fidx) :
    ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun a ↦ mixedRadixCoords (fρ a) (fW a) (fsizes a) (fidx a)) := by
  have : Finite αΓ := finite_of_poly hρ
  let enc0 := encodeProdList (encodeProdList (encodeProdList unaryUnit unaryUnit) PBool) unaryUnit
  have hρ0 : ComputableInPolyTime enc0 unaryUnit (fun p ↦ p.1.1.1) := (pfst.comp pfst).comp pfst
  have hW0 : ComputableInPolyTime enc0 unaryUnit (fun p ↦ p.1.1.2) := (pfst.comp pfst).comp psnd
  have hsz0 : ComputableInPolyTime enc0 PBool (fun p ↦ p.1.2) := pfst.comp psnd
  have hidx0 : ComputableInPolyTime enc0 unaryUnit (fun p ↦ p.2) := psnd
  have hidx1 := psucc hidx0; have hρW0 := pmul hρ0 hW0
  have hinit : ComputableInPolyTime enc0 PBool mrInit :=
    (papp (computableInPolyTime_natCellEncode_of hidx1 hidx0)
      (prep hρW0 (pconst enc0 encodeBool false))).of_eq fun _ ↦ rfl
  let encS := encodeProdList (encodeProdList enc0 unaryUnit) PBool
  have hpS : ComputableInPolyTime encS enc0 (fun q ↦ q.1.1) := pfst.comp pfst
  have hjS : ComputableInPolyTime encS unaryUnit (fun q ↦ q.1.2) := pfst.comp psnd
  have hρS := hpS.comp hρ0; have hWS := hpS.comp hW0; have hszS := hpS.comp hsz0
  have hidx1S := hpS.comp hidx1; have hρWS := hpS.comp hρW0
  have hrem := computableInPolyTime_natArrayRead_of
    (poly_sliceBool (pconst encS unaryUnit 0) hidx1S psnd) hidx1S (pconst encS unaryUnit 0)
  have hcoords := poly_sliceBool hidx1S hρWS psnd
  have hsj := computableInPolyTime_natArrayRead_of hszS hWS hjS
  have hstep : ComputableInPolyTime encS PBool mrStep :=
    (papp (computableInPolyTime_natCellEncode_of hidx1S (pdiv hrem hsj))
      (computableInPolyTime_natArrayWrite_of hcoords hρS hWS hjS (pmod hrem hsj))).of_eq
      fun _ ↦ rfl
  let S : Polynomial ℕ := Polynomial.X + 1 + Polynomial.X * Polynomial.X
  have hbase := hρ0.iterate_unary hinit hstep S fun p _ _ ↦ by
    rw [length_iterUnary_mrStep]
    have hρ_le : p.1.1.1 ≤ (enc0 p).length := by simp [enc0]; omega
    have hW_le : p.1.1.2 ≤ (enc0 p).length := by simp [enc0]; omega
    have hidx_le : p.2 ≤ (enc0 p).length := by simp [enc0]
    simp only [S, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_one]
    exact Nat.add_le_add (Nat.add_le_add_right hidx_le 1) (Nat.mul_le_mul hρ_le hW_le)
  exact poly_sliceBool (psucc hidx) (pmul hρ hW)
    ((((hρ.prodMk hW).prodMk hsizes).prodMk hidx).comp hbase)

private lemma natArrayRead_mixedRadixCoords {ρ W : ℕ} {sizesBits : List Bool} {s : Fin ρ → ℕ}
    (hs_pos : ∀ j : Fin ρ, 0 < s j) (hs_le : ∀ j : Fin ρ, s j ≤ W)
    (hs_read : ∀ j : Fin ρ, natArrayRead sizesBits W j.1 = s j) (idx : ℕ) (j : Fin ρ) :
    let sExt : ℕ → ℕ := fun i ↦ if h : i < ρ then s ⟨i, h⟩ else 1
    let P : ℕ → ℕ := fun m ↦ ∏ i ∈ Finset.range m, sExt i
    natArrayRead (mixedRadixCoords ρ W sizesBits idx) W j.1 = (idx / P j.1) % s j := by
  let sExt : ℕ → ℕ := fun i ↦ if h : i < ρ then s ⟨i, h⟩ else 1
  let P : ℕ → ℕ := fun m ↦ ∏ i ∈ Finset.range m, sExt i
  have hsExt_pos : ∀ i, 0 < sExt i := fun i ↦ by
    dsimp [sExt]; split_ifs with h
    · exact hs_pos ⟨i, h⟩
    · exact Nat.one_pos
  have hP_pos : ∀ m, 0 < P m := fun m ↦ Finset.prod_pos fun i _ ↦ hsExt_pos i
  let inp : MRInput := (((ρ, W), sizesBits), idx)
  have hinv : ∀ m ≤ ρ, ∃ coords : List Bool,
      iterUnary mrStep mrInit inp m = natCellEncode (idx + 1) (idx / P m) ++ coords ∧
      coords.length = ρ * W ∧
      ∀ k : Fin ρ, natArrayRead coords W k.1 = if k.1 < m then (idx / P k.1) % s k else 0 := by
    intro m hm; induction m with
    | zero =>
      refine ⟨List.replicate (ρ * W) false, ?_, by simp, fun k ↦ by simp⟩
      simp [iterUnary_zero, mrInit, inp, P]
    | succ m ih =>
      obtain ⟨coords, hfn_m, hlen_m, hread_m⟩ := ih (Nat.le_of_lt hm)
      have hdiv_le : idx / P m ≤ idx := Nat.div_le_self _ _
      have hs0 : sliceBool 0 (idx + 1) (natCellEncode (idx + 1) (idx / P m) ++ coords) =
          natCellEncode (idx + 1) (idx / P m) := by
        simpa using sliceBool_mid ([] : List Bool) (natCellEncode (idx + 1) (idx / P m)) coords
      have hs1 : sliceBool (idx + 1) (ρ * W) (natCellEncode (idx + 1) (idx / P m) ++ coords) =
          coords := by
        simpa [hlen_m] using sliceBool_mid (natCellEncode (idx + 1) (idx / P m)) coords []
      have hrem : natArrayRead (sliceBool 0 (idx + 1) (iterUnary mrStep mrInit inp m))
          (idx + 1) 0 = idx / P m := by
        rw [hfn_m, hs0, natArrayRead_natCellEncode_zero]; exact min_eq_left (by omega)
      have hcoords : sliceBool (idx + 1) (ρ * W) (iterUnary mrStep mrInit inp m) = coords := by
        rw [hfn_m, hs1]
      let mf : Fin ρ := ⟨m, hm⟩
      have hsj : natArrayRead sizesBits W m = s mf := hs_read mf
      have hmlt : m < ρ := hm
      have hP_succ : P (m + 1) = P m * s mf := by
        dsimp only [P]; rw [Finset.prod_range_succ]; simp [sExt, hmlt, mf]
      have hdiv_eq : (idx / P m) / s mf = idx / P (m + 1) := by
        rw [hP_succ, Nat.div_div_eq_div_mul]
      have hmod_le : (idx / P m) % s mf ≤ W :=
        le_trans (Nat.le_of_lt (Nat.mod_lt _ (hs_pos mf))) (hs_le mf)
      refine ⟨natArrayWrite coords ρ W m ((idx / P m) % s mf), ?_, by simp, fun k ↦ ?_⟩
      · rw [iterUnary_succ]; dsimp only [mrStep]; rw [hrem, hcoords, hsj, hdiv_eq]
      · rw [natArrayRead_natArrayWrite coords ρ W m _ k.1 k.2]
        by_cases hkm : k.1 = m
        · subst hkm; simp [min_eq_left hmod_le, mf]
        · have hlt_iff : k.1 < m + 1 ↔ k.1 < m := by omega
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hkm)]
          simp only [hlt_iff, hread_m k]
  obtain ⟨coords, hfn_ρ, hlen_ρ, hread_ρ⟩ := hinv ρ le_rfl
  rw [mixedRadixCoords_def, hfn_ρ]
  have hs1 : sliceBool (idx + 1) (ρ * W) (natCellEncode (idx + 1) (idx / P ρ) ++ coords) =
      coords := by
    simpa [hlen_ρ] using sliceBool_mid (natCellEncode (idx + 1) (idx / P ρ)) coords []
  rw [hs1, hread_ρ j]
  simp only [j.2, ↓reduceIte]; rfl

/-- Mixed-radix coordinate surjection: every bounded coordinate tuple `c : Fin ρ → ℕ` with
`∀ j, c j < s j` is realized by `mixedRadixCoords` at a unique index `idx < ∏ j, s j`. -/
theorem exists_idx_lt_prod_mixedRadixCoords {ρ W : ℕ} {sizesBits : List Bool} {s : Fin ρ → ℕ}
    (hs_pos : ∀ j : Fin ρ, 0 < s j) (hs_le : ∀ j : Fin ρ, s j ≤ W)
    (hs_read : ∀ j : Fin ρ, natArrayRead sizesBits W j.1 = s j)
    {c : Fin ρ → ℕ} (hc : ∀ j : Fin ρ, c j < s j) :
    ∃ idx < ∏ j : Fin ρ, s j,
      ∀ j : Fin ρ, natArrayRead (mixedRadixCoords ρ W sizesBits idx) W j.1 = c j := by
  let sExt : ℕ → ℕ := fun i ↦ if h : i < ρ then s ⟨i, h⟩ else 1
  let P : ℕ → ℕ := fun m ↦ ∏ i ∈ Finset.range m, sExt i
  let cExt : ℕ → ℕ := fun i ↦ if h : i < ρ then c ⟨i, h⟩ else 0
  let idxOf : ℕ → ℕ := fun m ↦ ∑ j ∈ Finset.range m, cExt j * P j
  have hsExt_pos : ∀ i, 0 < sExt i := fun i ↦ by
    dsimp [sExt]; split_ifs with h
    · exact hs_pos ⟨i, h⟩
    · exact Nat.one_pos
  have hP_pos : ∀ m, 0 < P m := fun m ↦ Finset.prod_pos fun i _ ↦ hsExt_pos i
  have hcExt_lt : ∀ i, cExt i < sExt i := fun i ↦ by
    dsimp [cExt, sExt]; split_ifs with h
    · exact hc ⟨i, h⟩
    · exact Nat.one_pos
  have hP_dvd : ∀ j m, j + 1 ≤ m → P j * sExt j ∣ P m := fun j m hjm ↦ by
    dsimp only [P]; rw [← Finset.prod_range_succ]
    exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.range_mono hjm)
  have hind : ∀ m, idxOf m < P m ∧ ∀ j < m, (idxOf m / P j) % sExt j = cExt j := fun m ↦ by
    induction m with
    | zero => exact ⟨by simp [idxOf, P], fun j hj ↦ (Nat.not_lt_zero j hj).elim⟩
    | succ m ih =>
      rcases ih with ⟨hlt_m, hmod_m⟩
      have hidx_succ : idxOf (m + 1) = idxOf m + cExt m * P m := Finset.sum_range_succ _ m
      have hP_succ : P (m + 1) = sExt m * P m := by
        dsimp only [P]; rw [Finset.prod_range_succ, mul_comm]
      have hlt_succ : idxOf (m + 1) < P (m + 1) := by
        rw [hidx_succ, hP_succ]
        have h1 : idxOf m + cExt m * P m < (cExt m + 1) * P m := by rw [Nat.add_one_mul]; omega
        exact h1.trans_le (Nat.mul_le_mul_right (P m) (hcExt_lt m))
      refine ⟨hlt_succ, fun j hj ↦ ?_⟩
      by_cases hjm : j = m
      · subst hjm
        rw [hidx_succ, Nat.mul_comm (cExt j) (P j), Nat.add_mul_div_left _ _ (hP_pos j),
          Nat.div_eq_of_lt hlt_m, Nat.zero_add, Nat.mod_eq_of_lt (hcExt_lt j)]
      · have hj_lt : j < m := by omega
        obtain ⟨Q, hQ⟩ := hP_dvd j m hj_lt
        rw [hidx_succ, hQ, Nat.mul_assoc, Nat.mul_left_comm (cExt m) (P j),
          Nat.add_mul_div_left _ _ (hP_pos j), Nat.mul_comm (sExt j) Q,
          ← Nat.mul_assoc (cExt m) Q (sExt j), Nat.add_mul_mod_self_right]
        exact hmod_m j hj_lt
  obtain ⟨hlt_ρ, hmod_ρ⟩ := hind ρ
  have hP_eq : P ρ = ∏ j : Fin ρ, s j := by
    dsimp only [P]; rw [← Fin.prod_univ_eq_prod_range (f := sExt)]
    exact Finset.prod_congr rfl fun j _ ↦ by simp [sExt]
  refine ⟨idxOf ρ, hP_eq ▸ hlt_ρ, fun j ↦ ?_⟩
  rw [natArrayRead_mixedRadixCoords hs_pos hs_le hs_read (idxOf ρ) j]
  simpa [cExt, sExt, j.2] using hmod_ρ j.1 j.2

/-- Deterministic mixed-radix enumeration finds a covering tuple within the first `(6 * k) ^ ρ`
indices whenever `ρ` satisfies `isGoodRatioBool k ρ = true`. -/
theorem exists_idx_lt_pow_coveringTuple
    (I : FinTemporalGraph) (treeBits tourBits : List Bool) {k Δ t ρ : ℕ}
    (hn : 2 ≤ I.1) (hk : 0 < k) (hρ : 0 < ρ) (ht : t = roundaboutSteps (2 * (I.1 - 1)) k)
    (hratio : isGoodRatioBool k ρ = true)
    {T : SimpleGraph (Fin I.1)} (tour : DFSTour T (2 * (I.1 - 1)))
    (htour : ∀ i : Fin (2 * (I.1 - 1)), (tour.vertex i).1 = natArrayRead tourBits I.1 i.1)
    (E : MultiEpochPartition I.2 Δ t ρ)
    (hE_snap : ∀ (j : Fin ρ) (s : Fin t),
      (E.roundaboutSnaps j s).1 = greedyEpochSnap I treeBits k Δ t j.1 s.1)
    (hdef : ∀ (j : Fin ρ) (s : Fin t),
      IsKEdgeDeficientSnapshot k T (I.2.snapshot (E.roundaboutSnaps j s))) :
    let N := 2 * (I.1 - 1)
    let countsArr := epochActiveCountArr I treeBits tourBits k Δ t ρ
    let flagsArr := epochActiveFlagsArr I treeBits tourBits k Δ t ρ
    let movesArr := epochMovesArr I treeBits tourBits k Δ t ρ
    ∃ idx < (6 * k) ^ ρ,
      let coords := mixedRadixCoords ρ N countsArr idx
      let tupArr := decodeTupleFromFlags N ρ flagsArr coords
      ((List.range ρ).all fun j ↦ decide (natArrayRead tupArr N j < N)) &&
        tupleCoversAllBool N ρ t movesArr tupArr = true := by
  classical
  let N := 2 * (I.1 - 1)
  let countsArr := epochActiveCountArr I treeBits tourBits k Δ t ρ
  let flagsArr := epochActiveFlagsArr I treeBits tourBits k Δ t ρ
  let movesArr := epochMovesArr I treeBits tourBits k Δ t ρ
  have hN_pos : 0 < N := by dsimp [N]; omega
  let P (j : Fin ρ) (i : ℕ) : Bool := flagsArr.getD (j.1 * N + i) false
  let s : Fin ρ → ℕ := fun j ↦ (epochActiveSet E tour j).card
  have hs_pos : ∀ j : Fin ρ, 0 < s j := fun j ↦
    Finset.card_pos.mpr (epochActiveSet_nonempty E tour j)
  have hs_le : ∀ j : Fin ρ, s j ≤ N := fun j ↦
    le_trans (Finset.card_le_univ _) (by simp [N])
  have hs_le6k : ∀ j : Fin ρ, s j ≤ 6 * k := fun j ↦
    card_epochActiveSet_le_six_mul E tour hk ht (hdef j)
  have hs_read : ∀ j : Fin ρ, natArrayRead countsArr N j.1 = s j := fun j ↦
    natArrayRead_epochActiveCountArr I treeBits tourBits hn tour htour E hE_snap j
  have hcnt : ∀ j : Fin ρ, ((List.range N).filter (P j)).length = s j := fun j ↦
    filter_range_epochActiveFlagsArr_length I treeBits tourBits hn tour htour E hE_snap j
  have hcov12 := card_coveringTuples_ge_one_twelfth_of_goodRatio E tour hk hρ ht hratio hdef
  have hall_pos : 0 < (allActiveTuples E tour).card := by
    rw [card_allActiveTuples]
    exact Finset.prod_pos fun j _ ↦ hs_pos j
  have hcov_pos : 0 < (coveringTuples E tour).card := by omega
  obtain ⟨tup, htup_mem⟩ := Finset.card_pos.mp hcov_pos
  have htup_all := ((mem_coveringTuples_iff E tour tup).mp htup_mem).1
  have hex : ∀ j : Fin ρ, ∃ c < s j, nthTrueLt N (P j) c = (tup j).1 := fun j ↦ by
    have hPj := (getD_epochActiveFlagsArr_eq_true_iff I treeBits tourBits hn tour htour E
      hE_snap j (tup j)).mpr ((mem_allActiveTuples_iff E tour tup).mp htup_all j)
    have hsurj := nthTrueLt_surj (M := N) (P := P j) (tup j) hPj
    rwa [hcnt j] at hsurj
  choose c hc_lt hc_eq using hex
  obtain ⟨idx, hidx_lt, hidx_eq⟩ := exists_idx_lt_prod_mixedRadixCoords hs_pos hs_le hs_read hc_lt
  have hprod_le : (∏ j : Fin ρ, s j) ≤ (6 * k) ^ ρ := by
    calc (∏ j : Fin ρ, s j)
      _ ≤ ∏ _j : Fin ρ, (6 * k) := Finset.prod_le_prod fun j _ ↦ hs_le6k j
      _ = (6 * k) ^ ρ := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  refine ⟨idx, lt_of_lt_of_le hidx_lt hprod_le, ?_⟩
  let coords := mixedRadixCoords ρ N countsArr idx
  let tupArr := decodeTupleFromFlags N ρ flagsArr coords
  have htup_read : ∀ j : Fin ρ, natArrayRead tupArr N j.1 = (tup j).1 := fun j ↦ by
    dsimp only [tupArr, coords]
    rw [natArrayRead_decodeTupleFromFlags flagsArr _ j.2, hidx_eq j, hc_eq j]
  have hall_lt : (List.range ρ).all (fun j ↦ decide (natArrayRead tupArr N j < N)) = true := by
    rw [List.all_eq_true]; intro j hj
    rw [decide_eq_true_eq, htup_read ⟨j, List.mem_range.mp hj⟩]
    exact (tup ⟨j, List.mem_range.mp hj⟩).2
  have hdec_cov := (mem_coveringTuples_iff E tour tup).mp htup_mem
  have ht_le : t ≤ I.2.lifetime := by
    have hinj := (E.roundaboutSnaps_strictMono ⟨0, hρ⟩).injective
    simpa using Fintype.card_le_of_injective _ hinj
  have hcov_univ := biUnion_epochVisitedStates_eq_univ_of_isIntervalCoveringTuple E tour hρ
    hdec_cov.1 hdec_cov.2
  have hcov_bool := (tupleCoversAllBool_eq_true_iff I treeBits tourBits hn tour htour E hE_snap
    ht_le htup_read).mpr hcov_univ
  exact Bool.and_eq_true_iff.mpr ⟨hall_lt, hcov_bool⟩

end Papers.arxiv_2605_15833
