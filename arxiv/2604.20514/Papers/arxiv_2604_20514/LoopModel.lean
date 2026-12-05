module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas Klippel, "Macroscopic loops in the
   random loop model on sparse random graphs", arXiv:2604.20514,
   https://arxiv.org/abs/2604.20514. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.Topology.Instances.AddCircle.Real
public import TauCeti.Combinatorics.Enumerative.PerfectMatching

/-!
# Random loop model on finite simple graphs

Core combinatorial definitions and API for the random loop model of Andreas Klippel
(`arXiv:2604.20514`): marked point configurations on `G × S^1` with crosses and bars, the induced
loop partition via perfect matchings of half-strands, slice sets, vertex supports, local
orientation indicators (`I_+`, `I_-`, `I_≠`, `I_same`), integrated insertion volumes (`J_+`, `J_-`),
macroscopic-loop event `A_η`, small-set sparsity `(A1)`, and model constants.

## Main declarations

- `Papers.arxiv_2604_20514.LoopMark`: cross (`×`) or bar (`|`) mark type.
- `Papers.arxiv_2604_20514.GraphEdge`: edge carrier with decidable equality and finiteness.
- `Papers.arxiv_2604_20514.TimedConfig`: finite distinct-time loop configuration on `G × S^1`.
- `Papers.arxiv_2604_20514.loopCount`, `Papers.arxiv_2604_20514.Loop`: loops and loop count.
- `Papers.arxiv_2604_20514.indPlus`, `Papers.arxiv_2604_20514.indMinus`,
  `Papers.arxiv_2604_20514.indNeq`, `Papers.arxiv_2604_20514.indSame`: local indicators.
- `Papers.arxiv_2604_20514.JPlus`, `Papers.arxiv_2604_20514.JMinus`: insertion volumes.
- `Papers.arxiv_2604_20514.smallSetSparsity`, `Papers.arxiv_2604_20514.cCoeff`,
  `Papers.arxiv_2604_20514.capC`, `Papers.arxiv_2604_20514.pointwiseTime`: model constants.

## Source correspondence

- `main.tex`: Section 2.1 (`141–197`), Section 2.3
  (`613–625`, `750–751`), and Section 3.1 (`839–884`, `1193–1205`).
-/

open MeasureTheory Set TauCeti

namespace Papers.arxiv_2604_20514

public section

/-- Mark type on an edge of the graph: a cross (`×`) preserves vertical orientation upon
jumping, whereas a bar (`|`) reverses vertical orientation. -/
inductive LoopMark : Type
  | cross
  | bar
  deriving DecidableEq, Repr

instance instFintypeLoopMark : Fintype LoopMark :=
  Fintype.ofEquiv Bool
    { toFun := fun b ↦ if b then .cross else .bar
      invFun := fun m ↦ match m with | .cross => true | .bar => false
      left_inv := fun b ↦ by cases b <;> rfl
      right_inv := fun m ↦ by cases m <;> rfl }

instance instMeasurableSpaceLoopMark : MeasurableSpace LoopMark := ⊤

instance instMeasurableSingletonClassLoopMark : MeasurableSingletonClass LoopMark :=
  ⟨fun _ ↦ trivial⟩

/-- Weight assigned to a mark type under parameter `u ∈ [0, 1]`: `u` for a cross and
`1 - u` for a bar. -/
def markWeight (u : ℝ) : LoopMark → ℝ
  | .cross => u
  | .bar => 1 - u

lemma markWeight_def (u : ℝ) :
    markWeight u = fun m ↦ match m with | .cross => u | .bar => 1 - u := (rfl)

@[simp]
lemma markWeight_cross (u : ℝ) : markWeight u .cross = u := (rfl)

@[simp]
lemma markWeight_bar (u : ℝ) : markWeight u .bar = 1 - u := (rfl)

lemma markWeight_nonneg {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (m : LoopMark) :
    0 ≤ markWeight u m := by
  cases m <;> simp <;> linarith

/-- An edge of a simple graph `G`, bundled as a subtype structure with a finite discrete
measurable space so product measures avoid orphan global instances on `Sym2`. -/
@[ext]
structure GraphEdge {V : Type*} (G : SimpleGraph V) : Type _ where
  /-- The underlying unordered vertex pair. -/
  val : Sym2 V
  /-- Proof that the pair is an edge of `G`. -/
  mem : val ∈ G.edgeSet

instance instDecidableEqGraphEdge {V : Type*} [DecidableEq V] (G : SimpleGraph V) :
    DecidableEq (GraphEdge G) := fun a b ↦
  if h : a.val = b.val then isTrue (GraphEdge.ext h)
  else isFalse (fun hab ↦ h (congrArg GraphEdge.val hab))

noncomputable instance instFintypeGraphEdge {V : Type*} [Fintype V]
    (G : SimpleGraph V) : Fintype (GraphEdge G) := by
  classical
  exact Fintype.ofEquiv G.edgeFinset
    { toFun := fun e ↦ ⟨e.1, (G.mem_edgeFinset).1 e.2⟩
      invFun := fun e ↦ ⟨e.1, (G.mem_edgeFinset).2 e.2⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }

instance instMeasurableSpaceGraphEdge {V : Type*} (G : SimpleGraph V) :
    MeasurableSpace (GraphEdge G) := ⊤

instance instMeasurableSingletonClassGraphEdge {V : Type*} (G : SimpleGraph V) :
    MeasurableSingletonClass (GraphEdge G) := ⟨fun _ ↦ trivial⟩

lemma card_graphEdge {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    Fintype.card (GraphEdge G) = G.edgeFinset.card := by
  classical
  have h : GraphEdge G ≃ G.edgeFinset :=
    { toFun := fun e ↦ ⟨e.1, (G.mem_edgeFinset).2 e.2⟩
      invFun := fun e ↦ ⟨e.1, (G.mem_edgeFinset).1 e.2⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  rw [Fintype.card_congr h, Fintype.card_coe]

/-- Swap endpoints of an unordered pair `e : Sym2 V`; vertices outside `e` are fixed. -/
noncomputable def edgeFlip {V : Type*} (e : Sym2 V) (v : V) : V := by
  classical exact if h : v ∈ e then h.other else v

lemma edgeFlip_def {V : Type*} (e : Sym2 V) :
    edgeFlip e = fun v ↦ by classical exact if h : v ∈ e then h.other else v := (rfl)

@[simp]
lemma edgeFlip_of_not_mem {V : Type*} {e : Sym2 V} {v : V} (hv : v ∉ e) :
    edgeFlip e v = v := by
  classical exact dite_eq_right_iff.mpr fun h ↦ absurd h hv

lemma edgeFlip_of_mem {V : Type*} {e : Sym2 V} {v : V} (hv : v ∈ e) :
    edgeFlip e v = hv.other := by
  classical
  rw [edgeFlip_def]
  dsimp only
  split_ifs
  rfl

@[simp]
lemma edgeFlip_mem_iff {V : Type*} (e : Sym2 V) (v : V) :
    edgeFlip e v ∈ e ↔ v ∈ e := by
  by_cases hv : v ∈ e
  · simp [edgeFlip_of_mem hv, hv, Sym2.other_mem]
  · simp [hv]

@[simp]
lemma edgeFlip_edgeFlip {V : Type*} (e : Sym2 V) (v : V) :
    edgeFlip e (edgeFlip e v) = v := by
  by_cases hv : v ∈ e
  · have hmem : hv.other ∈ e := Sym2.other_mem hv
    rw [edgeFlip_of_mem hv, edgeFlip_of_mem hmem]
    have h1 : s(v, hv.other) = e := Sym2.other_spec hv
    have h2 : s(hv.other, hmem.other) = e := Sym2.other_spec hmem
    have heq : s(hv.other, hmem.other) = s(hv.other, v) :=
      calc s(hv.other, hmem.other) = e := h2
      _ = s(v, hv.other) := h1.symm
      _ = s(hv.other, v) := Sym2.eq_swap
    rcases Sym2.eq_iff.1 heq with ⟨_, h⟩ | ⟨h1', h2'⟩
    · exact h
    · exact h2'.trans h1'
  · simp [hv]

lemma edgeFlip_involutive {V : Type*} (e : Sym2 V) :
    Function.Involutive (edgeFlip e) :=
  edgeFlip_edgeFlip e

lemma edgeFlip_ne_of_mem {V : Type*} {G : SimpleGraph V}
    {e : Sym2 V} (he : e ∈ G.edgeSet) {v : V} (hv : v ∈ e) :
    edgeFlip e v ≠ v := by
  rw [edgeFlip_of_mem hv]
  exact G.edge_other_ne he hv

/-- Number of edges of `G` with both endpoints in `S`, denoted `e_G(S)` in the paper. -/
def inducedEdgeCount {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Finset V) : ℕ :=
  (G.edgeFinset.filter fun e ↦ ∀ v ∈ e, v ∈ S).card

lemma inducedEdgeCount_def {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Finset V) :
    inducedEdgeCount G S = (G.edgeFinset.filter fun e ↦ ∀ v ∈ e, v ∈ S).card := (rfl)

lemma inducedEdgeCount_eq_sum_ite {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Finset V) :
    inducedEdgeCount G S = ∑ e ∈ G.edgeFinset, if ∀ v ∈ e, v ∈ S then 1 else 0 := by
  rw [inducedEdgeCount_def, Finset.card_filter]

lemma inducedEdgeCount_le_card_edges {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    inducedEdgeCount G S ≤ G.edgeFinset.card := by
  rw [inducedEdgeCount_def]
  exact Finset.card_filter_le _ _

@[simp]
lemma inducedEdgeCount_univ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    inducedEdgeCount G Finset.univ = G.edgeFinset.card := by
  simp [inducedEdgeCount_def]

@[simp]
lemma inducedEdgeCount_empty {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    inducedEdgeCount G ∅ = 0 := by
  classical
  rw [inducedEdgeCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro e _ h
  induction e using Sym2.ind with
  | _ u w => exact Finset.notMem_empty u (h u (Sym2.mem_mk_left u w))

lemma inducedEdgeCount_singleton {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (x : V) :
    inducedEdgeCount G {x} = 0 := by
  classical
  rw [inducedEdgeCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro e he h
  have he' : e ∈ G.edgeSet := (G.mem_edgeFinset).1 he
  induction e using Sym2.ind with
  | _ u w =>
    have huv : u ≠ w := G.ne_of_adj ((G.mem_edgeSet).1 he')
    have hu : u = x := Finset.mem_singleton.1 (h u (Sym2.mem_mk_left u w))
    have hw : w = x := Finset.mem_singleton.1 (h w (Sym2.mem_mk_right u w))
    exact huv (hu.trans hw.symm)

/-- Canonical `[0, 1)` real coordinate on the unit circle `S^1 = ℝ / ℤ`. -/
noncomputable def unitCoord (s : UnitAddCircle) : ℝ :=
  (AddCircle.equivIco (1 : ℝ) 0 s : ℝ)

lemma unitCoord_def (s : UnitAddCircle) :
    unitCoord s = (AddCircle.equivIco (1 : ℝ) 0 s : ℝ) := (rfl)

lemma unitCoord_nonneg (s : UnitAddCircle) : 0 ≤ unitCoord s := by
  rw [unitCoord_def]; exact (AddCircle.equivIco (1 : ℝ) 0 s).2.1

lemma unitCoord_lt_one (s : UnitAddCircle) : unitCoord s < 1 := by
  rw [unitCoord_def]
  simpa using (AddCircle.equivIco (1 : ℝ) 0 s).2.2

@[simp]
lemma unitCoord_zero : unitCoord 0 = 0 := by
  rw [unitCoord_def]
  have h : (0 : ℝ) ∈ Ico (0 : ℝ) (0 + 1) := by norm_num
  have h0 := AddCircle.equivIco_coe_eq (p := (1 : ℝ)) (a := (0 : ℝ)) h
  simpa using congrArg Subtype.val h0

lemma unitCoord_injective : Function.Injective unitCoord := by
  intro a b hab
  apply (AddCircle.equivIco (1 : ℝ) 0).injective
  exact Subtype.ext (by simpa [unitCoord_def] using hab)

lemma measurable_unitCoord : Measurable unitCoord := by
  have h : unitCoord = fun s : UnitAddCircle ↦
      ((AddCircle.measurableEquivIco (1 : ℝ) 0 s : Ico (0 : ℝ) (0 + 1)) : ℝ) := by
    ext s; rfl
  rw [h]
  exact measurable_subtype_coe.comp (AddCircle.measurableEquivIco 1 0).measurable

/-- A marked site on the cylinder `G × S^1`: an edge, a circle time, and a mark type. -/
abbrev MarkPoint {V : Type*} (G : SimpleGraph V) : Type _ :=
  GraphEdge G × UnitAddCircle × LoopMark

/-- Finite configuration of marks on `G × S^1` with at most one mark at any circle time `s`. -/
@[ext]
structure TimedConfig {V : Type*} (G : SimpleGraph V) : Type _ where
  /-- The finite set `T(ω) ⊂ S^1` of irregular mark times. -/
  times : Finset UnitAddCircle
  /-- The mark (edge and type) present at time `s`, if any. -/
  mark : UnitAddCircle → Option (GraphEdge G × LoopMark)
  /-- `times` is the exact support of `mark`. -/
  mem_times_iff : ∀ s, s ∈ times ↔ (mark s).isSome

namespace TimedConfig

/-- The empty configuration with no marks. -/
def empty {V : Type*} (G : SimpleGraph V) : TimedConfig G where
  times := ∅
  mark := fun _ ↦ none
  mem_times_iff := fun _ ↦ by simp

@[simp]
lemma times_empty {V : Type*} (G : SimpleGraph V) : (empty G).times = ∅ := (rfl)

@[simp]
lemma mark_empty {V : Type*} (G : SimpleGraph V) (s : UnitAddCircle) :
    (empty G).mark s = none := (rfl)

/-- Insert a mark `(e, m)` at a time `s` into `ω` (overwriting `s` if already present). -/
noncomputable def insertMark {V : Type*} (G : SimpleGraph V) (ω : TimedConfig G)
    (e : GraphEdge G) (s : UnitAddCircle) (m : LoopMark) : TimedConfig G := by
  classical
  exact
    { times := insert s ω.times
      mark := fun t ↦ if t = s then some (e, m) else ω.mark t
      mem_times_iff := fun t ↦ by
        by_cases ht : t = s
        · subst ht; simp
        · simp [ht, ω.mem_times_iff] }

@[simp]
lemma times_insertMark {V : Type*} (G : SimpleGraph V) (ω : TimedConfig G)
    (e : GraphEdge G) (s : UnitAddCircle) (m : LoopMark) :
    (ω.insertMark G e s m).times = insert s ω.times := (rfl)

@[simp]
lemma mark_insertMark_self {V : Type*} (G : SimpleGraph V) (ω : TimedConfig G)
    (e : GraphEdge G) (s : UnitAddCircle) (m : LoopMark) :
    (ω.insertMark G e s m).mark s = some (e, m) := by
  classical
  change (if s = s then some (e, m) else ω.mark s) = some (e, m)
  simp

@[simp]
lemma mark_insertMark_of_ne {V : Type*} (G : SimpleGraph V) (ω : TimedConfig G)
    (e : GraphEdge G) {s t : UnitAddCircle} (m : LoopMark) (hts : t ≠ s) :
    (ω.insertMark G e s m).mark t = ω.mark t := by
  classical
  change (if t = s then some (e, m) else ω.mark t) = ω.mark t
  simp [hts]

/-- Underlying finite set of marked points in `MarkPoint G`. -/
noncomputable def toFinset {V : Type*} {G : SimpleGraph V} (ω : TimedConfig G) :
    Finset (MarkPoint G) := by
  classical
  exact ω.times.attach.image fun s ↦
    match h : ω.mark s.1 with
    | some em => (em.1, s.1, em.2)
    | none => False.elim (by
        have hs : (ω.mark s.1).isSome := (ω.mem_times_iff s.1).1 s.2
        simp [h] at hs)

lemma toFinset_def {V : Type*} {G : SimpleGraph V} (ω : TimedConfig G) :
    ω.toFinset = by
      classical
      exact ω.times.attach.image fun s ↦
        match h : ω.mark s.1 with
        | some em => (em.1, s.1, em.2)
        | none => False.elim (by
            have hs : (ω.mark s.1).isSome := (ω.mem_times_iff s.1).1 s.2
            simp [h] at hs) := (rfl)

/-- Counting measure on `MarkPoint G` associated to a finite timed configuration `ω`. -/
noncomputable def toMeasure {V : Type*} {G : SimpleGraph V} (ω : TimedConfig G) :
    Measure (MarkPoint G) :=
  ∑ z ∈ ω.toFinset, Measure.dirac z

lemma toMeasure_def {V : Type*} {G : SimpleGraph V} (ω : TimedConfig G) :
    ω.toMeasure = ∑ z ∈ ω.toFinset, Measure.dirac z := (rfl)

end TimedConfig

/-- Half-strands for a cut-set of `m` time intervals: `(v, i, true)` is the top of interval `i`
at vertex `v` (carrying upward orientation `+1`), and `(v, i, false)` is the bottom of interval
`i` (carrying downward orientation `-1`). -/
abbrev HalfStrand (V : Type*) (m : ℕ) : Type _ := V × Fin m × Bool

/-- Vertical strand matching pairing bottom `(v, i, false)` and top `(v, i, true)` within each
cut interval `i`. -/
def vertMatch {V : Type*} (m : ℕ) : Equiv.Perm (HalfStrand V m) where
  toFun p := (p.1, p.2.1, !p.2.2)
  invFun p := (p.1, p.2.1, !p.2.2)
  left_inv p := by rcases p with ⟨v, i, b⟩; simp
  right_inv p := by rcases p with ⟨v, i, b⟩; simp

@[simp]
lemma vertMatch_apply {V : Type*} (m : ℕ) (v : V) (i : Fin m) (b : Bool) :
    vertMatch m (v, i, b) = (v, i, !b) := (rfl)

lemma isPerfectMatching_vertMatch {V : Type*} (m : ℕ) :
    IsPerfectMatching (vertMatch (V := V) m) := by
  rw [isPerfectMatching_iff]
  refine ⟨fun p ↦ ?_, fun p hp ↦ ?_⟩
  · rcases p with ⟨v, i, b⟩; simp
  · rcases p with ⟨v, i, b⟩
    have hb : (!b) = b := congrArg (fun x ↦ x.2.2) hp
    cases b <;> simp at hb

/-- Ordered sequence of times in a finite set `S ⊂ S^1` under `unitCoord`. -/
noncomputable def sortedTimeList (S : Finset UnitAddCircle) : List UnitAddCircle := by
  classical
  exact ((S.image (AddCircle.equivIco (1 : ℝ) 0)).sort (· ≤ ·)).map
    (AddCircle.equivIco (1 : ℝ) 0).symm

lemma sortedTimeList_def (S : Finset UnitAddCircle) :
    sortedTimeList S = by
      classical
      exact ((S.image (AddCircle.equivIco (1 : ℝ) 0)).sort (· ≤ ·)).map
        (AddCircle.equivIco (1 : ℝ) 0).symm := (rfl)

lemma sortedTimeList_length (S : Finset UnitAddCircle) :
    (sortedTimeList S).length = S.card := by
  classical
  simp only [sortedTimeList, List.length_map, Finset.length_sort]
  exact Finset.card_image_of_injective S (AddCircle.equivIco (1 : ℝ) 0).injective

/-- The `i`-th cut time of `S` in `[0, 1)` order. -/
noncomputable def timeAt (S : Finset UnitAddCircle) (i : Fin S.card) : UnitAddCircle :=
  (sortedTimeList S).get (i.cast (sortedTimeList_length S).symm)

lemma timeAt_def (S : Finset UnitAddCircle) (i : Fin S.card) :
    timeAt S i = (sortedTimeList S).get (i.cast (sortedTimeList_length S).symm) := (rfl)

lemma timeAt_mem {S : Finset UnitAddCircle} (i : Fin S.card) :
    timeAt S i ∈ S := by
  classical
  have hmem : timeAt S i ∈ sortedTimeList S := List.get_mem _ _
  simp only [sortedTimeList, List.mem_map, Finset.mem_sort, Finset.mem_image] at hmem
  rcases hmem with ⟨y, ⟨a, ha, rfl⟩, hy⟩
  simpa [← hy] using ha

lemma timeAt_injective (S : Finset UnitAddCircle) :
    Function.Injective (timeAt S) := by
  classical
  intro i j hij
  have hnodup : (sortedTimeList S).Nodup := by
    rw [sortedTimeList]
    exact (Finset.sort_nodup _ _).map (AddCircle.equivIco (1 : ℝ) 0).symm.injective
  have hij' : (i.cast (sortedTimeList_length S).symm : Fin (sortedTimeList S).length) =
      j.cast (sortedTimeList_length S).symm :=
    (List.nodup_iff_injective_get.1 hnodup) hij
  exact Fin.ext (by simpa using congrArg Fin.val hij')

lemma exists_timeAt_eq {S : Finset UnitAddCircle} {s : UnitAddCircle} (hs : s ∈ S) :
    ∃ i : Fin S.card, timeAt S i = s := by
  classical
  have hmem : s ∈ sortedTimeList S := by
    simp only [sortedTimeList, List.mem_map, Finset.mem_sort, Finset.mem_image]
    exact ⟨AddCircle.equivIco (1 : ℝ) 0 s, ⟨s, hs, rfl⟩,
      (AddCircle.equivIco (1 : ℝ) 0).symm_apply_apply s⟩
  obtain ⟨k, hk⟩ := List.mem_iff_get.1 hmem
  exact ⟨k.cast (sortedTimeList_length S), hk⟩

/-- Raw transition function across cut seams of `S` for a mark lookup `markAt`. -/
noncomputable def seamMap {V : Type*} (G : SimpleGraph V)
    (S : Finset UnitAddCircle) [NeZero S.card]
    (markAt : UnitAddCircle → Option (GraphEdge G × LoopMark))
    (p : HalfStrand V S.card) : HalfStrand V S.card := by
  classical
  exact match p with
  | (v, i, true) =>
    match markAt (timeAt S (i + 1)) with
    | none => (v, i + 1, false)
    | some (e, .cross) => (edgeFlip e.1 v, i + 1, false)
    | some (e, .bar) => if v ∈ e.1 then (edgeFlip e.1 v, i, true) else (v, i + 1, false)
  | (v, j, false) =>
    match markAt (timeAt S j) with
    | none => (v, j - 1, true)
    | some (e, .cross) => (edgeFlip e.1 v, j - 1, true)
    | some (e, .bar) => if v ∈ e.1 then (edgeFlip e.1 v, j, false) else (v, j - 1, true)

lemma seamMap_true_none {V : Type*} (G : SimpleGraph V)
    (S : Finset UnitAddCircle) [NeZero S.card]
    (markAt : UnitAddCircle → Option (GraphEdge G × LoopMark)) (v : V) (i : Fin S.card)
    (h : markAt (timeAt S (i + 1)) = none) :
    seamMap G S markAt (v, i, true) = (v, i + 1, false) := by
  classical
  dsimp only [seamMap]; rw [h]

lemma seamMap_true_cross {V : Type*} (G : SimpleGraph V)
    (S : Finset UnitAddCircle) [NeZero S.card]
    (markAt : UnitAddCircle → Option (GraphEdge G × LoopMark)) (v : V) (i : Fin S.card)
    (e : GraphEdge G) (h : markAt (timeAt S (i + 1)) = some (e, .cross)) :
    seamMap G S markAt (v, i, true) = (edgeFlip e.1 v, i + 1, false) := by
  classical
  dsimp only [seamMap]; rw [h]

lemma seamMap_true_bar_mem {V : Type*} (G : SimpleGraph V)
    (S : Finset UnitAddCircle) [NeZero S.card]
    (markAt : UnitAddCircle → Option (GraphEdge G × LoopMark)) (v : V) (i : Fin S.card)
    (e : GraphEdge G) (h : markAt (timeAt S (i + 1)) = some (e, .bar)) (hv : v ∈ e.1) :
    seamMap G S markAt (v, i, true) = (edgeFlip e.1 v, i, true) := by
  classical
  dsimp only [seamMap]; rw [h]; exact ite_eq_left_iff.mpr fun h' ↦ absurd hv h'

lemma seamMap_true_bar_not_mem {V : Type*} (G : SimpleGraph V)
    (S : Finset UnitAddCircle) [NeZero S.card]
    (markAt : UnitAddCircle → Option (GraphEdge G × LoopMark)) (v : V) (i : Fin S.card)
    (e : GraphEdge G) (h : markAt (timeAt S (i + 1)) = some (e, .bar)) (hv : v ∉ e.1) :
    seamMap G S markAt (v, i, true) = (v, i + 1, false) := by
  classical
  dsimp only [seamMap]; rw [h]; exact ite_eq_right_iff.mpr fun h' ↦ absurd h' hv

lemma seamMap_false_none {V : Type*} (G : SimpleGraph V)
    (S : Finset UnitAddCircle) [NeZero S.card]
    (markAt : UnitAddCircle → Option (GraphEdge G × LoopMark)) (v : V) (j : Fin S.card)
    (h : markAt (timeAt S j) = none) :
    seamMap G S markAt (v, j, false) = (v, j - 1, true) := by
  classical
  dsimp only [seamMap]; rw [h]

lemma seamMap_false_cross {V : Type*} (G : SimpleGraph V)
    (S : Finset UnitAddCircle) [NeZero S.card]
    (markAt : UnitAddCircle → Option (GraphEdge G × LoopMark)) (v : V) (j : Fin S.card)
    (e : GraphEdge G) (h : markAt (timeAt S j) = some (e, .cross)) :
    seamMap G S markAt (v, j, false) = (edgeFlip e.1 v, j - 1, true) := by
  classical
  dsimp only [seamMap]; rw [h]

lemma seamMap_false_bar_mem {V : Type*} (G : SimpleGraph V)
    (S : Finset UnitAddCircle) [NeZero S.card]
    (markAt : UnitAddCircle → Option (GraphEdge G × LoopMark)) (v : V) (j : Fin S.card)
    (e : GraphEdge G) (h : markAt (timeAt S j) = some (e, .bar)) (hv : v ∈ e.1) :
    seamMap G S markAt (v, j, false) = (edgeFlip e.1 v, j, false) := by
  classical
  dsimp only [seamMap]; rw [h]; exact ite_eq_left_iff.mpr fun h' ↦ absurd hv h'

lemma seamMap_false_bar_not_mem {V : Type*} (G : SimpleGraph V)
    (S : Finset UnitAddCircle) [NeZero S.card]
    (markAt : UnitAddCircle → Option (GraphEdge G × LoopMark)) (v : V) (j : Fin S.card)
    (e : GraphEdge G) (h : markAt (timeAt S j) = some (e, .bar)) (hv : v ∉ e.1) :
    seamMap G S markAt (v, j, false) = (v, j - 1, true) := by
  classical
  dsimp only [seamMap]; rw [h]; exact ite_eq_right_iff.mpr fun h' ↦ absurd h' hv

lemma seamMap_involutive {V : Type*} (G : SimpleGraph V)
    (S : Finset UnitAddCircle) [NeZero S.card]
    (markAt : UnitAddCircle → Option (GraphEdge G × LoopMark)) :
    Function.Involutive (seamMap G S markAt) := by
  classical
  intro p
  rcases p with ⟨v, i, b⟩
  cases b
  · dsimp only [seamMap]
    cases hm : markAt (timeAt S i) with
    | none => simp [hm]
    | some em =>
      rcases em with ⟨e, m⟩
      cases m
      · simp [hm]
      · by_cases hv : v ∈ e.1
        · simp [hm, hv]
        · simp [hm, hv]
  · dsimp only [seamMap]
    cases hm : markAt (timeAt S (i + 1)) with
    | none => simp [hm]
    | some em =>
      rcases em with ⟨e, m⟩
      cases m
      · simp [hm]
      · by_cases hv : v ∈ e.1
        · simp [hm, hv]
        · simp [hm, hv]

lemma seamMap_ne {V : Type*} (G : SimpleGraph V)
    (S : Finset UnitAddCircle) [NeZero S.card]
    (markAt : UnitAddCircle → Option (GraphEdge G × LoopMark))
    (p : HalfStrand V S.card) :
    seamMap G S markAt p ≠ p := by
  classical
  rcases p with ⟨v, i, b⟩
  cases b
  · dsimp only [seamMap]
    cases hm : markAt (timeAt S i) with
    | none => intro h; have := congrArg (fun x ↦ x.2.2) h; simp at this
    | some em =>
      rcases em with ⟨e, m⟩
      cases m
      · intro h; have := congrArg (fun x ↦ x.2.2) h; simp at this
      · by_cases hv : v ∈ e.1
        · intro h
          simp only [hv, ite_true] at h
          exact edgeFlip_ne_of_mem e.2 hv (congrArg Prod.fst h)
        · intro h; have := congrArg (fun x ↦ x.2.2) h; simp [hv] at this
  · dsimp only [seamMap]
    cases hm : markAt (timeAt S (i + 1)) with
    | none => intro h; have := congrArg (fun x ↦ x.2.2) h; simp at this
    | some em =>
      rcases em with ⟨e, m⟩
      cases m
      · intro h; have := congrArg (fun x ↦ x.2.2) h; simp at this
      · by_cases hv : v ∈ e.1
        · intro h
          simp only [hv, ite_true] at h
          exact edgeFlip_ne_of_mem e.2 hv (congrArg Prod.fst h)
        · intro h; have := congrArg (fun x ↦ x.2.2) h; simp [hv] at this

/-- Perfect matching across cut seams of `S` induced by `ω`. -/
noncomputable def markMatching {V : Type*} (G : SimpleGraph V)
    (ω : TimedConfig G) (S : Finset UnitAddCircle) [NeZero S.card] :
    PerfectMatching (HalfStrand V S.card) :=
  PerfectMatching.ofInvolutive (seamMap_involutive G S ω.mark) (seamMap_ne G S ω.mark)

@[simp]
lemma markMatching_val_apply {V : Type*} (G : SimpleGraph V)
    (ω : TimedConfig G) (S : Finset UnitAddCircle) [NeZero S.card]
    (p : HalfStrand V S.card) :
    (markMatching G ω S).val p = seamMap G S ω.mark p := by
  simp [markMatching]

/-- Canonical non-empty cut set of a configuration `ω`: `insert 0 ω.times`. -/
noncomputable def cutTimes {V : Type*} {G : SimpleGraph V} (ω : TimedConfig G) :
    Finset UnitAddCircle := by
  classical exact insert 0 ω.times

lemma cutTimes_def {V : Type*} {G : SimpleGraph V} (ω : TimedConfig G) :
    cutTimes ω = by classical exact insert 0 ω.times := (rfl)

@[simp]
lemma mem_cutTimes_iff {V : Type*} {G : SimpleGraph V} (ω : TimedConfig G) (s : UnitAddCircle) :
    s ∈ cutTimes ω ↔ s = 0 ∨ s ∈ ω.times := by
  classical
  rw [cutTimes_def]
  exact Finset.mem_insert

lemma zero_mem_cutTimes {V : Type*} {G : SimpleGraph V} (ω : TimedConfig G) :
    0 ∈ cutTimes ω :=
  (mem_cutTimes_iff ω 0).2 (Or.inl rfl)

lemma times_subset_cutTimes {V : Type*} {G : SimpleGraph V} (ω : TimedConfig G) :
    ω.times ⊆ cutTimes ω :=
  fun _ hs ↦ (mem_cutTimes_iff ω _).2 (Or.inr hs)

instance instNeZeroCardCutTimes {V : Type*} {G : SimpleGraph V} (ω : TimedConfig G) :
    NeZero (cutTimes ω).card :=
  ⟨Finset.card_ne_zero.mpr ⟨0, zero_mem_cutTimes ω⟩⟩

/-- Directed half-strand permutation `vertMatch * markMatching` on a cut set `S`. -/
noncomputable def loopPermOn {V : Type*} {G : SimpleGraph V}
    (ω : TimedConfig G) (S : Finset UnitAddCircle) [NeZero S.card] :
    Equiv.Perm (HalfStrand V S.card) :=
  vertMatch S.card * (markMatching G ω S).val

lemma loopPermOn_def {V : Type*} {G : SimpleGraph V}
    (ω : TimedConfig G) (S : Finset UnitAddCircle) [NeZero S.card] :
    loopPermOn ω S = vertMatch S.card * (markMatching G ω S).val := (rfl)

/-- Equivalence relation on half-strands whose classes are the undirected loops on `S`. -/
def loopEqvOn {V : Type*} {G : SimpleGraph V}
    (ω : TimedConfig G) (S : Finset UnitAddCircle) [NeZero S.card] :
    HalfStrand V S.card → HalfStrand V S.card → Prop :=
  Relation.EqvGen fun a b ↦ b = (markMatching G ω S).val a ∨ b = vertMatch S.card a

lemma loopEqvOn_def {V : Type*} {G : SimpleGraph V}
    (ω : TimedConfig G) (S : Finset UnitAddCircle) [NeZero S.card] :
    loopEqvOn ω S =
      Relation.EqvGen fun a b ↦ b = (markMatching G ω S).val a ∨ b = vertMatch S.card a := (rfl)

/-- Canonical setoid of undirected loops on `cutTimes ω`. -/
@[expose]
noncomputable def loopSetoid {V : Type*} {G : SimpleGraph V} (ω : TimedConfig G) :
    Setoid (HalfStrand V (cutTimes ω).card) :=
  Relation.EqvGen.setoid fun a b : HalfStrand V (cutTimes ω).card ↦
    b = (markMatching G ω (cutTimes ω)).val a ∨ b = vertMatch (cutTimes ω).card a

/-- Undirected loops `L(ω)` as equivalence classes of half-strands on `cutTimes ω`. -/
@[expose]
def Loop {V : Type*} {G : SimpleGraph V} (ω : TimedConfig G) : Type _ :=
  Quotient (loopSetoid ω)

noncomputable instance instFintypeLoop {V : Type*} [Fintype V]
    {G : SimpleGraph V} (ω : TimedConfig G) : Fintype (Loop ω) := by
  classical
  exact @Quotient.fintype _ _ (loopSetoid ω) (Classical.decRel _)

/-- Number of loops `λ(ω) = |L(ω)|` of a finite timed configuration `ω`. -/
noncomputable def loopCount {V : Type*} {G : SimpleGraph V}
    (ω : TimedConfig G) : ℕ :=
  orbitCount (loopPermOn ω (cutTimes ω)) / 2

lemma loopCount_def {V : Type*} {G : SimpleGraph V} (ω : TimedConfig G) :
    loopCount ω = orbitCount (loopPermOn ω (cutTimes ω)) / 2 := (rfl)

lemma two_mul_card_loop_eq_orbitCount {V : Type*}
    {G : SimpleGraph V} (ω : TimedConfig G) :
    2 * Nat.card (Loop ω) = orbitCount (loopPermOn ω (cutTimes ω)) :=
  IsPerfectMatching.two_mul_card_quotient_eqvGen
    (isPerfectMatching_vertMatch (cutTimes ω).card)
    (markMatching G ω (cutTimes ω)).2

lemma card_loop_eq_loopCount {V : Type*} [Fintype V]
    {G : SimpleGraph V} (ω : TimedConfig G) :
    Fintype.card (Loop ω) = loopCount ω := by
  rw [loopCount, ← Nat.card_eq_fintype_card, ← two_mul_card_loop_eq_orbitCount]
  omega

lemma loopCount_pos {V : Type*} [Finite V] [Nonempty V]
    {G : SimpleGraph V} (ω : TimedConfig G) :
    0 < loopCount ω := by
  have hfin : Finite (Loop ω) :=
    Finite.of_surjective (Quotient.mk (loopSetoid ω)) Quotient.mk_surjective
  have hne : Nonempty (Loop ω) := ⟨Quotient.mk (loopSetoid ω) (Classical.arbitrary V, 0, true)⟩
  have hpos : 0 < Nat.card (Loop ω) := Nat.card_pos
  rw [loopCount, ← two_mul_card_loop_eq_orbitCount]
  omega

/-- Half-strand equivalence class of `(v, i, b)` in `Loop ω`. -/
noncomputable def loopOfStrand {V : Type*} {G : SimpleGraph V}
    (ω : TimedConfig G) (p : HalfStrand V (cutTimes ω).card) : Loop ω :=
  Quotient.mk (loopSetoid ω) p

lemma loopOfStrand_def {V : Type*} {G : SimpleGraph V}
    (ω : TimedConfig G) (p : HalfStrand V (cutTimes ω).card) :
    loopOfStrand ω p = Quotient.mk (loopSetoid ω) p := (rfl)

/-- Vertex support `supp_V(γ)` of a loop `γ ∈ L(ω)`. -/
noncomputable def loopSupport {V : Type*} [Fintype V]
    {G : SimpleGraph V} (ω : TimedConfig G) (γ : Loop ω) : Finset V := by
  classical
  exact Finset.univ.filter fun v ↦ ∃ i b, loopOfStrand ω (v, i, b) = γ

lemma mem_loopSupport_iff {V : Type*} [Fintype V]
    {G : SimpleGraph V} (ω : TimedConfig G) (γ : Loop ω) (v : V) :
    v ∈ loopSupport ω γ ↔ ∃ i b, loopOfStrand ω (v, i, b) = γ := by
  classical
  simp [loopSupport]

/-- Unique cut interval `i : Fin S.card` containing time `s` (the largest index with
`unitCoord (timeAt S i) ≤ unitCoord s`, wrapping around `0` when `0 ∈ S`). -/
noncomputable def intervalOf (S : Finset UnitAddCircle) [NeZero S.card]
    (s : UnitAddCircle) : Fin S.card := by
  classical
  let idxs := Finset.univ.filter fun i : Fin S.card ↦ unitCoord (timeAt S i) ≤ unitCoord s
  exact if h : idxs.Nonempty then idxs.max' h else 0

lemma intervalOf_def (S : Finset UnitAddCircle) [NeZero S.card] (s : UnitAddCircle) :
    intervalOf S s = by
      classical
      let idxs := Finset.univ.filter fun i : Fin S.card ↦ unitCoord (timeAt S i) ≤ unitCoord s
      exact if h : idxs.Nonempty then idxs.max' h else 0 := (rfl)

/-- Slice set `S_γ(s) := {x ∈ V : (x, s) ∈ γ}` at time `s ∈ S^1`. -/
noncomputable def loopSlice {V : Type*} [Fintype V]
    {G : SimpleGraph V} (ω : TimedConfig G) (γ : Loop ω) (s : UnitAddCircle) : Finset V := by
  classical
  exact Finset.univ.filter fun v ↦ loopOfStrand ω (v, intervalOf (cutTimes ω) s, false) = γ

lemma mem_loopSlice_iff {V : Type*} [Fintype V]
    {G : SimpleGraph V} (ω : TimedConfig G) (γ : Loop ω) (s : UnitAddCircle) (v : V) :
    v ∈ loopSlice ω γ s ↔ loopOfStrand ω (v, intervalOf (cutTimes ω) s, false) = γ := by
  classical
  simp [loopSlice]

lemma loopSlice_subset_loopSupport {V : Type*} [Fintype V]
    {G : SimpleGraph V} (ω : TimedConfig G) (γ : Loop ω) (s : UnitAddCircle) :
    loopSlice ω γ s ⊆ loopSupport ω γ := by
  intro v hv
  rw [mem_loopSupport_iff]
  exact ⟨intervalOf (cutTimes ω) s, false, (mem_loopSlice_iff ω γ s v).1 hv⟩

lemma sum_card_loopSlice {V : Type*} [Fintype V]
    {G : SimpleGraph V} (ω : TimedConfig G) (s : UnitAddCircle) :
    ∑ γ : Loop ω, (loopSlice ω γ s).card = Fintype.card V := by
  classical
  rw [← Finset.card_univ (α := V)]
  have hsum : ∑ γ : Loop ω, (loopSlice ω γ s).card =
      ∑ γ : Loop ω, ∑ v : V, if loopOfStrand ω (v, intervalOf (cutTimes ω) s, false) = γ
        then 1 else 0 := by
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    rw [loopSlice, Finset.card_filter]
  rw [hsum, Finset.sum_comm]
  simp

/-- Macroscopic-loop event `A_η := {∃ γ ∈ L(ω), |supp_V(γ)| > η n}` on `TimedConfig G`. -/
def isMacroLoop {V : Type*} [Fintype V]
    {G : SimpleGraph V} (ω : TimedConfig G) (η : ℝ) : Prop :=
  ∃ γ : Loop ω, η * Fintype.card V < (loopSupport ω γ).card

lemma isMacroLoop_def {V : Type*} [Fintype V]
    {G : SimpleGraph V} (ω : TimedConfig G) (η : ℝ) :
    isMacroLoop ω η = ∃ γ : Loop ω, η * Fintype.card V < (loopSupport ω γ).card := (rfl)

lemma isMacroLoop_iff {V : Type*} [Fintype V]
    {G : SimpleGraph V} (ω : TimedConfig G) (η : ℝ) :
    isMacroLoop ω η ↔ ∃ γ : Loop ω, η * Fintype.card V < (loopSupport ω γ).card := Iff.rfl

private lemma sameCycle_vertMatch_conj {V : Type*} {G : SimpleGraph V}
    (ω : TimedConfig G) {a b : HalfStrand V (cutTimes ω).card} :
    (loopPermOn ω (cutTimes ω)).SameCycle a b ↔
      (loopPermOn ω (cutTimes ω)).SameCycle (vertMatch _ a) (vertMatch _ b) := by
  let σ := loopPermOn ω (cutTimes ω)
  let v := vertMatch (V := V) (cutTimes ω).card
  let m := (markMatching G ω (cutTimes ω)).val
  have hv2 : v * v = 1 :=
    Equiv.Perm.ext fun x ↦ (isPerfectMatching_vertMatch (cutTimes ω).card).apply_apply x
  have hm2 : m * m = 1 :=
    Equiv.Perm.ext fun x ↦ (markMatching G ω (cutTimes ω)).2.apply_apply x
  have hv_inv : v⁻¹ = v := inv_eq_of_mul_eq_one_left hv2
  have hconj : v * σ * v⁻¹ = σ⁻¹ := by
    rw [hv_inv]
    change v * (v * m) * v = (v * m)⁻¹
    rw [mul_inv_rev, hv_inv, inv_eq_of_mul_eq_one_left hm2]
    simp [← mul_assoc, hv2]
  have hiff : ∀ x y, σ.SameCycle x y ↔ (v * σ * v⁻¹).SameCycle (v x) (v y) := by
    intro x y
    constructor
    · rintro ⟨k, rfl⟩
      refine ⟨k, ?_⟩
      rw [conj_zpow]
      simp [Equiv.Perm.mul_apply]
    · rintro ⟨k, hk⟩
      refine ⟨k, ?_⟩
      rw [conj_zpow, hv_inv] at hk
      simp only [Equiv.Perm.mul_apply] at hk
      have hvx : v (v x) = x := (isPerfectMatching_vertMatch (cutTimes ω).card).apply_apply x
      rw [hvx] at hk
      exact v.injective hk
  simpa [hconj, Equiv.Perm.sameCycle_inv] using hiff a b

/-- Same-loop same-orientation indicator `I_+(ω; e, s)` on `TimedConfig G`, set to `0` at
irregular times `s ∈ T(ω)`. -/
noncomputable def indPlus {V : Type*} {G : SimpleGraph V}
    (ω : TimedConfig G) (e : GraphEdge G) (s : UnitAddCircle) : ℝ := by
  classical
  exact if s ∈ ω.times then 0
  else
    Sym2.lift
      ⟨fun x y ↦ if (loopPermOn ω (cutTimes ω)).SameCycle
          (x, intervalOf (cutTimes ω) s, true)
          (y, intervalOf (cutTimes ω) s, true) then 1 else 0,
       fun x y ↦ by simp only [Equiv.Perm.sameCycle_comm]⟩
      e.1

/-- Same-loop opposite-orientation indicator `I_-(ω; e, s)` on `TimedConfig G`, set to `0` at
irregular times `s ∈ T(ω)`. -/
noncomputable def indMinus {V : Type*} {G : SimpleGraph V}
    (ω : TimedConfig G) (e : GraphEdge G) (s : UnitAddCircle) : ℝ := by
  classical
  exact if s ∈ ω.times then 0
  else
    Sym2.lift
      ⟨fun x y ↦ if (loopPermOn ω (cutTimes ω)).SameCycle
          (x, intervalOf (cutTimes ω) s, true)
          (y, intervalOf (cutTimes ω) s, false) then 1 else 0,
       fun x y ↦ by
         have h := sameCycle_vertMatch_conj ω
           (a := (x, intervalOf (cutTimes ω) s, true))
           (b := (y, intervalOf (cutTimes ω) s, false))
         simp only [vertMatch_apply, Bool.not_true, Bool.not_false] at h
         simp only [h, Equiv.Perm.sameCycle_comm]⟩
      e.1

/-- Distinct-loop indicator `I_≠(ω; e, s) = 1 - I_+ - I_-` for regular `s`, and `0` for
irregular `s ∈ T(ω)`. -/
noncomputable def indNeq {V : Type*} {G : SimpleGraph V}
    (ω : TimedConfig G) (e : GraphEdge G) (s : UnitAddCircle) : ℝ := by
  classical
  exact if s ∈ ω.times then 0 else 1 - indPlus ω e s - indMinus ω e s

/-- Same-loop indicator `I_same(ω; e, s)` for regular `s`, and `0` for irregular `s ∈ T(ω)`. -/
noncomputable def indSame {V : Type*} {G : SimpleGraph V}
    (ω : TimedConfig G) (e : GraphEdge G) (s : UnitAddCircle) : ℝ := by
  classical
  exact if s ∈ ω.times then 0
  else
    Sym2.lift
      ⟨fun x y ↦ if loopOfStrand ω (x, intervalOf (cutTimes ω) s, false) =
          loopOfStrand ω (y, intervalOf (cutTimes ω) s, false) then 1 else 0,
       fun x y ↦ by simp only [eq_comm]⟩
      e.1

@[simp]
lemma indPlus_of_mem {V : Type*} {G : SimpleGraph V}
    (ω : TimedConfig G) (e : GraphEdge G) {s : UnitAddCircle} (hs : s ∈ ω.times) :
    indPlus ω e s = 0 := by
  classical
  change (if s ∈ ω.times then 0 else _) = 0
  exact ite_eq_left_iff.mpr fun h ↦ absurd hs h

@[simp]
lemma indMinus_of_mem {V : Type*} {G : SimpleGraph V}
    (ω : TimedConfig G) (e : GraphEdge G) {s : UnitAddCircle} (hs : s ∈ ω.times) :
    indMinus ω e s = 0 := by
  classical
  change (if s ∈ ω.times then 0 else _) = 0
  exact ite_eq_left_iff.mpr fun h ↦ absurd hs h

@[simp]
lemma indNeq_of_mem {V : Type*} {G : SimpleGraph V}
    (ω : TimedConfig G) (e : GraphEdge G) {s : UnitAddCircle} (hs : s ∈ ω.times) :
    indNeq ω e s = 0 := by
  classical
  change (if s ∈ ω.times then 0 else _) = 0
  exact ite_eq_left_iff.mpr fun h ↦ absurd hs h

lemma indNeq_of_not_mem {V : Type*} {G : SimpleGraph V}
    (ω : TimedConfig G) (e : GraphEdge G) {s : UnitAddCircle} (hs : s ∉ ω.times) :
    indNeq ω e s = 1 - indPlus ω e s - indMinus ω e s := by
  classical
  change (if s ∈ ω.times then 0 else _) = _
  exact ite_eq_right_iff.mpr fun h ↦ absurd h hs

@[simp]
lemma indSame_of_mem {V : Type*} {G : SimpleGraph V}
    (ω : TimedConfig G) (e : GraphEdge G) {s : UnitAddCircle} (hs : s ∈ ω.times) :
    indSame ω e s = 0 := by
  classical
  change (if s ∈ ω.times then 0 else _) = 0
  exact ite_eq_left_iff.mpr fun h ↦ absurd hs h

lemma indPlus_apply_mk {V : Type*} {G : SimpleGraph V}
    (ω : TimedConfig G) {x y : V} (he : s(x, y) ∈ G.edgeSet) {s : UnitAddCircle}
    (hs : s ∉ ω.times) [Decidable ((loopPermOn ω (cutTimes ω)).SameCycle
      (x, intervalOf (cutTimes ω) s, true) (y, intervalOf (cutTimes ω) s, true))] :
    indPlus ω ⟨s(x, y), he⟩ s =
      if (loopPermOn ω (cutTimes ω)).SameCycle
        (x, intervalOf (cutTimes ω) s, true) (y, intervalOf (cutTimes ω) s, true)
      then 1 else 0 := by
  classical
  change (if s ∈ ω.times then 0 else _) = _
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hs, Sym2.lift_mk]
  dsimp only
  by_cases h : (loopPermOn ω (cutTimes ω)).SameCycle
      (x, intervalOf (cutTimes ω) s, true) (y, intervalOf (cutTimes ω) s, true) <;>
    simp [h]

lemma indMinus_apply_mk {V : Type*} {G : SimpleGraph V}
    (ω : TimedConfig G) {x y : V} (he : s(x, y) ∈ G.edgeSet) {s : UnitAddCircle}
    (hs : s ∉ ω.times) [Decidable ((loopPermOn ω (cutTimes ω)).SameCycle
      (x, intervalOf (cutTimes ω) s, true) (y, intervalOf (cutTimes ω) s, false))] :
    indMinus ω ⟨s(x, y), he⟩ s =
      if (loopPermOn ω (cutTimes ω)).SameCycle
        (x, intervalOf (cutTimes ω) s, true) (y, intervalOf (cutTimes ω) s, false)
      then 1 else 0 := by
  classical
  change (if s ∈ ω.times then 0 else _) = _
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hs, Sym2.lift_mk]
  dsimp only
  by_cases h : (loopPermOn ω (cutTimes ω)).SameCycle
      (x, intervalOf (cutTimes ω) s, true) (y, intervalOf (cutTimes ω) s, false) <;>
    simp [h]

lemma indSame_apply_mk {V : Type*} {G : SimpleGraph V}
    (ω : TimedConfig G) {x y : V} (he : s(x, y) ∈ G.edgeSet) {s : UnitAddCircle}
    (hs : s ∉ ω.times) [Decidable (loopOfStrand ω (x, intervalOf (cutTimes ω) s, false) =
      loopOfStrand ω (y, intervalOf (cutTimes ω) s, false))] :
    indSame ω ⟨s(x, y), he⟩ s =
      if loopOfStrand ω (x, intervalOf (cutTimes ω) s, false) =
        loopOfStrand ω (y, intervalOf (cutTimes ω) s, false)
      then 1 else 0 := by
  classical
  change (if s ∈ ω.times then 0 else _) = _
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hs, Sym2.lift_mk]
  dsimp only
  by_cases h : loopOfStrand ω (x, intervalOf (cutTimes ω) s, false) =
      loopOfStrand ω (y, intervalOf (cutTimes ω) s, false) <;>
    simp [h]

/-- Total same-orientation insertion volume `J_+(ω)`. -/
noncomputable def JPlus {V : Type*} [Fintype V]
    {G : SimpleGraph V} (ω : TimedConfig G) : ℝ :=
  ∑ e : GraphEdge G, ∫ s : UnitAddCircle, indPlus ω e s

/-- Total opposite-orientation insertion volume `J_-(ω)`. -/
noncomputable def JMinus {V : Type*} [Fintype V]
    {G : SimpleGraph V} (ω : TimedConfig G) : ℝ :=
  ∑ e : GraphEdge G, ∫ s : UnitAddCircle, indMinus ω e s

lemma JPlus_def {V : Type*} [Fintype V]
    {G : SimpleGraph V} (ω : TimedConfig G) :
    JPlus ω = ∑ e : GraphEdge G, ∫ s : UnitAddCircle, indPlus ω e s := (rfl)

lemma JMinus_def {V : Type*} [Fintype V]
    {G : SimpleGraph V} (ω : TimedConfig G) :
    JMinus ω = ∑ e : GraphEdge G, ∫ s : UnitAddCircle, indMinus ω e s := (rfl)

/-- Small-set sparsity condition `(A1)` at scale `η` and tolerance `ε`. -/
def smallSetSparsity {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (η ε : ℝ) : Prop :=
  ∀ S : Finset V, (S.card : ℝ) ≤ η * Fintype.card V →
    (inducedEdgeCount G S : ℝ) ≤ (1 + ε) * S.card

lemma smallSetSparsity_def {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (η ε : ℝ) :
    smallSetSparsity G η ε =
      (∀ S : Finset V, (S.card : ℝ) ≤ η * Fintype.card V →
        (inducedEdgeCount G S : ℝ) ≤ (1 + ε) * S.card) := (rfl)

lemma smallSetSparsity_iff {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {η ε : ℝ} :
    smallSetSparsity G η ε ↔
      ∀ S : Finset V, (S.card : ℝ) ≤ η * Fintype.card V →
        (inducedEdgeCount G S : ℝ) ≤ (1 + ε) * S.card := Iff.rfl

/-- Drift threshold constant `c_{θ,u} := 1 + θ * max(u, 1 - u)`. -/
def cCoeff (θ u : ℝ) : ℝ := 1 + θ * max u (1 - u)

lemma cCoeff_def (θ u : ℝ) : cCoeff θ u = 1 + θ * max u (1 - u) := (rfl)

lemma one_lt_cCoeff {θ : ℝ} (hθ : 0 < θ) (u : ℝ) :
    1 < cCoeff θ u := by
  have hmax : (1 / 2 : ℝ) ≤ max u (1 - u) := by
    rcases le_total u (1 / 2) with h | h
    · exact le_trans (by linarith) (le_max_right u (1 - u))
    · exact le_trans h (le_max_left u (1 - u))
  have hpos : 0 < θ * max u (1 - u) := mul_pos hθ (lt_of_lt_of_le (by norm_num) hmax)
  linarith [cCoeff_def θ u]

lemma cCoeff_le_one_add {θ u : ℝ} (hθ : 0 ≤ θ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    cCoeff θ u ≤ 1 + θ := by
  have hmax : max u (1 - u) ≤ 1 := max_le hu1 (by linarith)
  rw [cCoeff_def]
  linarith [mul_le_mul_of_nonneg_left hmax hθ]

/-- Averaged-bound constant `C_θ` (`1` at `θ = 1`, and `θ |log θ| / |θ - 1|` otherwise). -/
noncomputable def capC (θ : ℝ) : ℝ :=
  if θ = 1 then 1 else θ * |Real.log θ| / |θ - 1|

lemma capC_def (θ : ℝ) :
    capC θ = if θ = 1 then 1 else θ * |Real.log θ| / |θ - 1| := (rfl)

@[simp]
lemma capC_one : capC 1 = 1 := by
  rw [capC_def]; exact ite_eq_left_iff.mpr fun h ↦ absurd rfl h

lemma capC_ne_one {θ : ℝ} (hθ : θ ≠ 1) :
    capC θ = θ * |Real.log θ| / |θ - 1| := by
  rw [capC_def]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hθ

lemma capC_pos {θ : ℝ} (hθ : 0 < θ) : 0 < capC θ := by
  by_cases h1 : θ = 1
  · simp [h1]
  · rw [capC_ne_one h1]
    have hlog : Real.log θ ≠ 0 := by
      simp only [ne_eq, Real.log_eq_zero, not_or]
      exact ⟨hθ.ne', h1, by linarith⟩
    positivity

/-- Pointwise threshold time `T_{θ,u}(m) := θ log θ / ((θ - 1)(m/2 - c_{θ,u}))`. -/
noncomputable def pointwiseTime (θ u m : ℝ) : ℝ :=
  θ * Real.log θ / ((θ - 1) * (m / 2 - cCoeff θ u))

lemma pointwiseTime_def (θ u m : ℝ) :
    pointwiseTime θ u m = θ * Real.log θ / ((θ - 1) * (m / 2 - cCoeff θ u)) := (rfl)

end

end Papers.arxiv_2604_20514
