module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philippe Mullhaupt, "An A-B-C Coordinate
   Encoding for Exact Boundary-Cycle Extraction on Hexagonal Lattices", arXiv:2610.25451,
   https://arxiv.org/abs/2610.25451. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_25451.BoundaryCycles

/-!
# Indexed Boundary-Cycle Extraction Algorithm and Complexity

Formalization of the four-stage indexed boundary-cycle extraction algorithm and its exact
termination, unique cycle enumeration, and linear time and space bounds $O(n + b) = O(n)$ for
$n = |R|$ selected cells and $b = |E_\partial(R)| \le 6n$ surviving boundary records.

## Main declarations

- `toggleRecord`, `toggleCellRecords`, `indexedDictionaryStage`, `indexedDictionaryWithTrace`,
  `indexedDictionaryStage_eq_boundaryRecords`, `card_indexedDictionaryStage_le`,
  `indexedDictionaryWithTrace_ops`, `indexedDictionaryWithTrace_peak`: Stages 1--2 (generating six
  records per cell, maintaining a symmetric-difference dictionary keyed by four endpoint integers,
  and recording executed operations and peak live dictionary cardinality).
- `endpointIncidenceIndex`, `activeEndpoints`, `insertEdgeIncidence`, `buildEndpointIndex`,
  `endpointIndexEntries`, `otherEndpoint`, `otherIncidentEdge`, `otherIncidentEdgeFromTable`:
  Stage 3 (building the precomputed role-qualified endpoint incidence table of total size `2b`
  in `2b` insertions, with unique continuation edge lookup).
- `stepBoundaryEdgeFromTable`, `traceLoopWithTable`, `extractCyclesFromTable`,
  `runIndexedExtractionPipeline`, `runIndexedExtraction`, `runIndexedExtraction_partition`,
  `runIndexedExtraction_bijection_boundaryCycleDecomposition`, `indexedTotalOperations`,
  `indexedPeakSpace`, `indexedTotalOperations_le_linear`, `indexedPeakSpace_le_linear`,
  `extractIndexedCycles_terminates_and_exact`: Stage 4 and Theorem,
  connecting Stages 1--4 end-to-end with genuine execution step and space counters and proving
  termination, exact partitioning into `boundaryCycleDecomposition R`, and $O(n + b) = O(n)$
  time and space bounds.

## Source correspondence

- `hexagones_boundary.tex` (`arXiv:2610.25451`), Section "Indexed
  extraction and complexity": all declarations above.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_25451

section DictionaryCancellationStage

/-- Stage 2 dictionary symmetric-difference update: insert an absent record or delete an existing
one. -/
def toggleRecord (S : Finset EdgeRecord) (e : EdgeRecord) : Finset EdgeRecord :=
  if e ∈ S then S.erase e else insert e S

theorem toggleRecord_def (S : Finset EdgeRecord) (e : EdgeRecord) :
    toggleRecord S e = if e ∈ S then S.erase e else insert e S := rfl

@[simp] theorem mem_toggleRecord_iff (S : Finset EdgeRecord) (e x : EdgeRecord) :
    x ∈ toggleRecord S e ↔ (x ∈ S ↔ x ≠ e) := by
  rw [toggleRecord_def]
  split_ifs with he
  · rw [Finset.mem_erase, and_comm]
    refine ⟨fun ⟨hxS, hne⟩ ↦ ⟨fun _ ↦ hne, fun _ ↦ hxS⟩, fun h ↦ ?_⟩
    by_cases hxe : x = e
    · subst hxe; exact absurd rfl (h.1 he)
    · exact ⟨h.2 hxe, hxe⟩
  · rw [Finset.mem_insert]
    by_cases hxe : x = e
    · subst hxe; simp [he]
    · simp [hxe]

theorem card_toggleRecord_le (S : Finset EdgeRecord) (e : EdgeRecord) :
    (toggleRecord S e).card ≤ S.card + 1 := by
  rw [toggleRecord_def]
  split_ifs with he
  · exact (Finset.card_erase_le).trans (Nat.le_succ _)
  · exact (Finset.card_insert_le _ _).trans (by omega)

/-- Stage 1--2 processing of a single cell $(x, y)$: generate its six ordered records and toggle
each in the symmetric-difference dictionary. -/
def toggleCellRecords (S : Finset EdgeRecord) (c : ℤ × ℤ) : Finset EdgeRecord :=
  (List.finRange 6).foldl (fun acc i ↦ toggleRecord acc (cellRecord c.1 c.2 i)) S

private lemma foldl_toggleRecord_of_nodup {L : List EdgeRecord} (hnd : L.Nodup)
    (S : Finset EdgeRecord) (x : EdgeRecord) :
    x ∈ L.foldl toggleRecord S ↔ (x ∈ S ↔ x ∉ L) := by
  induction L generalizing S with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at hnd
    rw [List.foldl_cons, ih hnd.2, mem_toggleRecord_iff, List.mem_cons, not_or]
    by_cases hxa : x = a
    · subst hxa; simp [hnd.1]
    · simp [hxa]

/-- Toggling all six records of cell `c` flips membership for `cellRecordsFinset c.1 c.2`. -/
@[simp] theorem mem_toggleCellRecords_iff (S : Finset EdgeRecord) (c : ℤ × ℤ) (x : EdgeRecord) :
    x ∈ toggleCellRecords S c ↔ (x ∈ S ↔ x ∉ cellRecordsFinset c.1 c.2) := by
  rw [toggleCellRecords]
  have hmap : (List.finRange 6).foldl (fun acc i ↦ toggleRecord acc (cellRecord c.1 c.2 i)) S =
      ((List.finRange 6).map (cellRecord c.1 c.2)).foldl toggleRecord S := by
    rw [List.foldl_map]
  have hnd : ((List.finRange 6).map (cellRecord c.1 c.2)).Nodup :=
    (List.nodup_finRange 6).map (cellRecord_injective_side c.1 c.2)
  rw [hmap, foldl_toggleRecord_of_nodup hnd]
  simp [mem_cellRecordsFinset_iff]

theorem card_toggleCellRecords_le (S : Finset EdgeRecord) (c : ℤ × ℤ) :
    (toggleCellRecords S c).card ≤ S.card + 6 := by
  rw [toggleCellRecords]
  have hstep : ∀ (L : List (Fin 6)) (T : Finset EdgeRecord),
      (L.foldl (fun acc i ↦ toggleRecord acc (cellRecord c.1 c.2 i)) T).card ≤
        T.card + L.length := by
    intro L
    induction L with
    | nil => intro T; simp
    | cons i t ih =>
      intro T
      rw [List.foldl_cons, List.length_cons]
      have h1 := ih (toggleRecord T (cellRecord c.1 c.2 i))
      have h2 := card_toggleRecord_le T (cellRecord c.1 c.2 i)
      omega
  exact hstep (List.finRange 6) S

/-- Full Stages 1--2 dictionary fold over a list of selected cells. -/
def indexedDictionaryStage (cells : List (ℤ × ℤ)) : Finset EdgeRecord :=
  cells.foldl toggleCellRecords ∅

private lemma prop_toggle_true {A B P : Prop} (hP : P) :
    ((A ↔ ¬P) ↔ B) ↔ (A ↔ ¬B) := by tauto

private lemma prop_toggle_false {A B P : Prop} (hP : ¬P) :
    ((A ↔ ¬P) ↔ B) ↔ (A ↔ B) := by tauto

private lemma foldl_toggleCellRecords_of_nodup {L : List (ℤ × ℤ)} (hnd : L.Nodup)
    (S : Finset EdgeRecord) (x : EdgeRecord) :
    x ∈ L.foldl toggleCellRecords S ↔
      (x ∈ S ↔ Even (L.countP fun c ↦ decide (x ∈ cellRecordsFinset c.1 c.2))) := by
  induction L generalizing S with
  | nil => simp
  | cons c t ih =>
    rw [List.nodup_cons] at hnd
    rw [List.foldl_cons, ih hnd.2, mem_toggleCellRecords_iff, List.countP_cons]
    split_ifs with hp
    · rw [Nat.even_add_one]
      exact prop_toggle_true (of_decide_eq_true hp)
    · rw [Nat.add_zero]
      exact prop_toggle_false fun hm ↦ hp (decide_eq_true hm)

/-- On any duplicate-free list of selected cells, `indexedDictionaryStage` computes the exact
surviving boundary record set `boundaryRecords cells.toFinset`. -/
theorem indexedDictionaryStage_eq_boundaryRecords {cells : List (ℤ × ℤ)} (hnd : cells.Nodup) :
    indexedDictionaryStage cells = boundaryRecords cells.toFinset := by
  ext x
  rw [indexedDictionaryStage, foldl_toggleCellRecords_of_nodup hnd,
    mem_boundaryRecords_iff_count_odd, count_cellRecordMultiset_eq_card]
  have hcount : (cells.filter fun c ↦ decide (x ∈ cellRecordsFinset c.1 c.2)).toFinset =
      cells.toFinset.filter fun c ↦ x ∈ cellRecordsFinset c.1 c.2 := by
    ext c; simp
  have hnodup_filt : (cells.filter fun c ↦ decide (x ∈ cellRecordsFinset c.1 c.2)).Nodup :=
    hnd.filter _
  rw [← hcount, List.toFinset_card_of_nodup hnodup_filt, List.countP_eq_length_filter]
  simp only [Finset.notMem_empty, false_iff, Nat.not_even_iff_odd, Nat.odd_iff]

theorem card_indexedDictionaryStage_le (cells : List (ℤ × ℤ)) :
    (indexedDictionaryStage cells).card ≤ 6 * cells.length := by
  rw [indexedDictionaryStage]
  have hstep : ∀ (L : List (ℤ × ℤ)) (T : Finset EdgeRecord),
      (L.foldl toggleCellRecords T).card ≤ T.card + 6 * L.length := by
    intro L
    induction L with
    | nil => intro T; simp
    | cons c t ih =>
      intro T
      rw [List.foldl_cons, List.length_cons]
      have h1 := ih (toggleCellRecords T c)
      have h2 := card_toggleCellRecords_le T c
      omega
  simpa using hstep cells ∅

/-- Instrumented Stage 2 toggle step recording `(dictionary, stepOps + 1, maxPeak)`. -/
def toggleRecordStep (st : Finset EdgeRecord × ℕ × ℕ) (e : EdgeRecord) :
    Finset EdgeRecord × ℕ × ℕ :=
  let S' := toggleRecord st.1 e
  (S', st.2.1 + 1, max st.2.2 S'.card)

/-- Instrumented Stage 1--2 cell processing recording executed toggle steps and peak dictionary
cardinality. -/
def toggleCellRecordsStep (st : Finset EdgeRecord × ℕ × ℕ) (c : ℤ × ℤ) :
    Finset EdgeRecord × ℕ × ℕ :=
  (List.finRange 6).foldl (fun acc i ↦ toggleRecordStep acc (cellRecord c.1 c.2 i)) st

/-- Instrumented Stages 1--2 fold returning `(dictionary, executedOps, peakLiveRecords)`. -/
def indexedDictionaryWithTrace (cells : List (ℤ × ℤ)) : Finset EdgeRecord × ℕ × ℕ :=
  cells.foldl toggleCellRecordsStep (∅, 0, 0)

private lemma foldl_toggleRecordStep_spec (L : List EdgeRecord)
    (S : Finset EdgeRecord) (k p : ℕ) :
    (L.foldl toggleRecordStep (S, k, p)).1 = L.foldl toggleRecord S ∧
    (L.foldl toggleRecordStep (S, k, p)).2.1 = k + L.length ∧
    (L.foldl toggleRecordStep (S, k, p)).2.2 ≤ max p (S.card + L.length) := by
  induction L generalizing S k p with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, List.length_cons, toggleRecordStep]
    obtain ⟨h1, h2, h3⟩ := ih (toggleRecord S a) (k + 1) (max p (toggleRecord S a).card)
    have hc := card_toggleRecord_le S a
    refine ⟨h1, by omega, h3.trans ?_⟩
    omega

private lemma foldl_toggleCellRecordsStep_spec (L : List (ℤ × ℤ))
    (S : Finset EdgeRecord) (k p : ℕ) :
    (L.foldl toggleCellRecordsStep (S, k, p)).1 = L.foldl toggleCellRecords S ∧
    (L.foldl toggleCellRecordsStep (S, k, p)).2.1 = k + 6 * L.length ∧
    (L.foldl toggleCellRecordsStep (S, k, p)).2.2 ≤ max p (S.card + 6 * L.length) := by
  induction L generalizing S k p with
  | nil => simp
  | cons c t ih =>
    simp only [List.foldl_cons, List.length_cons]
    have hcell : toggleCellRecordsStep (S, k, p) c =
        (((List.finRange 6).map (cellRecord c.1 c.2)).foldl toggleRecordStep (S, k, p)) := by
      rw [toggleCellRecordsStep, List.foldl_map]
    have hcell1 : (toggleCellRecordsStep (S, k, p) c).1 = toggleCellRecords S c := by
      rw [hcell, (foldl_toggleRecordStep_spec _ S k p).1, toggleCellRecords, List.foldl_map]
    have hcell2 : (toggleCellRecordsStep (S, k, p) c).2.1 = k + 6 := by
      rw [hcell, (foldl_toggleRecordStep_spec _ S k p).2.1, List.length_map,
        List.length_finRange]
    have hcell3 : (toggleCellRecordsStep (S, k, p) c).2.2 ≤ max p (S.card + 6) := by
      have hlen : ((List.finRange 6).map (cellRecord c.1 c.2)).length = 6 := by simp
      rw [hcell]
      have h22 :=
        (foldl_toggleRecordStep_spec ((List.finRange 6).map (cellRecord c.1 c.2)) S k p).2.2
      rwa [hlen] at h22
    have hcard : (toggleCellRecords S c).card ≤ S.card + 6 := card_toggleCellRecords_le S c
    rcases heq : toggleCellRecordsStep (S, k, p) c with ⟨S', k', p'⟩
    rw [heq] at hcell1 hcell2 hcell3
    dsimp only at hcell1 hcell2 hcell3
    subst hcell1 hcell2
    obtain ⟨h1, h2, h3⟩ := ih (toggleCellRecords S c) (k + 6) p'
    refine ⟨h1, by omega, h3.trans ?_⟩
    omega

theorem indexedDictionaryWithTrace_fst (cells : List (ℤ × ℤ)) :
    (indexedDictionaryWithTrace cells).1 = indexedDictionaryStage cells := by
  simpa [indexedDictionaryWithTrace, indexedDictionaryStage] using
    (foldl_toggleCellRecordsStep_spec cells ∅ 0 0).1

theorem indexedDictionaryWithTrace_ops (cells : List (ℤ × ℤ)) :
    (indexedDictionaryWithTrace cells).2.1 = 6 * cells.length := by
  simpa [indexedDictionaryWithTrace] using
    (foldl_toggleCellRecordsStep_spec cells ∅ 0 0).2.1

theorem indexedDictionaryWithTrace_peak (cells : List (ℤ × ℤ)) :
    (indexedDictionaryWithTrace cells).2.2 ≤ 6 * cells.length := by
  simpa [indexedDictionaryWithTrace] using
    (foldl_toggleCellRecordsStep_spec cells ∅ 0 0).2.2

end DictionaryCancellationStage

section IncidenceIndexAndTraversal

/-- Stage 3 role-qualified endpoint incidence index mapping each role-qualified vertex $w$ to
its incident surviving boundary records. -/
def endpointIncidenceIndex (E : Finset EdgeRecord) (w : RoleVertex) : Finset EdgeRecord :=
  E.filter fun e ↦ w ∈ edgeRecordSym2 e

theorem endpointIncidenceIndex_def (E : Finset EdgeRecord) (w : RoleVertex) :
    endpointIncidenceIndex E w = E.filter fun e ↦ w ∈ edgeRecordSym2 e := rfl

/-- Active role-qualified endpoints appearing on at least one record in `E`. -/
def activeEndpoints (E : Finset EdgeRecord) : Finset RoleVertex :=
  E.biUnion fun e ↦ {pointVertex e.point, tailVertex e.tail}

theorem mem_activeEndpoints_iff (E : Finset EdgeRecord) (w : RoleVertex) :
    w ∈ activeEndpoints E ↔ ∃ e ∈ E, w ∈ edgeRecordSym2 e := by
  simp only [activeEndpoints, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton,
    mem_edgeRecordSym2_iff]

/-- Single Stage 3 incidence-list insertion of edge `e` at endpoint `u`, incrementing executed
insertions by `1`. -/
def insertEndpointEntry (u : RoleVertex) (e : EdgeRecord)
    (st : (RoleVertex → Finset EdgeRecord) × ℕ) : (RoleVertex → Finset EdgeRecord) × ℕ :=
  (fun w ↦ if w = u then insert e (st.1 w) else st.1 w, st.2 + 1)

/-- Insert surviving edge `e` into the incidence lists of both its point and tail vertices. -/
def insertEdgeIncidence (e : EdgeRecord)
    (st : (RoleVertex → Finset EdgeRecord) × ℕ) : (RoleVertex → Finset EdgeRecord) × ℕ :=
  insertEndpointEntry (pointVertex e.point) e (insertEndpointEntry (tailVertex e.tail) e st)

private lemma insertEdgeIncidence_fst_apply (e : EdgeRecord)
    (st : (RoleVertex → Finset EdgeRecord) × ℕ) (w : RoleVertex) :
    (insertEdgeIncidence e st).1 w =
      if w ∈ edgeRecordSym2 e then insert e (st.1 w) else st.1 w := by
  simp only [insertEdgeIncidence, insertEndpointEntry, mem_edgeRecordSym2_iff]
  by_cases hp : w = pointVertex e.point <;> by_cases ht : w = tailVertex e.tail
  · exfalso; exact pointVertex_ne_tailVertex e.point e.tail (hp.symm.trans ht)
  · simp [hp]
  · simp [ht]
  · simp [hp, ht]

/-- Left-commutativity of `insertEdgeIncidence` for `Multiset.foldr` over surviving edges. -/
theorem insertEdgeIncidence_leftComm : LeftCommutative insertEdgeIncidence :=
  ⟨fun e₁ e₂ st ↦ by
    apply Prod.ext
    · funext w
      simp only [insertEdgeIncidence_fst_apply]
      split_ifs with h1 h2 h2
      · exact Finset.insert_comm e₁ e₂ (st.1 w)
      · rfl
      · rfl
      · rfl
    · simp only [insertEdgeIncidence, insertEndpointEntry]⟩

/-- Stage 3 construction: fold over surviving records `E`, inserting each record into its two
role-qualified endpoint lists and returning `(incidenceTable, executedInsertions)`. -/
def buildEndpointIndex (E : Finset EdgeRecord) : (RoleVertex → Finset EdgeRecord) × ℕ :=
  let _ := insertEdgeIncidence_leftComm
  E.val.foldr insertEdgeIncidence (fun _ ↦ ∅, 0)

theorem buildEndpointIndex_apply (E : Finset EdgeRecord) (w : RoleVertex) :
    (buildEndpointIndex E).1 w = endpointIncidenceIndex E w := by
  induction E using Finset.induction_on with
  | empty => simp [buildEndpointIndex, endpointIncidenceIndex]
  | @insert e E he ih =>
    let _ := insertEdgeIncidence_leftComm
    rw [buildEndpointIndex, Finset.insert_val_of_notMem he, Multiset.foldr_cons,
      insertEdgeIncidence_fst_apply]
    change (if w ∈ edgeRecordSym2 e then insert e ((buildEndpointIndex E).1 w)
      else (buildEndpointIndex E).1 w) = endpointIncidenceIndex (insert e E) w
    rw [ih, endpointIncidenceIndex_def, endpointIncidenceIndex_def]
    ext x
    by_cases hw : w ∈ edgeRecordSym2 e
    · simp only [hw, ↓reduceIte, Finset.mem_insert, Finset.mem_filter]
      exact ⟨by rintro (rfl | h); exacts [⟨Or.inl rfl, hw⟩, ⟨Or.inr h.1, h.2⟩],
        by rintro ⟨rfl | h1, h2⟩; exacts [Or.inl rfl, Or.inr ⟨h1, h2⟩]⟩
    · simp only [hw, ↓reduceIte, Finset.mem_filter, Finset.mem_insert]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨Or.inr h1, h2⟩, fun ⟨h1, h2⟩ ↦
        h1.elim (fun heq ↦ absurd (heq ▸ h2) hw) (fun hE ↦ ⟨hE, h2⟩)⟩

theorem buildEndpointIndex_ops (E : Finset EdgeRecord) :
    (buildEndpointIndex E).2 = 2 * E.card := by
  induction E using Finset.induction_on with
  | empty => simp [buildEndpointIndex]
  | @insert e E he ih =>
    let _ := insertEdgeIncidence_leftComm
    rw [buildEndpointIndex, Finset.insert_val_of_notMem he, Multiset.foldr_cons]
    have hstep : ∀ st : (RoleVertex → Finset EdgeRecord) × ℕ,
        (insertEdgeIncidence e st).2 = st.2 + 2 := fun st ↦ by
      simp [insertEdgeIncidence, insertEndpointEntry]
    change (insertEdgeIncidence e (buildEndpointIndex E)).2 = 2 * (insert e E).card
    rw [hstep, ih, Finset.card_insert_of_notMem he]
    omega

/-- Total number of stored entries across all active endpoint incidence lists of `E`. -/
def endpointIndexEntries (E : Finset EdgeRecord) (tbl : RoleVertex → Finset EdgeRecord) : ℕ :=
  ∑ w ∈ activeEndpoints E, (tbl w).card

/-- Double counting proves the Stage 3 incidence table stores exact size `2 * E.card`. -/
theorem endpointIndexEntries_buildEndpointIndex (E : Finset EdgeRecord) :
    endpointIndexEntries E (buildEndpointIndex E).1 = 2 * E.card := by
  classical
  rw [endpointIndexEntries]
  have hsum : ∑ w ∈ activeEndpoints E, ((buildEndpointIndex E).1 w).card =
      ∑ w ∈ activeEndpoints E, ∑ e ∈ E, (if w ∈ edgeRecordSym2 e then 1 else 0) := by
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [buildEndpointIndex_apply, endpointIncidenceIndex_def, Finset.card_filter]
  rw [hsum, Finset.sum_comm]
  have hinner : ∀ e ∈ E,
      (∑ w ∈ activeEndpoints E, if w ∈ edgeRecordSym2 e then 1 else 0) = 2 := by
    intro e he
    have hsub : ({pointVertex e.point, tailVertex e.tail} : Finset RoleVertex) ⊆
        activeEndpoints E := by
      intro w hw
      rw [mem_activeEndpoints_iff]
      exact ⟨e, he, (mem_edgeRecordSym2_iff w e).mpr (by simpa using hw)⟩
    have hflt : (activeEndpoints E).filter (fun w ↦ w ∈ edgeRecordSym2 e) =
        {pointVertex e.point, tailVertex e.tail} := by
      ext w
      rw [Finset.mem_filter, mem_edgeRecordSym2_iff]
      constructor
      · exact fun h ↦ by simpa using h.2
      · intro hw
        exact ⟨hsub hw, by simpa using hw⟩
    rw [← Finset.sum_filter, hflt, Finset.sum_const, smul_eq_mul, mul_one,
      Finset.card_pair (pointVertex_ne_tailVertex e.point e.tail)]
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul, mul_comm]

/-- On $E = E_\partial(R)$, `endpointIncidenceIndex` coincides with `boundaryIncidentRecords R`. -/
theorem endpointIncidenceIndex_eq_boundaryIncidentRecords (R : Finset (ℤ × ℤ)) (w : RoleVertex) :
    endpointIncidenceIndex (boundaryRecords R) w = boundaryIncidentRecords R w := by
  ext e
  rw [endpointIncidenceIndex_def, Finset.mem_filter, mem_boundaryIncidentRecords_iff]

/-- Every vertex has either `0` or `2` entries in `endpointIncidenceIndex (boundaryRecords R)`. -/
theorem card_endpointIncidenceIndex_zero_or_two (R : Finset (ℤ × ℤ)) (w : RoleVertex) :
    (endpointIncidenceIndex (boundaryRecords R) w).card = 0 ∨
      (endpointIncidenceIndex (boundaryRecords R) w).card = 2 := by
  rw [endpointIncidenceIndex_eq_boundaryIncidentRecords,
    ← boundaryGraph_degree_eq_card_incidentRecords]
  exact boundaryGraph_degree_zero_or_two R w

/-- The opposite role-qualified endpoint of an `EdgeRecord` from vertex `w`. -/
def otherEndpoint (e : EdgeRecord) (w : RoleVertex) : RoleVertex :=
  if w = pointVertex e.point then tailVertex e.tail else pointVertex e.point

theorem otherEndpoint_point (e : EdgeRecord) :
    otherEndpoint e (pointVertex e.point) = tailVertex e.tail := by
  simp [otherEndpoint]

theorem otherEndpoint_tail (e : EdgeRecord) :
    otherEndpoint e (tailVertex e.tail) = pointVertex e.point := by
  simp [otherEndpoint, Ne.symm (pointVertex_ne_tailVertex e.point e.tail)]

theorem otherEndpoint_mem_edgeRecordSym2 {e : EdgeRecord} {w : RoleVertex}
    (hw : w ∈ edgeRecordSym2 e) :
    otherEndpoint e w ∈ edgeRecordSym2 e ∧
      s(w, otherEndpoint e w) = edgeRecordSym2 e := by
  rw [mem_edgeRecordSym2_iff] at hw
  rcases hw with rfl | rfl
  · rw [otherEndpoint_point]
    exact ⟨by simp, rfl⟩
  · rw [otherEndpoint_tail]
    exact ⟨by simp, by rw [edgeRecordSym2_def, Sym2.eq_swap]⟩

/-- Query a prebuilt endpoint incidence table `tbl` for the other boundary record at vertex `w`
distinct from `e`. -/
noncomputable def otherIncidentEdgeFromTable (tbl : RoleVertex → Finset EdgeRecord)
    (w : RoleVertex) (e : EdgeRecord) : EdgeRecord := by
  classical
  exact if h : ((tbl w).erase e).Nonempty then h.choose else e

/-- The unique other incident boundary record at vertex `w` distinct from `e`. -/
noncomputable def otherIncidentEdge (R : Finset (ℤ × ℤ)) (w : RoleVertex) (e : EdgeRecord) :
    EdgeRecord :=
  otherIncidentEdgeFromTable (endpointIncidenceIndex (boundaryRecords R)) w e

theorem otherIncidentEdgeFromTable_buildEndpointIndex (R : Finset (ℤ × ℤ)) (w : RoleVertex)
    (e : EdgeRecord) :
    otherIncidentEdgeFromTable (buildEndpointIndex (boundaryRecords R)).1 w e =
      otherIncidentEdge R w e := by
  have hfun : (buildEndpointIndex (boundaryRecords R)).1 =
      endpointIncidenceIndex (boundaryRecords R) :=
    funext (buildEndpointIndex_apply (boundaryRecords R))
  rw [otherIncidentEdge, hfun]

/-- At any boundary vertex `w` incident to `e ∈ boundaryRecords R`, `otherIncidentEdge R w e` is
the unique other boundary record incident to `w`. -/
theorem otherIncidentEdge_spec {R : Finset (ℤ × ℤ)} {w : RoleVertex} {e : EdgeRecord}
    (he : e ∈ boundaryRecords R) (hw : w ∈ edgeRecordSym2 e) :
    otherIncidentEdge R w e ∈ boundaryRecords R ∧
    w ∈ edgeRecordSym2 (otherIncidentEdge R w e) ∧
    otherIncidentEdge R w e ≠ e ∧
    ∀ e' ∈ boundaryRecords R, w ∈ edgeRecordSym2 e' → e' ≠ e →
      e' = otherIncidentEdge R w e := by
  classical
  have hmem_idx : e ∈ endpointIncidenceIndex (boundaryRecords R) w := by
    rw [endpointIncidenceIndex_def, Finset.mem_filter]; exact ⟨he, hw⟩
  have hcard2 : (endpointIncidenceIndex (boundaryRecords R) w).card = 2 := by
    rcases card_endpointIncidenceIndex_zero_or_two R w with h0 | h2
    · exact absurd h0 (Finset.card_ne_zero.mpr ⟨e, hmem_idx⟩)
    · exact h2
  have herase_card : ((endpointIncidenceIndex (boundaryRecords R) w).erase e).card = 1 := by
    rw [Finset.card_erase_of_mem hmem_idx, hcard2]
  have hne : ((endpointIncidenceIndex (boundaryRecords R) w).erase e).Nonempty :=
    Finset.card_pos.mp (by omega)
  simp only [otherIncidentEdge, otherIncidentEdgeFromTable, hne, ↓reduceDIte]
  have hch_mem : hne.choose ∈ endpointIncidenceIndex (boundaryRecords R) w :=
    (Finset.mem_erase.mp hne.choose_spec).2
  have hch_ne : hne.choose ≠ e := (Finset.mem_erase.mp hne.choose_spec).1
  have hch_filt := Finset.mem_filter.mp hch_mem
  refine ⟨hch_filt.1, hch_filt.2, hch_ne, fun e' he' hw' hne' ↦ ?_⟩
  rw [Finset.card_eq_one] at herase_card
  obtain ⟨u, hu⟩ := herase_card
  have h1 : hne.choose ∈ ({u} : Finset EdgeRecord) := hu ▸ hne.choose_spec
  have h2 : e' ∈ ({u} : Finset EdgeRecord) := by
    rw [← hu, Finset.mem_erase, endpointIncidenceIndex_def, Finset.mem_filter]
    exact ⟨hne', he', hw'⟩
  rw [Finset.mem_singleton] at h1 h2
  exact h2.trans h1.symm

/-- Single directed boundary step querying a prebuilt endpoint table `tbl`. -/
noncomputable def stepBoundaryEdgeFromTable (tbl : RoleVertex → Finset EdgeRecord)
    (w : RoleVertex) (e : EdgeRecord) : RoleVertex × EdgeRecord :=
  let w' := otherEndpoint e w
  (w', otherIncidentEdgeFromTable tbl w' e)

/-- Single directed boundary step in Stage 4: advance across edge `e` from vertex `w` to
`w' = otherEndpoint e w`, then select `otherIncidentEdge R w' e`. -/
noncomputable def stepBoundaryEdge (R : Finset (ℤ × ℤ)) (w : RoleVertex) (e : EdgeRecord) :
    RoleVertex × EdgeRecord :=
  stepBoundaryEdgeFromTable (endpointIncidenceIndex (boundaryRecords R)) w e

theorem stepBoundaryEdgeFromTable_buildEndpointIndex (R : Finset (ℤ × ℤ)) (w : RoleVertex)
    (e : EdgeRecord) :
    stepBoundaryEdgeFromTable (buildEndpointIndex (boundaryRecords R)).1 w e =
      stepBoundaryEdge R w e := by
  simp only [stepBoundaryEdgeFromTable, stepBoundaryEdge,
    otherIncidentEdgeFromTable_buildEndpointIndex]
  rfl

/-- Relationship between `stepBoundaryEdge` and `ProbabilityTheory.bdryNext` on dual boundary
edges. -/
theorem stepBoundaryEdge_eq_bdryNext_or_bdryPrev {R : Finset (ℤ × ℤ)}
    {d : ProbabilityTheory.HexDirEdge}
    (hd : d ∈ ProbabilityTheory.bdryEdges (R.image staggeredToTri)) :
    stepBoundaryEdge R (roleVertexToHexVertexEquiv.symm d.1) (hexDirEdgeToBoundaryRecord d) =
      (roleVertexToHexVertexEquiv.symm
          (ProbabilityTheory.bdryNext (R.image staggeredToTri) d).1,
        hexDirEdgeToBoundaryRecord
          (ProbabilityTheory.bdryNext (R.image staggeredToTri) d)) := by
  set D := R.image staggeredToTri
  set e := hexDirEdgeToBoundaryRecord d
  have heR : e ∈ boundaryRecords R := hexDirEdgeToBoundaryRecord_mem_boundaryRecords hd
  have hsym := edgeRecordSym2_hexDirEdgeToBoundaryRecord hd
  have hw0 : roleVertexToHexVertexEquiv.symm d.1 ∈ edgeRecordSym2 e := by
    rw [hsym]; exact Sym2.mem_mk_left _ _
  have hw1 : roleVertexToHexVertexEquiv.symm (ProbabilityTheory.hexTarget d) ∈
      edgeRecordSym2 e := by
    rw [hsym]; exact Sym2.mem_mk_right _ _
  have hw_ne : roleVertexToHexVertexEquiv.symm (ProbabilityTheory.hexTarget d) ≠
      roleVertexToHexVertexEquiv.symm d.1 := by
    intro heq
    have h1 := roleVertexToHexVertexEquiv.symm.injective heq
    rw [ProbabilityTheory.hexTarget_def] at h1
    exact ProbabilityTheory.hexGraph.loopless.irrefl d.1 ⟨d.2, h1⟩
  have hother_w : otherEndpoint e (roleVertexToHexVertexEquiv.symm d.1) =
      roleVertexToHexVertexEquiv.symm (ProbabilityTheory.hexTarget d) := by
    obtain ⟨_, hseq⟩ := otherEndpoint_mem_edgeRecordSym2 hw0
    rw [hsym, Sym2.eq_iff] at hseq
    rcases hseq with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact h2
    · exact absurd h1 hw_ne.symm
  set d' := ProbabilityTheory.bdryNext D d
  have hd' : d' ∈ ProbabilityTheory.bdryEdges D := ProbabilityTheory.bdryNext_mem hd
  have he'R : hexDirEdgeToBoundaryRecord d' ∈ boundaryRecords R :=
    hexDirEdgeToBoundaryRecord_mem_boundaryRecords hd'
  have hsym' := edgeRecordSym2_hexDirEdgeToBoundaryRecord hd'
  have hw1' : roleVertexToHexVertexEquiv.symm (ProbabilityTheory.hexTarget d) ∈
      edgeRecordSym2 (hexDirEdgeToBoundaryRecord d') := by
    rw [hsym', ← ProbabilityTheory.bdryNext_source D d]
    exact Sym2.mem_mk_left _ _
  have he'_ne : hexDirEdgeToBoundaryRecord d' ≠ e := by
    intro heq
    have hbij : (boundaryRecordEquivBdryEdges R).symm ⟨d', hd'⟩ =
        (boundaryRecordEquivBdryEdges R).symm ⟨d, hd⟩ := Subtype.ext heq
    have hd_eq : d' = d :=
      congrArg Subtype.val ((boundaryRecordEquivBdryEdges R).symm.injective hbij)
    have hsrc : (ProbabilityTheory.bdryNext D d).1 = d.1 := congrArg Prod.fst hd_eq
    rw [ProbabilityTheory.bdryNext_source] at hsrc
    exact hw_ne (congrArg roleVertexToHexVertexEquiv.symm hsrc)
  obtain ⟨_, _, _, huniq⟩ := otherIncidentEdge_spec heR hw1
  have h2 := huniq (hexDirEdgeToBoundaryRecord d') he'R hw1' he'_ne
  rw [← ProbabilityTheory.bdryNext_source D d] at h2
  rw [stepBoundaryEdge]
  dsimp only [stepBoundaryEdgeFromTable]
  rw [hother_w, ← ProbabilityTheory.bdryNext_source D d]
  exact Prod.ext rfl h2.symm

/-- Iterating `stepBoundaryEdge` for `k` steps starting at `d` follows `(bdryNext D)^[k] d`. -/
theorem stepBoundaryEdge_iterate {R : Finset (ℤ × ℤ)} {d : ProbabilityTheory.HexDirEdge}
    (hd : d ∈ ProbabilityTheory.bdryEdges (R.image staggeredToTri)) (k : ℕ) :
    (fun p : RoleVertex × EdgeRecord ↦ stepBoundaryEdge R p.1 p.2)^[k]
        (roleVertexToHexVertexEquiv.symm d.1, hexDirEdgeToBoundaryRecord d) =
      (roleVertexToHexVertexEquiv.symm
          ((ProbabilityTheory.bdryNext (R.image staggeredToTri))^[k] d).1,
        hexDirEdgeToBoundaryRecord
          ((ProbabilityTheory.bdryNext (R.image staggeredToTri))^[k] d)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
    exact stepBoundaryEdge_eq_bdryNext_or_bdryPrev (ProbabilityTheory.bdryNext_iterate_mem hd k)

/-- Instrumented Stage 4 cycle trace querying prebuilt endpoint table `tbl`, returning
`(tracedEdges, executedStepCount)`. -/
noncomputable def traceLoopWithTable (tbl : RoleVertex → Finset EdgeRecord) (w₀ : RoleVertex) :
    ℕ → RoleVertex × EdgeRecord → Finset EdgeRecord × ℕ
  | 0, _ => (∅, 0)
  | fuel + 1, (w, e) =>
    let next := stepBoundaryEdgeFromTable tbl w e
    if next.1 = w₀ then ({e}, 1)
    else
      let rest := traceLoopWithTable tbl w₀ fuel next
      (insert e rest.1, rest.2 + 1)

/-- Auxiliary loop tracing a Stage 4 boundary cycle starting from `(w₀, e₀)` via repeated
`stepBoundaryEdge` steps until the starting vertex `w₀` is reached again (returning to the start
without repeating `e₀`), bounded by `(boundaryRecords R).card + 1` steps for termination. -/
noncomputable def traceLoopAux (R : Finset (ℤ × ℤ)) (w₀ : RoleVertex) (fuel : ℕ)
    (p : RoleVertex × EdgeRecord) : Finset EdgeRecord :=
  (traceLoopWithTable (endpointIncidenceIndex (boundaryRecords R)) w₀ fuel p).1

/-- The set of surviving edge records traversed by one Stage 4 cycle trace from `e₀` by
iterating `stepBoundaryEdge` from `(pointVertex e₀.point, e₀)` until returning to
`pointVertex e₀.point`. -/
noncomputable def traceIndexedCycleEdges (R : Finset (ℤ × ℤ)) (e₀ : EdgeRecord) :
    Finset EdgeRecord := by
  classical
  exact if e₀ ∈ boundaryRecords R then
    traceLoopAux R (pointVertex e₀.point) (boundaryRecords R).card (pointVertex e₀.point, e₀)
  else
    ∅

private lemma stepBoundaryEdge_eq_bdryPrev_rev {R : Finset (ℤ × ℤ)}
    {d : ProbabilityTheory.HexDirEdge}
    (hd : d ∈ ProbabilityTheory.bdryEdges (R.image staggeredToTri)) :
    stepBoundaryEdge R
        (roleVertexToHexVertexEquiv.symm (ProbabilityTheory.hexTarget d))
        (hexDirEdgeToBoundaryRecord d) =
      (roleVertexToHexVertexEquiv.symm
          (ProbabilityTheory.hexTarget
            (ProbabilityTheory.bdryPrev (R.image staggeredToTri) d)),
        hexDirEdgeToBoundaryRecord
          (ProbabilityTheory.bdryPrev (R.image staggeredToTri) d)) := by
  set D := R.image staggeredToTri
  set e := hexDirEdgeToBoundaryRecord d
  have heR : e ∈ boundaryRecords R := hexDirEdgeToBoundaryRecord_mem_boundaryRecords hd
  have hsym := edgeRecordSym2_hexDirEdgeToBoundaryRecord hd
  have hw_tgt : roleVertexToHexVertexEquiv.symm (ProbabilityTheory.hexTarget d) ∈
      edgeRecordSym2 e := by
    rw [hsym]; exact Sym2.mem_mk_right _ _
  have hw_src : roleVertexToHexVertexEquiv.symm d.1 ∈ edgeRecordSym2 e := by
    rw [hsym]; exact Sym2.mem_mk_left _ _
  have hw_ne : roleVertexToHexVertexEquiv.symm (ProbabilityTheory.hexTarget d) ≠
      roleVertexToHexVertexEquiv.symm d.1 := by
    intro heq
    have h1 := roleVertexToHexVertexEquiv.symm.injective heq
    rw [ProbabilityTheory.hexTarget_def] at h1
    exact ProbabilityTheory.hexGraph.loopless.irrefl d.1 ⟨d.2, h1⟩
  have hother_w : otherEndpoint e
      (roleVertexToHexVertexEquiv.symm (ProbabilityTheory.hexTarget d)) =
      roleVertexToHexVertexEquiv.symm d.1 := by
    obtain ⟨_, hseq⟩ := otherEndpoint_mem_edgeRecordSym2 hw_tgt
    rw [hsym, Sym2.eq_iff] at hseq
    rcases hseq with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact absurd h1 hw_ne
    · exact h2
  set d' := ProbabilityTheory.bdryPrev D d
  have hd' : d' ∈ ProbabilityTheory.bdryEdges D := ProbabilityTheory.bdryPrev_mem hd
  have he'R : hexDirEdgeToBoundaryRecord d' ∈ boundaryRecords R :=
    hexDirEdgeToBoundaryRecord_mem_boundaryRecords hd'
  have hsym' := edgeRecordSym2_hexDirEdgeToBoundaryRecord hd'
  have hnext_d' : ProbabilityTheory.bdryNext D d' = d :=
    ProbabilityTheory.bdryNext_bdryPrev hd
  have htgt_d' : ProbabilityTheory.hexTarget d' = d.1 := by
    rw [← ProbabilityTheory.bdryNext_source D d', hnext_d']
  have hw_src' : roleVertexToHexVertexEquiv.symm d.1 ∈
      edgeRecordSym2 (hexDirEdgeToBoundaryRecord d') := by
    rw [hsym', ← htgt_d']
    exact Sym2.mem_mk_right _ _
  have he'_ne : hexDirEdgeToBoundaryRecord d' ≠ e := by
    intro heq
    have hbij : (boundaryRecordEquivBdryEdges R).symm ⟨d', hd'⟩ =
        (boundaryRecordEquivBdryEdges R).symm ⟨d, hd⟩ := Subtype.ext heq
    have hd_eq : d' = d :=
      congrArg Subtype.val ((boundaryRecordEquivBdryEdges R).symm.injective hbij)
    have hsrc : d'.1 = d.1 := congrArg Prod.fst hd_eq
    rw [← htgt_d'] at hsrc
    exact ProbabilityTheory.hexGraph.loopless.irrefl d'.1
      ⟨d'.2, by rw [← ProbabilityTheory.hexTarget_def]; exact hsrc.symm⟩
  obtain ⟨_, _, _, huniq⟩ := otherIncidentEdge_spec heR hw_src
  have h2 := huniq (hexDirEdgeToBoundaryRecord d') he'R hw_src' he'_ne
  rw [stepBoundaryEdge]
  dsimp only [stepBoundaryEdgeFromTable]
  rw [hother_w]
  refine Prod.ext ?_ h2.symm
  rw [htgt_d']

private lemma traceLoopWithTable_fuel_ge {R : Finset (ℤ × ℤ)} {d₀ : ProbabilityTheory.HexDirEdge}
    (hd₀ : d₀ ∈ ProbabilityTheory.bdryEdges (R.image staggeredToTri))
    {k : ℕ} (hk : ProbabilityTheory.bdryOrbitLen (R.image staggeredToTri) d₀ ≤ k) :
    let D := R.image staggeredToTri
    traceLoopWithTable (endpointIncidenceIndex (boundaryRecords R))
        (roleVertexToHexVertexEquiv.symm d₀.1) k
        (roleVertexToHexVertexEquiv.symm d₀.1, hexDirEdgeToBoundaryRecord d₀) =
      ((bdryOrbitFinset D d₀).image hexDirEdgeToBoundaryRecord,
        ProbabilityTheory.bdryOrbitLen D d₀) := by
  intro D
  set N := ProbabilityTheory.bdryOrbitLen D d₀
  have hNpos : 0 < N := (ProbabilityTheory.bdryOrbitLen_spec hd₀).1
  have hres : ∀ f : ℕ, ∀ m < N, N - m ≤ f →
      traceLoopWithTable (endpointIncidenceIndex (boundaryRecords R))
          (roleVertexToHexVertexEquiv.symm d₀.1) f
          (roleVertexToHexVertexEquiv.symm ((ProbabilityTheory.bdryNext D)^[m] d₀).1,
            hexDirEdgeToBoundaryRecord ((ProbabilityTheory.bdryNext D)^[m] d₀)) =
        (((Finset.Ico m N).image fun j ↦
            hexDirEdgeToBoundaryRecord ((ProbabilityTheory.bdryNext D)^[j] d₀)),
          N - m) := by
    intro f
    induction f with
    | zero => intro m hm hle; omega
    | succ f ihf =>
      intro m hm hle
      dsimp only [traceLoopWithTable]
      have hdm : (ProbabilityTheory.bdryNext D)^[m] d₀ ∈ ProbabilityTheory.bdryEdges D :=
        ProbabilityTheory.bdryNext_iterate_mem hd₀ m
      rw [show stepBoundaryEdgeFromTable (endpointIncidenceIndex (boundaryRecords R))
            (roleVertexToHexVertexEquiv.symm ((ProbabilityTheory.bdryNext D)^[m] d₀).1)
            (hexDirEdgeToBoundaryRecord ((ProbabilityTheory.bdryNext D)^[m] d₀)) =
          stepBoundaryEdge R
            (roleVertexToHexVertexEquiv.symm ((ProbabilityTheory.bdryNext D)^[m] d₀).1)
            (hexDirEdgeToBoundaryRecord ((ProbabilityTheory.bdryNext D)^[m] d₀)) from rfl,
        stepBoundaryEdge_eq_bdryNext_or_bdryPrev hdm]
      have hstep : ProbabilityTheory.bdryNext D ((ProbabilityTheory.bdryNext D)^[m] d₀) =
          (ProbabilityTheory.bdryNext D)^[m + 1] d₀ :=
        (Function.iterate_succ_apply' (ProbabilityTheory.bdryNext D) m d₀).symm
      rw [hstep]
      by_cases hm1 : m + 1 = N
      · have hend : ((ProbabilityTheory.bdryNext D)^[N] d₀).1 = d₀.1 := by
          rw [(ProbabilityTheory.bdryOrbitLen_spec hd₀).2.1]
        rw [hm1, hend]
        simp only [↓reduceIte, Prod.mk.injEq]
        refine ⟨?_, by omega⟩
        ext x
        simp only [Finset.mem_singleton, Finset.mem_image, Finset.mem_Ico]
        constructor
        · rintro rfl; exact ⟨m, by omega, rfl⟩
        · rintro ⟨j, hj, rfl⟩; have hj_eq : j = m := by omega
          subst hj_eq; rfl
      · have hm1_lt : m + 1 < N := by omega
        have hne : roleVertexToHexVertexEquiv.symm
            ((ProbabilityTheory.bdryNext D)^[m + 1] d₀).1 ≠
            roleVertexToHexVertexEquiv.symm d₀.1 := by
          intro heq
          have hsrc := roleVertexToHexVertexEquiv.symm.injective heq
          have hdir := ProbabilityTheory.bdryEdges_source_inj
            (ProbabilityTheory.bdryNext_iterate_mem hd₀ (m + 1)) hd₀ hsrc
          have heq_idx : m + 1 = 0 := ProbabilityTheory.bdryOrbit_injOn hd₀
            hm1_lt (Set.mem_Iio.mpr hNpos) (by simpa using hdir)
          omega
        simp only [hne, ↓reduceIte]
        rw [ihf (m + 1) hm1_lt (by omega)]
        refine Prod.ext ?_ (by omega)
        ext x
        simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_Ico]
        constructor
        · rintro (rfl | ⟨j, hj, rfl⟩)
          · exact ⟨m, by omega, rfl⟩
          · exact ⟨j, by omega, rfl⟩
        · rintro ⟨j, hj, rfl⟩
          rcases eq_or_lt_of_le hj.1 with rfl | hgt
          · exact Or.inl rfl
          · exact Or.inr ⟨j, by omega, rfl⟩
  have hfin := hres k 0 hNpos (by omega)
  simp only [Function.iterate_zero_apply, Nat.sub_zero, Nat.Ico_zero_eq_range] at hfin
  rw [hfin, bdryOrbitFinset_def, Finset.image_image]
  rfl

private lemma traceLoopWithTable_fuel_ge_rev {R : Finset (ℤ × ℤ)}
    {d₀ : ProbabilityTheory.HexDirEdge}
    (hd₀ : d₀ ∈ ProbabilityTheory.bdryEdges (R.image staggeredToTri))
    {k : ℕ} (hk : ProbabilityTheory.bdryOrbitLen (R.image staggeredToTri) d₀ ≤ k) :
    let D := R.image staggeredToTri
    traceLoopWithTable (endpointIncidenceIndex (boundaryRecords R))
        (roleVertexToHexVertexEquiv.symm (ProbabilityTheory.hexTarget d₀)) k
        (roleVertexToHexVertexEquiv.symm (ProbabilityTheory.hexTarget d₀),
          hexDirEdgeToBoundaryRecord d₀) =
      ((bdryOrbitFinset D d₀).image hexDirEdgeToBoundaryRecord,
        ProbabilityTheory.bdryOrbitLen D d₀) := by
  intro D
  set N := ProbabilityTheory.bdryOrbitLen D d₀
  have hNpos : 0 < N := (ProbabilityTheory.bdryOrbitLen_spec hd₀).1
  have hNcyc : (ProbabilityTheory.bdryNext D)^[N] d₀ = d₀ :=
    (ProbabilityTheory.bdryOrbitLen_spec hd₀).2.1
  have hprev_mem : ∀ j : ℕ,
      (ProbabilityTheory.bdryPrev D)^[j] d₀ ∈ ProbabilityTheory.bdryEdges D := by
    intro j
    induction j with
    | zero => exact hd₀
    | succ j ih => rw [Function.iterate_succ_apply']; exact ProbabilityTheory.bdryPrev_mem ih
  have hprev_next : ∀ j ≤ N,
      (ProbabilityTheory.bdryPrev D)^[j] d₀ = (ProbabilityTheory.bdryNext D)^[N - j] d₀ := by
    intro j hj
    induction j with
    | zero => simp [hNcyc]
    | succ j ih =>
      rw [Function.iterate_succ_apply', ih (Nat.le_of_succ_le hj)]
      have hsucc : N - j = (N - (j + 1)) + 1 := by omega
      rw [hsucc, Function.iterate_succ_apply', ProbabilityTheory.bdryPrev_bdryNext
        (ProbabilityTheory.bdryNext_iterate_mem hd₀ (N - (j + 1)))]
  have hres : ∀ f : ℕ, ∀ m < N, N - m ≤ f →
      traceLoopWithTable (endpointIncidenceIndex (boundaryRecords R))
          (roleVertexToHexVertexEquiv.symm (ProbabilityTheory.hexTarget d₀)) f
          (roleVertexToHexVertexEquiv.symm
              (ProbabilityTheory.hexTarget ((ProbabilityTheory.bdryPrev D)^[m] d₀)),
            hexDirEdgeToBoundaryRecord ((ProbabilityTheory.bdryPrev D)^[m] d₀)) =
        (((Finset.Ico m N).image fun j ↦
            hexDirEdgeToBoundaryRecord ((ProbabilityTheory.bdryPrev D)^[j] d₀)),
          N - m) := by
    intro f
    induction f with
    | zero => intro m hm hle; omega
    | succ f ihf =>
      intro m hm hle
      dsimp only [traceLoopWithTable]
      rw [show stepBoundaryEdgeFromTable (endpointIncidenceIndex (boundaryRecords R))
            (roleVertexToHexVertexEquiv.symm
              (ProbabilityTheory.hexTarget ((ProbabilityTheory.bdryPrev D)^[m] d₀)))
            (hexDirEdgeToBoundaryRecord ((ProbabilityTheory.bdryPrev D)^[m] d₀)) =
          stepBoundaryEdge R
            (roleVertexToHexVertexEquiv.symm
              (ProbabilityTheory.hexTarget ((ProbabilityTheory.bdryPrev D)^[m] d₀)))
            (hexDirEdgeToBoundaryRecord ((ProbabilityTheory.bdryPrev D)^[m] d₀)) from rfl,
        stepBoundaryEdge_eq_bdryPrev_rev (hprev_mem m)]
      have hstep : ProbabilityTheory.bdryPrev D ((ProbabilityTheory.bdryPrev D)^[m] d₀) =
          (ProbabilityTheory.bdryPrev D)^[m + 1] d₀ :=
        (Function.iterate_succ_apply' (ProbabilityTheory.bdryPrev D) m d₀).symm
      rw [hstep]
      by_cases hm1 : m + 1 = N
      · have hprevN : (ProbabilityTheory.bdryPrev D)^[N] d₀ = d₀ := by
          simpa using hprev_next N le_rfl
        rw [hm1, hprevN]
        simp only [↓reduceIte, Prod.mk.injEq]
        refine ⟨?_, by omega⟩
        ext x
        simp only [Finset.mem_singleton, Finset.mem_image, Finset.mem_Ico]
        constructor
        · rintro rfl; exact ⟨m, by omega, rfl⟩
        · rintro ⟨j, hj, rfl⟩; have hj_eq : j = m := by omega
          subst hj_eq; rfl
      · have hm1_lt : m + 1 < N := by omega
        have hne : roleVertexToHexVertexEquiv.symm
            (ProbabilityTheory.hexTarget ((ProbabilityTheory.bdryPrev D)^[m + 1] d₀)) ≠
            roleVertexToHexVertexEquiv.symm (ProbabilityTheory.hexTarget d₀) := by
          intro heq
          have htgt := roleVertexToHexVertexEquiv.symm.injective heq
          have hdm1 := hprev_mem (m + 1)
          have hnext_eq :
              (ProbabilityTheory.bdryNext D ((ProbabilityTheory.bdryPrev D)^[m + 1] d₀)).1 =
                (ProbabilityTheory.bdryNext D d₀).1 := by
            rw [ProbabilityTheory.bdryNext_source, ProbabilityTheory.bdryNext_source, htgt]
          have hdir := ProbabilityTheory.bdryEdges_source_inj
            (ProbabilityTheory.bdryNext_mem hdm1) (ProbabilityTheory.bdryNext_mem hd₀) hnext_eq
          have hdir' : (ProbabilityTheory.bdryPrev D)^[m + 1] d₀ = d₀ := by
            have h1 := congrArg (ProbabilityTheory.bdryPrev D) hdir
            rwa [ProbabilityTheory.bdryPrev_bdryNext hdm1,
              ProbabilityTheory.bdryPrev_bdryNext hd₀] at h1
          rw [hprev_next (m + 1) (le_of_lt hm1_lt)] at hdir'
          have h0 := (ProbabilityTheory.bdryOrbitLen_spec hd₀).1
          have heq_idx : N - (m + 1) = 0 := ProbabilityTheory.bdryOrbit_injOn hd₀
            (by omega : N - (m + 1) < N) (Set.mem_Iio.mpr h0) (by simpa using hdir')
          omega
        simp only [hne, ↓reduceIte]
        rw [ihf (m + 1) hm1_lt (by omega)]
        refine Prod.ext ?_ (by omega)
        ext x
        simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_Ico]
        constructor
        · rintro (rfl | ⟨j, hj, rfl⟩)
          · exact ⟨m, by omega, rfl⟩
          · exact ⟨j, by omega, rfl⟩
        · rintro ⟨j, hj, rfl⟩
          rcases eq_or_lt_of_le hj.1 with rfl | hgt
          · exact Or.inl rfl
          · exact Or.inr ⟨j, by omega, rfl⟩
  have hfin := hres k 0 hNpos (by omega)
  simp only [Function.iterate_zero_apply, Nat.sub_zero] at hfin
  rw [hfin]
  refine Prod.ext ?_ rfl
  ext e
  simp only [Finset.mem_image, Finset.mem_Ico, mem_bdryOrbitFinset_iff]
  constructor
  · rintro ⟨j, ⟨_, hjN⟩, rfl⟩
    rw [hprev_next j (le_of_lt hjN)]
    by_cases hj0 : j = 0
    · subst hj0; rw [Nat.sub_zero, hNcyc]; exact ⟨d₀, ⟨0, hNpos, rfl⟩, rfl⟩
    · exact ⟨(ProbabilityTheory.bdryNext D)^[N - j] d₀, ⟨N - j, by omega, rfl⟩, rfl⟩
  · rintro ⟨d, ⟨i, hiN, rfl⟩, rfl⟩
    by_cases hi0 : i = 0
    · subst hi0; refine ⟨0, ⟨le_rfl, hNpos⟩, ?_⟩; simp
    · refine ⟨N - i, ⟨Nat.zero_le _, by omega⟩, ?_⟩
      rw [hprev_next (N - i) (by omega), Nat.sub_sub_self (le_of_lt hiN)]

private lemma traceLoopWithTable_point_eq {R : Finset (ℤ × ℤ)} {e₀ : EdgeRecord}
    (he₀ : e₀ ∈ boundaryRecords R) :
    traceLoopWithTable (endpointIncidenceIndex (boundaryRecords R))
        (pointVertex e₀.point) (boundaryRecords R).card (pointVertex e₀.point, e₀) =
      ((bdryOrbitFinset (R.image staggeredToTri) (boundaryRecordToHexDirEdge R e₀)).image
          hexDirEdgeToBoundaryRecord,
        ProbabilityTheory.bdryOrbitLen (R.image staggeredToTri)
          (boundaryRecordToHexDirEdge R e₀)) := by
  classical
  set D := R.image staggeredToTri
  set d₀ := boundaryRecordToHexDirEdge R e₀
  have hd₀ : d₀ ∈ ProbabilityTheory.bdryEdges D := boundaryRecordToHexDirEdge_mem_bdryEdges he₀
  have hsub : bdryOrbitFinset D d₀ ⊆ ProbabilityTheory.bdryEdges D :=
    bdryOrbitFinset_subset_bdryEdges hd₀
  have hN_card : ProbabilityTheory.bdryOrbitLen D d₀ = (bdryOrbitFinset D d₀).card := by
    rw [bdryOrbitFinset_def, Finset.card_image_of_injOn]
    · simp
    · intro i hi j hj heq
      rw [Finset.mem_coe, Finset.mem_range] at hi hj
      exact ProbabilityTheory.bdryOrbit_injOn hd₀ hi hj heq
  have hcard_le : ProbabilityTheory.bdryOrbitLen D d₀ ≤ (boundaryRecords R).card := by
    rw [hN_card]
    calc (bdryOrbitFinset D d₀).card ≤ (ProbabilityTheory.bdryEdges D).card :=
          Finset.card_le_card hsub
      _ = (boundaryRecords R).card := (Fintype.card_coe _ ▸ Fintype.card_coe _ ▸
          Fintype.card_congr (boundaryRecordEquivBdryEdges R).symm)
  have he₀_eq : hexDirEdgeToBoundaryRecord d₀ = e₀ :=
    congrArg Subtype.val ((boundaryRecordEquivBdryEdges R).left_inv ⟨e₀, he₀⟩)
  have hsym := edgeRecordSym2_hexDirEdgeToBoundaryRecord hd₀
  rw [he₀_eq] at hsym
  have hpt : pointVertex e₀.point = roleVertexToHexVertexEquiv.symm d₀.1 ∨
      pointVertex e₀.point = roleVertexToHexVertexEquiv.symm (ProbabilityTheory.hexTarget d₀) := by
    have hmem : pointVertex e₀.point ∈ edgeRecordSym2 e₀ := by simp
    rw [hsym, Sym2.mem_iff] at hmem
    exact hmem
  rcases hpt with hp | hp
  · rw [hp, ← he₀_eq]
    exact traceLoopWithTable_fuel_ge hd₀ hcard_le
  · rw [hp, ← he₀_eq]
    exact traceLoopWithTable_fuel_ge_rev hd₀ hcard_le

theorem traceIndexedCycleEdges_eq_orbit {R : Finset (ℤ × ℤ)} {e₀ : EdgeRecord}
    (he₀ : e₀ ∈ boundaryRecords R) :
    traceIndexedCycleEdges R e₀ =
      (bdryOrbitFinset (R.image staggeredToTri) (boundaryRecordToHexDirEdge R e₀)).image
        hexDirEdgeToBoundaryRecord := by
  simp only [traceIndexedCycleEdges, he₀, ↓reduceIte, traceLoopAux,
    traceLoopWithTable_point_eq he₀]

private lemma traceLoopWithTable_eq_orbit_and_card {R : Finset (ℤ × ℤ)} {e₀ : EdgeRecord}
    (he₀ : e₀ ∈ boundaryRecords R) :
    traceLoopWithTable (buildEndpointIndex (boundaryRecords R)).1
        (pointVertex e₀.point) (boundaryRecords R).card (pointVertex e₀.point, e₀) =
      (traceIndexedCycleEdges R e₀, (traceIndexedCycleEdges R e₀).card) := by
  classical
  have hfun : (buildEndpointIndex (boundaryRecords R)).1 =
      endpointIncidenceIndex (boundaryRecords R) :=
    funext (buildEndpointIndex_apply (boundaryRecords R))
  set D := R.image staggeredToTri
  set d₀ := boundaryRecordToHexDirEdge R e₀
  have hd₀ : d₀ ∈ ProbabilityTheory.bdryEdges D := boundaryRecordToHexDirEdge_mem_bdryEdges he₀
  have hsub : bdryOrbitFinset D d₀ ⊆ ProbabilityTheory.bdryEdges D :=
    bdryOrbitFinset_subset_bdryEdges hd₀
  have hN_card : ProbabilityTheory.bdryOrbitLen D d₀ = (bdryOrbitFinset D d₀).card := by
    rw [bdryOrbitFinset_def, Finset.card_image_of_injOn]
    · simp
    · intro i hi j hj heq
      rw [Finset.mem_coe, Finset.mem_range] at hi hj
      exact ProbabilityTheory.bdryOrbit_injOn hd₀ hi hj heq
  have himg_card : ((bdryOrbitFinset D d₀).image hexDirEdgeToBoundaryRecord).card =
      ProbabilityTheory.bdryOrbitLen D d₀ := by
    rw [Finset.card_image_of_injOn, ← hN_card]
    intro d₁ hd₁ d₂ hd₂ heq
    have h1 := hsub (Finset.mem_coe.mp hd₁)
    have h2 := hsub (Finset.mem_coe.mp hd₂)
    have hbij : (boundaryRecordEquivBdryEdges R).symm ⟨d₁, h1⟩ =
        (boundaryRecordEquivBdryEdges R).symm ⟨d₂, h2⟩ := Subtype.ext heq
    exact congrArg Subtype.val ((boundaryRecordEquivBdryEdges R).symm.injective hbij)
  rw [hfun, traceLoopWithTable_point_eq he₀, traceIndexedCycleEdges_eq_orbit he₀, himg_card]

theorem mem_traceIndexedCycleEdges_self {R : Finset (ℤ × ℤ)} {e₀ : EdgeRecord}
    (he₀ : e₀ ∈ boundaryRecords R) :
    e₀ ∈ traceIndexedCycleEdges R e₀ := by
  rw [traceIndexedCycleEdges_eq_orbit he₀, Finset.mem_image]
  refine ⟨boundaryRecordToHexDirEdge R e₀,
    mem_bdryOrbitFinset_self (boundaryRecordToHexDirEdge_mem_bdryEdges he₀), ?_⟩
  exact congrArg Subtype.val ((boundaryRecordEquivBdryEdges R).left_inv ⟨e₀, he₀⟩)

theorem traceIndexedCycleEdges_subset {R : Finset (ℤ × ℤ)} {e₀ : EdgeRecord}
    (he₀ : e₀ ∈ boundaryRecords R) :
    traceIndexedCycleEdges R e₀ ⊆ boundaryRecords R := by
  rw [traceIndexedCycleEdges_eq_orbit he₀]
  intro e he
  rw [Finset.mem_image] at he
  obtain ⟨d, hd_orb, rfl⟩ := he
  exact hexDirEdgeToBoundaryRecord_mem_boundaryRecords
    (bdryOrbitFinset_subset_bdryEdges (boundaryRecordToHexDirEdge_mem_bdryEdges he₀) hd_orb)

/-- Stage 4 outer loop: repeatedly select an unused boundary record, trace its simple cycle,
mark all edges of that cycle used, and collect the traced cycles. -/
noncomputable def extractIndexedCycles (R : Finset (ℤ × ℤ)) :
    (U : Finset EdgeRecord) → U ⊆ boundaryRecords R → List (Finset EdgeRecord)
  | U, hsub =>
    if hU : U.Nonempty then
      have he₀ : hU.choose ∈ boundaryRecords R := hsub hU.choose_spec
      have _hlt : (U \ traceIndexedCycleEdges R hU.choose).card < U.card :=
        Finset.card_lt_card
          ⟨Finset.sdiff_subset, fun h ↦
            (Finset.mem_sdiff.mp (h hU.choose_spec)).2 (mem_traceIndexedCycleEdges_self he₀)⟩
      traceIndexedCycleEdges R hU.choose ::
        extractIndexedCycles R (U \ traceIndexedCycleEdges R hU.choose)
          (Finset.sdiff_subset.trans hsub)
    else
      []
termination_by U => U.card

/-- Complete Stage 4 cycle extraction starting from all surviving boundary records
$E_\partial(R)$. -/
noncomputable def runIndexedExtraction (R : Finset (ℤ × ℤ)) : List (Finset EdgeRecord) :=
  extractIndexedCycles R (boundaryRecords R) Finset.Subset.rfl

private lemma boundaryRecordToHexDirEdge_hexDirEdgeToBoundaryRecord {R : Finset (ℤ × ℤ)}
    {d : ProbabilityTheory.HexDirEdge}
    (hd : d ∈ ProbabilityTheory.bdryEdges (R.image staggeredToTri)) :
    boundaryRecordToHexDirEdge R (hexDirEdgeToBoundaryRecord d) = d :=
  congrArg Subtype.val ((boundaryRecordEquivBdryEdges R).right_inv ⟨d, hd⟩)

theorem traceIndexedCycleEdges_eq_of_mem {R : Finset (ℤ × ℤ)} {e₀ e₁ : EdgeRecord}
    (he₀ : e₀ ∈ boundaryRecords R) (he₁ : e₁ ∈ traceIndexedCycleEdges R e₀) :
    traceIndexedCycleEdges R e₁ = traceIndexedCycleEdges R e₀ := by
  have he₁R : e₁ ∈ boundaryRecords R := traceIndexedCycleEdges_subset he₀ he₁
  rw [traceIndexedCycleEdges_eq_orbit he₀, Finset.mem_image] at he₁
  obtain ⟨d, hd_orb, rfl⟩ := he₁
  have hd₀ : boundaryRecordToHexDirEdge R e₀ ∈
      ProbabilityTheory.bdryEdges (R.image staggeredToTri) :=
    boundaryRecordToHexDirEdge_mem_bdryEdges he₀
  have hd : d ∈ ProbabilityTheory.bdryEdges (R.image staggeredToTri) :=
    bdryOrbitFinset_subset_bdryEdges hd₀ hd_orb
  rw [traceIndexedCycleEdges_eq_orbit he₁R, traceIndexedCycleEdges_eq_orbit he₀,
    boundaryRecordToHexDirEdge_hexDirEdgeToBoundaryRecord hd,
    bdryOrbitFinset_eq_of_mem hd₀ hd_orb]

theorem traceIndexedCycleEdges_disjoint_of_notMem {R : Finset (ℤ × ℤ)} {e₀ e₁ : EdgeRecord}
    (he₀ : e₀ ∈ boundaryRecords R) (he₁ : e₁ ∈ boundaryRecords R)
    (hnot : e₁ ∉ traceIndexedCycleEdges R e₀) :
    Disjoint (traceIndexedCycleEdges R e₀) (traceIndexedCycleEdges R e₁) := by
  rw [Finset.disjoint_left]
  intro x hx₀ hx₁
  have h0 := traceIndexedCycleEdges_eq_of_mem he₀ hx₀
  have h1 := traceIndexedCycleEdges_eq_of_mem he₁ hx₁
  have heq : traceIndexedCycleEdges R e₁ = traceIndexedCycleEdges R e₀ := h1.symm.trans h0
  exact hnot (heq ▸ mem_traceIndexedCycleEdges_self he₁)

private lemma extractIndexedCycles_spec (R : Finset (ℤ × ℤ))
    (U : Finset EdgeRecord) (hsub : U ⊆ boundaryRecords R)
    (hinv : ∀ e ∈ U, traceIndexedCycleEdges R e ⊆ U) :
    (∀ C ∈ extractIndexedCycles R U hsub, C ⊆ U ∧ C.Nonempty ∧
      ∀ e ∈ C, C = traceIndexedCycleEdges R e) ∧
    (extractIndexedCycles R U hsub).Pairwise Disjoint ∧
    ∀ e ∈ U, ∃! C ∈ extractIndexedCycles R U hsub, e ∈ C := by
  induction hn : U.card using Nat.strong_induction_on generalizing U with
  | ind m ih =>
    unfold extractIndexedCycles
    split_ifs with hU
    · set e₀ := hU.choose
      have he₀U : e₀ ∈ U := hU.choose_spec
      have he₀R : e₀ ∈ boundaryRecords R := hsub he₀U
      set C₀ := traceIndexedCycleEdges R e₀
      have hC₀U : C₀ ⊆ U := hinv e₀ he₀U
      have hC₀_ne : C₀.Nonempty := ⟨e₀, mem_traceIndexedCycleEdges_self he₀R⟩
      set U' := U \ C₀
      have hsub' : U' ⊆ boundaryRecords R := Finset.sdiff_subset.trans hsub
      have hlt : U'.card < m := by
        rw [← hn]
        exact Finset.card_lt_card
          ⟨Finset.sdiff_subset, fun h ↦
            (Finset.mem_sdiff.mp (h he₀U)).2 (mem_traceIndexedCycleEdges_self he₀R)⟩
      have hinv' : ∀ x ∈ U', traceIndexedCycleEdges R x ⊆ U' := by
        intro x hx
        rw [Finset.mem_sdiff] at hx
        intro y hy
        rw [Finset.mem_sdiff]
        refine ⟨hinv x hx.1 hy, fun hyC₀ ↦ ?_⟩
        exact Finset.disjoint_left.mp
          (traceIndexedCycleEdges_disjoint_of_notMem he₀R (hsub hx.1) hx.2) hyC₀ hy
      obtain ⟨h1, h2, h3⟩ := ih U'.card hlt U' hsub' hinv' rfl
      refine ⟨?_, ?_, ?_⟩
      · intro C hC
        rw [List.mem_cons] at hC
        rcases hC with rfl | hC'
        · exact ⟨hC₀U, hC₀_ne, fun e he ↦ (traceIndexedCycleEdges_eq_of_mem he₀R he).symm⟩
        · obtain ⟨hsubC, hneC, horbC⟩ := h1 C hC'
          exact ⟨hsubC.trans Finset.sdiff_subset, hneC, horbC⟩
      · rw [List.pairwise_cons]
        refine ⟨fun C hC ↦ Finset.disjoint_left.mpr fun x hx₀ hxC ↦ ?_, h2⟩
        exact (Finset.mem_sdiff.mp ((h1 C hC).1 hxC)).2 hx₀
      · intro e heU
        by_cases heC₀ : e ∈ C₀
        · refine ⟨C₀, ⟨List.mem_cons_self, heC₀⟩, ?_⟩
          rintro C ⟨hC, heC⟩
          rw [List.mem_cons] at hC
          rcases hC with rfl | hC'
          · rfl
          · exact absurd heC₀ (Finset.mem_sdiff.mp ((h1 C hC').1 heC)).2
        · have heU' : e ∈ U' := Finset.mem_sdiff.mpr ⟨heU, heC₀⟩
          obtain ⟨C', ⟨hC'mem, heC'⟩, hC'uniq⟩ := h3 e heU'
          refine ⟨C', ⟨List.mem_cons_of_mem _ hC'mem, heC'⟩, ?_⟩
          rintro C ⟨hC, heC⟩
          rw [List.mem_cons] at hC
          rcases hC with rfl | hC''
          · exact absurd heC heC₀
          · exact hC'uniq C ⟨hC'', heC⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hU
      subst hU
      simp

/-- **Stage 4 exact cycle partition**: `runIndexedExtraction R` terminates and partitions
`boundaryRecords R` into nonempty, pairwise-disjoint edge-record sets. -/
theorem runIndexedExtraction_partition (R : Finset (ℤ × ℤ)) :
    (∀ C ∈ runIndexedExtraction R, C ⊆ boundaryRecords R ∧ C.Nonempty ∧
      ∀ e ∈ C, C = traceIndexedCycleEdges R e) ∧
    (runIndexedExtraction R).Pairwise Disjoint ∧
    ∀ e ∈ boundaryRecords R, ∃! C ∈ runIndexedExtraction R, e ∈ C :=
  extractIndexedCycles_spec R (boundaryRecords R) Finset.Subset.rfl
    (fun _ he ↦ traceIndexedCycleEdges_subset he)

/-- Surviving boundary edge-record set belonging to a cycle `c` in `boundaryGraph R`. -/
noncomputable def cycleEdgeRecordSet (R : Finset (ℤ × ℤ))
    (c : Σ w : RoleVertex, (boundaryGraph R).Walk w w) : Finset EdgeRecord := by
  classical
  exact (boundaryRecords R).filter fun e ↦ edgeRecordSym2 e ∈ c.2.edgeSet

private lemma traceIndexedCycleEdges_eq_cycleEdgeRecordSet {R : Finset (ℤ × ℤ)} {e₀ : EdgeRecord}
    (he₀ : e₀ ∈ boundaryRecords R) :
    ∃! c ∈ boundaryCycleDecomposition R,
      traceIndexedCycleEdges R e₀ = cycleEdgeRecordSet R c := by
  classical
  set D := R.image staggeredToTri
  set d₀ := boundaryRecordToHexDirEdge R e₀
  have hd₀ : d₀ ∈ ProbabilityTheory.bdryEdges D := boundaryRecordToHexDirEdge_mem_bdryEdges he₀
  obtain ⟨rep, ⟨hrep_mem, hd₀_orb⟩, _⟩ := existsUnique_bdryOrbitRep_mem D hd₀
  have hrep_bdry := bdryOrbitReps_mem_bdryEdges D hrep_mem
  let c₀ : Σ w : RoleVertex, (boundaryGraph R).Walk w w :=
    ⟨roleVertexToHexVertexEquiv.symm rep.1, boundaryWalkFromDirEdge R rep hrep_bdry⟩
  have hc₀_mem : c₀ ∈ boundaryCycleDecomposition R := by
    rw [boundaryCycleDecomposition_def, List.mem_map]
    exact ⟨⟨rep, hrep_mem⟩, List.mem_attach _ _, rfl⟩
  have horb_eq : bdryOrbitFinset D d₀ = bdryOrbitFinset D rep :=
    bdryOrbitFinset_eq_of_mem hrep_bdry hd₀_orb
  have hset_eq : traceIndexedCycleEdges R e₀ = cycleEdgeRecordSet R c₀ := by
    ext e
    rw [traceIndexedCycleEdges_eq_orbit he₀, Finset.mem_image, cycleEdgeRecordSet,
      Finset.mem_filter]
    dsimp only [c₀]
    rw [boundaryWalkFromDirEdge_edgeSet_eq R rep hrep_bdry]
    constructor
    · rintro ⟨d, hd_orb, rfl⟩
      rw [horb_eq] at hd_orb
      exact ⟨hexDirEdgeToBoundaryRecord_mem_boundaryRecords
        (bdryOrbitFinset_subset_bdryEdges hrep_bdry hd_orb), ⟨d, hd_orb, rfl⟩⟩
    · rintro ⟨_, d, hd_orb, heq⟩
      rw [← horb_eq] at hd_orb
      exact ⟨d, hd_orb, edgeRecordSym2_injective heq⟩
  refine ⟨c₀, ⟨hc₀_mem, hset_eq⟩, ?_⟩
  rintro c ⟨hc_mem, hceq⟩
  have he₀_c : edgeRecordSym2 e₀ ∈ c.2.edgeSet := by
    have hmem : e₀ ∈ cycleEdgeRecordSet R c := hceq ▸ mem_traceIndexedCycleEdges_self he₀
    rw [cycleEdgeRecordSet, Finset.mem_filter] at hmem
    exact hmem.2
  have he₀_c₀ : edgeRecordSym2 e₀ ∈ c₀.2.edgeSet := by
    have hmem : e₀ ∈ cycleEdgeRecordSet R c₀ := hset_eq ▸ mem_traceIndexedCycleEdges_self he₀
    rw [cycleEdgeRecordSet, Finset.mem_filter] at hmem
    exact hmem.2
  have hs : edgeRecordSym2 e₀ ∈ (boundaryGraph R).edgeSet := by
    rw [boundaryGraph_def, SimpleGraph.edgeSet_fromEdgeSet]
    exact ⟨⟨e₀, he₀, rfl⟩, not_isDiag_edgeRecordSym2 e₀⟩
  exact (existsUnique_cycle_mem_edgeSet R hs).unique ⟨hc_mem, he₀_c⟩ ⟨hc₀_mem, he₀_c₀⟩

private lemma exists_edge_mem_cycle {R : Finset (ℤ × ℤ)}
    {c : Σ w : RoleVertex, (boundaryGraph R).Walk w w} (hc : c.2.IsCycle) :
    ∃ s, s ∈ c.2.edges := by
  have hpos := hc.three_le_length
  rw [← SimpleGraph.Walk.length_edges] at hpos
  cases he : c.2.edges with
  | nil => rw [he] at hpos; simp at hpos
  | cons s _ => exact ⟨s, by simp⟩

/-- Every cycle extracted by `runIndexedExtraction R` corresponds uniquely to a simple cycle in
`boundaryCycleDecomposition R`, and conversely. -/
theorem runIndexedExtraction_bijection_boundaryCycleDecomposition (R : Finset (ℤ × ℤ)) :
    (∀ C ∈ runIndexedExtraction R, ∃! c ∈ boundaryCycleDecomposition R,
      C = cycleEdgeRecordSet R c) ∧
    (∀ c ∈ boundaryCycleDecomposition R, ∃! C ∈ runIndexedExtraction R,
      C = cycleEdgeRecordSet R c) := by
  classical
  obtain ⟨hpart_sub, _, hpart_uniq⟩ := runIndexedExtraction_partition R
  have hfirst : ∀ C ∈ runIndexedExtraction R, ∃! c ∈ boundaryCycleDecomposition R,
      C = cycleEdgeRecordSet R c := by
    intro C hC
    obtain ⟨hC_sub, ⟨e₀, he₀C⟩, hC_orb⟩ := hpart_sub C hC
    have he₀R : e₀ ∈ boundaryRecords R := hC_sub he₀C
    rw [hC_orb e₀ he₀C]
    exact traceIndexedCycleEdges_eq_cycleEdgeRecordSet he₀R
  refine ⟨hfirst, ?_⟩
  intro c hc
  obtain ⟨s, hs_mem⟩ := exists_edge_mem_cycle (boundaryCycleDecomposition_isCycle R c hc)
  have hs_edgeSet : s ∈ c.2.edgeSet := SimpleGraph.Walk.mem_edgeSet.mpr hs_mem
  have hs_graph : s ∈ (boundaryGraph R).edgeSet := c.2.edges_subset_edgeSet hs_mem
  rw [boundaryGraph_def, SimpleGraph.edgeSet_fromEdgeSet] at hs_graph
  rcases hs_graph.1 with ⟨e₀, he₀R, rfl⟩
  obtain ⟨C₀, ⟨hC₀_mem, he₀C₀⟩, hC₀_uniq⟩ := hpart_uniq e₀ he₀R
  obtain ⟨c', ⟨hc'mem, hC₀_c'⟩, _⟩ := hfirst C₀ hC₀_mem
  have he₀_c' : edgeRecordSym2 e₀ ∈ c'.2.edgeSet := by
    have hm : e₀ ∈ cycleEdgeRecordSet R c' := hC₀_c' ▸ he₀C₀
    rw [cycleEdgeRecordSet, Finset.mem_filter] at hm
    exact hm.2
  have hceq : c' = c := (existsUnique_cycle_mem_edgeSet R
    (c.2.edges_subset_edgeSet hs_mem)).unique ⟨hc'mem, he₀_c'⟩ ⟨hc, hs_edgeSet⟩
  subst hceq
  refine ⟨C₀, ⟨hC₀_mem, hC₀_c'⟩, ?_⟩
  rintro C ⟨hC_mem, hC_c⟩
  have he₀C : e₀ ∈ C := by
    rw [hC_c, cycleEdgeRecordSet, Finset.mem_filter]
    exact ⟨he₀R, hs_edgeSet⟩
  exact hC₀_uniq C ⟨hC_mem, he₀C⟩

/-- The number of cycles extracted by `runIndexedExtraction R` equals
`(boundaryCycleDecomposition R).length`. -/
theorem runIndexedExtraction_length_eq (R : Finset (ℤ × ℤ)) :
    (runIndexedExtraction R).length = (boundaryCycleDecomposition R).length := by
  classical
  obtain ⟨hpart_sub, hpart_disj, _⟩ := runIndexedExtraction_partition R
  obtain ⟨hfirst, hsecond⟩ := runIndexedExtraction_bijection_boundaryCycleDecomposition R
  have hnd_run : (runIndexedExtraction R).Nodup := by
    refine hpart_disj.imp_of_mem fun hC₁ _ hdisj heq ↦ ?_
    subst heq
    obtain ⟨e, he⟩ := (hpart_sub _ hC₁).2.1
    exact Finset.disjoint_left.mp hdisj he he
  have hnd_cyc : (boundaryCycleDecomposition R).Nodup := by
    refine (boundaryCycleDecomposition_pairwise_disjoint_edges R).imp_of_mem
      fun hc₁ _ hdisj heq ↦ ?_
    subst heq
    obtain ⟨s, hs⟩ := exists_edge_mem_cycle (boundaryCycleDecomposition_isCycle R _ hc₁)
    exact Set.disjoint_left.mp hdisj (SimpleGraph.Walk.mem_edgeSet.mpr hs)
      (SimpleGraph.Walk.mem_edgeSet.mpr hs)
  have hle1 : (runIndexedExtraction R).length ≤ (boundaryCycleDecomposition R).length := by
    rw [← List.toFinset_card_of_nodup hnd_run, ← List.toFinset_card_of_nodup hnd_cyc]
    refine Finset.card_le_card_of_injOn (fun C ↦ if h : C ∈ runIndexedExtraction R then
      (hfirst C h).choose else ⟨pointVertex (0, 0), .nil⟩) ?_ ?_
    · intro C hC
      have hC' : C ∈ runIndexedExtraction R := List.mem_toFinset.mp (Finset.mem_coe.mp hC)
      simp only [hC', ↓reduceDIte, Finset.mem_coe, List.mem_toFinset]
      exact (hfirst C hC').choose_spec.1.1
    · intro C₁ hC₁ C₂ hC₂ heq
      have hC₁' : C₁ ∈ runIndexedExtraction R := List.mem_toFinset.mp (Finset.mem_coe.mp hC₁)
      have hC₂' : C₂ ∈ runIndexedExtraction R := List.mem_toFinset.mp (Finset.mem_coe.mp hC₂)
      simp only [hC₁', hC₂', ↓reduceDIte] at heq
      have h1 := (hfirst C₁ hC₁').choose_spec.1.2
      have h2 := (hfirst C₂ hC₂').choose_spec.1.2
      rw [heq] at h1
      exact h1.trans h2.symm
  have hle2 : (boundaryCycleDecomposition R).length ≤ (runIndexedExtraction R).length := by
    rw [← List.toFinset_card_of_nodup hnd_cyc, ← List.toFinset_card_of_nodup hnd_run]
    refine Finset.card_le_card_of_injOn (fun c ↦ if h : c ∈ boundaryCycleDecomposition R then
      (hsecond c h).choose else ∅) ?_ ?_
    · intro c hc
      have hc' : c ∈ boundaryCycleDecomposition R := List.mem_toFinset.mp (Finset.mem_coe.mp hc)
      simp only [hc', ↓reduceDIte, Finset.mem_coe, List.mem_toFinset]
      exact (hsecond c hc').choose_spec.1.1
    · intro c₁ hc₁ c₂ hc₂ heq
      have hc₁' : c₁ ∈ boundaryCycleDecomposition R :=
        List.mem_toFinset.mp (Finset.mem_coe.mp hc₁)
      have hc₂' : c₂ ∈ boundaryCycleDecomposition R :=
        List.mem_toFinset.mp (Finset.mem_coe.mp hc₂)
      simp only [hc₁', hc₂', ↓reduceDIte] at heq
      have h1 := (hsecond c₁ hc₁').choose_spec.1.2
      have h2 := (hsecond c₂ hc₂').choose_spec.1.2
      have hset : cycleEdgeRecordSet R c₁ = cycleEdgeRecordSet R c₂ :=
        h1.symm.trans (heq.trans h2)
      obtain ⟨s, hs⟩ := exists_edge_mem_cycle (boundaryCycleDecomposition_isCycle R c₁ hc₁')
      have hs_graph : s ∈ (boundaryGraph R).edgeSet := c₁.2.edges_subset_edgeSet hs
      rw [boundaryGraph_def, SimpleGraph.edgeSet_fromEdgeSet] at hs_graph
      rcases hs_graph.1 with ⟨e₀, he₀R, rfl⟩
      have he₀_1 : e₀ ∈ cycleEdgeRecordSet R c₁ := by
        rw [cycleEdgeRecordSet, Finset.mem_filter]
        exact ⟨he₀R, SimpleGraph.Walk.mem_edgeSet.mpr hs⟩
      have he₀_2 : e₀ ∈ cycleEdgeRecordSet R c₂ := hset ▸ he₀_1
      rw [cycleEdgeRecordSet, Finset.mem_filter] at he₀_2
      exact (existsUnique_cycle_mem_edgeSet R (c₁.2.edges_subset_edgeSet hs)).unique
        ⟨hc₁', SimpleGraph.Walk.mem_edgeSet.mpr hs⟩ ⟨hc₂', he₀_2.2⟩
  exact le_antisymm hle1 hle2

/-- Instrumented Stage 4 outer loop querying prebuilt endpoint table `tbl`, returning
`(extractedCycles, executedTraversalAndMarkingOps)`. -/
noncomputable def extractCyclesFromTable (tbl : RoleVertex → Finset EdgeRecord)
    (maxFuel : ℕ) (U : Finset EdgeRecord) : List (Finset EdgeRecord) × ℕ :=
  if hU : U.Nonempty then
    let e₀ := hU.choose
    let res := traceLoopWithTable tbl (pointVertex e₀.point) maxFuel (pointVertex e₀.point, e₀)
    let stepOps := res.2 + res.1.card
    let U' := if e₀ ∈ res.1 then U \ res.1 else U.erase e₀
    have _hlt : U'.card < U.card := by
      dsimp only [U']
      split_ifs with hmem
      · exact Finset.card_lt_card
          ⟨Finset.sdiff_subset, fun h ↦ (Finset.mem_sdiff.mp (h hU.choose_spec)).2 hmem⟩
      · exact Finset.card_erase_lt_of_mem hU.choose_spec
    let tail := extractCyclesFromTable tbl maxFuel U'
    (res.1 :: tail.1, stepOps + tail.2)
  else
    ([], 0)
termination_by U.card

private lemma extractCyclesFromTable_spec (R : Finset (ℤ × ℤ))
    (U : Finset EdgeRecord) (hsub : U ⊆ boundaryRecords R)
    (hinv : ∀ e ∈ U, traceIndexedCycleEdges R e ⊆ U) :
    (extractCyclesFromTable (buildEndpointIndex (boundaryRecords R)).1
        (boundaryRecords R).card U).1 = extractIndexedCycles R U hsub ∧
    (extractCyclesFromTable (buildEndpointIndex (boundaryRecords R)).1
        (boundaryRecords R).card U).2 = 2 * U.card ∧
    ((extractCyclesFromTable (buildEndpointIndex (boundaryRecords R)).1
        (boundaryRecords R).card U).1.map Finset.card).sum = U.card := by
  induction hn : U.card using Nat.strong_induction_on generalizing U with
  | ind m ih =>
    unfold extractCyclesFromTable extractIndexedCycles
    split_ifs with hU
    · set e₀ := hU.choose
      have he₀U : e₀ ∈ U := hU.choose_spec
      have he₀R : e₀ ∈ boundaryRecords R := hsub he₀U
      set C₀ := traceIndexedCycleEdges R e₀
      have hloop := traceLoopWithTable_eq_orbit_and_card he₀R
      have hmem : e₀ ∈ C₀ := mem_traceIndexedCycleEdges_self he₀R
      have hC₀U : C₀ ⊆ U := hinv e₀ he₀U
      set U' := U \ C₀
      have hsub' : U' ⊆ boundaryRecords R := Finset.sdiff_subset.trans hsub
      have hlt : U'.card < m := by
        rw [← hn]
        exact Finset.card_lt_card
          ⟨Finset.sdiff_subset, fun h ↦ (Finset.mem_sdiff.mp (h he₀U)).2 hmem⟩
      have hinv' : ∀ x ∈ U', traceIndexedCycleEdges R x ⊆ U' := by
        intro x hx
        rw [Finset.mem_sdiff] at hx
        intro y hy
        rw [Finset.mem_sdiff]
        refine ⟨hinv x hx.1 hy, fun hyC₀ ↦ ?_⟩
        exact Finset.disjoint_left.mp
          (traceIndexedCycleEdges_disjoint_of_notMem he₀R (hsub hx.1) hx.2) hyC₀ hy
      have htail := ih U'.card hlt U' hsub' hinv' rfl
      have hcard_split : U'.card + C₀.card = U.card := by
        rw [← Finset.card_union_of_disjoint disjoint_sdiff_self_left,
          Finset.sdiff_union_of_subset hC₀U]
      have hloop' :
          traceLoopWithTable (buildEndpointIndex (boundaryRecords R)).1
            (pointVertex e₀.point) (boundaryRecords R).card (pointVertex e₀.point, e₀) =
          (C₀, C₀.card) := hloop
      have hU'_eq : (if e₀ ∈
          (traceLoopWithTable (buildEndpointIndex (boundaryRecords R)).1
            (pointVertex e₀.point) (boundaryRecords R).card (pointVertex e₀.point, e₀)).1 then
          U \ (traceLoopWithTable (buildEndpointIndex (boundaryRecords R)).1
            (pointVertex e₀.point) (boundaryRecords R).card (pointVertex e₀.point, e₀)).1
          else U.erase e₀) = U' := by
        rw [hloop']
        simp [hmem, U']
      dsimp only
      rw [hU'_eq, hloop']
      dsimp only
      refine ⟨congrArg (C₀ :: ·) htail.1, ?_, ?_⟩
      · rw [htail.2.1]; omega
      · simp only [List.map_cons, List.sum_cons, htail.2.2]; omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hU
      subst hU
      simp only [Finset.card_empty] at hn
      subst hn
      simp

/-- Unified end-to-end 4-stage indexed extraction pipeline returning
`(cycles, dictionaryOps, incidenceOps, traversalOps, peakSpace)` from a list of cells. -/
noncomputable def runIndexedExtractionPipeline (cells : List (ℤ × ℤ)) :
    List (Finset EdgeRecord) × ℕ × ℕ × ℕ × ℕ :=
  let dictRes := indexedDictionaryWithTrace cells
  let idxRes := buildEndpointIndex dictRes.1
  let cycRes := extractCyclesFromTable idxRes.1 dictRes.1.card dictRes.1
  let peakSpace :=
    max dictRes.2.2
      (endpointIndexEntries dictRes.1 idxRes.1 + (cycRes.1.map Finset.card).sum)
  (cycRes.1, dictRes.2.1, idxRes.2, cycRes.2, peakSpace)

/-- Stage 1--2 executed dictionary operation count from `indexedDictionaryWithTrace`. -/
def indexedDictionaryOps (cells : List (ℤ × ℤ)) : ℕ :=
  (indexedDictionaryWithTrace cells).2.1

/-- Stage 3 executed endpoint-incidence insertion count from `buildEndpointIndex`. -/
def indexedIncidenceOps (cells : List (ℤ × ℤ)) : ℕ :=
  (buildEndpointIndex (indexedDictionaryWithTrace cells).1).2

/-- Stage 4 executed boundary-cycle traversal and edge-marking count from
`extractCyclesFromTable`. -/
noncomputable def indexedTraversalOps (cells : List (ℤ × ℤ)) : ℕ :=
  let dict := (indexedDictionaryWithTrace cells).1
  (extractCyclesFromTable (buildEndpointIndex dict).1 dict.card dict).2

/-- Total executed primitive operations across Stages 1--4 of `runIndexedExtractionPipeline`. -/
noncomputable def indexedTotalOperations (cells : List (ℤ × ℤ)) : ℕ :=
  indexedDictionaryOps cells + indexedIncidenceOps cells + indexedTraversalOps cells

/-- Peak live entries across Stages 1--4 of `runIndexedExtractionPipeline` (max of live Stages 1--2
dictionary peak and Stages 3--4 endpoint-index entries plus output cycle edges). -/
noncomputable def indexedPeakSpace (cells : List (ℤ × ℤ)) : ℕ :=
  (runIndexedExtractionPipeline cells).2.2.2.2

theorem runIndexedExtractionPipeline_cycles_eq {cells : List (ℤ × ℤ)} (hnd : cells.Nodup) :
    (runIndexedExtractionPipeline cells).1 = runIndexedExtraction cells.toFinset := by
  have hdict : (indexedDictionaryWithTrace cells).1 = boundaryRecords cells.toFinset := by
    rw [indexedDictionaryWithTrace_fst, indexedDictionaryStage_eq_boundaryRecords hnd]
  simp only [runIndexedExtractionPipeline, runIndexedExtraction]
  rw [hdict]
  exact (extractCyclesFromTable_spec cells.toFinset (boundaryRecords cells.toFinset)
    Finset.Subset.rfl (fun _ he ↦ traceIndexedCycleEdges_subset he)).1

theorem indexedDictionaryOps_eq (cells : List (ℤ × ℤ)) :
    indexedDictionaryOps cells = 6 * cells.length :=
  indexedDictionaryWithTrace_ops cells

theorem indexedIncidenceOps_eq {cells : List (ℤ × ℤ)} (hnd : cells.Nodup) :
    indexedIncidenceOps cells = 2 * (boundaryRecords cells.toFinset).card := by
  have hdict : (indexedDictionaryWithTrace cells).1 = boundaryRecords cells.toFinset := by
    rw [indexedDictionaryWithTrace_fst, indexedDictionaryStage_eq_boundaryRecords hnd]
  rw [indexedIncidenceOps, hdict, buildEndpointIndex_ops]

theorem indexedTraversalOps_eq {cells : List (ℤ × ℤ)} (hnd : cells.Nodup) :
    indexedTraversalOps cells = 2 * (boundaryRecords cells.toFinset).card := by
  have hdict : (indexedDictionaryWithTrace cells).1 = boundaryRecords cells.toFinset := by
    rw [indexedDictionaryWithTrace_fst, indexedDictionaryStage_eq_boundaryRecords hnd]
  rw [indexedTraversalOps, hdict]
  exact (extractCyclesFromTable_spec cells.toFinset (boundaryRecords cells.toFinset)
    Finset.Subset.rfl (fun _ he ↦ traceIndexedCycleEdges_subset he)).2.1

theorem indexedTotalOperations_eq {cells : List (ℤ × ℤ)} (hnd : cells.Nodup) :
    indexedTotalOperations cells =
      6 * cells.length + 4 * (boundaryRecords cells.toFinset).card := by
  rw [indexedTotalOperations, indexedDictionaryOps_eq, indexedIncidenceOps_eq hnd,
    indexedTraversalOps_eq hnd]
  omega

/-- Linear $O(n + b) = O(n)$ operation bound for the executed four-stage indexed algorithm. -/
theorem indexedTotalOperations_le_linear {cells : List (ℤ × ℤ)} (hnd : cells.Nodup) :
    indexedTotalOperations cells ≤ 30 * cells.length := by
  rw [indexedTotalOperations_eq hnd]
  have hb := card_boundaryRecords_le cells.toFinset
  have hcard : cells.toFinset.card ≤ cells.length := List.toFinset_card_le cells
  omega

/-- Linear $O(n)$ peak-space bound for the executed four-stage indexed algorithm. -/
theorem indexedPeakSpace_le_linear {cells : List (ℤ × ℤ)} (hnd : cells.Nodup) :
    indexedPeakSpace cells ≤ 18 * cells.length := by
  have hdict : (indexedDictionaryWithTrace cells).1 = boundaryRecords cells.toFinset := by
    rw [indexedDictionaryWithTrace_fst, indexedDictionaryStage_eq_boundaryRecords hnd]
  have hpeak : (indexedDictionaryWithTrace cells).2.2 ≤ 6 * cells.length :=
    indexedDictionaryWithTrace_peak cells
  have hspec := extractCyclesFromTable_spec cells.toFinset (boundaryRecords cells.toFinset)
    Finset.Subset.rfl (fun _ he ↦ traceIndexedCycleEdges_subset he)
  have hentry : endpointIndexEntries (boundaryRecords cells.toFinset)
      (buildEndpointIndex (boundaryRecords cells.toFinset)).1 =
      2 * (boundaryRecords cells.toFinset).card :=
    endpointIndexEntries_buildEndpointIndex _
  have hb := card_boundaryRecords_le cells.toFinset
  have hcard : cells.toFinset.card ≤ cells.length := List.toFinset_card_le cells
  rw [indexedPeakSpace, runIndexedExtractionPipeline]
  dsimp only
  rw [hdict, hentry, hspec.2.2]
  omega

/-- **Indexed extraction correctness and complexity**: for every
duplicate-free list of selected cells `cells` (`R = cells.toFinset`), the unified four-stage
pipeline `runIndexedExtractionPipeline cells` terminates, computes `boundaryRecords R` exactly,
extracts cycles identical to `runIndexedExtraction R` in one-to-one correspondence with
`boundaryCycleDecomposition R`, and executes in at most `30 * cells.length` ($O(n + b) = O(n)$)
primitive operations and `18 * cells.length` ($O(n)$) peak space. -/
theorem extractIndexedCycles_terminates_and_exact {cells : List (ℤ × ℤ)} (hnd : cells.Nodup) :
    indexedDictionaryStage cells = boundaryRecords cells.toFinset ∧
    (runIndexedExtractionPipeline cells).1 = runIndexedExtraction cells.toFinset ∧
    (∀ C ∈ (runIndexedExtractionPipeline cells).1,
      ∃! c ∈ boundaryCycleDecomposition cells.toFinset,
        C = cycleEdgeRecordSet cells.toFinset c) ∧
    (∀ c ∈ boundaryCycleDecomposition cells.toFinset,
      ∃! C ∈ (runIndexedExtractionPipeline cells).1,
        C = cycleEdgeRecordSet cells.toFinset c) ∧
    (runIndexedExtractionPipeline cells).1.length =
      (boundaryCycleDecomposition cells.toFinset).length ∧
    indexedTotalOperations cells ≤ 30 * cells.length ∧
    indexedPeakSpace cells ≤ 18 * cells.length := by
  have hcyc := runIndexedExtractionPipeline_cycles_eq hnd
  rw [hcyc]
  exact ⟨indexedDictionaryStage_eq_boundaryRecords hnd,
    rfl,
    (runIndexedExtraction_bijection_boundaryCycleDecomposition cells.toFinset).1,
    (runIndexedExtraction_bijection_boundaryCycleDecomposition cells.toFinset).2,
    runIndexedExtraction_length_eq cells.toFinset,
    indexedTotalOperations_le_linear hnd,
    indexedPeakSpace_le_linear hnd⟩

end IncidenceIndexAndTraversal

end Papers.arxiv_2610_25451
