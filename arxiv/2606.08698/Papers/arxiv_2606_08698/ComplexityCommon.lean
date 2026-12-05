module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yushan Li, "Quotient Admission Algorithms
   for Witness-Supported Graph Windows", arXiv:2606.08698, https://arxiv.org/abs/2606.08698.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_08698.Algorithms
public import Cslib.Algorithms.Lean.TimeM

/-!
# Explicit Encodings, Hypergraph Scan, and Bucket Validation for Complexity Analysis

Shared encoding definitions, `TimeM ℕ`-instrumented hypergraph incidence scan, key equality, and
bucket validation/admission phases used in the proof of Theorem 3 (`thm:complexity`, Section 6)
of Yushan Li, "Quotient Admission Algorithms for Witness-Supported Graph Windows"
(`arXiv:2606.08698`).
-/

public section

namespace Papers.arxiv_2606_08698

open Cslib.Algorithms.Lean (TimeM)

section EncodedInputs

/-- An explicitly encoded graph-window row for complexity analysis (Theorem 3): evidence vector
as a symbol list `List α`, semantic label, candidate token, and explicit hyperedge vertex lists. -/
@[ext]
structure EncodedRow (α V : Type) where
  /-- Explicitly encoded evidence vector `e(r)`. -/
  evidence : List α
  /-- Semantic label `ℓ(r)`. -/
  label : SemanticLabel
  /-- Distinguished candidate token `q_r`. -/
  candidate : V
  /-- Explicitly encoded hyperedges `W ∈ W_r` as vertex lists. -/
  edges : List (List V)
  /-- Certificate admissibility `adm_cert(r)`. -/
  certAdm : Bool
  /-- Residual support compatibility `κ(r)`. -/
  resCompat : Bool
  /-- Residual admissibility `adm_res(r)`. -/
  resAdm : Bool

/-- Number of rows `n = |R|`. -/
@[expose]
def numRows {α V : Type} (rows : List (EncodedRow α V)) : ℕ :=
  rows.length

/-- Total evidence encoding length `B = ∑_{r ∈ R} |e(r)|`. -/
@[expose]
def totalEvidenceLen {α V : Type} (rows : List (EncodedRow α V)) : ℕ :=
  (rows.map (fun r ↦ r.evidence.length)).sum

/-- `totalEvidenceLen rows` equals the sum of row evidence lengths. -/
theorem totalEvidenceLen_eq_sum {α V : Type} (rows : List (EncodedRow α V)) :
    totalEvidenceLen rows = (rows.map (fun r ↦ r.evidence.length)).sum := by
  rfl

/-- Hyperedge incidence size `∑_{W ∈ W_r} |W|` of a single encoded row. -/
@[expose]
def rowIncidenceSize {α V : Type} (r : EncodedRow α V) : ℕ :=
  (r.edges.map List.length).sum

/-- Total hyperedge incidence size `I = ∑_{r ∈ R} ∑_{W ∈ W_r} |W|`. -/
@[expose]
def totalIncidenceSize {α V : Type} (rows : List (EncodedRow α V)) : ℕ :=
  (rows.map rowIncidenceSize).sum

/-- Maximum evidence encoding length `L = max_{r ∈ R} |e(r)|` (0 on empty input). -/
@[expose]
def maxEvidenceLen {α V : Type} (rows : List (EncodedRow α V)) : ℕ :=
  rows.foldl (fun m r ↦ max m r.evidence.length) 0

/-- Set-system condition on explicitly encoded hyperedge lists: since `W_r` is a set of
hyperedges, the empty hyperedge `∅` appears at most once in `r.edges` for every row `r`. -/
@[expose]
def HasSetSystemEdges {α V : Type} (rows : List (EncodedRow α V)) : Prop :=
  ∀ r ∈ rows, (r.edges.filter List.isEmpty).length ≤ 1

/-- Characterization of `HasSetSystemEdges`. -/
theorem hasSetSystemEdges_iff {α V : Type} {rows : List (EncodedRow α V)} :
    HasSetSystemEdges rows ↔ ∀ r ∈ rows, (r.edges.filter List.isEmpty).length ≤ 1 :=
  Iff.rfl

/-- Any duplicate-free hyperedge list satisfies the set-system empty-edge bound. -/
theorem filter_isEmpty_length_le_one_of_nodup {V : Type} {edges : List (List V)}
    (hnd : edges.Nodup) : (edges.filter List.isEmpty).length ≤ 1 := by
  have hnd' : (edges.filter List.isEmpty).Nodup := hnd.filter _
  cases h : edges.filter List.isEmpty with
  | nil => simp
  | cons a rest =>
    cases rest with
    | nil => simp
    | cons b tl =>
      exfalso
      rw [h] at hnd'
      have ha : a.isEmpty = true := (List.mem_filter.mp (h ▸ List.mem_cons_self)).2
      have hb : b.isEmpty = true :=
        (List.mem_filter.mp (h ▸ List.mem_cons_of_mem a List.mem_cons_self)).2
      have hab : a = b := (List.isEmpty_iff.mp ha).trans (List.isEmpty_iff.mp hb).symm
      exact (List.nodup_cons.mp hnd').1 (hab ▸ List.mem_cons_self)

/-- Any encoded row list whose rows have duplicate-free hyperedge lists satisfies
`HasSetSystemEdges`. -/
theorem hasSetSystemEdges_of_nodup {α V : Type} {rows : List (EncodedRow α V)}
    (hnd : ∀ r ∈ rows, r.edges.Nodup) : HasSetSystemEdges rows :=
  fun r hr ↦ filter_isEmpty_length_le_one_of_nodup (hnd r hr)

/-- When `edges` contains at most one empty hyperedge, `edges.length ≤ ∑_{W ∈ edges} |W| + 1`. -/
theorem edges_length_le_incidence_add_one {V : Type} {edges : List (List V)}
    (h : (edges.filter List.isEmpty).length ≤ 1) :
    edges.length ≤ (edges.map List.length).sum + 1 := by
  have hsplit : ∀ l : List (List V),
      l.length ≤ (l.map List.length).sum + (l.filter List.isEmpty).length := by
    intro l
    induction l with
    | nil => simp
    | cons w ws ih =>
      cases w with
      | nil => simp only [List.length_cons, List.map_cons, List.length_nil, List.sum_cons,
          zero_add, List.filter_cons_of_pos (by simp : ([] : List V).isEmpty = true)]; omega
      | cons x xs =>
        simp only [List.length_cons, List.map_cons, List.sum_cons,
          List.filter_cons_of_neg (by simp : ¬ ((x :: xs).isEmpty = true))]
        omega
  exact (hsplit edges).trans (Nat.add_le_add_left h _)

/-- Every row's evidence length is bounded by `maxEvidenceLen rows`. -/
theorem evidence_length_le_maxEvidenceLen {α V : Type} {rows : List (EncodedRow α V)}
    {r : EncodedRow α V} (hr : r ∈ rows) :
    r.evidence.length ≤ maxEvidenceLen rows := by
  have hgen : ∀ (l : List (EncodedRow α V)) (init : ℕ),
      init ≤ l.foldl (fun m x ↦ max m x.evidence.length) init ∧
      ∀ x ∈ l, x.evidence.length ≤ l.foldl (fun m y ↦ max m y.evidence.length) init := by
    intro l
    induction l with
    | nil => intro init; exact ⟨le_rfl, by simp⟩
    | cons hd tl ih =>
      intro init
      rcases ih (max init hd.evidence.length) with ⟨h1, h2⟩
      refine ⟨(le_max_left _ _).trans h1, ?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | htl
      · exact (le_max_right _ _).trans h1
      · exact h2 x htl
  exact (hgen rows 0).2 r hr

/-- `B ≤ n * L`. -/
theorem totalEvidenceLen_le_numRows_mul_maxEvidenceLen {α V : Type}
    (rows : List (EncodedRow α V)) :
    totalEvidenceLen rows ≤ numRows rows * maxEvidenceLen rows := by
  have hgen : ∀ (l : List (EncodedRow α V)) (L : ℕ),
      (∀ r ∈ l, r.evidence.length ≤ L) →
      (l.map (fun r ↦ r.evidence.length)).sum ≤ l.length * L := by
    intro l L hL
    induction l with
    | nil => simp
    | cons hd tl ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
      have h1 := hL hd List.mem_cons_self
      have h2 := ih (fun r hr ↦ hL r (List.mem_cons_of_mem hd hr))
      omega
  exact hgen rows (maxEvidenceLen rows) (fun _ hr ↦ evidence_length_le_maxEvidenceLen hr)

/-- Convert an `EncodedRow` to a `WitnessHypergraph V`. -/
def EncodedRow.toWitnessHypergraph {α V : Type} [DecidableEq V] (r : EncodedRow α V) :
    WitnessHypergraph V where
  vertices := insert r.candidate r.edges.flatten.toFinset
  edges := (r.edges.map List.toFinset).toFinset
  candidate := r.candidate
  candidate_mem := Finset.mem_insert_self _ _
  edge_subset := by
    intro W hW x hx
    simp only [List.mem_toFinset, List.mem_map] at hW
    rcases hW with ⟨w, hw, rfl⟩
    have hx' : x ∈ w := List.mem_toFinset.mp hx
    exact Finset.mem_insert_of_mem (List.mem_toFinset.mpr (List.mem_flatten.mpr ⟨w, hw, hx'⟩))

/-- The support predicate `supp` of `r.toWitnessHypergraph` equals `r.edges.any (!·.isEmpty)`. -/
theorem EncodedRow.supp_toWitnessHypergraph {α V : Type} [DecidableEq V] (r : EncodedRow α V) :
    r.toWitnessHypergraph.supp = r.edges.any (fun w ↦ !w.isEmpty) := by
  apply Bool.eq_iff_iff.mpr
  rw [WitnessHypergraph.supp_eq_true_iff, List.any_eq_true]
  constructor
  · rintro ⟨x, hx⟩
    rcases WitnessHypergraph.mem_supportSurface_iff.mp hx with ⟨W, hW, hxW⟩
    simp only [EncodedRow.toWitnessHypergraph, List.mem_toFinset, List.mem_map] at hW
    rcases hW with ⟨w, hw, rfl⟩
    have hxw : x ∈ w := List.mem_toFinset.mp hxW
    refine ⟨w, hw, ?_⟩
    cases w with
    | nil => cases hxw
    | cons _ _ => rfl
  · rintro ⟨w, hw, hne⟩
    cases w with
    | nil => simp at hne
    | cons x xs =>
      refine ⟨x, WitnessHypergraph.mem_supportSurface_iff.mpr ⟨(x :: xs).toFinset, ?_, ?_⟩⟩
      · simp only [EncodedRow.toWitnessHypergraph, List.mem_toFinset, List.mem_map]
        exact ⟨x :: xs, hw, rfl⟩
      · exact List.mem_toFinset.mpr List.mem_cons_self

/-- The participation predicate `part` of `r.toWitnessHypergraph` equals
`r.edges.any (decide (r.candidate ∈ ·))`. -/
theorem EncodedRow.partic_toWitnessHypergraph {α V : Type} [DecidableEq V] (r : EncodedRow α V) :
    r.toWitnessHypergraph.partic = r.edges.any (fun w ↦ decide (r.candidate ∈ w)) := by
  apply Bool.eq_iff_iff.mpr
  rw [WitnessHypergraph.partic_eq_true_iff, WitnessHypergraph.candidateSupportSurface_nonempty_iff,
    List.any_eq_true]
  constructor
  · rintro ⟨W, hW, hqW⟩
    simp only [EncodedRow.toWitnessHypergraph, List.mem_toFinset, List.mem_map] at hW hqW
    rcases hW with ⟨w, hw, rfl⟩
    exact ⟨w, hw, decide_eq_true (List.mem_toFinset.mp hqW)⟩
  · rintro ⟨w, hw, hq⟩
    refine ⟨w.toFinset, ?_, List.mem_toFinset.mpr (of_decide_eq_true hq)⟩
    simp only [EncodedRow.toWitnessHypergraph, List.mem_toFinset, List.mem_map]
    exact ⟨w, hw, rfl⟩

/-- Convert a list of encoded rows into a `QuotientAdmissionInput` on `Fin rows.length`. -/
@[expose]
def toQuotientAdmissionInput {α V : Type} [DecidableEq V] (rows : List (EncodedRow α V)) :
    QuotientAdmissionInput (Fin rows.length) (List α) V where
  evidence i := rows[i].evidence
  label i := rows[i].label
  hypergraph i := rows[i].toWitnessHypergraph
  certAdm i := rows[i].certAdm
  resCompat i := rows[i].resCompat
  resAdm i := rows[i].resAdm

/-- Evidence map of `toQuotientAdmissionInput rows`. -/
theorem toQuotientAdmissionInput_evidence {α V : Type} [DecidableEq V]
    (rows : List (EncodedRow α V)) (i : Fin rows.length) :
    (toQuotientAdmissionInput rows).evidence i = rows[i].evidence :=
  rfl

/-- Semantic labeling of `toQuotientAdmissionInput rows`. -/
theorem toQuotientAdmissionInput_label {α V : Type} [DecidableEq V]
    (rows : List (EncodedRow α V)) (i : Fin rows.length) :
    (toQuotientAdmissionInput rows).label i = rows[i].label :=
  rfl

/-- Witness-support hypergraph of `toQuotientAdmissionInput rows`. -/
theorem toQuotientAdmissionInput_hypergraph {α V : Type} [DecidableEq V]
    (rows : List (EncodedRow α V)) (i : Fin rows.length) :
    (toQuotientAdmissionInput rows).hypergraph i = rows[i].toWitnessHypergraph :=
  rfl

/-- Certificate admissibility predicate of `toQuotientAdmissionInput rows`. -/
theorem toQuotientAdmissionInput_certAdm {α V : Type} [DecidableEq V]
    (rows : List (EncodedRow α V)) (i : Fin rows.length) :
    (toQuotientAdmissionInput rows).certAdm i = rows[i].certAdm :=
  rfl

/-- Residual support compatibility predicate of `toQuotientAdmissionInput rows`. -/
theorem toQuotientAdmissionInput_resCompat {α V : Type} [DecidableEq V]
    (rows : List (EncodedRow α V)) (i : Fin rows.length) :
    (toQuotientAdmissionInput rows).resCompat i = rows[i].resCompat :=
  rfl

/-- Residual admissibility predicate of `toQuotientAdmissionInput rows`. -/
theorem toQuotientAdmissionInput_resAdm {α V : Type} [DecidableEq V]
    (rows : List (EncodedRow α V)) (i : Fin rows.length) :
    (toQuotientAdmissionInput rows).resAdm i = rows[i].resAdm :=
  rfl

end EncodedInputs

section ScannedRowsAndIncidenceScan

/-- A row after scanning its witness-support hypergraph for `(supp, part)`. -/
@[ext]
structure ScannedRow (α : Type) where
  /-- Index of the row in the input list. -/
  rowIdx : ℕ
  /-- Explicit evidence vector `e(r)`. -/
  evidence : List α
  /-- Semantic label `ℓ(r)`. -/
  label : SemanticLabel
  /-- Scanned support value `supp(r)`. -/
  suppVal : Bool
  /-- Scanned candidate participation value `part(r)`. -/
  particVal : Bool
  /-- Certificate admissibility `adm_cert(r)`. -/
  certAdmVal : Bool
  /-- Residual support compatibility `κ(r)`. -/
  resCompatVal : Bool
  /-- Residual admissibility `adm_res(r)`. -/
  resAdmVal : Bool
  deriving DecidableEq

/-- `TimeM ℕ`-instrumented scan of one hyperedge `w` checking nonemptiness and membership of `q`. -/
def scanEdgeM {V : Type} [DecidableEq V] (q : V) : List V → TimeM ℕ (Bool × Bool)
  | [] => do
      TimeM.tick 1
      pure (false, false)
  | v :: vs => do
      TimeM.tick 1
      let (_, hasQ) ← scanEdgeM q vs
      pure (true, decide (v = q) || hasQ)

private theorem scanEdgeM_ret {V : Type} [DecidableEq V] (q : V) (w : List V) :
    (scanEdgeM q w).ret = (!w.isEmpty, decide (q ∈ w)) := by
  induction w with
  | nil => simp [scanEdgeM]
  | cons v vs ih =>
    simp only [scanEdgeM, TimeM.ret_bind, TimeM.ret_pure, ih,
      List.isEmpty_cons, Bool.not_false, List.mem_cons, Prod.mk.injEq, true_and]
    by_cases h : v = q
    · subst h; simp
    · simp [h, Ne.symm h]

private theorem scanEdgeM_time {V : Type} [DecidableEq V] (q : V) (w : List V) :
    (scanEdgeM q w).time = w.length + 1 := by
  induction w with
  | nil => simp [scanEdgeM]
  | cons v vs ih =>
    simp only [scanEdgeM, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, ih, List.length_cons]
    omega

/-- `TimeM ℕ`-instrumented scan of all hyperedges of a row computing `(supp(r), part(r))`. -/
def scanHypergraphM {V : Type} [DecidableEq V] (q : V) :
    List (List V) → TimeM ℕ (Bool × Bool)
  | [] => do
      TimeM.tick 1
      pure (false, false)
  | w :: ws => do
      let (s1, p1) ← scanEdgeM q w
      let (s2, p2) ← scanHypergraphM q ws
      pure (s1 || s2, p1 || p2)

/-- Functional correctness of `scanHypergraphM`: returns `(r.toWitnessHypergraph.supp,
r.toWitnessHypergraph.partic)`. -/
theorem scanHypergraphM_ret {α V : Type} [DecidableEq V] (r : EncodedRow α V) :
    (scanHypergraphM r.candidate r.edges).ret =
      (r.toWitnessHypergraph.supp, r.toWitnessHypergraph.partic) := by
  rw [r.supp_toWitnessHypergraph, r.partic_toWitnessHypergraph]
  induction r.edges with
  | nil => simp [scanHypergraphM]
  | cons w ws ih =>
    simp only [scanHypergraphM, TimeM.ret_bind, TimeM.ret_pure, scanEdgeM_ret, ih,
      List.any_cons]

/-- Exact time cost of `scanHypergraphM`: `∑_{W ∈ W_r} |W| + |W_r| + 1`. -/
theorem scanHypergraphM_time {V : Type} [DecidableEq V] (q : V) (edges : List (List V)) :
    (scanHypergraphM q edges).time = (edges.map List.length).sum + edges.length + 1 := by
  induction edges with
  | nil => simp [scanHypergraphM]
  | cons w ws ih =>
    simp only [scanHypergraphM, TimeM.time_bind, TimeM.time_pure, scanEdgeM_time, ih,
      List.map_cons, List.sum_cons, List.length_cons]
    omega

/-- Scan all encoded rows in sequence, indexing them from `idx`. -/
def scanRowsAuxM {α V : Type} [DecidableEq V] :
    ℕ → List (EncodedRow α V) → TimeM ℕ (List (ScannedRow α))
  | _, [] => do
      TimeM.tick 1
      pure []
  | idx, r :: rs => do
      let (s, p) ← scanHypergraphM r.candidate r.edges
      let tl ← scanRowsAuxM (idx + 1) rs
      pure ({ rowIdx := idx
              evidence := r.evidence
              label := r.label
              suppVal := s
              particVal := p
              certAdmVal := r.certAdm
              resCompatVal := r.resCompat
              resAdmVal := r.resAdm } :: tl)

/-- `TimeM ℕ`-instrumented hypergraph scan over all rows (Phase 1 of `BuildAtoms`). -/
def scanAllRowsM {α V : Type} [DecidableEq V] (rows : List (EncodedRow α V)) :
    TimeM ℕ (List (ScannedRow α)) :=
  scanRowsAuxM 0 rows

/-- `scanRowsAuxM` preserves list length. -/
theorem scanRowsAuxM_ret_length {α V : Type} [DecidableEq V]
    (idx : ℕ) (rows : List (EncodedRow α V)) :
    (scanRowsAuxM idx rows).ret.length = rows.length := by
  induction rows generalizing idx with
  | nil => simp [scanRowsAuxM]
  | cons r rs ih => simp [scanRowsAuxM, ih]

/-- `scanAllRowsM` preserves list length. -/
theorem scanAllRowsM_ret_length {α V : Type} [DecidableEq V]
    (rows : List (EncodedRow α V)) :
    (scanAllRowsM rows).ret.length = rows.length :=
  scanRowsAuxM_ret_length 0 rows

private theorem scanRowsAuxM_ret_getElem {α V : Type} [DecidableEq V]
    (idx : ℕ) (rows : List (EncodedRow α V)) (i : ℕ) (hi : i < rows.length) :
    (scanRowsAuxM idx rows).ret[i]'(by rw [scanRowsAuxM_ret_length]; exact hi) =
      { rowIdx := idx + i
        evidence := rows[i].evidence
        label := rows[i].label
        suppVal := rows[i].toWitnessHypergraph.supp
        particVal := rows[i].toWitnessHypergraph.partic
        certAdmVal := rows[i].certAdm
        resCompatVal := rows[i].resCompat
        resAdmVal := rows[i].resAdm } := by
  induction rows generalizing idx i with
  | nil => cases hi
  | cons r rs ih =>
    cases i with
    | zero =>
      simp [scanRowsAuxM, scanHypergraphM_ret]
    | succ k =>
      have hk : k < rs.length := Nat.lt_of_succ_lt_succ hi
      have hrec := ih (idx + 1) k hk
      simp only [scanRowsAuxM, TimeM.ret_bind, TimeM.ret_pure, List.getElem_cons_succ, hrec]
      congr 1
      omega

/-- Exact specification of `scanAllRowsM`: returns one `ScannedRow` per input row with exact
`(supp, part)` derived from `toWitnessHypergraph`. -/
theorem scanAllRowsM_ret_getElem {α V : Type} [DecidableEq V]
    (rows : List (EncodedRow α V)) (i : Fin rows.length) :
    (scanAllRowsM rows).ret[i.1]'(by rw [scanAllRowsM, scanRowsAuxM_ret_length]; exact i.2) =
      { rowIdx := i.1
        evidence := rows[i].evidence
        label := rows[i].label
        suppVal := rows[i].toWitnessHypergraph.supp
        particVal := rows[i].toWitnessHypergraph.partic
        certAdmVal := rows[i].certAdm
        resCompatVal := rows[i].resCompat
        resAdmVal := rows[i].resAdm } := by
  simpa [scanAllRowsM] using scanRowsAuxM_ret_getElem 0 rows i.1 i.2

/-- Total evidence length is preserved by `scanAllRowsM`. -/
theorem scanAllRowsM_ret_map_evidence {α V : Type} [DecidableEq V]
    (rows : List (EncodedRow α V)) :
    (scanAllRowsM rows).ret.map ScannedRow.evidence = rows.map EncodedRow.evidence := by
  have hgen : ∀ idx (l : List (EncodedRow α V)),
      (scanRowsAuxM idx l).ret.map ScannedRow.evidence = l.map EncodedRow.evidence := by
    intro idx l
    induction l generalizing idx with
    | nil => simp [scanRowsAuxM]
    | cons r rs ih => simp [scanRowsAuxM, ih]
  exact hgen 0 rows

/-- Time complexity of `scanAllRowsM`: at most `2 * I + 2 * n + 1` under `HasSetSystemEdges`. -/
theorem scanAllRowsM_time_le {α V : Type} [DecidableEq V]
    {rows : List (EncodedRow α V)} (hset : HasSetSystemEdges rows) :
    (scanAllRowsM rows).time ≤ 2 * totalIncidenceSize rows + 2 * numRows rows + 1 := by
  have hgen : ∀ idx (l : List (EncodedRow α V)), HasSetSystemEdges l →
      (scanRowsAuxM idx l).time ≤ 2 * totalIncidenceSize l + 2 * numRows l + 1 := by
    intro idx l hl
    induction l generalizing idx with
    | nil => simp [scanRowsAuxM, totalIncidenceSize, numRows]
    | cons r rs ih =>
      have hr_le := edges_length_le_incidence_add_one (hl r List.mem_cons_self)
      have hrs := ih (idx + 1) (fun x hx ↦ hl x (List.mem_cons_of_mem r hx))
      simp only [scanRowsAuxM, TimeM.time_bind, TimeM.time_pure, scanHypergraphM_time,
        totalIncidenceSize, numRows, rowIncidenceSize, List.map_cons, List.sum_cons,
        List.length_cons] at hrs ⊢
      omega
  exact hgen 0 rows hset

end ScannedRowsAndIncidenceScan

section KeyOpsAndBucketValidation

/-- `TimeM ℕ`-instrumented equality check on encoded evidence vectors `List α`, inspecting at most
`min u.length v.length + 1` symbols. -/
def listEqM {α : Type} [DecidableEq α] : List α → List α → TimeM ℕ Bool
  | [], [] => do TimeM.tick 1; pure true
  | [], _ :: _ => do TimeM.tick 1; pure false
  | _ :: _, [] => do TimeM.tick 1; pure false
  | a :: as, b :: bs => do
      TimeM.tick 1
      if a = b then listEqM as bs else pure false

/-- `listEqM u v` computes `decide (u = v)`. -/
theorem listEqM_ret {α : Type} [DecidableEq α] (u v : List α) :
    (listEqM u v).ret = decide (u = v) := by
  induction u generalizing v with
  | nil =>
    cases v <;> simp [listEqM]
  | cons a as ih =>
    cases v with
    | nil => simp [listEqM]
    | cons b bs =>
      simp only [listEqM, TimeM.ret_bind]
      split_ifs with h
      · subst h
        rw [ih]
        simp
      · simp [h]

/-- `listEqM u v` inspects at most `u.length + 1` symbols. -/
theorem listEqM_time_le_left {α : Type} [DecidableEq α] (u v : List α) :
    (listEqM u v).time ≤ u.length + 1 := by
  induction u generalizing v with
  | nil => cases v <;> simp [listEqM]
  | cons a as ih =>
    cases v with
    | nil => simp [listEqM]
    | cons b bs =>
      simp only [listEqM, TimeM.time_bind, TimeM.time_tick, List.length_cons]
      split_ifs
      · have h := ih bs; omega
      · simp

/-- Check constancy of all five guard predicates on a bucket of scanned rows in `TimeM ℕ`. -/
def checkBucketConstM {α : Type} (b0 : ScannedRow α) :
    List (ScannedRow α) → TimeM ℕ Bool
  | [] => do TimeM.tick 1; pure true
  | b :: rest => do
      TimeM.tick 1
      let same :=
        b.suppVal == b0.suppVal &&
        b.particVal == b0.particVal &&
        b.certAdmVal == b0.certAdmVal &&
        b.resCompatVal == b0.resCompatVal &&
        b.resAdmVal == b0.resAdmVal
      let okRest ← checkBucketConstM b0 rest
      pure (same && okRest)

private theorem checkBucketConstM_time {α : Type} (b0 : ScannedRow α) (bs : List (ScannedRow α)) :
    (checkBucketConstM b0 bs).time = bs.length + 1 := by
  induction bs with
  | nil => simp [checkBucketConstM]
  | cons b rest ih =>
    simp only [checkBucketConstM, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, ih,
      List.length_cons]
    omega

private theorem checkBucketConstM_ret {α : Type} (b0 : ScannedRow α) (bs : List (ScannedRow α)) :
    (checkBucketConstM b0 bs).ret =
      bs.all (fun b ↦
        b.suppVal == b0.suppVal &&
        b.particVal == b0.particVal &&
        b.certAdmVal == b0.certAdmVal &&
        b.resCompatVal == b0.resCompatVal &&
        b.resAdmVal == b0.resAdmVal) := by
  induction bs with
  | nil => simp [checkBucketConstM]
  | cons b rest ih => simp [checkBucketConstM, ih]

/-- Build an `AtomRecord ℕ (List α)` from one nonempty bucket of scanned rows in `TimeM ℕ`. -/
def buildRecordFromScannedM {α : Type} (v : List α) (bs : List (ScannedRow α)) :
    TimeM ℕ (Except BuildAtomsError (AtomRecord ℕ (List α))) :=
  match bs with
  | [] => do
      TimeM.tick 1
      pure (.error .predicateNotMeasurable)
  | b0 :: rest => do
      let ok ← checkBucketConstM b0 rest
      TimeM.tick (rest.length + 1)
      if ok then
        let allRows := b0 :: rest
        pure (.ok
          { evidenceVal := v
            rows := (allRows.map ScannedRow.rowIdx).toFinset
            labels := (allRows.map ScannedRow.label).toFinset
            projLabels := (allRows.map (fun b ↦ conservativeProj b.label)).toFinset
            suppVal := b0.suppVal
            particVal := b0.particVal
            certAdmVal := b0.certAdmVal
            resCompatVal := b0.resCompatVal
            resAdmVal := b0.resAdmVal })
      else
        pure (.error .predicateNotMeasurable)

private theorem buildRecordFromScannedM_time_le {α : Type} (v : List α)
    (bs : List (ScannedRow α)) :
    (buildRecordFromScannedM v bs).time ≤ 2 * bs.length + 1 := by
  cases bs with
  | nil => simp [buildRecordFromScannedM]
  | cons b0 rest =>
    simp only [buildRecordFromScannedM, TimeM.time_bind, checkBucketConstM_time, TimeM.time_tick,
      List.length_cons]
    split_ifs <;> simp <;> omega

/-- Convert a bucket list into atom records in `TimeM ℕ`. -/
def buildRecordsListM {α : Type} :
    List (List α × List (ScannedRow α)) →
    TimeM ℕ (Except BuildAtomsError (List (AtomRecord ℕ (List α))))
  | [] => do
      TimeM.tick 1
      pure (.ok [])
  | (v, bs) :: rest => do
      let r0 ← buildRecordFromScannedM v bs
      match r0 with
      | .error e => pure (.error e)
      | .ok rec => do
          let rtail ← buildRecordsListM rest
          match rtail with
          | .error e => pure (.error e)
          | .ok recs => pure (.ok (rec :: recs))

private theorem buildRecordsListM_time_le {α : Type}
    (buckets : List (List α × List (ScannedRow α))) :
    (buildRecordsListM buckets).time ≤
      2 * (buckets.map (fun p ↦ p.2.length)).sum + buckets.length + 1 := by
  induction buckets with
  | nil => simp [buildRecordsListM]
  | cons hd tl ih =>
    rcases hd with ⟨v, bs⟩
    simp only [buildRecordsListM, TimeM.time_bind, List.map_cons, List.sum_cons, List.length_cons]
    have h1 := buildRecordFromScannedM_time_le v bs
    cases hret : (buildRecordFromScannedM v bs).ret with
    | error e =>
      simp only [TimeM.time_pure]
      omega
    | ok rec =>
      simp only [TimeM.time_bind]
      cases htl : (buildRecordsListM tl).ret <;> simp only [TimeM.time_pure] <;> omega

/-- `TimeM ℕ`-instrumented `QuotientAdmission` (Algorithm 2), scanning each atom record once. -/
def quotientAdmissionM {α : Type} :
    List (AtomRecord ℕ (List α)) → TimeM ℕ (List (AtomRecord ℕ (List α) × AdmissionDecision))
  | [] => do TimeM.tick 1; pure []
  | rec :: recs => do
      TimeM.tick 1
      let rest ← quotientAdmissionM recs
      pure ((rec, decideAtomRecord rec) :: rest)

private theorem quotientAdmissionM_ret {α : Type} (recs : List (AtomRecord ℕ (List α))) :
    (quotientAdmissionM recs).ret = quotientAdmission recs := by
  induction recs with
  | nil => simp [quotientAdmissionM]
  | cons rec tl ih => simp [quotientAdmissionM, ih]

private theorem quotientAdmissionM_time {α : Type} (recs : List (AtomRecord ℕ (List α))) :
    (quotientAdmissionM recs).time = recs.length + 1 := by
  induction recs with
  | nil => simp [quotientAdmissionM]
  | cons rec tl ih =>
    simp only [quotientAdmissionM, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, ih,
      List.length_cons]
    omega

private theorem buildRecordsListM_length_le {α : Type}
    {buckets : List (List α × List (ScannedRow α))} {recs : List (AtomRecord ℕ (List α))}
    (hok : (buildRecordsListM buckets).ret = .ok recs) :
    recs.length = buckets.length := by
  induction buckets generalizing recs with
  | nil =>
    simp only [buildRecordsListM, TimeM.ret_bind, TimeM.ret_pure,
      Except.ok.injEq] at hok
    subst hok
    rfl
  | cons hd tl ih =>
    rcases hd with ⟨v, bs⟩
    simp only [buildRecordsListM, TimeM.ret_bind] at hok
    cases h1 : (buildRecordFromScannedM v bs).ret with
    | error e => rw [h1] at hok; simp at hok
    | ok rec =>
      rw [h1] at hok
      simp only [TimeM.ret_bind] at hok
      cases h2 : (buildRecordsListM tl).ret with
      | error e => rw [h2] at hok; simp at hok
      | ok tail =>
        rw [h2] at hok
        simp only [TimeM.ret_pure, Except.ok.injEq] at hok
        subst hok
        simp [ih h2]

/-- Validate buckets and run `QuotientAdmission` in `TimeM ℕ`. -/
def finishAdmissionM {α : Type} (buckets : List (List α × List (ScannedRow α))) :
    TimeM ℕ (Except BuildAtomsError (List (AtomRecord ℕ (List α) × AdmissionDecision))) := do
  let res ← buildRecordsListM buckets
  match res with
  | .error e => pure (.error e)
  | .ok recs => do
      let tbl ← quotientAdmissionM recs
      pure (.ok tbl)

/-- Time bound for bucket validation followed by `QuotientAdmission`. -/
theorem finishAdmissionM_time_le {α : Type}
    (buckets : List (List α × List (ScannedRow α))) :
    (finishAdmissionM buckets).time ≤
      2 * (buckets.map (fun p ↦ p.2.length)).sum + 2 * buckets.length + 2 := by
  simp only [finishAdmissionM, TimeM.time_bind]
  have h1 := buildRecordsListM_time_le buckets
  cases hres : (buildRecordsListM buckets).ret with
  | error e =>
    simp only [TimeM.time_pure]
    omega
  | ok recs =>
    have hlen := buildRecordsListM_length_le hres
    simp only [TimeM.time_bind, TimeM.time_pure, quotientAdmissionM_time, hlen]
    omega

/-- Correctness invariant relating a scanned bucket partition to `toQuotientAdmissionInput`. -/
@[expose]
def ScannedBucketsCorrect {α V : Type} [DecidableEq V]
    (rows : List (EncodedRow α V)) (buckets : List (List α × List (ScannedRow α))) : Prop :=
  (buckets.map Prod.fst).Nodup ∧
  (∀ kv ∈ buckets, kv.2 ≠ []) ∧
  (∀ kv ∈ buckets, ∀ b ∈ kv.2,
    ∃ hlt : b.rowIdx < rows.length,
      b.evidence = kv.1 ∧
      b.evidence = rows[b.rowIdx].evidence ∧
      b.label = rows[b.rowIdx].label ∧
      b.suppVal = rows[b.rowIdx].toWitnessHypergraph.supp ∧
      b.particVal = rows[b.rowIdx].toWitnessHypergraph.partic ∧
      b.certAdmVal = rows[b.rowIdx].certAdm ∧
      b.resCompatVal = rows[b.rowIdx].resCompat ∧
      b.resAdmVal = rows[b.rowIdx].resAdm) ∧
  (∀ i : Fin rows.length, ∃ bs, (rows[i].evidence, bs) ∈ buckets ∧ ∃ b ∈ bs, b.rowIdx = i.1)

/-- `finishAdmissionM` succeeds iff the input is guard-measurable. -/
theorem finishAdmissionM_ok_iff {α V : Type} [DecidableEq V]
    {rows : List (EncodedRow α V)} {buckets : List (List α × List (ScannedRow α))}
    (hc : ScannedBucketsCorrect rows buckets) :
    (∃ tbl, (finishAdmissionM buckets).ret = .ok tbl) ↔
      (toQuotientAdmissionInput rows).IsGuardMeasurable := by
  rcases hc with ⟨hnd, hne, hall, hcov⟩
  have hfin_iff : (∃ tbl, (finishAdmissionM buckets).ret = .ok tbl) ↔
      (∃ recs, (buildRecordsListM buckets).ret = .ok recs) := by
    simp only [finishAdmissionM, TimeM.ret_bind]
    constructor
    · rintro ⟨tbl, h⟩
      cases h1 : (buildRecordsListM buckets).ret with
      | error e => rw [h1] at h; simp at h
      | ok recs => exact ⟨recs, rfl⟩
    · rintro ⟨recs, h1⟩
      rw [h1]
      exact ⟨(quotientAdmissionM recs).ret, rfl⟩
  rw [hfin_iff]
  have hrec_all : (∃ recs, (buildRecordsListM buckets).ret = .ok recs) ↔
      ∀ kv ∈ buckets, ∀ b₁ ∈ kv.2, ∀ b₂ ∈ kv.2,
        b₁.suppVal = b₂.suppVal ∧ b₁.particVal = b₂.particVal ∧
        b₁.certAdmVal = b₂.certAdmVal ∧ b₁.resCompatVal = b₂.resCompatVal ∧
        b₁.resAdmVal = b₂.resAdmVal := by
    have hstep : ∀ (bs : List (List α × List (ScannedRow α))),
        (∀ kv ∈ bs, kv.2 ≠ []) →
        ((∃ recs, (buildRecordsListM bs).ret = .ok recs) ↔
          ∀ kv ∈ bs, ∀ b₁ ∈ kv.2, ∀ b₂ ∈ kv.2,
            b₁.suppVal = b₂.suppVal ∧ b₁.particVal = b₂.particVal ∧
            b₁.certAdmVal = b₂.certAdmVal ∧ b₁.resCompatVal = b₂.resCompatVal ∧
            b₁.resAdmVal = b₂.resAdmVal) := by
      intro bs hbs_ne
      induction bs with
      | nil => simp [buildRecordsListM]
      | cons hd tl ih =>
        rcases hd with ⟨v, l⟩
        have hl : l ≠ [] := hbs_ne (v, l) List.mem_cons_self
        have htl_ne : ∀ kv ∈ tl, kv.2 ≠ [] :=
          fun kv hkv ↦ hbs_ne kv (List.mem_cons_of_mem _ hkv)
        cases hl_eq : l with
        | nil => exact absurd hl_eq hl
        | cons b0 rest =>
          have hconst_iff : (checkBucketConstM b0 rest).ret = true ↔
              ∀ b₁ ∈ b0 :: rest, ∀ b₂ ∈ b0 :: rest,
                b₁.suppVal = b₂.suppVal ∧ b₁.particVal = b₂.particVal ∧
                b₁.certAdmVal = b₂.certAdmVal ∧ b₁.resCompatVal = b₂.resCompatVal ∧
                b₁.resAdmVal = b₂.resAdmVal := by
            rw [checkBucketConstM_ret, List.all_eq_true]
            simp only [Bool.and_eq_true, beq_iff_eq]
            constructor
            · intro h b₁ hb₁ b₂ hb₂
              have h1 : b₁.suppVal = b0.suppVal ∧ b₁.particVal = b0.particVal ∧
                  b₁.certAdmVal = b0.certAdmVal ∧ b₁.resCompatVal = b0.resCompatVal ∧
                  b₁.resAdmVal = b0.resAdmVal := by
                rcases List.mem_cons.mp hb₁ with rfl | hb₁'
                · exact ⟨rfl, rfl, rfl, rfl, rfl⟩
                · have hb := h b₁ hb₁'
                  exact ⟨hb.1.1.1.1, hb.1.1.1.2, hb.1.1.2, hb.1.2, hb.2⟩
              have h2 : b₂.suppVal = b0.suppVal ∧ b₂.particVal = b0.particVal ∧
                  b₂.certAdmVal = b0.certAdmVal ∧ b₂.resCompatVal = b0.resCompatVal ∧
                  b₂.resAdmVal = b0.resAdmVal := by
                rcases List.mem_cons.mp hb₂ with rfl | hb₂'
                · exact ⟨rfl, rfl, rfl, rfl, rfl⟩
                · have hb := h b₂ hb₂'
                  exact ⟨hb.1.1.1.1, hb.1.1.1.2, hb.1.1.2, hb.1.2, hb.2⟩
              exact ⟨h1.1.trans h2.1.symm, h1.2.1.trans h2.2.1.symm,
                h1.2.2.1.trans h2.2.2.1.symm, h1.2.2.2.1.trans h2.2.2.2.1.symm,
                h1.2.2.2.2.trans h2.2.2.2.2.symm⟩
            · intro h b hb
              have h0 := h b (List.mem_cons_of_mem b0 hb) b0 List.mem_cons_self
              exact ⟨⟨⟨⟨h0.1, h0.2.1⟩, h0.2.2.1⟩, h0.2.2.2.1⟩, h0.2.2.2.2⟩
          rw [List.forall_mem_cons]
          simp only [buildRecordsListM, buildRecordFromScannedM, TimeM.ret_bind]
          cases hck : (checkBucketConstM b0 rest).ret with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, TimeM.ret_pure, reduceCtorEq, exists_false,
              false_iff, not_and]
            intro hfirst
            exact absurd (hconst_iff.mpr hfirst) (by rw [hck]; decide)
          | true =>
            simp only [↓reduceIte, TimeM.ret_pure]
            have hfirst : ∀ b₁ ∈ b0 :: rest, ∀ b₂ ∈ b0 :: rest,
                b₁.suppVal = b₂.suppVal ∧ b₁.particVal = b₂.particVal ∧
                b₁.certAdmVal = b₂.certAdmVal ∧ b₁.resCompatVal = b₂.resCompatVal ∧
                b₁.resAdmVal = b₂.resAdmVal := hconst_iff.mp hck
            constructor
            · rintro ⟨recs, hrec⟩
              simp only [TimeM.ret_bind] at hrec
              cases htl : (buildRecordsListM tl).ret with
              | error e => rw [htl] at hrec; simp at hrec
              | ok tail => exact ⟨hfirst, (ih htl_ne).mp ⟨tail, htl⟩⟩
            · rintro ⟨-, htl_all⟩
              rcases (ih htl_ne).mpr htl_all with ⟨tail, htl⟩
              simp only [TimeM.ret_bind, htl, TimeM.ret_pure]
              exact ⟨_, rfl⟩
    exact hstep buckets hne
  rw [hrec_all]
  have huniq : ∀ {d : List (List α × List (ScannedRow α))} {k : List α}
      {x y : List (ScannedRow α)},
      (d.map Prod.fst).Nodup → (k, x) ∈ d → (k, y) ∈ d → x = y := by
    intro d k x y hnd' hx hy
    induction d with
    | nil => cases hx
    | cons hd tl ih =>
      simp only [List.map_cons, List.nodup_cons] at hnd'
      rcases List.mem_cons.mp hx with h1 | h1 <;> rcases List.mem_cons.mp hy with h2 | h2
      · cases h1; cases h2; rfl
      · cases h1; exact absurd (List.mem_map.mpr ⟨(k, y), h2, rfl⟩) hnd'.1
      · cases h2; exact absurd (List.mem_map.mpr ⟨(k, x), h1, rfl⟩) hnd'.1
      · exact ih hnd'.2 h1 h2
  constructor
  · intro hconst
    have hpair : ∀ i₁ i₂ : Fin rows.length,
        (toQuotientAdmissionInput rows).evidence i₁ =
          (toQuotientAdmissionInput rows).evidence i₂ →
        (toQuotientAdmissionInput rows).supp i₁ = (toQuotientAdmissionInput rows).supp i₂ ∧
        (toQuotientAdmissionInput rows).partic i₁ = (toQuotientAdmissionInput rows).partic i₂ ∧
        (toQuotientAdmissionInput rows).certAdm i₁ = (toQuotientAdmissionInput rows).certAdm i₂ ∧
        (toQuotientAdmissionInput rows).resCompat i₁ =
          (toQuotientAdmissionInput rows).resCompat i₂ ∧
        (toQuotientAdmissionInput rows).resAdm i₁ = (toQuotientAdmissionInput rows).resAdm i₂ := by
      intro i₁ i₂ heq
      rcases hcov i₁ with ⟨bs₁, hmem₁, b₁, hb₁, hi₁⟩
      rcases hcov i₂ with ⟨bs₂, hmem₂, b₂, hb₂, hi₂⟩
      change rows[i₁].evidence = rows[i₂].evidence at heq
      rw [← heq] at hmem₂
      have hbs_eq : bs₁ = bs₂ := huniq hnd hmem₁ hmem₂
      subst hbs_eq
      have h1 := hall (rows[i₁].evidence, bs₁) hmem₁ b₁ hb₁
      have h2 := hall (rows[i₁].evidence, bs₁) hmem₁ b₂ hb₂
      have hc12 := hconst (rows[i₁].evidence, bs₁) hmem₁ b₁ hb₁ b₂ hb₂
      rcases h1 with ⟨hlt₁, -, -, -, hs₁, hp₁, hc₁, hk₁, hr₁⟩
      rcases h2 with ⟨hlt₂, -, -, -, hs₂, hp₂, hc₂, hk₂, hr₂⟩
      have he1 : rows[b₁.rowIdx]'hlt₁ = rows[i₁] := by congr 1
      have he2 : rows[b₂.rowIdx]'hlt₂ = rows[i₂] := by congr 1
      rw [he1] at hs₁ hp₁ hc₁ hk₁ hr₁
      rw [he2] at hs₂ hp₂ hc₂ hk₂ hr₂
      exact ⟨hs₁.symm.trans (hc12.1.trans hs₂),
        hp₁.symm.trans (hc12.2.1.trans hp₂),
        hc₁.symm.trans (hc12.2.2.1.trans hc₂),
        hk₁.symm.trans (hc12.2.2.2.1.trans hk₂),
        hr₁.symm.trans (hc12.2.2.2.2.trans hr₂)⟩
    refine
      { measurable_supp := measurable_evidenceSigmaAlgebra_iff.mpr (fun a b h ↦ (hpair a b h).1)
        measurable_partic :=
          measurable_evidenceSigmaAlgebra_iff.mpr (fun a b h ↦ (hpair a b h).2.1)
        measurable_certAdm :=
          measurable_evidenceSigmaAlgebra_iff.mpr (fun a b h ↦ (hpair a b h).2.2.1)
        measurable_resCompat :=
          measurable_evidenceSigmaAlgebra_iff.mpr (fun a b h ↦ (hpair a b h).2.2.2.1)
        measurable_resAdm :=
          measurable_evidenceSigmaAlgebra_iff.mpr (fun a b h ↦ (hpair a b h).2.2.2.2) }
  · intro hm kv hkv b₁ hb₁ b₂ hb₂
    rcases hall kv hkv b₁ hb₁ with ⟨hlt₁, hev₁, hev₁', -, hs₁, hp₁, hc₁, hk₁, hr₁⟩
    rcases hall kv hkv b₂ hb₂ with ⟨hlt₂, hev₂, hev₂', -, hs₂, hp₂, hc₂, hk₂, hr₂⟩
    let i₁ : Fin rows.length := ⟨b₁.rowIdx, hlt₁⟩
    let i₂ : Fin rows.length := ⟨b₂.rowIdx, hlt₂⟩
    have heq : (toQuotientAdmissionInput rows).evidence i₁ =
        (toQuotientAdmissionInput rows).evidence i₂ :=
      hev₁'.symm.trans (hev₁.trans (hev₂.symm.trans hev₂'))
    exact
      ⟨hs₁.trans ((measurable_evidenceSigmaAlgebra_iff.mp hm.measurable_supp i₁ i₂ heq).trans
          hs₂.symm),
       hp₁.trans ((measurable_evidenceSigmaAlgebra_iff.mp hm.measurable_partic i₁ i₂ heq).trans
          hp₂.symm),
       hc₁.trans ((measurable_evidenceSigmaAlgebra_iff.mp hm.measurable_certAdm i₁ i₂ heq).trans
          hc₂.symm),
       hk₁.trans ((measurable_evidenceSigmaAlgebra_iff.mp hm.measurable_resCompat i₁ i₂ heq).trans
          hk₂.symm),
       hr₁.trans ((measurable_evidenceSigmaAlgebra_iff.mp hm.measurable_resAdm i₁ i₂ heq).trans
          hr₂.symm)⟩

/-- When `finishAdmissionM` succeeds on a valid bucket partition, it induces a maximal
feasible quotient admission map. -/
theorem finishAdmissionM_feasible_maximal {α V : Type} [DecidableEq α] [DecidableEq V]
    {rows : List (EncodedRow α V)} {buckets : List (List α × List (ScannedRow α))}
    (hc : ScannedBucketsCorrect rows buckets)
    {tbl : List (AtomRecord ℕ (List α) × AdmissionDecision)}
    (hok : (finishAdmissionM buckets).ret = .ok tbl) :
    let I := toQuotientAdmissionInput rows
    let F : EvidenceAtom I.evidence → AdmissionDecision :=
      fun A ↦ lookupDecision tbl (I.evidence A.nonempty.choose)
    I.IsMaximalFeasible F := by
  intro I F
  rcases hc with ⟨hnd, hne, hall, hcov⟩
  simp only [finishAdmissionM, TimeM.ret_bind] at hok
  cases hrecs : (buildRecordsListM buckets).ret with
  | error e => rw [hrecs] at hok; simp at hok
  | ok recs =>
    rw [hrecs] at hok
    simp only [TimeM.ret_bind, TimeM.ret_pure, quotientAdmissionM_ret, Except.ok.injEq] at hok
    subst hok
    have hspec : recs.map AtomRecord.evidenceVal = buckets.map Prod.fst ∧
        ∀ rec ∈ recs, ∃ bs, (rec.evidenceVal, bs) ∈ buckets ∧
          (buildRecordFromScannedM rec.evidenceVal bs).ret = .ok rec := by
      clear hnd hne hall hcov F
      induction buckets generalizing recs with
      | nil =>
        simp only [buildRecordsListM, TimeM.ret_bind, TimeM.ret_pure,
          Except.ok.injEq] at hrecs
        subst hrecs; simp
      | cons hd tl ih =>
        rcases hd with ⟨v, bs⟩
        simp only [buildRecordsListM, TimeM.ret_bind] at hrecs
        cases h1 : (buildRecordFromScannedM v bs).ret with
        | error e => rw [h1] at hrecs; simp at hrecs
        | ok rec0 =>
          rw [h1] at hrecs
          simp only [TimeM.ret_bind] at hrecs
          cases h2 : (buildRecordsListM tl).ret with
          | error e => rw [h2] at hrecs; simp at hrecs
          | ok tail =>
            rw [h2] at hrecs
            simp only [TimeM.ret_pure, Except.ok.injEq] at hrecs
            subst hrecs
            have hv : rec0.evidenceVal = v := by
              cases bs with
              | nil => simp [buildRecordFromScannedM] at h1
              | cons b0 rest =>
                simp only [buildRecordFromScannedM, TimeM.ret_bind] at h1
                split_ifs at h1 with hc'
                · simp only [TimeM.ret_pure, Except.ok.injEq] at h1
                  rw [← h1]
                · simp at h1
            rcases ih (recs := tail) h2 with ⟨hmap, hmem⟩
            refine ⟨by simp [hv, hmap], ?_⟩
            intro rec hrec
            rcases List.mem_cons.mp hrec with rfl | htl
            · exact ⟨bs, hv ▸ List.mem_cons_self, hv.symm ▸ h1⟩
            · rcases hmem rec htl with ⟨bs', hmem', hb'⟩
              exact ⟨bs', List.mem_cons_of_mem _ hmem', hb'⟩
    have hnd_recs : (recs.map AtomRecord.evidenceVal).Nodup := hspec.1 ▸ hnd
    have huniq : ∀ {d : List (List α × List (ScannedRow α))} {k : List α}
        {x y : List (ScannedRow α)},
        (d.map Prod.fst).Nodup → (k, x) ∈ d → (k, y) ∈ d → x = y := by
      intro d k x y hnd' hx hy
      induction d with
      | nil => cases hx
      | cons hd tl ih =>
        simp only [List.map_cons, List.nodup_cons] at hnd'
        rcases List.mem_cons.mp hx with h1 | h1 <;> rcases List.mem_cons.mp hy with h2 | h2
        · cases h1; cases h2; rfl
        · cases h1; exact absurd (List.mem_map.mpr ⟨(k, y), h2, rfl⟩) hnd'.1
        · cases h2; exact absurd (List.mem_map.mpr ⟨(k, x), h1, rfl⟩) hnd'.1
        · exact ih hnd'.2 h1 h2
    have hrec_atom : ∀ A : EvidenceAtom I.evidence,
        ∃ rec ∈ recs,
          (rec.projLabels : Set AdmissionDecision) = I.atomProjLabels A ∧
          F A = decideAtomRecord rec ∧
          (∀ i ∈ (A : Set (Fin rows.length)),
            rec.suppVal = I.supp i ∧ rec.particVal = I.partic i ∧
            rec.certAdmVal = I.certAdm i ∧ rec.resCompatVal = I.resCompat i ∧
            rec.resAdmVal = I.resAdm i) := by
      intro A
      let i₀ := A.nonempty.choose
      have hi₀ : i₀ ∈ (A : Set (Fin rows.length)) := A.nonempty.choose_spec
      rcases hcov i₀ with ⟨bs₀, hmem₀, -, -, -⟩
      have hv_mem : I.evidence i₀ ∈ recs.map AtomRecord.evidenceVal := by
        rw [hspec.1]
        exact List.mem_map.mpr ⟨(rows[i₀].evidence, bs₀), hmem₀, rfl⟩
      rcases List.mem_map.mp hv_mem with ⟨rec, hrec_mem, hrec_val⟩
      rcases hspec.2 rec hrec_mem with ⟨bs, hmem_bs, hbuild⟩
      cases hbs : bs with
      | nil => simp [hbs, buildRecordFromScannedM] at hbuild
      | cons b0 rest =>
        rw [hbs] at hmem_bs hbuild
        simp only [buildRecordFromScannedM, TimeM.ret_bind] at hbuild
        split_ifs at hbuild with hconst
        · simp only [TimeM.ret_pure, Except.ok.injEq] at hbuild
          have hall_b : ∀ b ∈ b0 :: rest,
              b.suppVal = b0.suppVal ∧ b.particVal = b0.particVal ∧
              b.certAdmVal = b0.certAdmVal ∧ b.resCompatVal = b0.resCompatVal ∧
              b.resAdmVal = b0.resAdmVal := by
            rw [checkBucketConstM_ret, List.all_eq_true] at hconst
            intro b hb
            rcases List.mem_cons.mp hb with rfl | hb'
            · exact ⟨rfl, rfl, rfl, rfl, rfl⟩
            · have h := hconst b hb'
              simp only [Bool.and_eq_true, beq_iff_eq] at h
              exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩
          have hproj : (rec.projLabels : Set AdmissionDecision) = I.atomProjLabels A := by
            ext d
            rw [← hbuild, I.mem_atomProjLabels_iff]
            simp only [Finset.mem_coe, List.mem_toFinset, List.mem_map,
              QuotientAdmissionInput.projLabel_eq_conservativeProj]
            constructor
            · rintro ⟨b, hb, rfl⟩
              rcases hall (rec.evidenceVal, b0 :: rest) hmem_bs b hb with
                ⟨hlt, hev, hev', hlab, -, -, -, -, -⟩
              let i : Fin rows.length := ⟨b.rowIdx, hlt⟩
              have heq : I.evidence i = I.evidence i₀ := hev'.symm.trans (hev.trans hrec_val)
              have hiA : i ∈ (A : Set (Fin rows.length)) := by
                have hq : quotientMap I.evidence i = A :=
                  (quotientMap_eq_iff.mpr heq).trans (quotientMap_eq_of_mem hi₀)
                exact hq ▸ mem_quotientMap_self I.evidence i
              exact ⟨i, hiA, congrArg conservativeProj hlab.symm⟩
            · rintro ⟨i, hiA, rfl⟩
              have heq : I.evidence i = rec.evidenceVal :=
                (A.evidence_eq hiA hi₀).trans hrec_val.symm
              rcases hcov i with ⟨bs_i, hmem_i, b, hb, hbi⟩
              change rows[i].evidence = rec.evidenceVal at heq
              rw [heq] at hmem_i
              have hbs_eq : bs_i = b0 :: rest := huniq hnd hmem_i hmem_bs
              subst hbs_eq
              rcases hall (rec.evidenceVal, b0 :: rest) hmem_bs b hb with
                ⟨hlt, -, -, hlab, -, -, -, -, -⟩
              have hrow : rows[b.rowIdx]'hlt = rows[i] := by congr 1
              rw [hrow] at hlab
              exact ⟨b, hb, congrArg conservativeProj hlab⟩
          have hdec : F A = decideAtomRecord rec := by
            change lookupDecision (quotientAdmission recs) (I.evidence i₀) = decideAtomRecord rec
            rw [← hrec_val]
            exact lookupDecision_of_mem hnd_recs hrec_mem
          have hguards : ∀ i ∈ (A : Set (Fin rows.length)),
              rec.suppVal = I.supp i ∧ rec.particVal = I.partic i ∧
              rec.certAdmVal = I.certAdm i ∧ rec.resCompatVal = I.resCompat i ∧
              rec.resAdmVal = I.resAdm i := by
            intro i hiA
            have heq : rows[i].evidence = rec.evidenceVal :=
              (A.evidence_eq hiA hi₀).trans hrec_val.symm
            rcases hcov i with ⟨bs_i, hmem_i, b, hb, hbi⟩
            rw [heq] at hmem_i
            have hbs_eq : bs_i = b0 :: rest := huniq hnd hmem_i hmem_bs
            subst hbs_eq
            rcases hall (rec.evidenceVal, b0 :: rest) hmem_bs b hb with
              ⟨hlt, -, -, -, hs, hp, hca, hk, hra⟩
            have hrow : rows[b.rowIdx]'hlt = rows[i] := by congr 1
            rw [hrow] at hs hp hca hk hra
            have hb0 := hall_b b hb
            rw [← hbuild]
            exact ⟨hb0.1.symm.trans hs, hb0.2.1.symm.trans hp, hb0.2.2.1.symm.trans hca,
              hb0.2.2.2.1.symm.trans hk, hb0.2.2.2.2.symm.trans hra⟩
          exact ⟨rec, hrec_mem, hproj, hdec, hguards⟩
        · simp at hbuild
    have hcard_gt_one : ∀ (A : EvidenceAtom I.evidence) (rec : AtomRecord ℕ (List α)),
        (rec.projLabels : Set AdmissionDecision) = I.atomProjLabels A →
        (1 < rec.projLabels.card ↔ ¬ I.IsProjLabelConst A) := by
      intro A rec hproj
      have hne' : rec.projLabels.Nonempty := by
        rcases A.nonempty with ⟨r, hr⟩
        have hm : I.projLabel r ∈ (rec.projLabels : Set AdmissionDecision) :=
          hproj.symm ▸ I.mem_atomProjLabels_iff.mpr ⟨r, hr, rfl⟩
        exact ⟨I.projLabel r, hm⟩
      constructor
      · intro hgt hconst
        rcases I.isProjLabelConst_iff_exists_singleton.mp hconst with ⟨d, hd⟩
        have hset : rec.projLabels = {d} := Finset.coe_injective (by simpa [hproj] using hd)
        rw [hset, Finset.card_singleton] at hgt
        exact lt_irrefl 1 hgt
      · intro hnot
        rcases Nat.eq_or_lt_of_le (Finset.one_le_card.mpr hne') with heq | hlt
        · exfalso
          rcases Finset.card_eq_one.mp heq.symm with ⟨d, hd⟩
          exact hnot (I.isProjLabelConst_iff_exists_singleton.mpr
            ⟨d, by rw [← hproj, hd, Finset.coe_singleton]⟩)
        · exact hlt
    refine
      { block_iff := fun A ↦ by
          rcases hrec_atom A with ⟨rec, -, hproj, hdec, -⟩
          rw [hdec, decideAtomRecord_eq_block_iff, hcard_gt_one A rec hproj]
        cert_guard := fun A hFA ↦ by
          rcases hrec_atom A with ⟨rec, -, hproj, hdec, hguards⟩
          rw [hdec, decideAtomRecord_eq_cert_iff] at hFA
          rcases hFA with ⟨-, hpl, hca, hsu, hpa⟩
          refine ⟨by rw [← hproj, hpl, Finset.coe_singleton], fun i hi ↦ ?_⟩
          have hg := hguards i hi
          exact ⟨hg.2.2.1.symm.trans hca, hg.1.symm.trans hsu, hg.2.1.symm.trans hpa⟩
        res_guard := fun A hFA ↦ by
          rcases hrec_atom A with ⟨rec, -, hproj, hdec, hguards⟩
          rw [hdec, decideAtomRecord_eq_res_iff] at hFA
          rcases hFA with ⟨-, hpl, hra, hrc⟩
          refine ⟨by rw [← hproj, hpl, Finset.coe_singleton], fun i hi ↦ ?_⟩
          have hg := hguards i hi
          exact ⟨hg.2.2.2.2.symm.trans hra, hg.2.2.2.1.symm.trans hrc⟩
        low_of_proj_low := fun A hlow ↦ by
          rcases hrec_atom A with ⟨rec, -, hproj, hdec, -⟩
          have hfin : rec.projLabels = {.low} := Finset.coe_injective (by simpa [hproj] using hlow)
          rw [hdec]
          exact decideAtomRecord_of_projLabels_low hfin
        measurable_eval := measurable_comp_quotientMap I.evidence F
        cert_of_guard := fun A hcert hguard ↦ by
          rcases hrec_atom A with ⟨rec, -, hproj, hdec, hguards⟩
          rcases A.nonempty with ⟨i₀, hi₀⟩
          have hfin : rec.projLabels = {.cert} :=
            Finset.coe_injective (by simpa [hproj] using hcert)
          have hg := hguards i₀ hi₀
          have hr := hguard i₀ hi₀
          rw [hdec, decideAtomRecord_eq_cert_iff]
          refine ⟨?_, hfin, hg.2.2.1.trans hr.1, hg.1.trans hr.2.1, hg.2.1.trans hr.2.2⟩
          rw [hfin, Finset.card_singleton]; omega
        res_of_guard := fun A hres hguard ↦ by
          rcases hrec_atom A with ⟨rec, -, hproj, hdec, hguards⟩
          rcases A.nonempty with ⟨i₀, hi₀⟩
          have hfin : rec.projLabels = {.res} := Finset.coe_injective (by simpa [hproj] using hres)
          have hg := hguards i₀ hi₀
          have hr := hguard i₀ hi₀
          rw [hdec, decideAtomRecord_eq_res_iff]
          refine ⟨?_, hfin, hg.2.2.2.2.trans hr.1, hg.2.2.2.1.trans hr.2⟩
          rw [hfin, Finset.card_singleton]; omega }

end KeyOpsAndBucketValidation

end Papers.arxiv_2606_08698
