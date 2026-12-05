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

public import Papers.arxiv_2606_08698.Defs

import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Nodup

/-!
# Quotient Admission Algorithms, Correctness, and Maximality

This module formalizes Section 6 (Algorithms 1 and 2, and Theorem 2 / `thm:correct-maximal`)
of Yushan Li, "Quotient Admission Algorithms for Witness-Supported Graph Windows"
(`arXiv:2606.08698`):

## Main definitions

- `BucketRow`, `AtomRecord`, `BuildAtomsError`: data structures for `BuildAtoms` (Algorithm 1).
- `buildAtoms`: executable implementation of `BuildAtoms` (Algorithm 1), grouping rows by
  evidence value `e(r)`, computing `supp(r)` and `part(r)` from `H_r`, checking atom-level
  constancy of all five guard predicates, and returning atom records or a measurability report.
- `decideAtomRecord`, `quotientAdmission`, `quotientAdmissionMap`: executable implementation of
  `QuotientAdmission` (Algorithm 2) and its induced atom-level map `F : P_e → A`.

## Main results

- `buildAtoms_ok_iff_isGuardMeasurable`: `buildAtoms` returns atom records (rather than a
  measurability error) if and only if all five guard predicates are `F_adm`-measurable.
- `quotientAdmission_feasible` (`thm:correct-maximal`, part 1): when `buildAtoms` succeeds,
  `QuotientAdmission` returns a feasible quotient admission map satisfying `(F1)–(F6)`.
- `quotientAdmission_maximal` (`thm:correct-maximal`, part 2): the returned map is maximal
  (Definition 6).
- `quotientAdmission_dominates_feasible` (`thm:correct-maximal`, dominance): for every feasible
  evaluator `G` obeying the same guards with no hidden refinement, `G(A) = block ↔ F(A) = block`,
  `G(A) = C → F(A) = C`, and `G(A) = R → F(A) = R`.
- `isMaximalFeasible_unique`: any two maximal feasible quotient admission maps are equal.
-/

public section

namespace Papers.arxiv_2606_08698

/-- A row entry stored inside a bucket `D[v]` during `BuildAtoms` (Algorithm 1, line 5). -/
@[ext]
structure BucketRow (R : Type*) where
  /-- The row `r ∈ R`. -/
  row : R
  /-- The semantic label `ℓ(r)`. -/
  label : SemanticLabel
  /-- The hypergraph support value `supp(r)`. -/
  suppVal : Bool
  /-- The candidate participation value `part(r)`. -/
  particVal : Bool
  /-- The certificate admissibility value `adm_cert(r)`. -/
  certAdmVal : Bool
  /-- The residual support compatibility value `κ(r)`. -/
  resCompatVal : Bool
  /-- The residual admissibility value `adm_res(r)`. -/
  resAdmVal : Bool
  deriving DecidableEq, Repr

/-- An atom record produced by `BuildAtoms` (Algorithm 1, line 13). -/
@[ext]
structure AtomRecord (R E : Type*) where
  /-- The common evidence value `v ∈ im(e)` indexing the atom. -/
  evidenceVal : E
  /-- The finite row set `A = {r ∈ R : e(r) = v}` of the atom. -/
  rows : Finset R
  /-- The semantic label set `Lab(A) = {ℓ(r) : r ∈ A}`. -/
  labels : Finset SemanticLabel
  /-- The projected semantic label set `PLab(A) = {π(ℓ(r)) : r ∈ A}`. -/
  projLabels : Finset AdmissionDecision
  /-- Common `supp(A)` value on `A`. -/
  suppVal : Bool
  /-- Common `part(A)` value on `A`. -/
  particVal : Bool
  /-- Common `adm_cert(A)` value on `A`. -/
  certAdmVal : Bool
  /-- Common `κ(A)` value on `A`. -/
  resCompatVal : Bool
  /-- Common `adm_res(A)` value on `A`. -/
  resAdmVal : Bool

/-- Failure report returned by `BuildAtoms` when a guard predicate takes two distinct values on
some evidence atom (Algorithm 1, line 11). -/
inductive BuildAtomsError : Type
  /-- At least one of `supp`, `part`, `adm_cert`, `κ`, `adm_res` is not `F_adm`-measurable. -/
  | predicateNotMeasurable
  deriving DecidableEq, Repr

/-- Append a `BucketRow` entry to bucket `D[v]` in an association-list dictionary. -/
def insertBucket {R E : Type*} [DecidableEq E]
    (dict : List (E × List (BucketRow R))) (v : E) (entry : BucketRow R) :
    List (E × List (BucketRow R)) :=
  match dict with
  | [] => [(v, [entry])]
  | (k, bs) :: rest =>
    if k = v then (k, entry :: bs) :: rest
    else (k, bs) :: insertBucket rest v entry

/-- Populate bucket dictionary `D` from a list of rows (Algorithm 1, lines 1–6). -/
def buildBuckets {R E V : Type*} [DecidableEq E] [DecidableEq V]
    (I : QuotientAdmissionInput R E V) (rows : List R) :
    List (E × List (BucketRow R)) :=
  rows.foldl (fun dict r ↦
    let entry : BucketRow R :=
      { row := r
        label := I.label r
        suppVal := I.supp r
        particVal := I.partic r
        certAdmVal := I.certAdm r
        resCompatVal := I.resCompat r
        resAdmVal := I.resAdm r }
    insertBucket dict (I.evidence r) entry) []

/-- Check whether all five guard predicates are constant across a bucket of rows
(Algorithm 1, line 10). -/
def bucketGuardsConstant {R : Type*} : List (BucketRow R) → Bool
  | [] => true
  | b0 :: rest =>
    rest.all (fun b ↦
      b.suppVal == b0.suppVal &&
      b.particVal == b0.particVal &&
      b.certAdmVal == b0.certAdmVal &&
      b.resCompatVal == b0.resCompatVal &&
      b.resAdmVal == b0.resAdmVal)

/-- Convert one nonempty bucket `D[v]` into an `AtomRecord` or fail if a guard predicate is not
constant on `D[v]` (Algorithm 1, lines 8–14). -/
def buildAtomRecord {R E : Type*} [DecidableEq R]
    (v : E) (bs : List (BucketRow R)) : Except BuildAtomsError (AtomRecord R E) :=
  match bs with
  | [] => .error .predicateNotMeasurable
  | b0 :: rest =>
    if bucketGuardsConstant (b0 :: rest) then
      let allRows := b0 :: rest
      .ok
        { evidenceVal := v
          rows := (allRows.map BucketRow.row).toFinset
          labels := (allRows.map BucketRow.label).toFinset
          projLabels := (allRows.map (fun b ↦ conservativeProj b.label)).toFinset
          suppVal := b0.suppVal
          particVal := b0.particVal
          certAdmVal := b0.certAdmVal
          resCompatVal := b0.resCompatVal
          resAdmVal := b0.resAdmVal }
    else
      .error .predicateNotMeasurable

/-- Convert a list of buckets into atom records (Algorithm 1, lines 7–16). -/
def buildRecordsFromBuckets {R E : Type*} [DecidableEq R] :
    List (E × List (BucketRow R)) → Except BuildAtomsError (List (AtomRecord R E))
  | [] => .ok []
  | (v, bs) :: rest => do
    let rec ← buildAtomRecord v bs
    let tail ← buildRecordsFromBuckets rest
    pure (rec :: tail)

/-- **Algorithm 1 (`BuildAtoms`, `alg:build-atoms`).**
Constructs evidence atom records from a finite row list `rows`, verifying atom-level
measurability of `supp`, `part`, `adm_cert`, `κ`, and `adm_res`. -/
def buildAtoms {R E V : Type*} [DecidableEq R] [DecidableEq E] [DecidableEq V]
    (I : QuotientAdmissionInput R E V) (rows : List R) :
    Except BuildAtomsError (List (AtomRecord R E)) :=
  buildRecordsFromBuckets (buildBuckets I rows)

/-- Decision rule applied to a single atom record in `QuotientAdmission`
(Algorithm 2, lines 2–10). -/
@[expose]
def decideAtomRecord {R E : Type*} (rec : AtomRecord R E) : AdmissionDecision :=
  if 1 < rec.projLabels.card then
    .block
  else if rec.projLabels = {.cert} ∧ rec.certAdmVal = true ∧
      rec.suppVal = true ∧ rec.particVal = true then
    .cert
  else if rec.projLabels = {.res} ∧ rec.resAdmVal = true ∧ rec.resCompatVal = true then
    .res
  else
    .low

/-- Characterization of when `decideAtomRecord` outputs `.block`. -/
theorem decideAtomRecord_eq_block_iff {R E : Type*} (rec : AtomRecord R E) :
    decideAtomRecord rec = .block ↔ 1 < rec.projLabels.card := by
  dsimp only [decideAtomRecord]
  split_ifs with h1 h2 h3
  · exact ⟨fun _ ↦ h1, fun _ ↦ rfl⟩
  · exact ⟨(fun h ↦ nomatch h), fun h ↦ absurd h h1⟩
  · exact ⟨(fun h ↦ nomatch h), fun h ↦ absurd h h1⟩
  · exact ⟨(fun h ↦ nomatch h), fun h ↦ absurd h h1⟩

/-- Characterization of when `decideAtomRecord` outputs `.cert`. -/
theorem decideAtomRecord_eq_cert_iff {R E : Type*} (rec : AtomRecord R E) :
    decideAtomRecord rec = .cert ↔
      ¬ 1 < rec.projLabels.card ∧ rec.projLabels = {.cert} ∧
        rec.certAdmVal = true ∧ rec.suppVal = true ∧ rec.particVal = true := by
  dsimp only [decideAtomRecord]
  split_ifs with h1 h2 h3
  · exact ⟨(fun h ↦ nomatch h), fun h ↦ absurd h1 h.1⟩
  · exact ⟨fun _ ↦ ⟨h1, h2⟩, fun _ ↦ rfl⟩
  · exact ⟨(fun h ↦ nomatch h), fun h ↦ absurd h.2 h2⟩
  · exact ⟨(fun h ↦ nomatch h), fun h ↦ absurd h.2 h2⟩

/-- Characterization of when `decideAtomRecord` outputs `.res`. -/
theorem decideAtomRecord_eq_res_iff {R E : Type*} (rec : AtomRecord R E) :
    decideAtomRecord rec = .res ↔
      ¬ 1 < rec.projLabels.card ∧ rec.projLabels = {.res} ∧
        rec.resAdmVal = true ∧ rec.resCompatVal = true := by
  dsimp only [decideAtomRecord]
  split_ifs with h1 h2 h3
  · exact ⟨(fun h ↦ nomatch h), fun h ↦ absurd h1 h.1⟩
  · refine ⟨(fun h ↦ nomatch h), fun h ↦ ?_⟩
    have hcr : ({.cert} : Finset AdmissionDecision) = {.res} := h2.1.symm.trans h.2.1
    exact absurd (Finset.singleton_injective hcr) (by decide)
  · exact ⟨fun _ ↦ ⟨h1, h3⟩, fun _ ↦ rfl⟩
  · exact ⟨(fun h ↦ nomatch h), fun h ↦ absurd h.2 h3⟩

/-- `decideAtomRecord` outputs `.low` whenever `rec.projLabels = {.low}`. -/
theorem decideAtomRecord_of_projLabels_low {R E : Type*} {rec : AtomRecord R E}
    (hlow : rec.projLabels = {.low}) : decideAtomRecord rec = .low := by
  dsimp only [decideAtomRecord]
  simp [hlow]

/-- **Algorithm 2 (`QuotientAdmission`, `alg:quotient-admission`).**
Maps each atom record `A ∈ B` produced by `BuildAtoms` to its admission decision. -/
def quotientAdmission {R E : Type*} (recs : List (AtomRecord R E)) :
    List (AtomRecord R E × AdmissionDecision) :=
  recs.map (fun rec ↦ (rec, decideAtomRecord rec))

/-- `quotientAdmission` on the empty record list. -/
@[simp]
theorem quotientAdmission_nil {R E : Type*} :
    quotientAdmission ([] : List (AtomRecord R E)) = [] := by
  rfl

/-- `quotientAdmission` on a cons record list. -/
@[simp]
theorem quotientAdmission_cons {R E : Type*} (rec : AtomRecord R E)
    (recs : List (AtomRecord R E)) :
    quotientAdmission (rec :: recs) = (rec, decideAtomRecord rec) :: quotientAdmission recs := by
  rfl

/-- Look up the admission decision assigned by `quotientAdmission recs` to evidence value `v`. -/
def lookupDecision {R E : Type*} [DecidableEq E]
    (table : List (AtomRecord R E × AdmissionDecision)) (v : E) : AdmissionDecision :=
  match table.find? (fun p ↦ decide (p.1.evidenceVal = v)) with
  | some (_, d) => d
  | none => .low

/-- The atom-level quotient admission map `F : P_e → A` induced by `QuotientAdmission` on the
atom records `recs` returned by `BuildAtoms`. -/
noncomputable def quotientAdmissionMap {R E V : Type*} [DecidableEq E]
    (I : QuotientAdmissionInput R E V) (recs : List (AtomRecord R E)) :
    EvidenceAtom I.evidence → AdmissionDecision :=
  fun A ↦ lookupDecision (quotientAdmission recs) (I.evidence A.nonempty.choose)

section BucketInvariants

private def BucketDictInv {R E V : Type*} [DecidableEq V]
    (I : QuotientAdmissionInput R E V) (seen : List R)
    (dict : List (E × List (BucketRow R))) : Prop :=
  (dict.map Prod.fst).Nodup ∧
  (∀ kv ∈ dict, kv.2 ≠ []) ∧
  (∀ kv ∈ dict, ∀ b ∈ kv.2,
    b.row ∈ seen ∧
    I.evidence b.row = kv.1 ∧
    b.label = I.label b.row ∧
    b.suppVal = I.supp b.row ∧
    b.particVal = I.partic b.row ∧
    b.certAdmVal = I.certAdm b.row ∧
    b.resCompatVal = I.resCompat b.row ∧
    b.resAdmVal = I.resAdm b.row) ∧
  (∀ r ∈ seen, ∃ bs, (I.evidence r, bs) ∈ dict ∧ ∃ b ∈ bs, b.row = r)

private def rowEntry {R E V : Type*} [DecidableEq V]
    (I : QuotientAdmissionInput R E V) (r : R) : BucketRow R :=
  { row := r
    label := I.label r
    suppVal := I.supp r
    particVal := I.partic r
    certAdmVal := I.certAdm r
    resCompatVal := I.resCompat r
    resAdmVal := I.resAdm r }

private theorem mem_insertBucket_keys {R E : Type*} [DecidableEq E]
    (dict : List (E × List (BucketRow R))) (v : E) (entry : BucketRow R) (k : E) :
    k ∈ (insertBucket dict v entry).map Prod.fst ↔ k = v ∨ k ∈ dict.map Prod.fst := by
  induction dict with
  | nil => simp [insertBucket]
  | cons hd tl ih =>
    rcases hd with ⟨k₀, bs⟩
    dsimp [insertBucket]
    split_ifs with hkv
    · subst hkv
      simp only [List.map_cons, List.mem_cons]
      tauto
    · simp only [List.map_cons, List.mem_cons, ih]
      tauto

private theorem nodup_insertBucket_keys {R E : Type*} [DecidableEq E]
    {dict : List (E × List (BucketRow R))} (hnd : (dict.map Prod.fst).Nodup)
    (v : E) (entry : BucketRow R) :
    ((insertBucket dict v entry).map Prod.fst).Nodup := by
  induction dict with
  | nil => simp [insertBucket]
  | cons hd tl ih =>
    rcases hd with ⟨k₀, bs⟩
    simp only [List.map_cons, List.nodup_cons] at hnd
    dsimp [insertBucket]
    split_ifs with hkv
    · simp only [List.map_cons, List.nodup_cons]
      exact hnd
    · simp only [List.map_cons, List.nodup_cons, mem_insertBucket_keys]
      refine ⟨?_, ih hnd.2⟩
      rintro (heq | hmem)
      · exact hkv heq
      · exact hnd.1 hmem

private theorem mem_insertBucket_iff {R E : Type*} [DecidableEq E]
    {dict : List (E × List (BucketRow R))} (hnd : (dict.map Prod.fst).Nodup)
    (v : E) (entry : BucketRow R) (k : E) (bs : List (BucketRow R)) :
    (k, bs) ∈ insertBucket dict v entry ↔
      (k ≠ v ∧ (k, bs) ∈ dict) ∨
      (k = v ∧ ((v ∉ dict.map Prod.fst ∧ bs = [entry]) ∨
        ∃ bs₀, (v, bs₀) ∈ dict ∧ bs = entry :: bs₀)) := by
  induction dict with
  | nil =>
    simp [insertBucket]
  | cons hd tl ih =>
    rcases hd with ⟨k₀, bs₀⟩
    simp only [List.map_cons, List.nodup_cons] at hnd
    dsimp [insertBucket]
    split_ifs with hkv
    · subst hkv
      simp only [List.mem_cons, Prod.mk.injEq, List.map_cons, not_or, not_true_eq_false,
        false_and, false_or]
      constructor
      · rintro (⟨rfl, rfl⟩ | htl)
        · exact Or.inr ⟨rfl, bs₀, Or.inl ⟨trivial, rfl⟩, rfl⟩
        · have hk : k ≠ k₀ := fun h ↦ hnd.1 (h ▸ List.mem_map.mpr ⟨(k, bs), htl, rfl⟩)
          exact Or.inl ⟨hk, Or.inr htl⟩
      · rintro (⟨hk, ⟨rfl, _⟩ | htl⟩ | ⟨rfl, bs₁, ⟨-, rfl⟩ | htl, rfl⟩)
        · exact absurd rfl hk
        · exact Or.inr htl
        · exact Or.inl ⟨rfl, rfl⟩
        · exact absurd (List.mem_map.mpr ⟨(k, bs₁), htl, rfl⟩) hnd.1
    · simp only [List.mem_cons, Prod.mk.injEq, ih hnd.2, List.map_cons, not_or]
      constructor
      · rintro (⟨rfl, rfl⟩ | ⟨hk, htl⟩ | ⟨rfl, ⟨hvtl, rfl⟩ | ⟨bs₁, htl, rfl⟩⟩)
        · exact Or.inl ⟨hkv, Or.inl ⟨rfl, rfl⟩⟩
        · exact Or.inl ⟨hk, Or.inr htl⟩
        · exact Or.inr ⟨rfl, Or.inl ⟨⟨Ne.symm hkv, hvtl⟩, rfl⟩⟩
        · exact Or.inr ⟨rfl, Or.inr ⟨bs₁, Or.inr htl, rfl⟩⟩
      · rintro (⟨hk, ⟨rfl, rfl⟩ | htl⟩ | ⟨rfl, ⟨⟨-, hvtl⟩, rfl⟩ | ⟨bs₁, ⟨hEq, _⟩ | htl, rfl⟩⟩)
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr (Or.inl ⟨hk, htl⟩)
        · exact Or.inr (Or.inr ⟨rfl, Or.inl ⟨hvtl, rfl⟩⟩)
        · exact absurd hEq.symm hkv
        · exact Or.inr (Or.inr ⟨rfl, Or.inr ⟨bs₁, htl, rfl⟩⟩)

private theorem bucketDictInv_insert {R E V : Type*} [DecidableEq E] [DecidableEq V]
    {I : QuotientAdmissionInput R E V} {seen : List R}
    {dict : List (E × List (BucketRow R))}
    (hinv : BucketDictInv I seen dict) (r : R) :
    BucketDictInv I (r :: seen) (insertBucket dict (I.evidence r) (rowEntry I r)) := by
  rcases hinv with ⟨hnd, hne, hall, hcov⟩
  refine ⟨nodup_insertBucket_keys hnd _ _, ?_, ?_, ?_⟩
  · intro kv hkv
    rcases kv with ⟨k, bs⟩
    rw [mem_insertBucket_iff hnd] at hkv
    rcases hkv with ⟨-, hmem⟩ | ⟨-, ⟨-, rfl⟩ | ⟨bs₀, -, rfl⟩⟩
    · exact hne (k, bs) hmem
    · simp
    · simp
  · intro kv hkv b hb
    rcases kv with ⟨k, bs⟩
    rw [mem_insertBucket_iff hnd] at hkv
    rcases hkv with ⟨-, hmem⟩ | ⟨rfl, ⟨-, rfl⟩ | ⟨bs₀, hmem, rfl⟩⟩
    · have h := hall (k, bs) hmem b hb
      exact ⟨List.mem_cons_of_mem r h.1, h.2⟩
    · simp only [List.mem_singleton] at hb
      subst hb
      exact ⟨List.mem_cons_self, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · simp only [List.mem_cons] at hb
      rcases hb with rfl | hb₀
      · exact ⟨List.mem_cons_self, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · have h := hall (I.evidence r, bs₀) hmem b hb₀
        exact ⟨List.mem_cons_of_mem r h.1, h.2⟩
  · intro r' hr'
    simp only [List.mem_cons] at hr'
    rcases hr' with rfl | hr'_seen
    · by_cases hv : I.evidence r' ∈ dict.map Prod.fst
      · rcases List.mem_map.mp hv with ⟨⟨k₀, bs₀⟩, hmem, hk₀⟩
        dsimp at hk₀
        subst hk₀
        refine ⟨rowEntry I r' :: bs₀, ?_, rowEntry I r', List.mem_cons_self, rfl⟩
        rw [mem_insertBucket_iff hnd]
        exact Or.inr ⟨rfl, Or.inr ⟨bs₀, hmem, rfl⟩⟩
      · refine ⟨[rowEntry I r'], ?_, rowEntry I r', List.mem_cons_self, rfl⟩
        rw [mem_insertBucket_iff hnd]
        exact Or.inr ⟨rfl, Or.inl ⟨hv, rfl⟩⟩
    · rcases hcov r' hr'_seen with ⟨bs₀, hmem, b, hb, hbr⟩
      by_cases heq : I.evidence r' = I.evidence r
      · rw [heq] at hmem ⊢
        refine ⟨rowEntry I r :: bs₀, ?_, b, List.mem_cons_of_mem _ hb, hbr⟩
        rw [mem_insertBucket_iff hnd]
        exact Or.inr ⟨rfl, Or.inr ⟨bs₀, hmem, rfl⟩⟩
      · refine ⟨bs₀, ?_, b, hb, hbr⟩
        rw [mem_insertBucket_iff hnd]
        exact Or.inl ⟨heq, hmem⟩

private theorem buildBuckets_inv {R E V : Type*} [DecidableEq E] [DecidableEq V]
    (I : QuotientAdmissionInput R E V) (rows : List R) :
    BucketDictInv I rows (buildBuckets I rows) := by
  have hgen : ∀ (l : List R) (seen : List R) (dict : List (E × List (BucketRow R))),
      BucketDictInv I seen dict →
      BucketDictInv I (l.reverse ++ seen)
        (l.foldl (fun d r ↦ insertBucket d (I.evidence r) (rowEntry I r)) dict) := by
    intro l
    induction l with
    | nil =>
      intro seen dict h
      simpa using h
    | cons r tl ih =>
      intro seen dict h
      have h1 := ih (r :: seen) (insertBucket dict (I.evidence r) (rowEntry I r))
        (bucketDictInv_insert h r)
      simpa [List.foldl_cons, List.reverse_cons, List.append_assoc] using h1
  have h0 : BucketDictInv I [] ([] : List (E × List (BucketRow R))) := by
    refine ⟨List.nodup_nil, ?_, ?_, ?_⟩ <;> simp
  have hres := hgen rows [] [] h0
  rcases hres with ⟨hnd, hne, hall, hcov⟩
  refine ⟨hnd, hne, ?_, ?_⟩
  · intro kv hkv b hb
    have h := hall kv hkv b hb
    exact ⟨by simpa using h.1, h.2⟩
  · intro r hr
    exact hcov r (by simpa using hr)

private theorem bucketGuardsConstant_eq_true_iff {R : Type*} (bs : List (BucketRow R)) :
    bucketGuardsConstant bs = true ↔
      ∀ b₁ ∈ bs, ∀ b₂ ∈ bs,
        b₁.suppVal = b₂.suppVal ∧
        b₁.particVal = b₂.particVal ∧
        b₁.certAdmVal = b₂.certAdmVal ∧
        b₁.resCompatVal = b₂.resCompatVal ∧
        b₁.resAdmVal = b₂.resAdmVal := by
  cases bs with
  | nil => simp [bucketGuardsConstant]
  | cons b0 rest =>
    simp only [bucketGuardsConstant, List.all_eq_true, Bool.and_eq_true, beq_iff_eq]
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
      exact ⟨h1.1.trans h2.1.symm, h1.2.1.trans h2.2.1.symm, h1.2.2.1.trans h2.2.2.1.symm,
        h1.2.2.2.1.trans h2.2.2.2.1.symm, h1.2.2.2.2.trans h2.2.2.2.2.symm⟩
    · intro h b hb
      have h0 := h b (List.mem_cons_of_mem b0 hb) b0 List.mem_cons_self
      exact ⟨⟨⟨⟨h0.1, h0.2.1⟩, h0.2.2.1⟩, h0.2.2.2.1⟩, h0.2.2.2.2⟩

private theorem buildRecordsFromBuckets_ok_iff {R E : Type*} [DecidableEq R]
    (dict : List (E × List (BucketRow R))) (hne : ∀ kv ∈ dict, kv.2 ≠ []) :
    (∃ recs, buildRecordsFromBuckets dict = .ok recs) ↔
      ∀ kv ∈ dict, bucketGuardsConstant kv.2 = true := by
  induction dict with
  | nil => simp [buildRecordsFromBuckets]
  | cons hd tl ih =>
    rcases hd with ⟨v, bs⟩
    have hbs : bs ≠ [] := hne (v, bs) List.mem_cons_self
    have htl_ne : ∀ kv ∈ tl, kv.2 ≠ [] := fun kv hkv ↦ hne kv (List.mem_cons_of_mem _ hkv)
    cases hbs_eq : bs with
    | nil => exact absurd hbs_eq hbs
    | cons b0 rest =>
      simp only [buildRecordsFromBuckets, buildAtomRecord, List.mem_cons, forall_eq_or_imp]
      split_ifs with hconst
      · simp only [bind, Except.bind, pure, Except.pure, hconst, true_and]
        rw [← ih htl_ne]
        constructor
        · rintro ⟨recs, hrec⟩
          cases htl : buildRecordsFromBuckets tl with
          | error e => rw [htl] at hrec; cases hrec
          | ok tail => exact ⟨tail, rfl⟩
        · rintro ⟨tail, htl⟩
          rw [htl]
          exact ⟨_, rfl⟩
      · simp only [bind, Except.bind, reduceCtorEq, exists_false, false_iff, not_and]
        intro hc
        exact absurd hc hconst

private theorem buildRecordsFromBuckets_spec {R E : Type*} [DecidableEq R]
    {dict : List (E × List (BucketRow R))} {recs : List (AtomRecord R E)}
    (hok : buildRecordsFromBuckets dict = .ok recs) :
    recs.map AtomRecord.evidenceVal = dict.map Prod.fst ∧
    ∀ rec ∈ recs, ∃ bs, (rec.evidenceVal, bs) ∈ dict ∧
      buildAtomRecord rec.evidenceVal bs = .ok rec := by
  induction dict generalizing recs with
  | nil =>
    simp only [buildRecordsFromBuckets, Except.ok.injEq] at hok
    subst hok
    simp
  | cons hd tl ih =>
    rcases hd with ⟨v, bs⟩
    simp only [buildRecordsFromBuckets, bind, Except.bind, pure, Except.pure] at hok
    cases h1 : buildAtomRecord v bs with
    | error e => rw [h1] at hok; cases hok
    | ok rec0 =>
      rw [h1] at hok
      cases h2 : buildRecordsFromBuckets tl with
      | error e => rw [h2] at hok; cases hok
      | ok tail =>
        rw [h2, Except.ok.injEq] at hok
        subst hok
        have hv : rec0.evidenceVal = v := by
          cases bs with
          | nil => simp [buildAtomRecord] at h1
          | cons b0 rest =>
            simp only [buildAtomRecord] at h1
            split_ifs at h1 with hc
            · injection h1 with hrec
              rw [← hrec]
        rcases ih h2 with ⟨hmap, hmem⟩
        refine ⟨by simp [hv, hmap], ?_⟩
        intro rec hrec
        rcases List.mem_cons.mp hrec with rfl | hrec_tl
        · exact ⟨bs, hv ▸ List.mem_cons_self, hv.symm ▸ h1⟩
        · rcases hmem rec hrec_tl with ⟨bs', hmem', hbuild'⟩
          exact ⟨bs', List.mem_cons_of_mem _ hmem', hbuild'⟩

/-- Looking up the evidence value of a record in `quotientAdmission recs` recovers
`decideAtomRecord rec` whenever the record evidence values are duplicate-free. -/
theorem lookupDecision_of_mem {R E : Type*} [DecidableEq E]
    {recs : List (AtomRecord R E)} (hnd : (recs.map AtomRecord.evidenceVal).Nodup)
    {rec : AtomRecord R E} (hrec : rec ∈ recs) :
    lookupDecision (quotientAdmission recs) rec.evidenceVal = decideAtomRecord rec := by
  unfold lookupDecision quotientAdmission
  induction recs with
  | nil => cases hrec
  | cons hd tl ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    simp only [List.map_cons, List.find?_cons]
    rcases List.mem_cons.mp hrec with rfl | htl
    · simp
    · have hne : hd.evidenceVal ≠ rec.evidenceVal := fun h ↦
        hnd.1 (h ▸ List.mem_map.mpr ⟨rec, htl, rfl⟩)
      simp only [decide_eq_false hne]
      exact ih hnd.2 htl

end BucketInvariants

/-- **Specification of Algorithm 1 (`BuildAtoms`, `alg:build-atoms`).**
When `rows` covers the row space `R`, `buildAtoms I rows` returns atom records (rather than a
measurability report) if and only if all five guard predicates are `F_adm`-measurable. -/
theorem buildAtoms_ok_iff_isGuardMeasurable {R E V : Type*}
    [DecidableEq R] [DecidableEq E] [DecidableEq V]
    (I : QuotientAdmissionInput R E V) (rows : List R) (hcov : ∀ r : R, r ∈ rows) :
    (∃ recs, buildAtoms I rows = .ok recs) ↔ I.IsGuardMeasurable := by
  have hinv := buildBuckets_inv I rows
  rcases hinv with ⟨hnd, hne, hall, hdict_cov⟩
  rw [buildAtoms, buildRecordsFromBuckets_ok_iff (buildBuckets I rows) hne]
  constructor
  · intro hconst
    have hpair : ∀ r₁ r₂ : R, I.evidence r₁ = I.evidence r₂ →
        I.supp r₁ = I.supp r₂ ∧ I.partic r₁ = I.partic r₂ ∧
        I.certAdm r₁ = I.certAdm r₂ ∧ I.resCompat r₁ = I.resCompat r₂ ∧
        I.resAdm r₁ = I.resAdm r₂ := by
      intro r₁ r₂ heq
      rcases hdict_cov r₁ (hcov r₁) with ⟨bs₁, hmem₁, b₁, hb₁, hr₁⟩
      rcases hdict_cov r₂ (hcov r₂) with ⟨bs₂, hmem₂, b₂, hb₂, hr₂⟩
      rw [← heq] at hmem₂
      have hbs_eq : bs₁ = bs₂ := by
        have huniq : ∀ {d : List (E × List (BucketRow R))} {k : E} {x y : List (BucketRow R)},
            (d.map Prod.fst).Nodup → (k, x) ∈ d → (k, y) ∈ d → x = y := by
          intro d k x y hnd' hx hy
          induction d with
          | nil => cases hx
          | cons hd tl ih =>
            simp only [List.map_cons, List.nodup_cons] at hnd'
            rcases List.mem_cons.mp hx with h1 | h1 <;>
              rcases List.mem_cons.mp hy with h2 | h2
            · cases h1; cases h2; rfl
            · cases h1
              exact absurd (List.mem_map.mpr ⟨(k, y), h2, rfl⟩) hnd'.1
            · cases h2
              exact absurd (List.mem_map.mpr ⟨(k, x), h1, rfl⟩) hnd'.1
            · exact ih hnd'.2 h1 h2
        exact huniq hnd hmem₁ hmem₂
      subst hbs_eq
      have hc := (bucketGuardsConstant_eq_true_iff bs₁).mp (hconst (I.evidence r₁, bs₁) hmem₁)
        b₁ hb₁ b₂ hb₂
      have h1 := hall (I.evidence r₁, bs₁) hmem₁ b₁ hb₁
      have h2 := hall (I.evidence r₁, bs₁) hmem₁ b₂ hb₂
      rw [← hr₁, ← hr₂]
      exact ⟨h1.2.2.2.1.symm.trans (hc.1.trans h2.2.2.2.1),
        h1.2.2.2.2.1.symm.trans (hc.2.1.trans h2.2.2.2.2.1),
        h1.2.2.2.2.2.1.symm.trans (hc.2.2.1.trans h2.2.2.2.2.2.1),
        h1.2.2.2.2.2.2.1.symm.trans (hc.2.2.2.1.trans h2.2.2.2.2.2.2.1),
        h1.2.2.2.2.2.2.2.symm.trans (hc.2.2.2.2.trans h2.2.2.2.2.2.2.2)⟩
    refine
      { measurable_supp := measurable_evidenceSigmaAlgebra_iff.mpr (fun r₁ r₂ h ↦ (hpair r₁ r₂ h).1)
        measurable_partic :=
          measurable_evidenceSigmaAlgebra_iff.mpr (fun r₁ r₂ h ↦ (hpair r₁ r₂ h).2.1)
        measurable_certAdm :=
          measurable_evidenceSigmaAlgebra_iff.mpr (fun r₁ r₂ h ↦ (hpair r₁ r₂ h).2.2.1)
        measurable_resCompat :=
          measurable_evidenceSigmaAlgebra_iff.mpr (fun r₁ r₂ h ↦ (hpair r₁ r₂ h).2.2.2.1)
        measurable_resAdm :=
          measurable_evidenceSigmaAlgebra_iff.mpr (fun r₁ r₂ h ↦ (hpair r₁ r₂ h).2.2.2.2) }
  · intro hm kv hkv
    rw [bucketGuardsConstant_eq_true_iff]
    intro b₁ hb₁ b₂ hb₂
    have h1 := hall kv hkv b₁ hb₁
    have h2 := hall kv hkv b₂ hb₂
    have heq : I.evidence b₁.row = I.evidence b₂.row := h1.2.1.trans h2.2.1.symm
    exact
      ⟨h1.2.2.2.1.trans ((measurable_evidenceSigmaAlgebra_iff.mp hm.measurable_supp _ _ heq).trans
          h2.2.2.2.1.symm),
       h1.2.2.2.2.1.trans
          ((measurable_evidenceSigmaAlgebra_iff.mp hm.measurable_partic _ _ heq).trans
          h2.2.2.2.2.1.symm),
       h1.2.2.2.2.2.1.trans
          ((measurable_evidenceSigmaAlgebra_iff.mp hm.measurable_certAdm _ _ heq).trans
          h2.2.2.2.2.2.1.symm),
       h1.2.2.2.2.2.2.1.trans
          ((measurable_evidenceSigmaAlgebra_iff.mp hm.measurable_resCompat _ _ heq).trans
          h2.2.2.2.2.2.2.1.symm),
       h1.2.2.2.2.2.2.2.trans
          ((measurable_evidenceSigmaAlgebra_iff.mp hm.measurable_resAdm _ _ heq).trans
          h2.2.2.2.2.2.2.2.symm)⟩

/-- Record-level characterization of every atom `A ∈ P_e` when `buildAtoms I rows = .ok recs`. -/
theorem buildAtoms_atom_record_spec {R E V : Type*}
    [DecidableEq R] [DecidableEq E] [DecidableEq V]
    {I : QuotientAdmissionInput R E V} {rows : List R} (hcov : ∀ r : R, r ∈ rows)
    {recs : List (AtomRecord R E)} (hok : buildAtoms I rows = .ok recs)
    (A : EvidenceAtom I.evidence) :
    ∃ rec ∈ recs,
      (rec.rows : Set R) = (A : Set R) ∧
      (rec.labels : Set SemanticLabel) = I.atomLabels A ∧
      (rec.projLabels : Set AdmissionDecision) = I.atomProjLabels A ∧
      quotientAdmissionMap I recs A = decideAtomRecord rec ∧
      (∀ r ∈ (A : Set R),
        rec.suppVal = I.supp r ∧
        rec.particVal = I.partic r ∧
        rec.certAdmVal = I.certAdm r ∧
        rec.resCompatVal = I.resCompat r ∧
        rec.resAdmVal = I.resAdm r) := by
  have hinv := buildBuckets_inv I rows
  rcases hinv with ⟨hnd, -, hall, hdict_cov⟩
  rcases buildRecordsFromBuckets_spec hok with ⟨hmap, hrec_spec⟩
  have hnd_recs : (recs.map AtomRecord.evidenceVal).Nodup := hmap ▸ hnd
  let r₀ := A.nonempty.choose
  have hr₀ : r₀ ∈ (A : Set R) := A.nonempty.choose_spec
  rcases hdict_cov r₀ (hcov r₀) with ⟨bs₀, hmem₀, -, -, -⟩
  have hv_mem : I.evidence r₀ ∈ recs.map AtomRecord.evidenceVal := by
    rw [hmap]
    exact List.mem_map.mpr ⟨(I.evidence r₀, bs₀), hmem₀, rfl⟩
  rcases List.mem_map.mp hv_mem with ⟨rec, hrec_mem, hrec_val⟩
  rcases hrec_spec rec hrec_mem with ⟨bs, hmem_bs, hbuild⟩
  cases hbs : bs with
  | nil => simp [hbs, buildAtomRecord] at hbuild
  | cons b0 rest =>
    rw [hbs] at hmem_bs hbuild
    simp only [buildAtomRecord] at hbuild
    split_ifs at hbuild with hconst
    · injection hbuild with hrec_eq
      have hc := (bucketGuardsConstant_eq_true_iff (b0 :: rest)).mp hconst
      have hrows : (rec.rows : Set R) = (A : Set R) := by
        ext r
        rw [← hrec_eq]
        simp only [Finset.mem_coe, List.mem_toFinset, List.mem_map]
        constructor
        · rintro ⟨b, hb, rfl⟩
          have hb_inv := hall (rec.evidenceVal, b0 :: rest) hmem_bs b hb
          have heq : I.evidence b.row = I.evidence r₀ := hb_inv.2.1.trans hrec_val
          have hq : quotientMap I.evidence b.row = A :=
            (quotientMap_eq_iff.mpr heq).trans (quotientMap_eq_of_mem hr₀)
          exact hq ▸ mem_quotientMap_self I.evidence b.row
        · intro hrA
          have heq : I.evidence r = rec.evidenceVal :=
            (A.evidence_eq hrA hr₀).trans hrec_val.symm
          rcases hdict_cov r (hcov r) with ⟨bs_r, hmem_r, b, hb, hbr⟩
          rw [heq] at hmem_r
          have hbs_eq : bs_r = b0 :: rest := by
            have huniq : ∀ {d : List (E × List (BucketRow R))} {k : E} {x y : List (BucketRow R)},
                (d.map Prod.fst).Nodup → (k, x) ∈ d → (k, y) ∈ d → x = y := by
              intro d k x y hnd' hx hy
              induction d with
              | nil => cases hx
              | cons hd tl ih =>
                simp only [List.map_cons, List.nodup_cons] at hnd'
                rcases List.mem_cons.mp hx with h1 | h1 <;>
                  rcases List.mem_cons.mp hy with h2 | h2
                · cases h1; cases h2; rfl
                · cases h1; exact absurd (List.mem_map.mpr ⟨(k, y), h2, rfl⟩) hnd'.1
                · cases h2; exact absurd (List.mem_map.mpr ⟨(k, x), h1, rfl⟩) hnd'.1
                · exact ih hnd'.2 h1 h2
            exact huniq hnd hmem_r hmem_bs
          subst hbs_eq
          exact ⟨b, hb, hbr⟩
      have hlabels : (rec.labels : Set SemanticLabel) = I.atomLabels A := by
        ext l
        rw [← hrec_eq, I.mem_atomLabels_iff]
        simp only [Finset.mem_coe, List.mem_toFinset, List.mem_map]
        constructor
        · rintro ⟨b, hb, rfl⟩
          have hb_inv := hall (rec.evidenceVal, b0 :: rest) hmem_bs b hb
          have hrA : b.row ∈ (A : Set R) := by
            rw [← hrows, ← hrec_eq]
            simp only [Finset.mem_coe, List.mem_toFinset, List.mem_map]
            exact ⟨b, hb, rfl⟩
          exact ⟨b.row, hrA, hb_inv.2.2.1.symm⟩
        · rintro ⟨r, hrA, rfl⟩
          rw [← hrows, ← hrec_eq] at hrA
          simp only [Finset.mem_coe, List.mem_toFinset, List.mem_map] at hrA
          rcases hrA with ⟨b, hb, rfl⟩
          have hb_inv := hall (rec.evidenceVal, b0 :: rest) hmem_bs b hb
          exact ⟨b, hb, hb_inv.2.2.1⟩
      have hproj : (rec.projLabels : Set AdmissionDecision) = I.atomProjLabels A := by
        ext d
        rw [← hrec_eq, I.mem_atomProjLabels_iff]
        simp only [Finset.mem_coe, List.mem_toFinset, List.mem_map,
          QuotientAdmissionInput.projLabel_eq_conservativeProj]
        constructor
        · rintro ⟨b, hb, rfl⟩
          have hb_inv := hall (rec.evidenceVal, b0 :: rest) hmem_bs b hb
          have hrA : b.row ∈ (A : Set R) := by
            rw [← hrows, ← hrec_eq]
            simp only [Finset.mem_coe, List.mem_toFinset, List.mem_map]
            exact ⟨b, hb, rfl⟩
          exact ⟨b.row, hrA, congrArg conservativeProj hb_inv.2.2.1.symm⟩
        · rintro ⟨r, hrA, rfl⟩
          rw [← hrows, ← hrec_eq] at hrA
          simp only [Finset.mem_coe, List.mem_toFinset, List.mem_map] at hrA
          rcases hrA with ⟨b, hb, rfl⟩
          have hb_inv := hall (rec.evidenceVal, b0 :: rest) hmem_bs b hb
          exact ⟨b, hb, congrArg conservativeProj hb_inv.2.2.1⟩
      have hdec : quotientAdmissionMap I recs A = decideAtomRecord rec := by
        change lookupDecision (quotientAdmission recs) (I.evidence r₀) = decideAtomRecord rec
        rw [← hrec_val]
        exact lookupDecision_of_mem hnd_recs hrec_mem
      have hguards : ∀ r ∈ (A : Set R),
          rec.suppVal = I.supp r ∧ rec.particVal = I.partic r ∧
          rec.certAdmVal = I.certAdm r ∧ rec.resCompatVal = I.resCompat r ∧
          rec.resAdmVal = I.resAdm r := by
        intro r hrA
        rw [← hrows, ← hrec_eq] at hrA
        simp only [Finset.mem_coe, List.mem_toFinset, List.mem_map] at hrA
        rcases hrA with ⟨b, hb, rfl⟩
        have hb_inv := hall (rec.evidenceVal, b0 :: rest) hmem_bs b hb
        have h0b := hc b0 List.mem_cons_self b hb
        rw [← hrec_eq]
        exact ⟨h0b.1.trans hb_inv.2.2.2.1,
          h0b.2.1.trans hb_inv.2.2.2.2.1,
          h0b.2.2.1.trans hb_inv.2.2.2.2.2.1,
          h0b.2.2.2.1.trans hb_inv.2.2.2.2.2.2.1,
          h0b.2.2.2.2.trans hb_inv.2.2.2.2.2.2.2⟩
      exact ⟨rec, hrec_mem, hrows, hlabels, hproj, hdec, hguards⟩

/-- **Theorem (Correctness and maximality of quotient admission, `thm:correct-maximal`, part 1).**
Assume `BuildAtoms` returns atom records rather than a measurability report. Then
`QuotientAdmission` returns a feasible quotient admission map satisfying `(F1)–(F6)`. -/
theorem quotientAdmission_feasible {R E V : Type*}
    [DecidableEq R] [DecidableEq E] [DecidableEq V]
    {I : QuotientAdmissionInput R E V} {rows : List R} (hcov : ∀ r : R, r ∈ rows)
    {recs : List (AtomRecord R E)} (hok : buildAtoms I rows = .ok recs) :
    I.IsFeasible (quotientAdmissionMap I recs) := by
  have hcard_gt_one : ∀ (A : EvidenceAtom I.evidence) (rec : AtomRecord R E),
      (rec.projLabels : Set AdmissionDecision) = I.atomProjLabels A →
      (1 < rec.projLabels.card ↔ ¬ I.IsProjLabelConst A) := by
    intro A rec hproj
    have hne : rec.projLabels.Nonempty := by
      rcases A.nonempty with ⟨r, hr⟩
      have hm : I.projLabel r ∈ (rec.projLabels : Set AdmissionDecision) :=
        hproj.symm ▸ I.mem_atomProjLabels_iff.mpr ⟨r, hr, rfl⟩
      exact ⟨I.projLabel r, hm⟩
    constructor
    · intro hgt hconst
      rcases I.isProjLabelConst_iff_exists_singleton.mp hconst with ⟨d, hd⟩
      have hset : rec.projLabels = {d} := by
        apply Finset.coe_injective
        simpa [hproj] using hd
      rw [hset, Finset.card_singleton] at hgt
      exact lt_irrefl 1 hgt
    · intro hnot
      have h1 : 1 ≤ rec.projLabels.card := Finset.one_le_card.mpr hne
      rcases Nat.eq_or_lt_of_le h1 with heq | hlt
      · exfalso
        rcases Finset.card_eq_one.mp heq.symm with ⟨d, hd⟩
        apply hnot
        refine I.isProjLabelConst_iff_exists_singleton.mpr ⟨d, ?_⟩
        rw [← hproj, hd, Finset.coe_singleton]
      · exact hlt
  refine
    { block_iff := fun A ↦ by
        rcases buildAtoms_atom_record_spec hcov hok A with ⟨rec, -, -, -, hproj, hdec, -⟩
        rw [hdec, ← hcard_gt_one A rec hproj]
        dsimp [decideAtomRecord]
        split_ifs with h1 h2 h3
        · exact ⟨fun _ ↦ h1, fun _ ↦ rfl⟩
        · exact ⟨(fun h ↦ nomatch h), fun h ↦ absurd h h1⟩
        · exact ⟨(fun h ↦ nomatch h), fun h ↦ absurd h h1⟩
        · exact ⟨(fun h ↦ nomatch h), fun h ↦ absurd h h1⟩
      cert_guard := fun A hFA ↦ by
        rcases buildAtoms_atom_record_spec hcov hok A with ⟨rec, -, -, -, hproj, hdec, hguards⟩
        rw [hdec] at hFA
        dsimp [decideAtomRecord] at hFA
        split_ifs at hFA with h1 h2 h3
        refine ⟨by rw [← hproj, h2.1, Finset.coe_singleton], fun r hr ↦ ?_⟩
        have hg := hguards r hr
        exact ⟨hg.2.2.1.symm.trans h2.2.1, hg.1.symm.trans h2.2.2.1, hg.2.1.symm.trans h2.2.2.2⟩
      res_guard := fun A hFA ↦ by
        rcases buildAtoms_atom_record_spec hcov hok A with ⟨rec, -, -, -, hproj, hdec, hguards⟩
        rw [hdec] at hFA
        dsimp [decideAtomRecord] at hFA
        split_ifs at hFA with h1 h2 h3
        refine ⟨by rw [← hproj, h3.1, Finset.coe_singleton], fun r hr ↦ ?_⟩
        have hg := hguards r hr
        exact ⟨hg.2.2.2.2.symm.trans h3.2.1, hg.2.2.2.1.symm.trans h3.2.2⟩
      low_of_proj_low := fun A hlow ↦ by
        rcases buildAtoms_atom_record_spec hcov hok A with ⟨rec, -, -, -, hproj, hdec, -⟩
        have hfin : rec.projLabels = {.low} := by
          apply Finset.coe_injective
          simpa [hproj] using hlow
        rw [hdec]
        dsimp [decideAtomRecord]
        simp [hfin]
      measurable_eval := measurable_comp_quotientMap I.evidence (quotientAdmissionMap I recs) }

/-- **Theorem (Correctness and maximality of quotient admission, `thm:correct-maximal`, part 2).**
When `BuildAtoms` succeeds, `QuotientAdmission` returns a maximal feasible quotient admission
map (Definition 6). -/
theorem quotientAdmission_maximal {R E V : Type*}
    [DecidableEq R] [DecidableEq E] [DecidableEq V]
    {I : QuotientAdmissionInput R E V} {rows : List R} (hcov : ∀ r : R, r ∈ rows)
    {recs : List (AtomRecord R E)} (hok : buildAtoms I rows = .ok recs) :
    I.IsMaximalFeasible (quotientAdmissionMap I recs) := by
  refine
    { toIsFeasible := quotientAdmission_feasible hcov hok
      cert_of_guard := fun A hcert hguard ↦ by
        rcases buildAtoms_atom_record_spec hcov hok A with ⟨rec, -, -, -, hproj, hdec, hguards⟩
        rcases A.nonempty with ⟨r₀, hr₀⟩
        have hfin : rec.projLabels = {.cert} := by
          apply Finset.coe_injective
          simpa [hproj] using hcert
        have hg := hguards r₀ hr₀
        have hr := hguard r₀ hr₀
        rw [hdec]
        dsimp [decideAtomRecord]
        rw [hfin, Finset.card_singleton, hg.2.2.1, hg.1, hg.2.1, hr.1, hr.2.1, hr.2.2]
        simp
      res_of_guard := fun A hres hguard ↦ by
        rcases buildAtoms_atom_record_spec hcov hok A with ⟨rec, -, -, -, hproj, hdec, hguards⟩
        rcases A.nonempty with ⟨r₀, hr₀⟩
        have hfin : rec.projLabels = {.res} := by
          apply Finset.coe_injective
          simpa [hproj] using hres
        have hg := hguards r₀ hr₀
        have hr := hguard r₀ hr₀
        rw [hdec]
        dsimp [decideAtomRecord]
        rw [hfin, Finset.card_singleton, hg.2.2.2.2, hg.2.2.2.1, hr.1, hr.2]
        simp }

/-- **Theorem (`thm:correct-maximal`, dominance over all feasible evaluators).**
Any maximal feasible quotient admission map `F` (in particular, the output of `QuotientAdmission`)
matches every feasible map `G` on blocked atoms and admits `.cert` and `.res` on every atom where
`G` admits them. -/
theorem isMaximalFeasible_dominates {R E V : Type*} [DecidableEq V]
    {I : QuotientAdmissionInput R E V}
    {F G : EvidenceAtom I.evidence → AdmissionDecision}
    (hF : I.IsMaximalFeasible F) (hG : I.IsFeasible G) (A : EvidenceAtom I.evidence) :
    (G A = .block ↔ F A = .block) ∧
      (G A = .cert → F A = .cert) ∧
      (G A = .res → F A = .res) := by
  refine ⟨(hG.block_iff A).trans (hF.block_iff A).symm, ?_, ?_⟩
  · intro hGC
    rcases hG.cert_guard A hGC with ⟨hproj, hguard⟩
    exact hF.cert_of_guard A hproj hguard
  · intro hGR
    rcases hG.res_guard A hGR with ⟨hproj, hguard⟩
    exact hF.res_of_guard A hproj hguard

/-- Corollary of `quotientAdmission_maximal` and `isMaximalFeasible_dominates`:
`QuotientAdmission` dominates every feasible quotient admission map `G`. -/
theorem quotientAdmission_dominates_feasible {R E V : Type*}
    [DecidableEq R] [DecidableEq E] [DecidableEq V]
    {I : QuotientAdmissionInput R E V} {rows : List R} (hcov : ∀ r : R, r ∈ rows)
    {recs : List (AtomRecord R E)} (hok : buildAtoms I rows = .ok recs)
    {G : EvidenceAtom I.evidence → AdmissionDecision} (hG : I.IsFeasible G)
    (A : EvidenceAtom I.evidence) :
    (G A = .block ↔ quotientAdmissionMap I recs A = .block) ∧
      (G A = .cert → quotientAdmissionMap I recs A = .cert) ∧
      (G A = .res → quotientAdmissionMap I recs A = .res) :=
  isMaximalFeasible_dominates (quotientAdmission_maximal hcov hok) hG A

/-- Uniqueness of the maximal feasible quotient admission map. -/
theorem isMaximalFeasible_unique {R E V : Type*} [DecidableEq V]
    {I : QuotientAdmissionInput R E V}
    {F G : EvidenceAtom I.evidence → AdmissionDecision}
    (hF : I.IsMaximalFeasible F) (hG : I.IsMaximalFeasible G) : F = G := by
  ext A
  have hdomFG := isMaximalFeasible_dominates hF hG.toIsFeasible A
  have hdomGF := isMaximalFeasible_dominates hG hF.toIsFeasible A
  cases hFA : F A with
  | block => exact (hdomFG.1.mpr hFA).symm
  | cert => exact (hdomGF.2.1 hFA).symm
  | res => exact (hdomGF.2.2 hFA).symm
  | low =>
    cases hGA : G A with
    | low => rfl
    | block => exact absurd (hdomFG.1.mp hGA) (by rw [hFA]; decide)
    | cert => exact absurd (hdomFG.2.1 hGA) (by rw [hFA]; decide)
    | res => exact absurd (hdomFG.2.2 hGA) (by rw [hFA]; decide)

end Papers.arxiv_2606_08698
