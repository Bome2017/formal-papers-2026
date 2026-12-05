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

public import Mathlib.Combinatorics.Hypergraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Fintype.Basic
public import Mathlib.MeasureTheory.MeasurableSpace.Basic
public import Mathlib.Order.Setoid.Partition

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.EquivFin

/-!
# Core Definitions for Quotient Admission on Witness-Supported Graph Windows

This module formalizes the foundational objects from Sections 3, 5, and 7 of Yushan Li,
"Quotient Admission Algorithms for Witness-Supported Graph Windows" (`arXiv:2606.08698`):

- Graph-window rows (`GraphWindowRow`, Section 3).
- Admissible evidence maps, the induced evidence sigma-algebra `F_adm = σ(e)`, equivalence
  relation `~_e`, atom partition `P_e`, and quotient map `q_e` (Section 3).
- Semantic labels `O = {C, R, D, L}`, admission decisions `A = {C, R, L, block}`, and the
  conservative projection `π : O → A` (Section 3).
- Finite witness-support hypergraphs `H_r = (V_r, W_r)` with a canonical bridge to Mathlib's
  `Hypergraph`, support surface `Σ_r^{sup}`, candidate-support surface `St_r(q_r)`, and the
  derived predicates `supp` and `partic` (Section 5).
- Quotient admission problem instances, atom-level guard measurability, certificate-valid atoms,
  feasible quotient admission maps `(F1)–(F6)`, maximal feasible maps, and magnitude-only
  evaluators (Sections 3, 5, and 7).
-/

public section

namespace Papers.arxiv_2606_08698

/-- A graph-window row `r = (G_r, q_r, W_r, η_r)` consisting of a finite graph window on
`windowVertices`, a distinguished candidate token `candidate`, a finite witness pool
`witnessPool`, and admissible metadata `metadata`. -/
@[ext]
structure GraphWindowRow (V W M : Type*) where
  /-- The finite vertex set of the graph window `G_r`. -/
  windowVertices : Finset V
  /-- The graph structure `G_r` on the vertex universe, supported on `windowVertices`. -/
  graph : SimpleGraph V
  /-- Every adjacent pair of vertices in `G_r` belongs to `windowVertices`. -/
  adj_mem_window : ∀ ⦃u v : V⦄, graph.Adj u v → u ∈ windowVertices
  /-- The distinguished candidate token `q_r`. -/
  candidate : V
  /-- The finite witness pool `W_r`. -/
  witnessPool : Finset W
  /-- Any remaining admissible metadata `η_r`. -/
  metadata : M

/-- The right endpoint of an edge in a graph-window row also lies in `windowVertices`. -/
theorem GraphWindowRow.adj_mem_window_right {V W M : Type*} (r : GraphWindowRow V W M)
    {u v : V} (h : r.graph.Adj u v) : v ∈ r.windowVertices :=
  r.adj_mem_window h.symm

/-- The admissible evidence sigma-algebra `F_adm = σ(e)` on the row space `R`, defined as the
pullback of the discrete sigma-algebra `⊤` on the evidence space `E` along `e`. -/
@[instance_reducible]
def evidenceSigmaAlgebra {R E : Type*} (e : R → E) : MeasurableSpace R :=
  MeasurableSpace.comap e ⊤

/-- Measurability of a set in `evidenceSigmaAlgebra e` is equivalent to being a preimage under
`e`. -/
theorem measurableSet_evidenceSigmaAlgebra_iff {R E : Type*} {e : R → E} {P : Set R} :
    @MeasurableSet R (evidenceSigmaAlgebra e) P ↔ ∃ S : Set E, e ⁻¹' S = P := by
  simp [MeasurableSpace.measurableSet_comap]

/-- The evidence equivalence relation `r ~_e r' ↔ e r = e r'`, realized canonically as
`Setoid.ker e`. -/
abbrev evidenceSetoid {R E : Type*} (e : R → E) : Setoid R :=
  Setoid.ker e

/-- The evidence fiber (atom) `A_v = e⁻¹({v})` associated with an evidence value `v : E`. -/
def evidenceAtom {R E : Type*} (e : R → E) (v : E) : Set R :=
  e ⁻¹' {v}

/-- `evidenceAtom e v` equals the preimage `e ⁻¹' {v}`. -/
theorem evidenceAtom_eq_preimage {R E : Type*} (e : R → E) (v : E) :
    evidenceAtom e v = e ⁻¹' {v} := by
  rfl

/-- Membership in `evidenceAtom e v`. -/
@[simp]
theorem mem_evidenceAtom_iff {R E : Type*} {e : R → E} {v : E} {r : R} :
    r ∈ evidenceAtom e v ↔ e r = v :=
  Iff.rfl

/-- The evidence atom partition `P_e = {A_v : v ∈ im(e)}`, equal to the equivalence classes of
`Setoid.ker e`. -/
def evidencePartition {R E : Type*} (e : R → E) : Set (Set R) :=
  (evidenceSetoid e).classes

/-- An atom belongs to `evidencePartition e` iff it is the fiber `e⁻¹({v})` of some value
`v ∈ Set.range e`. -/
theorem mem_evidencePartition_iff {R E : Type*} {e : R → E} {A : Set R} :
    A ∈ evidencePartition e ↔ ∃ v ∈ Set.range e, A = evidenceAtom e v := by
  constructor
  · rintro ⟨r, rfl⟩
    exact ⟨e r, ⟨r, rfl⟩, rfl⟩
  · rintro ⟨v, ⟨r, rfl⟩, rfl⟩
    exact ⟨r, rfl⟩

/-- Every fiber `evidenceAtom e (e r)` belongs to `evidencePartition e`. -/
theorem evidenceAtom_mem_evidencePartition {R E : Type*} (e : R → E) (r : R) :
    evidenceAtom e (e r) ∈ evidencePartition e :=
  mem_evidencePartition_iff.mpr ⟨e r, ⟨r, rfl⟩, rfl⟩

/-- The atom partition `evidencePartition e` is a set-theoretic partition of `R`. -/
theorem isPartition_evidencePartition {R E : Type*} (e : R → E) :
    Setoid.IsPartition (evidencePartition e) :=
  Setoid.isPartition_classes (evidenceSetoid e)

/-- The type of evidence atoms `P_e` induced by `e : R → E`. -/
abbrev EvidenceAtom {R E : Type*} (e : R → E) : Type _ :=
  evidencePartition e

/-- Every evidence atom is nonempty. -/
theorem EvidenceAtom.nonempty {R E : Type*} {e : R → E} (A : EvidenceAtom e) :
    (A : Set R).Nonempty :=
  Setoid.nonempty_of_mem_partition (isPartition_evidencePartition e) A.property

/-- Any two rows in the same evidence atom have equal evidence values. -/
theorem EvidenceAtom.evidence_eq {R E : Type*} {e : R → E} (A : EvidenceAtom e)
    {r r' : R} (hr : r ∈ (A : Set R)) (hr' : r' ∈ (A : Set R)) : e r = e r' := by
  rcases mem_evidencePartition_iff.mp A.property with ⟨v, -, hA⟩
  rw [hA] at hr hr'
  exact hr.trans hr'.symm

/-- The quotient map `q_e : R → P_e` sending each row `r` to its evidence atom `e⁻¹({e r})`. -/
def quotientMap {R E : Type*} (e : R → E) (r : R) : EvidenceAtom e :=
  ⟨evidenceAtom e (e r), evidenceAtom_mem_evidencePartition e r⟩

/-- Each row belongs to its image under `quotientMap e`. -/
theorem mem_quotientMap_self {R E : Type*} (e : R → E) (r : R) :
    r ∈ (quotientMap e r : Set R) := by
  simp [quotientMap]

/-- Membership in the atom `quotientMap e r`. -/
theorem mem_quotientMap_iff {R E : Type*} {e : R → E} {r r' : R} :
    r' ∈ (quotientMap e r : Set R) ↔ e r' = e r := by
  simp [quotientMap]

/-- If `r ∈ A`, then `quotientMap e r = A`. -/
theorem quotientMap_eq_of_mem {R E : Type*} {e : R → E} {A : EvidenceAtom e} {r : R}
    (hr : r ∈ (A : Set R)) : quotientMap e r = A := by
  apply Subtype.ext
  exact Setoid.eq_of_mem_classes (quotientMap e r).property (mem_quotientMap_self e r)
    A.property hr

/-- Two rows map to the same evidence atom iff they have the same evidence value. -/
theorem quotientMap_eq_iff {R E : Type*} {e : R → E} {r r' : R} :
    quotientMap e r = quotientMap e r' ↔ e r = e r' := by
  constructor
  · intro h
    have hr : r ∈ (quotientMap e r' : Set R) := h ▸ mem_quotientMap_self e r
    exact hr
  · intro h
    apply Subtype.ext
    ext x
    simp only [quotientMap, mem_evidenceAtom_iff, h]

/-- The quotient map `q_e : R → P_e` is surjective. -/
theorem quotientMap_surjective {R E : Type*} (e : R → E) :
    Function.Surjective (quotientMap e) := by
  intro A
  rcases A.nonempty with ⟨r, hr⟩
  exact ⟨r, quotientMap_eq_of_mem hr⟩

/-- Two atoms in `P_e` that share a row are equal. -/
theorem EvidenceAtom.eq_of_mem {R E : Type*} {e : R → E} {A B : EvidenceAtom e} {r : R}
    (hA : r ∈ (A : Set R)) (hB : r ∈ (B : Set R)) : A = B := by
  rw [← quotientMap_eq_of_mem hA, quotientMap_eq_of_mem hB]

/-- Equivalence between `EvidenceAtom e` and `Set.range e`, witnessing finiteness of `P_e`
whenever `R` is finite. -/
noncomputable def evidenceAtomEquivRange {R E : Type*} (e : R → E) :
    EvidenceAtom e ≃ Set.range e where
  toFun A :=
    let r := A.nonempty.choose
    ⟨e r, ⟨r, rfl⟩⟩
  invFun v := ⟨evidenceAtom e v.1, mem_evidencePartition_iff.mpr ⟨v.1, v.2, rfl⟩⟩
  left_inv A := by
    apply Subtype.ext
    rcases mem_evidencePartition_iff.mp A.property with ⟨v, -, hA⟩
    have hr : A.nonempty.choose ∈ evidenceAtom e v := hA ▸ A.nonempty.choose_spec
    have hev : e A.nonempty.choose = v := hr
    change evidenceAtom e (e A.nonempty.choose) = (A : Set R)
    rw [hev, hA]
  right_inv v := by
    apply Subtype.ext
    let A : EvidenceAtom e := ⟨evidenceAtom e v.1, mem_evidencePartition_iff.mpr ⟨v.1, v.2, rfl⟩⟩
    exact A.nonempty.choose_spec

/-- `EvidenceAtom e` is finite whenever `R` is finite. -/
instance instFiniteEvidenceAtom {R E : Type*} [Finite R] (e : R → E) :
    Finite (EvidenceAtom e) :=
  Finite.of_surjective (quotientMap e) (quotientMap_surjective e)

/-- The semantic label set `O = {C, R, D, L}` of Definition 3. -/
inductive SemanticLabel : Type
  /-- Certificate-primary (`C`). -/
  | cert
  /-- Residual-primary (`R`). -/
  | res
  /-- Dual information (`D`). -/
  | dual
  /-- Low-confidence (`L`). -/
  | low
  deriving DecidableEq, Repr

/-- `Fintype` instance on `SemanticLabel`. -/
instance instFintypeSemanticLabel : Fintype SemanticLabel where
  elems := {.cert, .res, .dual, .low}
  complete x := by cases x <;> decide

/-- The admission output set `A = {C, R, L, block}` of Definition 3. -/
inductive AdmissionDecision : Type
  /-- Certificate admission (`C`). -/
  | cert
  /-- Residual admission (`R`). -/
  | res
  /-- Low-confidence admission (`L`). -/
  | low
  /-- Blocked atom (`block`). -/
  | block
  deriving DecidableEq, Repr

/-- `Fintype` instance on `AdmissionDecision`. -/
instance instFintypeAdmissionDecision : Fintype AdmissionDecision where
  elems := {.cert, .res, .low, .block}
  complete x := by cases x <;> decide

/-- The conservative projection `π : O → A` mapping `C ↦ C`, `R ↦ R`, `D ↦ L`, and `L ↦ L`. -/
@[expose]
def conservativeProj : SemanticLabel → AdmissionDecision
  | .cert => .cert
  | .res => .res
  | .dual => .low
  | .low => .low

/-- The conservative projection never outputs `.block`. -/
theorem conservativeProj_ne_block (o : SemanticLabel) :
    conservativeProj o ≠ .block := by
  cases o <;> decide

/-- Value of `conservativeProj` on `.cert`. -/
@[simp]
theorem conservativeProj_cert : conservativeProj .cert = .cert := rfl

/-- Value of `conservativeProj` on `.res`. -/
@[simp]
theorem conservativeProj_res : conservativeProj .res = .res := rfl

/-- Value of `conservativeProj` on `.dual`. -/
@[simp]
theorem conservativeProj_dual : conservativeProj .dual = .low := rfl

/-- Value of `conservativeProj` on `.low`. -/
@[simp]
theorem conservativeProj_low : conservativeProj .low = .low := rfl

/-- A finite witness-support hypergraph `H_r = (V_r, W_r)` for a row `r`, carrying a finite
vertex set `vertices`, a finite family of hyperedges `edges` contained in `vertices`, and a
distinguished candidate token `candidate ∈ vertices` (Definition 7). -/
@[ext]
structure WitnessHypergraph (V : Type*) where
  /-- The finite vertex set `V_r` encoding candidate and witness-support tokens. -/
  vertices : Finset V
  /-- The finite collection of witness hyperedges `W_r`. -/
  edges : Finset (Finset V)
  /-- The distinguished candidate token `q_r`. -/
  candidate : V
  /-- Membership of the candidate token `q_r ∈ V_r`. -/
  candidate_mem : candidate ∈ vertices
  /-- Every hyperedge `W ∈ W_r` is a subset of `V_r`. -/
  edge_subset : ∀ ⦃W : Finset V⦄, W ∈ edges → W ⊆ vertices

/-- Canonical bridge from `WitnessHypergraph V` to Mathlib's `Hypergraph V`. -/
def WitnessHypergraph.toHypergraph {V : Type*} (H : WitnessHypergraph V) : Hypergraph V where
  vertexSet := (H.vertices : Set V)
  edgeSet := (fun W : Finset V ↦ (W : Set V)) '' (H.edges : Set (Finset V))
  subset_vertexSet_of_mem_edgeSet' := by
    rintro _ ⟨W, hW, rfl⟩ x hx
    exact H.edge_subset hW hx

/-- The support surface `Σ_r^{sup} = ⋃_{W ∈ W_r} W` of a witness-support hypergraph. -/
@[expose]
def WitnessHypergraph.supportSurface {V : Type*} [DecidableEq V] (H : WitnessHypergraph V) :
    Finset V :=
  H.edges.biUnion id

/-- Membership in `H.supportSurface`. -/
theorem WitnessHypergraph.mem_supportSurface_iff {V : Type*} [DecidableEq V]
    {H : WitnessHypergraph V} {x : V} :
    x ∈ H.supportSurface ↔ ∃ W ∈ H.edges, x ∈ W := by
  simp [WitnessHypergraph.supportSurface]

/-- The support surface coincides as a set with the union of edges of `H.toHypergraph`. -/
theorem WitnessHypergraph.coe_supportSurface_eq_sUnion {V : Type*} [DecidableEq V]
    (H : WitnessHypergraph V) :
    (H.supportSurface : Set V) = ⋃₀ H.toHypergraph.edgeSet := by
  ext x
  simp only [Finset.mem_coe, WitnessHypergraph.mem_supportSurface_iff, Set.mem_sUnion,
    WitnessHypergraph.toHypergraph, Set.mem_image, Finset.mem_coe]
  constructor
  · rintro ⟨W, hW, hx⟩
    exact ⟨(W : Set V), ⟨W, hW, rfl⟩, hx⟩
  · rintro ⟨_, ⟨W, hW, rfl⟩, hx⟩
    exact ⟨W, hW, hx⟩

/-- The candidate-support surface `St_r(q_r) = ⋃ {W ∈ W_r : q_r ∈ W}`. -/
@[expose]
def WitnessHypergraph.candidateSupportSurface {V : Type*} [DecidableEq V]
    (H : WitnessHypergraph V) : Finset V :=
  (H.edges.filter (H.candidate ∈ ·)).biUnion id

/-- Membership in `H.candidateSupportSurface`. -/
theorem WitnessHypergraph.mem_candidateSupportSurface_iff {V : Type*} [DecidableEq V]
    {H : WitnessHypergraph V} {x : V} :
    x ∈ H.candidateSupportSurface ↔ ∃ W ∈ H.edges, H.candidate ∈ W ∧ x ∈ W := by
  simp [WitnessHypergraph.candidateSupportSurface, and_assoc]

/-- The candidate-support surface is contained in the support surface. -/
theorem WitnessHypergraph.candidateSupportSurface_subset_supportSurface {V : Type*}
    [DecidableEq V] (H : WitnessHypergraph V) :
    H.candidateSupportSurface ⊆ H.supportSurface := by
  intro x hx
  rcases H.mem_candidateSupportSurface_iff.mp hx with ⟨W, hW, -, hxW⟩
  exact H.mem_supportSurface_iff.mpr ⟨W, hW, hxW⟩

/-- `H.candidateSupportSurface` is nonempty iff some hyperedge contains `H.candidate`. -/
theorem WitnessHypergraph.candidateSupportSurface_nonempty_iff {V : Type*} [DecidableEq V]
    (H : WitnessHypergraph V) :
    H.candidateSupportSurface.Nonempty ↔ ∃ W ∈ H.edges, H.candidate ∈ W := by
  constructor
  · rintro ⟨x, hx⟩
    rcases H.mem_candidateSupportSurface_iff.mp hx with ⟨W, hW, hq, -⟩
    exact ⟨W, hW, hq⟩
  · rintro ⟨W, hW, hq⟩
    exact ⟨H.candidate, H.mem_candidateSupportSurface_iff.mpr ⟨W, hW, hq, hq⟩⟩

/-- The row support predicate `supp(r) = 1[Σ_r^{sup} ≠ ∅]`. -/
@[expose]
def WitnessHypergraph.supp {V : Type*} [DecidableEq V] (H : WitnessHypergraph V) : Bool :=
  decide H.supportSurface.Nonempty

/-- `H.supportSurface` is nonempty iff some hyperedge in `H.edges` is nonempty. -/
theorem WitnessHypergraph.supportSurface_nonempty_iff {V : Type*} [DecidableEq V]
    (H : WitnessHypergraph V) :
    H.supportSurface.Nonempty ↔ ∃ W ∈ H.edges, W.Nonempty := by
  constructor
  · rintro ⟨x, hx⟩
    rcases H.mem_supportSurface_iff.mp hx with ⟨W, hW, hxW⟩
    exact ⟨W, hW, x, hxW⟩
  · rintro ⟨W, hW, x, hxW⟩
    exact ⟨x, H.mem_supportSurface_iff.mpr ⟨W, hW, hxW⟩⟩

/-- Characterization of `H.supp = true`. -/
theorem WitnessHypergraph.supp_eq_true_iff {V : Type*} [DecidableEq V]
    (H : WitnessHypergraph V) :
    H.supp = true ↔ H.supportSurface.Nonempty := by
  simp [WitnessHypergraph.supp]

/-- Characterization of `H.supp = false`. -/
theorem WitnessHypergraph.supp_eq_false_iff {V : Type*} [DecidableEq V]
    (H : WitnessHypergraph V) :
    H.supp = false ↔ ¬ H.supportSurface.Nonempty := by
  simp [WitnessHypergraph.supp]

/-- The row candidate-participation predicate `part(r) = 1[St_r(q_r) ≠ ∅]`. -/
@[expose]
def WitnessHypergraph.partic {V : Type*} [DecidableEq V] (H : WitnessHypergraph V) : Bool :=
  decide H.candidateSupportSurface.Nonempty

/-- Characterization of `H.partic = true`. -/
theorem WitnessHypergraph.partic_eq_true_iff {V : Type*} [DecidableEq V]
    (H : WitnessHypergraph V) :
    H.partic = true ↔ H.candidateSupportSurface.Nonempty := by
  simp [WitnessHypergraph.partic]

/-- Characterization of `H.partic = false`. -/
theorem WitnessHypergraph.partic_eq_false_iff {V : Type*} [DecidableEq V]
    (H : WitnessHypergraph V) :
    H.partic = false ↔ ¬ H.candidateSupportSurface.Nonempty := by
  simp [WitnessHypergraph.partic]

/-- Candidate participation implies nonempty support surface. -/
theorem WitnessHypergraph.supp_eq_true_of_partic {V : Type*} [DecidableEq V]
    {H : WitnessHypergraph V} (h : H.partic = true) : H.supp = true := by
  rw [H.supp_eq_true_iff]
  rw [H.partic_eq_true_iff] at h
  exact h.mono H.candidateSupportSurface_subset_supportSurface

/-- An instance of the quotient admission problem (Definition 4), carrying the evidence map `e`,
semantic labeling `ℓ`, witness-support hypergraphs `{H_r}`, and the predicates `adm_cert`,
`κ`, and `adm_res`. The support predicates `supp` and `partic` are derived directly from `H_r`
as in Definition 7 and Algorithm 1. -/
@[ext]
structure QuotientAdmissionInput (R E V : Type*) where
  /-- Admissible evidence map `e : R → E`. -/
  evidence : R → E
  /-- Semantic labeling `ℓ : R → O`. -/
  label : R → SemanticLabel
  /-- Witness-support hypergraph `H_r` for each row `r`. -/
  hypergraph : R → WitnessHypergraph V
  /-- Certificate admissibility predicate `adm_cert : R → Bool`. -/
  certAdm : R → Bool
  /-- Residual support compatibility predicate `κ : R → Bool`. -/
  resCompat : R → Bool
  /-- Residual admissibility predicate `adm_res : R → Bool`. -/
  resAdm : R → Bool

/-- Derived row support predicate `supp(r)` for a quotient admission input. -/
@[expose]
def QuotientAdmissionInput.supp {R E V : Type*} [DecidableEq V]
    (I : QuotientAdmissionInput R E V) (r : R) : Bool :=
  (I.hypergraph r).supp

/-- `I.supp r` equals the hypergraph support predicate `(I.hypergraph r).supp`. -/
theorem QuotientAdmissionInput.supp_eq_hypergraph_supp {R E V : Type*} [DecidableEq V]
    (I : QuotientAdmissionInput R E V) (r : R) :
    I.supp r = (I.hypergraph r).supp := by
  rfl

/-- Derived row candidate-participation predicate `part(r)` for a quotient admission input. -/
@[expose]
def QuotientAdmissionInput.partic {R E V : Type*} [DecidableEq V]
    (I : QuotientAdmissionInput R E V) (r : R) : Bool :=
  (I.hypergraph r).partic

/-- `I.partic r` equals the hypergraph candidate-participation predicate
`(I.hypergraph r).partic`. -/
theorem QuotientAdmissionInput.partic_eq_hypergraph_partic {R E V : Type*} [DecidableEq V]
    (I : QuotientAdmissionInput R E V) (r : R) :
    I.partic r = (I.hypergraph r).partic := by
  rfl

/-- Projected semantic label `π(ℓ(r))` of a row `r`. -/
@[expose]
def QuotientAdmissionInput.projLabel {R E V : Type*}
    (I : QuotientAdmissionInput R E V) (r : R) : AdmissionDecision :=
  conservativeProj (I.label r)

/-- `I.projLabel r` equals the conservative projection `conservativeProj (I.label r)`. -/
theorem QuotientAdmissionInput.projLabel_eq_conservativeProj {R E V : Type*}
    (I : QuotientAdmissionInput R E V) (r : R) :
    I.projLabel r = conservativeProj (I.label r) := by
  rfl

/-- Atom-level guard measurability (Definitions 4 and 8): all five guard predicates `supp`,
`partic`, `certAdm`, `resCompat`, and `resAdm` are `F_adm`-measurable. -/
structure QuotientAdmissionInput.IsGuardMeasurable {R E V : Type*} [DecidableEq V]
    (I : QuotientAdmissionInput R E V) : Prop where
  /-- `supp` is `F_adm`-measurable. -/
  measurable_supp : @Measurable R Bool (evidenceSigmaAlgebra I.evidence) ⊤ I.supp
  /-- `partic` is `F_adm`-measurable. -/
  measurable_partic : @Measurable R Bool (evidenceSigmaAlgebra I.evidence) ⊤ I.partic
  /-- `certAdm` is `F_adm`-measurable. -/
  measurable_certAdm : @Measurable R Bool (evidenceSigmaAlgebra I.evidence) ⊤ I.certAdm
  /-- `resCompat` is `F_adm`-measurable. -/
  measurable_resCompat : @Measurable R Bool (evidenceSigmaAlgebra I.evidence) ⊤ I.resCompat
  /-- `resAdm` is `F_adm`-measurable. -/
  measurable_resAdm : @Measurable R Bool (evidenceSigmaAlgebra I.evidence) ⊤ I.resAdm

/-- A function `f : R → X` is `evidenceSigmaAlgebra e`-measurable (with discrete codomain `⊤`)
iff it is constant on every evidence atom (equivalently `e r = e r' → f r = f r'`). -/
theorem measurable_evidenceSigmaAlgebra_iff {R E X : Type*} {e : R → E} {f : R → X} :
    @Measurable R X (evidenceSigmaAlgebra e) ⊤ f ↔ ∀ r r' : R, e r = e r' → f r = f r' := by
  constructor
  · intro hf r r' hrr'
    have hm : @MeasurableSet R (evidenceSigmaAlgebra e) (f ⁻¹' {f r}) := hf trivial
    rcases measurableSet_evidenceSigmaAlgebra_iff.mp hm with ⟨S, hS⟩
    have hr : r ∈ e ⁻¹' S := by
      rw [hS]
      exact Set.mem_singleton (f r)
    have hr' : r' ∈ e ⁻¹' S := by
      change e r' ∈ S
      rw [← hrr']
      exact hr
    rw [hS] at hr'
    exact hr'.symm
  · intro hconst s _
    rw [measurableSet_evidenceSigmaAlgebra_iff]
    refine ⟨e '' (f ⁻¹' s), ?_⟩
    ext r
    constructor
    · rintro ⟨r', hr', herr'⟩
      change f r ∈ s
      rw [← hconst r' r herr']
      exact hr'
    · intro hr
      exact ⟨r, hr, rfl⟩

/-- Canonical atom-level value `f̄(A)` of a function `f : R → X` that is constant on atoms,
obtained by evaluating `f` at a representative of the nonempty atom `A`. -/
noncomputable def factorAtom {R E X : Type*} {e : R → E} (f : R → X) (A : EvidenceAtom e) : X :=
  f A.nonempty.choose

/-- When `f` is `F_adm`-measurable, `factorAtom f A = f r` for every `r ∈ A`. -/
theorem factorAtom_eq_of_mem {R E X : Type*} {e : R → E} {f : R → X}
    (hf : @Measurable R X (evidenceSigmaAlgebra e) ⊤ f) {A : EvidenceAtom e} {r : R}
    (hr : r ∈ (A : Set R)) : factorAtom f A = f r := by
  have hconst := measurable_evidenceSigmaAlgebra_iff.mp hf
  exact hconst _ _ (A.evidence_eq A.nonempty.choose_spec hr)

/-- When `f` is `F_adm`-measurable, `factorAtom f (quotientMap e r) = f r`. -/
theorem factorAtom_quotientMap {R E X : Type*} {e : R → E} {f : R → X}
    (hf : @Measurable R X (evidenceSigmaAlgebra e) ⊤ f) (r : R) :
    factorAtom f (quotientMap e r) = f r :=
  factorAtom_eq_of_mem hf (mem_quotientMap_self e r)

/-- Semantic label set `Lab(A) = {ℓ(r) : r ∈ A}` of an atom `A`. -/
def QuotientAdmissionInput.atomLabels {R E V : Type*}
    (I : QuotientAdmissionInput R E V) (A : EvidenceAtom I.evidence) : Set SemanticLabel :=
  I.label '' (A : Set R)

/-- Membership in `I.atomLabels A`. -/
theorem QuotientAdmissionInput.mem_atomLabels_iff {R E V : Type*}
    {I : QuotientAdmissionInput R E V} {A : EvidenceAtom I.evidence} {l : SemanticLabel} :
    l ∈ I.atomLabels A ↔ ∃ r ∈ (A : Set R), I.label r = l := by
  rfl

/-- Projected semantic label set `PLab(A) = {π(ℓ(r)) : r ∈ A}` of an atom `A`. -/
def QuotientAdmissionInput.atomProjLabels {R E V : Type*}
    (I : QuotientAdmissionInput R E V) (A : EvidenceAtom I.evidence) : Set AdmissionDecision :=
  I.projLabel '' (A : Set R)

/-- Membership in `I.atomProjLabels A`. -/
theorem QuotientAdmissionInput.mem_atomProjLabels_iff {R E V : Type*}
    {I : QuotientAdmissionInput R E V} {A : EvidenceAtom I.evidence} {d : AdmissionDecision} :
    d ∈ I.atomProjLabels A ↔ ∃ r ∈ (A : Set R), I.projLabel r = d := by
  rfl

/-- `π ∘ ℓ` is constant on an atom `A` iff all rows in `A` share the same projected label. -/
def QuotientAdmissionInput.IsProjLabelConst {R E V : Type*}
    (I : QuotientAdmissionInput R E V) (A : EvidenceAtom I.evidence) : Prop :=
  ∀ r ∈ (A : Set R), ∀ r' ∈ (A : Set R), I.projLabel r = I.projLabel r'

/-- Characterization of `I.IsProjLabelConst A`. -/
theorem QuotientAdmissionInput.isProjLabelConst_iff {R E V : Type*}
    {I : QuotientAdmissionInput R E V} {A : EvidenceAtom I.evidence} :
    I.IsProjLabelConst A ↔
      ∀ r ∈ (A : Set R), ∀ r' ∈ (A : Set R), I.projLabel r = I.projLabel r' := by
  rfl

/-- `PLab(A) = {d}` iff every row in `A` has projected label `d`. -/
theorem QuotientAdmissionInput.atomProjLabels_eq_singleton_iff {R E V : Type*}
    {I : QuotientAdmissionInput R E V} {A : EvidenceAtom I.evidence} {d : AdmissionDecision} :
    I.atomProjLabels A = {d} ↔ ∀ r ∈ (A : Set R), I.projLabel r = d := by
  constructor
  · intro h r hr
    have hm : I.projLabel r ∈ I.atomProjLabels A := ⟨r, hr, rfl⟩
    rw [h] at hm
    exact hm
  · intro h
    ext x
    constructor
    · rintro ⟨r, hr, rfl⟩
      exact h r hr
    · intro hx
      rcases A.nonempty with ⟨r, hr⟩
      exact ⟨r, hr, (h r hr).trans hx.symm⟩

/-- `I.IsProjLabelConst A` holds iff `I.atomProjLabels A` is a singleton. -/
theorem QuotientAdmissionInput.isProjLabelConst_iff_exists_singleton {R E V : Type*}
    {I : QuotientAdmissionInput R E V} {A : EvidenceAtom I.evidence} :
    I.IsProjLabelConst A ↔ ∃ d : AdmissionDecision, I.atomProjLabels A = {d} := by
  constructor
  · intro hc
    rcases A.nonempty with ⟨r₀, hr₀⟩
    refine ⟨I.projLabel r₀, I.atomProjLabels_eq_singleton_iff.mpr ?_⟩
    intro r hr
    exact hc r hr r₀ hr₀
  · rintro ⟨d, hd⟩ r hr r' hr'
    have h := I.atomProjLabels_eq_singleton_iff.mp hd
    exact (h r hr).trans (h r' hr').symm

/-- Certificate-valid atom (Definition 9): some row `r ∈ A` has nonempty support surface
`Σ_r^{sup} ≠ ∅` and a hyperedge `W ∈ W_r` containing `q_r`, and `certAdm(A) = 1`. -/
def QuotientAdmissionInput.IsCertValidAtom {R E V : Type*} [DecidableEq V]
    (I : QuotientAdmissionInput R E V) (A : EvidenceAtom I.evidence) : Prop :=
  (∃ r ∈ (A : Set R),
    (I.hypergraph r).supportSurface.Nonempty ∧
    ∃ W ∈ (I.hypergraph r).edges, (I.hypergraph r).candidate ∈ W) ∧
  (∀ r ∈ (A : Set R), I.certAdm r = true)

/-- Characterization of `I.IsCertValidAtom A`. -/
theorem QuotientAdmissionInput.isCertValidAtom_iff {R E V : Type*} [DecidableEq V]
    {I : QuotientAdmissionInput R E V} {A : EvidenceAtom I.evidence} :
    I.IsCertValidAtom A ↔
      (∃ r ∈ (A : Set R),
        (I.hypergraph r).supportSurface.Nonempty ∧
        ∃ W ∈ (I.hypergraph r).edges, (I.hypergraph r).candidate ∈ W) ∧
      (∀ r ∈ (A : Set R), I.certAdm r = true) := by
  rfl

/-- Feasible quotient admission map `F : P_e → A` (Definition 5, constraints `(F1)–(F6)`).
Constraint `(F1)` is encoded by `F` factoring through `EvidenceAtom I.evidence`, and `(F6)` is
encoded by `measurable_eval`. -/
structure QuotientAdmissionInput.IsFeasible {R E V : Type*} [DecidableEq V]
    (I : QuotientAdmissionInput R E V) (F : EvidenceAtom I.evidence → AdmissionDecision) : Prop
    where
  /-- `(F2)` Projected-label blocking: `F(A) = block` iff `π ∘ ℓ` is not constant on `A`. -/
  block_iff : ∀ A : EvidenceAtom I.evidence, F A = .block ↔ ¬ I.IsProjLabelConst A
  /-- `(F3)` Certificate guard. -/
  cert_guard : ∀ A : EvidenceAtom I.evidence, F A = .cert →
    I.atomProjLabels A = {.cert} ∧
    (∀ r ∈ (A : Set R), I.certAdm r = true ∧ I.supp r = true ∧ I.partic r = true)
  /-- `(F4)` Residual guard. -/
  res_guard : ∀ A : EvidenceAtom I.evidence, F A = .res →
    I.atomProjLabels A = {.res} ∧
    (∀ r ∈ (A : Set R), I.resAdm r = true ∧ I.resCompat r = true)
  /-- `(F5)` Conservative projection on low-confidence atoms. -/
  low_of_proj_low : ∀ A : EvidenceAtom I.evidence,
    I.atomProjLabels A = {.low} → F A = .low
  /-- `(F6)` No hidden refinement: the induced row evaluator `F ∘ q_e` is `F_adm`-measurable. -/
  measurable_eval :
    @Measurable R AdmissionDecision (evidenceSigmaAlgebra I.evidence) ⊤
      (F ∘ quotientMap I.evidence)

/-- Every atom-level map `F : P_e → A` induces an `F_adm`-measurable row evaluator `F ∘ q_e`. -/
theorem measurable_comp_quotientMap {R E X : Type*} (e : R → E) (F : EvidenceAtom e → X) :
    @Measurable R X (evidenceSigmaAlgebra e) ⊤ (F ∘ quotientMap e) := by
  rw [measurable_evidenceSigmaAlgebra_iff]
  intro r r' hrr'
  simp only [Function.comp_apply, quotientMap_eq_iff.mpr hrr']

/-- Row-level formulation of a feasible evaluator `D : R → A` obeying no hidden refinement
`(F1, F6)` and all atom-level guards `(F2)–(F5)`. -/
@[expose]
def QuotientAdmissionInput.IsFeasibleRowEvaluator {R E V : Type*} [DecidableEq V]
    (I : QuotientAdmissionInput R E V) (D : R → AdmissionDecision) : Prop :=
  ∃ F : EvidenceAtom I.evidence → AdmissionDecision,
    D = F ∘ quotientMap I.evidence ∧ I.IsFeasible F

/-- Characterization of `I.IsFeasibleRowEvaluator D`. -/
theorem QuotientAdmissionInput.isFeasibleRowEvaluator_iff {R E V : Type*} [DecidableEq V]
    {I : QuotientAdmissionInput R E V} {D : R → AdmissionDecision} :
    I.IsFeasibleRowEvaluator D ↔
      ∃ F : EvidenceAtom I.evidence → AdmissionDecision,
        D = F ∘ quotientMap I.evidence ∧ I.IsFeasible F :=
  Iff.rfl

/-- Maximal feasible quotient admission map (Definition 6): feasible, outputs `C` whenever the
projected label and certificate guard allow `C`, outputs `R` whenever the projected label and
residual guard allow `R`, and outputs `L` on all remaining nonblocked atoms. -/
structure QuotientAdmissionInput.IsMaximalFeasible {R E V : Type*} [DecidableEq V]
    (I : QuotientAdmissionInput R E V) (F : EvidenceAtom I.evidence → AdmissionDecision) : Prop
    extends I.IsFeasible F where
  /-- Outputs `C` whenever `PLab(A) = {C}` and the certificate guard holds on `A`. -/
  cert_of_guard : ∀ A : EvidenceAtom I.evidence,
    I.atomProjLabels A = {.cert} →
    (∀ r ∈ (A : Set R), I.certAdm r = true ∧ I.supp r = true ∧ I.partic r = true) →
    F A = .cert
  /-- Outputs `R` whenever `PLab(A) = {R}` and the residual guard holds on `A`. -/
  res_of_guard : ∀ A : EvidenceAtom I.evidence,
    I.atomProjLabels A = {.res} →
    (∀ r ∈ (A : Set R), I.resAdm r = true ∧ I.resCompat r = true) →
    F A = .res

/-- Every nonblocked atom on which neither positive guard holds is mapped to `.low` by any
feasible map (completing the final sentence of Definition 6). -/
theorem QuotientAdmissionInput.IsFeasible.eq_low_of_not_pos {R E V : Type*} [DecidableEq V]
    {I : QuotientAdmissionInput R E V} {F : EvidenceAtom I.evidence → AdmissionDecision}
    (hF : I.IsFeasible F) {A : EvidenceAtom I.evidence}
    (hconst : I.IsProjLabelConst A)
    (hnoC : ¬ (I.atomProjLabels A = {.cert} ∧
      ∀ r ∈ (A : Set R), I.certAdm r = true ∧ I.supp r = true ∧ I.partic r = true))
    (hnoR : ¬ (I.atomProjLabels A = {.res} ∧
      ∀ r ∈ (A : Set R), I.resAdm r = true ∧ I.resCompat r = true)) :
    F A = .low := by
  cases hFA : F A with
  | low => rfl
  | block => exact absurd ((hF.block_iff A).mp hFA) (not_not.mpr hconst)
  | cert => exact absurd (hF.cert_guard A hFA) hnoC
  | res => exact absurd (hF.res_guard A hFA) hnoR

/-- A magnitude-only evaluator (Definition 10): a row-level decision map factoring as `g ∘ μ`
through a residual-magnitude map `μ : R → M`. -/
def IsMagnitudeOnlyEvaluator {R M : Type*} (μ : R → M) (D : R → AdmissionDecision) : Prop :=
  ∃ g : M → AdmissionDecision, D = g ∘ μ

/-- Characterization of `IsMagnitudeOnlyEvaluator`. -/
theorem isMagnitudeOnlyEvaluator_iff {R M : Type*} {μ : R → M} {D : R → AdmissionDecision} :
    IsMagnitudeOnlyEvaluator μ D ↔ ∃ g : M → AdmissionDecision, D = g ∘ μ := by
  rfl

end Papers.arxiv_2606_08698
