module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taiki Yamada, "Forman--Ricci Curvature on
   Contact-Sequence Temporal Networks via Spatiotemporal Prism Complexes", arXiv:2605.15685,
   https://arxiv.org/abs/2605.15685. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicTopology.SimplicialComplex.CliqueComplex
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Sort
public import TauCeti.AlgebraicTopology.SimplicialComplex.Product
public import TauCeti.AlgebraicTopology.SimplicialComplex.Simplex.Basic

import Mathlib.Data.Set.Finite.Lattice

/-!
# Contact-Sequence Temporal Networks and Spatiotemporal Prism Complexes

Formalization of contact-sequence temporal networks, instantaneous contact graphs, spatial and
spacetime flag complexes, Hatcher's prism operator via `PreAbstractSimplicialComplex.orderedProd`,
the spatiotemporal prism complex `spatiotemporalPrismComplex`, the three-way edge classification,
and the default time-gap-dependent simplex weights (`arXiv:2605.15685`), under standard Lean
axioms.

## Main declarations

- `ContactSequence`, `ContactSequence.activeTimes`, `ContactSequence.activeTimesFinset`,
  `ContactSequence.activeTimesList`, `ContactSequence.activeTimesAt`,
  `ContactSequence.instantaneousGraph`, `ContactSequence.activeVerticesAt`,
  `ContactSequence.spatialFlagComplex`, `ContactSequence.spacetimeFlagComplex`.
- `hatcherPrism`, `hatcherPrism_bot`, `mem_hatcherPrism_iff`, `hatcherPrism_inf`,
  `ContactSequence.activeTimePairs`, `ContactSequence.prismStack`,
  `ContactSequence.spatiotemporalPrismComplex`, `ContactSequence.IsSpatialEdge`,
  `ContactSequence.IsTemporalEdge`, `ContactSequence.IsDiagonalEdge`,
  `ContactSequence.edge_classification`, `edgeTimeGap`, `defaultEdgeWeight`,
  `defaultPrismWeight`, `defaultPrismWeight_of_mem_spacetimeFlagComplex`,
  `defaultPrismWeight_pos`.

## Source correspondence

- `\label{ssec:contact}` (`main.tex`): `ContactSequence`,
  `ContactSequence.activeTimes`, `ContactSequence.activeTimesAt`.
- `\label{ssec:simpcx}`,
  `\label{rem:simplicial}`: `SimpleGraph.supportedCliqueComplex`,
  `ContactSequence.instantaneousGraph`, `ContactSequence.activeVerticesAt`,
  `ContactSequence.spatialFlagComplex`, `ContactSequence.spacetimeFlagComplex`, `hatcherPrism`,
  `ContactSequence.activeTimePairs`, `ContactSequence.prismStack`,
  `ContactSequence.spatiotemporalPrismComplex`, `ContactSequence.IsSpatialEdge`,
  `ContactSequence.IsTemporalEdge`, `ContactSequence.IsDiagonalEdge`,
  `ContactSequence.edge_classification`, `edgeTimeGap`, `defaultEdgeWeight`, `defaultPrismWeight`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_15685

open PreAbstractSimplicialComplex

/-- A finite contact-sequence temporal network on `V` as a finite loopless set of `(i, j, t)`. -/
@[ext]
structure ContactSequence (V : Type*) where
  /-- The finite set of contact events `(i, j, t)`. -/
  contacts : Set (V × V × ℝ)
  /-- Finiteness of the contact set. -/
  finite_contacts : contacts.Finite
  /-- Contacts do not form self-loops. -/
  loopless : ∀ {i j : V} {t : ℝ}, (i, j, t) ∈ contacts → i ≠ j

namespace ContactSequence

variable {V : Type*}

/-- The set of active times at which at least one contact occurs in `C`. -/
def activeTimes (C : ContactSequence V) : Set ℝ := {t : ℝ | ∃ i j : V, (i, j, t) ∈ C.contacts}

/-- Definitional equation for `ContactSequence.activeTimes`. -/
lemma activeTimes_def (C : ContactSequence V) :
    C.activeTimes = {t : ℝ | ∃ i j : V, (i, j, t) ∈ C.contacts} := (rfl)

/-- Characterization of membership in `C.activeTimes`. -/
@[simp, grind =]
theorem mem_activeTimes_iff {C : ContactSequence V} {t : ℝ} :
    t ∈ C.activeTimes ↔ ∃ i j : V, (i, j, t) ∈ C.contacts := Iff.rfl

/-- The set of active times of a contact sequence is finite. -/
theorem finite_activeTimes (C : ContactSequence V) : C.activeTimes.Finite :=
  (show C.activeTimes = (fun p : V × V × ℝ ↦ p.2.2) '' C.contacts from by ext t; simp) ▸
    C.finite_contacts.image _

/-- The finite set of active times of `C`. -/
noncomputable def activeTimesFinset (C : ContactSequence V) : Finset ℝ :=
  C.finite_activeTimes.toFinset

/-- Definitional equation for `ContactSequence.activeTimesFinset`. -/
lemma activeTimesFinset_def (C : ContactSequence V) :
    C.activeTimesFinset = C.finite_activeTimes.toFinset := (rfl)

/-- Characterization of membership in `C.activeTimesFinset`. -/
@[simp, grind =]
theorem mem_activeTimesFinset_iff {C : ContactSequence V} {t : ℝ} :
    t ∈ C.activeTimesFinset ↔ t ∈ C.activeTimes := C.finite_activeTimes.mem_toFinset

/-- The strictly increasing list of active times of `C`. -/
noncomputable def activeTimesList (C : ContactSequence V) : List ℝ := C.activeTimesFinset.sort

/-- Definitional equation for `ContactSequence.activeTimesList`. -/
lemma activeTimesList_def (C : ContactSequence V) :
    C.activeTimesList = C.activeTimesFinset.sort := (rfl)

/-- `C.activeTimesList` is strictly increasing. -/
theorem activeTimesList_sortedLT (C : ContactSequence V) : C.activeTimesList.SortedLT :=
  C.activeTimesFinset.sortedLT_sort

/-- `C.activeTimesList` has no duplicate elements. -/
theorem activeTimesList_nodup (C : ContactSequence V) : C.activeTimesList.Nodup :=
  C.activeTimesFinset.sort_nodup _

/-- Characterization of membership in `C.activeTimesList`. -/
@[simp, grind =]
theorem mem_activeTimesList_iff {C : ContactSequence V} {t : ℝ} :
    t ∈ C.activeTimesList ↔ t ∈ C.activeTimes := by
  rw [activeTimesList_def, Finset.mem_sort, mem_activeTimesFinset_iff]

/-- The set of active times at which node `v` participates in a contact. -/
def activeTimesAt (C : ContactSequence V) (v : V) : Set ℝ :=
  {t : ℝ | ∃ i j : V, (i, j, t) ∈ C.contacts ∧ (i = v ∨ j = v)}

/-- Definitional equation for `ContactSequence.activeTimesAt`. -/
lemma activeTimesAt_def (C : ContactSequence V) (v : V) :
    C.activeTimesAt v = {t : ℝ | ∃ i j : V, (i, j, t) ∈ C.contacts ∧ (i = v ∨ j = v)} := (rfl)

/-- Characterization of membership in `C.activeTimesAt`. -/
@[simp, grind =]
theorem mem_activeTimesAt_iff {C : ContactSequence V} {v : V} {t : ℝ} :
    t ∈ C.activeTimesAt v ↔ ∃ i j : V, (i, j, t) ∈ C.contacts ∧ (i = v ∨ j = v) := Iff.rfl

/-- The set of active times at node `v` is finite. -/
theorem finite_activeTimesAt (C : ContactSequence V) (v : V) : (C.activeTimesAt v).Finite :=
  C.finite_activeTimes.subset fun _ ⟨i, j, hij, _⟩ ↦ ⟨i, j, hij⟩

/-- The instantaneous undirected contact graph at time `t`. -/
def instantaneousGraph (C : ContactSequence V) (t : ℝ) : SimpleGraph V where
  Adj i j := (i, j, t) ∈ C.contacts ∨ (j, i, t) ∈ C.contacts
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ h.elim (fun hc ↦ C.loopless hc rfl) (fun hc ↦ C.loopless hc rfl)⟩

/-- Definitional equation for `ContactSequence.instantaneousGraph`. -/
lemma instantaneousGraph_def (C : ContactSequence V) (t : ℝ) :
    C.instantaneousGraph t =
      { Adj := fun i j ↦ (i, j, t) ∈ C.contacts ∨ (j, i, t) ∈ C.contacts
        symm := ⟨fun _ _ h ↦ h.symm⟩
        loopless := ⟨fun _ h ↦ h.elim (fun hc ↦ C.loopless hc rfl)
          (fun hc ↦ C.loopless hc rfl)⟩ } := (rfl)

/-- Adjacency characterization for `C.instantaneousGraph t`. -/
@[simp, grind =]
theorem instantaneousGraph_adj {C : ContactSequence V} {t : ℝ} {i j : V} :
    (C.instantaneousGraph t).Adj i j ↔ (i, j, t) ∈ C.contacts ∨ (j, i, t) ∈ C.contacts := Iff.rfl

/-- The set of vertices incident to at least one edge of `C.instantaneousGraph t`. -/
def activeVerticesAt (C : ContactSequence V) (t : ℝ) : Set V :=
  {v : V | ∃ w : V, (C.instantaneousGraph t).Adj v w}

/-- Definitional equation for `ContactSequence.activeVerticesAt`. -/
lemma activeVerticesAt_def (C : ContactSequence V) (t : ℝ) :
    C.activeVerticesAt t = {v : V | ∃ w : V, (C.instantaneousGraph t).Adj v w} := (rfl)

/-- Characterization of membership in `C.activeVerticesAt t`. -/
@[simp, grind =]
theorem mem_activeVerticesAt_iff {C : ContactSequence V} {t : ℝ} {v : V} :
    v ∈ C.activeVerticesAt t ↔ ∃ w : V, (C.instantaneousGraph t).Adj v w := Iff.rfl

/-- The set of active vertices at any time `t` is finite. -/
theorem finite_activeVerticesAt (C : ContactSequence V) (t : ℝ) : (C.activeVerticesAt t).Finite :=
  ((C.finite_contacts.image Prod.fst).union (C.finite_contacts.image (·.2.1))).subset
    fun v ⟨w, hw⟩ ↦ hw.elim (fun h ↦ Or.inl ⟨(v, w, t), h, rfl⟩)
      (fun h ↦ Or.inr ⟨(w, v, t), h, rfl⟩)

/-- If `v` is active at time `t`, then `t` is an active time of `C`. -/
theorem mem_activeTimes_of_mem_activeVerticesAt {C : ContactSequence V} {t : ℝ} {v : V}
    (hv : v ∈ C.activeVerticesAt t) : t ∈ C.activeTimes :=
  let ⟨_, hw⟩ := hv; hw.elim (fun h ↦ ⟨_, _, h⟩) (fun h ↦ ⟨_, _, h⟩)

/-- The spatial flag complex at time `t`. -/
def spatialFlagComplex (C : ContactSequence V) (t : ℝ) : PreAbstractSimplicialComplex V :=
  (C.instantaneousGraph t).supportedCliqueComplex (C.activeVerticesAt t)

/-- Definitional equation for `ContactSequence.spatialFlagComplex`. -/
lemma spatialFlagComplex_def (C : ContactSequence V) (t : ℝ) :
    C.spatialFlagComplex t =
      (C.instantaneousGraph t).supportedCliqueComplex (C.activeVerticesAt t) := (rfl)

/-- Membership characterization for `C.spatialFlagComplex t`. -/
@[simp, grind =]
theorem mem_spatialFlagComplex_iff {C : ContactSequence V} {t : ℝ} {σ : Finset V} :
    σ ∈ C.spatialFlagComplex t ↔ σ.Nonempty ∧ (σ : Set V) ⊆ C.activeVerticesAt t ∧
      (C.instantaneousGraph t).IsClique (σ : Set V) := Iff.rfl

/-- The spatial flag complex at time `t` has finitely many faces. -/
theorem finite_faces_spatialFlagComplex (C : ContactSequence V) (t : ℝ) :
    (C.spatialFlagComplex t).faces.Finite := by
  classical
  exact (C.finite_activeVerticesAt t).toFinset.powerset.finite_toSet.subset fun σ hσ ↦
    Finset.mem_coe.mpr (Finset.mem_powerset.mpr fun _ hv ↦
      (C.finite_activeVerticesAt t).mem_toFinset.mpr ((mem_spatialFlagComplex_iff.mp hσ).2.1 hv))

/-- Any face of `C.spatialFlagComplex t` witnesses that `t ∈ C.activeTimes`. -/
theorem mem_activeTimes_of_mem_spatialFlagComplex {C : ContactSequence V} {t : ℝ} {σ : Finset V}
    (hσ : σ ∈ C.spatialFlagComplex t) : t ∈ C.activeTimes :=
  let ⟨⟨_, hv⟩, hsub, _⟩ := mem_spatialFlagComplex_iff.mp hσ
  C.mem_activeTimes_of_mem_activeVerticesAt (hsub hv)

/-- Outside `C.activeTimes`, the spatial flag complex is empty (`⊥`). -/
theorem spatialFlagComplex_eq_bot_of_notMem_activeTimes {C : ContactSequence V} {t : ℝ}
    (ht : t ∉ C.activeTimes) : C.spatialFlagComplex t = ⊥ :=
  SetLike.ext fun _ ↦ ⟨fun hσ ↦ absurd (C.mem_activeTimes_of_mem_spatialFlagComplex hσ) ht,
    False.elim⟩

/-- For `u ≠ v`, `{u, v}` is a face of `C.spatialFlagComplex t` iff `u` and `v` are adjacent. -/
theorem pair_mem_spatialFlagComplex_iff [DecidableEq V] {C : ContactSequence V} {t : ℝ} {u v : V}
    (hne : u ≠ v) :
    ({u, v} : Finset V) ∈ C.spatialFlagComplex t ↔ (C.instantaneousGraph t).Adj u v := by
  rw [mem_spatialFlagComplex_iff]
  refine ⟨fun ⟨_, _, hcl⟩ ↦ ?_, fun hadj ↦ ⟨Finset.insert_nonempty u {v}, fun x hx ↦ ?_, ?_⟩⟩
  · rw [Finset.coe_insert, Finset.coe_singleton, SimpleGraph.isClique_pair] at hcl; exact hcl hne
  · simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> [exact ⟨v, hadj⟩; exact ⟨u, hadj.symm⟩]
  · rw [Finset.coe_insert, Finset.coe_singleton, SimpleGraph.isClique_pair]; exact fun _ ↦ hadj

section SpacetimeFlag

variable [DecidableEq V]

/-- The spacetime flag complex at time `t`, embedding `C.spatialFlagComplex t` via `v ↦ (v, t)`. -/
noncomputable def spacetimeFlagComplex (C : ContactSequence V) (t : ℝ) :
    PreAbstractSimplicialComplex (V × ℝ) := (C.spatialFlagComplex t).map (fun v ↦ (v, t))

/-- Definitional equation for `ContactSequence.spacetimeFlagComplex`. -/
lemma spacetimeFlagComplex_def (C : ContactSequence V) (t : ℝ) :
    C.spacetimeFlagComplex t = (C.spatialFlagComplex t).map (fun v ↦ (v, t)) := (rfl)

/-- Membership characterization for `C.spacetimeFlagComplex t`. -/
@[simp, grind =]
theorem mem_spacetimeFlagComplex_iff {C : ContactSequence V} {t : ℝ} {τ : Finset (V × ℝ)} :
    τ ∈ C.spacetimeFlagComplex t ↔
      τ.image Prod.fst ∈ C.spatialFlagComplex t ∧ ∀ p ∈ τ, p.2 = t := by
  rw [spacetimeFlagComplex_def, PreAbstractSimplicialComplex.mem_map_iff]
  constructor
  · rintro ⟨σ, hσ, rfl⟩
    exact ⟨by rw [Finset.image_image]; simpa using hσ,
      fun p hp ↦ by obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hp; rfl⟩
  · rintro ⟨hfst, hsnd⟩
    refine ⟨τ.image Prod.fst, hfst, ?_⟩
    ext p; simp only [Finset.mem_image, exists_exists_and_eq_and]
    constructor
    · rintro ⟨q, hq, hqe⟩
      have hp : p = q := Prod.ext (congrArg Prod.fst hqe).symm
        ((congrArg Prod.snd hqe).symm.trans (hsnd q hq).symm)
      exact hp ▸ hq
    · intro hp; exact ⟨p, hp, Prod.ext rfl (hsnd p hp).symm⟩

/-- First-coordinate projection of a face of `C.spacetimeFlagComplex t` lies in
`C.spatialFlagComplex t`. -/
theorem fst_mem_spatialFlagComplex_of_mem_spacetimeFlagComplex {C : ContactSequence V} {t : ℝ}
    {τ : Finset (V × ℝ)} (hτ : τ ∈ C.spacetimeFlagComplex t) :
    τ.image Prod.fst ∈ C.spatialFlagComplex t := (mem_spacetimeFlagComplex_iff.mp hτ).1

/-- The spacetime flag complex at time `t` has finitely many faces. -/
theorem finite_faces_spacetimeFlagComplex (C : ContactSequence V) (t : ℝ) :
    (C.spacetimeFlagComplex t).faces.Finite := by
  rw [spacetimeFlagComplex_def, PreAbstractSimplicialComplex.faces_map]
  exact (C.finite_faces_spatialFlagComplex t).image _

/-- Outside `C.activeTimes`, the spacetime flag complex is empty (`⊥`). -/
theorem spacetimeFlagComplex_eq_bot_of_notMem_activeTimes {C : ContactSequence V} {t : ℝ}
    (ht : t ∉ C.activeTimes) : C.spacetimeFlagComplex t = ⊥ := by
  refine SetLike.ext fun τ ↦ ⟨fun hτ ↦ ?_, False.elim⟩
  rw [spacetimeFlagComplex_def, PreAbstractSimplicialComplex.mem_map_iff,
    spatialFlagComplex_eq_bot_of_notMem_activeTimes ht] at hτ
  exact hτ.choose_spec.1

end SpacetimeFlag

end ContactSequence

section HatcherPrism

variable {V : Type*} [LinearOrder V]

/-- Hatcher's prism operator applied to `σ` across times `t` and `t'`. -/
noncomputable def hatcherPrism (σ : Finset V) (t t' : ℝ) :
    PreAbstractSimplicialComplex (V × ℝ) :=
  ((PreAbstractSimplicialComplex.simplex σ).orderedProd
    (⊤ : PreAbstractSimplicialComplex (Fin 2))).map
    (fun p : V × Fin 2 ↦ (p.1, if p.2 = 0 then t else t'))

/-- Definitional equation for `hatcherPrism`. -/
lemma hatcherPrism_def (σ : Finset V) (t t' : ℝ) :
    hatcherPrism σ t t' = ((PreAbstractSimplicialComplex.simplex σ).orderedProd
      (⊤ : PreAbstractSimplicialComplex (Fin 2))).map
      (fun p : V × Fin 2 ↦ (p.1, if p.2 = 0 then t else t')) := (rfl)

/-- Applying `hatcherPrism` to the empty vertex set yields the empty complex `⊥`. -/
@[simp]
theorem hatcherPrism_bot (t t' : ℝ) : hatcherPrism (∅ : Finset V) t t' = ⊥ := by
  refine SetLike.ext fun τ ↦ ⟨fun hτ ↦ ?_, False.elim⟩
  rw [hatcherPrism_def, PreAbstractSimplicialComplex.mem_map_iff] at hτ
  obtain ⟨_, hρ, _⟩ := hτ
  obtain ⟨hne, hsub⟩ := PreAbstractSimplicialComplex.mem_simplex.mp
    (PreAbstractSimplicialComplex.mem_orderedProd_iff.mp hρ).1
  exact hne.ne_empty (Finset.subset_empty.mp hsub)

/-- Every Hatcher prism has finitely many faces. -/
theorem finite_faces_hatcherPrism (σ : Finset V) (t t' : ℝ) :
    (hatcherPrism σ t t').faces.Finite := by
  rw [hatcherPrism_def, PreAbstractSimplicialComplex.faces_map]
  have htop : (⊤ : PreAbstractSimplicialComplex (Fin 2)).faces.Finite := by
    simpa only [PreAbstractSimplicialComplex.simplex_univ] using
      (PreAbstractSimplicialComplex.finite_faces_simplex (Finset.univ : Finset (Fin 2)))
  exact (PreAbstractSimplicialComplex.finite_faces_orderedProd
    (PreAbstractSimplicialComplex.finite_faces_simplex σ) htop).image _

private lemma mem_orderedProd_simplex_top_iff {σ : Finset V} {ρ : Finset (V × Fin 2)} :
    ρ ∈ (PreAbstractSimplicialComplex.simplex σ).orderedProd
      (⊤ : PreAbstractSimplicialComplex (Fin 2)) ↔
      ρ.Nonempty ∧ ∃ k ∈ σ, ρ ⊆ σ.cylinderStaircase k := by
  rw [PreAbstractSimplicialComplex.mem_orderedProd_iff]
  constructor
  · rintro ⟨hσ, _, hchain⟩
    have hne := Finset.image_nonempty.mp (PreAbstractSimplicialComplex.mem_simplex.mp hσ).1
    have hfst {p : V × Fin 2} (hp : p ∈ ρ) : p.1 ∈ σ :=
      (PreAbstractSimplicialComplex.mem_simplex.mp hσ).2 (Finset.mem_image_of_mem _ hp)
    refine ⟨hne, ?_⟩
    by_cases h0 : (ρ.filter (·.2 = 0)).Nonempty
    · obtain ⟨p, hp, hmax⟩ := (ρ.filter (·.2 = 0)).exists_max_image Prod.fst h0
      obtain ⟨hpρ, hp0⟩ := Finset.mem_filter.mp hp
      refine ⟨p.1, hfst hpρ, fun q hq ↦ Finset.mem_cylinderStaircase.mpr ⟨hfst hq, ?_⟩⟩
      rcases Fin.exists_fin_two.mp ⟨q.2, rfl⟩ with hq2 | hq2
      · exact Or.inl ⟨hq2, hmax q (Finset.mem_filter.mpr ⟨hq, hq2⟩)⟩
      · refine Or.inr ⟨hq2, ?_⟩
        rcases eq_or_ne p q with rfl | hpq
        · exact absurd (hp0.symm.trans hq2) (by decide)
        · exact (hchain hpρ hq hpq).elim (·.1) (fun h ↦ absurd (hq2 ▸ hp0 ▸ h.2) (by decide))
    · obtain ⟨p, hp, hmin⟩ := ρ.exists_min_image Prod.fst hne
      refine ⟨p.1, hfst hp, fun q hq ↦
        Finset.mem_cylinderStaircase.mpr ⟨hfst hq, Or.inr ⟨?_, hmin q hq⟩⟩⟩
      rcases Fin.exists_fin_two.mp ⟨q.2, rfl⟩ with hq2 | hq2
      · exact absurd ⟨q, Finset.mem_filter.mpr ⟨hq, hq2⟩⟩ h0
      · exact hq2
  · rintro ⟨hne, _, _, hsub⟩
    refine ⟨PreAbstractSimplicialComplex.mem_simplex.mpr ⟨Finset.image_nonempty.mpr hne,
      fun v hv ↦ let ⟨p, hp, hpe⟩ := Finset.mem_image.mp hv;
        hpe ▸ (Finset.mem_cylinderStaircase.mp (hsub hp)).1⟩,
      Finset.image_nonempty.mpr hne, fun p hp q hq _ ↦ ?_⟩
    obtain ⟨-, ⟨hp2, hpk⟩ | ⟨hp2, hkp⟩⟩ := Finset.mem_cylinderStaircase.mp (hsub hp) <;>
      obtain ⟨-, ⟨hq2, hqk⟩ | ⟨hq2, hkq⟩⟩ := Finset.mem_cylinderStaircase.mp (hsub hq)
    · rcases le_total p.1 q.1 with h | h <;>
        [exact Or.inl ⟨h, (hp2.trans hq2.symm).le⟩; exact Or.inr ⟨h, (hq2.trans hp2.symm).le⟩]
    · exact Or.inl ⟨hpk.trans hkq, hp2 ▸ Fin.zero_le _⟩
    · exact Or.inr ⟨hqk.trans hkp, hq2 ▸ Fin.zero_le _⟩
    · rcases le_total p.1 q.1 with h | h <;>
        [exact Or.inl ⟨h, (hp2.trans hq2.symm).le⟩; exact Or.inr ⟨h, (hq2.trans hp2.symm).le⟩]

private lemma image_cylinderStaircase_eq (σ : Finset V) (k : V) (t t' : ℝ) :
    (σ.cylinderStaircase k).image (fun p : V × Fin 2 ↦ (p.1, if p.2 = 0 then t else t')) =
      (σ.filter (· ≤ k)).image (fun v ↦ (v, t)) ∪ (σ.filter (k ≤ ·)).image (fun v ↦ (v, t')) := by
  ext q
  simp only [Finset.mem_image, Finset.mem_cylinderStaircase, Finset.mem_union, Finset.mem_filter]
  constructor
  · rintro ⟨p, ⟨hp1, ⟨hp2, hpk⟩ | ⟨hp2, hkp⟩⟩, rfl⟩ <;>
      [exact Or.inl ⟨p.1, ⟨hp1, hpk⟩, by simp [hp2]⟩;
       exact Or.inr ⟨p.1, ⟨hp1, hkp⟩, by simp [hp2]⟩]
  · rintro (⟨v, ⟨hv, hvk⟩, rfl⟩ | ⟨v, ⟨hv, hkv⟩, rfl⟩) <;>
      [exact ⟨(v, 0), ⟨hv, Or.inl ⟨rfl, hvk⟩⟩, by simp⟩;
       exact ⟨(v, 1), ⟨hv, Or.inr ⟨rfl, hkv⟩⟩, by simp⟩]

/-- Membership characterization for `hatcherPrism`. -/
theorem mem_hatcherPrism_iff {σ : Finset V} {t t' : ℝ} {τ : Finset (V × ℝ)} :
    τ ∈ hatcherPrism σ t t' ↔ τ.Nonempty ∧
      ∃ k ∈ σ, τ ⊆ (σ.filter (· ≤ k)).image (fun v ↦ (v, t)) ∪
        (σ.filter (k ≤ ·)).image (fun v ↦ (v, t')) := by
  rw [hatcherPrism_def, PreAbstractSimplicialComplex.mem_map_iff]
  constructor
  · rintro ⟨ρ, hρ, rfl⟩
    obtain ⟨hne, k, hk, hsub⟩ := mem_orderedProd_simplex_top_iff.mp hρ
    exact ⟨hne.image _, k, hk,
      (image_cylinderStaircase_eq σ k t t') ▸ Finset.image_subset_image hsub⟩
  · rintro ⟨hne, k, hk, hsub⟩
    rw [← image_cylinderStaircase_eq] at hsub
    obtain ⟨ρ, hρsub, rfl⟩ := Finset.subset_image_iff.mp hsub
    exact ⟨ρ, mem_orderedProd_simplex_top_iff.mpr
      ⟨Finset.image_nonempty.mp hne, k, hk, hρsub⟩, rfl⟩

/-- Monotonicity of `hatcherPrism` in the vertex set `σ`. -/
theorem hatcherPrism_mono {σ₁ σ₂ : Finset V} (h : σ₁ ⊆ σ₂) (t t' : ℝ) :
    hatcherPrism σ₁ t t' ≤ hatcherPrism σ₂ t t' := by
  rw [IsConcreteLE.le_iff]; intro τ hτ
  rw [hatcherPrism_def, PreAbstractSimplicialComplex.mem_map_iff] at hτ ⊢
  obtain ⟨ρ, hρ, rfl⟩ := hτ
  exact ⟨ρ, PreAbstractSimplicialComplex.orderedProd_mono
    (PreAbstractSimplicialComplex.simplex_mono h) le_rfl hρ, rfl⟩

/-- Every second coordinate of a vertex in a face of `hatcherPrism σ t t'` equals `t` or `t'`. -/
theorem snd_subset_pair_of_mem_hatcherPrism {σ : Finset V} {t t' : ℝ} {τ : Finset (V × ℝ)}
    (hτ : τ ∈ hatcherPrism σ t t') {p : V × ℝ} (hp : p ∈ τ) : p.2 = t ∨ p.2 = t' := by
  obtain ⟨-, _, -, hsub⟩ := mem_hatcherPrism_iff.mp hτ
  rcases Finset.mem_union.mp (hsub hp) with h | h <;>
    · obtain ⟨_, _, hveq⟩ := Finset.mem_image.mp h; rw [← hveq]; simp

/-- The first-coordinate projection of any face of `hatcherPrism σ t t'` is contained in `σ`. -/
theorem fst_image_subset_of_mem_hatcherPrism {σ : Finset V} {t t' : ℝ} {τ : Finset (V × ℝ)}
    (hτ : τ ∈ hatcherPrism σ t t') : τ.image Prod.fst ⊆ σ := by
  obtain ⟨-, _, -, hsub⟩ := mem_hatcherPrism_iff.mp hτ
  intro _ hv; obtain ⟨_, hp, rfl⟩ := Finset.mem_image.mp hv
  rcases Finset.mem_union.mp (hsub hp) with h | h <;>
    · obtain ⟨_, hu, hueq⟩ := Finset.mem_image.mp h
      exact (congrArg Prod.fst hueq) ▸ (Finset.mem_filter.mp hu).1

omit [LinearOrder V] in
private lemma hatcherPrism_map_inj {t t' : ℝ} (ht : t ≠ t') :
    Function.Injective (fun p : V × Fin 2 ↦ (p.1, if p.2 = 0 then t else t')) := by
  rintro ⟨v₁, a₁⟩ ⟨v₂, a₂⟩ heq
  have hv : v₁ = v₂ := congrArg Prod.fst heq
  have ha : (if a₁ = 0 then t else t') = (if a₂ = 0 then t else t') := congrArg Prod.snd heq
  rcases Fin.exists_fin_two.mp ⟨a₁, rfl⟩ with ha1 | ha1 <;>
    rcases Fin.exists_fin_two.mp ⟨a₂, rfl⟩ with ha2 | ha2 <;> simp_all

/-- Intersection of Hatcher prisms over the same time pair equals the prism over `σ₁ ∩ σ₂`. -/
@[simp]
theorem hatcherPrism_inf (σ₁ σ₂ : Finset V) (t t' : ℝ) :
    hatcherPrism σ₁ t t' ⊓ hatcherPrism σ₂ t t' = hatcherPrism (σ₁ ∩ σ₂) t t' := by
  apply le_antisymm
  · rw [IsConcreteLE.le_iff]; intro τ hτ
    obtain ⟨hτ₁, hτ₂⟩ := PreAbstractSimplicialComplex.mem_inf.mp hτ
    by_cases ht : t = t'
    · subst ht; obtain ⟨⟨p₀, hp₀⟩, -⟩ := mem_hatcherPrism_iff.mp hτ₁
      have hsub {p : V × ℝ} (hp : p ∈ τ) : p.1 ∈ σ₁ ∩ σ₂ := Finset.mem_inter.mpr
        ⟨fst_image_subset_of_mem_hatcherPrism hτ₁ (Finset.mem_image_of_mem _ hp),
         fst_image_subset_of_mem_hatcherPrism hτ₂ (Finset.mem_image_of_mem _ hp)⟩
      refine mem_hatcherPrism_iff.mpr ⟨⟨p₀, hp₀⟩, p₀.1, hsub hp₀, fun p hp ↦ ?_⟩
      have hp2 : p.2 = t := (snd_subset_pair_of_mem_hatcherPrism hτ₁ hp).elim id id
      rcases le_total p.1 p₀.1 with hle | hle <;>
        [exact Finset.mem_union_left _ (Finset.mem_image.mpr
          ⟨p.1, Finset.mem_filter.mpr ⟨hsub hp, hle⟩, Prod.ext rfl hp2.symm⟩);
         exact Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨p.1, Finset.mem_filter.mpr ⟨hsub hp, hle⟩, Prod.ext rfl hp2.symm⟩)]
    · rw [hatcherPrism_def, PreAbstractSimplicialComplex.mem_map_iff] at hτ₁ hτ₂ ⊢
      obtain ⟨ρ₁, hρ₁, heq₁⟩ := hτ₁; obtain ⟨ρ₂, hρ₂, heq₂⟩ := hτ₂
      have hρeq : ρ₁ = ρ₂ := Finset.image_injective (hatcherPrism_map_inj ht) (heq₁.trans heq₂.symm)
      subst hρeq; rw [PreAbstractSimplicialComplex.mem_orderedProd_iff] at hρ₁ hρ₂
      have h1 := PreAbstractSimplicialComplex.mem_simplex.mp hρ₁.1
      have h2 := PreAbstractSimplicialComplex.mem_simplex.mp hρ₂.1
      exact ⟨ρ₁, PreAbstractSimplicialComplex.mem_orderedProd_iff.mpr
        ⟨PreAbstractSimplicialComplex.mem_simplex.mpr ⟨h1.1, Finset.subset_inter h1.2 h2.2⟩,
          hρ₁.2.1, hρ₁.2.2⟩, heq₁⟩
  · exact le_inf (hatcherPrism_mono Finset.inter_subset_left t t')
      (hatcherPrism_mono Finset.inter_subset_right t t')

end HatcherPrism

namespace ContactSequence

section PrismComplex

variable {V : Type*}

/-- Active time pairs `(t_i, t_j)` whose slice indices satisfy `0 < j - i ≤ K`. -/
noncomputable def activeTimePairs (C : ContactSequence V) (K : ℕ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | ∃ (i j : ℕ) (hi : i < C.activeTimesList.length)
    (hj : j < C.activeTimesList.length),
    0 < j - i ∧ j - i ≤ K ∧ p = (C.activeTimesList[i], C.activeTimesList[j])}

/-- Definitional equation for `ContactSequence.activeTimePairs`. -/
lemma activeTimePairs_def (C : ContactSequence V) (K : ℕ) :
    C.activeTimePairs K = {p : ℝ × ℝ | ∃ (i j : ℕ) (hi : i < C.activeTimesList.length)
      (hj : j < C.activeTimesList.length),
      0 < j - i ∧ j - i ≤ K ∧ p = (C.activeTimesList[i], C.activeTimesList[j])} := (rfl)

/-- Membership characterization for `C.activeTimePairs K`. -/
theorem mem_activeTimePairs_iff {C : ContactSequence V} {K : ℕ} {p : ℝ × ℝ} :
    p ∈ C.activeTimePairs K ↔
      ∃ (i j : ℕ) (hi : i < C.activeTimesList.length) (hj : j < C.activeTimesList.length),
        0 < j - i ∧ j - i ≤ K ∧ p = (C.activeTimesList[i], C.activeTimesList[j]) := Iff.rfl

/-- Every pair `(t, t') ∈ C.activeTimePairs K` satisfies `t < t'`. -/
theorem lt_of_mem_activeTimePairs {C : ContactSequence V} {K : ℕ} {t t' : ℝ}
    (hp : (t, t') ∈ C.activeTimePairs K) : t < t' := by
  obtain ⟨i, j, hi, hj, hpos, _, heq⟩ := hp; obtain ⟨ht1, ht2⟩ := Prod.mk.inj heq
  rw [ht1, ht2]
  exact ((C.activeTimesList_sortedLT).getElem_lt_getElem_iff (hi := hi) (hj := hj)).mpr (by omega)

/-- Both components of any pair in `C.activeTimePairs K` are active times of `C`. -/
theorem mem_activeTimes_of_mem_activeTimePairs {C : ContactSequence V} {K : ℕ} {t t' : ℝ}
    (hp : (t, t') ∈ C.activeTimePairs K) : t ∈ C.activeTimes ∧ t' ∈ C.activeTimes := by
  obtain ⟨i, j, hi, hj, _, _, heq⟩ := hp; obtain ⟨ht1, ht2⟩ := Prod.mk.inj heq
  exact ⟨mem_activeTimesList_iff.mp (ht1 ▸ List.getElem_mem hi),
    mem_activeTimesList_iff.mp (ht2 ▸ List.getElem_mem hj)⟩

/-- The set of active time pairs `C.activeTimePairs K` is finite. -/
theorem finite_activeTimePairs (C : ContactSequence V) (K : ℕ) : (C.activeTimePairs K).Finite :=
  (C.finite_activeTimes.prod C.finite_activeTimes).subset
    fun ⟨_, _⟩ hp ↦ C.mem_activeTimes_of_mem_activeTimePairs hp

variable [LinearOrder V]

/-- The union of all Hatcher prisms over persistent simplices shared between `t` and `t'`. -/
noncomputable def prismStack (C : ContactSequence V) (t t' : ℝ) :
    PreAbstractSimplicialComplex (V × ℝ) :=
  ⨆ σ ∈ (C.spatialFlagComplex t ⊓ C.spatialFlagComplex t').faces, hatcherPrism σ t t'

/-- Definitional equation for `ContactSequence.prismStack`. -/
lemma prismStack_def (C : ContactSequence V) (t t' : ℝ) :
    C.prismStack t t' =
      ⨆ σ ∈ (C.spatialFlagComplex t ⊓ C.spatialFlagComplex t').faces, hatcherPrism σ t t' := (rfl)

private lemma mem_biSup_iff {ι α : Type*} {S : Set α} {F : α → PreAbstractSimplicialComplex ι}
    {τ : Finset ι} : τ ∈ (⨆ a ∈ S, F a) ↔ ∃ a ∈ S, τ ∈ F a := by
  constructor
  · intro hτ; change τ ∈ sSup (Set.range fun a ↦ ⨆ (_ : a ∈ S), F a) at hτ
    obtain ⟨_, ⟨a, rfl⟩, hτK⟩ := Set.mem_iUnion₂.mp hτ
    obtain ⟨_, ⟨ha, rfl⟩, hτL⟩ := Set.mem_iUnion₂.mp hτK; exact ⟨a, ha, hτL⟩
  · rintro ⟨a, ha, hτ⟩; exact le_iSup₂ (f := fun a _ ↦ F a) a ha hτ

private lemma finite_faces_biSup {ι α : Type*} {S : Set α} (hS : S.Finite)
    {F : α → PreAbstractSimplicialComplex ι} (hF : ∀ a ∈ S, (F a).faces.Finite) :
    (⨆ a ∈ S, F a).faces.Finite :=
  (show (⨆ a ∈ S, F a).faces = ⋃ a ∈ S, (F a).faces from by
    ext τ; simp only [Set.mem_iUnion, exists_prop]; exact mem_biSup_iff) ▸ hS.biUnion hF

/-- Membership characterization for `C.prismStack t t'`. -/
theorem mem_prismStack_iff {C : ContactSequence V} {t t' : ℝ} {τ : Finset (V × ℝ)} :
    τ ∈ C.prismStack t t' ↔
      ∃ σ ∈ C.spatialFlagComplex t ⊓ C.spatialFlagComplex t', τ ∈ hatcherPrism σ t t' :=
  mem_biSup_iff

/-- Every prism stack `C.prismStack t t'` has finitely many faces. -/
theorem finite_faces_prismStack (C : ContactSequence V) (t t' : ℝ) :
    (C.prismStack t t').faces.Finite :=
  finite_faces_biSup ((C.finite_faces_spatialFlagComplex t).subset Set.inter_subset_left)
    fun σ _ ↦ finite_faces_hatcherPrism σ t t'

/-- The spatiotemporal prism complex `K_ST(C)` with maximum slice gap `K`. -/
noncomputable def spatiotemporalPrismComplex (C : ContactSequence V) (K : ℕ) :
    PreAbstractSimplicialComplex (V × ℝ) :=
  (⨆ t ∈ C.activeTimes, C.spacetimeFlagComplex t) ⊔
    (⨆ p ∈ C.activeTimePairs K, C.prismStack p.1 p.2)

/-- Definitional equation for `ContactSequence.spatiotemporalPrismComplex`. -/
lemma spatiotemporalPrismComplex_def (C : ContactSequence V) (K : ℕ) :
    C.spatiotemporalPrismComplex K = (⨆ t ∈ C.activeTimes, C.spacetimeFlagComplex t) ⊔
      (⨆ p ∈ C.activeTimePairs K, C.prismStack p.1 p.2) := (rfl)

/-- Membership characterization for `C.spatiotemporalPrismComplex K`. -/
theorem mem_spatiotemporalPrismComplex_iff {C : ContactSequence V} {K : ℕ} {τ : Finset (V × ℝ)} :
    τ ∈ C.spatiotemporalPrismComplex K ↔
      (∃ t ∈ C.activeTimes, τ ∈ C.spacetimeFlagComplex t) ∨
        (∃ p ∈ C.activeTimePairs K, τ ∈ C.prismStack p.1 p.2) := by
  rw [spatiotemporalPrismComplex_def]
  change τ ∈ (⨆ t ∈ C.activeTimes, C.spacetimeFlagComplex t) ∨
      τ ∈ (⨆ p ∈ C.activeTimePairs K, C.prismStack p.1 p.2) ↔ _
  rw [mem_biSup_iff, mem_biSup_iff]

/-- Every spatiotemporal prism complex has finitely many faces. -/
theorem finite_faces_spatiotemporalPrismComplex (C : ContactSequence V) (K : ℕ) :
    (C.spatiotemporalPrismComplex K).faces.Finite :=
  (finite_faces_biSup C.finite_activeTimes fun t _ ↦ C.finite_faces_spacetimeFlagComplex t).union
    (finite_faces_biSup (C.finite_activeTimePairs K) fun p _ ↦ C.finite_faces_prismStack p.1 p.2)

/-- Every snapshot spacetime flag complex embeds into `C.spatiotemporalPrismComplex K`. -/
theorem spacetimeFlagComplex_le_spatiotemporalPrismComplex (C : ContactSequence V) (K : ℕ)
    (t : ℝ) : C.spacetimeFlagComplex t ≤ C.spatiotemporalPrismComplex K := by
  rw [IsConcreteLE.le_iff]; intro τ hτ
  by_cases ht : t ∈ C.activeTimes
  · exact mem_spatiotemporalPrismComplex_iff.mpr (Or.inl ⟨t, ht, hτ⟩)
  · rw [spacetimeFlagComplex_eq_bot_of_notMem_activeTimes ht] at hτ; exact False.elim hτ

/-- Every prism stack over `(t, t')` in `C.activeTimePairs K` embeds into `K_ST(C)`. -/
theorem prismStack_le_spatiotemporalPrismComplex (C : ContactSequence V) (K : ℕ)
    {t t' : ℝ} (hp : (t, t') ∈ C.activeTimePairs K) :
    C.prismStack t t' ≤ C.spatiotemporalPrismComplex K :=
  IsConcreteLE.le_iff.mpr fun _ hτ ↦ mem_spatiotemporalPrismComplex_iff.mpr
    (Or.inr ⟨(t, t'), hp, hτ⟩)

end PrismComplex

section EdgeClassification

variable {V : Type*} [LinearOrder V]

/-- A `1`-simplex `e` is a spatial edge when its endpoints share the same active time. -/
def IsSpatialEdge (C : ContactSequence V) (K : ℕ) (e : Finset (V × ℝ)) : Prop :=
  e ∈ C.spatiotemporalPrismComplex K ∧ e.card = 2 ∧ (e.image Prod.snd).card = 1

/-- Definitional equation for `ContactSequence.IsSpatialEdge`. -/
lemma isSpatialEdge_def (C : ContactSequence V) (K : ℕ) (e : Finset (V × ℝ)) :
    C.IsSpatialEdge K e =
      (e ∈ C.spatiotemporalPrismComplex K ∧ e.card = 2 ∧ (e.image Prod.snd).card = 1) := (rfl)

/-- Characterization of spatial edges via snapshot spacetime flag complexes. -/
theorem isSpatialEdge_iff {C : ContactSequence V} {K : ℕ} {e : Finset (V × ℝ)} :
    C.IsSpatialEdge K e ↔ ∃ t ∈ C.activeTimes, e ∈ C.spacetimeFlagComplex t ∧ e.card = 2 := by
  constructor
  · rintro ⟨he, hcard, hsnd⟩
    have hne : e.Nonempty := Finset.card_pos.mp (by omega)
    rcases mem_spatiotemporalPrismComplex_iff.mp he with ⟨t, ht, het⟩ | ⟨p, hp, hep⟩
    · exact ⟨t, ht, het, hcard⟩
    · obtain ⟨σ, hσ, heσ⟩ := mem_prismStack_iff.mp hep
      obtain ⟨s, hs⟩ := Finset.card_eq_one.mp hsnd
      have hall : ∀ q ∈ e, q.2 = s := fun q hq ↦
        Finset.mem_singleton.mp (hs ▸ Finset.mem_image_of_mem _ hq)
      have ⟨q₀, hq₀⟩ := hne
      have hstep {t₀ : ℝ} (ht₀ : t₀ ∈ C.activeTimes) (hσ₀ : σ ∈ C.spatialFlagComplex t₀)
          (hall₀ : ∀ q ∈ e, q.2 = t₀) :
          ∃ t ∈ C.activeTimes, e ∈ C.spacetimeFlagComplex t ∧ e.card = 2 :=
        ⟨t₀, ht₀, mem_spacetimeFlagComplex_iff.mpr
          ⟨((C.spatialFlagComplex t₀).isRelLowerSet_faces hσ₀).2
            (fst_image_subset_of_mem_hatcherPrism heσ) (Finset.image_nonempty.mpr hne), hall₀⟩,
          hcard⟩
      rcases hall q₀ hq₀ ▸ snd_subset_pair_of_mem_hatcherPrism heσ hq₀ with rfl | rfl
      · exact hstep (C.mem_activeTimes_of_mem_activeTimePairs hp).1
          (PreAbstractSimplicialComplex.mem_inf.mp hσ).1 hall
      · exact hstep (C.mem_activeTimes_of_mem_activeTimePairs hp).2
          (PreAbstractSimplicialComplex.mem_inf.mp hσ).2 hall
  · rintro ⟨t, _, het, hcard⟩
    refine ⟨C.spacetimeFlagComplex_le_spatiotemporalPrismComplex K t het, hcard, ?_⟩
    obtain ⟨p₀, hp₀⟩ := Finset.card_pos.mp (by omega : 0 < e.card)
    have himg : e.image Prod.snd = {t} := Finset.ext fun s ↦ by
      simp only [Finset.mem_image, Finset.mem_singleton]
      exact ⟨fun ⟨p, hp, hpe⟩ ↦ hpe ▸ (mem_spacetimeFlagComplex_iff.mp het).2 p hp,
        fun hs ↦ ⟨p₀, hp₀, ((mem_spacetimeFlagComplex_iff.mp het).2 p₀ hp₀).trans hs.symm⟩⟩
    rw [himg, Finset.card_singleton]

/-- A `1`-simplex `e` is a temporal edge when its endpoints share one node at two times. -/
def IsTemporalEdge (C : ContactSequence V) (K : ℕ) (e : Finset (V × ℝ)) : Prop :=
  e ∈ C.spatiotemporalPrismComplex K ∧ e.card = 2 ∧
    (e.image Prod.fst).card = 1 ∧ (e.image Prod.snd).card = 2

/-- Definitional equation for `ContactSequence.IsTemporalEdge`. -/
lemma isTemporalEdge_def (C : ContactSequence V) (K : ℕ) (e : Finset (V × ℝ)) :
    C.IsTemporalEdge K e = (e ∈ C.spatiotemporalPrismComplex K ∧ e.card = 2 ∧
      (e.image Prod.fst).card = 1 ∧ (e.image Prod.snd).card = 2) := (rfl)

private lemma pair_mem_hatcherPrism {i j : V} (hij : i ≤ j) (t t' : ℝ) :
    ({(i, t), (j, t')} : Finset (V × ℝ)) ∈ hatcherPrism {i, j} t t' := by
  refine mem_hatcherPrism_iff.mpr ⟨Finset.insert_nonempty _ _, i,
    Finset.mem_insert_self i {j}, fun p hp ↦ ?_⟩
  rcases Finset.mem_insert.mp hp with rfl | hp'
  · exact Finset.mem_union_left _ (Finset.mem_image.mpr
      ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_insert_self i {j}, le_rfl⟩, rfl⟩)
  · rw [Finset.mem_singleton.mp hp']
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr
      ⟨Finset.mem_insert_of_mem (Finset.mem_singleton_self j), hij⟩, rfl⟩)

private lemma pair_snd_card {i j : V} {t t' : ℝ} (htt' : t ≠ t') :
    (({(i, t), (j, t')} : Finset (V × ℝ)).image Prod.snd).card = 2 ∧
      ({(i, t), (j, t')} : Finset (V × ℝ)).card = 2 := by
  rw [Finset.image_insert, Finset.image_singleton]
  exact ⟨Finset.card_pair htt', Finset.card_pair (fun h ↦ htt' (congrArg Prod.snd h))⟩

/-- Characterization of temporal edges as `{(v, t), (v, t')}` over active time pairs. -/
theorem isTemporalEdge_iff {C : ContactSequence V} {K : ℕ} {e : Finset (V × ℝ)} :
    C.IsTemporalEdge K e ↔
      ∃ v : V, ∃ t t' : ℝ, (t, t') ∈ C.activeTimePairs K ∧
        v ∈ C.activeVerticesAt t ∧ v ∈ C.activeVerticesAt t' ∧ e = {(v, t), (v, t')} := by
  constructor
  · rintro ⟨he, hcard, hfst, _⟩
    rcases mem_spatiotemporalPrismComplex_iff.mp he with ⟨t, ht, het⟩ | ⟨⟨t, t'⟩, hp, hep⟩
    · have hc := (isSpatialEdge_iff (K := K).mpr ⟨t, ht, het, hcard⟩).2.2; omega
    · obtain ⟨σ, hσ, heσ⟩ := mem_prismStack_iff.mp hep
      obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hfst
      have hvσ := fst_image_subset_of_mem_hatcherPrism heσ (hv ▸ Finset.mem_singleton_self v)
      have hv1 :=
        (mem_spatialFlagComplex_iff.mp (PreAbstractSimplicialComplex.mem_inf.mp hσ).1).2.1 hvσ
      have hv2 :=
        (mem_spatialFlagComplex_iff.mp (PreAbstractSimplicialComplex.mem_inf.mp hσ).2).2.1 hvσ
      have hsub : e ⊆ {(v, t), (v, t')} := fun q hq ↦ by
        have hq1 : q.1 = v := Finset.mem_singleton.mp (hv ▸ Finset.mem_image_of_mem _ hq)
        have hq2' : q.2 = t ∨ q.2 = t' := snd_subset_pair_of_mem_hatcherPrism heσ hq
        rcases hq2' with hq2 | hq2 <;> simp [Prod.ext_iff, hq1, hq2]
      exact ⟨v, t, t', hp, hv1, hv2, Finset.eq_of_subset_of_card_le hsub
        (by rw [(pair_snd_card (C.lt_of_mem_activeTimePairs hp).ne).2, hcard])⟩
  · rintro ⟨v, t, t', hp, hv1, hv2, rfl⟩
    have hlt := C.lt_of_mem_activeTimePairs hp
    have hs (s : ℝ) (hvs : v ∈ C.activeVerticesAt s) : ({v} : Finset V) ∈ C.spatialFlagComplex s :=
      mem_spatialFlagComplex_iff.mpr ⟨Finset.singleton_nonempty v, by simpa, by simp⟩
    have he_mem := C.prismStack_le_spatiotemporalPrismComplex K hp
      (mem_prismStack_iff.mpr ⟨{v}, ⟨hs t hv1, hs t' hv2⟩,
        by simpa using pair_mem_hatcherPrism (le_refl v) t t'⟩)
    have hfst : (({(v, t), (v, t')} : Finset (V × ℝ)).image Prod.fst).card = 1 := by
      rw [Finset.image_insert, Finset.image_singleton]; simp
    exact ⟨he_mem, (pair_snd_card hlt.ne).2, hfst, (pair_snd_card hlt.ne).1⟩

/-- A `1`-simplex `e` is a diagonal edge when its endpoints differ in both coordinates. -/
def IsDiagonalEdge (C : ContactSequence V) (K : ℕ) (e : Finset (V × ℝ)) : Prop :=
  e ∈ C.spatiotemporalPrismComplex K ∧ e.card = 2 ∧
    (e.image Prod.fst).card = 2 ∧ (e.image Prod.snd).card = 2

/-- Definitional equation for `ContactSequence.IsDiagonalEdge`. -/
lemma isDiagonalEdge_def (C : ContactSequence V) (K : ℕ) (e : Finset (V × ℝ)) :
    C.IsDiagonalEdge K e = (e ∈ C.spatiotemporalPrismComplex K ∧ e.card = 2 ∧
      (e.image Prod.fst).card = 2 ∧ (e.image Prod.snd).card = 2) := (rfl)

/-- Characterization of diagonal edges as `{(i, t), (j, t')}` with `t < t'` and `i < j`. -/
theorem isDiagonalEdge_iff {C : ContactSequence V} {K : ℕ} {e : Finset (V × ℝ)} :
    C.IsDiagonalEdge K e ↔
      ∃ i j : V, ∃ t t' : ℝ, (t, t') ∈ C.activeTimePairs K ∧ t < t' ∧ i < j ∧
        (C.instantaneousGraph t).Adj i j ∧ (C.instantaneousGraph t').Adj i j ∧
        e = {(i, t), (j, t')} := by
  constructor
  · rintro ⟨he, hcard, hfst, hsnd⟩
    rcases mem_spatiotemporalPrismComplex_iff.mp he with ⟨t, ht, het⟩ | ⟨⟨t, t'⟩, hp, hep⟩
    · have hc := (isSpatialEdge_iff (K := K).mpr ⟨t, ht, het, hcard⟩).2.2; omega
    · have hlt : t < t' := C.lt_of_mem_activeTimePairs hp
      obtain ⟨σ, hσ, heσ⟩ := mem_prismStack_iff.mp hep
      obtain ⟨a, b, _, rfl⟩ := Finset.card_eq_two.mp hcard
      have hsnd_ne : a.2 ≠ b.2 := fun h ↦ by
        rw [Finset.image_insert, Finset.image_singleton, h] at hsnd; simp at hsnd
      have ha2 := snd_subset_pair_of_mem_hatcherPrism heσ (Finset.mem_insert_self a {b})
      have hb2 := snd_subset_pair_of_mem_hatcherPrism heσ
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
      obtain ⟨x, y, hx2, hy2, heq⟩ :
          ∃ x y : V × ℝ, x.2 = t ∧ y.2 = t' ∧ ({a, b} : Finset (V × ℝ)) = {x, y} := by
        rcases ha2 with ha2 | ha2 <;> rcases hb2 with hb2 | hb2 <;>
          first | exact absurd (ha2.trans hb2.symm) hsnd_ne
                | exact ⟨a, b, ha2, hb2, rfl⟩ | exact ⟨b, a, hb2, ha2, Finset.pair_comm a b⟩
      rw [heq] at hfst heσ
      have hxy1 : x.1 ≠ y.1 := fun h ↦ by
        rw [Finset.image_insert, Finset.image_singleton, h] at hfst; simp at hfst
      obtain ⟨-, k, _, hsub⟩ := mem_hatcherPrism_iff.mp heσ
      have hmem {p : V × ℝ} (hp' : p ∈ ({x, y} : Finset (V × ℝ))) :
          (p.1 ≤ k ∧ p.2 = t) ∨ (k ≤ p.1 ∧ p.2 = t') := by
        rcases Finset.mem_union.mp (hsub hp') with h | h <;>
          obtain ⟨_, hv, hveq⟩ := Finset.mem_image.mp h <;>
          [left; right] <;> exact ⟨(congrArg Prod.fst hveq) ▸ (Finset.mem_filter.mp hv).2,
            (congrArg Prod.snd hveq).symm⟩
      have hx_le : x.1 ≤ k := (hmem (Finset.mem_insert_self x {y})).elim (·.1)
        (fun h ↦ absurd (hx2.symm.trans h.2) hlt.ne)
      have hy_ge : k ≤ y.1 := (hmem (by simp)).elim
        (fun h ↦ absurd (hy2.symm.trans h.2) hlt.ne.symm) (·.1)
      have hxy_lt : x.1 < y.1 := lt_of_le_of_ne (hx_le.trans hy_ge) hxy1
      have hxy_sub : ({x.1, y.1} : Finset V) ⊆ σ := fun _ hv ↦
        fst_image_subset_of_mem_hatcherPrism heσ (by
          simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton] at hv ⊢
          rcases hv with rfl | rfl <;> [exact ⟨x, Or.inl rfl, rfl⟩; exact ⟨y, Or.inr rfl, rfl⟩])
      have hadj {s : ℝ} (hs : σ ∈ C.spatialFlagComplex s) :
          (C.instantaneousGraph s).Adj x.1 y.1 := (pair_mem_spatialFlagComplex_iff hxy_lt.ne).mp
        (((C.spatialFlagComplex s).isRelLowerSet_faces hs).2 hxy_sub (Finset.insert_nonempty _ _))
      refine ⟨x.1, y.1, t, t', hp, hlt, hxy_lt,
        hadj (PreAbstractSimplicialComplex.mem_inf.mp hσ).1,
        hadj (PreAbstractSimplicialComplex.mem_inf.mp hσ).2, ?_⟩
      rw [heq]; ext p; simp [Prod.ext_iff, hx2, hy2]
  · rintro ⟨i, j, t, t', hp, hlt, hij, had1, had2, rfl⟩
    have he_mem := C.prismStack_le_spatiotemporalPrismComplex K hp
      (mem_prismStack_iff.mpr ⟨{i, j}, ⟨(pair_mem_spatialFlagComplex_iff hij.ne).mpr had1,
        (pair_mem_spatialFlagComplex_iff hij.ne).mpr had2⟩, pair_mem_hatcherPrism hij.le t t'⟩)
    have hfst : (({(i, t), (j, t')} : Finset (V × ℝ)).image Prod.fst).card = 2 := by
      rw [Finset.image_insert, Finset.image_singleton, Finset.card_pair hij.ne]
    exact ⟨he_mem, (pair_snd_card hlt.ne).2, hfst, (pair_snd_card hlt.ne).1⟩

/-- Every `1`-simplex of `C.spatiotemporalPrismComplex K` is spatial, temporal, or diagonal. -/
theorem edge_classification (C : ContactSequence V) (K : ℕ) {e : Finset (V × ℝ)}
    (he : e ∈ C.spatiotemporalPrismComplex K) (hcard : e.card = 2) :
    C.IsSpatialEdge K e ∨ C.IsTemporalEdge K e ∨ C.IsDiagonalEdge K e := by
  have hne : e.Nonempty := Finset.card_pos.mp (by omega)
  have hsbd : 0 < (e.image Prod.snd).card ∧ (e.image Prod.snd).card ≤ 2 :=
    ⟨Finset.card_pos.mpr (hne.image _), hcard ▸ Finset.card_image_le⟩
  have hfbd : 0 < (e.image Prod.fst).card ∧ (e.image Prod.fst).card ≤ 2 :=
    ⟨Finset.card_pos.mpr (hne.image _), hcard ▸ Finset.card_image_le⟩
  by_cases hs1 : (e.image Prod.snd).card = 1
  · exact Or.inl ⟨he, hcard, hs1⟩
  · by_cases hf1 : (e.image Prod.fst).card = 1
    · exact Or.inr (Or.inl ⟨he, hcard, hf1, by omega⟩)
    · exact Or.inr (Or.inr ⟨he, hcard, by omega, by omega⟩)

/-- The three edge classes (`IsSpatialEdge`, `IsTemporalEdge`, `IsDiagonalEdge`) are pairwise
disjoint. -/
theorem edge_classification_disjoint (C : ContactSequence V) (K : ℕ) (e : Finset (V × ℝ)) :
    ¬ (C.IsSpatialEdge K e ∧ C.IsTemporalEdge K e) ∧
      ¬ (C.IsSpatialEdge K e ∧ C.IsDiagonalEdge K e) ∧
      ¬ (C.IsTemporalEdge K e ∧ C.IsDiagonalEdge K e) := by
  rw [isSpatialEdge_def, isTemporalEdge_def, isDiagonalEdge_def]
  exact ⟨fun ⟨_, _⟩ ↦ by omega, fun ⟨_, _⟩ ↦ by omega, fun ⟨_, _⟩ ↦ by omega⟩

end EdgeClassification

end ContactSequence

section DefaultWeights

variable {V : Type*}

/-- The time gap `t_max - t_min` of a finite set of spacetime vertices `e`, or `0` if empty. -/
noncomputable def edgeTimeGap (e : Finset (V × ℝ)) : ℝ :=
  if h : (e.image Prod.snd).Nonempty then
    (e.image Prod.snd).max' h - (e.image Prod.snd).min' h
  else 0

/-- Definitional equation for `edgeTimeGap`. -/
lemma edgeTimeGap_def (e : Finset (V × ℝ)) :
    edgeTimeGap e = if h : (e.image Prod.snd).Nonempty then
      (e.image Prod.snd).max' h - (e.image Prod.snd).min' h else 0 := (rfl)

/-- When `e` has at least two distinct time coordinates, `edgeTimeGap e` is strictly positive. -/
theorem edgeTimeGap_pos_of_one_lt_snd_card {e : Finset (V × ℝ)}
    (h : 1 < (e.image Prod.snd).card) : 0 < edgeTimeGap e := by
  have hne : (e.image Prod.snd).Nonempty := Finset.card_pos.mp (by omega)
  rw [edgeTimeGap_def, dite_eq_left hne, sub_pos]
  refine lt_of_le_of_ne (Finset.min'_le _ _ (Finset.max'_mem _ hne)) fun heq ↦ ?_
  have hle := Finset.card_le_card (fun y hy ↦ Finset.mem_singleton.mpr (le_antisymm
    ((Finset.le_max' _ _ hy).trans heq.symm.le) (Finset.min'_le _ _ hy)) :
    e.image Prod.snd ⊆ {(e.image Prod.snd).min' hne})
  rw [Finset.card_singleton] at hle; omega

/-- Edge weight: `1` on spatial, `g (edgeTimeGap e)` on temporal, `(1/2) * g` on diagonal. -/
noncomputable def defaultEdgeWeight [DecidableEq V] (g : ℝ → ℝ) (e : Finset (V × ℝ)) : ℝ :=
  if (e.image Prod.snd).card ≤ 1 then 1
  else if (e.image Prod.fst).card = 1 then g (edgeTimeGap e)
  else (1 / 2 : ℝ) * g (edgeTimeGap e)

/-- Definitional equation for `defaultEdgeWeight`. -/
lemma defaultEdgeWeight_def [DecidableEq V] (g : ℝ → ℝ) (e : Finset (V × ℝ)) :
    defaultEdgeWeight g e = if (e.image Prod.snd).card ≤ 1 then 1
      else if (e.image Prod.fst).card = 1 then g (edgeTimeGap e)
      else (1 / 2 : ℝ) * g (edgeTimeGap e) := (rfl)

/-- If `g` takes positive values on `ℝ_{>0}`, then `defaultEdgeWeight g e` is positive. -/
theorem defaultEdgeWeight_pos [DecidableEq V] {g : ℝ → ℝ} (hg : ∀ {x : ℝ}, 0 < x → 0 < g x)
    (e : Finset (V × ℝ)) : 0 < defaultEdgeWeight g e := by
  rw [defaultEdgeWeight_def]; split_ifs with h1 _
  · exact one_pos
  · exact hg (edgeTimeGap_pos_of_one_lt_snd_card (lt_of_not_ge h1))
  · exact mul_pos (by norm_num) (hg (edgeTimeGap_pos_of_one_lt_snd_card (lt_of_not_ge h1)))

/-- Default simplex weight: `1` on vertices, `defaultEdgeWeight` on edges, geometric mean above. -/
noncomputable def defaultPrismWeight [DecidableEq V] (g : ℝ → ℝ) (σ : Finset (V × ℝ)) : ℝ :=
  if σ.card ≤ 1 then 1
  else if σ.card = 2 then defaultEdgeWeight g σ
  else (∏ e ∈ σ.powersetCard 2, defaultEdgeWeight g e) ^ ((σ.powersetCard 2).card : ℝ)⁻¹

/-- Definitional equation for `defaultPrismWeight`. -/
lemma defaultPrismWeight_def [DecidableEq V] (g : ℝ → ℝ) (σ : Finset (V × ℝ)) :
    defaultPrismWeight g σ = if σ.card ≤ 1 then 1
      else if σ.card = 2 then defaultEdgeWeight g σ
      else (∏ e ∈ σ.powersetCard 2, defaultEdgeWeight g e) ^
        ((σ.powersetCard 2).card : ℝ)⁻¹ := (rfl)

/-- Every `0`-simplex has default prism weight `1`. -/
@[simp]
theorem defaultPrismWeight_singleton [DecidableEq V] (g : ℝ → ℝ) (p : V × ℝ) :
    defaultPrismWeight g {p} = 1 := by rw [defaultPrismWeight_def, ite_eq_left (by simp)]

/-- Every spatial edge has default prism weight `1`. -/
theorem defaultPrismWeight_spatial [LinearOrder V] {C : ContactSequence V} {K : ℕ}
    (g : ℝ → ℝ) {e : Finset (V × ℝ)} (he : C.IsSpatialEdge K e) :
    defaultPrismWeight g e = 1 := by
  rw [ContactSequence.isSpatialEdge_def] at he; rcases he with ⟨_, hcard, hsnd⟩
  rw [defaultPrismWeight_def, ite_eq_right (by omega), ite_eq_left hcard, defaultEdgeWeight_def,
    ite_eq_left (by omega)]

/-- Every spatial simplex `σ ∈ C.spacetimeFlagComplex t` of any dimension has default prism weight
`1`. -/
theorem defaultPrismWeight_of_mem_spacetimeFlagComplex [DecidableEq V] {C : ContactSequence V}
    {t : ℝ} (g : ℝ → ℝ) {σ : Finset (V × ℝ)} (hσ : σ ∈ C.spacetimeFlagComplex t) :
    defaultPrismWeight g σ = 1 := by
  have hsnd := (ContactSequence.mem_spacetimeFlagComplex_iff.mp hσ).2
  have hedge {e : Finset (V × ℝ)} (he : e ⊆ σ) : defaultEdgeWeight g e = 1 := by
    have hsub : e.image Prod.snd ⊆ {t} := fun s hs ↦ by
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hs
      exact Finset.mem_singleton.mpr (hsnd p (he hp))
    have hcard : (e.image Prod.snd).card ≤ 1 :=
      (Finset.card_le_card hsub).trans_eq (Finset.card_singleton t)
    rw [defaultEdgeWeight_def, ite_eq_left hcard]
  rw [defaultPrismWeight_def]
  split_ifs with h1 h2
  · rfl
  · exact hedge Finset.Subset.rfl
  · have hprod : ∏ e ∈ σ.powersetCard 2, defaultEdgeWeight g e = 1 :=
      Finset.prod_eq_one fun e he ↦ hedge (Finset.mem_powersetCard.mp he).1
    rw [hprod, Real.one_rpow]

/-- Every temporal edge `e` has default prism weight `g (edgeTimeGap e)`. -/
theorem defaultPrismWeight_temporal [LinearOrder V] {C : ContactSequence V} {K : ℕ}
    (g : ℝ → ℝ) {e : Finset (V × ℝ)} (he : C.IsTemporalEdge K e) :
    defaultPrismWeight g e = g (edgeTimeGap e) := by
  rw [ContactSequence.isTemporalEdge_def] at he; rcases he with ⟨_, hcard, hfst, _⟩
  rw [defaultPrismWeight_def, ite_eq_right (by omega), ite_eq_left hcard, defaultEdgeWeight_def,
    ite_eq_right (by omega), ite_eq_left hfst]

/-- Every diagonal edge `e` has default prism weight `(1 / 2) * g (edgeTimeGap e)`. -/
theorem defaultPrismWeight_diagonal [LinearOrder V] {C : ContactSequence V} {K : ℕ}
    (g : ℝ → ℝ) {e : Finset (V × ℝ)} (he : C.IsDiagonalEdge K e) :
    defaultPrismWeight g e = (1 / 2 : ℝ) * g (edgeTimeGap e) := by
  rw [ContactSequence.isDiagonalEdge_def] at he; rcases he with ⟨_, hcard, hfst, hsnd⟩
  rw [defaultPrismWeight_def, ite_eq_right (by omega), ite_eq_left hcard, defaultEdgeWeight_def,
    ite_eq_right (by omega), ite_eq_right (by omega)]

/-- If `g` takes positive values on `ℝ_{>0}`, then `defaultPrismWeight g σ` is positive. -/
theorem defaultPrismWeight_pos [DecidableEq V] {g : ℝ → ℝ} (hg : ∀ {x : ℝ}, 0 < x → 0 < g x)
    (σ : Finset (V × ℝ)) : 0 < defaultPrismWeight g σ := by
  rw [defaultPrismWeight_def]; split_ifs
  · exact one_pos
  · exact defaultEdgeWeight_pos hg σ
  · exact Real.rpow_pos_of_pos (Finset.prod_pos fun e _ ↦ defaultEdgeWeight_pos hg e) _

end DefaultWeights

end Papers.arxiv_2605_15685

end
