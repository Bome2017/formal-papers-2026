module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anton Dochtermann, Bennet Goeckner, Marta
   Pavelka, "Chordality, syzygies, and shellability for hypergraphic analogues of interval
   graphs", arXiv:2606.28610, https://arxiv.org/abs/2606.28610. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Topology.ComplementPolyhedralProduct.AlexanderDual
public import TauCeti.AlgebraicTopology.SimplicialComplex.Pure
public import TauCeti.Combinatorics.Hypergraph.Basic

import Mathlib.Data.Finset.Slice

/-!
# Clutters, Independence Complexes, Dual Complexes, and Chordality

Foundational definitions and structural lemmas for finite clutters, complements of uniform
clutters, independence complexes and minimal nonface clutters, dual simplicial complexes of
uniform clutters, vertex deletion and contraction, clutter minors, simplicial vertices, and
Woodroofe's chordal clutters.

## Main declarations

- `Papers.arxiv_2606_28610.Clutter`: finite clutter (antichain of finite subsets of `V`) with
  bridge `Clutter.toHypergraph` to Mathlib's `Hypergraph V`.
- `Papers.arxiv_2606_28610.toClutter` and `Papers.arxiv_2606_28610.compl`: clutter embedding
  and complement of a `TauCeti.UniformHypergraph k V`.
- `Papers.arxiv_2606_28610.Clutter.ind` and `Papers.arxiv_2606_28610.minimalNonfaces`:
  independence complex and minimal nonface clutter with mutual inverse identities.
- `Papers.arxiv_2606_28610.dual`: dual simplicial complex of a `k`-uniform clutter and its
  identification with the combinatorial Alexander dual of the complement's independence complex.
- `Papers.arxiv_2606_28610.Clutter.del`, `Papers.arxiv_2606_28610.Clutter.contract`,
  `Papers.arxiv_2606_28610.Clutter.IsMinorOn`: deletion, contraction, commutation laws, and
  circuit lifting along contracted vertices.
- `Papers.arxiv_2606_28610.Clutter.IsSimplicialVertex` and
  `Papers.arxiv_2606_28610.Clutter.IsChordal`: Woodroofe's simplicial vertices and chordal
  clutters.

## Source correspondence

- `Interval_ArXiv.tex` (`arXiv:2606.28610`):
  - Section 2: `Clutter`, `toClutter`, `compl`, `Clutter.ind`,
    `minimalNonfaces`, `minimalNonfaces_ind`, `ind_minimalNonfaces`.
  - Section 2.2: `dual`, `dual_isPure`, `dual_eq_alexanderDual`.
  - Section 4: `Clutter.del`, `Clutter.contract`, `del_del`, `contract_contract`,
    `del_contract`, `Clutter.IsMinorOn`, `IsMinorOn.exists_circuit_supset`,
    `Clutter.IsSimplicialVertex`, `Clutter.IsChordal`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2606_28610

open Finset

section ClutterBasics

variable {V : Type*}

/-- A finite **clutter** on vertex type `V`: a finite collection of subsets (called *circuits*)
such that no circuit is contained in another. -/
@[ext]
structure Clutter (V : Type*) where
  /-- The finite collection of circuits of the clutter. -/
  circuits : Finset (Finset V)
  /-- No circuit is a subset of another distinct circuit. -/
  antichain : IsAntichain (· ⊆ ·) (circuits : Set (Finset V))

namespace Clutter

/-- Embeds a clutter `C` as a Mathlib `Hypergraph V` on the whole vertex type `V`. -/
def toHypergraph (C : Clutter V) : Hypergraph V where
  vertexSet := Set.univ
  edgeSet := {e | ∃ f ∈ C.circuits, (f : Set V) = e}
  subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _

/-- The vertex set of `C.toHypergraph` is `Set.univ`. -/
@[simp]
theorem toHypergraph_vertexSet (C : Clutter V) : C.toHypergraph.vertexSet = Set.univ := rfl

/-- A finset belongs to `C.toHypergraph.edgeSet` iff it is a circuit of `C`. -/
@[simp]
theorem coe_mem_toHypergraph_edgeSet {C : Clutter V} {e : Finset V} :
    (e : Set V) ∈ C.toHypergraph.edgeSet ↔ e ∈ C.circuits :=
  ⟨fun ⟨_, hf, hfe⟩ ↦ Finset.coe_injective hfe ▸ hf, fun he ↦ ⟨e, he, rfl⟩⟩

/-- Any two circuits of a clutter with `e₁ ⊆ e₂` must be equal. -/
theorem eq_of_subset {C : Clutter V} {e₁ e₂ : Finset V}
    (h₁ : e₁ ∈ C.circuits) (h₂ : e₂ ∈ C.circuits) (hsub : e₁ ⊆ e₂) : e₁ = e₂ :=
  C.antichain.eq h₁ h₂ hsub

/-- The empty clutter on `V`, having no circuits. -/
def empty (V : Type*) : Clutter V where
  circuits := ∅
  antichain := by simp

/-- The empty clutter has no circuits. -/
@[simp]
theorem circuits_empty : (empty V).circuits = ∅ := rfl

/-- A clutter `C` is supported on `W : Finset V` when every circuit is a subset of `W`. -/
def SupportedOn (C : Clutter V) (W : Finset V) : Prop :=
  ∀ e ∈ C.circuits, e ⊆ W

/-- Definitional characterization of `C.SupportedOn W`. -/
theorem supportedOn_def (C : Clutter V) (W : Finset V) :
    C.SupportedOn W ↔ ∀ e ∈ C.circuits, e ⊆ W := Iff.rfl

/-- Every clutter on a finite vertex type is supported on `Finset.univ`. -/
theorem supportedOn_univ [Fintype V] (C : Clutter V) : C.SupportedOn Finset.univ :=
  fun _ _ ↦ Finset.subset_univ _

/-- The **independence complex** `\mathrm{Ind}(\mathcal{C})` of a clutter `C`, whose faces are
the nonempty finite subsets of `V` containing no circuit of `C`. -/
def ind (C : Clutter V) : PreAbstractSimplicialComplex V where
  faces := {σ : Finset V | σ.Nonempty ∧ ∀ e ∈ C.circuits, ¬ e ⊆ σ}
  isRelLowerSet_faces := fun {_} ⟨hne, hno⟩ ↦
    ⟨hne, fun {_} hτσ hτ ↦ ⟨hτ, fun e he hsub ↦ hno e he (hsub.trans hτσ)⟩⟩

/-- Definitional unfolding of `C.ind`. -/
theorem ind_def (C : Clutter V) :
    C.ind = { faces := {σ : Finset V | σ.Nonempty ∧ ∀ e ∈ C.circuits, ¬ e ⊆ σ}
              isRelLowerSet_faces := fun {_} ⟨hne, hno⟩ ↦
                ⟨hne, fun {_} hτσ hτ ↦ ⟨hτ, fun e he hsub ↦ hno e he (hsub.trans hτσ)⟩⟩ } := rfl

/-- A finset `σ` is a face of `C.ind` iff `σ` is nonempty and contains no circuit of `C`. -/
@[simp, grind =]
theorem mem_ind_iff {C : Clutter V} {σ : Finset V} :
    σ ∈ C.ind ↔ σ.Nonempty ∧ ∀ e ∈ C.circuits, ¬ e ⊆ σ := Iff.rfl

end Clutter

/-- Views a `k`-uniform hypergraph `H : TauCeti.UniformHypergraph k V` as a `Clutter V`. -/
def toClutter {k : ℕ} (H : TauCeti.UniformHypergraph k V) : Clutter V where
  circuits := H.edges
  antichain := fun _ he₁ _ he₂ hne hsub ↦
    hne (Finset.eq_of_subset_of_card_le hsub (by rw [H.edge_card _ he₁, H.edge_card _ he₂]))

/-- Definitional unfolding of `toClutter H`. -/
theorem toClutter_def {k : ℕ} (H : TauCeti.UniformHypergraph k V) :
    (toClutter H).circuits = H.edges := rfl

/-- The circuits of `toClutter H` are the edges of `H`. -/
@[simp, grind =]
theorem mem_toClutter_circuits {k : ℕ} {H : TauCeti.UniformHypergraph k V} {e : Finset V} :
    e ∈ (toClutter H).circuits ↔ e ∈ H.edges := Iff.rfl

/-- The **complement** `\overline{\mathcal{C}}` of a `k`-uniform hypergraph `H` on a finite
vertex type `V`, whose circuits are all `k`-subsets of `V` not in `H.edges`. -/
def compl [Fintype V] [DecidableEq V] {k : ℕ} (H : TauCeti.UniformHypergraph k V) :
    TauCeti.UniformHypergraph k V where
  edges := (Finset.univ.powersetCard k) \ H.edges
  edge_card _ he := (Finset.mem_powersetCard.mp (Finset.mem_sdiff.mp he).1).2

/-- Definitional unfolding of `compl H`. -/
theorem compl_def [Fintype V] [DecidableEq V] {k : ℕ} (H : TauCeti.UniformHypergraph k V) :
    (compl H).edges = (Finset.univ.powersetCard k) \ H.edges := rfl

/-- A finset `e` is an edge of `compl H` iff `e.card = k` and `e ∉ H.edges`. -/
@[simp, grind =]
theorem mem_compl_edges [Fintype V] [DecidableEq V] {k : ℕ}
    {H : TauCeti.UniformHypergraph k V} {e : Finset V} :
    e ∈ (compl H).edges ↔ e.card = k ∧ e ∉ H.edges := by
  simp [compl_def, Finset.mem_powersetCard]

/-- Taking the complement of a `k`-uniform hypergraph twice recovers the original hypergraph. -/
@[simp]
theorem compl_compl [Fintype V] [DecidableEq V] {k : ℕ} (H : TauCeti.UniformHypergraph k V) :
    compl (compl H) = H := by
  ext e
  simp only [mem_compl_edges, not_and, not_not]
  exact ⟨fun ⟨hc, h⟩ ↦ h hc, fun he ↦ ⟨H.edge_card e he, fun _ ↦ he⟩⟩

end ClutterBasics

section MinimalNonfacesAndDual

variable {V : Type*}

/-- The **minimal nonface clutter** `\mathcal{C}(\Delta)` of a simplicial precomplex `K` on a
finite vertex type `V`: `{∅}` when `K = ⊥`, and otherwise the inclusion-minimal nonempty finsets
not belonging to `K`. -/
noncomputable def minimalNonfaces [Fintype V] (K : PreAbstractSimplicialComplex V) : Clutter V := by
  classical
  refine
    { circuits :=
        if K = ⊥ then {∅}
        else Finset.univ.filter fun e : Finset V ↦
          e.Nonempty ∧ e ∉ K ∧ ∀ s : Finset V, s.Nonempty → s ⊂ e → s ∈ K
      antichain := by
        split_ifs with hK
        · intro e₁ he₁ e₂ he₂ hne _
          simp only [Finset.coe_singleton, Set.mem_singleton_iff] at he₁ he₂
          exact absurd (he₁.trans he₂.symm) hne
        · intro e₁ he₁ e₂ he₂ hne hsub
          simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at he₁ he₂
          exact absurd (he₂.2.2 e₁ he₁.1 (_root_.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩)) he₁.2.1 }

/-- Membership characterization for `minimalNonfaces K` when `K ≠ ⊥`. -/
theorem mem_minimalNonfaces_of_ne_bot [Fintype V] {K : PreAbstractSimplicialComplex V}
    (hK : K ≠ ⊥) {e : Finset V} :
    e ∈ (minimalNonfaces K).circuits ↔
      e.Nonempty ∧ e ∉ K ∧ ∀ s : Finset V, s.Nonempty → s ⊂ e → s ∈ K := by
  classical
  simp [minimalNonfaces, hK]

private theorem exists_minimal_nonface_subset {K : PreAbstractSimplicialComplex V}
    {σ : Finset V} (hσne : σ.Nonempty) (hσK : σ ∉ K) :
    ∃ e : Finset V, e ⊆ σ ∧ e.Nonempty ∧ e ∉ K ∧
      ∀ s : Finset V, s.Nonempty → s ⊂ e → s ∈ K := by
  have hfin : ({e : Finset V | e ⊆ σ ∧ e.Nonempty ∧ e ∉ K}).Finite :=
    (Finset.powerset σ).finite_toSet.subset fun _ h ↦ Finset.mem_powerset.mpr h.1
  obtain ⟨e, he⟩ := hfin.exists_minimal ⟨σ, Subset.rfl, hσne, hσK⟩
  refine ⟨e, he.1.1, he.1.2.1, he.1.2.2, fun s hsne hse ↦ ?_⟩
  by_contra hsK
  have hseq := he.2 ⟨hse.subset.trans he.1.1, hsne, hsK⟩ hse.subset
  exact hse.ne (le_antisymm hse.subset hseq)

/-- Recovering the minimal nonface clutter of a non-void independence complex yields the original
clutter (`\mathcal{C}(\mathrm{Ind}(\mathcal{C})) = \mathcal{C}`). -/
@[simp]
theorem minimalNonfaces_ind [Fintype V] {C : Clutter V} (hC : C.ind ≠ ⊥) :
    minimalNonfaces C.ind = C := by
  ext e
  rw [mem_minimalNonfaces_of_ne_bot hC]
  constructor
  · rintro ⟨hene, heind, hemin⟩
    simp only [Clutter.mem_ind_iff, not_and, not_forall, not_not] at heind
    obtain ⟨f, hf, hfe⟩ := heind hene
    have hfne : f.Nonempty := by
      by_contra hf0
      rw [Finset.not_nonempty_iff_eq_empty] at hf0
      subst hf0
      obtain ⟨σ, hσ, -⟩ := IsConcreteLE.exists_of_lt (bot_lt_iff_ne_bot.mpr hC)
      exact (Clutter.mem_ind_iff.mp hσ).2 ∅ hf (Finset.empty_subset σ)
    have hfind : f ∉ C.ind := fun h ↦ (Clutter.mem_ind_iff.mp h).2 f hf Subset.rfl
    by_cases hfeq : f = e
    · exact hfeq ▸ hf
    · exact absurd (hemin f hfne (_root_.ssubset_iff_subset_ne.mpr ⟨hfe, hfeq⟩)) hfind
  · intro he
    have hene : e.Nonempty := by
      by_contra he0
      rw [Finset.not_nonempty_iff_eq_empty] at he0
      subst he0
      obtain ⟨σ, hσ, -⟩ := IsConcreteLE.exists_of_lt (bot_lt_iff_ne_bot.mpr hC)
      exact (Clutter.mem_ind_iff.mp hσ).2 ∅ he (Finset.empty_subset σ)
    refine ⟨hene, fun hind ↦ (Clutter.mem_ind_iff.mp hind).2 e he Subset.rfl, fun s hsne hse ↦ ?_⟩
    refine Clutter.mem_ind_iff.mpr ⟨hsne, fun f hf hfs ↦ ?_⟩
    have hfe : f = e := C.eq_of_subset hf he (hfs.trans hse.subset)
    exact hse.ne (le_antisymm hse.subset (hfe ▸ hfs))

/-- Recovering the independence complex of the minimal nonface clutter yields the original
simplicial precomplex (`\mathrm{Ind}(\mathcal{C}(\Delta)) = \Delta`). -/
@[simp]
theorem ind_minimalNonfaces [Fintype V] (K : PreAbstractSimplicialComplex V) :
    (minimalNonfaces K).ind = K := by
  ext σ
  by_cases hK : K = ⊥
  · subst hK
    simp only [minimalNonfaces, ite_true, Clutter.ind]
    exact ⟨fun h ↦ absurd (Finset.empty_subset σ) (h.2 ∅ (Finset.mem_singleton_self ∅)),
      False.elim⟩
  · change σ ∈ (minimalNonfaces K).ind ↔ σ ∈ K
    simp only [Clutter.mem_ind_iff, mem_minimalNonfaces_of_ne_bot hK]
    constructor
    · rintro ⟨hσne, hno⟩
      by_contra hσK
      obtain ⟨e, heσ, hene, heK, hemin⟩ := exists_minimal_nonface_subset hσne hσK
      exact hno e ⟨hene, heK, hemin⟩ heσ
    · intro hσK
      refine ⟨(K.isRelLowerSet_faces hσK).1, fun e ⟨hene, heK, _⟩ heσ ↦ ?_⟩
      exact heK ((K.isRelLowerSet_faces hσK).2 heσ hene)

/-- The **dual complex** `\mathrm{Dual}(\mathcal{C})` of a `k`-uniform clutter `H` on a finite
vertex type `V`, generated by the complements `V \ e` of `k`-subsets `e ∉ H.edges`. -/
def dual [Fintype V] [DecidableEq V] {k : ℕ} (H : TauCeti.UniformHypergraph k V) :
    PreAbstractSimplicialComplex V where
  faces := {σ : Finset V | σ.Nonempty ∧ ∃ e : Finset V, e.card = k ∧ e ∉ H.edges ∧ σ ⊆ univ \ e}
  isRelLowerSet_faces := fun {_} ⟨hne, e, hcard, hedge, hsub⟩ ↦
    ⟨hne, fun {_} hτσ hτ ↦ ⟨hτ, e, hcard, hedge, hτσ.trans hsub⟩⟩

/-- Definitional unfolding of `dual H`. -/
theorem dual_def [Fintype V] [DecidableEq V] {k : ℕ} (H : TauCeti.UniformHypergraph k V) :
    dual H =
      { faces :=
          {σ : Finset V | σ.Nonempty ∧ ∃ e : Finset V, e.card = k ∧ e ∉ H.edges ∧ σ ⊆ univ \ e}
        isRelLowerSet_faces := fun {_} ⟨hne, e, hcard, hedge, hsub⟩ ↦
          ⟨hne, fun {_} hτσ hτ ↦ ⟨hτ, e, hcard, hedge, hτσ.trans hsub⟩⟩ } := rfl

/-- Membership characterization for `dual H`. -/
@[simp, grind =]
theorem mem_dual_iff [Fintype V] [DecidableEq V] {k : ℕ}
    {H : TauCeti.UniformHypergraph k V} {σ : Finset V} :
    σ ∈ dual H ↔ σ.Nonempty ∧ ∃ e : Finset V, e.card = k ∧ e ∉ H.edges ∧ σ ⊆ univ \ e := Iff.rfl

/-- For `k < Fintype.card V`, `dual H` is pure of dimension `Fintype.card V - k - 1`. -/
theorem dual_isPure [Fintype V] [DecidableEq V] {k : ℕ}
    (H : TauCeti.UniformHypergraph k V) (hk : k < Fintype.card V) :
    (dual H).IsPure (Fintype.card V - k - 1) := by
  rw [PreAbstractSimplicialComplex.isPure_iff]
  intro σ hσ
  obtain ⟨_, e, hcard, hedge, hsub⟩ := mem_dual_iff.mp hσ
  have hcomp_card : (univ \ e).card = Fintype.card V - k := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ e), Finset.card_univ, hcard]
  have hcomp_ne : (univ \ e).Nonempty := Finset.card_pos.mp (by omega)
  refine ⟨univ \ e, mem_dual_iff.mpr ⟨hcomp_ne, e, hcard, hedge, Subset.rfl⟩, hsub, ?_⟩
  omega

/-- For `1 ≤ k`, `dual H` coincides with the combinatorial Alexander dual of the independence
complex of `compl H`. -/
theorem dual_eq_alexanderDual [Fintype V] [DecidableEq V] {k : ℕ}
    (H : TauCeti.UniformHypergraph k V) (hk : 1 ≤ k) :
    dual H = (toClutter (compl H)).ind.alexanderDual := by
  ext σ
  change σ ∈ dual H ↔ σ ∈ (toClutter (compl H)).ind.alexanderDual
  rw [mem_dual_iff, PreAbstractSimplicialComplex.mem_alexanderDual_compl_iff]
  simp only [Clutter.mem_ind_iff, mem_toClutter_circuits, mem_compl_edges, not_and, not_forall,
    not_not]
  constructor
  · rintro ⟨hσne, e, hcard, hedge, hsub⟩
    have hene : e.Nonempty := Finset.card_pos.mp (by omega)
    have hσuniv : σ ≠ univ := by
      intro huniv
      subst huniv
      obtain ⟨x, hx⟩ := hene
      exact (Finset.mem_sdiff.mp (hsub (Finset.mem_univ x))).2 hx
    refine ⟨hσne, hσuniv, fun _ ↦ ⟨e, ⟨hcard, hedge⟩, fun x hx ↦ ?_⟩⟩
    exact Finset.mem_compl.mpr fun hxσ ↦ (Finset.mem_sdiff.mp (hsub hxσ)).2 hx
  · rintro ⟨hσne, hσuniv, hnot⟩
    have hcomp_ne : σᶜ.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hcomp0
      apply hσuniv
      ext x
      have hnx := Finset.notMem_empty x
      rw [← hcomp0, Finset.mem_compl] at hnx
      simpa using hnx
    obtain ⟨e, ⟨hcard, hedge⟩, hesub⟩ := hnot hcomp_ne
    refine ⟨hσne, e, hcard, hedge, fun x hx ↦ ?_⟩
    rw [Finset.mem_sdiff]
    refine ⟨Finset.mem_univ x, fun hxe ↦ ?_⟩
    exact Finset.mem_compl.mp (hesub hxe) hx

end MinimalNonfacesAndDual

section DeletionContractionMinors

variable {V : Type*}

namespace Clutter

/-- **Deletion** `\mathcal{C} \setminus v` of a vertex `v` from a clutter `C`, keeping all
circuits of `C` that do not contain `v`. -/
def del [DecidableEq V] (C : Clutter V) (v : V) : Clutter V where
  circuits := C.circuits.filter (fun e ↦ v ∉ e)
  antichain := C.antichain.subset (Finset.filter_subset _ _)

/-- Definitional unfolding of `C.del v`. -/
theorem del_def [DecidableEq V] (C : Clutter V) (v : V) :
    (C.del v).circuits = C.circuits.filter (fun e ↦ v ∉ e) := rfl

/-- A finset belongs to `(C.del v).circuits` iff it belongs to `C.circuits` and avoids `v`. -/
@[simp, grind =]
theorem mem_del_circuits [DecidableEq V] {C : Clutter V} {v : V} {e : Finset V} :
    e ∈ (C.del v).circuits ↔ e ∈ C.circuits ∧ v ∉ e := by
  simp [del_def]

/-- Vertex deletions commute: `(C.del v).del w = (C.del w).del v`. -/
theorem del_del [DecidableEq V] (C : Clutter V) (v w : V) :
    (C.del v).del w = (C.del w).del v := by
  ext e
  simp only [mem_del_circuits]
  tauto

/-- **Contraction** `\mathcal{C} / v` of a vertex `v` from a clutter `C`, consisting of the
inclusion-minimal sets in `{e \ {v} : e ∈ C.circuits}`. -/
def contract [DecidableEq V] (C : Clutter V) (v : V) : Clutter V where
  circuits :=
    let raw := C.circuits.image (fun e ↦ e.erase v)
    raw.filter (fun e ↦ ∀ e' ∈ raw, e' ⊆ e → e' = e)
  antichain := by
    intro e₁ he₁ e₂ he₂ hne hsub
    simp only [Finset.coe_filter, Finset.mem_image, Set.mem_ofPred_eq] at he₁ he₂
    exact absurd (he₂.2 e₁ he₁.1 hsub) hne

/-- Membership characterization for `(C.contract v).circuits`. -/
theorem mem_contract_circuits_iff [DecidableEq V] {C : Clutter V} {v : V} {e : Finset V} :
    e ∈ (C.contract v).circuits ↔
      (∃ f ∈ C.circuits, f.erase v = e) ∧
      ∀ g ∈ C.circuits, g.erase v ⊆ e → g.erase v = e := by
  simp only [contract, Finset.mem_filter, Finset.mem_image, forall_exists_index, and_imp]
  refine ⟨fun ⟨h₁, h₂⟩ ↦ ⟨h₁, fun g hg hsub ↦ h₂ (g.erase v) g hg rfl hsub⟩,
    fun ⟨h₁, h₂⟩ ↦ ⟨h₁, fun _ g hg hge hsub ↦ ?_⟩⟩
  rw [← hge]
  exact h₂ g hg (hge ▸ hsub)

/-- Every circuit `f ∈ C.circuits` contains a circuit of `C.contract v` inside `f.erase v`. -/
theorem exists_subset_erase_of_mem_circuits [DecidableEq V] {C : Clutter V} {v : V}
    {f : Finset V} (hf : f ∈ C.circuits) :
    ∃ e ∈ (C.contract v).circuits, e ⊆ f.erase v := by
  let raw := C.circuits.image (fun g ↦ g.erase v)
  have hmem : f.erase v ∈ raw := Finset.mem_image.mpr ⟨f, hf, rfl⟩
  have hfin : ({e : Finset V | e ∈ raw ∧ e ⊆ f.erase v}).Finite :=
    (Finset.powerset (f.erase v)).finite_toSet.subset fun _ h ↦ Finset.mem_powerset.mpr h.2
  obtain ⟨e, he⟩ := hfin.exists_minimal ⟨f.erase v, hmem, Subset.rfl⟩
  refine ⟨e, ?_, he.1.2⟩
  simp only [contract, Finset.mem_filter]
  refine ⟨he.1.1, fun e' he' hsub ↦ ?_⟩
  exact le_antisymm hsub (he.2 ⟨he', hsub.trans he.1.2⟩ hsub)

/-- Every circuit of `C.contract v` avoids `v`. -/
theorem notMem_of_mem_contract_circuits [DecidableEq V] {C : Clutter V} {v : V}
    {e : Finset V} (he : e ∈ (C.contract v).circuits) : v ∉ e := by
  obtain ⟨⟨f, _, rfl⟩, _⟩ := mem_contract_circuits_iff.mp he
  exact Finset.notMem_erase v f

private theorem erase_comm_local [DecidableEq V] (s : Finset V) (a b : V) :
    (s.erase a).erase b = (s.erase b).erase a := by
  ext x
  simp only [Finset.mem_erase]
  tauto

private theorem mem_contract_contract_of_mem [DecidableEq V] (C : Clutter V) (x y : V)
    {e : Finset V} (he : e ∈ ((C.contract x).contract y).circuits) :
    e ∈ ((C.contract y).contract x).circuits := by
  rw [mem_contract_circuits_iff] at he ⊢
  obtain ⟨⟨f₁, hf₁, rfl⟩, hmin⟩ := he
  obtain ⟨⟨f, hf, rfl⟩, _⟩ := mem_contract_circuits_iff.mp hf₁
  refine ⟨?_, fun g hg hsub ↦ ?_⟩
  · obtain ⟨e₁, he₁, he₁sub⟩ := exists_subset_erase_of_mem_circuits (C := C) (v := y) hf
    obtain ⟨e', he', he'sub⟩ :=
      exists_subset_erase_of_mem_circuits (C := C.contract y) (v := x) he₁
    obtain ⟨g₀, hg₀, hge'⟩ := (mem_contract_circuits_iff.mp he').1
    obtain ⟨g₁, hg₁, hgg₀⟩ := (mem_contract_circuits_iff.mp hg₀).1
    have hsub₁ : (g₁.erase x).erase y ⊆ (f.erase x).erase y := by
      rw [erase_comm_local, hgg₀, hge']
      rw [erase_comm_local]
      exact he'sub.trans (Finset.erase_subset_erase x he₁sub)
    obtain ⟨e₂, he₂, he₂sub⟩ := exists_subset_erase_of_mem_circuits (C := C) (v := x) hg₁
    have hsub₂ : e₂.erase y ⊆ (f.erase x).erase y :=
      (Finset.erase_subset_erase y he₂sub).trans hsub₁
    have heq₂ : e₂.erase y = (f.erase x).erase y := hmin e₂ he₂ hsub₂
    have heq₃ : (g₁.erase x).erase y = (f.erase x).erase y :=
      le_antisymm hsub₁ (heq₂ ▸ Finset.erase_subset_erase y he₂sub)
    have heq₄ : g₀.erase x = (f.erase x).erase y := by
      rw [← hgg₀, erase_comm_local, heq₃]
    rw [← hge', heq₄] at he'
    exact ⟨g₀, hg₀, heq₄⟩
  · obtain ⟨f₂, hf₂, rfl⟩ := (mem_contract_circuits_iff.mp hg).1
    obtain ⟨e₂, he₂, he₂sub⟩ := exists_subset_erase_of_mem_circuits (C := C) (v := x) hf₂
    have hsub₂ : e₂.erase y ⊆ (f.erase x).erase y := by
      rw [erase_comm_local] at hsub
      exact (Finset.erase_subset_erase y he₂sub).trans hsub
    have heq₂ := hmin e₂ he₂ hsub₂
    rw [erase_comm_local]
    refine le_antisymm ?_ (heq₂ ▸ Finset.erase_subset_erase y he₂sub)
    rwa [erase_comm_local] at hsub

/-- Vertex contractions commute: `(C.contract v).contract w = (C.contract w).contract v`. -/
theorem contract_contract [DecidableEq V] (C : Clutter V) (v w : V) :
    (C.contract v).contract w = (C.contract w).contract v := by
  ext e
  exact ⟨mem_contract_contract_of_mem C v w, mem_contract_contract_of_mem C w v⟩

/-- Deletion and contraction of distinct vertices commute:
`(C.del v).contract w = (C.contract w).del v` for `v ≠ w`. -/
theorem del_contract [DecidableEq V] (C : Clutter V) {v w : V} (hvw : v ≠ w) :
    (C.del v).contract w = (C.contract w).del v := by
  ext e
  simp only [mem_contract_circuits_iff, mem_del_circuits]
  constructor
  · rintro ⟨⟨f, ⟨hfC, hvf⟩, rfl⟩, hmin⟩
    refine ⟨⟨⟨f, hfC, rfl⟩, fun g hgC hsub ↦ ?_⟩, ?_⟩
    · have hvg : v ∉ g := fun hvg ↦ by
        have hvmem : v ∈ g.erase w := Finset.mem_erase.mpr ⟨hvw, hvg⟩
        exact hvf (Finset.mem_of_mem_erase (hsub hvmem))
      exact hmin g ⟨hgC, hvg⟩ hsub
    · exact fun hv ↦ hvf (Finset.mem_of_mem_erase hv)
  · rintro ⟨⟨⟨f, hfC, rfl⟩, hmin⟩, hve⟩
    have hvf : v ∉ f := fun hvf ↦ hve (Finset.mem_erase.mpr ⟨hvw, hvf⟩)
    exact ⟨⟨f, ⟨hfC, hvf⟩, rfl⟩, fun g ⟨hgC, _⟩ hsub ↦ hmin g hgC hsub⟩

/-- `(W, C)` is a **minor** of `(W₀, D)` (with contracted vertex set `U` disjoint from `W`) if
`(W, C)` is obtained from `(W₀, D)` by a sequence of vertex deletions and contractions. -/
inductive IsMinorOn [DecidableEq V] (W₀ : Finset V) (D : Clutter V) :
    Finset V → Clutter V → Finset V → Prop
  | refl : IsMinorOn W₀ D W₀ D ∅
  | del {W : Finset V} {C : Clutter V} {U : Finset V} (v : V) (hv : v ∈ W)
      (h : IsMinorOn W₀ D W C U) :
      IsMinorOn W₀ D (W.erase v) (C.del v) U
  | contract {W : Finset V} {C : Clutter V} {U : Finset V} (v : V) (hv : v ∈ W)
      (h : IsMinorOn W₀ D W C U) :
      IsMinorOn W₀ D (W.erase v) (C.contract v) (insert v U)

/-- A minor `(W, C)` of a supported clutter `(W₀, D)` is supported on `W`, with `W ∪ U ⊆ W₀`
and `Disjoint W U`. -/
theorem IsMinorOn.supportedOn_and_disjoint [DecidableEq V] {W₀ W U : Finset V} {D C : Clutter V}
    (hD : D.SupportedOn W₀) (hm : IsMinorOn W₀ D W C U) :
    C.SupportedOn W ∧ W ∪ U ⊆ W₀ ∧ Disjoint W U := by
  induction hm with
  | refl =>
    exact ⟨hD, by simp, Finset.disjoint_empty_right W₀⟩
  | @del W C U v hv _ ih =>
    obtain ⟨hC, hWU, hdis⟩ := ih
    refine ⟨fun e he ↦ ?_, ?_, ?_⟩
    · obtain ⟨heC, hve⟩ := mem_del_circuits.mp he
      exact Finset.subset_erase.mpr ⟨hC e heC, hve⟩
    · exact (Finset.union_subset_union_left (Finset.erase_subset v W)).trans hWU
    · exact hdis.mono_left (Finset.erase_subset v W)
  | @contract W C U v hv _ ih =>
    obtain ⟨hC, hWU, hdis⟩ := ih
    refine ⟨fun e he ↦ ?_, ?_, ?_⟩
    · obtain ⟨⟨f, hfC, rfl⟩, _⟩ := mem_contract_circuits_iff.mp he
      exact Finset.erase_subset_erase v (hC f hfC)
    · have heq : W.erase v ∪ insert v U = W ∪ U := by
        ext x
        simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_insert]
        by_cases hxv : x = v <;> simp [hxv, hv]
      rw [heq]
      exact hWU
    · rw [Finset.disjoint_insert_right]
      exact ⟨Finset.notMem_erase v W, hdis.mono_left (Finset.erase_subset v W)⟩

/-- **Circuit lifting lemma**: if `(W, C)` is a minor of `(W₀, D)` with
contracted vertices `U`, then for any circuit `e ∈ C.circuits` there exists a circuit
`f ∈ D.circuits` with `e ⊆ f` and `f \ e ⊆ U`. -/
theorem IsMinorOn.exists_circuit_supset [DecidableEq V] {W₀ W U : Finset V} {D C : Clutter V}
    (hm : IsMinorOn W₀ D W C U) {e : Finset V} (he : e ∈ C.circuits) :
    ∃ f ∈ D.circuits, e ⊆ f ∧ f \ e ⊆ U := by
  induction hm generalizing e with
  | refl =>
    exact ⟨e, he, Subset.rfl, by simp⟩
  | @del W C U v hv _ ih =>
    obtain ⟨heC, _⟩ := mem_del_circuits.mp he
    exact ih heC
  | @contract W C U v hv _ ih =>
    obtain ⟨⟨e', he'C, rfl⟩, _⟩ := mem_contract_circuits_iff.mp he
    obtain ⟨f, hfD, he'f, hfe'U⟩ := ih he'C
    refine ⟨f, hfD, (Finset.erase_subset v e').trans he'f, fun x hx ↦ ?_⟩
    rw [Finset.mem_sdiff] at hx
    rw [Finset.mem_insert]
    by_cases hxv : x = v
    · exact Or.inl hxv
    · refine Or.inr (hfe'U (Finset.mem_sdiff.mpr ⟨hx.1, fun hxe' ↦ hx.2 ?_⟩))
      exact Finset.mem_erase.mpr ⟨hxv, hxe'⟩

/-- In any minor `(W, C)` of `(W₀, D)`, the surviving vertices `W` and contracted vertices `U`
are disjoint. -/
theorem IsMinorOn.disjoint [DecidableEq V] {W₀ W U : Finset V} {D C : Clutter V}
    (hm : IsMinorOn W₀ D W C U) : Disjoint W U := by
  induction hm with
  | refl => exact Finset.disjoint_empty_right W₀
  | @del W _ U v _ _ ih => exact ih.mono_left (Finset.erase_subset v W)
  | @contract W _ U v hv _ ih =>
    rw [Finset.disjoint_insert_right]
    exact ⟨Finset.notMem_erase v W, ih.mono_left (Finset.erase_subset v W)⟩

/-- **Circuit projection lemma**: if `(W, C)` is a minor of `(W₀, D)` with contracted vertices
`U`, and `g ∈ D.circuits` satisfies `g ⊆ W ∪ U`, then there exists a circuit `e ∈ C.circuits`
with `e ⊆ g \ U`. -/
theorem IsMinorOn.exists_circuit_subset_sdiff [DecidableEq V] {W₀ W U : Finset V} {D C : Clutter V}
    (hm : IsMinorOn W₀ D W C U) {g : Finset V} (hg : g ∈ D.circuits) (hgWU : g ⊆ W ∪ U) :
    ∃ e ∈ C.circuits, e ⊆ g \ U := by
  induction hm generalizing g with
  | refl =>
    refine ⟨g, hg, ?_⟩
    rw [Finset.sdiff_empty]
  | @del W C U v hv hm' ih =>
    have hvU : v ∉ U := Finset.disjoint_left.mp hm'.disjoint hv
    have hgv : v ∉ g := fun hvg ↦ by
      have hvWU := hgWU hvg
      rw [Finset.mem_union] at hvWU
      rcases hvWU with hvW | hvU'
      · exact Finset.notMem_erase v W hvW
      · exact hvU hvU'
    have hgWU' : g ⊆ W ∪ U := hgWU.trans (Finset.union_subset_union_left (Finset.erase_subset v W))
    obtain ⟨e, heC, hesub⟩ := ih hg hgWU'
    refine ⟨e, mem_del_circuits.mpr ⟨heC, fun hve ↦ hgv (Finset.mem_sdiff.mp (hesub hve)).1⟩, hesub⟩
  | @contract W C U v hv hm' ih =>
    have heq : W.erase v ∪ insert v U = W ∪ U := by
      ext x
      simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_insert]
      by_cases hxv : x = v <;> simp [hxv, hv]
    obtain ⟨e', he'C, he'sub⟩ := ih hg (heq ▸ hgWU)
    obtain ⟨e, heC, hesub⟩ := exists_subset_erase_of_mem_circuits (v := v) he'C
    refine ⟨e, heC, hesub.trans ?_⟩
    have hsub : e'.erase v ⊆ (g \ U).erase v := Finset.erase_subset_erase v he'sub
    have hsdiff : (g \ U).erase v = g \ insert v U := by
      ext x
      simp only [Finset.mem_erase, Finset.mem_sdiff, Finset.mem_insert]
      tauto
    rwa [hsdiff] at hsub

/-- A vertex `v` is **simplicial** in a clutter `C` if for every two
distinct circuits `e₁, e₂ ∈ C.circuits` containing `v`, there exists a circuit `e₃ ∈ C.circuits`
with `e₃ ⊆ (e₁ ∪ e₂) \ {v}`. -/
def IsSimplicialVertex [DecidableEq V] (C : Clutter V) (v : V) : Prop :=
  ∀ ⦃e₁ e₂ : Finset V⦄, e₁ ∈ C.circuits → e₂ ∈ C.circuits → e₁ ≠ e₂ →
    v ∈ e₁ → v ∈ e₂ → ∃ e₃ ∈ C.circuits, e₃ ⊆ (e₁ ∪ e₂).erase v

/-- Definitional characterization of `C.IsSimplicialVertex v`. -/
theorem isSimplicialVertex_def [DecidableEq V] (C : Clutter V) (v : V) :
    C.IsSimplicialVertex v ↔
      ∀ ⦃e₁ e₂ : Finset V⦄, e₁ ∈ C.circuits → e₂ ∈ C.circuits → e₁ ≠ e₂ →
        v ∈ e₁ → v ∈ e₂ → ∃ e₃ ∈ C.circuits, e₃ ⊆ (e₁ ∪ e₂).erase v := Iff.rfl

/-- A clutter `C` on vertex set `W` is **chordal** if every nonempty minor
`(W', C')` of `(W, C)` admits a simplicial vertex `v ∈ W'`. -/
def IsChordalOn [DecidableEq V] (W : Finset V) (C : Clutter V) : Prop :=
  ∀ ⦃W' U : Finset V⦄ ⦃C' : Clutter V⦄,
    IsMinorOn W C W' C' U → W'.Nonempty → ∃ v ∈ W', C'.IsSimplicialVertex v

/-- A clutter `C` on a finite vertex type `V` is **chordal** if every
nonempty minor of `(Finset.univ, C)` admits a simplicial vertex. -/
def IsChordal [Fintype V] [DecidableEq V] (C : Clutter V) : Prop :=
  C.IsChordalOn Finset.univ

/-- Definitional characterization of `C.IsChordal`. -/
theorem isChordal_def [Fintype V] [DecidableEq V] (C : Clutter V) :
    C.IsChordal ↔ C.IsChordalOn Finset.univ := Iff.rfl

end Clutter

end DeletionContractionMinors

end Papers.arxiv_2606_28610
