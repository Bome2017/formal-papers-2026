module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alain Bretto, Alain Faisant,
   "Characteristic adjacency matrix associated with a hypergraph", arXiv:2608.18747,
   https://arxiv.org/abs/2608.18747. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_18747.Defs

/-!
# Hypergraph Isomorphism Characterization via Characteristic Endomorphisms and Mixed Graphs

This module formalizes hypergraph isomorphisms, their induced flag bijections and complex flag-space
linear equivalences, basis-bijective intertwiners of characteristic endomorphisms $\mathfrak{A}_H$,
the isomorphism bridge to associated mixed graphs $G_H$, and the edge-order sensitivity analysis
from Alain Bretto and Alain Faisant, *Characteristic adjacency matrix associated with a hypergraph*
(`arXiv:2608.18747`), under standard Lean axioms.

## Main declarations

- **Hypergraph isomorphisms, flag equivalences, and order compatibility**:
  `HypergraphIso`, `HypergraphIso.refl`, `HypergraphIso.symm`, `HypergraphIso.trans`,
  `HypergraphIso.image_vertEquiv_inc`, `HypergraphIso.flagEquiv`,
  `HypergraphIso.flagLinearEquiv`, `HypergraphIso.IsStarOrderPreserving`,
  `HypergraphIso.IsEdgeOrderPreserving`,
  `HypergraphIso.IsEdgeOrderPreserving.isStarOrderPreserving`.
- **Basis-bijective intertwiners and associated mixed-graph isomorphisms**:
  `IsBasisIntertwiner`, `isBasisIntertwiner_iff_conj`,
  `exists_isBasisIntertwiner_iff_nonempty_mixedGraphIso`,
  `HypergraphIso.isBasisIntertwiner_flagLinearEquiv_iff`,
  `HypergraphIso.toMixedGraphIso`, `HypergraphIso.isBasisIntertwiner_of_isEdgeOrderPreserving`,
  `HypergraphIso.mixedGraphIso_of_isEdgeOrderPreserving`.
- **Sharp isomorphism characterizations (unconditional reconstruction, fixed edge order, and
  existential edge order)**:
  `hypergraphIsoOfMixedGraphIso`, `isStarOrderPreserving_hypergraphIsoOfMixedGraphIso`,
  `nonempty_hypergraphIso_of_mixedGraphIso`, `nonempty_hypergraphIso_of_isBasisIntertwiner`,
  `exists_isBasisIntertwiner_iff_exists_starOrderPreserving_iso`,
  `nonempty_mixedGraphIso_iff_exists_starOrderPreserving_iso`,
  `nonempty_hypergraphIso_iff_exists_linearOrder_isBasisIntertwiner`,
  `nonempty_hypergraphIso_iff_exists_linearOrder_mixedGraphIso`.
- **Four-cycle counterexample for arbitrary fixed edge orders**:
  `cycleFourHypergraph`, `isWellFormed_cycleFourHypergraph`, `isSimple_cycleFourHypergraph`,
  `isLinear_cycleFourHypergraph`, `isUniform_cycleFourHypergraph`,
  `isRegular_cycleFourHypergraph`, `swappedFinFourLinearOrder`,
  `trace_pow_eight_adjMatrix_cycleFour_std`, `trace_pow_eight_adjMatrix_cycleFour_swapped`,
  `trace_pow_eight_adjMatrix_cycleFour_ne`, `not_exists_unit_conj_cycleFour_adjMatrix_fin8`,
  `not_exists_isBasisIntertwiner_cycleFour_swapped`,
  `isEmpty_mixedGraphIso_cycleFour_swapped`, `cycleFour_fixed_order_counterexample`.

## Source correspondence

- `articleJLAAA2026.tex`:
  - Section 5.1 (lines 722–773, Equation `\label{isomHyper}`): `HypergraphIso`,
    `HypergraphIso.flagEquiv`, `HypergraphIso.flagLinearEquiv`, `IsBasisIntertwiner`,
    `isBasisIntertwiner_iff_conj`, `HypergraphIso.isBasisIntertwiner_flagLinearEquiv_iff`.
  - Section 5.1 Theorem 5.1 (`\label{characteristionHypergraph}`, lines 803–864):
    `hypergraphIsoOfMixedGraphIso`, `nonempty_hypergraphIso_of_isBasisIntertwiner`,
    `exists_isBasisIntertwiner_iff_exists_starOrderPreserving_iso`,
    `nonempty_hypergraphIso_iff_exists_linearOrder_isBasisIntertwiner`.
  - Section 6 Remark 7 and Corollary 6.2 (lines 1084–1100):
    `exists_isBasisIntertwiner_iff_nonempty_mixedGraphIso`,
    `nonempty_hypergraphIso_of_mixedGraphIso`,
    `nonempty_mixedGraphIso_iff_exists_starOrderPreserving_iso`,
    `nonempty_hypergraphIso_iff_exists_linearOrder_mixedGraphIso`.
-/

@[expose] public section

open scoped Finset Matrix

namespace Papers.arxiv_2608_18747

/-! ### 1. Hypergraph Isomorphisms, Flag Equivalences, Linear Extensions, and Order Compatibility -/

section HypergraphIso

variable {V E V' E' V'' E'' : Type*}

/-- An isomorphism between edge-indexed finite multi-hypergraphs `H` and `H'`, consisting of a
vertex bijection `H.verts ≃ H'.verts` and a hyperedge bijection `H.edges ≃ H'.edges` that preserve
and reflect vertex-hyperedge incidence. -/
@[ext]
structure HypergraphIso (H : MultiHypergraph V E) (H' : MultiHypergraph V' E') where
  /-- Bijection between the active vertex sets `H.verts` and `H'.verts`. -/
  vertEquiv : H.verts ≃ H'.verts
  /-- Bijection between the active hyperedge sets `H.edges` and `H'.edges`. -/
  edgeEquiv : H.edges ≃ H'.edges
  /-- Preservation and reflection of vertex-hyperedge incidence. -/
  mem_inc_iff' : ∀ (x : H.verts) (e : H.edges),
    (vertEquiv x : V') ∈ H'.inc (edgeEquiv e : E') ↔ (x : V) ∈ H.inc (e : E)

namespace HypergraphIso

variable {H : MultiHypergraph V E} {H' : MultiHypergraph V' E'} {H'' : MultiHypergraph V'' E''}

/-- Incidence preservation and reflection for `φ : HypergraphIso H H'`. -/
@[simp, grind =]
theorem mem_inc_iff (φ : HypergraphIso H H') (x : H.verts) (e : H.edges) :
    (φ.vertEquiv x : V') ∈ H'.inc (φ.edgeEquiv e : E') ↔ (x : V) ∈ H.inc (e : E) :=
  φ.mem_inc_iff' x e

/-- Identity isomorphism of a multi-hypergraph `H`. -/
def refl (H : MultiHypergraph V E) : HypergraphIso H H where
  vertEquiv := Equiv.refl H.verts
  edgeEquiv := Equiv.refl H.edges
  mem_inc_iff' _ _ := Iff.rfl

@[simp]
theorem refl_vertEquiv (H : MultiHypergraph V E) :
    (refl H).vertEquiv = Equiv.refl H.verts := rfl

@[simp]
theorem refl_edgeEquiv (H : MultiHypergraph V E) :
    (refl H).edgeEquiv = Equiv.refl H.edges := rfl

/-- Inverse isomorphism of `φ : HypergraphIso H H'`. -/
def symm (φ : HypergraphIso H H') : HypergraphIso H' H where
  vertEquiv := φ.vertEquiv.symm
  edgeEquiv := φ.edgeEquiv.symm
  mem_inc_iff' x' e' := by
    simpa using (φ.mem_inc_iff (φ.vertEquiv.symm x') (φ.edgeEquiv.symm e')).symm

@[simp]
theorem symm_vertEquiv (φ : HypergraphIso H H') :
    φ.symm.vertEquiv = φ.vertEquiv.symm := rfl

@[simp]
theorem symm_edgeEquiv (φ : HypergraphIso H H') :
    φ.symm.edgeEquiv = φ.edgeEquiv.symm := rfl

@[simp]
theorem symm_symm (φ : HypergraphIso H H') : φ.symm.symm = φ := rfl

/-- Composition of hypergraph isomorphisms `φ : HypergraphIso H H'` and
`ψ : HypergraphIso H' H''`. -/
def trans (φ : HypergraphIso H H') (ψ : HypergraphIso H' H'') : HypergraphIso H H'' where
  vertEquiv := φ.vertEquiv.trans ψ.vertEquiv
  edgeEquiv := φ.edgeEquiv.trans ψ.edgeEquiv
  mem_inc_iff' x e := (ψ.mem_inc_iff (φ.vertEquiv x) (φ.edgeEquiv e)).trans (φ.mem_inc_iff x e)

@[simp]
theorem trans_vertEquiv (φ : HypergraphIso H H') (ψ : HypergraphIso H' H'') :
    (φ.trans ψ).vertEquiv = φ.vertEquiv.trans ψ.vertEquiv := rfl

@[simp]
theorem trans_edgeEquiv (φ : HypergraphIso H H') (ψ : HypergraphIso H' H'') :
    (φ.trans ψ).edgeEquiv = φ.edgeEquiv.trans ψ.edgeEquiv := rfl

@[simp]
theorem refl_trans (φ : HypergraphIso H H') : (refl H).trans φ = φ := rfl

@[simp]
theorem trans_refl (φ : HypergraphIso H H') : φ.trans (refl H') = φ := rfl

/-- Associativity of hypergraph isomorphism composition. -/
theorem trans_assoc {V''' E''' : Type*} {H''' : MultiHypergraph V''' E'''}
    (φ : HypergraphIso H H') (ψ : HypergraphIso H' H'') (χ : HypergraphIso H'' H''') :
    (φ.trans ψ).trans χ = φ.trans (ψ.trans χ) := rfl

@[simp]
theorem symm_trans_self (φ : HypergraphIso H H') : φ.symm.trans φ = refl H' := by
  ext <;> simp

@[simp]
theorem self_trans_symm (φ : HypergraphIso H H') : φ.trans φ.symm = refl H := by
  ext <;> simp

/-- Set-level incidence identity $f(\varepsilon(e)) = \varepsilon'(f(e))$ for a hypergraph
isomorphism `φ`. -/
theorem image_vertEquiv_inc (φ : HypergraphIso H H') (e : H.edges) :
    (fun x : H.verts ↦ (φ.vertEquiv x : V')) '' {x : H.verts | (x : V) ∈ H.inc (e : E)} =
      (H'.inc (φ.edgeEquiv e : E') : Set V') := by
  ext y'
  refine ⟨?_, fun hy' ↦ ?_⟩
  · rintro ⟨x, hx, rfl⟩
    exact (φ.mem_inc_iff x e).mpr hx
  · have hy'_vert : y' ∈ H'.verts := H'.inc_subset_verts (φ.edgeEquiv e).2 hy'
    refine ⟨φ.vertEquiv.symm ⟨y', hy'_vert⟩, ?_, by simp⟩
    exact (φ.mem_inc_iff (φ.vertEquiv.symm ⟨y', hy'_vert⟩) e).mp (by simpa using hy')

/-- Isomorphic hypergraphs have equal numbers of vertices. -/
theorem card_verts_eq (φ : HypergraphIso H H') : #H.verts = #H'.verts := by
  simpa using Fintype.card_congr φ.vertEquiv

/-- Isomorphic hypergraphs have equal numbers of hyperedges. -/
theorem card_edges_eq (φ : HypergraphIso H H') : #H.edges = #H'.edges := by
  simpa using Fintype.card_congr φ.edgeEquiv

/-- A hypergraph isomorphism preserves hyperedge cardinalities. -/
theorem card_inc_eq (φ : HypergraphIso H H') (e : H.edges) :
    #(H.inc (e : E)) = #(H'.inc (φ.edgeEquiv e : E')) := by
  have hev : H.inc (e : E) ≃ H'.inc (φ.edgeEquiv e : E') :=
    { toFun := fun x ↦ ⟨φ.vertEquiv ⟨x.1, H.inc_subset_verts e.2 x.2⟩,
        (φ.mem_inc_iff ⟨x.1, H.inc_subset_verts e.2 x.2⟩ e).mpr x.2⟩
      invFun := fun y ↦ ⟨φ.vertEquiv.symm ⟨y.1, H'.inc_subset_verts (φ.edgeEquiv e).2 y.2⟩,
        (φ.mem_inc_iff (φ.vertEquiv.symm ⟨y.1, H'.inc_subset_verts (φ.edgeEquiv e).2 y.2⟩) e).mp
          (by simp)⟩
      left_inv := fun x ↦ by ext; simp
      right_inv := fun y ↦ by ext; simp }
  simpa using Fintype.card_congr hev

/-- A hypergraph isomorphism preserves vertex degrees. -/
theorem degree_eq (φ : HypergraphIso H H') (x : H.verts) :
    H.degree (x : V) = H'.degree (φ.vertEquiv x : V') := by
  rw [MultiHypergraph.degree_def, MultiHypergraph.degree_def]
  have hev : H.incEdges (x : V) ≃ H'.incEdges (φ.vertEquiv x : V') :=
    { toFun := fun e ↦
        let he := MultiHypergraph.mem_incEdges_iff.mp e.2
        ⟨φ.edgeEquiv ⟨e.1, he.1⟩, MultiHypergraph.mem_incEdges_iff.mpr
          ⟨(φ.edgeEquiv ⟨e.1, he.1⟩).2, (φ.mem_inc_iff x ⟨e.1, he.1⟩).mpr he.2⟩⟩
      invFun := fun e' ↦
        let he' := MultiHypergraph.mem_incEdges_iff.mp e'.2
        ⟨φ.edgeEquiv.symm ⟨e'.1, he'.1⟩, MultiHypergraph.mem_incEdges_iff.mpr
          ⟨(φ.edgeEquiv.symm ⟨e'.1, he'.1⟩).2,
           (φ.mem_inc_iff x (φ.edgeEquiv.symm ⟨e'.1, he'.1⟩)).mp (by simpa using he'.2)⟩⟩
      left_inv := fun e ↦ by ext; simp
      right_inv := fun e' ↦ by ext; simp }
  simpa using Fintype.card_congr hev

private lemma isWellFormed_of_iso (φ : HypergraphIso H H') (hH : IsWellFormed H) :
    IsWellFormed H' := by
  rw [isWellFormed_iff] at hH ⊢
  refine ⟨fun x' hx' ↦ ?_, fun e' he' ↦ ?_⟩
  · let x := φ.vertEquiv.symm ⟨x', hx'⟩
    have hdeg : H.degree (x : V) = H'.degree x' := by
      simpa [x] using φ.degree_eq x
    exact hdeg ▸ hH.1 x.1 x.2
  · let e := φ.edgeEquiv.symm ⟨e', he'⟩
    have hcard : #(H.inc (e : E)) = #(H'.inc e') := by
      simpa [e] using φ.card_inc_eq e
    exact Finset.card_pos.mp (hcard ▸ (hH.2 e.1 e.2).card_pos)

/-- Well-formedness is invariant under hypergraph isomorphism. -/
theorem isWellFormed_iff_of_iso (φ : HypergraphIso H H') : IsWellFormed H ↔ IsWellFormed H' :=
  ⟨isWellFormed_of_iso φ, isWellFormed_of_iso φ.symm⟩

/-- Induced flag bijection $\tilde{f} : VE \simeq V'E'$ sending `(x, e)` to
`(φ.vertEquiv x, φ.edgeEquiv e)`. -/
def flagEquiv (φ : HypergraphIso H H') : H.flags ≃ H'.flags where
  toFun p :=
    let hp := MultiHypergraph.mem_flags_iff_mem_verts_and_edges.mp p.2
    ⟨(φ.vertEquiv ⟨p.1.1, hp.1⟩, φ.edgeEquiv ⟨p.1.2, hp.2.1⟩),
      MultiHypergraph.mem_flags_iff.mpr
        ⟨(φ.edgeEquiv ⟨p.1.2, hp.2.1⟩).2,
         (φ.mem_inc_iff ⟨p.1.1, hp.1⟩ ⟨p.1.2, hp.2.1⟩).mpr hp.2.2⟩⟩
  invFun p' :=
    let hp' := MultiHypergraph.mem_flags_iff_mem_verts_and_edges.mp p'.2
    ⟨(φ.vertEquiv.symm ⟨p'.1.1, hp'.1⟩, φ.edgeEquiv.symm ⟨p'.1.2, hp'.2.1⟩),
      MultiHypergraph.mem_flags_iff.mpr
        ⟨(φ.edgeEquiv.symm ⟨p'.1.2, hp'.2.1⟩).2,
         (φ.symm.mem_inc_iff ⟨p'.1.1, hp'.1⟩ ⟨p'.1.2, hp'.2.1⟩).mpr hp'.2.2⟩⟩
  left_inv p := by ext <;> simp
  right_inv p' := by ext <;> simp

@[simp]
theorem flagEquiv_fst (φ : HypergraphIso H H') (p : H.flags) :
    (φ.flagEquiv p).1.1 =
      (φ.vertEquiv ⟨p.1.1, (MultiHypergraph.mem_flags_iff_mem_verts_and_edges.mp p.2).1⟩ : V') :=
  rfl

@[simp]
theorem flagEquiv_snd (φ : HypergraphIso H H') (p : H.flags) :
    (φ.flagEquiv p).1.2 =
      (φ.edgeEquiv ⟨p.1.2, (MultiHypergraph.mem_flags_iff_mem_verts_and_edges.mp p.2).2.1⟩ : E') :=
  rfl

@[simp]
theorem flagEquiv_refl (H : MultiHypergraph V E) : (refl H).flagEquiv = Equiv.refl H.flags := by
  ext <;> rfl

@[simp]
theorem flagEquiv_symm (φ : HypergraphIso H H') : φ.symm.flagEquiv = φ.flagEquiv.symm := rfl

@[simp]
theorem flagEquiv_trans (φ : HypergraphIso H H') (ψ : HypergraphIso H' H'') :
    (φ.trans ψ).flagEquiv = φ.flagEquiv.trans ψ.flagEquiv := by
  ext <;> rfl

/-- Isomorphic hypergraphs have equal numbers of flags. -/
theorem card_flags_eq (φ : HypergraphIso H H') : #H.flags = #H'.flags := by
  simpa using Fintype.card_congr φ.flagEquiv

/-- Complex linear isomorphism $\tilde{f} : \langle VE \rangle \simeq_{\mathbb{C}}
\langle V'E' \rangle$ extending `φ.flagEquiv` linearly on the orthonormal flag basis. -/
noncomputable def flagLinearEquiv (φ : HypergraphIso H H') :
    EuclideanSpace ℂ H.flags ≃ₗ[ℂ] EuclideanSpace ℂ H'.flags :=
  ((flagBasis H).equiv (flagBasis H') φ.flagEquiv).toLinearEquiv

/-- Definitional unfolding of `HypergraphIso.flagLinearEquiv`. -/
lemma flagLinearEquiv_def (φ : HypergraphIso H H') :
    φ.flagLinearEquiv = ((flagBasis H).equiv (flagBasis H') φ.flagEquiv).toLinearEquiv := rfl

@[simp, grind =]
theorem flagLinearEquiv_flagBasis (φ : HypergraphIso H H') (p : H.flags) :
    φ.flagLinearEquiv (flagBasis H p) = flagBasis H' (φ.flagEquiv p) :=
  (flagBasis H).equiv_apply_basis (flagBasis H') φ.flagEquiv p

@[simp]
theorem flagLinearEquiv_apply (φ : HypergraphIso H H') (ξ : EuclideanSpace ℂ H.flags)
    (q : H'.flags) : φ.flagLinearEquiv ξ q = ξ (φ.flagEquiv.symm q) := rfl

@[simp]
theorem flagLinearEquiv_symm (φ : HypergraphIso H H') :
    φ.flagLinearEquiv.symm = φ.symm.flagLinearEquiv := by
  ext ξ p
  calc (φ.flagLinearEquiv.symm ξ) p
      = φ.flagLinearEquiv (φ.flagLinearEquiv.symm ξ) (φ.flagEquiv p) := by
        rw [flagLinearEquiv_apply, Equiv.symm_apply_apply]
    _ = ξ (φ.flagEquiv p) := by rw [LinearEquiv.apply_symm_apply]
    _ = φ.symm.flagLinearEquiv ξ p := rfl

@[simp]
theorem flagLinearEquiv_refl (H : MultiHypergraph V E) :
    (refl H).flagLinearEquiv = LinearEquiv.refl ℂ (EuclideanSpace ℂ H.flags) := by
  ext ξ p; rfl

@[simp]
theorem flagLinearEquiv_trans (φ : HypergraphIso H H') (ψ : HypergraphIso H' H'') :
    (φ.trans ψ).flagLinearEquiv = φ.flagLinearEquiv.trans ψ.flagLinearEquiv := by
  ext ξ r; rfl

/-- A hypergraph isomorphism is *star-order-preserving* if at every active vertex `x`, the hyperedge
bijection `φ.edgeEquiv` preserves and reflects the edge order on hyperedges incident to `x`. -/
def IsStarOrderPreserving [LinearOrder E] [LinearOrder E'] (φ : HypergraphIso H H') : Prop :=
  ∀ (x : H.verts) (e₁ e₂ : H.edges),
    (x : V) ∈ H.inc (e₁ : E) → (x : V) ∈ H.inc (e₂ : E) →
      ((φ.edgeEquiv e₁ : E') < (φ.edgeEquiv e₂ : E') ↔ (e₁ : E) < (e₂ : E))

/-- Definitional unfolding of `HypergraphIso.IsStarOrderPreserving`. -/
lemma isStarOrderPreserving_def [LinearOrder E] [LinearOrder E'] (φ : HypergraphIso H H') :
    φ.IsStarOrderPreserving = ∀ (x : H.verts) (e₁ e₂ : H.edges),
      (x : V) ∈ H.inc (e₁ : E) → (x : V) ∈ H.inc (e₂ : E) →
        ((φ.edgeEquiv e₁ : E') < (φ.edgeEquiv e₂ : E') ↔ (e₁ : E) < (e₂ : E)) := rfl

/-- A hypergraph isomorphism is *edge-order-preserving* if `φ.edgeEquiv` globally preserves and
reflects the linear order on active hyperedges. -/
def IsEdgeOrderPreserving [LinearOrder E] [LinearOrder E'] (φ : HypergraphIso H H') : Prop :=
  ∀ (e₁ e₂ : H.edges), (φ.edgeEquiv e₁ : E') < (φ.edgeEquiv e₂ : E') ↔ (e₁ : E) < (e₂ : E)

/-- Definitional unfolding of `HypergraphIso.IsEdgeOrderPreserving`. -/
lemma isEdgeOrderPreserving_def [LinearOrder E] [LinearOrder E'] (φ : HypergraphIso H H') :
    φ.IsEdgeOrderPreserving = ∀ (e₁ e₂ : H.edges),
      (φ.edgeEquiv e₁ : E') < (φ.edgeEquiv e₂ : E') ↔ (e₁ : E) < (e₂ : E) := rfl

/-- Every edge-order-preserving hypergraph isomorphism is star-order-preserving. -/
theorem IsEdgeOrderPreserving.isStarOrderPreserving [LinearOrder E] [LinearOrder E']
    {φ : HypergraphIso H H'} (hφ : φ.IsEdgeOrderPreserving) : φ.IsStarOrderPreserving :=
  fun _ e₁ e₂ _ _ ↦ hφ e₁ e₂

/-- The identity isomorphism is edge-order-preserving. -/
theorem isEdgeOrderPreserving_refl [LinearOrder E] (H : MultiHypergraph V E) :
    (refl H).IsEdgeOrderPreserving := fun _ _ ↦ Iff.rfl

/-- The identity isomorphism is star-order-preserving. -/
theorem isStarOrderPreserving_refl [LinearOrder E] (H : MultiHypergraph V E) :
    (refl H).IsStarOrderPreserving := (isEdgeOrderPreserving_refl H).isStarOrderPreserving

/-- Symmetry preserves `IsStarOrderPreserving`. -/
theorem IsStarOrderPreserving.symm [LinearOrder E] [LinearOrder E'] {φ : HypergraphIso H H'}
    (hφ : φ.IsStarOrderPreserving) : φ.symm.IsStarOrderPreserving := by
  intro x' e₁' e₂' hx₁' hx₂'
  have hx₁ : (φ.vertEquiv.symm x' : V) ∈ H.inc (φ.edgeEquiv.symm e₁' : E) :=
    (φ.symm.mem_inc_iff x' e₁').mpr hx₁'
  have hx₂ : (φ.vertEquiv.symm x' : V) ∈ H.inc (φ.edgeEquiv.symm e₂' : E) :=
    (φ.symm.mem_inc_iff x' e₂').mpr hx₂'
  simpa using (hφ (φ.vertEquiv.symm x') (φ.edgeEquiv.symm e₁') (φ.edgeEquiv.symm e₂') hx₁ hx₂).symm

/-- Composition preserves `IsStarOrderPreserving`. -/
theorem IsStarOrderPreserving.trans [LinearOrder E] [LinearOrder E'] [LinearOrder E'']
    {φ : HypergraphIso H H'} {ψ : HypergraphIso H' H''}
    (hφ : φ.IsStarOrderPreserving) (hψ : ψ.IsStarOrderPreserving) :
    (φ.trans ψ).IsStarOrderPreserving := fun x e₁ e₂ hx₁ hx₂ ↦
  (hψ (φ.vertEquiv x) (φ.edgeEquiv e₁) (φ.edgeEquiv e₂)
    ((φ.mem_inc_iff x e₁).mpr hx₁) ((φ.mem_inc_iff x e₂).mpr hx₂)).trans (hφ x e₁ e₂ hx₁ hx₂)

end HypergraphIso

end HypergraphIso

/-! ### 2. Basis-Bijective Intertwiners and Mixed-Graph Isomorphisms -/

section IntertwinerAndMixedGraph

variable {V E V' E' : Type*}

/-- A complex linear isomorphism `f : EuclideanSpace ℂ H.flags ≃ₗ[ℂ] EuclideanSpace ℂ H'.flags` is
a *basis-bijective intertwiner* from `H` to `H'` if `f` maps the orthonormal flag basis of `H`
bijectively onto the orthonormal flag basis of `H'` and intertwines the characteristic endomorphisms
$\mathfrak{A}_{H'} \circ f = f \circ \mathfrak{A}_H$. -/
def IsBasisIntertwiner (H : MultiHypergraph V E) (H' : MultiHypergraph V' E')
    [LinearOrder E] [LinearOrder E']
    (f : EuclideanSpace ℂ H.flags ≃ₗ[ℂ] EuclideanSpace ℂ H'.flags) : Prop :=
  Set.BijOn f (Set.range (flagBasis H)) (Set.range (flagBasis H')) ∧
    adjEndo H' ∘ₗ f.toLinearMap = f.toLinearMap ∘ₗ adjEndo H

/-- Definitional unfolding of `IsBasisIntertwiner`. -/
lemma isBasisIntertwiner_def (H : MultiHypergraph V E) (H' : MultiHypergraph V' E')
    [LinearOrder E] [LinearOrder E']
    (f : EuclideanSpace ℂ H.flags ≃ₗ[ℂ] EuclideanSpace ℂ H'.flags) :
    IsBasisIntertwiner H H' f =
      (Set.BijOn f (Set.range (flagBasis H)) (Set.range (flagBasis H')) ∧
        adjEndo H' ∘ₗ f.toLinearMap = f.toLinearMap ∘ₗ adjEndo H) := rfl

/-- Equivalent conjugation characterization $\mathfrak{A}_{H'} = f \circ \mathfrak{A}_H \circ
f^{-1}$ of `IsBasisIntertwiner`. -/
theorem isBasisIntertwiner_iff_conj (H : MultiHypergraph V E) (H' : MultiHypergraph V' E')
    [LinearOrder E] [LinearOrder E']
    (f : EuclideanSpace ℂ H.flags ≃ₗ[ℂ] EuclideanSpace ℂ H'.flags) :
    IsBasisIntertwiner H H' f ↔
      Set.BijOn f (Set.range (flagBasis H)) (Set.range (flagBasis H')) ∧
        (f.toLinearMap ∘ₗ adjEndo H) ∘ₗ f.symm.toLinearMap = adjEndo H' := by
  rw [isBasisIntertwiner_def]
  refine and_congr_right' ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · ext ξ q
    have h' := LinearMap.congr_fun h (f.symm ξ)
    simpa using (congrArg (fun v : EuclideanSpace ℂ H'.flags ↦ v q) h').symm
  · ext ξ q
    have h' := LinearMap.congr_fun h (f ξ)
    simpa using (congrArg (fun v : EuclideanSpace ℂ H'.flags ↦ v q) h').symm

private lemma flagBasis_injective (H : MultiHypergraph V E) :
    Function.Injective (flagBasis H) :=
  (flagBasis H).toBasis.injective

private lemma flagBasis_eval_eq_ite [DecidableEq V] [DecidableEq E]
    (H : MultiHypergraph V E) (p r : H.flags) :
    flagBasis H p r = if r = p then 1 else 0 := by
  rw [flagBasis_def, EuclideanSpace.basisFun_apply, PiLp.single_apply]

private lemma adjEndo_flagBasis_apply (H : MultiHypergraph V E) [LinearOrder E]
    (p r : H.flags) : adjEndo H (flagBasis H p) r = adjMatrix H r p := by
  classical
  rw [adjEndo_apply]
  simp_rw [flagBasis_eval_eq_ite]
  simp

private lemma adjEndo_flagBasis_eq_sum (H : MultiHypergraph V E) [LinearOrder E] (p : H.flags) :
    adjEndo H (flagBasis H p) = ∑ r : H.flags, adjMatrix H r p • flagBasis H r := by
  classical
  ext r
  rw [adjEndo_flagBasis_apply]
  have hr : (∑ x : H.flags, adjMatrix H x p • flagBasis H x) r =
      ∑ x : H.flags, adjMatrix H x p * flagBasis H x r := by
    change (WithLp.linearEquiv 2 ℂ (H.flags → ℂ) (∑ x : H.flags, adjMatrix H x p • flagBasis H x))
      r = _
    rw [map_sum, Finset.sum_apply]
    rfl
  rw [hr]
  simp_rw [flagBasis_eval_eq_ite]
  simp

private lemma bijOn_flagBasis_iff {H : MultiHypergraph V E} {H' : MultiHypergraph V' E'}
    (f : EuclideanSpace ℂ H.flags ≃ₗ[ℂ] EuclideanSpace ℂ H'.flags) :
    Set.BijOn f (Set.range (flagBasis H)) (Set.range (flagBasis H')) ↔
      ∃ σ : H.flags ≃ H'.flags, ∀ p : H.flags, f (flagBasis H p) = flagBasis H' (σ p) := by
  refine ⟨fun hbij ↦ ?_, ?_⟩
  · let e₁ : H.flags ≃ Set.range (flagBasis H) := Equiv.ofInjective _ (flagBasis_injective H)
    let e₂ : H'.flags ≃ Set.range (flagBasis H') := Equiv.ofInjective _ (flagBasis_injective H')
    let eb : Set.range (flagBasis H) ≃ Set.range (flagBasis H') := hbij.equiv
    refine ⟨e₁.trans (eb.trans e₂.symm), fun p ↦ ?_⟩
    have he₂ : (e₂ (e₂.symm (eb (e₁ p))) : EuclideanSpace ℂ H'.flags) =
        (eb (e₁ p) : EuclideanSpace ℂ H'.flags) :=
      congrArg Subtype.val (e₂.apply_symm_apply (eb (e₁ p)))
    exact he₂.symm
  · rintro ⟨σ, hσ⟩
    refine ⟨?_, ?_, ?_⟩
    · rintro _ ⟨p, rfl⟩; exact ⟨σ p, (hσ p).symm⟩
    · rintro _ ⟨p₁, rfl⟩ _ ⟨p₂, rfl⟩ heq
      rw [hσ p₁, hσ p₂] at heq
      rw [σ.injective (flagBasis_injective H' heq)]
    · rintro _ ⟨q, rfl⟩
      exact ⟨flagBasis H (σ.symm q), ⟨σ.symm q, rfl⟩, by rw [hσ, σ.apply_symm_apply]⟩

private lemma intertwine_on_basis_iff_adjMatrix_eq {H : MultiHypergraph V E}
    {H' : MultiHypergraph V' E'} [LinearOrder E] [LinearOrder E']
    {f : EuclideanSpace ℂ H.flags ≃ₗ[ℂ] EuclideanSpace ℂ H'.flags}
    {σ : H.flags ≃ H'.flags} (hσ : ∀ p : H.flags, f (flagBasis H p) = flagBasis H' (σ p)) :
    adjEndo H' ∘ₗ f.toLinearMap = f.toLinearMap ∘ₗ adjEndo H ↔
      ∀ p q : H.flags, adjMatrix H' (σ p) (σ q) = adjMatrix H p q := by
  refine ⟨fun hint p q ↦ ?_, fun hmat ↦ ?_⟩
  · have hq := LinearMap.congr_fun hint (flagBasis H q)
    change adjEndo H' (f (flagBasis H q)) = f (adjEndo H (flagBasis H q)) at hq
    rw [hσ q, adjEndo_flagBasis_eq_sum H q, map_sum] at hq
    simp_rw [map_smul, hσ] at hq
    have hcoord : adjEndo H' (flagBasis H' (σ q)) (σ p) =
        (∑ r : H.flags, adjMatrix H r q • flagBasis H' (σ r)) (σ p) :=
      congrArg (fun v : EuclideanSpace ℂ H'.flags ↦ v (σ p)) hq
    rw [adjEndo_flagBasis_apply] at hcoord
    classical
    have hrhs : (∑ r : H.flags, adjMatrix H r q • flagBasis H' (σ r)) (σ p) = adjMatrix H p q := by
      have hsum : (∑ r : H.flags, adjMatrix H r q • flagBasis H' (σ r)) (σ p) =
          ∑ r : H.flags, adjMatrix H r q * flagBasis H' (σ r) (σ p) := by
        change (WithLp.linearEquiv 2 ℂ (H'.flags → ℂ)
          (∑ r : H.flags, adjMatrix H r q • flagBasis H' (σ r))) (σ p) = _
        rw [map_sum, Finset.sum_apply]
        rfl
      rw [hsum]
      simp_rw [flagBasis_eval_eq_ite, σ.injective.eq_iff]
      simp
    exact hcoord.trans hrhs
  · apply (flagBasis H).toBasis.ext
    intro q
    rw [OrthonormalBasis.coe_toBasis]
    change adjEndo H' (f (flagBasis H q)) = f (adjEndo H (flagBasis H q))
    rw [hσ q, adjEndo_flagBasis_eq_sum H' (σ q), adjEndo_flagBasis_eq_sum H q, map_sum]
    simp_rw [map_smul, hσ]
    rw [← σ.sum_comp]
    exact Finset.sum_congr rfl fun r _ ↦ by rw [hmat r q]

private lemma adjMatrix_eq_forall_iff_mixedGraph_iso {H : MultiHypergraph V E}
    {H' : MultiHypergraph V' E'} [LinearOrder E] [LinearOrder E'] (σ : H.flags ≃ H'.flags) :
    (∀ p q : H.flags, adjMatrix H' (σ p) (σ q) = adjMatrix H p q) ↔
      (∀ p q : H.flags,
        ((associatedMixedGraph H').digon.Adj (σ p) (σ q) ↔
          (associatedMixedGraph H).digon.Adj p q) ∧
        ((associatedMixedGraph H').arc (σ p) (σ q) ↔ (associatedMixedGraph H).arc p q)) := by
  refine ⟨fun hmat p q ↦ ?_, fun hrel p q ↦ ?_⟩
  · refine ⟨?_, ?_⟩
    · rw [associatedMixedGraph_digon_adj, associatedMixedGraph_digon_adj,
        ← adjMatrix_eq_one_iff, ← adjMatrix_eq_one_iff, hmat p q]
    · rw [associatedMixedGraph_arc, associatedMixedGraph_arc,
        ← adjMatrix_eq_I_iff, ← adjMatrix_eq_I_iff, hmat p q]
  · by_cases hd : (associatedMixedGraph H).digon.Adj p q
    · have hd' := (hrel p q).1.mpr hd
      rw [associatedMixedGraph_digon_adj] at hd hd'
      rw [adjMatrix_apply_same_edge hd'.1 hd'.2, adjMatrix_apply_same_edge hd.1 hd.2]
    · by_cases ha : (associatedMixedGraph H).arc p q
      · have ha' := (hrel p q).2.mpr ha
        rw [associatedMixedGraph_arc] at ha ha'
        rw [adjMatrix_apply_lt_edge ha'.1 ha'.2, adjMatrix_apply_lt_edge ha.1 ha.2]
      · by_cases har : (associatedMixedGraph H).arc q p
        · have har' := (hrel q p).2.mpr har
          rw [associatedMixedGraph_arc] at har har'
          rw [adjMatrix_apply_gt_edge har'.1.symm har'.2, adjMatrix_apply_gt_edge har.1.symm har.2]
        · have hnot : ¬ (associatedMixedGraph H).underlyingGraph.Adj p q := by
            rw [MixedGraph.underlyingGraph_adj]; push Not; exact ⟨hd, ha, har⟩
          have hnot' : ¬ (associatedMixedGraph H').underlyingGraph.Adj (σ p) (σ q) := by
            rw [MixedGraph.underlyingGraph_adj]; push Not
            exact ⟨mt (hrel p q).1.mp hd, mt (hrel p q).2.mp ha, mt (hrel q p).2.mp har⟩
          have hz : adjMatrix H p q = 0 := not_ne_iff.mp (mt adjMatrix_ne_zero_iff.mp hnot)
          have hz' : adjMatrix H' (σ p) (σ q) = 0 :=
            not_ne_iff.mp (mt adjMatrix_ne_zero_iff.mp hnot')
          rw [hz', hz]

/-- **Bridge between basis-bijective intertwiners and associated mixed-graph isomorphisms.** For any
finite multi-hypergraphs `H` and `H'` with linear orders on `E` and `E'`, there exists a
basis-bijective intertwiner between `adjEndo H` and `adjEndo H'` if and only if the associated mixed
graphs `associatedMixedGraph H` and `associatedMixedGraph H'` are isomorphic. -/
theorem exists_isBasisIntertwiner_iff_nonempty_mixedGraphIso
    (H : MultiHypergraph V E) (H' : MultiHypergraph V' E') [LinearOrder E] [LinearOrder E'] :
    (∃ f : EuclideanSpace ℂ H.flags ≃ₗ[ℂ] EuclideanSpace ℂ H'.flags,
      IsBasisIntertwiner H H' f) ↔
      Nonempty ((associatedMixedGraph H).Iso (associatedMixedGraph H')) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨f, hbij, hint⟩
    obtain ⟨σ, hσ⟩ := (bijOn_flagBasis_iff f).mp hbij
    have hmat := (intertwine_on_basis_iff_adjMatrix_eq hσ).mp hint
    have hrel := (adjMatrix_eq_forall_iff_mixedGraph_iso σ).mp hmat
    exact ⟨⟨σ, fun {p q} ↦ (hrel p q).1, fun {p q} ↦ (hrel p q).2⟩⟩
  · rintro ⟨ψ⟩
    let f : EuclideanSpace ℂ H.flags ≃ₗ[ℂ] EuclideanSpace ℂ H'.flags :=
      ((flagBasis H).equiv (flagBasis H') ψ.toEquiv).toLinearEquiv
    have hσ : ∀ p : H.flags, f (flagBasis H p) = flagBasis H' (ψ p) :=
      fun p ↦ (flagBasis H).equiv_apply_basis (flagBasis H') ψ.toEquiv p
    have hmat : ∀ p q : H.flags, adjMatrix H' (ψ p) (ψ q) = adjMatrix H p q :=
      (adjMatrix_eq_forall_iff_mixedGraph_iso ψ.toEquiv).mpr
        fun p q ↦ ⟨ψ.map_digon_iff, ψ.map_arc_iff⟩
    exact ⟨f, (bijOn_flagBasis_iff f).mpr ⟨ψ.toEquiv, hσ⟩,
      (intertwine_on_basis_iff_adjMatrix_eq hσ).mpr hmat⟩

/-- For a hypergraph isomorphism `φ : HypergraphIso H H'`, `φ.flagLinearEquiv` is a basis-bijective
intertwiner if and only if `φ` is star-order-preserving. -/
theorem HypergraphIso.isBasisIntertwiner_flagLinearEquiv_iff {H : MultiHypergraph V E}
    {H' : MultiHypergraph V' E'} [LinearOrder E] [LinearOrder E'] (φ : HypergraphIso H H') :
    IsBasisIntertwiner H H' φ.flagLinearEquiv ↔ φ.IsStarOrderPreserving := by
  have hbij : Set.BijOn φ.flagLinearEquiv (Set.range (flagBasis H)) (Set.range (flagBasis H')) :=
    (bijOn_flagBasis_iff φ.flagLinearEquiv).mpr ⟨φ.flagEquiv, φ.flagLinearEquiv_flagBasis⟩
  rw [isBasisIntertwiner_def, and_iff_right hbij,
    intertwine_on_basis_iff_adjMatrix_eq φ.flagLinearEquiv_flagBasis,
    adjMatrix_eq_forall_iff_mixedGraph_iso φ.flagEquiv]
  refine ⟨fun hrel x e₁ e₂ hx₁ hx₂ ↦ ?_, fun hstar p q ↦ ?_⟩
  · let p₁ : H.flags := ⟨(x.1, e₁.1), MultiHypergraph.mem_flags_iff.mpr ⟨e₁.2, hx₁⟩⟩
    let p₂ : H.flags := ⟨(x.1, e₂.1), MultiHypergraph.mem_flags_iff.mpr ⟨e₂.2, hx₂⟩⟩
    have harc := (hrel p₁ p₂).2
    rw [associatedMixedGraph_arc, associatedMixedGraph_arc] at harc
    simpa [p₁, p₂] using harc
  · have hp := MultiHypergraph.mem_flags_iff_mem_verts_and_edges.mp p.2
    have hq := MultiHypergraph.mem_flags_iff_mem_verts_and_edges.mp q.2
    have hv_iff : (φ.flagEquiv p).1.1 = (φ.flagEquiv q).1.1 ↔ p.1.1 = q.1.1 := by
      rw [φ.flagEquiv_fst, φ.flagEquiv_fst, Subtype.coe_inj, Equiv.apply_eq_iff_eq, Subtype.ext_iff]
    have he_iff : (φ.flagEquiv p).1.2 = (φ.flagEquiv q).1.2 ↔ p.1.2 = q.1.2 := by
      rw [φ.flagEquiv_snd, φ.flagEquiv_snd, Subtype.coe_inj, Equiv.apply_eq_iff_eq, Subtype.ext_iff]
    refine ⟨?_, ?_⟩
    · rw [associatedMixedGraph_digon_adj, associatedMixedGraph_digon_adj]
      exact and_congr hv_iff.not he_iff
    · rw [associatedMixedGraph_arc, associatedMixedGraph_arc]
      refine ⟨fun ⟨hv', hlt'⟩ ↦ ?_, fun ⟨hv, hlt⟩ ↦ ⟨hv_iff.mpr hv, ?_⟩⟩
      · have hv := hv_iff.mp hv'
        have hx₂ : p.1.1 ∈ H.inc q.1.2 := hv ▸ hq.2.2
        exact ⟨hv, (hstar ⟨p.1.1, hp.1⟩ ⟨p.1.2, hp.2.1⟩ ⟨q.1.2, hq.2.1⟩ hp.2.2 hx₂).mp hlt'⟩
      · have hx₂ : p.1.1 ∈ H.inc q.1.2 := hv ▸ hq.2.2
        exact (hstar ⟨p.1.1, hp.1⟩ ⟨p.1.2, hp.2.1⟩ ⟨q.1.2, hq.2.1⟩ hp.2.2 hx₂).mpr hlt

private lemma starOrderPreserving_digon_iff {H : MultiHypergraph V E} {H' : MultiHypergraph V' E'}
    [LinearOrder E] [LinearOrder E'] {φ : HypergraphIso H H'} (hφ : φ.IsStarOrderPreserving)
    {p q : H.flags} :
    (associatedMixedGraph H').digon.Adj (φ.flagEquiv p) (φ.flagEquiv q) ↔
      (associatedMixedGraph H).digon.Adj p q := by
  have hmat := (intertwine_on_basis_iff_adjMatrix_eq φ.flagLinearEquiv_flagBasis).mp
    ((φ.isBasisIntertwiner_flagLinearEquiv_iff.mpr hφ).2)
  exact (((adjMatrix_eq_forall_iff_mixedGraph_iso φ.flagEquiv).mp hmat) p q).1

private lemma starOrderPreserving_arc_iff {H : MultiHypergraph V E} {H' : MultiHypergraph V' E'}
    [LinearOrder E] [LinearOrder E'] {φ : HypergraphIso H H'} (hφ : φ.IsStarOrderPreserving)
    {p q : H.flags} :
    (associatedMixedGraph H').arc (φ.flagEquiv p) (φ.flagEquiv q) ↔
      (associatedMixedGraph H).arc p q := by
  have hmat := (intertwine_on_basis_iff_adjMatrix_eq φ.flagLinearEquiv_flagBasis).mp
    ((φ.isBasisIntertwiner_flagLinearEquiv_iff.mpr hφ).2)
  exact (((adjMatrix_eq_forall_iff_mixedGraph_iso φ.flagEquiv).mp hmat) p q).2

/-- Associated mixed-graph isomorphism induced by a star-order-preserving hypergraph isomorphism. -/
def HypergraphIso.toMixedGraphIso {H : MultiHypergraph V E} {H' : MultiHypergraph V' E'}
    [LinearOrder E] [LinearOrder E'] (φ : HypergraphIso H H') (hφ : φ.IsStarOrderPreserving) :
    (associatedMixedGraph H).Iso (associatedMixedGraph H') where
  toEquiv := φ.flagEquiv
  map_digon_iff' := by exact starOrderPreserving_digon_iff hφ
  map_arc_iff' := by exact starOrderPreserving_arc_iff hφ

@[simp]
theorem HypergraphIso.toMixedGraphIso_toEquiv {H : MultiHypergraph V E}
    {H' : MultiHypergraph V' E'} [LinearOrder E] [LinearOrder E']
    (φ : HypergraphIso H H') (hφ : φ.IsStarOrderPreserving) :
    (φ.toMixedGraphIso hφ).toEquiv = φ.flagEquiv := rfl

/-- Every edge-order-preserving hypergraph isomorphism induces a basis-bijective intertwiner
`φ.flagLinearEquiv` between characteristic endomorphisms. -/
theorem HypergraphIso.isBasisIntertwiner_of_isEdgeOrderPreserving {H : MultiHypergraph V E}
    {H' : MultiHypergraph V' E'} [LinearOrder E] [LinearOrder E']
    (φ : HypergraphIso H H') (hφ : φ.IsEdgeOrderPreserving) :
    IsBasisIntertwiner H H' φ.flagLinearEquiv :=
  φ.isBasisIntertwiner_flagLinearEquiv_iff.mpr hφ.isStarOrderPreserving

/-- Associated mixed-graph isomorphism induced by an edge-order-preserving hypergraph
isomorphism. -/
def HypergraphIso.mixedGraphIsoOfIsEdgeOrderPreserving {H : MultiHypergraph V E}
    {H' : MultiHypergraph V' E'} [LinearOrder E] [LinearOrder E']
    (φ : HypergraphIso H H') (hφ : φ.IsEdgeOrderPreserving) :
    (associatedMixedGraph H).Iso (associatedMixedGraph H') :=
  φ.toMixedGraphIso hφ.isStarOrderPreserving

/-- Every edge-order-preserving hypergraph isomorphism yields an isomorphism between the associated
mixed graphs. -/
theorem HypergraphIso.mixedGraphIso_of_isEdgeOrderPreserving {H : MultiHypergraph V E}
    {H' : MultiHypergraph V' E'} [LinearOrder E] [LinearOrder E']
    (φ : HypergraphIso H H') (hφ : φ.IsEdgeOrderPreserving) :
    Nonempty ((associatedMixedGraph H).Iso (associatedMixedGraph H')) :=
  ⟨φ.mixedGraphIsoOfIsEdgeOrderPreserving hφ⟩

end IntertwinerAndMixedGraph

/-! ### 3. Sharp Isomorphism Characterizations (Reconstruction, Fixed Order, Existential Order) -/

section Characterizations

variable {V E V' E' : Type*}

private lemma mixedGraphIso_snd_eq_iff {H : MultiHypergraph V E} {H' : MultiHypergraph V' E'}
    [LinearOrder E] [LinearOrder E']
    (ψ : (associatedMixedGraph H).Iso (associatedMixedGraph H')) (p q : H.flags) :
    (ψ p).1.2 = (ψ q).1.2 ↔ p.1.2 = q.1.2 := by
  refine ⟨fun he' ↦ ?_, fun he ↦ ?_⟩
  · by_cases hpq : p = q
    · exact congrArg (fun r : H.flags ↦ r.1.2) hpq
    · have hpq' : ψ p ≠ ψ q := fun h ↦ hpq (ψ.injective h)
      have hv' : (ψ p).1.1 ≠ (ψ q).1.1 := fun hv' ↦ hpq' (Subtype.ext (Prod.ext hv' he'))
      exact (associatedMixedGraph_digon_adj.mp
        (ψ.map_digon_iff.mp (associatedMixedGraph_digon_adj.mpr ⟨hv', he'⟩))).2
  · by_cases hv : p.1.1 = q.1.1
    · have hpq : p = q := Subtype.ext (Prod.ext hv he)
      exact congrArg (fun r : H'.flags ↦ r.1.2) (congrArg ψ hpq)
    · exact (associatedMixedGraph_digon_adj.mp
        (ψ.map_digon_iff.mpr (associatedMixedGraph_digon_adj.mpr ⟨hv, he⟩))).2

private lemma mixedGraphIso_fst_eq_iff {H : MultiHypergraph V E} {H' : MultiHypergraph V' E'}
    [LinearOrder E] [LinearOrder E']
    (ψ : (associatedMixedGraph H).Iso (associatedMixedGraph H')) (p q : H.flags) :
    (ψ p).1.1 = (ψ q).1.1 ↔ p.1.1 = q.1.1 := by
  have harc_or : ∀ r s : H.flags,
      ((associatedMixedGraph H).arc r s ∨ (associatedMixedGraph H).arc s r) ↔
        r.1.1 = s.1.1 ∧ r.1.2 ≠ s.1.2 := by
    intro r s
    rw [associatedMixedGraph_arc, associatedMixedGraph_arc]
    exact ⟨fun h ↦ h.elim (fun ⟨hv, hlt⟩ ↦ ⟨hv, ne_of_lt hlt⟩)
        (fun ⟨hv, hgt⟩ ↦ ⟨hv.symm, ne_of_gt hgt⟩),
      fun ⟨hv, hne⟩ ↦ (lt_or_gt_of_ne hne).imp (fun h ↦ ⟨hv, h⟩) (fun h ↦ ⟨hv.symm, h⟩)⟩
  refine ⟨fun hv' ↦ ?_, fun hv ↦ ?_⟩
  · by_cases hpq : p = q
    · exact congrArg (fun r : H.flags ↦ r.1.1) hpq
    · have hpq' : ψ p ≠ ψ q := fun h ↦ hpq (ψ.injective h)
      have he' : (ψ p).1.2 ≠ (ψ q).1.2 := fun he' ↦ hpq' (Subtype.ext (Prod.ext hv' he'))
      have hor' : (associatedMixedGraph H').arc (ψ p) (ψ q) ∨
          (associatedMixedGraph H').arc (ψ q) (ψ p) :=
        (lt_or_gt_of_ne he').imp
          (fun h ↦ associatedMixedGraph_arc.mpr ⟨hv', h⟩)
          (fun h ↦ associatedMixedGraph_arc.mpr ⟨hv'.symm, h⟩)
      exact ((harc_or p q).mp (hor'.imp ψ.map_arc_iff.mp ψ.map_arc_iff.mp)).1
  · by_cases he : p.1.2 = q.1.2
    · have hpq : p = q := Subtype.ext (Prod.ext hv he)
      exact congrArg (fun r : H'.flags ↦ r.1.1) (congrArg ψ hpq)
    · have hor := ((harc_or p q).mpr ⟨hv, he⟩).imp ψ.map_arc_iff.mpr ψ.map_arc_iff.mpr
      exact hor.elim (fun h ↦ (associatedMixedGraph_arc.mp h).1)
        (fun h ↦ (associatedMixedGraph_arc.mp h).1.symm)

private lemma vertChoose_eq_fst {H : MultiHypergraph V E} {H' : MultiHypergraph V' E'}
    [LinearOrder E] [LinearOrder E'] (hH : IsWellFormed H)
    (ψ : (associatedMixedGraph H).Iso (associatedMixedGraph H')) (p : H.flags) :
    (let x : H.verts := ⟨p.1.1, (MultiHypergraph.mem_flags_iff_mem_verts_and_edges.mp p.2).1⟩
     let e : E := (hH.incEdges_nonempty x.2).choose
     let he := MultiHypergraph.mem_incEdges_iff.mp (hH.incEdges_nonempty x.2).choose_spec
     (ψ ⟨(x.1, e), MultiHypergraph.mem_flags_iff.mpr he⟩).1.1) = (ψ p).1.1 :=
  (mixedGraphIso_fst_eq_iff ψ _ p).mpr rfl

private lemma edgeChoose_eq_snd {H : MultiHypergraph V E} {H' : MultiHypergraph V' E'}
    [LinearOrder E] [LinearOrder E'] (hH : IsWellFormed H)
    (ψ : (associatedMixedGraph H).Iso (associatedMixedGraph H')) (p : H.flags) :
    (let e : H.edges := ⟨p.1.2, (MultiHypergraph.mem_flags_iff.mp p.2).1⟩
     let x : V := (hH.inc_nonempty e.2).choose
     let hx := (hH.inc_nonempty e.2).choose_spec
     (ψ ⟨(x, e.1), MultiHypergraph.mem_flags_iff.mpr ⟨e.2, hx⟩⟩).1.2) = (ψ p).1.2 :=
  (mixedGraphIso_snd_eq_iff ψ _ p).mpr rfl

private noncomputable def vMapOfIso {V₁ E₁ V₂ E₂ : Type*}
    {G₁ : MultiHypergraph V₁ E₁} {G₂ : MultiHypergraph V₂ E₂} [LinearOrder E₁] [LinearOrder E₂]
    (hG₁ : IsWellFormed G₁) (χ : (associatedMixedGraph G₁).Iso (associatedMixedGraph G₂))
    (v : G₁.verts) : G₂.verts :=
  let e : E₁ := (hG₁.incEdges_nonempty v.2).choose
  let he := MultiHypergraph.mem_incEdges_iff.mp (hG₁.incEdges_nonempty v.2).choose_spec
  ⟨(χ ⟨(v.1, e), MultiHypergraph.mem_flags_iff.mpr he⟩).1.1,
    (MultiHypergraph.mem_flags_iff_mem_verts_and_edges.mp
      (χ ⟨(v.1, e), MultiHypergraph.mem_flags_iff.mpr he⟩).2).1⟩

private noncomputable def eMapOfIso {V₁ E₁ V₂ E₂ : Type*}
    {G₁ : MultiHypergraph V₁ E₁} {G₂ : MultiHypergraph V₂ E₂} [LinearOrder E₁] [LinearOrder E₂]
    (hG₁ : IsWellFormed G₁) (χ : (associatedMixedGraph G₁).Iso (associatedMixedGraph G₂))
    (a : G₁.edges) : G₂.edges :=
  let x : V₁ := (hG₁.inc_nonempty a.2).choose
  let hx := (hG₁.inc_nonempty a.2).choose_spec
  ⟨(χ ⟨(x, a.1), MultiHypergraph.mem_flags_iff.mpr ⟨a.2, hx⟩⟩).1.2,
    (MultiHypergraph.mem_flags_iff.mp
      (χ ⟨(x, a.1), MultiHypergraph.mem_flags_iff.mpr ⟨a.2, hx⟩⟩).2).1⟩

private lemma vMapOfIso_left_inv {V₁ E₁ V₂ E₂ : Type*}
    {G₁ : MultiHypergraph V₁ E₁} {G₂ : MultiHypergraph V₂ E₂} [LinearOrder E₁] [LinearOrder E₂]
    (hG₁ : IsWellFormed G₁) (hG₂ : IsWellFormed G₂)
    (χ : (associatedMixedGraph G₁).Iso (associatedMixedGraph G₂)) (v : G₁.verts) :
    vMapOfIso hG₂ χ.symm (vMapOfIso hG₁ χ v) = v := by
  let e : E₁ := (hG₁.incEdges_nonempty v.2).choose
  have he := MultiHypergraph.mem_incEdges_iff.mp (hG₁.incEdges_nonempty v.2).choose_spec
  let p : G₁.flags := ⟨(v.1, e), MultiHypergraph.mem_flags_iff.mpr he⟩
  ext
  exact (vertChoose_eq_fst hG₂ χ.symm (χ p)).trans
    (congrArg (fun r : G₁.flags ↦ r.1.1) (χ.symm_apply_apply p))

private lemma eMapOfIso_left_inv {V₁ E₁ V₂ E₂ : Type*}
    {G₁ : MultiHypergraph V₁ E₁} {G₂ : MultiHypergraph V₂ E₂} [LinearOrder E₁] [LinearOrder E₂]
    (hG₁ : IsWellFormed G₁) (hG₂ : IsWellFormed G₂)
    (χ : (associatedMixedGraph G₁).Iso (associatedMixedGraph G₂)) (a : G₁.edges) :
    eMapOfIso hG₂ χ.symm (eMapOfIso hG₁ χ a) = a := by
  let x : V₁ := (hG₁.inc_nonempty a.2).choose
  have hx := (hG₁.inc_nonempty a.2).choose_spec
  let p : G₁.flags := ⟨(x, a.1), MultiHypergraph.mem_flags_iff.mpr ⟨a.2, hx⟩⟩
  ext
  exact (edgeChoose_eq_snd hG₂ χ.symm (χ p)).trans
    (congrArg (fun r : G₁.flags ↦ r.1.2) (χ.symm_apply_apply p))

/-- **Explicit hypergraph isomorphism reconstructed from an associated mixed-graph isomorphism.**
Given well-formed multi-hypergraphs `H` and `H'` and any isomorphism `ψ` between
`associatedMixedGraph H` and `associatedMixedGraph H'` (for arbitrary fixed linear orders on `E` and
`E'`), `ψ` factors uniquely as `(φ_V, φ_E)` for a hypergraph isomorphism `HypergraphIso H H'`. -/
noncomputable def hypergraphIsoOfMixedGraphIso {H : MultiHypergraph V E}
    {H' : MultiHypergraph V' E'} [LinearOrder E] [LinearOrder E']
    (hH : IsWellFormed H) (hH' : IsWellFormed H')
    (ψ : (associatedMixedGraph H).Iso (associatedMixedGraph H')) : HypergraphIso H H' where
  vertEquiv :=
    { toFun := fun x ↦
        let e : E := (hH.incEdges_nonempty x.2).choose
        let he := MultiHypergraph.mem_incEdges_iff.mp (hH.incEdges_nonempty x.2).choose_spec
        ⟨(ψ ⟨(x.1, e), MultiHypergraph.mem_flags_iff.mpr he⟩).1.1,
          (MultiHypergraph.mem_flags_iff_mem_verts_and_edges.mp
            (ψ ⟨(x.1, e), MultiHypergraph.mem_flags_iff.mpr he⟩).2).1⟩
      invFun := fun x' ↦
        let e' : E' := (hH'.incEdges_nonempty x'.2).choose
        let he' := MultiHypergraph.mem_incEdges_iff.mp (hH'.incEdges_nonempty x'.2).choose_spec
        ⟨(ψ.symm ⟨(x'.1, e'), MultiHypergraph.mem_flags_iff.mpr he'⟩).1.1,
          (MultiHypergraph.mem_flags_iff_mem_verts_and_edges.mp
            (ψ.symm ⟨(x'.1, e'), MultiHypergraph.mem_flags_iff.mpr he'⟩).2).1⟩
      left_inv := fun x ↦ by exact vMapOfIso_left_inv hH hH' ψ x
      right_inv := fun x' ↦ by exact vMapOfIso_left_inv hH' hH ψ.symm x' }
  edgeEquiv :=
    { toFun := fun e ↦
        let x : V := (hH.inc_nonempty e.2).choose
        let hx := (hH.inc_nonempty e.2).choose_spec
        ⟨(ψ ⟨(x, e.1), MultiHypergraph.mem_flags_iff.mpr ⟨e.2, hx⟩⟩).1.2,
          (MultiHypergraph.mem_flags_iff.mp
            (ψ ⟨(x, e.1), MultiHypergraph.mem_flags_iff.mpr ⟨e.2, hx⟩⟩).2).1⟩
      invFun := fun e' ↦
        let x' : V' := (hH'.inc_nonempty e'.2).choose
        let hx' := (hH'.inc_nonempty e'.2).choose_spec
        ⟨(ψ.symm ⟨(x', e'.1), MultiHypergraph.mem_flags_iff.mpr ⟨e'.2, hx'⟩⟩).1.2,
          (MultiHypergraph.mem_flags_iff.mp
            (ψ.symm ⟨(x', e'.1), MultiHypergraph.mem_flags_iff.mpr ⟨e'.2, hx'⟩⟩).2).1⟩
      left_inv := fun e ↦ by exact eMapOfIso_left_inv hH hH' ψ e
      right_inv := fun e' ↦ by exact eMapOfIso_left_inv hH' hH ψ.symm e' }
  mem_inc_iff' x e := by
    refine ⟨fun hx' ↦ ?_, fun hx ↦ ?_⟩
    · let p' : H'.flags := ⟨((vMapOfIso hH ψ x).1, (eMapOfIso hH ψ e).1),
        MultiHypergraph.mem_flags_iff.mpr ⟨(eMapOfIso hH ψ e).2, hx'⟩⟩
      let q : H.flags := ψ.symm p'
      have hv_eq : q.1.1 = x.1 :=
        (vertChoose_eq_fst hH' ψ.symm p').symm.trans
          (congrArg Subtype.val (vMapOfIso_left_inv hH hH' ψ x))
      have he_eq : q.1.2 = e.1 :=
        (edgeChoose_eq_snd hH' ψ.symm p').symm.trans
          (congrArg Subtype.val (eMapOfIso_left_inv hH hH' ψ e))
      exact hv_eq ▸ he_eq ▸ (MultiHypergraph.mem_flags_iff.mp q.2).2
    · let p : H.flags := ⟨(x.1, e.1), MultiHypergraph.mem_flags_iff.mpr ⟨e.2, hx⟩⟩
      have hv := vertChoose_eq_fst hH ψ p
      have he := edgeChoose_eq_snd hH ψ p
      have hmem : (ψ p).1.1 ∈ H'.inc (ψ p).1.2 := (MultiHypergraph.mem_flags_iff.mp (ψ p).2).2
      rwa [← hv, ← he] at hmem

/-- The induced flag equivalence of `hypergraphIsoOfMixedGraphIso hH hH' ψ` recovers `ψ.toEquiv`,
establishing $\tilde{f}(xe) = \varphi(x)\varphi(e)$ for every flag $xe \in VE$. -/
@[simp]
theorem flagEquiv_hypergraphIsoOfMixedGraphIso {H : MultiHypergraph V E}
    {H' : MultiHypergraph V' E'} [LinearOrder E] [LinearOrder E']
    (hH : IsWellFormed H) (hH' : IsWellFormed H')
    (ψ : (associatedMixedGraph H).Iso (associatedMixedGraph H')) :
    (hypergraphIsoOfMixedGraphIso hH hH' ψ).flagEquiv = ψ.toEquiv := by
  ext p
  · exact vertChoose_eq_fst hH ψ p
  · exact edgeChoose_eq_snd hH ψ p

/-- `hypergraphIsoOfMixedGraphIso hH hH' ψ` is automatically star-order-preserving. -/
theorem isStarOrderPreserving_hypergraphIsoOfMixedGraphIso {H : MultiHypergraph V E}
    {H' : MultiHypergraph V' E'} [LinearOrder E] [LinearOrder E']
    (hH : IsWellFormed H) (hH' : IsWellFormed H')
    (ψ : (associatedMixedGraph H).Iso (associatedMixedGraph H')) :
    (hypergraphIsoOfMixedGraphIso hH hH' ψ).IsStarOrderPreserving := by
  let φ := hypergraphIsoOfMixedGraphIso hH hH' ψ
  have hflag : φ.flagEquiv = ψ.toEquiv := flagEquiv_hypergraphIsoOfMixedGraphIso hH hH' ψ
  have hmat : ∀ p q : H.flags, adjMatrix H' (φ.flagEquiv p) (φ.flagEquiv q) = adjMatrix H p q := by
    rw [hflag]
    exact (adjMatrix_eq_forall_iff_mixedGraph_iso ψ.toEquiv).mpr
      fun p q ↦ ⟨ψ.map_digon_iff, ψ.map_arc_iff⟩
  have hint : adjEndo H' ∘ₗ φ.flagLinearEquiv.toLinearMap =
      φ.flagLinearEquiv.toLinearMap ∘ₗ adjEndo H :=
    (intertwine_on_basis_iff_adjMatrix_eq φ.flagLinearEquiv_flagBasis).mpr hmat
  have hbij : Set.BijOn φ.flagLinearEquiv (Set.range (flagBasis H)) (Set.range (flagBasis H')) :=
    (bijOn_flagBasis_iff φ.flagLinearEquiv).mpr ⟨φ.flagEquiv, φ.flagLinearEquiv_flagBasis⟩
  exact φ.isBasisIntertwiner_flagLinearEquiv_iff.mp ⟨hbij, hint⟩

/-- **Unconditional hypergraph reconstruction from a mixed-graph isomorphism.** For well-formed
hypergraphs `H` and `H'` with arbitrary fixed linear orders on `E` and `E'`, an isomorphism between
`associatedMixedGraph H` and `associatedMixedGraph H'` implies a hypergraph isomorphism between `H`
and `H'`. -/
theorem nonempty_hypergraphIso_of_mixedGraphIso {H : MultiHypergraph V E}
    {H' : MultiHypergraph V' E'} [LinearOrder E] [LinearOrder E']
    (hH : IsWellFormed H) (hH' : IsWellFormed H')
    (hiso : Nonempty ((associatedMixedGraph H).Iso (associatedMixedGraph H'))) :
    Nonempty (HypergraphIso H H') :=
  hiso.map (hypergraphIsoOfMixedGraphIso hH hH')

/-- **Unconditional hypergraph reconstruction from a basis-bijective intertwiner.** For well-formed
hypergraphs `H` and `H'` with arbitrary fixed linear orders on `E` and `E'`, the existence of a
basis-bijective intertwiner between `adjEndo H` and `adjEndo H'` implies a hypergraph isomorphism
between `H` and `H'`. -/
theorem nonempty_hypergraphIso_of_isBasisIntertwiner {H : MultiHypergraph V E}
    {H' : MultiHypergraph V' E'} [LinearOrder E] [LinearOrder E']
    (hH : IsWellFormed H) (hH' : IsWellFormed H')
    (hf : ∃ f : EuclideanSpace ℂ H.flags ≃ₗ[ℂ] EuclideanSpace ℂ H'.flags,
      IsBasisIntertwiner H H' f) :
    Nonempty (HypergraphIso H H') :=
  nonempty_hypergraphIso_of_mixedGraphIso hH hH'
    ((exists_isBasisIntertwiner_iff_nonempty_mixedGraphIso H H').mp hf)

/-- **Fixed-order endomorphism characterization of hypergraph isomorphism.** For well-formed
hypergraphs `H` and `H'` with fixed linear orders on `E` and `E'`, there exists a basis-bijective
intertwiner between `adjEndo H` and `adjEndo H'` if and only if there exists a star-order-preserving
hypergraph isomorphism `HypergraphIso H H'`. -/
theorem exists_isBasisIntertwiner_iff_exists_starOrderPreserving_iso
    {H : MultiHypergraph V E} {H' : MultiHypergraph V' E'} [LinearOrder E] [LinearOrder E']
    (hH : IsWellFormed H) (hH' : IsWellFormed H') :
    (∃ f : EuclideanSpace ℂ H.flags ≃ₗ[ℂ] EuclideanSpace ℂ H'.flags,
      IsBasisIntertwiner H H' f) ↔
      ∃ φ : HypergraphIso H H', φ.IsStarOrderPreserving := by
  rw [exists_isBasisIntertwiner_iff_nonempty_mixedGraphIso]
  exact ⟨fun ⟨ψ⟩ ↦ ⟨hypergraphIsoOfMixedGraphIso hH hH' ψ,
      isStarOrderPreserving_hypergraphIsoOfMixedGraphIso hH hH' ψ⟩,
    fun ⟨φ, hφ⟩ ↦ ⟨φ.toMixedGraphIso hφ⟩⟩

/-- **Fixed-order mixed-graph characterization of hypergraph isomorphism.** For well-formed
hypergraphs `H` and `H'` with fixed linear orders on `E` and `E'`, `associatedMixedGraph H` and
`associatedMixedGraph H'` are isomorphic if and only if there exists a star-order-preserving
hypergraph isomorphism `HypergraphIso H H'`. -/
theorem nonempty_mixedGraphIso_iff_exists_starOrderPreserving_iso
    {H : MultiHypergraph V E} {H' : MultiHypergraph V' E'} [LinearOrder E] [LinearOrder E']
    (hH : IsWellFormed H) (hH' : IsWellFormed H') :
    Nonempty ((associatedMixedGraph H).Iso (associatedMixedGraph H')) ↔
      ∃ φ : HypergraphIso H H', φ.IsStarOrderPreserving := by
  rw [← exists_isBasisIntertwiner_iff_nonempty_mixedGraphIso]
  exact exists_isBasisIntertwiner_iff_exists_starOrderPreserving_iso hH hH'

private lemma exists_linearOrder_isEdgeOrderPreserving {H : MultiHypergraph V E}
    {H' : MultiHypergraph V' E'} [LinearOrder E] (φ : HypergraphIso H H') :
    ∃ (lo' : LinearOrder E'), @HypergraphIso.IsEdgeOrderPreserving V E V' E' H H' _ lo' φ := by
  classical
  obtain ⟨lo₀, _⟩ := exists_wellFoundedLT E'
  let instLex : LinearOrder (WithTop H.edges ×ₗ E') :=
    @Prod.Lex.instLinearOrder (WithTop H.edges) E' inferInstance lo₀
  let emb : E' → WithTop H.edges ×ₗ E' := fun e' ↦
    toLex (if h : e' ∈ H'.edges then (↑(φ.edgeEquiv.symm ⟨e', h⟩) : WithTop H.edges) else ⊤, e')
  have hemb_inj : Function.Injective emb := fun a b hab ↦ (Prod.mk.inj (congrArg ofLex hab)).2
  let lo' : LinearOrder E' := @LinearOrder.lift' E' (WithTop H.edges ×ₗ E') instLex emb hemb_inj
  refine ⟨lo', fun e₁ e₂ ↦ ?_⟩
  change @LT.lt (WithTop H.edges ×ₗ E') instLex.toLT (emb (φ.edgeEquiv e₁ : E'))
    (emb (φ.edgeEquiv e₂ : E')) ↔ (e₁ : E) < (e₂ : E)
  have hemb_apply : ∀ e : H.edges, emb (φ.edgeEquiv e : E') = toLex ((↑e : WithTop H.edges),
      (φ.edgeEquiv e : E')) := fun e ↦ by
    simp only [emb, (φ.edgeEquiv e).2, ↓reduceDIte, Subtype.eta, Equiv.symm_apply_apply]
  rw [hemb_apply e₁, hemb_apply e₂,
    @Prod.Lex.toLex_lt_toLex (WithTop H.edges) E' _ lo₀.toLT]
  simp only [WithTop.coe_lt_coe, WithTop.coe_inj]
  refine ⟨fun h ↦ ?_, fun h ↦ .inl h⟩
  rcases h with hlt | ⟨rfl, hlt'⟩
  · exact hlt
  · exact False.elim ((@lt_irrefl E' lo₀.toPreorder (φ.edgeEquiv e₁ : E')) hlt')

/-- **Existential-order endomorphism characterization of unordered hypergraph isomorphism.** Given
well-formed hypergraphs `H` and `H'` and a linear order on `E`, `H` and `H'` are isomorphic as
unordered hypergraphs if and only if there exists a linear order `lo'` on `E'` and a basis-bijective
intertwiner between `adjEndo H` and `@adjEndo V' E' H' lo'`. -/
theorem nonempty_hypergraphIso_iff_exists_linearOrder_isBasisIntertwiner
    {H : MultiHypergraph V E} {H' : MultiHypergraph V' E'} [LinearOrder E]
    (hH : IsWellFormed H) (hH' : IsWellFormed H') :
    Nonempty (HypergraphIso H H') ↔
      ∃ (lo' : LinearOrder E')
        (f : EuclideanSpace ℂ H.flags ≃ₗ[ℂ] EuclideanSpace ℂ H'.flags),
        @IsBasisIntertwiner V E V' E' H H' _ lo' f := by
  refine ⟨fun ⟨φ⟩ ↦ ?_, fun ⟨lo', f, hf⟩ ↦
    @nonempty_hypergraphIso_of_isBasisIntertwiner V E V' E' H H' _ lo' hH hH' ⟨f, hf⟩⟩
  obtain ⟨lo', hφ⟩ := exists_linearOrder_isEdgeOrderPreserving φ
  exact ⟨lo', φ.flagLinearEquiv,
    @HypergraphIso.isBasisIntertwiner_of_isEdgeOrderPreserving V E V' E' H H' _ lo' φ hφ⟩

/-- **Existential-order mixed-graph characterization of unordered hypergraph isomorphism.** Given
well-formed hypergraphs `H` and `H'` and a linear order on `E`, `H` and `H'` are isomorphic as
unordered hypergraphs if and only if there exists a linear order `lo'` on `E'` such that
`associatedMixedGraph H` and `@associatedMixedGraph V' E' H' lo'` are isomorphic. -/
theorem nonempty_hypergraphIso_iff_exists_linearOrder_mixedGraphIso
    {H : MultiHypergraph V E} {H' : MultiHypergraph V' E'} [LinearOrder E]
    (hH : IsWellFormed H) (hH' : IsWellFormed H') :
    Nonempty (HypergraphIso H H') ↔
      ∃ (lo' : LinearOrder E'),
        Nonempty ((associatedMixedGraph H).Iso (@associatedMixedGraph V' E' H' lo')) := by
  rw [nonempty_hypergraphIso_iff_exists_linearOrder_isBasisIntertwiner hH hH']
  exact exists_congr fun lo' ↦
    @exists_isBasisIntertwiner_iff_nonempty_mixedGraphIso V E V' E' H H' _ lo'

end Characterizations

/-! ### 4. Four-Cycle Counterexample for Fixed Arbitrary Edge Orders -/

section CycleFourCounterexample

/-- The $4$-cycle hypergraph $C_4$ on `Fin 4` vertices and `Fin 4` hyperedges with
$e_0 = \{0, 1\}$, $e_1 = \{1, 2\}$, $e_2 = \{2, 3\}$, and $e_3 = \{0, 3\}$. -/
def cycleFourHypergraph : MultiHypergraph (Fin 4) (Fin 4) where
  verts := Finset.univ
  edges := Finset.univ
  inc | 0 => {0, 1} | 1 => {1, 2} | 2 => {2, 3} | 3 => {0, 3}
  inc_subset_verts e _ := by fin_cases e <;> decide
  inc_eq_empty_of_notMem e he := False.elim (he (Finset.mem_univ e))

/-- `cycleFourHypergraph` has `8` flags. -/
@[simp]
theorem card_flags_cycleFourHypergraph : #cycleFourHypergraph.flags = 8 := by
  rw [← MultiHypergraph.sum_card_inc_eq_card_flags]; decide

private lemma degree_cycleFour_eq {v : Fin 4} {S : Finset (Fin 4)}
    (hS : ∀ e : Fin 4,
      (e ∈ cycleFourHypergraph.edges ∧ v ∈ cycleFourHypergraph.inc e) ↔ e ∈ S) :
    cycleFourHypergraph.degree v = #S := by
  rw [MultiHypergraph.degree_def]; congr 1; ext e; rw [MultiHypergraph.mem_incEdges_iff, hS]

/-- `cycleFourHypergraph` is `2`-uniform. -/
theorem isUniform_cycleFourHypergraph : cycleFourHypergraph.IsUniform 2 := by
  intro e _; fin_cases e <;> decide

/-- `cycleFourHypergraph` is `2`-regular. -/
theorem isRegular_cycleFourHypergraph : cycleFourHypergraph.IsRegular 2 := by
  intro v _
  fin_cases v
  · exact degree_cycleFour_eq (S := {0, 3}) (fun e ↦ by fin_cases e <;> decide)
  · exact degree_cycleFour_eq (S := {0, 1}) (fun e ↦ by fin_cases e <;> decide)
  · exact degree_cycleFour_eq (S := {1, 2}) (fun e ↦ by fin_cases e <;> decide)
  · exact degree_cycleFour_eq (S := {2, 3}) (fun e ↦ by fin_cases e <;> decide)

/-- `cycleFourHypergraph` is well-formed (no isolated vertices and no empty hyperedges). -/
theorem isWellFormed_cycleFourHypergraph : IsWellFormed cycleFourHypergraph := by
  rw [isWellFormed_iff]
  refine ⟨fun v hv ↦ ?_, fun e _ ↦ by fin_cases e <;> decide⟩
  rw [isRegular_cycleFourHypergraph v hv]; decide

/-- `cycleFourHypergraph` is simple (injective incidence map and loopless). -/
theorem isSimple_cycleFourHypergraph : IsSimple cycleFourHypergraph := by
  refine ⟨fun e₁ _ e₂ _ h ↦ ?_, fun e _ ↦ by fin_cases e <;> decide⟩
  fin_cases e₁ <;> fin_cases e₂ <;> revert h <;> decide

/-- `cycleFourHypergraph` is linear (distinct hyperedges intersect in at most one vertex). -/
theorem isLinear_cycleFourHypergraph : IsLinear cycleFourHypergraph := by
  rw [isLinear_iff_card_inter_le_one]
  intro e₁ _ e₂ _ hne; fin_cases e₁ <;> fin_cases e₂ <;> revert hne <;> decide

/-- Second linear order on `Fin 4` obtained by transporting the standard order along
`Equiv.swap (2 : Fin 4) 3` (`0 < 1 < 3 < 2`). -/
@[reducible]
def swappedFinFourLinearOrder : LinearOrder (Fin 4) :=
  LinearOrder.lift' (Equiv.swap (2 : Fin 4) 3) (Equiv.injective _)

private lemma swappedFinFour_lt_iff (a b : Fin 4) :
    @LT.lt (Fin 4) swappedFinFourLinearOrder.toLT a b ↔
      Equiv.swap (2 : Fin 4) 3 a < Equiv.swap (2 : Fin 4) 3 b := Iff.rfl

private def cycleFourFlagPair : Fin 8 → Fin 4 × Fin 4
  | 0 => (0, 0)
  | 1 => (1, 0)
  | 2 => (1, 1)
  | 3 => (2, 1)
  | 4 => (2, 2)
  | 5 => (3, 2)
  | 6 => (0, 3)
  | 7 => (3, 3)

private lemma cycleFourFlagPair_mem (i : Fin 8) :
    cycleFourFlagPair i ∈ cycleFourHypergraph.flags := by
  rw [MultiHypergraph.mem_flags_iff]
  fin_cases i <;> decide

private def cycleFourFlagFn (i : Fin 8) : cycleFourHypergraph.flags :=
  ⟨cycleFourFlagPair i, cycleFourFlagPair_mem i⟩

private lemma cycleFourFlagFn_injective : Function.Injective cycleFourFlagFn := by
  intro i j h
  have hp : cycleFourFlagPair i = cycleFourFlagPair j := congrArg Subtype.val h
  fin_cases i <;> fin_cases j <;> revert hp <;> decide

private noncomputable def cycleFourFlagEquiv : Fin 8 ≃ cycleFourHypergraph.flags :=
  Equiv.ofBijective cycleFourFlagFn
    ((Fintype.bijective_iff_injective_and_card cycleFourFlagFn).mpr
      ⟨cycleFourFlagFn_injective, by rw [Fintype.card_fin, Fintype.card_coe]; simp⟩)

private def cycleFourGaussianStd : Matrix (Fin 8) (Fin 8) GaussianInt :=
  Matrix.of fun i j ↦
    let p := cycleFourFlagPair i
    let q := cycleFourFlagPair j
    if p.1 ≠ q.1 ∧ p.2 = q.2 then 1
    else if p.1 = q.1 ∧ p.2 < q.2 then ⟨0, 1⟩
    else if p.1 = q.1 ∧ q.2 < p.2 then ⟨0, -1⟩ else 0

private def cycleFourGaussianSwapped : Matrix (Fin 8) (Fin 8) GaussianInt :=
  Matrix.of fun i j ↦
    let p := cycleFourFlagPair i
    let q := cycleFourFlagPair j
    if p.1 ≠ q.1 ∧ p.2 = q.2 then 1
    else if p.1 = q.1 ∧ Equiv.swap (2 : Fin 4) 3 p.2 < Equiv.swap (2 : Fin 4) 3 q.2 then ⟨0, 1⟩
    else if p.1 = q.1 ∧ Equiv.swap (2 : Fin 4) 3 q.2 < Equiv.swap (2 : Fin 4) 3 p.2 then ⟨0, -1⟩
    else 0

private def sqGaussian8 (M : Matrix (Fin 8) (Fin 8) GaussianInt) :
    Matrix (Fin 8) (Fin 8) GaussianInt :=
  let v := Vector.ofFn fun i ↦ Vector.ofFn fun j ↦ M i j
  Matrix.of fun i j ↦ ∑ k : Fin 8, v[i.1][k.1] * v[k.1][j.1]

private lemma sqGaussian8_eq_mul (M : Matrix (Fin 8) (Fin 8) GaussianInt) :
    sqGaussian8 M = M * M := by
  apply Matrix.ext
  intro i j
  simp [sqGaussian8, Matrix.mul_apply]

private lemma pow_eight_eq_iter_sq {R : Type*} [Monoid R] (x : R) :
    x ^ 8 = ((x * x) * (x * x)) * ((x * x) * (x * x)) := by
  simp [pow_succ, pow_zero, mul_assoc]

private lemma trace_pow_eight_cycleFourGaussianStd :
    (cycleFourGaussianStd ^ 8).trace = (544 : GaussianInt) := by
  rw [pow_eight_eq_iter_sq, ← sqGaussian8_eq_mul, ← sqGaussian8_eq_mul, ← sqGaussian8_eq_mul]
  decide

private lemma trace_pow_eight_cycleFourGaussianSwapped :
    (cycleFourGaussianSwapped ^ 8).trace = (576 : GaussianInt) := by
  rw [pow_eight_eq_iter_sq, ← sqGaussian8_eq_mul, ← sqGaussian8_eq_mul, ← sqGaussian8_eq_mul]
  decide

private lemma map_cycleFourGaussianStd :
    cycleFourGaussianStd.map GaussianInt.toComplex =
      (adjMatrix cycleFourHypergraph).submatrix cycleFourFlagEquiv cycleFourFlagEquiv := by
  ext i j
  have hi : cycleFourFlagEquiv i = cycleFourFlagFn i := rfl
  have hj : cycleFourFlagEquiv j = cycleFourFlagFn j := rfl
  rw [Matrix.map_apply, Matrix.submatrix_apply, hi, hj, adjMatrix_apply_of_decidableEq]
  change GaussianInt.toComplex (cycleFourGaussianStd i j) = _
  simp only [cycleFourGaussianStd, cycleFourFlagFn, Matrix.of_apply]
  by_cases hx : (cycleFourFlagPair i).1 = (cycleFourFlagPair j).1
  · rcases lt_trichotomy (cycleFourFlagPair i).2 (cycleFourFlagPair j).2 with hlt | heq | hgt
    · simp [hx, hlt, ne_of_lt hlt, GaussianInt.toComplex_def]
    · simp [hx, heq, GaussianInt.toComplex_def]
    · simp [hx, hgt, ne_of_gt hgt, not_lt_of_gt hgt, GaussianInt.toComplex_def]
  · by_cases he : (cycleFourFlagPair i).2 = (cycleFourFlagPair j).2 <;>
      simp [hx, he, GaussianInt.toComplex_def]

private lemma map_cycleFourGaussianSwapped :
    cycleFourGaussianSwapped.map GaussianInt.toComplex =
      (@adjMatrix (Fin 4) (Fin 4) cycleFourHypergraph swappedFinFourLinearOrder).submatrix
        cycleFourFlagEquiv cycleFourFlagEquiv := by
  ext i j
  have hi : cycleFourFlagEquiv i = cycleFourFlagFn i := rfl
  have hj : cycleFourFlagEquiv j = cycleFourFlagFn j := rfl
  rw [Matrix.map_apply, Matrix.submatrix_apply, hi, hj,
    @adjMatrix_apply_of_decidableEq (Fin 4) (Fin 4) cycleFourHypergraph
      swappedFinFourLinearOrder inferInstance]
  change GaussianInt.toComplex (cycleFourGaussianSwapped i j) = _
  simp only [cycleFourGaussianSwapped, cycleFourFlagFn, Matrix.of_apply, swappedFinFour_lt_iff]
  rcases lt_trichotomy (Equiv.swap (2 : Fin 4) 3 (cycleFourFlagPair i).2)
      (Equiv.swap (2 : Fin 4) 3 (cycleFourFlagPair j).2) with hlt | heq | hgt
  · have hne : (cycleFourFlagPair i).2 ≠ (cycleFourFlagPair j).2 := fun h ↦
      ne_of_lt hlt (congrArg (Equiv.swap (2 : Fin 4) 3) h)
    by_cases hx : (cycleFourFlagPair i).1 = (cycleFourFlagPair j).1 <;>
      simp [hx, hlt, hne, GaussianInt.toComplex_def]
  · have heq' : (cycleFourFlagPair i).2 = (cycleFourFlagPair j).2 :=
      (Equiv.swap (2 : Fin 4) 3).injective heq
    by_cases hx : (cycleFourFlagPair i).1 = (cycleFourFlagPair j).1 <;>
      simp [hx, heq', GaussianInt.toComplex_def]
  · have hne : (cycleFourFlagPair i).2 ≠ (cycleFourFlagPair j).2 := fun h ↦
      ne_of_gt hgt (congrArg (Equiv.swap (2 : Fin 4) 3) h)
    have hnotlt : ¬ Equiv.swap (2 : Fin 4) 3 (cycleFourFlagPair i).2 <
        Equiv.swap (2 : Fin 4) 3 (cycleFourFlagPair j).2 := not_lt_of_gt hgt
    by_cases hx : (cycleFourFlagPair i).1 = (cycleFourFlagPair j).1 <;>
      simp [hx, hgt, hne, hnotlt, GaussianInt.toComplex_def]

private lemma trace_pow_map_toComplex {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n GaussianInt) (k : ℕ) :
    ((M.map GaussianInt.toComplex) ^ k).trace = GaussianInt.toComplex (M ^ k).trace := by
  have hpow : (M.map GaussianInt.toComplex) ^ k = (M ^ k).map GaussianInt.toComplex := by
    change (GaussianInt.toComplex.mapMatrix M) ^ k = GaussianInt.toComplex.mapMatrix (M ^ k)
    exact (map_pow GaussianInt.toComplex.mapMatrix M k).symm
  rw [hpow]
  simp [Matrix.trace]

private lemma trace_pow_submatrix_equiv {m n R : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] [CommRing R] (M : Matrix n n R) (e : m ≃ n) (k : ℕ) :
    ((M.submatrix e e) ^ k).trace = (M ^ k).trace := by
  have hpow : (M.submatrix e e) ^ k = (M ^ k).submatrix e e := by
    change (Matrix.reindexAlgEquiv R R e.symm M) ^ k =
      Matrix.reindexAlgEquiv R R e.symm (M ^ k)
    exact (map_pow (Matrix.reindexAlgEquiv R R e.symm) M k).symm
  rw [hpow]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.submatrix_apply]
  exact Equiv.sum_comp e fun p ↦ (M ^ k) p p

/-- Under the standard edge order on `Fin 4`, $\mathrm{tr}(A_{C_4}^8) = 544$. -/
theorem trace_pow_eight_adjMatrix_cycleFour_std :
    ((adjMatrix cycleFourHypergraph) ^ 8).trace = (544 : ℂ) := by
  rw [← trace_pow_submatrix_equiv (adjMatrix cycleFourHypergraph) cycleFourFlagEquiv 8,
    ← map_cycleFourGaussianStd, trace_pow_map_toComplex, trace_pow_eight_cycleFourGaussianStd]
  simp [GaussianInt.toComplex_def]

/-- Under `swappedFinFourLinearOrder` (`0 < 1 < 3 < 2`), $\mathrm{tr}((A'_{C_4})^8) = 576$. -/
theorem trace_pow_eight_adjMatrix_cycleFour_swapped :
    ((@adjMatrix (Fin 4) (Fin 4) cycleFourHypergraph swappedFinFourLinearOrder) ^ 8).trace =
      (576 : ℂ) := by
  rw [← trace_pow_submatrix_equiv
      (@adjMatrix (Fin 4) (Fin 4) cycleFourHypergraph swappedFinFourLinearOrder)
      cycleFourFlagEquiv 8,
    ← map_cycleFourGaussianSwapped, trace_pow_map_toComplex,
    trace_pow_eight_cycleFourGaussianSwapped]
  simp [GaussianInt.toComplex_def]

/-- Swapping hyperedges `2` and `3` in the edge order of `cycleFourHypergraph` changes the trace of
the eighth power of the characteristic adjacency matrix (`544 ≠ 576`). -/
theorem trace_pow_eight_adjMatrix_cycleFour_ne :
    ((adjMatrix cycleFourHypergraph) ^ 8).trace ≠
      ((@adjMatrix (Fin 4) (Fin 4) cycleFourHypergraph swappedFinFourLinearOrder) ^ 8).trace := by
  rw [trace_pow_eight_adjMatrix_cycleFour_std, trace_pow_eight_adjMatrix_cycleFour_swapped]
  norm_num

/-- `8 × 8` reverse-lexicographic adjacency matrix of `cycleFourHypergraph` under the standard edge
order. -/
noncomputable def cycleFourAdjMatrixFin8Std : Matrix (Fin 8) (Fin 8) ℂ :=
  (adjMatrixRevLex cycleFourHypergraph).submatrix
    (finCongr card_flags_cycleFourHypergraph.symm)
    (finCongr card_flags_cycleFourHypergraph.symm)

/-- `8 × 8` reverse-lexicographic adjacency matrix of `cycleFourHypergraph` under
`swappedFinFourLinearOrder`. -/
noncomputable def cycleFourAdjMatrixFin8Swapped : Matrix (Fin 8) (Fin 8) ℂ :=
  (@adjMatrixRevLex (Fin 4) (Fin 4) cycleFourHypergraph
    Fin.instLinearOrder swappedFinFourLinearOrder).submatrix
    (finCongr card_flags_cycleFourHypergraph.symm)
    (finCongr card_flags_cycleFourHypergraph.symm)

private lemma unit_conj_pow_trace {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (P : (Matrix n n ℂ)ˣ) (k : ℕ) :
    ((P.val * A * P.inv) ^ k).trace = (A ^ k).trace := by
  have hpow : ∀ m : ℕ, (P.val * A * P.inv) ^ m = P.val * A ^ m * P.inv := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, ih, pow_succ]
      calc (P.val * A ^ m * P.inv) * (P.val * A * P.inv)
          = P.val * A ^ m * (P.inv * P.val) * A * P.inv := by simp only [Matrix.mul_assoc]
        _ = P.val * A ^ m * 1 * A * P.inv := by rw [P.inv_val]
        _ = P.val * (A ^ m * A) * P.inv := by simp only [Matrix.mul_one, Matrix.mul_assoc]
  rw [hpow k, Matrix.trace_mul_comm, ← Matrix.mul_assoc, P.inv_val, Matrix.one_mul]

/-- **Refutation of edge-order matrix similarity on $C_4$.** The `8 × 8` reverse-lexicographic
characteristic adjacency matrices of `cycleFourHypergraph` under the standard and swapped edge
orders are not similar over $\mathbb{C}$ via any invertible matrix
`P : (Matrix (Fin 8) (Fin 8) ℂ)ˣ`. -/
theorem not_exists_unit_conj_cycleFour_adjMatrix_fin8 :
    ¬ ∃ P : (Matrix (Fin 8) (Fin 8) ℂ)ˣ,
      cycleFourAdjMatrixFin8Swapped = P.val * cycleFourAdjMatrixFin8Std * P.inv := by
  have htr_std : (cycleFourAdjMatrixFin8Std ^ 8).trace =
      ((adjMatrix cycleFourHypergraph) ^ 8).trace := by
    let e₁ : Fin 8 ≃ cycleFourHypergraph.flags :=
      (finCongr card_flags_cycleFourHypergraph.symm).trans
        ((flagRevLexOrderIsoFin cycleFourHypergraph).symm.toEquiv.trans
          (toFlagRevLex cycleFourHypergraph).symm)
    have hsub : cycleFourAdjMatrixFin8Std = (adjMatrix cycleFourHypergraph).submatrix e₁ e₁ := by
      ext i j; rfl
    rw [hsub, trace_pow_submatrix_equiv]
  have htr_swap : (cycleFourAdjMatrixFin8Swapped ^ 8).trace =
      ((@adjMatrix (Fin 4) (Fin 4) cycleFourHypergraph swappedFinFourLinearOrder) ^ 8).trace := by
    let iso₂ := @flagRevLexOrderIsoFin (Fin 4) (Fin 4) cycleFourHypergraph
      Fin.instLinearOrder swappedFinFourLinearOrder
    let e₂ : Fin 8 ≃ cycleFourHypergraph.flags :=
      (finCongr card_flags_cycleFourHypergraph.symm).trans
        (iso₂.toEquiv.symm.trans (toFlagRevLex cycleFourHypergraph).symm)
    have hsub : cycleFourAdjMatrixFin8Swapped =
        (@adjMatrix (Fin 4) (Fin 4) cycleFourHypergraph
          swappedFinFourLinearOrder).submatrix e₂ e₂ := by
      ext i j; rfl
    rw [hsub, trace_pow_submatrix_equiv]
  rintro ⟨P, hP⟩
  have heq : (cycleFourAdjMatrixFin8Swapped ^ 8).trace =
      (cycleFourAdjMatrixFin8Std ^ 8).trace := by
    rw [hP, unit_conj_pow_trace]
  rw [htr_swap, htr_std] at heq
  exact trace_pow_eight_adjMatrix_cycleFour_ne heq.symm

/-- **Refutation of fixed-order associated mixed-graph isomorphism on $C_4$.** The associated mixed
graphs of `cycleFourHypergraph` under the standard edge order and `swappedFinFourLinearOrder` admit
no mixed-graph isomorphism. -/
theorem isEmpty_mixedGraphIso_cycleFour_swapped :
    IsEmpty ((@associatedMixedGraph (Fin 4) (Fin 4) cycleFourHypergraph Fin.instLinearOrder).Iso
      (@associatedMixedGraph (Fin 4) (Fin 4) cycleFourHypergraph swappedFinFourLinearOrder)) := by
  refine ⟨fun ψ ↦ ?_⟩
  have hmat : ∀ p q : cycleFourHypergraph.flags,
      (@adjMatrix (Fin 4) (Fin 4) cycleFourHypergraph swappedFinFourLinearOrder) (ψ p) (ψ q) =
        adjMatrix cycleFourHypergraph p q :=
    (@adjMatrix_eq_forall_iff_mixedGraph_iso (Fin 4) (Fin 4) (Fin 4) (Fin 4)
      cycleFourHypergraph cycleFourHypergraph Fin.instLinearOrder swappedFinFourLinearOrder
      ψ.toEquiv).mpr fun p q ↦ ⟨ψ.map_digon_iff, ψ.map_arc_iff⟩
  have hsub : adjMatrix cycleFourHypergraph =
      (@adjMatrix (Fin 4) (Fin 4) cycleFourHypergraph swappedFinFourLinearOrder).submatrix
        ψ.toEquiv ψ.toEquiv := by
    ext p q; exact (hmat p q).symm
  have htr : ((adjMatrix cycleFourHypergraph) ^ 8).trace =
      ((@adjMatrix (Fin 4) (Fin 4) cycleFourHypergraph swappedFinFourLinearOrder) ^ 8).trace := by
    conv_lhs => rw [hsub]
    exact trace_pow_submatrix_equiv _ ψ.toEquiv 8
  exact trace_pow_eight_adjMatrix_cycleFour_ne htr

/-- **Refutation of fixed-order basis-bijective endomorphism intertwiner on $C_4$.** Despite
`Nonempty (HypergraphIso cycleFourHypergraph cycleFourHypergraph)`, no basis-bijective linear
isomorphism intertwines the characteristic endomorphisms of `cycleFourHypergraph` under the standard
edge order and `swappedFinFourLinearOrder`. -/
theorem not_exists_isBasisIntertwiner_cycleFour_swapped :
    ¬ ∃ f : EuclideanSpace ℂ cycleFourHypergraph.flags ≃ₗ[ℂ]
        EuclideanSpace ℂ cycleFourHypergraph.flags,
      @IsBasisIntertwiner (Fin 4) (Fin 4) (Fin 4) (Fin 4)
        cycleFourHypergraph cycleFourHypergraph
        Fin.instLinearOrder swappedFinFourLinearOrder f := by
  rw [@exists_isBasisIntertwiner_iff_nonempty_mixedGraphIso (Fin 4) (Fin 4) (Fin 4) (Fin 4)
    cycleFourHypergraph cycleFourHypergraph Fin.instLinearOrder swappedFinFourLinearOrder]
  exact not_nonempty_iff.mpr isEmpty_mixedGraphIso_cycleFour_swapped

/-- **Combined $C_4$ fixed-order counterexample.** `cycleFourHypergraph` is well-formed, simple,
linear, `2`-uniform, `2`-regular, and self-isomorphic, yet changing its edge order from standard
`Fin 4` to `swappedFinFourLinearOrder` yields non-similar $8 \times 8$ characteristic adjacency
matrices, admits no basis-bijective intertwiner, and produces non-isomorphic associated mixed
graphs. -/
theorem cycleFour_fixed_order_counterexample :
    IsWellFormed cycleFourHypergraph ∧
      IsSimple cycleFourHypergraph ∧
      IsLinear cycleFourHypergraph ∧
      cycleFourHypergraph.IsUniform 2 ∧
      cycleFourHypergraph.IsRegular 2 ∧
      Nonempty (HypergraphIso cycleFourHypergraph cycleFourHypergraph) ∧
      (¬ ∃ P : (Matrix (Fin 8) (Fin 8) ℂ)ˣ,
        cycleFourAdjMatrixFin8Swapped = P.val * cycleFourAdjMatrixFin8Std * P.inv) ∧
      (¬ ∃ f : EuclideanSpace ℂ cycleFourHypergraph.flags ≃ₗ[ℂ]
          EuclideanSpace ℂ cycleFourHypergraph.flags,
        @IsBasisIntertwiner (Fin 4) (Fin 4) (Fin 4) (Fin 4)
          cycleFourHypergraph cycleFourHypergraph
          Fin.instLinearOrder swappedFinFourLinearOrder f) ∧
      IsEmpty ((@associatedMixedGraph (Fin 4) (Fin 4) cycleFourHypergraph Fin.instLinearOrder).Iso
        (@associatedMixedGraph (Fin 4) (Fin 4) cycleFourHypergraph swappedFinFourLinearOrder)) :=
  ⟨isWellFormed_cycleFourHypergraph, isSimple_cycleFourHypergraph, isLinear_cycleFourHypergraph,
   isUniform_cycleFourHypergraph, isRegular_cycleFourHypergraph,
   ⟨HypergraphIso.refl cycleFourHypergraph⟩,
   not_exists_unit_conj_cycleFour_adjMatrix_fin8,
   not_exists_isBasisIntertwiner_cycleFour_swapped,
   isEmpty_mixedGraphIso_cycleFour_swapped⟩

end CycleFourCounterexample

end Papers.arxiv_2608_18747
