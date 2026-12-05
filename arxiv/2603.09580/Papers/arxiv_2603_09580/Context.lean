module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleks Kissinger, John van de Wetering,
   "ZX-Flow: A Flexible Criterion for Deterministic Computation with ZX-Diagrams",
   arXiv:2603.09580v1, https://arxiv.org/abs/2603.09580v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_09580.CliffordWebs
public import Papers.arxiv_2603_09580.ZXFlow

import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Set.Function

/-!
# Context Plugging, Compositional Semantics, and Local Clifford Replacement

This module provides the compositional subdiagram-gluing interface used to formalize local
ZX-calculus rewrite rules, **Theorem 4.8**, **Theorem 4.9**, **Theorem 4.11**, and
**Theorem 5.3** of Aleks Kissinger and John van de Wetering, *"ZX-Flow: A Flexible Criterion for
Deterministic Computation with ZX-Diagrams"* (`arXiv:2603.09580`):

- `PlugData D C A`: witnesses that `D : ZXDiagram n m` is obtained by plugging a subdiagram
  `A : ZXDiagram p q` into a context `C : ZXDiagram (n + q) (m + p)` along `p + q` boundary wires.
- `PlugData.eval_eq`: compositional tensor-contraction semantics, yielding
  `PlugData.eval_eq_of_sub_eval_eq` (`A.eval = B.eval → D₁.eval = D₂.eval`).
- `PlugData.pullbackC`, `PlugData.pullbackA`, `PlugData.gluePauli`: exact symplectic pullback and
  gluing of Pauli operators with 1:1 transfer of `IsPauliSemiweb`, `IsPauliWeb`, `CondParityAt`,
  `HasDefect`, and `HasPiDefect`.
- `PlugData.cliffordReplace_hasZXFlow`: local replacement of a Clifford subdiagram `A` by any
  Clifford subdiagram `B` with identical boundary web subspace (in particular, by Lemma D.1,
  any Clifford `B` with `A.eval = B.eval ≠ 0`) preserves `HasZXFlow`.
- `plugDisjoint`: constructive gluing of a context `C` and subdiagram `A` whenever `A` has
  disjoint inputs and outputs and `C`'s hole ports are disjoint.

## References

- Aleks Kissinger and John van de Wetering, *ZX-Flow: A Flexible Criterion for Deterministic
  Computation with ZX-Diagrams*, arXiv:2603.09580 (2026), Section 4.1 and Appendix D.
-/

public section

namespace Papers.arxiv_2603_09580

open InformationTheory.Coding Finset

universe u

namespace ZXDiagram

variable {n m p q : ℕ}

/-! ### 1. Context plugging witness `PlugData` -/

/-- Witness that `D : ZXDiagram n m` is the gluing of a context
`C : ZXDiagram (n + q) (m + p)` and a subdiagram `A : ZXDiagram p q`, where:
- outputs `m, ..., m + p - 1` of `C` glue to inputs `0, ..., p - 1` of `A`;
- inputs `n, ..., n + q - 1` of `C` glue to outputs `0, ..., q - 1` of `A`;
- inputs `0, ..., n - 1` and outputs `0, ..., m - 1` of `C` become the external boundary of `D`. -/
structure PlugData (D : ZXDiagram.{u} n m)
    (C : ZXDiagram.{u} (n + q) (m + p)) (A : ZXDiagram.{u} p q) where
  /-- Bijection between `C.Node ⊕ A.Node` and `D.Node`. -/
  nodeEquiv : (C.Node ⊕ A.Node) ≃ D.Node
  /-- Node types on `C` are preserved. -/
  nodeType_inl : ∀ ν, D.nodeType (nodeEquiv (.inl ν)) = C.nodeType ν
  /-- Node types on `A` are preserved. -/
  nodeType_inr : ∀ ν, D.nodeType (nodeEquiv (.inr ν)) = A.nodeType ν
  /-- Phases on `C` are preserved. -/
  phase_inl : ∀ ν, D.phase (nodeEquiv (.inl ν)) = C.phase ν
  /-- Phases on `A` are preserved. -/
  phase_inr : ∀ ν, D.phase (nodeEquiv (.inr ν)) = A.phase ν
  /-- Wire inclusion from `C` into `D`. -/
  wireC : C.Wire → D.Wire
  /-- Wire inclusion from `A` into `D`. -/
  wireA : A.Wire → D.Wire
  /-- Gluing equations on hole inputs (`C.outputs (m + i) = A.inputs i`). -/
  match_in : ∀ i : Fin p, wireC (C.outputs (Fin.natAdd m i)) = wireA (A.inputs i)
  /-- Gluing equations on hole outputs (`C.inputs (n + j) = A.outputs j`). -/
  match_out : ∀ j : Fin q, wireC (C.inputs (Fin.natAdd n j)) = wireA (A.outputs j)
  /-- External input wire identification. -/
  ext_in : ∀ i : Fin n, wireC (C.inputs (Fin.castAdd q i)) = D.inputs i
  /-- External output wire identification. -/
  ext_out : ∀ j : Fin m, wireC (C.outputs (Fin.castAdd p j)) = D.outputs j
  /-- Universal property of wire gluing: maps out of `D.Wire` correspond bijectively to matching
  pairs of maps out of `C.Wire` and `A.Wire`. -/
  wire_universal : ∀ {α : Type},
    Function.Bijective (fun (f : D.Wire → α) ↦
      (⟨(fun w ↦ f (wireC w), fun w ↦ f (wireA w)),
        ⟨fun i ↦ congrArg f (match_in i), fun j ↦ congrArg f (match_out j)⟩⟩ :
        { pair : (C.Wire → α) × (A.Wire → α) //
          (∀ i : Fin p, pair.1 (C.outputs (Fin.natAdd m i)) = pair.2 (A.inputs i)) ∧
          (∀ j : Fin q, pair.1 (C.inputs (Fin.natAdd n j)) = pair.2 (A.outputs j)) }))
  /-- Local adjacency bijection at every node of `C`. -/
  adj_inl_bij : ∀ ν : C.Node,
    Set.BijOn wireC (C.adjWires ν : Set C.Wire) (D.adjWires (nodeEquiv (.inl ν)) : Set D.Wire)
  /-- Local adjacency bijection at every node of `A`. -/
  adj_inr_bij : ∀ ν : A.Node,
    Set.BijOn wireA (A.adjWires ν : Set A.Wire) (D.adjWires (nodeEquiv (.inr ν)) : Set D.Wire)
  /-- Scalar multiplication compatibility. -/
  scalar_eq : D.scalar = C.scalar * A.scalar

namespace PlugData

variable {D : ZXDiagram.{u} n m} {C : ZXDiagram.{u} (n + q) (m + p)} {A : ZXDiagram.{u} p q}

/-- Transport a `PlugData` across a diagram isomorphism `D₁ ≃ D₂`. -/
def compIso {D₁ D₂ : ZXDiagram.{u} n m} (P : PlugData D₁ C A) (e : DiagramIso D₁ D₂) :
    PlugData D₂ C A where
  nodeEquiv := P.nodeEquiv.trans e.nodeEquiv
  nodeType_inl ν := (e.nodeType_eq _).trans (P.nodeType_inl ν)
  nodeType_inr ν := (e.nodeType_eq _).trans (P.nodeType_inr ν)
  phase_inl ν := (e.phase_eq _).trans (P.phase_inl ν)
  phase_inr ν := (e.phase_eq _).trans (P.phase_inr ν)
  wireC w := e.wireEquiv (P.wireC w)
  wireA w := e.wireEquiv (P.wireA w)
  match_in i := congrArg e.wireEquiv (P.match_in i)
  match_out j := congrArg e.wireEquiv (P.match_out j)
  ext_in i := (congrArg e.wireEquiv (P.ext_in i)).trans (e.inputs_eq i)
  ext_out j := (congrArg e.wireEquiv (P.ext_out j)).trans (e.outputs_eq j)
  wire_universal {α} := by
    have hcomp : (fun (f : D₂.Wire → α) ↦
        (⟨(fun w ↦ f (e.wireEquiv (P.wireC w)), fun w ↦ f (e.wireEquiv (P.wireA w))),
          ⟨fun i ↦ congrArg (fun x ↦ f (e.wireEquiv x)) (P.match_in i),
           fun j ↦ congrArg (fun x ↦ f (e.wireEquiv x)) (P.match_out j)⟩⟩ :
          { pair : (C.Wire → α) × (A.Wire → α) //
            (∀ i : Fin p, pair.1 (C.outputs (Fin.natAdd m i)) = pair.2 (A.inputs i)) ∧
            (∀ j : Fin q, pair.1 (C.inputs (Fin.natAdd n j)) = pair.2 (A.outputs j)) })) =
        (fun (g : D₁.Wire → α) ↦
          (⟨(fun w ↦ g (P.wireC w), fun w ↦ g (P.wireA w)),
            ⟨fun i ↦ congrArg g (P.match_in i), fun j ↦ congrArg g (P.match_out j)⟩⟩)) ∘
        (fun (f : D₂.Wire → α) (w : D₁.Wire) ↦ f (e.wireEquiv w)) := rfl
    rw [hcomp]
    exact P.wire_universal.comp (Equiv.arrowCongr e.wireEquiv.symm (Equiv.refl α)).bijective
  adj_inl_bij ν := by
    have he : Set.BijOn e.wireEquiv (D₁.adjWires (P.nodeEquiv (.inl ν)) : Set D₁.Wire)
        (D₂.adjWires (e.nodeEquiv (P.nodeEquiv (.inl ν))) : Set D₂.Wire) := by
      refine ⟨fun w hw ↦ ?_, e.wireEquiv.injective.injOn, fun w hw ↦ ?_⟩
      · simp only [Finset.mem_coe, mem_adjWires_iff] at hw ⊢
        exact (e.adj_iff _ _).mp hw
      · simp only [Finset.mem_coe, mem_adjWires_iff] at hw
        refine ⟨e.wireEquiv.symm w, ?_, e.wireEquiv.apply_symm_apply w⟩
        simp only [Finset.mem_coe, mem_adjWires_iff]
        exact (e.adj_iff _ _).mpr (by simpa using hw)
    exact he.comp (P.adj_inl_bij ν)
  adj_inr_bij ν := by
    have he : Set.BijOn e.wireEquiv (D₁.adjWires (P.nodeEquiv (.inr ν)) : Set D₁.Wire)
        (D₂.adjWires (e.nodeEquiv (P.nodeEquiv (.inr ν))) : Set D₂.Wire) := by
      refine ⟨fun w hw ↦ ?_, e.wireEquiv.injective.injOn, fun w hw ↦ ?_⟩
      · simp only [Finset.mem_coe, mem_adjWires_iff] at hw ⊢
        exact (e.adj_iff _ _).mp hw
      · simp only [Finset.mem_coe, mem_adjWires_iff] at hw
        refine ⟨e.wireEquiv.symm w, ?_, e.wireEquiv.apply_symm_apply w⟩
        simp only [Finset.mem_coe, mem_adjWires_iff]
        exact (e.adj_iff _ _).mpr (by simpa using hw)
    exact he.comp (P.adj_inr_bij ν)
  scalar_eq := e.scalar_eq.symm.trans P.scalar_eq

/-- Finset image of `C.adjWires ν` under `P.wireC` equals `D.adjWires (P.nodeEquiv (.inl ν))`. -/
theorem image_adjWires_inl (P : PlugData D C A) (ν : C.Node) :
    (C.adjWires ν).image P.wireC = D.adjWires (P.nodeEquiv (.inl ν)) := by
  ext w
  simp only [Finset.mem_image]
  have hbij := P.adj_inl_bij ν
  constructor
  · rintro ⟨w', hw', rfl⟩; exact hbij.mapsTo hw'
  · intro hw; obtain ⟨w', hw', rfl⟩ := hbij.surjOn hw; exact ⟨w', hw', rfl⟩

/-- Finset image of `A.adjWires ν` under `P.wireA` equals `D.adjWires (P.nodeEquiv (.inr ν))`. -/
theorem image_adjWires_inr (P : PlugData D C A) (ν : A.Node) :
    (A.adjWires ν).image P.wireA = D.adjWires (P.nodeEquiv (.inr ν)) := by
  ext w
  simp only [Finset.mem_image]
  have hbij := P.adj_inr_bij ν
  constructor
  · rintro ⟨w', hw', rfl⟩; exact hbij.mapsTo hw'
  · intro hw; obtain ⟨w', hw', rfl⟩ := hbij.surjOn hw; exact ⟨w', hw', rfl⟩

/-- Local amplitude compatibility on nodes of `C`. -/
theorem localAmp_inl (P : PlugData D C A) (ν : C.Node) (c : D.Wire → ZMod 2) :
    D.localAmp (P.nodeEquiv (.inl ν)) c = C.localAmp ν (fun w ↦ c (P.wireC w)) := by
  have hbij := P.adj_inl_bij ν
  have himg := P.image_adjWires_inl ν
  have hcard : (D.adjWires (P.nodeEquiv (.inl ν))).card = (C.adjWires ν).card := by
    rw [← himg, Finset.card_image_of_injOn hbij.injOn]
  cases ht : C.nodeType ν
  · have htD : D.nodeType (P.nodeEquiv (.inl ν)) = .Z := (P.nodeType_inl ν).trans ht
    rw [D.localAmp_Z htD, C.localAmp_Z ht, P.phase_inl ν, ← himg]
    have h0 : (∀ w ∈ (C.adjWires ν).image P.wireC, c w = 0) ↔
        ∀ w ∈ C.adjWires ν, c (P.wireC w) = 0 := by simp
    have h1 : (∀ w ∈ (C.adjWires ν).image P.wireC, c w = 1) ↔
        ∀ w ∈ C.adjWires ν, c (P.wireC w) = 1 := by simp
    simp only [h0, h1]
  · have htD : D.nodeType (P.nodeEquiv (.inl ν)) = .X := (P.nodeType_inl ν).trans ht
    rw [D.localAmp_X htD, C.localAmp_X ht, hcard, P.phase_inl ν, ← himg,
      Finset.sum_image (fun x hx y hy h ↦ hbij.injOn hx hy h)]
  · have htD : D.nodeType (P.nodeEquiv (.inl ν)) = .H := (P.nodeType_inl ν).trans ht
    obtain ⟨w₁, w₂, hne, hpair⟩ := C.exists_pair_adj_H ((C.isHGate_iff ν).mpr ht)
    have hw₁ : w₁ ∈ C.adjWires ν := by rw [hpair]; simp
    have hw₂ : w₂ ∈ C.adjWires ν := by rw [hpair]; simp
    have hne' : P.wireC w₁ ≠ P.wireC w₂ := fun h ↦ hne (hbij.injOn hw₁ hw₂ h)
    have hpair' : D.adjWires (P.nodeEquiv (.inl ν)) = {P.wireC w₁, P.wireC w₂} := by
      rw [← himg, hpair, Finset.image_insert, Finset.image_singleton]
    rw [D.localAmp_H_pair htD hne' hpair', C.localAmp_H_pair ht hne hpair]

/-- Local amplitude compatibility on nodes of `A`. -/
theorem localAmp_inr (P : PlugData D C A) (ν : A.Node) (c : D.Wire → ZMod 2) :
    D.localAmp (P.nodeEquiv (.inr ν)) c = A.localAmp ν (fun w ↦ c (P.wireA w)) := by
  have hbij := P.adj_inr_bij ν
  have himg := P.image_adjWires_inr ν
  have hcard : (D.adjWires (P.nodeEquiv (.inr ν))).card = (A.adjWires ν).card := by
    rw [← himg, Finset.card_image_of_injOn hbij.injOn]
  cases ht : A.nodeType ν
  · have htD : D.nodeType (P.nodeEquiv (.inr ν)) = .Z := (P.nodeType_inr ν).trans ht
    rw [D.localAmp_Z htD, A.localAmp_Z ht, P.phase_inr ν, ← himg]
    have h0 : (∀ w ∈ (A.adjWires ν).image P.wireA, c w = 0) ↔
        ∀ w ∈ A.adjWires ν, c (P.wireA w) = 0 := by simp
    have h1 : (∀ w ∈ (A.adjWires ν).image P.wireA, c w = 1) ↔
        ∀ w ∈ A.adjWires ν, c (P.wireA w) = 1 := by simp
    simp only [h0, h1]
  · have htD : D.nodeType (P.nodeEquiv (.inr ν)) = .X := (P.nodeType_inr ν).trans ht
    rw [D.localAmp_X htD, A.localAmp_X ht, hcard, P.phase_inr ν, ← himg,
      Finset.sum_image (fun x hx y hy h ↦ hbij.injOn hx hy h)]
  · have htD : D.nodeType (P.nodeEquiv (.inr ν)) = .H := (P.nodeType_inr ν).trans ht
    obtain ⟨w₁, w₂, hne, hpair⟩ := A.exists_pair_adj_H ((A.isHGate_iff ν).mpr ht)
    have hw₁ : w₁ ∈ A.adjWires ν := by rw [hpair]; simp
    have hw₂ : w₂ ∈ A.adjWires ν := by rw [hpair]; simp
    have hne' : P.wireA w₁ ≠ P.wireA w₂ := fun h ↦ hne (hbij.injOn hw₁ hw₂ h)
    have hpair' : D.adjWires (P.nodeEquiv (.inr ν)) = {P.wireA w₁, P.wireA w₂} := by
      rw [← himg, hpair, Finset.image_insert, Finset.image_singleton]
    rw [D.localAmp_H_pair htD hne' hpair', A.localAmp_H_pair ht hne hpair]

/-- **Compositional semantics of context plugging**: `⟦D⟧` is the contraction of `⟦C⟧` with
`⟦A⟧` along the `p + q` hole wires. -/
theorem eval_eq (P : PlugData D C A) (y : Fin m → ZMod 2) (x : Fin n → ZMod 2) :
    D.eval y x = ∑ u : Fin p → ZMod 2, ∑ v : Fin q → ZMod 2,
      C.eval (Fin.addCases y u) (Fin.addCases x v) * A.eval v u := by
  classical
  let eW := Equiv.ofBijective _ (P.wire_universal (α := ZMod 2))
  have hprod : ∀ c : D.Wire → ZMod 2,
      (∏ ν : D.Node, D.localAmp ν c) =
        (∏ ν : C.Node, C.localAmp ν (fun w ↦ c (P.wireC w))) *
        (∏ ν : A.Node, A.localAmp ν (fun w ↦ c (P.wireA w))) := by
    intro c
    rw [← Fintype.prod_equiv P.nodeEquiv (fun z ↦ D.localAmp (P.nodeEquiv z) c)
      (fun ν ↦ D.localAmp ν c) (fun _ ↦ rfl), Fintype.prod_sum_type]
    congr 1
    · exact Finset.prod_congr rfl fun ν _ ↦ P.localAmp_inl ν c
    · exact Finset.prod_congr rfl fun ν _ ↦ P.localAmp_inr ν c
  -- Expand the RHS double sum over `(u, v)` and `(cC, cA)`.
  have hRHS : (∑ u : Fin p → ZMod 2, ∑ v : Fin q → ZMod 2,
      C.eval (Fin.addCases y u) (Fin.addCases x v) * A.eval v u) =
      (C.scalar * A.scalar) *
        ∑ pair : (C.Wire → ZMod 2) × (A.Wire → ZMod 2),
          if ((∀ i : Fin n, pair.1 (C.inputs (Fin.castAdd q i)) = x i) ∧
              (∀ j : Fin m, pair.1 (C.outputs (Fin.castAdd p j)) = y j) ∧
              (∀ i : Fin p, pair.1 (C.outputs (Fin.natAdd m i)) = pair.2 (A.inputs i)) ∧
              (∀ j : Fin q, pair.1 (C.inputs (Fin.natAdd n j)) = pair.2 (A.outputs j)))
          then (∏ ν : C.Node, C.localAmp ν pair.1) * (∏ ν : A.Node, A.localAmp ν pair.2)
          else 0 := by
    simp only [ZXDiagram.eval_apply]
    have hfact : ∀ (u : Fin p → ZMod 2) (v : Fin q → ZMod 2),
        (C.scalar * ∑ cC, if (∀ i, cC (C.inputs i) = Fin.addCases x v i) ∧
            (∀ j, cC (C.outputs j) = Fin.addCases y u j)
            then ∏ ν, C.localAmp ν cC else 0) *
        (A.scalar * ∑ cA, if (∀ i, cA (A.inputs i) = u i) ∧ (∀ j, cA (A.outputs j) = v j)
            then ∏ ν, A.localAmp ν cA else 0) =
        (C.scalar * A.scalar) * ∑ pair : (C.Wire → ZMod 2) × (A.Wire → ZMod 2),
          if ((∀ i, pair.1 (C.inputs i) = Fin.addCases x v i) ∧
              (∀ j, pair.1 (C.outputs j) = Fin.addCases y u j) ∧
              (∀ i, pair.2 (A.inputs i) = u i) ∧
              (∀ j, pair.2 (A.outputs j) = v j))
          then (∏ ν, C.localAmp ν pair.1) * (∏ ν, A.localAmp ν pair.2) else 0 := by
      intro u v
      rw [mul_mul_mul_comm, Finset.sum_mul_sum, ← Fintype.sum_prod_type']
      congr 1; refine Finset.sum_congr rfl fun ⟨cC, cA⟩ _ ↦ ?_
      split_ifs <;> simp_all
    simp_rw [hfact, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    have hswap : (∑ v : Fin q → ZMod 2, ∑ u : Fin p → ZMod 2,
        ∑ pair : (C.Wire → ZMod 2) × (A.Wire → ZMod 2),
          if ((∀ i, pair.1 (C.inputs i) = Fin.addCases x v i) ∧
              (∀ j, pair.1 (C.outputs j) = Fin.addCases y u j) ∧
              (∀ i, pair.2 (A.inputs i) = u i) ∧
              (∀ j, pair.2 (A.outputs j) = v j))
          then (∏ ν, C.localAmp ν pair.1) * (∏ ν, A.localAmp ν pair.2) else 0) =
        ∑ pair : (C.Wire → ZMod 2) × (A.Wire → ZMod 2),
          ∑ v : Fin q → ZMod 2, ∑ u : Fin p → ZMod 2,
            if ((∀ i, pair.1 (C.inputs i) = Fin.addCases x v i) ∧
                (∀ j, pair.1 (C.outputs j) = Fin.addCases y u j) ∧
                (∀ i, pair.2 (A.inputs i) = u i) ∧
                (∀ j, pair.2 (A.outputs j) = v j))
            then (∏ ν, C.localAmp ν pair.1) * (∏ ν, A.localAmp ν pair.2) else 0 := by
      have h1 : ∀ v : Fin q → ZMod 2,
          (∑ u : Fin p → ZMod 2, ∑ pair : (C.Wire → ZMod 2) × (A.Wire → ZMod 2),
            if ((∀ i, pair.1 (C.inputs i) = Fin.addCases x v i) ∧
                (∀ j, pair.1 (C.outputs j) = Fin.addCases y u j) ∧
                (∀ i, pair.2 (A.inputs i) = u i) ∧
                (∀ j, pair.2 (A.outputs j) = v j))
            then (∏ ν, C.localAmp ν pair.1) * (∏ ν, A.localAmp ν pair.2) else 0) =
          ∑ pair : (C.Wire → ZMod 2) × (A.Wire → ZMod 2), ∑ u : Fin p → ZMod 2,
            if ((∀ i, pair.1 (C.inputs i) = Fin.addCases x v i) ∧
                (∀ j, pair.1 (C.outputs j) = Fin.addCases y u j) ∧
                (∀ i, pair.2 (A.inputs i) = u i) ∧
                (∀ j, pair.2 (A.outputs j) = v j))
            then (∏ ν, C.localAmp ν pair.1) * (∏ ν, A.localAmp ν pair.2) else 0 :=
        fun _ ↦ Finset.sum_comm
      simp_rw [h1]
      exact Finset.sum_comm
    rw [hswap]
    refine Finset.sum_congr rfl fun ⟨cC, cA⟩ _ ↦ ?_
    let u₀ : Fin p → ZMod 2 := fun i ↦ cA (A.inputs i)
    let v₀ : Fin q → ZMod 2 := fun j ↦ cA (A.outputs j)
    rw [Fintype.sum_eq_single v₀, Fintype.sum_eq_single u₀]
    · refine if_congr ?_ rfl rfl
      constructor
      · rintro ⟨hI, hO, _, _⟩
        refine ⟨fun i ↦ ?_, fun j ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩
        · simpa [Fin.addCases_left] using hI (Fin.castAdd q i)
        · simpa [Fin.addCases_left] using hO (Fin.castAdd p j)
        · simpa [Fin.addCases_right, u₀] using hO (Fin.natAdd m i)
        · simpa [Fin.addCases_right, v₀] using hI (Fin.natAdd n j)
      · rintro ⟨hIx, hOy, hmu, hmv⟩
        refine ⟨fun k ↦ ?_, fun k ↦ ?_, fun _ ↦ rfl, fun _ ↦ rfl⟩
        · refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
          · simpa [Fin.addCases_left] using hIx i
          · simpa [Fin.addCases_right, v₀] using hmv j
        · refine Fin.addCases (fun j ↦ ?_) (fun i ↦ ?_) k
          · simpa [Fin.addCases_left] using hOy j
          · simpa [Fin.addCases_right, u₀] using hmu i
    · intro u hu
      rw [ite_eq_right_iff.mpr fun h ↦ (hu (funext fun i ↦ (h.2.2.1 i).symm)).elim]
    · intro v hv
      refine Finset.sum_eq_zero fun u _ ↦ ?_
      rw [ite_eq_right_iff.mpr fun h ↦ (hv (funext fun j ↦ (h.2.2.2 j).symm)).elim]
  rw [hRHS, ZXDiagram.eval_apply, P.scalar_eq]
  congr 1
  rw [Fintype.sum_equiv eW
    (fun c ↦ if (∀ i, c (D.inputs i) = x i) ∧ (∀ j, c (D.outputs j) = y j) then
        ∏ ν, D.localAmp ν c else 0)
    (fun s ↦ if (∀ i, s.1.1 (C.inputs (Fin.castAdd q i)) = x i) ∧
        (∀ j, s.1.1 (C.outputs (Fin.castAdd p j)) = y j) then
        (∏ ν, C.localAmp ν s.1.1) * (∏ ν, A.localAmp ν s.1.2) else 0)
    (fun c ↦ by
      simp only [eW, Equiv.ofBijective_apply, hprod c, P.ext_in, P.ext_out])]
  have hsub :
      (∑ s : { pair : (C.Wire → ZMod 2) × (A.Wire → ZMod 2) //
          (∀ i : Fin p, pair.1 (C.outputs (Fin.natAdd m i)) = pair.2 (A.inputs i)) ∧
          (∀ j : Fin q, pair.1 (C.inputs (Fin.natAdd n j)) = pair.2 (A.outputs j)) },
        if (∀ i, s.1.1 (C.inputs (Fin.castAdd q i)) = x i) ∧
            (∀ j, s.1.1 (C.outputs (Fin.castAdd p j)) = y j) then
          (∏ ν, C.localAmp ν s.1.1) * (∏ ν, A.localAmp ν s.1.2) else 0) =
      ∑ pair ∈ Finset.univ.filter (fun pair : (C.Wire → ZMod 2) × (A.Wire → ZMod 2) ↦
          (∀ i : Fin p, pair.1 (C.outputs (Fin.natAdd m i)) = pair.2 (A.inputs i)) ∧
          (∀ j : Fin q, pair.1 (C.inputs (Fin.natAdd n j)) = pair.2 (A.outputs j))),
        if (∀ i, pair.1 (C.inputs (Fin.castAdd q i)) = x i) ∧
            (∀ j, pair.1 (C.outputs (Fin.castAdd p j)) = y j) then
          (∏ ν, C.localAmp ν pair.1) * (∏ ν, A.localAmp ν pair.2) else 0 := by
    refine Finset.sum_bij (fun s _ ↦ s.1)
      (fun s _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, s.2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun pair hp ↦ ⟨⟨pair, (Finset.mem_filter.mp hp).2⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ ↦ rfl)
  rw [hsub, Finset.sum_filter]
  refine Finset.sum_congr rfl fun pair _ ↦ ?_
  split_ifs <;> tauto

/-- Replacing a subdiagram `A` by any semantically equal subdiagram `B` inside the same context
preserves `eval`. -/
theorem eval_eq_of_sub_eval_eq {D₁ D₂ : ZXDiagram.{u} n m} {B : ZXDiagram.{u} p q}
    (P₁ : PlugData D₁ C A) (P₂ : PlugData D₂ C B) (hAB : A.eval = B.eval) :
    D₁.eval = D₂.eval := by
  ext y x
  rw [P₁.eval_eq y x, P₂.eval_eq y x, hAB]

/-! ### 2. Pullback and gluing of Pauli operators across `PlugData` -/

/-- Pull back a Pauli operator `w` on `D` to a Hermitian Pauli operator on `C`. -/
def pullbackC (P : PlugData D C A) (w : PauliOp D.Wire) : PauliOp C.Wire :=
  PauliOp.ofLocalFactors 0 fun e ↦ w.symplecticVec (P.wireC e)

/-- Pull back a Pauli operator `w` on `D` to a Hermitian Pauli operator on `A`. -/
def pullbackA (P : PlugData D C A) (w : PauliOp D.Wire) : PauliOp A.Wire :=
  PauliOp.ofLocalFactors 0 fun e ↦ w.symplecticVec (P.wireA e)

/-- Symplectic vector of `P.pullbackC w`. -/
theorem symplecticVec_pullbackC (P : PlugData D C A) (w : PauliOp D.Wire) (e : C.Wire) :
    (P.pullbackC w).symplecticVec e = w.symplecticVec (P.wireC e) := by
  simp [pullbackC, PauliOp.symplecticVec_apply]

/-- Symplectic vector of `P.pullbackA w`. -/
theorem symplecticVec_pullbackA (P : PlugData D C A) (w : PauliOp D.Wire) (e : A.Wire) :
    (P.pullbackA w).symplecticVec e = w.symplecticVec (P.wireA e) := by
  simp [pullbackA, PauliOp.symplecticVec_apply]

/-- `pullbackC` and `pullbackA` match on the hole boundary. -/
theorem pullback_match_in (P : PlugData D C A) (w : PauliOp D.Wire) (i : Fin p) :
    (P.pullbackC w).symplecticVec (C.outputs (Fin.natAdd m i)) =
      (P.pullbackA w).symplecticVec (A.inputs i) := by
  rw [symplecticVec_pullbackC, symplecticVec_pullbackA, P.match_in i]

/-- `pullbackC` and `pullbackA` match on the hole output boundary. -/
theorem pullback_match_out (P : PlugData D C A) (w : PauliOp D.Wire) (j : Fin q) :
    (P.pullbackC w).symplecticVec (C.inputs (Fin.natAdd n j)) =
      (P.pullbackA w).symplecticVec (A.outputs j) := by
  rw [symplecticVec_pullbackC, symplecticVec_pullbackA, P.match_out j]

/-- Glue matching Pauli operators `wC` on `C` and `wA` on `A` into a Hermitian Pauli operator on
`D`. -/
noncomputable def gluePauli (P : PlugData D C A) (wC : PauliOp C.Wire) (wA : PauliOp A.Wire)
    (hIn : ∀ i : Fin p, wC.symplecticVec (C.outputs (Fin.natAdd m i)) =
      wA.symplecticVec (A.inputs i))
    (hOut : ∀ j : Fin q, wC.symplecticVec (C.inputs (Fin.natAdd n j)) =
      wA.symplecticVec (A.outputs j)) : PauliOp D.Wire :=
  let e := Equiv.ofBijective _ (P.wire_universal (α := ZMod 2 × ZMod 2))
  PauliOp.ofLocalFactors 0 (e.symm ⟨(wC.symplecticVec, wA.symplecticVec), ⟨hIn, hOut⟩⟩)

/-- Pulling back `gluePauli` to `C` recovers `wC.symplecticVec`. -/
theorem symplecticVec_gluePauli_wireC (P : PlugData D C A) (wC : PauliOp C.Wire)
    (wA : PauliOp A.Wire)
    (hIn : ∀ i : Fin p, wC.symplecticVec (C.outputs (Fin.natAdd m i)) =
      wA.symplecticVec (A.inputs i))
    (hOut : ∀ j : Fin q, wC.symplecticVec (C.inputs (Fin.natAdd n j)) =
      wA.symplecticVec (A.outputs j)) (e : C.Wire) :
    (P.gluePauli wC wA hIn hOut).symplecticVec (P.wireC e) = wC.symplecticVec e := by
  let eqv := Equiv.ofBijective _ (P.wire_universal (α := ZMod 2 × ZMod 2))
  have hspec := eqv.apply_symm_apply ⟨(wC.symplecticVec, wA.symplecticVec), ⟨hIn, hOut⟩⟩
  have hfst := congrFun (congrArg (fun x ↦ x.1.1) hspec) e
  rw [gluePauli, PauliOp.symplecticVec_ofLocalFactors]
  exact hfst

/-- Pulling back `gluePauli` to `A` recovers `wA.symplecticVec`. -/
theorem symplecticVec_gluePauli_wireA (P : PlugData D C A) (wC : PauliOp C.Wire)
    (wA : PauliOp A.Wire)
    (hIn : ∀ i : Fin p, wC.symplecticVec (C.outputs (Fin.natAdd m i)) =
      wA.symplecticVec (A.inputs i))
    (hOut : ∀ j : Fin q, wC.symplecticVec (C.inputs (Fin.natAdd n j)) =
      wA.symplecticVec (A.outputs j)) (e : A.Wire) :
    (P.gluePauli wC wA hIn hOut).symplecticVec (P.wireA e) = wA.symplecticVec e := by
  let eqv := Equiv.ofBijective _ (P.wire_universal (α := ZMod 2 × ZMod 2))
  have hspec := eqv.apply_symm_apply ⟨(wC.symplecticVec, wA.symplecticVec), ⟨hIn, hOut⟩⟩
  have hsnd := congrFun (congrArg (fun x ↦ x.1.2) hspec) e
  rw [gluePauli, PauliOp.symplecticVec_ofLocalFactors]
  exact hsnd

/-! ### 3. Transfer of local semiweb, parity, defect, and `π`-defect predicates -/

private theorem hasSameSupport_inl_iff (P : PlugData D C A) (ν : C.Node) (w : PauliOp D.Wire)
    (e : C.Wire) :
    D.hasSameSupport (P.nodeEquiv (.inl ν)) w (P.wireC e) ↔
      C.hasSameSupport ν (P.pullbackC w) e := by
  cases ht : C.nodeType ν
  · have htD : D.nodeType (P.nodeEquiv (.inl ν)) = .Z := (P.nodeType_inl ν).trans ht
    rw [D.hasSameSupport_Z htD, C.hasSameSupport_Z ht, hasZSupport_iff_ne_zero,
      hasZSupport_iff_ne_zero]
    simp [pullbackC, PauliOp.symplecticVec_apply]
  · have htD : D.nodeType (P.nodeEquiv (.inl ν)) = .X := (P.nodeType_inl ν).trans ht
    rw [D.hasSameSupport_X htD, C.hasSameSupport_X ht, hasXSupport_iff_ne_zero,
      hasXSupport_iff_ne_zero]
    simp [pullbackC, PauliOp.symplecticVec_apply]
  · have htD : D.nodeType (P.nodeEquiv (.inl ν)) = .H := (P.nodeType_inl ν).trans ht
    rw [D.hasSameSupport_H htD, C.hasSameSupport_H ht]

private theorem hasOppSupport_inl_iff (P : PlugData D C A) (ν : C.Node) (w : PauliOp D.Wire)
    (e : C.Wire) :
    D.hasOppSupport (P.nodeEquiv (.inl ν)) w (P.wireC e) ↔
      C.hasOppSupport ν (P.pullbackC w) e := by
  cases ht : C.nodeType ν
  · have htD : D.nodeType (P.nodeEquiv (.inl ν)) = .Z := (P.nodeType_inl ν).trans ht
    rw [D.hasOppSupport_Z htD, C.hasOppSupport_Z ht, hasXSupport_iff_ne_zero,
      hasXSupport_iff_ne_zero]
    simp [pullbackC, PauliOp.symplecticVec_apply]
  · have htD : D.nodeType (P.nodeEquiv (.inl ν)) = .X := (P.nodeType_inl ν).trans ht
    rw [D.hasOppSupport_X htD, C.hasOppSupport_X ht, hasZSupport_iff_ne_zero,
      hasZSupport_iff_ne_zero]
    simp [pullbackC, PauliOp.symplecticVec_apply]
  · have htD : D.nodeType (P.nodeEquiv (.inl ν)) = .H := (P.nodeType_inl ν).trans ht
    rw [D.hasOppSupport_H htD, C.hasOppSupport_H ht]

private theorem hasSameSupport_inr_iff (P : PlugData D C A) (ν : A.Node) (w : PauliOp D.Wire)
    (e : A.Wire) :
    D.hasSameSupport (P.nodeEquiv (.inr ν)) w (P.wireA e) ↔
      A.hasSameSupport ν (P.pullbackA w) e := by
  cases ht : A.nodeType ν
  · have htD : D.nodeType (P.nodeEquiv (.inr ν)) = .Z := (P.nodeType_inr ν).trans ht
    rw [D.hasSameSupport_Z htD, A.hasSameSupport_Z ht, hasZSupport_iff_ne_zero,
      hasZSupport_iff_ne_zero]
    simp [pullbackA, PauliOp.symplecticVec_apply]
  · have htD : D.nodeType (P.nodeEquiv (.inr ν)) = .X := (P.nodeType_inr ν).trans ht
    rw [D.hasSameSupport_X htD, A.hasSameSupport_X ht, hasXSupport_iff_ne_zero,
      hasXSupport_iff_ne_zero]
    simp [pullbackA, PauliOp.symplecticVec_apply]
  · have htD : D.nodeType (P.nodeEquiv (.inr ν)) = .H := (P.nodeType_inr ν).trans ht
    rw [D.hasSameSupport_H htD, A.hasSameSupport_H ht]

private theorem hasOppSupport_inr_iff (P : PlugData D C A) (ν : A.Node) (w : PauliOp D.Wire)
    (e : A.Wire) :
    D.hasOppSupport (P.nodeEquiv (.inr ν)) w (P.wireA e) ↔
      A.hasOppSupport ν (P.pullbackA w) e := by
  cases ht : A.nodeType ν
  · have htD : D.nodeType (P.nodeEquiv (.inr ν)) = .Z := (P.nodeType_inr ν).trans ht
    rw [D.hasOppSupport_Z htD, A.hasOppSupport_Z ht, hasXSupport_iff_ne_zero,
      hasXSupport_iff_ne_zero]
    simp [pullbackA, PauliOp.symplecticVec_apply]
  · have htD : D.nodeType (P.nodeEquiv (.inr ν)) = .X := (P.nodeType_inr ν).trans ht
    rw [D.hasOppSupport_X htD, A.hasOppSupport_X ht, hasZSupport_iff_ne_zero,
      hasZSupport_iff_ne_zero]
    simp [pullbackA, PauliOp.symplecticVec_apply]
  · have htD : D.nodeType (P.nodeEquiv (.inr ν)) = .H := (P.nodeType_inr ν).trans ht
    rw [D.hasOppSupport_H htD, A.hasOppSupport_H ht]

/-- `IsPauliSemiweb` decomposes 1:1 across `PlugData`. -/
theorem isPauliSemiweb_iff (P : PlugData D C A) (w : PauliOp D.Wire) :
    D.IsPauliSemiweb w ↔ C.IsPauliSemiweb (P.pullbackC w) ∧ A.IsPauliSemiweb (P.pullbackA w) := by
  rw [D.isPauliSemiweb_iff_conds, C.isPauliSemiweb_iff_conds, A.isPauliSemiweb_iff_conds,
    D.condH_iff, C.condH_iff, A.condH_iff, D.condAllOrNothing_iff, C.condAllOrNothing_iff,
    A.condAllOrNothing_iff]
  have hH_inl : ∀ h : C.Node,
      (∀ w₁ w₂, D.IsHGate (P.nodeEquiv (.inl h)) → w₁ ≠ w₂ →
          D.adjWires (P.nodeEquiv (.inl h)) = {w₁, w₂} →
          w.xVec w₁ = w.zVec w₂ ∧ w.zVec w₁ = w.xVec w₂) ↔
      (∀ w₁ w₂, C.IsHGate h → w₁ ≠ w₂ → C.adjWires h = {w₁, w₂} →
          (P.pullbackC w).xVec w₁ = (P.pullbackC w).zVec w₂ ∧
          (P.pullbackC w).zVec w₁ = (P.pullbackC w).xVec w₂) := by
    intro h
    have hbij := P.adj_inl_bij h
    have himg := P.image_adjWires_inl h
    have hh_iff : D.IsHGate (P.nodeEquiv (.inl h)) ↔ C.IsHGate h := by
      rw [D.isHGate_iff, C.isHGate_iff, P.nodeType_inl h]
    constructor
    · intro hd w₁ w₂ hh hne hpair
      have hw₁ : w₁ ∈ C.adjWires h := by rw [hpair]; simp
      have hw₂ : w₂ ∈ C.adjWires h := by rw [hpair]; simp
      have hne' : P.wireC w₁ ≠ P.wireC w₂ := fun heq ↦ hne (hbij.injOn hw₁ hw₂ heq)
      have hpair' : D.adjWires (P.nodeEquiv (.inl h)) = {P.wireC w₁, P.wireC w₂} := by
        rw [← himg, hpair, Finset.image_insert, Finset.image_singleton]
      simpa [pullbackC, PauliOp.symplecticVec_apply] using hd _ _ (hh_iff.mpr hh) hne' hpair'
    · intro hc w₁ w₂ hh hne hpair
      have hw₁D : w₁ ∈ (D.adjWires (P.nodeEquiv (.inl h)) : Set D.Wire) := by
        rw [Finset.mem_coe, hpair]; simp
      have hw₂D : w₂ ∈ (D.adjWires (P.nodeEquiv (.inl h)) : Set D.Wire) := by
        rw [Finset.mem_coe, hpair]; simp
      obtain ⟨e₁, he₁, rfl⟩ := hbij.surjOn hw₁D
      obtain ⟨e₂, he₂, rfl⟩ := hbij.surjOn hw₂D
      have hnee : e₁ ≠ e₂ := fun heq ↦ hne (congrArg P.wireC heq)
      have hpairC : C.adjWires h = {e₁, e₂} := by
        ext e; constructor
        · intro he
          have hm : P.wireC e ∈ ({P.wireC e₁, P.wireC e₂} : Finset D.Wire) := by
            rw [← hpair, ← himg]; exact Finset.mem_image_of_mem _ he
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
          rcases hm with h1 | h2
          · exact .inl (hbij.injOn he he₁ h1)
          · exact .inr (hbij.injOn he he₂ h2)
        · intro he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
          rcases he with rfl | rfl; exacts [he₁, he₂]
      simpa [pullbackC, PauliOp.symplecticVec_apply] using hc e₁ e₂ (hh_iff.mp hh) hnee hpairC
  have hH_inr : ∀ h : A.Node,
      (∀ w₁ w₂, D.IsHGate (P.nodeEquiv (.inr h)) → w₁ ≠ w₂ →
          D.adjWires (P.nodeEquiv (.inr h)) = {w₁, w₂} →
          w.xVec w₁ = w.zVec w₂ ∧ w.zVec w₁ = w.xVec w₂) ↔
      (∀ w₁ w₂, A.IsHGate h → w₁ ≠ w₂ → A.adjWires h = {w₁, w₂} →
          (P.pullbackA w).xVec w₁ = (P.pullbackA w).zVec w₂ ∧
          (P.pullbackA w).zVec w₁ = (P.pullbackA w).xVec w₂) := by
    intro h
    have hbij := P.adj_inr_bij h
    have himg := P.image_adjWires_inr h
    have hh_iff : D.IsHGate (P.nodeEquiv (.inr h)) ↔ A.IsHGate h := by
      rw [D.isHGate_iff, A.isHGate_iff, P.nodeType_inr h]
    constructor
    · intro hd w₁ w₂ hh hne hpair
      have hw₁ : w₁ ∈ A.adjWires h := by rw [hpair]; simp
      have hw₂ : w₂ ∈ A.adjWires h := by rw [hpair]; simp
      have hne' : P.wireA w₁ ≠ P.wireA w₂ := fun heq ↦ hne (hbij.injOn hw₁ hw₂ heq)
      have hpair' : D.adjWires (P.nodeEquiv (.inr h)) = {P.wireA w₁, P.wireA w₂} := by
        rw [← himg, hpair, Finset.image_insert, Finset.image_singleton]
      simpa [pullbackA, PauliOp.symplecticVec_apply] using hd _ _ (hh_iff.mpr hh) hne' hpair'
    · intro ha w₁ w₂ hh hne hpair
      have hw₁D : w₁ ∈ (D.adjWires (P.nodeEquiv (.inr h)) : Set D.Wire) := by
        rw [Finset.mem_coe, hpair]; simp
      have hw₂D : w₂ ∈ (D.adjWires (P.nodeEquiv (.inr h)) : Set D.Wire) := by
        rw [Finset.mem_coe, hpair]; simp
      obtain ⟨e₁, he₁, rfl⟩ := hbij.surjOn hw₁D
      obtain ⟨e₂, he₂, rfl⟩ := hbij.surjOn hw₂D
      have hnee : e₁ ≠ e₂ := fun heq ↦ hne (congrArg P.wireA heq)
      have hpairA : A.adjWires h = {e₁, e₂} := by
        ext e; constructor
        · intro he
          have hm : P.wireA e ∈ ({P.wireA e₁, P.wireA e₂} : Finset D.Wire) := by
            rw [← hpair, ← himg]; exact Finset.mem_image_of_mem _ he
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
          rcases hm with h1 | h2
          · exact .inl (hbij.injOn he he₁ h1)
          · exact .inr (hbij.injOn he he₂ h2)
        · intro he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
          rcases he with rfl | rfl; exacts [he₁, he₂]
      simpa [pullbackA, PauliOp.symplecticVec_apply] using ha e₁ e₂ (hh_iff.mp hh) hnee hpairA
  have hAON_inl : ∀ ν : C.Node,
      (D.IsSpider (P.nodeEquiv (.inl ν)) →
        (∀ e ∈ D.adjWires (P.nodeEquiv (.inl ν)), ¬ D.hasOppSupport (P.nodeEquiv (.inl ν)) w e) ∨
        (∀ e ∈ D.adjWires (P.nodeEquiv (.inl ν)), D.hasOppSupport (P.nodeEquiv (.inl ν)) w e)) ↔
      (C.IsSpider ν →
        (∀ e ∈ C.adjWires ν, ¬ C.hasOppSupport ν (P.pullbackC w) e) ∨
        (∀ e ∈ C.adjWires ν, C.hasOppSupport ν (P.pullbackC w) e)) := by
    intro ν
    have hsp : D.IsSpider (P.nodeEquiv (.inl ν)) ↔ C.IsSpider ν := by
      rw [D.isSpider_iff, C.isSpider_iff, P.nodeType_inl ν]
    rw [hsp, ← P.image_adjWires_inl ν]
    simp only [Finset.mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
      P.hasOppSupport_inl_iff ν w]
  have hAON_inr : ∀ ν : A.Node,
      (D.IsSpider (P.nodeEquiv (.inr ν)) →
        (∀ e ∈ D.adjWires (P.nodeEquiv (.inr ν)), ¬ D.hasOppSupport (P.nodeEquiv (.inr ν)) w e) ∨
        (∀ e ∈ D.adjWires (P.nodeEquiv (.inr ν)), D.hasOppSupport (P.nodeEquiv (.inr ν)) w e)) ↔
      (A.IsSpider ν →
        (∀ e ∈ A.adjWires ν, ¬ A.hasOppSupport ν (P.pullbackA w) e) ∨
        (∀ e ∈ A.adjWires ν, A.hasOppSupport ν (P.pullbackA w) e)) := by
    intro ν
    have hsp : D.IsSpider (P.nodeEquiv (.inr ν)) ↔ A.IsSpider ν := by
      rw [D.isSpider_iff, A.isSpider_iff, P.nodeType_inr ν]
    rw [hsp, ← P.image_adjWires_inr ν]
    simp only [Finset.mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
      P.hasOppSupport_inr_iff ν w]
  constructor
  · rintro ⟨hH, hAON⟩
    exact ⟨⟨fun h ↦ (hH_inl h).mp (hH _), fun ν ↦ (hAON_inl ν).mp (hAON _)⟩,
      ⟨fun h ↦ (hH_inr h).mp (hH _), fun ν ↦ (hAON_inr ν).mp (hAON _)⟩⟩
  · rintro ⟨⟨hHC, hAONC⟩, ⟨hHA, hAONA⟩⟩
    refine ⟨fun h ↦ ?_, fun ν ↦ ?_⟩
    · rw [← P.nodeEquiv.apply_symm_apply h]
      cases hz : P.nodeEquiv.symm h with
      | inl ν' => exact (hH_inl ν').mpr (hHC ν')
      | inr ν' => exact (hH_inr ν').mpr (hHA ν')
    · rw [← P.nodeEquiv.apply_symm_apply ν]
      cases hz : P.nodeEquiv.symm ν with
      | inl ν' => exact (hAON_inl ν').mpr (hAONC ν')
      | inr ν' => exact (hAON_inr ν').mpr (hAONA ν')

/-- `CondParityAt` transfers 1:1 on nodes of `C`. -/
theorem condParityAt_inl_iff (P : PlugData D C A) (ν : C.Node) (w : PauliOp D.Wire) :
    D.CondParityAt (P.nodeEquiv (.inl ν)) w ↔ C.CondParityAt ν (P.pullbackC w) := by
  have hbij := P.adj_inl_bij ν
  have himg := P.image_adjWires_inl ν
  have hcard : ((D.adjWires (P.nodeEquiv (.inl ν))).filter
      (D.hasSameSupport (P.nodeEquiv (.inl ν)) w)).card =
      ((C.adjWires ν).filter (C.hasSameSupport ν (P.pullbackC w))).card := by
    rw [← himg, Finset.filter_image, Finset.card_image_of_injOn (hbij.injOn.mono
      (Finset.coe_subset.mpr (Finset.filter_subset _ _)))]
    congr 1; ext e
    simp only [Finset.mem_filter, P.hasSameSupport_inl_iff ν w]
  rw [D.condParityAt_iff, C.condParityAt_iff, P.phase_inl ν, hcard, ← himg]
  simp only [Finset.mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
    P.hasOppSupport_inl_iff ν w]

/-- `CondParityAt` transfers 1:1 on nodes of `A`. -/
theorem condParityAt_inr_iff (P : PlugData D C A) (ν : A.Node) (w : PauliOp D.Wire) :
    D.CondParityAt (P.nodeEquiv (.inr ν)) w ↔ A.CondParityAt ν (P.pullbackA w) := by
  have hbij := P.adj_inr_bij ν
  have himg := P.image_adjWires_inr ν
  have hcard : ((D.adjWires (P.nodeEquiv (.inr ν))).filter
      (D.hasSameSupport (P.nodeEquiv (.inr ν)) w)).card =
      ((A.adjWires ν).filter (A.hasSameSupport ν (P.pullbackA w))).card := by
    rw [← himg, Finset.filter_image, Finset.card_image_of_injOn (hbij.injOn.mono
      (Finset.coe_subset.mpr (Finset.filter_subset _ _)))]
    congr 1; ext e
    simp only [Finset.mem_filter, P.hasSameSupport_inr_iff ν w]
  rw [D.condParityAt_iff, A.condParityAt_iff, P.phase_inr ν, hcard, ← himg]
  simp only [Finset.mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
    P.hasOppSupport_inr_iff ν w]

/-- `HasDefect` transfers 1:1 on nodes of `C` for Pauli semiwebs. -/
theorem hasDefect_inl_iff (P : PlugData D C A) {w : PauliOp D.Wire}
    (hsw : D.IsPauliSemiweb w) (ν : C.Node) :
    D.HasDefect w (P.nodeEquiv (.inl ν)) ↔ C.HasDefect (P.pullbackC w) ν := by
  have hswC := (P.isPauliSemiweb_iff w).mp hsw |>.1
  rcases C.isSpider_or_isHGate ν with hsp | hh
  · have hspD : D.IsSpider (P.nodeEquiv (.inl ν)) := by
      rw [D.isSpider_iff, P.nodeType_inl ν]; exact (C.isSpider_iff ν).mp hsp
    rw [D.hasDefect_iff_of_semiweb hsw hspD, C.hasDefect_iff_of_semiweb hswC hsp,
      P.condParityAt_inl_iff ν w, P.phase_inl ν, ← P.image_adjWires_inl ν]
    simp only [Finset.image_nonempty, Finset.mem_image, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂, P.hasOppSupport_inl_iff ν w]
  · have hhD : D.IsHGate (P.nodeEquiv (.inl ν)) := by
      rw [D.isHGate_iff, P.nodeType_inl ν]; exact (C.isHGate_iff ν).mp hh
    simp [D.not_hasDefect_H_of_semiweb hsw hhD, C.not_hasDefect_H_of_semiweb hswC hh]

/-- `HasDefect` transfers 1:1 on nodes of `A` for Pauli semiwebs. -/
theorem hasDefect_inr_iff (P : PlugData D C A) {w : PauliOp D.Wire}
    (hsw : D.IsPauliSemiweb w) (ν : A.Node) :
    D.HasDefect w (P.nodeEquiv (.inr ν)) ↔ A.HasDefect (P.pullbackA w) ν := by
  have hswA := (P.isPauliSemiweb_iff w).mp hsw |>.2
  rcases A.isSpider_or_isHGate ν with hsp | hh
  · have hspD : D.IsSpider (P.nodeEquiv (.inr ν)) := by
      rw [D.isSpider_iff, P.nodeType_inr ν]; exact (A.isSpider_iff ν).mp hsp
    rw [D.hasDefect_iff_of_semiweb hsw hspD, A.hasDefect_iff_of_semiweb hswA hsp,
      P.condParityAt_inr_iff ν w, P.phase_inr ν, ← P.image_adjWires_inr ν]
    simp only [Finset.image_nonempty, Finset.mem_image, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂, P.hasOppSupport_inr_iff ν w]
  · have hhD : D.IsHGate (P.nodeEquiv (.inr ν)) := by
      rw [D.isHGate_iff, P.nodeType_inr ν]; exact (A.isHGate_iff ν).mp hh
    simp [D.not_hasDefect_H_of_semiweb hsw hhD, A.not_hasDefect_H_of_semiweb hswA hh]

/-- `HasPiDefect` transfers 1:1 on nodes of `C` for Pauli semiwebs. -/
theorem hasPiDefect_inl_iff (P : PlugData D C A) {w : PauliOp D.Wire}
    (hsw : D.IsPauliSemiweb w) {ν : C.Node} (hsp : C.IsSpider ν) :
    D.HasPiDefect w (P.nodeEquiv (.inl ν)) ↔ C.HasPiDefect (P.pullbackC w) ν := by
  have hswC := (P.isPauliSemiweb_iff w).mp hsw |>.1
  have hspD : D.IsSpider (P.nodeEquiv (.inl ν)) := by
    rw [D.isSpider_iff, P.nodeType_inl ν]; exact (C.isSpider_iff ν).mp hsp
  rw [D.hasPiDefect_iff_of_semiweb hsw hspD, C.hasPiDefect_iff_of_semiweb hswC hsp,
    P.condParityAt_inl_iff ν w, P.phase_inl ν, ← P.image_adjWires_inl ν]
  simp only [Finset.image_nonempty, Finset.mem_image, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, P.hasOppSupport_inl_iff ν w]

/-- `HasPiDefect` transfers 1:1 on nodes of `A` for Pauli semiwebs. -/
theorem hasPiDefect_inr_iff (P : PlugData D C A) {w : PauliOp D.Wire}
    (hsw : D.IsPauliSemiweb w) {ν : A.Node} (hsp : A.IsSpider ν) :
    D.HasPiDefect w (P.nodeEquiv (.inr ν)) ↔ A.HasPiDefect (P.pullbackA w) ν := by
  have hswA := (P.isPauliSemiweb_iff w).mp hsw |>.2
  have hspD : D.IsSpider (P.nodeEquiv (.inr ν)) := by
    rw [D.isSpider_iff, P.nodeType_inr ν]; exact (A.isSpider_iff ν).mp hsp
  rw [D.hasPiDefect_iff_of_semiweb hsw hspD, A.hasPiDefect_iff_of_semiweb hswA hsp,
    P.condParityAt_inr_iff ν w, P.phase_inr ν, ← P.image_adjWires_inr ν]
  simp only [Finset.image_nonempty, Finset.mem_image, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, P.hasOppSupport_inr_iff ν w]

/-- Any Pauli semiweb on `D₁` with no defects inside `A` transfers to a Pauli semiweb on `D₂`
given a boundary-matching Pauli web on `B`, preserving external boundary colourings and all
defects/`π`-defects outside the hole. -/
theorem transfer_semiweb_of_boundary_web {D₁ D₂ : ZXDiagram.{u} n m} {B : ZXDiagram.{u} p q}
    (P₁ : PlugData D₁ C A) (P₂ : PlugData D₂ C B)
    {w₁ : PauliOp D₁.Wire} (hsw₁ : D₁.IsPauliSemiweb w₁)
    {wB : PauliOp B.Wire} (hwebB : B.IsPauliWeb wB)
    (hbd : B.boundarySymplectic wB = A.boundarySymplectic (P₁.pullbackA w₁)) :
    ∃ w₂ : PauliOp D₂.Wire,
      D₂.IsPauliSemiweb w₂ ∧
      (∀ e : C.Wire, (P₂.pullbackC w₂).symplecticVec e = (P₁.pullbackC w₁).symplecticVec e) ∧
      (∀ i : Fin n, w₂.symplecticVec (D₂.inputs i) = w₁.symplecticVec (D₁.inputs i)) ∧
      (∀ j : Fin m, w₂.symplecticVec (D₂.outputs j) = w₁.symplecticVec (D₁.outputs j)) ∧
      (∀ ν : C.Node, D₂.HasDefect w₂ (P₂.nodeEquiv (.inl ν)) ↔
        D₁.HasDefect w₁ (P₁.nodeEquiv (.inl ν))) ∧
      (∀ ν : C.Node, C.IsSpider ν →
        (D₂.HasPiDefect w₂ (P₂.nodeEquiv (.inl ν)) ↔
          D₁.HasPiDefect w₁ (P₁.nodeEquiv (.inl ν)))) ∧
      (∀ ν : B.Node, ¬ D₂.HasDefect w₂ (P₂.nodeEquiv (.inr ν))) := by
  have hIn : ∀ i : Fin p,
      (P₁.pullbackC w₁).symplecticVec (C.outputs (Fin.natAdd m i)) =
        wB.symplecticVec (B.inputs i) := by
    intro i
    rw [P₁.pullback_match_in w₁ i]
    have h := congrFun hbd (.inl i)
    rw [B.boundarySymplectic_inl, A.boundarySymplectic_inl] at h
    exact h.symm
  have hOut : ∀ j : Fin q,
      (P₁.pullbackC w₁).symplecticVec (C.inputs (Fin.natAdd n j)) =
        wB.symplecticVec (B.outputs j) := by
    intro j
    rw [P₁.pullback_match_out w₁ j]
    have h := congrFun hbd (.inr j)
    rw [B.boundarySymplectic_inr, A.boundarySymplectic_inr] at h
    exact h.symm
  let w₂ := P₂.gluePauli (P₁.pullbackC w₁) wB hIn hOut
  have hC_eq : P₂.pullbackC w₂ = P₁.pullbackC w₁ := by
    change PauliOp.ofLocalFactors 0 (fun e ↦ w₂.symplecticVec (P₂.wireC e)) =
      PauliOp.ofLocalFactors 0 (fun e ↦ w₁.symplecticVec (P₁.wireC e))
    exact congrArg (PauliOp.ofLocalFactors 0) (funext fun e ↦ by
      rw [P₂.symplecticVec_gluePauli_wireC _ _ hIn hOut e, P₁.symplecticVec_pullbackC])
  have hB_web : B.IsPauliWeb (P₂.pullbackA w₂) := by
    have h1 := (B.isPauliWeb_iff_ofLocalFactors wB).mp hwebB
    have h2 : P₂.pullbackA w₂ = PauliOp.ofLocalFactors 0 wB.symplecticVec := by
      change PauliOp.ofLocalFactors 0 (fun e ↦ w₂.symplecticVec (P₂.wireA e)) =
        PauliOp.ofLocalFactors 0 wB.symplecticVec
      exact congrArg (PauliOp.ofLocalFactors 0) (funext fun e ↦
        P₂.symplecticVec_gluePauli_wireA _ _ hIn hOut e)
    rwa [h2]
  have hsw₂ : D₂.IsPauliSemiweb w₂ :=
    (P₂.isPauliSemiweb_iff w₂).mpr ⟨hC_eq ▸ (P₁.isPauliSemiweb_iff w₁).mp hsw₁ |>.1,
      hB_web.isPauliSemiweb⟩
  refine ⟨w₂, hsw₂, fun e ↦ congrFun (congrArg PauliOp.symplecticVec hC_eq) e, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    rw [← P₂.ext_in i, ← P₁.ext_in i, P₂.symplecticVec_gluePauli_wireC _ _ hIn hOut,
      P₁.symplecticVec_pullbackC]
  · intro j
    rw [← P₂.ext_out j, ← P₁.ext_out j, P₂.symplecticVec_gluePauli_wireC _ _ hIn hOut,
      P₁.symplecticVec_pullbackC]
  · intro ν
    rw [P₂.hasDefect_inl_iff hsw₂ ν, P₁.hasDefect_inl_iff hsw₁ ν, hC_eq]
  · intro ν hsp
    rw [P₂.hasPiDefect_inl_iff hsw₂ hsp, P₁.hasPiDefect_inl_iff hsw₁ hsp, hC_eq]
  · intro ν
    rw [P₂.hasDefect_inr_iff hsw₂ ν]
    exact ((B.isPauliWeb_iff_semiweb_and_no_defects _).mp hB_web).2 ν

/-- **Local Clifford Replacement preserves `HasZXFlow`**: replacing a Clifford subdiagram `A` by
any Clifford subdiagram `B` with `A.boundaryWebSubspace = B.boundaryWebSubspace` preserves
`HasZXFlow` in both directions. -/
theorem cliffordReplace_hasZXFlow_mp {D₁ D₂ : ZXDiagram.{u} n m} {B : ZXDiagram.{u} p q}
    (P₁ : PlugData D₁ C A) (P₂ : PlugData D₂ C B)
    (hCA : A.IsClifford) (hCB : B.IsClifford)
    (hsub : A.boundaryWebSubspace ≤ B.boundaryWebSubspace)
    (hF : D₁.HasZXFlow) : D₂.HasZXFlow := by
  obtain ⟨F⟩ := (D₁.hasZXFlow_iff).mp hF
  have hnc₁ : ∀ ν : D₁.Node, D₁.IsNonCliffordSpider ν →
      ∃ νC : C.Node, P₁.nodeEquiv (.inl νC) = ν ∧ C.IsNonCliffordSpider νC := by
    intro ν hnc
    rw [← P₁.nodeEquiv.apply_symm_apply ν] at hnc ⊢
    cases hz : P₁.nodeEquiv.symm ν with
    | inl νC =>
      rw [hz] at hnc
      refine ⟨νC, rfl, ?_⟩
      rw [C.isNonCliffordSpider_iff, C.isSpider_iff]
      rw [D₁.isNonCliffordSpider_iff, D₁.isSpider_iff, P₁.nodeType_inl, P₁.phase_inl] at hnc
      exact hnc
    | inr νA =>
      rw [hz, D₁.isNonCliffordSpider_iff, D₁.isSpider_iff, P₁.nodeType_inr, P₁.phase_inr] at hnc
      exact (hnc.2 ((A.isClifford_iff).mp hCA νA ((A.isSpider_iff νA).mpr hnc.1))).elim
  have hnc₂ : ∀ ν : D₂.Node, D₂.IsNonCliffordSpider ν →
      ∃ νC : C.Node, P₂.nodeEquiv (.inl νC) = ν ∧ C.IsNonCliffordSpider νC := by
    intro ν hnc
    rw [← P₂.nodeEquiv.apply_symm_apply ν] at hnc ⊢
    cases hz : P₂.nodeEquiv.symm ν with
    | inl νC =>
      rw [hz] at hnc
      refine ⟨νC, rfl, ?_⟩
      rw [C.isNonCliffordSpider_iff, C.isSpider_iff]
      rw [D₂.isNonCliffordSpider_iff, D₂.isSpider_iff, P₂.nodeType_inl, P₂.phase_inl] at hnc
      exact hnc
    | inr νB =>
      rw [hz, D₂.isNonCliffordSpider_iff, D₂.isSpider_iff, P₂.nodeType_inr, P₂.phase_inr] at hnc
      exact (hnc.2 ((B.isClifford_iff).mp hCB νB ((B.isSpider_iff νB).mpr hnc.1))).elim
  have hnc_inl_iff : ∀ νC : C.Node,
      D₁.IsNonCliffordSpider (P₁.nodeEquiv (.inl νC)) ↔
        D₂.IsNonCliffordSpider (P₂.nodeEquiv (.inl νC)) := by
    intro νC
    simp only [D₁.isNonCliffordSpider_iff, D₂.isNonCliffordSpider_iff, D₁.isSpider_iff,
      D₂.isSpider_iff, P₁.nodeType_inl, P₂.nodeType_inl, P₁.phase_inl, P₂.phase_inl]
  have htransfer : ∀ {w₁ : PauliOp D₁.Wire}, D₁.IsPauliSemiweb w₁ →
      (∀ ν, D₁.HasDefect w₁ ν → D₁.IsNonCliffordSpider ν) →
      ∃ w₂ : PauliOp D₂.Wire,
        D₂.IsPauliSemiweb w₂ ∧
        (∀ i, w₂.symplecticVec (D₂.inputs i) = w₁.symplecticVec (D₁.inputs i)) ∧
        (∀ νC : C.Node, D₂.HasDefect w₂ (P₂.nodeEquiv (.inl νC)) ↔
          D₁.HasDefect w₁ (P₁.nodeEquiv (.inl νC))) ∧
        (∀ νC : C.Node, C.IsSpider νC →
          (D₂.HasPiDefect w₂ (P₂.nodeEquiv (.inl νC)) ↔
            D₁.HasPiDefect w₁ (P₁.nodeEquiv (.inl νC)))) ∧
        (∀ νB : B.Node, ¬ D₂.HasDefect w₂ (P₂.nodeEquiv (.inr νB))) := by
    intro w₁ hsw₁ hdef₁
    have hwebA : A.IsPauliWeb (P₁.pullbackA w₁) := by
      rw [A.isPauliWeb_iff_semiweb_and_no_defects]
      refine ⟨(P₁.isPauliSemiweb_iff w₁).mp hsw₁ |>.2, fun νA hdefA ↦ ?_⟩
      have hdefD := (P₁.hasDefect_inr_iff hsw₁ νA).mpr hdefA
      have hnc := hdef₁ _ hdefD
      rw [D₁.isNonCliffordSpider_iff, D₁.isSpider_iff, P₁.nodeType_inr, P₁.phase_inr] at hnc
      exact hnc.2 ((A.isClifford_iff).mp hCA νA ((A.isSpider_iff νA).mpr hnc.1))
    have hmemB : A.boundarySymplectic (P₁.pullbackA w₁) ∈ B.boundaryWebSubspace :=
      hsub ((A.mem_boundaryWebSubspace_iff _).mpr ⟨P₁.pullbackA w₁, hwebA, rfl⟩)
    obtain ⟨wB, hwebB, hbd⟩ := (B.mem_boundaryWebSubspace_iff _).mp hmemB
    obtain ⟨w₂, hsw₂, _, hI, _, hD, hPi, hnoB⟩ :=
      P₁.transfer_semiweb_of_boundary_web P₂ hsw₁ hwebB hbd
    exact ⟨w₂, hsw₂, hI, hD, hPi, hnoB⟩
  choose lZ' hlZ' using fun i ↦ htransfer (F.lZ_semiweb i) (F.lZ_defects i)
  choose lX' hlX' using fun i ↦ htransfer (F.lX_semiweb i) (F.lX_defects i)
  have hflow_ex : ∀ ν : D₂.Node, ∃ w₂ : PauliOp D₂.Wire,
      D₂.IsNonCliffordSpider ν →
        D₂.IsPauliSemiweb w₂ ∧
        D₂.noInputSupport w₂ ∧
        D₂.HasPiDefect w₂ ν ∧
        ∀ ν', D₂.HasDefect w₂ ν' →
          D₂.IsNonCliffordSpider ν' ∧
            ∃ νC νC', P₂.nodeEquiv (.inl νC) = ν ∧ P₂.nodeEquiv (.inl νC') = ν' ∧
              F.le (P₁.nodeEquiv (.inl νC)) (P₁.nodeEquiv (.inl νC')) := by
    intro ν
    by_cases hnc : D₂.IsNonCliffordSpider ν
    · obtain ⟨νC, hEq, hncC⟩ := hnc₂ ν hnc
      have hnc₁ν : D₁.IsNonCliffordSpider (P₁.nodeEquiv (.inl νC)) :=
        (hnc_inl_iff νC).mpr (hEq.symm ▸ hnc)
      obtain ⟨w₂, hsw₂, hI, hD, hPi, hnoB⟩ :=
        htransfer (F.flow_semiweb _ hnc₁ν) (fun ν' hd ↦ (F.flow_defects _ hnc₁ν ν' hd).1)
      refine ⟨w₂, fun _ ↦ ⟨hsw₂, ?_, ?_, ?_⟩⟩
      · rw [D₂.noInputSupport_iff]; intro i
        rw [hI i]; exact (D₁.noInputSupport_iff _).mp (F.flow_noInput _ hnc₁ν) i
      · rw [← hEq, hPi νC ((C.isNonCliffordSpider_iff νC).mp hncC).1]
        exact F.flow_piDefect _ hnc₁ν
      · intro ν' hdef'
        rw [← P₂.nodeEquiv.apply_symm_apply ν'] at hdef' ⊢
        cases hz : P₂.nodeEquiv.symm ν' with
        | inr νB => rw [hz] at hdef'; exact (hnoB νB hdef').elim
        | inl νC' =>
          rw [hz] at hdef'
          have hdef₁ := (hD νC').mp hdef'
          obtain ⟨hnc₁', hle⟩ := F.flow_defects _ hnc₁ν _ hdef₁
          exact ⟨(hnc_inl_iff νC').mp hnc₁', νC, νC', hEq, rfl, hle⟩
    · exact ⟨1, fun h ↦ (hnc h).elim⟩
  choose flow' hflow' using hflow_ex
  let le' : D₂.Node → D₂.Node → Prop := fun a b ↦
    ∃ νa νb : C.Node, P₂.nodeEquiv (.inl νa) = a ∧ P₂.nodeEquiv (.inl νb) = b ∧
      F.le (P₁.nodeEquiv (.inl νa)) (P₁.nodeEquiv (.inl νb))
  rw [D₂.hasZXFlow_iff]
  refine ⟨{
    le := le'
    le_refl := fun ν hnc ↦ by
      obtain ⟨νC, hEq, _⟩ := hnc₂ ν hnc
      exact ⟨νC, νC, hEq, hEq, F.le_refl _ ((hnc_inl_iff νC).mpr (hEq.symm ▸ hnc))⟩
    le_trans := fun a b d ha hb hd ⟨νa, νb, ha', hb', h1⟩ ⟨νb', νd, hb'', hd', h2⟩ ↦ by
      have hbb : νb = νb' := Sum.inl.inj (P₂.nodeEquiv.injective (hb'.trans hb''.symm))
      subst hbb
      refine ⟨νa, νd, ha', hd', F.le_trans _ _ _
        ((hnc_inl_iff νa).mpr (ha'.symm ▸ ha))
        ((hnc_inl_iff νb).mpr (hb'.symm ▸ hb))
        ((hnc_inl_iff νd).mpr (hd'.symm ▸ hd)) h1 h2⟩
    le_antisymm := fun a b ha hb ⟨νa, νb, ha', hb', h1⟩ ⟨νb', νa', hb'', ha'', h2⟩ ↦ by
      have hbb : νb = νb' := Sum.inl.inj (P₂.nodeEquiv.injective (hb'.trans hb''.symm))
      have haa : νa = νa' := Sum.inl.inj (P₂.nodeEquiv.injective (ha'.trans ha''.symm))
      subst hbb; subst haa
      have hEq := F.le_antisymm _ _
        ((hnc_inl_iff νa).mpr (ha'.symm ▸ ha))
        ((hnc_inl_iff νb).mpr (hb'.symm ▸ hb)) h1 h2
      have hνEq : νa = νb := Sum.inl.inj (P₁.nodeEquiv.injective hEq)
      rw [← ha', ← hb', hνEq]
    lZ := lZ'
    lX := lX'
    flow := flow'
    lZ_semiweb := fun i ↦ (hlZ' i).1
    lZ_input := fun i ↦ (D₂.isInputZ_iff i _).mpr fun i' ↦ by
      rw [(hlZ' i).2.1 i']; exact (D₁.isInputZ_iff i _).mp (F.lZ_input i) i'
    lZ_defects := fun i ν hdef ↦ by
      rw [← P₂.nodeEquiv.apply_symm_apply ν] at hdef ⊢
      cases hz : P₂.nodeEquiv.symm ν with
      | inr νB => rw [hz] at hdef; exact ((hlZ' i).2.2.2.2 νB hdef).elim
      | inl νC =>
        rw [hz] at hdef
        exact (hnc_inl_iff νC).mp (F.lZ_defects i _ (((hlZ' i).2.2.1 νC).mp hdef))
    lX_semiweb := fun i ↦ (hlX' i).1
    lX_input := fun i ↦ (D₂.isInputX_iff i _).mpr fun i' ↦ by
      rw [(hlX' i).2.1 i']; exact (D₁.isInputX_iff i _).mp (F.lX_input i) i'
    lX_defects := fun i ν hdef ↦ by
      rw [← P₂.nodeEquiv.apply_symm_apply ν] at hdef ⊢
      cases hz : P₂.nodeEquiv.symm ν with
      | inr νB => rw [hz] at hdef; exact ((hlX' i).2.2.2.2 νB hdef).elim
      | inl νC =>
        rw [hz] at hdef
        exact (hnc_inl_iff νC).mp (F.lX_defects i _ (((hlX' i).2.2.1 νC).mp hdef))
    flow_semiweb := fun ν hnc ↦ (hflow' ν hnc).1
    flow_noInput := fun ν hnc ↦ (hflow' ν hnc).2.1
    flow_piDefect := fun ν hnc ↦ (hflow' ν hnc).2.2.1
    flow_defects := fun ν hnc ν' hdef ↦ (hflow' ν hnc).2.2.2 ν' hdef
  }⟩

/-- **Local Nonzero Clifford Replacement preserves `HasZXFlow`** (consequence of Lemma D.1):
if `A` and `B` are Clifford subdiagrams with `A.eval = B.eval ≠ 0`, then replacing `A` by `B`
inside any context `C` preserves `HasZXFlow` in both directions. -/
theorem cliffordReplace_hasZXFlow_of_eval_ne_zero {D₁ D₂ : ZXDiagram.{u} n m}
    {B : ZXDiagram.{u} p q} (P₁ : PlugData D₁ C A) (P₂ : PlugData D₂ C B)
    (hCA : A.IsClifford) (hCB : B.IsClifford)
    (heval : A.eval = B.eval) (hne : A.eval ≠ 0) :
    D₁.HasZXFlow ↔ D₂.HasZXFlow := by
  have hbd : A.boundaryWebSubspace = B.boundaryWebSubspace := by
    ext v
    rw [← A.stabilizesMatrix_iff_mem_boundaryWebSubspace hCA hne v, heval,
      B.stabilizesMatrix_iff_mem_boundaryWebSubspace hCB (heval ▸ hne) v]
  exact ⟨P₁.cliffordReplace_hasZXFlow_mp P₂ hCA hCB hbd.le,
    P₂.cliffordReplace_hasZXFlow_mp P₁ hCB hCA hbd.symm.le⟩

end PlugData

/-! ### 4. Constructive gluing `plugDisjoint` for diagrams without pass-through hole collisions -/

/-- Disjointness hypothesis enabling constructive gluing `plugDisjoint C A` without wire quotients:
`C`'s hole outputs and hole inputs are disjoint wires, and `A`'s inputs and outputs are disjoint
wires. -/
structure DisjointGlueCond (C : ZXDiagram.{u} (n + q) (m + p)) (A : ZXDiagram.{u} p q) : Prop where
  /-- No hole output wire of `C` is also a hole input wire of `C`. -/
  hole_disj : ∀ (i : Fin p) (j : Fin q),
    C.outputs (Fin.natAdd m i) ≠ C.inputs (Fin.natAdd n j)
  /-- No input wire of `A` is also an output wire of `A`. -/
  sub_disj : ∀ (i : Fin p) (j : Fin q), A.inputs i ≠ A.outputs j

/-- Helper map placing a wire of `A` into
`C.Wire ⊕ {w : A.Wire // w ∉ A.inputSet ∧ w ∉ A.outputSet}`: boundary wires of `A` map to their
glued wires in `C`, while internal wires of `A` stay in the right summand. -/
private noncomputable def plugDisjointWireA {C : ZXDiagram.{u} (n + q) (m + p)}
    {A : ZXDiagram.{u} p q} (w : A.Wire) :
    C.Wire ⊕ {w : A.Wire // w ∉ A.inputSet ∧ w ∉ A.outputSet} := by
  classical
  exact if hI : w ∈ A.inputSet then
    .inl (C.outputs (Fin.natAdd m (Classical.choose ((A.mem_inputSet_iff w).mp hI))))
  else if hO : w ∈ A.outputSet then
    .inl (C.inputs (Fin.natAdd n (Classical.choose ((A.mem_outputSet_iff w).mp hO))))
  else
    .inr ⟨w, hI, hO⟩

private theorem plugDisjointWireA_inputs {C : ZXDiagram.{u} (n + q) (m + p)}
    {A : ZXDiagram.{u} p q} (i : Fin p) :
    plugDisjointWireA (C := C) (A.inputs i) = .inl (C.outputs (Fin.natAdd m i)) := by
  classical
  have hI : A.inputs i ∈ A.inputSet := (A.mem_inputSet_iff _).mpr ⟨i, rfl⟩
  simp only [plugDisjointWireA, hI, ↓reduceDIte]
  have hspec := Classical.choose_spec ((A.mem_inputSet_iff (A.inputs i)).mp hI)
  rw [A.inputs.injective hspec]

private theorem plugDisjointWireA_outputs {C : ZXDiagram.{u} (n + q) (m + p)}
    {A : ZXDiagram.{u} p q} (hcond : DisjointGlueCond C A) (j : Fin q) :
    plugDisjointWireA (C := C) (A.outputs j) = .inl (C.inputs (Fin.natAdd n j)) := by
  classical
  have hnotI : A.outputs j ∉ A.inputSet := by
    intro hI
    obtain ⟨i, hi⟩ := (A.mem_inputSet_iff _).mp hI
    exact hcond.sub_disj i j hi
  have hO : A.outputs j ∈ A.outputSet := (A.mem_outputSet_iff _).mpr ⟨j, rfl⟩
  simp only [plugDisjointWireA, hnotI, hO, ↓reduceDIte]
  have hspec := Classical.choose_spec ((A.mem_outputSet_iff (A.outputs j)).mp hO)
  rw [A.outputs.injective hspec]

private theorem plugDisjointWireA_injective {C : ZXDiagram.{u} (n + q) (m + p)}
    {A : ZXDiagram.{u} p q} (hcond : DisjointGlueCond C A) :
    Function.Injective (plugDisjointWireA (C := C) (A := A)) := by
  classical
  intro w₁ w₂ hEq
  by_cases hI₁ : w₁ ∈ A.inputSet <;> by_cases hI₂ : w₂ ∈ A.inputSet
  · obtain ⟨i₁, rfl⟩ := (A.mem_inputSet_iff w₁).mp hI₁
    obtain ⟨i₂, rfl⟩ := (A.mem_inputSet_iff w₂).mp hI₂
    rw [plugDisjointWireA_inputs, plugDisjointWireA_inputs] at hEq
    have hfin : i₁ = i₂ := Fin.ext (Nat.add_left_cancel
      (congrArg Fin.val (C.outputs.injective (Sum.inl.inj hEq))))
    rw [hfin]
  · obtain ⟨i₁, rfl⟩ := (A.mem_inputSet_iff w₁).mp hI₁
    rw [plugDisjointWireA_inputs] at hEq
    by_cases hO₂ : w₂ ∈ A.outputSet
    · obtain ⟨j₂, rfl⟩ := (A.mem_outputSet_iff w₂).mp hO₂
      rw [plugDisjointWireA_outputs hcond] at hEq
      exact (hcond.hole_disj i₁ j₂ (Sum.inl.inj hEq)).elim
    · simp only [plugDisjointWireA, hI₂, hO₂, ↓reduceDIte] at hEq
      nomatch hEq
  · obtain ⟨i₂, rfl⟩ := (A.mem_inputSet_iff w₂).mp hI₂
    rw [plugDisjointWireA_inputs] at hEq
    by_cases hO₁ : w₁ ∈ A.outputSet
    · obtain ⟨j₁, rfl⟩ := (A.mem_outputSet_iff w₁).mp hO₁
      rw [plugDisjointWireA_outputs hcond] at hEq
      exact (hcond.hole_disj i₂ j₁ (Sum.inl.inj hEq).symm).elim
    · simp only [plugDisjointWireA, hI₁, hO₁, ↓reduceDIte] at hEq
      nomatch hEq
  · by_cases hO₁ : w₁ ∈ A.outputSet <;> by_cases hO₂ : w₂ ∈ A.outputSet
    · obtain ⟨j₁, rfl⟩ := (A.mem_outputSet_iff w₁).mp hO₁
      obtain ⟨j₂, rfl⟩ := (A.mem_outputSet_iff w₂).mp hO₂
      rw [plugDisjointWireA_outputs hcond, plugDisjointWireA_outputs hcond] at hEq
      have hfin : j₁ = j₂ := Fin.ext (Nat.add_left_cancel
        (congrArg Fin.val (C.inputs.injective (Sum.inl.inj hEq))))
      rw [hfin]
    · obtain ⟨j₁, rfl⟩ := (A.mem_outputSet_iff w₁).mp hO₁
      rw [plugDisjointWireA_outputs hcond] at hEq
      simp only [plugDisjointWireA, hI₂, hO₂, ↓reduceDIte] at hEq
      nomatch hEq
    · obtain ⟨j₂, rfl⟩ := (A.mem_outputSet_iff w₂).mp hO₂
      rw [plugDisjointWireA_outputs hcond] at hEq
      simp only [plugDisjointWireA, hI₁, hO₁, ↓reduceDIte] at hEq
      nomatch hEq
    · simp only [plugDisjointWireA, hI₁, hO₁, hI₂, hO₂, ↓reduceDIte, Sum.inr.injEq,
        Subtype.mk.injEq] at hEq
      exact hEq

/-- Constructive gluing `plugDisjoint C A` of a context `C` and subdiagram `A` satisfying
`DisjointGlueCond C A`. -/
noncomputable def plugDisjoint (C : ZXDiagram.{u} (n + q) (m + p)) (A : ZXDiagram.{u} p q)
    (hcond : DisjointGlueCond C A) : ZXDiagram.{u} n m := by
  classical
  exact
    { Node := C.Node ⊕ A.Node
      Wire := C.Wire ⊕ {w : A.Wire // w ∉ A.inputSet ∧ w ∉ A.outputSet}
      fintypeNode := inferInstance
      decEqNode := Classical.decEq _
      fintypeWire := inferInstance
      decEqWire := Classical.decEq _
      adj := fun z e ↦
        match z with
        | .inl ν => ∃ w : C.Wire, C.adj ν w ∧ e = .inl w
        | .inr ν => ∃ w : A.Wire, A.adj ν w ∧ e = plugDisjointWireA (C := C) w
      decAdj := fun _ _ ↦ Classical.dec _
      nodeType := Sum.elim C.nodeType A.nodeType
      phase := Sum.elim C.phase A.phase
      inputs := ⟨fun i ↦ .inl (C.inputs (Fin.castAdd q i)),
        fun i₁ i₂ h ↦ Fin.castAdd_injective n q (C.inputs.injective (Sum.inl.inj h))⟩
      outputs := ⟨fun j ↦ .inl (C.outputs (Fin.castAdd p j)),
        fun j₁ j₂ h ↦ Fin.castAdd_injective m p (C.outputs.injective (Sum.inl.inj h))⟩
      scalar := C.scalar * A.scalar
      phase_H := fun z hz ↦ by
        cases z with
        | inl ν => exact C.phase_H ν hz
        | inr ν => exact A.phase_H ν hz
      card_adj_H := fun z hz ↦ by
        cases z with
        | inl ν =>
          dsimp only
          rw [← C.card_adj_H ν hz]
          symm
          refine Finset.card_bij (fun w _ ↦ Sum.inl w)
            (fun w hw ↦ by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
              exact ⟨w, hw, rfl⟩)
            (fun _ _ _ _ h ↦ Sum.inl.inj h)
            (fun e he ↦ by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
              rcases he with ⟨w, hw, rfl⟩
              exact ⟨w, by simp [hw], rfl⟩)
        | inr ν =>
          dsimp only
          rw [← A.card_adj_H ν hz]
          symm
          refine Finset.card_bij (fun w _ ↦ plugDisjointWireA (C := C) w)
            (fun w hw ↦ by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
              exact ⟨w, hw, rfl⟩)
            (fun _ _ _ _ h ↦ plugDisjointWireA_injective hcond h)
            (fun e he ↦ by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
              rcases he with ⟨w, hw, rfl⟩
              exact ⟨w, by simp [hw], rfl⟩)
      wire_endpoints := fun e ↦ by
        let W := C.Wire ⊕ {w : A.Wire // w ∉ A.inputSet ∧ w ∉ A.outputSet}
        cases e with
        | inl w =>
          have hsplit : (Finset.univ.filter fun z : C.Node ⊕ A.Node ↦
              match z with
              | .inl ν => ∃ w', C.adj ν w' ∧ (Sum.inl w : W) = .inl w'
              | .inr ν => ∃ w', A.adj ν w' ∧
                  (Sum.inl w : W) = plugDisjointWireA (C := C) w').card =
              (Finset.univ.filter fun ν : C.Node ↦ C.adj ν w).card +
              (Finset.univ.filter fun ν : A.Node ↦
                ∃ w', A.adj ν w' ∧
                  (Sum.inl w : W) = plugDisjointWireA (C := C) w').card := by
            have hbi : (Finset.univ.filter fun z : C.Node ⊕ A.Node ↦
                match z with
                | .inl ν => ∃ w', C.adj ν w' ∧ (Sum.inl w : W) = .inl w'
                | .inr ν => ∃ w', A.adj ν w' ∧
                    (Sum.inl w : W) = plugDisjointWireA (C := C) w') =
                ((Finset.univ.filter fun ν : C.Node ↦ C.adj ν w).map
                  ⟨Sum.inl, Sum.inl_injective⟩) ∪
                ((Finset.univ.filter fun ν : A.Node ↦ ∃ w', A.adj ν w' ∧
                    (Sum.inl w : W) = plugDisjointWireA (C := C) w').map
                  ⟨Sum.inr, Sum.inr_injective⟩) := by
              ext z; cases z <;> simp
            rw [hbi, Finset.card_union_of_disjoint, Finset.card_map, Finset.card_map]
            rw [Finset.disjoint_left]
            intro z hz₁ hz₂
            simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at hz₁ hz₂
            rcases hz₁ with ⟨_, _, rfl⟩; rcases hz₂ with ⟨_, _, h⟩; nomatch h
          rw [hsplit]
          have hCw := C.wire_endpoints w
          have hInC : w ∈ Set.range C.inputs ↔
              (Sum.inl w ∈ Set.range (⟨fun i ↦ Sum.inl (C.inputs (Fin.castAdd q i)),
                fun i₁ i₂ h ↦ Fin.castAdd_injective n q (C.inputs.injective (Sum.inl.inj h))⟩ :
                  Fin n ↪ W)) ∨
              (∃ j : Fin q, w = C.inputs (Fin.natAdd n j)) := by
            constructor
            · rintro ⟨k, hk⟩
              revert hk
              refine Fin.addCases (fun i hk ↦ ?_) (fun j hk ↦ ?_) k
              · left; exact ⟨i, congrArg Sum.inl hk⟩
              · right; exact ⟨j, hk.symm⟩
            · rintro (⟨i, hi⟩ | ⟨j, rfl⟩)
              · exact ⟨Fin.castAdd q i, Sum.inl.inj hi⟩
              · exact ⟨Fin.natAdd n j, rfl⟩
          have hOutC : w ∈ Set.range C.outputs ↔
              (Sum.inl w ∈ Set.range (⟨fun j ↦ Sum.inl (C.outputs (Fin.castAdd p j)),
                fun j₁ j₂ h ↦ Fin.castAdd_injective m p (C.outputs.injective (Sum.inl.inj h))⟩ :
                  Fin m ↪ W)) ∨
              (∃ i : Fin p, w = C.outputs (Fin.natAdd m i)) := by
            constructor
            · rintro ⟨k, hk⟩
              revert hk
              refine Fin.addCases (fun j hk ↦ ?_) (fun i hk ↦ ?_) k
              · left; exact ⟨j, congrArg Sum.inl hk⟩
              · right; exact ⟨i, hk.symm⟩
            · rintro (⟨j, hj⟩ | ⟨i, rfl⟩)
              · exact ⟨Fin.castAdd p j, Sum.inl.inj hj⟩
              · exact ⟨Fin.natAdd m i, rfl⟩
          by_cases hHoleIn : ∃ i : Fin p, w = C.outputs (Fin.natAdd m i)
          · obtain ⟨i, rfl⟩ := hHoleIn
            have hnotHoleOut : ¬ ∃ j : Fin q, C.outputs (Fin.natAdd m i) =
                C.inputs (Fin.natAdd n j) := by
              rintro ⟨j, h⟩; exact hcond.hole_disj i j h
            have hnotExtO : Sum.inl (C.outputs (Fin.natAdd m i)) ∉
                Set.range (⟨fun j ↦ Sum.inl (C.outputs (Fin.castAdd p j)),
                  fun j₁ j₂ h ↦ Fin.castAdd_injective m p (C.outputs.injective (Sum.inl.inj h))⟩ :
                    Fin m ↪ W) := by
              rintro ⟨j, hj⟩
              have := C.outputs.injective (Sum.inl.inj hj)
              have h1 := congrArg Fin.val this; simp at h1; omega
            have hACard : (Finset.univ.filter fun ν : A.Node ↦
                ∃ w', A.adj ν w' ∧ (Sum.inl (C.outputs (Fin.natAdd m i)) : W) =
                  plugDisjointWireA (C := C) w').card =
                (Finset.univ.filter fun ν : A.Node ↦ A.adj ν (A.inputs i)).card := by
              congr 1; ext ν; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              constructor
              · rintro ⟨w', hw', hEq⟩
                have hEq' : plugDisjointWireA (C := C) w' =
                    plugDisjointWireA (C := C) (A.inputs i) := by
                  rw [plugDisjointWireA_inputs]; exact hEq.symm
                rw [plugDisjointWireA_injective hcond hEq'] at hw'; exact hw'
              · intro h; exact ⟨A.inputs i, h, (plugDisjointWireA_inputs i).symm⟩
            have hAw := A.wire_endpoints (A.inputs i)
            have hAI : A.inputs i ∈ Set.range A.inputs := ⟨i, rfl⟩
            have hAO : A.inputs i ∉ Set.range A.outputs := by
              rintro ⟨j, hj⟩; exact hcond.sub_disj i j hj.symm
            have hCO : C.outputs (Fin.natAdd m i) ∈ Set.range C.outputs := ⟨Fin.natAdd m i, rfl⟩
            have hInEq : (C.outputs (Fin.natAdd m i) ∈ Set.range C.inputs) ↔
                (Sum.inl (C.outputs (Fin.natAdd m i)) ∈
                  Set.range (⟨fun i' ↦ Sum.inl (C.inputs (Fin.castAdd q i')),
                    fun i₁ i₂ h ↦ Fin.castAdd_injective n q (C.inputs.injective (Sum.inl.inj h))⟩ :
                      Fin n ↪ W)) := by
              rw [hInC]; simp [hnotHoleOut]
            rw [hACard]
            simp only [hAI, hAO, ↓reduceIte] at hAw
            simp only [hCO, hnotExtO, hInEq, ↓reduceIte] at hCw ⊢
            split_ifs at hCw ⊢ <;> omega
          · by_cases hHoleOut : ∃ j : Fin q, w = C.inputs (Fin.natAdd n j)
            · obtain ⟨j, rfl⟩ := hHoleOut
              have hnotExtI : Sum.inl (C.inputs (Fin.natAdd n j)) ∉
                  Set.range (⟨fun i ↦ Sum.inl (C.inputs (Fin.castAdd q i)),
                    fun i₁ i₂ h ↦ Fin.castAdd_injective n q (C.inputs.injective (Sum.inl.inj h))⟩ :
                      Fin n ↪ W) := by
                rintro ⟨i, hi⟩
                have := C.inputs.injective (Sum.inl.inj hi)
                have h1 := congrArg Fin.val this; simp at h1; omega
              have hACard : (Finset.univ.filter fun ν : A.Node ↦
                  ∃ w', A.adj ν w' ∧ (Sum.inl (C.inputs (Fin.natAdd n j)) : W) =
                    plugDisjointWireA (C := C) w').card =
                  (Finset.univ.filter fun ν : A.Node ↦ A.adj ν (A.outputs j)).card := by
                congr 1; ext ν; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                constructor
                · rintro ⟨w', hw', hEq⟩
                  have hEq' : plugDisjointWireA (C := C) w' =
                      plugDisjointWireA (C := C) (A.outputs j) := by
                    rw [plugDisjointWireA_outputs hcond]; exact hEq.symm
                  rw [plugDisjointWireA_injective hcond hEq'] at hw'; exact hw'
                · intro h; exact ⟨A.outputs j, h, (plugDisjointWireA_outputs hcond j).symm⟩
              have hAw := A.wire_endpoints (A.outputs j)
              have hAO : A.outputs j ∈ Set.range A.outputs := ⟨j, rfl⟩
              have hAI : A.outputs j ∉ Set.range A.inputs := by
                rintro ⟨i, hi⟩; exact hcond.sub_disj i j hi
              have hCI : C.inputs (Fin.natAdd n j) ∈ Set.range C.inputs := ⟨Fin.natAdd n j, rfl⟩
              have hOutEq : (C.inputs (Fin.natAdd n j) ∈ Set.range C.outputs) ↔
                  (Sum.inl (C.inputs (Fin.natAdd n j)) ∈
                    Set.range (⟨fun j' ↦ Sum.inl (C.outputs (Fin.castAdd p j')),
                      fun j₁ j₂ h ↦
                        Fin.castAdd_injective m p (C.outputs.injective (Sum.inl.inj h))⟩ :
                        Fin m ↪ W)) := by
                rw [hOutC]; simp [hHoleIn]
              rw [hACard]
              simp only [hAI, hAO, ↓reduceIte] at hAw
              simp only [hCI, hnotExtI, hOutEq, ↓reduceIte] at hCw ⊢
              split_ifs at hCw ⊢ <;> omega
            · have hACard : (Finset.univ.filter fun ν : A.Node ↦
                  ∃ w', A.adj ν w' ∧ (Sum.inl w : W) =
                    plugDisjointWireA (C := C) w').card = 0 := by
                rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
                rintro ν _ ⟨w', _, hEq⟩
                by_cases hI' : w' ∈ A.inputSet
                · obtain ⟨i, rfl⟩ := (A.mem_inputSet_iff w').mp hI'
                  rw [plugDisjointWireA_inputs] at hEq
                  exact hHoleIn ⟨i, Sum.inl.inj hEq⟩
                · by_cases hO' : w' ∈ A.outputSet
                  · obtain ⟨j, rfl⟩ := (A.mem_outputSet_iff w').mp hO'
                    rw [plugDisjointWireA_outputs hcond] at hEq
                    exact hHoleOut ⟨j, Sum.inl.inj hEq⟩
                  · simp only [plugDisjointWireA, hI', hO', ↓reduceDIte] at hEq; nomatch hEq
              have hInEq : (w ∈ Set.range C.inputs) ↔
                  (Sum.inl w ∈ Set.range (⟨fun i ↦ Sum.inl (C.inputs (Fin.castAdd q i)),
                    fun i₁ i₂ h ↦ Fin.castAdd_injective n q (C.inputs.injective (Sum.inl.inj h))⟩ :
                      Fin n ↪ W)) := by rw [hInC]; simp [hHoleOut]
              have hOutEq : (w ∈ Set.range C.outputs) ↔
                  (Sum.inl w ∈ Set.range (⟨fun j ↦ Sum.inl (C.outputs (Fin.castAdd p j)),
                    fun j₁ j₂ h ↦ Fin.castAdd_injective m p (C.outputs.injective (Sum.inl.inj h))⟩ :
                      Fin m ↪ W)) := by rw [hOutC]; simp [hHoleIn]
              rw [hACard, add_zero]
              simp only [hInEq, hOutEq] at hCw
              split_ifs at hCw ⊢ <;> omega
        | inr w =>
          have hcard : (Finset.univ.filter fun z : C.Node ⊕ A.Node ↦
              match z with
              | .inl ν => ∃ w', C.adj ν w' ∧ (Sum.inr w : W) = .inl w'
              | .inr ν => ∃ w', A.adj ν w' ∧
                  (Sum.inr w : W) = plugDisjointWireA (C := C) w').card =
              (Finset.univ.filter fun ν : A.Node ↦ A.adj ν w.1).card := by
            have hbi : (Finset.univ.filter fun z : C.Node ⊕ A.Node ↦
                match z with
                | .inl ν => ∃ w', C.adj ν w' ∧ (Sum.inr w : W) = .inl w'
                | .inr ν => ∃ w', A.adj ν w' ∧
                    (Sum.inr w : W) = plugDisjointWireA (C := C) w') =
                (Finset.univ.filter fun ν : A.Node ↦ A.adj ν w.1).map
                  ⟨Sum.inr, Sum.inr_injective⟩ := by
              ext z; cases z with
              | inl ν => simp
              | inr ν =>
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
                  Function.Embedding.coeFn_mk, Sum.inr.injEq, exists_eq_right]
                constructor
                · rintro ⟨w', hw', hEq⟩
                  have hEq' : plugDisjointWireA (C := C) w' =
                      plugDisjointWireA (C := C) w.1 := by
                    simp only [plugDisjointWireA, w.2.1, w.2.2, ↓reduceDIte]
                    exact hEq.symm
                  rw [plugDisjointWireA_injective hcond hEq'] at hw'; exact hw'
                · intro h
                  refine ⟨w.1, h, ?_⟩
                  simp only [plugDisjointWireA, w.2.1, w.2.2, ↓reduceDIte]
            rw [hbi, Finset.card_map]
          have hAw := A.wire_endpoints w.1
          have hnotI : w.1 ∉ Set.range A.inputs := fun ⟨i, hi⟩ ↦
            w.2.1 ((A.mem_inputSet_iff w.1).mpr ⟨i, hi⟩)
          have hnotO : w.1 ∉ Set.range A.outputs := fun ⟨j, hj⟩ ↦
            w.2.2 ((A.mem_outputSet_iff w.1).mpr ⟨j, hj⟩)
          have hnotExtI : Sum.inr w ∉ Set.range (⟨fun i ↦ Sum.inl (C.inputs (Fin.castAdd q i)),
              fun i₁ i₂ h ↦ Fin.castAdd_injective n q (C.inputs.injective (Sum.inl.inj h))⟩ :
                Fin n ↪ W) := by rintro ⟨_, h⟩; nomatch h
          have hnotExtO : Sum.inr w ∉ Set.range (⟨fun j ↦ Sum.inl (C.outputs (Fin.castAdd p j)),
              fun j₁ j₂ h ↦ Fin.castAdd_injective m p (C.outputs.injective (Sum.inl.inj h))⟩ :
                Fin m ↪ W) := by rintro ⟨_, h⟩; nomatch h
          rw [hcard]
          simp only [hnotI, hnotO, ↓reduceIte] at hAw
          simp only [hnotExtI, hnotExtO, ↓reduceIte]
          exact hAw }

/-- `plugDisjoint C A hcond` canonically satisfies `PlugData`. -/
noncomputable def plugDisjoint_plugData (C : ZXDiagram.{u} (n + q) (m + p))
    (A : ZXDiagram.{u} p q) (hcond : DisjointGlueCond C A) :
    PlugData (plugDisjoint C A hcond) C A where
  nodeEquiv :=
    { toFun := fun x ↦ x
      invFun := fun x ↦ x
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  nodeType_inl _ := rfl
  nodeType_inr _ := rfl
  phase_inl _ := rfl
  phase_inr _ := rfl
  wireC := Sum.inl
  wireA := plugDisjointWireA (C := C)
  match_in i := (plugDisjointWireA_inputs i).symm
  match_out j := (plugDisjointWireA_outputs hcond j).symm
  ext_in _ := rfl
  ext_out _ := rfl
  wire_universal {α} := by
    refine ⟨?_, ?_⟩
    · intro f₁ f₂ hEq
      have h1 := congrArg (fun x ↦ x.1.1) hEq
      have h2 := congrArg (fun x ↦ x.1.2) hEq
      funext e
      cases e with
      | inl w => exact congrFun h1 w
      | inr w =>
        have h := congrFun h2 w.1
        simpa [plugDisjointWireA, w.2.1, w.2.2] using h
    · rintro ⟨⟨fC, fA⟩, hIn, hOut⟩
      refine ⟨fun e ↦ Sum.elim fC (fun w ↦ fA w.1) e, Subtype.ext (Prod.ext rfl ?_)⟩
      funext w
      change Sum.elim fC (fun w ↦ fA w.1) (plugDisjointWireA (C := C) w) = fA w
      by_cases hI : w ∈ A.inputSet
      · obtain ⟨i, rfl⟩ := (A.mem_inputSet_iff w).mp hI
        rw [plugDisjointWireA_inputs]; exact hIn i
      · by_cases hO : w ∈ A.outputSet
        · obtain ⟨j, rfl⟩ := (A.mem_outputSet_iff w).mp hO
          rw [plugDisjointWireA_outputs hcond]; exact hOut j
        · simp [plugDisjointWireA, hI, hO]
  adj_inl_bij ν := by
    refine ⟨fun w hw ↦ ?_, Sum.inl_injective.injOn, fun e he ↦ ?_⟩
    · exact Finset.mem_coe.mpr ((mem_adjWires_iff _ _ _).mpr
        ⟨w, (mem_adjWires_iff _ _ _).mp (Finset.mem_coe.mp hw), rfl⟩)
    · rcases (mem_adjWires_iff _ _ _).mp (Finset.mem_coe.mp he) with ⟨w, hw, rfl⟩
      exact ⟨w, Finset.mem_coe.mpr ((mem_adjWires_iff _ _ _).mpr hw), rfl⟩
  adj_inr_bij ν := by
    refine ⟨fun w hw ↦ ?_, (plugDisjointWireA_injective hcond).injOn, fun e he ↦ ?_⟩
    · exact Finset.mem_coe.mpr ((mem_adjWires_iff _ _ _).mpr
        ⟨w, (mem_adjWires_iff _ _ _).mp (Finset.mem_coe.mp hw), rfl⟩)
    · rcases (mem_adjWires_iff _ _ _).mp (Finset.mem_coe.mp he) with ⟨w, hw, rfl⟩
      exact ⟨w, Finset.mem_coe.mpr ((mem_adjWires_iff _ _ _).mpr hw), rfl⟩
  scalar_eq := rfl

end ZXDiagram

end Papers.arxiv_2603_09580
