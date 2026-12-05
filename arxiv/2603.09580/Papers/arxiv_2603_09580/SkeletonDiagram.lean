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

public import Papers.arxiv_2603_09580.SkeletonBuffer
public import Papers.arxiv_2603_09580.PauliFlow

/-!
# Graph-Like Skeleton Diagram and `IsGraphLike` Verification

This module defines the canonical port indexing, the inductive node and wire carriers `SkelNode`
and `SkelWire`, the parametrized skeleton diagram `skeletonDiagramWith`, and its fully fused
specialization `skeletonDiagram` used in Theorem 4.11 (`thm:zx-flow-iff-pauli-flow`) of
Aleks Kissinger and John van de Wetering, *"ZX-Flow: A Flexible Criterion for Deterministic
Computation with ZX-Diagrams"* (`arXiv:2603.09580`, Section 4.2):

- `portIn`, `portOut`, `portK`, `portKIdx`: canonical indexing of `Fin (n + (m + k))` into `n`
  external inputs, `m` external outputs, and `k` leaf ports.
- `SkelNode`, `SkelWire`, `skeletonDiagramWith`, and `skeletonDiagram`: parametrized and fully
  fused graph-like skeleton diagrams.
- `skeletonDiagram_isGraphLike`: `skeletonDiagram` satisfies all eight conditions of `IsGraphLike`.

## References

- Aleks Kissinger and John van de Wetering, *ZX-Flow: A Flexible Criterion for Deterministic
  Computation with ZX-Diagrams*, arXiv:2603.09580 (2026), Section 4.2 (Theorem 4.11).
-/

public section

namespace Papers.arxiv_2603_09580

open InformationTheory.Coding Finset

namespace ZXDiagram

variable {n m : ℕ}

/-! ### 1. Canonical port indexing on `Fin (n + (m + k))` -/

/-- Port index of external input `i : Fin n` inside `Fin (n + (m + k))`. -/
@[expose]
def portIn (n m k : ℕ) (i : Fin n) : Fin (n + (m + k)) :=
  finSumFinEquiv (.inl i)

/-- Port index of external output `j : Fin m` inside `Fin (n + (m + k))`. -/
@[expose]
def portOut (n m k : ℕ) (j : Fin m) : Fin (n + (m + k)) :=
  finSumFinEquiv (.inr (finSumFinEquiv (.inl j)))

/-- Port index of leaf slot `r : Fin k` inside `Fin (n + (m + k))`. -/
@[expose]
def portK (n m k : ℕ) (r : Fin k) : Fin (n + (m + k)) :=
  finSumFinEquiv (.inr (finSumFinEquiv (.inr r)))

/-- Extract the leaf index `r : Fin k` if `q = portK n m k r`, else `none`. -/
@[expose]
def portKIdx (n m k : ℕ) (q : Fin (n + (m + k))) : Option (Fin k) :=
  match finSumFinEquiv.symm q with
  | .inl _ => none
  | .inr jk =>
    match finSumFinEquiv.symm jk with
    | .inl _ => none
    | .inr r => some r

/-- `portIn` is injective. -/
theorem portIn_injective (n m k : ℕ) : Function.Injective (portIn n m k) :=
  fun _ _ h ↦ Sum.inl.inj (finSumFinEquiv.injective h)

/-- `portOut` is injective. -/
theorem portOut_injective (n m k : ℕ) : Function.Injective (portOut n m k) :=
  fun _ _ h ↦ Sum.inl.inj (finSumFinEquiv.injective (Sum.inr.inj (finSumFinEquiv.injective h)))

/-- `portK` is injective. -/
theorem portK_injective (n m k : ℕ) : Function.Injective (portK n m k) :=
  fun _ _ h ↦ Sum.inr.inj (finSumFinEquiv.injective (Sum.inr.inj (finSumFinEquiv.injective h)))

/-- External input ports are distinct from external output ports. -/
theorem portIn_ne_portOut (n m k : ℕ) (i : Fin n) (j : Fin m) :
    portIn n m k i ≠ portOut n m k j := fun h ↦ by
  have := finSumFinEquiv.injective h; nomatch this

/-- External input ports are distinct from leaf ports. -/
theorem portIn_ne_portK (n m k : ℕ) (i : Fin n) (r : Fin k) :
    portIn n m k i ≠ portK n m k r := fun h ↦ by
  have := finSumFinEquiv.injective h; nomatch this

/-- External output ports are distinct from leaf ports. -/
theorem portOut_ne_portK (n m k : ℕ) (j : Fin m) (r : Fin k) :
    portOut n m k j ≠ portK n m k r := fun h ↦ by
  have := finSumFinEquiv.injective (Sum.inr.inj (finSumFinEquiv.injective h)); nomatch this

/-- Every `q : Fin (n + (m + k))` is `portIn i`, `portOut j`, or `portK r`. -/
theorem fin_port_cases (n m k : ℕ) (q : Fin (n + (m + k))) :
    (∃ i : Fin n, q = portIn n m k i) ∨
    (∃ j : Fin m, q = portOut n m k j) ∨
    (∃ r : Fin k, q = portK n m k r) := by
  cases h1 : finSumFinEquiv.symm q with
  | inl i => left; exact ⟨i, by rw [portIn, ← h1, Equiv.apply_symm_apply]⟩
  | inr jk =>
    cases h2 : finSumFinEquiv.symm jk with
    | inl j =>
      right; left
      exact ⟨j, by rw [portOut, ← h2, Equiv.apply_symm_apply, ← h1, Equiv.apply_symm_apply]⟩
    | inr r =>
      right; right
      exact ⟨r, by rw [portK, ← h2, Equiv.apply_symm_apply, ← h1, Equiv.apply_symm_apply]⟩

/-- `portKIdx` on an input port is `none`. -/
@[simp]
theorem portKIdx_portIn (n m k : ℕ) (i : Fin n) : portKIdx n m k (portIn n m k i) = none := by
  simp [portKIdx, portIn]

/-- `portKIdx` on an output port is `none`. -/
@[simp]
theorem portKIdx_portOut (n m k : ℕ) (j : Fin m) : portKIdx n m k (portOut n m k j) = none := by
  simp [portKIdx, portOut]

/-- `portKIdx` on a leaf port `portK r` is `some r`. -/
@[simp]
theorem portKIdx_portK (n m k : ℕ) (r : Fin k) : portKIdx n m k (portK n m k r) = some r := by
  simp [portKIdx, portK]

/-- `portKIdx q = some r` iff `q = portK r`. -/
theorem portKIdx_eq_some_iff (n m k : ℕ) (q : Fin (n + (m + k))) (r : Fin k) :
    portKIdx n m k q = some r ↔ q = portK n m k r := by
  rcases fin_port_cases n m k q with ⟨i, rfl⟩ | ⟨j, rfl⟩ | ⟨r', rfl⟩
  · simp [portIn_ne_portK]
  · simp [portOut_ne_portK]
  · simp [(portK_injective n m k).eq_iff]

/-- `isExtPort` is `true` on `portIn i`. -/
@[simp]
theorem isExtPort_portIn (n m k : ℕ) (i : Fin n) : isExtPort n m k (portIn n m k i) = true :=
  isExtPort_inl n m k i

/-- `isExtPort` is `true` on `portOut j`. -/
@[simp]
theorem isExtPort_portOut (n m k : ℕ) (j : Fin m) : isExtPort n m k (portOut n m k j) = true :=
  isExtPort_inr_inl n m k j

/-- `isExtPort` is `false` on `portK r`. -/
@[simp]
theorem isExtPort_portK (n m k : ℕ) (r : Fin k) : isExtPort n m k (portK n m k r) = false :=
  isExtPort_inr_inr n m k r

/-- `hasBufPort` is `Hbd (portIn i)` on `portIn i`. -/
@[simp]
theorem hasBufPort_portIn (n m k : ℕ) (Hbd : Fin (n + (m + k)) → Bool) (i : Fin n) :
    hasBufPort n m k Hbd (portIn n m k i) = Hbd (portIn n m k i) :=
  hasBufPort_of_isExtPort_true (isExtPort_portIn n m k i)

/-- `hasBufPort` is `Hbd (portOut j)` on `portOut j`. -/
@[simp]
theorem hasBufPort_portOut (n m k : ℕ) (Hbd : Fin (n + (m + k)) → Bool) (j : Fin m) :
    hasBufPort n m k Hbd (portOut n m k j) = Hbd (portOut n m k j) :=
  hasBufPort_of_isExtPort_true (isExtPort_portOut n m k j)

/-- `hasBufPort` is always `false` on `portK r`. -/
@[simp]
theorem hasBufPort_portK (n m k : ℕ) (Hbd : Fin (n + (m + k)) → Bool) (r : Fin k) :
    hasBufPort n m k Hbd (portK n m k r) = false :=
  hasBufPort_of_isExtPort_false (isExtPort_portK n m k r)

/-- Inverse of `finSumFinEquiv` on `portIn n m k i`. -/
@[simp]
theorem finSumFinEquiv_symm_portIn (n m k : ℕ) (i : Fin n) :
    finSumFinEquiv.symm (portIn n m k i) = .inl i := by
  simp [portIn]

/-- Inverse of `finSumFinEquiv` on `portOut n m k j`. -/
@[simp]
theorem finSumFinEquiv_symm_portOut (n m k : ℕ) (j : Fin m) :
    finSumFinEquiv.symm (portOut n m k j) = .inr (finSumFinEquiv (.inl j)) := by
  simp [portOut]

/-- Inverse of `finSumFinEquiv` on `portK n m k r`. -/
@[simp]
theorem finSumFinEquiv_symm_portK (n m k : ℕ) (r : Fin k) :
    finSumFinEquiv.symm (portK n m k r) = .inr (finSumFinEquiv (.inr r)) := by
  simp [portK]

/-- `portOut` equals `finSumFinEquiv (.inr (Fin.castAdd k j))`. -/
theorem portOut_eq_inr_castAdd (n m k : ℕ) (j : Fin m) :
    portOut n m k j = finSumFinEquiv (.inr (Fin.castAdd k j)) := by
  rw [portOut, finSumFinEquiv_apply_left]

/-- `portK` equals `finSumFinEquiv (.inr (Fin.natAdd m r))`. -/
theorem portK_eq_inr_natAdd (n m k : ℕ) (r : Fin k) :
    portK n m k r = finSumFinEquiv (.inr (Fin.natAdd m r)) := by
  simp [portK]

/-- Characterization of `hasBufPort q = true`. -/
theorem hasBufPort_eq_true_iff (n m k : ℕ) (Hbd : Fin (n + (m + k)) → Bool)
    (q : Fin (n + (m + k))) :
    hasBufPort n m k Hbd q = true ↔
      Hbd q = true ∧ ((∃ i : Fin n, q = portIn n m k i) ∨ (∃ j : Fin m, q = portOut n m k j)) := by
  rcases fin_port_cases n m k q with ⟨i, rfl⟩ | ⟨j, rfl⟩ | ⟨r, rfl⟩
  · simp
  · simp
  · simp only [hasBufPort_portK, Bool.false_eq_true, false_iff, not_and, not_or, not_exists]
    intro _
    exact ⟨fun i h ↦ portIn_ne_portK n m k i r h.symm, fun j h ↦ portOut_ne_portK n m k j r h.symm⟩

/-! ### 2. Inductive node/wire carriers and `skeletonDiagramWith` / `skeletonDiagram` -/

/-- Node type of `skeletonDiagramWith`: core spiders, graph-edge `H`-gates, boundary-port `H`-gates,
external boundary `Z(0)` buffers, and unfused non-Clifford `Z`-leaves. -/
inductive SkelNode (n m k : ℕ) (adj : Fin (n + (m + k)) → Fin (n + (m + k)) → Bool)
    (Hbd : Fin (n + (m + k)) → Bool) (fused : Fin k → Bool) : Type
  | core (q : Fin (n + (m + k)))
  | edge (e : GraphEdge (n + (m + k)) adj)
  | port (q : {q : Fin (n + (m + k)) // Hbd q = true})
  | buf (qb : {q : Fin (n + (m + k)) // hasBufPort n m k Hbd q = true})
  | leaf (rf : {r : Fin k // fused r = false})
  deriving DecidableEq

/-- Wire type of `skeletonDiagramWith`: external inputs/outputs, graph-edge half-wires, port wires,
buffer wires, and unfused leaf wires. -/
inductive SkelWire (n m k : ℕ) (adj : Fin (n + (m + k)) → Fin (n + (m + k)) → Bool)
    (Hbd : Fin (n + (m + k)) → Bool) (fused : Fin k → Bool) : Type
  | extIn (i : Fin n)
  | extOut (j : Fin m)
  | edge (e : GraphEdge (n + (m + k)) adj) (b : Bool)
  | port (q : {q : Fin (n + (m + k)) // Hbd q = true})
  | buf (qb : {q : Fin (n + (m + k)) // hasBufPort n m k Hbd q = true})
  | leaf (rf : {r : Fin k // fused r = false})
  deriving DecidableEq

/-- Equivalence between `SkelNode` and a balanced sum of finite types (used for `Fintype`). -/
@[expose]
def skelNodeEquivSum (n m k : ℕ) (adj : Fin (n + (m + k)) → Fin (n + (m + k)) → Bool)
    (Hbd : Fin (n + (m + k)) → Bool) (fused : Fin k → Bool) :
    SkelNode n m k adj Hbd fused ≃
      (Fin (n + (m + k)) ⊕ GraphEdge (n + (m + k)) adj) ⊕
        ({q : Fin (n + (m + k)) // Hbd q = true} ⊕
          ({q : Fin (n + (m + k)) // hasBufPort n m k Hbd q = true} ⊕
            {r : Fin k // fused r = false})) where
  toFun
    | .core q => .inl (.inl q)
    | .edge e => .inl (.inr e)
    | .port q => .inr (.inl q)
    | .buf qb => .inr (.inr (.inl qb))
    | .leaf rf => .inr (.inr (.inr rf))
  invFun
    | .inl (.inl q) => .core q
    | .inl (.inr e) => .edge e
    | .inr (.inl q) => .port q
    | .inr (.inr (.inl qb)) => .buf qb
    | .inr (.inr (.inr rf)) => .leaf rf
  left_inv ν := by cases ν <;> rfl
  right_inv x := by rcases x with (q | e) | (q | (qb | rf)) <;> rfl

/-- Equivalence between `SkelWire` and a balanced sum of finite types (used for `Fintype`). -/
@[expose]
def skelWireEquivSum (n m k : ℕ) (adj : Fin (n + (m + k)) → Fin (n + (m + k)) → Bool)
    (Hbd : Fin (n + (m + k)) → Bool) (fused : Fin k → Bool) :
    SkelWire n m k adj Hbd fused ≃
      ((Fin n ⊕ Fin m) ⊕ (GraphEdge (n + (m + k)) adj × Bool)) ⊕
        ({q : Fin (n + (m + k)) // Hbd q = true} ⊕
          ({q : Fin (n + (m + k)) // hasBufPort n m k Hbd q = true} ⊕
            {r : Fin k // fused r = false})) where
  toFun
    | .extIn i => .inl (.inl (.inl i))
    | .extOut j => .inl (.inl (.inr j))
    | .edge e b => .inl (.inr (e, b))
    | .port q => .inr (.inl q)
    | .buf qb => .inr (.inr (.inl qb))
    | .leaf rf => .inr (.inr (.inr rf))
  invFun
    | .inl (.inl (.inl i)) => .extIn i
    | .inl (.inl (.inr j)) => .extOut j
    | .inl (.inr (e, b)) => .edge e b
    | .inr (.inl q) => .port q
    | .inr (.inr (.inl qb)) => .buf qb
    | .inr (.inr (.inr rf)) => .leaf rf
  left_inv w := by cases w <;> rfl
  right_inv x := by rcases x with ((i | j) | ⟨e, b⟩) | (q | (qb | rf)) <;> rfl

/-- Parametrized skeleton diagram on `n` inputs and `m` outputs obtained by attaching `k`
non-Clifford `Z(αs r)` leaves to `bufferedGraphStateDiagram` and fusing every leaf with
`fused r = true` (which must satisfy `Hbd (portK r) = false`) into its adjacent core spider. -/
@[expose]
def skeletonDiagramWith (n m k : ℕ)
    (adj : Fin (n + (m + k)) → Fin (n + (m + k)) → Bool)
    (ph : Fin (n + (m + k)) → ℝ)
    (Hbd : Fin (n + (m + k)) → Bool)
    (αs : Fin k → ℝ) (c : ℂ)
    (fused : Fin k → Bool)
    (hfused : ∀ r : Fin k, fused r = true → Hbd (portK n m k r) = false) :
    ZXDiagram.{0} n m :=
  let : Fintype (SkelNode n m k adj Hbd fused) :=
    Fintype.ofEquiv _ (skelNodeEquivSum n m k adj Hbd fused).symm
  let : Fintype (SkelWire n m k adj Hbd fused) :=
    Fintype.ofEquiv _ (skelWireEquivSum n m k adj Hbd fused).symm
  let embIn : Fin n ↪ SkelWire n m k adj Hbd fused :=
    ⟨SkelWire.extIn, fun _ _ h ↦ SkelWire.extIn.inj h⟩
  let embOut : Fin m ↪ SkelWire n m k adj Hbd fused :=
    ⟨SkelWire.extOut, fun _ _ h ↦ SkelWire.extOut.inj h⟩
  { Node := SkelNode n m k adj Hbd fused
    Wire := SkelWire n m k adj Hbd fused
    adj := fun ν w ↦
      match ν, w with
      | .core q, .extIn i => q = portIn n m k i ∧ Hbd q = false
      | .core q, .extOut j => q = portOut n m k j ∧ Hbd q = false
      | .core q, .edge e false => e.1.1 = q
      | .core q, .edge e true => e.1.2 = q
      | .core q, .port q' => q'.1 = q
      | .core q, .leaf rf => q = portK n m k rf.1 ∧ Hbd q = false
      | .edge e, .edge e' _ => e' = e
      | .port q, .port q' => q' = q
      | .port q, .buf qb => qb.1 = q.1
      | .port q, .leaf rf => portK n m k rf.1 = q.1
      | .buf qb, .extIn i => portIn n m k i = qb.1
      | .buf qb, .extOut j => portOut n m k j = qb.1
      | .buf qb, .buf qb' => qb' = qb
      | .leaf rf, .leaf rf' => rf' = rf
      | _, _ => False
    decAdj := fun ν w ↦ by
      cases ν <;> cases w <;> first | infer_instance | (rename_i b; cases b <;> infer_instance)
    nodeType := fun ν ↦
      match ν with
      | .core _ => .Z
      | .edge _ => .H
      | .port _ => .H
      | .buf _ => .Z
      | .leaf _ => .Z
    phase := fun ν ↦
      match ν with
      | .core q =>
        match portKIdx n m k q with
        | some r => if fused r then ph q + αs r else ph q
        | none => ph q
      | .edge _ => 0
      | .port _ => 0
      | .buf _ => 0
      | .leaf rf => αs rf.1
    inputs := embIn
    outputs := embOut
    scalar := c
    phase_H := fun ν h ↦ by cases ν <;> first | rfl | nomatch h
    card_adj_H := fun ν h ↦ by
      classical
      cases ν with
      | core _ | buf _ | leaf _ => nomatch h
      | edge e =>
        refine Finset.card_eq_two.mpr ⟨.edge e false, .edge e true, (by simp), ?_⟩
        ext w; cases w with
        | edge e' b => cases b <;> simp
        | extIn _ | extOut _ | port _ | buf _ | leaf _ => simp
      | port q =>
        rcases fin_port_cases n m k q.1 with ⟨i, hq⟩ | ⟨j, hq⟩ | ⟨r, hq⟩
        · have hb : hasBufPort n m k Hbd q.1 = true := by rw [hq, hasBufPort_portIn, ← hq, q.2]
          refine Finset.card_eq_two.mpr ⟨.port q, .buf ⟨q.1, hb⟩, (by simp), ?_⟩
          ext w; cases w with
          | extIn _ | extOut _ | edge _ _ | port _ => simp
          | buf qb => simp [Subtype.ext_iff]
          | leaf rf =>
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Finset.mem_singleton, reduceCtorEq, or_self, iff_false]
            rw [hq]; exact Ne.symm (portIn_ne_portK n m k i rf.1)
        · have hb : hasBufPort n m k Hbd q.1 = true := by rw [hq, hasBufPort_portOut, ← hq, q.2]
          refine Finset.card_eq_two.mpr ⟨.port q, .buf ⟨q.1, hb⟩, (by simp), ?_⟩
          ext w; cases w with
          | extIn _ | extOut _ | edge _ _ | port _ => simp
          | buf qb => simp [Subtype.ext_iff]
          | leaf rf =>
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Finset.mem_singleton, reduceCtorEq, or_self, iff_false]
            rw [hq]; exact Ne.symm (portOut_ne_portK n m k j rf.1)
        · have hrf : fused r = false := by
            cases hfr : fused r with
            | false => rfl
            | true =>
              have hF := hfused r hfr; rw [← hq, q.2] at hF; cases hF
          refine Finset.card_eq_two.mpr ⟨.port q, .leaf ⟨r, hrf⟩, (by simp), ?_⟩
          ext w; cases w with
          | extIn _ | extOut _ | edge _ _ | port _ => simp
          | buf qb =>
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Finset.mem_singleton, reduceCtorEq, or_self, iff_false]
            intro hEq; have := qb.2; rw [hEq, hq, hasBufPort_portK] at this; cases this
          | leaf rf =>
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Finset.mem_singleton, reduceCtorEq, false_or, SkelWire.leaf.injEq, Subtype.ext_iff]
            rw [hq]; exact (portK_injective n m k).eq_iff
    wire_endpoints := fun w ↦ by
      classical
      cases w with
      | extIn i =>
        have hI : (SkelWire.extIn i : SkelWire n m k adj Hbd fused) ∈ Set.range embIn := ⟨i, rfl⟩
        have hnotO : (SkelWire.extIn i : SkelWire n m k adj Hbd fused) ∉ Set.range embOut := by
          rintro ⟨_, h⟩; nomatch h
        have h1 : (Finset.univ.filter fun ν : SkelNode n m k adj Hbd fused ↦
            match ν with
            | .core q => q = portIn n m k i ∧ Hbd q = false
            | .buf qb => portIn n m k i = qb.1
            | _ => False).card = 1 := by
          cases hH : Hbd (portIn n m k i) with
          | false =>
            refine Finset.card_eq_one.mpr ⟨.core (portIn n m k i), ?_⟩
            ext ν; cases ν with
            | core q =>
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
                SkelNode.core.injEq]
              exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h ▸ hH⟩⟩
            | buf qb =>
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
                reduceCtorEq, iff_false]
              intro hEq; have := qb.2; rw [← hEq, hasBufPort_portIn, hH] at this; cases this
            | edge _ | port _ | leaf _ => simp
          | true =>
            have hb : hasBufPort n m k Hbd (portIn n m k i) = true := by rw [hasBufPort_portIn, hH]
            refine Finset.card_eq_one.mpr ⟨.buf ⟨portIn n m k i, hb⟩, ?_⟩
            ext ν; cases ν with
            | core q =>
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
                reduceCtorEq, iff_false]
              rintro ⟨rfl, hf⟩; rw [hH] at hf; cases hf
            | buf qb =>
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
                SkelNode.buf.injEq, Subtype.ext_iff]
              exact eq_comm
            | edge _ | port _ | leaf _ => simp
        simp only [hI, hnotO, ↓reduceIte, add_zero]
        refine congrArg (· + 1) ?_
        convert h1 using 2
        ext ν; cases ν <;> simp
      | extOut j =>
        have hnotI : (SkelWire.extOut j : SkelWire n m k adj Hbd fused) ∉ Set.range embIn := by
          rintro ⟨_, h⟩; nomatch h
        have hO : (SkelWire.extOut j : SkelWire n m k adj Hbd fused) ∈ Set.range embOut := ⟨j, rfl⟩
        have h1 : (Finset.univ.filter fun ν : SkelNode n m k adj Hbd fused ↦
            match ν with
            | .core q => q = portOut n m k j ∧ Hbd q = false
            | .buf qb => portOut n m k j = qb.1
            | _ => False).card = 1 := by
          cases hH : Hbd (portOut n m k j) with
          | false =>
            refine Finset.card_eq_one.mpr ⟨.core (portOut n m k j), ?_⟩
            ext ν; cases ν with
            | core q =>
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
                SkelNode.core.injEq]
              exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h ▸ hH⟩⟩
            | buf qb =>
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
                reduceCtorEq, iff_false]
              intro hEq; have := qb.2; rw [← hEq, hasBufPort_portOut, hH] at this; cases this
            | edge _ | port _ | leaf _ => simp
          | true =>
            have hb : hasBufPort n m k Hbd (portOut n m k j) = true := by
              rw [hasBufPort_portOut, hH]
            refine Finset.card_eq_one.mpr ⟨.buf ⟨portOut n m k j, hb⟩, ?_⟩
            ext ν; cases ν with
            | core q =>
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
                reduceCtorEq, iff_false]
              rintro ⟨rfl, hf⟩; rw [hH] at hf; cases hf
            | buf qb =>
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
                SkelNode.buf.injEq, Subtype.ext_iff]
              exact eq_comm
            | edge _ | port _ | leaf _ => simp
        simp only [hnotI, hO, ↓reduceIte, add_zero]
        refine congrArg (· + 1) ?_
        convert h1 using 2
        ext ν; cases ν <;> simp
      | edge e b =>
        have hnotI : (SkelWire.edge e b : SkelWire n m k adj Hbd fused) ∉ Set.range embIn := by
          rintro ⟨_, h⟩; nomatch h
        have hnotO : (SkelWire.edge e b : SkelWire n m k adj Hbd fused) ∉ Set.range embOut := by
          rintro ⟨_, h⟩; nomatch h
        simp only [hnotI, hnotO, ↓reduceIte, add_zero]
        cases b with
        | false =>
          refine Finset.card_eq_two.mpr ⟨.core e.1.1, .edge e, (by simp), ?_⟩
          ext ν; cases ν with
          | core _ =>
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Finset.mem_singleton, SkelNode.core.injEq, reduceCtorEq, or_false]; exact eq_comm
          | edge _ =>
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Finset.mem_singleton, SkelNode.edge.injEq, reduceCtorEq, false_or]; exact eq_comm
          | port _ | buf _ | leaf _ => simp
        | true =>
          refine Finset.card_eq_two.mpr ⟨.core e.1.2, .edge e, (by simp), ?_⟩
          ext ν; cases ν with
          | core _ =>
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Finset.mem_singleton, SkelNode.core.injEq, reduceCtorEq, or_false]; exact eq_comm
          | edge _ =>
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Finset.mem_singleton, SkelNode.edge.injEq, reduceCtorEq, false_or]; exact eq_comm
          | port _ | buf _ | leaf _ => simp
      | port q =>
        have hnotI : (SkelWire.port q : SkelWire n m k adj Hbd fused) ∉ Set.range embIn := by
          rintro ⟨_, h⟩; nomatch h
        have hnotO : (SkelWire.port q : SkelWire n m k adj Hbd fused) ∉ Set.range embOut := by
          rintro ⟨_, h⟩; nomatch h
        simp only [hnotI, hnotO, ↓reduceIte, add_zero]
        refine Finset.card_eq_two.mpr ⟨.core q.1, .port q, (by simp), ?_⟩
        ext ν; cases ν with
        | core _ =>
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton, SkelNode.core.injEq, reduceCtorEq, or_false]; exact eq_comm
        | port _ =>
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton, SkelNode.port.injEq, reduceCtorEq, false_or]; exact eq_comm
        | edge _ | buf _ | leaf _ => simp
      | buf qb =>
        have hnotI : (SkelWire.buf qb : SkelWire n m k adj Hbd fused) ∉ Set.range embIn := by
          rintro ⟨_, h⟩; nomatch h
        have hnotO : (SkelWire.buf qb : SkelWire n m k adj Hbd fused) ∉ Set.range embOut := by
          rintro ⟨_, h⟩; nomatch h
        simp only [hnotI, hnotO, ↓reduceIte, add_zero]
        have hHq : Hbd qb.1 = true := ((hasBufPort_eq_true_iff n m k Hbd qb.1).mp qb.2).1
        refine Finset.card_eq_two.mpr ⟨.port ⟨qb.1, hHq⟩, .buf qb, (by simp), ?_⟩
        ext ν; cases ν with
        | port _ =>
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton, SkelNode.port.injEq, reduceCtorEq, or_false, Subtype.ext_iff]
          exact eq_comm
        | buf _ =>
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton, SkelNode.buf.injEq, reduceCtorEq, false_or]; exact eq_comm
        | core _ | edge _ | leaf _ => simp
      | leaf rf =>
        have hnotI : (SkelWire.leaf rf : SkelWire n m k adj Hbd fused) ∉ Set.range embIn := by
          rintro ⟨_, h⟩; nomatch h
        have hnotO : (SkelWire.leaf rf : SkelWire n m k adj Hbd fused) ∉ Set.range embOut := by
          rintro ⟨_, h⟩; nomatch h
        simp only [hnotI, hnotO, ↓reduceIte, add_zero]
        cases hH : Hbd (portK n m k rf.1) with
        | false =>
          refine Finset.card_eq_two.mpr ⟨.core (portK n m k rf.1), .leaf rf, (by simp), ?_⟩
          ext ν; cases ν with
          | core q =>
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Finset.mem_singleton, SkelNode.core.injEq, reduceCtorEq, or_false]
            exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h ▸ hH⟩⟩
          | port q' =>
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Finset.mem_singleton, reduceCtorEq, or_self, iff_false]
            intro hEq; rw [hEq, q'.2] at hH; cases hH
          | leaf _ =>
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Finset.mem_singleton, SkelNode.leaf.injEq, reduceCtorEq, false_or]; exact eq_comm
          | edge _ | buf _ => simp
        | true =>
          refine Finset.card_eq_two.mpr ⟨.port ⟨portK n m k rf.1, hH⟩, .leaf rf, (by simp), ?_⟩
          ext ν; cases ν with
          | core q =>
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Finset.mem_singleton, reduceCtorEq, or_self, iff_false]
            rintro ⟨rfl, hf⟩; rw [hH] at hf; cases hf
          | port _ =>
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Finset.mem_singleton, SkelNode.port.injEq, reduceCtorEq, or_false, Subtype.ext_iff]
            exact eq_comm
          | leaf _ =>
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Finset.mem_singleton, SkelNode.leaf.injEq, reduceCtorEq, false_or]; exact eq_comm
          | edge _ | buf _ => simp }

/-- Adjacent wires of a leaf spider in `skeletonDiagramWith`. -/
theorem skeletonDiagramWith_adjWires_leaf {k : ℕ}
    (adj : Fin (n + (m + k)) → Fin (n + (m + k)) → Bool)
    (ph : Fin (n + (m + k)) → ℝ) (Hbd : Fin (n + (m + k)) → Bool)
    (αs : Fin k → ℝ) (c : ℂ) (fused : Fin k → Bool)
    (hfused : ∀ r : Fin k, fused r = true → Hbd (portK n m k r) = false)
    (rf : {r : Fin k // fused r = false}) :
    (skeletonDiagramWith n m k adj ph Hbd αs c fused hfused).adjWires (SkelNode.leaf rf) =
      {SkelWire.leaf rf} := by
  ext w
  refine ((skeletonDiagramWith n m k adj ph Hbd αs c fused hfused).mem_adjWires_iff _ w).trans ?_
  refine Iff.trans ?_ Finset.mem_singleton.symm
  cases w <;> simp [skeletonDiagramWith]

/-- The fully fused graph-like skeleton diagram `skeletonDiagram`, obtained from
`skeletonDiagramWith` by setting `fused r := !Hbd (portK n m k r)`. -/
@[expose]
def skeletonDiagram (n m k : ℕ)
    (adj : Fin (n + (m + k)) → Fin (n + (m + k)) → Bool)
    (ph : Fin (n + (m + k)) → ℝ)
    (Hbd : Fin (n + (m + k)) → Bool)
    (αs : Fin k → ℝ) (c : ℂ) : ZXDiagram.{0} n m :=
  skeletonDiagramWith n m k adj ph Hbd αs c (fun r ↦ !Hbd (portK n m k r)) (fun r h ↦ by
    cases hH : Hbd (portK n m k r) <;> simp [hH] at h ⊢)

/-- Adjacent wires of a buffered boundary port `H`-gate in `skeletonDiagram`. -/
theorem skeletonDiagram_adjWires_port_buf {k : ℕ}
    (adj : Fin (n + (m + k)) → Fin (n + (m + k)) → Bool)
    (ph : Fin (n + (m + k)) → ℝ) (Hbd : Fin (n + (m + k)) → Bool)
    (αs : Fin k → ℝ) (c : ℂ)
    (q₀ : Fin (n + (m + k))) (hH : Hbd q₀ = true) (hb : hasBufPort n m k Hbd q₀ = true) :
    (skeletonDiagram n m k adj ph Hbd αs c).adjWires (SkelNode.port ⟨q₀, hH⟩) =
      {SkelWire.port ⟨q₀, hH⟩, SkelWire.buf ⟨q₀, hb⟩} := by
  ext e
  refine ((skeletonDiagram n m k adj ph Hbd αs c).mem_adjWires_iff _ e).trans ?_
  refine Iff.trans ?_ (Finset.mem_insert.trans (or_congr_right Finset.mem_singleton)).symm
  cases e with
  | port q'' =>
    simp only [skeletonDiagram, skeletonDiagramWith, SkelWire.port.injEq, reduceCtorEq, or_false]
  | buf qb =>
    simp only [skeletonDiagram, skeletonDiagramWith, SkelWire.buf.injEq, reduceCtorEq, false_or,
      Subtype.ext_iff]
  | leaf rf =>
    simp only [skeletonDiagram, skeletonDiagramWith, reduceCtorEq, or_self, iff_false]
    intro hEq; rw [← hEq, hasBufPort_portK] at hb; cases hb
  | extIn _ | extOut _ | edge _ _ => simp [skeletonDiagram, skeletonDiagramWith]

/-- Adjacent wires of a leaf-side port `H`-gate in `skeletonDiagram`. -/
theorem skeletonDiagram_adjWires_port_leaf {k : ℕ}
    (adj : Fin (n + (m + k)) → Fin (n + (m + k)) → Bool)
    (ph : Fin (n + (m + k)) → ℝ) (Hbd : Fin (n + (m + k)) → Bool)
    (αs : Fin k → ℝ) (c : ℂ) (r : Fin k) (hH : Hbd (portK n m k r) = true) :
    (skeletonDiagram n m k adj ph Hbd αs c).adjWires (SkelNode.port ⟨portK n m k r, hH⟩) =
      {SkelWire.port ⟨portK n m k r, hH⟩, SkelWire.leaf ⟨r, by simp [hH]⟩} := by
  ext e
  refine ((skeletonDiagram n m k adj ph Hbd αs c).mem_adjWires_iff _ e).trans ?_
  refine Iff.trans ?_ (Finset.mem_insert.trans (or_congr_right Finset.mem_singleton)).symm
  cases e with
  | port _ =>
    simp only [skeletonDiagram, skeletonDiagramWith, SkelWire.port.injEq, reduceCtorEq, or_false]
  | leaf rf' =>
    simp only [skeletonDiagram, skeletonDiagramWith, SkelWire.leaf.injEq, reduceCtorEq, false_or,
      Subtype.ext_iff]
    exact (portK_injective n m k).eq_iff
  | buf qb =>
    simp only [skeletonDiagram, skeletonDiagramWith, reduceCtorEq, or_self, iff_false]
    intro hEq; have := qb.2; rw [hEq, hasBufPort_portK] at this; cases this
  | extIn _ | extOut _ | edge _ _ => simp [skeletonDiagram, skeletonDiagramWith]

/-- Adjacent wires of an input buffer spider in `skeletonDiagram`. -/
theorem skeletonDiagram_adjWires_buf_in {k : ℕ}
    (adj : Fin (n + (m + k)) → Fin (n + (m + k)) → Bool)
    (ph : Fin (n + (m + k)) → ℝ) (Hbd : Fin (n + (m + k)) → Bool)
    (αs : Fin k → ℝ) (c : ℂ) (i : Fin n) (hb : hasBufPort n m k Hbd (portIn n m k i) = true) :
    (skeletonDiagram n m k adj ph Hbd αs c).adjWires (SkelNode.buf ⟨portIn n m k i, hb⟩) =
      {SkelWire.extIn i, SkelWire.buf ⟨portIn n m k i, hb⟩} := by
  ext e
  refine ((skeletonDiagram n m k adj ph Hbd αs c).mem_adjWires_iff _ e).trans ?_
  refine Iff.trans ?_ (Finset.mem_insert.trans (or_congr_right Finset.mem_singleton)).symm
  cases e with
  | extIn i' =>
    simp only [skeletonDiagram, skeletonDiagramWith, SkelWire.extIn.injEq, reduceCtorEq, or_false]
    exact (portIn_injective n m k).eq_iff
  | extOut j' =>
    simp only [skeletonDiagram, skeletonDiagramWith, reduceCtorEq, or_self, iff_false]
    exact Ne.symm (portIn_ne_portOut n m k i j')
  | buf _ =>
    simp only [skeletonDiagram, skeletonDiagramWith, SkelWire.buf.injEq, reduceCtorEq, false_or]
  | edge _ _ | port _ | leaf _ => simp [skeletonDiagram, skeletonDiagramWith]

/-- Unique node adjacent to an external input wire behind a boundary `H`-gate in
`skeletonDiagram`. -/
theorem skeletonDiagram_adj_extIn_of_Hbd {k : ℕ}
    (adj : Fin (n + (m + k)) → Fin (n + (m + k)) → Bool)
    (ph : Fin (n + (m + k)) → ℝ) (Hbd : Fin (n + (m + k)) → Bool)
    (αs : Fin k → ℝ) (c : ℂ) (i : Fin n) (hH : Hbd (portIn n m k i) = true)
    (hb : hasBufPort n m k Hbd (portIn n m k i) = true)
    (ν' : (skeletonDiagram n m k adj ph Hbd αs c).Node) :
    (skeletonDiagram n m k adj ph Hbd αs c).adj ν' (SkelWire.extIn i) ↔
      ν' = SkelNode.buf ⟨portIn n m k i, hb⟩ := by
  cases ν' with
  | core _ =>
    simp only [skeletonDiagram, skeletonDiagramWith, reduceCtorEq, iff_false]
    rintro ⟨rfl, hf⟩; rw [hH] at hf; cases hf
  | buf _ =>
    simp only [skeletonDiagram, skeletonDiagramWith, SkelNode.buf.injEq, Subtype.ext_iff]
    exact eq_comm
  | edge _ | port _ | leaf _ => simp [skeletonDiagram, skeletonDiagramWith]

/-- Adjacent wires of an output buffer spider in `skeletonDiagram`. -/
theorem skeletonDiagram_adjWires_buf_out {k : ℕ}
    (adj : Fin (n + (m + k)) → Fin (n + (m + k)) → Bool)
    (ph : Fin (n + (m + k)) → ℝ) (Hbd : Fin (n + (m + k)) → Bool)
    (αs : Fin k → ℝ) (c : ℂ) (j : Fin m) (hb : hasBufPort n m k Hbd (portOut n m k j) = true) :
    (skeletonDiagram n m k adj ph Hbd αs c).adjWires (SkelNode.buf ⟨portOut n m k j, hb⟩) =
      {SkelWire.extOut j, SkelWire.buf ⟨portOut n m k j, hb⟩} := by
  ext e
  refine ((skeletonDiagram n m k adj ph Hbd αs c).mem_adjWires_iff _ e).trans ?_
  refine Iff.trans ?_ (Finset.mem_insert.trans (or_congr_right Finset.mem_singleton)).symm
  cases e with
  | extIn i' =>
    simp only [skeletonDiagram, skeletonDiagramWith, reduceCtorEq, or_self, iff_false]
    exact portIn_ne_portOut n m k i' j
  | extOut j' =>
    simp only [skeletonDiagram, skeletonDiagramWith, SkelWire.extOut.injEq, reduceCtorEq, or_false]
    exact (portOut_injective n m k).eq_iff
  | buf _ =>
    simp only [skeletonDiagram, skeletonDiagramWith, SkelWire.buf.injEq, reduceCtorEq, false_or]
  | edge _ _ | port _ | leaf _ => simp [skeletonDiagram, skeletonDiagramWith]

/-- Unique node adjacent to an external output wire behind a boundary `H`-gate in
`skeletonDiagram`. -/
theorem skeletonDiagram_adj_extOut_of_Hbd {k : ℕ}
    (adj : Fin (n + (m + k)) → Fin (n + (m + k)) → Bool)
    (ph : Fin (n + (m + k)) → ℝ) (Hbd : Fin (n + (m + k)) → Bool)
    (αs : Fin k → ℝ) (c : ℂ) (j : Fin m) (hH : Hbd (portOut n m k j) = true)
    (hb : hasBufPort n m k Hbd (portOut n m k j) = true)
    (ν' : (skeletonDiagram n m k adj ph Hbd αs c).Node) :
    (skeletonDiagram n m k adj ph Hbd αs c).adj ν' (SkelWire.extOut j) ↔
      ν' = SkelNode.buf ⟨portOut n m k j, hb⟩ := by
  cases ν' with
  | core _ =>
    simp only [skeletonDiagram, skeletonDiagramWith, reduceCtorEq, iff_false]
    rintro ⟨rfl, hf⟩; rw [hH] at hf; cases hf
  | buf _ =>
    simp only [skeletonDiagram, skeletonDiagramWith, SkelNode.buf.injEq, Subtype.ext_iff]
    exact eq_comm
  | edge _ | port _ | leaf _ => simp [skeletonDiagram, skeletonDiagramWith]

/-! ### 3. `skeletonDiagram` is graph-like (`IsGraphLike`) -/

/-- `skeletonDiagram` satisfies all eight structural conditions of `IsGraphLike`
(Definition 2.10, Section 2.3). -/
theorem skeletonDiagram_isGraphLike (k : ℕ)
    (adj : Fin (n + (m + k)) → Fin (n + (m + k)) → Bool)
    (ph : Fin (n + (m + k)) → ℝ)
    (Hbd : Fin (n + (m + k)) → Bool)
    (αs : Fin k → ℝ) (c : ℂ) :
    (skeletonDiagram n m k adj ph Hbd αs c).IsGraphLike := by
  let S := skeletonDiagram n m k adj ph Hbd αs c
  let nCore (q : Fin (n + (m + k))) : S.Node := SkelNode.core q
  let nEdge (e : GraphEdge (n + (m + k)) adj) : S.Node := SkelNode.edge e
  let nPort (q : {q : Fin (n + (m + k)) // Hbd q = true}) : S.Node := SkelNode.port q
  let nBuf (qb : {q : Fin (n + (m + k)) // hasBufPort n m k Hbd q = true}) : S.Node :=
    SkelNode.buf qb
  let nLeaf (rf : {r : Fin k // (!Hbd (portK n m k r)) = false}) : S.Node := SkelNode.leaf rf
  have hH_leaf : ∀ rf : {r : Fin k // (!Hbd (portK n m k r)) = false},
      Hbd (portK n m k rf.1) = true := fun rf ↦ by
    cases hH : Hbd (portK n m k rf.1) with
    | true => rfl
    | false => have := rf.2; simp [hH] at this
  refine {
    spiders_Z := fun ν hsp ↦ by
      rw [S.isSpider_iff] at hsp
      cases ν with
      | core _ | buf _ | leaf _ => rfl
      | edge _ | port _ => rcases hsp with h | h <;> nomatch h
    internal_Z_H := fun w hnotI hnotO ↦ by
      cases w with
      | extIn i => exact (hnotI ((S.mem_inputSet_iff _).mpr ⟨i, rfl⟩)).elim
      | extOut j => exact (hnotO ((S.mem_outputSet_iff _).mpr ⟨j, rfl⟩)).elim
      | edge e b =>
        cases b with
        | false =>
          refine ⟨nCore e.1.1, nEdge e, rfl, rfl, ?_⟩
          ext ν; refine (S.mem_adjNodes_iff _ _).trans ?_
          rw [Finset.mem_insert, Finset.mem_singleton]
          cases ν with
          | core _ =>
            simp only [S, nCore, nEdge, skeletonDiagram, skeletonDiagramWith, SkelNode.core.injEq,
              reduceCtorEq, or_false]; exact eq_comm
          | edge _ =>
            simp only [S, nCore, nEdge, skeletonDiagram, skeletonDiagramWith, SkelNode.edge.injEq,
              reduceCtorEq, false_or]; exact eq_comm
          | port _ | buf _ | leaf _ => simp [S, nCore, nEdge, skeletonDiagram, skeletonDiagramWith]
        | true =>
          refine ⟨nCore e.1.2, nEdge e, rfl, rfl, ?_⟩
          ext ν; refine (S.mem_adjNodes_iff _ _).trans ?_
          rw [Finset.mem_insert, Finset.mem_singleton]
          cases ν with
          | core _ =>
            simp only [S, nCore, nEdge, skeletonDiagram, skeletonDiagramWith, SkelNode.core.injEq,
              reduceCtorEq, or_false]; exact eq_comm
          | edge _ =>
            simp only [S, nCore, nEdge, skeletonDiagram, skeletonDiagramWith, SkelNode.edge.injEq,
              reduceCtorEq, false_or]; exact eq_comm
          | port _ | buf _ | leaf _ => simp [S, nCore, nEdge, skeletonDiagram, skeletonDiagramWith]
      | port q =>
        refine ⟨nCore q.1, nPort q, rfl, rfl, ?_⟩
        ext ν; refine (S.mem_adjNodes_iff _ _).trans ?_
        rw [Finset.mem_insert, Finset.mem_singleton]
        cases ν with
        | core _ =>
          simp only [S, nCore, nPort, skeletonDiagram, skeletonDiagramWith, SkelNode.core.injEq,
            reduceCtorEq, or_false]; exact eq_comm
        | port _ =>
          simp only [S, nCore, nPort, skeletonDiagram, skeletonDiagramWith, SkelNode.port.injEq,
            reduceCtorEq, false_or]; exact eq_comm
        | edge _ | buf _ | leaf _ => simp [S, nCore, nPort, skeletonDiagram, skeletonDiagramWith]
      | buf qb =>
        have hHq : Hbd qb.1 = true := ((hasBufPort_eq_true_iff n m k Hbd qb.1).mp qb.2).1
        refine ⟨nBuf qb, nPort ⟨qb.1, hHq⟩, rfl, rfl, ?_⟩
        ext ν; refine (S.mem_adjNodes_iff _ _).trans ?_
        rw [Finset.mem_insert, Finset.mem_singleton]
        cases ν with
        | port _ =>
          simp only [S, nBuf, nPort, skeletonDiagram, skeletonDiagramWith, reduceCtorEq, false_or,
            SkelNode.port.injEq, Subtype.ext_iff]; exact eq_comm
        | buf _ =>
          simp only [S, nBuf, nPort, skeletonDiagram, skeletonDiagramWith, SkelNode.buf.injEq,
            reduceCtorEq, or_false]; exact eq_comm
        | core _ | edge _ | leaf _ => simp [S, nBuf, nPort, skeletonDiagram, skeletonDiagramWith]
      | leaf rf =>
        have hHr : Hbd (portK n m k rf.1) = true := hH_leaf rf
        refine ⟨nLeaf rf, nPort ⟨portK n m k rf.1, hHr⟩, rfl, rfl, ?_⟩
        ext ν; refine (S.mem_adjNodes_iff _ _).trans ?_
        rw [Finset.mem_insert, Finset.mem_singleton]
        cases ν with
        | core _ =>
          simp only [S, nLeaf, nPort, skeletonDiagram, skeletonDiagramWith, reduceCtorEq, or_self,
            iff_false]
          rintro ⟨rfl, hf⟩; rw [hHr] at hf; cases hf
        | port _ =>
          simp only [S, nLeaf, nPort, skeletonDiagram, skeletonDiagramWith, reduceCtorEq, false_or,
            SkelNode.port.injEq, Subtype.ext_iff]; exact eq_comm
        | leaf _ =>
          simp only [S, nLeaf, nPort, skeletonDiagram, skeletonDiagramWith, SkelNode.leaf.injEq,
            reduceCtorEq, or_false]; exact eq_comm
        | edge _ | buf _ => simp [S, nLeaf, nPort, skeletonDiagram, skeletonDiagramWith]
    no_self_loop := fun h w₁ w₂ ν hH hsp hne hpair ha₁ ha₂ ↦ by
      have hm1 : S.adj h w₁ := (S.mem_adjWires_iff h w₁).mp (by rw [hpair]; simp)
      have hm2 : S.adj h w₂ := (S.mem_adjWires_iff h w₂).mp (by rw [hpair]; simp)
      rw [S.isHGate_iff] at hH
      rw [S.isSpider_iff] at hsp
      cases h with
      | core _ | buf _ | leaf _ => nomatch hH
      | edge e =>
        cases w₁ with
        | extIn _ | extOut _ | port _ | buf _ | leaf _ => exact hm1
        | edge e₁ b₁ =>
          cases w₂ with
          | extIn _ | extOut _ | port _ | buf _ | leaf _ => exact hm2
          | edge e₂ b₂ =>
            have h1 : e₁ = e := hm1; have h2 : e₂ = e := hm2
            rcases h1.symm with rfl; rcases h2.symm with rfl
            cases b₁ <;> cases b₂
            · exact hne rfl
            · cases ν with
              | core q => have hlt := e.2.1; rw [ha₁, ha₂] at hlt; exact lt_irrefl q hlt
              | edge _ | port _ => rcases hsp with h | h <;> nomatch h
              | buf _ | leaf _ => exact ha₁
            · cases ν with
              | core q => have hlt := e.2.1; rw [ha₁, ha₂] at hlt; exact lt_irrefl q hlt
              | edge _ | port _ => rcases hsp with h | h <;> nomatch h
              | buf _ | leaf _ => exact ha₁
            · exact hne rfl
      | port q =>
        cases w₁ with
        | extIn _ | extOut _ | edge _ _ => exact hm1
        | port q₁ =>
          have hq1 : q₁ = q := hm1; rcases hq1.symm with rfl
          cases w₂ with
          | extIn _ | extOut _ | edge _ _ => exact hm2
          | port q₂ => have hq2 : q₂ = q := hm2; rcases hq2.symm with rfl; exact hne rfl
          | buf _ =>
            cases ν with
            | core _ | leaf _ => exact ha₂
            | buf _ => exact ha₁
            | edge _ | port _ => rcases hsp with h | h <;> nomatch h
          | leaf rf =>
            cases ν with
            | core q' =>
              change q' = portK n m k rf.1 ∧ Hbd q' = false at ha₂
              have hT := hH_leaf rf; rw [ha₂.1, hT] at ha₂; cases ha₂.2
            | edge _ | port _ => rcases hsp with h | h <;> nomatch h
            | buf _ | leaf _ => exact ha₁
        | buf qb =>
          cases w₂ with
          | extIn _ | extOut _ | edge _ _ => exact hm2
          | port _ =>
            cases ν with
            | core _ | leaf _ => exact ha₁
            | buf _ => exact ha₂
            | edge _ | port _ => rcases hsp with h | h <;> nomatch h
          | buf qb₂ =>
            have : qb = qb₂ := Subtype.ext (hm1.trans hm2.symm)
            exact hne (by subst this; rfl)
          | leaf rf =>
            have h1 : qb.1 = q.1 := hm1; have h2 : portK n m k rf.1 = q.1 := hm2
            have := qb.2; rw [h1, ← h2, hasBufPort_portK] at this; cases this
        | leaf rf =>
          cases w₂ with
          | extIn _ | extOut _ | edge _ _ => exact hm2
          | port _ =>
            cases ν with
            | core q' =>
              change q' = portK n m k rf.1 ∧ Hbd q' = false at ha₁
              have hT := hH_leaf rf; rw [ha₁.1, hT] at ha₁; cases ha₁.2
            | edge _ | port _ => rcases hsp with h | h <;> nomatch h
            | buf _ | leaf _ => exact ha₂
          | buf qb =>
            have h1 : portK n m k rf.1 = q.1 := hm1; have h2 : qb.1 = q.1 := hm2
            have := qb.2; rw [h2, ← h1, hasBufPort_portK] at this; cases this
          | leaf rf₂ =>
            have : rf = rf₂ := Subtype.ext ((portK_injective n m k) (hm1.trans hm2.symm))
            exact hne (by subst this; rfl)
    no_parallel_H := fun h₁ h₂ w₁ w₂ w₁' w₂' ν₁ ν₂ hH₁ hH₂ hne₁ hp₁ hne₂ hp₂
        ha₁ ha₂ ha₁' ha₂' hsp₁ hsp₂ ↦ by
      have hm1 : S.adj h₁ w₁ := (S.mem_adjWires_iff _ _).mp (by rw [hp₁]; simp)
      have hm2 : S.adj h₁ w₂ := (S.mem_adjWires_iff _ _).mp (by rw [hp₁]; simp)
      have hm1' : S.adj h₂ w₁' := (S.mem_adjWires_iff _ _).mp (by rw [hp₂]; simp)
      have hm2' : S.adj h₂ w₂' := (S.mem_adjWires_iff _ _).mp (by rw [hp₂]; simp)
      have hedge : ∀ (e : GraphEdge (n + (m + k)) adj) (wA wB : S.Wire) (u v : S.Node),
          wA ≠ wB → S.adj (SkelNode.edge e) wA → S.adj (SkelNode.edge e) wB →
          S.adj u wA → S.adj v wB → S.IsSpider u → S.IsSpider v →
          (u = SkelNode.core e.1.1 ∧ v = SkelNode.core e.1.2) ∨
          (u = SkelNode.core e.1.2 ∧ v = SkelNode.core e.1.1) := by
        intro e wA wB u v hne hA hB hu hv hsu hsv
        rw [S.isSpider_iff] at hsu hsv
        cases wA with
        | extIn _ | extOut _ | port _ | buf _ | leaf _ => exact hA.elim
        | edge eA bA =>
          cases wB with
          | extIn _ | extOut _ | port _ | buf _ | leaf _ => exact hB.elim
          | edge eB bB =>
            have h1 : eA = e := hA; have h2 : eB = e := hB
            rcases h1.symm with rfl; rcases h2.symm with rfl
            cases u with
            | edge _ | port _ => rcases hsu with h | h <;> nomatch h
            | buf _ | leaf _ => exact hu.elim
            | core qu =>
              cases v with
              | edge _ | port _ => rcases hsv with h | h <;> nomatch h
              | buf _ | leaf _ => exact hv.elim
              | core qv =>
                cases bA <;> cases bB
                · exact (hne rfl).elim
                · left; exact ⟨congrArg SkelNode.core hu.symm, congrArg SkelNode.core hv.symm⟩
                · right; exact ⟨congrArg SkelNode.core hu.symm, congrArg SkelNode.core hv.symm⟩
                · exact (hne rfl).elim
      have hport : ∀ (q : {q : Fin (n + (m + k)) // Hbd q = true}) (wA wB : S.Wire) (u v : S.Node),
          wA ≠ wB → S.adj (SkelNode.port q) wA → S.adj (SkelNode.port q) wB →
          S.adj u wA → S.adj v wB → S.IsSpider u → S.IsSpider v →
          (u = SkelNode.core q.1 ∧ (∀ q', v ≠ SkelNode.core q')) ∨
          (v = SkelNode.core q.1 ∧ (∀ q', u ≠ SkelNode.core q')) := by
        intro q wA wB u v hne hA hB hu hv hsu hsv
        have hcore_of_port : ∀ {u0 : S.Node}, S.IsSpider u0 →
            S.adj u0 (SkelWire.port q) → u0 = SkelNode.core q.1 := by
          intro u0 hsu0 ha0
          rw [S.isSpider_iff] at hsu0
          cases u0 with
          | core _ => exact congrArg SkelNode.core ha0.symm
          | edge _ | port _ => rcases hsu0 with h | h <;> nomatch h
          | buf _ | leaf _ => exact ha0.elim
        have hnotCore_buf : ∀ {qb : {q // hasBufPort n m k Hbd q = true}} {v0 : S.Node},
            S.adj v0 (SkelWire.buf qb) → ∀ q', v0 ≠ SkelNode.core q' := by
          intro qb v0 hv0 q' hEq; subst hEq; exact hv0
        have hnotCore_leaf : ∀ {rf : {r // (!Hbd (portK n m k r)) = false}} {v0 : S.Node},
            S.adj v0 (SkelWire.leaf rf) → ∀ q', v0 ≠ SkelNode.core q' := by
          intro rf v0 hv0 q' hEq; subst hEq
          change q' = portK n m k rf.1 ∧ Hbd q' = false at hv0
          have hT := hH_leaf rf; rw [hv0.1, hT] at hv0; cases hv0.2
        cases wA with
        | extIn _ | extOut _ | edge _ _ => exact hA.elim
        | port qA =>
          have hqA : qA = q := hA; rcases hqA.symm with rfl
          cases wB with
          | extIn _ | extOut _ | edge _ _ => exact hB.elim
          | port qB => have hqB : qB = q := hB; rcases hqB.symm with rfl; exact (hne rfl).elim
          | buf _ => exact .inl ⟨hcore_of_port hsu hu, hnotCore_buf hv⟩
          | leaf _ => exact .inl ⟨hcore_of_port hsu hu, hnotCore_leaf hv⟩
        | buf qb =>
          cases wB with
          | extIn _ | extOut _ | edge _ _ => exact hB.elim
          | port qB =>
            have hqB : qB = q := hB; subst hqB
            exact .inr ⟨hcore_of_port hsv hv, hnotCore_buf hu⟩
          | buf qb₂ =>
            have : qb = qb₂ := Subtype.ext (hA.trans hB.symm)
            exact (hne (by subst this; rfl)).elim
          | leaf rf =>
            have h1 : qb.1 = q.1 := hA; have h2 : portK n m k rf.1 = q.1 := hB
            have := qb.2; rw [h1, ← h2, hasBufPort_portK] at this; cases this
        | leaf rf =>
          cases wB with
          | extIn _ | extOut _ | edge _ _ => exact hB.elim
          | port qB =>
            have hqB : qB = q := hB; subst hqB
            exact .inr ⟨hcore_of_port hsv hv, hnotCore_leaf hu⟩
          | buf qb =>
            have h1 : portK n m k rf.1 = q.1 := hA; have h2 : qb.1 = q.1 := hB
            have := qb.2; rw [h2, ← h1, hasBufPort_portK] at this; cases this
          | leaf rf₂ =>
            have : rf = rf₂ := Subtype.ext ((portK_injective n m k) (hA.trans hB.symm))
            exact (hne (by subst this; rfl)).elim
      rw [S.isHGate_iff] at hH₁ hH₂
      cases h₁ with
      | core _ | buf _ | leaf _ => nomatch hH₁
      | edge e₁ =>
        have hE1 := hedge e₁ w₁ w₂ ν₁ ν₂ hne₁ hm1 hm2 ha₁ ha₂ hsp₁ hsp₂
        cases h₂ with
        | core _ | buf _ | leaf _ => nomatch hH₂
        | edge e₂ =>
          have hE2 := hedge e₂ w₁' w₂' ν₁ ν₂ hne₂ hm1' hm2' ha₁' ha₂' hsp₁ hsp₂
          rcases hE1 with ⟨h11, h12⟩ | ⟨h11, h12⟩ <;>
            rcases hE2 with ⟨h21, h22⟩ | ⟨h21, h22⟩
          · exact congrArg SkelNode.edge (Subtype.ext (Prod.ext
              (SkelNode.core.inj (h11.symm.trans h21)) (SkelNode.core.inj (h12.symm.trans h22))))
          · have hlt1 := e₁.2.1; have hlt2 := e₂.2.1
            rw [SkelNode.core.inj (h11.symm.trans h21),
              SkelNode.core.inj (h12.symm.trans h22)] at hlt1
            exact (lt_asymm hlt1 hlt2).elim
          · have hlt1 := e₁.2.1; have hlt2 := e₂.2.1
            rw [SkelNode.core.inj (h11.symm.trans h21),
              SkelNode.core.inj (h12.symm.trans h22)] at hlt1
            exact (lt_asymm hlt1 hlt2).elim
          · exact congrArg SkelNode.edge (Subtype.ext (Prod.ext
              (SkelNode.core.inj (h12.symm.trans h22)) (SkelNode.core.inj (h11.symm.trans h21))))
        | port q₂ =>
          have hP2 := hport q₂ w₁' w₂' ν₁ ν₂ hne₂ hm1' hm2' ha₁' ha₂' hsp₁ hsp₂
          rcases hE1 with ⟨h11, h12⟩ | ⟨h11, h12⟩ <;> rcases hP2 with ⟨_, hnv⟩ | ⟨_, hnu⟩
          · exact (hnv _ h12).elim
          · exact (hnu _ h11).elim
          · exact (hnv _ h12).elim
          · exact (hnu _ h11).elim
      | port q₁ =>
        have hP1 := hport q₁ w₁ w₂ ν₁ ν₂ hne₁ hm1 hm2 ha₁ ha₂ hsp₁ hsp₂
        cases h₂ with
        | core _ | buf _ | leaf _ => nomatch hH₂
        | edge e₂ =>
          have hE2 := hedge e₂ w₁' w₂' ν₁ ν₂ hne₂ hm1' hm2' ha₁' ha₂' hsp₁ hsp₂
          rcases hP1 with ⟨_, hnv⟩ | ⟨_, hnu⟩ <;> rcases hE2 with ⟨h21, h22⟩ | ⟨h21, h22⟩
          · exact (hnv _ h22).elim
          · exact (hnv _ h22).elim
          · exact (hnu _ h21).elim
          · exact (hnu _ h21).elim
        | port q₂ =>
          have hP2 := hport q₂ w₁' w₂' ν₁ ν₂ hne₂ hm1' hm2' ha₁' ha₂' hsp₁ hsp₂
          rcases hP1 with ⟨h11, _⟩ | ⟨h12, _⟩ <;> rcases hP2 with ⟨h21, hnv2⟩ | ⟨h22, hnu2⟩
          · exact congrArg SkelNode.port (Subtype.ext (SkelNode.core.inj (h11.symm.trans h21)))
          · exact (hnu2 _ h11).elim
          · exact (hnv2 _ h12).elim
          · exact congrArg SkelNode.port (Subtype.ext (SkelNode.core.inj (h12.symm.trans h22)))
    input_plain_spider := fun i ↦ by
      refine ⟨fun hO ↦ ?_, ?_⟩
      · obtain ⟨j, hj⟩ := (S.mem_outputSet_iff _).mp hO
        change SkelWire.extOut j = SkelWire.extIn i at hj; nomatch hj
      cases hH : Hbd (portIn n m k i) with
      | false =>
        refine ⟨nCore (portIn n m k i), (S.isSpider_iff _).mpr (.inl rfl), ?_⟩
        ext ν; refine (S.mem_adjNodes_iff _ _).trans ?_; rw [Finset.mem_singleton]
        cases ν with
        | core q =>
          simp only [S, nCore, skeletonDiagram, skeletonDiagramWith, SkelNode.core.injEq]
          exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h ▸ hH⟩⟩
        | buf qb =>
          simp only [S, nCore, skeletonDiagram, skeletonDiagramWith, reduceCtorEq, iff_false]
          intro hEq; have := qb.2; rw [← hEq, hasBufPort_portIn, hH] at this; cases this
        | edge _ | port _ | leaf _ => simp [S, nCore, skeletonDiagram, skeletonDiagramWith]
      | true =>
        have hb : hasBufPort n m k Hbd (portIn n m k i) = true := by rw [hasBufPort_portIn, hH]
        refine ⟨nBuf ⟨portIn n m k i, hb⟩, (S.isSpider_iff _).mpr (.inl rfl), ?_⟩
        ext ν; refine (S.mem_adjNodes_iff _ _).trans ?_; rw [Finset.mem_singleton]
        cases ν with
        | core _ =>
          simp only [S, nBuf, skeletonDiagram, skeletonDiagramWith, reduceCtorEq, iff_false]
          rintro ⟨rfl, hf⟩; rw [hH] at hf; cases hf
        | buf _ =>
          simp only [S, nBuf, skeletonDiagram, skeletonDiagramWith, SkelNode.buf.injEq,
            Subtype.ext_iff]
          exact eq_comm
        | edge _ | port _ | leaf _ => simp [S, nBuf, skeletonDiagram, skeletonDiagramWith]
    output_plain_spider := fun j ↦ by
      refine ⟨fun hI ↦ ?_, ?_⟩
      · obtain ⟨i, hi⟩ := (S.mem_inputSet_iff _).mp hI
        change SkelWire.extIn i = SkelWire.extOut j at hi; nomatch hi
      cases hH : Hbd (portOut n m k j) with
      | false =>
        refine ⟨nCore (portOut n m k j), (S.isSpider_iff _).mpr (.inl rfl), ?_⟩
        ext ν; refine (S.mem_adjNodes_iff _ _).trans ?_; rw [Finset.mem_singleton]
        cases ν with
        | core q =>
          simp only [S, nCore, skeletonDiagram, skeletonDiagramWith, SkelNode.core.injEq]
          exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h ▸ hH⟩⟩
        | buf qb =>
          simp only [S, nCore, skeletonDiagram, skeletonDiagramWith, reduceCtorEq, iff_false]
          intro hEq; have := qb.2; rw [← hEq, hasBufPort_portOut, hH] at this; cases this
        | edge _ | port _ | leaf _ => simp [S, nCore, skeletonDiagram, skeletonDiagramWith]
      | true =>
        have hb : hasBufPort n m k Hbd (portOut n m k j) = true := by rw [hasBufPort_portOut, hH]
        refine ⟨nBuf ⟨portOut n m k j, hb⟩, (S.isSpider_iff _).mpr (.inl rfl), ?_⟩
        ext ν; refine (S.mem_adjNodes_iff _ _).trans ?_; rw [Finset.mem_singleton]
        cases ν with
        | core _ =>
          simp only [S, nBuf, skeletonDiagram, skeletonDiagramWith, reduceCtorEq, iff_false]
          rintro ⟨rfl, hf⟩; rw [hH] at hf; cases hf
        | buf _ =>
          simp only [S, nBuf, skeletonDiagram, skeletonDiagramWith, SkelNode.buf.injEq,
            Subtype.ext_iff]
          exact eq_comm
        | edge _ | port _ | leaf _ => simp [S, nBuf, skeletonDiagram, skeletonDiagramWith]
    spider_at_most_one_input := fun ν i₁ i₂ _ ha₁ ha₂ ↦ by
      cases ν with
      | core _ => exact portIn_injective n m k (ha₁.1.symm.trans ha₂.1)
      | buf _ => exact portIn_injective n m k (ha₁.trans ha₂.symm)
      | edge _ | port _ | leaf _ => exact ha₁.elim
    spider_at_most_one_output := fun ν j₁ j₂ _ ha₁ ha₂ ↦ by
      cases ν with
      | core _ => exact portOut_injective n m k (ha₁.1.symm.trans ha₂.1)
      | buf _ => exact portOut_injective n m k (ha₁.trans ha₂.symm)
      | edge _ | port _ | leaf _ => exact ha₁.elim }

end ZXDiagram

end Papers.arxiv_2603_09580
