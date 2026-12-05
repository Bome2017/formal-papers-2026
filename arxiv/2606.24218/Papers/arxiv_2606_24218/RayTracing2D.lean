module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rosemary U. Adejoh, Andreas Jakoby, Sneha
   Mohanty, Christian Schindelhauer, "The 2D Ray Tracing Problem using ABCD Lenses and Mirrors
   is Turing Complete", arXiv:2606.24218, https://arxiv.org/abs/2606.24218. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_24218.RayOptics2D
public import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Orthogonal 2D Grid Embedding of Reduced Reversible Flowcharts

This module formalizes the collision-free orthogonal grid embedding (`embedRed2LRFC`) of any
finite reduced two-variable linear reversible flowchart (`Red2LRFC`) into a finite 2D ray-tracing
system (`GridRaySystem2D`) on a grid of cell size `g = 8` (Adejoh, Jakoby, Mohanty, and
Schindelhauer, `arXiv:2606.24218`, Section 6.2, `062-LensScape.tex:5-84`).

## Main definitions

- `embedRed2LRFC`: orthogonal grid embedding of any finite `Red2LRFC V` into a `GridRaySystem2D`
  with disjoint node blocks on row `0` and dedicated per-wire horizontal tracks on rows `j < 0`.
- `RaySafe`: boundary-avoidance invariant ensuring no reachable configuration hits `y = ε`.

## Main results

- `embedRed2LRFC_activeNodes_mem`: confirms start, finish, and all non-empty nodes lie in
  `activeNodes`.
- `embedRed2LRFC_reachesFinishWith_iff`, `embedRed2LRFC_reachesFinish_iff`: exact bidirectional
  simulation between scaled `Red2LRFC` halting and 2D grid ray tracing under standard Lean axioms.
- `embedRed2LRFC_nonvacuity`: unconditional concrete witness exercising the grid embedding and
  simulation theorem.
-/

namespace Papers.arxiv_2606_24218

public section

private lemma stepZ_east : CardinalDir.east.stepZ = (1, 0) := rfl
private lemma stepZ_north : CardinalDir.north.stepZ = (0, 1) := rfl
private lemma stepZ_west : CardinalDir.west.stepZ = (-1, 0) := rfl
private lemma stepZ_south : CardinalDir.south.stepZ = (0, -1) := rfl
private lemma reflectDir_posOne_north : MirrorSlope.posOne.reflectDir .north = .east := rfl
private lemma reflectDir_negOne_east : MirrorSlope.negOne.reflectDir .east = .south := rfl

/-! ## Section 3: Orthogonal Grid Embedding of `Red2LRFC` into `GridRaySystem2D` -/

private noncomputable def vertEquiv (V : Type*) [Fintype V] : V ≃ Fin (Fintype.card V) :=
  Fintype.equivFin V

private def colOffsetOut : (k : FlowNodeKind RedOp Unit) → k.OutIdx → ℤ
  | .start, _ => 0 | .halt, e => Empty.elim e | .step _, _ => 1
  | .test _, true => 1 | .test _, false => 2 | .assert _, _ => 2

private def colOffsetIn : (k : FlowNodeKind RedOp Unit) → k.InIdx → ℤ
  | .start, e => Empty.elim e | .halt, _ => 0 | .step _, _ => 0
  | .test _, _ => 0 | .assert _, false => 0 | .assert _, true => 1

private def outBit : (k : FlowNodeKind RedOp Unit) → k.OutIdx → ℕ
  | .start, _ => 0 | .halt, e => Empty.elim e | .step _, _ => 0
  | .test _, true => 0 | .test _, false => 1 | .assert _, _ => 0

private lemma colOffsetOut_bounds (k : FlowNodeKind RedOp Unit) (o : k.OutIdx) :
    0 ≤ colOffsetOut k o ∧ colOffsetOut k o < 4 := by
  cases k with
  | halt => exact Empty.elim o
  | test _ => cases o <;> simp [colOffsetOut]
  | _ => simp [colOffsetOut]

private lemma colOffsetIn_bounds (k : FlowNodeKind RedOp Unit) (i : k.InIdx) :
    0 ≤ colOffsetIn k i ∧ colOffsetIn k i < 4 := by
  cases k with
  | start => exact Empty.elim i
  | assert _ => cases i <;> simp [colOffsetIn]
  | _ => simp [colOffsetIn]

private lemma outBit_lt_two (k : FlowNodeKind RedOp Unit) (o : k.OutIdx) : outBit k o < 2 := by
  cases k with
  | halt => exact Empty.elim o | test _ => cases o <;> simp [outBit] | _ => simp [outBit]

private noncomputable def colOut {V : Type*} [Fintype V] (F : Red2LRFC V)
    (e : FlowOutPort F.kind) : ℤ := 4 * (vertEquiv V e.1 : ℤ) + colOffsetOut (F.kind e.1) e.2

private noncomputable def colIn {V : Type*} [Fintype V] (F : Red2LRFC V)
    (q : FlowInPort F.kind) : ℤ := 4 * (vertEquiv V q.1 : ℤ) + colOffsetIn (F.kind q.1) q.2

private noncomputable def wireIdx {V : Type*} [Fintype V] (F : Red2LRFC V)
    (e : FlowOutPort F.kind) : ℕ := 2 * (vertEquiv V e.1 : ℕ) + outBit (F.kind e.1) e.2

private noncomputable def rowOfWire {V : Type*} [Fintype V] (F : Red2LRFC V)
    (e : FlowOutPort F.kind) : ℤ := -((wireIdx F e : ℤ) + 1)

private lemma vert_eq_of_block {V : Type*} [Fintype V] {v₁ v₂ : V} {r₁ r₂ : ℤ}
    (h1 : 0 ≤ r₁ ∧ r₁ < 4) (h2 : 0 ≤ r₂ ∧ r₂ < 4)
    (h : 4 * (vertEquiv V v₁ : ℤ) + r₁ = 4 * (vertEquiv V v₂ : ℤ) + r₂) :
    v₁ = v₂ ∧ r₁ = r₂ := by
  have hk : ((vertEquiv V v₁ : ℕ) : ℤ) = ((vertEquiv V v₂ : ℕ) : ℤ) := by omega
  exact ⟨(vertEquiv V).injective (Fin.ext (Int.ofNat.inj hk)), by omega⟩

private lemma colOut_injective {V : Type*} [Fintype V] (F : Red2LRFC V) :
    Function.Injective (colOut F) := by
  intro ⟨v₁, o₁⟩ ⟨v₂, o₂⟩ h; dsimp only [colOut] at h
  have ⟨hv, ho⟩ := vert_eq_of_block (colOffsetOut_bounds _ o₁) (colOffsetOut_bounds _ o₂) h
  subst hv; congr 1; clear h
  generalize F.kind v₁ = k at o₁ o₂ ho
  cases k with
  | halt => exact Empty.elim o₁
  | test _ => cases o₁ <;> cases o₂ <;> first | rfl | (simp [colOffsetOut] at ho)
  | _ => cases o₁; cases o₂; rfl

private lemma colIn_injective {V : Type*} [Fintype V] (F : Red2LRFC V) :
    Function.Injective (colIn F) := by
  intro ⟨v₁, i₁⟩ ⟨v₂, i₂⟩ h; dsimp only [colIn] at h
  have ⟨hv, hi⟩ := vert_eq_of_block (colOffsetIn_bounds _ i₁) (colOffsetIn_bounds _ i₂) h
  subst hv; congr 1; clear h
  generalize F.kind v₁ = k at i₁ i₂ hi
  cases k with
  | start => exact Empty.elim i₁
  | assert _ => cases i₁ <;> cases i₂ <;> first | rfl | (simp [colOffsetIn] at hi)
  | _ => cases i₁; cases i₂; rfl

private lemma colOut_ne_colIn {V : Type*} [Fintype V] (F : Red2LRFC V)
    (e : FlowOutPort F.kind) (q : FlowInPort F.kind) : colOut F e ≠ colIn F q := by
  rcases e with ⟨v₁, o⟩; rcases q with ⟨v₂, i⟩; intro h; dsimp only [colOut, colIn] at h
  have ⟨hv, hoi⟩ := vert_eq_of_block (colOffsetOut_bounds _ o) (colOffsetIn_bounds _ i) h
  subst hv; clear h; generalize F.kind v₁ = k at o i hoi
  cases k with
  | start => exact Empty.elim i | halt => exact Empty.elim o
  | step _ => simp [colOffsetOut, colOffsetIn] at hoi
  | test _ => cases o <;> simp [colOffsetOut, colOffsetIn] at hoi
  | assert _ => cases i <;> simp [colOffsetOut, colOffsetIn] at hoi

private lemma wireIdx_lt {V : Type*} [Fintype V] (F : Red2LRFC V)
    (e : FlowOutPort F.kind) : wireIdx F e < 2 * Fintype.card V := by
  dsimp [wireIdx]; have h1 := (vertEquiv V e.1).isLt; have h2 := outBit_lt_two (F.kind e.1) e.2
  omega

private def outPortOfBit : (k : FlowNodeKind RedOp Unit) → ℕ → Option k.OutIdx
  | .start, 0 => some ()
  | .step _, 0 => some ()
  | .test _, 0 => some true
  | .test _, 1 => some false
  | .assert _, 0 => some ()
  | _, _ => none

private lemma outPortOfBit_outBit (k : FlowNodeKind RedOp Unit) (o : k.OutIdx) :
    outPortOfBit k (outBit k o) = some o := by
  cases k with
  | halt => exact Empty.elim o
  | test _ => cases o <;> rfl
  | _ => cases o; rfl

private lemma outBit_of_outPortOfBit_eq_some (k : FlowNodeKind RedOp Unit) (b : ℕ) (o : k.OutIdx)
    (h : outPortOfBit k b = some o) : outBit k o = b := by
  cases k with
  | halt => exact Empty.elim o
  | test _ =>
    rcases b with _ | _ | b'
    · cases o <;> simp only [outPortOfBit] at h <;> first | rfl | cases h
    · cases o <;> simp only [outPortOfBit] at h <;> first | rfl | cases h
    · simp [outPortOfBit] at h
  | _ =>
    rcases b with _ | b'
    · cases o; rfl
    · simp [outPortOfBit] at h

private noncomputable def wireOfRow {V : Type*} [Fintype V] (F : Red2LRFC V) (j : ℤ) :
    Option (FlowOutPort F.kind) :=
  if j < 0 then
    let idx : ℕ := (-j - 1).toNat
    if hk : idx / 2 < Fintype.card V then
      let v : V := (vertEquiv V).symm ⟨idx / 2, hk⟩
      (outPortOfBit (F.kind v) (idx % 2)).map fun o => ⟨v, o⟩
    else none
  else none

private lemma wireOfRow_rowOfWire {V : Type*} [Fintype V] (F : Red2LRFC V)
    (e : FlowOutPort F.kind) : wireOfRow F (rowOfWire F e) = some e := by
  rcases e with ⟨v, o⟩
  set idx : ℕ := 2 * (vertEquiv V v : ℕ) + outBit (F.kind v) o
  have hrow : rowOfWire F ⟨v, o⟩ = -((idx : ℤ) + 1) := rfl
  rw [hrow]; dsimp only [wireOfRow]
  have hneg : -((idx : ℤ) + 1) < 0 := by omega
  have htoNat : (- -((idx : ℤ) + 1) - 1).toNat = idx := by omega
  have hbit : outBit (F.kind v) o < 2 := outBit_lt_two _ _
  have hdiv : idx / 2 = (vertEquiv V v : ℕ) := by dsimp [idx]; omega
  have hmod : idx % 2 = outBit (F.kind v) o := by dsimp [idx]; omega
  have hlt : idx / 2 < Fintype.card V := by rw [hdiv]; exact (vertEquiv V v).isLt
  have hlt' : (- -((idx : ℤ) + 1) - 1).toNat / 2 < Fintype.card V := by rw [htoNat]; exact hlt
  simp only [hneg, hlt', ↓reduceIte, ↓reduceDIte]
  have hsymm : (vertEquiv V).symm ⟨(- -((idx : ℤ) + 1) - 1).toNat / 2, hlt'⟩ = v := by
    have hfin : (⟨(- -((idx : ℤ) + 1) - 1).toNat / 2, hlt'⟩ : Fin (Fintype.card V)) =
        vertEquiv V v := Fin.ext (by simp only [htoNat, hdiv])
    rw [hfin, Equiv.symm_apply_apply]
  have hrem : (- -((idx : ℤ) + 1) - 1).toNat % 2 = outBit (F.kind v) o := by
    simp only [htoNat, hmod]
  have haux : ∀ (w : V) (_ : w = v) (b : ℕ) (_ : b = outBit (F.kind v) o),
      (outPortOfBit (F.kind w) b).map (fun x => (⟨w, x⟩ : FlowOutPort F.kind)) = some ⟨v, o⟩ := by
    rintro w rfl b rfl; rw [outPortOfBit_outBit]; rfl
  exact haux _ hsymm _ hrem

private lemma rowOfWire_of_wireOfRow_eq_some {V : Type*} [Fintype V] (F : Red2LRFC V)
    (j : ℤ) (e : FlowOutPort F.kind) (h : wireOfRow F j = some e) : rowOfWire F e = j := by
  dsimp only [wireOfRow] at h
  split_ifs at h with hj hk
  · set idx : ℕ := (-j - 1).toNat
    set v : V := (vertEquiv V).symm ⟨idx / 2, hk⟩
    cases hopt : outPortOfBit (F.kind v) (idx % 2) with
    | none => rw [hopt] at h; cases h
    | some o =>
      rw [hopt] at h
      simp only [Option.map_some, Option.some.injEq] at h
      subst h
      have hbit : outBit (F.kind v) o = idx % 2 := outBit_of_outPortOfBit_eq_some _ _ _ hopt
      have hv : (vertEquiv V v : ℕ) = idx / 2 := by simp [v]
      dsimp only [rowOfWire, wireIdx]
      rw [hv, hbit]; omega

private def nodeRowGadget (ε : ℚ) : FlowNodeKind RedOp Unit → ℤ → NodeGadget
  | .step _, 0 => .mirror .posOne | .step _, 1 => .mirror .negOne
  | .test _, 0 => .mirror .posOne | .test _, 1 => .test .east .negOne ε
  | .test _, 2 => .mirror .negOne | .assert _, 0 => .mirror .posOne
  | .assert _, 1 => .assert .east .north .posOne ε | .assert _, 2 => .mirror .negOne
  | _, _ => .empty

private noncomputable def embedNodeAt {V : Type*} [Fintype V] (F : Red2LRFC V) (ε : ℚ)
    (p : ℤ × ℤ) : NodeGadget :=
  if p.2 = 0 then
    if 0 ≤ p.1 then
      if hk : (p.1 / 4).toNat < Fintype.card V then
        nodeRowGadget ε (F.kind ((vertEquiv V).symm ⟨(p.1 / 4).toNat, hk⟩)) (p.1 % 4)
      else .empty
    else .empty
  else if p.2 < 0 then
    match wireOfRow F p.2 with
    | none => .empty
    | some e =>
      if colOut F e < colIn F (F.wire e) then
        if p.1 = colOut F e then .mirror .negOne
        else if p.1 = colIn F (F.wire e) then .mirror .posOne else .empty
      else
        if p.1 = colOut F e then .mirror .posOne
        else if p.1 = colIn F (F.wire e) then .mirror .negOne else .empty
  else .empty

private noncomputable def embedEdgeAt {V : Type*} [Fintype V] (F : Red2LRFC V) (ε : ℚ)
    (p : ℤ × ℤ) (d : CardinalDir) : EdgeGadget :=
  if p.2 = 0 ∧ d = .east ∧ 0 ≤ p.1 ∧ p.1 % 4 = 0 then
    if hk : (p.1 / 4).toNat < Fintype.card V then
      match F.kind ((vertEquiv V).symm ⟨(p.1 / 4).toNat, hk⟩) with
      | .step op => EdgeGadget.ofRedOp ε op | _ => .wire
    else .wire
  else .wire

private lemma colOut_bounds {V : Type*} [Fintype V] (F : Red2LRFC V) (e : FlowOutPort F.kind) :
    0 ≤ colOut F e ∧ colOut F e ≤ 4 * (Fintype.card V : ℤ) := by
  dsimp [colOut]; have := (vertEquiv V e.1).isLt; have := colOffsetOut_bounds (F.kind e.1) e.2
  omega

private lemma colIn_bounds {V : Type*} [Fintype V] (F : Red2LRFC V) (q : FlowInPort F.kind) :
    0 ≤ colIn F q ∧ colIn F q ≤ 4 * (Fintype.card V : ℤ) := by
  dsimp [colIn]; have := (vertEquiv V q.1).isLt; have := colOffsetIn_bounds (F.kind q.1) q.2
  omega

/-- Orthogonal 2D grid embedding of any finite reduced two-variable linear reversible flowchart
`F : Red2LRFC V` with scale parameter `ε` into a finite `GridRaySystem2D`
(`062-LensScape.tex:5-84`). -/
noncomputable def embedRed2LRFC {V : Type*} [Fintype V] (F : Red2LRFC V) (ε : ℚ) :
    GridRaySystem2D where
  activeNodes :=
    Finset.Icc (0 : ℤ) (4 * (Fintype.card V : ℤ)) ×ˢ
      Finset.Icc (-(2 * (Fintype.card V : ℤ))) (0 : ℤ)
  nodeAt := embedNodeAt F ε
  edgeAt := embedEdgeAt F ε
  startNode := (colOut F F.startOutPort, 0)
  startDir := .south
  startSign := true
  finishNode := (colIn F F.haltInPort, 0)
  start_ne_finish := fun h => colOut_ne_colIn F F.startOutPort F.haltInPort (congrArg Prod.fst h)
  start_mem := by
    simp only [Finset.mem_product, Finset.mem_Icc]; have := colOut_bounds F F.startOutPort; omega
  finish_mem := by
    simp only [Finset.mem_product, Finset.mem_Icc]; have := colIn_bounds F F.haltInPort; omega
  nodeAt_support := fun ⟨x, j⟩ hne => by
    simp only [Finset.mem_product, Finset.mem_Icc]; dsimp only [embedNodeAt] at hne
    split_ifs at hne with hj hx hk hjneg
    · omega
    · exact absurd rfl hne
    · exact absurd rfl hne
    · cases hrow : wireOfRow F j with
      | none => rw [hrow] at hne; exact absurd rfl hne
      | some e =>
        rw [hrow] at hne; dsimp only at hne
        have hjrow := rowOfWire_of_wireOfRow_eq_some F j e hrow
        have hwlt := wireIdx_lt F e
        have hjbounds : -(2 * (Fintype.card V : ℤ)) ≤ j ∧ j ≤ 0 := by
          rw [← hjrow]; dsimp [rowOfWire]; omega
        split_ifs at hne with _ hx1 hx2 hx3 hx4
        · subst hx1; exact ⟨colOut_bounds F e, hjbounds⟩
        · subst hx2; exact ⟨colIn_bounds F (F.wire e), hjbounds⟩
        · exact absurd rfl hne
        · subst hx3; exact ⟨colOut_bounds F e, hjbounds⟩
        · subst hx4; exact ⟨colIn_bounds F (F.wire e), hjbounds⟩
        · exact absurd rfl hne
    · exact absurd rfl hne
  edgeAt_support := fun ⟨x, j⟩ d hne => by
    simp only [Finset.mem_product, Finset.mem_Icc]; dsimp only [embedEdgeAt] at hne
    split_ifs at hne with h1 h2
    · omega
    · exact absurd rfl hne
    · exact absurd rfl hne

private lemma mem_embed_active {V : Type*} [Fintype V] (F : Red2LRFC V) (ε : ℚ) {x j : ℤ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 4 * (Fintype.card V : ℤ))
    (hj0 : -(2 * (Fintype.card V : ℤ)) ≤ j) (hj1 : j ≤ 0) :
    (x, j) ∈ (embedRed2LRFC F ε).activeNodes := by
  simp only [embedRed2LRFC, Finset.mem_product, Finset.mem_Icc]; exact ⟨⟨hx0, hx1⟩, ⟨hj0, hj1⟩⟩

/-- Every non-empty grid node, as well as `startNode` and `finishNode`, lies inside
`(embedRed2LRFC F ε).activeNodes`. -/
theorem embedRed2LRFC_activeNodes_mem {V : Type*} [Fintype V] (F : Red2LRFC V) (ε : ℚ) :
    (embedRed2LRFC F ε).startNode ∈ (embedRed2LRFC F ε).activeNodes ∧
      (embedRed2LRFC F ε).finishNode ∈ (embedRed2LRFC F ε).activeNodes ∧
      ∀ p, (embedRed2LRFC F ε).nodeAt p ≠ .empty → p ∈ (embedRed2LRFC F ε).activeNodes :=
  ⟨(embedRed2LRFC F ε).start_mem, (embedRed2LRFC F ε).finish_mem,
    (embedRed2LRFC F ε).nodeAt_support⟩

/-! ## Section 4: Wire Routing and Node Step Simulation Lemmas -/

/-- Boundary-avoidance invariant for a scaled `Red2LRFC`: no reachable configuration has `y = ε`,
so the ray never hits the exact endpoint of a half-mirror. -/
@[expose] def RaySafe {V : Type*} (ε : ℚ) (F : Red2LRFC V) (p₀ : ℚ × ℚ) : Prop :=
  ∀ n cfg, F.evalSteps (RedOp.applyScaled ε) (fun _ p => decide (p.1 < ε)) n (F.initConfig p₀) =
    some cfg → cfg.2.1 ≠ ε

private lemma haltInPort_kind {V : Type*} (F : Red2LRFC V) : F.kind F.haltInPort.1 = .halt := by
  have hhalt := F.step_halt (RedOp.applyScaled 0)
  rcases hq : F.haltInPort with ⟨v, inp⟩
  have hstep : ∀ ec, F.step (RedOp.applyScaled 0) ec (⟨v, inp⟩, (0, 0)) = none := fun ec => by
    rw [← hq]; exact hhalt ec (0, 0)
  cases hv : F.kind v with
  | start => exact Empty.elim (cast (by rw [hv]; rfl) inp)
  | halt => rfl
  | step op =>
    have hs := F.step_step (RedOp.applyScaled 0) (fun _ _ => false) v op hv inp (0, 0)
    rw [hstep] at hs; cases hs
  | test u =>
    cases u; have hs := F.step_test (RedOp.applyScaled 0) (fun _ _ => false) v () hv inp (0, 0)
    rw [hstep] at hs; cases hs
  | assert u =>
    cases u; let b : Bool := cast (by rw [hv]; rfl) inp
    have hinp : inp = cast (by rw [hv]; rfl) b := by dsimp [b]; rw [cast_cast]; rfl
    have hs := F.step_assert (RedOp.applyScaled 0) (fun _ _ => b) v () hv b (0, 0)
    rw [← hinp, hstep] at hs; simp only [↓reduceIte] at hs; cases hs

private lemma haltInPort_fst {V : Type*} (F : Red2LRFC V) : F.haltInPort.1 = F.halt :=
  F.unique_halt _ (haltInPort_kind F)

private lemma colOffsetIn_of_eq {k₁ k₂ : FlowNodeKind RedOp Unit} (h : k₁ = k₂) (i : k₁.InIdx) :
    colOffsetIn k₁ i = colOffsetIn k₂ (cast (by rw [h]) i) := by subst h; rfl

private lemma colOffsetOut_of_eq {k₁ k₂ : FlowNodeKind RedOp Unit} (h : k₁ = k₂) (o : k₁.OutIdx) :
    colOffsetOut k₁ o = colOffsetOut k₂ (cast (by rw [h]) o) := by subst h; rfl

private lemma colIn_haltInPort {V : Type*} [Fintype V] (F : Red2LRFC V) :
    colIn F F.haltInPort = 4 * (vertEquiv V F.halt : ℤ) := by
  have hfst := haltInPort_fst F
  rcases hhp : F.haltInPort with ⟨vh, ih⟩
  rw [hhp] at hfst; subst hfst; dsimp [colIn]
  rw [colOffsetIn_of_eq F.kind_halt]; simp [colOffsetIn]

private lemma eq_haltInPort_of_kind_halt {V : Type*} (F : Red2LRFC V)
    (q : FlowInPort F.kind) (hq : F.kind q.1 = .halt) : q = F.haltInPort := by
  rcases q with ⟨v, i⟩
  rcases hhp : F.haltInPort with ⟨vh, ih⟩
  have hv : v = F.halt := F.unique_halt v hq
  have hvh : vh = F.halt := by have := haltInPort_fst F; rw [hhp] at this; exact this
  subst hv; subst hvh
  congr 1
  clear hq hhp
  generalize hk : F.kind F.halt = k at i ih
  rw [F.kind_halt] at hk; subst hk
  cases i; cases ih; rfl

private lemma embedNodeAt_rowZero {V : Type*} [Fintype V] (F : Red2LRFC V) (ε : ℚ)
    (v : V) (r : ℤ) (hr0 : 0 ≤ r) (hr4 : r < 4) :
    (embedRed2LRFC F ε).nodeAt (4 * (vertEquiv V v : ℤ) + r, 0) =
      nodeRowGadget ε (F.kind v) r := by
  dsimp only [embedRed2LRFC, embedNodeAt]
  have hx : 0 ≤ 4 * (vertEquiv V v : ℤ) + r := by omega
  have hdiv : ((4 * (vertEquiv V v : ℤ) + r) / 4).toNat = (vertEquiv V v : ℕ) := by omega
  have hmod : (4 * (vertEquiv V v : ℤ) + r) % 4 = r := by omega
  have hlt : ((4 * (vertEquiv V v : ℤ) + r) / 4).toNat < Fintype.card V := by
    rw [hdiv]; exact (vertEquiv V v).isLt
  simp only [hx, hlt, hmod, ↓reduceIte, ↓reduceDIte]
  have hfin : (⟨((4 * (vertEquiv V v : ℤ) + r) / 4).toNat, hlt⟩ : Fin (Fintype.card V)) =
      vertEquiv V v := Fin.ext hdiv
  rw [hfin, Equiv.symm_apply_apply]

private lemma embedEdgeAt_rowZero_east {V : Type*} [Fintype V] (F : Red2LRFC V) (ε : ℚ)
    (v : V) :
    (embedRed2LRFC F ε).edgeAt (4 * (vertEquiv V v : ℤ), 0) .east =
      match F.kind v with
      | .step op => EdgeGadget.ofRedOp ε op
      | _ => .wire := by
  dsimp only [embedRed2LRFC, embedEdgeAt]
  have hx : 0 ≤ 4 * (vertEquiv V v : ℤ) := by omega
  have hmod : (4 * (vertEquiv V v : ℤ)) % 4 = 0 := by omega
  have hdiv : ((4 * (vertEquiv V v : ℤ)) / 4).toNat = (vertEquiv V v : ℕ) := by omega
  have hlt : ((4 * (vertEquiv V v : ℤ)) / 4).toNat < Fintype.card V := by
    rw [hdiv]; exact (vertEquiv V v).isLt
  simp only [hx, hmod, hlt, and_self, ↓reduceIte, ↓reduceDIte]
  have hfin : (⟨((4 * (vertEquiv V v : ℤ)) / 4).toNat, hlt⟩ : Fin (Fintype.card V)) =
      vertEquiv V v := Fin.ext hdiv
  rw [hfin, Equiv.symm_apply_apply]

private lemma embedEdgeAt_wire_of_ne_east {V : Type*} [Fintype V] (F : Red2LRFC V) (ε : ℚ)
    (p : ℤ × ℤ) (d : CardinalDir) (hd : d ≠ .east) : (embedRed2LRFC F ε).edgeAt p d = .wire :=
  ite_eq_right_iff.mpr (fun h => absurd h.2.1 hd)

private lemma embedEdgeAt_wire_of_ne_zero {V : Type*} [Fintype V] (F : Red2LRFC V) (ε : ℚ)
    (p : ℤ × ℤ) (d : CardinalDir) (hj : p.2 ≠ 0) : (embedRed2LRFC F ε).edgeAt p d = .wire :=
  ite_eq_right_iff.mpr (fun h => absurd h.1 hj)

private lemma embedEdgeAt_wire_of_mod_ne_zero {V : Type*} [Fintype V] (F : Red2LRFC V) (ε : ℚ)
    (p : ℤ × ℤ) (d : CardinalDir) (hmod : p.1 % 4 ≠ 0) : (embedRed2LRFC F ε).edgeAt p d = .wire :=
  ite_eq_right_iff.mpr (fun h => absurd h.2.2.2 hmod)

private lemma embedNodeAt_empty_colOut_above {V : Type*} [Fintype V] (F : Red2LRFC V) (ε : ℚ)
    (e : FlowOutPort F.kind) (j : ℤ) (hj0 : j < 0) (hj : rowOfWire F e < j) :
    (embedRed2LRFC F ε).nodeAt (colOut F e, j) = .empty := by
  dsimp only [embedRed2LRFC, embedNodeAt]; simp only [ne_of_lt hj0, hj0, ↓reduceIte]
  cases hrow : wireOfRow F j with
  | none => rfl
  | some e' =>
    have heq := rowOfWire_of_wireOfRow_eq_some F j e' hrow
    have hne : e ≠ e' := fun h => by subst h; omega
    have h1 : colOut F e ≠ colOut F e' := fun h => hne (colOut_injective F h)
    have h2 : colOut F e ≠ colIn F (F.wire e') := colOut_ne_colIn F e (F.wire e')
    simp only [h1, h2, ↓reduceIte]; split_ifs <;> rfl

private lemma embedNodeAt_empty_colIn_above {V : Type*} [Fintype V] (F : Red2LRFC V) (ε : ℚ)
    (e : FlowOutPort F.kind) (j : ℤ) (hj0 : j < 0) (hj : rowOfWire F e < j) :
    (embedRed2LRFC F ε).nodeAt (colIn F (F.wire e), j) = .empty := by
  dsimp only [embedRed2LRFC, embedNodeAt]; simp only [ne_of_lt hj0, hj0, ↓reduceIte]
  cases hrow : wireOfRow F j with
  | none => rfl
  | some e' =>
    have heq := rowOfWire_of_wireOfRow_eq_some F j e' hrow
    have hne : e ≠ e' := fun h => by subst h; omega
    have h1 : colIn F (F.wire e) ≠ colOut F e' := (colOut_ne_colIn F e' (F.wire e)).symm
    have h2 : colIn F (F.wire e) ≠ colIn F (F.wire e') := fun h =>
      hne (F.wire.injective (colIn_injective F h))
    simp only [h1, h2, ↓reduceIte]; split_ifs <;> rfl

private lemma embedNodeAt_empty_between {V : Type*} [Fintype V] (F : Red2LRFC V) (ε : ℚ)
    (e : FlowOutPort F.kind) (x : ℤ) (hx1 : x ≠ colOut F e) (hx2 : x ≠ colIn F (F.wire e)) :
    (embedRed2LRFC F ε).nodeAt (x, rowOfWire F e) = .empty := by
  dsimp only [embedRed2LRFC, embedNodeAt]
  have hj0 : rowOfWire F e < 0 := by dsimp [rowOfWire]; omega
  simp only [ne_of_lt hj0, hj0, wireOfRow_rowOfWire, hx1, hx2, ↓reduceIte]; split_ifs <;> rfl

private lemma embedNodeAt_corner_out {V : Type*} [Fintype V] (F : Red2LRFC V) (ε : ℚ)
    (e : FlowOutPort F.kind) :
    (embedRed2LRFC F ε).nodeAt (colOut F e, rowOfWire F e) =
      if colOut F e < colIn F (F.wire e) then .mirror .negOne else .mirror .posOne := by
  dsimp only [embedRed2LRFC, embedNodeAt]
  have hj0 : rowOfWire F e < 0 := by dsimp [rowOfWire]; omega
  simp only [ne_of_lt hj0, hj0, wireOfRow_rowOfWire, ↓reduceIte]

private lemma embedNodeAt_corner_in {V : Type*} [Fintype V] (F : Red2LRFC V) (ε : ℚ)
    (e : FlowOutPort F.kind) :
    (embedRed2LRFC F ε).nodeAt (colIn F (F.wire e), rowOfWire F e) =
      if colOut F e < colIn F (F.wire e) then .mirror .posOne else .mirror .negOne := by
  dsimp only [embedRed2LRFC, embedNodeAt]
  have hj0 : rowOfWire F e < 0 := by dsimp [rowOfWire]; omega
  have hne : colIn F (F.wire e) ≠ colOut F e := (colOut_ne_colIn F e (F.wire e)).symm
  simp only [ne_of_lt hj0, hj0, wireOfRow_rowOfWire, hne, ↓reduceIte]

private def ReachesFrom (S : GridRaySystem2D) (s : GridRayState) (y₁ θ₁ : ℚ) : Prop :=
  ∃ m t, S.traceSteps m s = some t ∧ t.pos = S.finishNode ∧ t.y = y₁ ∧ t.θ = θ₁

private lemma traceSteps_one (S : GridRaySystem2D) (s : GridRayState) :
    S.traceSteps 1 s = S.traceStep s := by
  simp only [GridRaySystem2D.traceSteps_succ, GridRaySystem2D.traceSteps_zero, Option.bind_some]

private lemma traceSteps_none_of_ge (S : GridRaySystem2D) (s : GridRayState) {k m : ℕ}
    (hk : S.traceSteps k s = none) (hkm : k ≤ m) : S.traceSteps m s = none := by
  rw [(Nat.add_sub_of_le hkm).symm, GridRaySystem2D.traceSteps_add, hk]; rfl

private lemma segment_trans (S : GridRaySystem2D) {s₁ s₂ s₃ : GridRayState} {k₁ k₂ : ℕ}
    (h1 : S.traceSteps k₁ s₁ = some s₂)
    (hno1 : ∀ i < k₁, ∀ u, S.traceSteps i s₁ = some u → u.pos ≠ S.finishNode)
    (h2 : S.traceSteps k₂ s₂ = some s₃)
    (hno2 : ∀ i < k₂, ∀ u, S.traceSteps i s₂ = some u → u.pos ≠ S.finishNode) :
    S.traceSteps (k₁ + k₂) s₁ = some s₃ ∧
      ∀ i < k₁ + k₂, ∀ u, S.traceSteps i s₁ = some u → u.pos ≠ S.finishNode := by
  refine ⟨by rw [GridRaySystem2D.traceSteps_add, h1]; exact h2, fun i hi u hu => ?_⟩
  by_cases hlt : i < k₁
  · exact hno1 i hlt u hu
  · have hge := Nat.le_of_not_lt hlt
    rw [(Nat.add_sub_of_le hge).symm, GridRaySystem2D.traceSteps_add, h1] at hu
    exact hno2 (i - k₁) (by omega) u hu

private lemma segment_step_one (S : GridRaySystem2D) {s₁ s₂ : GridRayState}
    (hpos : s₁.pos ≠ S.finishNode) (hstep : S.traceStep s₁ = some s₂) :
    S.traceSteps 1 s₁ = some s₂ ∧
      ∀ i < 1, ∀ u, S.traceSteps i s₁ = some u → u.pos ≠ S.finishNode := by
  refine ⟨by rw [traceSteps_one]; exact hstep, fun i hi u hu => ?_⟩
  have hi0 : i = 0 := by omega
  subst hi0; simp only [GridRaySystem2D.traceSteps_zero, Option.some.injEq] at hu
  subst hu; exact hpos

private lemma reachesFrom_of_segment (S : GridRaySystem2D) {s s' : GridRayState} {k : ℕ}
    (hseg : S.traceSteps k s = some s')
    (hno : ∀ i < k, ∀ u, S.traceSteps i s = some u → u.pos ≠ S.finishNode)
    (y₁ θ₁ : ℚ) :
    ReachesFrom S s y₁ θ₁ ↔ ReachesFrom S s' y₁ θ₁ := by
  constructor
  · rintro ⟨m, t, hm, hpos, hy, hθ⟩
    have hge : k ≤ m := by
      by_contra hlt; exact hno m (Nat.lt_of_not_ge hlt) t hm hpos
    rw [(Nat.add_sub_of_le hge).symm, GridRaySystem2D.traceSteps_add, hseg] at hm
    exact ⟨m - k, t, hm, hpos, hy, hθ⟩
  · rintro ⟨m, t, hm, hpos, hy, hθ⟩
    exact ⟨k + m, t, by rw [GridRaySystem2D.traceSteps_add, hseg]; exact hm, hpos, hy, hθ⟩

private lemma not_reachesFrom_of_none (S : GridRaySystem2D) {s : GridRayState} {k : ℕ}
    (hnone : S.traceSteps k s = none)
    (hno : ∀ i < k, ∀ u, S.traceSteps i s = some u → u.pos ≠ S.finishNode)
    (y₁ θ₁ : ℚ) : ¬ ReachesFrom S s y₁ θ₁ := by
  rintro ⟨m, t, hm, hpos, _, _⟩
  by_cases hlt : m < k
  · exact hno m hlt t hm hpos
  · rw [traceSteps_none_of_ge S s hnone (Nat.le_of_not_lt hlt)] at hm; cases hm

private lemma reachesFrom_at_finish (S : GridRaySystem2D) {s : GridRayState}
    (hpos : s.pos = S.finishNode) (y₁ θ₁ : ℚ) :
    ReachesFrom S s y₁ θ₁ ↔ s.y = y₁ ∧ s.θ = θ₁ := by
  constructor
  · rintro ⟨m, t, hm, _, hy, hθ⟩
    cases m with
    | zero =>
      simp only [GridRaySystem2D.traceSteps_zero, Option.some.injEq] at hm
      subst hm; exact ⟨hy, hθ⟩
    | succ m' =>
      have h1 : S.traceSteps 1 s = none := by
        rw [traceSteps_one]; exact S.traceStep_of_eq_finish s hpos
      rw [traceSteps_none_of_ge S s h1 (Nat.succ_le_succ (Nat.zero_le m'))] at hm; cases hm
  · rintro ⟨hy, hθ⟩
    exact ⟨0, s, GridRaySystem2D.traceSteps_zero S s, hpos, hy, hθ⟩

private lemma traceStep_wire_empty (S : GridRaySystem2D) (s : GridRayState)
    (hfin : s.pos ≠ S.finishNode) (hpos : s.pos ∈ S.activeNodes)
    (hnext : (s.pos.1 + s.dir.stepZ.1, s.pos.2 + s.dir.stepZ.2) ∈ S.activeNodes)
    (hedge : S.edgeAt s.pos s.dir = .wire)
    (hnode : S.nodeAt (s.pos.1 + s.dir.stepZ.1, s.pos.2 + s.dir.stepZ.2) = .empty) :
    S.traceStep s =
      some ⟨(s.pos.1 + s.dir.stepZ.1, s.pos.2 + s.dir.stepZ.2),
        s.dir, s.normalSign, s.y, s.θ⟩ := by
  rw [S.traceStep_of_ne_finish s hfin hpos hnext, hedge, hnode, applyPrimitives_wire]
  simp only [NodeGadget.apply_empty, GridRayState.toParaxialRay_eq, Option.map_some]

private lemma traceStep_wire_mirror (S : GridRaySystem2D) (s : GridRayState) (sl : MirrorSlope)
    (hfin : s.pos ≠ S.finishNode) (hpos : s.pos ∈ S.activeNodes)
    (hnext : (s.pos.1 + s.dir.stepZ.1, s.pos.2 + s.dir.stepZ.2) ∈ S.activeNodes)
    (hedge : S.edgeAt s.pos s.dir = .wire)
    (hnode : S.nodeAt (s.pos.1 + s.dir.stepZ.1, s.pos.2 + s.dir.stepZ.2) = .mirror sl) :
    S.traceStep s =
      some ⟨(s.pos.1 + s.dir.stepZ.1, s.pos.2 + s.dir.stepZ.2),
        sl.reflectDir s.dir, !s.normalSign, s.y, s.θ⟩ := by
  rw [S.traceStep_of_ne_finish s hfin hpos hnext, hedge, hnode, applyPrimitives_wire]
  simp only [NodeGadget.apply_mirror, ParaxialRay2D.reflectMirror_eq,
    GridRayState.toParaxialRay_eq, Option.map_some]

/-- Generic straight-line wire propagation along `n` steps of `.wire` edges and `.empty` nodes. -/
private lemma traceSteps_wire_line (S : GridRaySystem2D) (p₀ : ℤ × ℤ) (d : CardinalDir)
    (sg : Bool) (y θ : ℚ) (n : ℕ)
    (hfin : ∀ t < n, (p₀.1 + t * d.stepZ.1, p₀.2 + t * d.stepZ.2) ≠ S.finishNode)
    (hact : ∀ t ≤ n, (p₀.1 + t * d.stepZ.1, p₀.2 + t * d.stepZ.2) ∈ S.activeNodes)
    (hedge : ∀ t < n, S.edgeAt (p₀.1 + t * d.stepZ.1, p₀.2 + t * d.stepZ.2) d = .wire)
    (hnode : ∀ t < n,
      S.nodeAt (p₀.1 + (t + 1 : ℕ) * d.stepZ.1, p₀.2 + (t + 1 : ℕ) * d.stepZ.2) = .empty) :
    S.traceSteps n ⟨p₀, d, sg, y, θ⟩ =
        some ⟨(p₀.1 + n * d.stepZ.1, p₀.2 + n * d.stepZ.2), d, sg, y, θ⟩ ∧
      ∀ i < n, ∀ u, S.traceSteps i ⟨p₀, d, sg, y, θ⟩ = some u → u.pos ≠ S.finishNode := by
  induction n with
  | zero =>
    refine ⟨by simp, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | succ k ih =>
    have ⟨hprev, hno⟩ := ih (fun t ht => hfin t (Nat.lt_succ_of_lt ht))
      (fun t ht => hact t (Nat.le_succ_of_le ht))
      (fun t ht => hedge t (Nat.lt_succ_of_lt ht)) (fun t ht => hnode t (Nat.lt_succ_of_lt ht))
    have hfk := hfin k (Nat.lt_succ_self k)
    have hnext : (p₀.1 + (k : ℤ) * d.stepZ.1 + d.stepZ.1,
        p₀.2 + (k : ℤ) * d.stepZ.2 + d.stepZ.2) =
        (p₀.1 + ((k + 1 : ℕ) : ℤ) * d.stepZ.1, p₀.2 + ((k + 1 : ℕ) : ℤ) * d.stepZ.2) := by
      ext <;> push_cast <;> ring
    have hstep : S.traceStep ⟨(p₀.1 + k * d.stepZ.1, p₀.2 + k * d.stepZ.2), d, sg, y, θ⟩ =
        some ⟨(p₀.1 + (k + 1 : ℕ) * d.stepZ.1, p₀.2 + (k + 1 : ℕ) * d.stepZ.2), d, sg, y, θ⟩ := by
      rw [traceStep_wire_empty S _ hfk (hact k (Nat.le_succ k))
        (by rw [hnext]; exact hact (k + 1) le_rfl) (hedge k (Nat.lt_succ_self k))]
      · simp only [hnext]
      · simp only [hnext]; exact hnode k (Nat.lt_succ_self k)
    exact segment_trans S hprev hno
      (segment_step_one S hfk hstep).1 (segment_step_one S hfk hstep).2

private noncomputable def rayOfConfig {V : Type*} [Fintype V] (F : Red2LRFC V)
    (cfg : FlowConfig F) : GridRayState :=
  ⟨(colIn F cfg.1, -1), .north, true, cfg.2.1, cfg.2.2⟩

private lemma neg_row_ne_finish {V : Type*} [Fintype V] (F : Red2LRFC V) (ε : ℚ)
    (x j : ℤ) (hj : j < 0) : (x, j) ≠ (embedRed2LRFC F ε).finishNode := by
  intro h; have h2 := congrArg Prod.snd h; dsimp [embedRed2LRFC] at h2; omega

private lemma wire_route_horiz {V : Type*} [Fintype V] (F : Red2LRFC V) (ε : ℚ)
    (e : FlowOutPort F.kind) (y θ : ℚ)
    (hdir : CardinalDir) (sl1 sl2 : MirrorSlope) (d : ℕ) (hd : 0 < d)
    (hstep : hdir.stepZ.2 = 0)
    (hrefl1 : sl1.reflectDir .south = hdir) (hrefl2 : sl2.reflectDir hdir = .north)
    (hnode1 : (embedRed2LRFC F ε).nodeAt (colOut F e, rowOfWire F e) = .mirror sl1)
    (hnode2 : (embedRed2LRFC F ε).nodeAt (colIn F (F.wire e), rowOfWire F e) = .mirror sl2)
    (hreach : colOut F e + (d : ℤ) * hdir.stepZ.1 = colIn F (F.wire e))
    (hxbound : ∀ t ≤ d, 0 ≤ colOut F e + (t : ℤ) * hdir.stepZ.1 ∧
      colOut F e + (t : ℤ) * hdir.stepZ.1 ≤ 4 * (Fintype.card V : ℤ))
    (hmid : ∀ t < d - 1, colOut F e + ((t + 1 : ℕ) : ℤ) * hdir.stepZ.1 ≠ colOut F e ∧
      colOut F e + ((t + 1 : ℕ) : ℤ) * hdir.stepZ.1 ≠ colIn F (F.wire e)) :
    ∃ k : ℕ, 0 < k ∧
      (embedRed2LRFC F ε).traceSteps k ⟨(colOut F e, -(wireIdx F e : ℤ)), .south, true, y, θ⟩ =
        some ⟨(colIn F (F.wire e), rowOfWire F e), .north, true, y, θ⟩ ∧
      ∀ i < k, ∀ u, (embedRed2LRFC F ε).traceSteps i
          ⟨(colOut F e, -(wireIdx F e : ℤ)), .south, true, y, θ⟩ = some u →
        u.pos ≠ (embedRed2LRFC F ε).finishNode := by
  have hrowNeg : rowOfWire F e < 0 := by dsimp [rowOfWire]; omega
  have hwlt := wireIdx_lt F e
  have hout := colOut_bounds F e
  have hin := colIn_bounds F (F.wire e)
  have hrowB : -(2 * (Fintype.card V : ℤ)) ≤ rowOfWire F e ∧ rowOfWire F e ≤ 0 := by
    dsimp [rowOfWire]; omega
  have hfin1 : (colOut F e, -(wireIdx F e : ℤ)) ≠ (embedRed2LRFC F ε).finishNode := fun h =>
    colOut_ne_colIn F e F.haltInPort (by simpa [embedRed2LRFC] using congrArg Prod.fst h)
  have hnext1 : (colOut F e + CardinalDir.south.stepZ.1,
      -(wireIdx F e : ℤ) + CardinalDir.south.stepZ.2) = (colOut F e, rowOfWire F e) := by
    rw [stepZ_south]; dsimp [rowOfWire]; ext <;> omega
  have hturn1 : (embedRed2LRFC F ε).traceStep
        ⟨(colOut F e, -(wireIdx F e : ℤ)), .south, true, y, θ⟩ =
      some ⟨(colOut F e, rowOfWire F e), hdir, false, y, θ⟩ := by
    rw [traceStep_wire_mirror (embedRed2LRFC F ε) _ sl1 hfin1
      (mem_embed_active F ε hout.1 hout.2 (by dsimp only; omega) (by dsimp only; omega))
      (by rw [hnext1]; exact mem_embed_active F ε hout.1 hout.2 hrowB.1 hrowB.2)
      (embedEdgeAt_wire_of_ne_east F ε _ .south (by decide)) (by simpa only [hnext1] using hnode1)]
    simp only [hnext1, hrefl1, Bool.not_true]
  have h2 := traceSteps_wire_line (embedRed2LRFC F ε) (colOut F e, rowOfWire F e)
    hdir false y θ (d - 1)
    (fun t _ => neg_row_ne_finish F ε _ _ (by rw [hstep]; omega))
    (fun t ht => by
      have hb := hxbound t (by omega)
      exact mem_embed_active F ε hb.1 hb.2 (by rw [hstep]; omega) (by rw [hstep]; omega))
    (fun t _ => embedEdgeAt_wire_of_ne_zero F ε _ hdir (by dsimp only; rw [hstep]; omega))
    (fun t ht => by
      have hp : rowOfWire F e + ((t + 1 : ℕ) : ℤ) * hdir.stepZ.2 = rowOfWire F e := by
        rw [hstep]; omega
      rw [hp]; exact embedNodeAt_empty_between F ε e _ (hmid t ht).1 (hmid t ht).2)
  have h2y : rowOfWire F e + ((d - 1 : ℕ) : ℤ) * hdir.stepZ.2 = rowOfWire F e := by
    rw [hstep]; omega
  rw [h2y] at h2
  have hfin2 := neg_row_ne_finish F ε (colOut F e + ((d - 1 : ℕ) : ℤ) * hdir.stepZ.1)
    (rowOfWire F e) hrowNeg
  have hnext2 : (colOut F e + ((d - 1 : ℕ) : ℤ) * hdir.stepZ.1 + hdir.stepZ.1,
      rowOfWire F e + hdir.stepZ.2) = (colIn F (F.wire e), rowOfWire F e) := by
    ext
    · have : ((d - 1 : ℕ) : ℤ) + 1 = (d : ℤ) := by omega
      calc colOut F e + ((d - 1 : ℕ) : ℤ) * hdir.stepZ.1 + hdir.stepZ.1
          = colOut F e + (((d - 1 : ℕ) : ℤ) + 1) * hdir.stepZ.1 := by ring
        _ = colOut F e + (d : ℤ) * hdir.stepZ.1 := by rw [this]
        _ = colIn F (F.wire e) := hreach
    · rw [hstep]; omega
  have hturn2 : (embedRed2LRFC F ε).traceStep
        ⟨(colOut F e + ((d - 1 : ℕ) : ℤ) * hdir.stepZ.1, rowOfWire F e), hdir, false, y, θ⟩ =
      some ⟨(colIn F (F.wire e), rowOfWire F e), .north, true, y, θ⟩ := by
    have hb := hxbound (d - 1) (Nat.sub_le d 1)
    rw [traceStep_wire_mirror (embedRed2LRFC F ε) _ sl2 hfin2
      (mem_embed_active F ε hb.1 hb.2 hrowB.1 hrowB.2)
      (by rw [hnext2]; exact mem_embed_active F ε hin.1 hin.2 hrowB.1 hrowB.2)
      (embedEdgeAt_wire_of_ne_zero F ε _ hdir (ne_of_lt hrowNeg))
      (by simpa only [hnext2] using hnode2)]
    simp only [hnext2, hrefl2, Bool.not_false]
  have h12 := segment_trans _ (segment_step_one _ hfin1 hturn1).1
    (segment_step_one _ hfin1 hturn1).2 h2.1 h2.2
  have h123 := segment_trans _ h12.1 h12.2
    (segment_step_one _ hfin2 hturn2).1 (segment_step_one _ hfin2 hturn2).2
  exact ⟨1 + (d - 1) + 1, by omega, h123.1, h123.2⟩

private lemma wire_route_segment {V : Type*} [Fintype V] (F : Red2LRFC V) (ε : ℚ)
    (e : FlowOutPort F.kind) (y θ : ℚ) :
    ∃ k : ℕ, 0 < k ∧
      (embedRed2LRFC F ε).traceSteps k ⟨(colOut F e, 0), .south, true, y, θ⟩ =
        some (rayOfConfig F (F.wire e, (y, θ))) ∧
      ∀ i < k, ∀ u, (embedRed2LRFC F ε).traceSteps i ⟨(colOut F e, 0), .south, true, y, θ⟩ =
        some u → u.pos ≠ (embedRed2LRFC F ε).finishNode := by
  let w := wireIdx F e
  have hwlt := wireIdx_lt F e
  have hout := colOut_bounds F e
  have hin := colIn_bounds F (F.wire e)
  have h1 := traceSteps_wire_line (embedRed2LRFC F ε) (colOut F e, 0) .south true y θ w
    (fun t _ h => colOut_ne_colIn F e F.haltInPort
      (by simpa [stepZ_south, embedRed2LRFC] using congrArg Prod.fst h))
    (fun t ht => by
      rw [stepZ_south]; exact mem_embed_active F ε (by omega) (by omega) (by omega) (by omega))
    (fun t _ => embedEdgeAt_wire_of_ne_east F ε _ .south (by decide))
    (fun t ht => by
      have hp : (colOut F e + ((t + 1 : ℕ) : ℤ) * CardinalDir.south.stepZ.1,
          (0 : ℤ) + ((t + 1 : ℕ) : ℤ) * CardinalDir.south.stepZ.2) =
          (colOut F e, -((t + 1 : ℕ) : ℤ)) := by rw [stepZ_south]; ext <;> omega
      rw [hp]
      have _ : (t : ℤ) < (wireIdx F e : ℤ) := Int.ofNat_lt.mpr ht
      exact embedNodeAt_empty_colOut_above F ε e _ (by omega)
        (by dsimp [rowOfWire]; omega))
  have h1pos : (colOut F e + (w : ℤ) * CardinalDir.south.stepZ.1,
      (0 : ℤ) + (w : ℤ) * CardinalDir.south.stepZ.2) = (colOut F e, -(w : ℤ)) := by
    rw [stepZ_south]; ext <;> omega
  rw [h1pos] at h1
  have h3 := traceSteps_wire_line (embedRed2LRFC F ε) (colIn F (F.wire e), rowOfWire F e)
    .north true y θ w
    (fun t ht => neg_row_ne_finish F ε _ _ (by
      have _ : (t : ℤ) < (wireIdx F e : ℤ) := Int.ofNat_lt.mpr ht
      rw [stepZ_north]; dsimp [rowOfWire]; omega))
    (fun t ht => by
      rw [stepZ_north]; dsimp [rowOfWire]
      exact mem_embed_active F ε (by omega) (by omega) (by omega) (by omega))
    (fun t _ => embedEdgeAt_wire_of_ne_east F ε _ .north (by decide))
    (fun t ht => by
      have hp : (colIn F (F.wire e) + ((t + 1 : ℕ) : ℤ) * CardinalDir.north.stepZ.1,
          rowOfWire F e + ((t + 1 : ℕ) : ℤ) * CardinalDir.north.stepZ.2) =
          (colIn F (F.wire e), rowOfWire F e + (t + 1 : ℕ)) := by
        rw [stepZ_north]; ext <;> omega
      rw [hp]
      have _ : (t : ℤ) < (wireIdx F e : ℤ) := Int.ofNat_lt.mpr ht
      exact embedNodeAt_empty_colIn_above F ε e _ (by dsimp [rowOfWire]; omega) (by omega))
  have h3pos : (colIn F (F.wire e) + (w : ℤ) * CardinalDir.north.stepZ.1,
      rowOfWire F e + (w : ℤ) * CardinalDir.north.stepZ.2) = (colIn F (F.wire e), -1) := by
    rw [stepZ_north]; dsimp [rowOfWire, w]; ext <;> omega
  rw [h3pos] at h3
  have hhoriz : ∃ kh : ℕ, 0 < kh ∧
      (embedRed2LRFC F ε).traceSteps kh ⟨(colOut F e, -(w : ℤ)), .south, true, y, θ⟩ =
        some ⟨(colIn F (F.wire e), rowOfWire F e), .north, true, y, θ⟩ ∧
      ∀ i < kh, ∀ u, (embedRed2LRFC F ε).traceSteps i
          ⟨(colOut F e, -(w : ℤ)), .south, true, y, θ⟩ = some u →
        u.pos ≠ (embedRed2LRFC F ε).finishNode := by
    rcases lt_or_gt_of_ne (colOut_ne_colIn F e (F.wire e)) with hlt | hgt
    · let d : ℕ := (colIn F (F.wire e) - colOut F e).toNat
      exact wire_route_horiz F ε e y θ .east .negOne .posOne d (by dsimp [d]; omega) rfl rfl rfl
        (by simp only [embedNodeAt_corner_out, hlt, ↓reduceIte])
        (by simp only [embedNodeAt_corner_in, hlt, ↓reduceIte])
        (by rw [stepZ_east]; dsimp [d]; omega)
        (fun t ht => by rw [stepZ_east]; dsimp [d] at ht; omega)
        (fun t ht => by rw [stepZ_east]; dsimp [d] at ht ⊢; omega)
    · have hnotlt : ¬ colOut F e < colIn F (F.wire e) := not_lt.mpr (le_of_lt hgt)
      let d : ℕ := (colOut F e - colIn F (F.wire e)).toNat
      exact wire_route_horiz F ε e y θ .west .posOne .negOne d (by dsimp [d]; omega) rfl rfl rfl
        (by simp only [embedNodeAt_corner_out, hnotlt, ↓reduceIte])
        (by simp only [embedNodeAt_corner_in, hnotlt, ↓reduceIte])
        (by rw [stepZ_west]; dsimp [d]; omega)
        (fun t ht => by rw [stepZ_west]; dsimp [d] at ht; omega)
        (fun t ht => by rw [stepZ_west]; dsimp [d] at ht ⊢; omega)
  rcases hhoriz with ⟨kh, hkh, hh1, hh2⟩
  have h12 := segment_trans _ h1.1 h1.2 hh1 hh2
  have h123 := segment_trans _ h12.1 h12.2 h3.1 h3.2
  exact ⟨w + kh + w, by omega, h123.1, h123.2⟩

private lemma node_pos_ne_finish {V : Type*} [Fintype V] (F : Red2LRFC V) (ε : ℚ)
    (v : V) (hv : F.kind v ≠ .halt) (r : ℤ) (hr0 : 0 ≤ r) (hr4 : r < 4) :
    (4 * (vertEquiv V v : ℤ) + r, 0) ≠ (embedRed2LRFC F ε).finishNode := by
  intro h
  have h1 : 4 * (vertEquiv V v : ℤ) + r = 4 * (vertEquiv V F.halt : ℤ) + 0 := by
    have := congrArg Prod.fst h; dsimp [embedRed2LRFC] at this; rw [colIn_haltInPort F] at this
    omega
  have ⟨hvh, _⟩ := vert_eq_of_block ⟨hr0, hr4⟩ ⟨by omega, by omega⟩ h1
  subst hvh; exact hv F.kind_halt

private lemma node_step_halt {V : Type*} [Fintype V] (F : Red2LRFC V) (ε : ℚ) (p : ℚ × ℚ) :
    (embedRed2LRFC F ε).traceSteps 1 (rayOfConfig F (F.haltInPort, p)) =
        some ⟨(embedRed2LRFC F ε).finishNode, .north, true, p.1, p.2⟩ ∧
      ∀ i < 1, ∀ u, (embedRed2LRFC F ε).traceSteps i (rayOfConfig F (F.haltInPort, p)) =
        some u → u.pos ≠ (embedRed2LRFC F ε).finishNode := by
  have hfin := neg_row_ne_finish F ε (colIn F F.haltInPort) (-1) (by omega)
  have hin := colIn_bounds F F.haltInPort
  have hcard : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨F.halt⟩
  refine segment_step_one _ hfin ?_
  dsimp [rayOfConfig]
  have hnext : (colIn F F.haltInPort + CardinalDir.north.stepZ.1,
      (-1 : ℤ) + CardinalDir.north.stepZ.2) = (embedRed2LRFC F ε).finishNode := by
    rw [stepZ_north]; dsimp [embedRed2LRFC]; ext <;> omega
  rw [traceStep_wire_empty (embedRed2LRFC F ε) _ hfin
    (mem_embed_active F ε hin.1 hin.2 (by dsimp only; omega) (by dsimp only; omega))
    (by rw [hnext]; exact (embedRed2LRFC F ε).finish_mem)
    (embedEdgeAt_wire_of_ne_east F ε _ .north (by decide))]
  · simp only [hnext]
  · simp only [hnext]
    have h0 : (embedRed2LRFC F ε).finishNode = (4 * (vertEquiv V F.halt : ℤ) + 0, 0) := by
      dsimp [embedRed2LRFC]; rw [colIn_haltInPort F]; ext <;> omega
    rw [h0, embedNodeAt_rowZero F ε F.halt 0 (by omega) (by omega), F.kind_halt]; rfl

private lemma node_step_north_turn {V : Type*} [Fintype V] (F : Red2LRFC V) (ε : ℚ)
    (v : V) (hnode : nodeRowGadget ε (F.kind v) 0 = .mirror .posOne) (p : ℚ × ℚ) :
    (embedRed2LRFC F ε).traceStep ⟨(4 * (vertEquiv V v : ℤ), -1), .north, true, p.1, p.2⟩ =
      some ⟨(4 * (vertEquiv V v : ℤ), 0), .east, false, p.1, p.2⟩ := by
  have hvlt := (vertEquiv V v).isLt
  have hfin := neg_row_ne_finish F ε (4 * (vertEquiv V v : ℤ)) (-1) (by omega)
  have hnext : (4 * (vertEquiv V v : ℤ) + CardinalDir.north.stepZ.1,
      (-1 : ℤ) + CardinalDir.north.stepZ.2) = (4 * (vertEquiv V v : ℤ), 0) := by
    rw [stepZ_north]; ext <;> omega
  rw [traceStep_wire_mirror (embedRed2LRFC F ε) _ .posOne hfin
    (mem_embed_active F ε (x := 4 * (vertEquiv V v : ℤ)) (j := -1)
      (by omega) (by omega) (by omega) (by omega))
    (by rw [hnext]; exact mem_embed_active F ε (by omega) (by omega) (by omega) (by omega))
    (embedEdgeAt_wire_of_ne_east F ε _ .north (by decide))]
  · simp only [hnext]; rfl
  · simp only [hnext]
    have h0 : (4 * (vertEquiv V v : ℤ), (0 : ℤ)) = (4 * (vertEquiv V v : ℤ) + 0, 0) := by
      ext <;> omega
    rw [h0, embedNodeAt_rowZero F ε v 0 (by omega) (by omega), hnode]

private lemma node_step_east_turn {V : Type*} [Fintype V] (F : Red2LRFC V) (ε : ℚ)
    (v : V) (hv : F.kind v ≠ .halt)
    (hnode : nodeRowGadget ε (F.kind v) 2 = .mirror .negOne) (p : ℚ × ℚ) :
    (embedRed2LRFC F ε).traceStep ⟨(4 * (vertEquiv V v : ℤ) + 1, 0), .east, false, p.1, p.2⟩ =
      some ⟨(4 * (vertEquiv V v : ℤ) + 2, 0), .south, true, p.1, p.2⟩ := by
  have hvlt := (vertEquiv V v).isLt
  have hfin := node_pos_ne_finish F ε v hv 1 (by omega) (by omega)
  have hnext : (4 * (vertEquiv V v : ℤ) + 1 + CardinalDir.east.stepZ.1,
      (0 : ℤ) + CardinalDir.east.stepZ.2) = (4 * (vertEquiv V v : ℤ) + 2, 0) := by
    rw [stepZ_east]; ext <;> omega
  rw [traceStep_wire_mirror (embedRed2LRFC F ε) _ .negOne hfin
    (mem_embed_active F ε (x := 4 * (vertEquiv V v : ℤ) + 1) (j := 0)
      (by omega) (by omega) (by omega) (by omega))
    (by rw [hnext]; exact mem_embed_active F ε (by omega) (by omega) (by omega) (by omega))
    (embedEdgeAt_wire_of_mod_ne_zero F ε _ .east (by dsimp only; omega))]
  · simp only [hnext]; rfl
  · simp only [hnext, embedNodeAt_rowZero F ε v 2 (by omega) (by omega), hnode]

private lemma segment_step_two (S : GridRaySystem2D) {s₁ s₂ s₃ : GridRayState}
    (hf1 : s₁.pos ≠ S.finishNode) (hs1 : S.traceStep s₁ = some s₂)
    (hf2 : s₂.pos ≠ S.finishNode) (hs2 : S.traceStep s₂ = some s₃) :
    S.traceSteps 2 s₁ = some s₃ ∧
      ∀ i < 2, ∀ u, S.traceSteps i s₁ = some u → u.pos ≠ S.finishNode :=
  segment_trans S (segment_step_one S hf1 hs1).1 (segment_step_one S hf1 hs1).2
    (segment_step_one S hf2 hs2).1 (segment_step_one S hf2 hs2).2

private lemma segment_step_three (S : GridRaySystem2D) {s₁ s₂ s₃ s₄ : GridRayState}
    (hf1 : s₁.pos ≠ S.finishNode) (hs1 : S.traceStep s₁ = some s₂)
    (hf2 : s₂.pos ≠ S.finishNode) (hs2 : S.traceStep s₂ = some s₃)
    (hf3 : s₃.pos ≠ S.finishNode) (hs3 : S.traceStep s₃ = some s₄) :
    S.traceSteps 3 s₁ = some s₄ ∧
      ∀ i < 3, ∀ u, S.traceSteps i s₁ = some u → u.pos ≠ S.finishNode :=
  segment_trans S (segment_step_two S hf1 hs1 hf2 hs2).1 (segment_step_two S hf1 hs1 hf2 hs2).2
    (segment_step_one S hf3 hs3).1 (segment_step_one S hf3 hs3).2

private lemma node_step_op {V : Type*} [Fintype V] (F : Red2LRFC V) (ε : ℚ)
    (v : V) (op : RedOp) (hv : F.kind v = .step op)
    (inp : (F.kind v).InIdx) (p : ℚ × ℚ) :
    let eOut : FlowOutPort F.kind := ⟨v, cast (by rw [hv]; rfl) ()⟩
    let p' := op.applyScaled ε p
    (embedRed2LRFC F ε).traceSteps 2 (rayOfConfig F (⟨v, inp⟩, p)) =
        some ⟨(colOut F eOut, 0), .south, true, p'.1, p'.2⟩ ∧
      ∀ i < 2, ∀ u, (embedRed2LRFC F ε).traceSteps i (rayOfConfig F (⟨v, inp⟩, p)) =
        some u → u.pos ≠ (embedRed2LRFC F ε).finishNode := by
  rcases p with ⟨y, θ⟩; intro eOut p'
  have hcolIn : colIn F ⟨v, inp⟩ = 4 * (vertEquiv V v : ℤ) := by
    dsimp [colIn]; rw [colOffsetIn_of_eq hv]; simp [colOffsetIn]
  have hcolOut : colOut F eOut = 4 * (vertEquiv V v : ℤ) + 1 := by
    dsimp [colOut, eOut]; rw [colOffsetOut_of_eq hv]; simp [colOffsetOut]
  have hneHalt : F.kind v ≠ .halt := by rw [hv]; intro h; cases h
  have hfin0 := neg_row_ne_finish F ε (4 * (vertEquiv V v : ℤ)) (-1) (by omega)
  have hfin1 : (4 * (vertEquiv V v : ℤ), 0) ≠ (embedRed2LRFC F ε).finishNode := by
    simpa using node_pos_ne_finish F ε v hneHalt 0 (by omega) (by omega)
  have hstep1 := node_step_north_turn F ε v (by rw [hv]; rfl) (y, θ)
  have hnode1 := embedNodeAt_rowZero F ε v 1 (by omega) (by omega)
  have _ := (vertEquiv V v).isLt
  have hstep2 : (embedRed2LRFC F ε).traceStep
        ⟨(4 * (vertEquiv V v : ℤ), 0), .east, false, y, θ⟩ =
      some ⟨(4 * (vertEquiv V v : ℤ) + 1, 0), .south, true, p'.1, p'.2⟩ := by
    have hnext : (4 * (vertEquiv V v : ℤ) + CardinalDir.east.stepZ.1,
        (0 : ℤ) + CardinalDir.east.stepZ.2) = (4 * (vertEquiv V v : ℤ) + 1, 0) := rfl
    rw [(embedRed2LRFC F ε).traceStep_of_ne_finish _ hfin1
      (mem_embed_active F ε (x := 4 * (vertEquiv V v : ℤ)) (j := 0)
        (by omega) (by omega) (by omega) (by omega))
      (by rw [hnext]; exact mem_embed_active F ε (by omega) (by omega) (by omega) (by omega))]
    simp only [hnext, embedEdgeAt_rowZero_east F ε v, hv, applyPrimitives_ofRedOp, hnode1,
      nodeRowGadget, NodeGadget.apply_mirror, ParaxialRay2D.reflectMirror_eq,
      reflectDir_negOne_east, Bool.not_false, Option.map_some, GridRayState.toParaxialRay_eq, p']
  simpa [rayOfConfig, hcolIn, hcolOut] using
    segment_step_two (embedRed2LRFC F ε) hfin0 hstep1 hfin1 hstep2

private lemma node_step_test {V : Type*} [Fintype V] (F : Red2LRFC V) (ε : ℚ)
    (v : V) (hv : F.kind v = .test ()) (inp : (F.kind v).InIdx)
    (p : ℚ × ℚ) (hne : p.1 ≠ ε) :
    let b := decide (p.1 < ε)
    let eOut : FlowOutPort F.kind := ⟨v, cast (by rw [hv]; rfl) b⟩
    ∃ k : ℕ, 0 < k ∧
      (embedRed2LRFC F ε).traceSteps k (rayOfConfig F (⟨v, inp⟩, p)) =
        some ⟨(colOut F eOut, 0), .south, true, p.1, p.2⟩ ∧
      ∀ i < k, ∀ u, (embedRed2LRFC F ε).traceSteps i (rayOfConfig F (⟨v, inp⟩, p)) =
        some u → u.pos ≠ (embedRed2LRFC F ε).finishNode := by
  intro b eOut
  have hvlt := (vertEquiv V v).isLt
  have hcolIn : colIn F ⟨v, inp⟩ = 4 * (vertEquiv V v : ℤ) := by
    dsimp [colIn]; rw [colOffsetIn_of_eq hv]; simp [colOffsetIn]
  have hneHalt : F.kind v ≠ .halt := by rw [hv]; intro h; cases h
  have hfin0 := neg_row_ne_finish F ε (4 * (vertEquiv V v : ℤ)) (-1) (by omega)
  have hfin1 : (4 * (vertEquiv V v : ℤ), 0) ≠ (embedRed2LRFC F ε).finishNode := by
    simpa using node_pos_ne_finish F ε v hneHalt 0 (by omega) (by omega)
  have hfin2 := node_pos_ne_finish F ε v hneHalt 1 (by omega) (by omega)
  have hstep1 := node_step_north_turn F ε v (by rw [hv]; rfl) p
  have hnode1 := embedNodeAt_rowZero F ε v 1 (by omega) (by omega)
  have hnext1 : (4 * (vertEquiv V v : ℤ) + CardinalDir.east.stepZ.1,
      (0 : ℤ) + CardinalDir.east.stepZ.2) = (4 * (vertEquiv V v : ℤ) + 1, 0) := rfl
  have hact0 := mem_embed_active F ε (x := 4 * (vertEquiv V v : ℤ)) (j := 0)
    (by omega) (by omega) (by omega) (by omega)
  have hact1 := mem_embed_active F ε (x := 4 * (vertEquiv V v : ℤ) + 1) (j := 0)
    (by omega) (by omega) (by omega) (by omega)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hb : b = true := decide_eq_true hlt
    have hcolOut : colOut F eOut = 4 * (vertEquiv V v : ℤ) + 1 := by
      dsimp [colOut, eOut]; rw [colOffsetOut_of_eq hv, cast_cast, hb]; rfl
    have hstep2 : (embedRed2LRFC F ε).traceStep
          ⟨(4 * (vertEquiv V v : ℤ), 0), .east, false, p.1, p.2⟩ =
        some ⟨(4 * (vertEquiv V v : ℤ) + 1, 0), .south, true, p.1, p.2⟩ := by
      rw [(embedRed2LRFC F ε).traceStep_of_ne_finish _ hfin1 hact0 (by rw [hnext1]; exact hact1)]
      simp only [hnext1, embedEdgeAt_rowZero_east F ε v, hv, applyPrimitives_wire, hnode1,
        nodeRowGadget, NodeGadget.apply_test, hlt, ↓reduceIte, ParaxialRay2D.reflectMirror_eq,
        reflectDir_negOne_east, Bool.not_false, Option.map_some, GridRayState.toParaxialRay_eq]
    have h12 := segment_step_two (embedRed2LRFC F ε) hfin0 hstep1 hfin1 hstep2
    exact ⟨2, by omega, by simpa [rayOfConfig, hcolIn, hcolOut] using h12.1,
      by simpa [rayOfConfig, hcolIn, hcolOut] using h12.2⟩
  · have hnotlt : ¬ p.1 < ε := not_lt.mpr (le_of_lt hgt)
    have hb : b = false := decide_eq_false hnotlt
    have hcolOut : colOut F eOut = 4 * (vertEquiv V v : ℤ) + 2 := by
      dsimp [colOut, eOut]; rw [colOffsetOut_of_eq hv, cast_cast, hb]; rfl
    have hstep2 : (embedRed2LRFC F ε).traceStep
          ⟨(4 * (vertEquiv V v : ℤ), 0), .east, false, p.1, p.2⟩ =
        some ⟨(4 * (vertEquiv V v : ℤ) + 1, 0), .east, false, p.1, p.2⟩ := by
      rw [(embedRed2LRFC F ε).traceStep_of_ne_finish _ hfin1 hact0 (by rw [hnext1]; exact hact1)]
      simp only [hnext1, embedEdgeAt_rowZero_east F ε v, hv, applyPrimitives_wire, hnode1,
        nodeRowGadget, NodeGadget.apply_test, hnotlt, hgt, ↓reduceIte, Option.map_some,
        GridRayState.toParaxialRay_eq]
    have h123 := segment_step_three (embedRed2LRFC F ε) hfin0 hstep1 hfin1 hstep2 hfin2
      (node_step_east_turn F ε v hneHalt (by rw [hv]; rfl) p)
    exact ⟨3, by omega, by simpa [rayOfConfig, hcolIn, hcolOut] using h123.1,
      by simpa [rayOfConfig, hcolIn, hcolOut] using h123.2⟩

private lemma node_step_assert {V : Type*} [Fintype V] (F : Red2LRFC V) (ε : ℚ)
    (v : V) (hv : F.kind v = .assert ()) (b : Bool) (p : ℚ × ℚ) (hne : p.1 ≠ ε) :
    let q : FlowInPort F.kind := ⟨v, cast (by rw [hv]; rfl) b⟩
    let eOut : FlowOutPort F.kind := ⟨v, cast (by rw [hv]; rfl) ()⟩
    if decide (p.1 < ε) = b then
      ∃ k : ℕ, 0 < k ∧
        (embedRed2LRFC F ε).traceSteps k (rayOfConfig F (q, p)) =
          some ⟨(colOut F eOut, 0), .south, true, p.1, p.2⟩ ∧
        ∀ i < k, ∀ u, (embedRed2LRFC F ε).traceSteps i (rayOfConfig F (q, p)) =
          some u → u.pos ≠ (embedRed2LRFC F ε).finishNode
    else
      ∃ k : ℕ,
        (embedRed2LRFC F ε).traceSteps k (rayOfConfig F (q, p)) = none ∧
        ∀ i < k, ∀ u, (embedRed2LRFC F ε).traceSteps i (rayOfConfig F (q, p)) =
          some u → u.pos ≠ (embedRed2LRFC F ε).finishNode := by
  intro q eOut
  have hvlt := (vertEquiv V v).isLt
  have hcolOut : colOut F eOut = 4 * (vertEquiv V v : ℤ) + 2 := by
    dsimp [colOut, eOut]; rw [colOffsetOut_of_eq hv]; simp [colOffsetOut]
  have hneHalt : F.kind v ≠ .halt := by rw [hv]; intro h; cases h
  have hfin0 := neg_row_ne_finish F ε (4 * (vertEquiv V v : ℤ)) (-1) (by omega)
  have hfin0' := neg_row_ne_finish F ε (4 * (vertEquiv V v : ℤ) + 1) (-1) (by omega)
  have hfin1 : (4 * (vertEquiv V v : ℤ), 0) ≠ (embedRed2LRFC F ε).finishNode := by
    simpa using node_pos_ne_finish F ε v hneHalt 0 (by omega) (by omega)
  have hfin2 := node_pos_ne_finish F ε v hneHalt 1 (by omega) (by omega)
  have hstepOut := node_step_east_turn F ε v hneHalt (by rw [hv]; rfl) p
  have hnode1 := embedNodeAt_rowZero F ε v 1 (by omega) (by omega)
  have hact0 := mem_embed_active F ε (x := 4 * (vertEquiv V v : ℤ)) (j := 0)
    (by omega) (by omega) (by omega) (by omega)
  have hact1 := mem_embed_active F ε (x := 4 * (vertEquiv V v : ℤ) + 1) (j := 0)
    (by omega) (by omega) (by omega) (by omega)
  have hact1m := mem_embed_active F ε (x := 4 * (vertEquiv V v : ℤ) + 1) (j := -1)
    (by omega) (by omega) (by omega) (by omega)
  cases b with
  | false =>
    have hcolIn : colIn F q = 4 * (vertEquiv V v : ℤ) := by
      dsimp [colIn, q]; rw [colOffsetIn_of_eq hv, cast_cast]; rfl
    have hstep1 := node_step_north_turn F ε v (by rw [hv]; rfl) p
    have hnext1 : (4 * (vertEquiv V v : ℤ) + CardinalDir.east.stepZ.1,
        (0 : ℤ) + CardinalDir.east.stepZ.2) = (4 * (vertEquiv V v : ℤ) + 1, 0) := rfl
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hcond : ¬ (decide (p.1 < ε) = false) := by simp [hlt]
      rw [ite_eq_right_iff.mpr (fun h => absurd h hcond)]
      have hnotgt : ¬ (ε < p.1) := not_lt.mpr (le_of_lt hlt)
      have hstep2 : (embedRed2LRFC F ε).traceStep
            ⟨(4 * (vertEquiv V v : ℤ), 0), .east, false, p.1, p.2⟩ = none := by
        rw [(embedRed2LRFC F ε).traceStep_of_ne_finish _ hfin1 hact0 (by rw [hnext1]; exact hact1)]
        simp only [hnext1, embedEdgeAt_rowZero_east F ε v, hv, applyPrimitives_wire, hnode1,
          nodeRowGadget, NodeGadget.apply_assert, hnotgt, ↓reduceIte, Option.map_none,
          GridRayState.toParaxialRay_eq]
      refine ⟨2, by dsimp [rayOfConfig]; rw [hcolIn, GridRaySystem2D.traceSteps_succ,
        traceSteps_one, hstep1]; exact hstep2, fun i hi u hu => ?_⟩
      dsimp [rayOfConfig] at hu; rw [hcolIn] at hu
      rcases i with _ | i
      · simp only [GridRaySystem2D.traceSteps_zero, Option.some.injEq] at hu; subst hu; exact hfin0
      · have hi0 : i = 0 := by omega
        subst hi0; rw [traceSteps_one, hstep1, Option.some.injEq] at hu; subst hu; exact hfin1
    · have hcond : decide (p.1 < ε) = false := decide_eq_false (not_lt.mpr (le_of_lt hgt))
      rw [ite_eq_left_iff.mpr (fun h => absurd hcond h)]
      have hstep2 : (embedRed2LRFC F ε).traceStep
            ⟨(4 * (vertEquiv V v : ℤ), 0), .east, false, p.1, p.2⟩ =
          some ⟨(4 * (vertEquiv V v : ℤ) + 1, 0), .east, false, p.1, p.2⟩ := by
        rw [(embedRed2LRFC F ε).traceStep_of_ne_finish _ hfin1 hact0 (by rw [hnext1]; exact hact1)]
        simp only [hnext1, embedEdgeAt_rowZero_east F ε v, hv, applyPrimitives_wire, hnode1,
          nodeRowGadget, NodeGadget.apply_assert, hgt, ↓reduceIte, Option.map_some,
          GridRayState.toParaxialRay_eq]
      have h123 := segment_step_three (embedRed2LRFC F ε) hfin0 hstep1 hfin1 hstep2 hfin2 hstepOut
      exact ⟨3, by omega, by simpa [rayOfConfig, hcolIn, hcolOut] using h123.1,
        by simpa [rayOfConfig, hcolIn, hcolOut] using h123.2⟩
  | true =>
    have hcolIn : colIn F q = 4 * (vertEquiv V v : ℤ) + 1 := by
      dsimp [colIn, q]; rw [colOffsetIn_of_eq hv, cast_cast]; rfl
    have hnextN : (4 * (vertEquiv V v : ℤ) + 1 + CardinalDir.north.stepZ.1,
        (-1 : ℤ) + CardinalDir.north.stepZ.2) = (4 * (vertEquiv V v : ℤ) + 1, 0) := by
      rw [stepZ_north]; ext <;> omega
    have hneNE : CardinalDir.north ≠ .east := by decide
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hcond : decide (p.1 < ε) = true := decide_eq_true hlt
      rw [ite_eq_left_iff.mpr (fun h => absurd hcond h)]
      have hstep1 : (embedRed2LRFC F ε).traceStep
            ⟨(4 * (vertEquiv V v : ℤ) + 1, -1), .north, true, p.1, p.2⟩ =
          some ⟨(4 * (vertEquiv V v : ℤ) + 1, 0), .east, false, p.1, p.2⟩ := by
        rw [(embedRed2LRFC F ε).traceStep_of_ne_finish _ hfin0' hact1m
          (by rw [hnextN]; exact hact1)]
        simp only [hnextN, embedEdgeAt_wire_of_ne_east F ε _ .north hneNE, applyPrimitives_wire,
          hnode1, hv, nodeRowGadget, NodeGadget.apply_assert, hneNE, hlt, ↓reduceIte,
          ParaxialRay2D.reflectMirror_eq, reflectDir_posOne_north, Bool.not_true, Option.map_some,
          GridRayState.toParaxialRay_eq]
      have h12 := segment_step_two (embedRed2LRFC F ε) hfin0' hstep1 hfin2 hstepOut
      exact ⟨2, by omega, by simpa [rayOfConfig, hcolIn, hcolOut] using h12.1,
        by simpa [rayOfConfig, hcolIn, hcolOut] using h12.2⟩
    · have hnotlt : ¬ p.1 < ε := not_lt.mpr (le_of_lt hgt)
      have hcond : ¬ (decide (p.1 < ε) = true) := by simp [hnotlt]
      rw [ite_eq_right_iff.mpr (fun h => absurd h hcond)]
      have hstep1 : (embedRed2LRFC F ε).traceStep
            ⟨(4 * (vertEquiv V v : ℤ) + 1, -1), .north, true, p.1, p.2⟩ = none := by
        rw [(embedRed2LRFC F ε).traceStep_of_ne_finish _ hfin0' hact1m
          (by rw [hnextN]; exact hact1)]
        simp only [hnextN, embedEdgeAt_wire_of_ne_east F ε _ .north hneNE, applyPrimitives_wire,
          hnode1, hv, nodeRowGadget, NodeGadget.apply_assert, hneNE, hnotlt, ↓reduceIte,
          Option.map_none, GridRayState.toParaxialRay_eq]
      refine ⟨1, by dsimp [rayOfConfig]; rw [hcolIn, traceSteps_one]; exact hstep1,
        fun i hi u hu => ?_⟩
      have hi0 : i = 0 := by omega
      subst hi0; dsimp [rayOfConfig] at hu; rw [hcolIn] at hu
      simp only [GridRaySystem2D.traceSteps_zero, Option.some.injEq] at hu; subst hu; exact hfin0'

private lemma one_step_dichotomy {V : Type*} [Fintype V] (F : Red2LRFC V) (ε : ℚ)
    (cfg : FlowConfig F) (hne : cfg.2.1 ≠ ε) :
    (cfg.1 = F.haltInPort ∧
      (embedRed2LRFC F ε).traceSteps 1 (rayOfConfig F cfg) =
        some ⟨(embedRed2LRFC F ε).finishNode, .north, true, cfg.2.1, cfg.2.2⟩ ∧
      ∀ i < 1, ∀ u, (embedRed2LRFC F ε).traceSteps i (rayOfConfig F cfg) = some u →
        u.pos ≠ (embedRed2LRFC F ε).finishNode) ∨
    (∃ cfg', F.step (RedOp.applyScaled ε) (fun _ x => decide (x.1 < ε)) cfg = some cfg' ∧
      ∃ k : ℕ, 0 < k ∧
        (embedRed2LRFC F ε).traceSteps k (rayOfConfig F cfg) = some (rayOfConfig F cfg') ∧
        ∀ i < k, ∀ u, (embedRed2LRFC F ε).traceSteps i (rayOfConfig F cfg) = some u →
          u.pos ≠ (embedRed2LRFC F ε).finishNode) ∨
    (F.step (RedOp.applyScaled ε) (fun _ x => decide (x.1 < ε)) cfg = none ∧
      cfg.1 ≠ F.haltInPort ∧
      ∃ k : ℕ,
        (embedRed2LRFC F ε).traceSteps k (rayOfConfig F cfg) = none ∧
        ∀ i < k, ∀ u, (embedRed2LRFC F ε).traceSteps i (rayOfConfig F cfg) = some u →
          u.pos ≠ (embedRed2LRFC F ε).finishNode) := by
  rcases cfg with ⟨⟨v, inp⟩, p⟩
  cases hv : F.kind v with
  | start => exact Empty.elim (cast (by rw [hv]; rfl) inp)
  | halt =>
    rw [eq_haltInPort_of_kind_halt F ⟨v, inp⟩ hv]
    exact Or.inl ⟨rfl, node_step_halt F ε p⟩
  | step op =>
    right; left
    let eOut : FlowOutPort F.kind := ⟨v, cast (by rw [hv]; rfl) ()⟩
    let p' := op.applyScaled ε p
    refine ⟨(F.wire eOut, p'),
      F.step_step (RedOp.applyScaled ε) (fun _ x => decide (x.1 < ε)) v op hv inp p, ?_⟩
    have hn := node_step_op F ε v op hv inp p
    rcases wire_route_segment F ε eOut p'.1 p'.2 with ⟨kw, hkw, hw1, hw2⟩
    have htot := segment_trans (embedRed2LRFC F ε) hn.1 hn.2 hw1 hw2
    exact ⟨2 + kw, by omega, htot.1, htot.2⟩
  | test u =>
    cases u; right; left
    let b := decide (p.1 < ε)
    let eOut : FlowOutPort F.kind := ⟨v, cast (by rw [hv]; rfl) b⟩
    refine ⟨(F.wire eOut, p),
      F.step_test (RedOp.applyScaled ε) (fun _ x => decide (x.1 < ε)) v () hv inp p, ?_⟩
    rcases node_step_test F ε v hv inp p hne with ⟨kn, hkn, hn1, hn2⟩
    rcases wire_route_segment F ε eOut p.1 p.2 with ⟨kw, hkw, hw1, hw2⟩
    have htot := segment_trans (embedRed2LRFC F ε) hn1 hn2 hw1 hw2
    exact ⟨kn + kw, by omega, htot.1, htot.2⟩
  | assert u =>
    cases u
    let b : Bool := cast (by rw [hv]; rfl) inp
    have hinp : inp = cast (by rw [hv]; rfl) b := by dsimp [b]; rw [cast_cast]; rfl
    have hq : (⟨v, inp⟩ : FlowInPort F.kind) = ⟨v, cast (by rw [hv]; rfl) b⟩ := by rw [hinp]
    rw [hq]
    have hstep := F.step_assert (RedOp.applyScaled ε) (fun _ x => decide (x.1 < ε)) v () hv b p
    have hn := node_step_assert F ε v hv b p hne
    by_cases hcond : decide (p.1 < ε) = b
    · right; left
      rw [ite_eq_left_iff.mpr (fun h => absurd hcond h)] at hn hstep
      let eOut : FlowOutPort F.kind := ⟨v, cast (by rw [hv]; rfl) ()⟩
      refine ⟨(F.wire eOut, p), hstep, ?_⟩
      rcases hn with ⟨kn, hkn, hn1, hn2⟩
      rcases wire_route_segment F ε eOut p.1 p.2 with ⟨kw, hkw, hw1, hw2⟩
      have htot := segment_trans (embedRed2LRFC F ε) hn1 hn2 hw1 hw2
      exact ⟨kn + kw, by omega, htot.1, htot.2⟩
    · right; right
      rw [ite_eq_right_iff.mpr (fun h => absurd h hcond)] at hn hstep
      refine ⟨hstep, ?_, hn⟩
      intro hEq
      have hvh : v = F.halt := by
        have h1 := congrArg Sigma.fst hEq; dsimp at h1; rw [haltInPort_fst F] at h1; exact h1
      subst hvh; rw [F.kind_halt] at hv; cases hv

/-! ## Section 5: Main Grid Simulation Theorem -/

private lemma evalSteps_one {V : Type*} (F : Red2LRFC V) (ε : ℚ) (cfg : FlowConfig F) :
    F.evalSteps (RedOp.applyScaled ε) (fun _ p => decide (p.1 < ε)) 1 cfg =
      F.step (RedOp.applyScaled ε) (fun _ p => decide (p.1 < ε)) cfg := by
  simp only [RevFlowchart.evalSteps_succ, RevFlowchart.evalSteps_zero, Option.bind_some]

private lemma safe_step {V : Type*} (F : Red2LRFC V) (ε : ℚ) {cfg cfg' : FlowConfig F}
    (hsafe : ∀ n c, F.evalSteps (RedOp.applyScaled ε) (fun _ p => decide (p.1 < ε)) n cfg =
      some c → c.2.1 ≠ ε)
    (hstep : F.step (RedOp.applyScaled ε) (fun _ p => decide (p.1 < ε)) cfg = some cfg') :
    ∀ n c, F.evalSteps (RedOp.applyScaled ε) (fun _ p => decide (p.1 < ε)) n cfg' =
      some c → c.2.1 ≠ ε := by
  intro n c hc
  apply hsafe (1 + n) c
  rw [RevFlowchart.evalSteps_add, evalSteps_one, hstep]; exact hc

private lemma reachesFrom_of_evalSteps {V : Type*} [Fintype V] (F : Red2LRFC V) (ε : ℚ)
    (p₁ : ℚ × ℚ) :
    ∀ (n : ℕ) (cfg : FlowConfig F),
      (∀ m c, F.evalSteps (RedOp.applyScaled ε) (fun _ p => decide (p.1 < ε)) m cfg =
        some c → c.2.1 ≠ ε) →
      F.evalSteps (RedOp.applyScaled ε) (fun _ p => decide (p.1 < ε)) n cfg =
        some (F.haltInPort, p₁) →
      ReachesFrom (embedRed2LRFC F ε) (rayOfConfig F cfg) p₁.1 p₁.2 := by
  intro n
  induction n with
  | zero =>
    intro cfg _ h0
    simp only [RevFlowchart.evalSteps_zero, Option.some.injEq] at h0
    subst h0
    have hh := node_step_halt F ε p₁
    rw [reachesFrom_of_segment _ hh.1 hh.2, reachesFrom_at_finish _ rfl]; exact ⟨rfl, rfl⟩
  | succ n ih =>
    intro cfg hsafe hsn
    rw [Nat.add_comm n 1, RevFlowchart.evalSteps_add, evalSteps_one] at hsn
    cases hst : F.step (RedOp.applyScaled ε) (fun _ p => decide (p.1 < ε)) cfg with
    | none => rw [hst] at hsn; cases hsn
    | some cfg' =>
      rw [hst] at hsn
      have hne : cfg.2.1 ≠ ε := hsafe 0 cfg (RevFlowchart.evalSteps_zero F _ _ cfg)
      have hreach' := ih cfg' (safe_step F ε hsafe hst) hsn
      rcases one_step_dichotomy F ε cfg hne with
        ⟨hhalt, _⟩ | ⟨cfg'', hst'', k, _, hk1, hk2⟩ | ⟨hnone, _⟩
      · have hnone := F.step_halt (RedOp.applyScaled ε) (fun _ p => decide (p.1 < ε)) cfg.2
        have hcfg : cfg = (F.haltInPort, cfg.2) := Prod.ext hhalt rfl
        rw [hcfg, hnone] at hst; cases hst
      · rw [hst] at hst''; simp only [Option.some.injEq] at hst''; subst hst''
        exact (reachesFrom_of_segment _ hk1 hk2 _ _).mpr hreach'
      · rw [hnone] at hst; cases hst

private lemma evalSteps_of_reachesFrom {V : Type*} [Fintype V] (F : Red2LRFC V) (ε : ℚ)
    (p₁ : ℚ × ℚ) :
    ∀ (m : ℕ) (cfg : FlowConfig F) (t : GridRayState),
      (∀ n c, F.evalSteps (RedOp.applyScaled ε) (fun _ p => decide (p.1 < ε)) n cfg =
        some c → c.2.1 ≠ ε) →
      (embedRed2LRFC F ε).traceSteps m (rayOfConfig F cfg) = some t →
      t.pos = (embedRed2LRFC F ε).finishNode →
      t.y = p₁.1 → t.θ = p₁.2 →
      ∃ n, F.evalSteps (RedOp.applyScaled ε) (fun _ p => decide (p.1 < ε)) n cfg =
        some (F.haltInPort, p₁) := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro cfg t hsafe hm hpos hy hθ
    have hne : cfg.2.1 ≠ ε := hsafe 0 cfg (RevFlowchart.evalSteps_zero F _ _ cfg)
    rcases one_step_dichotomy F ε cfg hne with
      ⟨hhalt, hh1, hh2⟩ | ⟨cfg', hst, k, hkpos, hk1, hk2⟩ | ⟨_, _, k, hk1, hk2⟩
    · have hrf : ReachesFrom (embedRed2LRFC F ε) (rayOfConfig F cfg) p₁.1 p₁.2 :=
        ⟨m, t, hm, hpos, hy, hθ⟩
      rw [reachesFrom_of_segment _ hh1 hh2, reachesFrom_at_finish _ rfl] at hrf
      refine ⟨0, ?_⟩
      rw [RevFlowchart.evalSteps_zero, Option.some.injEq]
      exact Prod.ext hhalt (Prod.ext hrf.1 hrf.2)
    · have hge : k ≤ m := by
        by_contra hlt; exact hk2 m (Nat.lt_of_not_ge hlt) t hm hpos
      have hm' : (embedRed2LRFC F ε).traceSteps (m - k) (rayOfConfig F cfg') = some t := by
        rw [(Nat.add_sub_of_le hge).symm, GridRaySystem2D.traceSteps_add, hk1] at hm; exact hm
      rcases ih (m - k) (by omega) cfg' t (safe_step F ε hsafe hst) hm' hpos hy hθ with ⟨n, hn⟩
      refine ⟨1 + n, ?_⟩
      rw [RevFlowchart.evalSteps_add, evalSteps_one, hst]; exact hn
    · exfalso; exact not_reachesFrom_of_none _ hk1 hk2 p₁.1 p₁.2 ⟨m, t, hm, hpos, hy, hθ⟩

/-- Main 2D grid simulation theorem (`062-LensScape.tex:5-84`): for any finite reduced reversible
flowchart `F : Red2LRFC V`, any scale parameter `ε : ℚ`, and any initial parameters `p₀` satisfying
the boundary-avoidance invariant `RaySafe ε F p₀`, the embedded 2D ray-tracing system reaches its
finishing line with exiting parameters `p₁` if and only if `F` halts on `p₀` with output `p₁` under
`ε`-scaled semantics. -/
theorem embedRed2LRFC_reachesFinishWith_iff {V : Type*} [Fintype V]
    (F : Red2LRFC V) (ε : ℚ) (p₀ : ℚ × ℚ)
    (hsafe : RaySafe ε F p₀) (p₁ : ℚ × ℚ) :
    (embedRed2LRFC F ε).ReachesFinishWith p₀.1 p₀.2 p₁.1 p₁.2 ↔
      RevFlowchart.HaltsWith F (RedOp.applyScaled ε) (fun _ p => decide (p.1 < ε)) p₀ p₁ := by
  rw [GridRaySystem2D.reachesFinishWith_iff, RevFlowchart.haltsWith_iff]
  rcases wire_route_segment F ε F.startOutPort p₀.1 p₀.2 with ⟨k0, _, hk0, hno0⟩
  have hinit : ReachesFrom (embedRed2LRFC F ε) ((embedRed2LRFC F ε).initRay p₀.1 p₀.2) p₁.1 p₁.2 ↔
      ReachesFrom (embedRed2LRFC F ε) (rayOfConfig F (F.initConfig p₀)) p₁.1 p₁.2 := by
    rw [GridRaySystem2D.initRay_eq, RevFlowchart.initConfig_eq]
    exact reachesFrom_of_segment _ hk0 hno0 p₁.1 p₁.2
  change ReachesFrom (embedRed2LRFC F ε) ((embedRed2LRFC F ε).initRay p₀.1 p₀.2) p₁.1 p₁.2 ↔ _
  rw [hinit]
  constructor
  · rintro ⟨m, t, hm, hpos, hy, hθ⟩
    exact evalSteps_of_reachesFrom F ε p₁ m (F.initConfig p₀) t hsafe hm hpos hy hθ
  · rintro ⟨n, hn⟩
    exact reachesFrom_of_evalSteps F ε p₁ n (F.initConfig p₀) hsafe hn

/-- Decision-problem corollary: `(embedRed2LRFC F ε)` reaches its finishing line from `p₀` if and
only if `F` halts on `p₀` under `ε`-scaled semantics. -/
theorem embedRed2LRFC_reachesFinish_iff {V : Type*} [Fintype V]
    (F : Red2LRFC V) (ε : ℚ) (p₀ : ℚ × ℚ) (hsafe : RaySafe ε F p₀) :
    (embedRed2LRFC F ε).ReachesFinish p₀.1 p₀.2 ↔
      ∃ p₁ : ℚ × ℚ,
        RevFlowchart.HaltsWith F (RedOp.applyScaled ε) (fun _ p => decide (p.1 < ε)) p₀ p₁ := by
  rw [GridRaySystem2D.reachesFinish_iff]
  constructor
  · rintro ⟨y₁, θ₁, h⟩
    exact ⟨(y₁, θ₁), (embedRed2LRFC_reachesFinishWith_iff F ε p₀ hsafe (y₁, θ₁)).mp h⟩
  · rintro ⟨⟨y₁, θ₁⟩, h⟩
    exact ⟨y₁, θ₁, (embedRed2LRFC_reachesFinishWith_iff F ε p₀ hsafe (y₁, θ₁)).mpr h⟩

/-! ## Section 6: Concrete Non-Vacuity Witness -/

private def sampleKind : Fin 3 → FlowNodeKind RedOp Unit
  | ⟨0, _⟩ => .start | ⟨1, _⟩ => .step .shiftUp | ⟨2, _⟩ => .halt

private def sampleWireFun : FlowOutPort sampleKind → FlowInPort sampleKind
  | ⟨⟨0, _⟩, _⟩ => ⟨⟨1, by omega⟩, ()⟩ | ⟨⟨1, _⟩, _⟩ => ⟨⟨2, by omega⟩, ()⟩
  | ⟨⟨2, _⟩, e⟩ => Empty.elim e

private def sampleWireInv : FlowInPort sampleKind → FlowOutPort sampleKind
  | ⟨⟨0, _⟩, e⟩ => Empty.elim e | ⟨⟨1, _⟩, _⟩ => ⟨⟨0, by omega⟩, ()⟩
  | ⟨⟨2, _⟩, _⟩ => ⟨⟨1, by omega⟩, ()⟩

private def sampleFlowchart : Red2LRFC (Fin 3) where
  kind := sampleKind; start := ⟨0, by omega⟩; halt := ⟨2, by omega⟩
  kind_start := rfl; kind_halt := rfl
  unique_start := fun v hv => by fin_cases v <;> simp [sampleKind] at hv ⊢
  unique_halt := fun v hv => by fin_cases v <;> simp [sampleKind] at hv ⊢
  wire :=
    { toFun := sampleWireFun, invFun := sampleWireInv
      left_inv := by rintro ⟨v, o⟩; fin_cases v <;> first | (cases o; rfl) | exact Empty.elim o
      right_inv := by rintro ⟨v, i⟩; fin_cases v <;> first | (cases i; rfl) | exact Empty.elim i }

private lemma sample_eval_from_halt (p : ℚ × ℚ) (hp : p.1 ≠ 1) :
    (∀ n c, sampleFlowchart.evalSteps (RedOp.applyScaled 1) (fun _ x => decide (x.1 < 1)) n
        (⟨⟨2, by omega⟩, ()⟩, p) = some c → c.2.1 ≠ 1) ∧
      ∃ n, sampleFlowchart.evalSteps (RedOp.applyScaled 1) (fun _ x => decide (x.1 < 1)) n
        (⟨⟨2, by omega⟩, ()⟩, p) = some (sampleFlowchart.haltInPort, p) := by
  rw [eq_haltInPort_of_kind_halt sampleFlowchart ⟨⟨2, by omega⟩, ()⟩ rfl]
  refine ⟨fun n c hn => ?_, ⟨0, RevFlowchart.evalSteps_zero _ _ _ _⟩⟩
  cases n with
  | zero => rw [RevFlowchart.evalSteps_zero, Option.some.injEq] at hn; subst hn; exact hp
  | succ k =>
    rw [Nat.add_comm k 1, RevFlowchart.evalSteps_add, evalSteps_one,
      sampleFlowchart.step_halt] at hn
    cases hn

private lemma sample_eval_from_shift (p : ℚ × ℚ) (hp : p.1 ≠ 1) (hp1 : p.1 + 1 ≠ 1) :
    (∀ n c, sampleFlowchart.evalSteps (RedOp.applyScaled 1) (fun _ x => decide (x.1 < 1)) n
        (⟨⟨1, by omega⟩, ()⟩, p) = some c → c.2.1 ≠ 1) ∧
      ∃ n, sampleFlowchart.evalSteps (RedOp.applyScaled 1) (fun _ x => decide (x.1 < 1)) n
        (⟨⟨1, by omega⟩, ()⟩, p) = some (sampleFlowchart.haltInPort, (p.1 + 1, p.2)) := by
  have hstep : sampleFlowchart.step (RedOp.applyScaled 1) (fun _ x => decide (x.1 < 1))
      (⟨⟨1, by omega⟩, ()⟩, p) = some (⟨⟨2, by omega⟩, ()⟩, (p.1 + 1, p.2)) := by
    rw [sampleFlowchart.step_step _ _ ⟨1, by omega⟩ .shiftUp rfl () p, RedOp.applyScaled_shiftUp]
    rfl
  have ⟨hsafe2, n2, hn2⟩ := sample_eval_from_halt (p.1 + 1, p.2) hp1
  refine ⟨fun n c hn => ?_, ⟨1 +
    n2, by rw [RevFlowchart.evalSteps_add, evalSteps_one, hstep]; exact hn2⟩⟩
  cases n with
  | zero => rw [RevFlowchart.evalSteps_zero, Option.some.injEq] at hn; subst hn; exact hp
  | succ k =>
    rw [Nat.add_comm k 1, RevFlowchart.evalSteps_add, evalSteps_one, hstep] at hn
    exact hsafe2 k c hn

/-- Unconditional non-vacuity witness for `embedRed2LRFC_reachesFinishWith_iff` and
`embedRed2LRFC_reachesFinish_iff`: a nontrivial 3-vertex `Red2LRFC (Fin 3)` satisfies `RaySafe 1`
on `(1 / 4, 1 / 8)`, halts with exiting parameters `p₁`, and its embedded `GridRaySystem2D` reaches
the finishing line with those exact parameters. -/
theorem embedRed2LRFC_nonvacuity :
    ∃ (F : Red2LRFC (Fin 3)) (p₁ : ℚ × ℚ),
      RaySafe 1 F (1 / 4, 1 / 8) ∧
      RevFlowchart.HaltsWith F (RedOp.applyScaled 1) (fun _ p => decide (p.1 < 1))
        (1 / 4, 1 / 8) p₁ ∧
      (embedRed2LRFC F 1).ReachesFinishWith (1 / 4) (1 / 8) p₁.1 p₁.2 ∧
      (embedRed2LRFC F 1).ReachesFinish (1 / 4) (1 / 8) := by
  have hmain : ∃ p₁ : ℚ × ℚ, RaySafe 1 sampleFlowchart (1 / 4, 1 / 8) ∧
      RevFlowchart.HaltsWith sampleFlowchart (RedOp.applyScaled 1) (fun _ p => decide (p.1 < 1))
        (1 / 4, 1 / 8) p₁ := by
    rcases hst : sampleFlowchart.startOutPort with ⟨v, o⟩
    have hinit : sampleFlowchart.initConfig (1 / 4, 1 / 8) =
        (sampleWireFun ⟨v, o⟩, (1 / 4, 1 / 8)) := by rw [RevFlowchart.initConfig_eq, hst]; rfl
    fin_cases v
    · have ⟨hs, nh, hnh⟩ := sample_eval_from_shift (1 / 4, 1 / 8) (by norm_num) (by norm_num)
      exact ⟨(1 / 4 + 1, 1 / 8), fun n c hn => hs n c (hinit ▸ hn),
        (RevFlowchart.haltsWith_iff ..).mpr ⟨nh, by rw [hinit]; exact hnh⟩⟩
    · have ⟨hs, nh, hnh⟩ := sample_eval_from_halt (1 / 4, 1 / 8) (by norm_num)
      exact ⟨(1 / 4, 1 / 8), fun n c hn => hs n c (hinit ▸ hn),
        (RevFlowchart.haltsWith_iff ..).mpr ⟨nh, by rw [hinit]; exact hnh⟩⟩
    · exact Empty.elim o
  rcases hmain with ⟨p₁, hsafe, hhalts⟩
  exact ⟨sampleFlowchart, p₁, hsafe, hhalts,
    (embedRed2LRFC_reachesFinishWith_iff sampleFlowchart 1 (1 / 4, 1 / 8) hsafe p₁).mpr hhalts,
    (embedRed2LRFC_reachesFinish_iff sampleFlowchart 1 (1 / 4, 1 / 8) hsafe).mpr ⟨p₁, hhalts⟩⟩

end

end Papers.arxiv_2606_24218
