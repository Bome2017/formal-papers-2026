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

public import Papers.arxiv_2603_09580.SkeletonUnfuse
public import Papers.arxiv_2603_09580.SkeletonDiagram

/-!
# Skeleton Plugging and Leaf-Fusion Clifford Equivalence

This module proves the Clifford-equivalence bridge from `leafContext` plugged onto
`bufferedGraphStateDiagram` to the fully fused graph-like `skeletonDiagram`, used in the forward
direction of Theorem 4.11 (`thm:zx-flow-iff-pauli-flow`) of Aleks Kissinger and John van de
Wetering, *"ZX-Flow: A Flexible Criterion for Deterministic Computation with ZX-Diagrams"*
(`arXiv:2603.09580`, Section 4.2):

- `plugData_skeletonDiagramWith_false`: direct `PlugData` identifying the unfused skeleton with
  `leafContext` plugged onto `bufferedGraphStateDiagram`.
- `PlugData.uliftFromZero`: lifts universe-`0` `PlugData` witnesses to any universe `u`.
- `skeletonDiagram_cliffordEquiv`: fuses all non-`Hbd` leaves via `ExtCliffordRule.sp` to obtain
  `CliffordEquiv` from the unfused skeleton to `skeletonDiagram`.

## References

- Aleks Kissinger and John van de Wetering, *ZX-Flow: A Flexible Criterion for Deterministic
  Computation with ZX-Diagrams*, arXiv:2603.09580 (2026), Section 4.2 (Theorem 4.11).
-/

public section

namespace Papers.arxiv_2603_09580

open InformationTheory.Coding Finset

universe u

namespace ZXDiagram

variable {n m : ℕ}

/-- Direct `PlugData` identifying the unfused skeleton `(skeletonDiagramWith ... false).ulift`
with `(leafContext n m k αs).ulift` plugged onto `(bufferedGraphStateDiagram ...).ulift`. -/
def plugData_skeletonDiagramWith_false (k : ℕ)
    (adj : Fin (n + (m + k)) → Fin (n + (m + k)) → Bool)
    (ph : Fin (n + (m + k)) → ℝ)
    (Hbd : Fin (n + (m + k)) → Bool)
    (αs : Fin k → ℝ) (c : ℂ) :
    PlugData
      (skeletonDiagramWith n m k adj ph Hbd αs c (fun _ ↦ false) (fun _ h ↦ nomatch h)).ulift.{0, u}
      (leafContext n m k αs).ulift.{0, u}
      (bufferedGraphStateDiagram n m k adj ph Hbd c).ulift.{0, u} :=
  let S0 := skeletonDiagramWith n m k adj ph Hbd αs c (fun _ ↦ false) (fun _ h ↦ nomatch h)
  let L := leafContext n m k αs
  let B := bufferedGraphStateDiagram n m k adj ph Hbd c
  let eNode : (L.ulift.{0, u}.Node ⊕ B.ulift.{0, u}.Node) ≃ S0.ulift.{0, u}.Node :=
    { toFun := fun z ↦
        match z with
        | .inl ⟨r⟩ => ⟨SkelNode.leaf ⟨r, rfl⟩⟩
        | .inr ⟨νB⟩ =>
          match νB with
          | .inl q => ⟨SkelNode.core q⟩
          | .inr (.inl e) => ⟨SkelNode.edge e⟩
          | .inr (.inr (.inl q)) => ⟨SkelNode.port q⟩
          | .inr (.inr (.inr qb)) => ⟨SkelNode.buf qb⟩
      invFun := fun ⟨νS⟩ ↦
        match νS with
        | .core q => .inr ⟨.inl q⟩
        | .edge e => .inr ⟨.inr (.inl e)⟩
        | .port q => .inr ⟨.inr (.inr (.inl q))⟩
        | .buf qb => .inr ⟨.inr (.inr (.inr qb))⟩
        | .leaf rf => .inl ⟨rf.1⟩
      left_inv := fun z ↦ by
        cases z with
        | inl r => rcases r with ⟨r⟩; rfl
        | inr νB =>
          rcases νB with ⟨νB⟩
          cases νB with
          | inl _ => rfl
          | inr ν' => cases ν' with | inl _ => rfl | inr ν'' => cases ν'' <;> rfl
      right_inv := fun ⟨νS⟩ ↦ by cases νS <;> rfl }
  let wPortMap (q : Fin (n + (m + k))) : SkelWire n m k adj Hbd (fun _ ↦ false) :=
    match finSumFinEquiv.symm q with
    | .inl i => .extIn i
    | .inr jk =>
      match finSumFinEquiv.symm jk with
      | .inl j => .extOut j
      | .inr r => .leaf ⟨r, rfl⟩
  have hwPortIn : ∀ i : Fin n, wPortMap (portIn n m k i) = .extIn i := fun i ↦ by
    simp [wPortMap]
  have hwPortOut : ∀ j : Fin m, wPortMap (portOut n m k j) = .extOut j := fun j ↦ by
    simp [wPortMap]
  have hwPortK : ∀ r : Fin k, wPortMap (portK n m k r) = .leaf ⟨r, rfl⟩ := fun r ↦ by
    simp [wPortMap]
  let wWireEquiv : B.Wire ≃ SkelWire n m k adj Hbd (fun _ ↦ false) :=
    { toFun := fun wB ↦
        match wB with
        | .inl q => wPortMap q
        | .inr (.inl (e, b)) => .edge e b
        | .inr (.inr (.inl q)) => .port q
        | .inr (.inr (.inr qb)) => .buf qb
      invFun := fun wS ↦
        match wS with
        | .extIn i => .inl (portIn n m k i)
        | .extOut j => .inl (portOut n m k j)
        | .edge e b => .inr (.inl (e, b))
        | .port q => .inr (.inr (.inl q))
        | .buf qb => .inr (.inr (.inr qb))
        | .leaf rf => .inl (portK n m k rf.1)
      left_inv := fun wB ↦ by
        cases wB with
        | inl q =>
          rcases fin_port_cases n m k q with ⟨i, rfl⟩ | ⟨j, rfl⟩ | ⟨r, rfl⟩
          · dsimp only; rw [hwPortIn]
          · dsimp only; rw [hwPortOut]
          · dsimp only; rw [hwPortK]
        | inr w' => cases w' with
          | inl eb => rcases eb with ⟨_, _⟩; rfl
          | inr w'' => cases w'' <;> rfl
      right_inv := fun wS ↦ by
        cases wS with
        | extIn i => exact hwPortIn i
        | extOut j => exact hwPortOut j
        | edge _ _ | port _ | buf _ => rfl
        | leaf rf => rcases rf with ⟨r, _⟩; exact hwPortK r }
  let wireC : L.ulift.{0, u}.Wire → S0.ulift.{0, u}.Wire := fun ⟨w⟩ ↦
    match w with
    | .inl i => ⟨SkelWire.extIn i⟩
    | .inr (.inl j) => ⟨SkelWire.extOut j⟩
    | .inr (.inr r) => ⟨SkelWire.leaf ⟨r, rfl⟩⟩
  let wireA : B.ulift.{0, u}.Wire → S0.ulift.{0, u}.Wire := fun ⟨w⟩ ↦ ⟨wWireEquiv w⟩
  { nodeEquiv := eNode
    nodeType_inl := fun ⟨_⟩ ↦ rfl
    nodeType_inr := fun ⟨νB⟩ ↦ by
      cases νB with
      | inl _ => rfl
      | inr ν' => cases ν' with | inl _ => rfl | inr ν'' => cases ν'' <;> rfl
    phase_inl := fun ⟨_⟩ ↦ rfl
    phase_inr := fun ⟨νB⟩ ↦ by
      cases νB with
      | inl q =>
        change (match portKIdx n m k q with
          | some _ => if false then ph q + αs _ else ph q
          | none => ph q) = ph q
        cases portKIdx n m k q <;> rfl
      | inr ν' => cases ν' with | inl _ => rfl | inr ν'' => cases ν'' <;> rfl
    wireC := wireC
    wireA := wireA
    match_in := fun i ↦ by
      change wireC ⟨L.outputs (Fin.natAdd m i)⟩ = wireA ⟨B.inputs i⟩
      rw [leafContext_outputs_in]
      change (⟨SkelWire.extIn i⟩ : S0.ulift.{0, u}.Wire) = ⟨wPortMap (portIn n m k i)⟩
      rw [hwPortIn]
    match_out := fun jk ↦ by
      cases hjk : finSumFinEquiv.symm jk with
      | inl j =>
        have hjEq : jk = Fin.castAdd k j := by
          rw [← finSumFinEquiv_apply_left, ← hjk, Equiv.apply_symm_apply]
        rw [hjEq]
        change wireC ⟨L.inputs (Fin.natAdd n (Fin.castAdd k j))⟩ =
          wireA ⟨B.outputs (Fin.castAdd k j)⟩
        rw [leafContext_inputs_out]
        have hB : B.outputs (Fin.castAdd k j) = .inl (portOut n m k j) :=
          congrArg Sum.inl (portOut_eq_inr_castAdd n m k j).symm
        rw [hB]
        change (⟨SkelWire.extOut j⟩ : S0.ulift.{0, u}.Wire) = ⟨wPortMap (portOut n m k j)⟩
        rw [hwPortOut]
      | inr r =>
        have hrEq : jk = Fin.natAdd m r := by
          rw [← finSumFinEquiv_apply_right, ← hjk, Equiv.apply_symm_apply]
        rw [hrEq]
        change wireC ⟨L.inputs (Fin.natAdd n (Fin.natAdd m r))⟩ = wireA ⟨B.outputs (Fin.natAdd m r)⟩
        rw [leafContext_inputs_leaf]
        have hB : B.outputs (Fin.natAdd m r) = .inl (portK n m k r) :=
          congrArg Sum.inl (portK_eq_inr_natAdd n m k r).symm
        rw [hB]
        change (⟨SkelWire.leaf ⟨r, rfl⟩⟩ : S0.ulift.{0, u}.Wire) = ⟨wPortMap (portK n m k r)⟩
        rw [hwPortK]
    ext_in := fun i ↦ by
      change wireC ⟨L.inputs (Fin.castAdd (m + k) i)⟩ = _
      rw [leafContext_inputs_in]; rfl
    ext_out := fun j ↦ by
      change wireC ⟨L.outputs (Fin.castAdd n j)⟩ = _
      rw [leafContext_outputs_out]; rfl
    wire_universal := fun {α} ↦ by
      refine ⟨?_, ?_⟩
      · intro f₁ f₂ hEq
        have hA : (fun w ↦ f₁ (wireA w)) = (fun w ↦ f₂ (wireA w)) := congrArg (fun x ↦ x.1.2) hEq
        funext ⟨wS⟩
        have h := congrFun hA ⟨wWireEquiv.symm wS⟩
        have hw : wWireEquiv (wWireEquiv.symm wS) = wS := wWireEquiv.apply_symm_apply wS
        change f₁ ⟨wWireEquiv (wWireEquiv.symm wS)⟩ = f₂ ⟨wWireEquiv (wWireEquiv.symm wS)⟩ at h
        rwa [hw] at h
      · rintro ⟨⟨fC, fA⟩, hIn, hOut⟩
        refine ⟨fun ⟨wS⟩ ↦ fA ⟨wWireEquiv.symm wS⟩, Subtype.ext (Prod.ext ?_ ?_)⟩
        · funext ⟨wL⟩
          cases wL with
          | inl i =>
            have h := hIn i
            change fC ⟨L.outputs (Fin.natAdd m i)⟩ = fA ⟨B.inputs i⟩ at h
            rw [leafContext_outputs_in] at h
            exact h.symm
          | inr s => cases s with
            | inl j =>
              have h := hOut (Fin.castAdd k j)
              change fC ⟨L.inputs (Fin.natAdd n (Fin.castAdd k j))⟩ =
                fA ⟨B.outputs (Fin.castAdd k j)⟩ at h
              rw [leafContext_inputs_out] at h
              have hB : B.outputs (Fin.castAdd k j) = .inl (portOut n m k j) :=
                congrArg Sum.inl (portOut_eq_inr_castAdd n m k j).symm
              rw [hB] at h; exact h.symm
            | inr r =>
              have h := hOut (Fin.natAdd m r)
              change fC ⟨L.inputs (Fin.natAdd n (Fin.natAdd m r))⟩ =
                fA ⟨B.outputs (Fin.natAdd m r)⟩ at h
              rw [leafContext_inputs_leaf] at h
              have hB : B.outputs (Fin.natAdd m r) = .inl (portK n m k r) :=
                congrArg Sum.inl (portK_eq_inr_natAdd n m k r).symm
              rw [hB] at h; exact h.symm
        · funext ⟨wB⟩; simp [wireA]
    adj_inl_bij := fun ⟨r⟩ ↦ by
      let νL : L.ulift.{0, u}.Node := ⟨r⟩
      let wL : L.ulift.{0, u}.Wire := ⟨.inr (.inr r)⟩
      let wS : S0.ulift.{0, u}.Wire := ⟨SkelWire.leaf ⟨r, rfl⟩⟩
      have hLset : L.ulift.{0, u}.adjWires νL = {wL} := by
        ext w; refine (L.ulift.{0, u}.mem_adjWires_iff _ _).trans ?_; rw [Finset.mem_singleton]
        rcases w with ⟨w⟩
        change (w = .inr (.inr r)) ↔ (⟨w⟩ : L.ulift.{0, u}.Wire) = ⟨.inr (.inr r)⟩
        exact ⟨fun h ↦ congrArg ULift.up h, fun h ↦ congrArg ULift.down h⟩
      have hSset : S0.ulift.{0, u}.adjWires (eNode (.inl νL)) = {wS} := by
        ext w; refine (S0.ulift.{0, u}.mem_adjWires_iff _ _).trans ?_; rw [Finset.mem_singleton]
        rcases w with ⟨w⟩
        change S0.adj (SkelNode.leaf ⟨r, rfl⟩) w ↔
          (⟨w⟩ : S0.ulift.{0, u}.Wire) = ⟨SkelWire.leaf ⟨r, rfl⟩⟩
        cases w with
        | leaf rf =>
          exact ⟨fun h ↦ congrArg ULift.up (congrArg SkelWire.leaf h),
            fun h ↦ SkelWire.leaf.inj (congrArg ULift.down h)⟩
        | extIn _ | extOut _ | edge _ _ | port _ | buf _ =>
          exact ⟨False.elim, fun h ↦ by cases congrArg ULift.down h⟩
      rw [hLset, hSset, Finset.coe_singleton, Finset.coe_singleton]
      exact ⟨fun w hw ↦ by rcases hw with rfl; exact Set.mem_singleton _,
        Set.injOn_singleton _ _, fun w hw ↦ by rcases hw with rfl; exact ⟨wL, rfl, rfl⟩⟩
    adj_inr_bij := fun ⟨νB⟩ ↦ by
      have hinj : Function.Injective wireA := fun ⟨w₁⟩ ⟨w₂⟩ h ↦
        congrArg ULift.up (wWireEquiv.injective (congrArg ULift.down h))
      have hiff : ∀ wB : B.Wire, B.adj νB wB ↔ S0.adj (eNode (.inr ⟨νB⟩)).down (wWireEquiv wB) := by
        intro wB
        cases νB with
        | inl q =>
          cases wB with
          | inl q' =>
            rcases fin_port_cases n m k q' with ⟨i, rfl⟩ | ⟨j, rfl⟩ | ⟨r, rfl⟩
            · have hw : wWireEquiv (.inl (portIn n m k i)) = SkelWire.extIn i := hwPortIn i
              rw [hw]
              exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1.symm, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1.symm, h2⟩⟩
            · have hw : wWireEquiv (.inl (portOut n m k j)) = SkelWire.extOut j := hwPortOut j
              rw [hw]
              exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1.symm, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1.symm, h2⟩⟩
            · have hw : wWireEquiv (.inl (portK n m k r)) = SkelWire.leaf ⟨r, rfl⟩ := hwPortK r
              rw [hw]
              exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1.symm, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1.symm, h2⟩⟩
          | inr w' => cases w' with
            | inl eb => rcases eb with ⟨_, b⟩; cases b <;> rfl
            | inr w'' => cases w'' <;> rfl
        | inr ν' => cases ν' with
          | inl e =>
            cases wB with
            | inl q' =>
              rcases fin_port_cases n m k q' with ⟨i, rfl⟩ | ⟨j, rfl⟩ | ⟨r, rfl⟩
              · have hw : wWireEquiv (.inl (portIn n m k i)) = SkelWire.extIn i := hwPortIn i
                rw [hw]; rfl
              · have hw : wWireEquiv (.inl (portOut n m k j)) = SkelWire.extOut j := hwPortOut j
                rw [hw]; rfl
              · have hw : wWireEquiv (.inl (portK n m k r)) = SkelWire.leaf ⟨r, rfl⟩ := hwPortK r
                rw [hw]; rfl
            | inr w' => cases w' with
              | inl eb => rcases eb with ⟨_, _⟩; rfl
              | inr w'' => cases w'' <;> rfl
          | inr ν'' => cases ν'' with
            | inl q =>
              cases wB with
              | inl q' =>
                rcases fin_port_cases n m k q' with ⟨i, rfl⟩ | ⟨j, rfl⟩ | ⟨r, rfl⟩
                · have hw : wWireEquiv (.inl (portIn n m k i)) = SkelWire.extIn i := hwPortIn i
                  rw [hw]
                  refine ⟨fun ⟨hEq, hf⟩ ↦ ?_, False.elim⟩
                  rw [← hEq, hasBufPort_portIn, hEq, q.2] at hf; cases hf
                · have hw : wWireEquiv (.inl (portOut n m k j)) = SkelWire.extOut j := hwPortOut j
                  rw [hw]
                  refine ⟨fun ⟨hEq, hf⟩ ↦ ?_, False.elim⟩
                  rw [← hEq, hasBufPort_portOut, hEq, q.2] at hf; cases hf
                · have hw : wWireEquiv (.inl (portK n m k r)) = SkelWire.leaf ⟨r, rfl⟩ := hwPortK r
                  rw [hw]
                  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, by rw [← h, hasBufPort_portK]⟩⟩
              | inr w' => cases w' with
                | inl eb => rcases eb with ⟨_, _⟩; rfl
                | inr w'' => cases w'' <;> rfl
            | inr qb =>
              cases wB with
              | inl q' =>
                rcases fin_port_cases n m k q' with ⟨i, rfl⟩ | ⟨j, rfl⟩ | ⟨r, rfl⟩
                · have hw : wWireEquiv (.inl (portIn n m k i)) = SkelWire.extIn i := hwPortIn i
                  rw [hw]; rfl
                · have hw : wWireEquiv (.inl (portOut n m k j)) = SkelWire.extOut j := hwPortOut j
                  rw [hw]; rfl
                · have hw : wWireEquiv (.inl (portK n m k r)) = SkelWire.leaf ⟨r, rfl⟩ := hwPortK r
                  rw [hw]
                  refine ⟨fun hEq ↦ ?_, False.elim⟩
                  have := qb.2; rw [← hEq, hasBufPort_portK] at this; cases this
              | inr w' => cases w' with
                | inl eb => rcases eb with ⟨_, _⟩; rfl
                | inr w'' => cases w'' <;> rfl
      refine ⟨fun ⟨wB⟩ hw ↦ ?_, hinj.injOn, fun ⟨wS⟩ hw ↦ ?_⟩
      · exact Finset.mem_coe.mpr ((S0.ulift.{0, u}.mem_adjWires_iff _ _).mpr
          ((hiff wB).mp ((B.ulift.{0, u}.mem_adjWires_iff _ _).mp (Finset.mem_coe.mp hw))))
      · have hwEq : wWireEquiv (wWireEquiv.symm wS) = wS := wWireEquiv.apply_symm_apply wS
        refine ⟨⟨wWireEquiv.symm wS⟩, Finset.mem_coe.mpr ((B.ulift.{0, u}.mem_adjWires_iff _ _).mpr
          ((hiff (wWireEquiv.symm wS)).mpr ?_)), congrArg ULift.up hwEq⟩
        have hSadj : S0.adj (eNode (.inr ⟨νB⟩)).down wS :=
          (S0.ulift.{0, u}.mem_adjWires_iff _ _).mp (Finset.mem_coe.mp hw)
        exact hwEq.symm ▸ hSadj
    scalar_eq := (one_mul c).symm }

/-- Lift a universe-`0` `PlugData D C (A.ulift.{0, 0})` to universe `u`. -/
def PlugData.uliftFromZero {p q : ℕ}
    {D : ZXDiagram.{0} n m} {C : ZXDiagram.{0} (n + q) (m + p)} {A : ZXDiagram.{0} p q}
    (P : PlugData.{0} D C (A.ulift.{0, 0})) :
    PlugData.{u} D.ulift.{0, u} C.ulift.{0, u} A.ulift.{0, u} where
  nodeEquiv :=
    { toFun := fun z ↦
        match z with
        | .inl ⟨νC⟩ => ⟨P.nodeEquiv (.inl νC)⟩
        | .inr ⟨νA⟩ => ⟨P.nodeEquiv (.inr ⟨νA⟩)⟩
      invFun := fun ⟨νD⟩ ↦
        match P.nodeEquiv.symm νD with
        | .inl νC => .inl ⟨νC⟩
        | .inr ⟨νA⟩ => .inr ⟨νA⟩
      left_inv := fun z ↦ by
        cases z with
        | inl νC => rcases νC with ⟨νC⟩; simp
        | inr νA => rcases νA with ⟨νA⟩; simp
      right_inv := fun ⟨νD⟩ ↦ by
        dsimp only
        cases h : P.nodeEquiv.symm νD with
        | inl νC =>
          have := P.nodeEquiv.apply_symm_apply νD; rw [h] at this; exact congrArg ULift.up this
        | inr νA =>
          rcases νA with ⟨νA⟩
          have := P.nodeEquiv.apply_symm_apply νD; rw [h] at this; exact congrArg ULift.up this }
  nodeType_inl := fun ⟨νC⟩ ↦ P.nodeType_inl νC
  nodeType_inr := fun ⟨νA⟩ ↦ P.nodeType_inr ⟨νA⟩
  phase_inl := fun ⟨νC⟩ ↦ P.phase_inl νC
  phase_inr := fun ⟨νA⟩ ↦ P.phase_inr ⟨νA⟩
  wireC := fun ⟨w⟩ ↦ ⟨P.wireC w⟩
  wireA := fun ⟨w⟩ ↦ ⟨P.wireA ⟨w⟩⟩
  match_in := fun i ↦ congrArg ULift.up (P.match_in i)
  match_out := fun j ↦ congrArg ULift.up (P.match_out j)
  ext_in := fun i ↦ congrArg ULift.up (P.ext_in i)
  ext_out := fun j ↦ congrArg ULift.up (P.ext_out j)
  wire_universal := fun {α} ↦ by
    refine ⟨?_, ?_⟩
    · intro f₁ f₂ hEq
      have hC : (fun w ↦ f₁ ⟨P.wireC w⟩) = (fun w ↦ f₂ ⟨P.wireC w⟩) := funext fun w ↦
        congrFun (congrArg (fun x ↦ x.1.1) hEq) ⟨w⟩
      have hA : (fun w ↦ f₁ ⟨P.wireA w⟩) = (fun w ↦ f₂ ⟨P.wireA w⟩) := funext fun ⟨w⟩ ↦
        congrFun (congrArg (fun x ↦ x.1.2) hEq) ⟨w⟩
      have h0 : (fun w : D.Wire ↦ f₁ ⟨w⟩) = (fun w : D.Wire ↦ f₂ ⟨w⟩) :=
        P.wire_universal.1 (Subtype.ext (Prod.ext hC hA))
      funext ⟨w⟩; exact congrFun h0 w
    · rintro ⟨⟨fC, fA⟩, hIn, hOut⟩
      obtain ⟨g, hg⟩ := P.wire_universal.2
        ⟨(fun w ↦ fC ⟨w⟩, fun ⟨w⟩ ↦ fA ⟨w⟩), ⟨fun i ↦ hIn i, fun j ↦ hOut j⟩⟩
      refine ⟨fun ⟨w⟩ ↦ g w, Subtype.ext (Prod.ext ?_ ?_)⟩
      · funext ⟨w⟩; exact congrFun (congrArg (fun x ↦ x.1.1) hg) w
      · funext ⟨w⟩; exact congrFun (congrArg (fun x ↦ x.1.2) hg) ⟨w⟩
  adj_inl_bij := fun ⟨νC⟩ ↦ by
    have hb := P.adj_inl_bij νC
    refine ⟨fun ⟨w⟩ hw ↦ ?_, fun ⟨w₁⟩ hw₁ ⟨w₂⟩ hw₂ hEq ↦ ?_, fun ⟨wD⟩ hw ↦ ?_⟩
    · have hm := hb.1 (Finset.mem_coe.mpr ((C.mem_adjWires_iff _ _).mpr
        ((C.ulift.{0, u}.mem_adjWires_iff _ _).mp (Finset.mem_coe.mp hw))))
      exact Finset.mem_coe.mpr ((D.ulift.{0, u}.mem_adjWires_iff _ _).mpr
        ((D.mem_adjWires_iff _ _).mp (Finset.mem_coe.mp hm)))
    · exact congrArg ULift.up (hb.2.1
        (Finset.mem_coe.mpr ((C.mem_adjWires_iff _ _).mpr
          ((C.ulift.{0, u}.mem_adjWires_iff _ _).mp (Finset.mem_coe.mp hw₁))))
        (Finset.mem_coe.mpr ((C.mem_adjWires_iff _ _).mpr
          ((C.ulift.{0, u}.mem_adjWires_iff _ _).mp (Finset.mem_coe.mp hw₂))))
        (congrArg ULift.down hEq))
    · obtain ⟨wC, hwC, hEq⟩ := hb.2.2 (Finset.mem_coe.mpr ((D.mem_adjWires_iff _ _).mpr
        ((D.ulift.{0, u}.mem_adjWires_iff _ _).mp (Finset.mem_coe.mp hw))))
      exact ⟨⟨wC⟩, Finset.mem_coe.mpr ((C.ulift.{0, u}.mem_adjWires_iff _ _).mpr
        ((C.mem_adjWires_iff _ _).mp (Finset.mem_coe.mp hwC))), congrArg ULift.up hEq⟩
  adj_inr_bij := fun ⟨νA⟩ ↦ by
    have hb := P.adj_inr_bij ⟨νA⟩
    refine ⟨fun ⟨w⟩ hw ↦ ?_, fun ⟨w₁⟩ hw₁ ⟨w₂⟩ hw₂ hEq ↦ ?_, fun ⟨wD⟩ hw ↦ ?_⟩
    · have hm := hb.1 (Finset.mem_coe.mpr (((A.ulift.{0, 0}).mem_adjWires_iff _ _).mpr
        ((A.ulift.{0, u}.mem_adjWires_iff _ _).mp (Finset.mem_coe.mp hw))))
      exact Finset.mem_coe.mpr ((D.ulift.{0, u}.mem_adjWires_iff _ _).mpr
        ((D.mem_adjWires_iff _ _).mp (Finset.mem_coe.mp hm)))
    · have h := hb.2.1
        (Finset.mem_coe.mpr (((A.ulift.{0, 0}).mem_adjWires_iff _ _).mpr
          ((A.ulift.{0, u}.mem_adjWires_iff _ _).mp (Finset.mem_coe.mp hw₁))))
        (Finset.mem_coe.mpr (((A.ulift.{0, 0}).mem_adjWires_iff _ _).mpr
          ((A.ulift.{0, u}.mem_adjWires_iff _ _).mp (Finset.mem_coe.mp hw₂))))
        (congrArg ULift.down hEq)
      exact congrArg ULift.up (congrArg ULift.down h)
    · obtain ⟨⟨wA⟩, hwA, hEq⟩ := hb.2.2 (Finset.mem_coe.mpr ((D.mem_adjWires_iff _ _).mpr
        ((D.ulift.{0, u}.mem_adjWires_iff _ _).mp (Finset.mem_coe.mp hw))))
      exact ⟨⟨wA⟩, Finset.mem_coe.mpr ((A.ulift.{0, u}.mem_adjWires_iff _ _).mpr
        (((A.ulift.{0, 0}).mem_adjWires_iff _ _).mp (Finset.mem_coe.mp hwA))),
        congrArg ULift.up hEq⟩
  scalar_eq := P.scalar_eq

/-- Single leaf-fusion step: if `Hbd (portK r₀) = false` and `fused r₀ = false`, fusing leaf `r₀`
into its adjacent Clifford core `Z`-spider `portK r₀` is one `ExtCliffordRule.sp` step. -/
private theorem skeletonDiagramWith_fuse_step (k : ℕ)
    (adj : Fin (n + (m + k)) → Fin (n + (m + k)) → Bool)
    (ph : Fin (n + (m + k)) → ℝ)
    (Hbd : Fin (n + (m + k)) → Bool)
    (αs : Fin k → ℝ) (c : ℂ)
    (hph_cl : ∀ q, IsCliffordPhase (ph q))
    (fused : Fin k → Bool)
    (hfused : ∀ r : Fin k, fused r = true → Hbd (portK n m k r) = false)
    (r₀ : Fin k) (hH0 : Hbd (portK n m k r₀) = false) (hf0 : fused r₀ = false) :
    let fused' : Fin k → Bool := Function.update fused r₀ true
    let hfused' : ∀ r : Fin k, fused' r = true → Hbd (portK n m k r) = false := fun r hr ↦ by
      by_cases hEq : r = r₀
      · exact hEq ▸ hH0
      · dsimp only [fused'] at hr; rw [Function.update_of_ne hEq] at hr; exact hfused r hr
    ExtCliffordRule
      (skeletonDiagramWith n m k adj ph Hbd αs c fused hfused)
      (skeletonDiagramWith n m k adj ph Hbd αs c fused' hfused') := by
  classical
  intro fused' hfused'
  let S1 := skeletonDiagramWith n m k adj ph Hbd αs c fused hfused
  let S2 := skeletonDiagramWith n m k adj ph Hbd αs c fused' hfused'
  let q₀ : Fin (n + (m + k)) := portK n m k r₀
  let νCore1 : S1.Node := SkelNode.core q₀
  let νLeaf1 : S1.Node := SkelNode.leaf ⟨r₀, hf0⟩
  let w₀ : S1.Wire := SkelWire.leaf ⟨r₀, hf0⟩
  let νCore2 : S2.Node := SkelNode.core q₀
  have hCore_ne_Leaf : νCore1 ≠ νLeaf1 := fun h ↦ nomatch h
  have hw₀_adj_core : S1.adj νCore1 w₀ := ⟨rfl, hH0⟩
  have hw₀_adj_leaf : S1.adj νLeaf1 w₀ := rfl
  have hLeaf_adj : S1.adjWires νLeaf1 = {w₀} :=
    skeletonDiagramWith_adjWires_leaf adj ph Hbd αs c fused hfused ⟨r₀, hf0⟩
  let E : Finset S1.Wire := (S1.adjWires νCore1).erase w₀
  have hE_is_edge : ∀ w ∈ E, ∃ e b, w = SkelWire.edge e b := by
    intro w hw
    obtain ⟨hne, hadj⟩ := Finset.mem_erase.mp hw
    have hadj' := (S1.mem_adjWires_iff νCore1 w).mp hadj
    cases w with
    | extIn i => exact ((portIn_ne_portK n m k i r₀) hadj'.1.symm).elim
    | extOut j => exact ((portOut_ne_portK n m k j r₀) hadj'.1.symm).elim
    | edge e b => exact ⟨e, b, rfl⟩
    | port q' =>
      have hT := q'.2; rw [hadj'] at hT; rw [hT] at hH0; cases hH0
    | buf _ => exact hadj'.elim
    | leaf rf =>
      have hrEq : rf.1 = r₀ := (portK_injective n m k) hadj'.1.symm
      have hrfEq : rf = ⟨r₀, hf0⟩ := Subtype.ext hrEq
      exact (hne (by subst hrfEq; rfl)).elim
  have hE_not_in : ∀ w ∈ E, w ∉ Set.range S1.inputs := by
    intro w hw ⟨i, hi⟩; obtain ⟨e, b, rfl⟩ := hE_is_edge w hw; nomatch hi
  have hE_not_out : ∀ w ∈ E, w ∉ Set.range S1.outputs := by
    intro w hw ⟨j, hj⟩; obtain ⟨e, b, rfl⟩ := hE_is_edge w hw; nomatch hj
  have hE_ne_w0 : ∀ w ∈ E, w ≠ w₀ := fun _ hw ↦ (Finset.mem_erase.mp hw).1
  have hw0_not_in : w₀ ∉ Set.range S1.inputs := by rintro ⟨_, h⟩; nomatch h
  have hw0_not_out : w₀ ∉ Set.range S1.outputs := by rintro ⟨_, h⟩; nomatch h
  let p := E.card
  let eE : Fin p ≃ {w : S1.Wire // w ∈ E} := (Fintype.equivFinOfCardEq (Fintype.card_coe E)).symm
  let fInC : Fin (n + 0) → {w : S1.Wire // w ≠ w₀} := fun s ↦
    ⟨S1.inputs (Fin.cast (Nat.add_zero n) s), fun h ↦ hw0_not_in ⟨Fin.cast (Nat.add_zero n) s, h⟩⟩
  have hfInC_inj : Function.Injective fInC := fun s₁ s₂ h ↦
    Fin.cast_injective _ (S1.inputs.injective (congrArg Subtype.val h))
  let fOutC : Fin (m + p) → {w : S1.Wire // w ≠ w₀} := fun s ↦
    (finSumFinEquiv.symm s).elim
      (fun j ↦ ⟨S1.outputs j, fun h ↦ hw0_not_out ⟨j, h⟩⟩)
      (fun t ↦ ⟨(eE t).1, hE_ne_w0 _ (eE t).2⟩)
  have hfOutC_inj : Function.Injective fOutC := fun s₁ s₂ h ↦ by
    dsimp only [fOutC] at h
    apply finSumFinEquiv.symm.injective
    cases h1 : finSumFinEquiv.symm s₁ with
    | inl j₁ =>
      cases h2 : finSumFinEquiv.symm s₂ with
      | inl j₂ =>
        rw [h1, h2] at h; exact congrArg Sum.inl (S1.outputs.injective (congrArg Subtype.val h))
      | inr t₂ =>
        rw [h1, h2] at h; exact (hE_not_out _ (eE t₂).2 ⟨j₁, congrArg Subtype.val h⟩).elim
    | inr t₁ =>
      cases h2 : finSumFinEquiv.symm s₂ with
      | inl j₂ =>
        rw [h1, h2] at h; exact (hE_not_out _ (eE t₁).2 ⟨j₂, (congrArg Subtype.val h).symm⟩).elim
      | inr t₂ =>
        rw [h1, h2] at h; dsimp only [Sum.elim] at h
        have hval : (eE t₁).1 = (eE t₂).1 := congrArg (fun x : {w : S1.Wire // w ≠ w₀} ↦ x.1) h
        exact congrArg Sum.inr (eE.injective (Subtype.ext hval))
  have hH_not_adj_w0 : ∀ ν : S1.Node, S1.nodeType ν = .H → ¬ S1.adj ν w₀ := by
    intro ν hH hadj
    cases ν with
    | core _ | buf _ | leaf _ => nomatch hH
    | edge _ => exact hadj
    | port q' =>
      have hT := q'.2; rw [← hadj] at hT; rw [hT] at hH0; cases hH0
  let C : ZXDiagram.{0} (n + 0) (m + p) :=
    { Node := {ν : S1.Node // ν ≠ νCore1 ∧ ν ≠ νLeaf1}
      Wire := {w : S1.Wire // w ≠ w₀}
      adj := fun ν w ↦ S1.adj ν.1 w.1
      decAdj := fun ν w ↦ S1.decAdj ν.1 w.1
      nodeType := fun ν ↦ S1.nodeType ν.1
      phase := fun ν ↦ S1.phase ν.1
      inputs := ⟨fInC, hfInC_inj⟩
      outputs := ⟨fOutC, hfOutC_inj⟩
      scalar := c
      phase_H := fun ν h ↦ S1.phase_H ν.1 h
      card_adj_H := fun ν h ↦ by
        have hS := S1.card_adj_H ν.1 h
        have hbij : (Finset.univ.filter fun w : {w : S1.Wire // w ≠ w₀} ↦ S1.adj ν.1 w.1).card =
            (Finset.univ.filter fun w : S1.Wire ↦ S1.adj ν.1 w).card :=
          Finset.card_bij (fun w _ ↦ w.1)
            (fun w hw ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hw).2⟩)
            (fun _ _ _ _ hEq ↦ Subtype.ext hEq)
            (fun w hw ↦ ⟨⟨w, fun hEq ↦ hH_not_adj_w0 ν.1 h (hEq ▸ (Finset.mem_filter.mp hw).2)⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hw).2⟩, rfl⟩)
        rw [hbij]; exact hS
      wire_endpoints := fun w ↦ by
        have hIn_iff :
            (w ∈ Set.range (⟨fInC, hfInC_inj⟩ : Fin (n + 0) ↪ {w : S1.Wire // w ≠ w₀})) ↔
              w.1 ∈ Set.range S1.inputs := by
          constructor
          · rintro ⟨s, hs⟩; exact ⟨Fin.cast (Nat.add_zero n) s, congrArg Subtype.val hs⟩
          · rintro ⟨i, hi⟩
            exact ⟨Fin.cast (Nat.add_zero n).symm i, Subtype.ext (by simpa [fInC] using hi)⟩
        by_cases hwE : w.1 ∈ E
        · obtain ⟨e, b, heb⟩ := hE_is_edge w.1 hwE
          have hnotI : w.1 ∉ Set.range S1.inputs := hE_not_in w.1 hwE
          have hO :
              w ∈ Set.range (⟨fOutC, hfOutC_inj⟩ : Fin (m + p) ↪ {w : S1.Wire // w ≠ w₀}) := by
            refine ⟨finSumFinEquiv (.inr (eE.symm ⟨w.1, hwE⟩)), Subtype.ext ?_⟩
            simp [fOutC]
          have hcard1 : (Finset.univ.filter fun ν : {ν : S1.Node // ν ≠ νCore1 ∧ ν ≠ νLeaf1} ↦
              S1.adj ν.1 w.1).card = 1 := by
            refine Finset.card_eq_one.mpr
              ⟨⟨SkelNode.edge e,
                ⟨(fun h ↦ nomatch (h : SkelNode.edge e = SkelNode.core q₀)),
                  (fun h ↦ nomatch (h : SkelNode.edge e = SkelNode.leaf ⟨r₀, hf0⟩))⟩⟩, ?_⟩
            ext ν
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
            rw [heb]
            have hadj_core : S1.adj νCore1 (SkelWire.edge e b) :=
              (S1.mem_adjWires_iff νCore1 _).mp (heb ▸ (Finset.mem_erase.mp hwE).2)
            constructor
            · intro hadj
              cases hν : ν.1 with
              | core q =>
                rw [hν] at hadj
                cases b <;> exact (ν.2.1 (by rw [hν, hadj.symm.trans hadj_core])).elim
              | edge e' =>
                rw [hν] at hadj; exact Subtype.ext (by rw [hν, (hadj : e = e')])
              | port _ | buf _ | leaf _ => rw [hν] at hadj; exact hadj.elim
            · rintro rfl; rfl
          simp only [hIn_iff, hnotI, hO, hcard1, ↓reduceIte]
        · have hnotC : ¬ S1.adj νCore1 w.1 := fun hadj ↦
            hwE (Finset.mem_erase.mpr ⟨w.2, (S1.mem_adjWires_iff νCore1 w.1).mpr hadj⟩)
          have hnotL : ¬ S1.adj νLeaf1 w.1 := fun hadj ↦ by
            have hm : w.1 ∈ S1.adjWires νLeaf1 := (S1.mem_adjWires_iff _ _).mpr hadj
            rw [hLeaf_adj, Finset.mem_singleton] at hm; exact w.2 hm
          have hcardEq : (Finset.univ.filter fun ν : {ν : S1.Node // ν ≠ νCore1 ∧ ν ≠ νLeaf1} ↦
              S1.adj ν.1 w.1).card = (Finset.univ.filter fun ν : S1.Node ↦ S1.adj ν w.1).card :=
            Finset.card_bij (fun ν _ ↦ ν.1)
              (fun ν hν ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hν).2⟩)
              (fun _ _ _ _ hEq ↦ Subtype.ext hEq)
              (fun ν hν ↦ ⟨⟨ν, fun h ↦ hnotC (h ▸ (Finset.mem_filter.mp hν).2),
                fun h ↦ hnotL (h ▸ (Finset.mem_filter.mp hν).2)⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hν).2⟩, rfl⟩)
          have hOut_iff :
              (w ∈ Set.range (⟨fOutC, hfOutC_inj⟩ : Fin (m + p) ↪ {w : S1.Wire // w ≠ w₀})) ↔
                w.1 ∈ Set.range S1.outputs := by
            constructor
            · rintro ⟨s, hs⟩
              cases hs' : finSumFinEquiv.symm s with
              | inl j =>
                refine ⟨j, ?_⟩
                have := congrArg Subtype.val hs; simpa [fOutC, hs'] using this
              | inr t =>
                have hEq : (eE t).1 = w.1 := by
                  have := congrArg Subtype.val hs; simpa [fOutC, hs'] using this
                exact (hwE (hEq ▸ (eE t).2)).elim
            · rintro ⟨j, hj⟩
              exact ⟨finSumFinEquiv (.inl j), Subtype.ext (by simpa [fOutC] using hj)⟩
          simp only [hcardEq, hIn_iff, hOut_iff]; exact S1.wire_endpoints w.1 }
  let A := (spiderPairDiagram .Z p 0 0 0 1 (ph q₀) (αs r₀)).ulift.{0, 0}
  let B := (spiderDiagram .Z (p + 0) (0 + 0) (ph q₀ + αs r₀)).ulift.{0, 0}
  let mapNodeC (ν : C.Node) : S2.Node :=
    match hν : ν.1 with
    | .core q => .core q
    | .edge e => .edge e
    | .port q => .port q
    | .buf qb => .buf qb
    | .leaf rf =>
      have hne : rf.1 ≠ r₀ := fun hEq ↦ ν.2.2 (hν.trans (congrArg SkelNode.leaf (Subtype.ext hEq)))
      .leaf ⟨rf.1, by dsimp only [fused']; rw [Function.update_of_ne hne]; exact rf.2⟩
  let eW : C.Wire ≃ S2.Wire :=
    { toFun := fun w ↦
        match hw' : w.1 with
        | .extIn i => .extIn i
        | .extOut j => .extOut j
        | .edge e b => .edge e b
        | .port q => .port q
        | .buf qb => .buf qb
        | .leaf rf =>
          have hne : rf.1 ≠ r₀ := fun hEq ↦
            w.2 (hw'.trans (congrArg SkelWire.leaf
              (Subtype.ext (a2 := (⟨r₀, hf0⟩ : {r : Fin k // fused r = false})) hEq)))
          .leaf ⟨rf.1, by dsimp only [fused']; rw [Function.update_of_ne hne]; exact rf.2⟩
      invFun := fun w ↦
        match w with
        | .extIn i => ⟨.extIn i, fun h ↦ nomatch h⟩
        | .extOut j => ⟨.extOut j, fun h ↦ nomatch h⟩
        | .edge e b => ⟨.edge e b, fun h ↦ nomatch h⟩
        | .port q => ⟨.port q, fun h ↦ nomatch h⟩
        | .buf qb => ⟨.buf qb, fun h ↦ nomatch h⟩
        | .leaf rf =>
          have hne : rf.1 ≠ r₀ := fun hEq ↦ by
            have h := rf.2; dsimp only [fused'] at h; rw [hEq, Function.update_self] at h; cases h
          have hf1 : fused rf.1 = false := by
            have h := rf.2; dsimp only [fused'] at h; rw [Function.update_of_ne hne] at h; exact h
          ⟨.leaf ⟨rf.1, hf1⟩, fun h ↦ hne (Subtype.ext_iff.mp (SkelWire.leaf.inj h))⟩
      left_inv := fun w ↦ by rcases w with ⟨w, hw⟩; exact Subtype.ext (by cases w <;> rfl)
      right_inv := fun w ↦ by cases w <;> rfl }
  have heW_adj : ∀ (ν : C.Node) (w : C.Wire), C.adj ν w ↔ S2.adj (mapNodeC ν) (eW w) := by
    intro ν w
    rcases ν with ⟨ν, hneC, hneL⟩
    rcases w with ⟨w, hw⟩
    cases ν <;> cases w <;> first
      | rfl
      | (rename_i b; cases b <;> rfl)
      | (rename_i rf₁ rf₂
         change rf₂ = rf₁ ↔ (⟨rf₂.1, _⟩ : {r : Fin k // fused' r = false}) = ⟨rf₁.1, _⟩
         simp [Subtype.ext_iff])
  let P₁ : PlugData.{0} S1 C A :=
    { nodeEquiv :=
        { toFun := Sum.elim (fun ν : C.Node ↦ ν.1) (fun b : A.Node ↦ Bool.rec νCore1 νLeaf1 b.down)
          invFun := fun ν ↦
            if h1 : ν = νCore1 then .inr ⟨false⟩
            else if h2 : ν = νLeaf1 then .inr ⟨true⟩
            else .inl ⟨ν, h1, h2⟩
          left_inv := fun z ↦ by
            cases z with
            | inl ν => simp [ν.2.1, ν.2.2]
            | inr b => rcases b with ⟨b⟩; cases b <;> dsimp only [Sum.elim] <;>
                simp [hCore_ne_Leaf.symm]
          right_inv := fun ν ↦ by
            by_cases h1 : ν = νCore1
            · simp only [h1, ↓reduceDIte]; rfl
            · by_cases h2 : ν = νLeaf1
              · subst h2; simp only [hCore_ne_Leaf.symm, ↓reduceDIte]; rfl
              · simp only [h1, h2, ↓reduceDIte, Sum.elim_inl] }
      nodeType_inl := fun _ ↦ rfl
      nodeType_inr := fun ⟨b⟩ ↦ by cases b <;> rfl
      phase_inl := fun _ ↦ rfl
      phase_inr := fun ⟨b⟩ ↦ by
        cases b with
        | false =>
          change (match portKIdx n m k (portK n m k r₀) with
            | some r => if fused r then ph q₀ + αs r else ph q₀
            | none => ph q₀) = ph q₀
          simp [hf0]
        | true => rfl
      wireC := Subtype.val
      wireA := fun w ↦
        match w.down with
        | .inl (.inl t) => (eE t).1
        | .inl (.inr x) => x.elim0
        | .inr (.inl (.inl x)) => x.elim0
        | .inr (.inl (.inr x)) => x.elim0
        | .inr (.inr _) => w₀
      match_in := fun t ↦ by
        change (fOutC (Fin.natAdd m t)).1 = _
        have h1 : finSumFinEquiv.symm (Fin.natAdd m t) = .inr t := by
          rw [← finSumFinEquiv_apply_right, Equiv.symm_apply_apply]
        have h2 : (finSumFinEquiv (m := p) (n := 0)).symm t = .inl t :=
          finSumFinEquiv.symm_apply_eq.mpr (Fin.ext (by rw [finSumFinEquiv_apply_left]; rfl))
        have hA_in : (A.inputs t).down = .inl (.inl t) := by
          change Sum.inl ((finSumFinEquiv (m := p) (n := 0)).symm t) = _
          rw [h2]
        rw [hA_in]
        simp [fOutC, h1]
      match_out := fun j ↦ j.elim0
      ext_in := fun i ↦ by
        change (fInC (Fin.castAdd 0 i)).1 = S1.inputs i; simp [fInC]
      ext_out := fun j ↦ by
        change (fOutC (Fin.castAdd p j)).1 = S1.outputs j
        have h1 : finSumFinEquiv.symm (Fin.castAdd p j) = .inl j := by
          rw [← finSumFinEquiv_apply_left, Equiv.symm_apply_apply]
        simp [fOutC, h1]
      wire_universal := fun {α} ↦ by
        refine ⟨?_, ?_⟩
        · intro f₁ f₂ hEq
          have hC := congrArg (fun x ↦ x.1.1) hEq
          have hA := congrArg (fun x ↦ x.1.2) hEq
          funext w
          by_cases hw : w = w₀
          · subst hw; exact congrFun hA ⟨.inr (.inr 0)⟩
          · exact congrFun hC ⟨w, hw⟩
        · rintro ⟨⟨fC, fA⟩, hIn, _⟩
          refine ⟨fun w ↦ if hw : w = w₀ then fA ⟨.inr (.inr 0)⟩ else fC ⟨w, hw⟩,
            Subtype.ext (Prod.ext ?_ ?_)⟩
          · funext w; simp [w.2]
          · funext ⟨wA⟩
            cases wA with
            | inl s => cases s with
              | inl t =>
                have hne : (eE t).1 ≠ w₀ := hE_ne_w0 _ (eE t).2
                simp only [hne, ↓reduceDIte]
                have hi := hIn t
                have h1 : finSumFinEquiv.symm (Fin.natAdd m t) = .inr t := by
                  rw [← finSumFinEquiv_apply_right, Equiv.symm_apply_apply]
                have h2 : (finSumFinEquiv (m := p) (n := 0)).symm t = .inl t :=
                  finSumFinEquiv.symm_apply_eq.mpr
                    (Fin.ext (by rw [finSumFinEquiv_apply_left]; rfl))
                change fC (fOutC (Fin.natAdd m t)) =
                  fA ⟨.inl ((finSumFinEquiv (m := p) (n := 0)).symm t)⟩ at hi
                simpa [fOutC, h1, h2] using hi
              | inr x => exact x.elim0
            | inr s => cases s with
              | inl s' => cases s' with | inl x => exact x.elim0 | inr x => exact x.elim0
              | inr z =>
                have hz : z = 0 := Subsingleton.elim z 0; subst hz; dsimp only; simp
      adj_inl_bij := fun ν ↦ by
        refine ⟨fun w hw ↦ ?_, Subtype.val_injective.injOn, fun w hw ↦ ?_⟩
        · exact Finset.mem_coe.mpr ((S1.mem_adjWires_iff _ _).mpr
            ((C.mem_adjWires_iff ν w).mp (Finset.mem_coe.mp hw)))
        · have hadj : S1.adj ν.1 w := (S1.mem_adjWires_iff _ _).mp (Finset.mem_coe.mp hw)
          have hne : w ≠ w₀ := by
            intro hEq; subst hEq
            cases hν : ν.1 with
            | core q => rw [hν] at hadj; exact ν.2.1 (by rw [hν, hadj.1])
            | edge _ | buf _ => rw [hν] at hadj; exact hadj
            | port q' =>
              rw [hν] at hadj
              have hT := q'.2; rw [← hadj] at hT; rw [hT] at hH0; cases hH0
            | leaf rf =>
              rw [hν] at hadj
              have hrf : rf = ⟨r₀, hf0⟩ := hadj.symm
              exact ν.2.2 (hν.trans (congrArg SkelNode.leaf hrf))
          exact ⟨⟨w, hne⟩, Finset.mem_coe.mpr ((C.mem_adjWires_iff ν ⟨w, hne⟩).mpr hadj), rfl⟩
      adj_inr_bij := fun ⟨b⟩ ↦ by
        cases b with
        | false =>
          refine ⟨fun ⟨wA⟩ _ ↦ ?_, ?_, fun w hw ↦ ?_⟩
          · cases wA with
            | inl s => cases s with
              | inl t => exact Finset.mem_coe.mpr (Finset.mem_of_mem_erase (eE t).2)
              | inr x => exact x.elim0
            | inr s => cases s with
              | inl s' => cases s' with | inl x => exact x.elim0 | inr x => exact x.elim0
              | inr _ => exact Finset.mem_coe.mpr ((S1.mem_adjWires_iff _ _).mpr hw₀_adj_core)
          · intro w₁ _ w₂ _ hEq
            rcases w₁ with ⟨w₁⟩; rcases w₂ with ⟨w₂⟩
            cases w₁ with
            | inl s₁ => cases s₁ with
              | inl t₁ =>
                cases w₂ with
                | inl s₂ => cases s₂ with
                  | inl t₂ => have ht : t₁ = t₂ := eE.injective (Subtype.ext hEq); subst ht; rfl
                  | inr x => exact x.elim0
                | inr s₂ => cases s₂ with
                  | inl s₂' => cases s₂' with | inl x => exact x.elim0 | inr x => exact x.elim0
                  | inr _ => exact (hE_ne_w0 _ (eE t₁).2 hEq).elim
              | inr x => exact x.elim0
            | inr s₁ => cases s₁ with
              | inl s₁' => cases s₁' with | inl x => exact x.elim0 | inr x => exact x.elim0
              | inr z₁ =>
                cases w₂ with
                | inl s₂ => cases s₂ with
                  | inl t₂ => exact (hE_ne_w0 _ (eE t₂).2 hEq.symm).elim
                  | inr x => exact x.elim0
                | inr s₂ => cases s₂ with
                  | inl s₂' => cases s₂' with | inl x => exact x.elim0 | inr x => exact x.elim0
                  | inr z₂ => rw [Subsingleton.elim z₁ z₂]
          · by_cases hEq : w = w₀
            · subst hEq
              exact ⟨⟨.inr (.inr 0)⟩,
                Finset.mem_coe.mpr ((A.mem_adjWires_iff ⟨false⟩ _).mpr trivial), rfl⟩
            · have hmE : w ∈ E := Finset.mem_erase.mpr ⟨hEq, Finset.mem_coe.mp hw⟩
              refine ⟨⟨.inl (.inl (eE.symm ⟨w, hmE⟩))⟩,
                Finset.mem_coe.mpr ((A.mem_adjWires_iff ⟨false⟩ _).mpr trivial),
                congrArg Subtype.val (eE.apply_symm_apply ⟨w, hmE⟩)⟩
        | true =>
          refine ⟨fun ⟨wA⟩ hw ↦ ?_, ?_, fun w hw ↦ ?_⟩
          · have hadjA := (A.mem_adjWires_iff ⟨true⟩ ⟨wA⟩).mp (Finset.mem_coe.mp hw)
            cases wA with
            | inl s => cases s with | inl _ => exact hadjA.elim | inr x => exact x.elim0
            | inr s => cases s with
              | inl s' => cases s' with | inl x => exact x.elim0 | inr x => exact x.elim0
              | inr _ => exact Finset.mem_coe.mpr ((S1.mem_adjWires_iff _ _).mpr hw₀_adj_leaf)
          · intro w₁ hw₁ w₂ hw₂ _
            rcases w₁ with ⟨w₁⟩; rcases w₂ with ⟨w₂⟩
            have h1 := (A.mem_adjWires_iff ⟨true⟩ ⟨w₁⟩).mp (Finset.mem_coe.mp hw₁)
            have h2 := (A.mem_adjWires_iff ⟨true⟩ ⟨w₂⟩).mp (Finset.mem_coe.mp hw₂)
            cases w₁ with
            | inl s₁ => cases s₁ with | inl _ => exact h1.elim | inr x => exact x.elim0
            | inr s₁ => cases s₁ with
              | inl s₁' => cases s₁' with | inl x => exact x.elim0 | inr x => exact x.elim0
              | inr z₁ =>
                cases w₂ with
                | inl s₂ => cases s₂ with | inl _ => exact h2.elim | inr x => exact x.elim0
                | inr s₂ => cases s₂ with
                  | inl s₂' => cases s₂' with | inl x => exact x.elim0 | inr x => exact x.elim0
                  | inr z₂ => rw [Subsingleton.elim z₁ z₂]
          · have hm : w = w₀ := by
              have h : w ∈ S1.adjWires νLeaf1 := Finset.mem_coe.mp hw
              rw [hLeaf_adj, Finset.mem_singleton] at h; exact h
            subst hm
            exact ⟨⟨.inr (.inr 0)⟩,
              Finset.mem_coe.mpr ((A.mem_adjWires_iff ⟨true⟩ _).mpr trivial), rfl⟩
      scalar_eq := (mul_one c).symm }
  let P₂ : PlugData.{0} S2 C B :=
    { nodeEquiv :=
        { toFun := Sum.elim mapNodeC (fun _ ↦ νCore2)
          invFun := fun ν ↦
            match ν with
            | .core q =>
              if h : q = q₀ then .inr ⟨()⟩
              else .inl ⟨.core q, fun hEq ↦ h (SkelNode.core.inj hEq),
                (fun hEq ↦ nomatch (hEq : SkelNode.core q = SkelNode.leaf ⟨r₀, hf0⟩))⟩
            | .edge e => .inl ⟨.edge e,
                (fun hEq ↦ nomatch (hEq : SkelNode.edge e = SkelNode.core q₀)),
                (fun hEq ↦ nomatch (hEq : SkelNode.edge e = SkelNode.leaf ⟨r₀, hf0⟩))⟩
            | .port q => .inl ⟨.port q,
                (fun hEq ↦ nomatch (hEq : SkelNode.port q = SkelNode.core q₀)),
                (fun hEq ↦ nomatch (hEq : SkelNode.port q = SkelNode.leaf ⟨r₀, hf0⟩))⟩
            | .buf qb => .inl ⟨.buf qb,
                (fun hEq ↦ nomatch (hEq : SkelNode.buf qb = SkelNode.core q₀)),
                (fun hEq ↦ nomatch (hEq : SkelNode.buf qb = SkelNode.leaf ⟨r₀, hf0⟩))⟩
            | .leaf rf =>
              have hne : rf.1 ≠ r₀ := fun hEq ↦ by
                have h := rf.2; dsimp only [fused'] at h
                rw [hEq, Function.update_self] at h; cases h
              have hf1 : fused rf.1 = false := by
                have h := rf.2; dsimp only [fused'] at h
                rw [Function.update_of_ne hne] at h; exact h
              .inl ⟨.leaf ⟨rf.1, hf1⟩,
                (fun hEq ↦ nomatch (hEq : SkelNode.leaf ⟨rf.1, hf1⟩ = SkelNode.core q₀)),
                (fun (h : SkelNode.leaf ⟨rf.1, hf1⟩ = SkelNode.leaf ⟨r₀, hf0⟩) ↦
                  hne (Subtype.ext_iff.mp (SkelNode.leaf.inj h)))⟩
          left_inv := fun z ↦ by
            cases z with
            | inr u =>
              rcases u with ⟨⟨⟩⟩
              change (if h : q₀ = q₀ then (.inr ⟨()⟩ : C.Node ⊕ B.Node) else _) = .inr ⟨()⟩
              simp
            | inl ν =>
              rcases ν with ⟨ν, h1, h2⟩
              cases ν with
              | core q =>
                have hne : q ≠ q₀ := fun h ↦ h1 (congrArg SkelNode.core h)
                simp only [Sum.elim_inl, mapNodeC, hne, ↓reduceDIte]
              | edge _ | port _ | buf _ | leaf _ => rfl
          right_inv := fun ν ↦ by
            cases ν with
            | core q =>
              by_cases h : q = q₀
              · subst h; simp only [↓reduceDIte]; rfl
              · simp only [h, ↓reduceDIte, Sum.elim_inl, mapNodeC]; rfl
            | edge _ | port _ | buf _ | leaf _ => rfl }
      nodeType_inl := fun ν ↦ by rcases ν with ⟨ν, _, _⟩; cases ν <;> rfl
      nodeType_inr := fun _ ↦ rfl
      phase_inl := fun ν ↦ by
        rcases ν with ⟨ν, h1, _⟩
        cases ν with
        | core q =>
          change (match portKIdx n m k q with
            | some r => if fused' r then ph q + αs r else ph q
            | none => ph q) = (match portKIdx n m k q with
            | some r => if fused r then ph q + αs r else ph q
            | none => ph q)
          cases hk : portKIdx n m k q with
          | none => rfl
          | some r =>
            have hqEq : q = portK n m k r := (portKIdx_eq_some_iff n m k q r).mp hk
            have hrne : r ≠ r₀ := fun hr ↦ h1 (congrArg SkelNode.core (hqEq.trans (congrArg _ hr)))
            simp only [fused', Function.update_of_ne hrne]
        | edge _ | port _ | buf _ | leaf _ => rfl
      phase_inr := fun _ ↦ by
        change (match portKIdx n m k (portK n m k r₀) with
          | some r => if fused' r then ph q₀ + αs r else ph q₀
          | none => ph q₀) = ph q₀ + αs r₀
        simp [fused']
      wireC := eW
      wireA := fun w ↦
        match w.down with
        | .inl t => eW ⟨(eE (Fin.cast (Nat.add_zero p) t)).1, hE_ne_w0 _ (eE _).2⟩
        | .inr x => x.elim0
      match_in := fun t ↦ by
        change eW (fOutC (Fin.natAdd m t)) = _
        have h1 : finSumFinEquiv.symm (Fin.natAdd m t) = .inr t := by
          rw [← finSumFinEquiv_apply_right, Equiv.symm_apply_apply]
        simp only [fOutC, h1, Sum.elim_inr]; rfl
      match_out := fun j ↦ j.elim0
      ext_in := fun i ↦ by change eW (fInC (Fin.castAdd 0 i)) = S2.inputs i; rfl
      ext_out := fun j ↦ by
        change eW (fOutC (Fin.castAdd p j)) = S2.outputs j
        have h1 : finSumFinEquiv.symm (Fin.castAdd p j) = .inl j := by
          rw [← finSumFinEquiv_apply_left, Equiv.symm_apply_apply]
        simp only [fOutC, h1, Sum.elim_inl]; rfl
      wire_universal := fun {α} ↦ by
        refine ⟨?_, ?_⟩
        · intro f₁ f₂ hEq
          have hC := congrArg (fun x ↦ x.1.1) hEq
          funext w
          have h := congrFun hC (eW.symm w)
          simpa only [Equiv.apply_symm_apply] using h
        · rintro ⟨⟨fC, fB⟩, hIn, _⟩
          refine ⟨fun w ↦ fC (eW.symm w), Subtype.ext (Prod.ext ?_ ?_)⟩
          · funext w; simp
          · funext ⟨wB⟩
            cases wB with
            | inl t =>
              simp only [Equiv.symm_apply_apply]
              have hi := hIn (Fin.cast (Nat.add_zero p) t)
              have h1 : finSumFinEquiv.symm (Fin.natAdd m (Fin.cast (Nat.add_zero p) t)) =
                  .inr (Fin.cast (Nat.add_zero p) t) := by
                rw [← finSumFinEquiv_apply_right, Equiv.symm_apply_apply]
              change fC (fOutC (Fin.natAdd m (Fin.cast (Nat.add_zero p) t))) = fB ⟨.inl t⟩ at hi
              simpa [fOutC, h1] using hi
            | inr x => exact x.elim0
      adj_inl_bij := fun ν ↦ by
        refine ⟨fun w hw ↦ ?_, eW.injective.injOn, fun w hw ↦ ?_⟩
        · exact Finset.mem_coe.mpr ((S2.mem_adjWires_iff _ _).mpr
            ((heW_adj ν w).mp ((C.mem_adjWires_iff ν w).mp (Finset.mem_coe.mp hw))))
        · refine ⟨eW.symm w, Finset.mem_coe.mpr ((C.mem_adjWires_iff ν (eW.symm w)).mpr
            ((heW_adj ν (eW.symm w)).mpr ?_)), eW.apply_symm_apply w⟩
          rw [Equiv.apply_symm_apply]
          exact (S2.mem_adjWires_iff _ _).mp (Finset.mem_coe.mp hw)
      adj_inr_bij := fun _ ↦ by
        refine ⟨fun ⟨wB⟩ _ ↦ ?_, ?_, fun w hw ↦ ?_⟩
        · cases wB with
          | inl t =>
            have hm := (eE (Fin.cast (Nat.add_zero p) t)).2
            obtain ⟨e, b, heb⟩ := hE_is_edge _ hm
            have hadj1 : S1.adj νCore1 (SkelWire.edge e b) :=
              (S1.mem_adjWires_iff _ _).mp (heb ▸ (Finset.mem_erase.mp hm).2)
            refine Finset.mem_coe.mpr ((S2.mem_adjWires_iff νCore2 _).mpr ?_)
            have hEqW : eW ⟨(eE (Fin.cast (Nat.add_zero p) t)).1, hE_ne_w0 _ hm⟩ =
                SkelWire.edge e b := by
              have hsub :
                  (⟨(eE (Fin.cast (Nat.add_zero p) t)).1, hE_ne_w0 _ hm⟩ : C.Wire) =
                    ⟨SkelWire.edge e b,
                      (fun h ↦ nomatch (h : SkelWire.edge e b = SkelWire.leaf ⟨r₀, hf0⟩))⟩ :=
                Subtype.ext heb
              rw [hsub]; rfl
            change S2.adj νCore2 (eW ⟨(eE (Fin.cast (Nat.add_zero p) t)).1, hE_ne_w0 _ hm⟩)
            rw [hEqW]
            cases b <;> exact hadj1
          | inr x => exact x.elim0
        · intro w₁ _ w₂ _ hEq
          rcases w₁ with ⟨w₁⟩; rcases w₂ with ⟨w₂⟩
          cases w₁ with
          | inl t₁ =>
            cases w₂ with
            | inl t₂ =>
              have h3 : t₁ = t₂ := Fin.cast_injective _
                (eE.injective (Subtype.ext (congrArg (fun x : C.Wire ↦ x.1) (eW.injective hEq))))
              subst h3; rfl
            | inr x => exact x.elim0
          | inr x => exact x.elim0
        · have hadj2 := (S2.mem_adjWires_iff νCore2 w).mp (Finset.mem_coe.mp hw)
          cases w with
          | extIn i => exact ((portIn_ne_portK n m k i r₀) hadj2.1.symm).elim
          | extOut j => exact ((portOut_ne_portK n m k j r₀) hadj2.1.symm).elim
          | edge e b =>
            have hadj1 : S1.adj νCore1 (SkelWire.edge e b) := by cases b <;> exact hadj2
            have hmE : (SkelWire.edge e b : S1.Wire) ∈ E :=
              Finset.mem_erase.mpr
                ⟨(fun h ↦ nomatch (h : SkelWire.edge e b = SkelWire.leaf ⟨r₀, hf0⟩)),
                  (S1.mem_adjWires_iff _ _).mpr hadj1⟩
            refine ⟨⟨.inl (Fin.cast (Nat.add_zero p).symm (eE.symm ⟨SkelWire.edge e b, hmE⟩))⟩,
              Finset.mem_coe.mpr ((B.mem_adjWires_iff _ _).mpr trivial), ?_⟩
            have hcast : Fin.cast (Nat.add_zero p)
                (Fin.cast (Nat.add_zero p).symm (eE.symm ⟨SkelWire.edge e b, hmE⟩)) =
                eE.symm ⟨SkelWire.edge e b, hmE⟩ := Fin.ext rfl
            have hval : (eE (Fin.cast (Nat.add_zero p)
                (Fin.cast (Nat.add_zero p).symm (eE.symm ⟨SkelWire.edge e b, hmE⟩)))).1 =
                SkelWire.edge e b := by
              rw [hcast, eE.apply_symm_apply]
            have hsub :
                (⟨(eE (Fin.cast (Nat.add_zero p)
                  (Fin.cast (Nat.add_zero p).symm (eE.symm ⟨SkelWire.edge e b, hmE⟩)))).1,
                  hE_ne_w0 _ (eE _).2⟩ : C.Wire) =
                  ⟨SkelWire.edge e b,
                    (fun h ↦ nomatch (h : SkelWire.edge e b = SkelWire.leaf ⟨r₀, hf0⟩))⟩ :=
              Subtype.ext hval
            change eW _ = SkelWire.edge e b
            rw [hsub]; rfl
          | port q' =>
            have hT := q'.2; rw [hadj2] at hT; rw [hT] at hH0; cases hH0
          | buf _ => exact hadj2.elim
          | leaf rf =>
            have hrEq : rf.1 = r₀ := (portK_injective n m k) hadj2.1.symm
            have h := rf.2; dsimp only [fused'] at h
            rw [hrEq, Function.update_self] at h; cases h
      scalar_eq := (mul_one c).symm }
  exact ExtCliffordRule.sp (p₁ := p) (q₁ := 0) (p₂ := 0) (q₂ := 0) (k := 1)
    Nat.zero_lt_one .Z (ph q₀) (αs r₀) (.inl (hph_cl q₀)) C P₁ P₂

/-- Lift an `ExtCliffordRule` on universe-`0` diagrams to universe `u` via `ulift`. -/
private theorem extCliffordRule_uliftFromZero {D₁ D₂ : ZXDiagram.{0} n m}
    (h : ExtCliffordRule.{0} D₁ D₂) :
    ExtCliffordRule.{u} D₁.ulift.{0, u} D₂.ulift.{0, u} := by
  induction h with
  | sp hk col α β hcl C P₁ P₂ =>
    exact ExtCliffordRule.sp hk col α β hcl C.ulift.{0, u} P₁.uliftFromZero P₂.uliftFromZero
  | cc col α C P₁ P₂ =>
    exact ExtCliffordRule.cc col α C.ulift.{0, u} P₁.uliftFromZero P₂.uliftFromZero
  | pi col b₀ α C P₁ P₂ =>
    exact ExtCliffordRule.pi col b₀ α C.ulift.{0, u} P₁.uliftFromZero P₂.uliftFromZero
  | sc col C P₁ P₂ =>
    exact ExtCliffordRule.sc col C.ulift.{0, u} P₁.uliftFromZero P₂.uliftFromZero
  | h1 C P₁ P₂ =>
    exact ExtCliffordRule.h1 C.ulift.{0, u} P₁.uliftFromZero P₂.uliftFromZero
  | h2 col C P₁ P₂ =>
    exact ExtCliffordRule.h2 col C.ulift.{0, u} P₁.uliftFromZero P₂.uliftFromZero
  | id col C P₁ P₂ =>
    exact ExtCliffordRule.id col C.ulift.{0, u} P₁.uliftFromZero P₂.uliftFromZero
  | s1 col C P₁ P₂ =>
    exact ExtCliffordRule.s1 col C.ulift.{0, u} P₁.uliftFromZero P₂.uliftFromZero
  | s2 col α C P₁ P₂ =>
    exact ExtCliffordRule.s2 col α C.ulift.{0, u} P₁.uliftFromZero P₂.uliftFromZero
  | symm _ ih => exact ExtCliffordRule.symm ih

/-- Fusing every non-`Hbd` leaf yields a `CliffordEquiv` from the unfused skeleton to
`skeletonDiagram` (at any universe `u`). -/
theorem skeletonDiagram_cliffordEquiv (k : ℕ)
    (adj : Fin (n + (m + k)) → Fin (n + (m + k)) → Bool)
    (ph : Fin (n + (m + k)) → ℝ)
    (Hbd : Fin (n + (m + k)) → Bool)
    (αs : Fin k → ℝ) (c : ℂ)
    (hph_cl : ∀ q, IsCliffordPhase (ph q)) :
    CliffordEquiv
      (skeletonDiagramWith n m k adj ph Hbd αs c (fun _ ↦ false) (fun _ h ↦ nomatch h)).ulift.{0, u}
      (skeletonDiagram n m k adj ph Hbd αs c).ulift.{0, u} := by
  classical
  let rem (fused : Fin k → Bool) : Finset (Fin k) :=
    Finset.univ.filter fun r ↦ Hbd (portK n m k r) = false ∧ fused r = false
  suffices hall : ∀ t : ℕ, ∀ (fused : Fin k → Bool)
      (hfused : ∀ r, fused r = true → Hbd (portK n m k r) = false),
      (rem fused).card = t →
      CliffordEquiv
        (skeletonDiagramWith n m k adj ph Hbd αs c fused hfused).ulift.{0, u}
        (skeletonDiagram n m k adj ph Hbd αs c).ulift.{0, u} by
    exact hall (rem (fun _ ↦ false)).card (fun _ ↦ false) (fun _ h ↦ nomatch h) rfl
  intro t
  induction t with
  | zero =>
    intro fused hfused hcard
    have hfEq : fused = fun r ↦ !Hbd (portK n m k r) := by
      funext r
      cases hH : Hbd (portK n m k r) with
      | true =>
        cases hf : fused r with
        | false => rfl
        | true => have hF := hfused r hf; rw [hH] at hF; cases hF
      | false =>
        cases hf : fused r with
        | true => rfl
        | false =>
          have hm : r ∈ rem fused := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hH, hf⟩
          exact (Finset.card_ne_zero_of_mem hm hcard).elim
    subst hfEq; exact CliffordEquiv.refl _
  | succ t ih =>
    intro fused hfused hcard
    obtain ⟨r₀, hr₀⟩ := Finset.card_pos.mp (by omega : 0 < (rem fused).card)
    obtain ⟨_, hH0, hf0⟩ := Finset.mem_filter.mp hr₀
    let fused' : Fin k → Bool := Function.update fused r₀ true
    have hfused' : ∀ r, fused' r = true → Hbd (portK n m k r) = false := fun r hr ↦ by
      by_cases hEq : r = r₀
      · exact hEq ▸ hH0
      · dsimp only [fused'] at hr; rw [Function.update_of_ne hEq] at hr; exact hfused r hr
    have hrem : rem fused' = (rem fused).erase r₀ := by
      ext r
      simp only [rem, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, fused']
      by_cases hEq : r = r₀
      · subst hEq; simp
      · simp [hEq]
    have hcard' : (rem fused').card = t := by
      rw [hrem, Finset.card_erase_of_mem hr₀, hcard]; omega
    have hstep := extCliffordRule_uliftFromZero.{u}
      (skeletonDiagramWith_fuse_step k adj ph Hbd αs c hph_cl fused hfused r₀ hH0 hf0)
    exact (CliffordEquiv.of_extRule hstep).trans (ih fused' hfused' hcard')

end ZXDiagram

end Papers.arxiv_2603_09580
