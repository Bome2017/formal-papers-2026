module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arthur Amorim, Paul Gazzillo, Max Taylor,
   Lance Joneckis, "From High-Level Types to Low-Level Monitors: Synthesizing Verified Runtime
   Checkers for MAVLink", arXiv:2604.03886, https://arxiv.org/abs/2604.03886. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_03886.Monitor

/-!
# MAVLink Mission Upload Protocol Case Study and Security Proofs

Formalizes the MAVLink Mission Upload sub-protocol from Platum (`arXiv:2604.03886`, Sections 1,
2.2, 3.2, 4.2, and 5; Figure 2 `main.tex:278-295`, Listing 2 `main.tex:383-400`, Listing 4
`main.tex:593-616`):
- The `mission_count` tuple type (`main.tex:373`) and protocol constants (`LIMIT = 65535`,
  `main.tex:603`);
- The global RMPST specification `mavlinkMissionUpload` (Listing 2) and its Figure 2 strict-bound
  variant `mavlinkMissionUploadFig2`;
- The flat 4-state synthesized FSM `mavlinkFlatIR` matching Listing 4 (`STATE_IDLE_0`,
  `STATE_LOOP_REQ_1`, `STATE_LOOP_ITEM_2`, `STATE_END_3`), plus its Figure 2 variant
  `mavlinkFlatIRFig2`;
- Complete proofs of well-formedness (all four checks), `Cslib.LTS.TraceEq`, exact Listing 4 C
  guard rendering, valid `N`-waypoint upload acceptance (for every `1 ≤ N < 65535`, including
  `N = 100` from Section 5.1), ArduPilot stealthy-attack rejection (`main.tex:198-203`),
  out-of-order rejection, early `ERROR` acknowledgement acceptance, and unreachability of
  `MISSION_ACK(SUCCESS)` under Figure 2's strict `curr < cnt` binder refinement.

## Main definitions

- `gcsParticipant`, `uavParticipant`, `missionItemLimit`, `missionCountBaseType`
- `mavlinkMissionUpload`, `mavlinkMissionUploadFig2`, `mavlinkFlatIR`, `mavlinkFlatIRFig2`
- `validMissionTrace`, `stealthyTruncatedTrace`

## Main results

- `mavlinkMissionUpload_wellFormed`, `mavlinkFlatIR_wellFormed`, `mavlinkFlatIR_traceEq`
- `listing4_mission_count_guard`: exact C guard
  `"((payload.count >= 1) && (payload.count < 65535))"`
- `mavlink_valid_mission_accepted`, `mavlink_valid_100_waypoints_accepted`
- `mavlink_stealthy_attack_rejected`, `mavlink_out_of_order_rejected`,
  `mavlink_early_error_ack_accepted`
- `mavlinkFig2_success_ack_unreachable`: formal witness for the Figure 2 (`main.tex:284`) vs.
  Listing 2 (`main.tex:389`) loop-bound discrepancy documented in `README.md`.
-/

public section

namespace Papers.arxiv_2604_03886

/-- Ground Control Station (GCS) participant identifier (`0` in Listing 2, `main.tex:377`). -/
abbrev gcsParticipant : Participant := 0

/-- Unmanned Aerial Vehicle (UAV) participant identifier (`1` in Listing 2, `main.tex:377`). -/
abbrev uavParticipant : Participant := 1

/-- MAVLink mission item buffer limit (`65535` in Listing 4, `main.tex:603`). -/
abbrev missionItemLimit : ℤ := 65535

/-- Encoding of `MISSION_ACK` `SUCCESS` result (`main.tex:195`). -/
abbrev ackSuccess : ℤ := 0

/-- Encoding of `MISSION_ACK` `ERROR` result (`main.tex:195, 289`). -/
abbrev ackError : ℤ := 1

/-- State identifier `STATE_IDLE_0` in Listing 4 (`main.tex:598`). -/
abbrev stateIdle : StateId := 0

/-- State identifier `STATE_LOOP_REQ_1` in Listing 4 (`main.tex:608`). -/
abbrev stateLoopReq : StateId := 1

/-- State identifier `STATE_LOOP_ITEM_2` expecting `MISSION_ITEM_INT`. -/
abbrev stateLoopItem : StateId := 2

/-- Terminal state identifier `STATE_END_3` (`End`). -/
abbrev stateEnd : StateId := 3

/-- Transpiled `mission_count` tuple type `u8 × u8 × u16 × mav_type × u32` (`main.tex:373`). -/
def missionCountBaseType : BaseType :=
  .tuple [.uint8, .uint8, .uint16, .mavType, .uint32]

/-- `MISSION_COUNT` refinement `{1 ≤ cnt ∧ cnt < 65535}` (`main.tex:283, 387, 603`). -/
def missionCountGuard : RefProp :=
  .and (.rel .ge (.var "cnt") (.const 1)) (.rel .lt (.var "cnt") (.const missionItemLimit))

/-- Listing 2 `μ`-binder refinement `{0 ≤ curr ∧ curr ≤ cnt}` (`main.tex:389`). -/
def listing2MuGuard : RefProp :=
  .and (.rel .ge (.var "curr") (.const 0)) (.rel .le (.var "curr") (.var "cnt"))

/-- Figure 2 strict `μ`-binder refinement `{0 ≤ curr ∧ curr < cnt}` (`main.tex:284`). -/
def fig2MuGuard : RefProp :=
  .and (.rel .ge (.var "curr") (.const 0)) (.rel .lt (.var "curr") (.var "cnt"))

/-- `MISSION_REQUEST_INT` refinement `{req_seq = curr ∧ curr < cnt}` (`main.tex:286, 392`). -/
def missionRequestGuard : RefProp :=
  .and (.rel .eq (.var "req_seq") (.var "curr")) (.rel .lt (.var "curr") (.var "cnt"))

/-- `MISSION_ITEM_INT` refinement `{item_seq = curr ∧ curr < cnt}` (`main.tex:287`). -/
def missionItemGuard : RefProp :=
  .and (.rel .eq (.var "item_seq") (.var "curr")) (.rel .lt (.var "curr") (.var "cnt"))

/-- `MISSION_ACK` refinement `{ack_type = ERROR ∨ curr = cnt}` (`main.tex:289`). -/
def missionAckGuard : RefProp :=
  .or (.rel .eq (.var "ack_type") (.const ackError)) (.rel .eq (.var "curr") (.var "cnt"))

/-- Global RMPST formalization of the MAVLink Mission Upload Protocol from Listing 2
(`main.tex:384-399`). -/
def mavlinkMissionUpload : GlobalType :=
  .choice gcsParticipant uavParticipant
    [ .mk "MISSION_COUNT" ["cnt"] missionCountBaseType missionCountGuard
        (.mu 0 "curr" .int listing2MuGuard (.const 0)
          (.choice uavParticipant gcsParticipant
            [ .mk "MISSION_REQUEST_INT" ["req_seq"] (.named "mission_request_int")
                missionRequestGuard
                (.choice gcsParticipant uavParticipant
                  [ .mk "MISSION_ITEM_INT" ["item_seq"] (.named "mission_item_int")
                      missionItemGuard
                      (.recur 0 (.binOp .add (.var "curr") (.const 1))) ]),
              .mk "MISSION_ACK" ["ack_type"] (.named "mission_ack") missionAckGuard .end_ ])) ]

/-- Figure 2 variant (`main.tex:283-290`) of the MAVLink Mission Upload Protocol with strict
`0 ≤ curr ∧ curr < cnt` on the `μ`-binder. -/
def mavlinkMissionUploadFig2 : GlobalType :=
  .choice gcsParticipant uavParticipant
    [ .mk "MISSION_COUNT" ["cnt"] missionCountBaseType missionCountGuard
        (.mu 0 "curr" .int fig2MuGuard (.const 0)
          (.choice uavParticipant gcsParticipant
            [ .mk "MISSION_REQUEST_INT" ["req_seq"] (.named "mission_request_int")
                missionRequestGuard
                (.choice gcsParticipant uavParticipant
                  [ .mk "MISSION_ITEM_INT" ["item_seq"] (.named "mission_item_int")
                      missionItemGuard
                      (.recur 0 (.binOp .add (.var "curr") (.const 1))) ]),
              .mk "MISSION_ACK" ["ack_type"] (.named "mission_ack") missionAckGuard .end_ ])) ]

private theorem mavlink_labels_ne_recur :
    ("MISSION_COUNT" : Label) ≠ recurLabel ∧
      ("MISSION_REQUEST_INT" : Label) ≠ recurLabel ∧
      ("MISSION_ITEM_INT" : Label) ≠ recurLabel ∧
      ("MISSION_ACK" : Label) ≠ recurLabel := by
  decide

/-- Listing 2's global RMPST satisfies all four global-level preconditions (label uniqueness,
guarded recursion, closed recursion variables, and non-empty choices). -/
theorem mavlinkMissionUpload_global_preconditions :
    checkUniqueGlobal mavlinkMissionUpload = true ∧
      checkGuardedGlobal mavlinkMissionUpload = true ∧
      mavlinkMissionUpload.Closed [] ∧
      mavlinkMissionUpload.NonEmptyChoices := by
  rcases mavlink_labels_ne_recur with ⟨hc, hr, hi, ha⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [checkUniqueGlobal_eq_true_iff]
    simp [mavlinkMissionUpload, hc, hr, hi, ha]
  · rw [checkGuardedGlobal_eq_true_iff]
    simp [mavlinkMissionUpload, GlobalType.guardedBranches_cons_iff]
  · simp [mavlinkMissionUpload, GlobalType.closedBranches_cons_iff]
  · simp [mavlinkMissionUpload, GlobalType.nonEmptyChoices_choice_iff,
      GlobalType.nonEmptyChoicesBranches_cons_iff]

/-- The IR graph extracted from `mavlinkMissionUpload` passes all four Platum well-formedness
checks, satisfies `IRGraph.WellFormed`, and is `ε`-acyclic. -/
theorem mavlinkMissionUpload_wellFormed :
    checkWellFormed (extractIRGraph mavlinkMissionUpload) = true ∧
      (extractIRGraph mavlinkMissionUpload).WellFormed ∧
      Relation.Acyclic (extractIRGraph mavlinkMissionUpload).EpsStep := by
  rcases mavlinkMissionUpload_global_preconditions with ⟨h1, h2, h3, h4⟩
  rcases extractIRGraph_wellFormed h1 h2 h3 h4 with ⟨hwf, hprop⟩
  exact ⟨hwf, hprop, extractIRGraph_epsAcyclic h3 h2⟩

/-! ### Flat 4-State MAVLink Monitor FSM (Listing 4, `main.tex:594-615`) -/

/-- Transition from `STATE_IDLE_0` to `STATE_LOOP_REQ_1` on `MISSION_COUNT` (Listing 4,
`main.tex:598-609`). -/
def trMissionCount : IRTransition :=
  { kind := .comm gcsParticipant uavParticipant,
    label := "MISSION_COUNT",
    payloadVars := ["cnt"],
    guard := missionCountGuard,
    ctxUpdates := [("cnt", .var "cnt"), ("curr", .const 0)],
    target := stateLoopReq }

/-- Transition from `STATE_LOOP_REQ_1` to `STATE_LOOP_ITEM_2` on `MISSION_REQUEST_INT`. -/
def trMissionRequest : IRTransition :=
  { kind := .comm uavParticipant gcsParticipant,
    label := "MISSION_REQUEST_INT",
    payloadVars := ["req_seq"],
    guard := missionRequestGuard,
    ctxUpdates := [],
    target := stateLoopItem }

/-- Transition from `STATE_LOOP_ITEM_2` back to `STATE_LOOP_REQ_1` on `MISSION_ITEM_INT`,
enforcing Listing 2's `0 ≤ curr + 1 ∧ curr + 1 ≤ cnt` loop invariant upon `curr := curr + 1`. -/
def trMissionItem : IRTransition :=
  { kind := .comm gcsParticipant uavParticipant,
    label := "MISSION_ITEM_INT",
    payloadVars := ["item_seq"],
    guard := .and missionItemGuard
      (listing2MuGuard.subst "curr" (.binOp .add (.var "curr") (.const 1))),
    ctxUpdates := [("curr", .binOp .add (.var "curr") (.const 1))],
    target := stateLoopReq }

/-- Figure 2 variant of `MISSION_ITEM_INT` enforcing Figure 2's strict `curr + 1 < cnt` binder
refinement (`main.tex:284`). -/
def trMissionItemFig2 : IRTransition :=
  { kind := .comm gcsParticipant uavParticipant,
    label := "MISSION_ITEM_INT",
    payloadVars := ["item_seq"],
    guard := .and missionItemGuard
      (fig2MuGuard.subst "curr" (.binOp .add (.var "curr") (.const 1))),
    ctxUpdates := [("curr", .binOp .add (.var "curr") (.const 1))],
    target := stateLoopReq }

/-- Transition from `STATE_LOOP_REQ_1` to `STATE_END_3` on `MISSION_ACK`. -/
def trMissionAck : IRTransition :=
  { kind := .comm uavParticipant gcsParticipant,
    label := "MISSION_ACK",
    payloadVars := ["ack_type"],
    guard := missionAckGuard,
    ctxUpdates := [],
    target := stateEnd }

/-- Flat 4-state IR graph of the MAVLink Mission Upload monitor matching Listing 4
(`main.tex:594-615`). -/
def mavlinkFlatIR : IRGraph :=
  { entry := stateIdle,
    states :=
      [ { id := stateIdle, isEnd := false, isMu := false, transitions := [trMissionCount] },
        { id := stateLoopReq, isEnd := false, isMu := true,
          transitions := [trMissionRequest, trMissionAck] },
        { id := stateLoopItem, isEnd := false, isMu := false, transitions := [trMissionItem] },
        { id := stateEnd, isEnd := true, isMu := false, transitions := [] } ] }

/-- Flat 4-state IR graph corresponding to Figure 2's strict `0 ≤ curr ∧ curr < cnt` loop
binder refinement (`main.tex:284`). -/
def mavlinkFlatIRFig2 : IRGraph :=
  { entry := stateIdle,
    states :=
      [ { id := stateIdle, isEnd := false, isMu := false, transitions := [trMissionCount] },
        { id := stateLoopReq, isEnd := false, isMu := true,
          transitions := [trMissionRequest, trMissionAck] },
        { id := stateLoopItem, isEnd := false, isMu := false,
          transitions := [trMissionItemFig2] },
        { id := stateEnd, isEnd := true, isMu := false, transitions := [] } ] }

/-- Synthesized flat C monitor for the MAVLink Mission Upload Protocol. -/
def mavlinkMonitor : SynthesizedMonitor :=
  synthesizeMonitor mavlinkFlatIR

/-- Synthesized flat C monitor for the Figure 2 strict-bound variant. -/
def mavlinkMonitorFig2 : SynthesizedMonitor :=
  synthesizeMonitor mavlinkFlatIRFig2

private theorem mavlinkFlatIR_props :
    mavlinkFlatIR.stateIds.Nodup ∧
      mavlinkFlatIR.WellFormed ∧
      (∀ s ∈ mavlinkFlatIR.states, ∀ t ∈ s.transitions,
        t.kind ≠ .internal ∧ t.label ≠ recurLabel) := by
  rcases mavlink_labels_ne_recur with ⟨hc, hr, hi, ha⟩
  refine ⟨?_, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · simp [mavlinkFlatIR, stateIdle, stateLoopReq, stateLoopItem, stateEnd]
  · simp [mavlinkFlatIR, trMissionCount, trMissionRequest, trMissionItem, trMissionAck,
      hc, hr, hi, ha]
  · intro s _ _ hcycle
    rcases Relation.TransGen.head'_iff.mp hcycle with ⟨w, hstep, _⟩
    rcases (mavlinkFlatIR.epsStep_iff s.id w).mp hstep with ⟨s₀, hs₀, _, t, ht, hkind, _⟩
    simp only [mavlinkFlatIR, List.mem_cons, List.not_mem_nil, or_false] at hs₀
    rcases hs₀ with rfl | rfl | rfl | rfl
    · simp only [List.mem_singleton] at ht; subst ht; cases hkind
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl <;> cases hkind
    · simp only [List.mem_singleton] at ht; subst ht; cases hkind
    · cases ht
  · intro s hs
    simp only [mavlinkFlatIR, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl <;> simp
  · intro s hs t ht
    simp only [mavlinkFlatIR, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl
    · simp only [List.mem_singleton] at ht; subst ht
      simp [mavlinkFlatIR, trMissionCount]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl <;> simp [mavlinkFlatIR, trMissionRequest, trMissionAck]
    · simp only [List.mem_singleton] at ht; subst ht
      simp [mavlinkFlatIR, trMissionItem]
    · cases ht
  · intro s hs t ht
    simp only [mavlinkFlatIR, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl
    · simp only [List.mem_singleton] at ht; subst ht
      simp [trMissionCount, hc]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl <;> simp [trMissionRequest, trMissionAck, hr, ha]
    · simp only [List.mem_singleton] at ht; subst ht
      simp [trMissionItem, hi]
    · cases ht

/-- `mavlinkFlatIR` passes all four well-formedness checks and has unique state identifiers. -/
theorem mavlinkFlatIR_wellFormed :
    checkWellFormed mavlinkFlatIR = true ∧
      mavlinkFlatIR.WellFormed ∧
      mavlinkFlatIR.stateIds.Nodup :=
  ⟨(checkWellFormed_eq_true_iff _).mpr mavlinkFlatIR_props.2.1,
    mavlinkFlatIR_props.2.1, mavlinkFlatIR_props.1⟩

/-- Exact `Cslib.LTS.TraceEq` between the synthesized MAVLink C monitor and `irFlatLTS`. -/
theorem mavlinkFlatIR_traceEq (cfg₀ : MonitorConfig) :
    Cslib.LTS.TraceEq (monitorLTS mavlinkMonitor) (irFlatLTS mavlinkFlatIR) cfg₀ cfg₀ :=
  monitorLTS_traceEq_irFlatLTS mavlinkFlatIR_props.1
    ((checkGraphUniqueLabels_eq_true_iff _).mpr mavlinkFlatIR_props.2.1.uniqueLabels)
    ((checkValid_eq_true_iff _).mpr mavlinkFlatIR_props.2.1.valid)
    mavlinkFlatIR_props.2.2 cfg₀

private theorem mavlinkFlatIRFig2_props :
    mavlinkFlatIRFig2.stateIds.Nodup ∧
      mavlinkFlatIRFig2.WellFormed ∧
      (∀ s ∈ mavlinkFlatIRFig2.states, ∀ t ∈ s.transitions,
        t.kind ≠ .internal ∧ t.label ≠ recurLabel) := by
  rcases mavlink_labels_ne_recur with ⟨hc, hr, hi, ha⟩
  refine ⟨?_, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · simp [mavlinkFlatIRFig2, stateIdle, stateLoopReq, stateLoopItem, stateEnd]
  · simp [mavlinkFlatIRFig2, trMissionCount, trMissionRequest, trMissionItemFig2, trMissionAck,
      hc, hr, hi, ha]
  · intro s _ _ hcycle
    rcases Relation.TransGen.head'_iff.mp hcycle with ⟨w, hstep, _⟩
    rcases (mavlinkFlatIRFig2.epsStep_iff s.id w).mp hstep with ⟨s₀, hs₀, _, t, ht, hkind, _⟩
    simp only [mavlinkFlatIRFig2, List.mem_cons, List.not_mem_nil, or_false] at hs₀
    rcases hs₀ with rfl | rfl | rfl | rfl
    · simp only [List.mem_singleton] at ht; subst ht; cases hkind
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl <;> cases hkind
    · simp only [List.mem_singleton] at ht; subst ht; cases hkind
    · cases ht
  · intro s hs
    simp only [mavlinkFlatIRFig2, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl <;> simp
  · intro s hs t ht
    simp only [mavlinkFlatIRFig2, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl
    · simp only [List.mem_singleton] at ht; subst ht
      simp [mavlinkFlatIRFig2, trMissionCount]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl <;> simp [mavlinkFlatIRFig2, trMissionRequest, trMissionAck]
    · simp only [List.mem_singleton] at ht; subst ht
      simp [mavlinkFlatIRFig2, trMissionItemFig2]
    · cases ht
  · intro s hs t ht
    simp only [mavlinkFlatIRFig2, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl
    · simp only [List.mem_singleton] at ht; subst ht
      simp [trMissionCount, hc]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl <;> simp [trMissionRequest, trMissionAck, hr, ha]
    · simp only [List.mem_singleton] at ht; subst ht
      simp [trMissionItemFig2, hi]
    · cases ht

/-- Exact Listing 4 (`main.tex:603`) C guard translation:
`{count >= 1 && count < 65535}` translates to
`"((payload.count >= 1) && (payload.count < 65535))"`. -/
theorem listing4_mission_count_guard :
    let φ : RefProp :=
      .and (.rel .ge (.var "count") (.const 1)) (.rel .lt (.var "count") (.const missionItemLimit))
    translatePropToCString { localVars := ["count"] } φ =
      "((payload.count >= 1) && (payload.count < 65535))" := by
  dsimp only
  rw [translatePropToCString_and, translatePropToCString_ge, translatePropToCString_lt,
    translateArithToCString_var_local (by simp), translateArithToCString_const,
    translateArithToCString_const]
  have h1 : intToCString 1 = "1" := intToCString_digits.2.1
  have h3 : intToCString 3 = "3" := intToCString_digits.2.2.2.1
  have h5 : intToCString 5 = "5" := intToCString_digits.2.2.2.2.2.1
  have h6 : intToCString 6 = "6" := intToCString_digits.2.2.2.2.2.2.1
  have h65535 : intToCString missionItemLimit = "65535" := by
    change intToCString ((65535 : ℕ) : ℤ) = "65535"
    rw [intToCString_ofNat_ge_ten 65535 (by decide)]
    rw [intToCString_ofNat_ge_ten 6553 (by decide)]
    rw [intToCString_ofNat_ge_ten 655 (by decide)]
    rw [intToCString_ofNat_ge_ten 65 (by decide)]
    simp only [Nat.reduceDiv, Nat.reduceMod]
    change intToCString 6 ++ intToCString 5 ++ intToCString 5 ++
      intToCString 3 ++ intToCString 5 = "65535"
    rw [h6, h5, h3]
    rfl
  rw [h1, h65535]
  rfl

/-! ### MAVLink Mission Upload Trace Helpers and Concrete Execution Lemmas -/

/-- Construct a `MISSION_COUNT(n)` message from GCS to UAV. -/
def msgMissionCount (n : ℤ) : ObservedMsg :=
  { sender := gcsParticipant, receiver := uavParticipant, label := "MISSION_COUNT",
    payload := updateEnv (fun _ ↦ 0) "cnt" n }

/-- Construct a `MISSION_REQUEST_INT(seq)` message from UAV to GCS. -/
def msgMissionRequest (seq : ℤ) : ObservedMsg :=
  { sender := uavParticipant, receiver := gcsParticipant, label := "MISSION_REQUEST_INT",
    payload := updateEnv (fun _ ↦ 0) "req_seq" seq }

/-- Construct a `MISSION_ITEM_INT(seq)` message from GCS to UAV. -/
def msgMissionItem (seq : ℤ) : ObservedMsg :=
  { sender := gcsParticipant, receiver := uavParticipant, label := "MISSION_ITEM_INT",
    payload := updateEnv (fun _ ↦ 0) "item_seq" seq }

/-- Construct a `MISSION_ACK(ackType)` message from UAV to GCS. -/
def msgMissionAck (ackType : ℤ) : ObservedMsg :=
  { sender := uavParticipant, receiver := gcsParticipant, label := "MISSION_ACK",
    payload := updateEnv (fun _ ↦ 0) "ack_type" ackType }

/-- Generate `m` consecutive ordered request/item waypoint exchanges starting at index `start`. -/
def waypointPairs : ℕ → ℕ → List ObservedMsg
  | _, 0 => []
  | start, m + 1 =>
    msgMissionRequest (start : ℤ) :: msgMissionItem (start : ℤ) :: waypointPairs (start + 1) m

/-- Complete valid `n`-waypoint MAVLink mission upload trace (`main.tex:183-195, 673`). -/
def validMissionTrace (n : ℕ) : List ObservedMsg :=
  msgMissionCount (n : ℤ) :: waypointPairs 0 n ++ [msgMissionAck ackSuccess]

/-- Stealthy truncated mission upload trace declaring `n` items, transferring only `k` items,
and attempting `MISSION_ACK(SUCCESS)` (`main.tex:198-203`). -/
def stealthyTruncatedTrace (n k : ℕ) : List ObservedMsg :=
  msgMissionCount (n : ℤ) :: waypointPairs 0 k ++ [msgMissionAck ackSuccess]

private theorem mavlinkStep_iff (cfg cfg' : MonitorConfig) (m : ObservedMsg) :
    monitorStep mavlinkMonitor cfg m = some cfg' ↔ (irFlatLTS mavlinkFlatIR).Tr cfg m cfg' :=
  monitorStep_eq_some_iff_irFlatLTS mavlinkFlatIR_props.1
    ((checkGraphUniqueLabels_eq_true_iff _).mpr mavlinkFlatIR_props.2.1.uniqueLabels)
    ((checkValid_eq_true_iff _).mpr mavlinkFlatIR_props.2.1.valid)
    mavlinkFlatIR_props.2.2 cfg cfg' m

private theorem mavlinkStep_missionCount {n : ℤ} (h1 : 1 ≤ n) (h2 : n < missionItemLimit)
    (initCtx : Env) :
    monitorStep mavlinkMonitor { stateId := stateIdle, ctx := initCtx } (msgMissionCount n) =
      some (MonitorConfig.mk stateLoopReq (updateEnv (updateEnv initCtx "curr" 0) "cnt" n)) := by
  rw [mavlinkStep_iff, irFlatLTS_tr_iff, irLTS_tr_msg_iff]
  refine ⟨IRState.mk stateIdle false false [trMissionCount],
    by simp [mavlinkFlatIR], rfl, trMissionCount, by simp, rfl, rfl, ?_, rfl, ?_⟩
  · simp [trMissionCount, missionCountGuard, msgMissionCount, h1, h2]
  · simp [trMissionCount, msgMissionCount]

private theorem mavlinkStep_waypoint_pair {ctx : Env} {k n : ℤ}
    (hk0 : 0 ≤ k) (hkn : k < n) (hcnt : ctx "cnt" = n) (hcurr : ctx "curr" = k) :
    monitorStep mavlinkMonitor { stateId := stateLoopReq, ctx := ctx } (msgMissionRequest k) =
        some { stateId := stateLoopItem, ctx := ctx } ∧
      monitorStep mavlinkMonitor { stateId := stateLoopItem, ctx := ctx } (msgMissionItem k) =
        some { stateId := stateLoopReq, ctx := updateEnv ctx "curr" (k + 1) } := by
  constructor
  · rw [mavlinkStep_iff, irFlatLTS_tr_iff, irLTS_tr_msg_iff]
    refine ⟨IRState.mk stateLoopReq false true [trMissionRequest, trMissionAck],
      by simp [mavlinkFlatIR], rfl, trMissionRequest, by simp, rfl, rfl, ?_, rfl, ?_⟩
    · simp [trMissionRequest, missionRequestGuard, msgMissionRequest, hcnt, hcurr, hkn]
    · simp [trMissionRequest]
  · rw [mavlinkStep_iff, irFlatLTS_tr_iff, irLTS_tr_msg_iff]
    refine ⟨IRState.mk stateLoopItem false false [trMissionItem],
      by simp [mavlinkFlatIR], rfl, trMissionItem, by simp, rfl, rfl, ?_, rfl, ?_⟩
    · have hk1_ge : 0 ≤ k + 1 := by omega
      have hk1_le : k + 1 ≤ n := by omega
      simp [trMissionItem, missionItemGuard, listing2MuGuard, msgMissionItem, hcnt, hcurr,
        hkn, hk1_ge, hk1_le]
    · simp [trMissionItem, hcurr]

private theorem mavlinkStep_ack_accept {ctx : Env} {ackType : ℤ}
    (hguard : ackType = ackError ∨ ctx "curr" = ctx "cnt") :
    monitorStep mavlinkMonitor { stateId := stateLoopReq, ctx := ctx } (msgMissionAck ackType) =
      some { stateId := stateEnd, ctx := ctx } := by
  rw [mavlinkStep_iff, irFlatLTS_tr_iff, irLTS_tr_msg_iff]
  refine ⟨IRState.mk stateLoopReq false true [trMissionRequest, trMissionAck],
    by simp [mavlinkFlatIR], rfl, trMissionAck, by simp, rfl, rfl, ?_, rfl, ?_⟩
  · simp only [trMissionAck, missionAckGuard, msgMissionAck, evalRefProp_or, evalRefProp_rel,
      evalArith_var, evalArith_const, evalRelOp_eq, Bool.or_eq_true, decide_eq_true_eq]
    have h1 : mergedEnv { localVars := ["ack_type"] } (updateEnv (fun _ ↦ 0) "ack_type" ackType)
        ctx "ack_type" = ackType := by simp
    have h2 : mergedEnv { localVars := ["ack_type"] } (updateEnv (fun _ ↦ 0) "ack_type" ackType)
        ctx "curr" = ctx "curr" := by simp
    have h3 : mergedEnv { localVars := ["ack_type"] } (updateEnv (fun _ ↦ 0) "ack_type" ackType)
        ctx "cnt" = ctx "cnt" := by simp
    rw [h1, h2, h3]
    exact hguard
  · simp [trMissionAck]

private theorem mavlinkRun_waypointPairs {n : ℕ} :
    ∀ (m start : ℕ) (ctx : Env),
      start + m ≤ n →
      ctx "cnt" = (n : ℤ) →
      ctx "curr" = (start : ℤ) →
      ∃ ctx',
        monitorRun mavlinkMonitor { stateId := stateLoopReq, ctx := ctx } (waypointPairs start m) =
          some { stateId := stateLoopReq, ctx := ctx' } ∧
        ctx' "cnt" = (n : ℤ) ∧
        ctx' "curr" = ((start + m : ℕ) : ℤ)
  | 0, start, ctx, _, hcnt, hcurr =>
    ⟨ctx, by simp [waypointPairs], hcnt, by simpa using hcurr⟩
  | m + 1, start, ctx, hle, hcnt, hcurr => by
    have hkn : (start : ℤ) < (n : ℤ) := by omega
    rcases mavlinkStep_waypoint_pair (Int.natCast_nonneg start) hkn hcnt hcurr with ⟨hreq, hitem⟩
    have hcnt' : updateEnv ctx "curr" ((start : ℤ) + 1) "cnt" = (n : ℤ) := by
      rw [updateEnv_ne _ (by decide)]
      exact hcnt
    have hcurr' : updateEnv ctx "curr" ((start : ℤ) + 1) "curr" = ((start + 1 : ℕ) : ℤ) := by
      simp
    rcases mavlinkRun_waypointPairs m (start + 1)
        (updateEnv ctx "curr" ((start : ℤ) + 1)) (by omega) hcnt' hcurr' with
      ⟨ctx', hrun, hcnt_f, hcurr_f⟩
    refine ⟨ctx', ?_, hcnt_f, ?_⟩
    · simp only [waypointPairs, monitorRun_cons, hreq, hitem]
      exact hrun
    · simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hcurr_f

private theorem monitorRun_append (M : SynthesizedMonitor) (cfg cfg₁ : MonitorConfig)
    (l₁ l₂ : List ObservedMsg) (h₁ : monitorRun M cfg l₁ = some cfg₁) :
    monitorRun M cfg (l₁ ++ l₂) = monitorRun M cfg₁ l₂ := by
  induction l₁ generalizing cfg with
  | nil =>
    simp only [monitorRun_nil, Option.some.injEq] at h₁
    subst h₁
    rfl
  | cons m rest ih =>
    simp only [List.cons_append, monitorRun_cons] at h₁ ⊢
    cases hstep : monitorStep M cfg m with
    | none => simp [hstep] at h₁
    | some mid =>
      simp only [hstep] at h₁
      exact ih mid h₁

/-- Joint intended-domain non-vacuity and functional completeness (`main.tex:183-199, 673`):
for every mission size `1 ≤ n < 65535`, the synthesized MAVLink monitor accepts the compliant
`n`-waypoint upload trace and reaches `STATE_END_3` with `cnt = curr = n`. -/
theorem mavlink_valid_mission_accepted {n : ℕ} (h1 : 1 ≤ n) (h2 : (n : ℤ) < missionItemLimit)
    (initCtx : Env) :
    ∃ finalCtx : Env,
      monitorRun mavlinkMonitor { stateId := stateIdle, ctx := initCtx } (validMissionTrace n) =
        some { stateId := stateEnd, ctx := finalCtx } ∧
      finalCtx "cnt" = (n : ℤ) ∧
      finalCtx "curr" = (n : ℤ) := by
  have hmc := mavlinkStep_missionCount (show (1 : ℤ) ≤ (n : ℤ) by omega) h2 initCtx
  let ctx₁ := updateEnv (updateEnv initCtx "curr" 0) "cnt" (n : ℤ)
  have hcnt₁ : ctx₁ "cnt" = (n : ℤ) := by simp [ctx₁]
  have hcurr₁ : ctx₁ "curr" = (0 : ℤ) := by simp [ctx₁]
  rcases mavlinkRun_waypointPairs n 0 ctx₁ (by omega) hcnt₁ hcurr₁ with
    ⟨ctx₂, hloop, hcnt₂, hcurr₂⟩
  have hack := mavlinkStep_ack_accept (ctx := ctx₂) (ackType := ackSuccess)
    (Or.inr (by simp [hcnt₂, hcurr₂]))
  refine ⟨ctx₂, ?_, hcnt₂, by simpa using hcurr₂⟩
  unfold validMissionTrace
  rw [List.cons_append, monitorRun_cons, hmc]
  dsimp only
  rw [monitorRun_append _ _ _ _ _ hloop]
  simp [hack]

/-- Explicit `N = 100` waypoint upload witness matching Section 5.1 (`main.tex:673`). -/
theorem mavlink_valid_100_waypoints_accepted (initCtx : Env) :
    ∃ finalCtx : Env,
      monitorRun mavlinkMonitor { stateId := stateIdle, ctx := initCtx } (validMissionTrace 100) =
        some { stateId := stateEnd, ctx := finalCtx } ∧
      finalCtx "cnt" = 100 ∧
      finalCtx "curr" = 100 :=
  mavlink_valid_mission_accepted (n := 100) (by decide) (by decide) initCtx

/-- ArduPilot stealthy attack rejection (`main.tex:198-203`): if the GCS declares `n` waypoints
(`1 ≤ n < 65535`) and only `k < n` items are transferred before `MISSION_ACK(SUCCESS)`, the
synthesized monitor rejects the trace (`monitorRun = none`). -/
theorem mavlink_stealthy_attack_rejected {n k : ℕ} (h1 : 1 ≤ n)
    (h2 : (n : ℤ) < missionItemLimit) (hkn : k < n) (initCtx : Env) :
    monitorRun mavlinkMonitor { stateId := stateIdle, ctx := initCtx }
      (stealthyTruncatedTrace n k) = none := by
  have hmc := mavlinkStep_missionCount (show (1 : ℤ) ≤ (n : ℤ) by omega) h2 initCtx
  let ctx₁ := updateEnv (updateEnv initCtx "curr" 0) "cnt" (n : ℤ)
  have hcnt₁ : ctx₁ "cnt" = (n : ℤ) := by simp [ctx₁]
  have hcurr₁ : ctx₁ "curr" = (0 : ℤ) := by simp [ctx₁]
  rcases mavlinkRun_waypointPairs k 0 ctx₁ (by omega) hcnt₁ hcurr₁ with
    ⟨ctx₂, hloop, hcnt₂, hcurr₂⟩
  unfold stealthyTruncatedTrace
  rw [List.cons_append, monitorRun_cons, hmc]
  dsimp only
  rw [monitorRun_append _ _ _ _ _ hloop]
  simp only [monitorRun_cons]
  have hnone : monitorStep mavlinkMonitor { stateId := stateLoopReq, ctx := ctx₂ }
      (msgMissionAck ackSuccess) = none := by
    rw [Option.eq_none_iff_forall_ne_some]
    intro cfg' hstep
    rw [mavlinkStep_iff, irFlatLTS_tr_iff, irLTS_tr_msg_iff] at hstep
    rcases hstep with ⟨s, hs, hid, t, ht, _, hlbl, hguard, _, _⟩
    simp only [mavlinkFlatIR, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl
    · simp [stateIdle, stateLoopReq] at hid
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl
      · simp [trMissionRequest, msgMissionAck] at hlbl
      · simp only [trMissionAck, missionAckGuard, msgMissionAck, evalRefProp_or, evalRefProp_rel,
          evalArith_var, evalArith_const, evalRelOp_eq, Bool.or_eq_true,
          decide_eq_true_eq] at hguard
        have h1' : mergedEnv { localVars := ["ack_type"] }
            (updateEnv (fun _ ↦ 0) "ack_type" ackSuccess) ctx₂ "ack_type" = ackSuccess := by
          simp
        have h2' : mergedEnv { localVars := ["ack_type"] }
            (updateEnv (fun _ ↦ 0) "ack_type" ackSuccess) ctx₂ "curr" = ctx₂ "curr" := by simp
        have h3' : mergedEnv { localVars := ["ack_type"] }
            (updateEnv (fun _ ↦ 0) "ack_type" ackSuccess) ctx₂ "cnt" = ctx₂ "cnt" := by simp
        rw [h1', h2', h3', hcnt₂, hcurr₂] at hguard
        rcases hguard with herr | heq
        · simp [ackSuccess, ackError] at herr
        · omega
    · simp [stateLoopItem, stateLoopReq] at hid
    · simp [stateEnd, stateLoopReq] at hid
  rw [hnone]

/-- Out-of-order sequence rejection (`main.tex:199, 287`): requesting a waypoint with sequence
number `seq ≠ curr` at `STATE_LOOP_REQ_1` is rejected by the synthesized monitor. -/
theorem mavlink_out_of_order_rejected {ctx : Env} {seq : ℤ} (hne : seq ≠ ctx "curr") :
    monitorStep mavlinkMonitor { stateId := stateLoopReq, ctx := ctx }
      (msgMissionRequest seq) = none := by
  rw [Option.eq_none_iff_forall_ne_some]
  intro cfg' hstep
  rw [mavlinkStep_iff, irFlatLTS_tr_iff, irLTS_tr_msg_iff] at hstep
  rcases hstep with ⟨s, hs, hid, t, ht, _, hlbl, hguard, _, _⟩
  simp only [mavlinkFlatIR, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl
  · simp [stateIdle, stateLoopReq] at hid
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · simp only [trMissionRequest, missionRequestGuard, msgMissionRequest, evalRefProp_and,
        evalRefProp_rel, evalArith_var, evalRelOp_eq, Bool.and_eq_true, decide_eq_true_eq] at hguard
      have h1 : mergedEnv { localVars := ["req_seq"] }
          (updateEnv (fun _ ↦ 0) "req_seq" seq) ctx "req_seq" = seq := by simp
      have h2 : mergedEnv { localVars := ["req_seq"] }
          (updateEnv (fun _ ↦ 0) "req_seq" seq) ctx "curr" = ctx "curr" := by simp
      rw [h1, h2] at hguard
      exact hne hguard.1
    · simp [trMissionAck, msgMissionRequest] at hlbl
  · simp [stateLoopItem, stateLoopReq] at hid
  · simp [stateEnd, stateLoopReq] at hid

/-- Early error acknowledgement acceptance (`main.tex:195, 289`): even after transferring only
`k < n` items, `MISSION_ACK(ERROR)` is accepted and transitions cleanly to `STATE_END_3`. -/
theorem mavlink_early_error_ack_accepted {n k : ℕ} (h1 : 1 ≤ n)
    (h2 : (n : ℤ) < missionItemLimit) (hkn : k < n) (initCtx : Env) :
    ∃ finalCtx : Env,
      monitorRun mavlinkMonitor { stateId := stateIdle, ctx := initCtx }
        (msgMissionCount (n : ℤ) :: waypointPairs 0 k ++ [msgMissionAck ackError]) =
        some { stateId := stateEnd, ctx := finalCtx } := by
  have hmc := mavlinkStep_missionCount (show (1 : ℤ) ≤ (n : ℤ) by omega) h2 initCtx
  let ctx₁ := updateEnv (updateEnv initCtx "curr" 0) "cnt" (n : ℤ)
  have hcnt₁ : ctx₁ "cnt" = (n : ℤ) := by simp [ctx₁]
  have hcurr₁ : ctx₁ "curr" = (0 : ℤ) := by simp [ctx₁]
  rcases mavlinkRun_waypointPairs k 0 ctx₁ (by omega) hcnt₁ hcurr₁ with
    ⟨ctx₂, hloop, _, _⟩
  have hack := mavlinkStep_ack_accept (ctx := ctx₂) (ackType := ackError) (Or.inl rfl)
  refine ⟨ctx₂, ?_⟩
  rw [List.cons_append, monitorRun_cons, hmc]
  dsimp only
  rw [monitorRun_append _ _ _ _ _ hloop]
  simp [hack]

/-! ### Figure 2 (`main.tex:284`) vs. Listing 2 (`main.tex:389`) Loop-Bound Formalization Note -/

private theorem mavlinkFig2Step_iff (cfg cfg' : MonitorConfig) (m : ObservedMsg) :
    monitorStep mavlinkMonitorFig2 cfg m = some cfg' ↔
      (irFlatLTS mavlinkFlatIRFig2).Tr cfg m cfg' :=
  monitorStep_eq_some_iff_irFlatLTS mavlinkFlatIRFig2_props.1
    ((checkGraphUniqueLabels_eq_true_iff _).mpr mavlinkFlatIRFig2_props.2.1.uniqueLabels)
    ((checkValid_eq_true_iff _).mpr mavlinkFlatIRFig2_props.2.1.valid)
    mavlinkFlatIRFig2_props.2.2 cfg cfg' m

private def fig2LoopInv (cfg : MonitorConfig) : Prop :=
  cfg.stateId = stateLoopReq → cfg.ctx "curr" < cfg.ctx "cnt"

private theorem fig2LoopInv_trInv :
    (monitorLTS mavlinkMonitorFig2).TrInv fig2LoopInv := by
  intro cfg m cfg' htr _
  rw [monitorLTS_tr_iff, mavlinkFig2Step_iff, irFlatLTS_tr_iff, irLTS_tr_msg_iff] at htr
  rcases htr with ⟨s, hs, _, t, ht, _, _, hguard, hst, hctx⟩
  intro hreq
  simp only [mavlinkFlatIRFig2, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl
  · simp only [List.mem_singleton] at ht; subst ht
    simp only [trMissionCount, missionCountGuard, evalRefProp_and, evalRefProp_rel,
      evalArith_var, evalArith_const, evalRelOp_ge, evalRelOp_lt, Bool.and_eq_true,
      decide_eq_true_eq] at hguard
    have h1 : mergedEnv { localVars := ["cnt"] } m.payload cfg.ctx "cnt" = m.payload "cnt" := by
      simp
    rw [h1] at hguard
    have hcnt' : cfg'.ctx "cnt" = m.payload "cnt" := by
      rw [hctx]
      simp [trMissionCount]
    have hcurr' : cfg'.ctx "curr" = 0 := by
      rw [hctx]
      simp [trMissionCount]
    rw [hcnt', hcurr']
    omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · rw [hst] at hreq
      simp [trMissionRequest, stateLoopItem, stateLoopReq] at hreq
    · rw [hst] at hreq
      simp [trMissionAck, stateEnd, stateLoopReq] at hreq
  · simp only [List.mem_singleton] at ht; subst ht
    simp only [trMissionItemFig2, missionItemGuard, fig2MuGuard, RefProp.subst_and,
      RefProp.subst_rel, ArithExpr.subst_var, ArithExpr.subst_const, ↓reduceIte,
      show ("cnt" : String) ≠ "curr" by decide, evalRefProp_and, evalRefProp_rel,
      evalArith_binOp, evalArith_var, evalArith_const, evalArithOp_add, evalRelOp_eq,
      evalRelOp_lt, evalRelOp_ge, Bool.and_eq_true, decide_eq_true_eq] at hguard
    have hcurr_m : mergedEnv { localVars := ["item_seq"] } m.payload cfg.ctx "curr" =
        cfg.ctx "curr" := by simp
    have hcnt_m : mergedEnv { localVars := ["item_seq"] } m.payload cfg.ctx "cnt" =
        cfg.ctx "cnt" := by simp
    have hstrict : cfg.ctx "curr" + 1 < cfg.ctx "cnt" := by
      simpa [hcurr_m, hcnt_m] using hguard.2.2
    have hcurr' : cfg'.ctx "curr" = cfg.ctx "curr" + 1 := by
      rw [hctx]
      simp [trMissionItemFig2]
    have hcnt' : cfg'.ctx "cnt" = cfg.ctx "cnt" := by
      rw [hctx]
      simp [trMissionItemFig2]
    rw [hcurr', hcnt']
    exact hstrict
  · cases ht

/-- Formalization Note witness (`main.tex:284` vs. `main.tex:389`): under Figure 2's strict
`μ`-binder refinement `0 ≤ curr ∧ curr < cnt`, NO message trace starting from `STATE_IDLE_0` can
ever accept `MISSION_ACK(SUCCESS)` (`ack_type = ackSuccess`), because the strict binder maintains
`curr < cnt` at `STATE_LOOP_REQ_1` and prevents reaching `curr = cnt`. Listing 2 (`main.tex:389`)
resolves this by relaxing the binder to `0 ≤ curr ∧ curr ≤ cnt`, as verified in
`mavlink_valid_mission_accepted`. -/
theorem mavlinkFig2_success_ack_unreachable (initCtx : Env) (prefixMsgs : List ObservedMsg)
    (cfgMid cfgEnd : MonitorConfig)
    (hprefix : monitorRun mavlinkMonitorFig2 { stateId := stateIdle, ctx := initCtx } prefixMsgs =
      some cfgMid)
    (hack : monitorStep mavlinkMonitorFig2 cfgMid (msgMissionAck ackSuccess) = some cfgEnd) :
    False := by
  have hmTr : (monitorLTS mavlinkMonitorFig2).MTr { stateId := stateIdle, ctx := initCtx }
      prefixMsgs cfgMid := (monitorRun_eq_some_iff_mTr _ _ _ _).mp hprefix
  have hinit : fig2LoopInv { stateId := stateIdle, ctx := initCtx } := by
    intro h
    simp [stateIdle, stateLoopReq] at h
  have hinv : fig2LoopInv cfgMid :=
    Cslib.LTS.mtrInv_of_trInv fig2LoopInv_trInv _ _ _ hmTr hinit
  rw [mavlinkFig2Step_iff, irFlatLTS_tr_iff, irLTS_tr_msg_iff] at hack
  rcases hack with ⟨s, hs, hid, t, ht, _, hlbl, hguard, _, _⟩
  simp only [mavlinkFlatIRFig2, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl
  · simp only [List.mem_singleton] at ht; subst ht
    simp [trMissionCount, msgMissionAck] at hlbl
  · have hlt : cfgMid.ctx "curr" < cfgMid.ctx "cnt" := hinv hid.symm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · simp [trMissionRequest, msgMissionAck] at hlbl
    · simp only [trMissionAck, missionAckGuard, msgMissionAck, evalRefProp_or, evalRefProp_rel,
        evalArith_var, evalArith_const, evalRelOp_eq, Bool.or_eq_true, decide_eq_true_eq] at hguard
      have h1 : mergedEnv { localVars := ["ack_type"] }
          (updateEnv (fun _ ↦ 0) "ack_type" ackSuccess) cfgMid.ctx "ack_type" = ackSuccess := by
        simp
      have h2 : mergedEnv { localVars := ["ack_type"] }
          (updateEnv (fun _ ↦ 0) "ack_type" ackSuccess) cfgMid.ctx "curr" = cfgMid.ctx "curr" := by
        simp
      have h3 : mergedEnv { localVars := ["ack_type"] }
          (updateEnv (fun _ ↦ 0) "ack_type" ackSuccess) cfgMid.ctx "cnt" = cfgMid.ctx "cnt" := by
        simp
      rw [h1, h2, h3] at hguard
      rcases hguard with herr | heq
      · simp [ackSuccess, ackError] at herr
      · omega
  · simp only [List.mem_singleton] at ht; subst ht
    simp [trMissionItemFig2, msgMissionAck] at hlbl
  · cases ht

end Papers.arxiv_2604_03886
