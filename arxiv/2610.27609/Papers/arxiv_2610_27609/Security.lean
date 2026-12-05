module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Wilton Kim, Van Long Phuoc Pham, Stanislav Kruglik, Han Mao Kiah,
"Big Secrets Small Shares: Revisiting Secure Multi-Party Computation",
arXiv:2610.27609 (v1), https://arxiv.org/abs/2610.27609.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Data.Fintype.Pi
public import Papers.arxiv_2610_27609.Coupling

/-!
# Full Two-Phase Simulation and Perfect Security (Section V.A)

This module constructs the end-to-end two-phase adversary joint view (`realFullProtocolView`),
the ideal-world simulator (`simulatorFullView`) receiving only corrupted inputs $\boldsymbol{x}_T$
and public circuit outputs $\boldsymbol{y}$, and proves that the coupling bijection
`fullSimulatorRandomnessEquiv` from `Coupling.lean` preserves every field of
`FullProtocolJointView` — corrupted dealers' internal preprocessing tapes, all preprocessing
messages received by $T$, corrupted input parties' noises, coalition wire shares, full per-gate
online transcripts (including all $n$ messages sent to $P_{\mathsf{king}}$, interpolated
polynomials, return shares, and $P_{\mathsf{king}}$'s resharing noises), and full output opening
share vectors — establishing `fullProtocol_isPerfectlySimulatable` (`IsPerfectlySimulatableOwned`)
and `fullProtocol_isPerfectlySimulatable_perParty` (`IsPerfectlySimulatable`).
-/

namespace Papers.arxiv_2610_27609

open scoped Polynomial Papers.arxiv_2610_27609

public section

/-! ### 1. Real Two-Phase Joint View and Ideal Simulator (Sections IV.B–C & V.A) -/

section RealAndSimulatedViews
variable {B : Type*} [Field B]

/-- Actual per-gate online transcript observed during execution of multiplication gate `g`,
computed directly from `protocolWireShare`, `multGateStep1U`/`V`, `Lagrange.interpolate`,
`reconstructCompact`, `multGateStep3W`, `atomicShare`, and `compactShare` (Section IV.C). -/
noncomputable def realGateTranscript {n : ℕ} {F : Polynomial B} {ℓ_I C ℓ_O : ℕ}
    (ckt : StraightLineCircuit F ℓ_I C ℓ_O) (e : ℕ) (α : Fin n → B)
    (rand : CircuitRandomness F ℓ_I C) (inputs : Fin ℓ_I → AdjoinRoot F)
    (T : Finset (Fin n)) (g : Fin C) : ProtocolGateTranscript B T :=
  let gate := ckt.gate g
  let gr := rand.gateRand g
  let prevShares : Fin (ℓ_I + g.1) → Fin n → B := fun u ↦
    protocolWireShare ckt e α rand inputs ⟨u.1, by omega⟩
  let uMsg := multGateStep1U F e α gate.s gate.S gate.sCoeff prevShares
    gr.pair₁.r gr.pair₁.ρ gr.pair₁.Z
  let vMsg := multGateStep1V F e α gate.t gate.R gate.tCoeff prevShares
    gr.pair₂.r gr.pair₂.ρ gr.pair₂.Z
  let polyU := Lagrange.interpolate Finset.univ α uMsg
  let polyV := Lagrange.interpolate Finset.univ α vMsg
  let U := reconstructCompact F e Finset.univ α uMsg
  let V := reconstructCompact F e Finset.univ α vMsg
  let wMsg := multGateStep3W F e α U gr.zU gr.pair₁.r gr.pair₁.z
    V gr.zV gr.pair₂.r gr.pair₂.z gr.pair₃.r gr.pair₃.ρ gr.pair₃.Z
  let polyW := Lagrange.interpolate Finset.univ α wMsg
  let W_val := reconstructCompact F e Finset.univ α wMsg
  { preprocShares₁ :=
      (fun j ↦ atomicShare F e α gr.pair₁.r gr.pair₁.z j.1,
       fun j ↦ compactShare F e α gr.pair₁.r gr.pair₁.ρ gr.pair₁.Z j.1)
    preprocShares₂ :=
      (fun j ↦ atomicShare F e α gr.pair₂.r gr.pair₂.z j.1,
       fun j ↦ compactShare F e α gr.pair₂.r gr.pair₂.ρ gr.pair₂.Z j.1)
    preprocShares₃ :=
      (fun j ↦ atomicShare F e α gr.pair₃.r gr.pair₃.z j.1,
       fun j ↦ compactShare F e α gr.pair₃.r gr.pair₃.ρ gr.pair₃.Z j.1)
    step1MsgU := uMsg
    step1MsgV := vMsg
    openedPolyU := polyU
    openedPolyV := polyV
    step2ReturnShares := (atomicShare F e α U gr.zU, atomicShare F e α V gr.zV)
    step3MsgW := wMsg
    openedPolyW := polyW
    step4ReturnShares := atomicShare F e α W_val gr.zW
    kingNoises := (gr.zU, gr.zV, gr.zW) }

/-- Full real-world two-phase adversary joint view $\mathsf{View}^\pi_T(\boldsymbol{x})$ for a
corrupted coalition $T \subseteq [n]$ (which may include $P_{\mathsf{king}}$), executing all $b$
preprocessing batches via Vandermonde extraction followed by full online circuit evaluation
(Sections IV.B–C & V.A). -/
noncomputable def realFullProtocolView {n e d b m ℓ_I C ℓ_O : ℕ} {F : Polynomial B}
    (ckt : StraightLineCircuit F ℓ_I C ℓ_O) (α : Fin n → B) (hm : 0 < m)
    (hcap : 3 * C ≤ b * m) (owner : Fin ℓ_I → Fin n) (T : Finset (Fin n))
    (inputs : Fin ℓ_I → AdjoinRoot F) (tape : FullProtocolTape F e d n b ℓ_I C) :
    FullProtocolJointView F e d b ℓ_I C ℓ_O owner T :=
  let rand := assembleCircuitRandomness F α hm hcap tape.1 tape.2
  { corruptedPreprocRand := fun r j ↦ tape.1 r j.1
    preprocRecvMsgs := fun r i j ↦
      (atomicShare F e α (tape.1 r i).1 (tape.1 r i).2.1.1 j.1,
       compactShare F e α (tape.1 r i).1 (tape.1 r i).2.2.1.1 (tape.1 r i).2.2.2.1 j.1)
    corruptedInputNoise := fun i ↦ (tape.2.1 i.1).1
    coalitionWireShares := fun w j ↦ protocolWireShare ckt e α rand inputs w j.1
    gateTranscripts := fun g ↦ realGateTranscript ckt e α rand inputs T g
    outputOpeningShares := fun o ↦
      protocolWireShare ckt e α rand inputs (ckt.outputWire o) }

/-- Simulator's dummy input assignment: retain corrupted parties' inputs $\boldsymbol{x}_T$ and set
every honest party's input to $0 \in \mathbb{F}$ (Section V.A, line 372). -/
noncomputable def simOwnedInput {n ℓ_I : ℕ} {F : Polynomial B} (owner : Fin ℓ_I → Fin n)
    (T : Finset (Fin n)) (x_T : {i : Fin ℓ_I // owner i ∈ T} → AdjoinRoot F) :
    Fin ℓ_I → AdjoinRoot F :=
  fun i ↦ if h : owner i ∈ T then x_T ⟨i, h⟩ else 0

@[simp] lemma simOwnedInput_agree {n ℓ_I : ℕ} {F : Polynomial B} (owner : Fin ℓ_I → Fin n)
    (T : Finset (Fin n)) (inputs : Fin ℓ_I → AdjoinRoot F) {i : Fin ℓ_I} (hi : owner i ∈ T) :
    simOwnedInput owner T (restrictOwnedInputs owner T inputs) i = inputs i := by
  simp [simOwnedInput, restrictOwnedInputs_apply, hi]

/-- Ideal-world simulator $\mathcal{S}(T, \boldsymbol{x}_T, \boldsymbol{y})$ (Section V.A,
line 372): runs the full two-phase protocol honestly on `simOwnedInput owner T x_T`, then adjusts
the output opening shares on each output wire $o$ by $L_T(y_o - y'_o)(\alpha_i)$. Notice that
`simulatorFullView` depends strictly on $(x_T, y, \text{tape})$ and never on honest inputs. -/
noncomputable def simulatorFullView {n e d b m ℓ_I C ℓ_O : ℕ} {F : Polynomial B}
    (ckt : StraightLineCircuit F ℓ_I C ℓ_O) {α : Fin n → B} (hα_inj : Function.Injective α)
    (hα_ne : ∀ i, α i ≠ 0) (hm : 0 < m) (hcap : 3 * C ≤ b * m)
    (owner : Fin ℓ_I → Fin n) (T : Finset (Fin n))
    (x_T : {i : Fin ℓ_I // owner i ∈ T} → AdjoinRoot F) (y : Fin ℓ_O → AdjoinRoot F)
    (tape : FullProtocolTape F e d n b ℓ_I C) :
    FullProtocolJointView F e d b ℓ_I C ℓ_O owner T :=
  let simIn := simOwnedInput owner T x_T
  let base := realFullProtocolView ckt α hm hcap owner T simIn tape
  { base with
    outputOpeningShares := fun o i ↦
      base.outputOpeningShares o i +
        (canonicalLift F e T hα_inj hα_ne (y o - ckt.evalOutput simIn o)).eval (α i) }

end RealAndSimulatedViews

/-! ### 2. Wire Invariant, View Equality, and Perfect Simulation (Section V.A) -/

section PerfectSecurity
variable {B : Type*} [Field B]

/-- Characterize the three extracted matched pairs of gate `g` under `fullSimulatorRandomnessEquiv`
directly in terms of `matchedSharingPairCoupling`. -/
private lemma coupled_gate_pairs {n e d b m ℓ_I C ℓ_O : ℕ} {F : Polynomial B}
    (hF : F.Monic) (hF_deg : F.natDegree = e) (he : 1 ≤ e) (hd : 2 * e - 1 ≤ d)
    (ckt : StraightLineCircuit F ℓ_I C ℓ_O) {T : Finset (Fin n)}
    (hT : T.card ≤ d - (2 * e - 1) + 1) (hTm : T.card + m ≤ n)
    {α : Fin n → B} (hα_inj : Function.Injective α) (hα_ne : ∀ i, α i ≠ 0)
    (hm : 0 < m) (hcap : 3 * C ≤ b * m)
    (realIn simIn : Fin ℓ_I → AdjoinRoot F) (tape : FullProtocolTape F e d n b ℓ_I C)
    (g : Fin C) :
    let tape' := fullSimulatorRandomnessEquiv hF hF_deg he hd ckt hT hTm hα_inj hα_ne hm hcap
      realIn simIn tape
    let randReal := assembleCircuitRandomness F α hm hcap tape'.1 tape'.2
    let randSim := assembleCircuitRandomness F α hm hcap tape.1 tape.2
    let gate := ckt.gate g
    let aReal := gate.evalLeft (fun u ↦ ckt.evalWire realIn ⟨u.1, by omega⟩)
    let aSim := gate.evalLeft (fun u ↦ ckt.evalWire simIn ⟨u.1, by omega⟩)
    let bReal := gate.evalRight (fun u ↦ ckt.evalWire realIn ⟨u.1, by omega⟩)
    let bSim := gate.evalRight (fun u ↦ ckt.evalWire simIn ⟨u.1, by omega⟩)
    let fASim := atomicPoly F e aSim ((randSim.gateRand g).zU - (randSim.gateRand g).pair₁.z)
    let fBSim := atomicPoly F e bSim ((randSim.gateRand g).zV - (randSim.gateRand g).pair₂.z)
    let fAReal := fASim + canonicalLift F e T hα_inj hα_ne (aReal - aSim)
    let fBReal := fBSim + canonicalLift F e T hα_inj hα_ne (bReal - bSim)
    (randReal.gateRand g).pair₁ =
      matchedSharingPairCoupling F e T hα_inj hα_ne
        (affineDiffPoly F e T hα_inj hα_ne ckt (Nat.le_of_lt g.2) realIn simIn
          gate.S gate.sCoeff) 0 (randSim.gateRand g).pair₁ ∧
    (randReal.gateRand g).pair₂ =
      matchedSharingPairCoupling F e T hα_inj hα_ne
        (affineDiffPoly F e T hα_inj hα_ne ckt (Nat.le_of_lt g.2) realIn simIn
          gate.R gate.tCoeff) 0 (randSim.gateRand g).pair₂ ∧
    (randReal.gateRand g).pair₃ =
      matchedSharingPairCoupling F e T hα_inj hα_ne
        (fASim * fBSim) (fAReal * fBReal) (randSim.gateRand g).pair₃ := by
  dsimp only
  have hcongr : ∀ {x y : matchedPolySubmodule F e d}, x.1 = y.1 →
      (matchedPolyEquiv hF hF_deg he hd).symm x =
      (matchedPolyEquiv hF hF_deg he hd).symm y :=
    fun h ↦ congrArg _ (Subtype.ext h)
  refine ⟨?_, ?_, ?_⟩
  · rw [assembleCircuitRandomness_pair₁, assembleCircuitRandomness_pair₁,
      fullSimulatorRandomnessEquiv_fst, extract_couplePreprocTape]
    have hsh := preprocSlotShift_eq_slot0 ckt T hα_inj hα_ne hm hcap realIn simIn tape.1 tape.2 g
    rw [hcongr (y := ⟨couplingShiftPolyPair F e T hα_inj hα_ne
        (affineDiffPoly F e T hα_inj hα_ne ckt (Nat.le_of_lt g.2) realIn simIn
          (ckt.gate g).S (ckt.gate g).sCoeff) 0,
      ((mem_boundedJointEvalKernel_iff F e d α T _).mp
        (couplingShiftPolyPair_mem_boundedKernel hF hF_deg he hd hT hα_inj hα_ne
          (affineDiffPoly_mem_degreeLT hF hF_deg he hd hT hα_inj hα_ne ckt _ realIn simIn
            (ckt.gate g).S (ckt.gate g).sCoeff)
          (Submodule.zero_mem _)
          (by rw [evalOnCoalition_affineDiffPoly, evalOnCoalition_zero]))).1⟩) hsh]
    exact toPair_add_couplingShift hF hF_deg he hd hT hα_inj hα_ne
      (affineDiffPoly_mem_degreeLT hF hF_deg he hd hT hα_inj hα_ne ckt _ realIn simIn
        (ckt.gate g).S (ckt.gate g).sCoeff)
      (Submodule.zero_mem _)
      (by rw [evalOnCoalition_affineDiffPoly, evalOnCoalition_zero]) _
  · rw [assembleCircuitRandomness_pair₂, assembleCircuitRandomness_pair₂,
      fullSimulatorRandomnessEquiv_fst, extract_couplePreprocTape]
    have hsh := preprocSlotShift_eq_slot1 ckt T hα_inj hα_ne hm hcap realIn simIn tape.1 tape.2 g
    rw [hcongr (y := ⟨couplingShiftPolyPair F e T hα_inj hα_ne
        (affineDiffPoly F e T hα_inj hα_ne ckt (Nat.le_of_lt g.2) realIn simIn
          (ckt.gate g).R (ckt.gate g).tCoeff) 0,
      ((mem_boundedJointEvalKernel_iff F e d α T _).mp
        (couplingShiftPolyPair_mem_boundedKernel hF hF_deg he hd hT hα_inj hα_ne
          (affineDiffPoly_mem_degreeLT hF hF_deg he hd hT hα_inj hα_ne ckt _ realIn simIn
            (ckt.gate g).R (ckt.gate g).tCoeff)
          (Submodule.zero_mem _)
          (by rw [evalOnCoalition_affineDiffPoly, evalOnCoalition_zero]))).1⟩) hsh]
    exact toPair_add_couplingShift hF hF_deg he hd hT hα_inj hα_ne
      (affineDiffPoly_mem_degreeLT hF hF_deg he hd hT hα_inj hα_ne ckt _ realIn simIn
        (ckt.gate g).R (ckt.gate g).tCoeff)
      (Submodule.zero_mem _)
      (by rw [evalOnCoalition_affineDiffPoly, evalOnCoalition_zero]) _
  · rw [assembleCircuitRandomness_pair₃, assembleCircuitRandomness_pair₃,
      fullSimulatorRandomnessEquiv_fst, extract_couplePreprocTape]
    set gate := ckt.gate g
    set randSim := assembleCircuitRandomness F α hm hcap tape.1 tape.2
    set aReal := gate.evalLeft (fun u ↦ ckt.evalWire realIn ⟨u.1, by omega⟩)
    set aSim := gate.evalLeft (fun u ↦ ckt.evalWire simIn ⟨u.1, by omega⟩)
    set bReal := gate.evalRight (fun u ↦ ckt.evalWire realIn ⟨u.1, by omega⟩)
    set bSim := gate.evalRight (fun u ↦ ckt.evalWire simIn ⟨u.1, by omega⟩)
    set fASim := atomicPoly F e aSim ((randSim.gateRand g).zU - (randSim.gateRand g).pair₁.z)
    set fBSim := atomicPoly F e bSim ((randSim.gateRand g).zV - (randSim.gateRand g).pair₂.z)
    set fAReal := fASim + canonicalLift F e T hα_inj hα_ne (aReal - aSim)
    set fBReal := fBSim + canonicalLift F e T hα_inj hα_ne (bReal - bSim)
    have hsh :
        preprocSlotShift ckt T hα_inj hα_ne hm hcap realIn simIn tape.1 tape.2
          ⟨(3 * g.1 + 2) / m, (Nat.div_lt_iff_lt_mul hm).2 (lt_of_lt_of_le (by omega) hcap)⟩
          ⟨(3 * g.1 + 2) % m, Nat.mod_lt _ hm⟩ =
        couplingShiftPolyPair F e T hα_inj hα_ne (fASim * fBSim) (fAReal * fBReal) := by
      have h0 := preprocSlotShift_eq_slot2 ckt T hα_inj hα_ne hm hcap realIn simIn tape.1 tape.2 g
      dsimp only at h0
      rw [h0]
      congr 1 <;> [congr 1; congr 1] <;>
        simp only [fASim, fBSim, fAReal, fBReal, randSim, assembleCircuitRandomness_zU,
          assembleCircuitRandomness_zV, assembleCircuitRandomness_pair₁,
          assembleCircuitRandomness_pair₂, preprocSlotTape_def] <;> rfl
    have hrandSim_valid := assembleCircuitRandomness_valid F α hm hcap tape.1 tape.2
    have hfA_sim_deg : fASim ∈ Polynomial.degreeLT B (d + 1) :=
      atomicPoly_mem_degreeLT hF hF_deg hd _
        (Submodule.sub_mem _ (hrandSim_valid.2 g).2.2.2.1 (hrandSim_valid.2 g).1.1)
    have hfB_sim_deg : fBSim ∈ Polynomial.degreeLT B (d + 1) :=
      atomicPoly_mem_degreeLT hF hF_deg hd _
        (Submodule.sub_mem _ (hrandSim_valid.2 g).2.2.2.2.1 (hrandSim_valid.2 g).2.1.1)
    have hfA_real_deg : fAReal ∈ Polynomial.degreeLT B (d + 1) :=
      Submodule.add_mem _ hfA_sim_deg (canonicalLift_mem_degreeLT hF hF_deg hd hT hα_inj hα_ne _)
    have hfB_real_deg : fBReal ∈ Polynomial.degreeLT B (d + 1) :=
      Submodule.add_mem _ hfB_sim_deg (canonicalLift_mem_degreeLT hF hF_deg hd hT hα_inj hα_ne _)
    have hE_prod : evalOnCoalition α T (fASim * fBSim) = evalOnCoalition α T (fAReal * fBReal) :=
      evalOnCoalition_mul_eq α T
        (by rw [evalOnCoalition_add, evalOnCoalition_canonicalLift, add_zero])
        (by rw [evalOnCoalition_add, evalOnCoalition_canonicalLift, add_zero])
    rw [hcongr (y := ⟨couplingShiftPolyPair F e T hα_inj hα_ne (fASim * fBSim) (fAReal * fBReal),
      ((mem_boundedJointEvalKernel_iff F e d α T _).mp
        (couplingShiftPolyPair_mem_boundedKernel hF hF_deg he hd hT hα_inj hα_ne
          (mul_mem_degreeLT_two_mul_add_one hfA_sim_deg hfB_sim_deg)
          (mul_mem_degreeLT_two_mul_add_one hfA_real_deg hfB_real_deg)
          hE_prod)).1⟩) hsh]
    exact toPair_add_couplingShift hF hF_deg he hd hT hα_inj hα_ne
      (mul_mem_degreeLT_two_mul_add_one hfA_sim_deg hfB_sim_deg)
      (mul_mem_degreeLT_two_mul_add_one hfA_real_deg hfB_real_deg) hE_prod _

/-- **Global Wire Invariant (Eq. 11)** under the two-phase coupling bijection: on every wire
$w \in [\ell_I + \mathcal{C}]$, $f_{\mathrm{real}, w}(X) - f_{\mathrm{sim}, w}(X) =
L_T(a_{\mathrm{real}, w} - a_{\mathrm{sim}, w})(X)$. -/
theorem coupled_wireInvariant {n e d b m ℓ_I C ℓ_O : ℕ} {F : Polynomial B}
    (hF : F.Monic) (hF_deg : F.natDegree = e) (he : 1 ≤ e) (hd : 2 * e - 1 ≤ d)
    (ckt : StraightLineCircuit F ℓ_I C ℓ_O) {T : Finset (Fin n)}
    (hT : T.card ≤ d - (2 * e - 1) + 1) (hTm : T.card + m ≤ n)
    {α : Fin n → B} (hα_inj : Function.Injective α) (hα_ne : ∀ i, α i ≠ 0)
    (hm : 0 < m) (hcap : 3 * C ≤ b * m)
    (realIn simIn : Fin ℓ_I → AdjoinRoot F) (tape : FullProtocolTape F e d n b ℓ_I C)
    (w : Fin (ℓ_I + C)) :
    let tape' := fullSimulatorRandomnessEquiv hF hF_deg he hd ckt hT hTm hα_inj hα_ne hm hcap
      realIn simIn tape
    let randReal := assembleCircuitRandomness F α hm hcap tape'.1 tape'.2
    let randSim := assembleCircuitRandomness F α hm hcap tape.1 tape.2
    WireInvariant F e T hα_inj hα_ne
      (atomicPoly F e (ckt.evalWire realIn w) (protocolWireNoise randReal w))
      (atomicPoly F e (ckt.evalWire simIn w) (protocolWireNoise randSim w))
      (ckt.evalWire realIn w) (ckt.evalWire simIn w) := by
  dsimp only
  rw [wireInvariant_atomicPoly_iff]
  by_cases hlt : w.1 < ℓ_I
  · rw [protocolWireNoise_of_lt _ w hlt, protocolWireNoise_of_lt _ w hlt,
      ckt.evalWire_of_lt realIn w hlt, ckt.evalWire_of_lt simIn w hlt,
      assembleCircuitRandomness_inputNoise, assembleCircuitRandomness_inputNoise,
      fullSimulatorRandomnessEquiv_snd, coupleOnlineTape_fst, add_sub_cancel_left]
  · rw [protocolWireNoise_of_ge _ w hlt, protocolWireNoise_of_ge _ w hlt,
      ckt.evalWire_of_ge realIn w hlt, ckt.evalWire_of_ge simIn w hlt]
    set g : Fin C := ⟨w.1 - ℓ_I, by omega⟩
    have hp3 := (coupled_gate_pairs hF hF_deg he hd ckt hT hTm hα_inj hα_ne hm hcap
      realIn simIn tape g).2.2
    have hzW :
        ((assembleCircuitRandomness F α hm hcap
          (fullSimulatorRandomnessEquiv hF hF_deg he hd ckt hT hTm hα_inj hα_ne hm hcap
            realIn simIn tape).1
          (fullSimulatorRandomnessEquiv hF hF_deg he hd ckt hT hTm hα_inj hα_ne hm hcap
            realIn simIn tape).2).gateRand g).zW =
        ((assembleCircuitRandomness F α hm hcap tape.1 tape.2).gateRand g).zW := by
      rw [assembleCircuitRandomness_zW, assembleCircuitRandomness_zW,
        fullSimulatorRandomnessEquiv_snd, coupleOnlineTape_snd]
    have hz3 := congrArg MatchedSharingPair.z hp3
    rw [matchedSharingPairCoupling_z] at hz3
    set gate := ckt.gate g
    set randSim := assembleCircuitRandomness F α hm hcap tape.1 tape.2
    set aReal := gate.evalLeft (fun u ↦ ckt.evalWire realIn ⟨u.1, by omega⟩)
    set aSim := gate.evalLeft (fun u ↦ ckt.evalWire simIn ⟨u.1, by omega⟩)
    set bReal := gate.evalRight (fun u ↦ ckt.evalWire realIn ⟨u.1, by omega⟩)
    set bSim := gate.evalRight (fun u ↦ ckt.evalWire simIn ⟨u.1, by omega⟩)
    set fASim := atomicPoly F e aSim ((randSim.gateRand g).zU - (randSim.gateRand g).pair₁.z)
    set fBSim := atomicPoly F e bSim ((randSim.gateRand g).zV - (randSim.gateRand g).pair₂.z)
    set fAReal := fASim + canonicalLift F e T hα_inj hα_ne (aReal - aSim)
    set fBReal := fBSim + canonicalLift F e T hα_inj hα_ne (bReal - bSim)
    have hdec_sim : decodePoly F e (fASim * fBSim) = aSim * bSim :=
      decodePoly_atomicPoly_mul hF hF_deg he _ _ _ _
    have hfAReal_eq : fAReal = atomicPoly F e aReal
        ((randSim.gateRand g).zU - (randSim.gateRand g).pair₁.z +
          canonicalLiftNoise F e T hα_inj hα_ne (aReal - aSim)) := by
      dsimp only [fAReal, fASim]
      rw [canonicalLift_def, ← atomicPoly_add, add_sub_cancel]
    have hfBReal_eq : fBReal = atomicPoly F e bReal
        ((randSim.gateRand g).zV - (randSim.gateRand g).pair₂.z +
          canonicalLiftNoise F e T hα_inj hα_ne (bReal - bSim)) := by
      dsimp only [fBReal, fBSim]
      rw [canonicalLift_def, ← atomicPoly_add, add_sub_cancel]
    have hdec_real : decodePoly F e (fAReal * fBReal) = aReal * bReal := by
      rw [hfAReal_eq, hfBReal_eq]
      exact decodePoly_atomicPoly_mul hF hF_deg he _ _ _ _
    rw [decodePoly_sub, hdec_sim, hdec_real] at hz3
    rw [hzW, hz3]
    have heval_r : gate.eval (fun u ↦ ckt.evalWire realIn ⟨u.1, by omega⟩) = aReal * bReal := rfl
    have heval_s : gate.eval (fun u ↦ ckt.evalWire simIn ⟨u.1, by omega⟩) = aSim * bSim := rfl
    rw [heval_r, heval_s, show aSim * bSim - aReal * bReal = -(aReal * bReal - aSim * bSim) by ring,
      canonicalLiftNoise_neg]
    ring

/-- **Pointwise View Equality under the Two-Phase Coupling** (Section V.A, line 372): running the
full two-phase real protocol on `(realIn, fullSimulatorRandomnessEquiv tape)` produces the EXACT
same `FullProtocolJointView` (every preprocessing tape, preprocessing message, input noise, wire
share, per-gate transcript, and output opening share vector) as `simulatorFullView` on
`(restrictOwnedInputs owner T realIn, ckt.evalOutput realIn, tape)`. -/
theorem realFullProtocolView_coupled_eq {n e d b m ℓ_I C ℓ_O : ℕ} {F : Polynomial B}
    (hF : F.Monic) (hF_deg : F.natDegree = e) (he : 1 ≤ e) (hd : 2 * e - 1 ≤ d)
    (hn : 2 * d + 1 ≤ n) (ckt : StraightLineCircuit F ℓ_I C ℓ_O) {T : Finset (Fin n)}
    (hT : T.card ≤ d - (2 * e - 1) + 1) (hTm : T.card + m ≤ n)
    {α : Fin n → B} (hα_inj : Function.Injective α) (hα_ne : ∀ i, α i ≠ 0)
    (hm : 0 < m) (hcap : 3 * C ≤ b * m) (owner : Fin ℓ_I → Fin n)
    (realIn : Fin ℓ_I → AdjoinRoot F) (tape : FullProtocolTape F e d n b ℓ_I C) :
    let simIn := simOwnedInput owner T (restrictOwnedInputs owner T realIn)
    realFullProtocolView ckt α hm hcap owner T realIn
      (fullSimulatorRandomnessEquiv hF hF_deg he hd ckt hT hTm hα_inj hα_ne hm hcap
        realIn simIn tape) =
    simulatorFullView ckt hα_inj hα_ne hm hcap owner T
      (restrictOwnedInputs owner T realIn) (ckt.evalOutput realIn) tape := by
  dsimp only
  set simIn := simOwnedInput owner T (restrictOwnedInputs owner T realIn)
  set tape' := fullSimulatorRandomnessEquiv hF hF_deg he hd ckt hT hTm hα_inj hα_ne hm hcap
    realIn simIn tape
  set randReal := assembleCircuitRandomness F α hm hcap tape'.1 tape'.2
  set randSim := assembleCircuitRandomness F α hm hcap tape.1 tape.2
  have hvalidReal : randReal.Valid e d :=
    assembleCircuitRandomness_valid F α hm hcap tape'.1 tape'.2
  have hvalidSim : randSim.Valid e d := assembleCircuitRandomness_valid F α hm hcap tape.1 tape.2
  have hWI : ∀ w : Fin (ℓ_I + C),
      WireInvariant F e T hα_inj hα_ne
        (atomicPoly F e (ckt.evalWire realIn w) (protocolWireNoise randReal w))
        (atomicPoly F e (ckt.evalWire simIn w) (protocolWireNoise randSim w))
        (ckt.evalWire realIn w) (ckt.evalWire simIn w) :=
    coupled_wireInvariant hF hF_deg he hd ckt hT hTm hα_inj hα_ne hm hcap realIn simIn tape
  rw [realFullProtocolView, simulatorFullView, realFullProtocolView]
  dsimp only
  congr 1
  · -- 1. Corrupted dealers' preprocessing randomness
    funext r j
    rw [fullSimulatorRandomnessEquiv_fst]
    exact couplePreprocTape_of_mem hF hF_deg he hd ckt hT hTm hα_inj hα_ne hm hcap
      realIn simIn tape.1 tape.2 r j.2
  · -- 2. Preprocessing messages received by coalition T
    funext r i j
    rw [fullSimulatorRandomnessEquiv_fst]
    exact preprocRecvMsgs_couplePreprocTape hF hF_deg he hd ckt hT hTm hα_inj hα_ne hm hcap
      realIn simIn tape.1 tape.2 r i j
  · -- 3. Corrupted input parties' noises
    funext i
    rw [fullSimulatorRandomnessEquiv_snd, coupleOnlineTape_fst]
    dsimp only [simIn]
    rw [simOwnedInput_agree owner T realIn i.2, sub_self, canonicalLiftNoise_zero, add_zero]
  · -- 4. Coalition wire shares across all wires
    funext w j
    rw [protocol_wire_sharing_correct hF hF_deg he hd hn hα_inj ckt hvalidReal realIn w,
      protocol_wire_sharing_correct hF hF_deg he hd hn hα_inj ckt hvalidSim simIn w,
      atomicShare_def, atomicShare_def]
    simpa only [evalOnCoalition_apply] using
      congr_fun (evalOnCoalition_eq_of_wireInvariant (hWI w)) j
  · -- 5. Full per-gate online transcripts (all 12 fields)
    funext g
    set gate := ckt.gate g
    have hpairs := coupled_gate_pairs hF hF_deg he hd ckt hT hTm hα_inj hα_ne hm hcap
      realIn simIn tape g
    dsimp only at hpairs
    rcases hpairs with ⟨hp1, hp2, hp3⟩
    have hzU : (randReal.gateRand g).zU = (randSim.gateRand g).zU := by
      rw [assembleCircuitRandomness_zU, assembleCircuitRandomness_zU,
        fullSimulatorRandomnessEquiv_snd, coupleOnlineTape_snd]
    have hzV : (randReal.gateRand g).zV = (randSim.gateRand g).zV := by
      rw [assembleCircuitRandomness_zV, assembleCircuitRandomness_zV,
        fullSimulatorRandomnessEquiv_snd, coupleOnlineTape_snd]
    have hzW : (randReal.gateRand g).zW = (randSim.gateRand g).zW := by
      rw [assembleCircuitRandomness_zW, assembleCircuitRandomness_zW,
        fullSimulatorRandomnessEquiv_snd, coupleOnlineTape_snd]
    have hprevReal :
        (fun u : Fin (ℓ_I + g.1) ↦ protocolWireShare ckt e α randReal realIn ⟨u.1, by omega⟩) =
        (fun u : Fin (ℓ_I + g.1) ↦ atomicShare F e α (ckt.evalWire realIn ⟨u.1, by omega⟩)
          (protocolWireNoise randReal ⟨u.1, by omega⟩)) := by
      funext u
      exact protocol_wire_sharing_correct hF hF_deg he hd hn hα_inj ckt hvalidReal realIn _
    have hprevSim :
        (fun u : Fin (ℓ_I + g.1) ↦ protocolWireShare ckt e α randSim simIn ⟨u.1, by omega⟩) =
        (fun u : Fin (ℓ_I + g.1) ↦ atomicShare F e α (ckt.evalWire simIn ⟨u.1, by omega⟩)
          (protocolWireNoise randSim ⟨u.1, by omega⟩)) := by
      funext u
      exact protocol_wire_sharing_correct hF hF_deg he hd hn hα_inj ckt hvalidSim simIn _
    -- Step 1 U messages are identical
    have huMsg :
        multGateStep1U F e α gate.s gate.S gate.sCoeff
          (fun u : Fin (ℓ_I + g.1) ↦ protocolWireShare ckt e α randReal realIn ⟨u.1, by omega⟩)
          (randReal.gateRand g).pair₁.r (randReal.gateRand g).pair₁.ρ
          (randReal.gateRand g).pair₁.Z =
        multGateStep1U F e α gate.s gate.S gate.sCoeff
          (fun u : Fin (ℓ_I + g.1) ↦ protocolWireShare ckt e α randSim simIn ⟨u.1, by omega⟩)
          (randSim.gateRand g).pair₁.r (randSim.gateRand g).pair₁.ρ
          (randSim.gateRand g).pair₁.Z := by
      funext i
      rw [hprevReal, hprevSim, multGateStep1U_eq_eval, multGateStep1U_eq_eval]
      have hpoly :
          compactPoly F e (randReal.gateRand g).pair₁.r (randReal.gateRand g).pair₁.ρ
            (randReal.gateRand g).pair₁.Z +
          unmaskedAffinePoly F gate.s gate.S gate.sCoeff
            (fun u ↦ atomicPoly F e (ckt.evalWire realIn ⟨u.1, by omega⟩)
              (protocolWireNoise randReal ⟨u.1, by omega⟩)) =
          compactPoly F e (randSim.gateRand g).pair₁.r (randSim.gateRand g).pair₁.ρ
            (randSim.gateRand g).pair₁.Z +
          unmaskedAffinePoly F gate.s gate.S gate.sCoeff
            (fun u ↦ atomicPoly F e (ckt.evalWire simIn ⟨u.1, by omega⟩)
              (protocolWireNoise randSim ⟨u.1, by omega⟩)) := by
        rw [hp1, compactPoly_matchedSharingPairCoupling hF, coupledCompactPoly_def, sub_zero,
          ← affineDiffPoly_eq_sub_unmaskedAffinePoly F e T hα_inj hα_ne ckt (Nat.le_of_lt g.2)
            realIn simIn gate.s gate.S gate.sCoeff _ _ (fun j _ ↦ hWI ⟨j.1, by omega⟩)]
        ring
      rw [hpoly]
    -- Step 1 V messages are identical
    have hvMsg :
        multGateStep1V F e α gate.t gate.R gate.tCoeff
          (fun u : Fin (ℓ_I + g.1) ↦ protocolWireShare ckt e α randReal realIn ⟨u.1, by omega⟩)
          (randReal.gateRand g).pair₂.r (randReal.gateRand g).pair₂.ρ
          (randReal.gateRand g).pair₂.Z =
        multGateStep1V F e α gate.t gate.R gate.tCoeff
          (fun u : Fin (ℓ_I + g.1) ↦ protocolWireShare ckt e α randSim simIn ⟨u.1, by omega⟩)
          (randSim.gateRand g).pair₂.r (randSim.gateRand g).pair₂.ρ
          (randSim.gateRand g).pair₂.Z := by
      funext i
      rw [hprevReal, hprevSim, multGateStep1V_def, multGateStep1V_def,
        ← multGateStep1U_def, ← multGateStep1U_def, multGateStep1U_eq_eval, multGateStep1U_eq_eval]
      have hpoly :
          compactPoly F e (randReal.gateRand g).pair₂.r (randReal.gateRand g).pair₂.ρ
            (randReal.gateRand g).pair₂.Z +
          unmaskedAffinePoly F gate.t gate.R gate.tCoeff
            (fun u ↦ atomicPoly F e (ckt.evalWire realIn ⟨u.1, by omega⟩)
              (protocolWireNoise randReal ⟨u.1, by omega⟩)) =
          compactPoly F e (randSim.gateRand g).pair₂.r (randSim.gateRand g).pair₂.ρ
            (randSim.gateRand g).pair₂.Z +
          unmaskedAffinePoly F gate.t gate.R gate.tCoeff
            (fun u ↦ atomicPoly F e (ckt.evalWire simIn ⟨u.1, by omega⟩)
              (protocolWireNoise randSim ⟨u.1, by omega⟩)) := by
        rw [hp2, compactPoly_matchedSharingPairCoupling hF, coupledCompactPoly_def, sub_zero,
          ← affineDiffPoly_eq_sub_unmaskedAffinePoly F e T hα_inj hα_ne ckt (Nat.le_of_lt g.2)
            realIn simIn gate.t gate.R gate.tCoeff _ _ (fun j _ ↦ hWI ⟨j.1, by omega⟩)]
        ring
      rw [hpoly]
    -- Step 3 W messages are identical
    have hwMsg :
        multGateStep3W F e α
          (reconstructCompact F e Finset.univ α
            (multGateStep1U F e α gate.s gate.S gate.sCoeff
              (fun u : Fin (ℓ_I + g.1) ↦ protocolWireShare ckt e α randReal realIn ⟨u.1, by omega⟩)
              (randReal.gateRand g).pair₁.r (randReal.gateRand g).pair₁.ρ
              (randReal.gateRand g).pair₁.Z))
          (randReal.gateRand g).zU (randReal.gateRand g).pair₁.r (randReal.gateRand g).pair₁.z
          (reconstructCompact F e Finset.univ α
            (multGateStep1V F e α gate.t gate.R gate.tCoeff
              (fun u : Fin (ℓ_I + g.1) ↦ protocolWireShare ckt e α randReal realIn ⟨u.1, by omega⟩)
              (randReal.gateRand g).pair₂.r (randReal.gateRand g).pair₂.ρ
              (randReal.gateRand g).pair₂.Z))
          (randReal.gateRand g).zV (randReal.gateRand g).pair₂.r (randReal.gateRand g).pair₂.z
          (randReal.gateRand g).pair₃.r (randReal.gateRand g).pair₃.ρ
          (randReal.gateRand g).pair₃.Z =
        multGateStep3W F e α
          (reconstructCompact F e Finset.univ α
            (multGateStep1U F e α gate.s gate.S gate.sCoeff
              (fun u : Fin (ℓ_I + g.1) ↦ protocolWireShare ckt e α randSim simIn ⟨u.1, by omega⟩)
              (randSim.gateRand g).pair₁.r (randSim.gateRand g).pair₁.ρ
              (randSim.gateRand g).pair₁.Z))
          (randSim.gateRand g).zU (randSim.gateRand g).pair₁.r (randSim.gateRand g).pair₁.z
          (reconstructCompact F e Finset.univ α
            (multGateStep1V F e α gate.t gate.R gate.tCoeff
              (fun u : Fin (ℓ_I + g.1) ↦ protocolWireShare ckt e α randSim simIn ⟨u.1, by omega⟩)
              (randSim.gateRand g).pair₂.r (randSim.gateRand g).pair₂.ρ
              (randSim.gateRand g).pair₂.Z))
          (randSim.gateRand g).zV (randSim.gateRand g).pair₂.r (randSim.gateRand g).pair₂.z
          (randSim.gateRand g).pair₃.r (randSim.gateRand g).pair₃.ρ
          (randSim.gateRand g).pair₃.Z := by
      have hU_real := multGate_step2_recover_U hF hF_deg he hd hn hα_inj
        gate.s gate.S gate.sCoeff (fun u ↦ ckt.evalWire realIn ⟨u.1, by omega⟩)
        (fun u _ ↦ protocolWireNoise_mem_degreeLT hvalidReal ⟨u.1, by omega⟩)
        (randReal.gateRand g).pair₁.r (hvalidReal.2 g).1.2.1 (hvalidReal.2 g).1.2.2
      have hV_real := multGate_step2_recover_V hF hF_deg he hd hn hα_inj
        gate.t gate.R gate.tCoeff (fun u ↦ ckt.evalWire realIn ⟨u.1, by omega⟩)
        (fun u _ ↦ protocolWireNoise_mem_degreeLT hvalidReal ⟨u.1, by omega⟩)
        (randReal.gateRand g).pair₂.r (hvalidReal.2 g).2.1.2.1 (hvalidReal.2 g).2.1.2.2
      have hU_sim := multGate_step2_recover_U hF hF_deg he hd hn hα_inj
        gate.s gate.S gate.sCoeff (fun u ↦ ckt.evalWire simIn ⟨u.1, by omega⟩)
        (fun u _ ↦ protocolWireNoise_mem_degreeLT hvalidSim ⟨u.1, by omega⟩)
        (randSim.gateRand g).pair₁.r (hvalidSim.2 g).1.2.1 (hvalidSim.2 g).1.2.2
      have hV_sim := multGate_step2_recover_V hF hF_deg he hd hn hα_inj
        gate.t gate.R gate.tCoeff (fun u ↦ ckt.evalWire simIn ⟨u.1, by omega⟩)
        (fun u _ ↦ protocolWireNoise_mem_degreeLT hvalidSim ⟨u.1, by omega⟩)
        (randSim.gateRand g).pair₂.r (hvalidSim.2 g).2.1.2.1 (hvalidSim.2 g).2.1.2.2
      rw [hprevReal, hprevSim, hU_real, hV_real, hU_sim, hV_sim,
        multGateStep3W_eq_basicMultStep1Msg, multGateStep3W_eq_basicMultStep1Msg]
      funext i
      rw [basicMultStep1Msg_def, basicMultStep1Msg_def, atomicShare_def, atomicShare_def,
        atomicShare_def, atomicShare_def, compactShare_def, compactShare_def,
        ← Polynomial.eval_mul, ← Polynomial.eval_mul, ← Polynomial.eval_add, ← Polynomial.eval_add]
      set aReal := gate.evalLeft (fun u ↦ ckt.evalWire realIn ⟨u.1, by omega⟩)
      set aSim := gate.evalLeft (fun u ↦ ckt.evalWire simIn ⟨u.1, by omega⟩)
      set bReal := gate.evalRight (fun u ↦ ckt.evalWire realIn ⟨u.1, by omega⟩)
      set bSim := gate.evalRight (fun u ↦ ckt.evalWire simIn ⟨u.1, by omega⟩)
      have hfA :
          atomicPoly F e aReal ((randReal.gateRand g).zU - (randReal.gateRand g).pair₁.z) =
          atomicPoly F e aSim ((randSim.gateRand g).zU - (randSim.gateRand g).pair₁.z) +
            canonicalLift F e T hα_inj hα_ne (aReal - aSim) := by
        rw [hzU, hp1, matchedSharingPairCoupling_z, sub_zero,
          decodePoly_affineDiffPoly hF hF_deg he T hα_inj hα_ne ckt _ realIn simIn
            gate.s gate.S gate.sCoeff]
        have ha : evalAffineComb gate.s gate.S gate.sCoeff
            (fun u ↦ ckt.evalWire simIn ⟨u.1, by omega⟩) -
            evalAffineComb gate.s gate.S gate.sCoeff
            (fun u ↦ ckt.evalWire realIn ⟨u.1, by omega⟩) = -(aReal - aSim) := by
          dsimp only [aReal, aSim]
          rw [GeneralizedMultGate.evalLeft_def, GeneralizedMultGate.evalLeft_def]; ring
        rw [ha, canonicalLiftNoise_neg, ← sub_eq_add_neg, sub_sub_eq_add_sub,
          canonicalLift_def, ← atomicPoly_add, add_sub_cancel]
        congr 1; ring
      have hfB :
          atomicPoly F e bReal ((randReal.gateRand g).zV - (randReal.gateRand g).pair₂.z) =
          atomicPoly F e bSim ((randSim.gateRand g).zV - (randSim.gateRand g).pair₂.z) +
            canonicalLift F e T hα_inj hα_ne (bReal - bSim) := by
        rw [hzV, hp2, matchedSharingPairCoupling_z, sub_zero,
          decodePoly_affineDiffPoly hF hF_deg he T hα_inj hα_ne ckt _ realIn simIn
            gate.t gate.R gate.tCoeff]
        have hb : evalAffineComb gate.t gate.R gate.tCoeff
            (fun u ↦ ckt.evalWire simIn ⟨u.1, by omega⟩) -
            evalAffineComb gate.t gate.R gate.tCoeff
            (fun u ↦ ckt.evalWire realIn ⟨u.1, by omega⟩) = -(bReal - bSim) := by
          dsimp only [bReal, bSim]
          rw [GeneralizedMultGate.evalRight_def, GeneralizedMultGate.evalRight_def]; ring
        rw [hb, canonicalLiftNoise_neg, ← sub_eq_add_neg, sub_sub_eq_add_sub,
          canonicalLift_def, ← atomicPoly_add, add_sub_cancel]
        congr 1; ring
      have hpolyW :
          atomicPoly F e aReal ((randReal.gateRand g).zU - (randReal.gateRand g).pair₁.z) *
            atomicPoly F e bReal ((randReal.gateRand g).zV - (randReal.gateRand g).pair₂.z) +
            compactPoly F e (randReal.gateRand g).pair₃.r (randReal.gateRand g).pair₃.ρ
              (randReal.gateRand g).pair₃.Z =
          atomicPoly F e aSim ((randSim.gateRand g).zU - (randSim.gateRand g).pair₁.z) *
            atomicPoly F e bSim ((randSim.gateRand g).zV - (randSim.gateRand g).pair₂.z) +
            compactPoly F e (randSim.gateRand g).pair₃.r (randSim.gateRand g).pair₃.ρ
              (randSim.gateRand g).pair₃.Z := by
        rw [hfA, hfB, hp3, compactPoly_matchedSharingPairCoupling hF, coupledCompactPoly_def]
        ring
      exact congrArg (Polynomial.eval (α i)) hpolyW
    -- Combine all 12 fields of ProtocolGateTranscript
    change realGateTranscript ckt e α randReal realIn T g =
      realGateTranscript ckt e α randSim simIn T g
    rw [realGateTranscript, realGateTranscript]
    have hpre1 :
        (fun j : T ↦ atomicShare F e α (randReal.gateRand g).pair₁.r
          (randReal.gateRand g).pair₁.z j.1,
         fun j : T ↦ compactShare F e α (randReal.gateRand g).pair₁.r
          (randReal.gateRand g).pair₁.ρ (randReal.gateRand g).pair₁.Z j.1) =
        (fun j : T ↦ atomicShare F e α (randSim.gateRand g).pair₁.r
          (randSim.gateRand g).pair₁.z j.1,
         fun j : T ↦ compactShare F e α (randSim.gateRand g).pair₁.r
          (randSim.gateRand g).pair₁.ρ (randSim.gateRand g).pair₁.Z j.1) := by
      refine Prod.ext (funext fun j ↦ ?_) (funext fun j ↦ ?_)
      · rw [hp1, atomicShare_def, atomicShare_def, atomicPoly_matchedSharingPairCoupling,
          coupledAtomicPoly_def]
        dsimp only
        rw [Polynomial.eval_add, eval_canonicalLift_of_mem _ _ _ _ _ _ j.2, add_zero]
      · rw [hp1, compactShare_def, compactShare_def, compactPoly_matchedSharingPairCoupling hF,
          coupledCompactPoly_def, sub_zero]
        dsimp only
        rw [Polynomial.eval_add]
        have h0 := congr_fun (evalOnCoalition_affineDiffPoly F e T hα_inj hα_ne ckt
          (Nat.le_of_lt g.2) realIn simIn gate.S gate.sCoeff) j
        rw [evalOnCoalition_apply, Pi.zero_apply] at h0
        rw [h0, add_zero]
    have hpre2 :
        (fun j : T ↦ atomicShare F e α (randReal.gateRand g).pair₂.r
          (randReal.gateRand g).pair₂.z j.1,
         fun j : T ↦ compactShare F e α (randReal.gateRand g).pair₂.r
          (randReal.gateRand g).pair₂.ρ (randReal.gateRand g).pair₂.Z j.1) =
        (fun j : T ↦ atomicShare F e α (randSim.gateRand g).pair₂.r
          (randSim.gateRand g).pair₂.z j.1,
         fun j : T ↦ compactShare F e α (randSim.gateRand g).pair₂.r
          (randSim.gateRand g).pair₂.ρ (randSim.gateRand g).pair₂.Z j.1) := by
      refine Prod.ext (funext fun j ↦ ?_) (funext fun j ↦ ?_)
      · rw [hp2, atomicShare_def, atomicShare_def, atomicPoly_matchedSharingPairCoupling,
          coupledAtomicPoly_def]
        dsimp only
        rw [Polynomial.eval_add, eval_canonicalLift_of_mem _ _ _ _ _ _ j.2, add_zero]
      · rw [hp2, compactShare_def, compactShare_def, compactPoly_matchedSharingPairCoupling hF,
          coupledCompactPoly_def, sub_zero]
        dsimp only
        rw [Polynomial.eval_add]
        have h0 := congr_fun (evalOnCoalition_affineDiffPoly F e T hα_inj hα_ne ckt
          (Nat.le_of_lt g.2) realIn simIn gate.R gate.tCoeff) j
        rw [evalOnCoalition_apply, Pi.zero_apply] at h0
        rw [h0, add_zero]
    have hpre3 :
        (fun j : T ↦ atomicShare F e α (randReal.gateRand g).pair₃.r
          (randReal.gateRand g).pair₃.z j.1,
         fun j : T ↦ compactShare F e α (randReal.gateRand g).pair₃.r
          (randReal.gateRand g).pair₃.ρ (randReal.gateRand g).pair₃.Z j.1) =
        (fun j : T ↦ atomicShare F e α (randSim.gateRand g).pair₃.r
          (randSim.gateRand g).pair₃.z j.1,
         fun j : T ↦ compactShare F e α (randSim.gateRand g).pair₃.r
          (randSim.gateRand g).pair₃.ρ (randSim.gateRand g).pair₃.Z j.1) := by
      refine Prod.ext (funext fun j ↦ ?_) (funext fun j ↦ ?_)
      · rw [hp3, atomicShare_def, atomicShare_def, atomicPoly_matchedSharingPairCoupling,
          coupledAtomicPoly_def]
        dsimp only
        rw [Polynomial.eval_add, eval_canonicalLift_of_mem _ _ _ _ _ _ j.2, add_zero]
      · rw [hp3, compactShare_def, compactShare_def, compactPoly_matchedSharingPairCoupling hF,
          coupledCompactPoly_def]
        dsimp only
        rw [Polynomial.eval_sub, Polynomial.eval_add,
          Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_add,
          eval_canonicalLift_of_mem _ _ _ _ _ _ j.2, eval_canonicalLift_of_mem _ _ _ _ _ _ j.2,
          add_zero, add_zero, add_sub_cancel_right]
    dsimp only [gate] at huMsg hvMsg hwMsg
    rw [hwMsg]
    simp only [hpre1, hpre2, hpre3, huMsg, hvMsg, hzU, hzV, hzW]
  · -- 6. Output opening share vectors
    funext o i
    rw [protocol_wire_sharing_correct hF hF_deg he hd hn hα_inj ckt hvalidReal realIn _,
      protocol_wire_sharing_correct hF hF_deg he hd hn hα_inj ckt hvalidSim simIn _,
      atomicShare_def, atomicShare_def]
    dsimp only
    rw [← Polynomial.eval_add]
    have hwo := (wireInvariant_def F e T hα_inj hα_ne _ _ _ _).mp (hWI (ckt.outputWire o))
    have hsum := eq_add_of_sub_eq' hwo
    rw [hsum, StraightLineCircuit.evalOutput_def, StraightLineCircuit.evalOutput_def]

/-- Scoped `Fintype` instance on `FullProtocolTape` to keep typeclass synthesis depth small. -/
noncomputable scoped instance instFintypeFullProtocolTape [Fintype B] {n e d b ℓ_I C : ℕ}
    {F : Polynomial B} [Fintype (AdjoinRoot F)] :
    Fintype (FullProtocolTape F e d n b ℓ_I C) :=
  inferInstance

/-- **Perfect Security of the Full Two-Phase Protocol** (Section V.A and Section II.A, Eq. 2,
generalized to arbitrary input-ownership maps `owner : Fin ℓ_I → Fin n`): under the parameter
conditions of Eq. (8) ($d = c + 2e - 2$, $2d + 1 \le n$, $|T| \le c < n$,
$b \cdot (n - c) \ge 3\mathcal{C}$), the explicit simulator `simulatorFullView` reproduces the exact
`PMF` of `realFullProtocolView` on uniform preprocessing + online randomness from `(x_T, y)`
alone. -/
theorem fullProtocol_isPerfectlySimulatable [Fintype B] {n e d c b ℓ_I C ℓ_O : ℕ}
    {F : Polynomial B} [Fintype (AdjoinRoot F)]
    (hF : F.Monic) (hF_deg : F.natDegree = e) (he : 1 ≤ e)
    (hd : 2 * e - 1 ≤ d) (hn : 2 * d + 1 ≤ n) (hc : c ≤ d - (2 * e - 1) + 1)
    (hcn : c < n) (hcap : 3 * C ≤ b * (n - c))
    {α : Fin n → B} (hα_inj : Function.Injective α) (hα_ne : ∀ i, α i ≠ 0)
    (ckt : StraightLineCircuit F ℓ_I C ℓ_O) (owner : Fin ℓ_I → Fin n) :
    IsPerfectlySimulatableOwned c owner (fun x ↦ ckt.evalOutput x)
      (fun T ↦ simulatorFullView (e := e) (d := d) ckt hα_inj hα_ne
        (Nat.sub_pos_of_lt hcn) hcap owner T)
      (fun T ↦ realFullProtocolView (e := e) (d := d) ckt α
        (Nat.sub_pos_of_lt hcn) hcap owner T) := by
  have hm : 0 < n - c := Nat.sub_pos_of_lt hcn
  refine isPerfectlySimulatableOwned_of_fibre_equiv c owner (fun x ↦ ckt.evalOutput x)
    (fun T ↦ simulatorFullView (e := e) (d := d) ckt hα_inj hα_ne hm hcap owner T)
    (fun T ↦ realFullProtocolView (e := e) (d := d) ckt α hm hcap owner T) fun T hT inputs ↦ ?_
  have hT_deg : T.card ≤ d - (2 * e - 1) + 1 := hT.trans hc
  have hTm : T.card + (n - c) ≤ n := by omega
  refine ⟨fullSimulatorRandomnessEquiv hF hF_deg he hd ckt hT_deg hTm hα_inj hα_ne hm hcap
    inputs (simOwnedInput owner T (restrictOwnedInputs owner T inputs)), fun tape ↦ ?_⟩
  exact realFullProtocolView_coupled_eq hF hF_deg he hd hn ckt hT_deg hTm hα_inj hα_ne hm hcap
    owner inputs tape

/-- **Per-Party Perfect Security Corollary** (Section II.A, Eq. 2 exact form for $\ell_I = n$ with
each party $i \in [n]$ owning input wire $i$, i.e. `owner = id`). -/
theorem fullProtocol_isPerfectlySimulatable_perParty [Fintype B] {n e d c b C ℓ_O : ℕ}
    {F : Polynomial B} [Fintype (AdjoinRoot F)]
    (hF : F.Monic) (hF_deg : F.natDegree = e) (he : 1 ≤ e)
    (hd : 2 * e - 1 ≤ d) (hn : 2 * d + 1 ≤ n) (hc : c ≤ d - (2 * e - 1) + 1)
    (hcn : c < n) (hcap : 3 * C ≤ b * (n - c))
    {α : Fin n → B} (hα_inj : Function.Injective α) (hα_ne : ∀ i, α i ≠ 0)
    (ckt : StraightLineCircuit F n C ℓ_O) :
    IsPerfectlySimulatable c (fun x ↦ ckt.evalOutput x)
      (fun T ↦ simulatorFullView (e := e) (d := d) ckt hα_inj hα_ne
        (Nat.sub_pos_of_lt hcn) hcap id T)
      (fun T ↦ realFullProtocolView (e := e) (d := d) ckt α
        (Nat.sub_pos_of_lt hcn) hcap id T) :=
  fullProtocol_isPerfectlySimulatable hF hF_deg he hd hn hc hcn hcap hα_inj hα_ne ckt id

end PerfectSecurity

end

end Papers.arxiv_2610_27609
