module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vo Phi Son, Van-Dinh Nguyen, Ngoc Hung
   Nguyen, Trinh Van Chien, Symeon Chatzinotas, "Multi-Timescale Latent-Action DRL for Joint
   Optimization in Edge-Cloud Networks", arXiv:2607.18288, https://arxiv.org/abs/2607.18288.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_18288.LatentActionDRL
public import Papers.arxiv_2607_18288.StructuralReformulation
public import Papers.arxiv_2607_18288.SystemModel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Intended-Domain Joint Non-Vacuity Witnesses for `arXiv:2607.18288`

Constructs concrete, non-degenerate finite HECC network instances (`M = 2` UEs, `K = 2` ESs,
`N = 2` services, `S = 2` short-term slots, `L = 2` AP antennas) verifying unconditionally
under standard Lean axioms that all JSCP, L-SP, S-SP, and structural Lemma 1–3 constraints
are jointly satisfiable on genuine carriers (`EuclideanSpace ℂ (Fin 2)` wireless channels,
Shannon uplink rates, queuing delays, monetary costs, and UE energies).

## Main results

- `jscp_and_structural_lemmas_joint_nonvacuity`: concrete `M = K = N = S = L = 2` instance
  jointly inhabiting `JSCPFeasible`, `LSPFeasible`, `SSPFeasible`, `SatisfiesLemma1`,
  `SatisfiesLemma2`, and `SatisfiesLemma3`, with nontrivial ES–ES delegation and both
  installation (`Ω = 1`) and uninstallation (`Ω = -1`) service placement changes.
- `cloud_forwarding_and_local_exec_nonvacuity`: concrete `M = K = N = 2` instance exercising
  both local UE execution (`β = 0`) and ES–CS cloud forwarding (`b_m^{k,cs} = 1`) when the
  requested service is unavailable at all edge servers.
-/

public section

namespace Papers.arxiv_2607_18288

/-- Concrete 2-antenna small-scale fading unit vector `e_0 = (1, 0) ∈ ℂ²`. -/
private noncomputable def unitFadingVec : EuclideanSpace ℂ (Fin 2) :=
  WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then (1 : ℂ) else 0)

/-- The unit fading vector has squared Euclidean norm `1`. -/
private theorem unitFadingVec_norm_sq : ‖unitFadingVec‖ ^ 2 = 1 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [unitFadingVec, Fin.sum_univ_two]

/-- Joint intended-domain non-vacuity witness (`M = 2` UEs, `K = 2` ESs, `N = 2` services,
`S = 2` short-term slots, `L = 2` antennas):
UE `0` requests service `0` (deployed at ES `0`) and executes locally at ES `0`;
UE `1` requests service `1` (not deployed at ES `0`, deployed at ES `1`), associates with
ES `0`, and is delegated via ES–ES cooperation to ES `1` (`b_1^{0,1} = 1`).
All JSCP (`eq:Main`), L-SP (`eq:long-term`), S-SP (`eq:short-term`), and Lemmas 1–3
constraints hold simultaneously on actual channel, rate, latency, energy, and cost functions. -/
theorem jscp_and_structural_lemmas_joint_nonvacuity :
    ∃ (bPrev bCur : LongTermDecision (Fin 2) (Fin 2) (Fin 2))
      (st : Fin 2 → ShortTermDecision (Fin 2))
      (reqSvc : Fin 2 → Fin 2)
      (nMax : Fin 2 → ℝ) (pMax eMax : Fin 2 → ℝ)
      (cMax rMin : ℝ) (tasks : Fin 2 → Fin 2 → TaskSpec)
      (cost : CostParams)
      (hChan : Fin 2 → Fin 2 → Fin 2 → EuclideanSpace ℂ (Fin 2))
      (fUE : Fin 2 → ℝ) (fMaxES Rfh Rbh : Fin 2 → ℝ) (fMaxCS w N0 : ℝ) (μ : Fin 2 → ℝ),
      let rate : Fin 2 → Fin 2 → ℝ :=
        fun m s ↦ uplinkRate bCur (st s).power (hChan s) w N0 m
      let tauTrans : Fin 2 → Fin 2 → ℝ :=
        fun m s ↦ totalTransLatency bCur reqSvc (st s).offload
          (fun u ↦ (tasks u s).dataSize) (rate m s) Rfh Rbh m
      let tauES : Fin 2 → Fin 2 → Fin 2 → ℝ :=
        fun m s k ↦ edgeProcLatency [] ((st s).offload m) (tasks m s).cpuCycles
          (edgeServiceRate bCur fMaxES k)
      let tauCS : Fin 2 → Fin 2 → ℝ :=
        fun m s ↦ cloudProcLatency [] ((st s).offload m) (tasks m s).cpuCycles
          (cloudServiceRate fMaxCS 2)
      let tauProc : Fin 2 → Fin 2 → ℝ :=
        fun m s ↦ totalProcLatency bCur (reqSvc m)
          (localProcLatency ((st s).offload m) (tasks m s).cpuCycles (fUE m))
          (tauES m s) (tauCS m s) m
      let tauE2E : Fin 2 → Fin 2 → ℝ := fun m s ↦ e2eLatency (tauTrans m s) (tauProc m s)
      let energy : Fin 2 → Fin 2 → ℝ :=
        fun m s ↦ totalUserEnergy (μ m) ((st s).power m) ((st s).offload m)
          (tasks m s).cpuCycles (tasks m s).dataSize (fUE m) (rate m s)
      JSCPFeasible nMax pMax cMax eMax rMin tasks bPrev cost tauE2E energy rate bCur st ∧
      LSPFeasible reqSvc nMax cMax rMin tasks bPrev cost tauE2E rate bCur ∧
      SSPFeasible pMax eMax rMin tasks tauE2E energy rate st ∧
      bCur.taskDelegate 1 0 1 = 1 ∧
      deployChange bPrev bCur 0 0 = 1 ∧
      deployChange bPrev bCur 0 1 = -1 := by
  let bPrev : LongTermDecision (Fin 2) (Fin 2) (Fin 2) :=
    { svcDeploy := fun k n ↦ if k ≠ n then 1 else 0
      userAssoc := fun _ k ↦ if k = 0 then 1 else 0
      taskDelegate := fun _ _ _ ↦ 0
      cloudForward := fun _ _ ↦ 0 }
  let bCur : LongTermDecision (Fin 2) (Fin 2) (Fin 2) :=
    { svcDeploy := fun k n ↦ if k = n then 1 else 0
      userAssoc := fun _ k ↦ if k = 0 then 1 else 0
      taskDelegate := fun m k k' ↦ if m = 1 ∧ k = 0 ∧ k' = 1 then 1 else 0
      cloudForward := fun _ _ ↦ 0 }
  let st : Fin 2 → ShortTermDecision (Fin 2) :=
    fun _ ↦ { offload := fun _ ↦ 1, power := fun _ ↦ discretizedPower ⟨4, by omega⟩ 2 }
  let reqSvc : Fin 2 → Fin 2 := fun m ↦ m
  let nMax : Fin 2 → ℝ := fun _ ↦ 2
  let pMax : Fin 2 → ℝ := fun _ ↦ 2
  let eMax : Fin 2 → ℝ := fun _ ↦ 1
  let cMax : ℝ := 4
  let rMin : ℝ := 1 / 2
  let tasks : Fin 2 → Fin 2 → TaskSpec :=
    fun _ _ ↦ { deadline := 2, dataSize := 1 / 10, cpuCycles := 1 }
  let cost : CostParams :=
    { installCost := 1 / 10, uninstallCost := 1 / 20, operateCost := 1 / 10, cloudCost := 1 / 100 }
  let hChan : Fin 2 → Fin 2 → Fin 2 → EuclideanSpace ℂ (Fin 2) :=
    fun _ _ _ ↦ channelVec 1 unitFadingVec
  let fUE : Fin 2 → ℝ := fun _ ↦ 1
  let fMaxES : Fin 2 → ℝ := fun _ ↦ 10
  let Rfh : Fin 2 → ℝ := fun _ ↦ 5
  let Rbh : Fin 2 → ℝ := fun _ ↦ 5
  let fMaxCS : ℝ := 20
  let w : ℝ := ueBandwidth ((2 : ℕ) : ℝ) 2
  let N0 : ℝ := 1
  let μ : Fin 2 → ℝ := fun _ ↦ 1 / 100
  have hpow : ∀ s m, (st s).power m = 1 := by
    intro s m
    change discretizedPower ⟨4, by omega⟩ 2 = 1
    rw [discretizedPower_half]
    norm_num
  have hw : w = 1 := ueBandwidth_self (by norm_num)
  have hnorm : ∀ s m k, ‖hChan s m k‖ ^ 2 = 1 := by
    intro s m k
    simp only [hChan]
    rw [channelVec_norm_sq (by norm_num), unitFadingVec_norm_sq, mul_one]
  have hrate : ∀ m s, uplinkRate bCur (st s).power (hChan s) w N0 m = 1 := by
    intro m s
    rw [uplinkRate_of_unique_assoc bCur (st s).power (hChan s) w N0 m 0
      (by simp [bCur]) (fun k hk ↦ by fin_cases k <;> simp_all [bCur])]
    rw [snr_eq_of_norm_sq (hnorm s m 0), hpow s m, hw]
    norm_num [N0]
  have hfES : ∀ k : Fin 2, edgeServiceRate bCur fMaxES k = 10 := by
    intro k
    rw [edgeServiceRate_of_sum_eq_one bCur fMaxES k (by fin_cases k <;> simp [bCur])]
  have hPrevBin : bPrev.IsBinary := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro k n; fin_cases k <;> fin_cases n <;> simp [bPrev, IsBinary.zero, IsBinary.one]
    · intro m k; fin_cases m <;> fin_cases k <;> simp [bPrev, IsBinary.zero, IsBinary.one]
    · intro _ _ _; exact IsBinary.zero
    · intro _ _; exact IsBinary.zero
  have hbin : bCur.IsBinary := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro k n; fin_cases k <;> fin_cases n <;> simp [bCur, IsBinary.zero, IsBinary.one]
    · intro m k; fin_cases m <;> fin_cases k <;> simp [bCur, IsBinary.zero, IsBinary.one]
    · intro m k k'
      fin_cases m <;> fin_cases k <;> fin_cases k' <;> simp [bCur, IsBinary.zero, IsBinary.one]
    · intro _ _; exact IsBinary.zero
  have hL1 : SatisfiesLemma1 reqSvc bCur := by
    intro m k
    fin_cases m <;> fin_cases k <;> simp [bCur, reqSvc]
  have hL2 : SatisfiesLemma2 bCur := by
    refine ⟨?_, ?_, ?_⟩
    · intro m k; fin_cases m <;> fin_cases k <;> simp [bCur]
    · intro m k; fin_cases m <;> fin_cases k <;> simp [bCur]
    · intro m k; fin_cases m <;> fin_cases k <;> simp [bCur]
  have hL3 : SatisfiesLemma3 reqSvc bCur := by
    intro m k k'
    fin_cases m <;> fin_cases k <;> fin_cases k' <;> simp [bCur, reqSvc]
  have hBPrime : InFeasibleBPrime nMax bCur := by
    refine ⟨hbin, ?_, ?_, ?_⟩
    · intro m; fin_cases m <;> simp [bCur]
    · intro k; fin_cases k <;> simp [bCur]
    · intro k; fin_cases k <;> simp [bCur, nMax]
  have hB : InFeasibleB nMax bCur := inFeasibleB_of_BPrime_and_lemma2 hBPrime hL2
  have hcost : totalMonetaryCost bPrev bCur cost ≤ cMax := by
    have hle := totalMonetaryCost_le bPrev bCur hPrevBin hbin (cost := cost)
      (by norm_num [cost]) (by norm_num [cost]) (by norm_num [cost]) (by norm_num [cost])
    simp only [Fintype.card_fin, Nat.cast_ofNat, cost] at hle
    linarith
  have hfh : ∀ s k,
      fronthaulLatency bCur reqSvc (st s).offload (fun u ↦ (tasks u s).dataSize) (Rfh k) k ≤
        1 / 50 := by
    intro s k
    rw [proposition1_fronthaul_reform bCur reqSvc hbin hL2 hL3]
    rcases (show k = 0 ∨ k = 1 by fin_cases k <;> simp) with rfl | rfl
    · rw [fronthaulLatencyReform_of_unique_delegate bCur _ _ (Rfh 0) 0 1 1
        (by decide) (by simp [bCur])
        (fun m k' hk' hne ↦ by
          fin_cases m <;> fin_cases k' <;> simp_all [bCur])]
      norm_num [st, tasks, Rfh]
    · rw [fronthaulLatencyReform_eq_zero_of_no_delegate bCur _ _ (Rfh 1) 1
        (fun m k' _ ↦ by fin_cases m <;> fin_cases k' <;> simp [bCur])]
      norm_num
  have hbh : ∀ s k,
      backhaulLatency bCur (st s).offload (fun u ↦ (tasks u s).dataSize) (Rbh k) k = 0 :=
    fun _ k ↦ backhaulLatency_eq_zero_of_no_cloud bCur _ _ (Rbh k) k (fun _ ↦ rfl)
  have htrans : ∀ m s,
      totalTransLatency bCur reqSvc (st s).offload (fun u ↦ (tasks u s).dataSize)
        (uplinkRate bCur (st s).power (hChan s) w N0 m) Rfh Rbh m ≤ 1 / 10 + 1 / 50 := by
    intro m s
    apply totalTransLatency_le_add_of_bounds
    · rw [hrate m s]
      simp only [st, tasks]
      rw [radioLatency_offload_one]
      norm_num
    · intro k
      rw [hbh s k, zero_add]
      exact hfh s k
  have hproc : ∀ m s,
      totalProcLatency bCur (reqSvc m)
        (localProcLatency ((st s).offload m) (tasks m s).cpuCycles (fUE m))
        (fun k ↦ edgeProcLatency [] ((st s).offload m) (tasks m s).cpuCycles
          (edgeServiceRate bCur fMaxES k))
        (cloudProcLatency [] ((st s).offload m) (tasks m s).cpuCycles
          (cloudServiceRate fMaxCS 2)) m ≤ 1 / 10 := by
    intro m s
    rw [proposition1_total_proc_reform bCur reqSvc hbin hL1 hL2 hL3]
    set tauUE_ms : ℝ := localProcLatency ((st s).offload m) (tasks m s).cpuCycles (fUE m)
    set tauES_ms : Fin 2 → ℝ :=
      fun k ↦ edgeProcLatency [] ((st s).offload m) (tasks m s).cpuCycles
        (edgeServiceRate bCur fMaxES k)
    set tauCS_ms : ℝ :=
      cloudProcLatency [] ((st s).offload m) (tasks m s).cpuCycles (cloudServiceRate fMaxCS 2)
    have htauES_val : ∀ k : Fin 2, tauES_ms k = 1 / 10 := by
      intro k
      simp only [tauES_ms, st, tasks]
      rw [edgeProcLatency_empty_queue, hfES k]
      norm_num
    have htauUE_val : tauUE_ms = 0 := by
      simp only [tauUE_ms, st]
      exact localProcLatency_offload_one _ _
    rcases (show m = 0 ∨ m = 1 by fin_cases m <;> simp) with rfl | rfl
    · rw [totalProcLatencyReform_eq_local_es bCur hbin 0 (hB.assoc_le_one 0) hL2
        tauUE_ms tauES_ms tauCS_ms 0 (by simp [bCur])
        (fun k' _ ↦ by fin_cases k' <;> simp [bCur]) (by simp [bCur])
        (by rw [htauES_val 0]; norm_num)]
      rw [htauUE_val, htauES_val 0]
      norm_num
    · rw [totalProcLatencyReform_eq_assistant_es bCur hbin 1 (hB.assoc_le_one 1) hL2
        tauUE_ms tauES_ms tauCS_ms 0 1 (by decide) (by simp [bCur]) (by simp [bCur])
        (fun k' hk' hne ↦ by fin_cases k' <;> simp_all [bCur]) (by simp [bCur])
        (by rw [htauES_val 1]; norm_num)]
      rw [htauUE_val, htauES_val 1]
      norm_num
  have hdead : ∀ m s,
      e2eLatency
        (totalTransLatency bCur reqSvc (st s).offload (fun u ↦ (tasks u s).dataSize)
          (uplinkRate bCur (st s).power (hChan s) w N0 m) Rfh Rbh m)
        (totalProcLatency bCur (reqSvc m)
          (localProcLatency ((st s).offload m) (tasks m s).cpuCycles (fUE m))
          (fun k ↦ edgeProcLatency [] ((st s).offload m) (tasks m s).cpuCycles
            (edgeServiceRate bCur fMaxES k))
          (cloudProcLatency [] ((st s).offload m) (tasks m s).cpuCycles
            (cloudServiceRate fMaxCS 2)) m) ≤ (tasks m s).deadline := by
    intro m s
    have hle := e2eLatency_le_add (htrans m s) (hproc m s)
    simp only [tasks] at hle ⊢
    linarith
  have henergy : ∀ m s,
      totalUserEnergy (μ m) ((st s).power m) ((st s).offload m)
        (tasks m s).cpuCycles (tasks m s).dataSize (fUE m)
        (uplinkRate bCur (st s).power (hChan s) w N0 m) ≤ eMax m := by
    intro m s
    rw [hrate m s, hpow s m]
    simp only [st, tasks, eMax]
    rw [totalUserEnergy_offload]
    norm_num
  have hjscp :
      JSCPFeasible nMax pMax cMax eMax rMin tasks bPrev cost
        (fun m s ↦ e2eLatency
          (totalTransLatency bCur reqSvc (st s).offload (fun u ↦ (tasks u s).dataSize)
            (uplinkRate bCur (st s).power (hChan s) w N0 m) Rfh Rbh m)
          (totalProcLatency bCur (reqSvc m)
            (localProcLatency ((st s).offload m) (tasks m s).cpuCycles (fUE m))
            (fun k ↦ edgeProcLatency [] ((st s).offload m) (tasks m s).cpuCycles
              (edgeServiceRate bCur fMaxES k))
            (cloudProcLatency [] ((st s).offload m) (tasks m s).cpuCycles
              (cloudServiceRate fMaxCS 2)) m))
        (fun m s ↦ totalUserEnergy (μ m) ((st s).power m) ((st s).offload m)
          (tasks m s).cpuCycles (tasks m s).dataSize (fUE m)
          (uplinkRate bCur (st s).power (hChan s) w N0 m))
        (fun m s ↦ uplinkRate bCur (st s).power (hChan s) w N0 m)
        bCur st :=
    { deadline_le := hdead
      energy_le := henergy
      rate_ge := fun m s ↦ by rw [hrate m s]; norm_num [rMin]
      cost_le := hcost
      mem_B := hB
      mem_psi := fun _ _ ↦ IsBinary.one
      mem_P := fun _ ↦ discretizedPower_inFeasibleP (fun _ ↦ ⟨4, by omega⟩) (fun _ ↦ by norm_num) }
  have hlsp_ssp :=
    (jscp_feasible_and_lemmas_iff_lsp_ssp reqSvc nMax pMax cMax eMax rMin tasks bPrev cost _ _ _
      bCur st).mp ⟨hjscp, hL1, hL2, hL3⟩
  refine ⟨bPrev, bCur, st, reqSvc, nMax, pMax, eMax, cMax, rMin, tasks, cost, hChan,
    fUE, fMaxES, Rfh, Rbh, fMaxCS, w, N0, μ, hjscp, hlsp_ssp.1, hlsp_ssp.2, ?_, ?_, ?_⟩
  · simp [bCur]
  · exact deployChange_install bPrev bCur 0 0 (by simp [bPrev]) (by simp [bCur])
  · exact deployChange_uninstall bPrev bCur 0 1 (by simp [bPrev]) (by simp [bCur])

/-- Joint non-vacuity witness exercising local UE execution (`β_0 = 0`, unassociated UE)
simultaneously with ES–CS cloud forwarding (`β_1 = 1`, `b_1^{0,cs} = 1` when service `1` is
not deployed at any ES), verifying `InFeasibleB`, `InFeasibleBPrime`, and Lemmas 1–3. -/
theorem cloud_forwarding_and_local_exec_nonvacuity :
    ∃ (b : LongTermDecision (Fin 2) (Fin 2) (Fin 2))
      (st : ShortTermDecision (Fin 2))
      (reqSvc : Fin 2 → Fin 2) (nMax pMax : Fin 2 → ℝ),
      InFeasibleB nMax b ∧
      InFeasibleBPrime nMax b ∧
      SatisfiesLemma1 reqSvc b ∧
      SatisfiesLemma2 b ∧
      SatisfiesLemma3 reqSvc b ∧
      InFeasiblePsi st.offload ∧
      InFeasibleP pMax st.power ∧
      st.offload 0 = 0 ∧
      b.cloudForward 1 0 = 1 := by
  let b : LongTermDecision (Fin 2) (Fin 2) (Fin 2) :=
    { svcDeploy := fun _ n ↦ if n = 0 then 1 else 0
      userAssoc := fun m k ↦ if m = 1 ∧ k = 0 then 1 else 0
      taskDelegate := fun _ _ _ ↦ 0
      cloudForward := fun m k ↦ if m = 1 ∧ k = 0 then 1 else 0 }
  let st : ShortTermDecision (Fin 2) :=
    { offload := fun m ↦ if m = 1 then 1 else 0
      power := fun m ↦ if m = 1 then 1 else 0 }
  let reqSvc : Fin 2 → Fin 2 := fun m ↦ m
  let nMax : Fin 2 → ℝ := fun _ ↦ 2
  let pMax : Fin 2 → ℝ := fun _ ↦ 2
  have hbin : b.IsBinary := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro k n; fin_cases k <;> fin_cases n <;> simp [b, IsBinary.zero, IsBinary.one]
    · intro m k; fin_cases m <;> fin_cases k <;> simp [b, IsBinary.zero, IsBinary.one]
    · intro _ _ _; exact IsBinary.zero
    · intro m k; fin_cases m <;> fin_cases k <;> simp [b, IsBinary.zero, IsBinary.one]
  have hL1 : SatisfiesLemma1 reqSvc b := by
    intro m k
    fin_cases m <;> fin_cases k <;> simp [b, reqSvc]
  have hL2 : SatisfiesLemma2 b := by
    refine ⟨?_, ?_, ?_⟩
    · intro m k; fin_cases m <;> fin_cases k <;> simp [b]
    · intro m k; fin_cases m <;> fin_cases k <;> simp [b]
    · intro m k; fin_cases m <;> fin_cases k <;> simp [b]
  have hL3 : SatisfiesLemma3 reqSvc b := by
    intro m k k'
    fin_cases m <;> fin_cases k <;> fin_cases k' <;> simp [b, reqSvc]
  have hBPrime : InFeasibleBPrime nMax b := by
    refine ⟨hbin, ?_, ?_, ?_⟩
    · intro m; fin_cases m <;> simp [b]
    · intro k; fin_cases k <;> simp [b]
    · intro k; fin_cases k <;> simp [b, nMax]
  have hB : InFeasibleB nMax b := inFeasibleB_of_BPrime_and_lemma2 hBPrime hL2
  refine ⟨b, st, reqSvc, nMax, pMax, hB, hBPrime, hL1, hL2, hL3, ?_, ?_, ?_, ?_⟩
  · intro m; fin_cases m <;> simp [st, IsBinary.zero, IsBinary.one]
  · intro m; fin_cases m <;> simp [st, pMax]
  · simp [st]
  · simp [b]

end Papers.arxiv_2607_18288
