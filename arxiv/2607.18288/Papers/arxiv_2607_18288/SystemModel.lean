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

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hierarchical Edge-Cloud Computing System Model and JSCP Formulation

Formalization of Sections II and III.A (`main.tex:339–518`) of *Multi-Timescale Latent-Action
DRL for Joint Optimization in Edge-Cloud Networks* (`arXiv:2607.18288`).

## Main definitions

- `LongTermDecision`, `ShortTermDecision`, `TaskSpec`, `CostParams`: decision and parameter
  structures for the three-layer (user, edge, cloud) network model.
- `channelVec`, `snr`, `uplinkRate`, `radioLatency`, `fronthaulLatency`, `backhaulLatency`,
  `totalTransLatency`: wireless, fronthaul, and backhaul transmission latency models
  (Eqs. `eq:SNR`–`T_tot_ts`).
- `localProcLatency`, `edgeServiceRate`, `queueDelay`, `edgeProcLatency`, `cloudServiceRate`,
  `cloudProcLatency`, `totalProcLatency`: processing and queuing latency models
  (Eqs. `eq:T_ue_cp`–`T_tot_cp`).
- `fronthaulLatencyReform`, `backhaulLatencyReform`, `totalTransLatencyReform`,
  `totalProcLatencyReform`: decoupled reformulations from Proposition 1 (`eq_pro1`).
- `deployChange`, `servicePlacementCost`, `totalMonetaryCost`, `localEnergy`, `transEnergy`,
  `totalUserEnergy`: monetary cost and UE energy consumption models (Sections II.C–II.D).
- `e2eLatency`, `avgE2ELatency`, `InFeasibleB`, `InFeasibleBPrime`, `InFeasiblePsi`,
  `InFeasibleP`, `JSCPFeasible`, `LSPFeasible`, `SSPFeasible`: JSCP objective and feasible
  sets (`eq:Main`, `setb`–`setp`, `eq:long-term`, `eq:short-term`).

## Main results

- `channelVec_norm_sq`: norm-squared identity `‖√g · h̄‖² = g ‖h̄‖²`.
- `servicePlacementCost_install`, `servicePlacementCost_uninstall`,
  `servicePlacementCost_unchanged`: exact case characterization of Eq. (`eq:deploy_cost`).
- `edgeServiceRate_pos`, `edgeServiceRate_le_max`, `edgeServiceRate_ge_div_max`: bounds on the
  dynamically shared ES service rate `f_n^k[t]`.
- `totalUserEnergy_local`, `totalUserEnergy_offload`, `transEnergy_eq_mul_radioLatency`:
  exact energy characterizations under binary offloading decisions.
-/

public section

namespace Papers.arxiv_2607_18288

/-! ### Binary Predicates and Decision Structures -/

/-- Real-valued binary indicator constraint `x ∈ {0, 1}` used in the MINLP formulation
(`main.tex:501, 509, 547`). -/
def IsBinary (x : ℝ) : Prop :=
  x = 0 ∨ x = 1

/-- `0` is a binary value. -/
theorem IsBinary.zero : IsBinary 0 :=
  Or.inl rfl

/-- `1` is a binary value. -/
theorem IsBinary.one : IsBinary 1 :=
  Or.inr rfl

/-- Extract the disjunction `x = 0 ∨ x = 1` from `IsBinary x`. -/
theorem IsBinary.eq_zero_or_one {x : ℝ} (hx : IsBinary x) : x = 0 ∨ x = 1 :=
  hx

/-- Construct `IsBinary x` from `x = 0 ∨ x = 1`. -/
theorem IsBinary.of_eq_zero_or_one {x : ℝ} (h : x = 0 ∨ x = 1) : IsBinary x :=
  h

/-- Every binary real value is nonnegative. -/
theorem IsBinary.nonneg {x : ℝ} (hx : IsBinary x) : 0 ≤ x := by
  rcases hx with rfl | rfl <;> norm_num

/-- Every binary real value is at most `1`. -/
theorem IsBinary.le_one {x : ℝ} (hx : IsBinary x) : x ≤ 1 := by
  rcases hx with rfl | rfl <;> norm_num

/-- Every binary real value is idempotent (`x * x = x`). -/
theorem IsBinary.mul_self {x : ℝ} (hx : IsBinary x) : x * x = x := by
  rcases hx with rfl | rfl <;> norm_num

/-- The product of two binary real values is binary. -/
theorem IsBinary.mul {x y : ℝ} (hx : IsBinary x) (hy : IsBinary y) : IsBinary (x * y) := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · simpa using IsBinary.zero
  · simpa using IsBinary.zero
  · simpa using IsBinary.zero
  · simpa using IsBinary.one

/-- If `x, y ∈ {0, 1}` with `y ≤ x`, then `x - y ∈ {0, 1}`. -/
theorem IsBinary.sub_of_le {x y : ℝ} (hx : IsBinary x) (hy : IsBinary y) (h : y ≤ x) :
    IsBinary (x - y) := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · simpa using IsBinary.zero
  · linarith
  · simpa using IsBinary.one
  · simpa using IsBinary.zero

/-- If `s` is a finite sum of binary real values bounded above by `1`, then `s` is binary. -/
theorem IsBinary.of_finset_sum_le_one {ι : Type*} {s : Finset ι} {f : ι → ℝ}
    (hbin : ∀ i ∈ s, IsBinary (f i)) (hle : ∑ i ∈ s, f i ≤ 1) :
    IsBinary (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using IsBinary.zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha] at hle ⊢
    have ha_bin : IsBinary (f a) := hbin a (Finset.mem_insert_self a s)
    have hs_le : ∑ i ∈ s, f i ≤ 1 := by linarith [ha_bin.nonneg]
    have hs_bin : IsBinary (∑ i ∈ s, f i) :=
      ih (fun i hi ↦ hbin i (Finset.mem_insert_of_mem hi)) hs_le
    rcases ha_bin with ha0 | ha1 <;> rcases hs_bin with hs0 | hs1
    · rw [ha0, hs0]; simpa using IsBinary.zero
    · rw [ha0, hs1]; simpa using IsBinary.one
    · rw [ha1, hs0]; simpa using IsBinary.one
    · linarith

/-- Long-term binary decision vector `b[t] = {b_n^k[t], b_m^k[t], b_m^{k,k'}[t], b_m^{k,cs}[t]}`
for service placement, user association, ES–ES delegation, and ES–CS forwarding
(`main.tex:361–368, 483`). -/
@[ext]
structure LongTermDecision (UE ES Svc : Type*) where
  /-- Service placement indicator `b_n^k[t]` at ES `k` for service `n`. -/
  svcDeploy : ES → Svc → ℝ
  /-- User association indicator `b_m^k[t]` connecting UE `m` to ES `k`. -/
  userAssoc : UE → ES → ℝ
  /-- ES–ES task delegation indicator `b_m^{k,k'}[t]` from ES `k` to ES `k'`. -/
  taskDelegate : UE → ES → ES → ℝ
  /-- ES–CS cloud-forwarding indicator `b_m^{k,cs}[t]` from ES `k` to the cloud. -/
  cloudForward : UE → ES → ℝ

/-- Short-term decision vector `(β[t_s], p[t_s])` for task offloading and UE transmit power
(`main.tex:361, 483–484`). -/
@[ext]
structure ShortTermDecision (UE : Type*) where
  /-- Task offloading decision `β_m[t_s] ∈ {0, 1}` (`1` offload, `0` local execution). -/
  offload : UE → ℝ
  /-- Uplink transmit power `p_m[t_s]` of UE `m`. -/
  power : UE → ℝ

/-- Computation task tuple `J_m[t_s] = (τ_m^{max}[t_s], D_m[t_s], C_m[t_s])`
(`main.tex:361`). -/
@[ext]
structure TaskSpec where
  /-- Task completion deadline `τ_m^{max}[t_s]`. -/
  deadline : ℝ
  /-- Task input data size `D_m[t_s]`. -/
  dataSize : ℝ
  /-- Required CPU cycles `C_m[t_s]`. -/
  cpuCycles : ℝ

/-- Monetary cost parameters `(ρ^i, ρ^u, ρ^o, ρ^{cs})` (`main.tex:447–459`). -/
@[ext]
structure CostParams where
  /-- Service installation cost `ρ^i` (`$/service`). -/
  installCost : ℝ
  /-- Service uninstallation cost `ρ^u` (`$/service`). -/
  uninstallCost : ℝ
  /-- Service operation cost `ρ^o` (`$/service`). -/
  operateCost : ℝ
  /-- Cloud processing cost `ρ^{cs}` (`$/request`). -/
  cloudCost : ℝ

/-- Componentwise binary integrality constraint `b[t] ∈ {0, 1}` (`setb_a`, `main.tex:501`). -/
structure LongTermDecision.IsBinary {UE ES Svc : Type*}
    (b : LongTermDecision UE ES Svc) : Prop where
  /-- Every service placement indicator `b_n^k[t]` is in `{0, 1}`. -/
  svcDeploy_bin : ∀ (k : ES) (n : Svc), Papers.arxiv_2607_18288.IsBinary (b.svcDeploy k n)
  /-- Every user association indicator `b_m^k[t]` is in `{0, 1}`. -/
  userAssoc_bin : ∀ (m : UE) (k : ES), Papers.arxiv_2607_18288.IsBinary (b.userAssoc m k)
  /-- Every task delegation indicator `b_m^{k,k'}[t]` is in `{0, 1}`. -/
  taskDelegate_bin :
    ∀ (m : UE) (k k' : ES), Papers.arxiv_2607_18288.IsBinary (b.taskDelegate m k k')
  /-- Every cloud forwarding indicator `b_m^{k,cs}[t]` is in `{0, 1}`. -/
  cloudForward_bin : ∀ (m : UE) (k : ES), Papers.arxiv_2607_18288.IsBinary (b.cloudForward m k)

/-! ### Section II.A: Multi-Layer Transmission Latency Model -/

/-- Equal FDMA bandwidth `w = W / M` allocated per UE (`main.tex:374`). -/
@[expose] noncomputable def ueBandwidth (totalBandwidth : ℝ) (numUE : ℕ) : ℝ :=
  totalBandwidth / (numUE : ℝ)

/-- When total bandwidth numerically equals the number of UEs `M ≠ 0`, each UE receives unit
bandwidth `w = 1`. -/
theorem ueBandwidth_self {numUE : ℕ} (h : numUE ≠ 0) :
    ueBandwidth (numUE : ℝ) numUE = 1 := by
  unfold ueBandwidth
  exact div_self (Nat.cast_ne_zero.mpr h)

/-- Wireless channel vector `h_m^k[t_s] = √(g_m^k[t]) · h̄_m^k[t_s]` in `ℂ^L`
(`main.tex:374`). -/
@[expose] noncomputable def channelVec {L : ℕ} (largeScaleGain : ℝ)
    (smallScaleFading : EuclideanSpace ℂ (Fin L)) : EuclideanSpace ℂ (Fin L) :=
  Real.sqrt largeScaleGain • smallScaleFading

/-- Norm-squared identity `‖h_m^k[t_s]‖² = g_m^k[t] · ‖h̄_m^k[t_s]‖²` for `g_m^k[t] ≥ 0`. -/
theorem channelVec_norm_sq {L : ℕ} {g : ℝ} (hg : 0 ≤ g)
    (hBar : EuclideanSpace ℂ (Fin L)) :
    ‖channelVec g hBar‖ ^ 2 = g * ‖hBar‖ ^ 2 := by
  rw [channelVec, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg g), mul_pow,
    Real.sq_sqrt hg]

/-- Signal-to-noise ratio `γ_m^k[t_s] = p_m[t_s] ‖h_m^k[t_s]‖² / (w N_0)`
(`eq:SNR`, `main.tex:378`). -/
@[expose] noncomputable def snr {L : ℕ} (p : ℝ) (h : EuclideanSpace ℂ (Fin L))
    (w N0 : ℝ) : ℝ :=
  p * ‖h‖ ^ 2 / (w * N0)

/-- Evaluating SNR given an explicit squared channel norm `‖h‖² = c`. -/
theorem snr_eq_of_norm_sq {L : ℕ} {p w N0 c : ℝ} {h : EuclideanSpace ℂ (Fin L)}
    (hn : ‖h‖ ^ 2 = c) : snr p h w N0 = p * c / (w * N0) := by
  unfold snr
  rw [hn]

/-- The SNR `γ_m^k[t_s]` is nonnegative when transmit power, bandwidth, and noise density are
nonnegative. -/
theorem snr_nonneg {L : ℕ} {p w N0 : ℝ} (hp : 0 ≤ p) (hw : 0 ≤ w) (hN0 : 0 ≤ N0)
    (h : EuclideanSpace ℂ (Fin L)) : 0 ≤ snr p h w N0 := by
  unfold snr
  positivity

/-- Uplink data rate `R_m[t_s] = ∑_{k ∈ K} b_m^k[t] (w / ln 2) ln(1 + γ_m^k[t_s])`
(`eq:Rm`, `main.tex:382`). -/
@[expose] noncomputable def uplinkRate {UE ES Svc : Type*} [Fintype ES] {L : ℕ}
    (b : LongTermDecision UE ES Svc) (p : UE → ℝ)
    (h : UE → ES → EuclideanSpace ℂ (Fin L)) (w N0 : ℝ) (m : UE) : ℝ :=
  ∑ k : ES, b.userAssoc m k * (w / Real.log 2) * Real.log (1 + snr (p m) (h m k) w N0)

/-- Under binary association and positive bandwidth/noise with nonnegative power, the uplink
data rate `R_m[t_s]` is nonnegative. -/
theorem uplinkRate_nonneg {UE ES Svc : Type*} [Fintype ES] {L : ℕ}
    (b : LongTermDecision UE ES Svc) (hb : b.IsBinary) {p : UE → ℝ} (hp : ∀ m, 0 ≤ p m)
    (h : UE → ES → EuclideanSpace ℂ (Fin L)) {w N0 : ℝ} (hw : 0 ≤ w) (hN0 : 0 ≤ N0) (m : UE) :
    0 ≤ uplinkRate b p h w N0 m := by
  apply Finset.sum_nonneg
  intro k _
  have hsnr : 0 ≤ snr (p m) (h m k) w N0 := snr_nonneg (hp m) hw hN0 (h m k)
  have hlog1 : 0 ≤ Real.log (1 + snr (p m) (h m k) w N0) :=
    Real.log_nonneg (by linarith)
  have hba : 0 ≤ b.userAssoc m k := (hb.userAssoc_bin m k).nonneg
  have hlog2 : 0 ≤ Real.log 2 := (Real.log_pos (by norm_num)).le
  exact mul_nonneg (mul_nonneg hba (div_nonneg hw hlog2)) hlog1

/-- When UE `m` associates exclusively with ES `k0`, its uplink rate reduces to the single-link
Shannon rate `(w / ln 2) ln(1 + γ_m^{k0}[t_s])`. -/
theorem uplinkRate_of_unique_assoc {UE ES Svc : Type*} [Fintype ES] {L : ℕ}
    (b : LongTermDecision UE ES Svc) (p : UE → ℝ)
    (h : UE → ES → EuclideanSpace ℂ (Fin L)) (w N0 : ℝ) (m : UE) (k0 : ES)
    (hk0 : b.userAssoc m k0 = 1) (hother : ∀ k : ES, k ≠ k0 → b.userAssoc m k = 0) :
    uplinkRate b p h w N0 m = (w / Real.log 2) * Real.log (1 + snr (p m) (h m k0) w N0) := by
  unfold uplinkRate
  rw [Finset.sum_eq_single k0]
  · rw [hk0, one_mul]
  · intro k _ hk
    rw [hother k hk, zero_mul, zero_mul]
  · intro hmem
    exact (hmem (Finset.mem_univ k0)).elim

/-- Wireless uplink transmission latency `τ_m^k[t_s] = β_m[t_s] D_m[t_s] / R_m[t_s]`
(`eq:T_mk_radio`, `main.tex:386`). -/
@[expose] noncomputable def radioLatency (β D R : ℝ) : ℝ :=
  β * D / R

/-- Under full offloading (`β = 1`), uplink radio latency equals `D / R`. -/
theorem radioLatency_offload_one (D R : ℝ) : radioLatency 1 D R = D / R := by
  unfold radioLatency
  rw [one_mul]

/-- Under local execution (`β = 0`), uplink radio latency vanishes. -/
theorem radioLatency_offload_zero (D R : ℝ) : radioLatency 0 D R = 0 := by
  unfold radioLatency
  rw [zero_mul, zero_div]

/-- Coupled worst-case fronthaul transmission latency from ES `k` (`eq:T_kk_ts`, `main.tex:393`).
Here `reqSvc m` denotes the service `n ∈ N` requested by UE `m`, and `Rfh` is the fronthaul
rate `R_k^{k'}`. -/
@[expose] noncomputable def fronthaulLatency {UE ES Svc : Type*} [Fintype UE] [Fintype ES]
    [DecidableEq ES] (b : LongTermDecision UE ES Svc) (reqSvc : UE → Svc)
    (β D : UE → ℝ) (Rfh : ℝ) (k : ES) : ℝ :=
  (∑ m : UE, b.userAssoc m k *
    ∑ k' ∈ Finset.univ.erase k,
      b.taskDelegate m k k' * b.svcDeploy k' (reqSvc m) * β m * D m) / Rfh

/-- Decoupled reformulation of fronthaul transmission latency from Proposition 1
(`eq:T_kk_ts_reform`, `main.tex:562`). -/
@[expose] noncomputable def fronthaulLatencyReform {UE ES Svc : Type*} [Fintype UE] [Fintype ES]
    [DecidableEq ES] (b : LongTermDecision UE ES Svc)
    (β D : UE → ℝ) (Rfh : ℝ) (k : ES) : ℝ :=
  (∑ m : UE, ∑ k' ∈ Finset.univ.erase k, b.taskDelegate m k k' * β m * D m) / Rfh

/-- If no task is delegated away from ES `k`, the reformulated fronthaul latency at ES `k`
vanishes. -/
theorem fronthaulLatencyReform_eq_zero_of_no_delegate {UE ES Svc : Type*} [Fintype UE]
    [Fintype ES] [DecidableEq ES] (b : LongTermDecision UE ES Svc)
    (β D : UE → ℝ) (Rfh : ℝ) (k : ES)
    (h : ∀ (m : UE), ∀ k' ∈ Finset.univ.erase k, b.taskDelegate m k k' = 0) :
    fronthaulLatencyReform b β D Rfh k = 0 := by
  unfold fronthaulLatencyReform
  have hsum :
      (∑ m : UE, ∑ k' ∈ Finset.univ.erase k, b.taskDelegate m k k' * β m * D m) = 0 := by
    apply Finset.sum_eq_zero
    intro m _
    apply Finset.sum_eq_zero
    intro k' hk'
    rw [h m k' hk', zero_mul, zero_mul]
  rw [hsum, zero_div]

/-- When exactly one UE `m0` delegates from ES `k` to a single assistant ES `k1 ≠ k`, the
reformulated fronthaul latency at ES `k` equals `β m0 * D m0 / Rfh`. -/
theorem fronthaulLatencyReform_of_unique_delegate {UE ES Svc : Type*} [Fintype UE] [Fintype ES]
    [DecidableEq ES] (b : LongTermDecision UE ES Svc) (β D : UE → ℝ) (Rfh : ℝ)
    (k : ES) (m0 : UE) (k1 : ES) (hk1 : k1 ∈ Finset.univ.erase k)
    (h1 : b.taskDelegate m0 k k1 = 1)
    (hother : ∀ (m : UE), ∀ k' ∈ Finset.univ.erase k,
      (m ≠ m0 ∨ k' ≠ k1) → b.taskDelegate m k k' = 0) :
    fronthaulLatencyReform b β D Rfh k = β m0 * D m0 / Rfh := by
  unfold fronthaulLatencyReform
  congr 1
  rw [Finset.sum_eq_single m0]
  · rw [Finset.sum_eq_single k1]
    · rw [h1, one_mul]
    · intro k' hk' hne
      rw [hother m0 k' hk' (Or.inr hne), zero_mul, zero_mul]
    · intro hmem; exact (hmem hk1).elim
  · intro m _ hm
    apply Finset.sum_eq_zero
    intro k' hk'
    rw [hother m k' hk' (Or.inl hm), zero_mul, zero_mul]
  · intro hmem; exact (hmem (Finset.mem_univ m0)).elim

/-- Congruence helper: `fronthaulLatency` equals `fronthaulLatencyReform` whenever every
three-way binary product `b_m^k b_m^{k,k'} b_{n(m)}^{k'}` simplifies to `b_m^{k,k'}`. -/
theorem fronthaulLatency_eq_reform_of_mul_eq {UE ES Svc : Type*} [Fintype UE] [Fintype ES]
    [DecidableEq ES] (b : LongTermDecision UE ES Svc) (reqSvc : UE → Svc)
    (β D : UE → ℝ) (Rfh : ℝ) (k : ES)
    (h : ∀ (m : UE), ∀ k' ∈ Finset.univ.erase k,
      b.userAssoc m k * (b.taskDelegate m k k' * b.svcDeploy k' (reqSvc m)) =
      b.taskDelegate m k k') :
    fronthaulLatency b reqSvc β D Rfh k = fronthaulLatencyReform b β D Rfh k := by
  unfold fronthaulLatency fronthaulLatencyReform
  congr 1
  apply Finset.sum_congr rfl
  intro m _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k' hk'
  calc
    b.userAssoc m k * (b.taskDelegate m k k' * b.svcDeploy k' (reqSvc m) * β m * D m)
      = (b.userAssoc m k * (b.taskDelegate m k k' * b.svcDeploy k' (reqSvc m))) *
          β m * D m := by ring
    _ = b.taskDelegate m k k' * β m * D m := by rw [h m k' hk']

/-- Coupled worst-case backhaul transmission latency from ES `k` to CS
(`eq:T_kc_ts_bottleneck`, `main.tex:400`). -/
@[expose] noncomputable def backhaulLatency {UE ES Svc : Type*} [Fintype UE]
    (b : LongTermDecision UE ES Svc) (β D : UE → ℝ) (Rbh : ℝ) (k : ES) : ℝ :=
  (∑ m : UE, b.cloudForward m k * b.userAssoc m k * β m * D m) / Rbh

/-- If no task is forwarded from ES `k` to the cloud, backhaul latency at ES `k` vanishes. -/
theorem backhaulLatency_eq_zero_of_no_cloud {UE ES Svc : Type*} [Fintype UE]
    (b : LongTermDecision UE ES Svc) (β D : UE → ℝ) (Rbh : ℝ) (k : ES)
    (h : ∀ m : UE, b.cloudForward m k = 0) :
    backhaulLatency b β D Rbh k = 0 := by
  unfold backhaulLatency
  have hsum : (∑ m : UE, b.cloudForward m k * b.userAssoc m k * β m * D m) = 0 :=
    Finset.sum_eq_zero fun m _ ↦ by rw [h m, zero_mul, zero_mul, zero_mul]
  rw [hsum, zero_div]

/-- Decoupled reformulation of backhaul transmission latency from Proposition 1
(`eq:T_kc_ts_bottleneck_reform`, `main.tex:563`). -/
@[expose] noncomputable def backhaulLatencyReform {UE ES Svc : Type*} [Fintype UE]
    (b : LongTermDecision UE ES Svc) (β D : UE → ℝ) (Rbh : ℝ) (k : ES) : ℝ :=
  (∑ m : UE, b.cloudForward m k * β m * D m) / Rbh

/-- Congruence helper: `backhaulLatency` equals `backhaulLatencyReform` whenever every product
`b_m^{k,cs} b_m^k` simplifies to `b_m^{k,cs}`. -/
theorem backhaulLatency_eq_reform_of_mul_eq {UE ES Svc : Type*} [Fintype UE]
    (b : LongTermDecision UE ES Svc) (β D : UE → ℝ) (Rbh : ℝ) (k : ES)
    (h : ∀ m : UE, b.cloudForward m k * b.userAssoc m k = b.cloudForward m k) :
    backhaulLatency b β D Rbh k = backhaulLatencyReform b β D Rbh k := by
  unfold backhaulLatency backhaulLatencyReform
  congr 1
  apply Finset.sum_congr rfl
  intro m _
  rw [h m]

/-- Total transmission latency of an offloaded task from UE `m` (`T_tot_ts`, `main.tex:407–408`),
using exact nonempty finite maximum over all edge servers `k ∈ K`. -/
@[expose] noncomputable def totalTransLatency {UE ES Svc : Type*} [Fintype UE] [Fintype ES]
    [DecidableEq ES] [Nonempty ES] (b : LongTermDecision UE ES Svc) (reqSvc : UE → Svc)
    (β D : UE → ℝ) (Rradio : ℝ) (Rfh Rbh : ES → ℝ) (m : UE) : ℝ :=
  radioLatency (β m) (D m) Rradio +
    Finset.univ.sup' Finset.univ_nonempty fun k : ES ↦
      backhaulLatency b β D (Rbh k) k + fronthaulLatency b reqSvc β D (Rfh k) k

/-- Reformulated total transmission latency substituting Proposition 1's decoupled fronthaul and
backhaul expressions (`eq:T_kk_ts_reform`, `eq:T_kc_ts_bottleneck_reform`). -/
@[expose] noncomputable def totalTransLatencyReform {UE ES Svc : Type*} [Fintype UE] [Fintype ES]
    [DecidableEq ES] [Nonempty ES] (b : LongTermDecision UE ES Svc)
    (β D : UE → ℝ) (Rradio : ℝ) (Rfh Rbh : ES → ℝ) (m : UE) : ℝ :=
  radioLatency (β m) (D m) Rradio +
    Finset.univ.sup' Finset.univ_nonempty fun k : ES ↦
      backhaulLatencyReform b β D (Rbh k) k + fronthaulLatencyReform b β D (Rfh k) k

/-- Congruence helper: `totalTransLatency` equals `totalTransLatencyReform` whenever fronthaul
and backhaul latencies agree at every ES `k`. -/
theorem totalTransLatency_eq_reform_of_eq {UE ES Svc : Type*} [Fintype UE] [Fintype ES]
    [DecidableEq ES] [Nonempty ES] (b : LongTermDecision UE ES Svc) (reqSvc : UE → Svc)
    (β D : UE → ℝ) (Rradio : ℝ) (Rfh Rbh : ES → ℝ) (m : UE)
    (hfh : ∀ k : ES, fronthaulLatency b reqSvc β D (Rfh k) k =
      fronthaulLatencyReform b β D (Rfh k) k)
    (hbh : ∀ k : ES, backhaulLatency b β D (Rbh k) k =
      backhaulLatencyReform b β D (Rbh k) k) :
    totalTransLatency b reqSvc β D Rradio Rfh Rbh m =
    totalTransLatencyReform b β D Rradio Rfh Rbh m := by
  unfold totalTransLatency totalTransLatencyReform
  congr 1
  apply Finset.sup'_congr Finset.univ_nonempty rfl
  intro k _
  rw [hbh k, hfh k]

/-- Upper bound on `totalTransLatency` from bounds on radio latency and per-ES backhaul plus
fronthaul latency. -/
theorem totalTransLatency_le_add_of_bounds {UE ES Svc : Type*} [Fintype UE] [Fintype ES]
    [DecidableEq ES] [Nonempty ES] (b : LongTermDecision UE ES Svc) (reqSvc : UE → Svc)
    (β D : UE → ℝ) (Rradio : ℝ) (Rfh Rbh : ES → ℝ) (m : UE) {a c : ℝ}
    (hr : radioLatency (β m) (D m) Rradio ≤ a)
    (hnet : ∀ k : ES,
      backhaulLatency b β D (Rbh k) k + fronthaulLatency b reqSvc β D (Rfh k) k ≤ c) :
    totalTransLatency b reqSvc β D Rradio Rfh Rbh m ≤ a + c := by
  unfold totalTransLatency
  have hsup :
      (Finset.univ.sup' Finset.univ_nonempty fun k : ES ↦
        backhaulLatency b β D (Rbh k) k + fronthaulLatency b reqSvc β D (Rfh k) k) ≤ c :=
    Finset.sup'_le _ _ fun k _ ↦ hnet k
  linarith

/-! ### Section II.B: Processing and Queuing Latency Model -/

/-- Local processing time `τ_m^{ue}[t_s] = (1 - β_m[t_s]) C_m[t_s] / f_m`
(`eq:T_ue_cp`, `main.tex:415`). -/
@[expose] noncomputable def localProcLatency (β C fUE : ℝ) : ℝ :=
  (1 - β) * C / fUE

/-- Under full offloading (`β = 1`), local UE processing latency vanishes. -/
theorem localProcLatency_offload_one (C fUE : ℝ) : localProcLatency 1 C fUE = 0 := by
  unfold localProcLatency
  rw [sub_self, zero_mul, zero_div]

/-- Under local execution (`β = 0`), local UE processing latency equals `C / f_m`. -/
theorem localProcLatency_offload_zero (C fUE : ℝ) : localProcLatency 0 C fUE = C / fUE := by
  unfold localProcLatency
  rw [sub_zero, one_mul]

/-- Dynamically allocated edge service processing rate
`f_n^k[t] = f_{max}^k / ∑_{n ∈ N} b_n^k[t]` (`main.tex:421`). -/
@[expose] noncomputable def edgeServiceRate {UE ES Svc : Type*} [Fintype Svc]
    (b : LongTermDecision UE ES Svc) (fMax : ES → ℝ) (k : ES) : ℝ :=
  fMax k / ∑ n : Svc, b.svcDeploy k n

/-- When ES `k` deploys exactly one service (`∑_n b_n^k[t] = 1`), its allocated service rate
equals its full capacity `f_{max}^k`. -/
theorem edgeServiceRate_of_sum_eq_one {UE ES Svc : Type*} [Fintype Svc]
    (b : LongTermDecision UE ES Svc) (fMax : ES → ℝ) (k : ES)
    (h : ∑ n : Svc, b.svcDeploy k n = 1) :
    edgeServiceRate b fMax k = fMax k := by
  unfold edgeServiceRate
  rw [h, div_one]

/-- Under constraint `1 ≤ ∑_n b_n^k[t]` and `0 < f_{max}^k`, the allocated edge service rate is
strictly positive. -/
theorem edgeServiceRate_pos {UE ES Svc : Type*} [Fintype Svc]
    (b : LongTermDecision UE ES Svc) (fMax : ES → ℝ) (k : ES)
    (hf : 0 < fMax k) (hdep : 1 ≤ ∑ n : Svc, b.svcDeploy k n) :
    0 < edgeServiceRate b fMax k := by
  unfold edgeServiceRate
  exact div_pos hf (by linarith)

/-- Under `1 ≤ ∑_n b_n^k[t]` and `0 ≤ f_{max}^k`, the allocated edge service rate never exceeds
the maximum ES capacity `f_{max}^k`. -/
theorem edgeServiceRate_le_max {UE ES Svc : Type*} [Fintype Svc]
    (b : LongTermDecision UE ES Svc) (fMax : ES → ℝ) (k : ES)
    (hf : 0 ≤ fMax k) (hdep : 1 ≤ ∑ n : Svc, b.svcDeploy k n) :
    edgeServiceRate b fMax k ≤ fMax k := by
  unfold edgeServiceRate
  exact div_le_self hf hdep

/-- Under `1 ≤ ∑_n b_n^k[t] ≤ N_k^{max}` and `0 ≤ f_{max}^k`, the allocated edge service rate
is at least `f_{max}^k / N_k^{max}`. -/
theorem edgeServiceRate_ge_div_max {UE ES Svc : Type*} [Fintype Svc]
    (b : LongTermDecision UE ES Svc) (fMax : ES → ℝ) (nMax : ES → ℝ) (k : ES)
    (hf : 0 ≤ fMax k) (hlow : 1 ≤ ∑ n : Svc, b.svcDeploy k n)
    (hhigh : ∑ n : Svc, b.svcDeploy k n ≤ nMax k) :
    fMax k / nMax k ≤ edgeServiceRate b fMax k := by
  unfold edgeServiceRate
  exact div_le_div_of_nonneg_left hf (by linarith) hhigh

/-- Queuing delay `∑_{i=1}^{i_m - 1} C(q_i) / f` accumulated from tasks queued ahead of task
`J_m[t_s]` at an ES or the CS (`main.tex:422, 431`). -/
@[expose] noncomputable def queueDelay (precedingCycles : List ℝ) (rate : ℝ) : ℝ :=
  (precedingCycles.map (· / rate)).sum

/-- Factoring the common service rate out of the queuing delay sum. -/
theorem queueDelay_eq_sum_div (precedingCycles : List ℝ) (rate : ℝ) :
    queueDelay precedingCycles rate = precedingCycles.sum / rate := by
  induction precedingCycles with
  | nil => simp [queueDelay]
  | cons c cs ih =>
    simp only [queueDelay, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, add_div]

/-- Queuing delay is nonnegative when all queued cycle counts are nonnegative and the service
rate is positive. -/
theorem queueDelay_nonneg {precedingCycles : List ℝ} {rate : ℝ}
    (hc : ∀ c ∈ precedingCycles, 0 ≤ c) (hr : 0 < rate) :
    0 ≤ queueDelay precedingCycles rate := by
  rw [queueDelay_eq_sum_div]
  exact div_nonneg (List.sum_nonneg hc) hr.le

/-- Processing latency `τ_m^{k,cp}[t_s] = τ_m^{es,q}[t_s] + β_m[t_s] C_m[t_s] / f_n^k[t]` at
ES `k` (`eq:T_c_ES`, `main.tex:425`). -/
@[expose] noncomputable def edgeProcLatency (precedingCycles : List ℝ) (β C fES : ℝ) : ℝ :=
  queueDelay precedingCycles fES + β * C / fES

/-- With an empty queue ahead of the task, edge processing latency equals `β C / f_n^k`. -/
theorem edgeProcLatency_empty_queue (β C fES : ℝ) :
    edgeProcLatency [] β C fES = β * C / fES := by
  unfold edgeProcLatency queueDelay
  simp

/-- Queue length evolution `I_n^k[t_s + 1] = I_n^k[t_s] - I_n^{out}[t_s] + I_n^{in}[t_s + 1]`
(`main.tex:427`). -/
@[expose] def queueLengthNext (cur outLen inLen : ℤ) : ℤ :=
  cur - outLen + inLen

/-- Cloud service processing rate `f^{cs} = f_{max}^{cs} / N` (`main.tex:370`). -/
@[expose] noncomputable def cloudServiceRate (fMaxCS : ℝ) (numSvc : ℕ) : ℝ :=
  fMaxCS / (numSvc : ℝ)

/-- Processing latency `τ_m^{cs,cp}[t_s] = τ_m^{cs,q}[t_s] + β_m[t_s] C_m[t_s] / f^{cs}` at
the CS (`eq:T_c_cp`, `main.tex:433`). -/
@[expose] noncomputable def cloudProcLatency (precedingCycles : List ℝ) (β C fCS : ℝ) : ℝ :=
  queueDelay precedingCycles fCS + β * C / fCS

/-- With an empty queue ahead of the task, cloud processing latency equals `β C / f^{cs}`. -/
theorem cloudProcLatency_empty_queue (β C fCS : ℝ) :
    cloudProcLatency [] β C fCS = β * C / fCS := by
  unfold cloudProcLatency queueDelay
  simp

/-- Coupled edge/cloud processing latency summand for ES `k` inside `max_{∀ k}` in Eq.
(`T_tot_cp`, `main.tex:438–443`). -/
@[expose] def edgeProcTerm {UE ES Svc : Type*} [Fintype ES] [DecidableEq ES]
    (b : LongTermDecision UE ES Svc) (n : Svc)
    (tauES : ES → ℝ) (tauCS : ℝ) (m : UE) (k : ES) : ℝ :=
  b.userAssoc m k * b.svcDeploy k n * tauES k *
      (1 - (∑ k' ∈ Finset.univ.erase k, b.taskDelegate m k k') - b.cloudForward m k) +
    b.userAssoc m k *
      (∑ k' ∈ Finset.univ.erase k, b.taskDelegate m k k' * b.svcDeploy k' n * tauES k') +
    b.userAssoc m k * b.cloudForward m k * tauCS

/-- Decoupled edge/cloud processing latency summand for ES `k` inside `max_{∀ k}` in
Proposition 1 Eq. (`T_tot_cp_reform`, `main.tex:564–565`). -/
@[expose] def edgeProcTermReform {UE ES Svc : Type*} [Fintype ES] [DecidableEq ES]
    (b : LongTermDecision UE ES Svc)
    (tauES : ES → ℝ) (tauCS : ℝ) (m : UE) (k : ES) : ℝ :=
  (b.userAssoc m k -
      (∑ k' ∈ Finset.univ.erase k, b.taskDelegate m k k') - b.cloudForward m k) * tauES k +
    (∑ k' ∈ Finset.univ.erase k, b.taskDelegate m k k' * tauES k') +
    b.cloudForward m k * tauCS

/-- Total processing latency `τ_m^{cp}[t_s]` in its coupled form (`T_tot_cp`,
`main.tex:438–443`). -/
@[expose] def totalProcLatency {UE ES Svc : Type*} [Fintype ES] [DecidableEq ES] [Nonempty ES]
    (b : LongTermDecision UE ES Svc) (n : Svc)
    (tauUE : ℝ) (tauES : ES → ℝ) (tauCS : ℝ) (m : UE) : ℝ :=
  tauUE + Finset.univ.sup' Finset.univ_nonempty (edgeProcTerm b n tauES tauCS m)

/-- Total processing latency `τ_m^{cp}[t_s]` in its decoupled form from Proposition 1
(`T_tot_cp_reform`, `main.tex:564–565`). -/
@[expose] def totalProcLatencyReform {UE ES Svc : Type*} [Fintype ES] [DecidableEq ES]
    [Nonempty ES] (b : LongTermDecision UE ES Svc)
    (tauUE : ℝ) (tauES : ES → ℝ) (tauCS : ℝ) (m : UE) : ℝ :=
  tauUE + Finset.univ.sup' Finset.univ_nonempty (edgeProcTermReform b tauES tauCS m)

/-- Congruence helper: `edgeProcTerm` equals `edgeProcTermReform` whenever the three binary
coefficient reductions hold at ES `k`. -/
theorem edgeProcTerm_eq_reform_of_coeff_eq {UE ES Svc : Type*} [Fintype ES] [DecidableEq ES]
    (b : LongTermDecision UE ES Svc) (n : Svc) (tauES : ES → ℝ) (tauCS : ℝ) (m : UE) (k : ES)
    (h1 : b.userAssoc m k * b.svcDeploy k n *
        (1 - (∑ k' ∈ Finset.univ.erase k, b.taskDelegate m k k') - b.cloudForward m k) =
      b.userAssoc m k - (∑ k' ∈ Finset.univ.erase k, b.taskDelegate m k k') - b.cloudForward m k)
    (h2 : ∀ k' ∈ Finset.univ.erase k,
      b.userAssoc m k * (b.taskDelegate m k k' * b.svcDeploy k' n) = b.taskDelegate m k k')
    (h3 : b.userAssoc m k * b.cloudForward m k = b.cloudForward m k) :
    edgeProcTerm b n tauES tauCS m k = edgeProcTermReform b tauES tauCS m k := by
  unfold edgeProcTerm edgeProcTermReform
  have ht1 :
      b.userAssoc m k * b.svcDeploy k n * tauES k *
          (1 - (∑ k' ∈ Finset.univ.erase k, b.taskDelegate m k k') - b.cloudForward m k) =
        (b.userAssoc m k -
          (∑ k' ∈ Finset.univ.erase k, b.taskDelegate m k k') - b.cloudForward m k) * tauES k := by
    calc
      b.userAssoc m k * b.svcDeploy k n * tauES k *
          (1 - (∑ k' ∈ Finset.univ.erase k, b.taskDelegate m k k') - b.cloudForward m k)
        = (b.userAssoc m k * b.svcDeploy k n *
            (1 - (∑ k' ∈ Finset.univ.erase k, b.taskDelegate m k k') - b.cloudForward m k)) *
            tauES k := by ring
      _ = (b.userAssoc m k -
            (∑ k' ∈ Finset.univ.erase k, b.taskDelegate m k k') - b.cloudForward m k) *
            tauES k := by rw [h1]
  have ht2 :
      b.userAssoc m k *
          (∑ k' ∈ Finset.univ.erase k, b.taskDelegate m k k' * b.svcDeploy k' n * tauES k') =
        ∑ k' ∈ Finset.univ.erase k, b.taskDelegate m k k' * tauES k' := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k' hk'
    calc
      b.userAssoc m k * (b.taskDelegate m k k' * b.svcDeploy k' n * tauES k')
        = (b.userAssoc m k * (b.taskDelegate m k k' * b.svcDeploy k' n)) * tauES k' := by ring
      _ = b.taskDelegate m k k' * tauES k' := by rw [h2 k' hk']
  rw [ht1, ht2, h3]

/-- Congruence helper: `totalProcLatency` equals `totalProcLatencyReform` whenever
`edgeProcTerm` equals `edgeProcTermReform` for every ES `k`. -/
theorem totalProcLatency_eq_reform_of_eq {UE ES Svc : Type*} [Fintype ES] [DecidableEq ES]
    [Nonempty ES] (b : LongTermDecision UE ES Svc) (n : Svc)
    (tauUE : ℝ) (tauES : ES → ℝ) (tauCS : ℝ) (m : UE)
    (h : ∀ k : ES, edgeProcTerm b n tauES tauCS m k = edgeProcTermReform b tauES tauCS m k) :
    totalProcLatency b n tauUE tauES tauCS m =
    totalProcLatencyReform b tauUE tauES tauCS m := by
  unfold totalProcLatency totalProcLatencyReform
  congr 1
  exact Finset.sup'_congr Finset.univ_nonempty rfl fun k _ ↦ h k

/-! ### Section II.C: Monetary Cost Model -/

/-- Deployment status change `Ω_n^k[t] = b_n^k[t] - b_n^k[t-1] ∈ {-1, 0, 1}`
(`main.tex:447`). -/
@[expose] def deployChange {UE ES Svc : Type*}
    (bPrev bCur : LongTermDecision UE ES Svc) (k : ES) (n : Svc) : ℝ :=
  bCur.svcDeploy k n - bPrev.svcDeploy k n

/-- Installing a previously absent service yields `Ω_n^k[t] = 1`. -/
theorem deployChange_install {UE ES Svc : Type*}
    (bPrev bCur : LongTermDecision UE ES Svc) (k : ES) (n : Svc)
    (hPrev : bPrev.svcDeploy k n = 0) (hCur : bCur.svcDeploy k n = 1) :
    deployChange bPrev bCur k n = 1 := by
  unfold deployChange
  rw [hPrev, hCur, sub_zero]

/-- Uninstalling a previously deployed service yields `Ω_n^k[t] = -1`. -/
theorem deployChange_uninstall {UE ES Svc : Type*}
    (bPrev bCur : LongTermDecision UE ES Svc) (k : ES) (n : Svc)
    (hPrev : bPrev.svcDeploy k n = 1) (hCur : bCur.svcDeploy k n = 0) :
    deployChange bPrev bCur k n = -1 := by
  unfold deployChange
  rw [hPrev, hCur, zero_sub]

/-- Keeping service deployment unchanged yields `Ω_n^k[t] = 0`. -/
theorem deployChange_unchanged {UE ES Svc : Type*}
    (bPrev bCur : LongTermDecision UE ES Svc) (k : ES) (n : Svc)
    (heq : bCur.svcDeploy k n = bPrev.svcDeploy k n) :
    deployChange bPrev bCur k n = 0 := by
  unfold deployChange
  rw [heq, sub_self]

/-- Service placement cost
`c_n^k[t] = (1/2) (Ω_n^k[t])^2 (ρ^u + ρ^i) - (1/2) Ω_n^k[t] (ρ^u - ρ^i)`
(`eq:deploy_cost`, `main.tex:451–452`). -/
@[expose] noncomputable def servicePlacementCost (ω ρu ρi : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ω ^ 2 * (ρu + ρi) - (1 / 2 : ℝ) * ω * (ρu - ρi)

/-- Installing a service (`Ω_n^k[t] = 1`) incurs exactly the installation cost `ρ^i`. -/
theorem servicePlacementCost_install (ρu ρi : ℝ) :
    servicePlacementCost 1 ρu ρi = ρi := by
  unfold servicePlacementCost
  ring

/-- Uninstalling a service (`Ω_n^k[t] = -1`) incurs exactly the uninstallation cost `ρ^u`. -/
theorem servicePlacementCost_uninstall (ρu ρi : ℝ) :
    servicePlacementCost (-1) ρu ρi = ρu := by
  unfold servicePlacementCost
  ring

/-- Leaving service deployment unchanged (`Ω_n^k[t] = 0`) incurs zero placement cost. -/
theorem servicePlacementCost_unchanged (ρu ρi : ℝ) :
    servicePlacementCost 0 ρu ρi = 0 := by
  unfold servicePlacementCost
  ring

/-- For binary consecutive deployment decisions `bPrev, bCur ∈ {0, 1}`, the placement change
`Ω_n^k[t]` lies in `{-1, 0, 1}` (`main.tex:447`). -/
theorem deployChange_mem_ternary {UE ES Svc : Type*}
    (bPrev bCur : LongTermDecision UE ES Svc)
    (hPrev : bPrev.IsBinary) (hCur : bCur.IsBinary) (k : ES) (n : Svc) :
    deployChange bPrev bCur k n = -1 ∨
      deployChange bPrev bCur k n = 0 ∨
      deployChange bPrev bCur k n = 1 := by
  unfold deployChange
  rcases hPrev.svcDeploy_bin k n with hp0 | hp1 <;>
    rcases hCur.svcDeploy_bin k n with hc0 | hc1
  · right; left; linarith
  · right; right; linarith
  · left; linarith
  · right; left; linarith

/-- Under `0 ≤ ρ^u ≤ ρ^i` and binary placement decisions, `0 ≤ c_n^k[t] ≤ ρ^i`. -/
theorem servicePlacementCost_bounds {UE ES Svc : Type*}
    (bPrev bCur : LongTermDecision UE ES Svc)
    (hPrev : bPrev.IsBinary) (hCur : bCur.IsBinary) {ρu ρi : ℝ}
    (hρu : 0 ≤ ρu) (hle : ρu ≤ ρi) (k : ES) (n : Svc) :
    0 ≤ servicePlacementCost (deployChange bPrev bCur k n) ρu ρi ∧
      servicePlacementCost (deployChange bPrev bCur k n) ρu ρi ≤ ρi := by
  rcases deployChange_mem_ternary bPrev bCur hPrev hCur k n with h | h | h
  · rw [h, servicePlacementCost_uninstall]; exact ⟨hρu, hle⟩
  · rw [h, servicePlacementCost_unchanged]; exact ⟨le_rfl, le_trans hρu hle⟩
  · rw [h, servicePlacementCost_install]; exact ⟨le_trans hρu hle, le_rfl⟩

/-- Total monetary system cost `c^{tot}[t]` over a long-term frame (`main.tex:457–458`). -/
@[expose] noncomputable def totalMonetaryCost {UE ES Svc : Type*} [Fintype UE] [Fintype ES]
    [Fintype Svc] (bPrev bCur : LongTermDecision UE ES Svc) (cost : CostParams) : ℝ :=
  (∑ k : ES, ∑ n : Svc,
    (servicePlacementCost (deployChange bPrev bCur k n) cost.uninstallCost cost.installCost +
      bCur.svcDeploy k n * cost.operateCost)) +
  ∑ k : ES, ∑ m : UE, bCur.cloudForward m k * cost.cloudCost

/-- Total monetary cost is nonnegative when unit costs are nonnegative (`0 ≤ ρ^u ≤ ρ^i`,
`0 ≤ ρ^o`, `0 ≤ ρ^{cs}`) and decisions are binary. -/
theorem totalMonetaryCost_nonneg {UE ES Svc : Type*} [Fintype UE] [Fintype ES] [Fintype Svc]
    (bPrev bCur : LongTermDecision UE ES Svc)
    (hPrev : bPrev.IsBinary) (hCur : bCur.IsBinary) {cost : CostParams}
    (hρu : 0 ≤ cost.uninstallCost) (hle : cost.uninstallCost ≤ cost.installCost)
    (hρo : 0 ≤ cost.operateCost) (hρcs : 0 ≤ cost.cloudCost) :
    0 ≤ totalMonetaryCost bPrev bCur cost := by
  unfold totalMonetaryCost
  apply add_nonneg
  · apply Finset.sum_nonneg
    intro k _
    apply Finset.sum_nonneg
    intro n _
    have h1 := (servicePlacementCost_bounds bPrev bCur hPrev hCur hρu hle k n).1
    have h2 : 0 ≤ bCur.svcDeploy k n * cost.operateCost :=
      mul_nonneg (hCur.svcDeploy_bin k n).nonneg hρo
    linarith
  · apply Finset.sum_nonneg
    intro k _
    apply Finset.sum_nonneg
    intro m _
    exact mul_nonneg (hCur.cloudForward_bin m k).nonneg hρcs

/-- Universal upper bound on total monetary cost under binary placement and forwarding
decisions with `0 ≤ ρ^u ≤ ρ^i`, `0 ≤ ρ^o`, and `0 ≤ ρ^{cs}`. -/
theorem totalMonetaryCost_le {UE ES Svc : Type*} [Fintype UE] [Fintype ES] [Fintype Svc]
    (bPrev bCur : LongTermDecision UE ES Svc)
    (hPrev : bPrev.IsBinary) (hCur : bCur.IsBinary) {cost : CostParams}
    (hρu : 0 ≤ cost.uninstallCost) (hle : cost.uninstallCost ≤ cost.installCost)
    (hρo : 0 ≤ cost.operateCost) (hρcs : 0 ≤ cost.cloudCost) :
    totalMonetaryCost bPrev bCur cost ≤
      (Fintype.card ES : ℝ) * (Fintype.card Svc : ℝ) * (cost.installCost + cost.operateCost) +
      (Fintype.card ES : ℝ) * (Fintype.card UE : ℝ) * cost.cloudCost := by
  unfold totalMonetaryCost
  have h1 :
      (∑ k : ES, ∑ n : Svc,
        (servicePlacementCost (deployChange bPrev bCur k n) cost.uninstallCost cost.installCost +
          bCur.svcDeploy k n * cost.operateCost)) ≤
        (Fintype.card ES : ℝ) * (Fintype.card Svc : ℝ) *
          (cost.installCost + cost.operateCost) := by
    calc
      (∑ k : ES, ∑ n : Svc,
        (servicePlacementCost (deployChange bPrev bCur k n) cost.uninstallCost cost.installCost +
          bCur.svcDeploy k n * cost.operateCost))
        ≤ ∑ _k : ES, ∑ _n : Svc, (cost.installCost + cost.operateCost) := by
          apply Finset.sum_le_sum; intro k _
          apply Finset.sum_le_sum; intro n _
          have hc := (servicePlacementCost_bounds bPrev bCur hPrev hCur hρu hle k n).2
          have ho : bCur.svcDeploy k n * cost.operateCost ≤ cost.operateCost := by
            have hb := (hCur.svcDeploy_bin k n).le_one
            nlinarith
          linarith
      _ = (Fintype.card ES : ℝ) * (Fintype.card Svc : ℝ) *
            (cost.installCost + cost.operateCost) := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          ring
  have h2 :
      (∑ k : ES, ∑ m : UE, bCur.cloudForward m k * cost.cloudCost) ≤
        (Fintype.card ES : ℝ) * (Fintype.card UE : ℝ) * cost.cloudCost := by
    calc
      (∑ k : ES, ∑ m : UE, bCur.cloudForward m k * cost.cloudCost)
        ≤ ∑ _k : ES, ∑ _m : UE, cost.cloudCost := by
          apply Finset.sum_le_sum; intro k _
          apply Finset.sum_le_sum; intro m _
          have hb := (hCur.cloudForward_bin m k).le_one
          nlinarith
      _ = (Fintype.card ES : ℝ) * (Fintype.card UE : ℝ) * cost.cloudCost := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          ring
  linarith

/-! ### Section II.D: Energy Consumption Model of Users -/

/-- Local computation energy `e_m^{cp}[t_s] = (μ_m / 2) (1 - β_m[t_s]) C_m[t_s] f_m^2`
(`main.tex:465`). -/
@[expose] noncomputable def localEnergy (μ β C fUE : ℝ) : ℝ :=
  (μ / 2) * (1 - β) * C * fUE ^ 2

/-- Wireless transmission energy `e_m^{ts}[t_s] = p_m[t_s] β_m[t_s] D_m[t_s] / R_m[t_s]`
(`main.tex:466`). -/
@[expose] noncomputable def transEnergy (p β D R : ℝ) : ℝ :=
  p * (β * D / R)

/-- Total energy consumption `e_m[t_s] = e_m^{cp}[t_s] + e_m^{ts}[t_s]` of UE `m`
(`main.tex:465–466`). -/
@[expose] noncomputable def totalUserEnergy (μ p β C D fUE R : ℝ) : ℝ :=
  localEnergy μ β C fUE + transEnergy p β D R

/-- Wireless transmission energy equals transmit power times uplink radio latency. -/
theorem transEnergy_eq_mul_radioLatency (p β D R : ℝ) :
    transEnergy p β D R = p * radioLatency β D R :=
  rfl

/-- Under local execution (`β_m[t_s] = 0`), UE energy consumption reduces purely to
`(μ_m / 2) C_m[t_s] f_m^2`. -/
theorem totalUserEnergy_local (μ p C D fUE R : ℝ) :
    totalUserEnergy μ p 0 C D fUE R = (μ / 2) * C * fUE ^ 2 := by
  unfold totalUserEnergy localEnergy transEnergy
  ring

/-- Under full offloading (`β_m[t_s] = 1`), UE energy consumption reduces purely to
`p_m[t_s] D_m[t_s] / R_m[t_s]`. -/
theorem totalUserEnergy_offload (μ p C D fUE R : ℝ) :
    totalUserEnergy μ p 1 C D fUE R = p * (D / R) := by
  unfold totalUserEnergy localEnergy transEnergy
  ring

/-- UE energy consumption is nonnegative under binary offloading and nonnegative physical
parameters. -/
theorem totalUserEnergy_nonneg {μ p β C D fUE R : ℝ} (hβ : IsBinary β)
    (hμ : 0 ≤ μ) (hp : 0 ≤ p) (hC : 0 ≤ C) (hD : 0 ≤ D) (hR : 0 ≤ R) :
    0 ≤ totalUserEnergy μ p β C D fUE R := by
  rcases hβ with rfl | rfl
  · rw [totalUserEnergy_local]; positivity
  · rw [totalUserEnergy_offload]; positivity

/-! ### Section III.A & III.C: E2E Latency, Objective, and Feasible Sets -/

/-- End-to-end latency `τ_m^{e2e}[t_s] = τ_m^{ts}[t_s] + τ_m^{cp}[t_s]` (`main.tex:475`). -/
@[expose] def e2eLatency (tauTrans tauProc : ℝ) : ℝ :=
  tauTrans + tauProc

/-- Monotonicity bound on end-to-end latency from transmission and processing latency bounds. -/
theorem e2eLatency_le_add {tauTrans tauProc a b : ℝ} (ht : tauTrans ≤ a) (hp : tauProc ≤ b) :
    e2eLatency tauTrans tauProc ≤ a + b := by
  unfold e2eLatency
  linarith

/-- Average end-to-end latency objective
`ξ(b[t], β[t_s], p[t_s]) = (1 / (M S)) ∑_{m ∈ M} ∑_{t_s ∈ S} τ_m^{e2e}[t_s]`
(`main.tex:480`). -/
@[expose] noncomputable def avgE2ELatency {UE Slot : Type*} [Fintype UE] [Fintype Slot]
    (tauE2E : UE → Slot → ℝ) : ℝ :=
  (1 / ((Fintype.card UE : ℝ) * (Fintype.card Slot : ℝ))) *
    ∑ m : UE, ∑ s : Slot, tauE2E m s

/-- Iterated-mean factorization of `avgE2ELatency`: the global average over UEs and short-term
slots equals the average across UEs of each UE's per-frame temporal average latency. -/
theorem avgE2ELatency_eq_avg_user_avg {UE Slot : Type*} [Fintype UE] [Fintype Slot]
    (tauE2E : UE → Slot → ℝ) :
    avgE2ELatency tauE2E =
      (1 / (Fintype.card UE : ℝ)) *
        ∑ m : UE, (∑ s : Slot, tauE2E m s) / (Fintype.card Slot : ℝ) := by
  unfold avgE2ELatency
  rw [← Finset.sum_div]
  ring

/-- Feasible set `ℬ[t]` of long-term binary decisions (`setb`, `main.tex:500–506`). -/
structure InFeasibleB {UE ES Svc : Type*} [Fintype ES] [Fintype Svc] [DecidableEq ES]
    (nMax : ES → ℝ) (b : LongTermDecision UE ES Svc) : Prop where
  /-- Integrality `b[t] ∈ {0, 1}` (`setb_a`). -/
  is_binary : b.IsBinary
  /-- Each UE associates with at most one ES: `∑_k b_m^k[t] ≤ 1` (`setb_b`). -/
  assoc_le_one : ∀ m : UE, ∑ k : ES, b.userAssoc m k ≤ 1
  /-- Each ES forwards a UE's task to at most one destination (another ES or CS) (`setb_c`). -/
  delegate_cloud_le_one :
    ∀ (k : ES) (m : UE),
      (∑ k' ∈ Finset.univ.erase k, b.taskDelegate m k k') + b.cloudForward m k ≤ 1
  /-- Each ES delegates a UE's task to at most one other ES (`setb_d`). -/
  delegate_le_one :
    ∀ (m : UE) (k : ES), ∑ k' ∈ Finset.univ.erase k, b.taskDelegate m k k' ≤ 1
  /-- Each ES hosts at least one service (`setb_e`, lower bound). -/
  one_le_deploy : ∀ k : ES, 1 ≤ ∑ n : Svc, b.svcDeploy k n
  /-- Each ES hosts at most `N_k^{max}` services (`setb_e`, upper bound). -/
  deploy_le_max : ∀ k : ES, ∑ n : Svc, b.svcDeploy k n ≤ nMax k

/-- Reduced long-term feasible set `ℬ'[t] = {b[t] | (11a), (11b), (11e)}` used in the L-SP
subproblem (`main.tex:649`). -/
structure InFeasibleBPrime {UE ES Svc : Type*} [Fintype ES] [Fintype Svc]
    (nMax : ES → ℝ) (b : LongTermDecision UE ES Svc) : Prop where
  /-- Integrality `b[t] ∈ {0, 1}` (`setb_a`). -/
  is_binary : b.IsBinary
  /-- Each UE associates with at most one ES (`setb_b`). -/
  assoc_le_one : ∀ m : UE, ∑ k : ES, b.userAssoc m k ≤ 1
  /-- Each ES hosts at least one service (`setb_e`, lower bound). -/
  one_le_deploy : ∀ k : ES, 1 ≤ ∑ n : Svc, b.svcDeploy k n
  /-- Each ES hosts at most `N_k^{max}` services (`setb_e`, upper bound). -/
  deploy_le_max : ∀ k : ES, ∑ n : Svc, b.svcDeploy k n ≤ nMax k

/-- Feasible set `ψ[t_s] = {β[t_s] | β_m[t_s] ∈ {0, 1}, ∀ m}` of binary offloading decisions
(`setphi`, `main.tex:509`). -/
@[expose] def InFeasiblePsi {UE : Type*} (β : UE → ℝ) : Prop :=
  ∀ m : UE, IsBinary (β m)

/-- Feasible set `𝒫[t_s] = {p[t_s] | 0 ≤ p_m[t_s] ≤ P_m^{max}, ∀ m}` of transmit powers
(`setp`, `main.tex:512`). -/
@[expose] def InFeasibleP {UE : Type*} (pMax : UE → ℝ) (p : UE → ℝ) : Prop :=
  ∀ m : UE, 0 ≤ p m ∧ p m ≤ pMax m

/-- Inequality of Lemma 1 (`lemma1`, `main.tex:526`):
`b_m^k[t] - (∑_{k' ≠ k} b_m^{k,k'}[t] + b_m^{k,cs}[t]) ≤ b_n^k[t]`. -/
@[expose] def SatisfiesLemma1 {UE ES Svc : Type*} [Fintype ES] [DecidableEq ES]
    (reqSvc : UE → Svc) (b : LongTermDecision UE ES Svc) : Prop :=
  ∀ (m : UE) (k : ES),
    b.userAssoc m k -
      ((∑ k' ∈ Finset.univ.erase k, b.taskDelegate m k k') + b.cloudForward m k) ≤
    b.svcDeploy k (reqSvc m)

/-- Inequalities of Lemma 2 (`lemma2`, `main.tex:534–536`): association-constrained delegation
and cloud forwarding. -/
structure SatisfiesLemma2 {UE ES Svc : Type*} [Fintype ES] [DecidableEq ES]
    (b : LongTermDecision UE ES Svc) : Prop where
  /-- Combined delegation and cloud forwarding bounded by association (`lemma2.1`). -/
  combined_le_assoc :
    ∀ (m : UE) (k : ES),
      (∑ k' ∈ Finset.univ.erase k, b.taskDelegate m k k') + b.cloudForward m k ≤
      b.userAssoc m k
  /-- ES–ES delegation bounded by association (`lemma2.2`). -/
  delegate_le_assoc :
    ∀ (m : UE) (k : ES),
      ∑ k' ∈ Finset.univ.erase k, b.taskDelegate m k k' ≤ b.userAssoc m k
  /-- Cloud forwarding bounded by association (`lemma2.3`). -/
  cloud_le_assoc : ∀ (m : UE) (k : ES), b.cloudForward m k ≤ b.userAssoc m k

/-- Inequality of Lemma 3 (`lemma3`, `main.tex:542`):
`b_m^k[t] b_m^{k,k'}[t] ≤ b_n^{k'}[t]` for all `m, k, k'`. -/
@[expose] def SatisfiesLemma3 {UE ES Svc : Type*}
    (reqSvc : UE → Svc) (b : LongTermDecision UE ES Svc) : Prop :=
  ∀ (m : UE) (k k' : ES),
    b.userAssoc m k * b.taskDelegate m k k' ≤ b.svcDeploy k' (reqSvc m)

/-- Feasibility predicate for the full JSCP optimization problem (`eq:Main`,
`main.tex:488–495`) over a long-term slot with short-term slots `Slot`. -/
structure JSCPFeasible {UE ES Svc Slot : Type*} [Fintype UE] [Fintype ES] [Fintype Svc]
    [DecidableEq ES] (nMax : ES → ℝ) (pMax : UE → ℝ) (cMax : ℝ)
    (eMax : UE → ℝ) (rMin : ℝ) (tasks : UE → Slot → TaskSpec)
    (bPrev : LongTermDecision UE ES Svc) (cost : CostParams)
    (tauE2E energy rate : UE → Slot → ℝ)
    (b : LongTermDecision UE ES Svc) (st : Slot → ShortTermDecision UE) : Prop where
  /-- Task deadline constraint `τ_m^{e2e}[t_s] ≤ τ_m^{max}[t_s]` (`eq:Mainb`). -/
  deadline_le : ∀ (m : UE) (s : Slot), tauE2E m s ≤ (tasks m s).deadline
  /-- UE energy budget constraint `e_m[t_s] ≤ e_m^{max}` (`eq:Mainc`). -/
  energy_le : ∀ (m : UE) (s : Slot), energy m s ≤ eMax m
  /-- Minimum uplink rate requirement `R_m[t_s] ≥ R_{min}` (`eq:Maind`). -/
  rate_ge : ∀ (m : UE) (s : Slot), rMin ≤ rate m s
  /-- System monetary cost budget `c^{tot}[t] ≤ c^{max}` (`eq:Maine`). -/
  cost_le : totalMonetaryCost bPrev b cost ≤ cMax
  /-- Long-term binary decision feasibility `b[t] ∈ ℬ[t]` (`eq:Mainf`, `setb`). -/
  mem_B : InFeasibleB nMax b
  /-- Short-term offloading feasibility `β[t_s] ∈ ψ[t_s]` (`eq:Mainf`, `setphi`). -/
  mem_psi : ∀ s : Slot, InFeasiblePsi (st s).offload
  /-- Short-term transmit power feasibility `p[t_s] ∈ 𝒫[t_s]` (`eq:Mainf`, `setp`). -/
  mem_P : ∀ s : Slot, InFeasibleP pMax (st s).power

/-- Feasibility predicate for the Long-Term Subproblem L-SP (`eq:long-term`,
`main.tex:643–649`). -/
structure LSPFeasible {UE ES Svc Slot : Type*} [Fintype UE] [Fintype ES] [Fintype Svc]
    [DecidableEq ES] (reqSvc : UE → Svc) (nMax : ES → ℝ) (cMax : ℝ) (rMin : ℝ)
    (tasks : UE → Slot → TaskSpec) (bPrev : LongTermDecision UE ES Svc) (cost : CostParams)
    (tauE2E rate : UE → Slot → ℝ) (b : LongTermDecision UE ES Svc) : Prop where
  /-- Task deadline constraint (`eq:Mainb`). -/
  deadline_le : ∀ (m : UE) (s : Slot), tauE2E m s ≤ (tasks m s).deadline
  /-- Minimum uplink rate requirement (`eq:Maind`). -/
  rate_ge : ∀ (m : UE) (s : Slot), rMin ≤ rate m s
  /-- System monetary cost budget (`eq:Maine`). -/
  cost_le : totalMonetaryCost bPrev b cost ≤ cMax
  /-- Service deployment availability constraint (`lemma1`). -/
  lemma1 : SatisfiesLemma1 reqSvc b
  /-- Association-constrained task delegation constraints (`lemma2`). -/
  lemma2 : SatisfiesLemma2 b
  /-- Service-constrained assistant ES constraint (`lemma3`). -/
  lemma3 : SatisfiesLemma3 reqSvc b
  /-- Reduced long-term feasible set `b[t] ∈ ℬ'[t]` (`eq:long-termc`). -/
  mem_BPrime : InFeasibleBPrime nMax b

/-- Feasibility predicate for the Short-Term Subproblem S-SP (`eq:short-term`,
`main.tex:653–656`). -/
structure SSPFeasible {UE Slot : Type*} (pMax : UE → ℝ) (eMax : UE → ℝ) (rMin : ℝ)
    (tasks : UE → Slot → TaskSpec) (tauE2E energy rate : UE → Slot → ℝ)
    (st : Slot → ShortTermDecision UE) : Prop where
  /-- Task deadline constraint (`eq:Mainb`). -/
  deadline_le : ∀ (m : UE) (s : Slot), tauE2E m s ≤ (tasks m s).deadline
  /-- UE energy budget constraint (`eq:Mainc`). -/
  energy_le : ∀ (m : UE) (s : Slot), energy m s ≤ eMax m
  /-- Minimum uplink rate requirement (`eq:Maind`). -/
  rate_ge : ∀ (m : UE) (s : Slot), rMin ≤ rate m s
  /-- Short-term offloading feasibility `β[t_s] ∈ ψ[t_s]` (`setphi`). -/
  mem_psi : ∀ s : Slot, InFeasiblePsi (st s).offload
  /-- Short-term transmit power feasibility `p[t_s] ∈ 𝒫[t_s]` (`setp`). -/
  mem_P : ∀ s : Slot, InFeasibleP pMax (st s).power

end Papers.arxiv_2607_18288
