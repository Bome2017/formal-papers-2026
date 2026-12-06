module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Poushali Sengupta, Mayank Raikwar, Sabita
   Maharjan, Frank Eliassen, Yan Zhang, "Adaptive Quantum-Safe Cryptography for 6G Vehicular
   Networks via Context-Aware Optimization", arXiv:2602.01342v1, https://arxiv.org/abs/2602.01342,
   DOI: https://doi.org/10.14722/futureg.2026.240099. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Context-Aware Adaptive PQC (CAAP) System and Cost Model Definitions

Core mathematical definitions from Sections III–V of *Adaptive Quantum-Safe Cryptography for 6G
Vehicular Networks via Context-Aware Optimization* (`arXiv:2602.01342v1`,
`main.tex`).

## Main definitions

* `Papers.arxiv_2602_01342.UrgencyClass` and `UrgencyWeights`: message urgency classes
  `{safety, control, telemetry}` and urgency weights `u ∈ {u_s, u_c, u_t}` (Section III-B,
  `main.tex:721-723`).
* `Papers.arxiv_2602_01342.IntrinsicCost`: context-independent PQC cost vector
  `C_alg = (T_enc, T_dec, S_key, S_ct, E_comp, S_sig)` (eq. (1), `main.tex:639`).
* `Papers.arxiv_2602_01342.VehicularContext`: concrete vehicular context vector
  `X_t = (SNR, PER, v_s, v_a, τ_c, u, CPU_load, ...)` (eq. (2), `main.tex:729`) parameterized
  over extra contextual features `Extra`, with embeddings into `EuclideanSpace ℝ (Fin 7)` and
  `EuclideanSpace ℝ (Fin (7 + k))`.
* `Papers.arxiv_2602_01342.ObjectiveWeights` and `CostModel`: end-to-end latency decomposition
  `T_lat(a, X) = T_enc(a) + T_dec(a) + T_net(a, X)` (eq. (6), `main.tex:931-933`), multi-objective
  cost vector `f(a, X) = (T_lat, C_comp, S_comm, σ_sec)` (eq. (3), `main.tex:789-796`), Pareto
  dominance and Pareto optimality (Algorithm 1, `main.tex:831-834`), weighted loss
  `L(a, X) = w₁ T_lat + w₂ C_comp + w₃ S_comm - w₄ σ_sec` (eq. (5) `eq:loss`, `main.tex:876-884`),
  and reinforcement learning reward `R_t` (eq. (4), `main.tex:809`).
* `Papers.arxiv_2602_01342.IsMinimizer`, `IsUniqueMinimizer`, `HasLossGap`, `minLossGap`, and
  `maxLatency`: finite-action minimizers, minimum pairwise loss separation `Δ_min` (Assumption
  (A4), `main.tex:888, 1421-1422`), and maximal candidate latency.

## Main results

* `Papers.arxiv_2602_01342.CostModel.lipschitzWith_latency` and `lipschitzWith_loss`: derivation
  of the combined loss Lipschitz constant `K = |w₁| L_lat + |w₂| L_comp` from component Lipschitz
  bounds (Assumption (A1), `main.tex:885, 1411-1416`).
* `Papers.arxiv_2602_01342.CostModel.isParetoOptimal_of_isMinimizer`: every minimizer of the
  strictly positively weighted scalarized loss is Pareto-optimal (connecting Algorithm 1
  `main.tex:831` to eq. (5) `main.tex:875`).
-/

public section

namespace Papers.arxiv_2602_01342

open scoped NNReal

/-- Message urgency classes `ℳ = {safety, control, telemetry}` (Section III-B,
`main.tex:721`). -/
inductive UrgencyClass : Type
  /-- Delay-critical safety messages requiring strict URLLC latency bounds. -/
  | safety
  /-- Vehicular control messages tolerating moderate cryptographic overhead. -/
  | control
  /-- Routine telemetry messages tolerating higher cryptographic overhead. -/
  | telemetry
  deriving DecidableEq, Repr

/-- Urgency weight assignment `u ∈ {u_s, u_c, u_t}` for message classes (Section III-B,
`main.tex:723`). -/
@[ext]
structure UrgencyWeights where
  /-- Urgency weight `u_s` for safety messages. -/
  uSafety : ℝ
  /-- Urgency weight `u_c` for control messages. -/
  uControl : ℝ
  /-- Urgency weight `u_t` for telemetry messages. -/
  uTelemetry : ℝ

/-- Evaluate the urgency weight assigned to a message class. -/
def UrgencyWeights.eval (uw : UrgencyWeights) : UrgencyClass → ℝ
  | .safety => uw.uSafety
  | .control => uw.uControl
  | .telemetry => uw.uTelemetry

@[simp]
theorem UrgencyWeights.eval_safety (uw : UrgencyWeights) : uw.eval .safety = uw.uSafety := by rfl

@[simp]
theorem UrgencyWeights.eval_control (uw : UrgencyWeights) : uw.eval .control = uw.uControl := by rfl

@[simp]
theorem UrgencyWeights.eval_telemetry (uw : UrgencyWeights) :
    uw.eval .telemetry = uw.uTelemetry := by rfl

/-- Intrinsic, context-independent PQC configuration cost vector
`C_alg = (T_enc, T_dec, S_key, S_ct, E_comp, S_sig)` (eq. (1), `main.tex:639`). -/
@[ext]
structure IntrinsicCost where
  /-- Encryption / encapsulation time `T_enc`. -/
  tEnc : ℝ
  /-- Decryption / decapsulation time `T_dec`. -/
  tDec : ℝ
  /-- Key size `S_key`. -/
  sKey : ℝ
  /-- Ciphertext size `S_ct`. -/
  sCt : ℝ
  /-- Computational energy `E_comp`. -/
  eComp : ℝ
  /-- Signature size `S_sig`. -/
  sSig : ℝ

/-- Concrete vehicular context feature vector
`X_t = (SNR, PER, v_s, v_a, τ_c, u, CPU_load, ...)` (eq. (2), `main.tex:729`), parameterized by an
arbitrary extra-feature type `Extra` capturing additional contextual coordinates mentioned in
`main.tex:732` (such as visibility conditions and ambient temperature `T_amb`). -/
@[ext]
structure VehicularContext (Extra : Type*) where
  /-- Signal-to-noise ratio `SNR` (denoted `γ_t` in Theorem 5.3, `main.tex:940`). -/
  snr : ℝ
  /-- Packet error rate `PER`. -/
  per : ℝ
  /-- Vehicle speed `v_s` (denoted `v_t` in Theorem 5.3, `main.tex:940`). -/
  speed : ℝ
  /-- Vehicle acceleration `v_a`. -/
  accel : ℝ
  /-- Connectivity horizon `τ_c` (`main.tex:719`). -/
  horizon : ℝ
  /-- Message urgency weight `u` (`main.tex:723`). -/
  urgency : ℝ
  /-- Onboard processor utilization `CPU_load`. -/
  cpuLoad : ℝ
  /-- Additional contextual/environmental features (`...` in eq. (2), `main.tex:729, 732`). -/
  extra : Extra

/-- Canonical embedding of the 7 named context features of a `VehicularContext` into
`EuclideanSpace ℝ (Fin 7)`. -/
noncomputable def VehicularContext.toCoreEuclidean {Extra : Type*}
    (x : VehicularContext Extra) : EuclideanSpace ℝ (Fin 7) :=
  WithLp.toLp 2 ![x.snr, x.per, x.speed, x.accel, x.horizon, x.urgency, x.cpuLoad]

/-- The Euclidean coordinates of `VehicularContext.toCoreEuclidean` recover the 7 named context
features. -/
theorem VehicularContext.toCoreEuclidean_apply {Extra : Type*} (x : VehicularContext Extra) :
    x.toCoreEuclidean 0 = x.snr ∧ x.toCoreEuclidean 1 = x.per ∧ x.toCoreEuclidean 2 = x.speed ∧
      x.toCoreEuclidean 3 = x.accel ∧ x.toCoreEuclidean 4 = x.horizon ∧
      x.toCoreEuclidean 5 = x.urgency ∧ x.toCoreEuclidean 6 = x.cpuLoad := by
  cases x
  simp [VehicularContext.toCoreEuclidean]

/-- Canonical embedding of a vehicular context vector with `k` additional real coordinates into
`EuclideanSpace ℝ (Fin (7 + k))`. -/
noncomputable def VehicularContext.toEuclidean {k : ℕ}
    (x : VehicularContext (Fin k → ℝ)) : EuclideanSpace ℝ (Fin (7 + k)) :=
  WithLp.toLp 2
    (Fin.append ![x.snr, x.per, x.speed, x.accel, x.horizon, x.urgency, x.cpuLoad] x.extra)

/-- The first 7 coordinates of `VehicularContext.toEuclidean` recover the named features of
eq. (2), and the remaining `k` coordinates recover `x.extra`. -/
theorem VehicularContext.toEuclidean_apply {k : ℕ} (x : VehicularContext (Fin k → ℝ)) :
    x.toEuclidean (Fin.castAdd k 0) = x.snr ∧
      x.toEuclidean (Fin.castAdd k 1) = x.per ∧
      x.toEuclidean (Fin.castAdd k 2) = x.speed ∧
      x.toEuclidean (Fin.castAdd k 3) = x.accel ∧
      x.toEuclidean (Fin.castAdd k 4) = x.horizon ∧
      x.toEuclidean (Fin.castAdd k 5) = x.urgency ∧
      x.toEuclidean (Fin.castAdd k 6) = x.cpuLoad ∧
      (∀ j : Fin k, x.toEuclidean (Fin.natAdd 7 j) = x.extra j) := by
  cases x
  simp [VehicularContext.toEuclidean, Fin.append_left, Fin.append_right]

/-- SNR differences in `VehicularContext` are bounded by the Euclidean distance of their
embeddings. -/
theorem VehicularContext.abs_snr_sub_le_dist {k : ℕ}
    (x y : VehicularContext (Fin k → ℝ)) :
    |x.snr - y.snr| ≤ dist x.toEuclidean y.toEuclidean := by
  have h := PiLp.norm_apply_le (x.toEuclidean - y.toEuclidean) (Fin.castAdd k 0)
  simpa [VehicularContext.toEuclidean, Fin.append_left, dist_eq_norm, Real.norm_eq_abs] using h

/-- Speed differences in `VehicularContext` are bounded by the Euclidean distance of their
embeddings. -/
theorem VehicularContext.abs_speed_sub_le_dist {k : ℕ}
    (x y : VehicularContext (Fin k → ℝ)) :
    |x.speed - y.speed| ≤ dist x.toEuclidean y.toEuclidean := by
  have h := PiLp.norm_apply_le (x.toEuclidean - y.toEuclidean) (Fin.castAdd k 2)
  simpa [VehicularContext.toEuclidean, Fin.append_left, dist_eq_norm, Real.norm_eq_abs] using h

/-- Dynamic objective weights `(w₁, w₂, w₃, w₄)` in the APMOEA scalarized loss function
(eq. (5) `eq:loss`, `main.tex:876-884`). -/
@[ext]
structure ObjectiveWeights where
  /-- Weight `w₁` on end-to-end latency `T_lat`. -/
  wLat : ℝ
  /-- Weight `w₂` on computational cost `C_comp`. -/
  wComp : ℝ
  /-- Weight `w₃` on communication overhead `S_comm`. -/
  wComm : ℝ
  /-- Weight `w₄` on cryptographic security `σ_sec`. -/
  wSec : ℝ

/-- Predicate stating that all four objective weights are strictly positive. -/
def ObjectiveWeights.AllPos (w : ObjectiveWeights) : Prop :=
  0 < w.wLat ∧ 0 < w.wComp ∧ 0 < w.wComm ∧ 0 < w.wSec

/-- Characterization of `ObjectiveWeights.AllPos`. -/
theorem ObjectiveWeights.allPos_iff (w : ObjectiveWeights) :
    w.AllPos ↔ 0 < w.wLat ∧ 0 < w.wComp ∧ 0 < w.wComm ∧ 0 < w.wSec := by rfl

/-- Nonnegative real magnitude `|w₁|` of the latency weight. -/
noncomputable def ObjectiveWeights.absLatNN (w : ObjectiveWeights) : ℝ≥0 :=
  Real.toNNReal |w.wLat|

/-- Nonnegative real magnitude `|w₂|` of the computation weight. -/
noncomputable def ObjectiveWeights.absCompNN (w : ObjectiveWeights) : ℝ≥0 :=
  Real.toNNReal |w.wComp|

@[simp]
theorem ObjectiveWeights.coe_absLatNN (w : ObjectiveWeights) :
    (w.absLatNN : ℝ) = |w.wLat| :=
  Real.coe_toNNReal |w.wLat| (abs_nonneg w.wLat)

@[simp]
theorem ObjectiveWeights.coe_absCompNN (w : ObjectiveWeights) :
    (w.absCompNN : ℝ) = |w.wComp| :=
  Real.coe_toNNReal |w.wComp| (abs_nonneg w.wComp)

/-- Multi-objective cost vector `f(a) = (T_lat, C_comp, S_comm, σ_sec)` (eq. (3),
`main.tex:789-796`). The first three components are minimized and `sec` is maximized. -/
@[ext]
structure ObjectiveVector where
  /-- End-to-end latency `T_lat`. -/
  lat : ℝ
  /-- Computational cost `C_comp`. -/
  comp : ℝ
  /-- Communication overhead `S_comm`. -/
  comm : ℝ
  /-- Cryptographic security level `σ_sec` (bit security). -/
  sec : ℝ

/-- Context-aware PQC cost model on an action type `α` and context space `E`, combining the
end-to-end latency decomposition `T_lat(a, X) = T_enc(a) + T_dec(a) + T_net(a, X)` (eq. (6),
`main.tex:931-933`), context-dependent computational cost `C_comp(a, X)`, communication overhead
`S_comm(a)`, and bit security `σ_sec(a)` (eq. (3) and eq. (5), `main.tex:789-796, 876-884`). -/
structure CostModel (α : Type*) (E : Type*) where
  /-- Context-independent encoding / encryption time `T_enc(a)`. -/
  tEnc : α → ℝ
  /-- Context-independent decoding / decryption time `T_dec(a)`. -/
  tDec : α → ℝ
  /-- Context-dependent network latency `T_net(a, X)`. -/
  tNet : α → E → ℝ
  /-- Context-dependent computational cost `C_comp(a, X)`. -/
  cComp : α → E → ℝ
  /-- Communication overhead `S_comm(a)`. -/
  sComm : α → ℝ
  /-- Cryptographic security strength `σ_sec(a)`. -/
  sigmaSec : α → ℝ

namespace CostModel

variable {α E : Type*}

/-- End-to-end latency `T_lat(a, X) = T_enc(a) + T_dec(a) + T_net(a, X)` (eq. (6),
`main.tex:931-933`). -/
def latency (M : CostModel α E) (a : α) (x : E) : ℝ :=
  M.tEnc a + M.tDec a + M.tNet a x

/-- Multi-objective cost vector `f(a, X)` (eq. (3), `main.tex:789-796`). -/
def objectiveVector (M : CostModel α E) (a : α) (x : E) : ObjectiveVector where
  lat := M.latency a x
  comp := M.cComp a x
  comm := M.sComm a
  sec := M.sigmaSec a

/-- Scalarized APMOEA weighted loss function (eq. (5) `eq:loss`, `main.tex:876-884`):
`L(a, X) = w₁ T_lat(a, X) + w₂ C_comp(a, X) + w₃ S_comm(a) - w₄ σ_sec(a)`. -/
def loss (M : CostModel α E) (w : ObjectiveWeights) (a : α) (x : E) : ℝ :=
  w.wLat * M.latency a x + w.wComp * M.cComp a x + w.wComm * M.sComm a - w.wSec * M.sigmaSec a

/-- Equation for `CostModel.latency`. -/
theorem latency_eq (M : CostModel α E) (a : α) (x : E) :
    M.latency a x = M.tEnc a + M.tDec a + M.tNet a x := by rfl

/-- Equation for `CostModel.loss`. -/
theorem loss_eq (M : CostModel α E) (w : ObjectiveWeights) (a : α) (x : E) :
    M.loss w a x =
      w.wLat * M.latency a x + w.wComp * M.cComp a x + w.wComm * M.sComm a -
        w.wSec * M.sigmaSec a := by rfl

/-- If network latency `T_net(a, ·)` is `L`-Lipschitz in context, then end-to-end latency
`T_lat(a, ·)` is also `L`-Lipschitz in context, since `T_enc(a)` and `T_dec(a)` are
context-independent. -/
theorem lipschitzWith_latency [PseudoMetricSpace E] (M : CostModel α E) (a : α) {L : ℝ≥0}
    (hNet : LipschitzWith L (M.tNet a)) :
    LipschitzWith L (M.latency a) := by
  rw [lipschitzWith_iff_dist_le_mul] at hNet ⊢
  intro x y
  have hsub : M.latency a x - M.latency a y = M.tNet a x - M.tNet a y := by
    simp only [latency_eq]
    ring
  rw [Real.dist_eq, hsub, ← Real.dist_eq]
  exact hNet x y

/-- Combined Lipschitz constant `K = |w₁| L_lat + |w₂| L_comp` of the weighted loss `L(a, ·)`
(Appendix A, `main.tex:1413-1416`). -/
noncomputable def lossLipschitzConst (w : ObjectiveWeights) (lLat lComp : ℝ≥0) : ℝ≥0 :=
  w.absLatNN * lLat + w.absCompNN * lComp

/-- Explicit real value of `lossLipschitzConst`. -/
theorem coe_lossLipschitzConst (w : ObjectiveWeights) (lLat lComp : ℝ≥0) :
    (lossLipschitzConst w lLat lComp : ℝ) = |w.wLat| * (lLat : ℝ) + |w.wComp| * (lComp : ℝ) := by
  simp [lossLipschitzConst, w.coe_absLatNN, w.coe_absCompNN]

/-- Under Assumption (A1) (`main.tex:885, 1411-1416`), if `T_lat(a, ·)` is `L_lat`-Lipschitz and
`C_comp(a, ·)` is `L_comp`-Lipschitz in context, then the weighted loss `L(a, ·)` is
`K`-Lipschitz with `K = |w₁| L_lat + |w₂| L_comp`. -/
theorem lipschitzWith_loss [PseudoMetricSpace E] (M : CostModel α E) (w : ObjectiveWeights)
    (a : α) {lLat lComp : ℝ≥0}
    (hLat : LipschitzWith lLat (M.latency a)) (hComp : LipschitzWith lComp (M.cComp a)) :
    LipschitzWith (lossLipschitzConst w lLat lComp) (M.loss w a) := by
  rw [lipschitzWith_iff_dist_le_mul] at hLat hComp ⊢
  intro x y
  have h1 := hLat x y
  have h2 := hComp x y
  rw [Real.dist_eq] at h1 h2 ⊢
  have hdiff :
      M.loss w a x - M.loss w a y =
        w.wLat * (M.latency a x - M.latency a y) + w.wComp * (M.cComp a x - M.cComp a y) := by
    simp only [loss_eq]
    ring
  rw [hdiff, coe_lossLipschitzConst]
  calc
    |w.wLat * (M.latency a x - M.latency a y) + w.wComp * (M.cComp a x - M.cComp a y)|
      ≤ |w.wLat * (M.latency a x - M.latency a y)| +
          |w.wComp * (M.cComp a x - M.cComp a y)| := abs_add_le _ _
    _ = |w.wLat| * |M.latency a x - M.latency a y| +
          |w.wComp| * |M.cComp a x - M.cComp a y| := by rw [abs_mul, abs_mul]
    _ ≤ |w.wLat| * ((lLat : ℝ) * dist x y) + |w.wComp| * ((lComp : ℝ) * dist x y) := by
      gcongr
    _ = (|w.wLat| * (lLat : ℝ) + |w.wComp| * (lComp : ℝ)) * dist x y := by ring

/-- Under uniform Lipschitz constant `L` for both `T_lat` and `C_comp` (Assumption (A1),
`main.tex:885`), `L(a, ·)` is `((|w₁| + |w₂|) * L)`-Lipschitz. -/
theorem lipschitzWith_loss_uniform [PseudoMetricSpace E] (M : CostModel α E)
    (w : ObjectiveWeights) (a : α) {L : ℝ≥0}
    (hLat : LipschitzWith L (M.latency a)) (hComp : LipschitzWith L (M.cComp a)) :
    LipschitzWith ((w.absLatNN + w.absCompNN) * L) (M.loss w a) := by
  have h := M.lipschitzWith_loss w a hLat hComp
  have hK : lossLipschitzConst w L L = (w.absLatNN + w.absCompNN) * L := by
    simp [lossLipschitzConst, add_mul]
  rwa [hK] at h

/-- Candidate `a'` Pareto-dominates `a` at context `x` when `a'` is no worse in every objective
(lower latency, computation, communication; higher security) and strictly better in at least one
(Algorithm 1 note, `main.tex:833`). -/
def ParetoDominates (M : CostModel α E) (x : E) (a' a : α) : Prop :=
  M.latency a' x ≤ M.latency a x ∧
    M.cComp a' x ≤ M.cComp a x ∧
    M.sComm a' ≤ M.sComm a ∧
    M.sigmaSec a ≤ M.sigmaSec a' ∧
    (M.latency a' x < M.latency a x ∨
      M.cComp a' x < M.cComp a x ∨
      M.sComm a' < M.sComm a ∨
      M.sigmaSec a < M.sigmaSec a')

/-- Candidate `a ∈ A` is Pareto-optimal in `A` at context `x` if no other candidate in `A`
Pareto-dominates it (Algorithm 1, `main.tex:831-834`). -/
def IsParetoOptimal (M : CostModel α E) (A : Finset α) (x : E) (a : α) : Prop :=
  a ∈ A ∧ ∀ a' ∈ A, ¬ M.ParetoDominates x a' a

/-- Pareto dominance implies strictly smaller scalarized weighted loss whenever all four weights
are strictly positive. -/
theorem loss_lt_of_paretoDominates (M : CostModel α E) {w : ObjectiveWeights} (hw : w.AllPos)
    {x : E} {a' a : α} (hdom : M.ParetoDominates x a' a) :
    M.loss w a' x < M.loss w a x := by
  rcases hw with ⟨hw1, hw2, hw3, hw4⟩
  rcases hdom with ⟨hlat, hcomp, hcomm, hsec, hstrict⟩
  simp only [loss_eq]
  rcases hstrict with hlt | hlt | hlt | hlt
  · have h1 : w.wLat * M.latency a' x < w.wLat * M.latency a x :=
      mul_lt_mul_of_pos_left hlt hw1
    have h2 : w.wComp * M.cComp a' x ≤ w.wComp * M.cComp a x :=
      mul_le_mul_of_nonneg_left hcomp hw2.le
    have h3 : w.wComm * M.sComm a' ≤ w.wComm * M.sComm a :=
      mul_le_mul_of_nonneg_left hcomm hw3.le
    have h4 : w.wSec * M.sigmaSec a ≤ w.wSec * M.sigmaSec a' :=
      mul_le_mul_of_nonneg_left hsec hw4.le
    linarith
  · have h1 : w.wLat * M.latency a' x ≤ w.wLat * M.latency a x :=
      mul_le_mul_of_nonneg_left hlat hw1.le
    have h2 : w.wComp * M.cComp a' x < w.wComp * M.cComp a x :=
      mul_lt_mul_of_pos_left hlt hw2
    have h3 : w.wComm * M.sComm a' ≤ w.wComm * M.sComm a :=
      mul_le_mul_of_nonneg_left hcomm hw3.le
    have h4 : w.wSec * M.sigmaSec a ≤ w.wSec * M.sigmaSec a' :=
      mul_le_mul_of_nonneg_left hsec hw4.le
    linarith
  · have h1 : w.wLat * M.latency a' x ≤ w.wLat * M.latency a x :=
      mul_le_mul_of_nonneg_left hlat hw1.le
    have h2 : w.wComp * M.cComp a' x ≤ w.wComp * M.cComp a x :=
      mul_le_mul_of_nonneg_left hcomp hw2.le
    have h3 : w.wComm * M.sComm a' < w.wComm * M.sComm a :=
      mul_lt_mul_of_pos_left hlt hw3
    have h4 : w.wSec * M.sigmaSec a ≤ w.wSec * M.sigmaSec a' :=
      mul_le_mul_of_nonneg_left hsec hw4.le
    linarith
  · have h1 : w.wLat * M.latency a' x ≤ w.wLat * M.latency a x :=
      mul_le_mul_of_nonneg_left hlat hw1.le
    have h2 : w.wComp * M.cComp a' x ≤ w.wComp * M.cComp a x :=
      mul_le_mul_of_nonneg_left hcomp hw2.le
    have h3 : w.wComm * M.sComm a' ≤ w.wComm * M.sComm a :=
      mul_le_mul_of_nonneg_left hcomm hw3.le
    have h4 : w.wSec * M.sigmaSec a < w.wSec * M.sigmaSec a' :=
      mul_lt_mul_of_pos_left hlt hw4
    linarith

end CostModel

/-- Reinforcement learning reward function
`R_t = -T_lat - α · N_switch + β · SNR + γ · σ_sec` (eq. (4), `main.tex:809`). -/
def rlReward (tLat nSwitch snr sigmaSec α β γ : ℝ) : ℝ :=
  -tLat - α * nSwitch + β * snr + γ * sigmaSec

/-- Equation for `rlReward`. -/
theorem rlReward_eq (tLat nSwitch snr sigmaSec α β γ : ℝ) :
    rlReward tLat nSwitch snr sigmaSec α β γ =
      -tLat - α * nSwitch + β * snr + γ * sigmaSec := by rfl

/-- The RL reward is non-increasing in latency and switching count (for `α ≥ 0`) and
non-decreasing in SNR and security strength (for `β, γ ≥ 0`). -/
theorem rlReward_mono {tLat₁ tLat₂ nSwitch₁ nSwitch₂ snr₁ snr₂ sec₁ sec₂ α β γ : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ)
    (hLat : tLat₂ ≤ tLat₁) (hSw : nSwitch₂ ≤ nSwitch₁)
    (hSnr : snr₁ ≤ snr₂) (hSec : sec₁ ≤ sec₂) :
    rlReward tLat₁ nSwitch₁ snr₁ sec₁ α β γ ≤ rlReward tLat₂ nSwitch₂ snr₂ sec₂ α β γ := by
  simp only [rlReward_eq]
  nlinarith

/-- Predicate stating that `a ∈ A` is a minimizer of `L` over the candidate set `A`
(`a ∈ argmin_{b ∈ A} L(b)`). -/
def IsMinimizer {α : Type*} (A : Finset α) (L : α → ℝ) (a : α) : Prop :=
  a ∈ A ∧ ∀ b ∈ A, L a ≤ L b

/-- Characterization of `IsMinimizer`. -/
theorem isMinimizer_iff {α : Type*} {A : Finset α} {L : α → ℝ} {a : α} :
    IsMinimizer A L a ↔ a ∈ A ∧ ∀ b ∈ A, L a ≤ L b := by rfl

/-- Membership of a minimizer in the candidate set. -/
theorem IsMinimizer.mem {α : Type*} {A : Finset α} {L : α → ℝ} {a : α}
    (h : IsMinimizer A L a) : a ∈ A := h.1

/-- Optimality inequality for a minimizer. -/
theorem IsMinimizer.le {α : Type*} {A : Finset α} {L : α → ℝ} {a b : α}
    (h : IsMinimizer A L a) (hb : b ∈ A) : L a ≤ L b := h.2 b hb

/-- Predicate stating that `a ∈ A` is the unique strict minimizer of `L` over `A`. -/
def IsUniqueMinimizer {α : Type*} (A : Finset α) (L : α → ℝ) (a : α) : Prop :=
  a ∈ A ∧ ∀ b ∈ A, b ≠ a → L a < L b

/-- Characterization of `IsUniqueMinimizer`. -/
theorem isUniqueMinimizer_iff {α : Type*} {A : Finset α} {L : α → ℝ} {a : α} :
    IsUniqueMinimizer A L a ↔ a ∈ A ∧ ∀ b ∈ A, b ≠ a → L a < L b := by rfl

/-- Membership of a unique strict minimizer in the candidate set. -/
theorem IsUniqueMinimizer.mem {α : Type*} {A : Finset α} {L : α → ℝ} {a : α}
    (h : IsUniqueMinimizer A L a) : a ∈ A := h.1

/-- Strict optimality inequality for a unique strict minimizer. -/
theorem IsUniqueMinimizer.lt {α : Type*} {A : Finset α} {L : α → ℝ} {a b : α}
    (h : IsUniqueMinimizer A L a) (hb : b ∈ A) (hne : b ≠ a) : L a < L b := h.2 b hb hne

/-- Any unique strict minimizer is a minimizer. -/
theorem IsUniqueMinimizer.isMinimizer {α : Type*} {A : Finset α} {L : α → ℝ} {a : α}
    (h : IsUniqueMinimizer A L a) : IsMinimizer A L a := by
  refine ⟨h.1, fun b hb => ?_⟩
  by_cases hba : b = a
  · subst hba
    exact le_rfl
  · exact (h.2 b hb hba).le

/-- Any minimizer coincides with a unique strict minimizer. -/
theorem IsUniqueMinimizer.eq_of_isMinimizer {α : Type*} {A : Finset α} {L : α → ℝ} {a b : α}
    (hu : IsUniqueMinimizer A L a) (hb : IsMinimizer A L b) : b = a := by
  by_contra hne
  exact not_lt_of_ge (hb.2 a hu.1) (hu.2 b hb.1 hne)

/-- Every finite nonempty candidate set `A` admits at least one minimizer of `L`. -/
theorem exists_isMinimizer {α : Type*} {A : Finset α} (hA : A.Nonempty) (L : α → ℝ) :
    ∃ a, IsMinimizer A L a := by
  obtain ⟨a, ha, hmin⟩ := Finset.exists_min_image A L hA
  exact ⟨a, ha, hmin⟩

/-- Every weighted-loss minimizer under strictly positive objective weights is Pareto-optimal
(bridging Algorithm 1 `main.tex:831` and eq. (5) `main.tex:875`). -/
theorem CostModel.isParetoOptimal_of_isMinimizer {α E : Type*} (M : CostModel α E)
    {w : ObjectiveWeights} (hw : w.AllPos) {A : Finset α} {x : E} {a : α}
    (hmin : IsMinimizer A (fun b => M.loss w b x) a) :
    M.IsParetoOptimal A x a := by
  refine ⟨hmin.1, fun a' ha' hdom => ?_⟩
  exact not_lt_of_ge (hmin.2 a' ha') (M.loss_lt_of_paretoDominates hw hdom)

/-- Pairwise loss-separation lower bound `Δ ≤ |L(a) - L(b)|` for all distinct `a, b ∈ A`
(Assumption (A4), `main.tex:888, 1421-1422`). -/
def HasLossGap {α : Type*} (A : Finset α) (L : α → ℝ) (Δ : ℝ) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, a ≠ b → Δ ≤ |L a - L b|

/-- Characterization of `HasLossGap`. -/
theorem hasLossGap_iff {α : Type*} {A : Finset α} {L : α → ℝ} {Δ : ℝ} :
    HasLossGap A L Δ ↔ ∀ a ∈ A, ∀ b ∈ A, a ≠ b → Δ ≤ |L a - L b| := by rfl

/-- Applying a loss-gap lower bound to distinct candidates. -/
theorem HasLossGap.le_abs_sub {α : Type*} {A : Finset α} {L : α → ℝ} {Δ : ℝ}
    (h : HasLossGap A L Δ) {a b : α} (ha : a ∈ A) (hb : b ∈ A) (hne : a ≠ b) :
    Δ ≤ |L a - L b| := h a ha b hb hne

/-- Exact minimum pairwise loss separation `Δ_min = min_{a ≠ b} |L(a) - L(b)|` over a candidate
set with at least two distinct elements (`main.tex:1421-1422`). -/
def minLossGap {α : Type*} (A : Finset α) (hA : A.offDiag.Nonempty)
    (L : α → ℝ) : ℝ :=
  A.offDiag.inf' hA fun p => |L p.1 - L p.2|

/-- The exact minimum pairwise loss separation `minLossGap` satisfies `HasLossGap`. -/
theorem hasLossGap_minLossGap {α : Type*} (A : Finset α)
    (hA : A.offDiag.Nonempty) (L : α → ℝ) :
    HasLossGap A L (minLossGap A hA L) := by
  intro a ha b hb hab
  have hmem : (a, b) ∈ A.offDiag := Finset.mem_offDiag.mpr ⟨ha, hb, hab⟩
  exact Finset.inf'_le (f := fun p : α × α => |L p.1 - L p.2|) hmem

/-- Any lower bound satisfying `HasLossGap` is at most `minLossGap`. -/
theorem le_minLossGap_of_hasLossGap {α : Type*} {A : Finset α}
    (hA : A.offDiag.Nonempty) {L : α → ℝ} {Δ : ℝ} (hΔ : HasLossGap A L Δ) :
    Δ ≤ minLossGap A hA L := by
  refine Finset.le_inf' hA _ fun p hp => ?_
  rcases Finset.mem_offDiag.mp hp with ⟨h1, h2, hne⟩
  exact hΔ p.1 h1 p.2 h2 hne

/-- Maximal candidate latency `max_{a ∈ A} T_lat(a, X)` over a finite nonempty candidate set `A`
(Theorem 5.3 `thm:latency-bounded`, `main.tex:946`). -/
def maxLatency {α E : Type*} (M : CostModel α E) (A : Finset α) (hA : A.Nonempty) (x : E) : ℝ :=
  A.sup' hA fun a => M.latency a x

/-- Every candidate `a ∈ A` has latency at most `maxLatency M A hA x`. -/
theorem latency_le_maxLatency {α E : Type*} (M : CostModel α E) {A : Finset α} (hA : A.Nonempty)
    {a : α} (ha : a ∈ A) (x : E) :
    M.latency a x ≤ maxLatency M A hA x :=
  Finset.le_sup' (f := fun b => M.latency b x) ha

/-- Upper-bound characterization of `maxLatency`. -/
theorem maxLatency_le {α E : Type*} (M : CostModel α E) {A : Finset α} (hA : A.Nonempty)
    {x : E} {B : ℝ} (hB : ∀ a ∈ A, M.latency a x ≤ B) :
    maxLatency M A hA x ≤ B :=
  Finset.sup'_le hA (fun a => M.latency a x) hB

end Papers.arxiv_2602_01342
