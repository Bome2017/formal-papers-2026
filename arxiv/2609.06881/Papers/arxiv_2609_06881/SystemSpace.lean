module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sanne van Kempen, Jaron Sanders, Fiona
   Sloothaak, Maarten G. Wolf, "Learning Adaptive SED for heterogeneous load balancing",
   arXiv:2609.06881 (v1), https://arxiv.org/abs/2609.06881v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Martingale.Basic
public import TauCeti.Probability.Distributions.Exponential.Basic
public import TauCeti.Probability.Renewal.Exponential.Basic
public import TauCeti.Probability.Renewal.Restart.Basic

import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.Independence.CondExp
import TauCeti.Probability.Independence.InfinitePi
import TauCeti.Probability.Martingale.CountableStopping
import TauCeti.Probability.Renewal.Exponential.Independence
import TauCeti.Probability.Renewal.Restart.Exponential

/-!
# Canonical Marked Poisson Uniformization Space and Stopped Arrival Martingales

Constructs the canonical marked Poisson uniformization probability space
`(SystemSample, systemMeasure lam μ₁ μ₂)` shared across the stationary $\mathrm{SED}(r)$ queue
analysis and the episodic $\mathrm{LASED}$ algorithm in `arXiv:2609.06881v1`, verified under
standard Lean axioms.

## Main declarations

`EventMark`, `totalRate`, `eventMarkWeight`, `eventMarkMeasure`, `SystemSample`, `epochDelta`,
`epochMark`, `epochTime`, `epochCount`, `systemMeasure`, `epochPrefix`, `epochFiltration`,
`shiftSample`, `measure_inter_preimage_stoppedShiftSample`, `markedCount`, `continuousFiltration`,
`restartSample`, `measurePreserving_restartSample`, `indep_continuousFiltration_restartSample`,
`epochArrivals`, `martingale_epochArrivals_sub`, `martingale_epochArrivals_sub_sq`,
`integral_stopped_epochArrivals`, `integral_stopped_epochArrivals_sq_le`.
-/

public section

namespace Papers.arxiv_2609_06881

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

/-! ### 1. Uniformization marks and categorical mark measure -/

/-- Potential event type at a Poisson uniformization epoch: customer arrival or potential service
completion at server 1 or server 2. -/
inductive EventMark : Type | arrival | serviceOne | serviceTwo deriving DecidableEq, Repr
/-- Finite enumeration of the three uniformization marks. -/
instance instFintypeEventMark : Fintype EventMark where
  elems := {EventMark.arrival, EventMark.serviceOne, EventMark.serviceTwo}
  complete m := by cases m <;> simp
/-- Discrete topology on `EventMark`. -/
instance instTopologicalSpaceEventMark : TopologicalSpace EventMark := ⊥
/-- `EventMark` carries the discrete topology. -/
instance instDiscreteTopologyEventMark : DiscreteTopology EventMark := ⟨rfl⟩
/-- Discrete measurable space on `EventMark`. -/
instance instMeasurableSpaceEventMark : MeasurableSpace EventMark := ⊤
/-- Discrete Borel structure on `EventMark`. -/
instance instBorelSpaceEventMark : BorelSpace EventMark :=
  ⟨(borel_eq_top_of_discrete (α := EventMark)).symm⟩

/-- Total Poisson uniformization rate $\Lambda = \lambda + \mu_1 + \mu_2$. -/
def totalRate (lam μ₁ μ₂ : ℝ) : ℝ := lam + μ₁ + μ₂
lemma totalRate_def : totalRate = fun lam μ₁ μ₂ ↦ lam + μ₁ + μ₂ := by rfl
@[simp, grind =] lemma totalRate_apply (lam μ₁ μ₂ : ℝ) :
    totalRate lam μ₁ μ₂ = lam + μ₁ + μ₂ := by rfl
lemma totalRate_pos {lam μ₁ μ₂ : ℝ} (hlam : 0 < lam) (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) :
    0 < totalRate lam μ₁ μ₂ := by rw [totalRate_apply]; positivity

/-- Thinning probability weight of each uniformization mark under $(\lambda, \mu_1, \mu_2)$. -/
noncomputable def eventMarkWeight (lam μ₁ μ₂ : ℝ) : EventMark → ℝ
  | EventMark.arrival => lam / totalRate lam μ₁ μ₂
  | EventMark.serviceOne => μ₁ / totalRate lam μ₁ μ₂
  | EventMark.serviceTwo => μ₂ / totalRate lam μ₁ μ₂
lemma eventMarkWeight_def (lam μ₁ μ₂ : ℝ) : eventMarkWeight lam μ₁ μ₂ = fun m ↦ match m with
  | EventMark.arrival => lam / totalRate lam μ₁ μ₂
  | EventMark.serviceOne => μ₁ / totalRate lam μ₁ μ₂
  | EventMark.serviceTwo => μ₂ / totalRate lam μ₁ μ₂ := by rfl
@[simp, grind =] lemma eventMarkWeight_arrival (lam μ₁ μ₂ : ℝ) :
    eventMarkWeight lam μ₁ μ₂ EventMark.arrival = lam / (lam + μ₁ + μ₂) := by rfl
@[simp, grind =] lemma eventMarkWeight_serviceOne (lam μ₁ μ₂ : ℝ) :
    eventMarkWeight lam μ₁ μ₂ EventMark.serviceOne = μ₁ / (lam + μ₁ + μ₂) := by rfl
@[simp, grind =] lemma eventMarkWeight_serviceTwo (lam μ₁ μ₂ : ℝ) :
    eventMarkWeight lam μ₁ μ₂ EventMark.serviceTwo = μ₂ / (lam + μ₁ + μ₂) := by rfl
lemma eventMarkWeight_nonneg {lam μ₁ μ₂ : ℝ} (hlam : 0 < lam) (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂)
    (m : EventMark) : 0 ≤ eventMarkWeight lam μ₁ μ₂ m := by
  cases m <;> simp only [eventMarkWeight_arrival, eventMarkWeight_serviceOne,
    eventMarkWeight_serviceTwo] <;> positivity
lemma sum_eventMarkWeight {lam μ₁ μ₂ : ℝ} (hlam : 0 < lam) (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) :
    ∑ m : EventMark, eventMarkWeight lam μ₁ μ₂ m = 1 := by
  have : lam + μ₁ + μ₂ ≠ 0 := (by positivity : 0 < lam + μ₁ + μ₂).ne'
  rw [show (Finset.univ : Finset EventMark) =
    {EventMark.arrival, EventMark.serviceOne, EventMark.serviceTwo} from rfl]
  simp only [Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, or_self, not_false_eq_true,
    Finset.sum_insert, Finset.sum_singleton, eventMarkWeight_arrival, eventMarkWeight_serviceOne,
    eventMarkWeight_serviceTwo]
  field_simp; ring
private lemma sum_ofReal_eventMarkWeight {lam μ₁ μ₂ : ℝ}
    (hlam : 0 < lam) (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) :
    ∑ m : EventMark, ENNReal.ofReal (eventMarkWeight lam μ₁ μ₂ m) = 1 := by
  rw [← ENNReal.ofReal_sum_of_nonneg fun m _ ↦ eventMarkWeight_nonneg hlam hμ₁ hμ₂ m,
    sum_eventMarkWeight hlam hμ₁ hμ₂, ENNReal.ofReal_one]

/-- Categorical probability measure on `EventMark` with weights
$(\lambda/\Lambda, \mu_1/\Lambda, \mu_2/\Lambda)$ when $\lambda, \mu_1, \mu_2 > 0$, and Dirac mass
at `EventMark.arrival` otherwise. -/
noncomputable def eventMarkMeasure (lam μ₁ μ₂ : ℝ) : Measure EventMark :=
  if h : 0 < lam ∧ 0 < μ₁ ∧ 0 < μ₂ then
    (PMF.ofFintype (fun m ↦ ENNReal.ofReal (eventMarkWeight lam μ₁ μ₂ m))
      (sum_ofReal_eventMarkWeight h.1 h.2.1 h.2.2)).toMeasure
  else Measure.dirac EventMark.arrival
/-- `eventMarkMeasure lam μ₁ μ₂` is a probability measure for all real parameters. -/
instance instIsProbabilityMeasureEventMarkMeasure (lam μ₁ μ₂ : ℝ) :
    IsProbabilityMeasure (eventMarkMeasure lam μ₁ μ₂) := by
  dsimp only [eventMarkMeasure]; split_ifs with h <;> infer_instance
lemma eventMarkMeasure_singleton {lam μ₁ μ₂ : ℝ}
    (hlam : 0 < lam) (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) (m : EventMark) :
    eventMarkMeasure lam μ₁ μ₂ {m} = ENNReal.ofReal (eventMarkWeight lam μ₁ μ₂ m) := by
  dsimp only [eventMarkMeasure]; split_ifs with h
  · rw [PMF.toMeasure_apply_singleton _ m (measurableSet_singleton m), PMF.ofFintype_apply]
  · exact absurd ⟨hlam, hμ₁, hμ₂⟩ h
@[simp, grind =] lemma eventMarkMeasure_real_singleton {lam μ₁ μ₂ : ℝ}
    (hlam : 0 < lam) (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) (m : EventMark) :
    (eventMarkMeasure lam μ₁ μ₂).real {m} = eventMarkWeight lam μ₁ μ₂ m := by
  rw [measureReal_def, eventMarkMeasure_singleton hlam hμ₁ hμ₂ m,
    ENNReal.toReal_ofReal (eventMarkWeight_nonneg hlam hμ₁ hμ₂ m)]

/-! ### 2. Canonical sample space, epoch coordinates, and product uniformization measure -/

/-- Canonical sample space $\Omega = \mathbb{R}_{\ge 0}^{\mathbb{N}} \times
\mathcal{M}^{\mathbb{N}}$ encoding inter-epoch waiting times and uniformization event marks. -/
abbrev SystemSample : Type := (ℕ → ℝ≥0) × (ℕ → EventMark)
/-- Inter-epoch waiting time $\Delta_n(\omega) \in \mathbb{R}_{\ge 0}$ before epoch $n + 1$. -/
def epochDelta (n : ℕ) (ω : SystemSample) : ℝ≥0 := ω.1 n
lemma epochDelta_def : epochDelta = fun n ω ↦ ω.1 n := by rfl
@[simp, grind =] lemma epochDelta_apply (n : ℕ) (ω : SystemSample) :
    epochDelta n ω = ω.1 n := by rfl
lemma measurable_epochDelta (n : ℕ) : Measurable (epochDelta n) :=
  (measurable_pi_apply n).comp measurable_fst

/-- Uniformization mark $M_n(\omega) \in \mathrm{EventMark}$ at epoch $n + 1$. -/
def epochMark (n : ℕ) (ω : SystemSample) : EventMark := ω.2 n
lemma epochMark_def : epochMark = fun n ω ↦ ω.2 n := by rfl
@[simp, grind =] lemma epochMark_apply (n : ℕ) (ω : SystemSample) :
    epochMark n ω = ω.2 n := by rfl
lemma measurable_epochMark (n : ℕ) : Measurable (epochMark n) :=
  (measurable_pi_apply n).comp measurable_snd

/-- Cumulative epoch time $T_n(\omega) = \sum_{i < n} \Delta_i(\omega)$. -/
noncomputable def epochTime (n : ℕ) (ω : SystemSample) : ℝ≥0 :=
  TauCeti.Probability.arrival epochDelta n ω
lemma epochTime_def : epochTime = fun n ω ↦ TauCeti.Probability.arrival epochDelta n ω := by rfl
@[simp, grind =] lemma epochTime_zero (ω : SystemSample) : epochTime 0 ω = 0 :=
  TauCeti.Probability.arrival_zero epochDelta ω
@[simp, grind =] lemma epochTime_succ (n : ℕ) (ω : SystemSample) :
    epochTime (n + 1) ω = epochTime n ω + epochDelta n ω :=
  TauCeti.Probability.arrival_succ epochDelta n ω
lemma epochTime_eq_sum (n : ℕ) (ω : SystemSample) :
    epochTime n ω = ∑ i ∈ Finset.range n, epochDelta i ω :=
  TauCeti.Probability.arrival_def epochDelta n ω
lemma monotone_epochTime (ω : SystemSample) : Monotone (fun n ↦ epochTime n ω) :=
  TauCeti.Probability.monotone_arrival epochDelta ω
lemma measurable_epochTime (n : ℕ) : Measurable (epochTime n) :=
  TauCeti.Probability.measurable_arrival measurable_epochDelta n

/-- Number $N(t, \omega)$ of Poisson uniformization epochs occurring in $(0, t]$. -/
noncomputable def epochCount (t : ℝ≥0) (ω : SystemSample) : ℕ :=
  TauCeti.Probability.renewalCountNat epochDelta t ω
lemma epochCount_def :
    epochCount = fun t ω ↦ TauCeti.Probability.renewalCountNat epochDelta t ω := by rfl
lemma epochCount_apply (t : ℝ≥0) (ω : SystemSample) :
    epochCount t ω = TauCeti.Probability.renewalCountNat epochDelta t ω := by rfl
lemma measurable_epochCount (t : ℝ≥0) : Measurable (epochCount t) :=
  TauCeti.Probability.measurable_renewalCountNat measurable_epochDelta t
lemma monotone_epochCount (ω : SystemSample) : Monotone (fun t ↦ epochCount t ω) :=
  TauCeti.Probability.monotone_renewalCountNat epochDelta ω
lemma le_epochCount_iff {ω : SystemSample} (hω : Tendsto (fun n ↦ epochTime n ω) atTop atTop)
    {t : ℝ≥0} {n : ℕ} : n ≤ epochCount t ω ↔ epochTime n ω ≤ t :=
  TauCeti.Probability.le_renewalCountNat_iff hω
lemma epochCount_eq_iff {ω : SystemSample} (hω : Tendsto (fun n ↦ epochTime n ω) atTop atTop)
    {t : ℝ≥0} {n : ℕ} : epochCount t ω = n ↔ epochTime n ω ≤ t ∧ t < epochTime (n + 1) ω :=
  TauCeti.Probability.renewalCountNat_eq_iff hω
lemma epochTime_epochCount_le {ω : SystemSample}
    (hω : Tendsto (fun n ↦ epochTime n ω) atTop atTop) (t : ℝ≥0) :
    epochTime (epochCount t ω) ω ≤ t :=
  TauCeti.Probability.arrival_renewalCountNat_le hω t
lemma lt_epochTime_epochCount_succ {ω : SystemSample}
    (hω : Tendsto (fun n ↦ epochTime n ω) atTop atTop) (t : ℝ≥0) :
    t < epochTime (epochCount t ω + 1) ω :=
  TauCeti.Probability.lt_arrival_renewalCountNat_succ hω t

/-- Canonical probability measure on `SystemSample`: infinite product of $\mathrm{Exp}(\Lambda)$
inter-epoch waiting times and independent i.i.d. `eventMarkMeasure` marks when
$\lambda, \mu_1, \mu_2 > 0$, with a deterministic fallback otherwise. -/
noncomputable def systemMeasure (lam μ₁ μ₂ : ℝ) : Measure SystemSample :=
  if 0 < lam ∧ 0 < μ₁ ∧ 0 < μ₂ then
    (Measure.infinitePi fun _ : ℕ ↦
      TauCeti.Probability.nnrealExpMeasure (totalRate lam μ₁ μ₂).toNNReal).prod
      (Measure.infinitePi fun _ : ℕ ↦ eventMarkMeasure lam μ₁ μ₂)
  else Measure.dirac (fun _ ↦ 1, fun _ ↦ EventMark.arrival)
lemma systemMeasure_def (lam μ₁ μ₂ : ℝ) : systemMeasure lam μ₁ μ₂ =
    if 0 < lam ∧ 0 < μ₁ ∧ 0 < μ₂ then
      (Measure.infinitePi fun _ : ℕ ↦
        TauCeti.Probability.nnrealExpMeasure (totalRate lam μ₁ μ₂).toNNReal).prod
        (Measure.infinitePi fun _ : ℕ ↦ eventMarkMeasure lam μ₁ μ₂)
    else Measure.dirac (fun _ ↦ 1, fun _ ↦ EventMark.arrival) := by rfl
lemma systemMeasure_of_pos {lam μ₁ μ₂ : ℝ} (hlam : 0 < lam) (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) :
    systemMeasure lam μ₁ μ₂ =
      (Measure.infinitePi fun _ : ℕ ↦
        TauCeti.Probability.nnrealExpMeasure (totalRate lam μ₁ μ₂).toNNReal).prod
        (Measure.infinitePi fun _ : ℕ ↦ eventMarkMeasure lam μ₁ μ₂) := by
  have h : 0 < lam ∧ 0 < μ₁ ∧ 0 < μ₂ := ⟨hlam, hμ₁, hμ₂⟩
  rw [systemMeasure_def, ite_eq_left_iff.mpr fun hn ↦ absurd h hn]
/-- `systemMeasure lam μ₁ μ₂` is a probability measure for all real parameters. -/
instance instIsProbabilityMeasureSystemMeasure (lam μ₁ μ₂ : ℝ) :
    IsProbabilityMeasure (systemMeasure lam μ₁ μ₂) := by
  rw [systemMeasure_def]; split_ifs with h
  · have hΛ : 0 < ((totalRate lam μ₁ μ₂).toNNReal : ℝ) := by
      rw [Real.coe_toNNReal _ (totalRate_pos h.1 h.2.1 h.2.2).le]
      exact totalRate_pos h.1 h.2.1 h.2.2
    have := TauCeti.Probability.isProbabilityMeasure_nnrealExpMeasure hΛ
    infer_instance
  · infer_instance

section PositiveRates
variable {lam μ₁ μ₂ : ℝ}

private lemma coe_toNNReal_totalRate (hlam : 0 < lam) (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) :
    ((totalRate lam μ₁ μ₂).toNNReal : ℝ) = totalRate lam μ₁ μ₂ :=
  Real.coe_toNNReal _ (totalRate_pos hlam hμ₁ hμ₂).le
private lemma pos_toNNReal_totalRate (hlam : 0 < lam) (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) :
    0 < ((totalRate lam μ₁ μ₂).toNNReal : ℝ) := by
  rw [coe_toNNReal_totalRate hlam hμ₁ hμ₂]; exact totalRate_pos hlam hμ₁ hμ₂
private lemma isProb_nnrealExp_totalRate (hlam : 0 < lam) (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) :
    IsProbabilityMeasure
      (TauCeti.Probability.nnrealExpMeasure (totalRate lam μ₁ μ₂).toNNReal) :=
  TauCeti.Probability.isProbabilityMeasure_nnrealExpMeasure (pos_toNNReal_totalRate hlam hμ₁ hμ₂)

/-- Under positive rates, the inter-epoch waiting times `epochDelta` are mutually independent. -/
theorem iIndepFun_epochDelta (hlam : 0 < lam) (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) :
    iIndepFun epochDelta (systemMeasure lam μ₁ μ₂) := by
  have := isProb_nnrealExp_totalRate hlam hμ₁ hμ₂
  rw [systemMeasure_of_pos hlam hμ₁ hμ₂,
    iIndepFun_iff_map_fun_eq_infinitePi_map measurable_epochDelta,
    show (fun ω : SystemSample ↦ fun i : ℕ ↦ epochDelta i ω) = Prod.fst from rfl,
    Measure.map_fst_prod, measure_univ, one_smul]
  congr 1; ext i : 1
  rw [show epochDelta i = (fun x : ℕ → ℝ≥0 ↦ x i) ∘ Prod.fst from rfl,
    ← Measure.map_map (measurable_pi_apply i) measurable_fst, Measure.map_fst_prod,
    measure_univ, one_smul, Measure.infinitePi_map_eval]
private lemma hasLaw_eval_nnrealExpMeasure (hlam : 0 < lam) (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂)
    (n : ℕ) : HasLaw (fun x : ℕ → ℝ≥0 ↦ (x n : ℝ)) (expMeasure (totalRate lam μ₁ μ₂).toNNReal)
      (Measure.infinitePi fun _ : ℕ ↦
        TauCeti.Probability.nnrealExpMeasure (totalRate lam μ₁ μ₂).toNNReal) := by
  have := isProb_nnrealExp_totalRate hlam hμ₁ hμ₂
  have := isProbabilityMeasure_expMeasure (pos_toNNReal_totalRate hlam hμ₁ hμ₂)
  refine ⟨(measurable_pi_apply n).coe_nnreal_real.aemeasurable, ?_⟩
  rw [show (fun x : ℕ → ℝ≥0 ↦ (x n : ℝ)) = NNReal.toReal ∘ fun x ↦ x n from rfl,
    ← Measure.map_map measurable_coe_nnreal_real (measurable_pi_apply n),
    Measure.infinitePi_map_eval, TauCeti.Probability.nnrealExpMeasure_def,
    Measure.map_map measurable_coe_nnreal_real measurable_real_toNNReal]
  have hae : (NNReal.toReal ∘ Real.toNNReal) =ᵐ[expMeasure (totalRate lam μ₁ μ₂).toNNReal] id := by
    filter_upwards [TauCeti.Probability.ae_pos_expMeasure ((totalRate lam μ₁ μ₂).toNNReal : ℝ)]
      with x hx using Real.coe_toNNReal x hx.le
  rw [Measure.map_congr hae, Measure.map_id]
/-- Under positive rates, each `(epochDelta n · : ℝ)` has law `expMeasure Λ.toNNReal`. -/
theorem hasLaw_epochDelta (hlam : 0 < lam) (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) (n : ℕ) :
    HasLaw (fun ω ↦ (epochDelta n ω : ℝ))
      (expMeasure (totalRate lam μ₁ μ₂).toNNReal) (systemMeasure lam μ₁ μ₂) := by
  have := isProb_nnrealExp_totalRate hlam hμ₁ hμ₂
  refine ⟨(measurable_epochDelta n).coe_nnreal_real.aemeasurable, ?_⟩
  rw [systemMeasure_of_pos hlam hμ₁ hμ₂,
    show (fun ω : SystemSample ↦ (epochDelta n ω : ℝ)) =
      (fun x : ℕ → ℝ≥0 ↦ (x n : ℝ)) ∘ Prod.fst from rfl,
    ← Measure.map_map (measurable_pi_apply n).coe_nnreal_real measurable_fst,
    Measure.map_fst_prod, measure_univ, one_smul,
    (hasLaw_eval_nnrealExpMeasure hlam hμ₁ hμ₂ n).map_eq]
/-- Under positive rates, the event marks `epochMark` are mutually independent. -/
theorem iIndepFun_epochMark (hlam : 0 < lam) (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) :
    iIndepFun epochMark (systemMeasure lam μ₁ μ₂) := by
  have := isProb_nnrealExp_totalRate hlam hμ₁ hμ₂
  rw [systemMeasure_of_pos hlam hμ₁ hμ₂,
    iIndepFun_iff_map_fun_eq_infinitePi_map measurable_epochMark,
    show (fun ω : SystemSample ↦ fun i : ℕ ↦ epochMark i ω) = Prod.snd from rfl,
    Measure.map_snd_prod, measure_univ, one_smul]
  congr 1; ext i : 1
  rw [show epochMark i = (fun y : ℕ → EventMark ↦ y i) ∘ Prod.snd from rfl,
    ← Measure.map_map (measurable_pi_apply i) measurable_snd, Measure.map_snd_prod,
    measure_univ, one_smul, Measure.infinitePi_map_eval]
/-- Under positive rates, each `epochMark n` has law `eventMarkMeasure lam μ₁ μ₂`. -/
theorem hasLaw_epochMark (hlam : 0 < lam) (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) (n : ℕ) :
    HasLaw (epochMark n) (eventMarkMeasure lam μ₁ μ₂) (systemMeasure lam μ₁ μ₂) := by
  have := isProb_nnrealExp_totalRate hlam hμ₁ hμ₂
  refine ⟨(measurable_epochMark n).aemeasurable, ?_⟩
  rw [systemMeasure_of_pos hlam hμ₁ hμ₂,
    show epochMark n = (fun y : ℕ → EventMark ↦ y n) ∘ Prod.snd from rfl,
    ← Measure.map_map (measurable_pi_apply n) measurable_snd, Measure.map_snd_prod,
    measure_univ, one_smul, Measure.infinitePi_map_eval]
/-- Under positive rates, the entire waiting-time sequence `epochDelta` is independent of the
entire mark sequence `epochMark`. -/
theorem indepFun_epochDelta_epochMark (hlam : 0 < lam) (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) :
    IndepFun (fun ω n ↦ epochDelta n ω) (fun ω n ↦ epochMark n ω) (systemMeasure lam μ₁ μ₂) := by
  have := isProb_nnrealExp_totalRate hlam hμ₁ hμ₂
  rw [systemMeasure_of_pos hlam hμ₁ hμ₂, indepFun_iff_measure_inter_preimage_eq_mul]
  intro A B _ _
  rw [show ((fun ω : SystemSample ↦ fun n ↦ epochDelta n ω) ⁻¹' A) ∩
        ((fun ω : SystemSample ↦ fun n ↦ epochMark n ω) ⁻¹' B) = A ×ˢ B by ext ⟨_, _⟩; simp,
    show (fun ω : SystemSample ↦ fun n ↦ epochDelta n ω) ⁻¹' A = A ×ˢ univ by ext ⟨_, _⟩; simp,
    show (fun ω : SystemSample ↦ fun n ↦ epochMark n ω) ⁻¹' B = univ ×ˢ B by ext ⟨_, _⟩; simp,
    Measure.prod_prod, Measure.prod_prod, Measure.prod_prod, measure_univ, measure_univ, mul_one,
    one_mul]
/-- Under positive rates, `epochCount t` has Poisson law with mean $\Lambda t$. -/
theorem hasLaw_epochCount (hlam : 0 < lam) (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) (t : ℝ≥0) :
    HasLaw (epochCount t) (poissonMeasure ((totalRate lam μ₁ μ₂).toNNReal * t))
      (systemMeasure lam μ₁ μ₂) :=
  TauCeti.Probability.hasLaw_renewalCountNat_poissonMeasure
    (iIndepFun_epochDelta hlam hμ₁ hμ₂) (hasLaw_epochDelta hlam hμ₁ hμ₂) t
/-- Under positive rates, the epoch times diverge almost surely ($T_n \to \infty$). -/
theorem ae_tendsto_epochTime_atTop (hlam : 0 < lam) (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) :
    ∀ᵐ ω ∂(systemMeasure lam μ₁ μ₂), Tendsto (fun n ↦ epochTime n ω) atTop atTop :=
  TauCeti.Probability.ae_tendsto_arrival_atTop_of_expMeasure
    (iIndepFun_epochDelta hlam hμ₁ hμ₂) (hasLaw_epochDelta hlam hμ₁ hμ₂)
/-- Under positive rates, every inter-epoch waiting time is almost surely strictly positive. -/
theorem ae_epochDelta_pos (hlam : 0 < lam) (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) (n : ℕ) :
    ∀ᵐ ω ∂(systemMeasure lam μ₁ μ₂), 0 < epochDelta n ω := by
  filter_upwards [TauCeti.Probability.ae_pos_of_hasLaw_expMeasure
    (hasLaw_epochDelta hlam hμ₁ hμ₂ n)] with ω hω using NNReal.coe_pos.mp hω
lemma integrable_epochDelta (hlam : 0 < lam) (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) (n : ℕ) :
    Integrable (fun ω ↦ (epochDelta n ω : ℝ)) (systemMeasure lam μ₁ μ₂) := by
  have hlaw := hasLaw_epochDelta hlam hμ₁ hμ₂ n
  have hint : Integrable (fun x : ℝ ↦ x) (expMeasure (totalRate lam μ₁ μ₂).toNNReal) := by
    simpa only [pow_one] using
      TauCeti.Probability.integrable_pow_expMeasure (pos_toNNReal_totalRate hlam hμ₁ hμ₂) 1
  rw [← hlaw.map_eq] at hint
  exact (integrable_map_measure (g := fun x : ℝ ↦ x) measurable_id.aestronglyMeasurable
    hlaw.aemeasurable).mp hint
lemma integrable_epochDelta_sq (hlam : 0 < lam) (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) (n : ℕ) :
    Integrable (fun ω ↦ (epochDelta n ω : ℝ) ^ 2) (systemMeasure lam μ₁ μ₂) := by
  have hlaw := hasLaw_epochDelta hlam hμ₁ hμ₂ n
  have hint := TauCeti.Probability.integrable_pow_expMeasure (pos_toNNReal_totalRate hlam hμ₁ hμ₂) 2
  rw [← hlaw.map_eq] at hint
  exact (integrable_map_measure (g := fun x : ℝ ↦ x ^ 2)
    (measurable_id.pow_const 2).aestronglyMeasurable hlaw.aemeasurable).mp hint
/-- Mean inter-epoch waiting time $\mathbb{E}[\Delta_n] = 1 / \Lambda$. -/
theorem integral_epochDelta (hlam : 0 < lam) (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) (n : ℕ) :
    ∫ ω, (epochDelta n ω : ℝ) ∂(systemMeasure lam μ₁ μ₂) = 1 / totalRate lam μ₁ μ₂ := by
  have hlaw := hasLaw_epochDelta hlam hμ₁ hμ₂ n
  rw [← integral_map hlaw.aemeasurable (f := fun x : ℝ ↦ x) measurable_id.aestronglyMeasurable,
    hlaw.map_eq, TauCeti.Probability.integral_id_expMeasure (pos_toNNReal_totalRate hlam hμ₁ hμ₂),
    coe_toNNReal_totalRate hlam hμ₁ hμ₂, one_div]
/-- Second moment of an inter-epoch waiting time $\mathbb{E}[\Delta_n^2] = 2 / \Lambda^2$. -/
theorem integral_epochDelta_sq (hlam : 0 < lam) (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) (n : ℕ) :
    ∫ ω, (epochDelta n ω : ℝ) ^ 2 ∂(systemMeasure lam μ₁ μ₂) = 2 / (totalRate lam μ₁ μ₂) ^ 2 := by
  have hlaw := hasLaw_epochDelta hlam hμ₁ hμ₂ n
  rw [← integral_map hlaw.aemeasurable (f := fun x : ℝ ↦ x ^ 2)
      (measurable_id.pow_const 2).aestronglyMeasurable,
    hlaw.map_eq, TauCeti.Probability.integral_sq_expMeasure (pos_toNNReal_totalRate hlam hμ₁ hμ₂),
    coe_toNNReal_totalRate hlam hμ₁ hμ₂]

end PositiveRates

/-! ### 3. Discrete-epoch filtration, shift invariance, and Strong Epoch-Shift -/

/-- Finite prefix $((\Delta_0, M_0), \dots, (\Delta_{n-1}, M_{n-1}))$ observed up to epoch $n$. -/
def epochPrefix (n : ℕ) (ω : SystemSample) : Fin n → ℝ≥0 × EventMark :=
  fun i ↦ (epochDelta i.1 ω, epochMark i.1 ω)
lemma epochPrefix_def (n : ℕ) :
    epochPrefix n = fun ω (i : Fin n) ↦ (epochDelta i.1 ω, epochMark i.1 ω) := by rfl
@[simp, grind =] lemma epochPrefix_apply (n : ℕ) (ω : SystemSample) (i : Fin n) :
    epochPrefix n ω i = (epochDelta i.1 ω, epochMark i.1 ω) := by rfl
lemma measurable_epochPrefix (n : ℕ) : Measurable (epochPrefix n) :=
  Measurable.of_eval fun i ↦ (measurable_epochDelta i.1).prodMk (measurable_epochMark i.1)

/-- Discrete filtration $\mathcal{G}_n = \sigma(\Delta_i, M_i : i < n)$ generated by the first
$n$ uniformization epochs. -/
def epochFiltration : Filtration ℕ (inferInstance : MeasurableSpace SystemSample) where
  seq n := MeasurableSpace.comap (epochPrefix n) inferInstance
  mono' m n hmn := by
    dsimp only
    rw [show epochPrefix m = (fun (f : Fin n → ℝ≥0 × EventMark) (i : Fin m) ↦
        f (Fin.castLE hmn i)) ∘ epochPrefix n by ext ω i <;> rfl, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (Measurable.of_eval fun _ ↦ measurable_pi_apply _).comap_le
  le' n := (measurable_epochPrefix n).comap_le
lemma epochFiltration_def (n : ℕ) :
    epochFiltration n = MeasurableSpace.comap (epochPrefix n) inferInstance := by rfl
@[simp, grind =] lemma epochFiltration_zero : epochFiltration 0 = ⊥ := by
  rw [eq_bot_iff, epochFiltration_def]; rintro _ ⟨s, -, rfl⟩
  rcases Set.eq_empty_or_nonempty s with rfl | hs
  · simp
  · rw [Subsingleton.eq_univ_of_nonempty hs]; simp
lemma measurable_epochDelta_of_lt {m n : ℕ} (hmn : m < n) :
    Measurable[epochFiltration n] (epochDelta m) := by
  let idx : Fin n := ⟨m, hmn⟩
  rw [epochFiltration_def, show epochDelta m =
    (Prod.fst ∘ fun f : Fin n → ℝ≥0 × EventMark ↦ f idx) ∘ epochPrefix n from rfl]
  exact (measurable_fst.comp (measurable_pi_apply idx)).comp (Measurable.of_comap_le le_rfl)
lemma measurable_epochMark_of_lt {m n : ℕ} (hmn : m < n) :
    Measurable[epochFiltration n] (epochMark m) := by
  let idx : Fin n := ⟨m, hmn⟩
  rw [epochFiltration_def, show epochMark m =
    (Prod.snd ∘ fun f : Fin n → ℝ≥0 × EventMark ↦ f idx) ∘ epochPrefix n from rfl]
  exact (measurable_snd.comp (measurable_pi_apply idx)).comp (Measurable.of_comap_le le_rfl)
lemma measurable_epochDelta_epochFiltration (n : ℕ) :
    Measurable[epochFiltration (n + 1)] (epochDelta n) :=
  measurable_epochDelta_of_lt (Nat.lt_succ_self n)
lemma measurable_epochMark_epochFiltration (n : ℕ) :
    Measurable[epochFiltration (n + 1)] (epochMark n) :=
  measurable_epochMark_of_lt (Nat.lt_succ_self n)
lemma measurable_epochTime_epochFiltration (n : ℕ) :
    Measurable[epochFiltration n] (epochTime n) :=
  TauCeti.Probability.measurable_arrival_of_lt fun _ hm ↦ measurable_epochDelta_of_lt hm

/-- Discrete shift $\theta_k(\omega) = ((\Delta_{k+n})_{n \ge 0}, (M_{k+n})_{n \ge 0})$ starting
after $k$ uniformization epochs. -/
def shiftSample (k : ℕ) (ω : SystemSample) : SystemSample :=
  (fun n ↦ ω.1 (k + n), fun n ↦ ω.2 (k + n))
lemma shiftSample_def (k : ℕ) (ω : SystemSample) :
    shiftSample k ω = (fun n ↦ ω.1 (k + n), fun n ↦ ω.2 (k + n)) := by rfl
@[simp, grind =] lemma shiftSample_fst (k n : ℕ) (ω : SystemSample) :
    (shiftSample k ω).1 n = ω.1 (k + n) := by rfl
@[simp, grind =] lemma shiftSample_snd (k n : ℕ) (ω : SystemSample) :
    (shiftSample k ω).2 n = ω.2 (k + n) := by rfl
@[simp, grind =] lemma shiftSample_zero (ω : SystemSample) : shiftSample 0 ω = ω := by
  ext n <;> simp [shiftSample_def]
lemma shiftSample_add (j k : ℕ) (ω : SystemSample) :
    shiftSample (j + k) ω = shiftSample k (shiftSample j ω) := by
  ext n <;> simp [shiftSample_def, Nat.add_assoc]
@[grind =] lemma epochDelta_shiftSample (k n : ℕ) (ω : SystemSample) :
    epochDelta n (shiftSample k ω) = epochDelta (k + n) ω := by rfl
@[grind =] lemma epochMark_shiftSample (k n : ℕ) (ω : SystemSample) :
    epochMark n (shiftSample k ω) = epochMark (k + n) ω := by rfl
lemma epochTime_add (k n : ℕ) (ω : SystemSample) :
    epochTime (k + n) ω = epochTime k ω + epochTime n (shiftSample k ω) := by
  simp only [epochTime_eq_sum, Finset.sum_range_add, epochDelta_shiftSample]
lemma measurable_shiftSample (k : ℕ) : Measurable (shiftSample k) :=
  (Measurable.of_eval fun n ↦ measurable_epochDelta (k + n)).prodMk
    (Measurable.of_eval fun n ↦ measurable_epochMark (k + n))

private lemma disjoint_range_fin_add (k : ℕ) :
    Disjoint (Set.range (Fin.val : Fin k → ℕ)) (Set.range fun n : ℕ ↦ k + n) := by
  refine Set.disjoint_left.mpr ?_; rintro _ ⟨i, rfl⟩ ⟨n, hn⟩; dsimp only at hn; omega
private lemma measurable_eval_nat {β : Type*} [MeasurableSpace β] {X : ℕ → SystemSample → β}
    (hX : ∀ n, Measurable (X n)) {κ : SystemSample → ℕ} (hκ : Measurable κ) :
    Measurable (fun ω ↦ X (κ ω) ω) := fun D hD ↦ by
  rw [show (fun ω ↦ X (κ ω) ω) ⁻¹' D = ⋃ k : ℕ, {ω | κ ω = k} ∩ X k ⁻¹' D by ext ω; simp]
  exact MeasurableSet.iUnion fun k ↦ (hκ (measurableSet_singleton k)).inter (hX k hD)
private lemma measurable_untopD_stoppingTime {τ : SystemSample → WithTop ℕ}
    (hτ : IsStoppingTime epochFiltration τ) : Measurable (fun ω ↦ (τ ω).untopD 0) := fun S _ ↦ by
  have hmk : ∀ k : ℕ, MeasurableSet {ω | τ ω = WithTop.some k} :=
    fun k ↦ epochFiltration.le k _ (hτ.measurableSet_eq_of_countable k)
  have htop : MeasurableSet {ω | τ ω = ⊤} := by
    rw [show {ω | τ ω = ⊤} = (⋃ k : ℕ, {ω | τ ω = WithTop.some k})ᶜ by
      ext ω; simp only [mem_ofPred_eq, mem_compl_iff, mem_iUnion, not_exists]
      exact ⟨fun h k hk ↦ WithTop.coe_ne_top (hk.symm.trans h), fun h ↦
        Classical.byContradiction fun hne ↦
          let ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp hne; h k hk.symm⟩]
    exact (MeasurableSet.iUnion hmk).compl
  have hsingle : ∀ k : ℕ, MeasurableSet {ω | (τ ω).untopD 0 = k} := fun k ↦ by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · convert (hmk 0).union htop using 1; ext ω; simp
    · convert hmk k using 1; ext ω; change (τ ω).untopD 0 = k ↔ τ ω = WithTop.some k
      cases τ ω with | top => simp [hk.ne] | coe _ => exact WithTop.coe_inj.symm
  rw [show (fun ω ↦ (τ ω).untopD 0) ⁻¹' S = ⋃ k ∈ S, {ω | (τ ω).untopD 0 = k} by ext ω; simp]
  exact MeasurableSet.iUnion fun k ↦ MeasurableSet.iUnion fun _ ↦ hsingle k

section EpochShift
variable {lam μ₁ μ₂ : ℝ}

/-- `shiftSample k` preserves `systemMeasure lam μ₁ μ₂` under positive rates. -/
theorem measurePreserving_shiftSample (hlam : 0 < lam) (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) (k : ℕ) :
    MeasurePreserving (shiftSample k) (systemMeasure lam μ₁ μ₂) (systemMeasure lam μ₁ μ₂) := by
  have := isProb_nnrealExp_totalRate hlam hμ₁ hμ₂
  have hinj : Function.Injective (fun n : ℕ ↦ k + n) := fun _ _ h ↦ Nat.add_left_cancel h
  rw [systemMeasure_of_pos hlam hμ₁ hμ₂]
  exact MeasurePreserving.prod
    ⟨Measurable.of_eval fun n ↦ measurable_pi_apply (k + n),
      Measure.map_infinitePi_infinitePi_of_inj hinj⟩
    ⟨Measurable.of_eval fun n ↦ measurable_pi_apply (k + n),
      Measure.map_infinitePi_infinitePi_of_inj hinj⟩

/-- The future sample `shiftSample k` is independent of the prefix filtration
`epochFiltration k`. -/
theorem indep_epochFiltration_shiftSample (hlam : 0 < lam) (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂)
    (k : ℕ) : Indep (epochFiltration k)
      (MeasurableSpace.comap (shiftSample k) inferInstance) (systemMeasure lam μ₁ μ₂) := by
  have := isProb_nnrealExp_totalRate hlam hμ₁ hμ₂
  let P := systemMeasure lam μ₁ μ₂
  let PΔ := Measure.infinitePi fun _ : ℕ ↦
    TauCeti.Probability.nnrealExpMeasure (totalRate lam μ₁ μ₂).toNNReal
  let PM := Measure.infinitePi fun _ : ℕ ↦ eventMarkMeasure lam μ₁ μ₂
  let splitPre : SystemSample → (Fin k → ℝ≥0) × (Fin k → EventMark) :=
    fun ω ↦ (fun i ↦ ω.1 i.1, fun i ↦ ω.2 i.1)
  have hsplit_m : Measurable splitPre :=
    (Measurable.of_eval fun i ↦ (measurable_pi_apply i.1).comp measurable_fst).prodMk
      (Measurable.of_eval fun i ↦ (measurable_pi_apply i.1).comp measurable_snd)
  have hinj : Function.Injective (fun n : ℕ ↦ k + n) := fun _ _ h ↦ Nat.add_left_cancel h
  have hpairΔ := TauCeti.Probability.infinitePi_map_pair_comp (e := (Fin.val : Fin k → ℕ))
    (fun _ : ℕ ↦ TauCeti.Probability.nnrealExpMeasure (totalRate lam μ₁ μ₂).toNNReal) hinj
    (disjoint_range_fin_add k)
  have hpairM := TauCeti.Probability.infinitePi_map_pair_comp (e := (Fin.val : Fin k → ℕ))
    (fun _ : ℕ ↦ eventMarkMeasure lam μ₁ μ₂) hinj (disjoint_range_fin_add k)
  have hpreΔ_m : Measurable (fun x : ℕ → ℝ≥0 ↦ fun i : Fin k ↦ x i.1) :=
    Measurable.of_eval fun i ↦ measurable_pi_apply i.1
  have hpreM_m : Measurable (fun y : ℕ → EventMark ↦ fun i : Fin k ↦ y i.1) :=
    Measurable.of_eval fun i ↦ measurable_pi_apply i.1
  have hrect : ∀ {C₁ : Set (ℕ → ℝ≥0)} {C₂ : Set (ℕ → EventMark)},
      MeasurableSet C₁ → MeasurableSet C₂ →
      (P.restrict (shiftSample k ⁻¹' (C₁ ×ˢ C₂))).map splitPre =
        P (C₁ ×ˢ C₂) • P.map splitPre := fun {C₁} {C₂} hC₁ hC₂ ↦ by
    refine Measure.ext_prod fun {E₁} {E₂} hE₁ hE₂ ↦ ?_
    rw [Measure.map_apply hsplit_m (hE₁.prod hE₂),
      Measure.restrict_apply (hsplit_m (hE₁.prod hE₂)), smul_apply, smul_eq_mul,
      Measure.map_apply hsplit_m (hE₁.prod hE₂)]
    have hm1 : Measurable (fun x : ℕ → ℝ≥0 ↦ (fun i : Fin k ↦ x i.1, fun n ↦ x (k + n))) :=
      hpreΔ_m.prodMk (Measurable.of_eval fun n ↦ measurable_pi_apply (k + n))
    have hm2 : Measurable (fun y : ℕ → EventMark ↦ (fun i : Fin k ↦ y i.1, fun n ↦ y (k + n))) :=
      hpreM_m.prodMk (Measurable.of_eval fun n ↦ measurable_pi_apply (k + n))
    have hfΔ : PΔ ((fun x : ℕ → ℝ≥0 ↦ (fun i : Fin k ↦ x i.1, fun n ↦ x (k + n))) ⁻¹'
        (E₁ ×ˢ C₁)) = PΔ ((fun x : ℕ → ℝ≥0 ↦ fun i : Fin k ↦ x i.1) ⁻¹' E₁) * PΔ C₁ := by
      simpa only [Measure.map_apply hm1 (hE₁.prod hC₁), Measure.prod_prod,
        Measure.map_apply hpreΔ_m hE₁] using congrArg (fun μ ↦ μ (E₁ ×ˢ C₁)) hpairΔ
    have hfM : PM ((fun y : ℕ → EventMark ↦ (fun i : Fin k ↦ y i.1, fun n ↦ y (k + n))) ⁻¹'
        (E₂ ×ˢ C₂)) = PM ((fun y : ℕ → EventMark ↦ fun i : Fin k ↦ y i.1) ⁻¹' E₂) * PM C₂ := by
      simpa only [Measure.map_apply hm2 (hE₂.prod hC₂), Measure.prod_prod,
        Measure.map_apply hpreM_m hE₂] using congrArg (fun μ ↦ μ (E₂ ×ˢ C₂)) hpairM
    have hP : P = PΔ.prod PM := systemMeasure_of_pos hlam hμ₁ hμ₂
    change P _ = P (C₁ ×ˢ C₂) * P _
    rw [hP, show splitPre ⁻¹' (E₁ ×ˢ E₂) ∩ shiftSample k ⁻¹' (C₁ ×ˢ C₂) =
        ((fun x : ℕ → ℝ≥0 ↦ (fun i : Fin k ↦ x i.1, fun n ↦ x (k + n))) ⁻¹' (E₁ ×ˢ C₁)) ×ˢ
          ((fun y : ℕ → EventMark ↦ (fun i : Fin k ↦ y i.1, fun n ↦ y (k + n))) ⁻¹' (E₂ ×ˢ C₂)) by
        ext ⟨x, y⟩; simp [splitPre, shiftSample_def]; tauto,
      show splitPre ⁻¹' (E₁ ×ˢ E₂) = ((fun x : ℕ → ℝ≥0 ↦ fun i : Fin k ↦ x i.1) ⁻¹' E₁) ×ˢ
        ((fun y : ℕ → EventMark ↦ fun i : Fin k ↦ y i.1) ⁻¹' E₂) by ext ⟨x, y⟩; simp [splitPre],
      Measure.prod_prod, Measure.prod_prod, Measure.prod_prod, hfΔ, hfM]
    ac_rfl
  have hind_split : IndepFun splitPre (shiftSample k) P := by
    rw [indepFun_iff_measure_inter_preimage_eq_mul]; intro E C hE hC
    have hE_eq : (P.restrict (splitPre ⁻¹' E)).map (shiftSample k) = P (splitPre ⁻¹' E) • P := by
      refine Measure.ext_prod fun {C₁} {C₂} hC₁ hC₂ ↦ ?_
      have h := congrArg (fun μ ↦ μ E) (hrect hC₁ hC₂)
      simp only [Measure.map_apply hsplit_m hE, Measure.restrict_apply (hsplit_m hE),
        smul_apply, smul_eq_mul] at h
      rw [Measure.map_apply (measurable_shiftSample k) (hC₁.prod hC₂),
        Measure.restrict_apply (measurable_shiftSample k (hC₁.prod hC₂)), Set.inter_comm, h,
        smul_apply, smul_eq_mul, mul_comm]
    have hC_eq := congrArg (fun μ ↦ μ C) hE_eq
    simp only [Measure.map_apply (measurable_shiftSample k) hC,
      Measure.restrict_apply (measurable_shiftSample k hC), smul_apply, smul_eq_mul] at hC_eq
    have hmp : P.map (shiftSample k) = P := (measurePreserving_shiftSample hlam hμ₁ hμ₂ k).map_eq
    change P _ = P _ * P _
    rw [Set.inter_comm, hC_eq, ← Measure.map_apply (measurable_shiftSample k) hC, hmp]
  let zipPre : (Fin k → ℝ≥0) × (Fin k → EventMark) → Fin k → ℝ≥0 × EventMark :=
    fun p i ↦ (p.1 i, p.2 i)
  have hzip_m : Measurable zipPre :=
    Measurable.of_eval fun i ↦ ((measurable_pi_apply i).comp measurable_fst).prodMk
      ((measurable_pi_apply i).comp measurable_snd)
  have hind : IndepFun (epochPrefix k) (shiftSample k) P :=
    (show zipPre ∘ splitPre = epochPrefix k by ext ω i <;> rfl) ▸
      hind_split.comp hzip_m measurable_id
  rw [epochFiltration_def, Indep_iff]; rintro _ _ ⟨E, hE, rfl⟩ ⟨C, hC, rfl⟩
  exact indepFun_iff_measure_inter_preimage_eq_mul.mp hind E C hE hC

/-- For any `epochFiltration`-stopping time $\tau$, the stopped shift
$\omega \mapsto \theta_{\tau(\omega)}(\omega)$ is measurable. -/
lemma measurable_stoppedShiftSample {τ : SystemSample → WithTop ℕ}
    (hτ : IsStoppingTime epochFiltration τ) :
    Measurable (fun ω ↦ shiftSample ((τ ω).untopD 0) ω) :=
  measurable_eval_nat measurable_shiftSample (measurable_untopD_stoppingTime hτ)
/-- **Strong Epoch-Shift Theorem** (set-factorization form): at any `epochFiltration`-stopping
time $\tau$, on $\{\tau < \infty\}$ the shifted future $\theta_{\tau(\omega)}(\omega)$ has law
`systemMeasure` independently of $\mathcal{F}_\tau$. -/
theorem measure_inter_preimage_stoppedShiftSample (hlam : 0 < lam) (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂)
    {τ : SystemSample → WithTop ℕ} (hτ : IsStoppingTime epochFiltration τ)
    {A : Set SystemSample} (hA : MeasurableSet[hτ.measurableSpace] A)
    {B : Set SystemSample} (hB : MeasurableSet B) :
    systemMeasure lam μ₁ μ₂
        (A ∩ {ω | τ ω ≠ ⊤} ∩ (fun ω ↦ shiftSample ((τ ω).untopD 0) ω) ⁻¹' B) =
      systemMeasure lam μ₁ μ₂ (A ∩ {ω | τ ω ≠ ⊤}) * systemMeasure lam μ₁ μ₂ B := by
  let P := systemMeasure lam μ₁ μ₂
  let Ak : ℕ → Set SystemSample := fun k ↦ A ∩ {ω | τ ω = WithTop.some k}
  have hAk_f : ∀ k, MeasurableSet[epochFiltration k] (Ak k) := fun k ↦
    (hτ.measurableSet_inter_eq_iff A k).mp (hA.inter (hτ.measurableSet_eq_of_countable' k))
  have hAk_m : ∀ k, MeasurableSet (Ak k) := fun k ↦ epochFiltration.le k _ (hAk_f k)
  have hdisj : Pairwise fun i j : ℕ ↦ Disjoint (Ak i) (Ak j) :=
    fun _ _ hij ↦ Set.disjoint_left.mpr fun _ hi hj ↦
      hij (WithTop.coe_inj.mp (hi.2.symm.trans hj.2))
  have hdisjB : Pairwise fun i j : ℕ ↦
      Disjoint (Ak i ∩ shiftSample i ⁻¹' B) (Ak j ∩ shiftSample j ⁻¹' B) :=
    fun i j hij ↦ (hdisj hij).mono inter_subset_left inter_subset_left
  have hu1 : A ∩ {ω | τ ω ≠ ⊤} = ⋃ k : ℕ, Ak k := by
    ext ω; simp only [Ak, mem_inter_iff, mem_ofPred_eq, mem_iUnion]
    exact ⟨fun ⟨hAω, hne⟩ ↦ let ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp hne; ⟨k, hAω, hk.symm⟩,
      fun ⟨k, hAω, hk⟩ ↦ ⟨hAω, hk ▸ WithTop.coe_ne_top⟩⟩
  have hu2 : A ∩ {ω | τ ω ≠ ⊤} ∩ (fun ω ↦ shiftSample ((τ ω).untopD 0) ω) ⁻¹' B =
      ⋃ k : ℕ, (Ak k ∩ shiftSample k ⁻¹' B) := by
    ext ω; simp only [Ak, mem_inter_iff, mem_ofPred_eq, Set.mem_preimage, mem_iUnion]
    exact ⟨fun ⟨⟨hAω, hne⟩, hBω⟩ ↦
        let ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp hne
        ⟨k, ⟨hAω, hk.symm⟩, by rw [← hk, WithTop.untopD_coe] at hBω; exact hBω⟩,
      fun ⟨k, ⟨hAω, hk⟩, hBω⟩ ↦
        ⟨⟨hAω, hk ▸ WithTop.coe_ne_top⟩, by rw [hk, WithTop.untopD_coe]; exact hBω⟩⟩
  change P _ = P _ * P B
  rw [hu2, hu1, measure_iUnion hdisjB fun k ↦ (hAk_m k).inter (measurable_shiftSample k hB),
    measure_iUnion hdisj hAk_m, ← ENNReal.tsum_mul_right]
  refine tsum_congr fun k ↦ ?_
  have hind := (Indep_iff _ _ P).mp (indep_epochFiltration_shiftSample hlam hμ₁ hμ₂ k)
    (Ak k) (shiftSample k ⁻¹' B) (hAk_f k) ⟨B, hB, rfl⟩
  have hmp : P.map (shiftSample k) = P := (measurePreserving_shiftSample hlam hμ₁ hμ₂ k).map_eq
  rw [hind, ← Measure.map_apply (measurable_shiftSample k) hB, hmp]
private lemma measure_inter_ne_top_eq {P : Measure SystemSample} {τ : SystemSample → WithTop ℕ}
    (hfin : ∀ᵐ ω ∂P, τ ω ≠ ⊤) (E : Set SystemSample) : P (E ∩ {ω | τ ω ≠ ⊤}) = P E :=
  measure_congr (hfin.mono fun _ hω ↦ ⟨And.left, fun hE ↦ ⟨hE, hω⟩⟩)
/-- At an almost surely finite `epochFiltration`-stopping time $\tau$, the stopped shift preserves
`systemMeasure lam μ₁ μ₂`. -/
theorem measurePreserving_stoppedShiftSample (hlam : 0 < lam) (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂)
    {τ : SystemSample → WithTop ℕ} (hτ : IsStoppingTime epochFiltration τ)
    (hfin : ∀ᵐ ω ∂(systemMeasure lam μ₁ μ₂), τ ω ≠ ⊤) :
    MeasurePreserving (fun ω ↦ shiftSample ((τ ω).untopD 0) ω)
      (systemMeasure lam μ₁ μ₂) (systemMeasure lam μ₁ μ₂) := by
  let P := systemMeasure lam μ₁ μ₂
  have hm := measurable_stoppedShiftSample hτ
  refine ⟨hm, Measure.ext fun B hB ↦ ?_⟩
  change (P.map _) B = P B
  rw [Measure.map_apply hm hB, show P ((fun ω ↦ shiftSample ((τ ω).untopD 0) ω) ⁻¹' B) =
      P (univ ∩ {ω | τ ω ≠ ⊤} ∩ (fun ω ↦ shiftSample ((τ ω).untopD 0) ω) ⁻¹' B) by
      rw [Set.univ_inter, Set.inter_comm, measure_inter_ne_top_eq hfin],
    measure_inter_preimage_stoppedShiftSample hlam hμ₁ hμ₂ hτ MeasurableSet.univ hB,
    measure_inter_ne_top_eq hfin, measure_univ, one_mul]
/-- At an almost surely finite `epochFiltration`-stopping time $\tau$, the stopped shift is
independent of the stopped $\sigma$-algebra $\mathcal{F}_\tau$. -/
theorem indep_stoppedShiftSample (hlam : 0 < lam) (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂)
    {τ : SystemSample → WithTop ℕ} (hτ : IsStoppingTime epochFiltration τ)
    (hfin : ∀ᵐ ω ∂(systemMeasure lam μ₁ μ₂), τ ω ≠ ⊤) :
    Indep hτ.measurableSpace
      (MeasurableSpace.comap (fun ω ↦ shiftSample ((τ ω).untopD 0) ω) inferInstance)
      (systemMeasure lam μ₁ μ₂) := by
  let P := systemMeasure lam μ₁ μ₂
  rw [Indep_iff]; rintro A _ hA ⟨B, hB, rfl⟩
  have hmp : P.map (fun ω ↦ shiftSample ((τ ω).untopD 0) ω) = P :=
    (measurePreserving_stoppedShiftSample hlam hμ₁ hμ₂ hτ hfin).map_eq
  change P _ = P A * P _
  rw [show P (A ∩ (fun ω ↦ shiftSample ((τ ω).untopD 0) ω) ⁻¹' B) =
      P (A ∩ {ω | τ ω ≠ ⊤} ∩ (fun ω ↦ shiftSample ((τ ω).untopD 0) ω) ⁻¹' B) by
      rw [Set.inter_right_comm, measure_inter_ne_top_eq hfin],
    measure_inter_preimage_stoppedShiftSample hlam hμ₁ hμ₂ hτ hA hB,
    measure_inter_ne_top_eq hfin, ← Measure.map_apply (measurable_stoppedShiftSample hτ) hB, hmp]
/-- **Strong Epoch-Shift Conditional Expectation Identity**: for $\mathcal{F}_\tau$-measurable $Z$
and integrable $F(Z, \theta_\tau)$, conditioning on $\mathcal{F}_\tau$ freezes $Z$ and integrates
out the independent shifted sample against `systemMeasure`. -/
theorem condExp_stoppedShiftSample_ae_eq_integral {α : Type*} [MeasurableSpace α]
    (hlam : 0 < lam) (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂)
    {τ : SystemSample → WithTop ℕ} (hτ : IsStoppingTime epochFiltration τ)
    (hfin : ∀ᵐ ω ∂(systemMeasure lam μ₁ μ₂), τ ω ≠ ⊤)
    {Z : SystemSample → α} (hZ : Measurable[hτ.measurableSpace] Z)
    {F : α × SystemSample → ℝ} (hF : StronglyMeasurable F)
    (hint : Integrable (fun ω ↦ F (Z ω, shiftSample ((τ ω).untopD 0) ω))
      (systemMeasure lam μ₁ μ₂)) :
    (systemMeasure lam μ₁ μ₂)[fun ω ↦ F (Z ω, shiftSample ((τ ω).untopD 0) ω) |
      hτ.measurableSpace] =ᵐ[systemMeasure lam μ₁ μ₂]
        fun ω ↦ ∫ ω', F (Z ω, ω') ∂(systemMeasure lam μ₁ μ₂) := by
  have hce := TauCeti.Probability.condExp_comp_prodMk_ae_eq_integral_of_indep
    hτ.measurableSpace_le hZ (measurable_stoppedShiftSample hτ)
    (indep_stoppedShiftSample hlam hμ₁ hμ₂ hτ hfin).symm hF hint
  rwa [(measurePreserving_stoppedShiftSample hlam hμ₁ hμ₂ hτ hfin).map_eq] at hce
/-- Bounded-observable specialization of `condExp_stoppedShiftSample_ae_eq_integral`. -/
theorem condExp_stoppedShiftSample_ae_eq_integral_of_bound {α : Type*} [MeasurableSpace α]
    (hlam : 0 < lam) (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂)
    {τ : SystemSample → WithTop ℕ} (hτ : IsStoppingTime epochFiltration τ)
    (hfin : ∀ᵐ ω ∂(systemMeasure lam μ₁ μ₂), τ ω ≠ ⊤)
    {Z : SystemSample → α} (hZ : Measurable[hτ.measurableSpace] Z)
    {F : α × SystemSample → ℝ} (hF : StronglyMeasurable F) {C : ℝ} (hbdd : ∀ x, |F x| ≤ C) :
    (systemMeasure lam μ₁ μ₂)[fun ω ↦ F (Z ω, shiftSample ((τ ω).untopD 0) ω) |
      hτ.measurableSpace] =ᵐ[systemMeasure lam μ₁ μ₂]
        fun ω ↦ ∫ ω', F (Z ω, ω') ∂(systemMeasure lam μ₁ μ₂) := by
  refine condExp_stoppedShiftSample_ae_eq_integral hlam hμ₁ hμ₂ hτ hfin hZ hF ?_
  have hm := (hZ.mono hτ.measurableSpace_le le_rfl).prodMk (measurable_stoppedShiftSample hτ)
  refine Integrable.of_bound (hF.comp_measurable hm).aestronglyMeasurable C
    (Filter.Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hbdd _)

end EpochShift

/-! ### 4. Deterministic-time continuous renewal restart -/

/-- Count and prefix of uniformization marks observed through deterministic time $t \ge 0$. -/
noncomputable def markedCount (t : ℝ≥0) (ω : SystemSample) : Σ k : ℕ, Fin k → EventMark :=
  ⟨epochCount t ω, fun i ↦ epochMark i.1 ω⟩
lemma markedCount_def (t : ℝ≥0) (ω : SystemSample) :
    markedCount t ω = ⟨epochCount t ω, fun i ↦ epochMark i.1 ω⟩ := by rfl
@[simp, grind =] lemma markedCount_fst (t : ℝ≥0) (ω : SystemSample) :
    (markedCount t ω).1 = epochCount t ω := by rfl
private lemma markedCount_eq_set (t : ℝ≥0) (k : ℕ) (w : Fin k → EventMark) :
    {ω | markedCount t ω = ⟨k, w⟩} =
      {ω | epochCount t ω = k} ∩ {ω | (fun i : Fin k ↦ epochMark i.1 ω) = w} := by
  ext ω; simp only [markedCount_def, mem_ofPred_eq, mem_inter_iff, Sigma.mk.inj_iff]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, by subst h1; exact eq_of_heq h2⟩,
    fun ⟨h1, h2⟩ ↦ ⟨h1, by subst h1; subst h2; exact HEq.rfl⟩⟩
private lemma measurableSet_markedCount_eq (t : ℝ≥0) (nw : Σ m : ℕ, Fin m → EventMark) :
    MeasurableSet {ω | markedCount t ω = nw} := by
  rcases nw with ⟨k, w⟩; rw [markedCount_eq_set]
  exact (measurable_epochCount t (measurableSet_singleton k)).inter
    ((Measurable.of_eval fun i : Fin k ↦ measurable_epochMark i.1) (measurableSet_singleton w))
lemma measurable_markedCount (t : ℝ≥0) : Measurable (markedCount t) := fun E _ ↦ by
  rw [show markedCount t ⁻¹' E = ⋃ nw ∈ E, {ω | markedCount t ω = nw} by ext ω; simp]
  exact MeasurableSet.iUnion fun nw ↦ MeasurableSet.iUnion fun _ ↦ measurableSet_markedCount_eq t nw

/-- Natural continuous-time filtration
$\mathcal{H}_s = \bigvee_{r \le s} \sigma(N(r), (M_i)_{i < N(r)})$ of the marked Poisson
uniformization process. -/
noncomputable def continuousFiltration :
    Filtration ℝ≥0 (inferInstance : MeasurableSpace SystemSample) where
  seq s := ⨆ (r : ℝ≥0) (_ : r ≤ s), MeasurableSpace.comap (markedCount r) inferInstance
  mono' _ _ hst := biSup_mono fun _ (hrs : _ ≤ _) ↦ hrs.trans hst
  le' _ := iSup₂_le fun r _ ↦ (measurable_markedCount r).comap_le
lemma continuousFiltration_def (s : ℝ≥0) : continuousFiltration s =
    ⨆ (r : ℝ≥0) (_ : r ≤ s), MeasurableSpace.comap (markedCount r) inferInstance := by rfl
lemma measurable_markedCount_continuousFiltration {r s : ℝ≥0} (hrs : r ≤ s) :
    Measurable[continuousFiltration s] (markedCount r) := by
  rw [continuousFiltration_def]
  exact (Measurable.of_comap_le le_rfl).mono (le_iSup₂ (f := fun (u : ℝ≥0) (_ : u ≤ s) ↦
    MeasurableSpace.comap (markedCount u) inferInstance) r hrs) le_rfl
lemma measurable_epochCount_continuousFiltration {r s : ℝ≥0} (hrs : r ≤ s) :
    Measurable[continuousFiltration s] (epochCount r) := by
  have hfst : Measurable (Sigma.fst : (Σ k : ℕ, Fin k → EventMark) → ℕ) :=
    fun E hE ↦ MeasurableSpace.measurableSet_iInf.mpr fun k ↦
      (measurable_const : Measurable fun _ : Fin k → EventMark ↦ k) hE
  rw [show epochCount r = Sigma.fst ∘ markedCount r from funext fun ω ↦ (markedCount_fst r ω).symm]
  exact hfst.comp (measurable_markedCount_continuousFiltration hrs)

/-- Continuous-time renewal restart $\vartheta_s(\omega)$ at deterministic time $s \ge 0$, pairing
the restarted inter-epoch gaps `renewalRestart epochDelta s` with the unused marks
$(M_{N(s)+n})_{n \ge 0}$. -/
noncomputable def restartSample (s : ℝ≥0) (ω : SystemSample) : SystemSample :=
  (fun n ↦ TauCeti.Probability.renewalRestart epochDelta s n ω,
   fun n ↦ epochMark (epochCount s ω + n) ω)
lemma restartSample_def (s : ℝ≥0) (ω : SystemSample) : restartSample s ω =
    (fun n ↦ TauCeti.Probability.renewalRestart epochDelta s n ω,
     fun n ↦ epochMark (epochCount s ω + n) ω) := by rfl
@[simp, grind =] lemma restartSample_fst (s : ℝ≥0) (n : ℕ) (ω : SystemSample) :
    (restartSample s ω).1 n = TauCeti.Probability.renewalRestart epochDelta s n ω := by rfl
@[simp, grind =] lemma restartSample_snd (s : ℝ≥0) (n : ℕ) (ω : SystemSample) :
    (restartSample s ω).2 n = ω.2 (epochCount s ω + n) := by rfl
@[grind =] lemma epochDelta_restartSample (s : ℝ≥0) (n : ℕ) (ω : SystemSample) :
    epochDelta n (restartSample s ω) =
      TauCeti.Probability.renewalRestart epochDelta s n ω := by rfl
@[grind =] lemma epochMark_restartSample (s : ℝ≥0) (n : ℕ) (ω : SystemSample) :
    epochMark n (restartSample s ω) = epochMark (epochCount s ω + n) ω := by rfl
lemma tendsto_epochTime_restartSample {ω : SystemSample}
    (hω : Tendsto (fun n ↦ epochTime n ω) atTop atTop) (s : ℝ≥0) :
    Tendsto (fun n ↦ epochTime n (restartSample s ω)) atTop atTop := by
  rw [show (fun n ↦ epochTime n (restartSample s ω)) =
      fun n ↦ TauCeti.Probability.arrival (TauCeti.Probability.renewalRestart epochDelta s) n ω by
    ext n; simp only [epochTime_eq_sum, TauCeti.Probability.arrival_def, epochDelta_restartSample]]
  exact TauCeti.Probability.tendsto_arrival_renewalRestart hω s
lemma epochCount_restartSample {ω : SystemSample}
    (hω : Tendsto (fun n ↦ epochTime n ω) atTop atTop) (s u : ℝ≥0) :
    epochCount u (restartSample s ω) = epochCount (s + u) ω - epochCount s ω := by
  rw [epochCount_apply, epochCount_apply, epochCount_apply,
    ← TauCeti.Probability.renewalCountNat_comp (T := epochDelta) (restartSample s) u ω,
    show (fun n ω' ↦ epochDelta n (restartSample s ω')) =
      TauCeti.Probability.renewalRestart epochDelta s from
        funext fun n ↦ funext (epochDelta_restartSample s n)]
  exact TauCeti.Probability.renewalCountNat_renewalRestart hω s u
lemma measurable_restartSample (s : ℝ≥0) : Measurable (restartSample s) :=
  (Measurable.of_eval fun n ↦
    TauCeti.Probability.measurable_renewalRestart measurable_epochDelta s n).prodMk
    (Measurable.of_eval fun n ↦
      measurable_eval_nat (fun k ↦ measurable_epochMark (k + n)) (measurable_epochCount s))

section ContinuousRestart
variable {lam μ₁ μ₂ : ℝ}

@[instance_reducible]
private def continuousSliceSpace (s : ℝ≥0) : MeasurableSpace SystemSample where
  MeasurableSet' E := ∀ nw : Σ n : ℕ, Fin n → EventMark, ∃ G : Set (Iic s → ℕ),
    MeasurableSet G ∧ E ∩ {ω | markedCount s ω = nw} =
      (fun ω (u : Iic s) ↦ epochCount u.1 ω) ⁻¹' G ∩ {ω | markedCount s ω = nw}
  measurableSet_empty _ := ⟨∅, MeasurableSet.empty, by simp⟩
  measurableSet_compl E hE nw := by
    obtain ⟨G, hG, heq⟩ := hE nw
    refine ⟨Gᶜ, hG.compl, Set.ext fun ω ↦ ?_⟩
    have hω := congrArg (ω ∈ ·) heq
    simp only [eq_iff_iff, mem_inter_iff, mem_compl_iff, Set.mem_preimage] at hω ⊢; tauto
  measurableSet_iUnion E hE nw := by
    choose G hG heq using fun k ↦ hE k nw
    refine ⟨⋃ k, G k, MeasurableSet.iUnion hG, ?_⟩
    simp_rw [iUnion_inter, heq, preimage_iUnion, iUnion_inter]
private lemma continuousFiltration_le_sliceSpace (s : ℝ≥0) :
    continuousFiltration s ≤ continuousSliceSpace s := by
  rw [continuousFiltration_def]; refine iSup₂_le fun r hrs ↦ ?_; rintro E ⟨D, hD, rfl⟩ ⟨n, w⟩
  let stepNW : ℕ → Σ k : ℕ, Fin k → EventMark := fun m ↦
    if hm : m ≤ n then ⟨m, fun i ↦ w ⟨i.1, lt_of_lt_of_le i.2 hm⟩⟩ else ⟨0, Fin.elim0⟩
  let rIdx : Iic s := ⟨r, mem_Iic.mpr hrs⟩
  let evalNW : (Iic s → ℕ) → Σ k : ℕ, Fin k → EventMark := stepNW ∘ fun g : Iic s → ℕ ↦ g rIdx
  refine ⟨evalNW ⁻¹' D, ((measurable_of_countable stepNW).comp (measurable_pi_apply rIdx)) hD, ?_⟩
  ext ω; simp only [mem_inter_iff, Set.mem_preimage, mem_ofPred_eq]
  refine and_congr_left fun hnw ↦ ?_
  have hm : epochCount r ω ≤ n := (monotone_epochCount ω hrs).trans_eq (congrArg Sigma.fst hnw)
  rw [show markedCount r ω = evalNW (fun u : Iic s ↦ epochCount u.1 ω) by
    dsimp only [evalNW, Function.comp_def, stepNW, rIdx]; split_ifs
    rw [markedCount_def] at hnw ⊢; cases hnw; rfl]

private lemma map_restartSample_restrict (hlam : 0 < lam) (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂)
    (s : ℝ≥0) {A : Set SystemSample} (hA : MeasurableSet[continuousFiltration s] A) :
    ((systemMeasure lam μ₁ μ₂).restrict A).map (restartSample s) =
      systemMeasure lam μ₁ μ₂ A • systemMeasure lam μ₁ μ₂ := by
  have := isProb_nnrealExp_totalRate hlam hμ₁ hμ₂
  let P := systemMeasure lam μ₁ μ₂
  let PΔ := Measure.infinitePi fun _ : ℕ ↦
    TauCeti.Probability.nnrealExpMeasure (totalRate lam μ₁ μ₂).toNNReal
  let PM := Measure.infinitePi fun _ : ℕ ↦ eventMarkMeasure lam μ₁ μ₂
  let T₁ : ℕ → (ℕ → ℝ≥0) → ℝ≥0 := fun m x ↦ x m
  have hT₁ : ∀ m, Measurable (T₁ m) := measurable_pi_apply
  have hindep₁ : iIndepFun T₁ PΔ := TauCeti.Probability.iIndepFun_eval_infinitePi _
  have hlaw₁ := hasLaw_eval_nnrealExpMeasure hlam hμ₁ hμ₂
  let RΔ : (ℕ → ℝ≥0) → ℕ → ℝ≥0 := fun x m ↦ TauCeti.Probability.renewalRestart T₁ s m x
  have hRΔ_m : Measurable RΔ :=
    Measurable.of_eval fun m ↦ TauCeti.Probability.measurable_renewalRestart hT₁ s m
  have hRΔ_map : PΔ.map RΔ = PΔ := by
    have hid := TauCeti.Probability.identDistrib_renewalRestart_of_expMeasure hT₁ hindep₁ hlaw₁ s
    simpa only [RΔ, show (fun ω n ↦ T₁ n ω) = id from rfl, Measure.map_id] using hid.map_eq
  let Hs₁ : (ℕ → ℝ≥0) → Iic s → ℕ := fun x u ↦ TauCeti.Probability.renewalCountNat T₁ u.1 x
  have hind_RH : IndepFun RΔ Hs₁ PΔ := by
    let joinR : ℝ × (ℕ → ℝ≥0) → ℕ → ℝ≥0 | p, 0 => p.1.toNNReal | p, m + 1 => p.2 m
    have hjoin_m : Measurable joinR :=
      Measurable.of_eval fun m ↦ by cases m <;> dsimp only [joinR] <;> fun_prop
    have hi := (TauCeti.Probability.indepFun_renewalExcess_renewalUnusedTail_history_of_expMeasure
      hT₁ hindep₁ hlaw₁ s).comp hjoin_m measurable_id
    have heq : (joinR ∘ fun x ↦ ((TauCeti.Probability.renewalExcess T₁ s x : ℝ),
        TauCeti.Probability.renewalUnusedTail T₁ s x)) = RΔ := by
      ext x m; cases m with
      | zero => simp [joinR, RΔ, TauCeti.Probability.renewalRestart_zero]
      | succ m => simp [joinR, RΔ, TauCeti.Probability.renewalRestart_succ,
          TauCeti.Probability.renewalUnusedTail_apply, Nat.add_right_comm]
    simpa only [heq, Function.id_comp] using hi
  refine Measure.ext_prod fun {C₁} {C₂} hC₁ hC₂ ↦ ?_
  rw [Measure.map_apply (measurable_restartSample s) (hC₁.prod hC₂),
    Measure.restrict_apply (measurable_restartSample s (hC₁.prod hC₂)), smul_apply, smul_eq_mul]
  let Sl : (Σ n : ℕ, Fin n → EventMark) → Set SystemSample := fun nw ↦ {ω | markedCount s ω = nw}
  have hSl_m : ∀ nw, MeasurableSet (Sl nw) := measurableSet_markedCount_eq s
  have hdisj : Pairwise fun a b ↦ Disjoint (A ∩ Sl a) (A ∩ Sl b) :=
    fun _ _ hab ↦ Set.disjoint_left.mpr fun _ ha hb ↦ hab (ha.2.symm.trans hb.2)
  have hdisjR : Pairwise fun a b ↦ Disjoint ((A ∩ Sl a) ∩ restartSample s ⁻¹' (C₁ ×ˢ C₂))
      ((A ∩ Sl b) ∩ restartSample s ⁻¹' (C₁ ×ˢ C₂)) :=
    fun a b hab ↦ (hdisj hab).mono inter_subset_left inter_subset_left
  have hmA : MeasurableSet A := continuousFiltration.le s _ hA
  have hPA : P A = ∑' nw, P (A ∩ Sl nw) := by
    conv_lhs => rw [show A = ⋃ nw, A ∩ Sl nw by ext ω; simp [Sl]]
    exact measure_iUnion hdisj fun nw ↦ hmA.inter (hSl_m nw)
  change P _ = P A * P (C₁ ×ˢ C₂)
  rw [show restartSample s ⁻¹' (C₁ ×ˢ C₂) ∩ A =
      ⋃ nw, (A ∩ Sl nw) ∩ restartSample s ⁻¹' (C₁ ×ˢ C₂) by
        ext ω; simp only [Sl, mem_inter_iff, mem_iUnion, mem_ofPred_eq]; tauto,
    measure_iUnion hdisjR fun nw ↦
      (hmA.inter (hSl_m nw)).inter (measurable_restartSample s (hC₁.prod hC₂)),
    hPA, ← ENNReal.tsum_mul_right]
  refine tsum_congr fun ⟨n, w⟩ ↦ ?_
  obtain ⟨G, hG, hG_eq⟩ := continuousFiltration_le_sliceSpace s A hA ⟨n, w⟩
  let G' : Set (Iic s → ℕ) := G ∩ (fun g : Iic s → ℕ ↦ g ⟨s, le_rfl⟩) ⁻¹' {n}
  have hG' : MeasurableSet G' := hG.inter (measurable_pi_apply _ (measurableSet_singleton n))
  have hSl_prod : A ∩ Sl ⟨n, w⟩ = (Hs₁ ⁻¹' G') ×ˢ
      ((fun y : ℕ → EventMark ↦ fun i : Fin n ↦ y i.1) ⁻¹' {w}) := by
    have hG_eq' : A ∩ Sl ⟨n, w⟩ = (fun ω (u : Iic s) ↦ epochCount u.1 ω) ⁻¹' G ∩ Sl ⟨n, w⟩ :=
      hG_eq
    rw [hG_eq']; dsimp only [Sl]; rw [markedCount_eq_set]; ext ⟨x, y⟩
    have hcnt : ∀ u : ℝ≥0, epochCount u (x, y) = TauCeti.Probability.renewalCountNat T₁ u x :=
      fun u ↦ TauCeti.Probability.renewalCountNat_comp (T := T₁) Prod.fst u (x, y)
    simp only [G', Hs₁, mem_inter_iff, Set.mem_preimage, mem_singleton_iff, mem_ofPred_eq,
      mem_prod, epochMark_apply]; simp_rw [hcnt]; tauto
  have hSlR_prod : (A ∩ Sl ⟨n, w⟩) ∩ restartSample s ⁻¹' (C₁ ×ˢ C₂) =
      (Hs₁ ⁻¹' G' ∩ RΔ ⁻¹' C₁) ×ˢ (((fun y : ℕ → EventMark ↦ fun i : Fin n ↦ y i.1) ⁻¹' {w}) ∩
        ((fun y : ℕ → EventMark ↦ fun m ↦ y (n + m)) ⁻¹' C₂)) := by
    rw [hSl_prod]; ext ⟨x, y⟩
    have hrst : ∀ m, TauCeti.Probability.renewalRestart epochDelta s m (x, y) = RΔ x m :=
      fun m ↦ TauCeti.Probability.renewalRestart_comp (T := T₁) Prod.fst s m (x, y)
    have hcnt_s : epochCount s (x, y) = Hs₁ x ⟨s, le_rfl⟩ :=
      TauCeti.Probability.renewalCountNat_comp (T := T₁) Prod.fst s (x, y)
    simp only [mem_inter_iff, mem_prod, Set.mem_preimage, mem_singleton_iff, restartSample_def,
      epochMark_apply]; simp_rw [hrst, hcnt_s]
    refine ⟨fun ⟨⟨⟨hG1, hns⟩, hw⟩, hC1, hC2⟩ ↦ ⟨⟨⟨hG1, hns⟩, hC1⟩, hw, ?_⟩,
      fun ⟨⟨⟨hG1, hns⟩, hC1⟩, hw, hC2⟩ ↦ ⟨⟨⟨hG1, hns⟩, hw⟩, hC1, ?_⟩⟩
    · have hns' : Hs₁ x ⟨s, le_rfl⟩ = n := hns; rw [← hns']; exact hC2
    · have hns' : Hs₁ x ⟨s, le_rfl⟩ = n := hns; rw [hns']; exact hC2
  have h1 : PΔ (Hs₁ ⁻¹' G' ∩ RΔ ⁻¹' C₁) = PΔ (Hs₁ ⁻¹' G') * PΔ C₁ := by
    rw [Set.inter_comm, indepFun_iff_measure_inter_preimage_eq_mul.mp hind_RH C₁ G' hC₁ hG',
      ← Measure.map_apply hRΔ_m hC₁, hRΔ_map, mul_comm]
  have hpairM := TauCeti.Probability.infinitePi_map_pair_comp (e := (Fin.val : Fin n → ℕ))
    (fun _ : ℕ ↦ eventMarkMeasure lam μ₁ μ₂) (fun _ _ h ↦ Nat.add_left_cancel h)
    (disjoint_range_fin_add n)
  have hpreM_m : Measurable (fun y : ℕ → EventMark ↦ fun i : Fin n ↦ y i.1) :=
    Measurable.of_eval fun i ↦ measurable_pi_apply i.1
  have hmM : Measurable (fun y : ℕ → EventMark ↦ (fun i : Fin n ↦ y i.1, fun m ↦ y (n + m))) :=
    hpreM_m.prodMk (Measurable.of_eval fun m ↦ measurable_pi_apply (n + m))
  have h2 : PM (((fun y : ℕ → EventMark ↦ fun i : Fin n ↦ y i.1) ⁻¹' {w}) ∩
      ((fun y : ℕ → EventMark ↦ fun m ↦ y (n + m)) ⁻¹' C₂)) =
      PM ((fun y : ℕ → EventMark ↦ fun i : Fin n ↦ y i.1) ⁻¹' {w}) * PM C₂ := by
    simpa only [Measure.map_apply hmM ((measurableSet_singleton w).prod hC₂), Measure.prod_prod,
      Measure.map_apply hpreM_m (measurableSet_singleton w), Set.mk_preimage_prod] using
        congrArg (fun μ ↦ μ (({w} : Set (Fin n → EventMark)) ×ˢ C₂)) hpairM
  have hP : P = PΔ.prod PM := systemMeasure_of_pos hlam hμ₁ hμ₂
  rw [hP, hSlR_prod, hSl_prod, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod, h1, h2]
  ac_rfl

/-- At any deterministic time $s \ge 0$, `restartSample s` preserves `systemMeasure lam μ₁ μ₂`. -/
theorem measurePreserving_restartSample (hlam : 0 < lam) (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) (s : ℝ≥0) :
    MeasurePreserving (restartSample s) (systemMeasure lam μ₁ μ₂) (systemMeasure lam μ₁ μ₂) := by
  refine ⟨measurable_restartSample s, ?_⟩
  simpa only [Measure.restrict_univ, measure_univ, one_smul] using
    map_restartSample_restrict hlam hμ₁ hμ₂ s (A := univ) MeasurableSet.univ
/-- Set-factorization form of continuous renewal restart: `restartSample s` is independent of
every event in `continuousFiltration s`. -/
theorem measure_inter_preimage_restartSample (hlam : 0 < lam) (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂)
    (s : ℝ≥0) {A : Set SystemSample} (hA : MeasurableSet[continuousFiltration s] A)
    {B : Set SystemSample} (hB : MeasurableSet B) :
    systemMeasure lam μ₁ μ₂ (A ∩ restartSample s ⁻¹' B) =
      systemMeasure lam μ₁ μ₂ A * systemMeasure lam μ₁ μ₂ B := by
  simpa only [Measure.map_apply (measurable_restartSample s) hB,
    Measure.restrict_apply (measurable_restartSample s hB), Set.inter_comm, smul_apply,
    smul_eq_mul] using congrArg (fun μ ↦ μ B) (map_restartSample_restrict hlam hμ₁ hμ₂ s hA)
/-- At any deterministic time $s \ge 0$, the restarted sample `restartSample s` is independent of
the pre-$s$ marked history `continuousFiltration s`. -/
theorem indep_continuousFiltration_restartSample (hlam : 0 < lam) (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂)
    (s : ℝ≥0) : Indep (continuousFiltration s)
      (MeasurableSpace.comap (restartSample s) inferInstance) (systemMeasure lam μ₁ μ₂) := by
  let P := systemMeasure lam μ₁ μ₂
  rw [Indep_iff]; rintro A _ hA ⟨B, hB, rfl⟩
  have hmp : P.map (restartSample s) = P := (measurePreserving_restartSample hlam hμ₁ hμ₂ s).map_eq
  change P _ = P A * P _
  rw [measure_inter_preimage_restartSample hlam hμ₁ hμ₂ s hA hB,
    ← Measure.map_apply (measurable_restartSample s) hB, hmp]
/-- Conditional expectation identity for continuous-time renewal restart given
`continuousFiltration s`. -/
theorem condExp_restartSample_ae_eq_integral {α : Type*} [MeasurableSpace α]
    (hlam : 0 < lam) (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) (s : ℝ≥0)
    {Z : SystemSample → α} (hZ : Measurable[continuousFiltration s] Z)
    {F : α × SystemSample → ℝ} (hF : StronglyMeasurable F)
    (hint : Integrable (fun ω ↦ F (Z ω, restartSample s ω)) (systemMeasure lam μ₁ μ₂)) :
    (systemMeasure lam μ₁ μ₂)[fun ω ↦ F (Z ω, restartSample s ω) | continuousFiltration s]
      =ᵐ[systemMeasure lam μ₁ μ₂] fun ω ↦ ∫ ω', F (Z ω, ω') ∂(systemMeasure lam μ₁ μ₂) := by
  have hce := TauCeti.Probability.condExp_comp_prodMk_ae_eq_integral_of_indep
    (continuousFiltration.le s) hZ (measurable_restartSample s)
    (indep_continuousFiltration_restartSample hlam hμ₁ hμ₂ s).symm hF hint
  rwa [(measurePreserving_restartSample hlam hμ₁ hμ₂ s).map_eq] at hce

end ContinuousRestart

/-! ### 5. Compensated arrival martingales and stopped arrival count moments -/

/-- Cumulative customer arrivals $A_n(\omega)$ among the first $n$ uniformization epochs. -/
def epochArrivals (n : ℕ) (ω : SystemSample) : ℕ :=
  ∑ m ∈ Finset.range n, if epochMark m ω = EventMark.arrival then 1 else 0
lemma epochArrivals_def (n : ℕ) (ω : SystemSample) : epochArrivals n ω =
    ∑ m ∈ Finset.range n, if epochMark m ω = EventMark.arrival then 1 else 0 := by rfl
@[simp, grind =] lemma epochArrivals_zero (ω : SystemSample) : epochArrivals 0 ω = 0 := by
  simp [epochArrivals_def]
@[simp, grind =] lemma epochArrivals_succ (n : ℕ) (ω : SystemSample) : epochArrivals (n + 1) ω =
    epochArrivals n ω + if epochMark n ω = EventMark.arrival then 1 else 0 := by
  rw [epochArrivals_def, epochArrivals_def, Finset.sum_range_succ]
lemma epochArrivals_add (k n : ℕ) (ω : SystemSample) :
    epochArrivals (k + n) ω = epochArrivals k ω + epochArrivals n (shiftSample k ω) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.add_succ, epochArrivals_succ, ih, epochArrivals_succ, epochMark_shiftSample,
      Nat.add_assoc]
lemma epochArrivals_le (n : ℕ) (ω : SystemSample) : epochArrivals n ω ≤ n := by
  induction n with
  | zero => simp
  | succ n _ => rw [epochArrivals_succ]; split_ifs <;> omega
lemma monotone_epochArrivals (ω : SystemSample) : Monotone (fun n ↦ epochArrivals n ω) :=
  monotone_nat_of_le_succ fun n ↦ by rw [epochArrivals_succ]; omega
lemma measurable_epochArrivals_epochFiltration (n : ℕ) :
    Measurable[epochFiltration n] (epochArrivals n) := by
  induction n with
  | zero =>
    rw [show epochArrivals 0 = fun _ ↦ 0 from funext epochArrivals_zero]; exact measurable_const
  | succ n ih =>
    rw [show epochArrivals (n + 1) = fun ω ↦ epochArrivals n ω +
      if epochMark n ω = EventMark.arrival then 1 else 0 from funext (epochArrivals_succ n)]
    exact (ih.mono (epochFiltration.mono (Nat.le_succ n)) le_rfl).add
      (Measurable.ite (measurable_epochMark_epochFiltration n
        (measurableSet_singleton EventMark.arrival)) measurable_const measurable_const)
lemma measurable_epochArrivals (n : ℕ) : Measurable (epochArrivals n) :=
  (measurable_epochArrivals_epochFiltration n).mono (epochFiltration.le n) le_rfl

section StoppedArrivalMoments
variable {lam μ₁ μ₂ : ℝ}

private lemma measurable_natCast_real {m : MeasurableSpace SystemSample} {f : SystemSample → ℕ}
    (hf : Measurable[m] f) : Measurable[m] (fun ω ↦ (f ω : ℝ)) :=
  (measurable_of_countable (Nat.cast : ℕ → ℝ)).comp hf
private lemma indepFun_of_epochFiltration_shift {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] (hlam : 0 < lam) (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) (n : ℕ)
    {X : SystemSample → α} (hX : Measurable[epochFiltration n] X)
    {g : SystemSample → β} (hg : Measurable g) :
    IndepFun X (fun ω ↦ g (shiftSample n ω)) (systemMeasure lam μ₁ μ₂) := by
  rw [indepFun_iff_measure_inter_preimage_eq_mul]; intro A B hA hB
  exact (Indep_iff _ _ _).mp (indep_epochFiltration_shiftSample hlam hμ₁ hμ₂ n)
    (X ⁻¹' A) ((fun ω ↦ g (shiftSample n ω)) ⁻¹' B) (hX hA) ⟨g ⁻¹' B, hg hB, rfl⟩
private lemma setIntegral_mul_shiftSample_eq_zero (hlam : 0 < lam) (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂)
    (n : ℕ) {s : Set SystemSample} (hs : MeasurableSet[epochFiltration n] s)
    {H : SystemSample → ℝ} (hH : Measurable[epochFiltration n] H)
    {g : SystemSample → ℝ} (hg : Measurable g) (hz : ∫ ω, g ω ∂(systemMeasure lam μ₁ μ₂) = 0) :
    ∫ ω in s, H ω * g (shiftSample n ω) ∂(systemMeasure lam μ₁ μ₂) = 0 := by
  have hmp := measurePreserving_shiftSample hlam hμ₁ hμ₂ n
  have hm_ind : Measurable[epochFiltration n] (s.indicator H) := hH.indicator hs
  have hind := indepFun_of_epochFiltration_shift hlam hμ₁ hμ₂ n hm_ind hg
  rw [← integral_indicator (epochFiltration.le n _ hs),
    show s.indicator (fun ω ↦ H ω * g (shiftSample n ω)) =
      fun ω ↦ s.indicator H ω * g (shiftSample n ω) by ext ω; by_cases hω : ω ∈ s <;> simp [hω],
    hind.integral_fun_mul_eq_mul_integral
      (hm_ind.mono (epochFiltration.le n) le_rfl).aestronglyMeasurable
      (hg.comp (measurable_shiftSample n)).aestronglyMeasurable,
    ← integral_map (measurable_shiftSample n).aemeasurable hg.aestronglyMeasurable,
    hmp.map_eq, hz, mul_zero]
private lemma setIntegral_shiftSample_eq_zero (hlam : 0 < lam) (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂)
    (n : ℕ) {s : Set SystemSample} (hs : MeasurableSet[epochFiltration n] s)
    {g : SystemSample → ℝ} (hg : Measurable g) (hz : ∫ ω, g ω ∂(systemMeasure lam μ₁ μ₂) = 0) :
    ∫ ω in s, g (shiftSample n ω) ∂(systemMeasure lam μ₁ μ₂) = 0 := by
  simpa only [one_mul] using setIntegral_mul_shiftSample_eq_zero hlam hμ₁ hμ₂ n hs
    (H := fun _ ↦ (1 : ℝ)) measurable_const hg hz

private def arrivalStepInd (ω : SystemSample) : ℝ :=
  if epochMark 0 ω = EventMark.arrival then 1 else 0
private lemma measurable_arrivalStepInd : Measurable arrivalStepInd :=
  Measurable.ite (measurable_epochMark 0 (measurableSet_singleton EventMark.arrival))
    measurable_const measurable_const
private lemma arrivalStepInd_sq (ω : SystemSample) : arrivalStepInd ω ^ 2 = arrivalStepInd ω := by
  dsimp only [arrivalStepInd]; split_ifs <;> ring
private lemma integrable_arrivalStepInd : Integrable arrivalStepInd (systemMeasure lam μ₁ μ₂) :=
  Integrable.of_bound measurable_arrivalStepInd.aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun ω ↦ by dsimp only [arrivalStepInd]; split_ifs <;> norm_num)
private lemma integral_arrivalStepInd (hlam : 0 < lam) (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) :
    ∫ ω, arrivalStepInd ω ∂(systemMeasure lam μ₁ μ₂) = lam / totalRate lam μ₁ μ₂ := by
  have hlaw := hasLaw_epochMark hlam hμ₁ hμ₂ 0
  have hm := measurable_epochMark 0 (measurableSet_singleton EventMark.arrival)
  rw [show arrivalStepInd = (epochMark 0 ⁻¹' {EventMark.arrival}).indicator fun _ ↦ (1 : ℝ) by
      ext ω; simp [arrivalStepInd, Set.indicator],
    integral_indicator_const _ hm, smul_eq_mul, mul_one, measureReal_def,
    ← Measure.map_apply (measurable_epochMark 0) (measurableSet_singleton _), hlaw.map_eq,
    ← measureReal_def, eventMarkMeasure_real_singleton hlam hμ₁ hμ₂, eventMarkWeight_arrival,
    totalRate_apply]
private lemma indepFun_arrivalStepInd_epochDelta_zero
    (hlam : 0 < lam) (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) :
    IndepFun arrivalStepInd (fun ω ↦ (epochDelta 0 ω : ℝ)) (systemMeasure lam μ₁ μ₂) := by
  have hs : MeasurableSet {y : ℕ → EventMark | y 0 = EventMark.arrival} :=
    (measurable_pi_apply 0 : Measurable fun y : ℕ → EventMark ↦ y 0)
      (measurableSet_singleton EventMark.arrival)
  exact (indepFun_epochDelta_epochMark hlam hμ₁ hμ₂).symm.comp
    (Measurable.ite hs measurable_const measurable_const) (measurable_pi_apply 0).coe_nnreal_real

private noncomputable def arrivalCompStep (lam : ℝ) (ω : SystemSample) : ℝ :=
  arrivalStepInd ω - lam * (epochDelta 0 ω : ℝ)
private lemma measurable_arrivalCompStep (lam : ℝ) : Measurable (arrivalCompStep lam) :=
  measurable_arrivalStepInd.sub ((measurable_epochDelta 0).coe_nnreal_real.const_mul lam)
private lemma integrable_arrivalCompStep (hlam : 0 < lam) (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) :
    Integrable (arrivalCompStep lam) (systemMeasure lam μ₁ μ₂) :=
  integrable_arrivalStepInd.sub ((integrable_epochDelta hlam hμ₁ hμ₂ 0).const_mul lam)
private lemma integral_arrivalCompStep (hlam : 0 < lam) (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) :
    ∫ ω, arrivalCompStep lam ω ∂(systemMeasure lam μ₁ μ₂) = 0 := by
  dsimp only [arrivalCompStep]
  rw [integral_sub integrable_arrivalStepInd ((integrable_epochDelta hlam hμ₁ hμ₂ 0).const_mul lam),
    integral_arrivalStepInd hlam hμ₁ hμ₂, integral_const_mul, integral_epochDelta hlam hμ₁ hμ₂ 0]
  ring
private lemma integrable_arrivalCompStep_sq (hlam : 0 < lam) (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) :
    Integrable (fun ω ↦ arrivalCompStep lam ω ^ 2) (systemMeasure lam μ₁ μ₂) := by
  have hmul := (indepFun_arrivalStepInd_epochDelta_zero hlam hμ₁ hμ₂).integrable_mul
    integrable_arrivalStepInd (integrable_epochDelta hlam hμ₁ hμ₂ 0)
  refine ((integrable_arrivalStepInd.sub (hmul.const_mul (2 * lam))).add
    ((integrable_epochDelta_sq hlam hμ₁ hμ₂ 0).const_mul (lam ^ 2))).congr
    (Filter.Eventually.of_forall fun ω ↦ by
      dsimp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, arrivalCompStep]
      linear_combination -(arrivalStepInd_sq ω))
private lemma integral_arrivalCompStep_sq (hlam : 0 < lam) (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) :
    ∫ ω, (arrivalCompStep lam ω ^ 2 - lam * (epochDelta 0 ω : ℝ))
      ∂(systemMeasure lam μ₁ μ₂) = 0 := by
  have hind := indepFun_arrivalStepInd_epochDelta_zero hlam hμ₁ hμ₂
  have h1 := integrable_arrivalStepInd (lam := lam) (μ₁ := μ₁) (μ₂ := μ₂)
  have h2 : Integrable (fun ω ↦ 2 * lam * (arrivalStepInd ω * (epochDelta 0 ω : ℝ))) _ :=
    (hind.integrable_mul h1 (integrable_epochDelta hlam hμ₁ hμ₂ 0)).const_mul (2 * lam)
  have h3 := (integrable_epochDelta_sq hlam hμ₁ hμ₂ 0).const_mul (lam ^ 2)
  have h4 := (integrable_epochDelta hlam hμ₁ hμ₂ 0).const_mul lam
  have h12 : Integrable (fun ω ↦ arrivalStepInd ω -
      2 * lam * (arrivalStepInd ω * (epochDelta 0 ω : ℝ))) _ := h1.sub h2
  have h34 : Integrable (fun ω ↦ lam ^ 2 * (epochDelta 0 ω : ℝ) ^ 2 -
      lam * (epochDelta 0 ω : ℝ)) _ := h3.sub h4
  have heq : ∀ ω, arrivalCompStep lam ω ^ 2 - lam * (epochDelta 0 ω : ℝ) =
      (arrivalStepInd ω - 2 * lam * (arrivalStepInd ω * (epochDelta 0 ω : ℝ))) +
        (lam ^ 2 * (epochDelta 0 ω : ℝ) ^ 2 - lam * (epochDelta 0 ω : ℝ)) := fun ω ↦ by
    dsimp only [arrivalCompStep]; linear_combination arrivalStepInd_sq ω
  have hΛ : totalRate lam μ₁ μ₂ ≠ 0 := (totalRate_pos hlam hμ₁ hμ₂).ne'
  rw [integral_congr_ae (Filter.Eventually.of_forall heq), integral_add h12 h34,
    integral_sub h1 h2, integral_sub h3 h4, integral_const_mul, integral_const_mul,
    integral_const_mul,
    hind.integral_fun_mul_eq_mul_integral measurable_arrivalStepInd.aestronglyMeasurable
      (measurable_epochDelta 0).coe_nnreal_real.aestronglyMeasurable,
    integral_arrivalStepInd hlam hμ₁ hμ₂, integral_epochDelta hlam hμ₁ hμ₂ 0,
    integral_epochDelta_sq hlam hμ₁ hμ₂ 0]
  field_simp; ring
private lemma arrivalComp_increment (lam : ℝ) (n : ℕ) (ω : SystemSample) :
    (epochArrivals (n + 1) ω : ℝ) - lam * (epochTime (n + 1) ω : ℝ) =
      ((epochArrivals n ω : ℝ) - lam * (epochTime n ω : ℝ)) +
        arrivalCompStep lam (shiftSample n ω) := by
  simp only [epochArrivals_succ, epochTime_succ, arrivalCompStep, arrivalStepInd,
    epochMark_shiftSample, epochDelta_shiftSample, add_zero]
  push_cast; split_ifs <;> ring

private lemma integrable_martingale_terms (hlam : 0 < lam) (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) (n : ℕ) :
    Integrable (fun ω ↦ (epochArrivals n ω : ℝ) - lam * (epochTime n ω : ℝ))
      (systemMeasure lam μ₁ μ₂) ∧
    Integrable (fun ω ↦ ((epochArrivals n ω : ℝ) - lam * (epochTime n ω : ℝ)) ^ 2)
      (systemMeasure lam μ₁ μ₂) ∧
    Integrable (fun ω ↦ (epochTime n ω : ℝ)) (systemMeasure lam μ₁ μ₂) ∧
    Integrable (fun ω ↦ (epochTime n ω : ℝ) ^ 2) (systemMeasure lam μ₁ μ₂) := by
  let P := systemMeasure lam μ₁ μ₂
  induction n with
  | zero =>
    simp only [epochArrivals_zero, Nat.cast_zero, epochTime_zero, NNReal.coe_zero, mul_zero,
      sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    exact ⟨integrable_zero _ _ _, integrable_zero _ _ _, integrable_zero _ _ _,
      integrable_zero _ _ _⟩
  | succ n ih =>
    rcases ih with ⟨hM1, hM1_sq, hT, hT_sq⟩
    have hmp := measurePreserving_shiftSample hlam hμ₁ hμ₂ n
    have hg1 := hmp.integrable_comp_of_integrable (integrable_arrivalCompStep hlam hμ₁ hμ₂)
    have hg1_sq := hmp.integrable_comp_of_integrable (integrable_arrivalCompStep_sq hlam hμ₁ hμ₂)
    have hm_M1 : Measurable[epochFiltration n]
        (fun ω ↦ (epochArrivals n ω : ℝ) - lam * (epochTime n ω : ℝ)) :=
      (measurable_natCast_real (measurable_epochArrivals_epochFiltration n)).sub
        ((measurable_epochTime_epochFiltration n).coe_nnreal_real.const_mul lam)
    have hcross := (indepFun_of_epochFiltration_shift hlam hμ₁ hμ₂ n hm_M1
      (measurable_arrivalCompStep lam)).integrable_mul hM1 hg1
    have hind_T : IndepFun (fun ω ↦ (epochTime n ω : ℝ)) (fun ω ↦ (epochDelta n ω : ℝ)) P := by
      rw [show (fun ω ↦ (epochDelta n ω : ℝ)) = fun ω ↦ (epochDelta 0 (shiftSample n ω) : ℝ) by
        ext ω; simp only [epochDelta_shiftSample, add_zero]]
      exact indepFun_of_epochFiltration_shift hlam hμ₁ hμ₂ n
        (measurable_epochTime_epochFiltration n).coe_nnreal_real
        (measurable_epochDelta 0).coe_nnreal_real
    have hcross_T := hind_T.integrable_mul hT (integrable_epochDelta hlam hμ₁ hμ₂ n)
    refine ⟨(hM1.add hg1).congr (Filter.Eventually.of_forall fun ω ↦
        (arrivalComp_increment lam n ω).symm),
      ((hM1_sq.add (hcross.const_mul 2)).add hg1_sq).congr (Filter.Eventually.of_forall fun ω ↦ by
        dsimp only [Pi.add_apply, Pi.mul_apply, Function.comp_apply]
        rw [arrivalComp_increment]; ring),
      (hT.add (integrable_epochDelta hlam hμ₁ hμ₂ n)).congr (Filter.Eventually.of_forall fun ω ↦ by
        dsimp only [Pi.add_apply]; simp [epochTime_succ]),
      ((hT_sq.add (hcross_T.const_mul 2)).add
        (integrable_epochDelta_sq hlam hμ₁ hμ₂ n)).congr (Filter.Eventually.of_forall fun ω ↦ by
          dsimp only [Pi.add_apply, Pi.mul_apply]; simp [epochTime_succ]; ring)⟩

/-- Compensated arrival process $A_n - \lambda T_n$ is a discrete-epoch `Martingale` with respect
to `epochFiltration`. -/
theorem martingale_epochArrivals_sub (hlam : 0 < lam) (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) :
    Martingale (fun n ω ↦ (epochArrivals n ω : ℝ) - lam * (epochTime n ω : ℝ))
      epochFiltration (systemMeasure lam μ₁ μ₂) := by
  let P := systemMeasure lam μ₁ μ₂
  let M₁ : ℕ → SystemSample → ℝ := fun n ω ↦ (epochArrivals n ω : ℝ) - lam * (epochTime n ω : ℝ)
  have hadp : StronglyAdapted epochFiltration M₁ := fun n ↦
    ((measurable_natCast_real (measurable_epochArrivals_epochFiltration n)).sub
      ((measurable_epochTime_epochFiltration n).coe_nnreal_real.const_mul lam)).stronglyMeasurable
  have hint : ∀ n, Integrable (M₁ n) P := fun n ↦ (integrable_martingale_terms hlam hμ₁ hμ₂ n).1
  refine martingale_of_setIntegral_eq_succ hadp hint fun n s hs ↦ ?_
  have hg1 : Integrable (fun ω ↦ arrivalCompStep lam (shiftSample n ω)) P :=
    (measurePreserving_shiftSample hlam hμ₁ hμ₂ n).integrable_comp_of_integrable
      (integrable_arrivalCompStep hlam hμ₁ hμ₂)
  change ∫ ω in s, M₁ n ω ∂P = ∫ ω in s, M₁ (n + 1) ω ∂P
  have hstep : ∀ ω, M₁ (n + 1) ω = M₁ n ω + arrivalCompStep lam (shiftSample n ω) :=
    arrivalComp_increment lam n
  simp_rw [hstep]
  rw [integral_add (hint n).integrableOn hg1.integrableOn,
    setIntegral_shiftSample_eq_zero hlam hμ₁ hμ₂ n hs (measurable_arrivalCompStep lam)
      (integral_arrivalCompStep hlam hμ₁ hμ₂), add_zero]

/-- Quadratic compensated arrival process $(A_n - \lambda T_n)^2 - \lambda T_n$ is a
discrete-epoch `Martingale` with respect to `epochFiltration`. -/
theorem martingale_epochArrivals_sub_sq (hlam : 0 < lam) (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) :
    Martingale (fun n ω ↦ ((epochArrivals n ω : ℝ) - lam * (epochTime n ω : ℝ)) ^ 2 -
      lam * (epochTime n ω : ℝ)) epochFiltration (systemMeasure lam μ₁ μ₂) := by
  let P := systemMeasure lam μ₁ μ₂
  let M₁ : ℕ → SystemSample → ℝ := fun n ω ↦ (epochArrivals n ω : ℝ) - lam * (epochTime n ω : ℝ)
  let M₂ : ℕ → SystemSample → ℝ := fun n ω ↦ M₁ n ω ^ 2 - lam * (epochTime n ω : ℝ)
  have hm_M1 : ∀ n, Measurable[epochFiltration n] (M₁ n) := fun n ↦
    (measurable_natCast_real (measurable_epochArrivals_epochFiltration n)).sub
      ((measurable_epochTime_epochFiltration n).coe_nnreal_real.const_mul lam)
  have hadp : StronglyAdapted epochFiltration M₂ := fun n ↦
    (((hm_M1 n).pow_const 2).sub
      ((measurable_epochTime_epochFiltration n).coe_nnreal_real.const_mul lam)).stronglyMeasurable
  have hint : ∀ n, Integrable (M₂ n) P := fun n ↦ by
    rcases integrable_martingale_terms hlam hμ₁ hμ₂ n with ⟨-, hsq, hT, -⟩
    exact hsq.sub (hT.const_mul lam)
  refine martingale_of_setIntegral_eq_succ hadp hint fun n s hs ↦ ?_
  have hmp := measurePreserving_shiftSample hlam hμ₁ hμ₂ n
  let g₂ : SystemSample → ℝ := fun ω ↦ arrivalCompStep lam ω ^ 2 - lam * (epochDelta 0 ω : ℝ)
  have hg₂_m : Measurable g₂ := ((measurable_arrivalCompStep lam).pow_const 2).sub
    ((measurable_epochDelta 0).coe_nnreal_real.const_mul lam)
  have hg₁_int : Integrable (fun ω ↦ arrivalCompStep lam (shiftSample n ω)) P :=
    hmp.integrable_comp_of_integrable (integrable_arrivalCompStep hlam hμ₁ hμ₂)
  have hg₂_int : Integrable (fun ω ↦ g₂ (shiftSample n ω)) P :=
    hmp.integrable_comp_of_integrable ((integrable_arrivalCompStep_sq hlam hμ₁ hμ₂).sub
      ((integrable_epochDelta hlam hμ₁ hμ₂ 0).const_mul lam))
  have hcross_int : Integrable (fun ω ↦ 2 * M₁ n ω * arrivalCompStep lam (shiftSample n ω)) P :=
    (indepFun_of_epochFiltration_shift hlam hμ₁ hμ₂ n ((hm_M1 n).const_mul 2)
      (measurable_arrivalCompStep lam)).integrable_mul
      ((integrable_martingale_terms hlam hμ₁ hμ₂ n).1.const_mul 2) hg₁_int
  have hrem_int : Integrable
      (fun ω ↦ 2 * M₁ n ω * arrivalCompStep lam (shiftSample n ω) + g₂ (shiftSample n ω)) P :=
    hcross_int.add hg₂_int
  have hstep : ∀ ω, M₂ (n + 1) ω = M₂ n ω +
      (2 * M₁ n ω * arrivalCompStep lam (shiftSample n ω) + g₂ (shiftSample n ω)) := fun ω ↦ by
    have h1 : M₁ (n + 1) ω = M₁ n ω + arrivalCompStep lam (shiftSample n ω) :=
      arrivalComp_increment lam n ω
    have hd : epochDelta n ω = epochDelta 0 (shiftSample n ω) := by
      simp only [epochDelta_shiftSample, add_zero]
    dsimp only [M₂, g₂]; rw [h1, epochTime_succ, NNReal.coe_add, hd]; ring
  change ∫ ω in s, M₂ n ω ∂P = ∫ ω in s, M₂ (n + 1) ω ∂P
  simp_rw [hstep]
  rw [integral_add (hint n).integrableOn hrem_int.integrableOn,
    integral_add hcross_int.integrableOn hg₂_int.integrableOn,
    setIntegral_mul_shiftSample_eq_zero hlam hμ₁ hμ₂ n hs ((hm_M1 n).const_mul 2)
      (measurable_arrivalCompStep lam) (integral_arrivalCompStep hlam hμ₁ hμ₂),
    setIntegral_shiftSample_eq_zero hlam hμ₁ hμ₂ n hs hg₂_m
      (integral_arrivalCompStep_sq hlam hμ₁ hμ₂), add_zero, add_zero]

private lemma stoppedProcess_zero_eq {β : Type*} (X : ℕ → SystemSample → β)
    (τ : SystemSample → WithTop ℕ) (ω : SystemSample) : stoppedProcess X τ 0 ω = X 0 ω := by
  dsimp only [stoppedProcess]; cases τ ω <;> simp
private lemma stoppedProcess_ae_eq_min {β : Type*} (X : ℕ → SystemSample → β)
    {τ : SystemSample → WithTop ℕ} {P : Measure SystemSample} (hfin : ∀ᵐ ω ∂P, τ ω ≠ ⊤) (N : ℕ) :
    stoppedProcess X τ N =ᵐ[P] fun ω ↦ X (min ((τ ω).untopD 0) N) ω := by
  filter_upwards [hfin] with ω hω
  obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp hω
  rw [stoppedProcess_eq_stoppedValue_apply, MeasureTheory.stoppedValue_of_eq
    (i := min ((τ ω).untopD 0) N) (by rw [← hk, WithTop.untopD_coe, min_comm, WithTop.coe_min])]
private lemma integral_stoppedProcess_eq_zero {P : Measure SystemSample} [IsFiniteMeasure P]
    {M : ℕ → SystemSample → ℝ} (hM : Martingale M epochFiltration P) (h0 : ∀ ω, M 0 ω = 0)
    {τ : SystemSample → WithTop ℕ} (hτ : IsStoppingTime epochFiltration τ) (N : ℕ) :
    ∫ ω, stoppedProcess M τ N ω ∂P = 0 := by
  have h := ((hM.stoppedProcess_of_countable_range hτ (Set.to_countable _)).setIntegral_eq
    (Nat.zero_le N) MeasurableSet.univ).symm
  simp only [Measure.restrict_univ] at h
  rwa [show (∫ ω, stoppedProcess M τ 0 ω ∂P) = 0 by simp_rw [stoppedProcess_zero_eq, h0]; simp] at h
private lemma integrable_stopped_min_epochArrivals_pow (lam μ₁ μ₂ : ℝ)
    {τ : SystemSample → WithTop ℕ} (hτ : IsStoppingTime epochFiltration τ) (k N : ℕ) :
    Integrable (fun ω ↦ (epochArrivals (min ((τ ω).untopD 0) N) ω : ℝ) ^ k)
      (systemMeasure lam μ₁ μ₂) :=
  Integrable.of_bound ((measurable_natCast_real (measurable_eval_nat measurable_epochArrivals
    ((measurable_untopD_stoppingTime hτ).min measurable_const))).pow_const k).aestronglyMeasurable
    ((N : ℝ) ^ k) (Filter.Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (Nat.cast_nonneg _) k)]
      exact pow_le_pow_left₀ (Nat.cast_nonneg _)
        (Nat.cast_le.mpr ((epochArrivals_le _ ω).trans (min_le_right _ _))) k)
private lemma integral_stopped_truncation (hlam : 0 < lam) (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂)
    {τ : SystemSample → WithTop ℕ} (hτ : IsStoppingTime epochFiltration τ)
    (hfin : ∀ᵐ ω ∂(systemMeasure lam μ₁ μ₂), τ ω ≠ ⊤) (N : ℕ) :
    ∫ ω, (epochArrivals (min ((τ ω).untopD 0) N) ω : ℝ) ∂(systemMeasure lam μ₁ μ₂) =
      lam * ∫ ω, (epochTime (min ((τ ω).untopD 0) N) ω : ℝ) ∂(systemMeasure lam μ₁ μ₂) ∧
    ∫ ω, (epochArrivals (min ((τ ω).untopD 0) N) ω : ℝ) ^ 2 ∂(systemMeasure lam μ₁ μ₂) ≤
      2 * lam * (∫ ω, (epochTime (min ((τ ω).untopD 0) N) ω : ℝ) ∂(systemMeasure lam μ₁ μ₂)) +
      2 * lam ^ 2 *
        (∫ ω, (epochTime (min ((τ ω).untopD 0) N) ω : ℝ) ^ 2 ∂(systemMeasure lam μ₁ μ₂)) := by
  let P := systemMeasure lam μ₁ μ₂
  let κ : SystemSample → ℕ := fun ω ↦ min ((τ ω).untopD 0) N
  let AN : SystemSample → ℝ := fun ω ↦ (epochArrivals (κ ω) ω : ℝ)
  let TN : SystemSample → ℝ := fun ω ↦ (epochTime (κ ω) ω : ℝ)
  have hTN_m : Measurable TN := (measurable_eval_nat measurable_epochTime
    ((measurable_untopD_stoppingTime hτ).min measurable_const)).coe_nnreal_real
  have hAN_int : Integrable AN P := by
    simpa only [pow_one] using integrable_stopped_min_epochArrivals_pow lam μ₁ μ₂ hτ 1 N
  have hAN_sq_int : Integrable (fun ω ↦ AN ω ^ 2) P :=
    integrable_stopped_min_epochArrivals_pow lam μ₁ μ₂ hτ 2 N
  rcases integrable_martingale_terms hlam hμ₁ hμ₂ N with ⟨-, -, hTN_bound, hTN_sq_bound⟩
  have hTN_le : ∀ ω, TN ω ≤ (epochTime N ω : ℝ) :=
    fun ω ↦ NNReal.coe_le_coe.mpr (monotone_epochTime ω (min_le_right _ _))
  have hTN_int : Integrable TN P :=
    hTN_bound.mono' hTN_m.aestronglyMeasurable (Filter.Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (NNReal.coe_nonneg _)]; exact hTN_le ω)
  have hTN_sq_int : Integrable (fun ω ↦ TN ω ^ 2) P :=
    hTN_sq_bound.mono' (hTN_m.pow_const 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (NNReal.coe_nonneg _) (hTN_le ω) 2)
  have hM1_eq0 := integral_stoppedProcess_eq_zero (martingale_epochArrivals_sub hlam hμ₁ hμ₂)
    (fun ω ↦ by simp) hτ N
  have h1 : ∫ ω, AN ω ∂P = lam * ∫ ω, TN ω ∂P := by
    rw [integral_congr_ae (stoppedProcess_ae_eq_min _ hfin N),
      integral_sub hAN_int (hTN_int.const_mul lam), integral_const_mul] at hM1_eq0; linarith
  have hM2 := martingale_epochArrivals_sub_sq hlam hμ₁ hμ₂
  have hM2_eq0 := integral_stoppedProcess_eq_zero hM2 (fun ω ↦ by simp) hτ N
  have hdiff_sq_int : Integrable (fun ω ↦ (AN ω - lam * TN ω) ^ 2) P := by
    have hstop := ((hM2.stoppedProcess_of_countable_range hτ
      (Set.to_countable _)).integrable N).congr (stoppedProcess_ae_eq_min _ hfin N)
    exact (hstop.add (hTN_int.const_mul lam)).congr
      (Filter.Eventually.of_forall fun ω ↦ by dsimp only [Pi.add_apply]; ring)
  have hdiff_eq : ∫ ω, (AN ω - lam * TN ω) ^ 2 ∂P = lam * ∫ ω, TN ω ∂P := by
    rw [integral_congr_ae (stoppedProcess_ae_eq_min _ hfin N),
      integral_sub hdiff_sq_int (hTN_int.const_mul lam), integral_const_mul] at hM2_eq0; linarith
  refine ⟨h1, ?_⟩
  have hr1 : Integrable (fun ω ↦ 2 * (AN ω - lam * TN ω) ^ 2) P := hdiff_sq_int.const_mul 2
  have hr2 : Integrable (fun ω ↦ 2 * lam ^ 2 * TN ω ^ 2) P := hTN_sq_int.const_mul (2 * lam ^ 2)
  have hle_int := integral_mono hAN_sq_int (hr1.add hr2) fun ω ↦ by
    dsimp only [Pi.add_apply]; nlinarith [sq_nonneg (AN ω - 2 * lam * TN ω)]
  dsimp only [Pi.add_apply] at hle_int
  rw [integral_add hr1 hr2, integral_const_mul, integral_const_mul, hdiff_eq] at hle_int; linarith
private lemma integrable_and_tendsto_stopped_of_monotone {P : Measure SystemSample}
    {τ : SystemSample → WithTop ℕ} (hτ : IsStoppingTime epochFiltration τ)
    {Y : ℕ → SystemSample → ℝ} (hY_m : ∀ n, Measurable (Y n)) (hY_nn : ∀ n ω, 0 ≤ Y n ω)
    (hY_mono : ∀ ω, Monotone (fun n ↦ Y n ω))
    (hYN_int : ∀ N, Integrable (fun ω ↦ Y (min ((τ ω).untopD 0) N) ω) P)
    {B : ℝ} (hYN_le : ∀ N, ∫ ω, Y (min ((τ ω).untopD 0) N) ω ∂P ≤ B) :
    Integrable (fun ω ↦ Y ((τ ω).untopD 0) ω) P ∧
      Tendsto (fun N ↦ ∫ ω, Y (min ((τ ω).untopD 0) N) ω ∂P) atTop
        (𝓝 (∫ ω, Y ((τ ω).untopD 0) ω ∂P)) := by
  have hτ_m := measurable_untopD_stoppingTime hτ
  have hint : Integrable (fun ω ↦ Y ((τ ω).untopD 0) ω) P := by
    refine ⟨(measurable_eval_nat hY_m hτ_m).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun ω ↦ hY_nn _ ω)]
    let fN : ℕ → SystemSample → ℝ≥0∞ := fun N ω ↦ ENNReal.ofReal (Y (min ((τ ω).untopD 0) N) ω)
    have hfN_m : ∀ N, Measurable (fN N) := fun _ ↦
      (measurable_eval_nat hY_m (hτ_m.min measurable_const)).ennreal_ofReal
    have hfN_mono : Monotone fN := fun _ _ h12 ω ↦
      ENNReal.ofReal_le_ofReal (hY_mono ω (min_le_min_left _ h12))
    rw [show (fun ω ↦ ENNReal.ofReal (Y ((τ ω).untopD 0) ω)) = fun ω ↦ ⨆ N, fN N ω by
      ext ω; exact le_antisymm (by simpa [fN] using le_iSup (fun N ↦ fN N ω) ((τ ω).untopD 0))
        (iSup_le fun N ↦ ENNReal.ofReal_le_ofReal (hY_mono ω (min_le_left _ _))),
      lintegral_iSup hfN_m hfN_mono]
    refine (iSup_le (a := ENNReal.ofReal B) fun N ↦ ?_).trans_lt ENNReal.ofReal_lt_top
    rw [← ofReal_integral_eq_lintegral_ofReal (hYN_int N)
      (Filter.Eventually.of_forall fun ω ↦ hY_nn _ ω)]
    exact ENNReal.ofReal_le_ofReal (hYN_le N)
  refine ⟨hint, tendsto_integral_of_dominated_convergence (fun ω ↦ Y ((τ ω).untopD 0) ω)
    (fun _ ↦ (measurable_eval_nat hY_m (hτ_m.min measurable_const)).aestronglyMeasurable) hint
    (fun _ ↦ Filter.Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hY_nn _ ω)]; exact hY_mono ω (min_le_left _ _))
    (Filter.Eventually.of_forall fun ω ↦ tendsto_atTop_of_eventually_const
      (i₀ := (τ ω).untopD 0) fun N hN ↦ by rw [min_eq_left hN])⟩
private lemma integral_epochTime_min_pow_le {τ : SystemSample → WithTop ℕ}
    (hτ : IsStoppingTime epochFiltration τ) (k : ℕ)
    (hTk : Integrable (fun ω ↦ (epochTime ((τ ω).untopD 0) ω : ℝ) ^ k)
      (systemMeasure lam μ₁ μ₂)) (N : ℕ) :
    ∫ ω, (epochTime (min ((τ ω).untopD 0) N) ω : ℝ) ^ k ∂(systemMeasure lam μ₁ μ₂) ≤
      ∫ ω, (epochTime ((τ ω).untopD 0) ω : ℝ) ^ k ∂(systemMeasure lam μ₁ μ₂) := by
  have hle : ∀ ω, (epochTime (min ((τ ω).untopD 0) N) ω : ℝ) ^ k ≤
      (epochTime ((τ ω).untopD 0) ω : ℝ) ^ k := fun ω ↦
    pow_le_pow_left₀ (NNReal.coe_nonneg _)
      (NNReal.coe_le_coe.mpr (monotone_epochTime ω (min_le_left _ _))) k
  exact integral_mono (hTk.mono' (((measurable_eval_nat measurable_epochTime
    ((measurable_untopD_stoppingTime hτ).min measurable_const)).coe_nnreal_real).pow_const
    k).aestronglyMeasurable (Filter.Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (NNReal.coe_nonneg _) k)]
      exact hle ω)) hTk hle
private lemma integral_epochTime_min_le {τ : SystemSample → WithTop ℕ}
    (hτ : IsStoppingTime epochFiltration τ)
    (hT : Integrable (fun ω ↦ (epochTime ((τ ω).untopD 0) ω : ℝ)) (systemMeasure lam μ₁ μ₂))
    (N : ℕ) :
    ∫ ω, (epochTime (min ((τ ω).untopD 0) N) ω : ℝ) ∂(systemMeasure lam μ₁ μ₂) ≤
      ∫ ω, (epochTime ((τ ω).untopD 0) ω : ℝ) ∂(systemMeasure lam μ₁ μ₂) := by
  simpa only [pow_one] using integral_epochTime_min_pow_le hτ 1 (by simpa only [pow_one] using hT) N
private lemma stopped_epochArrivals_limit (hlam : 0 < lam) (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂)
    {τ : SystemSample → WithTop ℕ} (hτ : IsStoppingTime epochFiltration τ)
    (hfin : ∀ᵐ ω ∂(systemMeasure lam μ₁ μ₂), τ ω ≠ ⊤)
    (hT : Integrable (fun ω ↦ (epochTime ((τ ω).untopD 0) ω : ℝ)) (systemMeasure lam μ₁ μ₂)) :
    Integrable (fun ω ↦ (epochArrivals ((τ ω).untopD 0) ω : ℝ)) (systemMeasure lam μ₁ μ₂) ∧
      Tendsto (fun N ↦ ∫ ω, (epochArrivals (min ((τ ω).untopD 0) N) ω : ℝ)
        ∂(systemMeasure lam μ₁ μ₂)) atTop
        (𝓝 (∫ ω, (epochArrivals ((τ ω).untopD 0) ω : ℝ) ∂(systemMeasure lam μ₁ μ₂))) := by
  refine integrable_and_tendsto_stopped_of_monotone hτ
    (fun n ↦ measurable_natCast_real (measurable_epochArrivals n)) (fun _ _ ↦ Nat.cast_nonneg _)
    (fun ω _ _ h12 ↦ Nat.cast_le.mpr (monotone_epochArrivals ω h12))
    (fun N ↦ by
      simpa only [pow_one] using integrable_stopped_min_epochArrivals_pow lam μ₁ μ₂ hτ 1 N)
    (B := lam * ∫ ω, (epochTime ((τ ω).untopD 0) ω : ℝ) ∂(systemMeasure lam μ₁ μ₂)) fun N ↦ ?_
  rw [(integral_stopped_truncation hlam hμ₁ hμ₂ hτ hfin N).1]
  exact mul_le_mul_of_nonneg_left (integral_epochTime_min_le hτ hT N) hlam.le
/-- If $T_\tau$ is integrable at an a.s. finite `epochFiltration`-stopping time $\tau$, then the
stopped arrival count $A_\tau$ is integrable. -/
theorem integrable_stopped_epochArrivals (hlam : 0 < lam) (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂)
    {τ : SystemSample → WithTop ℕ} (hτ : IsStoppingTime epochFiltration τ)
    (hfin : ∀ᵐ ω ∂(systemMeasure lam μ₁ μ₂), τ ω ≠ ⊤)
    (hT : Integrable (fun ω ↦ (epochTime ((τ ω).untopD 0) ω : ℝ)) (systemMeasure lam μ₁ μ₂)) :
    Integrable (fun ω ↦ (epochArrivals ((τ ω).untopD 0) ω : ℝ)) (systemMeasure lam μ₁ μ₂) :=
  (stopped_epochArrivals_limit hlam hμ₁ hμ₂ hτ hfin hT).1
/-- **Wald / Stopped First-Moment Identity for Poisson Arrivals**: at any a.s. finite
`epochFiltration`-stopping time $\tau$ with integrable $T_\tau$,
$\mathbb{E}[A_\tau] = \lambda \mathbb{E}[T_\tau]$. -/
theorem integral_stopped_epochArrivals (hlam : 0 < lam) (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂)
    {τ : SystemSample → WithTop ℕ} (hτ : IsStoppingTime epochFiltration τ)
    (hfin : ∀ᵐ ω ∂(systemMeasure lam μ₁ μ₂), τ ω ≠ ⊤)
    (hT : Integrable (fun ω ↦ (epochTime ((τ ω).untopD 0) ω : ℝ)) (systemMeasure lam μ₁ μ₂)) :
    ∫ ω, (epochArrivals ((τ ω).untopD 0) ω : ℝ) ∂(systemMeasure lam μ₁ μ₂) =
      lam * ∫ ω, (epochTime ((τ ω).untopD 0) ω : ℝ) ∂(systemMeasure lam μ₁ μ₂) := by
  let P := systemMeasure lam μ₁ μ₂
  have hlimA := (stopped_epochArrivals_limit hlam hμ₁ hμ₂ hτ hfin hT).2
  have hτ_m := measurable_untopD_stoppingTime hτ
  have hlimT : Tendsto (fun N ↦ lam * ∫ ω, (epochTime (min ((τ ω).untopD 0) N) ω : ℝ) ∂P) atTop
      (𝓝 (lam * ∫ ω, (epochTime ((τ ω).untopD 0) ω : ℝ) ∂P)) :=
    Tendsto.const_mul lam <| tendsto_integral_of_dominated_convergence
      (fun ω ↦ (epochTime ((τ ω).untopD 0) ω : ℝ))
      (fun _ ↦ (measurable_eval_nat measurable_epochTime
        (hτ_m.min measurable_const)).coe_nnreal_real.aestronglyMeasurable) hT
      (fun _ ↦ Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (NNReal.coe_nonneg _)]
        exact NNReal.coe_le_coe.mpr (monotone_epochTime ω (min_le_left _ _)))
      (Filter.Eventually.of_forall fun ω ↦ tendsto_atTop_of_eventually_const
        (i₀ := (τ ω).untopD 0) fun N hN ↦ by rw [min_eq_left hN])
  have heq : (fun N ↦ ∫ ω, (epochArrivals (min ((τ ω).untopD 0) N) ω : ℝ) ∂P) =
      fun N ↦ lam * ∫ ω, (epochTime (min ((τ ω).untopD 0) N) ω : ℝ) ∂P :=
    funext fun N ↦ (integral_stopped_truncation hlam hμ₁ hμ₂ hτ hfin N).1
  exact tendsto_nhds_unique hlimA (heq ▸ hlimT)
private lemma integrable_epochTime_of_sq {τ : SystemSample → WithTop ℕ}
    (hτ : IsStoppingTime epochFiltration τ)
    (hT2 : Integrable (fun ω ↦ (epochTime ((τ ω).untopD 0) ω : ℝ) ^ 2)
      (systemMeasure lam μ₁ μ₂)) :
    Integrable (fun ω ↦ (epochTime ((τ ω).untopD 0) ω : ℝ)) (systemMeasure lam μ₁ μ₂) :=
  ((integrable_const (1 : ℝ)).add hT2).mono' ((measurable_eval_nat measurable_epochTime
    (measurable_untopD_stoppingTime hτ)).coe_nnreal_real).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω ↦ by
      rw [Pi.add_apply, Real.norm_eq_abs, abs_of_nonneg (NNReal.coe_nonneg _)]
      nlinarith [sq_nonneg ((epochTime ((τ ω).untopD 0) ω : ℝ) - 1)])
private lemma stopped_epochArrivals_sq_bound (hlam : 0 < lam) (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂)
    {τ : SystemSample → WithTop ℕ} (hτ : IsStoppingTime epochFiltration τ)
    (hfin : ∀ᵐ ω ∂(systemMeasure lam μ₁ μ₂), τ ω ≠ ⊤)
    (hT2 : Integrable (fun ω ↦ (epochTime ((τ ω).untopD 0) ω : ℝ) ^ 2)
      (systemMeasure lam μ₁ μ₂)) :
    Integrable (fun ω ↦ (epochArrivals ((τ ω).untopD 0) ω : ℝ) ^ 2) (systemMeasure lam μ₁ μ₂) ∧
      ∫ ω, (epochArrivals ((τ ω).untopD 0) ω : ℝ) ^ 2 ∂(systemMeasure lam μ₁ μ₂) ≤
        2 * lam * (∫ ω, (epochTime ((τ ω).untopD 0) ω : ℝ) ∂(systemMeasure lam μ₁ μ₂)) +
        2 * lam ^ 2 *
          (∫ ω, (epochTime ((τ ω).untopD 0) ω : ℝ) ^ 2 ∂(systemMeasure lam μ₁ μ₂)) := by
  let P := systemMeasure lam μ₁ μ₂
  have hT1 := integrable_epochTime_of_sq hτ hT2
  have hN : ∀ N, ∫ ω, (epochArrivals (min ((τ ω).untopD 0) N) ω : ℝ) ^ 2 ∂P ≤
      2 * lam * (∫ ω, (epochTime ((τ ω).untopD 0) ω : ℝ) ∂P) +
        2 * lam ^ 2 * (∫ ω, (epochTime ((τ ω).untopD 0) ω : ℝ) ^ 2 ∂P) := fun N ↦
    (integral_stopped_truncation hlam hμ₁ hμ₂ hτ hfin N).2.trans (add_le_add
      (mul_le_mul_of_nonneg_left (integral_epochTime_min_le hτ hT1 N) (by positivity))
      (mul_le_mul_of_nonneg_left (integral_epochTime_min_pow_le hτ 2 hT2 N) (by positivity)))
  have hlim := integrable_and_tendsto_stopped_of_monotone hτ
    (fun n ↦ (measurable_natCast_real (measurable_epochArrivals n)).pow_const 2)
    (fun _ _ ↦ sq_nonneg _)
    (fun ω _ _ h12 ↦ pow_le_pow_left₀ (Nat.cast_nonneg _)
      (Nat.cast_le.mpr (monotone_epochArrivals ω h12)) 2)
    (integrable_stopped_min_epochArrivals_pow lam μ₁ μ₂ hτ 2) hN
  exact ⟨hlim.1, le_of_tendsto' hlim.2 hN⟩
/-- If $T_\tau^2$ is integrable at an a.s. finite `epochFiltration`-stopping time $\tau$, then
$A_\tau^2$ is integrable. -/
theorem integrable_stopped_epochArrivals_sq (hlam : 0 < lam) (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂)
    {τ : SystemSample → WithTop ℕ} (hτ : IsStoppingTime epochFiltration τ)
    (hfin : ∀ᵐ ω ∂(systemMeasure lam μ₁ μ₂), τ ω ≠ ⊤)
    (hT2 : Integrable (fun ω ↦ (epochTime ((τ ω).untopD 0) ω : ℝ) ^ 2)
      (systemMeasure lam μ₁ μ₂)) :
    Integrable (fun ω ↦ (epochArrivals ((τ ω).untopD 0) ω : ℝ) ^ 2) (systemMeasure lam μ₁ μ₂) :=
  (stopped_epochArrivals_sq_bound hlam hμ₁ hμ₂ hτ hfin hT2).1
/-- **Stopped Second-Moment Bound for Poisson Arrivals**: at any a.s. finite
`epochFiltration`-stopping time $\tau$ with integrable $T_\tau^2$,
$\mathbb{E}[A_\tau^2] \le 2\lambda \mathbb{E}[T_\tau] + 2\lambda^2 \mathbb{E}[T_\tau^2]$. -/
theorem integral_stopped_epochArrivals_sq_le (hlam : 0 < lam) (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂)
    {τ : SystemSample → WithTop ℕ} (hτ : IsStoppingTime epochFiltration τ)
    (hfin : ∀ᵐ ω ∂(systemMeasure lam μ₁ μ₂), τ ω ≠ ⊤)
    (hT2 : Integrable (fun ω ↦ (epochTime ((τ ω).untopD 0) ω : ℝ) ^ 2)
      (systemMeasure lam μ₁ μ₂)) :
    ∫ ω, (epochArrivals ((τ ω).untopD 0) ω : ℝ) ^ 2 ∂(systemMeasure lam μ₁ μ₂) ≤
      2 * lam * (∫ ω, (epochTime ((τ ω).untopD 0) ω : ℝ) ∂(systemMeasure lam μ₁ μ₂)) +
      2 * lam ^ 2 * (∫ ω, (epochTime ((τ ω).untopD 0) ω : ℝ) ^ 2 ∂(systemMeasure lam μ₁ μ₂)) :=
  (stopped_epochArrivals_sq_bound hlam hμ₁ hμ₂ hτ hfin hT2).2

end StoppedArrivalMoments
end Papers.arxiv_2609_06881
