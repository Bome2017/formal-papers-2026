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

public import PaperLib.Probability.MarkovProcess.CountableUniformization
public import Papers.arxiv_2609_06881.Defs
public import Papers.arxiv_2609_06881.SystemSpace
public import TauCeti.Probability.Process.MarkovChain

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.Process.PathLaw.Filtration

/-!
# Uniformized SED Queue Process, Entrance Times, and Renewal Restart

Constructs the bounded-rate uniformized transition kernel `sedUniformizedKernel`, the marked
discrete-epoch queue-length chain `sedEpochChain`, and the continuous-time queue-length process
$Q_r^{\mathrm{SED}}(t)$ on `(SystemSample, systemMeasure lam μ₁ μ₂)` for `arXiv:2609.06881v1`,
and proves pathwise entrance-time, busy-cycle return-time, and continuous renewal-restart
identities under standard Lean axioms.

## Main declarations

`sedIsBoundedRateGenerator`, `outgoingJumpRate_sedRateKernel_eq`,
`rateGenerator_sedRateKernel_eq`, `sedUniformizedKernel`,
`instIsMarkovKernelSedUniformizedKernel`, `sedUniformizedKernel_real_singleton`,
`tsum_sedUniformizedKernel_real_mul`, `sedMarkStep`, `sedEpochChain`, `hasLaw_sedEpochChain`,
`sedQueueProcess`, `sedNaturalFiltration`, `sedEntranceTime`, `sedEpochEntrance`,
`sedQueueProcess_add_eq_restartSample`, `lt_sedEntranceTime_iff`,
`sedEntranceTime_eq_add_restartSample`, `sedFirstArrivalState`, `sedFirstArrivalEpoch`,
`integrable_firstArrivalTime_and_sq`, `sedBusyEpochReturn`, `sedBusyReturnTime`,
`sedBusyReturnTime_eq_epochTime_and_return`.

## Source correspondence

* `\label{eq:def_drift_operator}`, `\label{eq:Q_discrete_drift_op}` (`SEDPolicy.tex`):
  `sedIsBoundedRateGenerator`, `rateGenerator_sedRateKernel_eq`, `sedUniformizedKernel`,
  `tsum_sedUniformizedKernel_real_mul`.
* `\label{eq:def_first_entrance_time}` (`SEDPolicy.tex`): `sedQueueProcess`,
  `sedNaturalFiltration`, `sedEntranceTime`, `sedEpochEntrance`,
  `sedQueueProcess_add_eq_restartSample`, `sedEntranceTime_eq_add_restartSample`,
  `sedBusyReturnTime`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_06881

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

/-! ### 1. Bounded-rate generator and uniformized transition kernel -/

/-- Under positive arrival and service rates, `sedRateKernel lam μ₁ μ₂ r` is a bounded-rate
pure-jump generator on $\mathbb{N}^2$ with uniformization rate `totalRate lam μ₁ μ₂`. -/
theorem sedIsBoundedRateGenerator {lam μ₁ μ₂ : ℝ} (hlam : 0 < lam) (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂)
    (r : ℝ) : ProbabilityTheory.IsBoundedRateGenerator (sedRateKernel lam μ₁ μ₂ r)
      (totalRate lam μ₁ μ₂) where
  rate_pos := totalRate_pos hlam hμ₁ hμ₂
  diag_zero := sedRateKernel_diag lam μ₁ μ₂ r
  nonneg := sedRateKernel_nonneg hlam.le hμ₁.le hμ₂.le r
  summable_row := summable_sedRateKernel lam μ₁ μ₂ r
  tsum_le q := by rw [tsum_sedRateKernel, totalRate_apply]; exact sedJumpRate_le hμ₁.le hμ₂.le q

/-- Total outgoing jump rate of `sedRateKernel` equals `sedJumpRate`. -/
theorem outgoingJumpRate_sedRateKernel_eq (lam μ₁ μ₂ r : ℝ) (q : ℕ × ℕ) :
    ProbabilityTheory.outgoingJumpRate (sedRateKernel lam μ₁ μ₂ r) q =
      sedJumpRate lam μ₁ μ₂ q := by
  rw [ProbabilityTheory.outgoingJumpRate_apply, tsum_sedRateKernel]

/-- Pure-jump generator `ProbabilityTheory.rateGenerator` of `sedRateKernel` coincides with
`sedGenerator`. -/
theorem rateGenerator_sedRateKernel_eq (lam μ₁ μ₂ r : ℝ)
    (ψ : ℕ × ℕ → ℝ) (q : ℕ × ℕ) :
    ProbabilityTheory.rateGenerator (sedRateKernel lam μ₁ μ₂ r) ψ q =
      sedGenerator lam μ₁ μ₂ r ψ q := by
  rw [ProbabilityTheory.rateGenerator_apply, sedGenerator_eq_tsum]

/-- Uniformized discrete-time Markov kernel on $\mathbb{N}^2$ associated with `sedRateKernel` at
rate $\Lambda = \lambda + \mu_1 + \mu_2$ when $\lambda, \mu_1, \mu_2 > 0$, and `Kernel.id`
otherwise. -/
noncomputable def sedUniformizedKernel (lam μ₁ μ₂ r : ℝ) : Kernel (ℕ × ℕ) (ℕ × ℕ) :=
  if h : 0 < lam ∧ 0 < μ₁ ∧ 0 < μ₂ then
    ProbabilityTheory.countableUniformizedKernel (sedRateKernel lam μ₁ μ₂ r)
      (totalRate lam μ₁ μ₂) (sedIsBoundedRateGenerator h.1 h.2.1 h.2.2 r)
  else Kernel.id

lemma sedUniformizedKernel_def (lam μ₁ μ₂ r : ℝ) : sedUniformizedKernel lam μ₁ μ₂ r =
    if h : 0 < lam ∧ 0 < μ₁ ∧ 0 < μ₂ then
      ProbabilityTheory.countableUniformizedKernel (sedRateKernel lam μ₁ μ₂ r)
        (totalRate lam μ₁ μ₂) (sedIsBoundedRateGenerator h.1 h.2.1 h.2.2 r)
    else Kernel.id := by rfl

lemma sedUniformizedKernel_of_pos {lam μ₁ μ₂ : ℝ} (hlam : 0 < lam) (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂)
    (r : ℝ) : sedUniformizedKernel lam μ₁ μ₂ r =
      ProbabilityTheory.countableUniformizedKernel (sedRateKernel lam μ₁ μ₂ r)
        (totalRate lam μ₁ μ₂) (sedIsBoundedRateGenerator hlam hμ₁ hμ₂ r) := by
  rw [sedUniformizedKernel_def]; split_ifs with h
  · rfl
  · exact absurd ⟨hlam, hμ₁, hμ₂⟩ h

/-- `sedUniformizedKernel lam μ₁ μ₂ r` is a Markov transition kernel for all real parameters. -/
instance instIsMarkovKernelSedUniformizedKernel (lam μ₁ μ₂ r : ℝ) :
    IsMarkovKernel (sedUniformizedKernel lam μ₁ μ₂ r) := by
  rw [sedUniformizedKernel_def]; split_ifs with h <;> infer_instance

lemma sedUniformizedKernel_apply_singleton {lam μ₁ μ₂ : ℝ} (hlam : 0 < lam) (hμ₁ : 0 < μ₁)
    (hμ₂ : 0 < μ₂) (r : ℝ) (q q' : ℕ × ℕ) :
    sedUniformizedKernel lam μ₁ μ₂ r q {q'} = ENNReal.ofReal
      (if q' = q then 1 - sedJumpRate lam μ₁ μ₂ q / totalRate lam μ₁ μ₂
       else sedRateKernel lam μ₁ μ₂ r q q' / totalRate lam μ₁ μ₂) := by
  rw [sedUniformizedKernel_of_pos hlam hμ₁ hμ₂ r,
    ProbabilityTheory.countableUniformizedKernel_apply_singleton,
    outgoingJumpRate_sedRateKernel_eq]
  congr 1; split_ifs <;> rfl

/-- Real singleton transition probabilities of `sedUniformizedKernel` under positive rates. -/
@[simp, grind =] theorem sedUniformizedKernel_real_singleton {lam μ₁ μ₂ : ℝ} (hlam : 0 < lam)
    (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) (r : ℝ) (q q' : ℕ × ℕ) :
    (sedUniformizedKernel lam μ₁ μ₂ r q).real {q'} =
      if q' = q then 1 - sedJumpRate lam μ₁ μ₂ q / totalRate lam μ₁ μ₂
      else sedRateKernel lam μ₁ μ₂ r q q' / totalRate lam μ₁ μ₂ := by
  rw [sedUniformizedKernel_of_pos hlam hμ₁ hμ₂ r,
    ProbabilityTheory.countableUniformizedKernel_real_singleton,
    outgoingJumpRate_sedRateKernel_eq]
  split_ifs <;> rfl

/-- One-step expectation of any function $V : \mathbb{N}^2 \to \mathbb{R}$ against
`sedUniformizedKernel` equals $V(q) + (\mathcal{L}_r V)(q) / \Lambda$. -/
theorem tsum_sedUniformizedKernel_real_mul {lam μ₁ μ₂ : ℝ} (hlam : 0 < lam) (hμ₁ : 0 < μ₁)
    (hμ₂ : 0 < μ₂) (r : ℝ) (V : ℕ × ℕ → ℝ) (q : ℕ × ℕ) :
    Summable (fun q' ↦ (sedUniformizedKernel lam μ₁ μ₂ r q).real {q'} * V q') ∧
      (∑' q', (sedUniformizedKernel lam μ₁ μ₂ r q).real {q'} * V q') =
        V q + sedGenerator lam μ₁ μ₂ r V q / totalRate lam μ₁ μ₂ := by
  have hΛ : lam + μ₁ + μ₂ ≠ 0 := (by positivity : 0 < lam + μ₁ + μ₂).ne'
  have hfun : (fun q' ↦ (sedUniformizedKernel lam μ₁ μ₂ r q).real {q'} * V q') =
      fun q' ↦ (if q' = q then (1 - sedJumpRate lam μ₁ μ₂ q / (lam + μ₁ + μ₂)) * V q else 0) +
        (sedRateKernel lam μ₁ μ₂ r q q' * V q') / (lam + μ₁ + μ₂) := by
    ext q'; rw [sedUniformizedKernel_real_singleton hlam hμ₁ hμ₂, totalRate_apply]
    split_ifs with h
    · subst h; simp [sedRateKernel_diag]
    · simp [div_mul_eq_mul_div]
  have hs := (hasSum_ite_eq q ((1 - sedJumpRate lam μ₁ μ₂ q / (lam + μ₁ + μ₂)) * V q)).add
    ((summable_sedRateKernel_mul lam μ₁ μ₂ r V q).hasSum.div_const (lam + μ₁ + μ₂))
  rw [← hfun] at hs
  refine ⟨hs.summable, hs.tsum_eq.trans ?_⟩
  rw [totalRate_apply, sedGenerator_eq_tsum]
  have hsub := (summable_sedRateKernel_mul lam μ₁ μ₂ r V q).tsum_sub
    ((summable_sedRateKernel lam μ₁ μ₂ r q).mul_right (V q))
  simp_rw [← mul_sub] at hsub
  rw [hsub, tsum_mul_right, tsum_sedRateKernel]
  field_simp; ring

/-! ### 2. Marked uniformized chain, queue process, entrance times, and renewal restart -/

/-- One-step state transition on $\mathbb{N}^2$ induced by an `EventMark` under $\mathrm{SED}(r)$
routing. -/
noncomputable def sedMarkStep (r : ℝ) (q : ℕ × ℕ) : EventMark → ℕ × ℕ
  | EventMark.arrival =>
      if sedDecision r q = Server.one then (q.1 + 1, q.2) else (q.1, q.2 + 1)
  | EventMark.serviceOne => (q.1 - 1, q.2)
  | EventMark.serviceTwo => (q.1, q.2 - 1)

lemma sedMarkStep_def (r : ℝ) (q : ℕ × ℕ) : sedMarkStep r q = fun m ↦ match m with
  | EventMark.arrival =>
      if sedDecision r q = Server.one then (q.1 + 1, q.2) else (q.1, q.2 + 1)
  | EventMark.serviceOne => (q.1 - 1, q.2)
  | EventMark.serviceTwo => (q.1, q.2 - 1) := by rfl

@[simp, grind =] lemma sedMarkStep_arrival (r : ℝ) (q : ℕ × ℕ) :
    sedMarkStep r q EventMark.arrival =
      if sedDecision r q = Server.one then (q.1 + 1, q.2) else (q.1, q.2 + 1) := by rfl

@[simp, grind =] lemma sedMarkStep_serviceOne (r : ℝ) (q : ℕ × ℕ) :
    sedMarkStep r q EventMark.serviceOne = (q.1 - 1, q.2) := by rfl

@[simp, grind =] lemma sedMarkStep_serviceTwo (r : ℝ) (q : ℕ × ℕ) :
    sedMarkStep r q EventMark.serviceTwo = (q.1, q.2 - 1) := by rfl

/-- Every uniformization mark changes the $\ell^1$ queue-length vector by at most $1$. -/
theorem stepDist_sedMarkStep_le_one (r : ℝ) (q : ℕ × ℕ) (m : EventMark) :
    Int.natAbs ((q.1 : ℤ) - (sedMarkStep r q m).1) +
      Int.natAbs ((q.2 : ℤ) - (sedMarkStep r q m).2) ≤ 1 := by
  cases m
  · rw [sedMarkStep_arrival]; split_ifs <;> dsimp only <;> omega
  · rw [sedMarkStep_serviceOne]; dsimp only; omega
  · rw [sedMarkStep_serviceTwo]; dsimp only; omega

/-- Pushing `eventMarkMeasure` forward along `sedMarkStep r q` recovers the row
`sedUniformizedKernel lam μ₁ μ₂ r q`. -/
theorem map_sedMarkStep_eventMarkMeasure {lam μ₁ μ₂ : ℝ} (hlam : 0 < lam) (hμ₁ : 0 < μ₁)
    (hμ₂ : 0 < μ₂) (r : ℝ) (q : ℕ × ℕ) :
    (eventMarkMeasure lam μ₁ μ₂).map (sedMarkStep r q) =
      sedUniformizedKernel lam μ₁ μ₂ r q := by
  refine Measure.ext_of_singleton fun q' ↦ ?_
  have hm : Measurable (sedMarkStep r q) := measurable_of_countable _
  have hreal : ((eventMarkMeasure lam μ₁ μ₂).map (sedMarkStep r q)).real {q'} =
      (sedUniformizedKernel lam μ₁ μ₂ r q).real {q'} := by
    rw [Measure.real_def, Measure.map_apply hm (measurableSet_singleton q'),
      show sedMarkStep r q ⁻¹' {q'} =
        ↑(Finset.univ.filter fun m : EventMark ↦ sedMarkStep r q m = q') by ext m; simp,
      ← sum_measure_singleton, ENNReal.toReal_sum fun _ _ ↦ measure_ne_top _ _]
    simp_rw [← Measure.real_def, eventMarkMeasure_real_singleton hlam hμ₁ hμ₂,
      Finset.sum_filter, show (Finset.univ : Finset EventMark) =
        {EventMark.arrival, EventMark.serviceOne, EventMark.serviceTwo} from rfl]
    simp only [Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, or_self, not_false_eq_true,
      Finset.sum_insert, Finset.sum_singleton, eventMarkWeight_arrival, eventMarkWeight_serviceOne,
      eventMarkWeight_serviceTwo, sedUniformizedKernel_real_singleton hlam hμ₁ hμ₂]
    rcases q with ⟨a, b⟩; rcases q' with ⟨a', b'⟩
    have hΛ : lam + μ₁ + μ₂ ≠ 0 := (by positivity : 0 < lam + μ₁ + μ₂).ne'
    have hJR (z : ℕ × ℕ) : sedJumpRate lam μ₁ μ₂ z =
        lam + (if 0 < z.1 then μ₁ else 0) + (if 0 < z.2 then μ₂ else 0) := rfl
    have hRK (z z' : ℕ × ℕ) : sedRateKernel lam μ₁ μ₂ r z z' =
        if r ≤ ((z.2 : ℝ) + 1) / ((z.1 : ℝ) + 1) ∧ z' = (z.1 + 1, z.2) then lam
        else if ((z.2 : ℝ) + 1) / ((z.1 : ℝ) + 1) < r ∧ z' = (z.1, z.2 + 1) then lam
        else if 0 < z.1 ∧ z' = (z.1 - 1, z.2) then μ₁
        else if 0 < z.2 ∧ z' = (z.1, z.2 - 1) then μ₂ else 0 := rfl
    simp only [sedMarkStep_arrival, sedMarkStep_serviceOne, sedMarkStep_serviceTwo,
      sedDecision_eq_one_iff, hJR, hRK, totalRate_apply]
    by_cases hdec : r ≤ ((b : ℝ) + 1) / ((a : ℝ) + 1)
    · simp only [hdec, not_lt.mpr hdec, ↓reduceIte, false_and, true_and, Prod.mk.injEq]
      split_ifs <;> first | omega | (field_simp; ring)
    · simp only [hdec, not_le.mp hdec, ↓reduceIte, false_and, true_and, Prod.mk.injEq]
      split_ifs <;> first | omega | (field_simp; ring)
  rw [← ENNReal.ofReal_toReal (measure_ne_top _ {q'}),
    ← ENNReal.ofReal_toReal (measure_ne_top (sedUniformizedKernel lam μ₁ μ₂ r q) {q'})]
  exact congrArg ENNReal.ofReal hreal

/-- Marked discrete-epoch queue-length chain on `SystemSample` under $\mathrm{SED}(r)$ starting
at $q_0 \in \mathbb{N}^2$. -/
noncomputable def sedEpochChain (r : ℝ) (q₀ : ℕ × ℕ) : ℕ → SystemSample → ℕ × ℕ
  | 0, _ => q₀
  | n + 1, ω => sedMarkStep r (sedEpochChain r q₀ n ω) (epochMark n ω)

lemma sedEpochChain_def (r : ℝ) (q₀ : ℕ × ℕ) : sedEpochChain r q₀ = fun n ω ↦ match n with
  | 0 => q₀
  | m + 1 => sedMarkStep r (sedEpochChain r q₀ m ω) (epochMark m ω) := by
  ext (_ | _) _ <;> rfl

@[simp, grind =] lemma sedEpochChain_zero (r : ℝ) (q₀ : ℕ × ℕ) (ω : SystemSample) :
    sedEpochChain r q₀ 0 ω = q₀ := by rfl

@[simp, grind =] lemma sedEpochChain_succ (r : ℝ) (q₀ : ℕ × ℕ) (n : ℕ) (ω : SystemSample) :
    sedEpochChain r q₀ (n + 1) ω = sedMarkStep r (sedEpochChain r q₀ n ω) (epochMark n ω) := by rfl

/-- Sample-shift cocycle identity for `sedEpochChain` along `shiftSample`. -/
theorem sedEpochChain_shiftSample (r : ℝ) (q₀ : ℕ × ℕ) (k n : ℕ) (ω : SystemSample) :
    sedEpochChain r q₀ (k + n) ω =
      sedEpochChain r (sedEpochChain r q₀ k ω) n (shiftSample k ω) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.add_succ, sedEpochChain_succ, ih, sedEpochChain_succ, epochMark_shiftSample]

lemma sum_sedEpochChain_le (r : ℝ) (q₀ : ℕ × ℕ) (n : ℕ) (ω : SystemSample) :
    (sedEpochChain r q₀ n ω).1 + (sedEpochChain r q₀ n ω).2 ≤ q₀.1 + q₀.2 + n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hstep := stepDist_sedMarkStep_le_one r (sedEpochChain r q₀ n ω) (epochMark n ω)
    rw [sedEpochChain_succ]; omega

private noncomputable def sedFoldMarks (r : ℝ) (q₀ : ℕ × ℕ) :
    ∀ {n : ℕ}, (Fin n → EventMark) → ℕ × ℕ
  | 0, _ => q₀
  | n + 1, w => sedMarkStep r (sedFoldMarks r q₀ (fun i : Fin n ↦ w i.castSucc)) (w (Fin.last n))

private lemma sedEpochChain_eq_sedFoldMarks (r : ℝ) (q₀ : ℕ × ℕ) (n : ℕ) (ω : SystemSample) :
    sedEpochChain r q₀ n ω = sedFoldMarks r q₀ (fun i : Fin n ↦ epochMark i.1 ω) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sedEpochChain_succ, ih]; rfl

lemma measurable_sedEpochChain_epochFiltration (r : ℝ) (q₀ : ℕ × ℕ) (n : ℕ) :
    Measurable[epochFiltration n] (sedEpochChain r q₀ n) := by
  rw [show sedEpochChain r q₀ n = sedFoldMarks r q₀ ∘ fun ω (i : Fin n) ↦ epochMark i.1 ω from
    funext (sedEpochChain_eq_sedFoldMarks r q₀ n)]
  exact (measurable_of_countable _).comp
    (@measurable_pi_iff SystemSample (Fin n) (fun _ ↦ EventMark) (epochFiltration n) _ _ |>.mpr
      fun i ↦ measurable_epochMark_of_lt i.2)

lemma measurable_sedEpochChain (r : ℝ) (q₀ : ℕ × ℕ) (n : ℕ) :
    Measurable (sedEpochChain r q₀ n) :=
  (measurable_sedEpochChain_epochFiltration r q₀ n).mono (epochFiltration.le n) le_rfl

/-- Under positive rates, the entire waiting-time sequence `epochDelta` is independent of the
entire discrete-epoch queue chain `sedEpochChain r q₀`. -/
theorem indepFun_epochDelta_sedEpochChain {lam μ₁ μ₂ : ℝ} (hlam : 0 < lam) (hμ₁ : 0 < μ₁)
    (hμ₂ : 0 < μ₂) (r : ℝ) (q₀ : ℕ × ℕ) :
    IndepFun (fun ω n ↦ epochDelta n ω) (fun ω n ↦ sedEpochChain r q₀ n ω)
      (systemMeasure lam μ₁ μ₂) := by
  let chainFromMarks : (ℕ → EventMark) → ℕ → ℕ × ℕ :=
    fun y n ↦ sedFoldMarks r q₀ (fun i : Fin n ↦ y i.1)
  have hm : Measurable chainFromMarks := Measurable.of_eval fun n ↦
    (measurable_of_countable (sedFoldMarks r q₀)).comp
      (Measurable.of_eval fun i : Fin n ↦ measurable_pi_apply i.1)
  have heq : (fun ω n ↦ sedEpochChain r q₀ n ω) = chainFromMarks ∘ fun ω k ↦ epochMark k ω :=
    funext fun ω ↦ funext fun n ↦ sedEpochChain_eq_sedFoldMarks r q₀ n ω
  rw [heq]; exact (indepFun_epochDelta_epochMark hlam hμ₁ hμ₂).comp measurable_id hm

/-- Under positive rates, `sedEpochChain r q₀` has path law
`markovChainLaw (Measure.dirac q₀) (sedUniformizedKernel lam μ₁ μ₂ r)`. -/
theorem hasLaw_sedEpochChain {lam μ₁ μ₂ : ℝ} (hlam : 0 < lam) (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂)
    (r : ℝ) (q₀ : ℕ × ℕ) :
    HasLaw (fun ω n ↦ sedEpochChain r q₀ n ω)
      (TauCeti.Probability.markovChainLaw (Measure.dirac q₀) (sedUniformizedKernel lam μ₁ μ₂ r))
      (systemMeasure lam μ₁ μ₂) := by
  let P := systemMeasure lam μ₁ μ₂
  let κ := sedUniformizedKernel lam μ₁ μ₂ r
  let Y := sedEpochChain r q₀
  rw [TauCeti.Probability.hasLaw_markovChainLaw_iff_prefixLaw_singleton
    (Measure.dirac q₀) κ (fun n ↦ (measurable_sedEpochChain r q₀ n).aemeasurable)]
  intro n
  induction n with
  | zero =>
    intro w
    rw [TauCeti.Probability.prefixLaw_def, TauCeti.Probability.blockLaw_def,
      Measure.map_apply (Measurable.of_eval fun i : Fin 1 ↦ measurable_sedEpochChain r q₀ i.1)
        (measurableSet_singleton w), Fin.prod_univ_zero, mul_one]
    by_cases hw : w 0 = q₀
    · have huniv : (fun ω (i : Fin 1) ↦ Y i.1 ω) ⁻¹' {w} = univ := by
        ext ω; simp only [mem_preimage, mem_singleton_iff, mem_univ, iff_true]
        refine funext fun i ↦ ?_; fin_cases i; exact hw.symm
      rw [huniv, measure_univ, Measure.dirac_apply' _ (measurableSet_singleton _),
        Set.indicator_of_mem (Set.mem_singleton_iff.mpr hw.symm), Pi.one_apply]
    · have hemp : (fun ω (i : Fin 1) ↦ Y i.1 ω) ⁻¹' {w} = ∅ := by
        ext ω; simp only [mem_preimage, mem_singleton_iff, mem_empty_iff_false, iff_false]
        intro h; exact hw (congrFun h 0).symm
      rw [hemp, measure_empty, Measure.dirac_apply' _ (measurableSet_singleton _),
        Set.indicator_of_notMem (mt Set.mem_singleton_iff.mp (Ne.symm hw))]
  | succ n ih =>
    intro w
    let w' : Fin (n + 1) → ℕ × ℕ := fun i ↦ w i.castSucc
    have hpre_f : Measurable[epochFiltration n] (fun ω (i : Fin (n + 1)) ↦ Y i.1 ω) :=
      @measurable_pi_iff SystemSample (Fin (n + 1)) (fun _ ↦ ℕ × ℕ) (epochFiltration n) _ _ |>.mpr
        fun i ↦ (measurable_sedEpochChain_epochFiltration r q₀ i.1).mono
          (epochFiltration.mono (Nat.lt_succ_iff.mp i.2)) le_rfl
    have hE₁ : MeasurableSet[epochFiltration n] ((fun ω (i : Fin (n + 1)) ↦ Y i.1 ω) ⁻¹' {w'}) :=
      hpre_f (measurableSet_singleton w')
    let stepSet : Set SystemSample :=
      (sedMarkStep r (w' (Fin.last n)) ∘ epochMark 0) ⁻¹' {w (Fin.last (n + 1))}
    have hstep_m : MeasurableSet stepSet :=
      ((measurable_of_countable _).comp (measurable_epochMark 0)) (measurableSet_singleton _)
    have hsplit : (fun ω (i : Fin (n + 2)) ↦ Y i.1 ω) ⁻¹' {w} =
        ((fun ω (i : Fin (n + 1)) ↦ Y i.1 ω) ⁻¹' {w'}) ∩ (shiftSample n ⁻¹' stepSet) := by
      ext ω; simp only [mem_preimage, mem_singleton_iff, mem_inter_iff, stepSet,
        Function.comp_apply, epochMark_shiftSample, add_zero]
      refine ⟨fun h ↦ ⟨funext fun i ↦ congrFun h i.castSucc, ?_⟩, fun ⟨h1, h2⟩ ↦ ?_⟩
      · have hlast := congrFun h (Fin.last (n + 1))
        have hn : Y n ω = w' (Fin.last n) := congrFun h (Fin.last n).castSucc
        simpa only [Fin.val_last, Y, sedEpochChain_succ, hn] using hlast
      · refine funext fun i ↦ Fin.lastCases ?_ (fun j ↦ congrFun h1 j) i
        have hn : Y n ω = w' (Fin.last n) := congrFun h1 (Fin.last n)
        simpa only [Fin.val_last, Y, sedEpochChain_succ, hn] using h2
    have hind := (Indep_iff _ _ P).mp (indep_epochFiltration_shiftSample hlam hμ₁ hμ₂ n)
      _ (shiftSample n ⁻¹' stepSet) hE₁ ⟨stepSet, hstep_m, rfl⟩
    have hmp : P (shiftSample n ⁻¹' stepSet) = κ (w' (Fin.last n)) {w (Fin.last (n + 1))} := by
      rw [← Measure.map_apply (measurable_shiftSample n) hstep_m,
        (measurePreserving_shiftSample hlam hμ₁ hμ₂ n).map_eq,
        show stepSet = epochMark 0 ⁻¹' (sedMarkStep r (w' (Fin.last n)) ⁻¹'
          {w (Fin.last (n + 1))}) from rfl,
        ← Measure.map_apply (measurable_epochMark 0)
          ((measurable_of_countable _) (measurableSet_singleton _)),
        (hasLaw_epochMark hlam hμ₁ hμ₂ 0).map_eq,
        ← Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _),
        map_sedMarkStep_eventMarkMeasure hlam hμ₁ hμ₂ r]
    rw [TauCeti.Probability.prefixLaw_def, TauCeti.Probability.blockLaw_def,
      Measure.map_apply (Measurable.of_eval fun i : Fin (n + 2) ↦ measurable_sedEpochChain r q₀ i.1)
        (measurableSet_singleton w), hsplit, hind, hmp]
    have hprev : P ((fun ω (i : Fin (n + 1)) ↦ Y i.1 ω) ⁻¹' {w'}) =
        TauCeti.Probability.prefixLaw P Y (n + 1) {w'} := by
      rw [TauCeti.Probability.prefixLaw_def, TauCeti.Probability.blockLaw_def,
        Measure.map_apply (Measurable.of_eval fun i : Fin (n + 1) ↦
          measurable_sedEpochChain r q₀ i.1) (measurableSet_singleton w')]
    rw [hprev, ih w', Fin.prod_univ_castSucc]
    simp only [w', Fin.castSucc_zero, Fin.succ_last, mul_assoc]
    rfl

/-- Continuous-time non-explosive queue-length process $Q_r^{\mathrm{SED}}(t)$ on `SystemSample`
started at $q_0 \in \mathbb{N}^2$. -/
noncomputable def sedQueueProcess (r : ℝ) (q₀ : ℕ × ℕ) : ℝ≥0 → SystemSample → ℕ × ℕ :=
  ProbabilityTheory.countableUniformizedProcess q₀ epochDelta (sedEpochChain r q₀)

lemma sedQueueProcess_def (r : ℝ) (q₀ : ℕ × ℕ) :
    sedQueueProcess r q₀ =
      ProbabilityTheory.countableUniformizedProcess q₀ epochDelta (sedEpochChain r q₀) := by rfl

@[grind =] lemma sedQueueProcess_apply (r : ℝ) (q₀ : ℕ × ℕ) (t : ℝ≥0) (ω : SystemSample) :
    sedQueueProcess r q₀ t ω =
      ProbabilityTheory.countableUniformizedProcess q₀ epochDelta (sedEpochChain r q₀) t ω := by rfl

lemma sedQueueProcess_of_tendsto (r : ℝ) (q₀ : ℕ × ℕ) {ω : SystemSample}
    (hω : Tendsto (fun n ↦ epochTime n ω) atTop atTop) (t : ℝ≥0) :
    sedQueueProcess r q₀ t ω = sedEpochChain r q₀ (epochCount t ω) ω := by
  have hω' : Tendsto (fun n ↦ TauCeti.Probability.arrival epochDelta n ω) atTop atTop := by
    simpa only [epochTime_def] using hω
  rw [sedQueueProcess_apply, epochCount_apply]
  exact ProbabilityTheory.countableUniformizedProcess_of_tendsto q₀ (sedEpochChain r q₀) hω' t

lemma sedQueueProcess_zero_of_pos (r : ℝ) (q₀ : ℕ × ℕ) {ω : SystemSample}
    (h0 : 0 < epochDelta 0 ω) : sedQueueProcess r q₀ 0 ω = q₀ := by
  rw [sedQueueProcess_apply]
  by_cases hω : Tendsto (fun n ↦ TauCeti.Probability.arrival epochDelta n ω) atTop atTop
  · exact ProbabilityTheory.countableUniformizedProcess_zero_of_tendsto q₀ (sedEpochChain r q₀) hω
      h0
  · exact ProbabilityTheory.countableUniformizedProcess_of_not_tendsto q₀ (sedEpochChain r q₀) hω 0

lemma sedQueueProcess_epochTime (r : ℝ) (q₀ : ℕ × ℕ) {ω : SystemSample}
    (hpos : ∀ k, 0 < epochDelta k ω) (hω : Tendsto (fun n ↦ epochTime n ω) atTop atTop) (n : ℕ) :
    sedQueueProcess r q₀ (epochTime n ω) ω = sedEpochChain r q₀ n ω := by
  rw [sedQueueProcess_of_tendsto r q₀ hω, (epochCount_eq_iff hω).mpr
    ⟨le_rfl, by rw [epochTime_succ]; exact lt_add_of_pos_right _ (hpos n)⟩]

lemma measurable_sedQueueProcess (r : ℝ) (q₀ : ℕ × ℕ) (t : ℝ≥0) :
    Measurable (sedQueueProcess r q₀ t) :=
  ProbabilityTheory.measurable_countableUniformizedProcess q₀ measurable_epochDelta
    (measurable_sedEpochChain r q₀) t

lemma stronglyMeasurable_sedQueueProcess (r : ℝ) (q₀ : ℕ × ℕ) (t : ℝ≥0) :
    StronglyMeasurable (sedQueueProcess r q₀ t) :=
  ProbabilityTheory.stronglyMeasurable_countableUniformizedProcess q₀ measurable_epochDelta
    (measurable_sedEpochChain r q₀) t

/-- Raw natural filtration of the continuous-time queue process `sedQueueProcess r q₀`. -/
noncomputable abbrev sedNaturalFiltration (r : ℝ) (q₀ : ℕ × ℕ) :
    Filtration ℝ≥0 (inferInstance : MeasurableSpace SystemSample) :=
  Filtration.natural (sedQueueProcess r q₀) (stronglyMeasurable_sedQueueProcess r q₀)

lemma sedNaturalFiltration_eq (r : ℝ) (q₀ : ℕ × ℕ) :
    sedNaturalFiltration r q₀ =
      Filtration.natural
        (ProbabilityTheory.countableUniformizedProcess q₀ epochDelta (sedEpochChain r q₀))
        (ProbabilityTheory.stronglyMeasurable_countableUniformizedProcess q₀ measurable_epochDelta
          (measurable_sedEpochChain r q₀)) := by
  rfl

/-- Continuous-time first entrance time $T_{\mathcal{A}} = \inf\{t \ge 0 : Q_r^{\mathrm{SED}}(t) \in
\mathcal{A}\}$ of `sedQueueProcess r q₀` into $A \subseteq \mathbb{N}^2$. -/
noncomputable def sedEntranceTime (r : ℝ) (q₀ : ℕ × ℕ) (A : Set (ℕ × ℕ)) (ω : SystemSample) :
    WithTop ℝ≥0 :=
  hittingAfter (sedQueueProcess r q₀) A 0 ω

lemma sedEntranceTime_def (r : ℝ) (q₀ : ℕ × ℕ) (A : Set (ℕ × ℕ)) :
    sedEntranceTime r q₀ A = hittingAfter (sedQueueProcess r q₀) A 0 := by rfl

@[simp, grind =] lemma sedEntranceTime_apply (r : ℝ) (q₀ : ℕ × ℕ) (A : Set (ℕ × ℕ))
    (ω : SystemSample) :
    sedEntranceTime r q₀ A ω = hittingAfter (sedQueueProcess r q₀) A 0 ω := by rfl

lemma sedQueueProcess_sedEntranceTime_mem (r : ℝ) (q₀ : ℕ × ℕ) (A : Set (ℕ × ℕ))
    {ω : SystemSample} (hfin : sedEntranceTime r q₀ A ω ≠ ⊤) :
    sedQueueProcess r q₀ ((sedEntranceTime r q₀ A ω).untopD 0) ω ∈ A := by
  rw [sedEntranceTime_apply, sedQueueProcess_def] at hfin ⊢
  exact ProbabilityTheory.countableUniformizedProcess_hittingAfter_mem q₀ epochDelta
    (sedEpochChain r q₀) A hfin

/-- `sedEntranceTime r q₀ A` is a stopping time with respect to `sedNaturalFiltration r q₀`. -/
theorem isStoppingTime_sedEntranceTime (r : ℝ) (q₀ : ℕ × ℕ) (A : Set (ℕ × ℕ)) :
    IsStoppingTime (sedNaturalFiltration r q₀) (sedEntranceTime r q₀ A) :=
  ProbabilityTheory.isStoppingTime_hittingAfter_countableUniformizedProcess q₀ measurable_epochDelta
    (measurable_sedEpochChain r q₀) A

/-- Discrete-epoch first entrance step of `sedEpochChain r q₀` into $A \subseteq \mathbb{N}^2$. -/
noncomputable def sedEpochEntrance (r : ℝ) (q₀ : ℕ × ℕ) (A : Set (ℕ × ℕ)) (ω : SystemSample) :
    WithTop ℕ :=
  hittingAfter (sedEpochChain r q₀) A 0 ω

lemma sedEpochEntrance_def (r : ℝ) (q₀ : ℕ × ℕ) (A : Set (ℕ × ℕ)) :
    sedEpochEntrance r q₀ A = hittingAfter (sedEpochChain r q₀) A 0 := by rfl

@[simp, grind =] lemma sedEpochEntrance_apply (r : ℝ) (q₀ : ℕ × ℕ) (A : Set (ℕ × ℕ))
    (ω : SystemSample) :
    sedEpochEntrance r q₀ A ω = hittingAfter (sedEpochChain r q₀) A 0 ω := by rfl

/-- `sedEpochEntrance r q₀ A` is a stopping time with respect to `epochFiltration`. -/
theorem isStoppingTime_sedEpochEntrance (r : ℝ) (q₀ : ℕ × ℕ) (A : Set (ℕ × ℕ)) :
    IsStoppingTime epochFiltration (sedEpochEntrance r q₀ A) := by
  intro i
  have heq : {ω | sedEpochEntrance r q₀ A ω ≤ WithTop.some i} =
      ⋃ j ∈ Finset.Iic i, sedEpochChain r q₀ j ⁻¹' A := by
    ext ω; simp only [mem_ofPred_eq, mem_iUnion, Finset.mem_Iic, mem_preimage,
      sedEpochEntrance_apply, show (0 : ℕ) = ⊥ from rfl, hittingAfter_bot_le_iff, exists_prop]
  rw [heq]
  exact MeasurableSet.iUnion fun j ↦ MeasurableSet.iUnion fun hj ↦
    epochFiltration.mono (Finset.mem_Iic.mp hj) _
      (measurable_sedEpochChain_epochFiltration r q₀ j .of_discrete)

/-- Under positive rates, almost every sample path has strictly positive inter-epoch waiting times
and diverging cumulative epoch times. -/
theorem ae_epochDelta_pos_and_tendsto {lam μ₁ μ₂ : ℝ} (hlam : 0 < lam) (hμ₁ : 0 < μ₁)
    (hμ₂ : 0 < μ₂) : ∀ᵐ ω ∂(systemMeasure lam μ₁ μ₂),
      (∀ k, 0 < epochDelta k ω) ∧ Tendsto (fun n ↦ epochTime n ω) atTop atTop :=
  (ae_all_iff.mpr (ae_epochDelta_pos hlam hμ₁ hμ₂)).and
    (ae_tendsto_epochTime_atTop hlam hμ₁ hμ₂)

/-- On non-explosive paths with strictly positive holding times, `sedEntranceTime` is finite if and
only if `sedEpochEntrance` is finite. -/
theorem sedEntranceTime_ne_top_iff_sedEpochEntrance_ne_top (r : ℝ) (q₀ : ℕ × ℕ)
    (A : Set (ℕ × ℕ)) {ω : SystemSample} (hpos : ∀ k, 0 < epochDelta k ω)
    (hω : Tendsto (fun n ↦ epochTime n ω) atTop atTop) :
    sedEntranceTime r q₀ A ω ≠ ⊤ ↔ sedEpochEntrance r q₀ A ω ≠ ⊤ := by
  refine not_congr ?_
  rw [sedEntranceTime_apply, sedEpochEntrance_apply, hittingAfter_eq_top_iff,
    hittingAfter_eq_top_iff]
  refine ⟨fun h n _ ↦ ?_, fun h t _ ↦ ?_⟩
  · simpa only [sedQueueProcess_epochTime r q₀ hpos hω n] using h (epochTime n ω) zero_le
  · simpa only [sedQueueProcess_of_tendsto r q₀ hω t] using h (epochCount t ω) (Nat.zero_le _)

/-- On non-explosive paths with strictly positive holding times, when `sedEpochEntrance` equals
`n`, `sedEntranceTime` equals `epochTime n` and the stopped state equals `sedEpochChain r q₀ n`. -/
theorem sedEntranceTime_eq_epochTime_of_sedEpochEntrance_eq (r : ℝ) (q₀ : ℕ × ℕ)
    (A : Set (ℕ × ℕ)) {n : ℕ} {ω : SystemSample} (hpos : ∀ k, 0 < epochDelta k ω)
    (hω : Tendsto (fun n ↦ epochTime n ω) atTop atTop)
    (hn : sedEpochEntrance r q₀ A ω = WithTop.some n) :
    sedEntranceTime r q₀ A ω = (epochTime n ω : WithTop ℝ≥0) ∧
      sedQueueProcess r q₀ ((sedEntranceTime r q₀ A ω).untopD 0) ω = sedEpochChain r q₀ n ω := by
  have hmem : sedEpochChain r q₀ n ω ∈ A := by
    have hm := hittingAfter_mem_set_of_ne_top
      (show hittingAfter (sedEpochChain r q₀) A 0 ω ≠ ⊤ by
        rw [← sedEpochEntrance_apply, hn]; exact WithTop.coe_ne_top)
    rwa [← sedEpochEntrance_apply, show (sedEpochEntrance r q₀ A ω).untopA = n by
      rw [hn]; rfl] at hm
  have hle : sedEntranceTime r q₀ A ω ≤ (epochTime n ω : WithTop ℝ≥0) :=
    hittingAfter_le_of_mem (u := sedQueueProcess r q₀) (s := A) zero_le
      (by rwa [sedQueueProcess_epochTime r q₀ hpos hω n])
  have hge : (epochTime n ω : WithTop ℝ≥0) ≤ sedEntranceTime r q₀ A ω := by
    by_contra hlt; rw [not_le, sedEntranceTime_apply, hittingAfter_lt_iff] at hlt
    obtain ⟨t, ⟨-, ht_lt⟩, htA⟩ := hlt
    rw [sedQueueProcess_of_tendsto r q₀ hω t] at htA
    have hnot : ¬ (epochCount t ω < n) := fun hlt_n ↦
      notMem_of_lt_hittingAfter
        (by rw [← sedEpochEntrance_apply, hn]; exact WithTop.coe_lt_coe.mpr hlt_n)
        (Nat.zero_le _) htA
    exact not_le_of_gt ht_lt ((le_epochCount_iff hω).mp (not_lt.mp hnot))
  have heq := le_antisymm hle hge
  exact ⟨heq, by rw [heq, WithTop.untopD_coe, sedQueueProcess_epochTime r q₀ hpos hω n]⟩

lemma sedEpochChain_add_eq_restartSample (r : ℝ) (q₀ : ℕ × ℕ) (s : ℝ≥0) (m : ℕ)
    (ω : SystemSample) :
    sedEpochChain r q₀ (epochCount s ω + m) ω =
      sedEpochChain r (sedEpochChain r q₀ (epochCount s ω) ω) m (restartSample s ω) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.add_succ, sedEpochChain_succ, ih, sedEpochChain_succ, epochMark_restartSample]

/-- Deterministic-time continuous renewal-restart cocycle identity for `sedQueueProcess` on
non-explosive sample paths. -/
theorem sedQueueProcess_add_eq_restartSample (r : ℝ) (q₀ : ℕ × ℕ) {ω : SystemSample}
    (hω : Tendsto (fun n ↦ epochTime n ω) atTop atTop) (s u : ℝ≥0) :
    sedQueueProcess r q₀ (s + u) ω =
      sedQueueProcess r (sedQueueProcess r q₀ s ω) u (restartSample s ω) := by
  rw [sedQueueProcess_of_tendsto r q₀ hω (s + u), sedQueueProcess_of_tendsto r q₀ hω s,
    sedQueueProcess_of_tendsto r _ (tendsto_epochTime_restartSample hω s) u,
    epochCount_restartSample hω s u, ← sedEpochChain_add_eq_restartSample,
    Nat.add_sub_of_le (monotone_epochCount ω le_self_add)]

/-- On non-explosive positive-holding-time paths, `(s : WithTop ℝ≥0) < sedEntranceTime r q₀ A ω`
holds if and only if no epoch state through `epochCount s ω` has entered $A$. -/
theorem lt_sedEntranceTime_iff (r : ℝ) (q₀ : ℕ × ℕ) (A : Set (ℕ × ℕ)) (s : ℝ≥0)
    {ω : SystemSample} (hpos : ∀ k, 0 < epochDelta k ω)
    (hω : Tendsto (fun n ↦ epochTime n ω) atTop atTop) :
    (s : WithTop ℝ≥0) < sedEntranceTime r q₀ A ω ↔
      ∀ m ≤ epochCount s ω, sedEpochChain r q₀ m ω ∉ A := by
  refine ⟨fun hlt m hm hmem ↦ ?_, fun hall ↦ ?_⟩
  · have hle := hittingAfter_le_of_mem (u := sedQueueProcess r q₀) (s := A)
      (n := (0 : ℝ≥0)) (i := epochTime m ω) zero_le
      (by rwa [sedQueueProcess_epochTime r q₀ hpos hω m])
    exact not_le_of_gt hlt (hle.trans (WithTop.coe_le_coe.mpr ((le_epochCount_iff hω).mp hm)))
  · refine lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (lt_epochTime_epochCount_succ hω s)) ?_
    by_contra hlt; rw [not_le, sedEntranceTime_apply, hittingAfter_lt_iff] at hlt
    obtain ⟨u, ⟨-, hu_lt⟩, huA⟩ := hlt
    rw [sedQueueProcess_of_tendsto r q₀ hω u] at huA
    have hm_le : epochCount u ω ≤ epochCount s ω := by
      by_contra hgt
      exact not_le_of_gt hu_lt ((le_epochCount_iff hω).mp (Nat.succ_le_of_lt (not_le.mp hgt)))
    exact hall (epochCount u ω) hm_le huA

private lemma measurable_of_markedCount {β : Type*} [MeasurableSpace β]
    (g : (Σ k : ℕ, Fin k → EventMark) → β) : Measurable g :=
  fun _ hE ↦ MeasurableSpace.measurableSet_iInf.mpr fun k ↦
    (measurable_of_countable fun w : Fin k → EventMark ↦ g ⟨k, w⟩) hE

/-- `sedEpochChain r q₀ (epochCount u ω) ω` is `continuousFiltration s`-measurable for $u \le s$. -/
lemma measurable_sedEpochChain_epochCount_continuousFiltration (r : ℝ) (q₀ : ℕ × ℕ) {u s : ℝ≥0}
    (hus : u ≤ s) : Measurable[continuousFiltration s]
      (fun ω ↦ sedEpochChain r q₀ (epochCount u ω) ω) := by
  let evalState : (Σ k : ℕ, Fin k → EventMark) → ℕ × ℕ := fun nw ↦ sedFoldMarks r q₀ nw.2
  have heq : (fun ω ↦ sedEpochChain r q₀ (epochCount u ω) ω) = evalState ∘ markedCount u :=
    funext fun ω ↦ by
      rw [Function.comp_apply, markedCount_def]
      exact sedEpochChain_eq_sedFoldMarks r q₀ (epochCount u ω) ω
  rw [heq]; exact (measurable_of_markedCount evalState).comp
    (measurable_markedCount_continuousFiltration hus)

/-- The pre-entrance discrete event `{ω | ∀ m ≤ epochCount u ω, sedEpochChain r q₀ m ω ∉ A}` belongs
to `continuousFiltration s` for every $u \le s$. -/
lemma measurableSet_forall_le_epochCount_notMem_continuousFiltration (r : ℝ) (q₀ : ℕ × ℕ)
    (A : Set (ℕ × ℕ)) {u s : ℝ≥0} (hus : u ≤ s) :
    MeasurableSet[continuousFiltration s]
      {ω | ∀ m ≤ epochCount u ω, sedEpochChain r q₀ m ω ∉ A} := by
  let indFn : (Σ k : ℕ, Fin k → EventMark) → Prop :=
    fun nw ↦ ∀ m (hm : m ≤ nw.1),
      sedFoldMarks r q₀ (fun i : Fin m ↦ nw.2 ⟨i.1, lt_of_lt_of_le i.2 hm⟩) ∉ A
  have hS : MeasurableSet {nw | indFn nw} :=
    MeasurableSpace.measurableSet_iInf.mpr fun k ↦
      @MeasurableSet.of_discrete (Fin k → EventMark) _ _ {w | indFn ⟨k, w⟩}
  have heq : {ω | ∀ m ≤ epochCount u ω, sedEpochChain r q₀ m ω ∉ A} =
      markedCount u ⁻¹' {nw | indFn nw} := by
    ext ω; simp only [mem_ofPred_eq, mem_preimage, indFn, markedCount_def]
    refine forall_congr' fun m ↦ ⟨fun h hm ↦ ?_, fun h hm ↦ ?_⟩
    · simpa only [sedEpochChain_eq_sedFoldMarks r q₀ m ω] using h hm
    · simpa only [sedEpochChain_eq_sedFoldMarks r q₀ m ω] using h hm
  rw [heq]; exact measurable_markedCount_continuousFiltration hus hS

/-- Restricted pushforward of `systemMeasure` under `restartSample s` on any event in
`continuousFiltration s`. -/
theorem map_restartSample_restrict_eq {lam μ₁ μ₂ : ℝ} (hlam : 0 < lam) (hμ₁ : 0 < μ₁)
    (hμ₂ : 0 < μ₂) (s : ℝ≥0) {E : Set SystemSample} (hE : MeasurableSet[continuousFiltration s] E) :
    ((systemMeasure lam μ₁ μ₂).restrict E).map (restartSample s) =
      systemMeasure lam μ₁ μ₂ E • systemMeasure lam μ₁ μ₂ := by
  refine Measure.ext fun B hB ↦ ?_
  rw [Measure.map_apply (measurable_restartSample s) hB,
    Measure.restrict_apply (measurable_restartSample s hB), Set.inter_comm,
    measure_inter_preimage_restartSample hlam hμ₁ hμ₂ s hE hB, smul_apply, smul_eq_mul]

/-- Residual first-entrance decomposition at deterministic time $s$ on non-explosive paths when
$(s : \mathrm{WithTop}\,\mathbb{R}_{\ge 0}) < T_A(\omega)$. -/
theorem sedEntranceTime_eq_add_restartSample (r : ℝ) (q₀ : ℕ × ℕ) (A : Set (ℕ × ℕ)) (s : ℝ≥0)
    {ω : SystemSample} (hω : Tendsto (fun n ↦ epochTime n ω) atTop atTop)
    (hlt : (s : WithTop ℝ≥0) < sedEntranceTime r q₀ A ω) :
    sedEntranceTime r q₀ A ω = (s : WithTop ℝ≥0) +
      sedEntranceTime r (sedQueueProcess r q₀ s ω) A (restartSample s ω) := by
  let q_s := sedQueueProcess r q₀ s ω
  cases hT : sedEntranceTime r q₀ A ω with
  | top =>
    have hr : sedEntranceTime r q_s A (restartSample s ω) = ⊤ := by
      rw [sedEntranceTime_apply, hittingAfter_eq_top_iff]; intro u _
      rw [← sedQueueProcess_add_eq_restartSample r q₀ hω s u]
      exact (hittingAfter_eq_top_iff.mp hT) (s + u) zero_le
    rw [hr, WithTop.add_top]
  | coe t =>
    have hst : s < t := WithTop.coe_lt_coe.mp (hT ▸ hlt)
    have hmem : sedQueueProcess r q₀ t ω ∈ A := by
      have hm := sedQueueProcess_sedEntranceTime_mem r q₀ A (by rw [hT]; exact WithTop.coe_ne_top)
      rwa [hT, WithTop.untopD_coe] at hm
    have hle : sedEntranceTime r q_s A (restartSample s ω) ≤ ((t - s : ℝ≥0) : WithTop ℝ≥0) := by
      refine hittingAfter_le_of_mem (u := sedQueueProcess r q_s) (s := A) zero_le ?_
      rwa [← sedQueueProcess_add_eq_restartSample r q₀ hω s (t - s), add_tsub_cancel_of_le hst.le]
    have hge : ((t - s : ℝ≥0) : WithTop ℝ≥0) ≤ sedEntranceTime r q_s A (restartSample s ω) := by
      by_contra hlt'; rw [not_le, sedEntranceTime_apply, hittingAfter_lt_iff] at hlt'
      obtain ⟨u, ⟨-, hu_lt⟩, huA⟩ := hlt'
      rw [← sedQueueProcess_add_eq_restartSample r q₀ hω s u] at huA
      have ht_le : t ≤ s + u := WithTop.coe_le_coe.mp
        (hT ▸ hittingAfter_le_of_mem (u := sedQueueProcess r q₀) (s := A) zero_le huA)
      exact not_le_of_gt hu_lt (tsub_le_iff_left.mpr ht_le)
    rw [le_antisymm hle hge, ← WithTop.coe_add, add_tsub_cancel_of_le hst.le]

/-! ### 3. Busy-period return time from the empty system -/

/-- Post-arrival state reached from $(0, 0)$ upon the first customer arrival under
$\mathrm{SED}(r)$. -/
noncomputable def sedFirstArrivalState (r : ℝ) : ℕ × ℕ :=
  if sedDecision r (0, 0) = Server.one then (1, 0) else (0, 1)

lemma sedFirstArrivalState_def (r : ℝ) :
    sedFirstArrivalState r = if sedDecision r (0, 0) = Server.one then (1, 0) else (0, 1) := by rfl

@[simp, grind =] lemma sedFirstArrivalState_eq_ite (r : ℝ) :
    sedFirstArrivalState r = if r ≤ 1 then (1, 0) else (0, 1) := by
  have hiff : (sedDecision r (0, 0) = Server.one) ↔ r ≤ 1 := by
    rw [sedDecision_eq_one_iff]; norm_num
  rw [sedFirstArrivalState_def]; by_cases hr : r ≤ 1
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd (hiff.mpr hr) h,
      ite_eq_left_iff.mpr fun h ↦ absurd hr h]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd (hiff.mp h) hr,
      ite_eq_right_iff.mpr fun h ↦ absurd h hr]

lemma sedFirstArrivalState_ne_zero (r : ℝ) : sedFirstArrivalState r ≠ (0, 0) := by
  rw [sedFirstArrivalState_eq_ite]; split_ifs <;> simp

lemma sedMarkStep_zero_arrival (r : ℝ) :
    sedMarkStep r (0, 0) EventMark.arrival = sedFirstArrivalState r := by rfl

/-- Zero-indexed uniformization mark index $\tau_{\mathrm{arr}} = \inf\{k \ge 0 : M_k =
\mathrm{arrival}\}$ of the first customer arrival. -/
noncomputable def sedFirstArrivalEpoch (ω : SystemSample) : WithTop ℕ :=
  hittingAfter epochMark {EventMark.arrival} 0 ω

lemma sedFirstArrivalEpoch_def :
    sedFirstArrivalEpoch = hittingAfter epochMark {EventMark.arrival} 0 := by rfl

@[simp, grind =] lemma sedFirstArrivalEpoch_apply (ω : SystemSample) :
    sedFirstArrivalEpoch ω = hittingAfter epochMark {EventMark.arrival} 0 ω := by rfl

/-- The epoch index `sedFirstArrivalEpoch ω + 1` immediately after the first customer arrival is a
stopping time with respect to `epochFiltration`. -/
theorem isStoppingTime_sedFirstArrivalEpoch_add_one :
    IsStoppingTime epochFiltration (fun ω ↦ sedFirstArrivalEpoch ω + 1) := by
  intro n; cases n with
  | zero =>
    convert @MeasurableSet.empty SystemSample (epochFiltration 0) using 1
    ext ω; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]
    exact (WithTop.coe_lt_coe.mpr Nat.zero_lt_one).trans_le (le_add_left le_rfl)
  | succ m =>
    have heq : {ω | sedFirstArrivalEpoch ω + 1 ≤ WithTop.some (m + 1)} =
        ⋃ j ∈ Finset.Iic m, {ω | epochMark j ω = EventMark.arrival} := by
      ext ω; simp only [mem_ofPred_eq, mem_iUnion, Finset.mem_Iic, sedFirstArrivalEpoch_apply]
      have h1 : hittingAfter epochMark {EventMark.arrival} 0 ω + 1 ≤ WithTop.some (m + 1) ↔
          hittingAfter epochMark {EventMark.arrival} 0 ω ≤ WithTop.some m := by
        cases hittingAfter epochMark {EventMark.arrival} 0 ω with
        | top => simp
        | coe k =>
          change WithTop.some (k + 1) ≤ WithTop.some (m + 1) ↔ WithTop.some k ≤ WithTop.some m
          rw [WithTop.coe_le_coe, WithTop.coe_le_coe, Nat.add_le_add_iff_right]
      rw [h1, show (0 : ℕ) = ⊥ from rfl, hittingAfter_bot_le_iff]; simp
    change MeasurableSet[epochFiltration (m + 1)]
      {ω | sedFirstArrivalEpoch ω + 1 ≤ WithTop.some (m + 1)}
    rw [heq]; exact MeasurableSet.iUnion fun j ↦ MeasurableSet.iUnion fun hj ↦
      measurable_epochMark_of_lt (Nat.lt_succ_of_le (Finset.mem_Iic.mp hj))
        (measurableSet_singleton EventMark.arrival)

private lemma measureReal_le_sedFirstArrivalEpoch {lam μ₁ μ₂ : ℝ} (hlam : 0 < lam) (hμ₁ : 0 < μ₁)
    (hμ₂ : 0 < μ₂) (k : ℕ) :
    (systemMeasure lam μ₁ μ₂).real {ω | WithTop.some k ≤ sedFirstArrivalEpoch ω} =
      (1 - lam / totalRate lam μ₁ μ₂) ^ k := by
  let P := systemMeasure lam μ₁ μ₂
  have hset : {ω | WithTop.some k ≤ sedFirstArrivalEpoch ω} =
      ⋂ i : Fin k, epochMark i.1 ⁻¹' ({EventMark.arrival}ᶜ : Set EventMark) := by
    ext ω; simp only [mem_ofPred_eq, mem_iInter, mem_preimage, mem_compl_iff, mem_singleton_iff,
      sedFirstArrivalEpoch_apply]
    have hlt_iff : hittingAfter epochMark {EventMark.arrival} 0 ω < WithTop.some k ↔
        ∃ j < k, epochMark j ω = EventMark.arrival := by
      cases hk : hittingAfter epochMark {EventMark.arrival} 0 ω with
      | top =>
        simp only [WithTop.not_top_lt, false_iff, not_exists, not_and]
        exact fun j _ hj ↦ hittingAfter_eq_top_iff.mp hk j (Nat.zero_le j) hj
      | coe m =>
        rw [WithTop.coe_lt_coe]
        refine ⟨fun hmk ↦ ⟨m, hmk, ?_⟩, fun ⟨j, hjk, hj⟩ ↦ ?_⟩
        · have hm := hittingAfter_mem_set_of_ne_top (hk ▸ WithTop.coe_ne_top)
          rwa [show (hittingAfter epochMark {EventMark.arrival} 0 ω).untopA = m by
            rw [hk]; rfl] at hm
        · exact (WithTop.coe_le_coe.mp (hk ▸ hittingAfter_le_of_mem (u := epochMark)
            (s := {EventMark.arrival}) (Nat.zero_le j) hj)).trans_lt hjk
    rw [← not_lt, hlt_iff]; push Not
    exact ⟨fun h i ↦ h i.1 i.2, fun h j hj ↦ h ⟨j, hj⟩⟩
  have hind : iIndepFun (fun i : Fin k ↦ epochMark i.1) P :=
    (iIndepFun_epochMark hlam hμ₁ hμ₂).precomp Fin.val_injective
  rw [hset, measureReal_def,
    hind.meas_iInter (fun i ↦ ⟨{EventMark.arrival}ᶜ, .of_discrete, rfl⟩), ENNReal.toReal_prod]
  have hprob : ∀ i : Fin k, (P (epochMark i.1 ⁻¹' {EventMark.arrival}ᶜ)).toReal =
      1 - lam / totalRate lam μ₁ μ₂ := fun i ↦ by
    have hlaw := hasLaw_epochMark hlam hμ₁ hμ₂ i.1
    rw [← measureReal_def, preimage_compl,
      probReal_compl_eq_one_sub (measurable_epochMark i.1 (measurableSet_singleton _)),
      measureReal_def, ← Measure.map_apply (measurable_epochMark i.1) (measurableSet_singleton _),
      hlaw.map_eq, ← measureReal_def, eventMarkMeasure_real_singleton hlam hμ₁ hμ₂,
      eventMarkWeight_arrival, totalRate_apply]
  simp_rw [hprob]; simp

/-- Under positive rates, the first customer arrival occurs at a finite epoch almost surely. -/
theorem ae_sedFirstArrivalEpoch_ne_top {lam μ₁ μ₂ : ℝ} (hlam : 0 < lam) (hμ₁ : 0 < μ₁)
    (hμ₂ : 0 < μ₂) : ∀ᵐ ω ∂(systemMeasure lam μ₁ μ₂), sedFirstArrivalEpoch ω ≠ ⊤ := by
  let P := systemMeasure lam μ₁ μ₂
  let q := 1 - lam / totalRate lam μ₁ μ₂
  have hq0 : 0 ≤ q := sub_nonneg.mpr ((div_le_one (totalRate_pos hlam hμ₁ hμ₂)).mpr
    (by rw [totalRate_apply]; linarith))
  have hq1 : q < 1 := sub_lt_self 1 (div_pos hlam (totalRate_pos hlam hμ₁ hμ₂))
  rw [ae_iff]; simp_rw [not_not]; refine le_antisymm ?_ zero_le
  have hle : ∀ k : ℕ, P {ω | sedFirstArrivalEpoch ω = ⊤} ≤ ENNReal.ofReal (q ^ k) := fun k ↦ by
    have hsub : {ω | sedFirstArrivalEpoch ω = ⊤} ⊆
        {ω | WithTop.some k ≤ sedFirstArrivalEpoch ω} := fun ω hω ↦ by
      change WithTop.some k ≤ sedFirstArrivalEpoch ω; rw [hω]; exact le_top
    refine (measure_mono hsub).trans ?_
    rw [← ofReal_measureReal, measureReal_le_sedFirstArrivalEpoch hlam hμ₁ hμ₂ k]
  exact ge_of_tendsto ((ENNReal.continuous_ofReal.tendsto 0).comp
    (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1) |>.mono_right (by simp))
    (Eventually.of_forall hle)

private lemma measurable_untopD_of_stoppingTime {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {τ : Ω → WithTop ℕ} (hτ : IsStoppingTime ℱ τ) :
    Measurable (fun ω ↦ (τ ω).untopD 0) := fun S _ ↦ by
  have hmk : ∀ k : ℕ, MeasurableSet {ω | τ ω = WithTop.some k} :=
    fun k ↦ ℱ.le k _ (hτ.measurableSet_eq_of_countable k)
  have htop : MeasurableSet {ω | τ ω = ⊤} := by
    rw [show {ω | τ ω = ⊤} = (⋃ k : ℕ, {ω | τ ω = WithTop.some k})ᶜ by
      ext ω; simp only [mem_ofPred_eq, mem_compl_iff, mem_iUnion, not_exists]
      exact ⟨fun h k hk ↦ WithTop.coe_ne_top (hk.symm.trans h), fun h ↦
        Classical.byContradiction fun hne ↦
          let ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp hne; h k hk.symm⟩]
    exact (MeasurableSet.iUnion hmk).compl
  have hsingle : ∀ k : ℕ, MeasurableSet {ω | (τ ω).untopD 0 = k} := fun k ↦ by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · convert (hmk 0).union htop using 1; ext ω; cases τ ω <;> simp
    · convert hmk k using 1; ext ω; change (τ ω).untopD 0 = k ↔ τ ω = WithTop.some k
      cases τ ω with
      | top => exact ⟨fun h ↦ absurd h.symm hk.ne', fun h ↦ absurd h WithTop.top_ne_coe⟩
      | coe _ => exact WithTop.coe_inj.symm
  rw [show (fun ω ↦ (τ ω).untopD 0) ⁻¹' S = ⋃ k ∈ S, {ω | (τ ω).untopD 0 = k} by ext ω; simp]
  exact MeasurableSet.iUnion fun k ↦ MeasurableSet.iUnion fun _ ↦ hsingle k

/-- First-arrival waiting time `epochTime ((sedFirstArrivalEpoch ω).untopD 0 + 1) ω` has finite
first and second moments under positive rates. -/
theorem integrable_firstArrivalTime_and_sq {lam μ₁ μ₂ : ℝ} (hlam : 0 < lam) (hμ₁ : 0 < μ₁)
    (hμ₂ : 0 < μ₂) :
    Integrable (fun ω ↦ (epochTime ((sedFirstArrivalEpoch ω).untopD 0 + 1) ω : ℝ))
      (systemMeasure lam μ₁ μ₂) ∧
    Integrable (fun ω ↦ (epochTime ((sedFirstArrivalEpoch ω).untopD 0 + 1) ω : ℝ) ^ 2)
      (systemMeasure lam μ₁ μ₂) := by
  let P := systemMeasure lam μ₁ μ₂
  let Λ := totalRate lam μ₁ μ₂
  have hΛ : 0 < Λ := totalRate_pos hlam hμ₁ hμ₂
  let q := 1 - lam / Λ
  have hq0 : 0 ≤ q := sub_nonneg.mpr ((div_le_one hΛ).mpr (by simp [Λ]; linarith))
  have hq1 : q < 1 := sub_lt_self 1 (div_pos hlam hΛ)
  let N : SystemSample → ℕ := fun ω ↦ (sedFirstArrivalEpoch ω).untopD 0 + 1
  have hN_m : Measurable N := by
    have heq : N = (fun x : ℕ ↦ if x = 0 then 1 else x) ∘
        fun ω ↦ (sedFirstArrivalEpoch ω + 1).untopD 0 := by
      ext ω; dsimp only [N, Function.comp_apply]
      cases h : sedFirstArrivalEpoch ω with
      | top => simp
      | coe k =>
        change (WithTop.some k).untopD 0 + 1 =
          if (WithTop.some (k + 1)).untopD 0 = 0 then 1 else (WithTop.some (k + 1)).untopD 0
        rw [WithTop.untopD_coe, WithTop.untopD_coe,
          ite_eq_right_iff.mpr fun h0 ↦ absurd h0 (Nat.succ_ne_zero k)]
    rw [heq]
    exact (measurable_of_countable _).comp
      (measurable_untopD_of_stoppingTime isStoppingTime_sedFirstArrivalEpoch_add_one)
  have hT_m : Measurable (fun ω ↦ (epochTime (N ω) ω : ℝ)) := by
    refine Measurable.coe_nnreal_real fun B hB ↦ ?_
    rw [show (fun ω ↦ epochTime (N ω) ω) ⁻¹' B =
      ⋃ k : ℕ, {ω | N ω = k} ∩ epochTime k ⁻¹' B by ext ω; simp]
    exact MeasurableSet.iUnion fun k ↦
      (hN_m (measurableSet_singleton k)).inter (measurable_epochTime k hB)
  have hT_ind : IndepFun (fun ω n ↦ epochDelta n ω) N P := by
    let hitM : (ℕ → EventMark) → ℕ := fun y ↦
      (hittingAfter (fun n (z : ℕ → EventMark) ↦ z n) {EventMark.arrival} 0 y).untopD 0 + 1
    have hhit_m : Measurable hitM := (measurable_untopD_of_stoppingTime
      (Filtration.adapted_piLE.isStoppingTime_hittingAfter .of_discrete)).add_const 1
    exact (indepFun_epochDelta_epochMark hlam hμ₁ hμ₂).comp measurable_id hhit_m
  have hsq_le : ∀ n : ℕ, ∫⁻ ω, ENNReal.ofReal ((epochTime n ω : ℝ) ^ 2) ∂P ≤
      ENNReal.ofReal ((n : ℝ) ^ 2 * (2 / Λ ^ 2)) := fun n ↦ by
    have hpt : ∀ ω, (epochTime n ω : ℝ) ^ 2 ≤ (n : ℝ) * ∑ i ∈ Finset.range n,
        (epochDelta i ω : ℝ) ^ 2 := fun ω ↦ by
      rw [epochTime_eq_sum, NNReal.coe_sum]
      simpa [Finset.card_range] using
        sq_sum_le_card_mul_sum_sq (s := Finset.range n) (f := fun i ↦ (epochDelta i ω : ℝ))
    have hint_sum : Integrable (fun ω ↦ (n : ℝ) * ∑ i ∈ Finset.range n,
        (epochDelta i ω : ℝ) ^ 2) P :=
      (integrable_finsetSum (Finset.range n)
        fun i _ ↦ integrable_epochDelta_sq hlam hμ₁ hμ₂ i).const_mul (n : ℝ)
    have hint_T : Integrable (fun ω ↦ (epochTime n ω : ℝ) ^ 2) P :=
      hint_sum.mono' ((measurable_epochTime n).coe_nnreal_real.pow_const 2).aestronglyMeasurable
        (Eventually.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hpt ω)
    rw [← ofReal_integral_eq_lintegral_ofReal hint_T (Eventually.of_forall fun _ ↦ sq_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ((integral_mono hint_T hint_sum hpt).trans_eq ?_)
    rw [integral_const_mul,
      integral_finsetSum (Finset.range n) fun i _ ↦ integrable_epochDelta_sq hlam hμ₁ hμ₂ i]
    simp_rw [integral_epochDelta_sq hlam hμ₁ hμ₂]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Λ]; ring
  have hP_N_le : ∀ k : ℕ, P (N ⁻¹' {k + 1}) ≤ ENNReal.ofReal (q ^ k) := fun k ↦ by
    have hsub : N ⁻¹' {k + 1} ⊆ {ω | WithTop.some k ≤ sedFirstArrivalEpoch ω} := fun ω hω ↦ by
      have hNω : (sedFirstArrivalEpoch ω).untopD 0 + 1 = k + 1 := mem_singleton_iff.mp hω
      change WithTop.some k ≤ sedFirstArrivalEpoch ω
      cases h : sedFirstArrivalEpoch ω with
      | top => exact le_top
      | coe m => rw [h, WithTop.untopD_coe] at hNω; exact WithTop.coe_le_coe.mpr (by omega)
    refine (measure_mono hsub).trans ?_
    rw [← ofReal_measureReal, measureReal_le_sedFirstArrivalEpoch hlam hμ₁ hμ₂ k]
  have hsq_int : Integrable (fun ω ↦ (epochTime (N ω) ω : ℝ) ^ 2) P := by
    refine ⟨(hT_m.pow_const 2).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ ↦ sq_nonneg _)]
    have hunion : (univ : Set SystemSample) = ⋃ k : ℕ, N ⁻¹' {k + 1} := by ext ω; simp [N]
    have hdisj : Pairwise fun i j : ℕ ↦ Disjoint (N ⁻¹' {i + 1}) (N ⁻¹' {j + 1}) :=
      fun _ _ hij ↦ disjoint_left.mpr fun _ hi hj ↦
        hij (Nat.succ.inj ((mem_singleton_iff.mp hi).symm.trans (mem_singleton_iff.mp hj)))
    rw [← setLIntegral_univ, hunion,
      lintegral_iUnion (fun k ↦ hN_m (measurableSet_singleton _)) hdisj]
    have hterm : (fun k : ℕ ↦ ∫⁻ ω in N ⁻¹' {k + 1},
        ENNReal.ofReal ((epochTime (N ω) ω : ℝ) ^ 2) ∂P) ≤
        fun k : ℕ ↦ ENNReal.ofReal (((k + 1 : ℕ) : ℝ) ^ 2 * (2 / Λ ^ 2) * q ^ k) := fun k ↦ by
      dsimp only
      rw [setLIntegral_congr_fun (hN_m (measurableSet_singleton _))
        (fun ω hω ↦ by rw [mem_singleton_iff.mp hω]),
        ← lintegral_indicator (hN_m (measurableSet_singleton _))]
      have hind_k : IndepFun (fun ω ↦ ENNReal.ofReal ((epochTime (k + 1) ω : ℝ) ^ 2))
          ((N ⁻¹' {k + 1}).indicator (1 : SystemSample → ℝ≥0∞)) P := by
        let φ : (ℕ → ℝ≥0) → ℝ≥0∞ :=
          fun x ↦ ENNReal.ofReal ((∑ i ∈ Finset.range (k + 1), (x i : ℝ)) ^ 2)
        have hφ : Measurable φ :=
          ((Finset.measurable_sum _ fun i _ ↦ (measurable_pi_apply i).coe_nnreal_real).pow_const
            2).ennreal_ofReal
        have h1 : (fun ω ↦ ENNReal.ofReal ((epochTime (k + 1) ω : ℝ) ^ 2)) =
            φ ∘ fun ω n ↦ epochDelta n ω := by
          ext ω; rw [Function.comp_apply, epochTime_eq_sum, NNReal.coe_sum]
        have h2 : (N ⁻¹' {k + 1}).indicator (1 : SystemSample → ℝ≥0∞) =
            (({k + 1} : Set ℕ).indicator (1 : ℕ → ℝ≥0∞)) ∘ N := by
          ext ω; by_cases h : N ω = k + 1 <;> simp [h]
        rw [h1, h2]
        exact hT_ind.comp hφ (measurable_const.indicator (measurableSet_singleton _))
      have hmul : ∫⁻ ω, (N ⁻¹' {k + 1}).indicator
          (fun ω ↦ ENNReal.ofReal ((epochTime (k + 1) ω : ℝ) ^ 2)) ω ∂P =
          (∫⁻ ω, ENNReal.ofReal ((epochTime (k + 1) ω : ℝ) ^ 2) ∂P) * P (N ⁻¹' {k + 1}) := by
        have hpt : (N ⁻¹' {k + 1}).indicator
            (fun ω ↦ ENNReal.ofReal ((epochTime (k + 1) ω : ℝ) ^ 2)) =
            (fun ω ↦ ENNReal.ofReal ((epochTime (k + 1) ω : ℝ) ^ 2)) *
              (N ⁻¹' {k + 1}).indicator (1 : SystemSample → ℝ≥0∞) := by
          ext ω; by_cases h : N ω = k + 1 <;> simp [h]
        have heq := lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun
          ((measurable_epochTime (k + 1)).coe_nnreal_real.pow_const 2).ennreal_ofReal
          (measurable_one.indicator (hN_m (measurableSet_singleton _))) hind_k
        rw [hpt]
        exact heq.trans (by rw [lintegral_indicator_one (hN_m (measurableSet_singleton _))])
      rw [hmul, ENNReal.ofReal_mul (by positivity)]
      exact mul_le_mul (hsq_le (k + 1)) (hP_N_le k) zero_le zero_le
    refine (tsum_le_tsum hterm).trans_lt ?_
    have hsum : Summable (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) ^ 2 * (2 / Λ ^ 2) * q ^ k) := by
      have hq_norm : ‖q‖ < 1 := by rw [Real.norm_eq_abs, abs_of_nonneg hq0]; exact hq1
      have h0 := (summable_geometric_of_norm_lt_one hq_norm).mul_left (2 / Λ ^ 2)
      have h1 := (summable_pow_mul_geometric_of_norm_lt_one 1 hq_norm).mul_left (4 / Λ ^ 2)
      have h2 := (summable_pow_mul_geometric_of_norm_lt_one 2 hq_norm).mul_left (2 / Λ ^ 2)
      exact ((h2.add h1).add h0).congr fun k ↦ by push_cast; ring
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity) hsum]
    exact ENNReal.ofReal_lt_top
  refine ⟨?_, hsq_int⟩
  exact ((integrable_const (1 : ℝ)).add hsq_int).mono' hT_m.aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ by
      rw [Pi.add_apply, Real.norm_eq_abs, abs_of_nonneg (NNReal.coe_nonneg _)]
      nlinarith [sq_nonneg ((epochTime (N ω) ω : ℝ) - 1)])

/-- Discrete-epoch completion index of the first busy cycle starting from $(0, 0)$ under
$\mathrm{SED}(r)$. -/
noncomputable def sedBusyEpochReturn (r : ℝ) (ω : SystemSample) : WithTop ℕ :=
  if sedFirstArrivalEpoch ω = ⊤ then ⊤
  else sedFirstArrivalEpoch ω + 1 +
    sedEpochEntrance r (sedFirstArrivalState r) {(0, 0)}
      (shiftSample ((sedFirstArrivalEpoch ω).untopD 0 + 1) ω)

lemma sedBusyEpochReturn_def (r : ℝ) (ω : SystemSample) : sedBusyEpochReturn r ω =
    if sedFirstArrivalEpoch ω = ⊤ then ⊤
    else sedFirstArrivalEpoch ω + 1 +
      sedEpochEntrance r (sedFirstArrivalState r) {(0, 0)}
        (shiftSample ((sedFirstArrivalEpoch ω).untopD 0 + 1) ω) := by rfl

/-- Continuous-time completion time of the first busy cycle starting from $(0, 0)$ under
$\mathrm{SED}(r)$. -/
noncomputable def sedBusyReturnTime (r : ℝ) (ω : SystemSample) : WithTop ℝ≥0 :=
  if sedFirstArrivalEpoch ω = ⊤ then ⊤
  else (epochTime ((sedFirstArrivalEpoch ω).untopD 0 + 1) ω : WithTop ℝ≥0) +
    sedEntranceTime r (sedFirstArrivalState r) {(0, 0)}
      (shiftSample ((sedFirstArrivalEpoch ω).untopD 0 + 1) ω)

lemma sedBusyReturnTime_def (r : ℝ) (ω : SystemSample) : sedBusyReturnTime r ω =
    if sedFirstArrivalEpoch ω = ⊤ then ⊤
    else (epochTime ((sedFirstArrivalEpoch ω).untopD 0 + 1) ω : WithTop ℝ≥0) +
      sedEntranceTime r (sedFirstArrivalState r) {(0, 0)}
        (shiftSample ((sedFirstArrivalEpoch ω).untopD 0 + 1) ω) := by rfl

/-- `sedBusyEpochReturn r` is a stopping time with respect to `epochFiltration`. -/
theorem isStoppingTime_sedBusyEpochReturn (r : ℝ) :
    IsStoppingTime epochFiltration (sedBusyEpochReturn r) := by
  intro n
  have heq : {ω | sedBusyEpochReturn r ω ≤ WithTop.some n} =
      ⋃ (k : ℕ) (_ : k + 1 ≤ n), {ω | sedFirstArrivalEpoch ω + 1 = WithTop.some (k + 1)} ∩
        ⋃ (j : ℕ) (_ : j ≤ n - (k + 1)),
          {ω | sedEpochChain r (sedFirstArrivalState r) j (shiftSample (k + 1) ω) = (0, 0)} := by
    ext ω
    simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff, exists_prop, sedBusyEpochReturn_def]
    refine ⟨fun hle ↦ ?_, ?_⟩
    · split_ifs at hle with htop
      · exact absurd hle (WithTop.not_top_le_coe n)
      · obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp htop
        rw [← hk, WithTop.untopD_coe] at hle
        cases hE : sedEpochEntrance r (sedFirstArrivalState r) {(0, 0)}
            (shiftSample (k + 1) ω) with
        | top => rw [hE, WithTop.add_top] at hle; exact absurd hle (WithTop.not_top_le_coe n)
        | coe m =>
          rw [hE] at hle
          have hkm : k + 1 + m ≤ n :=
            WithTop.coe_le_coe.mp (show WithTop.some (k + 1 + m) ≤ WithTop.some n from hle)
          have hmem : sedEpochChain r (sedFirstArrivalState r) m (shiftSample (k + 1) ω) ∈
              ({(0, 0)} : Set (ℕ × ℕ)) := by
            have hm := hittingAfter_mem_set_of_ne_top (by
              rw [← sedEpochEntrance_apply, hE]; exact WithTop.coe_ne_top)
            rwa [← sedEpochEntrance_apply, show (sedEpochEntrance r (sedFirstArrivalState r)
              {(0, 0)} (shiftSample (k + 1) ω)).untopA = m by rw [hE]; rfl] at hm
          exact ⟨k, by omega, by rw [← hk]; rfl, m, by omega, hmem⟩
    · rintro ⟨k, hkn, hk1, j, hjn, hj0⟩
      have hk : sedFirstArrivalEpoch ω = WithTop.some k := by
        cases h : sedFirstArrivalEpoch ω with
        | top => rw [h] at hk1; exact absurd hk1 WithTop.top_ne_coe
        | coe k' =>
          rw [h] at hk1
          have hinj := WithTop.coe_inj.mp
            (show WithTop.some (k' + 1) = WithTop.some (k + 1) from hk1)
          exact congrArg WithTop.some (by omega)
      rw [hk, ite_eq_right_iff.mpr fun h ↦ absurd h WithTop.coe_ne_top, WithTop.untopD_coe]
      have hEj : sedEpochEntrance r (sedFirstArrivalState r) {(0, 0)} (shiftSample (k + 1) ω) ≤
          WithTop.some j := hittingAfter_le_of_mem (u := sedEpochChain r (sedFirstArrivalState r))
            (s := {(0, 0)}) (Nat.zero_le _) hj0
      exact (add_le_add_right hEj _).trans
        (show WithTop.some (k + 1 + j) ≤ WithTop.some n from WithTop.coe_le_coe.mpr (by omega))
  rw [heq]
  refine MeasurableSet.iUnion fun k ↦ MeasurableSet.iUnion fun hkn ↦
    (epochFiltration.mono hkn _
      (isStoppingTime_sedFirstArrivalEpoch_add_one.measurableSet_eq_of_countable (k + 1))).inter
      (MeasurableSet.iUnion fun j ↦ MeasurableSet.iUnion fun hjn ↦ ?_)
  have hchain : (fun ω ↦ sedEpochChain r (sedFirstArrivalState r) j (shiftSample (k + 1) ω)) =
      sedFoldMarks r (sedFirstArrivalState r) ∘
        fun ω (i : Fin j) ↦ epochMark (k + 1 + i.1) ω :=
    funext fun ω ↦ by
      simpa only [Function.comp_apply, epochMark_shiftSample] using
        sedEpochChain_eq_sedFoldMarks r (sedFirstArrivalState r) j (shiftSample (k + 1) ω)
  rw [show {ω | sedEpochChain r (sedFirstArrivalState r) j (shiftSample (k + 1) ω) = (0, 0)} =
      (fun ω ↦ sedEpochChain r (sedFirstArrivalState r) j (shiftSample (k + 1) ω)) ⁻¹' {(0, 0)}
      from rfl, hchain]
  exact ((measurable_of_countable _).comp
    (@measurable_pi_iff SystemSample (Fin j) (fun _ ↦ EventMark) (epochFiltration n) _ _ |>.mpr
      fun i : Fin j ↦ measurable_epochMark_of_lt (by omega : k + 1 + i.1 < n)))
    (measurableSet_singleton (0, 0))

lemma sedEpochChain_zero_of_le_firstArrival (r : ℝ) {ω : SystemSample} {m : ℕ}
    (hm : WithTop.some m ≤ sedFirstArrivalEpoch ω) :
    sedEpochChain r (0, 0) m ω = (0, 0) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hlt : WithTop.some m < sedFirstArrivalEpoch ω :=
      (WithTop.coe_lt_coe.mpr (Nat.lt_succ_self m)).trans_le hm
    have hnot : epochMark m ω ≠ EventMark.arrival :=
      notMem_of_lt_hittingAfter hlt (Nat.zero_le m)
    rw [sedEpochChain_succ, ih hlt.le]
    cases hM : epochMark m ω with
    | arrival => exact absurd hM hnot
    | serviceOne => simp
    | serviceTwo => simp

lemma tendsto_epochTime_shiftSample {ω : SystemSample}
    (hω : Tendsto (fun n ↦ epochTime n ω) atTop atTop) (k : ℕ) :
    Tendsto (fun n ↦ epochTime n (shiftSample k ω)) atTop atTop := by
  refine tendsto_atTop.mpr fun b ↦ ?_
  filter_upwards [(tendsto_atTop.mp (hω.comp (tendsto_add_atTop_nat k)))
    (epochTime k ω + b)] with n hn
  dsimp only [Function.comp_apply] at hn
  rw [Nat.add_comm n k, epochTime_add] at hn
  exact le_of_add_le_add_left hn

lemma epochCount_add_epochTime_shiftSample {ω : SystemSample}
    (hω : Tendsto (fun n ↦ epochTime n ω) atTop atTop) (k : ℕ) (u : ℝ≥0) :
    epochCount (epochTime k ω + u) ω = k + epochCount u (shiftSample k ω) := by
  have hsh := tendsto_epochTime_shiftSample hω k
  refine (epochCount_eq_iff hω).mpr ?_
  rw [epochTime_add, Nat.add_assoc, epochTime_add]
  exact ⟨add_le_add_right (epochTime_epochCount_le hsh u) _,
    add_lt_add_right (lt_epochTime_epochCount_succ hsh u) _⟩

/-- After the first arrival epoch $k + 1$, `sedQueueProcess r (0, 0)` translated by
`epochTime (k + 1)` coincides pathwise with `sedQueueProcess r (sedFirstArrivalState r)` on
`shiftSample (k + 1)`. -/
theorem sedQueueProcess_add_firstArrival_eq_shiftSample (r : ℝ) {ω : SystemSample} {k : ℕ}
    (hω : Tendsto (fun n ↦ epochTime n ω) atTop atTop)
    (hk : sedFirstArrivalEpoch ω = WithTop.some k) (u : ℝ≥0) :
    sedQueueProcess r (0, 0) (epochTime (k + 1) ω + u) ω =
      sedQueueProcess r (sedFirstArrivalState r) u (shiftSample (k + 1) ω) := by
  have hMk : epochMark k ω = EventMark.arrival := by
    have hm := hittingAfter_mem_set_of_ne_top
      (show hittingAfter epochMark {EventMark.arrival} 0 ω ≠ ⊤ by
        rw [← sedFirstArrivalEpoch_apply, hk]; exact WithTop.coe_ne_top)
    rwa [← sedFirstArrivalEpoch_apply,
      show (sedFirstArrivalEpoch ω).untopA = k by rw [hk]; rfl] at hm
  have hstate : sedEpochChain r (0, 0) (k + 1) ω = sedFirstArrivalState r := by
    rw [sedEpochChain_succ, sedEpochChain_zero_of_le_firstArrival r (by rw [hk]),
      hMk, sedMarkStep_zero_arrival]
  rw [sedQueueProcess_of_tendsto r (0, 0) hω,
    sedQueueProcess_of_tendsto r _ (tendsto_epochTime_shiftSample hω (k + 1)) u,
    epochCount_add_epochTime_shiftSample hω (k + 1) u, sedEpochChain_shiftSample, hstate]

/-- Before `epochTime ((sedFirstArrivalEpoch ω).untopD 0 + 1) ω`, `sedQueueProcess r (0, 0)` stays
at $(0, 0)$ on non-explosive paths. -/
theorem sedQueueProcess_zero_of_lt_firstArrival (r : ℝ) {ω : SystemSample}
    (hω : Tendsto (fun n ↦ epochTime n ω) atTop atTop) {t : ℝ≥0}
    (ht : sedFirstArrivalEpoch ω = ⊤ ∨
      t < epochTime ((sedFirstArrivalEpoch ω).untopD 0 + 1) ω) :
    sedQueueProcess r (0, 0) t ω = (0, 0) := by
  rw [sedQueueProcess_of_tendsto r (0, 0) hω]
  refine sedEpochChain_zero_of_le_firstArrival r ?_
  rcases ht with htop | hlt
  · rw [htop]; exact le_top
  · cases h : sedFirstArrivalEpoch ω with
    | top => exact le_top
    | coe k =>
      rw [h, WithTop.untopD_coe] at hlt
      have hnot : ¬ (k + 1 ≤ epochCount t ω) :=
        fun hle ↦ not_le_of_gt hlt ((le_epochCount_iff hω).mp hle)
      exact WithTop.coe_le_coe.mpr (Nat.lt_succ_iff.mp (not_le.mp hnot))

/-- On non-explosive positive-holding-time paths, `sedBusyReturnTime` coincides with `epochTime n`
when `sedBusyEpochReturn` equals `n`, and equals the first return of `sedQueueProcess r (0, 0)` to
$(0, 0)$ after its first exit from $(0, 0)$. -/
theorem sedBusyReturnTime_eq_epochTime_and_return (r : ℝ) {ω : SystemSample}
    (hpos : ∀ k, 0 < epochDelta k ω) (hω : Tendsto (fun n ↦ epochTime n ω) atTop atTop) :
    (∀ n : ℕ, sedBusyEpochReturn r ω = WithTop.some n →
      sedBusyReturnTime r ω = (epochTime n ω : WithTop ℝ≥0)) ∧
    (sedFirstArrivalEpoch ω ≠ ⊤ →
      hittingAfter (sedQueueProcess r (0, 0)) {(0, 0)}ᶜ 0 ω =
        (epochTime ((sedFirstArrivalEpoch ω).untopD 0 + 1) ω : WithTop ℝ≥0) ∧
      sedBusyReturnTime r ω = hittingAfter (sedQueueProcess r (0, 0)) {(0, 0)}
        ((hittingAfter (sedQueueProcess r (0, 0)) {(0, 0)}ᶜ 0 ω).untopD 0) ω) := by
  refine ⟨fun n hn ↦ ?_, fun hfin ↦ ?_⟩
  · rw [sedBusyEpochReturn_def] at hn; rw [sedBusyReturnTime_def]
    split_ifs at hn ⊢ with htop
    · exact absurd hn WithTop.top_ne_coe
    · obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp htop
      rw [← hk, WithTop.untopD_coe] at hn ⊢
      cases hE : sedEpochEntrance r (sedFirstArrivalState r) {(0, 0)}
          (shiftSample (k + 1) ω) with
      | top => rw [hE, WithTop.add_top] at hn; exact absurd hn WithTop.top_ne_coe
      | coe m =>
        rw [hE] at hn
        have hkm : k + 1 + m = n :=
          WithTop.coe_inj.mp (show WithTop.some (k + 1 + m) = WithTop.some n from hn)
        have hsh_pos : ∀ j, 0 < epochDelta j (shiftSample (k + 1) ω) := fun j ↦ by
          rw [epochDelta_shiftSample]; exact hpos (k + 1 + j)
        have hEq := (sedEntranceTime_eq_epochTime_of_sedEpochEntrance_eq r
          (sedFirstArrivalState r) {(0, 0)} hsh_pos
          (tendsto_epochTime_shiftSample hω (k + 1)) hE).1
        rw [hEq, ← WithTop.coe_add, ← epochTime_add, hkm]
  · obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp hfin
    have hk' : sedFirstArrivalEpoch ω = WithTop.some k := hk.symm
    have hpos0 : 0 < epochDelta 0 (shiftSample (k + 1) ω) := by
      rw [epochDelta_shiftSample]; exact hpos (k + 1 + 0)
    have hexit_eq : sedQueueProcess r (0, 0) (epochTime (k + 1) ω) ω = sedFirstArrivalState r := by
      simpa only [add_zero] using
        (sedQueueProcess_add_firstArrival_eq_shiftSample r hω hk' 0).trans
          (sedQueueProcess_zero_of_pos r _ hpos0)
    have hexit_mem : sedQueueProcess r (0, 0) (epochTime (k + 1) ω) ω ∈ ({(0, 0)}ᶜ : Set _) :=
      hexit_eq.symm ▸ sedFirstArrivalState_ne_zero r
    have hexit_le : hittingAfter (sedQueueProcess r (0, 0)) {(0, 0)}ᶜ 0 ω ≤
        (epochTime (k + 1) ω : WithTop ℝ≥0) :=
      hittingAfter_le_of_mem (u := sedQueueProcess r (0, 0)) (s := {(0, 0)}ᶜ) zero_le hexit_mem
    have hexit_ge : (epochTime (k + 1) ω : WithTop ℝ≥0) ≤
        hittingAfter (sedQueueProcess r (0, 0)) {(0, 0)}ᶜ 0 ω := by
      by_contra hlt; rw [not_le, hittingAfter_lt_iff] at hlt
      obtain ⟨t, ⟨-, ht_lt⟩, ht_ne⟩ := hlt
      exact ht_ne (sedQueueProcess_zero_of_lt_firstArrival r hω
        (Or.inr (by rw [hk', WithTop.untopD_coe]; exact ht_lt)))
    have hexit := le_antisymm hexit_le hexit_ge
    rw [hk', WithTop.untopD_coe]
    refine ⟨hexit, ?_⟩
    rw [hexit, WithTop.untopD_coe, sedBusyReturnTime_def,
      ite_eq_right_iff.mpr fun h ↦ absurd h hfin, hk', WithTop.untopD_coe]
    let t₁ := epochTime (k + 1) ω
    cases hR : sedEntranceTime r (sedFirstArrivalState r) {(0, 0)} (shiftSample (k + 1) ω) with
    | top =>
      rw [WithTop.add_top, eq_comm, hittingAfter_eq_top_iff]
      intro t ht
      have hu := sedQueueProcess_add_firstArrival_eq_shiftSample r hω hk' (t - t₁)
      rw [add_tsub_cancel_of_le ht] at hu; rw [hu]
      exact (hittingAfter_eq_top_iff.mp hR) (t - t₁) zero_le
    | coe u =>
      rw [← WithTop.coe_add]; refine le_antisymm ?_ ?_
      · by_contra hlt; rw [not_le, hittingAfter_lt_iff] at hlt
        obtain ⟨v, ⟨htv, hv_lt⟩, hv0⟩ := hlt
        have hu' := sedQueueProcess_add_firstArrival_eq_shiftSample r hω hk' (v - t₁)
        rw [add_tsub_cancel_of_le htv] at hu'; rw [hu'] at hv0
        have hle := hittingAfter_le_of_mem
          (u := sedQueueProcess r (sedFirstArrivalState r)) (s := {(0, 0)}) (n := (0 : ℝ≥0))
          zero_le hv0
        rw [← sedEntranceTime_apply, hR] at hle
        exact not_le_of_gt hv_lt
          (add_le_of_le_tsub_left_of_le htv (WithTop.coe_le_coe.mp hle))
      · refine hittingAfter_le_of_mem (u := sedQueueProcess r (0, 0)) (s := {(0, 0)})
          le_self_add ?_
        rw [sedQueueProcess_add_firstArrival_eq_shiftSample r hω hk' u]
        have hm := sedQueueProcess_sedEntranceTime_mem r (sedFirstArrivalState r) {(0, 0)}
          (by rw [hR]; exact WithTop.coe_ne_top)
        rwa [hR, WithTop.untopD_coe] at hm

end Papers.arxiv_2609_06881

end
