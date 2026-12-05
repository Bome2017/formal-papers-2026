module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Farhod Haydarov, Shirali Kadyrov,
   Mirmukhsin Makhmudov, Khudoyor Mamayusupov, "Effective Intrinsic Ergodicity for renewal-type
   potentials on S-gap shifts", arXiv:2606.17031, https://arxiv.org/abs/2606.17031v1, DOI:
   https://doi.org/10.1007/s00605-026-02255-6. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_17031.Abramov
public import PaperLib.Dynamics.HyperbolicMarkovCoding.DiscreteLowerBound
public import PaperLib.Dynamics.ThermodynamicFormalism.Pressure
public import PaperLib.Dynamics.Ergodic.KolmogorovSinai.CountableShift
public import PaperLib.InformationTheory.Entropy.Shannon

import PaperLib.Dynamics.Ergodic.KolmogorovSinai.Affinity
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# The Equilibrium State for Renewal-Type Potentials on One-Sided $S$-Gap Shifts

Formalization of Section 5 (`\label{sec:equilibrium}`) of Farhod Haydarov, Shirali Kadyrov,
Mirmukhsin Makhmudov, and Khudoyor Mamayusupov, *Effective Intrinsic Ergodicity for renewal-type
potentials on $S$-gap shifts* (`arXiv:2606.17031`):

## Main declarations
- `finite_entropy_identity`: countable-alphabet entropy finiteness, relative-entropy identity, and
  Gibbs inequality with equality characterization (`\label{lem:finite-entropy}`,
  `\eqref{eq:relative-entropy-identity}`, `\eqref{eq:gibbs-inequality}`).
- `freeEnergy_le_of_zeroSeq_eq_zero`, `freeEnergyDefect_nonneg_of_zeroSeq_eq_zero`,
  `freeEnergy_le`, `freeEnergyDefect_nonneg`: variational upper bounds on $X_S$
  (`\eqref{eq:free-energy-upper-no-atom}`, `\label{prop:equilibrium}`).
- `freeEnergyDefect_equilibriumLiftMeasure`, `freeEnergy_equilibriumLiftMeasure`: attainment of
  free energy $P$ by the lifted Bernoulli measure $\mu_\phi = L(\nu_\phi)$.
- `topologicalPressure_eq_renewal_solution`: $P_{\mathrm{top}}(X_S, \sigma, \phi) = P$
  (`\label{prop:equilibrium}`).
- `equilibrium_state_unique`, `equilibrium_state_and_pressure`: uniqueness of the equilibrium state
  $\mu_\phi = L(\nu_\phi)$ (`\label{prop:equilibrium}`).
- `equilibrium_block_weights`: return-block cylinder weights
  $\mu_\phi([10^n 1]) = \mu_\phi([1]) e^{\psi(n) - P(n+1)}$ and Kac normalization
  $\mu_\phi([1])^{-1} = \sum_{n \in S} (n+1) e^{\psi(n) - P(n+1)}$ (`\label{cor:block-weights}`).

## Source correspondence
Corresponds to `main.tex`, Section `\label{sec:equilibrium}`
(lines 475–613).
-/

public section

noncomputable section

open Filter InformationTheory MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2606_17031

/-! ### Countable-alphabet entropy and relative-entropy identity (`\label{lem:finite-entropy}`) -/

private lemma abs_psi_le_linear {S : Set ℕ} {θ : ℝ} {hθ : θ ∈ Set.Ioo (0 : ℝ) 1}
    {ϕ : SGapSpace S → ℝ} {ψ : ↥S → ℝ} (hϕ : IsSGapHolder S θ hθ ϕ)
    (hψ : ∀ y : RenewalSpace S, inducedPotential ϕ y = ψ (y 0)) (n : ↥S) :
    |ψ n| ≤ (|ϕ (zeroSeq S)| + sGapHolderSeminorm S θ hθ ϕ / (1 - θ)) * ((n : ℕ) + 1 : ℝ) := by
  have htail := psi_tail_bound hϕ hψ n
  have h1 : |ψ n| ≤ |ψ n - ((n : ℕ) + 1 : ℝ) * ϕ (zeroSeq S)| +
      |((n : ℕ) + 1 : ℝ) * ϕ (zeroSeq S)| := by
    have hsplit : ψ n = (ψ n - ((n : ℕ) + 1 : ℝ) * ϕ (zeroSeq S)) +
        ((n : ℕ) + 1 : ℝ) * ϕ (zeroSeq S) := by ring
    conv_lhs => rw [hsplit]
    exact abs_add_le _ _
  have hn1 : (1 : ℝ) ≤ ((n : ℕ) + 1 : ℝ) := by
    have h0 : (0 : ℝ) ≤ (n : ℕ) := Nat.cast_nonneg _
    linarith
  have habs_mul : |((n : ℕ) + 1 : ℝ) * ϕ (zeroSeq S)| =
      |ϕ (zeroSeq S)| * ((n : ℕ) + 1 : ℝ) := by
    rw [abs_mul, abs_of_nonneg (by positivity), mul_comm]
  have hsemi_nn : 0 ≤ sGapHolderSeminorm S θ hθ ϕ / (1 - θ) := by
    let _ : MetricSpace (SGapSpace S) := sGapMetricSpace S θ hθ
    exact div_nonneg (Dynamics.metricHolderSeminormOn_nonneg 1 Set.univ ϕ)
      (sub_nonneg.mpr hθ.2.le)
  have hsemi_le : sGapHolderSeminorm S θ hθ ϕ / (1 - θ) ≤
      (sGapHolderSeminorm S θ hθ ϕ / (1 - θ)) * ((n : ℕ) + 1 : ℝ) :=
    le_mul_of_one_le_right hsemi_nn hn1
  calc
    |ψ n| ≤ sGapHolderSeminorm S θ hθ ϕ / (1 - θ) + |ϕ (zeroSeq S)| * ((n : ℕ) + 1 : ℝ) := by
      linarith
    _ ≤ (sGapHolderSeminorm S θ hθ ϕ / (1 - θ)) * ((n : ℕ) + 1 : ℝ) +
          |ϕ (zeroSeq S)| * ((n : ℕ) + 1 : ℝ) := add_le_add_left hsemi_le _
    _ = (|ϕ (zeroSeq S)| + sGapHolderSeminorm S θ hθ ϕ / (1 - θ)) * ((n : ℕ) + 1 : ℝ) := by ring

private lemma summable_psi_of_summable_succ {S : Set ℕ} {ψ : ↥S → ℝ} {C : ℝ}
    (hbound : ∀ n : ↥S, |ψ n| ≤ C * ((n : ℕ) + 1 : ℝ))
    {q : PMF ↥S} (hq : Summable (fun n : ↥S => (q n).toReal * ((n : ℕ) + 1 : ℝ))) :
    Summable (fun n : ↥S => (q n).toReal * |ψ n|) ∧
      Summable (fun n : ↥S => (q n).toReal * ψ n) := by
  have habs : Summable (fun n : ↥S => (q n).toReal * |ψ n|) := by
    refine Summable.of_nonneg_of_le
      (fun _ => mul_nonneg ENNReal.toReal_nonneg (abs_nonneg _)) (fun n => ?_) (hq.mul_left C)
    calc
      (q n).toReal * |ψ n| ≤ (q n).toReal * (C * ((n : ℕ) + 1 : ℝ)) :=
        mul_le_mul_of_nonneg_left (hbound n) ENNReal.toReal_nonneg
      _ = C * ((q n).toReal * ((n : ℕ) + 1 : ℝ)) := by ring
  refine ⟨habs, Summable.of_norm_bounded habs fun n => ?_⟩
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]

private lemma pmfCrossEntropy_eq_ofReal_renewal {S : Set ℕ} {ψ : ↥S → ℝ} {P : ℝ}
    (hP : HasSum (fun n : ↥S => Real.exp (ψ n - P * ((n : ℕ) + 1 : ℝ))) 1)
    {q : PMF ↥S} (hq : Summable (fun n : ↥S => (q n).toReal * ((n : ℕ) + 1 : ℝ)))
    (hqψ : Summable (fun n : ↥S => (q n).toReal * ψ n)) :
    let val := P * (∑' n : ↥S, (q n).toReal * ((n : ℕ) + 1 : ℝ)) -
      ∑' n : ↥S, (q n).toReal * ψ n
    0 ≤ val ∧ pmfCrossEntropy q (renewalPMF ψ P hP) = ENNReal.ofReal val := by
  intro val
  let p : PMF ↥S := renewalPMF ψ P hP
  let g : ↥S → ℝ := fun n => P * ((n : ℕ) + 1 : ℝ) - ψ n
  have hg_nn (n : ↥S) : 0 ≤ g n := by
    have hle1 : (p n).toReal ≤ 1 := ENNReal.toReal_mono ENNReal.one_ne_top (p.coe_le_one n)
    rw [renewalPMF_toReal, renewalWeight_def, Real.exp_le_one_iff] at hle1
    change 0 ≤ P * ((n : ℕ) + 1 : ℝ) - ψ n
    linarith
  have hqg_eq (n : ↥S) : (q n).toReal * g n =
      P * ((q n).toReal * ((n : ℕ) + 1 : ℝ)) - (q n).toReal * ψ n := by
    change (q n).toReal * (P * ((n : ℕ) + 1 : ℝ) - ψ n) = _
    ring
  have hqg_sum : Summable (fun n : ↥S => (q n).toReal * g n) :=
    ((hq.mul_left P).sub hqψ).congr fun n => (hqg_eq n).symm
  have htsum_eq : (∑' n : ↥S, (q n).toReal * g n) = val := by
    rw [tsum_congr hqg_eq, (hq.mul_left P).tsum_sub hqψ, tsum_mul_left]
  have hval_nn : 0 ≤ val :=
    htsum_eq ▸ tsum_nonneg fun n => mul_nonneg ENNReal.toReal_nonneg (hg_nn n)
  have hterm (n : ↥S) : q n * (-ENNReal.log (p n)).toENNReal =
      ENNReal.ofReal ((q n).toReal * g n) := by
    have hp_ne : p n ≠ 0 := (renewalPMF_pos ψ P hP n).ne'
    have hlog : (-ENNReal.log (p n)).toENNReal = ENNReal.ofReal (g n) := by
      rw [ENNReal.log_pos_real hp_ne (p.apply_ne_top n), renewalPMF_toReal, renewalWeight_def,
        Real.log_exp, ← EReal.coe_neg, EReal.real_coe_toENNReal]
      congr 1
      change -(ψ n - P * ((n : ℕ) + 1 : ℝ)) = P * ((n : ℕ) + 1 : ℝ) - ψ n
      ring
    rw [hlog, ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (q.apply_ne_top n)]
  refine ⟨hval_nn, ?_⟩
  rw [pmfCrossEntropy_def, tsum_congr hterm,
    ← ENNReal.ofReal_tsum_of_nonneg (fun n => mul_nonneg ENNReal.toReal_nonneg (hg_nn n)) hqg_sum,
    htsum_eq]

/-- **Countable-alphabet entropy finiteness and relative-entropy identity**
(`\label{lem:finite-entropy}`, `\eqref{eq:relative-entropy-identity}`,
`\eqref{eq:gibbs-inequality}`): if $\sum_{n \in S} q_n (n + 1) < \infty$, then $H(q) < \infty$,
$\sum_{n \in S} q_n |\psi(n)| < \infty$, $D(q \Vert p) < \infty$, and
$$D(q \Vert p) = -H(q) - \sum_{n \in S} q_n \psi(n) + P \sum_{n \in S} q_n (n + 1) \ge 0,$$
with equality in $H(q) + \sum_{n \in S} q_n \psi(n) \le P \sum_{n \in S} q_n (n + 1)$ if and only
if $q = p$. -/
theorem finite_entropy_identity {S : Set ℕ} {θ P : ℝ} {hθ : θ ∈ Set.Ioo (0 : ℝ) 1}
    {ϕ : SGapSpace S → ℝ} {ψ : ↥S → ℝ}
    (hϕ : IsSGapHolder S θ hθ ϕ)
    (hψ : ∀ y : RenewalSpace S, inducedPotential ϕ y = ψ (y 0))
    (hP : HasSum (fun n : ↥S => Real.exp (ψ n - P * ((n : ℕ) + 1 : ℝ))) 1)
    {q : PMF ↥S} (hq : Summable (fun n : ↥S => (q n).toReal * ((n : ℕ) + 1 : ℝ))) :
    pmfShannonEntropy q < ⊤ ∧
      Summable (fun n : ↥S => (q n).toReal * |ψ n|) ∧
      klDiv q.toMeasure (renewalPMF ψ P hP).toMeasure ≠ ⊤ ∧
      (klDiv q.toMeasure (renewalPMF ψ P hP).toMeasure).toReal =
        -(pmfShannonEntropy q).toReal - (∑' n : ↥S, (q n).toReal * ψ n) +
          P * ∑' n : ↥S, (q n).toReal * ((n : ℕ) + 1 : ℝ) ∧
      (pmfShannonEntropy q).toReal + (∑' n : ↥S, (q n).toReal * ψ n) ≤
        P * ∑' n : ↥S, (q n).toReal * ((n : ℕ) + 1 : ℝ) ∧
      (((pmfShannonEntropy q).toReal + (∑' n : ↥S, (q n).toReal * ψ n) =
          P * ∑' n : ↥S, (q n).toReal * ((n : ℕ) + 1 : ℝ)) ↔
        q = renewalPMF ψ P hP) := by
  obtain ⟨hq_abs, hq_psi⟩ :=
    summable_psi_of_summable_succ (fun n => abs_psi_le_linear hϕ hψ n) hq
  obtain ⟨hval_nn, hce⟩ := pmfCrossEntropy_eq_ofReal_renewal hP hq hq_psi
  let p : PMF ↥S := renewalPMF ψ P hP
  have hdecomp := pmfCrossEntropy_eq_pmfShannonEntropy_add_klDiv q p
  have hsh_lt : pmfShannonEntropy q < ⊤ :=
    lt_of_le_of_lt (pmfShannonEntropy_le_pmfCrossEntropy q p) (hce ▸ ENNReal.ofReal_lt_top)
  have hkl_lt : klDiv q.toMeasure p.toMeasure < ⊤ :=
    lt_of_le_of_lt (le_add_self.trans_eq hdecomp.symm) (hce ▸ ENNReal.ofReal_lt_top)
  have htoReal := congrArg ENNReal.toReal hdecomp
  rw [hce, ENNReal.toReal_ofReal hval_nn, ENNReal.toReal_add hsh_lt.ne hkl_lt.ne] at htoReal
  have hkl_eq : (klDiv q.toMeasure p.toMeasure).toReal =
      -(pmfShannonEntropy q).toReal - (∑' n : ↥S, (q n).toReal * ψ n) +
        P * ∑' n : ↥S, (q n).toReal * ((n : ℕ) + 1 : ℝ) := by linarith
  have hgibbs : (pmfShannonEntropy q).toReal + (∑' n : ↥S, (q n).toReal * ψ n) ≤
      P * ∑' n : ↥S, (q n).toReal * ((n : ℕ) + 1 : ℝ) := by
    linarith [ENNReal.toReal_nonneg (a := klDiv q.toMeasure p.toMeasure)]
  have heq_iff : ((pmfShannonEntropy q).toReal + (∑' n : ↥S, (q n).toReal * ψ n) =
      P * ∑' n : ↥S, (q n).toReal * ((n : ℕ) + 1 : ℝ)) ↔ q = p := by
    rw [← pmfCrossEntropy_eq_pmfShannonEntropy_iff hsh_lt.ne, hce]
    constructor
    · intro heq
      have h1 : P * (∑' n : ↥S, (q n).toReal * ((n : ℕ) + 1 : ℝ)) -
          (∑' n : ↥S, (q n).toReal * ψ n) = (pmfShannonEntropy q).toReal := by linarith
      rw [h1, ENNReal.ofReal_toReal hsh_lt.ne]
    · intro hce_eq
      have htr := congrArg ENNReal.toReal hce_eq
      rw [ENNReal.toReal_ofReal hval_nn] at htr
      linarith
  exact ⟨hsh_lt, hq_abs, hkl_lt.ne, hkl_eq, hgibbs, heq_iff⟩

/-! ### Marginal summation helpers on $Y_S$ -/

private lemma summable_marginal_returnTime {S : Set ℕ} {ν : Measure (RenewalSpace S)}
    [IsProbabilityMeasure ν] (hm : Integrable (fun y => (returnTime S y : ℝ)) ν) :
    let q : PMF ↥S := (ν.map (· 0)).toPMF
    Summable (fun n : ↥S => (q n).toReal * ((n : ℕ) + 1 : ℝ)) ∧
      (∑' n : ↥S, (q n).toReal * ((n : ℕ) + 1 : ℝ)) = ∫ y, (returnTime S y : ℝ) ∂ν := by
  intro q
  have hq_meas : q.toMeasure = ν.map (· 0) := Measure.toPMF_toMeasure _
  have hrt_eq : (fun y : RenewalSpace S => (returnTime S y : ℝ)) =
      (fun n : ↥S => ((n : ℕ) + 1 : ℝ)) ∘ (fun y : RenewalSpace S => y 0) := by
    ext y; rw [Function.comp_apply, returnTime_def]; push_cast; rfl
  have hint_q : Integrable (fun n : ↥S => ((n : ℕ) + 1 : ℝ)) q.toMeasure := by
    rw [hq_meas]
    exact (integrable_map_measure Measurable.of_discrete.aestronglyMeasurable
      (measurable_pi_apply 0).aemeasurable).mpr (hrt_eq ▸ hm)
  have hsum : Summable (fun n : ↥S => (q n).toReal * ((n : ℕ) + 1 : ℝ)) := by
    have hs := hint_q.hasFiniteIntegral
    rw [HasFiniteIntegral, lintegral_countable'] at hs
    have hcongr : (∑' n : ↥S, ENNReal.ofReal ((q n).toReal * ((n : ℕ) + 1 : ℝ))) < ⊤ := by
      refine lt_of_eq_of_lt (tsum_congr fun n => ?_) hs
      rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (q.apply_ne_top n),
        q.toMeasure_apply_singleton n (measurableSet_singleton n),
        Real.eNorm_eq_ofReal (by positivity), mul_comm]
    exact (ENNReal.summable_toReal hcongr.ne).congr fun n =>
      ENNReal.toReal_ofReal (mul_nonneg ENNReal.toReal_nonneg (by positivity))
  have htsum : (∑' n : ↥S, (q n).toReal * ((n : ℕ) + 1 : ℝ)) = ∫ y, (returnTime S y : ℝ) ∂ν := by
    calc
      ∑' n : ↥S, (q n).toReal * ((n : ℕ) + 1 : ℝ)
        = ∫ n : ↥S, ((n : ℕ) + 1 : ℝ) ∂q.toMeasure := by
            rw [PMF.integral_eq_tsum q _ hint_q]
            exact tsum_congr fun n => (smul_eq_mul _ _).symm
      _ = ∫ n : ↥S, ((n : ℕ) + 1 : ℝ) ∂(ν.map (· 0)) := by rw [hq_meas]
      _ = ∫ y : RenewalSpace S, ((y 0 : ℕ) + 1 : ℝ) ∂ν :=
            integral_map (measurable_pi_apply 0).aemeasurable
              Measurable.of_discrete.aestronglyMeasurable
      _ = ∫ y, (returnTime S y : ℝ) ∂ν :=
            integral_congr_ae (ae_of_all _ fun y => by
              dsimp only
              rw [returnTime_def]
              push_cast
              rfl)
  exact ⟨hsum, htsum⟩

private lemma integral_psi_eq_tsum_marginal {S : Set ℕ} {ψ : ↥S → ℝ}
    {ν : Measure (RenewalSpace S)} [IsProbabilityMeasure ν]
    (hq_abs : Summable (fun n : ↥S => ((ν.map (· 0)).toPMF n).toReal * |ψ n|)) :
    Integrable (fun y : RenewalSpace S => ψ (y 0)) ν ∧
      (∫ y, ψ (y 0) ∂ν) = ∑' n : ↥S, ((ν.map (· 0)).toPMF n).toReal * ψ n := by
  let q : PMF ↥S := (ν.map (· 0)).toPMF
  have hq_meas : q.toMeasure = ν.map (· 0) := Measure.toPMF_toMeasure _
  have hint_q : Integrable ψ q.toMeasure := by
    refine ⟨Measurable.of_discrete.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, lintegral_countable']
    have heq : (∑' n : ↥S, ‖ψ n‖ₑ * q.toMeasure {n}) =
        ∑' n : ↥S, ENNReal.ofReal ((q n).toReal * |ψ n|) := by
      refine tsum_congr fun n => ?_
      rw [q.toMeasure_apply_singleton n (measurableSet_singleton n), Real.eNorm_eq_ofReal_abs,
        ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (q.apply_ne_top n),
        mul_comm]
    rw [heq, ← ENNReal.ofReal_tsum_of_nonneg
      (fun _ => mul_nonneg ENNReal.toReal_nonneg (abs_nonneg _)) hq_abs]
    exact ENNReal.ofReal_lt_top
  have hint_ν : Integrable (fun y : RenewalSpace S => ψ (y 0)) ν := by
    have hint_map : Integrable ψ (ν.map (· 0)) := hq_meas ▸ hint_q
    exact (integrable_map_measure Measurable.of_discrete.aestronglyMeasurable
      (measurable_pi_apply 0).aemeasurable).mp hint_map
  refine ⟨hint_ν, ?_⟩
  calc
    ∫ y, ψ (y 0) ∂ν
      = ∫ n : ↥S, ψ n ∂(ν.map (· 0)) :=
          (integral_map (measurable_pi_apply 0).aemeasurable
            Measurable.of_discrete.aestronglyMeasurable).symm
    _ = ∫ n : ↥S, ψ n ∂q.toMeasure := by rw [← hq_meas]
    _ = ∑' n : ↥S, (q n).toReal * ψ n := by
          rw [PMF.integral_eq_tsum q ψ hint_q]
          exact tsum_congr fun n => smul_eq_mul _ _

private lemma measure_eq_dirac_of_measure_singleton_eq_one {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {x₀ : X} (hx₀ : MeasurableSet ({x₀} : Set X))
    (h1 : μ {x₀} = 1) : μ = Measure.dirac x₀ := by
  have hcompl : μ ({x₀}ᶜ) = 0 := by
    have hu : μ ({x₀} ∪ {x₀}ᶜ) = 1 := by rw [Set.union_compl_self, measure_univ]
    rw [measure_union disjoint_compl_right hx₀.compl, h1] at hu
    have h1_add : (1 : ℝ≥0∞) + 0 = 1 := add_zero 1
    exact (ENNReal.add_right_inj ENNReal.one_ne_top).mp (hu.trans h1_add.symm)
  ext A hA
  rw [Measure.dirac_apply' x₀ hA]
  by_cases hx : x₀ ∈ A
  · rw [Set.indicator_of_mem hx, Pi.one_apply, ← h1]
    have hsplit : A = {x₀} ∪ (A \ {x₀}) :=
      (Set.union_sdiff_cancel (Set.singleton_subset_iff.mpr hx)).symm
    have hnull : μ (A \ {x₀}) = 0 := measure_mono_null (fun _ hz => hz.2) hcompl
    rw [hsplit, measure_union disjoint_sdiff_self_right (hA.diff hx₀), hnull, add_zero]
  · rw [Set.indicator_of_notMem hx]
    refine measure_mono_null (fun z hz => ?_) hcompl
    intro hzx
    rw [Set.mem_singleton_iff] at hzx
    exact hx (hzx ▸ hz)

/-! ### Equilibrium upper bounds, pressure, and uniqueness (`\label{prop:equilibrium}`) -/

/-- **Free-energy upper bound without fixed-point atom** (`\eqref{eq:free-energy-upper-no-atom}`):
for any $\sigma$-invariant probability measure $\eta$ on $X_S$ with $\eta(\{0^\infty\}) = 0$,
$$h_\eta(\sigma) + \int \phi\,d\eta \le P.$$ -/
theorem freeEnergy_le_of_zeroSeq_eq_zero {S : Set ℕ} {θ P : ℝ} {hθ : θ ∈ Set.Ioo (0 : ℝ) 1}
    {ϕ : SGapSpace S → ℝ} {ψ : ↥S → ℝ} (hS : S.Nonempty)
    (hϕ : IsSGapHolder S θ hθ ϕ)
    (hψ : ∀ y : RenewalSpace S, inducedPotential ϕ y = ψ (y 0))
    (hP : HasSum (fun n : ↥S => Real.exp (ψ n - P * ((n : ℕ) + 1 : ℝ))) 1)
    {μ : Measure (SGapSpace S)} [IsProbabilityMeasure μ]
    (hμ : MeasurePreserving (sGapShift S) μ μ) (hzero : μ {zeroSeq S} = 0) :
    (kolmogorovSinaiEntropy (sGapShift S) μ).toReal + ∫ x, ϕ x ∂μ ≤ P := by
  have _ : Nonempty ↥S := hS.to_subtype
  obtain ⟨_, hν_prob, hν_mp, hm_int, _, habr, hint_ind⟩ := kac_abramov_forward hS hμ hzero
  have _ : IsProbabilityMeasure (inducedMeasure hS μ) := hν_prob
  have hm_pos : 0 < ∫ y, (returnTime S y : ℝ) ∂inducedMeasure hS μ :=
    lt_of_lt_of_le zero_lt_one (one_le_integral_returnTime hm_int)
  obtain ⟨hq_sum, hq_tsum⟩ := summable_marginal_returnTime hm_int
  obtain ⟨hsh_lt, hq_abs, _, _, hgibbs, _⟩ := finite_entropy_identity hϕ hψ hP hq_sum
  obtain ⟨_, hint_psi⟩ := integral_psi_eq_tsum_marginal hq_abs
  have hϕ_bdd : ∀ x : SGapSpace S, |ϕ x| ≤ sGapSupNorm S ϕ := fun x =>
    Dynamics.abs_apply_le_metricSupNormOn hϕ.2.2.1 (Set.mem_univ x)
  have hint_ϕ : ∫ x, ϕ x ∂μ =
      (∫ y, (returnTime S y : ℝ) ∂inducedMeasure hS μ)⁻¹ * ∫ y, ψ (y 0) ∂inducedMeasure hS μ := by
    rw [hint_ind ϕ (sGapSupNorm S ϕ) hϕ.continuous.measurable hϕ_bdd]
    congr 2; ext y; exact hψ y
  have hsh_eq : shannonEntropy ((inducedMeasure hS μ).map (· 0)) =
      pmfShannonEntropy ((inducedMeasure hS μ).map (· 0)).toPMF := by
    rw [← shannonEntropy_toMeasure, Measure.toPMF_toMeasure]
  have hks_le : (kolmogorovSinaiEntropy (renewalShift S) (inducedMeasure hS μ)).toReal ≤
      (pmfShannonEntropy ((inducedMeasure hS μ).map (· 0)).toPMF).toReal :=
    ENNReal.toReal_mono hsh_lt.ne
      ((kolmogorovSinaiEntropy_shift_le_shannonEntropy _ hν_mp).trans_eq hsh_eq)
  have hsum_le : (kolmogorovSinaiEntropy (renewalShift S) (inducedMeasure hS μ)).toReal +
      (∫ y, ψ (y 0) ∂inducedMeasure hS μ) ≤
      P * ∫ y, (returnTime S y : ℝ) ∂inducedMeasure hS μ := by
    rw [hint_psi, ← hq_tsum]
    linarith
  have hdiv := mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hm_pos.le)
  have hrhs : (∫ y, (returnTime S y : ℝ) ∂inducedMeasure hS μ)⁻¹ *
      (P * ∫ y, (returnTime S y : ℝ) ∂inducedMeasure hS μ) = P := by
    field_simp [hm_pos.ne']
  rw [habr, hint_ϕ, ← mul_add]
  linarith

/-- Nonnegativity of `freeEnergyDefect` for $\sigma$-invariant probability measures with
$\mu(\{0^\infty\}) = 0$ (`\eqref{eq:free-energy-upper-no-atom}`). -/
theorem freeEnergyDefect_nonneg_of_zeroSeq_eq_zero {S : Set ℕ} {θ P : ℝ}
    {hθ : θ ∈ Set.Ioo (0 : ℝ) 1} {ϕ : SGapSpace S → ℝ} {ψ : ↥S → ℝ} (hS : S.Nonempty)
    (hϕ : IsSGapHolder S θ hθ ϕ)
    (hψ : ∀ y : RenewalSpace S, inducedPotential ϕ y = ψ (y 0))
    (hP : HasSum (fun n : ↥S => Real.exp (ψ n - P * ((n : ℕ) + 1 : ℝ))) 1)
    {μ : Measure (SGapSpace S)} [IsProbabilityMeasure μ]
    (hμ : MeasurePreserving (sGapShift S) μ μ) (hzero : μ {zeroSeq S} = 0) :
    0 ≤ freeEnergyDefect P ϕ μ := by
  rw [freeEnergyDefect_def]
  linarith [freeEnergy_le_of_zeroSeq_eq_zero hS hϕ hψ hP hμ hzero]

/-- **Global free-energy upper bound** (`\label{prop:equilibrium}`): under $P > \phi(0^\infty)$,
every $\sigma$-invariant probability measure $\mu$ on $X_S$ satisfies
$h_\mu(\sigma) + \int \phi\,d\mu \le P$. -/
theorem freeEnergy_le {S : Set ℕ} {θ P : ℝ} {hθ : θ ∈ Set.Ioo (0 : ℝ) 1}
    {ϕ : SGapSpace S → ℝ} {ψ : ↥S → ℝ} (hS : S.Nonempty)
    (hϕ : IsSGapHolder S θ hθ ϕ)
    (hψ : ∀ y : RenewalSpace S, inducedPotential ϕ y = ψ (y 0))
    (hP : HasSum (fun n : ↥S => Real.exp (ψ n - P * ((n : ℕ) + 1 : ℝ))) 1)
    (hsep : ϕ (zeroSeq S) < P)
    {μ : Measure (SGapSpace S)} [IsProbabilityMeasure μ]
    (hμ : MeasurePreserving (sGapShift S) μ μ) :
    (kolmogorovSinaiEntropy (sGapShift S) μ).toReal + ∫ x, ϕ x ∂μ ≤ P := by
  have hβ_nn : 0 ≤ nonAtomWeight μ := by
    rw [nonAtomWeight_eq_measureReal_compl]
    exact measureReal_nonneg
  rcases eq_or_lt_of_le hβ_nn with hβ0 | hβ_pos
  · have ha1 : μ.real {zeroSeq S} = 1 := by
      have hsub : 1 - μ.real {zeroSeq S} = nonAtomWeight μ := rfl
      linarith
    have hμ_one : μ {zeroSeq S} = 1 := by
      rw [← ofReal_measureReal (measure_ne_top μ _), ha1, ENNReal.ofReal_one]
    have hdirac : μ = Measure.dirac (zeroSeq S) :=
      measure_eq_dirac_of_measure_singleton_eq_one (measurableSet_singleton _) hμ_one
    rw [hdirac, kolmogorovSinaiEntropy_dirac, ENNReal.toReal_zero, zero_add,
      integral_dirac' ϕ (zeroSeq S) hϕ.continuous.measurable.stronglyMeasurable]
    exact hsep.le
  · obtain ⟨hprob_t, hmp_t, hzero_t, _⟩ := splitOffZeroSeq_props hμ hβ_pos
    have _ : IsProbabilityMeasure (splitOffZeroSeq μ) := hprob_t
    have hdef_t := freeEnergyDefect_nonneg_of_zeroSeq_eq_zero hS hϕ hψ hP hmp_t hzero_t
    have hsplit := defect_splitting P hϕ.continuous hμ hβ_pos
    have ha_nn : 0 ≤ atomWeight μ := atomWeight_nonneg μ
    have hterm1 : 0 ≤ atomWeight μ * (P - ϕ (zeroSeq S)) :=
      mul_nonneg ha_nn (sub_nonneg.mpr hsep.le)
    have hterm2 : 0 ≤ nonAtomWeight μ * freeEnergyDefect P ϕ (splitOffZeroSeq μ) :=
      mul_nonneg hβ_pos.le hdef_t
    have hdef_nn : 0 ≤ freeEnergyDefect P ϕ μ := by linarith
    rw [freeEnergyDefect_def] at hdef_nn
    linarith

/-- Nonnegativity of `freeEnergyDefect` for every $\sigma$-invariant probability measure on $X_S$
(`\label{prop:equilibrium}`). -/
theorem freeEnergyDefect_nonneg {S : Set ℕ} {θ P : ℝ} {hθ : θ ∈ Set.Ioo (0 : ℝ) 1}
    {ϕ : SGapSpace S → ℝ} {ψ : ↥S → ℝ} (hS : S.Nonempty)
    (hϕ : IsSGapHolder S θ hθ ϕ)
    (hψ : ∀ y : RenewalSpace S, inducedPotential ϕ y = ψ (y 0))
    (hP : HasSum (fun n : ↥S => Real.exp (ψ n - P * ((n : ℕ) + 1 : ℝ))) 1)
    (hsep : ϕ (zeroSeq S) < P)
    {μ : Measure (SGapSpace S)} [IsProbabilityMeasure μ]
    (hμ : MeasurePreserving (sGapShift S) μ μ) :
    0 ≤ freeEnergyDefect P ϕ μ := by
  rw [freeEnergyDefect_def]
  linarith [freeEnergy_le hS hϕ hψ hP hsep hμ]

/-- The lifted Bernoulli measure $\mu_\phi = L(\nu_\phi)$ has free energy equal to $P$
(`\label{prop:equilibrium}`). -/
theorem freeEnergy_equilibriumLiftMeasure {S : Set ℕ} {θ P : ℝ} {hθ : θ ∈ Set.Ioo (0 : ℝ) 1}
    {ϕ : SGapSpace S → ℝ} {ψ : ↥S → ℝ} (hS : S.Nonempty)
    (hϕ : IsSGapHolder S θ hθ ϕ)
    (hψ : ∀ y : RenewalSpace S, inducedPotential ϕ y = ψ (y 0))
    (hP : HasSum (fun n : ↥S => Real.exp (ψ n - P * ((n : ℕ) + 1 : ℝ))) 1)
    (hsep : ϕ (zeroSeq S) < P) :
    (kolmogorovSinaiEntropy (sGapShift S) (equilibriumLiftMeasure ψ P hP)).toReal +
      ∫ x, ϕ x ∂(equilibriumLiftMeasure ψ P hP) = P := by
  have _ : Nonempty ↥S := hS.to_subtype
  have hm_int := integrable_returnTime_renewalBernoulliMeasure hϕ hψ hP hsep
  have hν_mp := measurePreserving_renewalShift_renewalBernoulliMeasure ψ P hP
  obtain ⟨_, _, _, _, habr, hint_lift⟩ := kac_abramov_converse hS hν_mp hm_int
  have hϕ_bdd : ∀ x : SGapSpace S, |ϕ x| ≤ sGapSupNorm S ϕ := fun x =>
    Dynamics.abs_apply_le_metricSupNormOn hϕ.2.2.1 (Set.mem_univ x)
  have hint_ϕ : ∫ x, ϕ x ∂(equilibriumLiftMeasure ψ P hP) =
      (∫ y, (returnTime S y : ℝ) ∂renewalBernoulliMeasure ψ P hP)⁻¹ *
        ∫ y, ψ (y 0) ∂renewalBernoulliMeasure ψ P hP := by
    rw [equilibriumLiftMeasure_def, hint_lift ϕ (sGapSupNorm S ϕ) hϕ.continuous.measurable hϕ_bdd]
    congr 2; ext y; exact hψ y
  obtain ⟨hq_sum, hq_tsum⟩ := summable_marginal_returnTime hm_int
  have hmap_p : ((renewalBernoulliMeasure ψ P hP).map (· 0)).toPMF = renewalPMF ψ P hP := by
    ext n
    rw [Measure.toPMF_apply, map_eval_renewalBernoulliMeasure,
      PMF.toMeasure_apply_singleton _ n (measurableSet_singleton n)]
  have hp_sum : Summable (fun n : ↥S => (renewalPMF ψ P hP n).toReal * ((n : ℕ) + 1 : ℝ)) :=
    hmap_p ▸ hq_sum
  obtain ⟨_, hp_abs, _, _, _, heq_iff⟩ := finite_entropy_identity hϕ hψ hP hp_sum
  have hp_eq : (pmfShannonEntropy (renewalPMF ψ P hP)).toReal +
      (∑' n : ↥S, (renewalPMF ψ P hP n).toReal * ψ n) =
      P * ∑' n : ↥S, (renewalPMF ψ P hP n).toReal * ((n : ℕ) + 1 : ℝ) :=
    heq_iff.mpr rfl
  obtain ⟨_, hint_psi⟩ := integral_psi_eq_tsum_marginal (hmap_p.symm ▸ hp_abs)
  have hks_ν : kolmogorovSinaiEntropy (renewalShift S) (renewalBernoulliMeasure ψ P hP) =
      pmfShannonEntropy (renewalPMF ψ P hP) := by
    change kolmogorovSinaiEntropy (TauCeti.Probability.shift (↥S))
      (Measure.infinitePi fun _ : ℕ => (renewalPMF ψ P hP).toMeasure) =
      pmfShannonEntropy (renewalPMF ψ P hP)
    rw [kolmogorovSinaiEntropy_shift_infinitePi_of_countable (renewalPMF ψ P hP).toMeasure,
      shannonEntropy_toMeasure]
  have hm_pos : 0 < ∫ y, (returnTime S y : ℝ) ∂renewalBernoulliMeasure ψ P hP :=
    lt_of_lt_of_le zero_lt_one (one_le_integral_returnTime hm_int)
  rw [equilibriumLiftMeasure_def] at hint_ϕ ⊢
  rw [habr, hint_ϕ, hks_ν, hint_psi, hmap_p, ← mul_add, hp_eq]
  have hp_tsum : (∑' n : ↥S, (renewalPMF ψ P hP n).toReal * ((n : ℕ) + 1 : ℝ)) =
      ∫ y, (returnTime S y : ℝ) ∂renewalBernoulliMeasure ψ P hP :=
    hmap_p ▸ hq_tsum
  rw [hp_tsum]
  field_simp [hm_pos.ne']

/-- The free-energy defect of $\mu_\phi = L(\nu_\phi)$ vanishes (`\label{prop:equilibrium}`). -/
theorem freeEnergyDefect_equilibriumLiftMeasure {S : Set ℕ} {θ P : ℝ} {hθ : θ ∈ Set.Ioo (0 : ℝ) 1}
    {ϕ : SGapSpace S → ℝ} {ψ : ↥S → ℝ} (hS : S.Nonempty)
    (hϕ : IsSGapHolder S θ hθ ϕ)
    (hψ : ∀ y : RenewalSpace S, inducedPotential ϕ y = ψ (y 0))
    (hP : HasSum (fun n : ↥S => Real.exp (ψ n - P * ((n : ℕ) + 1 : ℝ))) 1)
    (hsep : ϕ (zeroSeq S) < P) :
    freeEnergyDefect P ϕ (equilibriumLiftMeasure ψ P hP) = 0 := by
  rw [freeEnergyDefect_def, freeEnergy_equilibriumLiftMeasure hS hϕ hψ hP hsep, sub_self]

/-- **Topological pressure equals the renewal solution** (`\label{prop:equilibrium}`):
$$P_{\mathrm{top}}(X_S, \sigma, \phi) = P.$$ -/
theorem topologicalPressure_eq_renewal_solution {S : Set ℕ} {θ P : ℝ} {hθ : θ ∈ Set.Ioo (0 : ℝ) 1}
    {ϕ : SGapSpace S → ℝ} {ψ : ↥S → ℝ} (hS : S.Nonempty)
    (hϕ : IsSGapHolder S θ hθ ϕ)
    (hψ : ∀ y : RenewalSpace S, inducedPotential ϕ y = ψ (y 0))
    (hP : HasSum (fun n : ↥S => Real.exp (ψ n - P * ((n : ℕ) + 1 : ℝ))) 1)
    (hsep : ϕ (zeroSeq S) < P) :
    Dynamics.topologicalPressure (sGapShift S) ϕ Set.univ = (P : EReal) := by
  let _ : MetricSpace (SGapSpace S) := sGapMetricSpace S θ hθ
  have _ : Nonempty (SGapSpace S) := ⟨zeroSeq S⟩
  have _ : BorelSpace (SGapSpace S) := Subtype.borelSpace _
  have _ : IsProbabilityMeasure (equilibriumLiftMeasure ψ P hP) :=
    isProbabilityMeasure_equilibriumLiftMeasure hϕ hψ hP hsep
  have hmp_eq := measurePreserving_sGapShift_equilibriumLiftMeasure hϕ hψ hP hsep
  have hϕ_bdd : ∀ x ∈ (Set.univ : Set (SGapSpace S)), |ϕ x| ≤ sGapSupNorm S ϕ := fun x _ =>
    Dynamics.abs_apply_le_metricSupNormOn hϕ.2.2.1 (Set.mem_univ x)
  have hne_bot : Dynamics.topologicalPressure (sGapShift S) ϕ Set.univ ≠ ⊥ :=
    Dynamics.topologicalPressure_ne_bot_of_mapsTo Set.univ_nonempty
      (mapsTo_univ (sGapShift S) _) hϕ_bdd
  have hne_top : Dynamics.topologicalPressure (sGapShift S) ϕ Set.univ ≠ ⊤ :=
    Dynamics.topologicalPressure_ne_top_of_coverEntropy_lt_top (mapsTo_univ (sGapShift S) _)
      (coverEntropy_sGapShift_lt_top S) hϕ_bdd
  have hP_le : P ≤ (Dynamics.topologicalPressure (sGapShift S) ϕ Set.univ).toReal := by
    have hup := (Dynamics.kolmogorovSinaiEntropy_add_integral_le_topologicalPressure
      (continuous_sGapShift S) hϕ.continuous (coverEntropy_sGapShift_lt_top S) hmp_eq).2
    rwa [freeEnergy_equilibriumLiftMeasure hS hϕ hψ hP hsep] at hup
  have hle_P : (Dynamics.topologicalPressure (sGapShift S) ϕ Set.univ).toReal ≤ P := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨μ, hμ_prob, hμ_mp, hμ_ge⟩ := Dynamics.exists_measurePreserving_freeEnergy_ge_sub
      (continuous_sGapShift S) hϕ.continuous (coverEntropy_sGapShift_lt_top S) hε
    have _ : IsProbabilityMeasure μ := hμ_prob
    have hμ_le := freeEnergy_le hS hϕ hψ hP hsep hμ_mp
    linarith
  have htoReal_eq : (Dynamics.topologicalPressure (sGapShift S) ϕ Set.univ).toReal = P :=
    le_antisymm hle_P hP_le
  rw [← EReal.coe_toReal hne_top hne_bot, htoReal_eq]

/-- **Uniqueness of the equilibrium state** (`\label{prop:equilibrium}`): for any
$\sigma$-invariant probability measure $\mu$ on $X_S$, $\Delta_\phi(\mu) = 0$ if and only if
$\mu = \mu_\phi$. -/
theorem equilibrium_state_unique {S : Set ℕ} {θ P : ℝ} {hθ : θ ∈ Set.Ioo (0 : ℝ) 1}
    {ϕ : SGapSpace S → ℝ} {ψ : ↥S → ℝ} (hS : S.Nonempty)
    (hϕ : IsSGapHolder S θ hθ ϕ)
    (hψ : ∀ y : RenewalSpace S, inducedPotential ϕ y = ψ (y 0))
    (hP : HasSum (fun n : ↥S => Real.exp (ψ n - P * ((n : ℕ) + 1 : ℝ))) 1)
    (hsep : ϕ (zeroSeq S) < P)
    {μ : Measure (SGapSpace S)} [IsProbabilityMeasure μ]
    (hμ : MeasurePreserving (sGapShift S) μ μ) :
    freeEnergyDefect P ϕ μ = 0 ↔ μ = equilibriumLiftMeasure ψ P hP := by
  refine ⟨fun hdef0 => ?_,
    fun hEq => hEq ▸ freeEnergyDefect_equilibriumLiftMeasure hS hϕ hψ hP hsep⟩
  have hβ_pos : 0 < nonAtomWeight μ := by
    have hβ_nn : 0 ≤ nonAtomWeight μ := by
      rw [nonAtomWeight_eq_measureReal_compl]; exact measureReal_nonneg
    rcases eq_or_lt_of_le hβ_nn with hβ0 | hpos
    · exfalso
      have ha1 : μ.real {zeroSeq S} = 1 := by
        have hsub : 1 - μ.real {zeroSeq S} = nonAtomWeight μ := rfl
        linarith
      have hμ_one : μ {zeroSeq S} = 1 := by
        rw [← ofReal_measureReal (measure_ne_top μ _), ha1, ENNReal.ofReal_one]
      have hdirac : μ = Measure.dirac (zeroSeq S) :=
        measure_eq_dirac_of_measure_singleton_eq_one (measurableSet_singleton _) hμ_one
      rw [hdirac, freeEnergyDefect_def, kolmogorovSinaiEntropy_dirac, ENNReal.toReal_zero,
        zero_add, integral_dirac' ϕ (zeroSeq S) hϕ.continuous.measurable.stronglyMeasurable]
        at hdef0
      linarith
    · exact hpos
  obtain ⟨hprob_t, hmp_t, hzero_t, _⟩ := splitOffZeroSeq_props hμ hβ_pos
  have hdef_t : 0 ≤ freeEnergyDefect P ϕ (splitOffZeroSeq μ) := by
    have _ : IsProbabilityMeasure (splitOffZeroSeq μ) := hprob_t
    exact freeEnergyDefect_nonneg_of_zeroSeq_eq_zero hS hϕ hψ hP hmp_t hzero_t
  have hsplit := defect_splitting P hϕ.continuous hμ hβ_pos
  rw [hdef0] at hsplit
  have hterm2_nn : 0 ≤ nonAtomWeight μ * freeEnergyDefect P ϕ (splitOffZeroSeq μ) :=
    mul_nonneg hβ_pos.le hdef_t
  have ha_nn : 0 ≤ atomWeight μ := atomWeight_nonneg μ
  have hgap_pos : 0 < P - ϕ (zeroSeq S) := sub_pos.mpr hsep
  have ha0 : atomWeight μ = 0 := by nlinarith
  have hzero : μ {zeroSeq S} = 0 := by
    rw [← ofReal_measureReal (measure_ne_top μ _)]
    change ENNReal.ofReal (atomWeight μ) = 0
    rw [ha0, ENNReal.ofReal_zero]
  have _ : Nonempty ↥S := hS.to_subtype
  obtain ⟨_, hν_prob, hν_mp, hm_int, _, habr, hint_ind⟩ := kac_abramov_forward hS hμ hzero
  have _ : IsProbabilityMeasure (inducedMeasure hS μ) := hν_prob
  have hm_pos : 0 < ∫ y, (returnTime S y : ℝ) ∂inducedMeasure hS μ :=
    lt_of_lt_of_le zero_lt_one (one_le_integral_returnTime hm_int)
  obtain ⟨hq_sum, hq_tsum⟩ := summable_marginal_returnTime hm_int
  obtain ⟨hsh_lt, hq_abs, _, _, hgibbs, heq_iff⟩ := finite_entropy_identity hϕ hψ hP hq_sum
  obtain ⟨_, hint_psi⟩ := integral_psi_eq_tsum_marginal hq_abs
  have hϕ_bdd : ∀ x : SGapSpace S, |ϕ x| ≤ sGapSupNorm S ϕ := fun x =>
    Dynamics.abs_apply_le_metricSupNormOn hϕ.2.2.1 (Set.mem_univ x)
  have hint_ϕ : ∫ x, ϕ x ∂μ =
      (∫ y, (returnTime S y : ℝ) ∂inducedMeasure hS μ)⁻¹ *
        ∫ y, ψ (y 0) ∂inducedMeasure hS μ := by
    rw [hint_ind ϕ (sGapSupNorm S ϕ) hϕ.continuous.measurable hϕ_bdd]
    congr 2; ext y; exact hψ y
  have hfe_eq : (kolmogorovSinaiEntropy (sGapShift S) μ).toReal + ∫ x, ϕ x ∂μ = P := by
    rw [freeEnergyDefect_def] at hdef0; linarith
  have hind_eq : (kolmogorovSinaiEntropy (renewalShift S) (inducedMeasure hS μ)).toReal +
      (∫ y, ψ (y 0) ∂inducedMeasure hS μ) =
      P * ∫ y, (returnTime S y : ℝ) ∂inducedMeasure hS μ := by
    rw [habr, hint_ϕ, ← mul_add, inv_mul_eq_div, div_eq_iff hm_pos.ne'] at hfe_eq
    exact hfe_eq
  let q : PMF ↥S := ((inducedMeasure hS μ).map (· 0)).toPMF
  have hsh_eq : shannonEntropy ((inducedMeasure hS μ).map (· 0)) = pmfShannonEntropy q := by
    rw [← shannonEntropy_toMeasure, Measure.toPMF_toMeasure]
  have hks_le_enn : kolmogorovSinaiEntropy (renewalShift S) (inducedMeasure hS μ) ≤
      shannonEntropy ((inducedMeasure hS μ).map (· 0)) :=
    kolmogorovSinaiEntropy_shift_le_shannonEntropy _ hν_mp
  have hsh_fin : shannonEntropy ((inducedMeasure hS μ).map (· 0)) < ⊤ := hsh_eq ▸ hsh_lt
  have hks_fin : kolmogorovSinaiEntropy (renewalShift S) (inducedMeasure hS μ) ≠ ⊤ :=
    (lt_of_le_of_lt hks_le_enn hsh_fin).ne
  have hks_le : (kolmogorovSinaiEntropy (renewalShift S) (inducedMeasure hS μ)).toReal ≤
      (pmfShannonEntropy q).toReal :=
    ENNReal.toReal_mono hsh_lt.ne (hks_le_enn.trans_eq hsh_eq)
  rw [hint_psi] at hind_eq
  rw [hq_tsum] at hgibbs heq_iff
  have hgibbs_eq : (pmfShannonEntropy q).toReal + (∑' n : ↥S, (q n).toReal * ψ n) =
      P * ∫ y, (returnTime S y : ℝ) ∂inducedMeasure hS μ := by
    linarith
  have hks_tr_eq : (kolmogorovSinaiEntropy (renewalShift S) (inducedMeasure hS μ)).toReal =
      (shannonEntropy ((inducedMeasure hS μ).map (· 0))).toReal := by
    rw [hsh_eq]; linarith
  have hks_enn_eq : kolmogorovSinaiEntropy (renewalShift S) (inducedMeasure hS μ) =
      shannonEntropy ((inducedMeasure hS μ).map (· 0)) :=
    (ENNReal.toReal_eq_toReal_iff' hks_fin hsh_fin.ne).mp hks_tr_eq
  have hqp : q = renewalPMF ψ P hP := heq_iff.mp hgibbs_eq
  have hmap_eq : (inducedMeasure hS μ).map (· 0) = (renewalPMF ψ P hP).toMeasure := by
    rw [← hqp, Measure.toPMF_toMeasure]
  have hν_eq : inducedMeasure hS μ = renewalBernoulliMeasure ψ P hP := by
    have hrig := infinitePi_eq_of_kolmogorovSinaiEntropy_eq_shannonEntropy hν_mp hsh_fin hks_enn_eq
    rw [hmap_eq] at hrig
    exact hrig
  rw [← towerLift_inducedMeasure hS hμ hzero, equilibriumLiftMeasure_def]
  exact congrArg towerLift hν_eq

/-- **Full equilibrium-state and topological-pressure characterization**
(`\label{prop:equilibrium}`): $\mu_\phi = L(\nu_\phi)$ is a $\sigma$-invariant probability measure
on $X_S$, $P_{\mathrm{top}}(X_S, \sigma, \phi) = P$, every $\mu \in \mathcal{M}_\sigma(X_S)$
satisfies $h_\mu(\sigma) + \int \phi\,d\mu \le P$, and equality holds if and only if
$\mu = \mu_\phi$. -/
theorem equilibrium_state_and_pressure {S : Set ℕ} {θ P : ℝ} {hθ : θ ∈ Set.Ioo (0 : ℝ) 1}
    {ϕ : SGapSpace S → ℝ} {ψ : ↥S → ℝ} (hS : S.Nonempty)
    (hϕ : IsSGapHolder S θ hθ ϕ)
    (hψ : ∀ y : RenewalSpace S, inducedPotential ϕ y = ψ (y 0))
    (hP : HasSum (fun n : ↥S => Real.exp (ψ n - P * ((n : ℕ) + 1 : ℝ))) 1)
    (hsep : ϕ (zeroSeq S) < P) :
    IsProbabilityMeasure (equilibriumLiftMeasure ψ P hP) ∧
      MeasurePreserving (sGapShift S)
        (equilibriumLiftMeasure ψ P hP) (equilibriumLiftMeasure ψ P hP) ∧
      Dynamics.topologicalPressure (sGapShift S) ϕ Set.univ = (P : EReal) ∧
      (kolmogorovSinaiEntropy (sGapShift S) (equilibriumLiftMeasure ψ P hP)).toReal +
        (∫ x, ϕ x ∂(equilibriumLiftMeasure ψ P hP)) = P ∧
      (∀ (μ : Measure (SGapSpace S)) [IsProbabilityMeasure μ],
        MeasurePreserving (sGapShift S) μ μ →
        (kolmogorovSinaiEntropy (sGapShift S) μ).toReal + ∫ x, ϕ x ∂μ ≤ P ∧
          (((kolmogorovSinaiEntropy (sGapShift S) μ).toReal + ∫ x, ϕ x ∂μ = P) ↔
            μ = equilibriumLiftMeasure ψ P hP)) := by
  refine ⟨isProbabilityMeasure_equilibriumLiftMeasure hϕ hψ hP hsep,
    measurePreserving_sGapShift_equilibriumLiftMeasure hϕ hψ hP hsep,
    topologicalPressure_eq_renewal_solution hS hϕ hψ hP hsep,
    freeEnergy_equilibriumLiftMeasure hS hϕ hψ hP hsep,
    fun μ _ hμ => ⟨freeEnergy_le hS hϕ hψ hP hsep hμ, ?_⟩⟩
  rw [← equilibrium_state_unique hS hϕ hψ hP hsep hμ, freeEnergyDefect_def]
  exact ⟨fun h => by linarith, fun h => by linarith⟩

/-! ### Equilibrium return-block cylinder weights (`\label{cor:block-weights}`) -/

private lemma image_renewalEncode_coord_zero_eq {S : Set ℕ} (hS : S.Nonempty) (n : ↥S) :
    renewalEncode S '' {y : RenewalSpace S | y 0 = n} =
      returnBlockCylinder S (n : ℕ) ∩ recurrentCylinderOne S := by
  ext x
  simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_inter_iff, mem_returnBlockCylinder_iff]
  constructor
  · rintro ⟨y, rfl, rfl⟩
    exact ⟨⟨renewalEncodeSeq_zero S y,
      fun _ hj0 hj1 => renewalEncodeSeq_of_lt_first_return hj0 hj1,
      renewalEncodeSeq_first_return S y⟩,
      renewalEncode_mem_recurrentCylinderOne S y⟩
  · rintro ⟨⟨hx0, hxmid, hxret⟩, hxrec⟩
    refine ⟨renewalDecode S hS x, ?_, renewalEncode_renewalDecode hS hxrec⟩
    let y := renewalDecode S hS x
    have hy : renewalEncode S y = x := renewalEncode_renewalDecode hS hxrec
    by_contra hne
    have hval_ne : (y 0 : ℕ) ≠ (n : ℕ) := fun hv => hne (Subtype.ext hv)
    rcases lt_or_gt_of_ne hval_ne with hlt | hgt
    · have htrue : (x : ℕ → Bool) ((y 0 : ℕ) + 1) = true := by
        rw [← hy, coe_renewalEncode]; exact renewalEncodeSeq_first_return S y
      have hfalse := hxmid ((y 0 : ℕ) + 1) (Nat.succ_pos _) (Nat.succ_lt_succ hlt)
      rw [htrue] at hfalse; cases hfalse
    · have hfalse : (x : ℕ → Bool) ((n : ℕ) + 1) = false := by
        rw [← hy, coe_renewalEncode]
        exact renewalEncodeSeq_of_lt_first_return (Nat.succ_pos _) (Nat.succ_lt_succ hgt)
      rw [hxret] at hfalse; cases hfalse

private lemma measurableSet_returnBlockCylinder (S : Set ℕ) (n : ℕ) :
    MeasurableSet (returnBlockCylinder S n) := by
  have heq : returnBlockCylinder S n =
      cylinderOne S ∩
        (⋂ j ∈ Finset.Ioo 0 (n + 1), (fun x : SGapSpace S => (x : ℕ → Bool) j) ⁻¹' {false}) ∩
        ((fun x : SGapSpace S => (x : ℕ → Bool) (n + 1)) ⁻¹' {true}) := by
    ext x
    simp only [mem_returnBlockCylinder_iff, mem_cylinderOne_iff, Set.mem_inter_iff,
      Set.mem_iInter₂, Finset.mem_Ioo, Set.mem_preimage, Set.mem_singleton_iff]
    tauto
  rw [heq]
  refine ((measurableSet_cylinderOne S).inter ?_).inter
    ((measurable_pi_apply (n + 1)).comp measurable_subtype_coe (measurableSet_singleton true))
  exact Finset.measurableSet_biInter _ fun j _ =>
    (measurable_pi_apply j).comp measurable_subtype_coe (measurableSet_singleton false)

/-- **Equilibrium return-block cylinder weights** (`\label{cor:block-weights}`): for every
$n \in S$,
$$\mu_\phi([10^n 1]) = \mu_\phi([1]) e^{\psi(n) - P(n + 1)}, \qquad
\mu_\phi([1])^{-1} = \sum_{n \in S} (n + 1) e^{\psi(n) - P(n + 1)}.$$ -/
theorem equilibrium_block_weights {S : Set ℕ} {θ P : ℝ} {hθ : θ ∈ Set.Ioo (0 : ℝ) 1}
    {ϕ : SGapSpace S → ℝ} {ψ : ↥S → ℝ} (hS : S.Nonempty)
    (hϕ : IsSGapHolder S θ hθ ϕ)
    (hψ : ∀ y : RenewalSpace S, inducedPotential ϕ y = ψ (y 0))
    (hP : HasSum (fun n : ↥S => Real.exp (ψ n - P * ((n : ℕ) + 1 : ℝ))) 1)
    (hsep : ϕ (zeroSeq S) < P) :
    (∀ n : ↥S,
      (equilibriumLiftMeasure ψ P hP).real (returnBlockCylinder S (n : ℕ)) =
        (equilibriumLiftMeasure ψ P hP).real (cylinderOne S) *
          Real.exp (ψ n - P * ((n : ℕ) + 1 : ℝ))) ∧
      ((equilibriumLiftMeasure ψ P hP).real (cylinderOne S))⁻¹ =
        ∑' n : ↥S, ((n : ℕ) + 1 : ℝ) * Real.exp (ψ n - P * ((n : ℕ) + 1 : ℝ)) := by
  let μ := equilibriumLiftMeasure ψ P hP
  let ν := renewalBernoulliMeasure ψ P hP
  have _ : IsProbabilityMeasure μ := isProbabilityMeasure_equilibriumLiftMeasure hϕ hψ hP hsep
  have hμ_mp := measurePreserving_sGapShift_equilibriumLiftMeasure hϕ hψ hP hsep
  have hzero : μ {zeroSeq S} = 0 := equilibriumLiftMeasure_zeroSeq_eq_zero ψ P hP
  have hm_int := integrable_returnTime_renewalBernoulliMeasure hϕ hψ hP hsep
  have hm_pos : 0 < meanReturnTime ψ P hP :=
    lt_of_lt_of_le zero_lt_one (one_le_meanReturnTime hϕ hψ hP hsep)
  have hcyl_real : μ.real (cylinderOne S) = (meanReturnTime ψ P hP)⁻¹ := by
    rw [Measure.real, equilibriumLiftMeasure_cylinderOne ψ P hP, ENNReal.toReal_inv,
      ENNReal.toReal_ofReal hm_pos.le]
  refine ⟨fun n => ?_, ?_⟩
  · have hD_meas : MeasurableSet {y : RenewalSpace S | y 0 = n} :=
      show MeasurableSet ((fun y : RenewalSpace S => y 0) ⁻¹' {n}) from
        (measurable_pi_apply 0) (measurableSet_singleton n)
    have hnull_sdiff : μ (returnBlockCylinder S (n : ℕ) \ recurrentCylinderOne S) = 0 := by
      refine measure_mono_null (fun x hx => ?_) (measure_sdiff_recurrentCylinderOne hμ_mp hzero)
      exact ⟨mem_cylinderOne_iff.mpr (mem_returnBlockCylinder_iff.mp hx.1).1, hx.2⟩
    have hmeas_eq : μ (returnBlockCylinder S (n : ℕ)) =
        μ (returnBlockCylinder S (n : ℕ) ∩ recurrentCylinderOne S) := by
      have hunion : (returnBlockCylinder S (n : ℕ) ∩ recurrentCylinderOne S) ∪
          (returnBlockCylinder S (n : ℕ) \ recurrentCylinderOne S) =
          returnBlockCylinder S (n : ℕ) :=
        Set.inter_union_sdiff _ _
      have hdisj : Disjoint (returnBlockCylinder S (n : ℕ) ∩ recurrentCylinderOne S)
          (returnBlockCylinder S (n : ℕ) \ recurrentCylinderOne S) :=
        disjoint_sdiff_self_right.mono_left Set.inter_subset_right
      conv_lhs => rw [← hunion]
      rw [measure_union hdisj
        ((measurableSet_returnBlockCylinder S (n : ℕ)).diff (measurableSet_recurrentCylinderOne S)),
        hnull_sdiff, add_zero]
    have hreal_eq : μ.real (returnBlockCylinder S (n : ℕ)) =
        μ.real (renewalEncode S '' {y : RenewalSpace S | y 0 = n}) := by
      rw [image_renewalEncode_coord_zero_eq hS n, Measure.real, Measure.real, hmeas_eq]
    have hν_real : ν.real {y : RenewalSpace S | y 0 = n} =
        Real.exp (ψ n - P * ((n : ℕ) + 1 : ℝ)) := by
      have hpre : {y : RenewalSpace S | y 0 = n} = (fun y : RenewalSpace S => y 0) ⁻¹' {n} := rfl
      rw [Measure.real, hpre, ← Measure.map_apply (measurable_pi_apply 0)
        (measurableSet_singleton n), map_eval_renewalBernoulliMeasure,
        PMF.toMeasure_apply_singleton _ n (measurableSet_singleton n),
        renewalPMF_toReal, renewalWeight_def]
    rw [hreal_eq]
    change (towerLift ν).real (renewalEncode S '' {y : RenewalSpace S | y 0 = n}) =
      μ.real (cylinderOne S) * Real.exp (ψ n - P * ((n : ℕ) + 1 : ℝ))
    rw [towerLift_real_image_renewalEncode hm_int hD_meas, hν_real, hcyl_real, meanReturnTime_def]
  · rw [hcyl_real, inv_inv, meanReturnTime_eq_tsum hϕ hψ hP hsep]
    exact tsum_congr fun n => by rw [renewalWeight_def]

end Papers.arxiv_2606_17031

end
