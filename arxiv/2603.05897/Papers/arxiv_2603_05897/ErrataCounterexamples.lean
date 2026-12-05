module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Petr Zamolodtchikov, "A Minimax Theory of
   Nonparametric Regression Under Covariate Shift", arXiv:2603.05897v1,
   https://arxiv.org/abs/2603.05897. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_05897.RateAnalysis
public import Papers.arxiv_2603_05897.UpperBounds
public import TauCeti.Probability.Distributions.Laplace.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Formal Counterexamples to Printed Claims in `arXiv:2603.05897v1`

Formalization in Lean with standard axioms of genuine-carrier counterexamples establishing the
exactness and necessity of the repairs noted in `README.md` (`## Formalization Notes`) for Petr
Zamolodtchikov's preprint *A Minimax Theory of Nonparametric Regression Under Covariate Shift*
(`arXiv:2603.05897v1`) (alongside `not_inLocalMassClass_expMeasure_half` in `DistributionFamilies`
and `not_inLocalMassClass_unitBall_dim_thirteen` in `UpperBounds`).

## Main declarations

* `Papers.«arxiv-2603.05897».counterexample_transferFn_pow_gamma_not_mono`: counterexample to
  monotonicity of $\gamma \mapsto \mathcal{T}(P, Q, \gamma)^\gamma$ (`\label{lem.ratio.bound}`
  (ii), `main.tex:683, 2152`) using $P = Q = \mathrm{Unif}([0, 1/2])$ in dimension $d = 1$.
* `Papers.«arxiv-2603.05897».counterexample_renyi_swapped_args`: counterexample to the swapped
  Rényi divergence hypothesis $D_\alpha(P, Q) < \infty$ in `\label{lem.renyi.to.gamma}`
  (`main.tex:706`) using $(P, Q) = (\mathrm{Exp}(4), \mathrm{Exp}(1))$ at $\alpha = 2$.
* `Papers.«arxiv-2603.05897».counterexample_pareto_pair_min_alpha`: counterexample to using
  $\alpha_P \wedge \alpha_Q$ instead of $\alpha_P \vee \alpha_Q$ in the joint Pareto regularity
  bound (`\label{ex.pareto}` / `\label{lem.pareto}`, `main.tex:622, 2106`) at
  $(P, Q) = (\mathrm{Par}(10, 1), \mathrm{Par}(1, 1))$.
* `Papers.«arxiv-2603.05897».counterexample_bias_term_missing_L`: counterexample showing the
  omitted Hölder factor $L$ is required on the right-hand side of `\label{lem.bias.term}` (ii)
  (`main.tex:1151`), constructed for $d = 1, \beta = 1, \tau = 2$ with $P = \mathrm{Unif}([0, 1])$.
* `Papers.«arxiv-2603.05897».counterexample_variance_subgaussian_tail`: counterexample showing the
  printed sub-Gaussian tail $K_d n^{2d+1} \exp(-H \eta^2)$ in
  `\label{prop.variance.bound.general.case}` (`main.tex:1176`) fails for centered sub-exponential
  Laplace noise ($\mathrm{Laplace}(0, 1)$) at $d = 1, n = 2, k \equiv 1$ for every $H > 0$.
* `Papers.«arxiv-2603.05897».counterexample_two_sample_ceil_exceeds_n`: counterexample showing
  unbounded target size $m > \exp(n / V_\tau)$ forces $\ell = \lceil V_\tau \log(n m) \rceil > n$
  so that the density-based neighbor count collapses, requiring a sample-size coupling condition in
  `\label{th.upper.bound.two.sample}` and `\label{th.rates.local.k.two.sample.proof}`.
* `Papers.«arxiv-2603.05897».counterexample_pareto_rate_cond`,
  `Papers.«arxiv-2603.05897».counterexample_pareto_accel_denom_zero`,
  `Papers.«arxiv-2603.05897».counterexample_exponential_critical`: counterexamples to the shifted
  threshold and vanishing denominator in `\label{ex.pareto}` and critical equality in
  `\label{ex.exponential}`.
* `Papers.«arxiv-2603.05897».powerLawUnitDensity`,
  `Papers.«arxiv-2603.05897».powerLawUnitMeasure`,
  `Papers.«arxiv-2603.05897».integrabilityIndex_powerLaw_unit`,
  `Papers.«arxiv-2603.05897».counterexample_synergistic_powerlaw`: exact power-law transfer index
  and counterexamples to the printed `1 / (a - 1)` (`a = 1 / 2, 1`), `γ ≥ r_β`, and
  `[n, n ^ ((2β+1)/(2β+a))]` claims in `\label{rem.synergistic}` (`main.tex:600-605`).

## Source correspondence

From `main.tex`: Section 3.1 (`\label{th.upper.bound.two.sample}`),
Section 3.3 (`\label{rem.synergistic}`, `\label{ex.pareto}`, `\label{ex.exponential}`),
Section 4.1 (`\label{lem.renyi.to.gamma}`), Appendix A.2 (`\label{lem.bias.term}` (ii),
`\label{prop.variance.bound.general.case}`), Appendix A.6
(`\label{th.rates.local.k.two.sample.proof}`), Appendix B (`\label{lem.pareto}`), and Appendix C
(`\label{lem.ratio.bound}` (ii)).

## Source notes

Every theorem in this module gives a formal refutation of a printed mathematical claim in
`main.tex` under the standing hypotheses of the paper; see `Papers/arxiv-2603.05897/README.md`
(`## Formalization Notes`).
-/

public section

open Filter MeasureTheory ProbabilityTheory InformationTheory Set
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2603_05897

section Counterexamples

/-! ### 1. Counterexample to `\label{lem.ratio.bound}` (ii): `T(P, Q, γ) ^ γ` not nondecreasing -/

private lemma transferFn_unifHalf_eq (γ : ℝ) :
    let S : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 ∈ Set.Icc (0 : ℝ) (1 / 2)}
    let p : EuclideanSpace ℝ (Fin 1) → ℝ := S.indicator (fun _ ↦ 2)
    let P : Measure (EuclideanSpace ℝ (Fin 1)) := volume.withDensity (fun x ↦ ENNReal.ofReal (p x))
    transferFn P P γ = ENNReal.ofReal ((2 : ℝ) ^ (-γ)) ∧ InLocalMassClass 2 2 P := by
  intro S p P
  let e : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ x 0
  have he_mp : MeasurePreserving e volume volume :=
    (MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ).comp (PiLp.volume_preserving_ofLp (Fin 1))
  have hS_closed : IsClosed S :=
    isClosed_Icc.preimage (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0)
  have hS_meas : MeasurableSet S := hS_closed.measurableSet
  have hp_meas : Measurable p := measurable_const.indicator hS_meas
  have hvol_S : volume S = ENNReal.ofReal (1 / 2) := by
    rw [show S = e ⁻¹' Set.Icc (0 : ℝ) (1 / 2) from rfl,
      he_mp.measure_preimage measurableSet_Icc.nullMeasurableSet]
    simp
  have hP_eq_restrict : P = (2 : ℝ≥0∞) • volume.restrict S := by
    dsimp [P, p]
    have hfn : (fun x ↦ ENNReal.ofReal (S.indicator (fun _ ↦ (2 : ℝ)) x)) =
        S.indicator (fun _ ↦ (2 : ℝ≥0∞)) := by
      ext x; by_cases hx : x ∈ S <;> simp [hx]
    have hwith : volume.withDensity (S.indicator (fun _ ↦ (2 : ℝ≥0∞))) =
        (volume.restrict S).withDensity (fun _ ↦ (2 : ℝ≥0∞)) := by
      rw [withDensity_indicator hS_meas]
    rw [hfn, hwith, withDensity_const]
  have hP_prob : IsProbabilityMeasure P := by
    refine ⟨?_⟩
    have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
    rw [hP_eq_restrict, smul_apply, Measure.restrict_apply_univ, hvol_S, smul_eq_mul,
      h2, ← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  have hcb_eq : ∀ x : EuclideanSpace ℝ (Fin 1), ∀ r : ℝ,
      Metric.closedBall x r = e ⁻¹' Set.Icc (x 0 - r) (x 0 + r) := fun x r ↦ by
    ext y
    simp only [Metric.mem_closedBall, dist_eq_norm, Set.mem_preimage, Set.mem_Icc, e]
    have hnorm : ‖y - x‖ = |y 0 - x 0| := by
      rw [PiLp.norm_eq_of_L2]; simp [Real.norm_eq_abs, Real.sqrt_sq_eq_abs]
    rw [hnorm, abs_sub_le_iff]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
      fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
  have hP_ball : ∀ x : EuclideanSpace ℝ (Fin 1), ∀ r : ℝ,
      P (Metric.closedBall x r) =
        ENNReal.ofReal (2 * (min (1 / 2) (x 0 + r) - max 0 (x 0 - r))) := by
    intro x r
    rw [hP_eq_restrict, smul_apply, Measure.restrict_apply measurableSet_closedBall,
      hcb_eq, show S = e ⁻¹' Set.Icc (0 : ℝ) (1 / 2) from rfl, ← Set.preimage_inter,
      Set.inter_comm, Set.Icc_inter_Icc,
      he_mp.measure_preimage measurableSet_Icc.nullMeasurableSet, Real.volume_Icc, smul_eq_mul,
      ENNReal.ofReal_mul zero_le_two]
    norm_num
  have hwidth_ge_of : ∀ {x₀ r : ℝ}, 0 ≤ x₀ → x₀ ≤ 1 / 2 → 0 < r → r ≤ 1 →
      r / 2 ≤ min (1 / 2) (x₀ + r) - max 0 (x₀ - r) := fun {x₀ r} hx0 hx1 hr0 hr1 ↦ by
    rcases le_total (x₀ + r) (1 / 2) with hxr | hxr
    · rw [min_eq_right hxr]
      have : max 0 (x₀ - r) ≤ x₀ := max_le hx0 (by linarith)
      linarith
    · rw [min_eq_left hxr]
      rcases le_total r (1 / 2) with hr_half | hr_half
      · have : max 0 (x₀ - r) ≤ 1 / 2 - r := max_le (by linarith) (by linarith)
        linarith
      · have hzero : x₀ - r ≤ 0 := by linarith
        rw [max_eq_left hzero]
        linarith
  have hsupp : P.support = S := by
    refine Set.Subset.antisymm ?_ fun x hx ↦ ?_
    · refine Measure.support_subset_of_isClosed hS_closed ?_
      rw [mem_ae_iff, hP_eq_restrict, smul_apply,
        Measure.restrict_apply hS_meas.compl]; simp
    · rw [Measure.mem_support_iff_forall]
      intro U hU
      rcases Metric.mem_nhds_iff.mp hU with ⟨δ, hδ, hsub⟩
      set r := min (δ / 2) 1
      have hr0 : 0 < r := lt_min (half_pos hδ) zero_lt_one
      refine lt_of_lt_of_le ?_ (measure_mono ((Metric.closedBall_subset_ball
        ((min_le_left (δ / 2) 1).trans_lt (half_lt_self hδ))).trans hsub))
      rw [hP_ball]
      have hw := hwidth_ge_of hx.1 hx.2 hr0 (min_le_right _ _)
      exact ENNReal.ofReal_pos.mpr (by linarith)
  have hP_local : InLocalMassClass 2 2 P := by
    refine ⟨hP_prob, by norm_num, by norm_num, p, hp_meas, fun x ↦ ?_, rfl,
      fun x hx ↦ Set.indicator_of_notMem (by rwa [← hsupp]) _, fun x hx r hr ↦ ?_⟩
    · by_cases hx : x ∈ S <;> simp [p, hx]
    · have hxS : x ∈ S := by rwa [← hsupp]
      have hp2 : p x = 2 := Set.indicator_of_mem hxS _
      have hw_ge := hwidth_ge_of hxS.1 hxS.2 hr.1 hr.2
      have hw_le : min (1 / 2) (x 0 + r) - max 0 (x 0 - r) ≤ 2 * r := by
        linarith [min_le_right (1 / 2) (x 0 + r), le_max_right 0 (x 0 - r)]
      rw [hp2, pow_one, MeasureTheory.measureReal_def, hP_ball,
        ENNReal.toReal_ofReal (by linarith [hr.1])]
      exact ⟨by linarith, by linarith⟩
  have hT : transferFn P P γ = ENNReal.ofReal ((2 : ℝ) ^ (-γ)) := by
    rw [transferFn_eq_lintegral_withDensity_ofReal hp_meas rfl hp_meas rfl]
    have hint : (fun x ↦ ENNReal.ofReal (p x) * (ENNReal.ofReal (p x))⁻¹ ^ γ) =
        S.indicator (fun _ ↦ ENNReal.ofReal (2 * (2 : ℝ) ^ (-γ))) := by
      ext x
      by_cases hx : x ∈ S
      · rw [Set.indicator_of_mem hx]
        have hpx : p x = 2 := Set.indicator_of_mem hx _
        rw [hpx, ← ENNReal.ofReal_inv_of_pos (by norm_num),
          ENNReal.ofReal_rpow_of_pos (by positivity),
          ← ENNReal.ofReal_mul (by norm_num), Real.inv_rpow (by norm_num),
          ← Real.rpow_neg (by norm_num)]
      · have hpx : p x = 0 := Set.indicator_of_notMem hx _
        simp [hpx, hx]
    rw [hint, lintegral_indicator hS_meas, setLIntegral_const, hvol_S,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  exact ⟨hT, hP_local⟩

/-- Formal counterexample to `\label{lem.ratio.bound}` (ii) (`main.tex:683, 2152`), which claims
that `γ ↦ T(P, Q, γ) ^ γ` is nondecreasing. On `EuclideanSpace ℝ (Fin 1)` with
`P = Q = Uniform([0, 1/2])`, `P ∈ InLocalMassClass 2 2`, `T(P, P, 1) = 1/2`, and `T(P, P, 2) = 1/4`,
yet `(T(P, P, 2).toReal) ^ (2 : ℝ) = 1 / 16 < 1 / 2 = (T(P, P, 1).toReal) ^ (1 : ℝ)`. -/
theorem counterexample_transferFn_pow_gamma_not_mono :
    ∃ P : Measure (EuclideanSpace ℝ (Fin 1)),
      InLocalMassClass 2 2 P ∧
      transferFn P P 1 < ⊤ ∧ transferFn P P 2 < ⊤ ∧
      (transferFn P P 2).toReal ^ (2 : ℝ) < (transferFn P P 1).toReal ^ (1 : ℝ) := by
  let S : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 ∈ Set.Icc (0 : ℝ) (1 / 2)}
  let p : EuclideanSpace ℝ (Fin 1) → ℝ := S.indicator (fun _ ↦ 2)
  let P : Measure (EuclideanSpace ℝ (Fin 1)) := volume.withDensity (fun x ↦ ENNReal.ofReal (p x))
  obtain ⟨hT1, hP⟩ := transferFn_unifHalf_eq 1
  obtain ⟨hT2, _⟩ := transferFn_unifHalf_eq 2
  refine ⟨P, hP, ?_, ?_, ?_⟩
  · dsimp [P, p, S]; rw [hT1]; exact ENNReal.ofReal_lt_top
  · dsimp [P, p, S]; rw [hT2]; exact ENNReal.ofReal_lt_top
  · dsimp [P, p, S]
    rw [hT1, hT2, ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)]
    norm_num

/-! ### 2. Counterexample to `\label{lem.renyi.to.gamma}`: swapped `D_α(P, Q)` arguments -/

/-- Formal counterexample to `\label{lem.renyi.to.gamma}` (`main.tex:706`) with the arguments
`D_α(P, Q)` in place of `D_α(Q ‖ P)`: for `P = expMeasure 4`, `Q = expMeasure 1`, and `α = 2`,
both measures belong to `InLocalMassClass 4 (exp 4)` and `renyiDiv (ENNReal.ofReal 2) P Q < ⊤`,
yet `integrabilityIndex P P * ENNReal.ofReal ((2 - 1) / 2) = 1 / 2 > 1 / 4`
`= integrabilityIndex P Q`. -/
theorem counterexample_renyi_swapped_args :
    let P := expMeasure 4
    let Q := expMeasure 1
    HasLebesgueDensity 1 P ∧ HasLebesgueDensity 1 Q ∧
    InLocalMassClass 4 (Real.exp 4) P ∧ InLocalMassClass 4 (Real.exp 4) Q ∧
    renyiDiv (ENNReal.ofReal 2) P Q < ⊤ ∧
    integrabilityIndex P Q < integrabilityIndex P P * ENNReal.ofReal ((2 - 1) / 2) := by
  intro P Q
  have _hP_prob : IsProbabilityMeasure P := isProbabilityMeasure_expMeasure (by norm_num)
  have _hQ_prob : IsProbabilityMeasure Q := isProbabilityMeasure_expMeasure (by norm_num)
  have hP_dens : HasLebesgueDensity 1 P := hasLebesgueDensity_expMeasure (by norm_num)
  have hQ_dens : HasLebesgueDensity 1 Q := hasLebesgueDensity_expMeasure (by norm_num)
  have hpair := inLocalMassClass_expMeasure_pair_of_one_le_max
    (lamP := 4) (lamQ := 1) (by norm_num) (by norm_num) (by norm_num)
  rw [show max (4 : ℝ) 1 = 4 by norm_num] at hpair
  let fP : EuclideanSpace ℝ (Fin 1) → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (expDensity 4 x)
  let fQ : EuclideanSpace ℝ (Fin 1) → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (expDensity 1 x)
  let R : Set (EuclideanSpace ℝ (Fin 1)) := {x | 0 ≤ x 0}
  have hR_meas : MeasurableSet R := measurableSet_le measurable_const coord0Equiv.measurable
  have hfP_meas : Measurable fP :=
    ENNReal.measurable_ofReal.comp
      (Measurable.ite hR_meas
        (measurable_const.mul (coord0Equiv.measurable.const_mul (-4)).exp) measurable_const)
  have hfQ_meas : Measurable fQ :=
    ENNReal.measurable_ofReal.comp
      (Measurable.ite hR_meas
        (measurable_const.mul (coord0Equiv.measurable.const_mul (-1)).exp) measurable_const)
  have hPQ_ac : P ≪ Q := by
    have h1 : P ≪ volume := withDensity_absolutelyContinuous _ _
    have h2 : volume.restrict R ≪ Q := by
      have hQ_def : Q = volume.withDensity fQ := rfl
      have hres_eq : Q = (volume.restrict R).withDensity fQ := by
        rw [hQ_def, ← withDensity_indicator hR_meas]
        congr 1; ext x
        by_cases hx : x ∈ R
        · simp [Set.indicator_of_mem hx]
        · have hnx : ¬ 0 ≤ x 0 := hx
          simp [Set.indicator_of_notMem hx, fQ, expDensity_def, hnx]
      rw [hres_eq]
      refine withDensity_absolutelyContinuous' hfQ_meas.aemeasurable ?_
      filter_upwards [ae_restrict_mem hR_meas] with x hx
      have hx0 : 0 ≤ x 0 := hx
      simp [fQ, expDensity_def, hx0, Real.exp_pos]
    intro s hs
    have hvol_s : volume.restrict R s = 0 := h2 hs
    rw [Measure.restrict_apply₀ (NullMeasurableSet.of_null hvol_s)] at hvol_s
    have hs_sub : P s ≤ P (s ∩ R) + P Rᶜ := by
      calc P s ≤ P ((s ∩ R) ∪ Rᶜ) := measure_mono fun x hx ↦ by
            by_cases h : x ∈ R <;> simp [hx, h]
        _ ≤ P (s ∩ R) + P Rᶜ := measure_union_le _ _
    have hP_zero1 : P (s ∩ R) = 0 := h1 hvol_s
    have hP_zero2 : P Rᶜ = 0 := by
      have hP_def : P = volume.withDensity fP := rfl
      rw [hP_def, withDensity_apply _ hR_meas.compl]
      exact setLIntegral_eq_zero hR_meas.compl fun x hx ↦ by
        have hnx : ¬ 0 ≤ x 0 := hx
        simp [fP, expDensity_def, hnx]
    exact nonpos_iff_eq_zero.mp (hs_sub.trans (by rw [hP_zero1, hP_zero2, zero_add]))
  have hhell_lt : InformationTheory.hellingerIntegral 2 P Q < ⊤ := by
    rw [InformationTheory.hellingerIntegral_of_one_lt_of_ac (by norm_num) hPQ_ac]
    have hrn : P.rnDeriv Q =ᵐ[Q] fun x ↦ fP x / fQ x := by
      have hae1 : P.rnDeriv volume =ᵐ[volume] fP :=
        Measure.rnDeriv_withDensity volume hfP_meas
      have hae2 : Q.rnDeriv volume =ᵐ[volume] fQ :=
        Measure.rnDeriv_withDensity volume hfQ_meas
      have hdiv := Measure.rnDeriv_eq_div (ξ := volume) hP_dens.absolutelyContinuous
        hQ_dens.absolutelyContinuous
      filter_upwards [hdiv, hQ_dens.absolutelyContinuous hae1,
        hQ_dens.absolutelyContinuous hae2] with x hx h1 h2
      rw [hx, h1, h2]
    have hcongr : ∫⁻ x, P.rnDeriv Q x ^ (2 : ℝ) ∂Q =
        ∫⁻ x, (fP x / fQ x) ^ (2 : ℝ) ∂Q :=
      lintegral_congr_ae (hrn.mono fun x hx ↦ by dsimp only; rw [hx])
    have hg_meas : Measurable (fun x ↦ (fP x / fQ x) ^ (2 : ℝ)) :=
      (hfP_meas.div hfQ_meas).pow_const 2
    have hQ_def : Q = volume.withDensity fQ := rfl
    have hmul_eq :
        ∫⁻ a : EuclideanSpace ℝ (Fin 1), (fQ * fun x ↦ (fP x / fQ x) ^ (2 : ℝ)) a ∂volume =
          ∫⁻ t : ℝ, fQ (coord0Equiv.symm t) *
            (fP (coord0Equiv.symm t) / fQ (coord0Equiv.symm t)) ^ (2 : ℝ) ∂volume := by
      calc ∫⁻ a : EuclideanSpace ℝ (Fin 1), (fQ * fun x ↦ (fP x / fQ x) ^ (2 : ℝ)) a ∂volume
          = ∫⁻ a : EuclideanSpace ℝ (Fin 1),
              fQ (coord0Equiv.symm (a 0)) *
                (fP (coord0Equiv.symm (a 0)) / fQ (coord0Equiv.symm (a 0))) ^ (2 : ℝ) ∂volume :=
            lintegral_congr fun a ↦ by
              have ha : coord0Equiv.symm (a 0) = a := coord0Equiv.symm_apply_apply a
              simp only [Pi.mul_apply, ha]
        _ = _ := lintegral_coord0 (fun t : ℝ ↦ fQ (coord0Equiv.symm t) *
              (fP (coord0Equiv.symm t) / fQ (coord0Equiv.symm t)) ^ (2 : ℝ))
    rw [hcongr, hQ_def, lintegral_withDensity_eq_lintegral_mul volume hfQ_meas hg_meas, hmul_eq]
    have hind : (∫⁻ t : ℝ, fQ (coord0Equiv.symm t) *
          (fP (coord0Equiv.symm t) / fQ (coord0Equiv.symm t)) ^ (2 : ℝ) ∂volume) =
        ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (16 * Real.exp (-7 * t)) ∂volume := by
      have hm_eq : (∫⁻ t : ℝ, fQ (coord0Equiv.symm t) *
            (fP (coord0Equiv.symm t) / fQ (coord0Equiv.symm t)) ^ (2 : ℝ) ∂volume) =
          ∫⁻ t in Set.Ici (0 : ℝ), ENNReal.ofReal (16 * Real.exp (-7 * t)) ∂volume := by
        rw [← lintegral_indicator measurableSet_Ici]
        refine lintegral_congr fun t ↦ ?_
        have hcoord : (coord0Equiv.symm t) 0 = t := by
          change coord0Equiv (coord0Equiv.symm t) = t
          exact coord0Equiv.apply_symm_apply t
        by_cases ht : 0 ≤ t
        · rw [Set.indicator_of_mem (by simpa using ht)]
          have hfQ_pos : 0 < 1 * Real.exp (-1 * t) := by positivity
          have hfP_pos : 0 < 4 * Real.exp (-4 * t) := by positivity
          simp only [fQ, fP, expDensity_def, hcoord, ite_eq_left_iff.mpr fun h ↦ absurd ht h]
          rw [← ENNReal.ofReal_div_of_pos hfQ_pos,
            ENNReal.ofReal_rpow_of_pos (div_pos hfP_pos hfQ_pos),
            ← ENNReal.ofReal_mul hfQ_pos.le]
          congr 1
          rw [Real.rpow_two, div_pow, mul_pow, mul_pow, one_pow, one_mul, one_mul,
            ← Real.exp_nat_mul, ← Real.exp_nat_mul]
          push_cast
          rw [show Real.exp (-1 * t) * (4 ^ 2 * Real.exp (2 * (-4 * t)) /
              Real.exp (2 * (-1 * t))) =
              16 * (Real.exp (-1 * t) * Real.exp (-8 * t) / Real.exp (-2 * t)) by ring,
            ← Real.exp_add, ← Real.exp_sub]
          congr 2; ring
        · simp [fQ, expDensity_def, hcoord, ht]
      rw [hm_eq, Measure.restrict_congr_set Ioi_ae_eq_Ici.symm]
    rw [hind]
    have hint : IntegrableOn (fun t : ℝ ↦ 16 * Real.exp (-7 * t)) (Set.Ioi 0) :=
      IntegrableOn.congr_fun
        ((exp_neg_integrableOn_Ioi 0 (by norm_num : (0 : ℝ) < 7)).const_mul 16)
        (fun t _ ↦ by ring_nf) measurableSet_Ioi
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t _ ↦ by positivity)]
    exact ENNReal.ofReal_lt_top
  have hdiv_lt : renyiDiv (ENNReal.ofReal 2) P Q < ⊤ := by
    rw [InformationTheory.renyiDiv_ofReal (by norm_num) (by norm_num) P Q,
      show (((2 - 1 : ℝ)⁻¹ : ℝ) : EReal) = 1 by norm_num, one_mul,
      lt_top_iff_ne_top, EReal.toENNReal_ne_top_iff]
    exact (ENNReal.log_lt_top_iff.mpr hhell_lt).ne
  refine ⟨hP_dens, hQ_dens, hpair.1, hpair.2, hdiv_lt, ?_⟩
  rw [integrabilityIndex_expMeasure (by norm_num) (by norm_num),
    integrabilityIndex_expMeasure_self (by norm_num), one_mul]
  norm_num

/-! ### 3. Counterexample to `α_P ∧ α_Q` in `\label{ex.pareto}` / `\label{lem.pareto}` -/

/-- Formal counterexample to the printed joint Pareto regularity parameter
`θ = 2 * (1 + (min σP σQ)⁻¹) ^ (min αP αQ + 1)` in `\label{ex.pareto}` / `\label{lem.pareto}`
(`main.tex:622, 2106`): for `P = paretoMeasure 10 1` and `Q = paretoMeasure 1 1`,
`P ∉ InLocalMassClass 10 (2 * (1 + 1⁻¹) ^ (min (10 : ℝ) 1 + 1))`. -/
theorem counterexample_pareto_pair_min_alpha :
    let P := paretoMeasure 10 1
    let Q := paretoMeasure 1 1
    InLocalMassClass (max (10 / 1 : ℝ) (1 / 1))
        (2 * (1 + (min (1 : ℝ) 1)⁻¹) ^ (max (10 : ℝ) 1 + 1)) P ∧
    InLocalMassClass (max (10 / 1 : ℝ) (1 / 1))
        (2 * (1 + (min (1 : ℝ) 1)⁻¹) ^ (max (10 : ℝ) 1 + 1)) Q ∧
    ¬ InLocalMassClass (max (10 / 1 : ℝ) (1 / 1))
        (2 * (1 + (min (1 : ℝ) 1)⁻¹) ^ (min (10 : ℝ) 1 + 1)) P := by
  intro P Q
  have hpair := inLocalMassClass_paretoMeasure_pair (αP := 10) (αQ := 1) (σP := 1) (σQ := 1)
    (by norm_num) zero_lt_one zero_lt_one zero_lt_one
  refine ⟨hpair.1, hpair.2, ?_⟩
  intro hP
  have hae : (fun x ↦ ENNReal.ofReal (localDensity hP x)) =ᵐ[volume]
      fun x ↦ ENNReal.ofReal (paretoDensity 10 1 x) := by
    have h1 := Measure.rnDeriv_withDensity₀ volume
      (ENNReal.measurable_ofReal.comp (measurable_localDensity hP)).aemeasurable
    have hp_meas : Measurable (paretoDensity 10 1) :=
      Measurable.ite (measurableSet_le measurable_const coord0Equiv.measurable)
        (((measurable_const.add (coord0Equiv.measurable.div_const 1)).pow_const _).const_mul _)
        measurable_const
    have h2 := Measure.rnDeriv_withDensity₀ volume
      (ENNReal.measurable_ofReal.comp hp_meas).aemeasurable
    dsimp only [Function.comp_def] at h1 h2
    rw [← withDensity_localDensity hP] at h1
    rw [← paretoMeasure_def] at h2
    exact h1.symm.trans h2
  let S : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 ∈ Set.Ioo (1 : ℝ) (11 / 10)}
  have hS_vol : volume S = ENNReal.ofReal (1 / 10) := by
    change volume (coord0Equiv ⁻¹' Set.Ioo (1 : ℝ) (11 / 10)) = ENNReal.ofReal (1 / 10)
    rw [volume_preserving_coord0Equiv.measure_preimage measurableSet_Ioo.nullMeasurableSet,
      Real.volume_Ioo]
    norm_num
  have hex : ∃ x ∈ S,
      ENNReal.ofReal (localDensity hP x) = ENNReal.ofReal (paretoDensity 10 1 x) := by
    by_contra hno; push Not at hno
    exact absurd (measure_mono_null (fun x hx ↦ hno x hx) (ae_iff.mp hae))
      (by rw [hS_vol]; norm_num)
  rcases hex with ⟨x, hxS, hxe⟩
  have hx1 : 1 < x 0 := hxS.1
  have hx2 : x 0 < 11 / 10 := hxS.2
  have hx0_nonneg : 0 ≤ x 0 := zero_le_one.trans hx1.le
  have hx_supp : x ∈ P.support := by
    rw [Measure.mem_support_iff_forall]
    intro U hU
    rcases Metric.mem_nhds_iff.mp hU with ⟨δ, hδ, hsub⟩
    set r := min (δ / 2) (1 / 2 : ℝ)
    have hr0 : 0 < r := lt_min (half_pos hδ) (by norm_num)
    refine lt_of_lt_of_le ?_ (measure_mono ((Metric.closedBall_subset_ball
      ((min_le_left (δ / 2) (1 / 2 : ℝ)).trans_lt (half_lt_self hδ))).trans hsub))
    dsimp only [P]
    rw [paretoMeasure_def, withDensity_apply _ measurableSet_closedBall,
      closedBall_coord0_preimage x r]
    have hcomp := volume_preserving_coord0Equiv.setLIntegral_comp_preimage_emb
      coord0Equiv.measurableEmbedding
      (fun t ↦ ENNReal.ofReal (paretoDensity 10 1 (coord0Equiv.symm t)))
      (Set.Icc (x 0 - r) (x 0 + r))
    have hlow_pt : ∀ t ∈ Set.Icc (x 0) (x 0 + r),
        ENNReal.ofReal (10 * (1 + (x 0 + r)) ^ (-(11 : ℝ))) ≤
          ENNReal.ofReal (paretoDensity 10 1 (coord0Equiv.symm t)) := fun t ht ↦ by
      have ht0 : 0 ≤ t := by linarith [ht.1]
      have hcoord : (coord0Equiv.symm t) 0 = t := coord0Equiv.apply_symm_apply t
      rw [paretoDensity_def, hcoord, ite_eq_left_iff.mpr fun h ↦ absurd ht0 h]
      refine ENNReal.ofReal_le_ofReal ?_
      simp only [div_one]
      have hpow : (1 + (x 0 + r)) ^ (-(11 : ℝ)) ≤ (1 + t) ^ (-(11 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith [ht.2]) (by norm_num)
      rw [show -(10 + 1 : ℝ) = -(11 : ℝ) by norm_num]
      linarith
    have hpos_m : 0 < ENNReal.ofReal (10 * (1 + (x 0 + r)) ^ (-(11 : ℝ))) :=
      ENNReal.ofReal_pos.mpr (mul_pos (by norm_num) (Real.rpow_pos_of_pos (by linarith) _))
    have hlen : 0 < volume (Set.Icc (x 0) (x 0 + r)) := by
      rw [Real.volume_Icc]; exact ENNReal.ofReal_pos.mpr (by linarith)
    refine lt_of_lt_of_le (ENNReal.mul_pos hpos_m.ne' hlen.ne') ?_
    calc ENNReal.ofReal (10 * (1 + (x 0 + r)) ^ (-(11 : ℝ))) * volume (Set.Icc (x 0) (x 0 + r))
        = ∫⁻ _ in Set.Icc (x 0) (x 0 + r),
            ENNReal.ofReal (10 * (1 + (x 0 + r)) ^ (-(11 : ℝ))) ∂volume := by
          rw [setLIntegral_const, mul_comm]
      _ ≤ ∫⁻ t in Set.Icc (x 0) (x 0 + r),
            ENNReal.ofReal (paretoDensity 10 1 (coord0Equiv.symm t)) ∂volume :=
          setLIntegral_mono' measurableSet_Icc hlow_pt
      _ ≤ ∫⁻ t in Set.Icc (x 0 - r) (x 0 + r),
            ENNReal.ofReal (paretoDensity 10 1 (coord0Equiv.symm t)) ∂volume :=
          lintegral_mono_set (Set.Icc_subset_Icc (by linarith) le_rfl)
      _ = ∫⁻ y in coord0Equiv ⁻¹' Set.Icc (x 0 - r) (x 0 + r),
            ENNReal.ofReal (paretoDensity 10 1 (coord0Equiv.symm (coord0Equiv y))) ∂volume :=
          hcomp.symm
      _ = ∫⁻ y in coord0Equiv ⁻¹' Set.Icc (x 0 - r) (x 0 + r),
            ENNReal.ofReal (paretoDensity 10 1 y) ∂volume := by
          refine setLIntegral_congr_fun
            (measurableSet_Icc.preimage coord0Equiv.measurable) fun y _ ↦ ?_
          rw [coord0Equiv.symm_apply_apply]
  have hp_pos : 0 < paretoDensity 10 1 x := by
    rw [paretoDensity_def, ite_eq_left_iff.mpr fun h ↦ absurd hx0_nonneg h]
    positivity
  have hpx_eq : localDensity hP x = paretoDensity 10 1 x :=
    (ENNReal.ofReal_eq_ofReal_iff (localDensity_nonneg hP x) hp_pos.le).mp hxe
  have hhi := localMass_upper hP hx_supp (r := 1) ⟨zero_lt_one, le_rfl⟩
  rw [pow_one, mul_one, hpx_eq] at hhi
  have hθ_val : (2 * (1 + (min (1 : ℝ) 1)⁻¹) ^ (min (10 : ℝ) 1 + 1)) = 8 := by norm_num
  rw [hθ_val] at hhi
  have hball_eq : P.real (Metric.closedBall x 1) =
      (1 + (x 0 - 1)) ^ (-(10 : ℝ)) - (1 + (x 0 + 1)) ^ (-(10 : ℝ)) := by
    let p10 : ℝ → ℝ := fun t ↦ (10 / 1 : ℝ) * (1 + t / 1) ^ (-(10 + 1 : ℝ))
    have hp_cont : ContinuousOn p10 (Set.Icc (max 0 (x 0 - 1)) (x 0 + 1)) :=
      ContinuousOn.mul continuousOn_const (ContinuousOn.rpow_const (by fun_prop) fun t ht ↦
        Or.inl (by have : 0 ≤ t := (le_max_left 0 (x 0 - 1)).trans ht.1; linarith))
    rw [show P = volume.withDensity (fun y : EuclideanSpace ℝ (Fin 1) ↦
        ENNReal.ofReal (if 0 ≤ y 0 then p10 (y 0) else 0)) from rfl]
    rw [measureReal_closedBall_coord0_Ici (g := p10) (fun t _ ↦ by dsimp [p10]; positivity)
      x hx0_nonneg zero_lt_one hp_cont, max_eq_right (by linarith)]
    rw [integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith : x 0 - 1 ≤ x 0 + 1)]
    have hderiv : ∀ t ∈ Set.uIcc (x 0 - 1) (x 0 + 1),
        HasDerivAt (fun u ↦ -(1 + u) ^ (-(10 : ℝ))) (p10 t) t := fun t ht ↦ by
      rw [Set.uIcc_of_le (by linarith)] at ht
      have h1t : 0 < 1 + t := by linarith [ht.1]
      have hd1 : HasDerivAt (fun u ↦ 1 + u) 1 t := (hasDerivAt_id t).const_add 1
      refine ((hd1.rpow_const (p := -(10 : ℝ)) (Or.inl h1t.ne')).neg).congr_deriv ?_
      dsimp [p10]; rw [show -(10 : ℝ) - 1 = -(10 + 1 : ℝ) by ring]; simp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (hp_cont.mono (by rw [max_eq_right (by linarith)]) |>.intervalIntegrable_of_Icc
        (by linarith))]
    ring
  rw [hball_eq, paretoDensity_def, ite_eq_left_iff.mpr fun h ↦ absurd hx0_nonneg h] at hhi
  simp only [div_one] at hhi
  rw [show -(10 + 1 : ℝ) = -(11 : ℝ) by norm_num] at hhi
  have h_left_ge : (11 / 10 : ℝ) ^ (-(10 : ℝ)) ≤ (1 + (x 0 - 1)) ^ (-(10 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by norm_num)
  have h_sub_le : (1 + (x 0 + 1)) ^ (-(10 : ℝ)) ≤ (3 : ℝ) ^ (-(10 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos (by norm_num) (by linarith) (by norm_num)
  have h_right_le : 8 * (10 * (1 + x 0) ^ (-(11 : ℝ))) ≤ 8 * (10 * (2 : ℝ) ^ (-(11 : ℝ))) := by
    have hpow : (1 + x 0) ^ (-(11 : ℝ)) ≤ (2 : ℝ) ^ (-(11 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by norm_num) (by linarith) (by norm_num)
    nlinarith
  have h_num : 8 * (10 * (2 : ℝ) ^ (-(11 : ℝ))) <
      (11 / 10 : ℝ) ^ (-(10 : ℝ)) - (3 : ℝ) ^ (-(10 : ℝ)) := by
    rw [show (-(10 : ℝ)) = (-10 : ℤ) by norm_num, show (-(11 : ℝ)) = (-11 : ℤ) by norm_num,
      Real.rpow_intCast, Real.rpow_intCast, Real.rpow_intCast]
    norm_num
  have hcontr : (11 / 10 : ℝ) ^ (-(10 : ℝ)) - (3 : ℝ) ^ (-(10 : ℝ)) ≤
      8 * (10 * (2 : ℝ) ^ (-(11 : ℝ))) := by
    calc (11 / 10 : ℝ) ^ (-(10 : ℝ)) - (3 : ℝ) ^ (-(10 : ℝ))
        ≤ (1 + (x 0 - 1)) ^ (-(10 : ℝ)) - (1 + (x 0 + 1)) ^ (-(10 : ℝ)) :=
          sub_le_sub h_left_ge h_sub_le
      _ ≤ 8 * (10 * (1 + x 0) ^ (-(11 : ℝ))) := hhi
      _ ≤ 8 * (10 * (2 : ℝ) ^ (-(11 : ℝ))) := h_right_le
  exact not_lt_of_ge hcontr h_num

/-! ### 4. Counterexample to `\label{lem.bias.term}` (ii): missing Hölder factor `L` -/

/-- Formal counterexample to `\label{lem.bias.term}` (ii) (`main.tex:1151`), where the printed
right-hand side omits the Hölder constant `L`: on `EuclideanSpace ℝ (Fin 1)` with `β = 1`, `τ = 2`,
`P = Uniform([0, 1])` (`P ∈ InLocalMassClass 1 2`), large enough `n ≥ 3`,
`k ≡ 2 * ⌈constV 1 2 * log n⌉`, `L = 16 * constS 1 2 2 / constC1 + 1`, and
`f_star z = min (L / 2) ((L / 2) * |z 0 - x 0|)` (`f_star ∈ holderBall 1 L 1`), there exist
`X ∈ upperRadiusEventAll 1 n P 2` and `x ∈ varHighDensitySet (localDensity hP) n (constS 1 2 2) k`
violating the printed inequality without `L`:
`(localDensity hP x) ^ (1 / 1) * |nnEstimator k X (f_star ∘ X) x - f_star x| / (k x) ^ (1 / 1) >`
`(constS 1 2 2 / n) ^ (1 / 1)`. -/
theorem counterexample_bias_term_missing_L :
    ∃ (n : ℕ) (L : ℝ) (P : Measure (EuclideanSpace ℝ (Fin 1))) (hP : InLocalMassClass 1 2 P)
      (f_star : EuclideanSpace ℝ (Fin 1) → ℝ)
      (X : Fin n → EuclideanSpace ℝ (Fin 1)) (k : EuclideanSpace ℝ (Fin 1) → ℕ)
      (x : EuclideanSpace ℝ (Fin 1)),
      3 ≤ n ∧ 0 < L ∧
      f_star ∈ holderBall 1 L 1 ∧
      X ∈ upperRadiusEventAll 1 n P 2 ∧
      (∀ z, Nat.ceil (Real.log (n : ℝ)) ≤ k z ∧ k z ≤ n) ∧
      x ∈ varHighDensitySet (localDensity hP) n (constS 1 2 2) k ∧
      (constS 1 2 2 / (n : ℝ)) ^ ((1 : ℝ) / 1) <
        (localDensity hP x) ^ ((1 : ℝ) / 1) *
          |nnEstimator k X (fun i ↦ f_star (X i)) x - f_star x| / (k x : ℝ) ^ ((1 : ℝ) / 1) := by
  let S : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 ∈ Set.Icc (0 : ℝ) 1}
  let p : EuclideanSpace ℝ (Fin 1) → ℝ := S.indicator (fun _ ↦ 1)
  let P : Measure (EuclideanSpace ℝ (Fin 1)) := volume.withDensity (fun x ↦ ENNReal.ofReal (p x))
  let e : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ x 0
  have he_mp : MeasurePreserving e volume volume :=
    (MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ).comp (PiLp.volume_preserving_ofLp (Fin 1))
  have hS_closed : IsClosed S :=
    isClosed_Icc.preimage (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0)
  have hS_meas : MeasurableSet S := hS_closed.measurableSet
  have hp_meas : Measurable p := measurable_const.indicator hS_meas
  have hP_eq_restrict : P = volume.restrict S := by
    dsimp [P, p]
    have hfn : (fun x ↦ ENNReal.ofReal (S.indicator (fun _ ↦ (1 : ℝ)) x)) = S.indicator 1 := by
      ext x; by_cases hx : x ∈ S <;> simp [hx]
    rw [hfn, withDensity_indicator_one hS_meas]
  have hvol_S : volume S = 1 := by
    rw [show S = e ⁻¹' Set.Icc (0 : ℝ) 1 from rfl,
      he_mp.measure_preimage measurableSet_Icc.nullMeasurableSet]; simp
  have hP_prob : IsProbabilityMeasure P :=
    ⟨by rw [hP_eq_restrict, Measure.restrict_apply_univ, hvol_S]⟩
  have hcb_eq : ∀ x : EuclideanSpace ℝ (Fin 1), ∀ r : ℝ,
      Metric.closedBall x r = e ⁻¹' Set.Icc (x 0 - r) (x 0 + r) := fun x r ↦ by
    ext y
    simp only [Metric.mem_closedBall, dist_eq_norm, Set.mem_preimage, Set.mem_Icc, e]
    have hnorm : ‖y - x‖ = |y 0 - x 0| := by
      rw [PiLp.norm_eq_of_L2]; simp [Real.norm_eq_abs, Real.sqrt_sq_eq_abs]
    rw [hnorm, abs_sub_le_iff]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
      fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
  have hP_ball : ∀ x : EuclideanSpace ℝ (Fin 1), ∀ r : ℝ,
      P (Metric.closedBall x r) = ENNReal.ofReal (min 1 (x 0 + r) - max 0 (x 0 - r)) := by
    intro x r
    rw [hP_eq_restrict, Measure.restrict_apply measurableSet_closedBall, hcb_eq,
      show S = e ⁻¹' Set.Icc (0 : ℝ) 1 from rfl, ← Set.preimage_inter, Set.inter_comm,
      Set.Icc_inter_Icc, he_mp.measure_preimage measurableSet_Icc.nullMeasurableSet,
      Real.volume_Icc]
  have hwidth_ge_of : ∀ {x₀ r : ℝ}, 0 ≤ x₀ → x₀ ≤ 1 → 0 < r → r ≤ 1 →
      r ≤ min 1 (x₀ + r) - max 0 (x₀ - r) := fun {x₀ r} hx0 hx1 _ hr1 ↦ by
    rcases le_total (x₀ + r) 1 with hxr | hxr
    · rw [min_eq_right hxr]; linarith [max_le hx0 (by linarith : x₀ - r ≤ x₀)]
    · rw [min_eq_left hxr]
      linarith [max_le (by linarith : (0 : ℝ) ≤ 1 - r) (by linarith : x₀ - r ≤ 1 - r)]
  have hsupp : P.support = S := by
    refine Set.Subset.antisymm ?_ fun x hx ↦ ?_
    · refine Measure.support_subset_of_isClosed hS_closed ?_
      rw [mem_ae_iff, hP_eq_restrict, Measure.restrict_apply hS_meas.compl]; simp
    · rw [Measure.mem_support_iff_forall]; intro U hU
      rcases Metric.mem_nhds_iff.mp hU with ⟨δ, hδ, hsub⟩
      set r := min (δ / 2) 1
      refine lt_of_lt_of_le ?_ (measure_mono ((Metric.closedBall_subset_ball
        ((min_le_left (δ / 2) 1).trans_lt (half_lt_self hδ))).trans hsub))
      rw [hP_ball]
      exact ENNReal.ofReal_pos.mpr (lt_of_lt_of_le (lt_min (half_pos hδ) zero_lt_one)
        (hwidth_ge_of hx.1 hx.2 (lt_min (half_pos hδ) zero_lt_one) (min_le_right _ _)))
  have hP : InLocalMassClass 1 2 P := by
    refine ⟨hP_prob, zero_lt_one, by norm_num, p, hp_meas, fun x ↦ ?_, rfl,
      fun x hx ↦ Set.indicator_of_notMem (by rwa [← hsupp]) _, fun x hx r hr ↦ ?_⟩
    · by_cases hx : x ∈ S <;> simp [p, hx]
    · have hxS : x ∈ S := by rwa [← hsupp]
      have hp1 : p x = 1 := Set.indicator_of_mem hxS _
      rw [hp1, pow_one, mul_one, mul_one, MeasureTheory.measureReal_def,
        hP_ball, ENNReal.toReal_ofReal']
      have hw_ge := hwidth_ge_of hxS.1 hxS.2 hr.1 hr.2
      have hw_le : min 1 (x 0 + r) - max 0 (x 0 - r) ≤ 2 * r := by
        linarith [min_le_right 1 (x 0 + r), le_max_right 0 (x 0 - r)]
      rw [max_eq_left (hr.1.le.trans hw_ge)]
      exact ⟨by linarith [hr.1], hw_le⟩
  obtain ⟨n, hn_min, hn_log⟩ :=
    exists_nat_threshold_log_le 1 (4 * constS 1 2 2 * constV 1 2)
  have hn3 : 3 ≤ n := (le_max_left 3 (2 * 1)).trans hn_min
  have hn_pos : (0 : ℝ) < n := by positivity
  have hlog_ge : 1 ≤ Real.log (n : ℝ) := one_le_real_log_of_three_le hn3
  have hV_ge : 1 ≤ constV 1 2 := one_le_constV 1 (by norm_num)
  let j₀ : ℕ := Nat.ceil (constV 1 2 * Real.log (n : ℝ))
  let k : EuclideanSpace ℝ (Fin 1) → ℕ := fun _ ↦ 2 * j₀
  have hj₀_ge : 1 ≤ j₀ := Nat.one_le_ceil_iff.mpr (by positivity)
  have hj₀_pos : (0 : ℝ) < j₀ := Nat.cast_pos.mpr hj₀_ge
  have hj₀_le : (j₀ : ℝ) ≤ 2 * constV 1 2 * Real.log (n : ℝ) := by
    have := nat_ceil_le_two_mul (one_le_mul_of_one_le_of_one_le hV_ge hlog_ge)
    linarith
  have hS_ge : 1 ≤ constS 1 2 2 :=
    (one_le_constS_and_constThresh 1 (θ := 2) (β := 1) (τ := 2) (κ := 1)
      (by norm_num) (by norm_num)).1
  have hS_pos : 0 < constS 1 2 2 := constS_pos 1 (by norm_num) (by norm_num)
  have hSk_le : constS 1 2 2 * (2 * j₀ : ℝ) ≤ (n : ℝ) := by
    calc constS 1 2 2 * (2 * j₀ : ℝ)
        ≤ constS 1 2 2 * (4 * constV 1 2 * Real.log (n : ℝ)) := by nlinarith [hS_pos]
      _ = 4 * constS 1 2 2 * constV 1 2 * Real.log (n : ℝ) := by ring
      _ ≤ (n : ℝ) := hn_log n le_rfl
  have hk_le_n : 2 * j₀ ≤ n := by
    have : (2 * j₀ : ℝ) ≤ (n : ℝ) :=
      (le_mul_of_one_le_left (by positivity) hS_ge).trans hSk_le
    exact_mod_cast this
  have hlog_ceil_le : Nat.ceil (Real.log (n : ℝ)) ≤ 2 * j₀ :=
    (Nat.ceil_mono (le_mul_of_one_le_left (by linarith) hV_ge)).trans (by omega)
  let μ_pi : Measure (Fin n → EuclideanSpace ℝ (Fin 1)) := Measure.pi fun _ ↦ P
  let E_good := upperRadiusEventAll 1 n P 2 ∩ lowerRadiusEventAll 1 n P 2
  have hprob_U : μ_pi.real (upperRadiusEventAll 1 n P 2)ᶜ ≤ (n : ℝ) ^ (1 - (2 : ℝ)) :=
    measureReal_compl_upperRadiusEventAll_le (by decide) P hP.absolutelyContinuous hn_min
      (by norm_num)
  have hprob_L : μ_pi.real (lowerRadiusEventAll 1 n P 2)ᶜ ≤ (n : ℝ) ^ (1 - (2 : ℝ)) :=
    measureReal_compl_lowerRadiusEventAll_le (by decide) P hP.absolutelyContinuous hn_min
      (by norm_num)
  have hn_inv : (n : ℝ) ^ (1 - (2 : ℝ)) ≤ 1 / 3 := by
    rw [show (1 - (2 : ℝ)) = (-1 : ℝ) by norm_num, Real.rpow_neg_one, ← one_div]
    have h3 : (3 : ℝ) ≤ n := by exact_mod_cast hn3
    exact one_div_le_one_div_of_le (by norm_num) h3
  have hcompl_lt : μ_pi.real E_goodᶜ < 1 := by
    calc μ_pi.real E_goodᶜ
        = μ_pi.real ((upperRadiusEventAll 1 n P 2)ᶜ ∪ (lowerRadiusEventAll 1 n P 2)ᶜ) := by
          rw [Set.compl_inter]
      _ ≤ μ_pi.real (upperRadiusEventAll 1 n P 2)ᶜ +
            μ_pi.real (lowerRadiusEventAll 1 n P 2)ᶜ := measureReal_union_le _ _
      _ ≤ 1 / 3 + 1 / 3 := add_le_add (hprob_U.trans hn_inv) (hprob_L.trans hn_inv)
      _ < 1 := by norm_num
  have hE_ne : E_good.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Set.compl_empty, probReal_univ] at hcompl_lt
    linarith
  obtain ⟨X, hXU, hXL⟩ := hE_ne
  have hae : (fun x ↦ ENNReal.ofReal (localDensity hP x)) =ᵐ[volume]
      fun x ↦ ENNReal.ofReal (p x) := by
    have h1 := Measure.rnDeriv_withDensity₀ volume
      (ENNReal.measurable_ofReal.comp (measurable_localDensity hP)).aemeasurable
    have h2 := Measure.rnDeriv_withDensity₀ volume
      (ENNReal.measurable_ofReal.comp hp_meas).aemeasurable
    dsimp only [Function.comp_def] at h1 h2
    rw [← withDensity_localDensity hP] at h1
    exact h1.symm.trans h2
  let S_ioo : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 ∈ Set.Ioo (0 : ℝ) 1}
  have hS_ioo_vol : volume S_ioo = 1 := by
    change volume (e ⁻¹' Set.Ioo (0 : ℝ) 1) = 1
    rw [he_mp.measure_preimage measurableSet_Ioo.nullMeasurableSet, Real.volume_Ioo]; norm_num
  have hex : ∃ x ∈ S_ioo, ENNReal.ofReal (localDensity hP x) = ENNReal.ofReal (p x) := by
    by_contra hno; push Not at hno
    exact absurd (measure_mono_null (fun x hx ↦ hno x hx) (ae_iff.mp hae))
      (by rw [hS_ioo_vol]; norm_num)
  rcases hex with ⟨x, hxS, hxe⟩
  have hx_mem_S : x ∈ S := ⟨hxS.1.le, hxS.2.le⟩
  have hpx_p : p x = 1 := Set.indicator_of_mem hx_mem_S _
  have hpx_eq : localDensity hP x = 1 := by
    rw [hpx_p] at hxe
    exact (ENNReal.ofReal_eq_ofReal_iff (localDensity_nonneg hP x) zero_le_one).mp hxe
  have hL_pos : 0 < 16 * constS 1 2 2 / constC1 + 1 := by
    have hc1 := constC1_pos_lt_one.1; positivity
  let L : ℝ := 16 * constS 1 2 2 / constC1 + 1
  let f_star : EuclideanSpace ℝ (Fin 1) → ℝ := fun z ↦ min (L / 2) ((L / 2) * |z 0 - x 0|)
  have hf_mem : f_star ∈ holderBall 1 L 1 := by
    refine ⟨L / 2, L / 2, by positivity, by positivity, by linarith, fun z ↦ ?_, fun z₁ z₂ ↦ ?_⟩
    · rw [abs_of_nonneg (le_min (by positivity) (by positivity))]
      exact min_le_left _ _
    · have hmin : |f_star z₁ - f_star z₂| ≤ (L / 2) * |(|z₁ 0 - x 0| - |z₂ 0 - x 0|)| := by
        have hraw : |f_star z₁ - f_star z₂| ≤
            abs ((L / 2) * |z₁ 0 - x 0| - (L / 2) * |z₂ 0 - x 0|) := by
          dsimp [f_star]
          have hstep : ∀ a b : ℝ, min (L / 2) a - min (L / 2) b ≤ |a - b| := fun a b ↦ by
            rcases min_cases (L / 2) b with ⟨hmin, _⟩ | ⟨hmin, _⟩
            · linarith [min_le_left (L / 2) a, abs_nonneg (a - b)]
            · linarith [min_le_right (L / 2) a, le_abs_self (a - b)]
          exact abs_sub_le_iff.mpr ⟨hstep _ _, by
            rw [abs_sub_comm ((L / 2) * |z₁ 0 - x 0|) ((L / 2) * |z₂ 0 - x 0|)]
            exact hstep _ _⟩
        refine hraw.trans_eq ?_
        rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity : 0 ≤ L / 2)]
      have hcoord : |(|z₁ 0 - x 0| - |z₂ 0 - x 0|)| ≤ dist z₁ z₂ := by
        have h1 : |(|z₁ 0 - x 0| - |z₂ 0 - x 0|)| ≤ |(z₁ 0 - x 0) - (z₂ 0 - x 0)| :=
          abs_abs_sub_abs_le_abs_sub _ _
        have h2 : |(z₁ 0 - x 0) - (z₂ 0 - x 0)| = dist z₁ z₂ := by
          rw [show (z₁ 0 - x 0) - (z₂ 0 - x 0) = z₁ 0 - z₂ 0 by ring, dist_eq_norm,
            PiLp.norm_eq_of_L2]
          simp [Real.norm_eq_abs, Real.sqrt_sq_eq_abs]
        linarith
      rw [Real.rpow_one]
      exact hmin.trans (mul_le_mul_of_nonneg_left hcoord (by positivity))
  have hx_C2 : x ∈ highDensityLevel (localDensity hP) n (constC2 2) j₀ := by
    rw [mem_highDensityLevel_iff, hpx_eq]
    have hC2_le : constC2 2 ≤ constS 1 2 2 := by
      rw [constC2_def, constS_def, constB_def]
      linarith [constC1_pos_lt_one.2]
    calc constC2 2 * (j₀ : ℝ) / (n : ℝ)
        ≤ constS 1 2 2 * (2 * j₀ : ℝ) / (n : ℝ) := by
          refine div_le_div_of_nonneg_right ?_ hn_pos.le
          exact mul_le_mul hC2_le (by linarith) (Nat.cast_nonneg _) hS_pos.le
      _ ≤ 1 := (div_le_one hn_pos).mpr hSk_le
  have hXL_j₀ : X ∈ lowerRadiusEvent 1 n j₀ P :=
    (mem_lowerRadiusEventAll_iff.mp hXL) j₀ (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
  obtain ⟨hdens_lo, _⟩ := lem_lower_bound_neighbours_density (by decide) hP hj₀_ge
    (by omega) hXL_j₀ hx_C2
  rw [hpx_eq, one_mul] at hdens_lo
  have hnn_j₀ : constC1 * (j₀ : ℝ) / (2 * (n : ℝ)) ≤ nnDist X x j₀ := by
    simpa [pow_one] using hdens_lo
  have hsub_ge : constC1 * (j₀ : ℝ) / (2 * (n : ℝ)) ≤ 1 := by
    have hc1 := constC1_pos_lt_one.2
    have hj_n : (j₀ : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : j₀ ≤ n)
    rw [div_le_one (by positivity)]
    nlinarith [constC1_pos_lt_one.1]
  have hterm_ge : ∀ i : Fin n, j₀ - 1 ≤ (i : ℕ) → (i : ℕ) < 2 * j₀ →
      (L / 2) * (constC1 * (j₀ : ℝ) / (2 * (n : ℝ))) ≤ f_star (X (nnOrder X x i)) :=
    fun i hi_lo hi_hi ↦ by
      have hdist_ge : constC1 * (j₀ : ℝ) / (2 * (n : ℝ)) ≤
          dist x (X (nnOrder X x i)) := by
        have h1 : nnDist X x j₀ ≤ nnDist X x ((i : ℕ) + 1) :=
          nnDist_mono X x (by omega) i.isLt
        have h2 : nnDist X x ((i : ℕ) + 1) = dist x (X (nnOrder X x i)) :=
          (dist_nnOrder_eq_nnDist X x i).symm
        linarith
      have habs_ge : constC1 * (j₀ : ℝ) / (2 * (n : ℝ)) ≤
          |X (nnOrder X x i) 0 - x 0| := by
        have hdist_eq : dist x (X (nnOrder X x i)) = |X (nnOrder X x i) 0 - x 0| := by
          rw [dist_eq_norm, PiLp.norm_eq_of_L2]
          simp [Real.norm_eq_abs, Real.sqrt_sq_eq_abs, abs_sub_comm]
        linarith
      dsimp [f_star]
      refine le_min ?_ (mul_le_mul_of_nonneg_left habs_ge (by positivity))
      exact mul_le_of_le_one_right (by positivity) hsub_ge
  let F : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ j₀ - 1 ≤ (i : ℕ) ∧ (i : ℕ) < 2 * j₀
  have hF_card : j₀ ≤ F.card := by
    let f : ℕ → Fin n := fun m ↦ ⟨min m (n - 1), by omega⟩
    have hinj : ∀ a ∈ Finset.Ico (j₀ - 1) (2 * j₀ - 1), ∀ b ∈ Finset.Ico (j₀ - 1) (2 * j₀ - 1),
        f a = f b → a = b := fun a ha b hb h ↦ by
      rw [Finset.mem_Ico] at ha hb
      have hval := congrArg Fin.val h
      dsimp [f] at hval
      rw [min_eq_left (by omega), min_eq_left (by omega)] at hval
      exact hval
    have hsub : Finset.image f (Finset.Ico (j₀ - 1) (2 * j₀ - 1)) ⊆ F := by
      intro i hi
      rcases Finset.mem_image.mp hi with ⟨m, hm, rfl⟩
      rw [Finset.mem_Ico] at hm
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, by dsimp [f]; omega, by dsimp [f]; omega⟩
    have hcard_ico : (Finset.Ico (j₀ - 1) (2 * j₀ - 1)).card = j₀ := by
      rw [Nat.card_Ico]; omega
    calc j₀ = (Finset.Ico (j₀ - 1) (2 * j₀ - 1)).card := hcard_ico.symm
      _ = (Finset.image f (Finset.Ico (j₀ - 1) (2 * j₀ - 1))).card :=
          (Finset.card_image_of_injOn (fun a ha b hb h ↦ hinj a ha b hb h)).symm
      _ ≤ F.card := Finset.card_le_card hsub
  have hest_ge : L * constC1 * (j₀ : ℝ) / (8 * (n : ℝ)) ≤
      nnEstimator k X (fun i ↦ f_star (X i)) x := by
    rw [nnEstimator_apply]
    have hsubF : F ⊆ Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < k x := by
      intro i hi
      rw [Finset.mem_filter] at hi ⊢
      exact ⟨hi.1, hi.2.2⟩
    have hsum_ge : (F.card : ℝ) * ((L / 2) * (constC1 * (j₀ : ℝ) / (2 * (n : ℝ)))) ≤
        ∑ i ∈ Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < k x,
          f_star (X (nnOrder X x i)) := by
      calc (F.card : ℝ) * ((L / 2) * (constC1 * (j₀ : ℝ) / (2 * (n : ℝ))))
          = ∑ _ ∈ F, ((L / 2) * (constC1 * (j₀ : ℝ) / (2 * (n : ℝ)))) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ i ∈ F, f_star (X (nnOrder X x i)) :=
            Finset.sum_le_sum fun i hi ↦ hterm_ge i
              (Finset.mem_filter.mp hi).2.1 (Finset.mem_filter.mp hi).2.2
        _ ≤ ∑ i ∈ Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < k x,
              f_star (X (nnOrder X x i)) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsubF fun i _ _ ↦ by
              dsimp [f_star]; exact le_min (by positivity) (by positivity)
    have hj_ge' : (j₀ : ℝ) * ((L / 2) * (constC1 * (j₀ : ℝ) / (2 * (n : ℝ)))) ≤
        (F.card : ℝ) * ((L / 2) * (constC1 * (j₀ : ℝ) / (2 * (n : ℝ)))) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hF_card)
        (mul_nonneg (div_nonneg hL_pos.le zero_le_two)
          (div_nonneg (mul_nonneg constC1_pos_lt_one.1.le hj₀_pos.le)
            (mul_nonneg (by norm_num) hn_pos.le)))
    calc L * constC1 * (j₀ : ℝ) / (8 * (n : ℝ))
        = (2 * (j₀ : ℝ))⁻¹ * ((j₀ : ℝ) * ((L / 2) * (constC1 * (j₀ : ℝ) / (2 * (n : ℝ))))) := by
          field_simp [hj₀_pos.ne', hn_pos.ne']; ring
      _ ≤ (k x : ℝ)⁻¹ * ∑ i ∈ Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < k x,
            f_star (X (nnOrder X x i)) := by
          rw [show (k x : ℝ) = 2 * (j₀ : ℝ) by dsimp [k]; push_cast; ring]
          exact mul_le_mul_of_nonneg_left (hj_ge'.trans hsum_ge)
            (inv_nonneg.mpr (mul_nonneg zero_le_two hj₀_pos.le))
  have hfx0 : f_star x = 0 := by
    simp only [f_star, sub_self, abs_zero, mul_zero]
    exact min_eq_right (by positivity)
  have hLHS_ge : L * constC1 / (16 * (n : ℝ)) ≤
      (localDensity hP x) ^ ((1 : ℝ) / 1) *
        |nnEstimator k X (fun i ↦ f_star (X i)) x - f_star x| / (k x : ℝ) ^ ((1 : ℝ) / 1) := by
    have hest_nn : 0 ≤ nnEstimator k X (fun i ↦ f_star (X i)) x :=
      le_trans (div_nonneg (mul_nonneg (mul_nonneg hL_pos.le constC1_pos_lt_one.1.le) hj₀_pos.le)
        (mul_nonneg (by norm_num) hn_pos.le)) hest_ge
    rw [show ((1 : ℝ) / 1) = 1 by norm_num, Real.rpow_one, Real.rpow_one, hpx_eq, one_mul,
      hfx0, sub_zero, abs_of_nonneg hest_nn,
      show (k x : ℝ) = 2 * (j₀ : ℝ) by dsimp [k]; push_cast; ring]
    calc L * constC1 / (16 * (n : ℝ))
        = (L * constC1 * (j₀ : ℝ) / (8 * (n : ℝ))) / (2 * (j₀ : ℝ)) := by
          field_simp [hj₀_pos.ne', hn_pos.ne']; ring
      _ ≤ nnEstimator k X (fun i ↦ f_star (X i)) x / (2 * (j₀ : ℝ)) :=
          div_le_div_of_nonneg_right hest_ge (mul_nonneg zero_le_two hj₀_pos.le)
  have hRHS_lt : (constS 1 2 2 / (n : ℝ)) ^ ((1 : ℝ) / 1) < L * constC1 / (16 * (n : ℝ)) := by
    rw [show ((1 : ℝ) / 1) = 1 by norm_num, Real.rpow_one]
    have hc1 := constC1_pos_lt_one.1
    have hL_mul : 16 * constS 1 2 2 < L * constC1 := by
      dsimp [L]; field_simp [hc1.ne']; linarith
    calc constS 1 2 2 / (n : ℝ) = (16 * constS 1 2 2) / (16 * (n : ℝ)) := by ring
      _ < (L * constC1) / (16 * (n : ℝ)) := div_lt_div_of_pos_right hL_mul (by positivity)
  refine ⟨n, L, P, hP, f_star, X, k, x, hn3, hL_pos, hf_mem, hXU, ?_, ?_, hRHS_lt.trans_le hLHS_ge⟩
  · intro _; exact ⟨hlog_ceil_le, hk_le_n⟩
  · rw [mem_varHighDensitySet_iff, hpx_eq]
    exact (div_le_one hn_pos).mpr (by simpa [k] using hSk_le)

/-! ### 5. Counterexample to `\label{prop.variance.bound.general.case}`: sub-Gaussian tail fails -/

/-- Formal counterexample to `\label{prop.variance.bound.general.case}` (`main.tex:1176`), which
claims a sub-Gaussian tail `K_d * n ^ (2 * d + 1) * exp (-H * η ^ 2)` for `k`-NN estimators under
sub-exponential noise. For `d = 1`, `n = 2`, `k ≡ 1`, `P_X = expMeasure 1`,
`P_ε = TauCeti.Probability.laplaceMeasure 0 1` (`IsSubExpNoise 2 2 P_ε`), `f_star = 0`, and
every `H > 0`, there exists `η > 0` violating the printed sub-Gaussian upper bound. -/
theorem counterexample_variance_subgaussian_tail :
    let P_X : Measure (EuclideanSpace ℝ (Fin 1)) := expMeasure 1
    let P_ε : Measure ℝ := TauCeti.Probability.laplaceMeasure 0 1
    let k : EuclideanSpace ℝ (Fin 1) → ℕ := fun _ ↦ 1
    let f_star : EuclideanSpace ℝ (Fin 1) → ℝ := 0
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (X : Fin 2 → Ω → EuclideanSpace ℝ (Fin 1))
      (ε Y : Fin 2 → Ω → ℝ) (μ : Measure Ω),
      @IsRegressionSample Ω mΩ 1 2 P_X P_ε f_star X ε Y μ ∧
      IsSubExpNoise 2 2 P_ε ∧
      f_star ∈ holderBall 1 1 1 ∧
      (∀ z, 1 ≤ k z ∧ k z ≤ 2) ∧
      ∀ H : ℝ, 0 < H → ∃ η : ℝ, 0 < η ∧
        2 * ((25 : ℝ) / (1 : ℝ)) ^ (1 : ℕ) * (2 : ℝ) ^ (2 * 1 + 1) * Real.exp (-H * η ^ 2) <
          μ.real {ω | ∃ x : EuclideanSpace ℝ (Fin 1),
            η ≤ √(k x : ℝ) * |nnRegEstimator k X Y ω x - nnCondMean k X f_star ω x|} := by
  intro P_X P_ε k f_star
  have hPX_prob : IsProbabilityMeasure P_X := isProbabilityMeasure_expMeasure zero_lt_one
  have hPε_prob : IsProbabilityMeasure P_ε :=
    TauCeti.Probability.isProbabilityMeasure_laplaceMeasure zero_lt_one 0
  have hsubexp : IsSubExpNoise 2 2 P_ε := by
    refine ⟨hPε_prob, by norm_num, by norm_num,
      TauCeti.Probability.integral_id_laplaceMeasure zero_lt_one 0, fun t ht ↦ ?_⟩
    have htab : |t| < (1 : ℝ)⁻¹ := by
      have h1 : (2 : ℝ)⁻¹ < (1 : ℝ)⁻¹ := by norm_num
      exact ht.trans_lt h1
    have hIoo : t ∈ Set.Ioo (-(1 : ℝ)⁻¹) (1 : ℝ)⁻¹ := abs_lt.mp htab
    refine ⟨(TauCeti.Probability.integrable_exp_mul_laplaceMeasure_iff zero_lt_one 0 t).mpr
      hIoo, ?_⟩
    rw [show P_ε = TauCeti.Probability.laplaceMeasure 0 1 from rfl,
      TauCeti.Probability.mgf_id_laplaceMeasure 0 hIoo, zero_mul, Real.exp_zero, one_pow, one_mul]
    set u : ℝ := t ^ 2
    have hu_nn : 0 ≤ u := sq_nonneg t
    have hu_le : u ≤ 1 / 4 := by
      have hsq : |t| ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
        nlinarith [abs_nonneg t, show |t| ≤ 1 / 2 by simpa using ht]
      rw [sq_abs] at hsq
      linarith
    have hden_pos : 0 < 1 - u := by linarith
    rw [div_le_iff₀ hden_pos, show (2 : ℝ) ^ 2 * t ^ 2 / 2 = 2 * u by dsimp [u]; ring]
    have hpoly : 1 ≤ (1 + 2 * u) * (1 - u) := by
      have : (1 + 2 * u) * (1 - u) - 1 = u * (1 - 2 * u) := by ring
      nlinarith
    have hexp : 1 + 2 * u ≤ Real.exp (2 * u) := by
      linarith [Real.add_one_le_exp (2 * u)]
    exact hpoly.trans (mul_le_mul_of_nonneg_right hexp hden_pos.le)
  let Ω := Fin 2 → EuclideanSpace ℝ (Fin 1) × ℝ
  let mΩ : MeasurableSpace Ω := inferInstance
  let μ : Measure Ω := Measure.pi fun _ : Fin 2 ↦ P_X.prod P_ε
  let X : Fin 2 → Ω → EuclideanSpace ℝ (Fin 1) := fun i ω ↦ (ω i).1
  let ε : Fin 2 → Ω → ℝ := fun i ω ↦ (ω i).2
  let Y : Fin 2 → Ω → ℝ := fun i ω ↦ f_star (X i ω) + ε i ω
  have hdata : IsRegressionData 1 P_X P_ε f_star X ε μ :=
    isRegressionData_pi P_X P_ε f_star measurable_zero
  have hreg : IsRegressionSample 1 2 P_X P_ε f_star X ε Y μ := ⟨hdata, fun _ _ ↦ rfl⟩
  refine ⟨Ω, mΩ, X, ε, Y, μ, hreg, hsubexp, zero_mem_holderBall zero_le_one,
    fun _ ↦ ⟨le_rfl, by norm_num⟩, fun H hH ↦ ?_⟩
  let η : ℝ := max (2 / H) 10
  have hη_ge_10 : 10 ≤ η := le_max_right _ _
  have hη_ge_2H : 2 / H ≤ η := le_max_left _ _
  have hη_pos : 0 < η := by linarith
  refine ⟨η, hη_pos, ?_⟩
  have hrank0 : ∀ x : Fin 2 → EuclideanSpace ℝ (Fin 1), nnRank x (x 0) 0 = 0 := fun x ↦ by
    rw [nnRank_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro j _ hlt
    rw [nnKeyLt_def, dist_self] at hlt
    rcases hlt with h1 | ⟨_, h2⟩
    · exact h1.not_ge dist_nonneg
    · exact (Fin.not_lt_zero j) h2
  have hord0 : ∀ x : Fin 2 → EuclideanSpace ℝ (Fin 1), nnOrder x (x 0) 0 = 0 := fun x ↦ by
    have hsym : (nnOrder x (x 0)).symm 0 = 0 := by
      ext
      simpa using (nnOrder_symm_apply x (x 0) 0).trans (hrank0 x)
    calc nnOrder x (x 0) 0 = nnOrder x (x 0) ((nnOrder x (x 0)).symm 0) := by rw [hsym]
      _ = 0 := Equiv.apply_symm_apply _ _
  have hsub : {ω : Ω | η < ε 0 ω} ⊆ {ω : Ω | ∃ x : EuclideanSpace ℝ (Fin 1),
      η ≤ √(k x : ℝ) * |nnRegEstimator k X Y ω x - nnCondMean k X f_star ω x|} := by
    intro ω hω
    refine ⟨X 0 ω, ?_⟩
    rw [nnRegEstimator_sub_nnCondMean k X ε Y f_star (fun _ _ ↦ rfl) ω (X 0 ω),
      nnEstimator_apply, show k (X 0 ω) = 1 from rfl, Nat.cast_one, Real.sqrt_one, one_mul,
      inv_one, one_mul]
    have hf_eq : Finset.univ.filter (fun i : Fin 2 ↦ (i : ℕ) < 1) = {0} := by decide
    rw [hf_eq, Finset.sum_singleton, hord0 (fun i ↦ X i ω),
      abs_of_pos (hη_pos.trans hω)]
    exact hω.le
  have hlaw : HasLaw (ε 0) P_ε μ := hdata.hasLaw_noise 0
  have hPε_ioi : μ.real {ω : Ω | η < ε 0 ω} = Real.exp (-η) / 2 := by
    change μ.real (ε 0 ⁻¹' Set.Ioi η) = Real.exp (-η) / 2
    have hε0_meas : Measurable (ε 0) :=
      measurable_snd.comp (measurable_pi_apply (0 : Fin 2))
    rw [MeasureTheory.measureReal_def, ← Measure.map_apply hε0_meas measurableSet_Ioi,
      hlaw.map_eq, ← MeasureTheory.measureReal_def]
    simpa using TauCeti.Probability.measureReal_Ioi_laplaceMeasure zero_lt_one (μ := 0) hη_pos.le
  have hmono : Real.exp (-η) / 2 ≤ μ.real {ω : Ω | ∃ x : EuclideanSpace ℝ (Fin 1),
      η ≤ √(k x : ℝ) * |nnRegEstimator k X Y ω x - nnCondMean k X f_star ω x|} :=
    hPε_ioi ▸ measureReal_mono hsub (measure_ne_top μ _)
  have hgap : 2 * ((25 : ℝ) / (1 : ℝ)) ^ (1 : ℕ) * (2 : ℝ) ^ (2 * 1 + 1) *
      Real.exp (-H * η ^ 2) < Real.exp (-η) / 2 := by
    have hcoeff : 2 * ((25 : ℝ) / (1 : ℝ)) ^ (1 : ℕ) * (2 : ℝ) ^ (2 * 1 + 1) = 400 := by norm_num
    rw [hcoeff]
    have hexp_diff : 10 ≤ H * η ^ 2 - η := by
      have h1 : 2 ≤ H * η := (div_le_iff₀ hH).mp hη_ge_2H |>.trans_eq (mul_comm η H)
      nlinarith
    have hexp1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hexp10 : (800 : ℝ) < Real.exp 10 := by
      calc (800 : ℝ) < (2 : ℝ) ^ 10 := by norm_num
        _ ≤ (Real.exp 1) ^ 10 := pow_le_pow_left₀ zero_le_two hexp1 10
        _ = Real.exp 10 := by rw [← Real.exp_nat_mul]; norm_num
    have hgt : (800 : ℝ) < Real.exp (H * η ^ 2 - η) :=
      hexp10.trans_le (Real.exp_le_exp.mpr hexp_diff)
    have hmul := mul_lt_mul_of_pos_right hgt (Real.exp_pos (-H * η ^ 2))
    rw [← Real.exp_add, show H * η ^ 2 - η + -H * η ^ 2 = -η by ring] at hmul
    linarith
  exact hgap.trans_le hmono

/-! ### 6. Counterexample to `\label{th.upper.bound.two.sample}` without sample-size coupling -/

/-- Formal counterexample showing that without a sample-size coupling condition (such as
`Nat.ceil (constV d τ * Real.log (n * m)) ≤ min n m`), `\label{th.upper.bound.two.sample}` and
`\label{th.rates.local.k.two.sample.proof}` (`main.tex:448, 1552`) let `m` grow independently of
`n` so that `ℓ = ⌈constV d τ * log (n * m)⌉ > n`, forcing `knnDensityEst n ℓ XP x = 0` and
collapsing `localKNbr` to `n` identically for every sample `XP` and every point `x`. -/
theorem counterexample_two_sample_ceil_exceeds_n (d n M : ℕ) (hd : 1 ≤ d) (hn : 1 ≤ n)
    {τ β κ : ℝ} (hτ : 0 < τ) (_hβ : 0 < β) (_hκ : 0 < κ) :
    ∃ m : ℕ, M ≤ m ∧ 1 ≤ m ∧
      let ℓ := Nat.ceil (constV d τ * Real.log ((n : ℝ) * m))
      n < ℓ ∧
        ∀ (XP : Fin n → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)),
          knnDensityEst n ℓ XP x = 0 ∧
            localKNbr n (Real.log ((n : ℝ) * m)) β κ (knnDensityEst n ℓ XP) x = n := by
  let V_τ := constV d τ
  have hV_ge : 1 ≤ V_τ := one_le_constV d hτ
  have hV_pos : 0 < V_τ := constV_pos d hτ
  let m : ℕ := max M (Nat.ceil (Real.exp (n : ℝ)) + 1)
  have hm_ge_exp : Real.exp (n : ℝ) < (m : ℝ) := by
    have h1 : Real.exp (n : ℝ) < (Nat.ceil (Real.exp (n : ℝ)) + 1 : ℕ) := by
      push_cast; linarith [Nat.le_ceil (Real.exp (n : ℝ))]
    exact h1.trans_le (by exact_mod_cast le_max_right M _)
  have hm1 : 1 ≤ m := by
    have : (1 : ℝ) < (m : ℝ) := (Real.one_le_exp (Nat.cast_nonneg n)).trans_lt hm_ge_exp
    exact_mod_cast this.le
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hnm_gt_exp : Real.exp (n : ℝ) < (n : ℝ) * m :=
    hm_ge_exp.trans_le (le_mul_of_one_le_left (Nat.cast_nonneg m) (by exact_mod_cast hn))
  have hlog_gt_n : (n : ℝ) < Real.log ((n : ℝ) * m) :=
    (Real.lt_log_iff_exp_lt (by positivity)).mpr hnm_gt_exp
  have hℓ_gt_n : n < Nat.ceil (V_τ * Real.log ((n : ℝ) * m)) := by
    have hVlog_gt : (n : ℝ) < V_τ * Real.log ((n : ℝ) * m) :=
      hlog_gt_n.trans_le (le_mul_of_one_le_left (by linarith [Nat.cast_nonneg (α := ℝ) n]) hV_ge)
    exact Nat.lt_ceil.mpr hVlog_gt
  refine ⟨m, le_max_left _ _, hm1, hℓ_gt_n, fun XP x ↦ ?_⟩
  have hdens : knnDensityEst n (Nat.ceil (V_τ * Real.log ((n : ℝ) * m))) XP x = 0 := by
    rw [knnDensityEst_def, nnDist_of_gt hℓ_gt_n, zero_pow (Nat.ne_of_gt hd), mul_zero, div_zero]
  refine ⟨hdens, ?_⟩
  have hceil_ge_n : n ≤ Nat.ceil (Real.log ((n : ℝ) * m)) :=
    (Nat.lt_ceil.mpr hlog_gt_n).le
  have hpow_exp : 0 < 2 * β / (2 * β + (d : ℝ)) := by positivity
  rw [localKNbr_def, hdens, mul_zero, Real.zero_rpow hpow_exp.ne', mul_zero, Nat.ceil_zero,
    Nat.zero_max, min_eq_left hceil_ge_n]

/-! ### 7. Counterexamples to `\label{ex.pareto}`: shifted `α_P + 1` threshold & `α_Q - α_Q = 0` -/

/-- Counterexample to the printed equivalence `γ* < r_β ↔ α_P > α_Q / r_β` (`main.tex:630`)
and the printed first branch `(α_Q < 2β/d ∧ α_P ≤ α_Q / r_β) → s* < r_β < γ*` (`main.tex:639`):
for `d = 1`, `β = 1` (`r_β = 2/3`), `P = paretoMeasure 1 1`, and `Q = paretoMeasure 1 1`,
both satisfy `InLocalMassClass 1 8`, `α_Q = 1 < 2 = 2β/d`, `α_P = 1 ≤ 3/2 = α_Q / r_β`,
and `α_P = 1 > (α_Q / r_β - 1) = 1/2`, yet `γ* = s* = 1/2 < 2/3 = r_β` (so the pair lies in
`regionAmm` and is subcritical, not supercritical with `s* < r_β < γ*`). -/
theorem counterexample_pareto_rate_cond :
    let P := paretoMeasure 1 1
    let Q := paretoMeasure 1 1
    let rBeta := smoothnessRate 1 1
    InLocalMassClass 1 8 P ∧
    InLocalMassClass 1 8 Q ∧
    (1 : ℝ) < 2 * (1 : ℝ) / (1 : ℕ) ∧
    (1 : ℝ) ≤ 1 / rBeta ∧
    integrabilityIndex P Q = ENNReal.ofReal (1 / 2) ∧
    integrabilityIndex Q Q = ENNReal.ofReal (1 / 2) ∧
    regionAmm rBeta (1 / 2) (1 / 2) ∧
    ¬ ((1 / 2 : ℝ) < rBeta ↔ (1 : ℝ) > 1 / rBeta) ∧
    ¬ ((1 / 2 : ℝ) < rBeta ∧ rBeta < (1 / 2 : ℝ)) ∧
    ¬ IsSupercritical rBeta (1 / 2) (1 / 2) := by
  intro P Q rBeta
  have hP : InLocalMassClass 1 8 P := by
    have h := inLocalMassClass_paretoMeasure (α := 1) (σ := 1) zero_lt_one zero_lt_one
    norm_num at h
    exact h
  have hrBeta : rBeta = 2 / 3 := by
    dsimp [rBeta]
    norm_num [smoothnessRate_def]
  have hidx : integrabilityIndex P Q = ENNReal.ofReal (1 / 2) := by
    rw [integrabilityIndex_paretoMeasure zero_lt_one zero_lt_one zero_lt_one zero_lt_one]
    norm_num
  refine ⟨hP, hP, by norm_num, ?_, hidx, hidx, ?_, ?_, ?_, ?_⟩
  · rw [hrBeta]; norm_num
  · rw [hrBeta, regionAmm_iff]; norm_num
  · rw [hrBeta]; norm_num
  · rw [hrBeta]; norm_num
  · rw [hrBeta, isSupercritical_iff]; norm_num

/-- Verification that the printed denominator `α_Q - α_Q` in the second factor of the Pareto
accelerated rate (`main.tex:647`) vanishes identically, whereas the true difference
`α_Q - α_P` is nonzero whenever `α_P ≠ α_Q`. -/
theorem counterexample_pareto_accel_denom_zero :
    (∀ αQ : ℝ, αQ - αQ = 0) ∧
      ∃ αP αQ : ℝ, 0 < αP ∧ 0 < αQ ∧ αP ≠ αQ ∧ αQ - αP ≠ 0 :=
  ⟨sub_self, 1, 2, zero_lt_one, zero_lt_two, by norm_num, by norm_num⟩

/-! ### 8. Counterexample to `\label{ex.exponential}`: critical equality `λ_Q = r_β * λ_P` -/

/-- Counterexample showing `\label{ex.exponential}` (`main.tex:662`) fails at equality
`λ_Q = r_β * λ_P`: for `d = 1`, `β = 1` (`r_β = 2/3`), `P = expMeasure (3/2)`, and
`Q = expMeasure 1`, both satisfy `InLocalMassClass (3/2) (exp (3/2))`, `λ_Q ≤ r_β * λ_P` holds
with equality `1 = (2/3) * (3/2)`, yet `γ* = 2/3 = r_β` is critical (`IsCritical`), so
`¬ IsSupercritical` and for all `n, m`, `¬ isAccelRegime r_β (2/3) 1 n m`. -/
theorem counterexample_exponential_critical :
    let lamP : ℝ := 3 / 2
    let lamQ : ℝ := 1
    let P := expMeasure lamP
    let Q := expMeasure lamQ
    let rBeta := smoothnessRate 1 1
    InLocalMassClass lamP (Real.exp lamP) P ∧
    InLocalMassClass lamP (Real.exp lamP) Q ∧
    lamQ ≤ rBeta * lamP ∧
    integrabilityIndex P Q = ENNReal.ofReal rBeta ∧
    integrabilityIndex Q Q = ENNReal.ofReal 1 ∧
    IsCritical rBeta rBeta 1 ∧
    ¬ IsSupercritical rBeta rBeta 1 ∧
    ∀ n m : ℕ, ¬ isAccelRegime rBeta rBeta 1 n m := by
  intro lamP lamQ P Q rBeta
  have hpair := inLocalMassClass_expMeasure_pair_of_one_le_max (lamP := lamP) (lamQ := lamQ)
    (by norm_num) zero_lt_one (by dsimp [lamP, lamQ]; norm_num)
  have hmax : max lamP lamQ = lamP := by dsimp [lamP, lamQ]; norm_num
  rw [hmax] at hpair
  have hrBeta : rBeta = 2 / 3 := by dsimp [rBeta]; norm_num [smoothnessRate_def]
  have hPQ : integrabilityIndex P Q = ENNReal.ofReal rBeta := by
    rw [integrabilityIndex_expMeasure (by norm_num) zero_lt_one, hrBeta]
    norm_num [lamQ, lamP]
  have hQQ : integrabilityIndex Q Q = ENNReal.ofReal 1 := by
    rw [integrabilityIndex_expMeasure_self zero_lt_one, ENNReal.ofReal_one]
  refine ⟨hpair.1, hpair.2, ?_, hPQ, hQQ, ?_, ?_, fun n m hacc ↦ ?_⟩
  · rw [hrBeta]; norm_num [lamP, lamQ]
  · simp [isCritical_iff]
  · simp [isSupercritical_iff]
  · simp only [isAccelRegime_iff, sub_self, zero_mul, lt_self_iff_false, false_and,
      and_false] at hacc

/-! ### 9. Power-law unit measure and counterexamples to `rem.synergistic` (`main.tex:600-605`) -/

/-- Density `a * x ^ (a - 1)` on `[0, 1]` (zero elsewhere) on `EuclideanSpace ℝ (Fin 1)`. -/
@[expose] noncomputable def powerLawUnitDensity (a : ℝ) (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  if 0 ≤ x 0 ∧ x 0 ≤ 1 then a * (x 0) ^ (a - 1) else 0

/-- Definitional unfolding of `powerLawUnitDensity`. -/
lemma powerLawUnitDensity_def (a : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    powerLawUnitDensity a x = if 0 ≤ x 0 ∧ x 0 ≤ 1 then a * (x 0) ^ (a - 1) else 0 := rfl

/-- Power-law probability measure on `EuclideanSpace ℝ (Fin 1)` supported on `[0, 1]`. -/
@[expose] noncomputable def powerLawUnitMeasure (a : ℝ) : Measure (EuclideanSpace ℝ (Fin 1)) :=
  volume.withDensity (fun x ↦ ENNReal.ofReal (powerLawUnitDensity a x))

/-- Definitional unfolding of `powerLawUnitMeasure`. -/
lemma powerLawUnitMeasure_def (a : ℝ) :
    powerLawUnitMeasure a = volume.withDensity (fun x ↦ ENNReal.ofReal (powerLawUnitDensity a x)) :=
  rfl

private lemma isProbabilityMeasure_powerLawUnitMeasure_aux {a : ℝ} (ha : 0 < a) :
    IsProbabilityMeasure (powerLawUnitMeasure a) := by
  refine ⟨?_⟩
  rw [powerLawUnitMeasure_def, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  simp_rw [powerLawUnitDensity_def]
  rw [lintegral_coord0 (fun t ↦ ENNReal.ofReal (if 0 ≤ t ∧ t ≤ 1 then a * t ^ (a - 1) else 0))]
  have hsplit : (∫⁻ t : ℝ, ENNReal.ofReal (if 0 ≤ t ∧ t ≤ 1 then a * t ^ (a - 1) else 0)
      ∂volume) = ∫⁻ t in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (a * t ^ (a - 1)) ∂volume := by
    have hdiff : Set.Icc (0 : ℝ) 1 =ᵐ[volume] Set.Ioc (0 : ℝ) 1 := Ioc_ae_eq_Icc.symm
    calc ∫⁻ t : ℝ, ENNReal.ofReal (if 0 ≤ t ∧ t ≤ 1 then a * t ^ (a - 1) else 0) ∂volume
        = ∫⁻ t in Set.Icc (0 : ℝ) 1, ENNReal.ofReal (a * t ^ (a - 1)) ∂volume := by
          rw [← lintegral_indicator measurableSet_Icc]
          refine lintegral_congr fun t ↦ ?_
          by_cases ht : t ∈ Set.Icc (0 : ℝ) 1
          · rw [Set.indicator_of_mem ht]
            simp only [Set.mem_Icc] at ht
            rw [ite_eq_left_iff.mpr fun h ↦ absurd ht h]
          · rw [Set.indicator_of_notMem ht]
            simp only [Set.mem_Icc] at ht
            rw [ite_eq_right_iff.mpr fun h ↦ absurd h ht, ENNReal.ofReal_zero]
      _ = ∫⁻ t in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (a * t ^ (a - 1)) ∂volume :=
          Measure.restrict_congr_set hdiff ▸ rfl
  have hint : IntegrableOn (fun t : ℝ ↦ a * t ^ (a - 1)) (Set.Ioc (0 : ℝ) 1) :=
    (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < a - 1)).1.const_mul a
  have heval : ∫ t in Set.Ioc (0 : ℝ) 1, a * t ^ (a - 1) = 1 := by
    rw [← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_const_mul,
      integral_rpow (Or.inl (by linarith : -1 < a - 1))]
    rw [show a - 1 + 1 = a by ring, Real.zero_rpow ha.ne', Real.one_rpow, sub_zero,
      mul_div_cancel₀ _ ha.ne']
  rw [hsplit, ← ofReal_integral_eq_lintegral_ofReal hint
    (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦ by
      have : 0 ≤ t := ht.1.le; positivity), heval, ENNReal.ofReal_one]

/-- `powerLawUnitMeasure a` is a probability measure for `a > 0`. -/
theorem isProbabilityMeasure_powerLawUnitMeasure {a : ℝ} (ha : 0 < a) :
    IsProbabilityMeasure (powerLawUnitMeasure a) :=
  isProbabilityMeasure_powerLawUnitMeasure_aux ha

/-- `powerLawUnitMeasure a` has a Lebesgue density for `a > 0`. -/
theorem hasLebesgueDensity_powerLawUnitMeasure {a : ℝ} (ha : 0 < a) :
    HasLebesgueDensity 1 (powerLawUnitMeasure a) :=
  ⟨isProbabilityMeasure_powerLawUnitMeasure ha, withDensity_absolutelyContinuous _ _⟩

private lemma transferFn_powerLaw_unit_eq {a γ : ℝ} (ha : 0 < a) :
    transferFn (powerLawUnitMeasure a) (powerLawUnitMeasure 1) γ =
      ENNReal.ofReal (a ^ (-γ)) *
        ∫⁻ t in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (t ^ (-γ * (a - 1))) ∂volume := by
  have hp_meas : Measurable (powerLawUnitDensity a) :=
    Measurable.ite (measurableSet_Icc.preimage coord0Equiv.measurable)
      ((coord0Equiv.measurable.pow_const _).const_mul _) measurable_const
  have hq_meas : Measurable (powerLawUnitDensity 1) :=
    Measurable.ite (measurableSet_Icc.preimage coord0Equiv.measurable)
      ((coord0Equiv.measurable.pow_const _).const_mul _) measurable_const
  rw [powerLawUnitMeasure_def, powerLawUnitMeasure_def,
    transferFn_eq_lintegral_withDensity_ofReal hp_meas rfl hq_meas rfl γ]
  simp_rw [powerLawUnitDensity_def]
  rw [lintegral_coord0 (fun t ↦
    ENNReal.ofReal (if 0 ≤ t ∧ t ≤ 1 then 1 * t ^ ((1 : ℝ) - 1) else 0) *
      (ENNReal.ofReal (if 0 ≤ t ∧ t ≤ 1 then a * t ^ (a - 1) else 0))⁻¹ ^ γ)]
  have hicc : (∫⁻ t : ℝ,
      ENNReal.ofReal (if 0 ≤ t ∧ t ≤ 1 then 1 * t ^ ((1 : ℝ) - 1) else 0) *
        (ENNReal.ofReal (if 0 ≤ t ∧ t ≤ 1 then a * t ^ (a - 1) else 0))⁻¹ ^ γ ∂volume) =
      ∫⁻ t in Set.Ioc (0 : ℝ) 1,
        ENNReal.ofReal (a ^ (-γ)) * ENNReal.ofReal (t ^ (-γ * (a - 1))) ∂volume := by
    have h1 : (∫⁻ t : ℝ,
        ENNReal.ofReal (if 0 ≤ t ∧ t ≤ 1 then 1 * t ^ ((1 : ℝ) - 1) else 0) *
          (ENNReal.ofReal (if 0 ≤ t ∧ t ≤ 1 then a * t ^ (a - 1) else 0))⁻¹ ^ γ ∂volume) =
        ∫⁻ t in Set.Ioc (0 : ℝ) 1,
          ENNReal.ofReal (1 : ℝ) * (ENNReal.ofReal (a * t ^ (a - 1)))⁻¹ ^ γ ∂volume := by
      have hsub : Set.Icc (0 : ℝ) 1 =ᵐ[volume] Set.Ioc (0 : ℝ) 1 := Ioc_ae_eq_Icc.symm
      calc ∫⁻ t : ℝ,
            ENNReal.ofReal (if 0 ≤ t ∧ t ≤ 1 then 1 * t ^ ((1 : ℝ) - 1) else 0) *
              (ENNReal.ofReal (if 0 ≤ t ∧ t ≤ 1 then a * t ^ (a - 1) else 0))⁻¹ ^ γ ∂volume
          = ∫⁻ t in Set.Icc (0 : ℝ) 1,
              ENNReal.ofReal (1 * t ^ ((1 : ℝ) - 1)) *
                (ENNReal.ofReal (a * t ^ (a - 1)))⁻¹ ^ γ ∂volume := by
            rw [← lintegral_indicator measurableSet_Icc]
            refine lintegral_congr fun t ↦ ?_
            by_cases ht : t ∈ Set.Icc (0 : ℝ) 1
            · rw [Set.indicator_of_mem ht]
              simp only [Set.mem_Icc] at ht
              simp [ht]
            · simp only [Set.mem_Icc] at ht
              simp [ht]
        _ = ∫⁻ t in Set.Ioc (0 : ℝ) 1,
              ENNReal.ofReal (1 : ℝ) * (ENNReal.ofReal (a * t ^ (a - 1)))⁻¹ ^ γ ∂volume := by
            rw [Measure.restrict_congr_set hsub]
            refine setLIntegral_congr_fun measurableSet_Ioc fun t _ ↦ ?_
            simp
    rw [h1]
    refine setLIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
    have ht_pos : 0 < t := ht.1
    have hpt_pos : 0 < a * t ^ (a - 1) := mul_pos ha (Real.rpow_pos_of_pos ht_pos _)
    rw [ENNReal.ofReal_one, one_mul, ← ENNReal.ofReal_inv_of_pos hpt_pos,
      ENNReal.ofReal_rpow_of_pos (inv_pos.mpr hpt_pos),
      ← ENNReal.ofReal_mul (Real.rpow_nonneg ha.le _)]
    congr 1
    rw [mul_inv,
      Real.mul_rpow (inv_nonneg.mpr ha.le) (inv_nonneg.mpr (Real.rpow_nonneg ht_pos.le _)),
      Real.inv_rpow ha.le, ← Real.rpow_neg ha.le,
      Real.inv_rpow (Real.rpow_nonneg ht_pos.le _), ← Real.rpow_neg (Real.rpow_nonneg ht_pos.le _),
      ← Real.rpow_mul ht_pos.le]
    congr 2; ring
  have hm : Measurable fun t : ℝ ↦ ENNReal.ofReal (t ^ (-γ * (a - 1))) :=
    ENNReal.measurable_ofReal.comp (by fun_prop)
  rw [hicc, lintegral_const_mul _ hm]

/-- Exact integrability index for `powerLawUnitMeasure a` vs. `powerLawUnitMeasure 1 = Unif([0,1])`:
equals `⊤` for `0 < a ≤ 1`, and `ENNReal.ofReal (1 / (a - 1))` for `1 < a`. -/
theorem integrabilityIndex_powerLaw_unit {a : ℝ} (ha : 0 < a) :
    integrabilityIndex (powerLawUnitMeasure a) (powerLawUnitMeasure 1) =
      if a ≤ 1 then ⊤ else ENNReal.ofReal (1 / (a - 1)) := by
  have _hQ := isProbabilityMeasure_powerLawUnitMeasure zero_lt_one
  by_cases ha1 : a ≤ 1
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd ha1 h, eq_top_iff]
    refine le_of_forall_lt fun b hb ↦ ?_
    rcases ENNReal.lt_iff_exists_coe.mp hb with ⟨c, rfl, _⟩
    refine lt_integrabilityIndex_iff.mpr ⟨c + 1, ?_, ENNReal.coe_lt_coe.mpr (lt_add_one c)⟩
    rw [transferFn_powerLaw_unit_eq ha]
    have hexp_nn : 0 ≤ -((c + 1 : ℝ≥0) : ℝ) * (a - 1) :=
      mul_nonneg_of_nonpos_of_nonpos
        (neg_nonpos.mpr (by exact_mod_cast (c + 1).coe_nonneg)) (sub_nonpos.mpr ha1)
    have hint : IntegrableOn (fun t : ℝ ↦ t ^ (-((c + 1 : ℝ≥0) : ℝ) * (a - 1)))
        (Set.Ioc (0 : ℝ) 1) :=
      (intervalIntegral.intervalIntegrable_rpow'
        (by linarith : -1 < -((c + 1 : ℝ≥0) : ℝ) * (a - 1))).1
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦ Real.rpow_nonneg ht.1.le _)]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h ha1]
    have ha_gt : 1 < a := not_le.mp ha1
    have ha_sub : 0 < a - 1 := sub_pos.mpr ha_gt
    refine integrabilityIndex_eq_ofReal_of_crit (by positivity) ?_ fun γ hγ ↦ ?_
    · rw [transferFn_powerLaw_unit_eq ha,
        show -(1 / (a - 1)) * (a - 1) = -1 by field_simp [ha_sub.ne']]
      have hK_ne : ENNReal.ofReal (a ^ (-(1 / (a - 1)))) ≠ 0 :=
        (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos ha _)).ne'
      suffices htop : ∫⁻ t in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (t ^ (-1 : ℝ)) ∂volume = ⊤ by
        rw [htop, ENNReal.mul_top hK_ne]
      by_contra! hfin
      have hint : IntegrableOn (fun t : ℝ ↦ t ^ (-1 : ℝ)) (Set.Ioc (0 : ℝ) 1) := by
        refine ⟨(measurable_id.pow_const (-1 : ℝ)).aestronglyMeasurable, ?_⟩
        rw [hasFiniteIntegral_iff_eNorm]
        refine lt_of_le_of_lt (setLIntegral_mono' measurableSet_Ioc fun t ht ↦ ?_)
          (lt_top_iff_ne_top.mpr hfin)
        rw [Real.eNorm_of_nonneg (Real.rpow_nonneg ht.1.le _)]
      have h1 : ¬ IntegrableOn (fun t : ℝ ↦ t⁻¹) (Set.Ioc (0 : ℝ) 1) := by
        rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one,
          intervalIntegrable_inv_iff]
        push Not
        exact ⟨by norm_num, by simp⟩
      exact h1 (hint.congr_fun (fun t _ ↦ Real.rpow_neg_one t) measurableSet_Ioc)
    · rw [transferFn_powerLaw_unit_eq ha]
      have hexp : -1 < -((γ : ℝ) * (a - 1)) := by
        have hlt := (lt_div_iff₀ ha_sub).mp hγ
        linarith
      have hint : IntegrableOn (fun t : ℝ ↦ t ^ (-((γ : ℝ)) * (a - 1))) (Set.Ioc (0 : ℝ) 1) :=
        (intervalIntegral.intervalIntegrable_rpow'
          (by linarith : -1 < -(γ : ℝ) * (a - 1))).1
      rw [← ofReal_integral_eq_lintegral_ofReal hint
        (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦ Real.rpow_nonneg ht.1.le _)]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

/-- Counterexamples to `\label{rem.synergistic}` (`main.tex:600, 603-605`):
1. For `0 < a ≤ 1`, `powerLawUnitMeasure a` has `integrabilityIndex = ⊤`: at `a = 1`
   (`powerLawUnitMeasure 1 = Unif([0, 1])`) the true index is `⊤`, and at `a = 1 / 2`
   (`0 < 1 / 2`, `(1 / 2) - 1 = -1 / 2 ≠ 0`), the printed formula `1 / (a - 1) = -2 < 0` is a
   genuine nonzero-denominator negative number while `integrabilityIndex = ⊤` matches no real `γ*`.
2. Case 1 (`main.tex:603`) writes `γ ≥ r_β` with a free `γ` rather than `γ* ≥ r_β` (or `γ* < r_β`),
   making the piecewise condition overlap when `γ* < r_β ≤ γ`.
3. When `a > 1` and `n > 1`, `(2β + 1) / (2β + a) < 1`, so the printed interval
   `[n, n ^ ((2β + 1) / (2β + a))]` (`main.tex:604-605`) is empty (`n ^ ((2β + 1)/(2β + a)) < n`)
   instead of `[n ^ ((2β + 1) / (2β + a)), n]`. -/
theorem counterexample_synergistic_powerlaw :
    integrabilityIndex (powerLawUnitMeasure 1) (powerLawUnitMeasure 1) = ⊤ ∧
      ((0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) - 1 ≠ 0 ∧
        1 / ((1 / 2 : ℝ) - 1) = (-2 : ℝ) ∧ 1 / ((1 / 2 : ℝ) - 1) < (0 : ℝ) ∧
        integrabilityIndex (powerLawUnitMeasure (1 / 2)) (powerLawUnitMeasure 1) = ⊤ ∧
        ∀ γStar : ℝ,
          ENNReal.ofReal γStar ≠
            integrabilityIndex (powerLawUnitMeasure (1 / 2)) (powerLawUnitMeasure 1)) ∧
      (∀ {a β : ℝ} {n : ℕ}, 1 < a → 0 < β → 1 < n →
        ((n : ℝ) ^ ((2 * β + 1) / (2 * β + a)) < (n : ℝ) ∧
          Set.Icc (n : ℝ) ((n : ℝ) ^ ((2 * β + 1) / (2 * β + a))) = ∅)) ∧
      (∃ (a β : ℝ), 0 < a ∧ 0 < β ∧
        ∃ γStar γ : ℝ, ENNReal.ofReal γStar =
          integrabilityIndex (powerLawUnitMeasure a) (powerLawUnitMeasure 1) ∧
          γStar < smoothnessRate 1 β ∧ smoothnessRate 1 β ≤ γ) := by
  have h1 : integrabilityIndex (powerLawUnitMeasure 1) (powerLawUnitMeasure 1) = ⊤ := by
    rw [integrabilityIndex_powerLaw_unit zero_lt_one,
      ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h]
  have hhalf :
      integrabilityIndex (powerLawUnitMeasure (1 / 2)) (powerLawUnitMeasure 1) = ⊤ := by
    rw [integrabilityIndex_powerLaw_unit (by norm_num),
      ite_eq_left_iff.mpr fun h ↦ absurd (by norm_num : (1 / 2 : ℝ) ≤ 1) h]
  refine ⟨h1, ⟨by norm_num, by norm_num, by norm_num, by norm_num, hhalf, fun γStar hEq ↦ ?_⟩,
    fun {a β n} ha hβ hn ↦ ?_, ?_⟩
  · exact ENNReal.ofReal_ne_top (hEq.trans hhalf)
  · have hn_gt : (1 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hexp_lt : (2 * β + 1) / (2 * β + a) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    have hlt : (n : ℝ) ^ ((2 * β + 1) / (2 * β + a)) < (n : ℝ) :=
      (Real.rpow_lt_rpow_of_exponent_lt hn_gt hexp_lt).trans_eq (Real.rpow_one _)
    exact ⟨hlt, Set.Icc_eq_empty hlt.not_ge⟩
  · refine ⟨3, 1, by norm_num, zero_lt_one, 1 / 2, 1, ?_, ?_, ?_⟩
    · rw [integrabilityIndex_powerLaw_unit (by norm_num),
        ite_eq_right_iff.mpr fun h ↦ absurd h (by norm_num)]
      norm_num
    · norm_num [smoothnessRate_def]
    · norm_num [smoothnessRate_def]

end Counterexamples

end Papers.arxiv_2603_05897
