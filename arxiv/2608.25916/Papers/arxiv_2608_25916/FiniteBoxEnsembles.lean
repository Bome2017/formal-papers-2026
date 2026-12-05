module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sandeep Jangid, Aman Kumbhakar, Juliane U.
   Klamser, Tridib Sadhu, "Current fluctuations in a gas of active Ornstein-Uhlenbeck
   particles", arXiv:2608.25916 (v1), https://arxiv.org/abs/2608.25916. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Poisson.Basic
public import Papers.arxiv_2608_25916.Defs
public import Papers.arxiv_2608_25916.MicroscopicDerivation
public import Papers.arxiv_2608_25916.SingleTimeCGF
public import Papers.arxiv_2608_25916.SingleTimeFactors
public import Papers.arxiv_2608_25916.TwoTimeAnnealed
public import Papers.arxiv_2608_25916.TwoTimeQuenched

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Grand-Canonical Poisson Domain-Wall Ensembles on `[-L, L]` and Thermodynamic Limits

This module constructs the finite-box `[-L, L]` Poisson domain-wall ensembles corresponding to the
four expectation orderings in `Main.tex` Eq. (2a)–(2d) (`eq:ensemble_defs`), evaluates each
finite-`L` cumulant generating function in closed integral form, and proves convergence as
`L → +∞` to `cgfAnAn`, `cgfAnQu`, `cgfQuAn`, and `cgfQuQu` (`Main.tex` Eqs. (16), (18)–(20)).

## Main declarations

* `unifLeftMeasure`, `unifRightMeasure`, `stationaryVelMeasure` — initial-state probability
  measures on `(-L, 0]`, `(0, L]`, and velocity space `ℝ`.
* `finiteBoxCgfAnAn`, `finiteBoxCgfAnQu`, `finiteBoxCgfQuAn`, `finiteBoxCgfQuQu` — finite-box
  `[-L, L]` cumulant generating functions defined directly via the hierarchy of trajectory,
  position, and velocity averages in `Main.tex` Eq. (2a)–(2d).
* `finiteBoxCgfAnAn_eq`, `finiteBoxCgfAnQu_eq`, `finiteBoxCgfQuAn_eq`, `finiteBoxCgfQuQu_eq` —
  exact finite-`L` integral representations.
* `tendsto_finiteBoxCgfAnAn_atTop`, `tendsto_finiteBoxCgfAnQu_atTop`,
  `tendsto_finiteBoxCgfQuAn_atTop`, `tendsto_finiteBoxCgfQuQu_atTop` — thermodynamic `L → +∞`
  convergence to `cgfAnAn`, `cgfAnQu`, `cgfQuAn`, and `cgfQuQu`.

## Source correspondence

* `Main.tex` (`arXiv:2608.25916v1`), Section "Setup" (`eq:ensemble_defs`) and Section "Derivation"
  (`eq: annealed annealed average`, `eq: A Q average`, `eq: Q A average`, `eq: Q Q average`).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal Nat Topology

namespace Papers.arxiv_2608_25916

section FiniteBoxEnsembles


private lemma integral_pow_poissonMeasure (r : ℝ≥0) (z : ℝ) :
    (∫ n : ℕ, z ^ n ∂poissonMeasure r) = Real.exp ((r : ℝ) * (z - 1)) := by
  rw [integral_poissonMeasure]
  simp_rw [smul_eq_mul]
  calc ∑' n : ℕ, Real.exp (-(r : ℝ)) * (r : ℝ) ^ n / (n ! : ℝ) * z ^ n
      = ∑' n : ℕ, Real.exp (-(r : ℝ)) * (((r : ℝ) * z) ^ n / (n ! : ℝ)) := by
        congr with n; rw [mul_pow]; ring
    _ = Real.exp (-(r : ℝ)) * ∑' n : ℕ, ((r : ℝ) * z) ^ n / (n ! : ℝ) := tsum_mul_left
    _ = Real.exp (-(r : ℝ)) * Real.exp ((r : ℝ) * z) := by
        rw [(NormedSpace.expSeries_div_hasSum_exp ((r : ℝ) * z)).tsum_eq, Real.exp_eq_exp_ℝ]
    _ = Real.exp ((r : ℝ) * (z - 1)) := by rw [← Real.exp_add]; congr 1; ring

private lemma integral_natCast_poissonMeasure (r : ℝ≥0) :
    (∫ n : ℕ, (n : ℝ) ∂poissonMeasure r) = (r : ℝ) := by
  rw [integral_poissonMeasure]
  simp_rw [smul_eq_mul]
  have hsum : HasSum (fun n : ℕ =>
      Real.exp (-(r : ℝ)) * (r : ℝ) * ((r : ℝ) ^ n / (n ! : ℝ))) (r : ℝ) := by
    convert ((NormedSpace.expSeries_div_hasSum_exp (r : ℝ)).mul_left
      (Real.exp (-(r : ℝ)) * (r : ℝ))) using 1
    rw [← Real.exp_eq_exp_ℝ]
    calc (r : ℝ) = (Real.exp (-(r : ℝ)) * Real.exp (r : ℝ)) * (r : ℝ) := by
          rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
      _ = Real.exp (-(r : ℝ)) * (r : ℝ) * Real.exp (r : ℝ) := by ring
  have hstep : ∀ n : ℕ, Real.exp (-(r : ℝ)) * (r : ℝ) ^ (n + 1) / ((n + 1)! : ℝ) *
      ((n + 1 : ℕ) : ℝ) = Real.exp (-(r : ℝ)) * (r : ℝ) * ((r : ℝ) ^ n / (n ! : ℝ)) := fun n => by
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
    have hne : ((n : ℝ) + 1) ≠ 0 := by positivity
    field_simp [hne]
  have hn_le_pow : ∀ n : ℕ, (n : ℝ) ≤ (2 : ℝ) ^ n := by
    intro n
    induction n with
    | zero => norm_num
    | succ k ih =>
      push_cast
      rw [pow_succ]
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
      linarith
  have hs0 : Summable (fun n : ℕ =>
      Real.exp (-(r : ℝ)) * (r : ℝ) ^ n / (n ! : ℝ) * (n : ℝ)) := by
    refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
      (((NormedSpace.expSeries_div_hasSum_exp (2 * (r : ℝ))).mul_left
        (Real.exp (-(r : ℝ)))).summable)
    calc Real.exp (-(r : ℝ)) * (r : ℝ) ^ n / (n ! : ℝ) * (n : ℝ)
        ≤ Real.exp (-(r : ℝ)) * (r : ℝ) ^ n / (n ! : ℝ) * (2 : ℝ) ^ n :=
          mul_le_mul_of_nonneg_left (hn_le_pow n) (by positivity)
      _ = Real.exp (-(r : ℝ)) * ((2 * (r : ℝ)) ^ n / (n ! : ℝ)) := by
          rw [mul_pow]; ring
  rw [hs0.tsum_eq_zero_add, Nat.cast_zero, mul_zero, zero_add]
  exact (tsum_congr hstep).trans hsum.tsum_eq

/-- Uniform probability measure on `(-L, 0]` (`Ioc (-L) 0`). -/
def unifLeftMeasure (L : ℝ) : Measure ℝ :=
  ENNReal.ofReal L⁻¹ • volume.restrict (Ioc (-L) 0)

/-- Uniform probability measure on `(0, L]` (`Ioc 0 L`). -/
def unifRightMeasure (L : ℝ) : Measure ℝ :=
  ENNReal.ofReal L⁻¹ • volume.restrict (Ioc 0 L)

/-- Stationary initial velocity probability measure `p(u) du` on `ℝ`. -/
def stationaryVelMeasure (D τ pe : ℝ) : Measure ℝ :=
  gaussianReal 0 (Real.toNNReal (D * pe ^ 2 / τ))

/-- `stationaryVelMeasure D τ pe` is a probability measure on `ℝ`. -/
instance instIsProbabilityMeasureStationaryVelMeasure (D τ pe : ℝ) :
    IsProbabilityMeasure (stationaryVelMeasure D τ pe) := by
  unfold stationaryVelMeasure; infer_instance

/-- `unifLeftMeasure L` is a finite measure for every `L : ℝ`. -/
instance instIsFiniteMeasureUnifLeftMeasure (L : ℝ) : IsFiniteMeasure (unifLeftMeasure L) := ⟨by
  rw [unifLeftMeasure, smul_apply, Measure.restrict_apply MeasurableSet.univ,
    Set.univ_inter, Real.volume_Ioc, smul_eq_mul]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top⟩

/-- `unifRightMeasure L` is a finite measure for every `L : ℝ`. -/
instance instIsFiniteMeasureUnifRightMeasure (L : ℝ) : IsFiniteMeasure (unifRightMeasure L) := ⟨by
  rw [unifRightMeasure, smul_apply, Measure.restrict_apply MeasurableSet.univ,
    Set.univ_inter, Real.volume_Ioc, smul_eq_mul]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top⟩

/-- Finite-box `[-L, L]` `(\mathrm{an}, \mathrm{an})` CGF defined directly via Eq. (2a)
(`Main.tex` `eq:ensemble_defs`):
`\ln \mathbb{E}_{N_a, N_b} [ \overline{ \dashoverline{ \langle e^{\lambda Q_t} \rangle } } ]`. -/
def finiteBoxCgfAnAn (D τ pe ρa ρb t L lam : ℝ) : ℝ :=
  Real.log
    ((∫ Na : ℕ,
        (∫ y : Fin Na → ℝ,
          (∫ u : Fin Na → ℝ,
            ∏ i : Fin Na, singleParticleFactor D τ pe t lam (y i) (u i)
            ∂Measure.pi (fun _ => stationaryVelMeasure D τ pe))
          ∂Measure.pi (fun _ => unifLeftMeasure L))
        ∂poissonMeasure (Real.toNNReal (ρa * L))) *
      (∫ Nb : ℕ,
        (∫ y : Fin Nb → ℝ,
          (∫ u : Fin Nb → ℝ,
            ∏ j : Fin Nb, singleParticleFactor D τ pe t lam (y j) (u j)
            ∂Measure.pi (fun _ => stationaryVelMeasure D τ pe))
          ∂Measure.pi (fun _ => unifRightMeasure L))
        ∂poissonMeasure (Real.toNNReal (ρb * L))))

/-- Finite-box `[-L, L]` `(\mathrm{an}, \mathrm{qu})` CGF defined via Eq. (2b)
(`Main.tex` `eq:ensemble_defs`):
`\mathbb{E}_{N_a, N_b} [ \dashoverline{ \ln \overline{ \langle e^{\lambda Q_t} \rangle } } ]`. -/
def finiteBoxCgfAnQu (D τ pe ρa ρb t L lam : ℝ) : ℝ :=
  (∫ Na : ℕ,
      (∫ u : Fin Na → ℝ,
        Real.log (∫ y : Fin Na → ℝ,
          ∏ i : Fin Na, singleParticleFactor D τ pe t lam (y i) (u i)
          ∂Measure.pi (fun _ => unifLeftMeasure L))
        ∂Measure.pi (fun _ => stationaryVelMeasure D τ pe))
      ∂poissonMeasure (Real.toNNReal (ρa * L))) +
    (∫ Nb : ℕ,
      (∫ u : Fin Nb → ℝ,
        Real.log (∫ y : Fin Nb → ℝ,
          ∏ j : Fin Nb, singleParticleFactor D τ pe t lam (y j) (u j)
          ∂Measure.pi (fun _ => unifRightMeasure L))
        ∂Measure.pi (fun _ => stationaryVelMeasure D τ pe))
      ∂poissonMeasure (Real.toNNReal (ρb * L)))

/-- Finite-box `[-L, L]` `(\mathrm{qu}, \mathrm{an})` CGF defined via Eq. (2c)
(`Main.tex` `eq:ensemble_defs`):
`\mathbb{E}_{N_a, N_b} [ \overline{ \ln \dashoverline{ \langle e^{\lambda Q_t} \rangle } } ]`. -/
def finiteBoxCgfQuAn (D τ pe ρa ρb t L lam : ℝ) : ℝ :=
  (∫ Na : ℕ,
      (∫ y : Fin Na → ℝ,
        Real.log (∫ u : Fin Na → ℝ,
          ∏ i : Fin Na, singleParticleFactor D τ pe t lam (y i) (u i)
          ∂Measure.pi (fun _ => stationaryVelMeasure D τ pe))
        ∂Measure.pi (fun _ => unifLeftMeasure L))
      ∂poissonMeasure (Real.toNNReal (ρa * L))) +
    (∫ Nb : ℕ,
      (∫ y : Fin Nb → ℝ,
        Real.log (∫ u : Fin Nb → ℝ,
          ∏ j : Fin Nb, singleParticleFactor D τ pe t lam (y j) (u j)
          ∂Measure.pi (fun _ => stationaryVelMeasure D τ pe))
        ∂Measure.pi (fun _ => unifRightMeasure L))
      ∂poissonMeasure (Real.toNNReal (ρb * L)))

/-- Finite-box `[-L, L]` `(\mathrm{qu}, \mathrm{qu})` CGF defined via Eq. (2d)
(`Main.tex` `eq:ensemble_defs`):
`\mathbb{E}_{N_a, N_b} [ \overline{ \dashoverline{ \ln \langle e^{\lambda Q_t} \rangle } } ]`. -/
def finiteBoxCgfQuQu (D τ pe ρa ρb t L lam : ℝ) : ℝ :=
  (∫ Na : ℕ,
      (∫ y : Fin Na → ℝ,
        (∫ u : Fin Na → ℝ,
          Real.log (∏ i : Fin Na, singleParticleFactor D τ pe t lam (y i) (u i))
          ∂Measure.pi (fun _ => stationaryVelMeasure D τ pe))
        ∂Measure.pi (fun _ => unifLeftMeasure L))
      ∂poissonMeasure (Real.toNNReal (ρa * L))) +
    (∫ Nb : ℕ,
      (∫ y : Fin Nb → ℝ,
        (∫ u : Fin Nb → ℝ,
          Real.log (∏ j : Fin Nb, singleParticleFactor D τ pe t lam (y j) (u j))
          ∂Measure.pi (fun _ => stationaryVelMeasure D τ pe))
        ∂Measure.pi (fun _ => unifRightMeasure L))
      ∂poissonMeasure (Real.toNNReal (ρb * L)))

private lemma integral_stationaryVelMeasure_eq {D τ pe : ℝ}
    (hD : 0 < D) (hτ : 0 < τ) (hpe : 0 < pe) (f : ℝ → ℝ) :
    (∫ u : ℝ, f u ∂stationaryVelMeasure D τ pe) =
      ∫ u : ℝ, maxwellBoltzmannPDF D τ pe u * f u := by
  have hv_ne : Real.toNNReal (D * pe ^ 2 / τ) ≠ 0 := by
    rw [ne_eq, Real.toNNReal_eq_zero, not_le]; positivity
  rw [stationaryVelMeasure, integral_gaussianReal_eq_integral_smul hv_ne]
  simp_rw [smul_eq_mul, maxwellBoltzmannPDF_apply]

private lemma isProbabilityMeasure_unifLeft {L : ℝ} (hL : 0 < L) :
    IsProbabilityMeasure (unifLeftMeasure L) where
  measure_univ := by
    rw [unifLeftMeasure, smul_apply, Measure.restrict_apply MeasurableSet.univ,
      Set.univ_inter, Real.volume_Ioc, sub_neg_eq_add, zero_add, smul_eq_mul,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr hL.le), inv_mul_cancel₀ hL.ne', ENNReal.ofReal_one]

private lemma isProbabilityMeasure_unifRight {L : ℝ} (hL : 0 < L) :
    IsProbabilityMeasure (unifRightMeasure L) where
  measure_univ := by
    rw [unifRightMeasure, smul_apply, Measure.restrict_apply MeasurableSet.univ,
      Set.univ_inter, Real.volume_Ioc, sub_zero, smul_eq_mul,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr hL.le), inv_mul_cancel₀ hL.ne', ENNReal.ofReal_one]

/-- Exact finite-box evaluation of `finiteBoxCgfAnAn`:
`\mu_{\mathrm{an},\mathrm{an}}^{(L)}(\lambda) = \int_{-L}^L \rho_y (F_t(\lambda, y) - 1)\,dy`
(`Main.tex` Eq. `eq: annealed annealed average`). -/
theorem finiteBoxCgfAnAn_eq {D τ pe ρa ρb t L : ℝ}
    (hD : 0 < D) (hτ : 0 < τ) (hpe : 0 < pe) (hρa : 0 ≤ ρa) (hρb : 0 ≤ ρb)
    (ht : 0 < t) (hL : 0 < L) (lam : ℝ) :
    finiteBoxCgfAnAn D τ pe ρa ρb t L lam =
      ∫ y in Ioc (-L) L,
        domainWallDensity ρa ρb y * (annealedParticleFactor D τ pe t lam y - 1) := by
  rw [finiteBoxCgfAnAn]
  have hu_prod : ∀ (N : ℕ) (y : Fin N → ℝ),
      (∫ u : Fin N → ℝ, ∏ i : Fin N, singleParticleFactor D τ pe t lam (y i) (u i)
        ∂Measure.pi (fun _ => stationaryVelMeasure D τ pe)) =
      ∏ i : Fin N, annealedParticleFactor D τ pe t lam (y i) := fun N y => by
    rw [MeasureTheory.integral_fintype_prod_eq_prod
      (fun i u => singleParticleFactor D τ pe t lam (y i) u)]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [integral_stationaryVelMeasure_eq hD hτ hpe,
      integral_maxwellBoltzmannPDF_singleParticleFactor hD hτ hpe ht lam (y i)]
  simp_rw [hu_prod, MeasureTheory.integral_fintype_prod_eq_pow, Fintype.card_fin]
  rw [integral_pow_poissonMeasure, integral_pow_poissonMeasure,
    Real.coe_toNNReal _ (mul_nonneg hρa hL.le), Real.coe_toNNReal _ (mul_nonneg hρb hL.le),
    ← Real.exp_add, Real.log_exp]
  have hl_int : (∫ y : ℝ, annealedParticleFactor D τ pe t lam y ∂unifLeftMeasure L) - 1 =
      L⁻¹ * ∫ y in Ioc (-L) 0, (annealedParticleFactor D τ pe t lam y - 1) := by
    have hcont : ContinuousOn (annealedParticleFactor D τ pe t lam) (Icc (-L) 0) := by
      have heq : EqOn (annealedParticleFactor D τ pe t lam)
          (fun y => 1 + (Real.exp lam - 1) / 2 *
            TauCeti.Real.erfc (-y / (√2 * annealedStd D τ pe t))) (Icc (-L) 0) :=
        fun y hy => annealedParticleFactor_eq_of_nonpos hD hτ pe lam y ht hy.2
      exact (continuous_const.add (continuous_const.mul
        (TauCeti.Real.continuous_erfc.comp
          (continuous_neg.div_const _)))).continuousOn.congr heq
    have hint : IntegrableOn (annealedParticleFactor D τ pe t lam) (Ioc (-L) 0) :=
      hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hc1 : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ioc (-L) 0) :=
      integrableOn_const (hs := by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
    rw [unifLeftMeasure, integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr hL.le),
      smul_eq_mul, integral_sub hint hc1, setIntegral_const, measureReal_def, Real.volume_Ioc,
      sub_neg_eq_add, zero_add, ENNReal.toReal_ofReal hL.le, smul_eq_mul, mul_one,
      mul_sub, inv_mul_cancel₀ hL.ne']
  have hr_int : (∫ y : ℝ, annealedParticleFactor D τ pe t lam y ∂unifRightMeasure L) - 1 =
      L⁻¹ * ∫ y in Ioc 0 L, (annealedParticleFactor D τ pe t lam y - 1) := by
    have hcont : ContinuousOn (fun y => 1 + (Real.exp (-lam) - 1) / 2 *
        TauCeti.Real.erfc (y / (√2 * annealedStd D τ pe t))) (Icc 0 L) :=
      (continuous_const.add (continuous_const.mul
        (TauCeti.Real.continuous_erfc.comp (continuous_id.div_const _)))).continuousOn
    have heq : EqOn (annealedParticleFactor D τ pe t lam)
        (fun y => 1 + (Real.exp (-lam) - 1) / 2 *
          TauCeti.Real.erfc (y / (√2 * annealedStd D τ pe t))) (Ioc 0 L) :=
      fun y hy => annealedParticleFactor_eq_of_pos hD hτ pe lam y ht hy.1
    have hint : IntegrableOn (annealedParticleFactor D τ pe t lam) (Ioc 0 L) :=
      (hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self).congr_fun heq.symm measurableSet_Ioc
    have hc1 : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ioc 0 L) :=
      integrableOn_const (hs := by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
    rw [unifRightMeasure, integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr hL.le),
      smul_eq_mul, integral_sub hint hc1, setIntegral_const, measureReal_def, Real.volume_Ioc,
      sub_zero, ENNReal.toReal_ofReal hL.le, smul_eq_mul, mul_one,
      mul_sub, inv_mul_cancel₀ hL.ne']
  rw [hl_int, hr_int]
  have hunion : Ioc (-L) L = Ioc (-L) 0 ∪ Ioc 0 L :=
    (Ioc_union_Ioc_eq_Ioc (by linarith) hL.le).symm
  have hd_left : ∫ y in Ioc (-L) 0,
      domainWallDensity ρa ρb y * (annealedParticleFactor D τ pe t lam y - 1) =
      ρa * ∫ y in Ioc (-L) 0, (annealedParticleFactor D τ pe t lam y - 1) := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioc fun y hy => by
      rw [domainWallDensity_of_nonpos hy.2]
  have hd_right : ∫ y in Ioc 0 L,
      domainWallDensity ρa ρb y * (annealedParticleFactor D τ pe t lam y - 1) =
      ρb * ∫ y in Ioc 0 L, (annealedParticleFactor D τ pe t lam y - 1) := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioc fun y hy => by
      rw [domainWallDensity_of_pos hy.1]
  have hfull_int : Integrable (fun y : ℝ =>
      domainWallDensity ρa ρb y * (annealedParticleFactor D τ pe t lam y - 1)) := by
    have hcpos : 0 < √2 * annealedStd D τ pe t := by
      have := annealedStd_pos hD hτ pe ht; positivity
    have hme : MeasurableEmbedding (fun y : ℝ => -y) :=
      (Homeomorph.neg ℝ).isClosedEmbedding.measurableEmbedding
    have hi_erfc : IntegrableOn (fun y : ℝ =>
        TauCeti.Real.erfc (y / (√2 * annealedStd D τ pe t))) (Ioi 0) := by
      have h1 : (fun y : ℝ => TauCeti.Real.erfc (y / (√2 * annealedStd D τ pe t))) =
          fun y => TauCeti.Real.erfc ((√2 * annealedStd D τ pe t)⁻¹ * y) :=
        funext fun y => congrArg TauCeti.Real.erfc (div_eq_inv_mul y _)
      rw [h1]
      refine ((integrable_exp_neg_mul_sq (sq_pos_of_pos (inv_pos.mpr hcpos))).integrableOn).mono'
        (TauCeti.Real.continuous_erfc.comp
          (continuous_const.mul continuous_id)).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      rw [Real.norm_of_nonneg (TauCeti.Real.erfc_pos _).le]
      calc TauCeti.Real.erfc ((√2 * annealedStd D τ pe t)⁻¹ * y)
          ≤ Real.exp (-((√2 * annealedStd D τ pe t)⁻¹ * y) ^ 2) :=
            erfc_le_exp_neg_sq (mul_nonneg (inv_nonneg.mpr hcpos.le) (le_of_lt hy))
        _ = Real.exp (-((√2 * annealedStd D τ pe t)⁻¹) ^ 2 * y ^ 2) := by congr 1; ring
    have hi_Ioi : IntegrableOn (fun y : ℝ =>
        domainWallDensity ρa ρb y * (annealedParticleFactor D τ pe t lam y - 1)) (Ioi 0) :=
      IntegrableOn.congr_fun (hi_erfc.const_mul (ρb * ((Real.exp (-lam) - 1) / 2))) (fun y hy => by
        rw [domainWallDensity_of_pos hy,
          annealedParticleFactor_eq_of_pos hD hτ pe lam y ht hy]; ring) measurableSet_Ioi
    have hi_Iic : IntegrableOn (fun y : ℝ =>
        domainWallDensity ρa ρb y * (annealedParticleFactor D τ pe t lam y - 1)) (Iic 0) := by
      have h2 : IntegrableOn (fun z : ℝ =>
          ρa * ((Real.exp lam - 1) / 2) *
            TauCeti.Real.erfc (z / (√2 * annealedStd D τ pe t))) (Ici 0) :=
        Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi (hi_erfc.const_mul _)
      have hmap : IntegrableOn (fun y : ℝ =>
          ρa * ((Real.exp lam - 1) / 2) *
            TauCeti.Real.erfc (-y / (√2 * annealedStd D τ pe t))) (Iic 0) := by
        rw [← Measure.map_neg_eq_self (volume : Measure ℝ), hme.integrableOn_map_iff]
        simpa only [Function.comp_def, neg_preimage, neg_Iic, neg_zero, neg_neg] using h2
      exact hmap.congr_fun (fun y hy => by
        rw [domainWallDensity_of_nonpos hy,
          annealedParticleFactor_eq_of_nonpos hD hτ pe lam y ht hy]; ring) measurableSet_Iic
    rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
    exact hi_Iic.union hi_Ioi
  rw [hunion, setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
    hfull_int.integrableOn hfull_int.integrableOn, hd_left, hd_right]
  field_simp [hL.ne']

/-- Exact finite-box evaluation of `finiteBoxCgfQuAn`:
`\mu_{\mathrm{qu},\mathrm{an}}^{(L)}(\lambda) = \int_{-L}^L \rho_y \ln F_t(\lambda, y)\,dy`
(`Main.tex` Eq. `eq: Q A average`). -/
theorem finiteBoxCgfQuAn_eq {D τ pe ρa ρb t L : ℝ}
    (hD : 0 < D) (hτ : 0 < τ) (hpe : 0 < pe) (hρa : 0 ≤ ρa) (hρb : 0 ≤ ρb)
    (ht : 0 < t) (hL : 0 < L) (lam : ℝ) :
    finiteBoxCgfQuAn D τ pe ρa ρb t L lam =
      ∫ y in Ioc (-L) L,
        domainWallDensity ρa ρb y * Real.log (annealedParticleFactor D τ pe t lam y) := by
  have := isProbabilityMeasure_unifLeft hL
  have := isProbabilityMeasure_unifRight hL
  rw [finiteBoxCgfQuAn]
  have hu_log : ∀ (N : ℕ) (y : Fin N → ℝ),
      Real.log (∫ u : Fin N → ℝ, ∏ i : Fin N, singleParticleFactor D τ pe t lam (y i) (u i)
        ∂Measure.pi (fun _ => stationaryVelMeasure D τ pe)) =
      ∑ i : Fin N, Real.log (annealedParticleFactor D τ pe t lam (y i)) := fun N y => by
    rw [MeasureTheory.integral_fintype_prod_eq_prod
      (fun i u => singleParticleFactor D τ pe t lam (y i) u)]
    have hprod_eq : (∏ i : Fin N, ∫ u : ℝ, singleParticleFactor D τ pe t lam (y i) u
        ∂stationaryVelMeasure D τ pe) =
        ∏ i : Fin N, annealedParticleFactor D τ pe t lam (y i) :=
      Finset.prod_congr rfl fun i _ => by
        rw [integral_stationaryVelMeasure_eq hD hτ hpe,
          integral_maxwellBoltzmannPDF_singleParticleFactor hD hτ hpe ht lam (y i)]
    rw [hprod_eq, Real.log_prod fun i _ => (annealedParticleFactor_pos hD hτ pe lam (y i) ht).ne']
  simp_rw [hu_log]
  have hm_log : Measurable (fun y : ℝ => Real.log (annealedParticleFactor D τ pe t lam y)) := by
    have hm_apf : Measurable (fun y : ℝ => annealedParticleFactor D τ pe t lam y) := by
      have heq : (fun y : ℝ => annealedParticleFactor D τ pe t lam y) = fun y =>
          if y ≤ 0 then
            1 + (Real.exp lam - 1) / 2 * TauCeti.Real.erfc (-y / (√2 * annealedStd D τ pe t))
          else
            1 + (Real.exp (-lam) - 1) / 2 *
              TauCeti.Real.erfc (y / (√2 * annealedStd D τ pe t)) := by
        ext y; by_cases hy : y ≤ 0
        · rw [ite_eq_left hy, annealedParticleFactor_eq_of_nonpos hD hτ pe lam y ht hy]
        · rw [ite_eq_right hy,
            annealedParticleFactor_eq_of_pos hD hτ pe lam y ht (lt_of_not_ge hy)]
      rw [heq]
      exact Measurable.ite measurableSet_Iic (by fun_prop) (by fun_prop)
    exact hm_apf.log
  have hbdd_log : ∀ y : ℝ, |Real.log (annealedParticleFactor D τ pe t lam y)| ≤ |lam| := fun y => by
    have hlo : Real.exp (-|lam|) ≤ annealedParticleFactor D τ pe t lam y ∧
        annealedParticleFactor D τ pe t lam y ≤ Real.exp |lam| := by
      have hel : Real.exp (-|lam|) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg lam))
      have heu : 1 ≤ Real.exp |lam| := Real.one_le_exp (abs_nonneg lam)
      by_cases hy : y ≤ 0
      · rw [annealedParticleFactor_eq_of_nonpos hD hτ pe lam y ht hy]
        set p := TauCeti.Real.erfc (-y / (√2 * annealedStd D τ pe t)) / 2
        have hp0 : 0 ≤ p := by
          dsimp [p]; linarith [TauCeti.Real.erfc_pos (-y / (√2 * annealedStd D τ pe t))]
        have hp1 : p ≤ 1 := by
          dsimp [p]; linarith [TauCeti.Real.erfc_lt_two (-y / (√2 * annealedStd D τ pe t))]
        have hconv : 1 + (Real.exp lam - 1) / 2 *
            TauCeti.Real.erfc (-y / (√2 * annealedStd D τ pe t)) =
            (1 - p) * 1 + p * Real.exp lam := by dsimp [p]; ring
        rw [hconv]
        exact ⟨by nlinarith [Real.exp_le_exp.mpr (neg_abs_le lam)],
          by nlinarith [Real.exp_le_exp.mpr (le_abs_self lam)]⟩
      · have hy' : 0 < y := lt_of_not_ge hy
        rw [annealedParticleFactor_eq_of_pos hD hτ pe lam y ht hy']
        set p := TauCeti.Real.erfc (y / (√2 * annealedStd D τ pe t)) / 2
        have hp0 : 0 ≤ p := by
          dsimp [p]; linarith [TauCeti.Real.erfc_pos (y / (√2 * annealedStd D τ pe t))]
        have hp1 : p ≤ 1 := by
          dsimp [p]; linarith [TauCeti.Real.erfc_lt_two (y / (√2 * annealedStd D τ pe t))]
        have hconv : 1 + (Real.exp (-lam) - 1) / 2 *
            TauCeti.Real.erfc (y / (√2 * annealedStd D τ pe t)) =
            (1 - p) * 1 + p * Real.exp (-lam) := by dsimp [p]; ring
        rw [hconv]
        exact ⟨by
            nlinarith [Real.exp_le_exp.mpr (show -|lam| ≤ -lam by linarith [le_abs_self lam])],
          by nlinarith [Real.exp_le_exp.mpr (show -lam ≤ |lam| by linarith [neg_abs_le lam])]⟩
    rw [abs_le]
    exact ⟨by simpa using Real.log_le_log (Real.exp_pos _) hlo.1,
      by simpa using Real.log_le_log (annealedParticleFactor_pos hD hτ pe lam y ht) hlo.2⟩
  have hsum_pi : ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ] (N : ℕ),
      (∫ y : Fin N → ℝ, ∑ i : Fin N, Real.log (annealedParticleFactor D τ pe t lam (y i))
        ∂Measure.pi (fun _ => μ)) =
      (N : ℝ) * ∫ y : ℝ, Real.log (annealedParticleFactor D τ pe t lam y) ∂μ := by
    intro μ _ N
    have hi_coord : ∀ i : Fin N, Integrable
        (fun y : Fin N → ℝ => Real.log (annealedParticleFactor D τ pe t lam (y i)))
        (Measure.pi (fun _ => μ)) := fun i =>
      MeasureTheory.integrable_comp_eval (μ := fun _ : Fin N => μ) (i := i)
        (f := fun z : ℝ => Real.log (annealedParticleFactor D τ pe t lam z))
        (Integrable.of_bound hm_log.aestronglyMeasurable |lam|
          (ae_of_all μ fun y => (Real.norm_eq_abs _).trans_le (hbdd_log y)))
    rw [integral_finsetSum Finset.univ fun i _ => hi_coord i]
    have hconst : ∀ i : Fin N,
        (∫ y : Fin N → ℝ, Real.log (annealedParticleFactor D τ pe t lam (y i))
          ∂Measure.pi (fun _ => μ)) =
        ∫ y : ℝ, Real.log (annealedParticleFactor D τ pe t lam y) ∂μ := fun i =>
      MeasureTheory.integral_comp_eval (μ := fun _ : Fin N => μ) (i := i)
        (f := fun z : ℝ => Real.log (annealedParticleFactor D τ pe t lam z))
        hm_log.aestronglyMeasurable
    simp_rw [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  simp_rw [hsum_pi, integral_mul_const, integral_natCast_poissonMeasure,
    Real.coe_toNNReal _ (mul_nonneg hρa hL.le), Real.coe_toNNReal _ (mul_nonneg hρb hL.le)]
  rw [unifLeftMeasure, unifRightMeasure, integral_smul_measure, integral_smul_measure,
    ENNReal.toReal_ofReal (inv_nonneg.mpr hL.le), smul_eq_mul, smul_eq_mul]
  have hunion : Ioc (-L) L = Ioc (-L) 0 ∪ Ioc 0 L :=
    (Ioc_union_Ioc_eq_Ioc (by linarith) hL.le).symm
  have hiL : IntegrableOn
      (fun y : ℝ => domainWallDensity ρa ρb y * Real.log (annealedParticleFactor D τ pe t lam y))
      (Ioc (-L) 0) :=
    IntegrableOn.of_bound (by simp [Real.volume_Ioc])
      ((measurable_domainWallDensity ρa ρb).mul hm_log).aestronglyMeasurable
      (max |ρa| |ρb| * |lam|)
      (ae_restrict_of_forall_mem measurableSet_Ioc fun y hy => by
        rw [Real.norm_eq_abs, abs_mul, domainWallDensity_of_nonpos hy.2]
        exact mul_le_mul (le_max_left _ _) (hbdd_log y) (abs_nonneg _) (by positivity))
  have hiR : IntegrableOn
      (fun y : ℝ => domainWallDensity ρa ρb y * Real.log (annealedParticleFactor D τ pe t lam y))
      (Ioc 0 L) :=
    IntegrableOn.of_bound (by simp [Real.volume_Ioc])
      ((measurable_domainWallDensity ρa ρb).mul hm_log).aestronglyMeasurable
      (max |ρa| |ρb| * |lam|)
      (ae_restrict_of_forall_mem measurableSet_Ioc fun y hy => by
        rw [Real.norm_eq_abs, abs_mul, domainWallDensity_of_pos hy.1]
        exact mul_le_mul (le_max_right _ _) (hbdd_log y) (abs_nonneg _) (by positivity))
  rw [hunion, setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc hiL hiR]
  have hdL : ∫ y in Ioc (-L) 0,
      domainWallDensity ρa ρb y * Real.log (annealedParticleFactor D τ pe t lam y) =
      ρa * ∫ y in Ioc (-L) 0, Real.log (annealedParticleFactor D τ pe t lam y) := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioc fun y hy => by
      rw [domainWallDensity_of_nonpos hy.2]
  have hdR : ∫ y in Ioc 0 L,
      domainWallDensity ρa ρb y * Real.log (annealedParticleFactor D τ pe t lam y) =
      ρb * ∫ y in Ioc 0 L, Real.log (annealedParticleFactor D τ pe t lam y) := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioc fun y hy => by
      rw [domainWallDensity_of_pos hy.1]
  rw [hdL, hdR]; field_simp [hL.ne']

private lemma measurable_singleParticleFactor_uncurry {D τ t : ℝ}
    (hD : 0 < D) (hτ : 0 < τ) (pe : ℝ) (ht : 0 < t) (lam : ℝ) :
    Measurable (fun p : ℝ × ℝ => singleParticleFactor D τ pe t lam p.1 p.2) := by
  have heq : (fun p : ℝ × ℝ => singleParticleFactor D τ pe t lam p.1 p.2) = fun p =>
      if p.1 ≤ 0 then
        1 + (Real.exp lam - 1) / 2 *
          TauCeti.Real.erfc (-meanPos τ p.1 p.2 t / (√2 * quenchedStd D τ pe t))
      else
        1 + (Real.exp (-lam) - 1) / 2 *
          TauCeti.Real.erfc (meanPos τ p.1 p.2 t / (√2 * quenchedStd D τ pe t)) := by
    ext p; by_cases hp : p.1 ≤ 0
    · rw [ite_eq_left hp, singleParticleFactor_eq_of_nonpos hD hτ pe lam p.1 p.2 ht hp]
    · rw [ite_eq_right hp,
        singleParticleFactor_eq_of_pos hD hτ pe lam p.1 p.2 ht (lt_of_not_ge hp)]
  rw [heq]
  exact Measurable.ite (measurableSet_Iic.preimage measurable_fst)
    (by simp only [meanPos_apply]; fun_prop) (by simp only [meanPos_apply]; fun_prop)

private lemma singleParticleFactor_exp_bounds {D τ t : ℝ}
    (hD : 0 < D) (hτ : 0 < τ) (pe : ℝ) (ht : 0 < t) (lam y u : ℝ) :
    Real.exp (-|lam|) ≤ singleParticleFactor D τ pe t lam y u ∧
      singleParticleFactor D τ pe t lam y u ≤ Real.exp |lam| := by
  have hel : Real.exp (-|lam|) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg lam))
  have heu : 1 ≤ Real.exp |lam| := Real.one_le_exp (abs_nonneg lam)
  by_cases hy : y ≤ 0
  · rw [singleParticleFactor_eq_of_nonpos hD hτ pe lam y u ht hy]
    set p := TauCeti.Real.erfc (-meanPos τ y u t / (√2 * quenchedStd D τ pe t)) / 2
    have hp0 : 0 ≤ p := by
      dsimp [p]
      linarith [TauCeti.Real.erfc_pos (-meanPos τ y u t / (√2 * quenchedStd D τ pe t))]
    have hp1 : p ≤ 1 := by
      dsimp [p]
      linarith [TauCeti.Real.erfc_lt_two (-meanPos τ y u t / (√2 * quenchedStd D τ pe t))]
    have hconv : 1 + (Real.exp lam - 1) / 2 *
        TauCeti.Real.erfc (-meanPos τ y u t / (√2 * quenchedStd D τ pe t)) =
        (1 - p) * 1 + p * Real.exp lam := by dsimp [p]; ring
    rw [hconv]
    exact ⟨by nlinarith [Real.exp_le_exp.mpr (neg_abs_le lam)],
      by nlinarith [Real.exp_le_exp.mpr (le_abs_self lam)]⟩
  · have hy' : 0 < y := lt_of_not_ge hy
    rw [singleParticleFactor_eq_of_pos hD hτ pe lam y u ht hy']
    set p := TauCeti.Real.erfc (meanPos τ y u t / (√2 * quenchedStd D τ pe t)) / 2
    have hp0 : 0 ≤ p := by
      dsimp [p]
      linarith [TauCeti.Real.erfc_pos (meanPos τ y u t / (√2 * quenchedStd D τ pe t))]
    have hp1 : p ≤ 1 := by
      dsimp [p]
      linarith [TauCeti.Real.erfc_lt_two (meanPos τ y u t / (√2 * quenchedStd D τ pe t))]
    have hconv : 1 + (Real.exp (-lam) - 1) / 2 *
        TauCeti.Real.erfc (meanPos τ y u t / (√2 * quenchedStd D τ pe t)) =
        (1 - p) * 1 + p * Real.exp (-lam) := by dsimp [p]; ring
    rw [hconv]
    exact ⟨by
        nlinarith [Real.exp_le_exp.mpr (show -|lam| ≤ -lam by linarith [le_abs_self lam])],
      by nlinarith [Real.exp_le_exp.mpr (show -lam ≤ |lam| by linarith [neg_abs_le lam])]⟩

/-- Exact finite-box evaluation of `finiteBoxCgfQuQu`:
`\mu_{\mathrm{qu},\mathrm{qu}}^{(L)}(\lambda) =
\int_{-L}^L \rho_y \int p(u) \ln F_t(\lambda, y, u)\,du\,dy`
(`Main.tex` Eq. `eq: Q Q average`). -/
theorem finiteBoxCgfQuQu_eq {D τ pe ρa ρb t L : ℝ}
    (hD : 0 < D) (hτ : 0 < τ) (hpe : 0 < pe) (hρa : 0 ≤ ρa) (hρb : 0 ≤ ρb)
    (ht : 0 < t) (hL : 0 < L) (lam : ℝ) :
    finiteBoxCgfQuQu D τ pe ρa ρb t L lam =
      ∫ y in Ioc (-L) L, domainWallDensity ρa ρb y *
        ∫ u : ℝ, maxwellBoltzmannPDF D τ pe u *
          Real.log (singleParticleFactor D τ pe t lam y u) := by
  have := isProbabilityMeasure_unifLeft hL
  have := isProbabilityMeasure_unifRight hL
  rw [finiteBoxCgfQuQu]
  have hm_spf : Measurable (fun p : ℝ × ℝ =>
      Real.log (singleParticleFactor D τ pe t lam p.1 p.2)) :=
    (measurable_singleParticleFactor_uncurry hD hτ pe ht lam).log
  have hbdd_spf : ∀ y u : ℝ, |Real.log (singleParticleFactor D τ pe t lam y u)| ≤ |lam| := by
    intro y u
    have hlo := singleParticleFactor_exp_bounds hD hτ pe ht lam y u
    rw [abs_le]
    exact ⟨by simpa using Real.log_le_log (Real.exp_pos _) hlo.1,
      by simpa using Real.log_le_log (singleParticleFactor_pos hD hτ pe lam y u ht) hlo.2⟩
  let g : ℝ → ℝ := fun y =>
    ∫ u : ℝ, maxwellBoltzmannPDF D τ pe u * Real.log (singleParticleFactor D τ pe t lam y u)
  have hg_m : Measurable g := by
    have hmb_m : Measurable (fun p : ℝ × ℝ => maxwellBoltzmannPDF D τ pe p.2) := by
      simp_rw [maxwellBoltzmannPDF_apply]
      exact (measurable_gaussianPDFReal 0 _).comp measurable_snd
    exact (hmb_m.mul hm_spf).stronglyMeasurable.integral_prod_right'.measurable
  have hg_bdd : ∀ y : ℝ, |g y| ≤ |lam| := fun y => by
    dsimp only [g]
    rw [← Real.norm_eq_abs]
    have hmb_int : Integrable (maxwellBoltzmannPDF D τ pe) := by
      change Integrable (fun u => maxwellBoltzmannPDF D τ pe u)
      simp_rw [maxwellBoltzmannPDF_apply]; exact integrable_gaussianPDFReal 0 _
    have hmb_m1 : Measurable (maxwellBoltzmannPDF D τ pe) := by
      rw [funext (maxwellBoltzmannPDF_apply D τ pe)]; exact measurable_gaussianPDFReal 0 _
    calc ‖∫ u : ℝ, maxwellBoltzmannPDF D τ pe u *
            Real.log (singleParticleFactor D τ pe t lam y u)‖
        ≤ ∫ u : ℝ, ‖maxwellBoltzmannPDF D τ pe u *
            Real.log (singleParticleFactor D τ pe t lam y u)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ u : ℝ, maxwellBoltzmannPDF D τ pe u * |lam| := by
          refine integral_mono (hmb_int.mul_const |lam| |>.mono' ?_ ?_) (hmb_int.mul_const |lam|) ?_
          · exact ((hmb_m1.mul
              (hm_spf.comp (measurable_const.prodMk measurable_id))).norm).aestronglyMeasurable
          · exact ae_of_all _ fun u => by
              rw [Real.norm_of_nonneg (norm_nonneg _), Real.norm_eq_abs, abs_mul,
                abs_of_nonneg (maxwellBoltzmannPDF_nonneg D τ pe u)]
              exact mul_le_mul_of_nonneg_left (hbdd_spf y u) (maxwellBoltzmannPDF_nonneg D τ pe u)
          · exact fun u => by
              rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (maxwellBoltzmannPDF_nonneg D τ pe u)]
              exact mul_le_mul_of_nonneg_left (hbdd_spf y u) (maxwellBoltzmannPDF_nonneg D τ pe u)
      _ = |lam| := by rw [integral_mul_const, integral_maxwellBoltzmannPDF hD hτ hpe, one_mul]
  have hu_sum : ∀ (N : ℕ) (y : Fin N → ℝ),
      (∫ u : Fin N → ℝ, Real.log (∏ i : Fin N, singleParticleFactor D τ pe t lam (y i) (u i))
        ∂Measure.pi (fun _ => stationaryVelMeasure D τ pe)) =
      ∑ i : Fin N, g (y i) := fun N y => by
    have hlog_p : ∀ u : Fin N → ℝ,
        Real.log (∏ i : Fin N, singleParticleFactor D τ pe t lam (y i) (u i)) =
          ∑ i : Fin N, Real.log (singleParticleFactor D τ pe t lam (y i) (u i)) := fun u =>
      Real.log_prod fun i _ => (singleParticleFactor_pos hD hτ pe lam (y i) (u i) ht).ne'
    simp_rw [hlog_p]
    have hm_yi : ∀ i : Fin N, Measurable
        (fun u : ℝ => Real.log (singleParticleFactor D τ pe t lam (y i) u)) := fun i =>
      ((measurable_singleParticleFactor_uncurry hD hτ pe ht lam).comp
        (f := fun u : ℝ => (y i, u)) (measurable_const.prodMk measurable_id)).log
    have hi_c : ∀ i : Fin N, Integrable
        (fun u : Fin N → ℝ => Real.log (singleParticleFactor D τ pe t lam (y i) (u i)))
        (Measure.pi (fun _ => stationaryVelMeasure D τ pe)) := fun i =>
      MeasureTheory.integrable_comp_eval
        (μ := fun _ : Fin N => stationaryVelMeasure D τ pe) (i := i)
        (f := fun z : ℝ => Real.log (singleParticleFactor D τ pe t lam (y i) z))
        (Integrable.of_bound (hm_yi i).aestronglyMeasurable |lam|
          (ae_of_all (stationaryVelMeasure D τ pe) fun u =>
            (Real.norm_eq_abs _).trans_le (hbdd_spf (y i) u)))
    rw [integral_finsetSum Finset.univ fun i _ => hi_c i]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [MeasureTheory.integral_comp_eval
        (μ := fun _ : Fin N => stationaryVelMeasure D τ pe) (i := i)
        (f := fun z : ℝ => Real.log (singleParticleFactor D τ pe t lam (y i) z))
        (hm_yi i).aestronglyMeasurable,
      integral_stationaryVelMeasure_eq hD hτ hpe]
  simp_rw [hu_sum]
  have hy_sum : ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ] (N : ℕ),
      (∫ y : Fin N → ℝ, ∑ i : Fin N, g (y i) ∂Measure.pi (fun _ => μ)) =
      (N : ℝ) * ∫ y : ℝ, g y ∂μ := fun μ _ N => by
    have hi_c : ∀ i : Fin N, Integrable (fun y : Fin N → ℝ => g (y i))
        (Measure.pi (fun _ => μ)) := fun i =>
      MeasureTheory.integrable_comp_eval (i := i)
        (Integrable.of_bound hg_m.aestronglyMeasurable |lam|
          (ae_of_all _ fun y => (Real.norm_eq_abs _).trans_le (hg_bdd y)))
    rw [integral_finsetSum Finset.univ fun i _ => hi_c i]
    have hconst : ∀ i : Fin N,
        (∫ y : Fin N → ℝ, g (y i) ∂Measure.pi (fun _ => μ)) = ∫ y : ℝ, g y ∂μ := fun i =>
      MeasureTheory.integral_comp_eval (i := i) hg_m.aestronglyMeasurable
    simp_rw [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  simp_rw [hy_sum, integral_mul_const, integral_natCast_poissonMeasure,
    Real.coe_toNNReal _ (mul_nonneg hρa hL.le), Real.coe_toNNReal _ (mul_nonneg hρb hL.le)]
  rw [unifLeftMeasure, unifRightMeasure, integral_smul_measure, integral_smul_measure,
    ENNReal.toReal_ofReal (inv_nonneg.mpr hL.le), smul_eq_mul, smul_eq_mul]
  have hunion : Ioc (-L) L = Ioc (-L) 0 ∪ Ioc 0 L :=
    (Ioc_union_Ioc_eq_Ioc (by linarith) hL.le).symm
  have hiL : IntegrableOn (fun y : ℝ => domainWallDensity ρa ρb y * g y) (Ioc (-L) 0) :=
    IntegrableOn.of_bound (by simp [Real.volume_Ioc])
      ((measurable_domainWallDensity ρa ρb).mul hg_m).aestronglyMeasurable
      (max |ρa| |ρb| * |lam|)
      (ae_restrict_of_forall_mem measurableSet_Ioc fun y hy => by
        rw [Real.norm_eq_abs, abs_mul, domainWallDensity_of_nonpos hy.2]
        exact mul_le_mul (le_max_left _ _) (hg_bdd y) (abs_nonneg _) (by positivity))
  have hiR : IntegrableOn (fun y : ℝ => domainWallDensity ρa ρb y * g y) (Ioc 0 L) :=
    IntegrableOn.of_bound (by simp [Real.volume_Ioc])
      ((measurable_domainWallDensity ρa ρb).mul hg_m).aestronglyMeasurable
      (max |ρa| |ρb| * |lam|)
      (ae_restrict_of_forall_mem measurableSet_Ioc fun y hy => by
        rw [Real.norm_eq_abs, abs_mul, domainWallDensity_of_pos hy.1]
        exact mul_le_mul (le_max_right _ _) (hg_bdd y) (abs_nonneg _) (by positivity))
  rw [hunion, setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc hiL hiR]
  have hdL : ∫ y in Ioc (-L) 0, domainWallDensity ρa ρb y * g y =
      ρa * ∫ y in Ioc (-L) 0, g y := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioc fun y hy => by
      rw [domainWallDensity_of_nonpos hy.2]
  have hdR : ∫ y in Ioc 0 L, domainWallDensity ρa ρb y * g y =
      ρb * ∫ y in Ioc 0 L, g y := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioc fun y hy => by
      rw [domainWallDensity_of_pos hy.1]
  rw [hdL, hdR]; dsimp only [g]; field_simp [hL.ne']

/-- Exact finite-box evaluation of `finiteBoxCgfAnQu`:
`\mu_{\mathrm{an},\mathrm{qu}}^{(L)}(\lambda) =
\rho_a L \int p(u) \ln(1 + L^{-1}\int_{-L}^0 (F_t - 1))
+ \rho_b L \int p(u) \ln(1 + L^{-1}\int_0^L (F_t - 1))`. -/
theorem finiteBoxCgfAnQu_eq {D τ pe ρa ρb t L : ℝ}
    (hD : 0 < D) (hτ : 0 < τ) (hpe : 0 < pe) (hρa : 0 ≤ ρa) (hρb : 0 ≤ ρb)
    (ht : 0 < t) (hL : 0 < L) (lam : ℝ) :
    finiteBoxCgfAnQu D τ pe ρa ρb t L lam =
      ρa * L * (∫ u : ℝ, maxwellBoltzmannPDF D τ pe u *
          Real.log (L⁻¹ * ∫ y in Ioc (-L) 0, singleParticleFactor D τ pe t lam y u)) +
        ρb * L * (∫ u : ℝ, maxwellBoltzmannPDF D τ pe u *
          Real.log (L⁻¹ * ∫ y in Ioc 0 L, singleParticleFactor D τ pe t lam y u)) := by
  have := isProbabilityMeasure_unifLeft hL
  have := isProbabilityMeasure_unifRight hL
  rw [finiteBoxCgfAnQu]
  have hm_spf : Measurable (fun p : ℝ × ℝ => singleParticleFactor D τ pe t lam p.1 p.2) :=
    measurable_singleParticleFactor_uncurry hD hτ pe ht lam
  have hlo_hi : ∀ y u : ℝ, Real.exp (-|lam|) ≤ singleParticleFactor D τ pe t lam y u ∧
      singleParticleFactor D τ pe t lam y u ≤ Real.exp |lam| :=
    singleParticleFactor_exp_bounds hD hτ pe ht lam
  have havg_bounds : ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ] (u : ℝ),
      Real.exp (-|lam|) ≤ ∫ y : ℝ, singleParticleFactor D τ pe t lam y u ∂μ ∧
        (∫ y : ℝ, singleParticleFactor D τ pe t lam y u ∂μ) ≤ Real.exp |lam| := by
    intro μ _ u
    have hi : Integrable (fun y : ℝ => singleParticleFactor D τ pe t lam y u) μ :=
      Integrable.of_bound (hm_spf.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
        (Real.exp |lam|) (ae_of_all _ fun y => by
          rw [Real.norm_of_nonneg (singleParticleFactor_pos hD hτ pe lam y u ht).le]
          exact (hlo_hi y u).2)
    refine ⟨?_, ?_⟩
    · have hc : ∫ _ : ℝ, Real.exp (-|lam|) ∂μ = Real.exp (-|lam|) := by
        rw [integral_const, probReal_univ, one_smul]
      rw [← hc]
      exact integral_mono (integrable_const _) hi fun y => (hlo_hi y u).1
    · have hc : ∫ _ : ℝ, Real.exp |lam| ∂μ = Real.exp |lam| := by
        rw [integral_const, probReal_univ, one_smul]
      rw [← hc]
      exact integral_mono hi (integrable_const _) fun y => (hlo_hi y u).2
  have hbranch : ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ] [SigmaFinite μ] (r : ℝ≥0),
      (∫ N : ℕ,
        (∫ u : Fin N → ℝ,
          Real.log (∫ y : Fin N → ℝ,
            ∏ i : Fin N, singleParticleFactor D τ pe t lam (y i) (u i)
            ∂Measure.pi (fun _ => μ))
          ∂Measure.pi (fun _ => stationaryVelMeasure D τ pe))
        ∂poissonMeasure r) =
      (r : ℝ) * ∫ u : ℝ, maxwellBoltzmannPDF D τ pe u *
        Real.log (∫ y : ℝ, singleParticleFactor D τ pe t lam y u ∂μ) := by
    intro μ _ _ r
    let hlog : ℝ → ℝ := fun u =>
      Real.log (∫ y : ℝ, singleParticleFactor D τ pe t lam y u ∂μ)
    have hhlog_m : Measurable hlog :=
      ((hm_spf.stronglyMeasurable.integral_prod_left' (μ := μ)).measurable).log
    have hhlog_bdd : ∀ u : ℝ, |hlog u| ≤ |lam| := fun u => by
      obtain ⟨h1, h2⟩ := havg_bounds μ u
      rw [abs_le]
      exact ⟨by simpa using Real.log_le_log (Real.exp_pos _) h1,
        by simpa using Real.log_le_log (lt_of_lt_of_le (Real.exp_pos _) h1) h2⟩
    have hy_prod : ∀ (N : ℕ) (u : Fin N → ℝ),
        Real.log (∫ y : Fin N → ℝ, ∏ i : Fin N, singleParticleFactor D τ pe t lam (y i) (u i)
          ∂Measure.pi (fun _ => μ)) =
        ∑ i : Fin N, hlog (u i) := fun N u => by
      have hpi := MeasureTheory.integral_fintype_prod_eq_prod (μ := fun _ : Fin N => μ)
        (fun i y => singleParticleFactor D τ pe t lam y (u i))
      rw [hpi]
      exact Real.log_prod fun i _ =>
        (lt_of_lt_of_le (Real.exp_pos _) (havg_bounds μ (u i)).1).ne'
    simp_rw [hy_prod]
    have hu_int : ∀ N : ℕ,
        (∫ u : Fin N → ℝ, ∑ i : Fin N, hlog (u i)
          ∂Measure.pi (fun _ => stationaryVelMeasure D τ pe)) =
        (N : ℝ) * ∫ u : ℝ, hlog u ∂stationaryVelMeasure D τ pe := fun N => by
      have hi_c : ∀ i : Fin N, Integrable (fun u : Fin N → ℝ => hlog (u i))
          (Measure.pi (fun _ => stationaryVelMeasure D τ pe)) := fun i =>
        MeasureTheory.integrable_comp_eval (i := i)
          (Integrable.of_bound hhlog_m.aestronglyMeasurable |lam|
            (ae_of_all _ fun u => (Real.norm_eq_abs _).trans_le (hhlog_bdd u)))
      rw [integral_finsetSum Finset.univ fun i _ => hi_c i]
      have hconst : ∀ i : Fin N,
          (∫ u : Fin N → ℝ, hlog (u i) ∂Measure.pi (fun _ => stationaryVelMeasure D τ pe)) =
            ∫ u : ℝ, hlog u ∂stationaryVelMeasure D τ pe := fun i =>
        MeasureTheory.integral_comp_eval (i := i) hhlog_m.aestronglyMeasurable
      simp_rw [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    simp_rw [hu_int, integral_mul_const, integral_natCast_poissonMeasure,
      integral_stationaryVelMeasure_eq hD hτ hpe]
    dsimp only [hlog]
  rw [hbranch (unifLeftMeasure L) (Real.toNNReal (ρa * L)),
    hbranch (unifRightMeasure L) (Real.toNNReal (ρb * L)),
    Real.coe_toNNReal _ (mul_nonneg hρa hL.le), Real.coe_toNNReal _ (mul_nonneg hρb hL.le)]
  have hul : ∀ u : ℝ, (∫ y : ℝ, singleParticleFactor D τ pe t lam y u ∂unifLeftMeasure L) =
      L⁻¹ * ∫ y in Ioc (-L) 0, singleParticleFactor D τ pe t lam y u := fun u => by
    rw [unifLeftMeasure, integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr hL.le),
      smul_eq_mul]
  have hur : ∀ u : ℝ, (∫ y : ℝ, singleParticleFactor D τ pe t lam y u ∂unifRightMeasure L) =
      L⁻¹ * ∫ y in Ioc 0 L, singleParticleFactor D τ pe t lam y u := fun u => by
    rw [unifRightMeasure, integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr hL.le),
      smul_eq_mul]
  simp_rw [hul, hur]

private lemma tendsto_setIntegral_Ioc_neg_atTop {f : ℝ → ℝ} (hf : Integrable f volume) :
    Tendsto (fun L : ℝ => ∫ y in Ioc (-L) L, f y) atTop (𝓝 (∫ y : ℝ, f y)) := by
  have h1 : ∀ᶠ L : ℝ in atTop, ∫ y in Ioc (-L) L, f y =
      ∫ y : ℝ, (Ioc (-L) L).indicator f y :=
    Eventually.of_forall fun L => (integral_indicator measurableSet_Ioc).symm
  rw [tendsto_congr' h1]
  refine tendsto_integral_filter_of_dominated_convergence (fun y => ‖f y‖) ?_ ?_ hf.norm ?_
  · exact Eventually.of_forall fun L =>
      hf.aestronglyMeasurable.indicator measurableSet_Ioc
  · exact Eventually.of_forall fun L => ae_of_all _ fun y => norm_indicator_le_norm_self f y
  · refine ae_of_all _ fun y => tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop |y|] with L hL
    have hy : y ∈ Ioc (-L) L := ⟨by linarith [neg_abs_le y], by linarith [le_abs_self y]⟩
    exact (indicator_of_mem hy f).symm

/-- Thermodynamic limit `L \to +\infty` of `finiteBoxCgfAnAn` to `cgfAnAn`
(`Main.tex` Eq. `eq: annealed annealed average`). -/
theorem tendsto_finiteBoxCgfAnAn_atTop {D τ pe ρa ρb t : ℝ}
    (hD : 0 < D) (hτ : 0 < τ) (hpe : 0 < pe) (hρa : 0 ≤ ρa) (hρb : 0 ≤ ρb)
    (ht : 0 < t) (lam : ℝ) :
    Tendsto (fun L : ℝ => finiteBoxCgfAnAn D τ pe ρa ρb t L lam)
      atTop (𝓝 (cgfAnAn D τ pe ρa ρb t lam)) := by
  have hcpos : 0 < √2 * annealedStd D τ pe t := by
    have := annealedStd_pos hD hτ pe ht; positivity
  have hme : MeasurableEmbedding (fun y : ℝ => -y) :=
    (Homeomorph.neg ℝ).isClosedEmbedding.measurableEmbedding
  have hi_erfc : IntegrableOn (fun y : ℝ =>
      TauCeti.Real.erfc (y / (√2 * annealedStd D τ pe t))) (Ioi 0) := by
    have h1 : (fun y : ℝ => TauCeti.Real.erfc (y / (√2 * annealedStd D τ pe t))) =
        fun y => TauCeti.Real.erfc ((√2 * annealedStd D τ pe t)⁻¹ * y) :=
      funext fun y => congrArg TauCeti.Real.erfc (div_eq_inv_mul y _)
    rw [h1]
    refine ((integrable_exp_neg_mul_sq (sq_pos_of_pos (inv_pos.mpr hcpos))).integrableOn).mono'
      (TauCeti.Real.continuous_erfc.comp
        (continuous_const.mul continuous_id)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    rw [Real.norm_of_nonneg (TauCeti.Real.erfc_pos _).le]
    calc TauCeti.Real.erfc ((√2 * annealedStd D τ pe t)⁻¹ * y)
        ≤ Real.exp (-((√2 * annealedStd D τ pe t)⁻¹ * y) ^ 2) :=
          erfc_le_exp_neg_sq (mul_nonneg (inv_nonneg.mpr hcpos.le) (le_of_lt hy))
      _ = Real.exp (-((√2 * annealedStd D τ pe t)⁻¹) ^ 2 * y ^ 2) := by congr 1; ring
  have hfull_int : Integrable (fun y : ℝ =>
      domainWallDensity ρa ρb y * (annealedParticleFactor D τ pe t lam y - 1)) := by
    have hi_Ioi : IntegrableOn (fun y : ℝ =>
        domainWallDensity ρa ρb y * (annealedParticleFactor D τ pe t lam y - 1)) (Ioi 0) :=
      IntegrableOn.congr_fun (hi_erfc.const_mul (ρb * ((Real.exp (-lam) - 1) / 2))) (fun y hy => by
        rw [domainWallDensity_of_pos hy,
          annealedParticleFactor_eq_of_pos hD hτ pe lam y ht hy]; ring) measurableSet_Ioi
    have hi_Iic : IntegrableOn (fun y : ℝ =>
        domainWallDensity ρa ρb y * (annealedParticleFactor D τ pe t lam y - 1)) (Iic 0) := by
      have h2 : IntegrableOn (fun z : ℝ =>
          ρa * ((Real.exp lam - 1) / 2) *
            TauCeti.Real.erfc (z / (√2 * annealedStd D τ pe t))) (Ici 0) :=
        Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi (hi_erfc.const_mul _)
      have hmap : IntegrableOn (fun y : ℝ =>
          ρa * ((Real.exp lam - 1) / 2) *
            TauCeti.Real.erfc (-y / (√2 * annealedStd D τ pe t))) (Iic 0) := by
        rw [← Measure.map_neg_eq_self (volume : Measure ℝ), hme.integrableOn_map_iff]
        simpa only [Function.comp_def, neg_preimage, neg_Iic, neg_zero, neg_neg] using h2
      exact hmap.congr_fun (fun y hy => by
        rw [domainWallDensity_of_nonpos hy,
          annealedParticleFactor_eq_of_nonpos hD hτ pe lam y ht hy]; ring) measurableSet_Iic
    rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
    exact hi_Iic.union hi_Ioi
  rw [cgfAnAn_apply]
  refine (tendsto_setIntegral_Ioc_neg_atTop hfull_int).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
  exact (finiteBoxCgfAnAn_eq hD hτ hpe hρa hρb ht hL lam).symm

/-- Thermodynamic limit `L \to +\infty` of `finiteBoxCgfQuAn` to `cgfQuAn`
(`Main.tex` Eq. `eq: Q A average`). -/
theorem tendsto_finiteBoxCgfQuAn_atTop {D τ pe ρa ρb t : ℝ}
    (hD : 0 < D) (hτ : 0 < τ) (hpe : 0 < pe) (hρa : 0 ≤ ρa) (hρb : 0 ≤ ρb)
    (ht : 0 < t) (lam : ℝ) :
    Tendsto (fun L : ℝ => finiteBoxCgfQuAn D τ pe ρa ρb t L lam)
      atTop (𝓝 (cgfQuAn D τ pe ρa ρb t lam)) := by
  have hcpos : 0 < √2 * annealedStd D τ pe t := by
    have := annealedStd_pos hD hτ pe ht; positivity
  have hme : MeasurableEmbedding (fun y : ℝ => -y) :=
    (Homeomorph.neg ℝ).isClosedEmbedding.measurableEmbedding
  have hi_Ioi : IntegrableOn (fun y : ℝ =>
      domainWallDensity ρa ρb y * Real.log (annealedParticleFactor D τ pe t lam y)) (Ioi 0) := by
    have h1 := integrableOn_log_half_erfc_Ioi (-lam)
    have hsc : IntegrableOn (fun y : ℝ =>
        ρb * Real.log (1 + (Real.exp (-lam) - 1) / 2 *
          TauCeti.Real.erfc ((√2 * annealedStd D τ pe t)⁻¹ * y))) (Ioi 0) := by
      have hcomp := (integrable_indicator_iff measurableSet_Ioi).mpr (h1.const_mul ρb)
        |>.comp_mul_left' (inv_pos.mpr hcpos).ne'
      refine (integrable_indicator_iff measurableSet_Ioi).mp (hcomp.congr (ae_of_all _ fun y => ?_))
      dsimp only
      by_cases hy : 0 < y
      · have hy' : 0 < (√2 * annealedStd D τ pe t)⁻¹ * y := mul_pos (inv_pos.mpr hcpos) hy
        rw [indicator_of_mem (mem_Ioi.mpr hy), indicator_of_mem (mem_Ioi.mpr hy')]
      · have hy' : ¬ (0 < (√2 * annealedStd D τ pe t)⁻¹ * y) :=
          not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hcpos.le) (not_lt.mp hy))
        rw [indicator_of_notMem (mt mem_Ioi.mp hy), indicator_of_notMem (mt mem_Ioi.mp hy')]
    exact hsc.congr_fun (fun y hy => by
      dsimp only
      rw [domainWallDensity_of_pos hy,
        annealedParticleFactor_eq_of_pos hD hτ pe lam y ht hy, ← div_eq_inv_mul]) measurableSet_Ioi
  have hi_Iic : IntegrableOn (fun y : ℝ =>
      domainWallDensity ρa ρb y * Real.log (annealedParticleFactor D τ pe t lam y)) (Iic 0) := by
    have h1 := integrableOn_log_half_erfc_Ioi lam
    have hsc : IntegrableOn (fun z : ℝ =>
        ρa * Real.log (1 + (Real.exp lam - 1) / 2 *
          TauCeti.Real.erfc ((√2 * annealedStd D τ pe t)⁻¹ * z))) (Ioi 0) := by
      have hcomp := (integrable_indicator_iff measurableSet_Ioi).mpr (h1.const_mul ρa)
        |>.comp_mul_left' (inv_pos.mpr hcpos).ne'
      refine (integrable_indicator_iff measurableSet_Ioi).mp (hcomp.congr (ae_of_all _ fun z => ?_))
      dsimp only
      by_cases hz : 0 < z
      · have hz' : 0 < (√2 * annealedStd D τ pe t)⁻¹ * z := mul_pos (inv_pos.mpr hcpos) hz
        rw [indicator_of_mem (mem_Ioi.mpr hz), indicator_of_mem (mem_Ioi.mpr hz')]
      · have hz' : ¬ (0 < (√2 * annealedStd D τ pe t)⁻¹ * z) :=
          not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hcpos.le) (not_lt.mp hz))
        rw [indicator_of_notMem (mt mem_Ioi.mp hz), indicator_of_notMem (mt mem_Ioi.mp hz')]
    have h2 : IntegrableOn (fun z : ℝ =>
        ρa * Real.log (1 + (Real.exp lam - 1) / 2 *
          TauCeti.Real.erfc ((√2 * annealedStd D τ pe t)⁻¹ * z))) (Ici 0) :=
      Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi hsc
    have hmap : IntegrableOn (fun y : ℝ =>
        ρa * Real.log (1 + (Real.exp lam - 1) / 2 *
          TauCeti.Real.erfc ((√2 * annealedStd D τ pe t)⁻¹ * (-y)))) (Iic 0) := by
      rw [← Measure.map_neg_eq_self (volume : Measure ℝ), hme.integrableOn_map_iff]
      simpa only [Function.comp_def, neg_preimage, neg_Iic, neg_zero, neg_neg] using h2
    exact hmap.congr_fun (fun y hy => by
      dsimp only
      rw [domainWallDensity_of_nonpos hy,
        annealedParticleFactor_eq_of_nonpos hD hτ pe lam y ht hy,
        ← div_eq_inv_mul]) measurableSet_Iic
  have hfull_int : Integrable (fun y : ℝ =>
      domainWallDensity ρa ρb y * Real.log (annealedParticleFactor D τ pe t lam y)) := by
    rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
    exact hi_Iic.union hi_Ioi
  rw [cgfQuAn_apply]
  refine (tendsto_setIntegral_Ioc_neg_atTop hfull_int).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
  exact (finiteBoxCgfQuAn_eq hD hτ hpe hρa hρb ht hL lam).symm

/-- Thermodynamic limit `L \to +\infty` of `finiteBoxCgfQuQu` to `cgfQuQu`
(`Main.tex` Eq. `eq: Q Q average`). -/
theorem tendsto_finiteBoxCgfQuQu_atTop {D τ pe ρa ρb t : ℝ}
    (hD : 0 < D) (hτ : 0 < τ) (hpe : 0 < pe) (hρa : 0 ≤ ρa) (hρb : 0 ≤ ρb)
    (ht : 0 < t) (lam : ℝ) :
    Tendsto (fun L : ℝ => finiteBoxCgfQuQu D τ pe ρa ρb t L lam)
      atTop (𝓝 (cgfQuQu D τ pe ρa ρb t lam)) := by
  let H : ℝ × ℝ → ℝ := fun p =>
    domainWallDensity ρa ρb p.1 *
      (maxwellBoltzmannPDF D τ pe p.2 * Real.log (singleParticleFactor D τ pe t lam p.1 p.2))
  have hH_meas : Measurable H := by
    have hm1 : Measurable (fun p : ℝ × ℝ => domainWallDensity ρa ρb p.1) :=
      (measurable_domainWallDensity ρa ρb).comp measurable_fst
    have hm2 : Measurable (fun p : ℝ × ℝ => maxwellBoltzmannPDF D τ pe p.2) := by
      simp_rw [maxwellBoltzmannPDF_apply]
      exact (measurable_gaussianPDFReal 0 _).comp measurable_snd
    have hm3 : Measurable (fun p : ℝ × ℝ =>
        Real.log (singleParticleFactor D τ pe t lam p.1 p.2)) :=
      (measurable_singleParticleFactor_uncurry hD hτ pe ht lam).log
    exact hm1.mul (hm2.mul hm3)
  let m : ℝ := Real.exp (-|lam|)
  have hm_pos : 0 < m := Real.exp_pos _
  have hm_le1 : m ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg lam))
  have hspf_ge : ∀ y u : ℝ, m ≤ singleParticleFactor D τ pe t lam y u := fun y u =>
    (singleParticleFactor_exp_bounds hD hτ pe ht lam y u).1
  -- Dominate `‖H (y, u)‖` by `m⁻¹ * ‖two-time factor at (t, t+1, lam, 0) - 1‖`:
  have hprod_sub := integrable_prod_twoTimeQuenched_sub_one hD hτ hpe ht (lt_add_one t)
    (ρa := ρa) (ρb := ρb) lam 0
  have hswap_dom : Integrable (fun p : ℝ × ℝ =>
      m⁻¹ * ‖maxwellBoltzmannPDF D τ pe p.2 *
        (domainWallDensity ρa ρb p.1 *
          (twoTimeParticleFactor D τ pe t (t + 1) lam 0 p.1 p.2 - 1))‖)
      (volume.prod volume) :=
    (hprod_sub.norm.const_mul m⁻¹).swap
  have hH_prod : Integrable H (volume.prod volume) := by
    refine hswap_dom.mono' hH_meas.aestronglyMeasurable (ae_of_all _ fun p => ?_)
    dsimp only [H]
    rw [twoTimeParticleFactor_zero_right, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_mul, abs_mul, abs_mul, abs_mul,
      abs_of_nonneg (maxwellBoltzmannPDF_nonneg D τ pe p.2)]
    have hlog := abs_log_le_inv_mul_abs_sub_one hm_pos hm_le1 (hspf_ge p.1 p.2)
    calc |domainWallDensity ρa ρb p.1| *
          (maxwellBoltzmannPDF D τ pe p.2 *
            |Real.log (singleParticleFactor D τ pe t lam p.1 p.2)|)
        ≤ |domainWallDensity ρa ρb p.1| *
            (maxwellBoltzmannPDF D τ pe p.2 *
              (m⁻¹ * |singleParticleFactor D τ pe t lam p.1 p.2 - 1|)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hlog (maxwellBoltzmannPDF_nonneg D τ pe p.2))
            (abs_nonneg _)
      _ = m⁻¹ * (maxwellBoltzmannPDF D τ pe p.2 *
            (|domainWallDensity ρa ρb p.1| *
              |singleParticleFactor D τ pe t lam p.1 p.2 - 1|)) := by ring
  have hy_int : Integrable (fun y : ℝ => domainWallDensity ρa ρb y *
      ∫ u : ℝ, maxwellBoltzmannPDF D τ pe u *
        Real.log (singleParticleFactor D τ pe t lam y u)) := by
    refine hH_prod.integral_prod_left.congr (ae_of_all _ fun y => ?_)
    dsimp only [H]
    exact integral_const_mul _ _
  rw [cgfQuQu_apply]
  refine (tendsto_setIntegral_Ioc_neg_atTop hy_int).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
  exact (finiteBoxCgfQuQu_eq hD hτ hpe hρa hρb ht hL lam).symm

/-- Thermodynamic limit `L \to +\infty` of `finiteBoxCgfAnQu` to `cgfAnQu`
(`Main.tex` Eq. `eq: A Q average`). -/
theorem tendsto_finiteBoxCgfAnQu_atTop {D τ pe ρa ρb t : ℝ}
    (hD : 0 < D) (hτ : 0 < τ) (hpe : 0 < pe) (hρa : 0 ≤ ρa) (hρb : 0 ≤ ρb)
    (ht : 0 < t) (lam : ℝ) :
    Tendsto (fun L : ℝ => finiteBoxCgfAnQu D τ pe ρa ρb t L lam)
      atTop (𝓝 (cgfAnQu D τ pe ρa ρb t lam)) := by
  have hprod := integrable_prod_twoTimeQuenched_sub_one hD hτ hpe ht (lt_add_one t)
    (ρa := 1) (ρb := 1) lam 0
  have h1_prod : Integrable (fun p : ℝ × ℝ =>
      maxwellBoltzmannPDF D τ pe p.1 * |singleParticleFactor D τ pe t lam p.2 p.1 - 1|)
      (volume.prod volume) := by
    refine hprod.norm.congr (ae_of_all _ fun p => ?_)
    dsimp only [Function.uncurry]
    rw [twoTimeParticleFactor_zero_right, Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_nonneg (maxwellBoltzmannPDF_nonneg D τ pe p.1)]
    have hdw : |domainWallDensity 1 1 p.2| = 1 := by
      by_cases hp : p.2 ≤ 0
      · simp [domainWallDensity_of_nonpos hp]
      · simp [domainWallDensity_of_pos (lt_of_not_ge hp)]
    rw [hdw, one_mul]
  -- Helper for `L * log (1 + L⁻¹ * I_L(u)) → I_∞(u)`:
  let m : ℝ := Real.exp (-|lam|)
  have hm_pos : 0 < m := Real.exp_pos _
  have hm_spf : Measurable (fun p : ℝ × ℝ => singleParticleFactor D τ pe t lam p.1 p.2) :=
    measurable_singleParticleFactor_uncurry hD hτ pe ht lam
  have hspf_bounds : ∀ y u : ℝ, m ≤ singleParticleFactor D τ pe t lam y u ∧
      singleParticleFactor D τ pe t lam y u ≤ Real.exp |lam| :=
    singleParticleFactor_exp_bounds hD hτ pe ht lam
  have hlog_side : ∀ {S : ℝ → Set ℝ} {S_inf : Set ℝ},
      (∀ L > 0, MeasurableSet (S L) ∧ volume (S L) = ENNReal.ofReal L ∧ S L ⊆ S_inf) →
      MeasurableSet S_inf →
      (∀ y : ℝ, (∀ᶠ L in atTop, y ∈ S L) ↔ y ∈ S_inf) →
      Tendsto (fun L : ℝ => L * ∫ u : ℝ, maxwellBoltzmannPDF D τ pe u *
          Real.log (L⁻¹ * ∫ y in S L, singleParticleFactor D τ pe t lam y u))
        atTop (𝓝 (∫ u : ℝ, maxwellBoltzmannPDF D τ pe u *
          ∫ y in S_inf, (singleParticleFactor D τ pe t lam y u - 1))) := by
    intro S S_inf hS hS_inf hmem
    have hpull : ∀ᶠ L : ℝ in atTop,
        L * (∫ u : ℝ, maxwellBoltzmannPDF D τ pe u *
            Real.log (L⁻¹ * ∫ y in S L, singleParticleFactor D τ pe t lam y u)) =
          ∫ u : ℝ, maxwellBoltzmannPDF D τ pe u *
            (L * Real.log (L⁻¹ * ∫ y in S L, singleParticleFactor D τ pe t lam y u)) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with L _
      rw [← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun u => by dsimp only; ring)
    rw [tendsto_congr' hpull]
    let dom : ℝ → ℝ := fun u =>
      m⁻¹ * ∫ y : ℝ, maxwellBoltzmannPDF D τ pe u * |singleParticleFactor D τ pe t lam y u - 1|
    have hdom_int : Integrable dom volume := h1_prod.integral_prod_left.const_mul m⁻¹
    obtain ⟨hae_y, _⟩ := integrable_prod_iff h1_prod.aestronglyMeasurable |>.mp h1_prod
    refine tendsto_integral_filter_of_dominated_convergence dom ?_ ?_ hdom_int ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
      have hm_int : Measurable (fun u : ℝ =>
          ∫ y in S L, singleParticleFactor D τ pe t lam y u) :=
        (hm_spf.stronglyMeasurable.integral_prod_left' (μ := volume.restrict (S L))).measurable
      have hmb_m : Measurable (maxwellBoltzmannPDF D τ pe) := by
        rw [funext (maxwellBoltzmannPDF_apply D τ pe)]; exact measurable_gaussianPDFReal 0 _
      exact (hmb_m.mul (measurable_const.mul
        (measurable_const.mul hm_int).log)).aestronglyMeasurable
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
      filter_upwards [hae_y] with u hu_int
      obtain ⟨hSL_m, hSL_vol, _⟩ := hS L hL
      have hspf_SL : IntegrableOn (fun y : ℝ => singleParticleFactor D τ pe t lam y u) (S L) :=
        IntegrableOn.of_bound (by rw [hSL_vol]; exact ENNReal.ofReal_lt_top)
          (hm_spf.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
          (Real.exp |lam|)
          (ae_restrict_of_forall_mem hSL_m fun y _ => by
            rw [Real.norm_of_nonneg (singleParticleFactor_pos hD hτ pe lam y u ht).le]
            exact (hspf_bounds y u).2)
      have hc1_SL : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (S L) :=
        integrableOn_const (hs := by rw [hSL_vol]; exact ENNReal.ofReal_ne_top)
      have hmean_ge : m ≤ L⁻¹ * ∫ y in S L, singleParticleFactor D τ pe t lam y u := by
        have hm_SL : ∫ _ in S L, m = L * m := by
          rw [setIntegral_const, measureReal_def, hSL_vol, ENNReal.toReal_ofReal hL.le,
            smul_eq_mul]
        have hle := setIntegral_mono_on
          (integrableOn_const (hs := by rw [hSL_vol]; exact ENNReal.ofReal_ne_top))
          hspf_SL hSL_m fun y _ => (hspf_bounds y u).1
        rw [hm_SL] at hle
        calc m = L⁻¹ * (L * m) := by field_simp [hL.ne']
          _ ≤ L⁻¹ * ∫ y in S L, singleParticleFactor D τ pe t lam y u :=
            mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hL.le)
      have hsub1 : L⁻¹ * (∫ y in S L, singleParticleFactor D τ pe t lam y u) - 1 =
          L⁻¹ * ∫ y in S L, (singleParticleFactor D τ pe t lam y u - 1) := by
        have h1_val : ∫ _ in S L, (1 : ℝ) = L := by
          rw [setIntegral_const, measureReal_def, hSL_vol, ENNReal.toReal_ofReal hL.le,
            smul_eq_mul, mul_one]
        rw [integral_sub hspf_SL hc1_SL, h1_val, mul_sub, inv_mul_cancel₀ hL.ne']
      have hm_le1 : m ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg lam))
      have hlog_b := abs_log_le_inv_mul_abs_sub_one hm_pos hm_le1 hmean_ge
      rw [hsub1, abs_mul, abs_of_pos (inv_pos.mpr hL)] at hlog_b
      rw [Real.norm_eq_abs, abs_mul, abs_mul,
        abs_of_nonneg (maxwellBoltzmannPDF D τ pe u |> fun _ =>
          maxwellBoltzmannPDF_nonneg D τ pe u), abs_of_pos hL]
      have hmul_L : L * |Real.log (L⁻¹ * ∫ y in S L, singleParticleFactor D τ pe t lam y u)| ≤
          m⁻¹ * |∫ y in S L, (singleParticleFactor D τ pe t lam y u - 1)| := by
        calc L * |Real.log (L⁻¹ * ∫ y in S L, singleParticleFactor D τ pe t lam y u)|
            ≤ L * (m⁻¹ * (L⁻¹ * |∫ y in S L, (singleParticleFactor D τ pe t lam y u - 1)|)) :=
              mul_le_mul_of_nonneg_left hlog_b hL.le
          _ = m⁻¹ * |∫ y in S L, (singleParticleFactor D τ pe t lam y u - 1)| := by
              field_simp [hL.ne']
      have hint_abs : maxwellBoltzmannPDF D τ pe u *
          |∫ y in S L, (singleParticleFactor D τ pe t lam y u - 1)| ≤
          ∫ y : ℝ, maxwellBoltzmannPDF D τ pe u *
            |singleParticleFactor D τ pe t lam y u - 1| := by
        rw [← Real.norm_eq_abs]
        calc maxwellBoltzmannPDF D τ pe u *
              ‖∫ y in S L, (singleParticleFactor D τ pe t lam y u - 1)‖
            ≤ maxwellBoltzmannPDF D τ pe u *
                ∫ y in S L, ‖singleParticleFactor D τ pe t lam y u - 1‖ :=
              mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _)
                (maxwellBoltzmannPDF_nonneg D τ pe u)
          _ = ∫ y in S L, maxwellBoltzmannPDF D τ pe u *
                |singleParticleFactor D τ pe t lam y u - 1| := by
              rw [← integral_const_mul]; simp_rw [Real.norm_eq_abs]
          _ ≤ ∫ y : ℝ, maxwellBoltzmannPDF D τ pe u *
                |singleParticleFactor D τ pe t lam y u - 1| := by
              rw [← integral_indicator hSL_m]
              refine integral_mono (hu_int.indicator hSL_m) hu_int fun y => ?_
              by_cases hy : y ∈ S L
              · rw [indicator_of_mem hy]
              · rw [indicator_of_notMem hy]
                exact mul_nonneg (maxwellBoltzmannPDF_nonneg D τ pe u) (abs_nonneg _)
      dsimp only [dom]
      calc maxwellBoltzmannPDF D τ pe u *
            (L * |Real.log (L⁻¹ * ∫ y in S L, singleParticleFactor D τ pe t lam y u)|)
          ≤ maxwellBoltzmannPDF D τ pe u *
              (m⁻¹ * |∫ y in S L, (singleParticleFactor D τ pe t lam y u - 1)|) :=
            mul_le_mul_of_nonneg_left hmul_L (maxwellBoltzmannPDF_nonneg D τ pe u)
        _ = m⁻¹ * (maxwellBoltzmannPDF D τ pe u *
              |∫ y in S L, (singleParticleFactor D τ pe t lam y u - 1)|) := by ring
        _ ≤ m⁻¹ * ∫ y : ℝ, maxwellBoltzmannPDF D τ pe u *
              |singleParticleFactor D τ pe t lam y u - 1| :=
            mul_le_mul_of_nonneg_left hint_abs (inv_nonneg.mpr hm_pos.le)
    · filter_upwards [hae_y] with u hu_int
      by_cases hmb0 : maxwellBoltzmannPDF D τ pe u = 0
      · simp only [hmb0, zero_mul, tendsto_const_nhds_iff]
      have hmb_pos : 0 < maxwellBoltzmannPDF D τ pe u :=
        lt_of_le_of_ne (maxwellBoltzmannPDF_nonneg D τ pe u) (Ne.symm hmb0)
      have hsub_int : Integrable (fun y : ℝ => singleParticleFactor D τ pe t lam y u - 1) := by
        have h1 := hu_int.const_mul (maxwellBoltzmannPDF D τ pe u)⁻¹
        have hnorm_int : Integrable (fun y : ℝ => |singleParticleFactor D τ pe t lam y u - 1|) :=
          h1.congr (ae_of_all _ fun y => by
            dsimp only; field_simp [hmb_pos.ne'])
        refine hnorm_int.mono'
          ((hm_spf.comp (measurable_id.prodMk measurable_const)).sub
            measurable_const).aestronglyMeasurable
          (ae_of_all _ fun y => by simp [Real.norm_eq_abs])
      -- `∫_{S L} (F - 1) → ∫_{S_inf} (F - 1)`:
      have hIL_lim : Tendsto (fun L : ℝ => ∫ y in S L, (singleParticleFactor D τ pe t lam y u - 1))
          atTop (𝓝 (∫ y in S_inf, (singleParticleFactor D τ pe t lam y u - 1))) := by
        have h1 : ∀ᶠ L : ℝ in atTop, ∫ y in S L, (singleParticleFactor D τ pe t lam y u - 1) =
            ∫ y : ℝ, (S L).indicator (fun y => singleParticleFactor D τ pe t lam y u - 1) y := by
          filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
          exact (integral_indicator (hS L hL).1).symm
        rw [tendsto_congr' h1, ← integral_indicator hS_inf]
        refine tendsto_integral_filter_of_dominated_convergence
          (fun y => ‖singleParticleFactor D τ pe t lam y u - 1‖) ?_ ?_ hsub_int.norm ?_
        · filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
          exact hsub_int.aestronglyMeasurable.indicator (hS L hL).1
        · filter_upwards [eventually_gt_atTop (0 : ℝ)] with L _
          exact ae_of_all _ fun y => norm_indicator_le_norm_self _ y
        · refine ae_of_all _ fun y => ?_
          by_cases hy : y ∈ S_inf
          · rw [indicator_of_mem hy]
            refine tendsto_const_nhds.congr' ?_
            filter_upwards [(hmem y).mpr hy] with L hLy
            exact (indicator_of_mem hLy (fun y => singleParticleFactor D τ pe t lam y u - 1)).symm
          · rw [indicator_of_notMem hy]
            refine tendsto_const_nhds.congr' ?_
            filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
            have hny : y ∉ S L := fun hLy => hy ((hS L hL).2.2 hLy)
            exact (indicator_of_notMem hny
              (fun y => singleParticleFactor D τ pe t lam y u - 1)).symm
      -- Since `L⁻¹ * I_L → 0` and `HasDerivAt (log (1 + ·)) 1 0`, `L * log(1 + L⁻¹ * I_L) → I_∞`:
      set I_inf := ∫ y in S_inf, (singleParticleFactor D τ pe t lam y u - 1)
      have hx_zero : Tendsto (fun L : ℝ =>
          L⁻¹ * ∫ y in S L, (singleParticleFactor D τ pe t lam y u - 1)) atTop (𝓝 0) := by
        simpa using tendsto_inv_atTop_zero.mul hIL_lim
      have hlog_deriv : Tendsto (fun x : ℝ => x⁻¹ * Real.log (1 + x)) (𝓝[≠] 0) (𝓝 1) := by
        have hd : HasDerivAt (fun x : ℝ => Real.log (1 + x)) 1 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).const_add 1).log (by norm_num)
        simpa [sub_zero] using hd.tendsto_slope_zero
      have hratio_one : Tendsto (fun L : ℝ =>
          let x := L⁻¹ * ∫ y in S L, (singleParticleFactor D τ pe t lam y u - 1)
          if x = 0 then (1 : ℝ) else Real.log (1 + x) / x) atTop (𝓝 1) := by
        rw [Metric.tendsto_nhds]
        intro ε hε
        have hnhds : {x : ℝ | x = 0 ∨ dist (x⁻¹ * Real.log (1 + x)) 1 < ε} ∈ 𝓝 (0 : ℝ) := by
          rw [Metric.tendsto_nhdsWithin_nhds] at hlog_deriv
          obtain ⟨δ, hδ, hball⟩ := hlog_deriv ε hε
          filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with x hx
          by_cases hx0 : x = 0
          · exact Or.inl hx0
          · exact Or.inr (hball hx0 hx)
        filter_upwards [hx_zero.eventually hnhds] with L hL
        dsimp only
        rcases hL with hx0 | hlt
        · simp [hx0, hε]
        · by_cases hx0 : L⁻¹ * (∫ y in S L, (singleParticleFactor D τ pe t lam y u - 1)) = 0
          · simp [hx0, hε]
          · rw [ite_eq_right hx0, div_eq_inv_mul]; exact hlt
      have hprod_lim := hratio_one.mul hIL_lim
      rw [one_mul] at hprod_lim
      refine (hprod_lim.const_mul (maxwellBoltzmannPDF D τ pe u)).congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
      obtain ⟨hSL_m, hSL_vol, _⟩ := hS L hL
      have hspf_SL : IntegrableOn (fun y : ℝ => singleParticleFactor D τ pe t lam y u) (S L) :=
        IntegrableOn.of_bound (by rw [hSL_vol]; exact ENNReal.ofReal_lt_top)
          (hm_spf.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
          (Real.exp |lam|)
          (ae_restrict_of_forall_mem hSL_m fun y _ => by
            rw [Real.norm_of_nonneg (singleParticleFactor_pos hD hτ pe lam y u ht).le]
            exact (hspf_bounds y u).2)
      have hc1_SL : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (S L) :=
        integrableOn_const (hs := by rw [hSL_vol]; exact ENNReal.ofReal_ne_top)
      have hmean_eq : L⁻¹ * (∫ y in S L, singleParticleFactor D τ pe t lam y u) =
          1 + L⁻¹ * ∫ y in S L, (singleParticleFactor D τ pe t lam y u - 1) := by
        have h1_val : ∫ _ in S L, (1 : ℝ) = L := by
          rw [setIntegral_const, measureReal_def, hSL_vol, ENNReal.toReal_ofReal hL.le,
            smul_eq_mul, mul_one]
        rw [integral_sub hspf_SL hc1_SL, h1_val, mul_sub, inv_mul_cancel₀ hL.ne']; ring
      dsimp only
      congr 1
      rw [hmean_eq]
      set IL := ∫ y in S L, (singleParticleFactor D τ pe t lam y u - 1)
      by_cases hx0 : L⁻¹ * IL = 0
      · have hIL0 : IL = 0 := (mul_eq_zero.mp hx0).resolve_left (inv_ne_zero hL.ne')
        simp only [hIL0, mul_zero, add_zero, Real.log_one]
      · rw [ite_eq_right hx0]
        field_simp [hL.ne', (mul_ne_zero_iff.mp hx0).2]
  have hleft := hlog_side (S := fun L => Ioc (-L) 0) (S_inf := Iic 0)
    (fun L hL => ⟨measurableSet_Ioc, by
      rw [Real.volume_Ioc, sub_neg_eq_add, zero_add], fun y hy => hy.2⟩)
    measurableSet_Iic
    (fun y => ⟨fun h => by obtain ⟨L, hL⟩ := h.exists; exact hL.2,
      fun hy => by
        filter_upwards [eventually_gt_atTop (-y)] with L hL
        exact ⟨by linarith, hy⟩⟩)
  have hright := hlog_side (S := fun L => Ioc 0 L) (S_inf := Ioi 0)
    (fun L hL => ⟨measurableSet_Ioc, by
      rw [Real.volume_Ioc, sub_zero], fun y hy => hy.1⟩)
    measurableSet_Ioi
    (fun y => ⟨fun h => by obtain ⟨L, hL⟩ := h.exists; exact hL.1,
      fun hy => by
        filter_upwards [eventually_ge_atTop y] with L hL
        exact ⟨hy, hL⟩⟩)
  have hcomb := (hleft.const_mul ρa).add (hright.const_mul ρb)
  have hgoal_eq : ρa * (∫ u : ℝ, maxwellBoltzmannPDF D τ pe u *
        ∫ y in Iic (0 : ℝ), (singleParticleFactor D τ pe t lam y u - 1)) +
      ρb * (∫ u : ℝ, maxwellBoltzmannPDF D τ pe u *
        ∫ y in Ioi (0 : ℝ), (singleParticleFactor D τ pe t lam y u - 1)) =
      cgfAnQu D τ pe ρa ρb t lam := by
    rw [cgfAnQu_apply]
    obtain ⟨hae_y, _⟩ := integrable_prod_iff h1_prod.aestronglyMeasurable |>.mp h1_prod
    have hbranch_int : ∀ (s : Set ℝ), MeasurableSet s →
        Integrable (fun u : ℝ => maxwellBoltzmannPDF D τ pe u *
          ∫ y in s, (singleParticleFactor D τ pe t lam y u - 1)) := fun s hs => by
      refine h1_prod.integral_prod_left.mono' ?_ ?_
      · have hm_int : Measurable (fun u : ℝ =>
            ∫ y in s, (singleParticleFactor D τ pe t lam y u - 1)) :=
          ((hm_spf.sub measurable_const).stronglyMeasurable.integral_prod_left'
            (μ := volume.restrict s)).measurable
        have hmb_m : Measurable (maxwellBoltzmannPDF D τ pe) := by
          rw [funext (maxwellBoltzmannPDF_apply D τ pe)]; exact measurable_gaussianPDFReal 0 _
        exact (hmb_m.mul hm_int).aestronglyMeasurable
      · filter_upwards [hae_y] with u hu_int
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (maxwellBoltzmannPDF_nonneg D τ pe u),
          ← Real.norm_eq_abs]
        calc maxwellBoltzmannPDF D τ pe u *
              ‖∫ y in s, (singleParticleFactor D τ pe t lam y u - 1)‖
            ≤ maxwellBoltzmannPDF D τ pe u *
                ∫ y in s, ‖singleParticleFactor D τ pe t lam y u - 1‖ :=
              mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _)
                (maxwellBoltzmannPDF_nonneg D τ pe u)
          _ = ∫ y in s, maxwellBoltzmannPDF D τ pe u *
                |singleParticleFactor D τ pe t lam y u - 1| := by
              rw [← integral_const_mul]; simp_rw [Real.norm_eq_abs]
          _ ≤ ∫ y : ℝ, maxwellBoltzmannPDF D τ pe u *
                |singleParticleFactor D τ pe t lam y u - 1| := by
              rw [← integral_indicator hs]
              refine integral_mono (hu_int.indicator hs) hu_int fun y => ?_
              by_cases hy : y ∈ s
              · rw [indicator_of_mem hy]
              · rw [indicator_of_notMem hy]
                exact mul_nonneg (maxwellBoltzmannPDF_nonneg D τ pe u) (abs_nonneg _)
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add ((hbranch_int (Iic 0) measurableSet_Iic).const_mul ρa)
        ((hbranch_int (Ioi 0) measurableSet_Ioi).const_mul ρb)]
    refine integral_congr_ae (hae_y.mono fun u hu_int => ?_)
    dsimp only
    by_cases hmb0 : maxwellBoltzmannPDF D τ pe u = 0
    · simp only [hmb0, zero_mul, mul_zero, add_zero]
    have hmb_pos : 0 < maxwellBoltzmannPDF D τ pe u :=
      lt_of_le_of_ne (maxwellBoltzmannPDF_nonneg D τ pe u) (Ne.symm hmb0)
    have hsub_int : Integrable (fun y : ℝ => singleParticleFactor D τ pe t lam y u - 1) := by
      have h1 := hu_int.const_mul (maxwellBoltzmannPDF D τ pe u)⁻¹
      have hnorm_int : Integrable (fun y : ℝ => |singleParticleFactor D τ pe t lam y u - 1|) :=
        h1.congr (ae_of_all _ fun y => by dsimp only; field_simp [hmb_pos.ne'])
      refine hnorm_int.mono'
        ((hm_spf.comp (measurable_id.prodMk measurable_const)).sub
          measurable_const).aestronglyMeasurable
        (ae_of_all _ fun y => by simp [Real.norm_eq_abs])
    have hi_dwL : IntegrableOn (fun y : ℝ => domainWallDensity ρa ρb y *
        (singleParticleFactor D τ pe t lam y u - 1)) (Iic 0) :=
      IntegrableOn.congr_fun (hsub_int.integrableOn.const_mul ρa)
        (fun y hy => by rw [domainWallDensity_of_nonpos hy]) measurableSet_Iic
    have hi_dwR : IntegrableOn (fun y : ℝ => domainWallDensity ρa ρb y *
        (singleParticleFactor D τ pe t lam y u - 1)) (Ioi 0) :=
      IntegrableOn.congr_fun (hsub_int.integrableOn.const_mul ρb)
        (fun y hy => by rw [domainWallDensity_of_pos hy]) measurableSet_Ioi
    rw [← intervalIntegral.integral_Iic_add_Ioi hi_dwL hi_dwR]
    have hdL : ∫ y in Iic (0 : ℝ), domainWallDensity ρa ρb y *
        (singleParticleFactor D τ pe t lam y u - 1) =
        ρa * ∫ y in Iic (0 : ℝ), (singleParticleFactor D τ pe t lam y u - 1) := by
      rw [← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Iic fun y hy => by
        rw [domainWallDensity_of_nonpos hy]
    have hdR : ∫ y in Ioi (0 : ℝ), domainWallDensity ρa ρb y *
        (singleParticleFactor D τ pe t lam y u - 1) =
        ρb * ∫ y in Ioi (0 : ℝ), (singleParticleFactor D τ pe t lam y u - 1) := by
      rw [← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioi fun y hy => by
        rw [domainWallDensity_of_pos hy]
    rw [hdL, hdR]; ring
  rw [hgoal_eq] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
  rw [finiteBoxCgfAnQu_eq hD hτ hpe hρa hρb ht hL lam]; ring


end FiniteBoxEnsembles

end Papers.arxiv_2608_25916
