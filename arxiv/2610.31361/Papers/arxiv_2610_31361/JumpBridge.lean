module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abdallah BenAbdallah, Mohsen Dlala,
   "Gradient Discrete Schrodinger Bridge Matching for Peptide Generation", arXiv:2610.31361,
   https://arxiv.org/abs/2610.31361. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Measure.Tilted
public import Papers.arxiv_2610_31361.JumpProcess
public import Papers.arxiv_2610_31361.PerStateAction
public import TauCeti.InformationTheory.KullbackLeibler.ChangeOfReference
public import TauCeti.InformationTheory.KullbackLeibler.Variational
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-!
# Controlled Jump Bridges, Path-Space Girsanov Formula, and KL Identities

This module builds on `JumpProcess.lean` and `PerStateAction.lean` to formalize exponentially
controlled continuous-time jump processes, the path-space Girsanov Radon–Nikodym identity, the
jump-measure compensation formula, and forward and reverse path-space Kullback–Leibler identities
for `arXiv:2610.31361` (`arXiv:2610.31361v1`) under standard Lean axioms. Doob's `h`-transform
and the Gibbs–Doob variational principle are formalized in `DoobJumpBridge.lean`.

## Main declarations

* `IsBoundedControl`, `controlledRates`, `isBoundedJumpRate_controlledRates`,
  `girsanovLogDensity`, `girsanovLogDensity_eq_pathLeftStateAt`,
  `rnDeriv_jumpPathLaw_controlledRates`, `absolutelyContinuous_jumpPathLaw_controlledRates`:
  exponentially controlled jump rates and exact path-space Girsanov Radon–Nikodym density.
* `integral_sum_jumps_eq_integral_compensator`, `klDiv_jumpPathLaw_controlledRates`,
  `toReal_klDiv_jumpPathLaw_controlledRates`, `klDiv_jumpPathLaw_reverse_controlledRates`,
  `toReal_klDiv_jumpPathLaw_reverse_controlledRates`,
  `toReal_klDiv_jumpPathLaw_eq_perStateForwardAction`,
  `toReal_klDiv_jumpPathLaw_reverse_eq_perStateReverseAction`:
  jump-measure compensation formula and forward/reverse path-space KL divergences
  (`InformationTheory.klDiv`) expressed via `PerStateAction.forwardKernel`,
  `PerStateAction.reverseKernel`, `PerStateAction.perStateForwardAction`, and
  `PerStateAction.perStateReverseAction`.

## Source correspondence

* `\label{fact:girsanov}`, `\label{eq:compens}`:
  `controlledRates`, `girsanovLogDensity`, `rnDeriv_jumpPathLaw_controlledRates`,
  `integral_sum_jumps_eq_integral_compensator`, `klDiv_jumpPathLaw_controlledRates`,
  `klDiv_jumpPathLaw_reverse_controlledRates`,
  `toReal_klDiv_jumpPathLaw_eq_perStateForwardAction`,
  `toReal_klDiv_jumpPathLaw_reverse_eq_perStateReverseAction`.
-/

public section

noncomputable section

open MeasureTheory Real InformationTheory Filter Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2610_31361

/-! ### Controlled jump rates, Girsanov Radon–Nikodym density, compensation, and KL -/

/-- Bounded measurable edge control `u` on `[0, T]`. -/
structure IsBoundedControl {X : Type*} (u : ℝ → X → X → ℝ) (T : ℝ) : Prop where
  measurable_control : ∀ x y, Measurable (fun t ↦ u t x y)
  bounded : ∃ U ≥ 0, ∀ t ∈ Set.Icc 0 T, ∀ x y, |u t x y| ≤ U

/-- Exponentially tilted jump rate kernel `R^u_t(x, y) = R^0_t(x, y) exp(u_t(x, y))` off the
diagonal, and `0` on `x = y`. -/
def controlledRates {X : Type*} [DecidableEq X] (R0 u : ℝ → X → X → ℝ) (t : ℝ) (x y : X) : ℝ :=
  if x = y then 0 else R0 t x y * Real.exp (u t x y)

theorem controlledRates_def {X : Type*} [DecidableEq X] (R0 u : ℝ → X → X → ℝ)
    (t : ℝ) (x y : X) :
    controlledRates R0 u t x y = if x = y then 0 else R0 t x y * Real.exp (u t x y) := by rfl

theorem controlledRates_eq_mul_exp {X : Type*} [DecidableEq X] {R0 : ℝ → X → X → ℝ} {T : ℝ}
    (hR0 : IsBoundedJumpRate R0 T) (u : ℝ → X → X → ℝ) {t : ℝ} (ht : t ∈ Set.Icc 0 T)
    (x y : X) : controlledRates R0 u t x y = R0 t x y * Real.exp (u t x y) := by
  by_cases hxy : x = y
  · subst hxy; simp [controlledRates, hR0.diag_zero t ht x]
  · simp [controlledRates, hxy]

theorem isBoundedJumpRate_controlledRates {X : Type*} [DecidableEq X]
    {R0 u : ℝ → X → X → ℝ} {T : ℝ} (hR0 : IsBoundedJumpRate R0 T)
    (hu_meas : ∀ x y, Measurable (fun t ↦ u t x y))
    (hu_bdd : ∃ U ≥ 0, ∀ t ∈ Set.Icc 0 T, ∀ x y, |u t x y| ≤ U) :
    IsBoundedJumpRate (controlledRates R0 u) T := by
  obtain ⟨M, hM0, hM⟩ := hR0.bounded
  obtain ⟨U, _, hU⟩ := hu_bdd
  refine ⟨hR0.nonneg_horizon, fun x y ↦ ?_, fun t ht x y ↦ ?_,
    fun t _ x ↦ by simp [controlledRates],
    ⟨M * Real.exp U, mul_nonneg hM0 (Real.exp_pos _).le, fun t ht x y ↦ ?_⟩⟩
  · by_cases hxy : x = y
    · simp [controlledRates, hxy]
    · simp only [controlledRates, hxy, ↓reduceIte]
      exact (hR0.measurable_rate x y).mul (hu_meas x y).exp
  · rw [controlledRates_eq_mul_exp hR0 u ht]
    exact mul_nonneg (hR0.rate_nonneg t ht x y) (Real.exp_pos _).le
  · rw [controlledRates_eq_mul_exp hR0 u ht]
    exact mul_le_mul (hM t ht x y) (Real.exp_le_exp.2 ((le_abs_self _).trans (hU t ht x y)))
      (Real.exp_pos _).le hM0

/-- Pathwise Girsanov log-density of `ℙ_u` with respect to `ℙ_0` on `[0, T]`. -/
def girsanovLogDensity {X : Type*} [Fintype X] (R0 u : ℝ → X → X → ℝ) (T : ℝ)
    (γ : JumpPath X) : ℝ :=
  (∑ k : Fin γ.1, u (γ.2.1 k) (γ.2.2 k.castSucc) (γ.2.2 k.succ)) -
    ∫ t in 0..T, ∑ y : X, R0 t (pathStateAt γ t) y * (Real.exp (u t (pathStateAt γ t) y) - 1)

theorem girsanovLogDensity_def {X : Type*} [Fintype X] (R0 u : ℝ → X → X → ℝ) (T : ℝ)
    (γ : JumpPath X) :
    girsanovLogDensity R0 u T γ =
      (∑ k : Fin γ.1, u (γ.2.1 k) (γ.2.2 k.castSucc) (γ.2.2 k.succ)) -
        ∫ t in 0..T, ∑ y : X,
          R0 t (pathStateAt γ t) y * (Real.exp (u t (pathStateAt γ t) y) - 1) := by rfl

/-- Along any ordered jump trajectory, the jump sum in `girsanovLogDensity` evaluates `u` on the
left-limit and right-continuous trajectory states `(X_{t_k-}, X_{t_k})`. -/
theorem girsanovLogDensity_eq_pathLeftStateAt {X : Type*} [Fintype X]
    (R0 u : ℝ → X → X → ℝ) (T : ℝ) {n : ℕ} {τ : Fin n → ℝ}
    (hτ : τ ∈ orderedJumpTimes n T) (xs : Fin (n + 1) → X) :
    girsanovLogDensity R0 u T ⟨n, (τ, xs)⟩ =
      (∑ k : Fin n, u (τ k) (pathLeftStateAt ⟨n, (τ, xs)⟩ (τ k))
        (pathStateAt ⟨n, (τ, xs)⟩ (τ k))) -
        ∫ t in 0..T, ∑ y : X, R0 t (pathStateAt ⟨n, (τ, xs)⟩ t) y *
          (Real.exp (u t (pathStateAt ⟨n, (τ, xs)⟩ t) y) - 1) := by
  simp only [girsanovLogDensity_def, sub_left_inj]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [pathLeftStateAt_jumpTime xs (mem_orderedJumpTimesOn.1 hτ).2 k,
    pathStateAt_jumpTime xs (mem_orderedJumpTimesOn.1 hτ).2 k]

theorem measurable_girsanovLogDensity {X : Type*} [Fintype X] [MeasurableSpace X]
    [DiscreteMeasurableSpace X] {R0 u : ℝ → X → X → ℝ}
    (hR0 : ∀ x y, Measurable (fun t ↦ R0 t x y)) (hu : ∀ x y, Measurable (fun t ↦ u t x y))
    (T : ℝ) : Measurable (girsanovLogDensity R0 u T) :=
  (measurable_edgeSum hu).sub <| measurable_intervalIntegral_pathStateAt
    (fun x ↦ Finset.measurable_sum Finset.univ fun y _ ↦ (hR0 x y).mul ((hu x y).exp.sub_const 1))
    0 T

private theorem pathLikelihood_controlledRates_eq {X : Type*} [Fintype X] [DecidableEq X]
    {R0 u : ℝ → X → X → ℝ} {T : ℝ} (hR0 : IsBoundedJumpRate R0 T)
    (hu_meas : ∀ x y, Measurable (fun t ↦ u t x y))
    (hu_bdd : ∃ U ≥ 0, ∀ t ∈ Set.Icc 0 T, ∀ x y, |u t x y| ≤ U)
    {x₀ : X} {n : ℕ} {τ : Fin n → ℝ} (hτ : τ ∈ orderedJumpTimes n T)
    {xs : Fin (n + 1) → X} (hxs : xs ∈ validJumpStatesFinset x₀ n) :
    pathLikelihood (controlledRates R0 u) T ⟨n, (τ, xs)⟩ =
      pathLikelihood R0 T ⟨n, (τ, xs)⟩ * Real.exp (girsanovLogDensity R0 u T ⟨n, (τ, xs)⟩) := by
  have hRu := isBoundedJumpRate_controlledRates hR0 hu_meas hu_bdd
  have hprod : (∏ k : Fin n, controlledRates R0 u (τ k) (xs k.castSucc) (xs k.succ)) =
      (∏ k : Fin n, R0 (τ k) (xs k.castSucc) (xs k.succ)) *
        Real.exp (∑ k : Fin n, u (τ k) (xs k.castSucc) (xs k.succ)) := by
    rw [Real.exp_sum, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun k _ ↦ by
      simp [controlledRates, (mem_validJumpStatesFinset.1 hxs).2 k]
  have hint_diff : (∫ t in 0..T, totalOutRate (controlledRates R0 u) t
        (pathStateAt ⟨n, (τ, xs)⟩ t)) -
      (∫ t in 0..T, totalOutRate R0 t (pathStateAt ⟨n, (τ, xs)⟩ t)) =
      ∫ t in 0..T, ∑ y : X, R0 t (pathStateAt ⟨n, (τ, xs)⟩ t) y *
        (Real.exp (u t (pathStateAt ⟨n, (τ, xs)⟩ t) y) - 1) := by
    obtain ⟨M, hM0, hM⟩ := hR0.bounded
    obtain ⟨U, _, hU⟩ := hu_bdd
    have hg_int (x : X) : IntervalIntegrable
        (fun t ↦ ∑ y : X, R0 t x y * (Real.exp (u t x y) - 1)) volume 0 T :=
      intervalIntegrable_of_measurable_bounded
        (Finset.measurable_sum Finset.univ fun y _ ↦
          (hR0.measurable_rate x y).mul ((hu_meas x y).exp.sub_const 1))
        ⟨le_rfl, hR0.nonneg_horizon⟩ ⟨hR0.nonneg_horizon, le_rfl⟩
        (B := (Fintype.card X : ℝ) * (M * (Real.exp U + 1))) fun t ht ↦ by
          calc |∑ y : X, R0 t x y * (Real.exp (u t x y) - 1)|
              ≤ ∑ y : X, |R0 t x y * (Real.exp (u t x y) - 1)| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _y : X, M * (Real.exp U + 1) := Finset.sum_le_sum fun y _ ↦ by
                rw [abs_mul, abs_of_nonneg (hR0.rate_nonneg t ht x y)]
                have heu : Real.exp (u t x y) ≤ Real.exp U :=
                  Real.exp_le_exp.2 ((le_abs_self _).trans (hU t ht x y))
                exact mul_le_mul (hM t ht x y)
                  ((abs_sub _ _).trans (by rw [abs_of_pos (Real.exp_pos _), abs_one]; linarith))
                  (abs_nonneg _) hM0
            _ = (Fintype.card X : ℝ) * (M * (Real.exp U + 1)) := by simp
    rw [integral_pathStateAt_eq_sum xs hR0.nonneg_horizon hτ
        (fun x ↦ intervalIntegrable_totalOutRate hRu ⟨le_rfl, hR0.nonneg_horizon⟩
          ⟨hR0.nonneg_horizon, le_rfl⟩ x),
      integral_pathStateAt_eq_sum xs hR0.nonneg_horizon hτ
        (fun x ↦ intervalIntegrable_totalOutRate hR0 ⟨le_rfl, hR0.nonneg_horizon⟩
          ⟨hR0.nonneg_horizon, le_rfl⟩ x),
      integral_pathStateAt_eq_sum xs hR0.nonneg_horizon hτ hg_int, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hmono := monotone_jumpEndpoint hR0.nonneg_horizon hτ
    have ha : jumpEndpoint 0 T τ j.castSucc ∈ Set.Icc 0 T :=
      ⟨by simpa using hmono (Fin.zero_le j.castSucc), by simpa using hmono (Fin.le_last j.castSucc)⟩
    have hb : jumpEndpoint 0 T τ j.succ ∈ Set.Icc 0 T :=
      ⟨by simpa using hmono (Fin.zero_le j.succ), by simpa using hmono (Fin.le_last j.succ)⟩
    rw [← intervalIntegral.integral_sub (intervalIntegrable_totalOutRate hRu ha hb (xs j))
      (intervalIntegrable_totalOutRate hR0 ha hb (xs j))]
    refine intervalIntegral.integral_congr_ae_restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
    have htIcc : t ∈ Set.Icc 0 T := Set.uIcc_subset_Icc ha hb (Set.uIoc_subset_uIcc ht)
    simp only [totalOutRate_def, ← Finset.sum_sub_distrib,
      controlledRates_eq_mul_exp hR0 u htIcc]
    exact Finset.sum_congr rfl fun y _ ↦ by ring
  simp only [pathLikelihoodFrom_def, girsanovLogDensity_def, hprod, ← hint_diff]
  rw [mul_assoc, mul_assoc]; congr 1; rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring

/-- Measure-level Girsanov representation: `ℙ_u` is `withDensity` of `exp(girsanovLogDensity)`
against `ℙ_0`. -/
theorem jumpPathLaw_controlledRates_eq_withDensity {X : Type*} [Fintype X] [DecidableEq X]
    [MeasurableSpace X] [DiscreteMeasurableSpace X] {R0 u : ℝ → X → X → ℝ} {T : ℝ}
    (hR0 : IsBoundedJumpRate R0 T) (hu_meas : ∀ x y, Measurable (fun t ↦ u t x y))
    (hu_bdd : ∃ U ≥ 0, ∀ t ∈ Set.Icc 0 T, ∀ x y, |u t x y| ≤ U) (x₀ : X) :
    jumpPathLaw (controlledRates R0 u) x₀ T =
      (jumpPathLaw R0 x₀ T).withDensity
        (fun γ ↦ ENNReal.ofReal (Real.exp (girsanovLogDensity R0 u T γ))) := by
  have hm0 := (measurable_pathLikelihoodFrom hR0.measurable_rate 0 T).ennreal_ofReal
  have hmG := (measurable_girsanovLogDensity hR0.measurable_rate hu_meas T).exp.ennreal_ofReal
  rw [jumpPathLaw_def, jumpPathLawFrom_def, jumpPathLaw_def, jumpPathLawFrom_def,
    ← withDensity_mul₀ hm0.aemeasurable hmG.aemeasurable]
  refine withDensity_congr_ae ?_
  filter_upwards [ae_mem_valid_of_jumpBaseMeasureFrom x₀ 0 T] with ⟨n, (τ, xs)⟩ ⟨hτ, hxs⟩
  simp only [Pi.mul_apply, ← ENNReal.ofReal_mul (pathLikelihoodFrom_nonneg hR0
    ⟨le_rfl, hR0.nonneg_horizon⟩ hτ xs),
    pathLikelihood_controlledRates_eq hR0 hu_meas hu_bdd hτ hxs]

private theorem jumpPathLaw_controlledRates_neg {X : Type*} [Fintype X] [DecidableEq X]
    [MeasurableSpace X] [DiscreteMeasurableSpace X] {R0 u : ℝ → X → X → ℝ} {T : ℝ}
    (hR0 : IsBoundedJumpRate R0 T) (hu : IsBoundedControl u T) (x₀ : X) :
    jumpPathLaw (controlledRates (controlledRates R0 u) (-u)) x₀ T = jumpPathLaw R0 x₀ T := by
  have hRu := isBoundedJumpRate_controlledRates hR0 hu.measurable_control hu.bounded
  rw [jumpPathLaw_def, jumpPathLawFrom_def, jumpPathLaw_def, jumpPathLawFrom_def]
  refine withDensity_congr_ae ?_
  filter_upwards [ae_mem_valid_of_jumpBaseMeasureFrom x₀ 0 T] with ⟨n, (τ, xs)⟩ ⟨_, hxs⟩
  have hprod : ∏ k : Fin n, controlledRates (controlledRates R0 u) (-u) (τ k)
      (xs k.castSucc) (xs k.succ) = ∏ k : Fin n, R0 (τ k) (xs k.castSucc) (xs k.succ) :=
    Finset.prod_congr rfl fun k _ ↦ by
      simp [controlledRates, (mem_validJumpStatesFinset.1 hxs).2 k, mul_assoc, ← Real.exp_add]
  have hint : ∫ t in 0..T, totalOutRate (controlledRates (controlledRates R0 u) (-u)) t
      (pathStateAt ⟨n, (τ, xs)⟩ t) =
      ∫ t in 0..T, totalOutRate R0 t (pathStateAt ⟨n, (τ, xs)⟩ t) := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hR0.nonneg_horizon] at ht
    simp only [totalOutRate_def, controlledRates_eq_mul_exp hRu (-u) ht,
      controlledRates_eq_mul_exp hR0 u ht, mul_assoc, ← Real.exp_add, Pi.neg_apply,
      add_neg_cancel, Real.exp_zero, mul_one]
  simp [pathLikelihoodFrom_def, hprod, hint]

/-- Absolute continuity `ℙ_u ≪ ℙ_0` of the controlled jump path law with respect to `ℙ_0`. -/
theorem absolutelyContinuous_jumpPathLaw_controlledRates {X : Type*} [Fintype X] [DecidableEq X]
    [MeasurableSpace X] [DiscreteMeasurableSpace X] {R0 u : ℝ → X → X → ℝ} {T : ℝ}
    (hR0 : IsBoundedJumpRate R0 T) (hu : IsBoundedControl u T) (x₀ : X) :
    jumpPathLaw (controlledRates R0 u) x₀ T ≪ jumpPathLaw R0 x₀ T := by
  rw [jumpPathLaw_controlledRates_eq_withDensity hR0 hu.measurable_control hu.bounded x₀]
  exact withDensity_absolutelyContinuous _ _

/-- Mutual absolute continuity `ℙ_0 ≪ ℙ_u` for any bounded measurable control `u`. -/
theorem absolutelyContinuous_jumpPathLaw_controlledRates_symm {X : Type*} [Fintype X]
    [DecidableEq X] [MeasurableSpace X] [DiscreteMeasurableSpace X] {R0 u : ℝ → X → X → ℝ}
    {T : ℝ} (hR0 : IsBoundedJumpRate R0 T) (hu : IsBoundedControl u T) (x₀ : X) :
    jumpPathLaw R0 x₀ T ≪ jumpPathLaw (controlledRates R0 u) x₀ T := by
  have hRu := isBoundedJumpRate_controlledRates hR0 hu.measurable_control hu.bounded
  obtain ⟨U, hU0, hU⟩ := hu.bounded
  have hneg : IsBoundedControl (-u) T :=
    ⟨fun x y ↦ (hu.measurable_control x y).neg, ⟨U, hU0, fun t ht x y ↦ by simpa using hU t ht x y⟩⟩
  rw [← jumpPathLaw_controlledRates_neg hR0 hu x₀]
  exact absolutelyContinuous_jumpPathLaw_controlledRates hRu hneg x₀

/-- Exact Radon–Nikodym derivative `dℙ_u / dℙ_0 = exp(girsanovLogDensity R0 u T)` almost everywhere
under `ℙ_0`. -/
theorem rnDeriv_jumpPathLaw_controlledRates {X : Type*} [Fintype X] [DecidableEq X]
    [MeasurableSpace X] [DiscreteMeasurableSpace X] {R0 u : ℝ → X → X → ℝ} {T : ℝ}
    (hR0 : IsBoundedJumpRate R0 T) (hu : IsBoundedControl u T) (x₀ : X) :
    (jumpPathLaw (controlledRates R0 u) x₀ T).rnDeriv (jumpPathLaw R0 x₀ T) =ᵐ[jumpPathLaw R0 x₀ T]
      fun γ ↦ ENNReal.ofReal (Real.exp (girsanovLogDensity R0 u T γ)) := by
  have _ := isProbabilityMeasure_jumpPathLaw hR0 x₀
  rw [jumpPathLaw_controlledRates_eq_withDensity hR0 hu.measurable_control hu.bounded x₀]
  exact Measure.rnDeriv_withDensity _
    (measurable_girsanovLogDensity hR0.measurable_rate hu.measurable_control T).exp.ennreal_ofReal

theorem sum_fin_sub {n : ℕ} (f : Fin (n + 1) → ℝ) :
    (∑ j : Fin n, (f j.succ - f j.castSucc)) = f (Fin.last n) - f 0 := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    have hih := ih (fun j ↦ f j.castSucc)
    change (∑ j : Fin m, (f j.castSucc.succ - f j.castSucc.castSucc)) +
      (f (Fin.last m).succ - f (Fin.last m).castSucc) = _
    simp only [← Fin.succ_castSucc] at hih
    rw [hih, Fin.succ_last, Fin.castSucc_zero]
    have hcl : ((Fin.last m).castSucc : Fin (m + 2)) = (Fin.last m).castSucc := rfl
    have hle : f (Fin.last m).castSucc - f ((Fin.last m).castSucc) = 0 := sub_self _
    linarith

private theorem abs_intervalIntegral_pathStateAt_le {X : Type*}
    {g : ℝ → X → ℝ} {T B : ℝ} (hT : 0 ≤ T)
    (hg_meas : ∀ x, Measurable (fun t ↦ g t x))
    (hg_bdd : ∀ t ∈ Set.Icc 0 T, ∀ x, |g t x| ≤ B)
    {n : ℕ} {τ : Fin n → ℝ} (hτ : τ ∈ orderedJumpTimes n T) (xs : Fin (n + 1) → X) :
    |∫ t in 0..T, g t (pathStateAt ⟨n, (τ, xs)⟩ t)| ≤ T * B := by
  rw [integral_pathStateAt_eq_sum xs hT hτ fun x ↦ intervalIntegrable_of_measurable_bounded
    (hg_meas x) ⟨le_rfl, hT⟩ ⟨hT, le_rfl⟩ (fun t ht ↦ hg_bdd t ht x)]
  have hmono := monotone_jumpEndpoint hT hτ
  calc |∑ j : Fin (n + 1), ∫ t in jumpEndpoint 0 T τ j.castSucc..jumpEndpoint 0 T τ j.succ,
          g t (xs j)|
      ≤ ∑ j : Fin (n + 1), |∫ t in jumpEndpoint 0 T τ j.castSucc..jumpEndpoint 0 T τ j.succ,
          g t (xs j)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j : Fin (n + 1), (jumpEndpoint 0 T τ j.succ - jumpEndpoint 0 T τ j.castSucc) * B := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have hle := jumpEndpoint_le_succ hT hτ j
        have h0 : 0 ≤ jumpEndpoint 0 T τ j.castSucc := by simpa using hmono (Fin.zero_le j.castSucc)
        have h1 : jumpEndpoint 0 T τ j.succ ≤ T := by simpa using hmono (Fin.le_last j.succ)
        rw [intervalIntegral.integral_of_le hle]
        have hbd : ∀ t ∈ Set.Ioc (jumpEndpoint 0 T τ j.castSucc) (jumpEndpoint 0 T τ j.succ),
            ‖g t (xs j)‖ ≤ B := fun t ht ↦
          Real.norm_eq_abs _ ▸ hg_bdd t ⟨h0.trans ht.1.le, ht.2.trans h1⟩ (xs j)
        refine (norm_setIntegral_le_of_norm_le_const (μ := (volume : Measure ℝ))
          measure_Ioc_lt_top hbd).trans_eq ?_
        simp [Measure.real, Real.volume_Ioc, sub_nonneg.2 hle, mul_comm]
    _ = T * B := by
        rw [← Finset.sum_mul, sum_fin_sub (fun j ↦ jumpEndpoint 0 T τ j)]
        simp

private theorem integrable_intervalIntegral_sum_edge {X : Type*} [Fintype X] [DecidableEq X]
    [MeasurableSpace X] [DiscreteMeasurableSpace X] {R w : ℝ → X → X → ℝ} {T B : ℝ}
    (hR : IsBoundedJumpRate R T) (hw_meas : ∀ x y, Measurable (fun t ↦ w t x y))
    (hB0 : 0 ≤ B) (hw_bdd : ∀ t ∈ Set.Icc 0 T, ∀ x y, |w t x y| ≤ B) (x₀ : X) :
    Integrable (fun γ : JumpPath X ↦ ∫ t in 0..T, ∑ y : X, w t (pathStateAt γ t) y)
      (jumpPathLaw R x₀ T) := by
  have hT := hR.nonneg_horizon
  have hg_m : ∀ x, Measurable (fun t ↦ ∑ y : X, w t x y) :=
    fun x ↦ Finset.measurable_sum Finset.univ fun y _ ↦ hw_meas x y
  refine integrable_jumpPathLawFrom_of_le_pow hR x₀ ⟨le_rfl, hT⟩
    (measurable_intervalIntegral_pathStateAt hg_m 0 T)
    (C := T * ((Fintype.card X : ℝ) * B)) (B := 1) (by positivity) zero_le_one
    fun n xs _ τ hτ ↦ ?_
  rw [one_pow, mul_one]
  refine abs_intervalIntegral_pathStateAt_le (g := fun t x ↦ ∑ y : X, w t x y)
    hT hg_m (fun t ht x ↦ ?_) hτ xs
  calc |∑ y : X, w t x y| ≤ ∑ y : X, |w t x y| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _y : X, B := Finset.sum_le_sum fun y _ ↦ hw_bdd t ht x y
    _ = (Fintype.card X : ℝ) * B := by simp

private theorem integrable_edgeSum {X : Type*} [Fintype X] [DecidableEq X]
    [MeasurableSpace X] [DiscreteMeasurableSpace X] {R w : ℝ → X → X → ℝ} {T W : ℝ}
    (hR : IsBoundedJumpRate R T) (hw_meas : ∀ x y, Measurable (fun t ↦ w t x y))
    (hW0 : 0 ≤ W) (hw_bdd : ∀ t ∈ Set.Icc 0 T, ∀ x y, |w t x y| ≤ W) (x₀ : X) :
    Integrable (fun γ : JumpPath X ↦
      ∑ k : Fin γ.1, w (γ.2.1 k) (γ.2.2 k.castSucc) (γ.2.2 k.succ)) (jumpPathLaw R x₀ T) :=
  integrable_jumpPathLawFrom_of_le_pow hR x₀ ⟨le_rfl, hR.nonneg_horizon⟩
    (measurable_edgeSum hw_meas) hW0 (by norm_num : (0 : ℝ) ≤ 2) fun n xs _ τ hτ ↦ by
      calc |∑ k : Fin n, w (τ k) (xs k.castSucc) (xs k.succ)|
          ≤ ∑ k : Fin n, |w (τ k) (xs k.castSucc) (xs k.succ)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _k : Fin n, W := Finset.sum_le_sum fun k _ ↦
            hw_bdd (τ k) ⟨((mem_orderedJumpTimesOn.1 hτ).1 k).1.le,
              ((mem_orderedJumpTimesOn.1 hτ).1 k).2.le⟩ _ _
        _ = (n : ℝ) * W := by simp
        _ ≤ W * (2 : ℝ) ^ n := by
            rw [mul_comm]; refine mul_le_mul_of_nonneg_left ?_ hW0
            exact_mod_cast Nat.lt_two_pow_self.le

/-- Jump-measure compensation formula: for any bounded measurable edge functional `f`, the
expectation of its sum over jump times equals the expectation of its rate-compensated time
integral under `jumpPathLaw R x₀ T`. -/
theorem integral_sum_jumps_eq_integral_compensator {X : Type*} [Fintype X] [DecidableEq X]
    [MeasurableSpace X] [DiscreteMeasurableSpace X] {R f : ℝ → X → X → ℝ} {T : ℝ}
    (hR : IsBoundedJumpRate R T) (hf_meas : ∀ x y, Measurable (fun t ↦ f t x y))
    (hf_bdd : ∃ W ≥ 0, ∀ t ∈ Set.Icc 0 T, ∀ x y, |f t x y| ≤ W) (x₀ : X) :
    (∫ γ, (∑ k : Fin γ.1, f (γ.2.1 k) (γ.2.2 k.castSucc) (γ.2.2 k.succ)) ∂jumpPathLaw R x₀ T) =
      ∫ γ, (∫ t in 0..T, ∑ y : X, R t (pathStateAt γ t) y * f t (pathStateAt γ t) y)
        ∂jumpPathLaw R x₀ T := by
  have _ := isProbabilityMeasure_jumpPathLaw hR x₀
  have hT := hR.nonneg_horizon
  obtain ⟨M, hM0, hM⟩ := hR.bounded
  obtain ⟨W, hW0, hW⟩ := hf_bdd
  let A (γ : JumpPath X) : ℝ := ∑ k : Fin γ.1, f (γ.2.1 k) (γ.2.2 k.castSucc) (γ.2.2 k.succ)
  let B (ε : ℝ) (γ : JumpPath X) : ℝ :=
    ∫ t in 0..T, ∑ y : X, R t (pathStateAt γ t) y * (Real.exp (ε * f t (pathStateAt γ t) y) - 1)
  let C0 (γ : JumpPath X) : ℝ :=
    ∫ t in 0..T, ∑ y : X, R t (pathStateAt γ t) y * f t (pathStateAt γ t) y
  let F (ε : ℝ) (γ : JumpPath X) : ℝ := Real.exp (ε * A γ - B ε γ)
  let F' (ε : ℝ) (γ : JumpPath X) : ℝ := F ε γ * (A γ -
    ∫ t in 0..T, ∑ y : X, R t (pathStateAt γ t) y * f t (pathStateAt γ t) y *
      Real.exp (ε * f t (pathStateAt γ t) y))
  have hA_meas : Measurable A := measurable_edgeSum hf_meas
  have hF_meas (ε : ℝ) : Measurable (F ε) := by
    have hB_m : Measurable (B ε) := measurable_intervalIntegral_pathStateAt
      (fun x ↦ Finset.measurable_sum Finset.univ fun y _ ↦
        (hR.measurable_rate x y).mul (((hf_meas x y).const_mul ε).exp.sub_const 1)) 0 T
    exact ((hA_meas.const_mul ε).sub hB_m).exp
  have hF'_meas (ε : ℝ) : Measurable (F' ε) :=
    (hF_meas ε).mul <| hA_meas.sub <| measurable_intervalIntegral_pathStateAt
      (fun x ↦ Finset.measurable_sum Finset.univ fun y _ ↦
        ((hR.measurable_rate x y).mul (hf_meas x y)).mul ((hf_meas x y).const_mul ε).exp) 0 T
  have hA_le {n : ℕ} {τ : Fin n → ℝ} (hτ : τ ∈ orderedJumpTimes n T) (xs : Fin (n + 1) → X) :
      |A ⟨n, (τ, xs)⟩| ≤ (n : ℝ) * W := by
    calc |∑ k : Fin n, f (τ k) (xs k.castSucc) (xs k.succ)|
        ≤ ∑ k : Fin n, |f (τ k) (xs k.castSucc) (xs k.succ)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k : Fin n, W := Finset.sum_le_sum fun k _ ↦
          hW (τ k) ⟨((mem_orderedJumpTimesOn.1 hτ).1 k).1.le,
            ((mem_orderedJumpTimesOn.1 hτ).1 k).2.le⟩ _ _
      _ = (n : ℝ) * W := by simp
  have hA_int : Integrable A (jumpPathLaw R x₀ T) :=
    integrable_edgeSum hR hf_meas hW0 hW x₀
  have hC0_int : Integrable C0 (jumpPathLaw R x₀ T) :=
    integrable_intervalIntegral_sum_edge (w := fun t x y ↦ R t x y * f t x y) hR
      (fun x y ↦ (hR.measurable_rate x y).mul (hf_meas x y)) (mul_nonneg hM0 hW0)
      (fun t ht x y ↦ by
        rw [abs_mul, abs_of_nonneg (hR.rate_nonneg t ht x y)]
        exact mul_le_mul (hM t ht x y) (hW t ht x y) (abs_nonneg _) hM0) x₀
  let K1 : ℝ := T * ((Fintype.card X : ℝ) * (M * (Real.exp W + 1)))
  let K2 : ℝ := T * ((Fintype.card X : ℝ) * (M * W * Real.exp W))
  have hK1 : 0 ≤ K1 := by positivity
  have hK2 : 0 ≤ K2 := by positivity
  let dom (γ : JumpPath X) : ℝ := Real.exp ((γ.1 : ℝ) * W + K1) * ((γ.1 : ℝ) * W + K2)
  have hnfst_m : Measurable (fun γ : JumpPath X ↦ (γ.1 : ℝ)) :=
    measurable_of_countable (Nat.cast : ℕ → ℝ) |>.comp measurable_fst_jumpPath
  have hdom_meas : Measurable dom :=
    (((hnfst_m.mul_const W).add_const K1).exp).mul ((hnfst_m.mul_const W).add_const K2)
  have hdom_int : Integrable dom (jumpPathLaw R x₀ T) := by
    refine integrable_jumpPathLawFrom_of_le_pow hR x₀ ⟨le_rfl, hT⟩ hdom_meas
      (C := Real.exp K1 * (W + K2)) (B := 2 * Real.exp W) (by positivity) (by positivity)
      fun n _ _ _ _ ↦ ?_
    have hn2 : (n : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast Nat.lt_two_pow_self.le
    have h1 : (n : ℝ) * W + K2 ≤ (W + K2) * (2 : ℝ) ^ n := by
      have h2ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
      nlinarith
    rw [abs_of_nonneg (by dsimp [dom]; positivity)]
    calc Real.exp ((n : ℝ) * W + K1) * ((n : ℝ) * W + K2)
        = Real.exp K1 * (Real.exp W) ^ n * ((n : ℝ) * W + K2) := by
          rw [Real.exp_add, Real.exp_nat_mul]; ring
      _ ≤ Real.exp K1 * (Real.exp W) ^ n * ((W + K2) * (2 : ℝ) ^ n) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = Real.exp K1 * (W + K2) * (2 * Real.exp W) ^ n := by rw [mul_pow]; ring
  have hae_valid : ∀ᵐ γ ∂(jumpPathLaw R x₀ T),
      γ.2.1 ∈ orderedJumpTimes γ.1 T ∧ γ.2.2 ∈ validJumpStatesFinset x₀ γ.1 := by
    rw [jumpPathLaw_def, jumpPathLawFrom_def]
    exact (withDensity_absolutelyContinuous _ _).ae_le (ae_mem_valid_of_jumpBaseMeasureFrom x₀ 0 T)
  have hB_bound {n : ℕ} {τ : Fin n → ℝ} (hτ : τ ∈ orderedJumpTimes n T) (xs : Fin (n + 1) → X)
      (ε R' : ℝ) (hεR : |ε| ≤ R') (hR'0 : 0 ≤ R') :
      |B ε ⟨n, (τ, xs)⟩| ≤ T * ((Fintype.card X : ℝ) * (M * (Real.exp (R' * W) + 1))) :=
    abs_intervalIntegral_pathStateAt_le
      (g := fun t x ↦ ∑ y : X, R t x y * (Real.exp (ε * f t x y) - 1)) hT
      (fun x ↦ Finset.measurable_sum Finset.univ fun y _ ↦
        (hR.measurable_rate x y).mul (((hf_meas x y).const_mul ε).exp.sub_const 1))
      (fun t ht x ↦ by
        calc |∑ y : X, R t x y * (Real.exp (ε * f t x y) - 1)|
            ≤ ∑ y : X, |R t x y * (Real.exp (ε * f t x y) - 1)| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _y : X, M * (Real.exp (R' * W) + 1) := Finset.sum_le_sum fun y _ ↦ by
              rw [abs_mul, abs_of_nonneg (hR.rate_nonneg t ht x y)]
              refine mul_le_mul (hM t ht x y) ?_ (abs_nonneg _) hM0
              have he : Real.exp (ε * f t x y) ≤ Real.exp (R' * W) := Real.exp_le_exp.2 <|
                (le_abs_self _).trans <| by
                  rw [abs_mul]; exact mul_le_mul hεR (hW t ht x y) (abs_nonneg _) hR'0
              exact (abs_sub _ _).trans (by rw [abs_of_pos (Real.exp_pos _), abs_one]; linarith)
          _ = (Fintype.card X : ℝ) * (M * (Real.exp (R' * W) + 1)) := by simp) hτ xs
  have hmass (ε : ℝ) : ∫ γ, F ε γ ∂(jumpPathLaw R x₀ T) = 1 := by
    let uε : ℝ → X → X → ℝ := fun t x y ↦ if x = y then 0 else ε * f t x y
    have huε_m : ∀ x y, Measurable (fun t ↦ uε t x y) := fun x y ↦ by
      by_cases hxy : x = y <;> simp [uε, hxy, (hf_meas x y).const_mul ε]
    have huε_b : ∃ U ≥ 0, ∀ t ∈ Set.Icc 0 T, ∀ x y, |uε t x y| ≤ U :=
      ⟨|ε| * W, mul_nonneg (abs_nonneg _) hW0, fun t ht x y ↦ by
        by_cases hxy : x = y
        · simp only [uε, hxy, ↓reduceIte, abs_zero]; positivity
        · simp only [uε, hxy, ↓reduceIte, abs_mul]
          exact mul_le_mul_of_nonneg_left (hW t ht x y) (abs_nonneg _)⟩
    have hRuε := isBoundedJumpRate_controlledRates hR huε_m huε_b
    have _ := isProbabilityMeasure_jumpPathLaw hRuε x₀
    have heq_ae : F ε =ᵐ[jumpPathLaw R x₀ T]
        fun γ ↦ Real.exp (girsanovLogDensity R uε T γ) := by
      filter_upwards [hae_valid] with ⟨n, (τ, xs)⟩ ⟨_, hxs⟩
      simp only [F, A, B, girsanovLogDensity_def]
      congr 1; congr 1
      · rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by
          simp [uε, (mem_validJumpStatesFinset.1 hxs).2 k]
      · refine intervalIntegral.integral_congr fun t ht ↦ Finset.sum_congr rfl fun y _ ↦ ?_
        rw [Set.uIcc_of_le hT] at ht
        by_cases hxy : pathStateAt ⟨n, (τ, xs)⟩ t = y
        · rw [hxy, hR.diag_zero t ht y]; simp
        · simp [uε, hxy]
    have hF_int : Integrable (F ε) (jumpPathLaw R x₀ T) := by
      let Cε := Real.exp (T * ((Fintype.card X : ℝ) * (M * (Real.exp (|ε| * W) + 1))))
      refine integrable_jumpPathLawFrom_of_le_pow hR x₀ ⟨le_rfl, hT⟩ (hF_meas ε)
        (C := Cε) (B := Real.exp (|ε| * W)) (Real.exp_pos _).le (Real.exp_pos _).le
        fun n xs _ τ hτ ↦ ?_
      rw [abs_of_pos (Real.exp_pos _)]
      have hB_le := hB_bound hτ xs ε |ε| le_rfl (abs_nonneg ε)
      have hA_ε : ε * A ⟨n, (τ, xs)⟩ ≤ (n : ℝ) * (|ε| * W) := by
        calc ε * A ⟨n, (τ, xs)⟩ ≤ |ε * A ⟨n, (τ, xs)⟩| := le_abs_self _
          _ = |ε| * |A ⟨n, (τ, xs)⟩| := abs_mul _ _
          _ ≤ |ε| * ((n : ℝ) * W) := mul_le_mul_of_nonneg_left (hA_le hτ xs) (abs_nonneg _)
          _ = (n : ℝ) * (|ε| * W) := by ring
      calc Real.exp (ε * A ⟨n, (τ, xs)⟩ - B ε ⟨n, (τ, xs)⟩)
          ≤ Real.exp ((n : ℝ) * (|ε| * W) +
              T * ((Fintype.card X : ℝ) * (M * (Real.exp (|ε| * W) + 1)))) :=
            Real.exp_le_exp.2 (by linarith [(neg_le_abs _).trans hB_le])
        _ = Cε * (Real.exp (|ε| * W)) ^ n := by rw [Real.exp_add, Real.exp_nat_mul]; ring
    have hofR :=
      ofReal_integral_eq_lintegral_ofReal hF_int (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
    have hlint_eq : ∫⁻ γ, ENNReal.ofReal (F ε γ) ∂jumpPathLaw R x₀ T =
        (jumpPathLaw (controlledRates R uε) x₀ T) Set.univ := by
      rw [jumpPathLaw_controlledRates_eq_withDensity hR huε_m huε_b x₀,
        withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      exact lintegral_congr_ae (heq_ae.mono fun γ hγ ↦ congrArg ENNReal.ofReal hγ)
    rw [hlint_eq, measure_univ] at hofR
    have hpos : 0 ≤ ∫ γ, F ε γ ∂jumpPathLaw R x₀ T := integral_nonneg fun _ ↦ (Real.exp_pos _).le
    simpa [ENNReal.toReal_ofReal hpos] using congrArg ENNReal.toReal hofR
  have hdiff_ae : ∀ᵐ γ ∂(jumpPathLaw R x₀ T),
      (∀ ε ∈ Set.Ioo (-1 : ℝ) 1, ‖F' ε γ‖ ≤ dom γ) ∧
        (∀ ε ∈ Set.Ioo (-1 : ℝ) 1, HasDerivAt (fun r ↦ F r γ) (F' ε γ) ε) := by
    filter_upwards [hae_valid] with ⟨n, (τ, xs)⟩ ⟨hτ, _⟩
    refine ⟨fun ε hε ↦ ?_, fun ε _ ↦ ?_⟩
    · have hε_abs : |ε| ≤ 1 := abs_le.2 ⟨hε.1.le, hε.2.le⟩
      have hB_le : |B ε ⟨n, (τ, xs)⟩| ≤ K1 := by
        simpa [K1] using hB_bound hτ xs ε 1 hε_abs zero_le_one
      have hB'_le : |∫ t in 0..T, ∑ y : X, R t (pathStateAt ⟨n, (τ, xs)⟩ t) y *
          f t (pathStateAt ⟨n, (τ, xs)⟩ t) y *
          Real.exp (ε * f t (pathStateAt ⟨n, (τ, xs)⟩ t) y)| ≤ K2 :=
        abs_intervalIntegral_pathStateAt_le
          (g := fun t x ↦ ∑ y : X, R t x y * f t x y * Real.exp (ε * f t x y)) hT
          (fun x ↦ Finset.measurable_sum Finset.univ fun y _ ↦
            ((hR.measurable_rate x y).mul (hf_meas x y)).mul ((hf_meas x y).const_mul ε).exp)
          (fun t ht x ↦ by
            calc |∑ y : X, R t x y * f t x y * Real.exp (ε * f t x y)|
                ≤ ∑ y : X, |R t x y * f t x y * Real.exp (ε * f t x y)| :=
                  Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ _y : X, M * W * Real.exp W := Finset.sum_le_sum fun y _ ↦ by
                  rw [abs_mul, abs_mul, abs_of_nonneg (hR.rate_nonneg t ht x y),
                    abs_of_pos (Real.exp_pos _)]
                  have he : Real.exp (ε * f t x y) ≤ Real.exp W := Real.exp_le_exp.2 <|
                    (le_abs_self _).trans <| by
                      rw [abs_mul]; exact (mul_le_mul hε_abs (hW t ht x y) (abs_nonneg _)
                        zero_le_one).trans_eq (one_mul W)
                  exact mul_le_mul (mul_le_mul (hM t ht x y) (hW t ht x y) (abs_nonneg _) hM0) he
                    (Real.exp_pos _).le (mul_nonneg hM0 hW0)
              _ = (Fintype.card X : ℝ) * (M * W * Real.exp W) := by simp) hτ xs
      have hA_ε : ε * A ⟨n, (τ, xs)⟩ ≤ (n : ℝ) * W := by
        calc ε * A ⟨n, (τ, xs)⟩ ≤ |ε| * |A ⟨n, (τ, xs)⟩| := by rw [← abs_mul]; exact le_abs_self _
          _ ≤ 1 * ((n : ℝ) * W) := mul_le_mul hε_abs (hA_le hτ xs) (abs_nonneg _) zero_le_one
          _ = (n : ℝ) * W := one_mul _
      have hF_le : F ε ⟨n, (τ, xs)⟩ ≤ Real.exp ((n : ℝ) * W + K1) :=
        Real.exp_le_exp.2 (by linarith [(neg_le_abs _).trans hB_le])
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul hF_le ((abs_sub _ _).trans (add_le_add (hA_le hτ xs) hB'_le))
        (abs_nonneg _) (Real.exp_pos _).le
    · have hdB : HasDerivAt (fun r ↦ B r ⟨n, (τ, xs)⟩)
          (∫ t in 0..T, ∑ y : X, R t (pathStateAt ⟨n, (τ, xs)⟩ t) y *
            f t (pathStateAt ⟨n, (τ, xs)⟩ t) y *
            Real.exp (ε * f t (pathStateAt ⟨n, (τ, xs)⟩ t) y)) ε := by
        simp only [B, intervalIntegral.integral_of_le hT]
        let R' := |ε| + 1
        let g (r : ℝ) (t : ℝ) : ℝ := ∑ y : X, R t (pathStateAt ⟨n, (τ, xs)⟩ t) y *
          (Real.exp (r * f t (pathStateAt ⟨n, (τ, xs)⟩ t) y) - 1)
        let g' (r : ℝ) (t : ℝ) : ℝ := ∑ y : X, R t (pathStateAt ⟨n, (τ, xs)⟩ t) y *
          f t (pathStateAt ⟨n, (τ, xs)⟩ t) y *
          Real.exp (r * f t (pathStateAt ⟨n, (τ, xs)⟩ t) y)
        have hgm' (r : ℝ) : Measurable (g r) :=
          (measurable_comp_pathStateAt
            (g := fun t x ↦ ∑ y : X, R t x y * (Real.exp (r * f t x y) - 1))
            (fun x ↦ Finset.measurable_sum Finset.univ fun y _ ↦
              (hR.measurable_rate x y).mul (((hf_meas x y).const_mul r).exp.sub_const 1))).comp
            (measurable_const.prodMk measurable_id)
        have hg'm : Measurable (g' ε) :=
          (measurable_comp_pathStateAt
            (g := fun t x ↦ ∑ y : X, R t x y * f t x y * Real.exp (ε * f t x y))
            (fun x ↦ Finset.measurable_sum Finset.univ fun y _ ↦
              ((hR.measurable_rate x y).mul (hf_meas x y)).mul
                ((hf_meas x y).const_mul ε).exp)).comp
            (measurable_const.prodMk measurable_id)
        have hg_int_ε : Integrable (g ε) (volume.restrict (Set.Ioc 0 T)) := by
          refine Integrable.mono' (integrableOn_const
            (C := (Fintype.card X : ℝ) * (M * (Real.exp (R' * W) + 1))) measure_Ioc_lt_top.ne)
            (hgm' ε).aestronglyMeasurable ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
          have htIcc : t ∈ Set.Icc 0 T := ⟨ht.1.le, ht.2⟩
          rw [Real.norm_eq_abs]
          calc |g ε t| ≤ ∑ y : X, |R t (pathStateAt ⟨n, (τ, xs)⟩ t) y *
                  (Real.exp (ε * f t (pathStateAt ⟨n, (τ, xs)⟩ t) y) - 1)| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _y : X, M * (Real.exp (R' * W) + 1) := Finset.sum_le_sum fun y _ ↦ by
                rw [abs_mul, abs_of_nonneg (hR.rate_nonneg t htIcc _ y)]
                refine mul_le_mul (hM t htIcc _ y) ?_ (abs_nonneg _) hM0
                have he : Real.exp (ε * f t (pathStateAt ⟨n, (τ, xs)⟩ t) y) ≤
                    Real.exp (R' * W) := Real.exp_le_exp.2 <| (le_abs_self _).trans <| by
                  rw [abs_mul]; exact mul_le_mul (by dsimp [R']; linarith) (hW t htIcc _ y)
                    (abs_nonneg _) (by positivity)
                exact (abs_sub _ _).trans (by rw [abs_of_pos (Real.exp_pos _), abs_one]; linarith)
            _ = (Fintype.card X : ℝ) * (M * (Real.exp (R' * W) + 1)) := by simp
        exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
          (s := Metric.ball ε 1) (Metric.ball_mem_nhds ε zero_lt_one)
          (Eventually.of_forall fun r ↦ (hgm' r).aestronglyMeasurable) hg_int_ε
          hg'm.aestronglyMeasurable
          (bound := fun _ ↦ (Fintype.card X : ℝ) * (M * W * Real.exp (R' * W)))
          (by
            filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht r hr
            have htIcc : t ∈ Set.Icc 0 T := ⟨ht.1.le, ht.2⟩
            have hr_le : |r| ≤ R' := by
              rw [Metric.mem_ball, Real.dist_eq] at hr; dsimp [R']
              linarith [abs_sub_abs_le_abs_sub r ε]
            rw [Real.norm_eq_abs]
            calc |g' r t| ≤ ∑ y : X, |R t (pathStateAt ⟨n, (τ, xs)⟩ t) y *
                    f t (pathStateAt ⟨n, (τ, xs)⟩ t) y *
                    Real.exp (r * f t (pathStateAt ⟨n, (τ, xs)⟩ t) y)| :=
                  Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ _y : X, M * W * Real.exp (R' * W) := Finset.sum_le_sum fun y _ ↦ by
                  rw [abs_mul, abs_mul, abs_of_nonneg (hR.rate_nonneg t htIcc _ y),
                    abs_of_pos (Real.exp_pos _)]
                  have he : Real.exp (r * f t (pathStateAt ⟨n, (τ, xs)⟩ t) y) ≤
                      Real.exp (R' * W) := Real.exp_le_exp.2 <| (le_abs_self _).trans <| by
                    rw [abs_mul]; exact mul_le_mul hr_le (hW t htIcc _ y) (abs_nonneg _)
                      (by positivity)
                  exact mul_le_mul (mul_le_mul (hM t htIcc _ y) (hW t htIcc _ y)
                    (abs_nonneg _) hM0) he (Real.exp_pos _).le (mul_nonneg hM0 hW0)
              _ = (Fintype.card X : ℝ) * (M * W * Real.exp (R' * W)) := by simp)
          (integrableOn_const measure_Ioc_lt_top.ne)
          (ae_of_all _ fun t r _ ↦ by
            have hsum_d := HasDerivAt.sum (u := (Finset.univ : Finset X)) fun y _ ↦
              (((hasDerivAt_id r).mul_const (f t (pathStateAt ⟨n, (τ, xs)⟩ t) y)).exp.sub_const
                1).const_mul (R t (pathStateAt ⟨n, (τ, xs)⟩ t) y)
            refine (hsum_d.congr_of_eventuallyEq (Eventually.of_forall fun u ↦ by
              simp [g])).congr_deriv ?_
            simp only [g', id_eq]; refine Finset.sum_congr rfl fun y _ ↦ ?_; ring)).2
      have hd_lin : HasDerivAt (fun r ↦ r * A ⟨n, (τ, xs)⟩) (A ⟨n, (τ, xs)⟩) ε := by
        simpa using (hasDerivAt_id ε).mul_const (A ⟨n, (τ, xs)⟩)
      exact ((hd_lin.sub hdB).exp).congr_deriv (by
        simp only [Pi.sub_apply, F, F'])
  have hF0_eq : F 0 = fun _ ↦ 1 := by ext γ; simp [F, B]
  have hF'0_eq : F' 0 = fun γ ↦ A γ - C0 γ := by ext γ; simp [F', F, B, C0]
  have hmain := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (s := Set.Ioo (-1 : ℝ) 1) (Ioo_mem_nhds (by norm_num) (by norm_num))
    (Eventually.of_forall fun ε ↦ (hF_meas ε).aestronglyMeasurable)
    (by rw [hF0_eq]; exact integrable_const 1)
    (hF'_meas 0).aestronglyMeasurable
    (hdiff_ae.mono fun γ hγ ↦ hγ.1) hdom_int
    (hdiff_ae.mono fun γ hγ ↦ hγ.2)).2
  have hconst_deriv : HasDerivAt (fun ε ↦ ∫ γ, F ε γ ∂jumpPathLaw R x₀ T) 0 0 := by
    simpa [hmass] using hasDerivAt_const (0 : ℝ) (1 : ℝ)
  have hzero : ∫ γ, F' 0 γ ∂jumpPathLaw R x₀ T = 0 := hmain.unique hconst_deriv
  rw [hF'0_eq, MeasureTheory.integral_sub hA_int hC0_int] at hzero
  exact sub_eq_zero.1 hzero

private theorem integrable_girsanovLogDensity {X : Type*} [Fintype X] [DecidableEq X]
    [MeasurableSpace X] [DiscreteMeasurableSpace X] {R0 u R : ℝ → X → X → ℝ} {T : ℝ}
    (hR0 : IsBoundedJumpRate R0 T) (hu : IsBoundedControl u T) (hR : IsBoundedJumpRate R T)
    (x₀ : X) : Integrable (girsanovLogDensity R0 u T) (jumpPathLaw R x₀ T) := by
  obtain ⟨M, hM0, hM⟩ := hR0.bounded
  obtain ⟨U, hU0, hU⟩ := hu.bounded
  refine (integrable_edgeSum hR hu.measurable_control hU0 hU x₀).sub
    (integrable_intervalIntegral_sum_edge
      (w := fun t x y ↦ R0 t x y * (Real.exp (u t x y) - 1)) hR
      (fun x y ↦ (hR0.measurable_rate x y).mul ((hu.measurable_control x y).exp.sub_const 1))
      (mul_nonneg hM0 (by positivity : 0 ≤ Real.exp U + 1)) (fun t ht x y ↦ ?_) x₀)
  rw [abs_mul, abs_of_nonneg (hR0.rate_nonneg t ht x y)]
  refine mul_le_mul (hM t ht x y) ?_ (abs_nonneg _) hM0
  have he : Real.exp (u t x y) ≤ Real.exp U :=
    Real.exp_le_exp.2 ((le_abs_self _).trans (hU t ht x y))
  exact (abs_sub _ _).trans (by rw [abs_of_pos (Real.exp_pos _), abs_one]; linarith)

/-- Forward path-space Kullback–Leibler divergence `KL(ℙ_u ‖ ℙ_0)` in `ℝ` (`toReal`). -/
theorem toReal_klDiv_jumpPathLaw_controlledRates {X : Type*} [Fintype X] [DecidableEq X]
    [MeasurableSpace X] [DiscreteMeasurableSpace X] {R0 u : ℝ → X → X → ℝ} {T : ℝ}
    (hR0 : IsBoundedJumpRate R0 T) (hu : IsBoundedControl u T) (x₀ : X) :
    (klDiv (jumpPathLaw (controlledRates R0 u) x₀ T) (jumpPathLaw R0 x₀ T)).toReal =
      ∫ γ, (∫ t in 0..T, ∑ y : X,
        R0 t (pathStateAt γ t) y * forwardKernel (u t (pathStateAt γ t) y))
        ∂jumpPathLaw (controlledRates R0 u) x₀ T := by
  let P0 := jumpPathLaw R0 x₀ T
  let Pu := jumpPathLaw (controlledRates R0 u) x₀ T
  have hRu := isBoundedJumpRate_controlledRates hR0 hu.measurable_control hu.bounded
  have _ := isProbabilityMeasure_jumpPathLaw hR0 x₀
  have _ := isProbabilityMeasure_jumpPathLaw hRu x₀
  have hac := absolutelyContinuous_jumpPathLaw_controlledRates hR0 hu x₀
  have hllr : llr Pu P0 =ᵐ[Pu] girsanovLogDensity R0 u T := by
    have heq : Pu = P0.withDensity
        (fun γ ↦ ENNReal.ofReal (Real.exp (girsanovLogDensity R0 u T γ))) :=
      jumpPathLaw_controlledRates_eq_withDensity hR0 hu.measurable_control hu.bounded x₀
    rw [heq]
    exact (withDensity_absolutelyContinuous P0 _).ae_le <| TauCeti.llr_withDensity_exp
      (measurable_girsanovLogDensity hR0.measurable_rate hu.measurable_control T).aemeasurable
  obtain ⟨M, hM0, hM⟩ := hR0.bounded
  obtain ⟨U, hU0, hU⟩ := hu.bounded
  obtain ⟨Mu, hMu0, hMu⟩ := hRu.bounded
  have hint_jump := integrable_edgeSum hRu hu.measurable_control hU0 hU x₀
  have hint_comp1 := integrable_intervalIntegral_sum_edge
    (w := fun t x y ↦ controlledRates R0 u t x y * u t x y) hRu
    (fun x y ↦ (hRu.measurable_rate x y).mul (hu.measurable_control x y))
    (mul_nonneg hMu0 hU0) (fun t ht x y ↦ by
      rw [abs_mul, abs_of_nonneg (hRu.rate_nonneg t ht x y)]
      exact mul_le_mul (hMu t ht x y) (hU t ht x y) (abs_nonneg _) hMu0) x₀
  have hint_comp2 := integrable_intervalIntegral_sum_edge
    (w := fun t x y ↦ R0 t x y * (Real.exp (u t x y) - 1)) hRu
    (fun x y ↦ (hR0.measurable_rate x y).mul ((hu.measurable_control x y).exp.sub_const 1))
    (mul_nonneg hM0 (by positivity : 0 ≤ Real.exp U + 1)) (fun t ht x y ↦ by
      rw [abs_mul, abs_of_nonneg (hR0.rate_nonneg t ht x y)]
      refine mul_le_mul (hM t ht x y) ?_ (abs_nonneg _) hM0
      have he : Real.exp (u t x y) ≤ Real.exp U :=
        Real.exp_le_exp.2 ((le_abs_self _).trans (hU t ht x y))
      exact (abs_sub _ _).trans (by rw [abs_of_pos (Real.exp_pos _), abs_one]; linarith)) x₀
  rw [toReal_klDiv_of_measure_eq hac (by simp), MeasureTheory.integral_congr_ae hllr]
  change ∫ γ, ((∑ k : Fin γ.1, u (γ.2.1 k) (γ.2.2 k.castSucc) (γ.2.2 k.succ)) -
      ∫ t in 0..T, ∑ y : X, R0 t (pathStateAt γ t) y *
        (Real.exp (u t (pathStateAt γ t) y) - 1)) ∂Pu = _
  rw [MeasureTheory.integral_sub hint_jump hint_comp2,
    integral_sum_jumps_eq_integral_compensator hRu hu.measurable_control hu.bounded x₀,
    ← MeasureTheory.integral_sub hint_comp1 hint_comp2]
  refine MeasureTheory.integral_congr_ae (ae_of_all _ fun γ ↦ ?_)
  dsimp only
  have hi1 : IntervalIntegrable
      (fun t ↦ ∑ y : X, controlledRates R0 u t (pathStateAt γ t) y * u t (pathStateAt γ t) y)
      volume 0 T := by
    have hm : Measurable (fun t ↦ ∑ y : X,
        controlledRates R0 u t (pathStateAt γ t) y * u t (pathStateAt γ t) y) :=
      (measurable_comp_pathStateAt (g := fun t x ↦ ∑ y : X, controlledRates R0 u t x y * u t x y)
        (fun x ↦ Finset.measurable_sum Finset.univ fun y _ ↦
          (hRu.measurable_rate x y).mul (hu.measurable_control x y))).comp
        (measurable_const.prodMk measurable_id)
    exact intervalIntegrable_of_measurable_bounded hm ⟨le_rfl, hR0.nonneg_horizon⟩
      ⟨hR0.nonneg_horizon, le_rfl⟩ (B := (Fintype.card X : ℝ) * (Mu * U)) fun t ht ↦ by
        calc |∑ y : X, controlledRates R0 u t (pathStateAt γ t) y * u t (pathStateAt γ t) y|
            ≤ ∑ y : X, |controlledRates R0 u t (pathStateAt γ t) y * u t (pathStateAt γ t) y| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _y : X, Mu * U := Finset.sum_le_sum fun y _ ↦ by
              rw [abs_mul, abs_of_nonneg (hRu.rate_nonneg t ht _ y)]
              exact mul_le_mul (hMu t ht _ y) (hU t ht _ y) (abs_nonneg _) hMu0
          _ = (Fintype.card X : ℝ) * (Mu * U) := by simp
  have hi2 : IntervalIntegrable
      (fun t ↦ ∑ y : X, R0 t (pathStateAt γ t) y * (Real.exp (u t (pathStateAt γ t) y) - 1))
      volume 0 T := by
    have hm : Measurable (fun t ↦ ∑ y : X,
        R0 t (pathStateAt γ t) y * (Real.exp (u t (pathStateAt γ t) y) - 1)) :=
      (measurable_comp_pathStateAt (g := fun t x ↦ ∑ y : X, R0 t x y * (Real.exp (u t x y) - 1))
        (fun x ↦ Finset.measurable_sum Finset.univ fun y _ ↦
          (hR0.measurable_rate x y).mul ((hu.measurable_control x y).exp.sub_const 1))).comp
        (measurable_const.prodMk measurable_id)
    exact intervalIntegrable_of_measurable_bounded hm ⟨le_rfl, hR0.nonneg_horizon⟩
      ⟨hR0.nonneg_horizon, le_rfl⟩ (B := (Fintype.card X : ℝ) * (M * (Real.exp U + 1)))
      fun t ht ↦ by
        calc |∑ y : X, R0 t (pathStateAt γ t) y * (Real.exp (u t (pathStateAt γ t) y) - 1)|
            ≤ ∑ y : X, |R0 t (pathStateAt γ t) y * (Real.exp (u t (pathStateAt γ t) y) - 1)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _y : X, M * (Real.exp U + 1) := Finset.sum_le_sum fun y _ ↦ by
              rw [abs_mul, abs_of_nonneg (hR0.rate_nonneg t ht _ y)]
              refine mul_le_mul (hM t ht _ y) ?_ (abs_nonneg _) hM0
              have he : Real.exp (u t (pathStateAt γ t) y) ≤ Real.exp U :=
                Real.exp_le_exp.2 ((le_abs_self _).trans (hU t ht _ y))
              exact (abs_sub _ _).trans (by rw [abs_of_pos (Real.exp_pos _), abs_one]; linarith)
          _ = (Fintype.card X : ℝ) * (M * (Real.exp U + 1)) := by simp
  rw [← intervalIntegral.integral_sub hi1 hi2]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [Set.uIcc_of_le hR0.nonneg_horizon] at ht
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [controlledRates_eq_mul_exp hR0 u ht, forwardKernel_apply]; ring

/-- Forward path-space Kullback–Leibler divergence `KL(ℙ_u ‖ ℙ_0)` in `ℝ≥0∞`. -/
theorem klDiv_jumpPathLaw_controlledRates {X : Type*} [Fintype X] [DecidableEq X]
    [MeasurableSpace X] [DiscreteMeasurableSpace X] {R0 u : ℝ → X → X → ℝ} {T : ℝ}
    (hR0 : IsBoundedJumpRate R0 T) (hu : IsBoundedControl u T) (x₀ : X) :
    klDiv (jumpPathLaw (controlledRates R0 u) x₀ T) (jumpPathLaw R0 x₀ T) =
      ENNReal.ofReal (∫ γ, (∫ t in 0..T, ∑ y : X,
        R0 t (pathStateAt γ t) y * forwardKernel (u t (pathStateAt γ t) y))
        ∂jumpPathLaw (controlledRates R0 u) x₀ T) := by
  have hRu := isBoundedJumpRate_controlledRates hR0 hu.measurable_control hu.bounded
  have _ := isProbabilityMeasure_jumpPathLaw hR0 x₀
  have _ := isProbabilityMeasure_jumpPathLaw hRu x₀
  rw [← toReal_klDiv_jumpPathLaw_controlledRates hR0 hu x₀, ENNReal.ofReal_toReal]
  have hac := absolutelyContinuous_jumpPathLaw_controlledRates hR0 hu x₀
  have hllr : llr (jumpPathLaw (controlledRates R0 u) x₀ T) (jumpPathLaw R0 x₀ T) =ᵐ[jumpPathLaw
      (controlledRates R0 u) x₀ T] girsanovLogDensity R0 u T := by
    rw [jumpPathLaw_controlledRates_eq_withDensity hR0 hu.measurable_control hu.bounded x₀]
    exact (withDensity_absolutelyContinuous _ _).ae_le <| TauCeti.llr_withDensity_exp
      (measurable_girsanovLogDensity hR0.measurable_rate hu.measurable_control T).aemeasurable
  exact klDiv_ne_top hac ((integrable_girsanovLogDensity hR0 hu hRu x₀).congr hllr.symm)

/-- Reverse path-space Kullback–Leibler divergence `KL(ℙ_0 ‖ ℙ_u)` in `ℝ≥0∞`, derived via the
kernel duality `Ψ(z) = e^z a(-z)`. -/
theorem klDiv_jumpPathLaw_reverse_controlledRates {X : Type*} [Fintype X] [DecidableEq X]
    [MeasurableSpace X] [DiscreteMeasurableSpace X] {R0 u : ℝ → X → X → ℝ} {T : ℝ}
    (hR0 : IsBoundedJumpRate R0 T) (hu : IsBoundedControl u T) (x₀ : X) :
    klDiv (jumpPathLaw R0 x₀ T) (jumpPathLaw (controlledRates R0 u) x₀ T) =
      ENNReal.ofReal (∫ γ, (∫ t in 0..T, ∑ y : X,
        R0 t (pathStateAt γ t) y * reverseKernel (u t (pathStateAt γ t) y))
        ∂jumpPathLaw R0 x₀ T) := by
  have hRu := isBoundedJumpRate_controlledRates hR0 hu.measurable_control hu.bounded
  obtain ⟨U, hU0, hU⟩ := hu.bounded
  have hneg : IsBoundedControl (-u) T :=
    ⟨fun x y ↦ (hu.measurable_control x y).neg, ⟨U, hU0, fun t ht x y ↦ by simpa using hU t ht x y⟩⟩
  have hfwd := klDiv_jumpPathLaw_controlledRates hRu hneg x₀
  rw [jumpPathLaw_controlledRates_neg hR0 hu x₀] at hfwd
  rw [hfwd]; congr 1
  refine MeasureTheory.integral_congr_ae (ae_of_all _ fun γ ↦ ?_)
  refine intervalIntegral.integral_congr fun t ht ↦ Finset.sum_congr rfl fun y _ ↦ ?_
  rw [Set.uIcc_of_le hR0.nonneg_horizon] at ht
  rw [controlledRates_eq_mul_exp hR0 u ht, Pi.neg_apply, Pi.neg_apply, Pi.neg_apply,
    mul_assoc, ← reverseKernel_eq_exp_mul_forwardKernel_neg]

/-- Reverse path-space Kullback–Leibler divergence `KL(ℙ_0 ‖ ℙ_u)` in `ℝ` (`toReal`). -/
theorem toReal_klDiv_jumpPathLaw_reverse_controlledRates {X : Type*} [Fintype X] [DecidableEq X]
    [MeasurableSpace X] [DiscreteMeasurableSpace X] {R0 u : ℝ → X → X → ℝ} {T : ℝ}
    (hR0 : IsBoundedJumpRate R0 T) (hu : IsBoundedControl u T) (x₀ : X) :
    (klDiv (jumpPathLaw R0 x₀ T) (jumpPathLaw (controlledRates R0 u) x₀ T)).toReal =
      ∫ γ, (∫ t in 0..T, ∑ y : X,
        R0 t (pathStateAt γ t) y * reverseKernel (u t (pathStateAt γ t) y))
        ∂jumpPathLaw R0 x₀ T := by
  rw [klDiv_jumpPathLaw_reverse_controlledRates hR0 hu x₀, ENNReal.toReal_ofReal]
  refine integral_nonneg fun γ ↦ intervalIntegral.integral_nonneg hR0.nonneg_horizon fun t ht ↦
    Finset.sum_nonneg fun y _ ↦ mul_nonneg (hR0.rate_nonneg t ht _ y)
      (reverseKernel_nonneg _)

/-- Forward path-space Kullback–Leibler divergence `KL(ℙ_u ‖ ℙ_0)` expressed as the expected time
integral of `perStateForwardAction`. -/
theorem toReal_klDiv_jumpPathLaw_eq_perStateForwardAction {X : Type*} [Fintype X] [DecidableEq X]
    [MeasurableSpace X] [DiscreteMeasurableSpace X] {R0 u : ℝ → X → X → ℝ} {T : ℝ}
    (hR0 : IsBoundedJumpRate R0 T) (hu : IsBoundedControl u T) (x₀ : X) :
    (klDiv (jumpPathLaw (controlledRates R0 u) x₀ T) (jumpPathLaw R0 x₀ T)).toReal =
      ∫ γ, (∫ t in 0..T, perStateForwardAction (R0 t (pathStateAt γ t)) (u t (pathStateAt γ t)))
        ∂jumpPathLaw (controlledRates R0 u) x₀ T :=
  toReal_klDiv_jumpPathLaw_controlledRates hR0 hu x₀

/-- Reverse path-space Kullback–Leibler divergence `KL(ℙ_0 ‖ ℙ_u)` expressed as the expected time
integral of `perStateReverseAction`. -/
theorem toReal_klDiv_jumpPathLaw_reverse_eq_perStateReverseAction {X : Type*} [Fintype X]
    [DecidableEq X] [MeasurableSpace X] [DiscreteMeasurableSpace X] {R0 u : ℝ → X → X → ℝ}
    {T : ℝ} (hR0 : IsBoundedJumpRate R0 T) (hu : IsBoundedControl u T) (x₀ : X) :
    (klDiv (jumpPathLaw R0 x₀ T) (jumpPathLaw (controlledRates R0 u) x₀ T)).toReal =
      ∫ γ, (∫ t in 0..T, perStateReverseAction (R0 t (pathStateAt γ t)) (u t (pathStateAt γ t)))
        ∂jumpPathLaw R0 x₀ T :=
  toReal_klDiv_jumpPathLaw_reverse_controlledRates hR0 hu x₀

end Papers.arxiv_2610_31361
