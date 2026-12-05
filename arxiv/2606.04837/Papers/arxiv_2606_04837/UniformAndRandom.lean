module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Deelan Cunden, Noemi Cuppone,
   Giovanni Gramegna, Pierpaolo Vivo, "Maximal Minimal Spacing for Random Points",
   arXiv:2606.04837, https://arxiv.org/abs/2606.04837, DOI:
   https://doi.org/10.1007/s10955-026-03680-5. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_04837.Defs
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.UniformOn
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.PowerSeries.Exp
public import Mathlib.RingTheory.PowerSeries.WellKnown
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import TauCeti.Data.Fin.Tuple.OrderStatistic
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.LinearAlgebra.Finsupp.Pi
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Basic
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.MeasurableSpace.StrictMono
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Distributions.Dirichlet.Density
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Gamma.Cdf
import TauCeti.Probability.Distributions.Gamma.Pi
import TauCeti.Probability.Distributions.Gamma.Sum
import TauCeti.Probability.Distributions.OrderStatistic.Joint
import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# Normalized Exponential Walk, Uniform Order Statistics, and Random Selection

This module establishes two results for the max-min spacing problem in Sections 3 and 6
of `MaxMinSpacing_arXiv.tex` (`arXiv:2606.04837`):

1. **Normalized exponential spacings and uniform order-statistic equivalence**:
   For i.i.d. rate-1 exponential spacings `(T_j)_{j ≥ 0}` with partial sums `P_n = ∑_{j < n} T_j`,
   the total range `W = P_N` has law `Gamma(N, 1)` and is independent of the normalized points
   `Y_k = P_{k+1} / P_N` (`0 ≤ k < N - 1`), whose joint density on `(0, 1)^{N-1}` is `(N - 1)!` on
   the strictly increasing simplex. Consequently, `W` is independent of the relative max-min
   spacing `\widetilde{S}` (`relMaxMinSpacing`), `S^* = W \widetilde{S}` almost surely, and
   `\widetilde{S}` coincides in distribution with `maxMinSpacing` of `N - 1` i.i.d.
   `Uniform[0, 1]` order statistics bordered by `0` and `1`.

2. **Comparison with random selection `S_rand`**:
   Choosing an admissible selection `I` uniformly at random from `I_{M,N}` independently of the
   spacings yields `S_rand ≤ S^*` almost surely and `ℙ(S_rand ≥ s) ≤ ℙ(S^* ≥ s)` (with equality
   at `M = 1` and `M = N`). For i.i.d. rate-1 exponential gaps, we prove the block-sum joint law,
   conditional Gamma survival formula, composition sum (`eq:Srand-tail-compositions`), generating
   function identities (`PowerSeries ℝ` and `HasSum` for `‖x‖ < 1`), and closed binomial tail
   representation (`eq:Srand-tail`).

## Main declarations

* `normWalk`, `expNormalizedPoints`, `unifOrderWalk`, `randSelectionMinSpacing`,
  `positiveCompositions`.
* `hasLaw_walkPos_expMeasure_one`, `hasLaw_walkPos_prod_expNormalizedPoints`,
  `hasLaw_expNormalizedPoints`, `indepFun_walkPos_expNormalizedPoints`.
* `indepFun_walkPos_relMaxMinSpacing`, `maxMinSpacing_walkPos_ae_eq_mul_relMaxMinSpacing`,
  `identDistrib_expNormalizedPoints_orderStatistic`,
  `identDistrib_relMaxMinSpacing_unifOrderWalk`, `ae_strictMono_unifOrderWalk`.
* `randSelectionMinSpacing_ae_le_maxMinSpacing`, `measureReal_le_randSelectionMinSpacing_le`,
  `hasLaw_blockSums_of_isAdmissibleSelection`, `measureReal_le_selectionMinSpacing_walkPos`,
  `measureReal_le_randSelectionMinSpacing_eq_sum_admissibleSelections`,
  `measureReal_le_randSelectionMinSpacing_eq_sum_positiveCompositions`.
* `one_sub_X_mul_mk_tailSum_powerSeries`, `mk_tailSum_powerSeries_eq`,
  `hasSum_tailSum_mul_pow`, `tsum_tailSum_mul_pow`, `measureReal_le_randSelectionMinSpacing_eq`,
  `randSelectionMinSpacing_ae_eq_maxMinSpacing_one`,
  `randSelectionMinSpacing_ae_eq_maxMinSpacing_self`.

## Source correspondence

`MaxMinSpacing_arXiv.tex` (`arXiv:2606.04837`):
* `\label{rmk:unif}` (lines 687–692) and lines 1347–1418: `normWalk`, `expNormalizedPoints`,
  `unifOrderWalk`, `hasLaw_walkPos_expMeasure_one`, `indepFun_walkPos_expNormalizedPoints`,
  `hasLaw_expNormalizedPoints`, `indepFun_walkPos_relMaxMinSpacing`,
  `identDistrib_relMaxMinSpacing_unifOrderWalk`, `ae_strictMono_unifOrderWalk`.
* Lines 703–750: `randSelectionMinSpacing`, `randSelectionMinSpacing_ae_le_maxMinSpacing`,
  `measureReal_le_selectionMinSpacing_walkPos`,
  generating function (`one_sub_X_mul_mk_tailSum_powerSeries`, `hasSum_tailSum_mul_pow`),
  `\label{eq:Srand-tail}` (`measureReal_le_randSelectionMinSpacing_eq`), and `M = 1` / `M = N`
  coincidence (`randSelectionMinSpacing_ae_eq_maxMinSpacing_*`).

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory Set Finset
open scoped ENNReal

namespace Papers.arxiv_2606_04837

/-! ### Normalized walk and uniform order-statistic walk -/

/-- Normalized configuration `(P n - P 0) / (P N - P 0)` on `[0, 1]`. -/
noncomputable def normWalk (P : ℕ → ℝ) (N n : ℕ) : ℝ :=
  (P n - P 0) / (P N - P 0)

/-- Definitional unfolding of `normWalk`. -/
theorem normWalk_def (P : ℕ → ℝ) (N : ℕ) :
    normWalk P N = fun n ↦ (P n - P 0) / (P N - P 0) :=
  (rfl)

@[simp]
theorem normWalk_apply (P : ℕ → ℝ) (N n : ℕ) :
    normWalk P N n = (P n - P 0) / (P N - P 0) :=
  (rfl)

theorem normWalk_zero (P : ℕ → ℝ) (N : ℕ) : normWalk P N 0 = 0 := by simp

theorem normWalk_self {P : ℕ → ℝ} {N : ℕ} (hPN : P N ≠ P 0) : normWalk P N N = 1 := by
  simp [sub_ne_zero.mpr hPN]

theorem monotone_normWalk {P : ℕ → ℝ} (hP : Monotone P) (N : ℕ) : Monotone (normWalk P N) := by
  intro m n hmn
  simp only [normWalk_apply]
  exact div_le_div_of_nonneg_right (sub_le_sub_right (hP hmn) _)
    (sub_nonneg.mpr (hP (Nat.zero_le N)))

theorem maxMinSpacing_normWalk {M N : ℕ} (hM : 1 ≤ M) (hMN : M ≤ N) {P : ℕ → ℝ}
    (hP : P 0 ≤ P N) :
    maxMinSpacing M N (normWalk P N) = relMaxMinSpacing M N P := by
  have hM0 : 0 < M := Nat.lt_of_lt_of_le Nat.zero_lt_one hM
  have hshift : ∀ i, selectionMinSpacing M (fun n ↦ P n - P 0) i = selectionMinSpacing M P i :=
    fun i ↦ by simp only [selectionMinSpacing_of_pos hM0, sub_sub_sub_cancel_right]
  have hmax_shift : maxMinSpacing M N (fun n ↦ P n - P 0) = maxMinSpacing M N P := by
    simp only [maxMinSpacing_of_le hM hMN, hshift]
  rcases hP.eq_or_lt with hEq | hLt
  · have hzero : normWalk P N = fun _ ↦ 0 := funext fun n ↦ by simp [normWalk_apply, hEq]
    have hsel0 : ∀ i, selectionMinSpacing M (fun _ : ℕ ↦ (0 : ℝ)) i = 0 := fun i ↦ by
      rw [selectionMinSpacing_of_pos hM0]
      exact le_antisymm (le_trans (Finset.inf'_le _ (Finset.mem_univ (⟨0, hM0⟩ : Fin M)))
        (by simp)) (Finset.le_inf' _ _ fun _ _ ↦ by simp)
    rw [hzero, maxMinSpacing_of_le hM hMN, relMaxMinSpacing_def, hEq, sub_self, div_zero]
    simp_rw [hsel0]
    exact le_antisymm (Finset.sup'_le _ _ fun _ _ ↦ le_rfl)
      (Finset.le_sup' (fun _ ↦ (0 : ℝ)) (admissibleSelections_nonempty hM hMN).choose_spec)
  · have hinv : 0 ≤ (P N - P 0)⁻¹ := inv_nonneg.mpr (sub_nonneg.mpr hLt.le)
    have hfun : normWalk P N = fun n ↦ (P N - P 0)⁻¹ * (P n - P 0) :=
      funext fun n ↦ by rw [normWalk_apply, div_eq_inv_mul]
    rw [hfun, maxMinSpacing_const_mul hM hMN hinv, hmax_shift, relMaxMinSpacing_def,
      div_eq_inv_mul]

/-- Normalized interior points `(Y_1, ..., Y_{N-1})` with `Y_{k+1} = P_{k+1} / P_N`. -/
noncomputable def expNormalizedPoints {Ω : Type*} (T : ℕ → Ω → ℝ) (N : ℕ) (ω : Ω)
    (k : Fin (N - 1)) : ℝ :=
  walkPos (fun j ↦ T j ω) (k.1 + 1) / walkPos (fun j ↦ T j ω) N

/-- Definitional unfolding of `expNormalizedPoints`. -/
theorem expNormalizedPoints_def {Ω : Type*} (T : ℕ → Ω → ℝ) (N : ℕ) :
    expNormalizedPoints T N = fun ω k ↦
      walkPos (fun j ↦ T j ω) (k.1 + 1) / walkPos (fun j ↦ T j ω) N :=
  (rfl)

@[simp]
theorem expNormalizedPoints_apply {Ω : Type*} (T : ℕ → Ω → ℝ) (N : ℕ) (ω : Ω)
    (k : Fin (N - 1)) :
    expNormalizedPoints T N ω k =
      walkPos (fun j ↦ T j ω) (k.1 + 1) / walkPos (fun j ↦ T j ω) N :=
  (rfl)

@[fun_prop]
theorem measurable_expNormalizedPoints {Ω : Type*} [MeasurableSpace Ω] {T : ℕ → Ω → ℝ}
    (hT : ∀ j, Measurable (T j)) (N : ℕ) :
    Measurable (expNormalizedPoints T N) := by
  refine measurable_pi_iff.mpr fun k ↦ ?_
  simp_rw [expNormalizedPoints_apply]
  exact (measurable_walkPos hT (k.1 + 1)).div (measurable_walkPos hT N)

theorem aemeasurable_expNormalizedPoints {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {T : ℕ → Ω → ℝ} (hT : ∀ j, AEMeasurable (T j) P) (N : ℕ) :
    AEMeasurable (expNormalizedPoints T N) P := by
  refine aemeasurable_pi_iff.mpr fun k ↦ ?_
  simp_rw [expNormalizedPoints_apply]
  exact (aemeasurable_walkPos hT (k.1 + 1)).div (aemeasurable_walkPos hT N)

/-- Uniform order-statistic configuration `0 = U_{0:N-1}, U_{1:N-1}, ..., U_{N-1:N-1}, 1`. -/
noncomputable def unifOrderWalk {Ω' : Type*} (N : ℕ) (U : Fin (N - 1) → Ω' → ℝ) (ω : Ω')
    (n : ℕ) : ℝ :=
  if h0 : n = 0 then 0
  else if hN : n < N then TauCeti.orderStatistic ⟨n - 1, by omega⟩ (fun j ↦ U j ω)
  else 1

/-- Definitional unfolding of `unifOrderWalk`. -/
theorem unifOrderWalk_def {Ω' : Type*} (N : ℕ) (U : Fin (N - 1) → Ω' → ℝ) (ω : Ω') :
    unifOrderWalk N U ω = fun n ↦
      if h0 : n = 0 then 0
      else if hN : n < N then TauCeti.orderStatistic ⟨n - 1, by omega⟩ (fun j ↦ U j ω)
      else 1 :=
  (rfl)

@[simp]
theorem unifOrderWalk_zero {Ω' : Type*} (N : ℕ) (U : Fin (N - 1) → Ω' → ℝ) (ω : Ω') :
    unifOrderWalk N U ω 0 = 0 := by simp [unifOrderWalk]

@[simp]
theorem unifOrderWalk_of_pos_lt {Ω' : Type*} {N n : ℕ} (hn0 : 0 < n) (hnN : n < N)
    (U : Fin (N - 1) → Ω' → ℝ) (ω : Ω') :
    unifOrderWalk N U ω n = TauCeti.orderStatistic ⟨n - 1, by omega⟩ (fun j ↦ U j ω) := by
  simp [unifOrderWalk, hn0.ne', hnN]

@[simp]
theorem unifOrderWalk_of_le {Ω' : Type*} {N n : ℕ} (hn0 : 0 < n) (hNn : N ≤ n)
    (U : Fin (N - 1) → Ω' → ℝ) (ω : Ω') :
    unifOrderWalk N U ω n = 1 := by
  simp [unifOrderWalk, hn0.ne', Nat.not_lt.mpr hNn]

theorem unifOrderWalk_self {Ω' : Type*} {N : ℕ} (hN : 1 ≤ N) (U : Fin (N - 1) → Ω' → ℝ)
    (ω : Ω') :
    unifOrderWalk N U ω N = 1 :=
  unifOrderWalk_of_le hN le_rfl U ω

@[fun_prop]
theorem measurable_unifOrderWalk {Ω' : Type*} [MeasurableSpace Ω'] {N : ℕ}
    {U : Fin (N - 1) → Ω' → ℝ} (hU : ∀ j, Measurable (U j)) (n : ℕ) :
    Measurable (fun ω ↦ unifOrderWalk N U ω n) := by
  by_cases hn0 : n = 0
  · subst hn0; simp_rw [unifOrderWalk_zero]; exact measurable_const
  · have hpos : 0 < n := Nat.pos_of_ne_zero hn0
    by_cases hnN : n < N
    · simp_rw [unifOrderWalk_of_pos_lt hpos hnN]
      exact (TauCeti.measurable_orderStatistic ⟨n - 1, by omega⟩).comp (measurable_pi_iff.mpr hU)
    · simp_rw [unifOrderWalk_of_le hpos (Nat.le_of_not_lt hnN)]; exact measurable_const

theorem aemeasurable_unifOrderWalk {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} {N : ℕ}
    {U : Fin (N - 1) → Ω' → ℝ} (hU : ∀ j, AEMeasurable (U j) P') (n : ℕ) :
    AEMeasurable (fun ω ↦ unifOrderWalk N U ω n) P' := by
  by_cases hn0 : n = 0
  · subst hn0; simp_rw [unifOrderWalk_zero]; exact aemeasurable_const
  · have hpos : 0 < n := Nat.pos_of_ne_zero hn0
    by_cases hnN : n < N
    · simp_rw [unifOrderWalk_of_pos_lt hpos hnN]
      exact (TauCeti.measurable_orderStatistic ⟨n - 1, by omega⟩).comp_aemeasurable
        (aemeasurable_pi_iff.mpr hU)
    · simp_rw [unifOrderWalk_of_le hpos (Nat.le_of_not_lt hnN)]; exact aemeasurable_const

/-! ### Normalized configuration map and Dirichlet change of variables -/

/-- Border a tuple `y : Fin (N - 1) → ℝ` by `0` at index `0` and `1` at indices `≥ N`. -/
private def unitBridgeWalk (N : ℕ) (y : Fin (N - 1) → ℝ) (n : ℕ) : ℝ :=
  if h0 : n = 0 then 0
  else if hN : n < N then y ⟨n - 1, by omega⟩
  else 1

private theorem measurable_unitBridgeWalk (N n : ℕ) :
    Measurable (fun y : Fin (N - 1) → ℝ ↦ unitBridgeWalk N y n) := by
  by_cases hn0 : n = 0
  · subst hn0
    rw [show (fun y : Fin (N - 1) → ℝ ↦ unitBridgeWalk N y 0) = fun _ ↦ 0 from
      funext fun y ↦ by simp [unitBridgeWalk]]
    exact measurable_const
  · by_cases hnN : n < N
    · rw [show (fun y : Fin (N - 1) → ℝ ↦ unitBridgeWalk N y n) = fun y ↦ y ⟨n - 1, by omega⟩ from
        funext fun y ↦ by simp [unitBridgeWalk, hn0, hnN]]
      exact measurable_pi_apply _
    · rw [show (fun y : Fin (N - 1) → ℝ ↦ unitBridgeWalk N y n) = fun _ ↦ 1 from
        funext fun y ↦ by simp [unitBridgeWalk, hn0, hnN]]
      exact measurable_const

private theorem unitBridgeWalk_orderStatistic {Ω' : Type*} {N : ℕ}
    (U : Fin (N - 1) → Ω' → ℝ) (ω : Ω') :
    unitBridgeWalk N (fun k ↦ TauCeti.orderStatistic k (fun j ↦ U j ω)) =
      unifOrderWalk N U ω := by
  funext n
  by_cases hn0 : n = 0
  · simp [unitBridgeWalk, unifOrderWalk, hn0]
  · by_cases hnN : n < N <;> simp [unitBridgeWalk, unifOrderWalk, hn0, hnN]

private theorem relMaxMinSpacing_eq_maxMinSpacing_unitBridgeWalk {M N : ℕ} (hM : 1 ≤ M)
    (hMN : M ≤ N) {P : ℕ → ℝ} (hP0 : P 0 = 0) (hPN : 0 < P N) :
    relMaxMinSpacing M N P =
      maxMinSpacing M N (unitBridgeWalk N fun k : Fin (N - 1) ↦ P (k.1 + 1) / P N) := by
  have hN0 : N ≠ 0 := by omega
  have hM0 : 0 < M := Nat.lt_of_lt_of_le Nat.zero_lt_one hM
  rw [← maxMinSpacing_normWalk hM hMN (by linarith), maxMinSpacing_of_le hM hMN,
    maxMinSpacing_of_le hM hMN]
  refine Finset.sup'_congr (admissibleSelections_nonempty hM hMN) rfl fun i hi ↦ ?_
  rw [selectionMinSpacing_of_pos hM0, selectionMinSpacing_of_pos hM0]
  refine congrArg _ (funext fun j ↦ ?_)
  have hpt : ∀ r : Fin (M + 1),
      normWalk P N (i r) =
        unitBridgeWalk N (fun k : Fin (N - 1) ↦ P (k.1 + 1) / P N) (i r) := fun r ↦ by
    have hir_le : i r ≤ N := isAdmissibleSelection_le_self (mem_admissibleSelections.mp hi) r
    by_cases h0 : i r = 0
    · simp [normWalk_apply, unitBridgeWalk, h0]
    · by_cases hlt : i r < N
      · have hsub : (i r - 1) + 1 = i r := Nat.sub_add_cancel (Nat.pos_of_ne_zero h0)
        simp [normWalk_apply, unitBridgeWalk, h0, hlt, hP0, hsub]
      · have heq : i r = N := le_antisymm hir_le (Nat.le_of_not_lt hlt)
        simp [normWalk_apply, unitBridgeWalk, heq, hN0, hP0, hPN.ne']
  rw [hpt j.succ, hpt j.castSucc]

/-! ### Partial sums, Dirichlet normalization, and independence -/

/-- The total range `P_N = ∑_{j < N} T_j` has law `Gamma(N, 1)`. -/
theorem hasLaw_walkPos_expMeasure_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℕ} (hN : 1 ≤ N) {T : ℕ → Ω → ℝ} (hindep : iIndepFun T P)
    (hlaw : ∀ j, HasLaw (T j) (expMeasure 1) P) :
    HasLaw (fun ω ↦ walkPos (fun j ↦ T j ω) N) (gammaMeasure N 1) P := by
  have hne : (Finset.range N).Nonempty := Finset.nonempty_range_iff.mpr (by omega)
  have hsum : (fun ω ↦ walkPos (fun j ↦ T j ω) N) = fun ω ↦ ∑ j ∈ Finset.range N, T j ω :=
    funext fun ω ↦ walkPos_def (fun j ↦ T j ω) ▸ rfl
  rw [hsum]
  have hlaw_gamma : ∀ j ∈ Finset.range N, HasLaw (T j) (gammaMeasure 1 1) P := fun j _ ↦ by
    simpa only [expMeasure] using hlaw j
  simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] using
    hindep.hasLaw_sum_gammaMeasure (s := Finset.range N) zero_lt_one hne
      (fun _ _ ↦ zero_lt_one) hlaw_gamma

private def cumSumLinearEquiv (m : ℕ) : (Fin m → ℝ) ≃ₗ[ℝ] (Fin m → ℝ) where
  toFun u k := ∑ j : Fin m, if j ≤ k then u j else 0
  map_add' u v := by
    ext k; simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> simp
  map_smul' c u := by
    ext k; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> simp
  invFun y j := if h0 : j.1 = 0 then y j else y j - y ⟨j.1 - 1, by omega⟩
  left_inv u := by
    ext j
    by_cases hj : j.1 = 0
    · simp only [hj, ↓reduceDIte]
      rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hk
        have hnk : ¬ k ≤ j := fun h ↦ hk (Fin.ext (by rw [Fin.le_def] at h; omega))
        simp [hnk]
      · exact fun h ↦ absurd (Finset.mem_univ _) h
    · simp only [hj, ↓reduceDIte]
      let prev : Fin m := ⟨j.1 - 1, by omega⟩
      have hsub : ∀ k : Fin m, (if k ≤ j then u k else 0) - (if k ≤ prev then u k else 0) =
          if k = j then u k else 0 := fun k ↦ by
        rcases eq_or_ne k j with rfl | hkj
        · have hnp : ¬ k ≤ prev := by rw [Fin.le_def]; dsimp only [prev]; omega
          simp [hnp]
        · have hiff : k ≤ j ↔ k ≤ prev := by
            simp only [Fin.le_def, prev]; have : k.1 ≠ j.1 := fun h ↦ hkj (Fin.ext h); omega
          by_cases h : k ≤ prev <;> simp [hkj, h, hiff.mpr, (not_iff_not.mpr hiff).mpr]
      rw [← Finset.sum_sub_distrib]
      exact (Finset.sum_congr rfl fun k _ ↦ hsub k).trans (by simp)
  right_inv y := by
    ext k; dsimp only
    induction hk : k.1 generalizing k with
    | zero =>
      rw [Finset.sum_eq_single k]
      · simp [hk]
      · intro j _ hj
        have hnj : ¬ j ≤ k := fun h ↦ hj (Fin.ext (by rw [Fin.le_def] at h; omega))
        simp [hnj]
      · exact fun h ↦ absurd (Finset.mem_univ _) h
    | succ r ih =>
      let prev : Fin m := ⟨r, by omega⟩
      have hsplit : ∀ j : Fin m, (if j ≤ k then
            (if h0 : j.1 = 0 then y j else y j - y ⟨j.1 - 1, by omega⟩) else 0) =
          (if j ≤ prev then
            (if h0 : j.1 = 0 then y j else y j - y ⟨j.1 - 1, by omega⟩) else 0) +
          (if j = k then y k - y prev else 0) := fun j ↦ by
        rcases eq_or_ne j k with rfl | hjk
        · have hnp : ¬ j ≤ prev := by rw [Fin.le_def]; dsimp only [prev]; omega
          simp [hnp, hk, prev]
        · have hiff : j ≤ k ↔ j ≤ prev := by
            simp only [Fin.le_def, prev]; have : j.1 ≠ k.1 := fun h ↦ hjk (Fin.ext h); omega
          by_cases h : j ≤ prev <;> simp [hjk, h, hiff.mpr, (not_iff_not.mpr hiff).mpr]
      simp_rw [hsplit, Finset.sum_add_distrib]
      rw [ih prev rfl]
      simp

private theorem det_cumSumLinearEquiv (m : ℕ) :
    LinearMap.det (cumSumLinearEquiv m : (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ)) = 1 := by
  let M : Matrix (Fin m) (Fin m) ℝ :=
    LinearMap.toMatrix' (cumSumLinearEquiv m : (Fin m → ℝ) →ₗ[ℝ] _)
  have hM : M = Matrix.of (fun i j : Fin m ↦ if j ≤ i then (1 : ℝ) else 0) := by
    ext i j
    simp only [M, LinearMap.toMatrix'_apply, cumSumLinearEquiv, LinearMap.coe_mk, AddHom.coe_mk,
      Pi.single_apply, Matrix.of_apply]
    by_cases hji : j ≤ i
    · rw [ite_eq_left hji, Finset.sum_eq_single j (fun x _ hx ↦ by simp [hx])
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp [hji]
    · rw [ite_eq_right hji]
      exact Finset.sum_eq_zero fun x _ ↦ by
        split_ifs with hxi hxj
        · subst hxj; exact absurd hxi hji
        · rfl
        · rfl
  have hlow : M.IsLowerTriangular := fun i j hij ↦ by
    have hij' : i < j := hij
    rw [hM, Matrix.of_apply, ite_eq_right (not_le_of_gt hij')]
  rw [← LinearMap.det_toMatrix', show LinearMap.toMatrix' (cumSumLinearEquiv m : _ →ₗ[ℝ] _) = M
    from rfl, Matrix.det_of_isLowerTriangular M hlow]
  exact Finset.prod_eq_one fun i _ ↦ by rw [hM, Matrix.of_apply, ite_eq_left le_rfl]

private noncomputable def cumSumMeasurableEquiv (m : ℕ) : (Fin m → ℝ) ≃ᵐ (Fin m → ℝ) where
  toEquiv := (cumSumLinearEquiv m).toEquiv
  measurable_toFun :=
    (cumSumLinearEquiv m : (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ)).continuous_of_finiteDimensional.measurable
  measurable_invFun :=
    ((cumSumLinearEquiv m).symm : (Fin m → ℝ) →ₗ[ℝ]
      (Fin m → ℝ)).continuous_of_finiteDimensional.measurable

private theorem measurePreserving_cumSumMeasurableEquiv (m : ℕ) :
    MeasurePreserving (cumSumMeasurableEquiv m) volume volume := by
  refine ⟨(cumSumMeasurableEquiv m).measurable, ?_⟩
  have hmap := Real.map_linearMap_volume_pi_eq_smul_volume_pi
    (f := (cumSumLinearEquiv m : (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ)))
    (by rw [det_cumSumLinearEquiv]; exact one_ne_zero)
  simpa [det_cumSumLinearEquiv, cumSumMeasurableEquiv] using hmap

private theorem mem_dirichletChartRegion_cumSum_iff {N m : ℕ} (i₀ : Fin N)
    (eIdx : Fin m ≃ {i : Fin N // i ≠ i₀}) (y : Fin m → ℝ) :
    (fun i : {i : Fin N // i ≠ i₀} ↦ (cumSumLinearEquiv m).symm y (eIdx.symm i)) ∈
      TauCeti.Probability.dirichletChartRegion i₀ ↔
      StrictMono y ∧ ∀ k : Fin m, y k ∈ Ioo (0 : ℝ) 1 := by
  let u := (cumSumLinearEquiv m).symm y
  have hyu : y = cumSumLinearEquiv m u := ((cumSumLinearEquiv m).apply_symm_apply y).symm
  rw [TauCeti.Probability.mem_dirichletChartRegion_iff,
    show (∀ j : {i : Fin N // i ≠ i₀}, 0 < u (eIdx.symm j)) ↔ ∀ j : Fin m, 0 < u j from
      ⟨fun h j ↦ by simpa using h (eIdx j), fun h j ↦ h _⟩,
    Fintype.sum_equiv eIdx.symm _ _ fun _ ↦ rfl]
  constructor
  · rintro ⟨hu_pos, hu_sum⟩
    have hy_val : ∀ k : Fin m, y k = ∑ j : Fin m, if j ≤ k then u j else 0 := fun k ↦ by
      rw [hyu]; rfl
    refine ⟨fun a b hab ↦ ?_, fun k ↦ ?_⟩
    · rw [hy_val a, hy_val b, ← sub_pos, ← Finset.sum_sub_distrib]
      have hterm : ∀ j : Fin m, (if j ≤ b then u j else 0) - (if j ≤ a then u j else 0) =
          if a < j ∧ j ≤ b then u j else 0 := fun j ↦ by
        by_cases hja : j ≤ a
        · simp [hja, hja.trans hab.le, not_lt.mpr hja]
        · by_cases hjb : j ≤ b <;> simp [hja, hjb, lt_of_not_ge hja]
      simp_rw [hterm]
      exact Finset.sum_pos' (fun j _ ↦ by split_ifs <;> [exact (hu_pos j).le; exact le_rfl])
        ⟨b, Finset.mem_univ b, by simp [hab, hu_pos b]⟩
    · have hm : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le _) k.isLt
      refine ⟨?_, ?_⟩
      · rw [hy_val k]
        exact Finset.sum_pos' (fun j _ ↦ by split_ifs <;> [exact (hu_pos j).le; exact le_rfl])
          ⟨⟨0, hm⟩, Finset.mem_univ _, by simp [Fin.le_def, hu_pos ⟨0, hm⟩]⟩
      · rw [hy_val k]
        exact lt_of_le_of_lt (Finset.sum_le_sum fun j _ ↦ by
          split_ifs <;> [exact le_rfl; exact (hu_pos j).le]) hu_sum
  · rintro ⟨hmono, hy_mem⟩
    refine ⟨fun j ↦ ?_, ?_⟩
    · change 0 < if h0 : j.1 = 0 then y j else y j - y ⟨j.1 - 1, by omega⟩
      by_cases hj : j.1 = 0
      · simp only [hj, ↓reduceDIte]; exact (hy_mem j).1
      · simp only [hj, ↓reduceDIte]
        exact sub_pos.mpr (hmono (by simp only [Fin.lt_def]; omega))
    · cases m with
      | zero => simp
      | succ r =>
        have hlast : ∑ j : Fin (r + 1), u j = y (Fin.last r) := by
          conv_rhs => rw [hyu]
          dsimp only [cumSumLinearEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
          exact (Finset.sum_congr rfl fun j _ ↦ by simp [Fin.le_last j]).symm
        rw [hlast]; exact (hy_mem (Fin.last r)).2

/-- Joint law of `W = P_N` and the normalized points `(Y_1, ..., Y_{N-1})`. -/
theorem hasLaw_walkPos_prod_expNormalizedPoints {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℕ} (hN : 1 ≤ N) {T : ℕ → Ω → ℝ} (hindep : iIndepFun T P)
    (hlaw : ∀ j, HasLaw (T j) (expMeasure 1) P) :
    HasLaw (fun ω ↦ (walkPos (fun j ↦ T j ω) N, expNormalizedPoints T N ω))
      ((gammaMeasure N 1).prod
        (volume.withDensity
          ({y : Fin (N - 1) → ℝ | StrictMono y ∧ ∀ i, y i ∈ Ioo (0 : ℝ) 1}.indicator
            fun _ ↦ ((N - 1).factorial : ℝ≥0∞)))) P := by
  let i₀ : Fin N := ⟨N - 1, by omega⟩
  let eIdx : Fin (N - 1) ≃ {i : Fin N // i ≠ i₀} :=
    { toFun := fun k ↦ ⟨⟨k.1, by omega⟩, by simp [i₀, Fin.ext_iff]; omega⟩
      invFun := fun i ↦ ⟨i.1.1, by
        have h1 := i.1.2
        have h2 : i.1.1 ≠ N - 1 := by simpa [i₀, Fin.ext_iff] using i.2
        omega⟩
      left_inv := fun _ ↦ by ext; rfl
      right_inv := fun _ ↦ by ext; rfl }
  have hpi : HasLaw (fun ω (j : Fin N) ↦ T j.1 ω)
      (Measure.pi fun _ : Fin N ↦ gammaMeasure 1 1) P :=
    (hindep.precomp Fin.val_injective).hasLaw_pi fun j ↦ by
      simpa only [expMeasure] using hlaw j.1
  have hsplit := (TauCeti.measurePreserving_piSplitAt (fun _ : Fin N ↦ gammaMeasure 1 1)
    i₀).fun_comp_hasLaw hpi
  have hdir_map := TauCeti.Probability.map_dirichletChartCoords_prod_gammaMeasure
    (a := fun _ : Fin N ↦ (1 : ℝ)) (fun _ ↦ zero_lt_one) i₀
  have hdir : HasLaw (fun ω ↦ TauCeti.Probability.dirichletChartCoords i₀
        (Equiv.piSplitAt i₀ (fun _ ↦ ℝ) fun j ↦ T j.1 ω))
      ((gammaMeasure (N : ℝ) 1).prod
        ((volume : Measure ({i : Fin N // i ≠ i₀} → ℝ)).withDensity
          (TauCeti.Probability.dirichletChartPDF (fun _ ↦ 1) i₀))) P := by
    have h1 := (hasLaw_map
      (TauCeti.Probability.measurable_dirichletChartCoords i₀).aemeasurable).fun_comp hsplit
    rw [hdir_map] at h1
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one] using h1
  let e₁ : ({i : Fin N // i ≠ i₀} → ℝ) ≃ᵐ (Fin (N - 1) → ℝ) :=
    (MeasurableEquiv.piCongrLeft (fun _ : {i : Fin N // i ≠ i₀} ↦ ℝ) eIdx).symm
  let eTotal : ({i : Fin N // i ≠ i₀} → ℝ) ≃ᵐ (Fin (N - 1) → ℝ) :=
    e₁.trans (cumSumMeasurableEquiv (N - 1))
  have heTotal : MeasurePreserving eTotal volume volume :=
    (measurePreserving_cumSumMeasurableEquiv (N - 1)).comp
      ((MeasureTheory.volume_measurePreserving_piCongrLeft (fun _ ↦ ℝ) eIdx).symm _)
  have hpdf : TauCeti.Probability.dirichletChartPDF (fun _ ↦ 1) i₀ =
      (TauCeti.Probability.dirichletChartRegion i₀).indicator
        (fun _ ↦ ((N - 1).factorial : ℝ≥0∞)) := by
    have hN_cast : (N : ℝ) = ((N - 1 : ℕ) : ℝ) + 1 := by
      exact_mod_cast (Nat.sub_add_cancel hN).symm
    funext x
    by_cases hx : x ∈ TauCeti.Probability.dirichletChartRegion i₀
    · rw [TauCeti.Probability.dirichletChartPDF_of_mem _ hx, indicator_of_mem hx]
      simp [hN_cast, Real.Gamma_nat_eq_factorial]
    · rw [TauCeti.Probability.dirichletChartPDF_of_notMem _ hx, indicator_of_notMem hx]
  have hmap_with : ((volume : Measure ({i : Fin N // i ≠ i₀} → ℝ)).withDensity
        (TauCeti.Probability.dirichletChartPDF (fun _ ↦ 1) i₀)).map eTotal =
      volume.withDensity
        ({y : Fin (N - 1) → ℝ | StrictMono y ∧ ∀ i, y i ∈ Ioo (0 : ℝ) 1}.indicator
          fun _ ↦ ((N - 1).factorial : ℝ≥0∞)) := by
    rw [hpdf, eTotal.map_withDensity, heTotal.map_eq]
    congr 1
    funext y
    change (TauCeti.Probability.dirichletChartRegion i₀).indicator
        (fun _ ↦ ((N - 1).factorial : ℝ≥0∞))
        (fun i ↦ (cumSumLinearEquiv (N - 1)).symm y (eIdx.symm i)) = _
    by_cases hy : StrictMono y ∧ ∀ k : Fin (N - 1), y k ∈ Ioo (0 : ℝ) 1
    · rw [indicator_of_mem ((mem_dirichletChartRegion_cumSum_iff i₀ eIdx y).mpr hy),
        indicator_of_mem hy]
    · have hy' : (fun i ↦ (cumSumLinearEquiv (N - 1)).symm y (eIdx.symm i)) ∉
          TauCeti.Probability.dirichletChartRegion i₀ := by
        simpa [mem_dirichletChartRegion_cumSum_iff i₀ eIdx y] using hy
      rw [indicator_of_notMem hy', indicator_of_notMem hy]
  let eProd : (ℝ × ({i : Fin N // i ≠ i₀} → ℝ)) ≃ᵐ (ℝ × (Fin (N - 1) → ℝ)) :=
    (MeasurableEquiv.refl ℝ).prodCongr eTotal
  have hmp_prod : MeasurePreserving eProd
      ((gammaMeasure (N : ℝ) 1).prod
        ((volume : Measure ({i : Fin N // i ≠ i₀} → ℝ)).withDensity
          (TauCeti.Probability.dirichletChartPDF (fun _ ↦ 1) i₀)))
      ((gammaMeasure (N : ℝ) 1).prod
        (volume.withDensity
          ({y : Fin (N - 1) → ℝ | StrictMono y ∧ ∀ i, y i ∈ Ioo (0 : ℝ) 1}.indicator
            fun _ ↦ ((N - 1).factorial : ℝ≥0∞)))) :=
    ⟨eProd.measurable, by
      have heq : (eProd : _ → ℝ × (Fin (N - 1) → ℝ)) = Prod.map id eTotal := rfl
      rw [heq, ← Measure.map_prod_map _ _ measurable_id eTotal.measurable, Measure.map_id,
        hmap_with]⟩
  have hcomp := hmp_prod.fun_comp_hasLaw hdir
  have hpt : (fun ω ↦ eProd (TauCeti.Probability.dirichletChartCoords i₀
        (Equiv.piSplitAt i₀ (fun _ ↦ ℝ) fun j ↦ T j.1 ω))) =
      fun ω ↦ (walkPos (fun j ↦ T j ω) N, expNormalizedPoints T N ω) := by
    funext ω
    have hW : T i₀.1 ω + ∑ j : {i : Fin N // i ≠ i₀}, T j.1.1 ω =
        walkPos (fun j ↦ T j ω) N := by
      rw [← Fintype.sum_eq_add_sum_subtype_ne (fun j : Fin N ↦ T j.1 ω) i₀,
        Fin.sum_univ_eq_sum_range (fun j ↦ T j ω) N, walkPos_def]
    refine Prod.ext ?_ (funext fun k ↦ ?_)
    · change (TauCeti.Probability.dirichletChartCoords i₀
        (Equiv.piSplitAt i₀ (fun _ ↦ ℝ) fun j ↦ T j.1 ω)).1 = _
      simpa [TauCeti.Probability.dirichletChartCoords_fst] using hW
    · change (cumSumMeasurableEquiv (N - 1)) (e₁ (TauCeti.Probability.dirichletChartCoords i₀
        (Equiv.piSplitAt i₀ (fun _ ↦ ℝ) fun j ↦ T j.1 ω)).2) k = expNormalizedPoints T N ω k
      have hcoord : ∀ r : Fin (N - 1), e₁ (TauCeti.Probability.dirichletChartCoords i₀
          (Equiv.piSplitAt i₀ (fun _ ↦ ℝ) fun j ↦ T j.1 ω)).2 r =
          T r.1 ω / walkPos (fun j ↦ T j ω) N := fun r ↦ by
        change (Equiv.piCongrLeft (fun _ ↦ ℝ) eIdx).symm
          (TauCeti.Probability.dirichletChartCoords i₀
            (Equiv.piSplitAt i₀ (fun _ ↦ ℝ) fun j ↦ T j.1 ω)).2 r = _
        rw [Equiv.piCongrLeft_symm_apply, TauCeti.Probability.dirichletChartCoords_snd_apply]
        simp [Equiv.piSplitAt_apply, hW, eIdx]
      change (∑ r : Fin (N - 1), if r ≤ k then e₁ _ r else 0) = _
      simp_rw [hcoord, show ∀ r : Fin (N - 1),
          (if r ≤ k then T r.1 ω / walkPos (fun j ↦ T j ω) N else 0) =
          (if r.1 < k.1 + 1 then T r.1 ω else 0) / walkPos (fun j ↦ T j ω) N from fun r ↦ by
        by_cases hr : r ≤ k
        · have : r.1 < k.1 + 1 := Nat.lt_succ_of_le hr; simp [hr, this]
        · have : ¬ r.1 < k.1 + 1 := by rw [Fin.le_def] at hr; omega
          simp [hr, this]]
      rw [← Finset.sum_div, expNormalizedPoints_apply, walkPos_def]
      congr 1
      rw [← Finset.sum_filter]
      exact Finset.sum_bij (fun j _ ↦ (j : ℕ))
        (fun j hj ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
        (fun _ _ _ _ hab ↦ Fin.ext hab)
        (fun r hr ↦ by
          have hk := k.isLt
          have hr' := Finset.mem_range.mp hr
          exact ⟨⟨r, by omega⟩, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, Finset.mem_range.mp hr⟩, rfl⟩)
        (fun _ _ ↦ rfl)
  rwa [hpt] at hcomp

/-- The normalized points `(Y_1, ..., Y_{N-1})` have joint density `(N - 1)!` on the strictly
increasing open unit simplex. -/
theorem hasLaw_expNormalizedPoints {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℕ} (hN : 1 ≤ N) {T : ℕ → Ω → ℝ} (hindep : iIndepFun T P)
    (hlaw : ∀ j, HasLaw (T j) (expMeasure 1) P) :
    HasLaw (expNormalizedPoints T N)
      (volume.withDensity
        ({y : Fin (N - 1) → ℝ | StrictMono y ∧ ∀ i, y i ∈ Ioo (0 : ℝ) 1}.indicator
          fun _ ↦ ((N - 1).factorial : ℝ≥0∞))) P := by
  have hjoint := hasLaw_walkPos_prod_expNormalizedPoints hN hindep hlaw
  have _ : IsProbabilityMeasure (gammaMeasure (N : ℝ) 1) :=
    isProbabilityMeasure_gammaMeasure (Nat.cast_pos.mpr hN) one_pos
  simpa only [Measure.map_snd_prod, measure_univ, one_smul] using
    (hasLaw_map measurable_snd.aemeasurable).fun_comp hjoint

/-- `W = P_N` and the normalized points `(Y_1, ..., Y_{N-1})` are independent. -/
theorem indepFun_walkPos_expNormalizedPoints {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℕ} (hN : 1 ≤ N) {T : ℕ → Ω → ℝ} (hindep : iIndepFun T P)
    (hlaw : ∀ j, HasLaw (T j) (expMeasure 1) P) :
    IndepFun (fun ω ↦ walkPos (fun j ↦ T j ω) N) (expNormalizedPoints T N) P := by
  have _ : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  exact (indepFun_iff_hasLaw_prodMk_prod (hasLaw_walkPos_expMeasure_one hN hindep hlaw)
    (hasLaw_expNormalizedPoints hN hindep hlaw)).mpr
    (hasLaw_walkPos_prod_expNormalizedPoints hN hindep hlaw)

/-- `W = P_N` and the relative max-min spacing `\widetilde{S}` are independent. -/
theorem indepFun_walkPos_relMaxMinSpacing {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M N : ℕ} (hM : 1 ≤ M) (hMN : M ≤ N) {T : ℕ → Ω → ℝ} (hindep : iIndepFun T P)
    (hlaw : ∀ j, HasLaw (T j) (expMeasure 1) P) :
    IndepFun (fun ω ↦ walkPos (fun j ↦ T j ω) N)
      (fun ω ↦ relMaxMinSpacing M N (walkPos (fun j ↦ T j ω))) P := by
  have hN : 1 ≤ N := hM.trans hMN
  let g : (Fin (N - 1) → ℝ) → ℝ := fun y ↦ maxMinSpacing M N (unitBridgeWalk N y)
  have hcomp := (indepFun_walkPos_expNormalizedPoints hN hindep hlaw).comp measurable_id
    (measurable_maxMinSpacing M N (measurable_unitBridgeWalk N))
  have hae : (g ∘ expNormalizedPoints T N) =ᵐ[P]
      fun ω ↦ relMaxMinSpacing M N (walkPos (fun j ↦ T j ω)) := by
    have hWpos : ∀ᵐ ω ∂P, 0 < walkPos (fun j ↦ T j ω) N :=
      ((hasLaw_walkPos_expMeasure_one hN hindep hlaw).ae_iff
        measurableSet_Ioi.mem).mpr (TauCeti.Probability.ae_pos_gammaMeasure N 1)
    filter_upwards [hWpos] with ω hW
    exact (relMaxMinSpacing_eq_maxMinSpacing_unitBridgeWalk hM hMN (walkPos_zero _) hW).symm
  exact hcomp.congr Filter.EventuallyEq.rfl hae

/-- Almost everywhere, `S^* = W * \widetilde{S}`. -/
theorem maxMinSpacing_walkPos_ae_eq_mul_relMaxMinSpacing {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {M N : ℕ} (hM : 1 ≤ M) (hMN : M ≤ N) {T : ℕ → Ω → ℝ}
    (hindep : iIndepFun T P) (hlaw : ∀ j, HasLaw (T j) (expMeasure 1) P) :
    (fun ω ↦ maxMinSpacing M N (walkPos (fun j ↦ T j ω))) =ᵐ[P]
      fun ω ↦ walkPos (fun j ↦ T j ω) N * relMaxMinSpacing M N (walkPos (fun j ↦ T j ω)) := by
  have hWpos : ∀ᵐ ω ∂P, 0 < walkPos (fun j ↦ T j ω) N :=
    ((hasLaw_walkPos_expMeasure_one (hM.trans hMN) hindep hlaw).ae_iff
      measurableSet_Ioi.mem).mpr (TauCeti.Probability.ae_pos_gammaMeasure N 1)
  filter_upwards [hWpos] with ω hW
  rw [relMaxMinSpacing_def, walkPos_zero, sub_zero, mul_div_cancel₀ _ hW.ne']

/-- The normalized points `(Y_1, ..., Y_{N-1})` have the same law as the order statistics of `N - 1`
i.i.d. `Uniform(0, 1)` variables. -/
theorem identDistrib_expNormalizedPoints_orderStatistic {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'} {N : ℕ} (hN : 1 ≤ N)
    {T : ℕ → Ω → ℝ} (hindepT : iIndepFun T P) (hlawT : ∀ j, HasLaw (T j) (expMeasure 1) P)
    {U : Fin (N - 1) → Ω' → ℝ} (hindepU : iIndepFun U P')
    (hlawU : ∀ j, HasLaw (U j) (TauCeti.Probability.uniformMeasure 0 1) P') :
    IdentDistrib (expNormalizedPoints T N)
      (fun ω i ↦ TauCeti.orderStatistic i (fun j ↦ U j ω)) P P' :=
  (hasLaw_expNormalizedPoints hN hindepT hlawT).identDistrib
    (TauCeti.Probability.hasLaw_orderStatistics_iid_uniformMeasure hindepU hlawU)

/-- Remark `rmk:unif`: the relative max-min spacing `\widetilde{S}` for i.i.d. rate-1 exponential
gaps has the same distribution as `maxMinSpacing` of `N - 1` i.i.d. `Uniform[0, 1]` order
statistics bordered by `0` and `1`. -/
theorem identDistrib_relMaxMinSpacing_unifOrderWalk {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'} {M N : ℕ} (hM : 1 ≤ M) (hMN : M ≤ N)
    {T : ℕ → Ω → ℝ} (hindepT : iIndepFun T P) (hlawT : ∀ j, HasLaw (T j) (expMeasure 1) P)
    {U : Fin (N - 1) → Ω' → ℝ} (hindepU : iIndepFun U P')
    (hlawU : ∀ j, HasLaw (U j) (TauCeti.Probability.uniformMeasure 0 1) P') :
    IdentDistrib (fun ω ↦ maxMinSpacing M N (unifOrderWalk N U ω))
      (fun ω ↦ relMaxMinSpacing M N (walkPos (fun j ↦ T j ω))) P' P := by
  have hN : 1 ≤ N := hM.trans hMN
  let g : (Fin (N - 1) → ℝ) → ℝ := fun y ↦ maxMinSpacing M N (unitBridgeWalk N y)
  have hid := (identDistrib_expNormalizedPoints_orderStatistic hN hindepT hlawT
    hindepU hlawU).symm.comp (measurable_maxMinSpacing M N (measurable_unitBridgeWalk N))
  have h1 : (g ∘ fun ω i ↦ TauCeti.orderStatistic i (fun j ↦ U j ω)) =
      fun ω ↦ maxMinSpacing M N (unifOrderWalk N U ω) :=
    funext fun ω ↦ by simp [g, unitBridgeWalk_orderStatistic]
  have h2 : (g ∘ expNormalizedPoints T N) =ᵐ[P]
      fun ω ↦ relMaxMinSpacing M N (walkPos (fun j ↦ T j ω)) := by
    have hWpos : ∀ᵐ ω ∂P, 0 < walkPos (fun j ↦ T j ω) N :=
      ((hasLaw_walkPos_expMeasure_one hN hindepT hlawT).ae_iff
        measurableSet_Ioi.mem).mpr (TauCeti.Probability.ae_pos_gammaMeasure N 1)
    filter_upwards [hWpos] with ω hW
    exact (relMaxMinSpacing_eq_maxMinSpacing_unitBridgeWalk hM hMN (walkPos_zero _) hW).symm
  rw [h1] at hid
  exact hid.trans (IdentDistrib.of_ae_eq hid.aemeasurable_snd h2)

/-- Almost surely, the bordered uniform order-statistic walk `n ↦ unifOrderWalk N U ω n` is
strictly increasing on `{0, ..., N}`. -/
theorem ae_strictMono_unifOrderWalk {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    {N : ℕ} {U : Fin (N - 1) → Ω' → ℝ} (hindepU : iIndepFun U P')
    (hlawU : ∀ j, HasLaw (U j) (TauCeti.Probability.uniformMeasure 0 1) P') :
    ∀ᵐ ω ∂P', StrictMono (fun n : Fin (N + 1) ↦ unifOrderWalk N U ω n.1) := by
  have hord := TauCeti.Probability.hasLaw_orderStatistics_iid_uniformMeasure hindepU hlawU
  have hsupp : ∀ᵐ ω ∂P',
      (fun i ↦ TauCeti.orderStatistic i (fun j ↦ U j ω)) ∈
        {y : Fin (N - 1) → ℝ | StrictMono y ∧ ∀ i, y i ∈ Ioo (0 : ℝ) 1} := by
    refine (hord.ae_iff (TauCeti.measurableSet_strictMono_mem_Ioo (N - 1) (0 : ℝ) 1).mem).mpr ?_
    rw [ae_withDensity_iff (measurable_const.indicator
      (TauCeti.measurableSet_strictMono_mem_Ioo (N - 1) (0 : ℝ) 1))]
    filter_upwards with y hy
    by_contra hnot
    exact absurd (indicator_of_notMem hnot _) hy
  filter_upwards [hsupp] with ω ⟨hmono, hmem⟩
  intro a b hab
  rw [Fin.lt_def] at hab
  dsimp only
  by_cases ha0 : a.1 = 0
  · rw [ha0, unifOrderWalk_zero]
    have hb0 : 0 < b.1 := by omega
    by_cases hbN : b.1 < N
    · rw [unifOrderWalk_of_pos_lt hb0 hbN]; exact (hmem ⟨b.1 - 1, by omega⟩).1
    · rw [unifOrderWalk_of_le hb0 (by omega)]; exact zero_lt_one
  · have ha_pos : 0 < a.1 := Nat.pos_of_ne_zero ha0
    have hb_pos : 0 < b.1 := by omega
    rw [unifOrderWalk_of_pos_lt ha_pos (by omega)]
    by_cases hbN : b.1 < N
    · rw [unifOrderWalk_of_pos_lt hb_pos hbN]; exact hmono (by simp [Fin.lt_def]; omega)
    · rw [unifOrderWalk_of_le hb_pos (by omega)]; exact (hmem ⟨a.1 - 1, by omega⟩).2

/-! ### Random selection `S_rand` and comparison with `S^*` -/

/-- Minimal spacing `S_rand` obtained by evaluating `selectionMinSpacing` at a random index
selection `I`. -/
noncomputable def randSelectionMinSpacing {Ω : Type*} (M : ℕ) (T : ℕ → Ω → ℝ)
    (I : Ω → Fin (M + 1) → ℕ) (ω : Ω) : ℝ :=
  selectionMinSpacing M (walkPos (fun j ↦ T j ω)) (I ω)

/-- Definitional unfolding of `randSelectionMinSpacing`. -/
theorem randSelectionMinSpacing_def {Ω : Type*} (M : ℕ) (T : ℕ → Ω → ℝ)
    (I : Ω → Fin (M + 1) → ℕ) :
    randSelectionMinSpacing M T I = fun ω ↦ selectionMinSpacing M (walkPos (fun j ↦ T j ω)) (I ω) :=
  (rfl)

@[simp]
theorem randSelectionMinSpacing_apply {Ω : Type*} (M : ℕ) (T : ℕ → Ω → ℝ)
    (I : Ω → Fin (M + 1) → ℕ) (ω : Ω) :
    randSelectionMinSpacing M T I ω = selectionMinSpacing M (walkPos (fun j ↦ T j ω)) (I ω) :=
  (rfl)

private theorem measurable_selectionMinSpacing_pair (M : ℕ) :
    Measurable (fun p : (Fin (M + 1) → ℕ) × (ℕ → ℝ) ↦ selectionMinSpacing M (walkPos p.2) p.1) := by
  intro s hs
  have hpre : (fun p : (Fin (M + 1) → ℕ) × (ℕ → ℝ) ↦
        selectionMinSpacing M (walkPos p.2) p.1) ⁻¹' s =
      ⋃ i : Fin (M + 1) → ℕ,
        ({i} ×ˢ {t : ℕ → ℝ | selectionMinSpacing M (walkPos t) i ∈ s}) := by
    ext ⟨i, t⟩; simp [Set.mem_iUnion, Set.mem_prod]
  rw [hpre]
  exact MeasurableSet.iUnion fun i ↦ (measurableSet_singleton i).prod
    ((measurable_selectionMinSpacing M (measurable_walkPos fun j ↦ measurable_pi_apply j) i) hs)

@[fun_prop]
theorem measurable_randSelectionMinSpacing {Ω : Type*} [MeasurableSpace Ω] (M : ℕ)
    {T : ℕ → Ω → ℝ} (hT : ∀ j, Measurable (T j)) {I : Ω → Fin (M + 1) → ℕ}
    (hI : Measurable I) :
    Measurable (randSelectionMinSpacing M T I) :=
  (measurable_selectionMinSpacing_pair M).comp (hI.prodMk (measurable_pi_iff.mpr hT))

theorem aemeasurable_randSelectionMinSpacing {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (M : ℕ) {T : ℕ → Ω → ℝ} (hT : ∀ j, AEMeasurable (T j) P)
    {I : Ω → Fin (M + 1) → ℕ} (hI : AEMeasurable I P) :
    AEMeasurable (randSelectionMinSpacing M T I) P :=
  (measurable_selectionMinSpacing_pair M).comp_aemeasurable
    (hI.prodMk (aemeasurable_pi_iff.mpr hT))

/-- Positive `M`-compositions `n_0 + ... + n_{M-1} = N` (`n_j ≥ 1`). -/
def positiveCompositions (M N : ℕ) : Finset (Fin M → ℕ) :=
  (Fintype.piFinset fun _ : Fin M ↦ Finset.Icc 1 N).filter fun n ↦ ∑ j, n j = N

/-- Definitional unfolding of `positiveCompositions`. -/
theorem positiveCompositions_def (M N : ℕ) :
    positiveCompositions M N =
      (Fintype.piFinset fun _ : Fin M ↦ Finset.Icc 1 N).filter fun n ↦ ∑ j, n j = N :=
  (rfl)

@[simp]
theorem mem_positiveCompositions {M N : ℕ} {n : Fin M → ℕ} :
    n ∈ positiveCompositions M N ↔ (∀ j : Fin M, 1 ≤ n j) ∧ ∑ j : Fin M, n j = N := by
  rw [positiveCompositions, Finset.mem_filter, Fintype.mem_piFinset]
  refine ⟨fun h ↦ ⟨fun j ↦ (Finset.mem_Icc.mp (h.1 j)).1, h.2⟩,
    fun ⟨hle, hsum⟩ ↦ ⟨fun j ↦ ?_, hsum⟩⟩
  rw [Finset.mem_Icc, ← hsum]
  exact ⟨hle j, Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)⟩

private theorem sum_fin_sub_succ_nat {M : ℕ} {f : Fin (M + 1) → ℕ} (hf : Monotone f) :
    ∑ j : Fin M, (f j.succ - f j.castSucc) = f (Fin.last M) - f 0 := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Fin.sum_univ_castSucc]
    simp_rw [Fin.succ_castSucc]
    have hlast : (Fin.last M).succ = Fin.last (M + 1) := by ext; simp
    rw [ih fun a b hab ↦ hf hab, hlast, show (0 : Fin (M + 1)).castSucc = 0 from rfl]
    have h1 := hf (Fin.zero_le (Fin.last M).castSucc)
    have h2 : f (Fin.last M).castSucc ≤ f (Fin.last (M + 1)) := by
      rw [← hlast]; exact hf (Fin.castSucc_le_succ (Fin.last M))
    omega

private theorem sum_lt_sub_succ_nat {M : ℕ} {f : Fin (M + 1) → ℕ} (hf : Monotone f)
    (k : Fin (M + 1)) :
    (∑ j : Fin M, if j.1 < k.1 then f j.succ - f j.castSucc else 0) = f k - f 0 := by
  induction hk : k.1 generalizing k with
  | zero => have hk0 : k = 0 := Fin.ext hk; subst hk0; simp
  | succ r ih =>
    let prev : Fin (M + 1) := ⟨r, by omega⟩
    let j0 : Fin M := ⟨r, by omega⟩
    have hsplit : ∀ j : Fin M, (if j.1 < k.1 then f j.succ - f j.castSucc else 0) =
        (if j.1 < prev.1 then f j.succ - f j.castSucc else 0) +
          (if j = j0 then f j0.succ - f j0.castSucc else 0) := fun j ↦ by
      rcases eq_or_ne j j0 with rfl | hne
      · simp [j0, prev, hk]
      · have hiff : j.1 < k.1 ↔ j.1 < prev.1 := by
          have : j.1 ≠ r := fun h ↦ hne (Fin.ext h); dsimp only [prev]; omega
        by_cases h : j.1 < prev.1 <;> simp [hne, h, hiff.mpr, (not_iff_not.mpr hiff).mpr]
    rw [← hk, Finset.sum_congr rfl fun j _ ↦ hsplit j, Finset.sum_add_distrib, ih prev rfl]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have h1 : f 0 ≤ f prev := hf (Fin.zero_le _)
    have h2 : f prev ≤ f k := hf (by simp [Fin.le_def, prev, hk])
    rw [show j0.castSucc = prev from Fin.ext rfl, show j0.succ = k from Fin.ext (by simp [j0, hk])]
    omega

private theorem sum_admissibleSelections_eq_sum_positiveCompositions {α : Type*}
    [AddCommMonoid α] (M N : ℕ) (F : (Fin M → ℕ) → α) :
    ∑ i ∈ admissibleSelections M N, F (fun j ↦ i j.succ - i j.castSucc) =
      ∑ n ∈ positiveCompositions M N, F n := by
  refine Finset.sum_bij (fun i _ j ↦ i j.succ - i j.castSucc) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro i hi
    have hi' := mem_admissibleSelections.mp hi
    rw [mem_positiveCompositions]
    refine ⟨fun j ↦ ?_, ?_⟩
    · have hlt := isAdmissibleSelection_strictMono hi' (Fin.castSucc_lt_succ (i := j))
      omega
    · rw [sum_fin_sub_succ_nat (isAdmissibleSelection_strictMono hi').monotone,
        isAdmissibleSelection_zero_eq hi', isAdmissibleSelection_last_eq hi', Nat.sub_zero]
  · intro i₁ hi₁ i₂ hi₂ heq
    have hi₁' := mem_admissibleSelections.mp hi₁
    have hi₂' := mem_admissibleSelections.mp hi₂
    funext k
    have h1 := sum_lt_sub_succ_nat (isAdmissibleSelection_strictMono hi₁').monotone k
    have h2 := sum_lt_sub_succ_nat (isAdmissibleSelection_strictMono hi₂').monotone k
    rw [isAdmissibleSelection_zero_eq hi₁', Nat.sub_zero] at h1
    rw [isAdmissibleSelection_zero_eq hi₂', Nat.sub_zero] at h2
    rw [← h1, ← h2]
    exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> [exact congrFun heq j; rfl]
  · intro n hn
    rw [mem_positiveCompositions] at hn
    let i : Fin (M + 1) → ℕ := fun k ↦ ∑ j : Fin M, if j.1 < k.1 then n j else 0
    have hi_adm : i ∈ admissibleSelections M N := by
      rw [mem_admissibleSelections, isAdmissibleSelection_def]
      refine ⟨by simp [i], fun a b hab ↦ ?_, ?_⟩
      · rw [Fin.lt_def] at hab
        dsimp only [i]
        have haM : a.1 < M := Nat.lt_of_lt_of_le hab (Nat.lt_succ_iff.mp b.isLt)
        let ja : Fin M := ⟨a.1, haM⟩
        refine Finset.sum_lt_sum (fun j _ ↦ ?_) ⟨ja, Finset.mem_univ ja, ?_⟩
        · by_cases h1 : j.1 < a.1
          · simp [h1, show j.1 < b.1 by omega]
          · by_cases h2 : j.1 < b.1 <;> simp [h1, h2]
        · simp only [ja, lt_self_iff_false, ↓reduceIte, hab]
          exact hn.1 ja
      · dsimp only [i]
        simp_rw [show ∀ j : Fin M, (if j.1 < (Fin.last M).1 then n j else 0) = n j from
          fun j ↦ by rw [Fin.val_last, ite_eq_left j.isLt]]
        exact hn.2
    refine ⟨i, hi_adm, funext fun j ↦ ?_⟩
    dsimp only [i]
    have hsplit : ∀ r : Fin M, (if r.1 < j.succ.1 then n r else 0) =
        (if r.1 < j.castSucc.1 then n r else 0) + (if r = j then n j else 0) := fun r ↦ by
      rcases eq_or_ne r j with rfl | hrj
      · simp [Fin.val_succ, Fin.val_castSucc]
      · have hne : r.1 ≠ j.1 := fun h ↦ hrj (Fin.ext h)
        by_cases h : r.1 < j.1
        · simp [hrj, Fin.val_succ, Fin.val_castSucc, show r.1 < j.1 + 1 by omega, h]
        · simp [hrj, Fin.val_succ, Fin.val_castSucc, show ¬ r.1 < j.1 + 1 by omega, h]
    simp_rw [hsplit, Finset.sum_add_distrib]
    simp

/-- The cardinality of `positiveCompositions M N` is `(N - 1).choose (M - 1)` for `1 ≤ M ≤ N`. -/
theorem card_positiveCompositions {M N : ℕ} (hM : 1 ≤ M) (hMN : M ≤ N) :
    (positiveCompositions M N).card = (N - 1).choose (M - 1) := by
  rw [← card_admissibleSelections hM hMN]
  symm
  simpa only [Finset.card_eq_sum_ones, Nat.cast_id] using
    sum_admissibleSelections_eq_sum_positiveCompositions M N (fun _ ↦ (1 : ℕ))

private theorem ae_mem_admissibleSelections {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M N : ℕ} (hM : 1 ≤ M) (hMN : M ≤ N) {I : Ω → Fin (M + 1) → ℕ}
    (hI : HasLaw I (uniformOn (admissibleSelections M N : Set (Fin (M + 1) → ℕ))) P) :
    ∀ᵐ ω ∂P, I ω ∈ admissibleSelections M N := by
  refine (hI.ae_iff (Measurable.of_discrete (α := Fin (M + 1) → ℕ))).mpr ?_
  rw [ae_iff]
  have hne := admissibleSelections_nonempty hM hMN
  have _ : IsProbabilityMeasure
      (uniformOn (admissibleSelections M N : Set (Fin (M + 1) → ℕ))) :=
    isProbabilityMeasure_uniformOn (admissibleSelections M N).finite_toSet hne
  have huniv := uniformOn_self (admissibleSelections M N).finite_toSet hne
  have hcompl : (uniformOn (admissibleSelections M N : Set (Fin (M + 1) → ℕ)))
      (admissibleSelections M N : Set (Fin (M + 1) → ℕ))ᶜ = 0 := by
    rw [measure_compl (admissibleSelections M N).finite_toSet.measurableSet
      (measure_ne_top _ _), huniv, measure_univ]
    exact tsub_self 1
  simpa [Set.compl_def, Finset.mem_coe] using hcompl

/-- Almost surely, `S_rand ≤ S^*`. -/
theorem randSelectionMinSpacing_ae_le_maxMinSpacing {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M N : ℕ} (hM : 1 ≤ M) (hMN : M ≤ N) (T : ℕ → Ω → ℝ) {I : Ω → Fin (M + 1) → ℕ}
    (hI : HasLaw I (uniformOn (admissibleSelections M N : Set (Fin (M + 1) → ℕ))) P) :
    ∀ᵐ ω ∂P, randSelectionMinSpacing M T I ω ≤ maxMinSpacing M N (walkPos (fun j ↦ T j ω)) := by
  filter_upwards [ae_mem_admissibleSelections hM hMN hI] with ω hi
  exact selectionMinSpacing_le_maxMinSpacing hM hMN _ hi

/-- Tail comparison `ℙ(S_rand ≥ s) ≤ ℙ(S^* ≥ s)`. -/
theorem measureReal_le_randSelectionMinSpacing_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M N : ℕ} (hM : 1 ≤ M) (hMN : M ≤ N) (T : ℕ → Ω → ℝ) {I : Ω → Fin (M + 1) → ℕ}
    (hI : HasLaw I (uniformOn (admissibleSelections M N : Set (Fin (M + 1) → ℕ))) P) (s : ℝ) :
    P.real {ω | s ≤ randSelectionMinSpacing M T I ω} ≤
      P.real {ω | s ≤ maxMinSpacing M N (walkPos (fun j ↦ T j ω))} := by
  have _ : IsProbabilityMeasure
      (uniformOn (admissibleSelections M N : Set (Fin (M + 1) → ℕ))) :=
    isProbabilityMeasure_uniformOn (admissibleSelections M N).finite_toSet
      (admissibleSelections_nonempty hM hMN)
  have _ : IsProbabilityMeasure P := hI.isProbabilityMeasure
  refine ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae ?_)
  filter_upwards [randSelectionMinSpacing_ae_le_maxMinSpacing hM hMN T hI] with ω hω hsω
  exact hsω.trans hω

/-! ### Conditional Gamma-minimum tail and composition sum -/

private theorem exists_unique_block_of_isAdmissibleSelection {M N : ℕ} (hM : 1 ≤ M)
    {i : Fin (M + 1) → ℕ} (hi : IsAdmissibleSelection M N i) (ℓ : Fin N) :
    ∃! j : Fin M, i j.castSucc ≤ ℓ.1 ∧ ℓ.1 < i j.succ := by
  have hex : ∀ k : ℕ, 1 ≤ k → (hk : k ≤ M) → ℓ.1 < i ⟨k, by omega⟩ →
      ∃ j : Fin M, j.1 < k ∧ i j.castSucc ≤ ℓ.1 ∧ ℓ.1 < i j.succ := by
    intro k
    induction k with
    | zero => intro h; omega
    | succ r ih =>
      intro _ hr hlt
      by_cases hr0 : r = 0
      · subst hr0
        refine ⟨⟨0, hM⟩, zero_lt_one, ?_, hlt⟩
        rw [show (⟨0, hM⟩ : Fin M).castSucc = 0 from rfl, isAdmissibleSelection_zero_eq hi]
        exact Nat.zero_le _
      · by_cases hmid : ℓ.1 < i ⟨r, by omega⟩
        · obtain ⟨j, hjr, hlo, hhi⟩ := ih (Nat.pos_of_ne_zero hr0) (by omega) hmid
          exact ⟨j, by omega, hlo, hhi⟩
        · exact ⟨⟨r, by omega⟩, Nat.lt_succ_self r, Nat.le_of_not_lt hmid, by simpa using hlt⟩
  obtain ⟨j, _, hj1, hj2⟩ := hex M hM le_rfl (by
    rw [show (⟨M, by omega⟩ : Fin (M + 1)) = Fin.last M from Fin.ext rfl,
      isAdmissibleSelection_last_eq hi]
    exact ℓ.isLt)
  refine ⟨j, ⟨hj1, hj2⟩, fun j' ⟨hj'1, hj'2⟩ ↦ by_contra fun hne ↦ ?_⟩
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have := (isAdmissibleSelection_strictMono hi).monotone (Fin.succ_le_castSucc_iff.mpr hlt)
    omega
  · have := (isAdmissibleSelection_strictMono hi).monotone (Fin.succ_le_castSucc_iff.mpr hlt)
    omega

/-- For any admissible selection `i ∈ I_{M,N}`, the `M` block sums of i.i.d. unit-rate exponential
spacings are independent `Gamma(i j.succ - i j.castSucc, 1)` variables. -/
theorem hasLaw_blockSums_of_isAdmissibleSelection {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {M N : ℕ} (hM : 1 ≤ M) {i : Fin (M + 1) → ℕ}
    (hi : i ∈ admissibleSelections M N) {T : ℕ → Ω → ℝ} (hindep : iIndepFun T P)
    (hlaw : ∀ j, HasLaw (T j) (expMeasure 1) P) :
    HasLaw (fun ω (j : Fin M) ↦ ∑ ℓ ∈ Finset.Ico (i j.castSucc) (i j.succ), T ℓ ω)
      (Measure.pi fun j : Fin M ↦ gammaMeasure ((i j.succ - i j.castSucc : ℕ) : ℝ) 1) P := by
  classical
  have hi' := mem_admissibleSelections.mp hi
  let f : Fin N → Fin M := fun ℓ ↦
    Classical.choose (exists_unique_block_of_isAdmissibleSelection hM hi' ℓ).exists
  have hf_spec : ∀ ℓ : Fin N, i (f ℓ).castSucc ≤ ℓ.1 ∧ ℓ.1 < i (f ℓ).succ := fun ℓ ↦
    Classical.choose_spec (exists_unique_block_of_isAdmissibleSelection hM hi' ℓ).exists
  have hf_iff : ∀ (ℓ : Fin N) (j : Fin M), f ℓ = j ↔ i j.castSucc ≤ ℓ.1 ∧ ℓ.1 < i j.succ :=
    fun ℓ j ↦ ⟨by rintro rfl; exact hf_spec ℓ,
      fun h ↦ (exists_unique_block_of_isAdmissibleSelection hM hi' ℓ).unique (hf_spec ℓ) h⟩
  have hf_surj : Function.Surjective f := fun j ↦ by
    have hlt := isAdmissibleSelection_strictMono hi' (Fin.castSucc_lt_succ (i := j))
    have hle := isAdmissibleSelection_le_self hi' j.succ
    exact ⟨⟨i j.castSucc, by omega⟩, (hf_iff _ j).mpr ⟨le_rfl, hlt⟩⟩
  have hf_meas : Measurable (FunOnFinite.map (M := ℝ) f) := by
    refine measurable_pi_iff.mpr fun j ↦ ?_
    simp_rw [FunOnFinite.map_apply_apply]
    exact Finset.measurable_sum _ fun ℓ _ ↦ measurable_pi_apply ℓ
  have hpi : HasLaw (fun ω (ℓ : Fin N) ↦ T ℓ.1 ω)
      (Measure.pi fun _ : Fin N ↦ gammaMeasure 1 1) P :=
    (hindep.precomp Fin.val_injective).hasLaw_pi fun ℓ ↦ by
      simpa only [expMeasure] using hlaw ℓ.1
  have hmap := (hasLaw_map hf_meas.aemeasurable).fun_comp hpi
  rw [TauCeti.Probability.map_funOnFinite_map_pi_gammaMeasure hf_surj
    (fun _ ↦ zero_lt_one) one_pos] at hmap
  have hsum_fib : ∀ (j : Fin M) (g : Fin N → ℝ),
      (∑ ℓ : Fin N with f ℓ = j, g ℓ) =
        ∑ r ∈ Finset.Ico (i j.castSucc) (i j.succ),
          if hr : r < N then g ⟨r, hr⟩ else 0 := fun j g ↦ by
    refine Finset.sum_bij (fun (ℓ : Fin N) _ ↦ (ℓ : ℕ)) ?_ (fun _ _ _ _ h ↦ Fin.ext h) ?_ ?_
    · exact fun ℓ hℓ ↦ Finset.mem_Ico.mpr ((hf_iff ℓ j).mp (Finset.mem_filter.mp hℓ).2)
    · intro r hr
      have hr' := Finset.mem_Ico.mp hr
      have hle := isAdmissibleSelection_le_self hi' j.succ
      exact ⟨⟨r, by omega⟩, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (hf_iff _ j).mpr hr'⟩, rfl⟩
    · intro ℓ _
      simp [ℓ.isLt]
  have hsum_card : ∀ j : Fin M,
      (∑ _ℓ : Fin N with f _ℓ = j, (1 : ℝ)) = ((i j.succ - i j.castSucc : ℕ) : ℝ) := fun j ↦ by
    rw [hsum_fib j (fun _ ↦ 1)]
    have h1 : ∀ r ∈ Finset.Ico (i j.castSucc) (i j.succ),
        (if hr : r < N then (1 : ℝ) else 0) = 1 := fun r hr ↦ by
      have hr2 := (Finset.mem_Ico.mp hr).2
      have hle := isAdmissibleSelection_le_self hi' j.succ
      exact dite_eq_left (by omega)
    rw [Finset.sum_congr rfl h1, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]
  have hfun : (fun ω ↦ FunOnFinite.map (M := ℝ) f fun ℓ ↦ T ℓ.1 ω) =
      fun ω (j : Fin M) ↦ ∑ ℓ ∈ Finset.Ico (i j.castSucc) (i j.succ), T ℓ ω := by
    funext ω j
    rw [FunOnFinite.map_apply_apply, hsum_fib j fun ℓ ↦ T ℓ.1 ω]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hr2 := (Finset.mem_Ico.mp hr).2
    have hle := isAdmissibleSelection_le_self hi' j.succ
    simp [show r < N by omega]
  simp_rw [hsum_card] at hmap
  rwa [hfun] at hmap

/-- Conditional survival probability `ℙ(S^{(i)} ≥ s)` for a fixed admissible selection
`i ∈ I_{M,N}` and i.i.d. rate-1 exponential spacings (`L714–717`). -/
theorem measureReal_le_selectionMinSpacing_walkPos {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {M N : ℕ} (hM : 1 ≤ M) {i : Fin (M + 1) → ℕ}
    (hi : i ∈ admissibleSelections M N) {T : ℕ → Ω → ℝ} (hindep : iIndepFun T P)
    (hlaw : ∀ j, HasLaw (T j) (expMeasure 1) P) {s : ℝ} (hs : 0 ≤ s) :
    P.real {ω | s ≤ selectionMinSpacing M (walkPos (fun j ↦ T j ω)) i} =
      Real.exp (-(M : ℝ) * s) *
        ∏ j : Fin M, ∑ r ∈ Finset.range (i j.succ - i j.castSucc),
          s ^ r / (r.factorial : ℝ) := by
  have hi' := mem_admissibleSelections.mp hi
  let B : Ω → Fin M → ℝ := fun ω j ↦ ∑ ℓ ∈ Finset.Ico (i j.castSucc) (i j.succ), T ℓ ω
  have hB : HasLaw B
      (Measure.pi fun j : Fin M ↦ gammaMeasure ((i j.succ - i j.castSucc : ℕ) : ℝ) 1) P :=
    hasLaw_blockSums_of_isAdmissibleSelection hM hi hindep hlaw
  have hpre : {ω | s ≤ selectionMinSpacing M (walkPos (fun j ↦ T j ω)) i} =
      B ⁻¹' (Set.univ.pi fun _ : Fin M ↦ Set.Ici s) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_univ_pi, Set.mem_Ici,
      le_selectionMinSpacing_iff hM]
    refine forall_congr' fun j ↦ ?_
    rw [walkPos_sub_walkPos ((isAdmissibleSelection_strictMono hi').monotone
      (Fin.castSucc_le_succ j))]
  have hmeas : MeasurableSet (Set.univ.pi fun _ : Fin M ↦ Set.Ici s) :=
    MeasurableSet.univ_pi fun _ ↦ measurableSet_Ici
  have hmr : P.real (B ⁻¹' (Set.univ.pi fun _ : Fin M ↦ Set.Ici s)) =
      (Measure.pi fun j : Fin M ↦ gammaMeasure ((i j.succ - i j.castSucc : ℕ) : ℝ) 1).real
        (Set.univ.pi fun _ : Fin M ↦ Set.Ici s) :=
    hB.measureReal_eq hmeas
  rw [hpre, hmr, Measure.real_def, Measure.pi_pi, ENNReal.toReal_prod]
  have hfactor : ∀ j : Fin M,
      (gammaMeasure ((i j.succ - i j.castSucc : ℕ) : ℝ) 1 (Set.Ici s)).toReal =
        Real.exp (-s) * ∑ r ∈ Finset.range (i j.succ - i j.castSucc),
          s ^ r / (r.factorial : ℝ) := fun j ↦ by
    have hn : 0 < i j.succ - i j.castSucc := by
      have hlt := isAdmissibleSelection_strictMono hi' (Fin.castSucc_lt_succ (i := j))
      omega
    change (gammaMeasure ((i j.succ - i j.castSucc : ℕ) : ℝ) 1).real (Set.Ici s) = _
    rw [measureReal_congr (MeasureTheory.Ioi_ae_eq_Ici (μ :=
        gammaMeasure ((i j.succ - i j.castSucc : ℕ) : ℝ) 1)).symm,
      TauCeti.Probability.measureReal_Ioi_gammaMeasure (Nat.cast_pos.mpr hn) one_pos s,
      one_mul, TauCeti.regularizedGamma_natCast hn.ne' hs]
    ring
  simp_rw [hfactor, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← Real.exp_nat_mul]
  ring_nf

private theorem selectionMinSpacing_walkPos_trunc {M N : ℕ} {i : Fin (M + 1) → ℕ}
    (hi : i ∈ admissibleSelections M N) (t : ℕ → ℝ) (t' : Fin N → ℝ)
    (ht : ∀ ℓ : Fin N, t ℓ.1 = t' ℓ) :
    selectionMinSpacing M (walkPos t) i =
      selectionMinSpacing M (walkPos fun ℓ ↦ if h : ℓ < N then t' ⟨ℓ, h⟩ else 0) i := by
  have hi' := mem_admissibleSelections.mp hi
  have hpt : ∀ r : Fin (M + 1),
      walkPos t (i r) = walkPos (fun ℓ ↦ if h : ℓ < N then t' ⟨ℓ, h⟩ else 0) (i r) := fun r ↦ by
    simp only [walkPos_def]
    refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
    have hlt : ℓ < N := lt_of_lt_of_le (Finset.mem_range.mp hℓ)
      (isAdmissibleSelection_le_self hi' r)
    rw [dite_eq_left hlt, ht ⟨ℓ, hlt⟩]
  by_cases hM : 0 < M
  · simp only [selectionMinSpacing_of_pos hM, hpt]
  · simp [selectionMinSpacing_def, hM]

/-- Equation `eq:Srand-tail-compositions` (admissible-selections form): tail probability of
`S_rand` as the uniform average over `I_{M,N}`. -/
theorem measureReal_le_randSelectionMinSpacing_eq_sum_admissibleSelections {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {M N : ℕ} (hM : 1 ≤ M) (hMN : M ≤ N)
    {T : ℕ → Ω → ℝ} (hindepT : iIndepFun T P) (hlawT : ∀ j, HasLaw (T j) (expMeasure 1) P)
    {I : Ω → Fin (M + 1) → ℕ}
    (hlawI : HasLaw I (uniformOn (admissibleSelections M N : Set (Fin (M + 1) → ℕ))) P)
    (hindepIT : IndepFun I (fun ω (j : Fin N) ↦ T j.1 ω) P) {s : ℝ} (hs : 0 ≤ s) :
    P.real {ω | s ≤ randSelectionMinSpacing M T I ω} =
      (Real.exp (-(M : ℝ) * s) / ((N - 1).choose (M - 1) : ℝ)) *
        ∑ i ∈ admissibleSelections M N,
          ∏ j : Fin M, ∑ r ∈ Finset.range (i j.succ - i j.castSucc),
            s ^ r / (r.factorial : ℝ) := by
  classical
  have _ : IsProbabilityMeasure P := hindepT.isProbabilityMeasure
  have _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  let μTN : Measure (Fin N → ℝ) := Measure.pi fun _ : Fin N ↦ expMeasure 1
  have _ : IsProbabilityMeasure μTN := Measure.pi.instIsProbabilityMeasure _
  have _ : IsProbabilityMeasure
      (uniformOn (admissibleSelections M N : Set (Fin (M + 1) → ℕ))) :=
    isProbabilityMeasure_uniformOn (admissibleSelections M N).finite_toSet
      (admissibleSelections_nonempty hM hMN)
  have hTN : HasLaw (fun ω (j : Fin N) ↦ T j.1 ω) μTN P :=
    (hindepT.precomp Fin.val_injective).hasLaw_pi fun j ↦ hlawT j.1
  have hprod : HasLaw (fun ω ↦ (I ω, fun j : Fin N ↦ T j.1 ω))
      ((uniformOn (admissibleSelections M N : Set (Fin (M + 1) → ℕ))).prod μTN) P :=
    (indepFun_iff_hasLaw_prodMk_prod hlawI hTN).mp hindepIT
  let g : (Fin (M + 1) → ℕ) → (Fin N → ℝ) → ℝ := fun i x ↦
    selectionMinSpacing M (walkPos fun ℓ ↦ if h : ℓ < N then x ⟨ℓ, h⟩ else 0) i
  have hg_meas : ∀ i, Measurable (g i) := fun i ↦ by
    refine measurable_selectionMinSpacing M (measurable_walkPos fun ℓ ↦ ?_) i
    by_cases hℓ : ℓ < N
    · rw [show (fun x : Fin N → ℝ ↦ if h : ℓ < N then x ⟨ℓ, h⟩ else 0) =
          fun x ↦ x (⟨ℓ, hℓ⟩ : Fin N) from funext fun x ↦ dite_eq_left hℓ]
      exact measurable_pi_apply _
    · rw [show (fun x : Fin N → ℝ ↦ if h : ℓ < N then x ⟨ℓ, h⟩ else 0) = fun _ ↦ 0 from
          funext fun x ↦ dite_eq_right hℓ]
      exact measurable_const
  let A : Set ((Fin (M + 1) → ℕ) × (Fin N → ℝ)) :=
    {p | p.1 ∈ admissibleSelections M N ∧ s ≤ g p.1 p.2}
  have hA : MeasurableSet A := by
    rw [show A = ⋃ i ∈ admissibleSelections M N, ({i} ×ˢ {x : Fin N → ℝ | s ≤ g i x}) from
      Set.ext fun ⟨i, x⟩ ↦ by simp [A]]
    exact MeasurableSet.biUnion (admissibleSelections M N).countable_toSet fun i _ ↦
      (measurableSet_singleton i).prod (measurableSet_Ici.preimage (hg_meas i))
  have hae : {ω | s ≤ randSelectionMinSpacing M T I ω} =ᵐ[P]
      (fun ω ↦ (I ω, fun j : Fin N ↦ T j.1 ω)) ⁻¹' A := by
    filter_upwards [ae_mem_admissibleSelections hM hMN hlawI] with ω hi
    have hval : randSelectionMinSpacing M T I ω = g (I ω) (fun j : Fin N ↦ T j.1 ω) := by
      rw [randSelectionMinSpacing_apply]
      exact selectionMinSpacing_walkPos_trunc hi _ _ fun _ ↦ rfl
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, A, hi, true_and, hval]
  have hprod_mr : P.real ((fun ω ↦ (I ω, fun j : Fin N ↦ T j.1 ω)) ⁻¹' A) =
      ((uniformOn (admissibleSelections M N : Set (Fin (M + 1) → ℕ))).prod μTN).real A :=
    hprod.measureReal_eq hA
  rw [measureReal_congr hae, hprod_mr, ← integral_indicator_one hA]
  change (∫ p, A.indicator (fun _ ↦ (1 : ℝ)) p
      ∂((uniformOn (admissibleSelections M N : Set (Fin (M + 1) → ℕ))).prod μTN)) = _
  rw [integral_prod _ ((integrable_const (1 : ℝ)).indicator hA)]
  simp_rw [Finset.integral_uniformOn_finset, smul_eq_mul, card_admissibleSelections hM hMN]
  have hterm : ∀ i ∈ admissibleSelections M N,
      (∫ x, A.indicator (fun _ ↦ (1 : ℝ)) (i, x) ∂μTN) =
        Real.exp (-(M : ℝ) * s) * ∏ j : Fin M,
          ∑ r ∈ Finset.range (i j.succ - i j.castSucc), s ^ r / (r.factorial : ℝ) := by
    intro i hi
    have hslice : (fun x : Fin N → ℝ ↦ A.indicator (fun _ ↦ (1 : ℝ)) (i, x)) =
        ({x : Fin N → ℝ | s ≤ g i x}).indicator (1 : (Fin N → ℝ) → ℝ) := funext fun x ↦ by
      by_cases hx : s ≤ g i x
      · simp [show (i, x) ∈ A from ⟨hi, hx⟩, hx]
      · simp [show (i, x) ∉ A from fun h ↦ hx h.2, hx]
    have hs_meas : MeasurableSet {x : Fin N → ℝ | s ≤ g i x} :=
      measurableSet_Ici.preimage (hg_meas i)
    rw [hslice, integral_indicator_one hs_meas]
    have hpre_T : {ω | s ≤ selectionMinSpacing M (walkPos (fun j ↦ T j ω)) i} =
        {ω | s ≤ g i (fun j : Fin N ↦ T j.1 ω)} := by
      ext ω
      simp [g, selectionMinSpacing_walkPos_trunc hi (fun j ↦ T j ω) (fun j ↦ T j.1 ω)
        fun _ ↦ rfl]
    rw [← hTN.measureReal_eq hs_meas, ← hpre_T]
    exact measureReal_le_selectionMinSpacing_walkPos hM hi hindepT hlawT hs
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, div_eq_mul_inv]
  ring

/-- Equation `eq:Srand-tail-compositions`: tail probability of `S_rand` over positive
`M`-compositions of `N`. -/
theorem measureReal_le_randSelectionMinSpacing_eq_sum_positiveCompositions {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {M N : ℕ} (hM : 1 ≤ M) (hMN : M ≤ N)
    {T : ℕ → Ω → ℝ} (hindepT : iIndepFun T P) (hlawT : ∀ j, HasLaw (T j) (expMeasure 1) P)
    {I : Ω → Fin (M + 1) → ℕ}
    (hlawI : HasLaw I (uniformOn (admissibleSelections M N : Set (Fin (M + 1) → ℕ))) P)
    (hindepIT : IndepFun I (fun ω (j : Fin N) ↦ T j.1 ω) P) {s : ℝ} (hs : 0 ≤ s) :
    P.real {ω | s ≤ randSelectionMinSpacing M T I ω} =
      (Real.exp (-(M : ℝ) * s) / ((N - 1).choose (M - 1) : ℝ)) *
        ∑ n ∈ positiveCompositions M N,
          ∏ j : Fin M, ∑ r ∈ Finset.range (n j), s ^ r / (r.factorial : ℝ) := by
  rw [measureReal_le_randSelectionMinSpacing_eq_sum_admissibleSelections hM hMN hindepT hlawT
    hlawI hindepIT hs]
  congr 1
  exact sum_admissibleSelections_eq_sum_positiveCompositions M N
    fun n ↦ ∏ j : Fin M, ∑ r ∈ Finset.range (n j), s ^ r / (r.factorial : ℝ)

/-! ### Generating functions and closed binomial tail (`eq:Srand-tail`) -/

/-- Formal generating-function recursion
`(1 - X) * ∑_{n ≥ 1} (∑_{r < n} s^r / r!) X^n = X e^{sX}`. -/
theorem one_sub_X_mul_mk_tailSum_powerSeries (s : ℝ) :
    (1 - PowerSeries.X) *
        PowerSeries.mk (fun n ↦ ∑ r ∈ Finset.range n, s ^ r / (r.factorial : ℝ)) =
      PowerSeries.X * PowerSeries.rescale s (PowerSeries.exp ℝ) := by
  ext n
  rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_mk]
  cases n with
  | zero =>
    rw [show (PowerSeries.X : PowerSeries ℝ) = PowerSeries.X ^ 1 from (pow_one _).symm,
      PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow_mul']
    simp
  | succ k =>
    have hL : PowerSeries.coeff (k + 1)
        (PowerSeries.X * PowerSeries.mk fun m ↦
          ∑ r ∈ Finset.range m, s ^ r / (r.factorial : ℝ)) =
        ∑ r ∈ Finset.range k, s ^ r / (r.factorial : ℝ) := by
      simp
    have hR : PowerSeries.coeff (k + 1)
        (PowerSeries.X * PowerSeries.rescale s (PowerSeries.exp ℝ)) =
        s ^ k / (k.factorial : ℝ) := by
      rw [show (PowerSeries.X : PowerSeries ℝ) = PowerSeries.X ^ 1 from (pow_one _).symm,
        PowerSeries.coeff_X_pow_mul, PowerSeries.coeff_rescale, PowerSeries.coeff_exp,
        Algebra.algebraMap_eq_smul_one, Rat.smul_one_eq_cast, Rat.cast_div, Rat.cast_one,
        Rat.cast_natCast, mul_one_div]
    rw [hL, hR, Finset.sum_range_succ, add_sub_cancel_left]

/-- Formal generating function `∑_{n ≥ 1} (∑_{r < n} s^r / r!) X^n = (1 - X)⁻¹ X e^{sX}`. -/
theorem mk_tailSum_powerSeries_eq (s : ℝ) :
    PowerSeries.mk (fun n ↦ ∑ r ∈ Finset.range n, s ^ r / (r.factorial : ℝ)) =
      (PowerSeries.invOneSubPow ℝ 1).val * PowerSeries.X *
        PowerSeries.rescale s (PowerSeries.exp ℝ) := by
  have hinv : (PowerSeries.invOneSubPow ℝ 1).val * (1 - PowerSeries.X) = 1 := by
    have h := (PowerSeries.invOneSubPow ℝ 1).val_inv
    rwa [PowerSeries.invOneSubPow_inv_eq_one_sub_pow, pow_one] at h
  calc
    PowerSeries.mk (fun n ↦ ∑ r ∈ Finset.range n, s ^ r / (r.factorial : ℝ))
        = (PowerSeries.invOneSubPow ℝ 1).val * ((1 - PowerSeries.X) *
            PowerSeries.mk (fun n ↦ ∑ r ∈ Finset.range n, s ^ r / (r.factorial : ℝ))) := by
          rw [← mul_assoc, hinv, one_mul]
    _ = (PowerSeries.invOneSubPow ℝ 1).val *
          (PowerSeries.X * PowerSeries.rescale s (PowerSeries.exp ℝ)) := by
          rw [one_sub_X_mul_mk_tailSum_powerSeries]
    _ = _ := by rw [mul_assoc]

/-- Analytic generating function (`L731–733`): for `‖x‖ < 1`,
`∑_{n ≥ 1} x^n ∑_{r < n} s^r / r! = x e^{sx} / (1 - x)`. -/
theorem hasSum_tailSum_mul_pow (s : ℝ) {x : ℝ} (hx : ‖x‖ < 1) :
    HasSum (fun n : ℕ ↦ x ^ (n + 1) * ∑ r ∈ Finset.range (n + 1), s ^ r / (r.factorial : ℝ))
      (x * Real.exp (s * x) / (1 - x)) := by
  let f : ℕ → ℝ := fun r ↦ (s * x) ^ r / (r.factorial : ℝ)
  let g : ℕ → ℝ := fun k ↦ x ^ k
  have hf_sum : HasSum f (Real.exp (s * x)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp (s * x)
  have hg_sum : HasSum g (1 - x)⁻¹ := by
    rw [Real.norm_eq_abs] at hx
    exact hasSum_geometric_of_abs_lt_one hx
  have hf_norm : Summable (fun r ↦ ‖f r‖) := by
    simp_rw [f, norm_div, norm_pow, Real.norm_natCast]
    exact Real.summable_pow_div_factorial ‖s * x‖
  have hg_norm : Summable (fun k ↦ ‖g k‖) := by
    simp_rw [g, norm_pow]
    exact summable_geometric_of_norm_lt_one (by simpa using hx)
  have hprod := hasSum_sum_range_mul_of_summable_norm hf_norm hg_norm
  rw [hf_sum.tsum_eq, hg_sum.tsum_eq] at hprod
  have hterm : ∀ n : ℕ, (∑ r ∈ Finset.range (n + 1), f r * g (n - r)) =
      x ^ n * ∑ r ∈ Finset.range (n + 1), s ^ r / (r.factorial : ℝ) := fun n ↦ by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hrn : r ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    simp only [f, g, mul_pow]
    calc
      s ^ r * x ^ r / (r.factorial : ℝ) * x ^ (n - r)
          = (s ^ r / (r.factorial : ℝ)) * (x ^ r * x ^ (n - r)) := by ring
      _ = (s ^ r / (r.factorial : ℝ)) * x ^ n := by rw [← pow_add, Nat.add_sub_cancel' hrn]
      _ = x ^ n * (s ^ r / (r.factorial : ℝ)) := mul_comm _ _
  simp_rw [hterm] at hprod
  have hmul := hprod.mul_left x
  have hL : (fun n : ℕ ↦ x * (x ^ n * ∑ r ∈ Finset.range (n + 1), s ^ r / (r.factorial : ℝ))) =
      fun n : ℕ ↦ x ^ (n + 1) * ∑ r ∈ Finset.range (n + 1), s ^ r / (r.factorial : ℝ) :=
    funext fun n ↦ by rw [← mul_assoc, ← pow_succ']
  have hR : x * (Real.exp (s * x) * (1 - x)⁻¹) = x * Real.exp (s * x) / (1 - x) := by
    rw [← mul_assoc, div_eq_mul_inv]
  rwa [hL, hR] at hmul

/-- Analytic generating function (`tsum` form, `L731–733`). -/
theorem tsum_tailSum_mul_pow (s : ℝ) {x : ℝ} (hx : ‖x‖ < 1) :
    ∑' n : ℕ, x ^ (n + 1) * ∑ r ∈ Finset.range (n + 1), s ^ r / (r.factorial : ℝ) =
      x * Real.exp (s * x) / (1 - x) :=
  (hasSum_tailSum_mul_pow s hx).tsum_eq

private theorem pow_invOneSubPow_one (M : ℕ) :
    ((PowerSeries.invOneSubPow ℝ 1).val) ^ M = (PowerSeries.invOneSubPow ℝ M).val := by
  induction M with
  | zero => simp [PowerSeries.invOneSubPow_zero]
  | succ k ih => rw [pow_succ, ih, PowerSeries.invOneSubPow_add ℝ k 1, Units.val_mul]

private theorem pow_rescale_exp (s : ℝ) (M : ℕ) :
    (PowerSeries.rescale s (PowerSeries.exp ℝ)) ^ M =
      PowerSeries.rescale ((M : ℝ) * s) (PowerSeries.exp ℝ) := by
  induction M with
  | zero => simp [PowerSeries.constantCoeff_exp]
  | succ k ih =>
    rw [pow_succ, ih, PowerSeries.exp_mul_exp_eq_exp_add, Nat.cast_add, Nat.cast_one,
      add_mul, one_mul]

/-- Equation `eq:Srand-tail`: closed binomial-Poisson representation of `ℙ(S_rand ≥ s)` for
`1 ≤ M ≤ N` and `0 ≤ s`. -/
theorem measureReal_le_randSelectionMinSpacing_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M N : ℕ} (hM : 1 ≤ M) (hMN : M ≤ N) {T : ℕ → Ω → ℝ} (hindepT : iIndepFun T P)
    (hlawT : ∀ j, HasLaw (T j) (expMeasure 1) P) {I : Ω → Fin (M + 1) → ℕ}
    (hlawI : HasLaw I (uniformOn (admissibleSelections M N : Set (Fin (M + 1) → ℕ))) P)
    (hindepIT : IndepFun I (fun ω (j : Fin N) ↦ T j.1 ω) P) {s : ℝ} (hs : 0 ≤ s) :
    P.real {ω | s ≤ randSelectionMinSpacing M T I ω} =
      ∑ k ∈ Finset.range (N - M + 1),
        (((N - k - 1).choose (M - 1) : ℝ) / ((N - 1).choose (M - 1) : ℝ)) *
          (((M : ℝ) * s) ^ k / (k.factorial : ℝ) * Real.exp (-(M : ℝ) * s)) := by
  classical
  let F : PowerSeries ℝ :=
    PowerSeries.mk fun n ↦ ∑ r ∈ Finset.range n, s ^ r / (r.factorial : ℝ)
  have hFM : F ^ M = PowerSeries.X ^ M * ((PowerSeries.invOneSubPow ℝ M).val *
      PowerSeries.rescale ((M : ℝ) * s) (PowerSeries.exp ℝ)) := by
    have hF := mk_tailSum_powerSeries_eq s
    change F = _ at hF
    rw [hF, mul_pow, mul_pow, pow_invOneSubPow_one, pow_rescale_exp, mul_left_comm, mul_assoc]
  have hcoeff_lhs : PowerSeries.coeff N (F ^ M) =
      ∑ n ∈ positiveCompositions M N,
        ∏ j : Fin M, ∑ r ∈ Finset.range (n j), s ^ r / (r.factorial : ℝ) := by
    rw [show F ^ M = ∏ _j : Fin M, F by simp [Finset.prod_const], PowerSeries.coeff_prod]
    let Spos : Finset (Fin M →₀ ℕ) :=
      (Finset.univ.finsuppAntidiag N).filter fun l ↦ ∀ j : Fin M, 1 ≤ l j
    have hfilt : ∑ l ∈ Finset.univ.finsuppAntidiag N, ∏ j : Fin M, PowerSeries.coeff (l j) F =
        ∑ l ∈ Spos, ∏ j : Fin M, PowerSeries.coeff (l j) F := by
      refine (Finset.sum_subset (Finset.filter_subset _ _) fun l hl hnot ↦ ?_).symm
      have h0 : ∃ j : Fin M, l j = 0 := by
        by_contra hpos
        push Not at hpos
        exact hnot (Finset.mem_filter.mpr ⟨hl, fun j ↦ Nat.pos_of_ne_zero (hpos j)⟩)
      obtain ⟨j₀, hj₀⟩ := h0
      exact Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [F, hj₀])
    rw [hfilt]
    refine Finset.sum_bij (fun l _ j ↦ l j) ?_ ?_ ?_ (fun l _ ↦ by simp [F])
    · intro l hl
      rw [Finset.mem_filter, Finset.mem_finsuppAntidiag] at hl
      rw [mem_positiveCompositions]
      exact ⟨hl.2, hl.1.1⟩
    · exact fun _ _ _ _ heq ↦ Finsupp.ext fun j ↦ congrFun heq j
    · intro n hn
      rw [mem_positiveCompositions] at hn
      refine ⟨Finsupp.equivFunOnFinite.symm n, Finset.mem_filter.mpr
        ⟨Finset.mem_finsuppAntidiag.mpr ⟨?_, Finset.subset_univ _⟩, ?_⟩, rfl⟩
      · simpa [Finsupp.equivFunOnFinite] using hn.2
      · exact fun j ↦ by simpa [Finsupp.equivFunOnFinite] using hn.1 j
  have hcoeff_rhs : PowerSeries.coeff N (F ^ M) =
      ∑ k ∈ Finset.range (N - M + 1),
        ((N - k - 1).choose (M - 1) : ℝ) * (((M : ℝ) * s) ^ k / (k.factorial : ℝ)) := by
    rw [hFM, PowerSeries.coeff_X_pow_mul', ite_eq_left hMN, PowerSeries.coeff_mul]
    refine (Finset.sum_bij (fun k _ ↦ (N - M - k, k)) ?_ ?_ ?_ ?_).symm
    · intro k hk
      have hk' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      exact Finset.mem_antidiagonal.mpr (by omega)
    · exact fun _ _ _ _ heq ↦ congrArg Prod.snd heq
    · rintro ⟨a, b⟩ hab
      rw [Finset.mem_antidiagonal] at hab
      refine ⟨b, Finset.mem_range.mpr (by omega), by ext <;> omega⟩
    · intro k hk
      have hk' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hM0 : 0 < M := Nat.lt_of_lt_of_le Nat.zero_lt_one hM
      rw [PowerSeries.invOneSubPow_val_eq_mk_sub_one_add_choose_of_pos (S := ℝ) (d := M) hM0,
        PowerSeries.coeff_mk, PowerSeries.coeff_rescale, PowerSeries.coeff_exp,
        Algebra.algebraMap_eq_smul_one, Rat.smul_one_eq_cast, Rat.cast_div, Rat.cast_one,
        Rat.cast_natCast, mul_one_div, show M - 1 + (N - M - k) = N - k - 1 by omega]
  rw [measureReal_le_randSelectionMinSpacing_eq_sum_positiveCompositions hM hMN hindepT hlawT
    hlawI hindepIT hs, ← hcoeff_lhs, hcoeff_rhs, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

/-! ### Coincidence at `M = 1` and `M = N` -/

private theorem randSelectionMinSpacing_ae_eq_of_card_eq_one {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {M N : ℕ} (hM : 1 ≤ M) (hMN : M ≤ N)
    (hcard : (admissibleSelections M N).card = 1) (T : ℕ → Ω → ℝ) {I : Ω → Fin (M + 1) → ℕ}
    (hI : HasLaw I (uniformOn (admissibleSelections M N : Set (Fin (M + 1) → ℕ))) P) :
    ∀ᵐ ω ∂P, randSelectionMinSpacing M T I ω = maxMinSpacing M N (walkPos (fun j ↦ T j ω)) := by
  obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp hcard
  filter_upwards [ae_mem_admissibleSelections hM hMN hI] with ω hi
  have heq : I ω = i₀ := Finset.mem_singleton.mp (hi₀ ▸ hi)
  rw [randSelectionMinSpacing_apply, heq, maxMinSpacing_of_le hM hMN]
  simp [hi₀]

/-- At `M = 1`, `S_rand = S^*` almost surely. -/
theorem randSelectionMinSpacing_ae_eq_maxMinSpacing_one {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : ℕ} (hN : 1 ≤ N) (T : ℕ → Ω → ℝ) {I : Ω → Fin 2 → ℕ}
    (hI : HasLaw I (uniformOn (admissibleSelections 1 N : Set (Fin 2 → ℕ))) P) :
    ∀ᵐ ω ∂P, randSelectionMinSpacing 1 T I ω = maxMinSpacing 1 N (walkPos (fun j ↦ T j ω)) :=
  randSelectionMinSpacing_ae_eq_of_card_eq_one le_rfl hN
    (by simp [card_admissibleSelections le_rfl hN]) T hI

/-- At `M = N`, `S_rand = S^*` almost surely. -/
theorem randSelectionMinSpacing_ae_eq_maxMinSpacing_self {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : ℕ} (hN : 1 ≤ N) (T : ℕ → Ω → ℝ) {I : Ω → Fin (N + 1) → ℕ}
    (hI : HasLaw I (uniformOn (admissibleSelections N N : Set (Fin (N + 1) → ℕ))) P) :
    ∀ᵐ ω ∂P, randSelectionMinSpacing N T I ω = maxMinSpacing N N (walkPos (fun j ↦ T j ω)) :=
  randSelectionMinSpacing_ae_eq_of_card_eq_one hN le_rfl
    (by simp [card_admissibleSelections hN le_rfl]) T hI

/-- Tail coincidence at `M = 1`: `ℙ(S_rand ≥ s) = ℙ(S^* ≥ s)`. -/
theorem measureReal_le_randSelectionMinSpacing_eq_one {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : ℕ} (hN : 1 ≤ N) (T : ℕ → Ω → ℝ) {I : Ω → Fin 2 → ℕ}
    (hI : HasLaw I (uniformOn (admissibleSelections 1 N : Set (Fin 2 → ℕ))) P) (s : ℝ) :
    P.real {ω | s ≤ randSelectionMinSpacing 1 T I ω} =
      P.real {ω | s ≤ maxMinSpacing 1 N (walkPos (fun j ↦ T j ω))} := by
  refine measureReal_congr ?_
  filter_upwards [randSelectionMinSpacing_ae_eq_maxMinSpacing_one hN T hI] with ω hω
  simp only [hω]

/-- Tail coincidence at `M = N`: `ℙ(S_rand ≥ s) = ℙ(S^* ≥ s)`. -/
theorem measureReal_le_randSelectionMinSpacing_eq_self {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : ℕ} (hN : 1 ≤ N) (T : ℕ → Ω → ℝ) {I : Ω → Fin (N + 1) → ℕ}
    (hI : HasLaw I (uniformOn (admissibleSelections N N : Set (Fin (N + 1) → ℕ))) P) (s : ℝ) :
    P.real {ω | s ≤ randSelectionMinSpacing N T I ω} =
      P.real {ω | s ≤ maxMinSpacing N N (walkPos (fun j ↦ T j ω))} := by
  refine measureReal_congr ?_
  filter_upwards [randSelectionMinSpacing_ae_eq_maxMinSpacing_self hN T hI] with ω hω
  simp only [hω]

end Papers.arxiv_2606_04837
