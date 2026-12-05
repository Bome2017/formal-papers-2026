module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
  Aswin Chandrasekaran,
  "Certified-Gap Dual-Price Policies for Real-Time Truckload Bid Acceptance with
  Relocating, Clock-Constrained Resources",
  arXiv:2607.16891 (v1), https://arxiv.org/abs/2607.16891v1.
Original paper copyright (c) 2026 the author(s), licensed under Creative Commons
Attribution 4.0 International (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv_2607_16891/README.md.
-/

public import PaperLib.Probability.LevyProcess.Basic
public import PaperLib.Probability.LevyProcess.UnitPoissonProcess
public import Papers.arxiv_2607_16891.FluidLP

import PaperLib.Probability.Martingale.Concentration
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Martingale.Basic
import Mathlib.Probability.Process.Filtration
import TauCeti.Probability.Distributions.Poisson.Basic
import TauCeti.Probability.Independence.Process.HasIndepIncrements

/-!
# Uniform Arrival Concentration and Poisson Moment Bounds

This module formalizes Appendix A.2, Lemma 6 of Aswin Chandrasekaran,
*"Certified-Gap Dual-Price Policies for Real-Time Truckload Bid Acceptance with Relocating,
Clock-Constrained Resources"* (`arXiv:2607.16891v1`), together with the continuous-time maximal
Freedman/Bennett inequality for unit-rate Poisson processes and exact first/second moment bounds
for hourly cell and total horizon arrival counts.

All proofs use only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `bennett_psi_ge_bernstein`, `neg_exp_sub_one_add_le_half_sq`: elementary Bennett/Bernstein
  exponential inequalities proved via second-derivative monotonicity.
* `unitPoisson_dyadic_upper_tail`, `unitPoisson_dyadic_lower_tail`: discrete dyadic maximal
  exponential bounds via Ville's supermartingale inequality.
* `unitPoisson_sup_sub_ge_le`, `unitPoisson_sup_neg_sub_ge_le`, `unitPoisson_sup_abs_sub_ge_le`:
  continuous-time maximal Freedman/Bennett inequalities for `IsUnitPoissonProcess`.
* `fluidCumArrival`, `laneCount`, `arrivalConcThreshold`, `arrivalConcEvent`: time-changed
  inhomogeneous lane arrival processes and the uniform concentration event `E_1`.
* `measureReal_compl_arrivalConcEvent_le`, `eventually_measureReal_compl_arrivalConcEvent_le`:
  Lemma 6, uniform concentration bound `Pr(E_1^c) ≤ 2 |L| / K^2`.
* `cellArrivalCount`, `hasLaw_cellArrivalCount`, `integral_cellArrivalCount`,
  `variance_cellArrivalCount`, `totalArrivalCount`, `integral_totalArrivalCount`,
  `integral_sq_totalArrivalCount_le`: Poisson laws and `L^1`/`L^2` moment bounds.
-/

public section

noncomputable section

namespace Papers.arxiv_2607_16891

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

/-! ### Part 1: Elementary Bennett / Bernstein Exponential Bounds -/

/-- The Bennett function `(1 + x) log (1 + x) - x` dominates the Bernstein rational bound
`3 x^2 / (6 + 2 x)` for all `x ≥ 0`. -/
theorem bennett_psi_ge_bernstein {x : ℝ} (hx : 0 ≤ x) :
    3 * x ^ 2 / (6 + 2 * x) ≤ (1 + x) * Real.log (1 + x) - x := by
  let g : ℝ → ℝ := fun t ↦ (1 + t) * Real.log (1 + t) - t - 3 * t ^ 2 / (6 + 2 * t)
  let g' : ℝ → ℝ := fun t ↦ Real.log (1 + t) - (3 / 2 - 27 / (2 * (3 + t) ^ 2))
  have hderiv_g' : ∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivAt g' (1 / (1 + t) - 27 / (3 + t) ^ 3) t := by
    intro t ht
    have ht1 : 1 + t ≠ 0 := by linarith [Set.mem_Ici.mp ht]
    have ht3 : 3 + t ≠ 0 := by linarith [Set.mem_Ici.mp ht]
    have h1 : HasDerivAt (fun s : ℝ ↦ Real.log (1 + s)) (1 / (1 + t)) t := by
      simpa using ((hasDerivAt_id' t).const_add (1 : ℝ)).log ht1
    have hpow : HasDerivAt (fun s : ℝ ↦ (3 + s) ^ 2) (2 * (3 + t)) t := by
      have h := ((hasDerivAt_id' t).const_add (3 : ℝ)).fun_pow 2
      convert h using 1
      ring
    have hden : HasDerivAt (fun s : ℝ ↦ 2 * (3 + s) ^ 2) (4 * (3 + t)) t := by
      have h := hpow.const_mul (2 : ℝ)
      convert h using 1
      ring
    have hden_ne : 2 * (3 + t) ^ 2 ≠ 0 := by positivity
    have hdiv : HasDerivAt (fun s : ℝ ↦ (27 : ℝ) / (2 * (3 + s) ^ 2))
        (-27 / (3 + t) ^ 3) t := by
      have h := (hasDerivAt_const t (27 : ℝ)).fun_div hden hden_ne
      convert h using 1
      field_simp [ht3]
      ring
    have hsub : HasDerivAt (fun s : ℝ ↦ (3 / 2 : ℝ) - 27 / (2 * (3 + s) ^ 2))
        (27 / (3 + t) ^ 3) t := by
      have h := (hasDerivAt_const t (3 / 2 : ℝ)).fun_sub hdiv
      convert h using 1
      ring
    exact h1.fun_sub hsub
  have hderiv_g : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt g (g' t) t := by
    intro t ht
    have ht1 : 1 + t ≠ 0 := by linarith [Set.mem_Ici.mp ht]
    have ht3 : 3 + t ≠ 0 := by linarith [Set.mem_Ici.mp ht]
    have hden_ne : 6 + 2 * t ≠ 0 := by linarith [Set.mem_Ici.mp ht]
    have hlog : HasDerivAt (fun s : ℝ ↦ Real.log (1 + s)) (1 / (1 + t)) t := by
      simpa using ((hasDerivAt_id' t).const_add (1 : ℝ)).log ht1
    have hprod : HasDerivAt (fun s : ℝ ↦ (1 + s) * Real.log (1 + s))
        (1 * Real.log (1 + t) + (1 + t) * (1 / (1 + t))) t :=
      ((hasDerivAt_id' t).const_add (1 : ℝ)).fun_mul hlog
    have hpart1 : HasDerivAt (fun s : ℝ ↦ (1 + s) * Real.log (1 + s) - s)
        (Real.log (1 + t)) t := by
      have h := hprod.fun_sub (hasDerivAt_id' t)
      convert h using 1
      field_simp [ht1]
      ring
    have hnum : HasDerivAt (fun s : ℝ ↦ 3 * s ^ 2) (6 * t) t := by
      have h := ((hasDerivAt_id' t).fun_pow 2).const_mul (3 : ℝ)
      convert h using 1
      ring
    have hden : HasDerivAt (fun s : ℝ ↦ 6 + 2 * s) 2 t := by
      have h := (hasDerivAt_const t (6 : ℝ)).fun_add ((hasDerivAt_id' t).const_mul (2 : ℝ))
      convert h using 1
      ring
    have hrat : HasDerivAt (fun s : ℝ ↦ 3 * s ^ 2 / (6 + 2 * s))
        (3 / 2 - 27 / (2 * (3 + t) ^ 2)) t := by
      have h := hnum.fun_div hden hden_ne
      convert h using 1
      field_simp [ht3, hden_ne]
      ring
    exact hpart1.fun_sub hrat
  have hg'_mono : MonotoneOn g' (Set.Ici (0 : ℝ)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici (0 : ℝ)) ?_ ?_ ?_
    · exact fun t ht ↦ (hderiv_g' t ht).continuousAt.continuousWithinAt
    · exact fun t ht ↦ (hderiv_g' t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht0 : 0 ≤ t := interior_subset ht
      rw [(hderiv_g' t ht0).deriv]
      have hpos1 : 0 < 1 + t := by linarith
      have hpos3 : 0 < 3 + t := by linarith
      have heq : 1 / (1 + t) - 27 / (3 + t) ^ 3 =
          t ^ 2 * (9 + t) / ((1 + t) * (3 + t) ^ 3) := by
        field_simp [hpos1.ne', hpos3.ne']
        ring
      rw [heq]
      positivity
  have hg'_nonneg : ∀ t ∈ Set.Ici (0 : ℝ), 0 ≤ g' t := by
    intro t ht
    have h0 : g' 0 = 0 := by dsimp [g']; norm_num
    rw [← h0]
    exact hg'_mono Set.self_mem_Ici ht ht
  have hg_mono : MonotoneOn g (Set.Ici (0 : ℝ)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici (0 : ℝ)) ?_ ?_ ?_
    · exact fun t ht ↦ (hderiv_g t ht).continuousAt.continuousWithinAt
    · exact fun t ht ↦ (hderiv_g t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht0 : 0 ≤ t := interior_subset ht
      rw [(hderiv_g t ht0).deriv]
      exact hg'_nonneg t ht0
  have hg0 : g 0 = 0 := by dsimp [g]; norm_num
  have hgx : 0 ≤ g x := by
    rw [← hg0]
    exact hg_mono Set.self_mem_Ici hx hx
  dsimp [g] at hgx
  linarith

/-- For every `c ≥ 0`, `exp (-c) - 1 + c ≤ c^2 / 2`. -/
theorem neg_exp_sub_one_add_le_half_sq {c : ℝ} (hc : 0 ≤ c) :
    Real.exp (-c) - 1 + c ≤ c ^ 2 / 2 := by
  let h : ℝ → ℝ := fun t ↦ t ^ 2 / 2 - (Real.exp (-t) - 1 + t)
  let h' : ℝ → ℝ := fun t ↦ t + Real.exp (-t) - 1
  have hderiv_h' : ∀ t : ℝ, HasDerivAt h' (1 - Real.exp (-t)) t := by
    intro t
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
      simpa using (hasDerivAt_id' t).fun_neg.exp
    have h1 := ((hasDerivAt_id' t).fun_add hexp).fun_sub (hasDerivAt_const t (1 : ℝ))
    convert h1 using 1
    ring
  have hderiv_h : ∀ t : ℝ, HasDerivAt h (h' t) t := by
    intro t
    have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t := by
      have h1 := ((hasDerivAt_id' t).fun_pow 2).div_const (2 : ℝ)
      convert h1 using 1
      ring
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
      simpa using (hasDerivAt_id' t).fun_neg.exp
    have h2 := (hexp.fun_sub (hasDerivAt_const t (1 : ℝ))).fun_add (hasDerivAt_id' t)
    have h3 := hsq.fun_sub h2
    convert h3 using 1
    dsimp [h']
    ring
  have hh'_mono : MonotoneOn h' (Set.Ici (0 : ℝ)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici (0 : ℝ)) ?_ ?_ ?_
    · exact fun t _ ↦ (hderiv_h' t).continuousAt.continuousWithinAt
    · exact fun t _ ↦ (hderiv_h' t).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht0 : 0 ≤ t := interior_subset ht
      rw [(hderiv_h' t).deriv]
      have hexp : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      linarith
  have hh'_nonneg : ∀ t ∈ Set.Ici (0 : ℝ), 0 ≤ h' t := by
    intro t ht
    have h0 : h' 0 = 0 := by dsimp [h']; norm_num
    rw [← h0]
    exact hh'_mono Set.self_mem_Ici ht ht
  have hh_mono : MonotoneOn h (Set.Ici (0 : ℝ)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici (0 : ℝ)) ?_ ?_ ?_
    · exact fun t _ ↦ (hderiv_h t).continuousAt.continuousWithinAt
    · exact fun t _ ↦ (hderiv_h t).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht0 : 0 ≤ t := interior_subset ht
      rw [(hderiv_h t).deriv]
      exact hh'_nonneg t ht0
  have hh0 : h 0 = 0 := by dsimp [h]; norm_num
  have hhc : 0 ≤ h c := by
    rw [← hh0]
    exact hh_mono Set.self_mem_Ici hc hc
  dsimp [h] at hhc
  linarith

/-! ### Part 2: Continuous-Time Maximal Freedman / Bennett Inequality -/

section UnitPoissonFreedman

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {Y : ℝ → Ω → ℝ}

private def dyadicGrid (v : ℝ) (hv : 0 ≤ v) (m k : ℕ) : ℝ≥0 :=
  ⟨((min k (2 ^ m) : ℕ) : ℝ) / (2 ^ m : ℝ) * v, by positivity⟩

private lemma dyadicGrid_coe (v : ℝ) (hv : 0 ≤ v) (m k : ℕ) :
    (dyadicGrid v hv m k : ℝ) = ((min k (2 ^ m) : ℕ) : ℝ) / (2 ^ m : ℝ) * v :=
  rfl

private lemma dyadicGrid_zero (v : ℝ) (hv : 0 ≤ v) (m : ℕ) :
    dyadicGrid v hv m 0 = 0 := by
  ext
  simp [dyadicGrid_coe]

private lemma dyadicGrid_mono (v : ℝ) (hv : 0 ≤ v) (m : ℕ) :
    Monotone (dyadicGrid v hv m) := by
  intro i j hij
  change ((min i (2 ^ m) : ℕ) : ℝ) / (2 ^ m : ℝ) * v ≤
    ((min j (2 ^ m) : ℕ) : ℝ) / (2 ^ m : ℝ) * v
  gcongr

private lemma dyadicGrid_le (v : ℝ) (hv : 0 ≤ v) (m k : ℕ) :
    (dyadicGrid v hv m k : ℝ) ≤ v := by
  rw [dyadicGrid_coe]
  have hfrac : ((min k (2 ^ m) : ℕ) : ℝ) / (2 ^ m : ℝ) ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact_mod_cast Nat.min_le_right k (2 ^ m)
  nlinarith

private lemma hasLaw_unitPoisson_sub (hY : ProbabilityTheory.IsUnitPoissonProcess μ Y)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    HasLaw (fun ω ↦ Y t ω - Y s ω)
      ((poissonMeasure (t - s).toNNReal).map (Nat.cast : ℕ → ℝ)) μ := by
  have hmeas : Measurable (fun ω ↦ Y t ω - Y s ω) :=
    (hY.isLevyProcess.measurable_eval (le_trans hs hst)).sub (hY.isLevyProcess.measurable_eval hs)
  refine ⟨hmeas.aemeasurable, ?_⟩
  rw [hY.isLevyProcess.map_sub_eq hs hst]
  exact (hY.hasLaw (sub_nonneg.mpr hst)).map_eq

private lemma integral_exp_mul_unitPoisson_sub (hY : ProbabilityTheory.IsUnitPoissonProcess μ Y)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (c : ℝ) :
    ∫ ω, Real.exp (c * (Y t ω - Y s ω)) ∂μ = Real.exp ((t - s) * (Real.exp c - 1)) := by
  have hlaw := hasLaw_unitPoisson_sub hY hs hst
  have hcomp : (fun ω ↦ Real.exp (c * (Y t ω - Y s ω))) =
      (fun x : ℝ ↦ Real.exp (c * x)) ∘ (fun ω ↦ Y t ω - Y s ω) := rfl
  rw [hcomp, hlaw.integral_comp (by fun_prop)]
  have hmgf := congr_fun (TauCeti.Probability.mgf_id_map_cast_poissonMeasure (t - s).toNNReal) c
  simp only [ProbabilityTheory.mgf] at hmgf
  rw [hmgf, Real.coe_toNNReal (t - s) (sub_nonneg.mpr hst)]

private lemma unitPoisson_dyadic_expSupermartingale
    (hY : ProbabilityTheory.IsUnitPoissonProcess μ Y)
    {v : ℝ} (hv : 0 ≤ v) (m : ℕ) (c : ℝ) :
    Supermartingale
      (fun k ω ↦ Real.exp (c * Y (dyadicGrid v hv m k : ℝ) ω -
        (dyadicGrid v hv m k : ℝ) * (Real.exp c - 1)))
      (Filtration.natural (fun k ω ↦ Y (dyadicGrid v hv m k : ℝ) ω)
        (fun k ↦ (hY.isLevyProcess.measurable_eval (dyadicGrid v hv m k).2).stronglyMeasurable))
      μ := by
  have : IsProbabilityMeasure μ := hY.isProbabilityMeasure
  let t := dyadicGrid v hv m
  let ℱ := Filtration.natural (fun k ω ↦ Y (t k : ℝ) ω)
    (fun k ↦ (hY.isLevyProcess.measurable_eval (t k).2).stronglyMeasurable)
  let M : ℕ → Ω → ℝ := fun k ω ↦ Real.exp (c * Y (t k : ℝ) ω - (t k : ℝ) * (Real.exp c - 1))
  change Supermartingale M ℱ μ
  have hmeasZ : ∀ k, Measurable (fun ω ↦ Y (t k : ℝ) ω) :=
    fun k ↦ hY.isLevyProcess.measurable_eval (t k).2
  have hadp : StronglyAdapted ℱ M := by
    intro k
    have hZ : StronglyMeasurable[ℱ k] (fun ω ↦ Y (t k : ℝ) ω) :=
      Filtration.stronglyAdapted_natural (u := fun j ω ↦ Y (t j : ℝ) ω)
        (fun j ↦ (hmeasZ j).stronglyMeasurable) k
    have hcont : Continuous (fun y : ℝ ↦ Real.exp (c * y - (t k : ℝ) * (Real.exp c - 1))) := by
      fun_prop
    exact hcont.comp_stronglyMeasurable hZ
  have hint : ∀ k, Integrable (M k) μ := by
    intro k
    have h1 : Integrable (fun ω ↦ Real.exp (c * Y (t k : ℝ) ω)) μ := by
      have hlaw := hY.hasLaw (t k).2
      have hpo := TauCeti.Probability.integrable_exp_mul_id_map_cast_poissonMeasure
        (t k : ℝ).toNNReal c
      have hpo' : Integrable (fun x : ℝ ↦ Real.exp (c * x)) (Measure.map (Y (t k : ℝ)) μ) := by
        exact hlaw.map_eq.symm ▸ hpo
      exact (integrable_map_measure hpo'.aestronglyMeasurable hlaw.aemeasurable).mp hpo'
    have hEq : M k = fun ω ↦
        Real.exp (-((t k : ℝ) * (Real.exp c - 1))) * Real.exp (c * Y (t k : ℝ) ω) := by
      ext ω
      dsimp [M]
      rw [← Real.exp_add]
      ring_nf
    rw [hEq]
    exact h1.const_mul _
  refine MeasureTheory.supermartingale_of_setIntegral_succ_le hadp hint ?_
  intro k s hs
  have hle_t : t k ≤ t (k + 1) := dyadicGrid_mono v hv m (Nat.le_succ k)
  have hle_tR : (t k : ℝ) ≤ (t (k + 1) : ℝ) := hle_t
  let Δ : Ω → ℝ := fun ω ↦ Y (t (k + 1) : ℝ) ω - Y (t k : ℝ) ω
  let δ : ℝ := (t (k + 1) : ℝ) - (t k : ℝ)
  let G : Ω → ℝ := fun ω ↦ Real.exp (c * Δ ω - δ * (Real.exp c - 1))
  have hfactor : ∀ ω, M (k + 1) ω = M k ω * G ω := by
    intro ω
    dsimp [M, G, Δ, δ]
    rw [← Real.exp_add]
    congr 1
    ring
  have hindep_past : IndepFun (fun ω (u : Set.Iic (t k)) ↦ Y (u : ℝ) ω) Δ μ := by
    have h0 : ∀ᵐ ω ∂μ, Y ((⊥ : ℝ≥0) : ℝ) ω = 0 :=
      Filter.Eventually.of_forall (fun ω ↦ hY.zero_of_nonpos ω le_rfl)
    exact hY.isLevyProcess.hasIndepIncrements.indepFun_past_sub
      (fun u : ℝ≥0 ↦ hY.isLevyProcess.measurable_eval u.2) h0 hle_t
  have hℱ_le : ℱ k ≤ MeasurableSpace.comap (fun ω (u : Set.Iic (t k)) ↦ Y (u : ℝ) ω)
      inferInstance := by
    refine iSup₂_le fun j hj ↦ ?_
    have htj : t j ≤ t k := dyadicGrid_mono v hv m hj
    have hcomp : (fun ω ↦ Y (t j : ℝ) ω) =
        (fun f : Set.Iic (t k) → ℝ ↦ f ⟨t j, htj⟩) ∘
          (fun ω (u : Set.Iic (t k)) ↦ Y (u : ℝ) ω) := rfl
    change MeasurableSpace.comap (fun ω ↦ Y (t j : ℝ) ω) inferInstance ≤
      MeasurableSpace.comap (fun ω (u : Set.Iic (t k)) ↦ Y (u : ℝ) ω) inferInstance
    rw [hcomp, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono
      (measurable_pi_apply (⟨t j, htj⟩ : Set.Iic (t k))).comap_le
  have hindep_ℱ : Indep (ℱ k) (MeasurableSpace.comap Δ inferInstance) μ :=
    ProbabilityTheory.indep_of_indep_of_le_left hindep_past hℱ_le
  have hMs_meas : Measurable[ℱ k] (s.indicator (M k)) :=
    (hadp k).measurable.indicator hs
  have hG_meas : Measurable (fun x : ℝ ↦ Real.exp (c * x - δ * (Real.exp c - 1))) := by
    fun_prop
  have hindep_ind : IndepFun (s.indicator (M k)) G μ := by
    rw [ProbabilityTheory.IndepFun_iff_Indep]
    refine ProbabilityTheory.indep_of_indep_of_le_left ?_ hMs_meas.comap_le
    refine ProbabilityTheory.indep_of_indep_of_le_right hindep_ℱ ?_
    have hG_eq : G = (fun x : ℝ ↦ Real.exp (c * x - δ * (Real.exp c - 1))) ∘ Δ := rfl
    rw [hG_eq, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono hG_meas.comap_le
  have hs_meas : MeasurableSet s := ℱ.le k s hs
  have hLHS : ∫ ω in s, M (k + 1) ω ∂μ = ∫ ω, s.indicator (M k) ω * G ω ∂μ := by
    rw [← MeasureTheory.integral_indicator hs_meas]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    by_cases hω : ω ∈ s
    · simp [Set.indicator_of_mem hω, hfactor ω]
    · simp [Set.indicator_of_notMem hω]
  have hMs_aesm : AEStronglyMeasurable (s.indicator (M k)) μ :=
    (hMs_meas.mono (ℱ.le k) le_rfl).aestronglyMeasurable
  have hG_aesm : AEStronglyMeasurable G μ :=
    (hG_meas.comp ((hmeasZ (k + 1)).sub (hmeasZ k))).aestronglyMeasurable
  have hmul : ∫ ω, s.indicator (M k) ω * G ω ∂μ =
      (∫ ω, s.indicator (M k) ω ∂μ) * (∫ ω, G ω ∂μ) :=
    hindep_ind.integral_mul_eq_mul_integral hMs_aesm hG_aesm
  have hG_int : ∫ ω, G ω ∂μ = 1 := by
    have hG_eq : G = fun ω ↦ Real.exp (-(δ * (Real.exp c - 1))) * Real.exp (c * Δ ω) := by
      ext ω
      dsimp [G]
      rw [← Real.exp_add]
      ring_nf
    rw [hG_eq, MeasureTheory.integral_const_mul]
    have hintΔ : ∫ ω, Real.exp (c * Δ ω) ∂μ =
        Real.exp (((t (k + 1) : ℝ) - (t k : ℝ)) * (Real.exp c - 1)) :=
      integral_exp_mul_unitPoisson_sub hY (t k).2 hle_tR c
    rw [hintΔ, ← Real.exp_add]
    have hzero :
        -(δ * (Real.exp c - 1)) + ((t (k + 1) : ℝ) - (t k : ℝ)) * (Real.exp c - 1) = 0 := by
      dsimp [δ]
      ring
    rw [hzero, Real.exp_zero]
  rw [hLHS, hmul, hG_int, mul_one, MeasureTheory.integral_indicator hs_meas]

private lemma unitPoisson_dyadic_exp_bound (hY : ProbabilityTheory.IsUnitPoissonProcess μ Y)
    {v : ℝ} (hv : 0 ≤ v) (m : ℕ) (c b : ℝ) :
    μ.real {ω | ∃ k : ℕ, k ≤ 2 ^ m ∧
      b ≤ c * (Y (((k : ℝ) / (2 ^ m : ℝ)) * v) ω - ((k : ℝ) / (2 ^ m : ℝ)) * v)} ≤
      Real.exp (-b + v * (Real.exp c - 1 - c)) := by
  have : IsProbabilityMeasure μ := hY.isProbabilityMeasure
  let t := dyadicGrid v hv m
  let M : ℕ → Ω → ℝ := fun k ω ↦ Real.exp (c * Y (t k : ℝ) ω - (t k : ℝ) * (Real.exp c - 1))
  have hsup := unitPoisson_dyadic_expSupermartingale hY hv m c
  have hM0 : ∀ k, 0 ≤ᵐ[μ] M k := fun k ↦ Filter.Eventually.of_forall fun ω ↦ (Real.exp_pos _).le
  have hinit : ∫ ω, M 0 ω ∂μ = 1 := by
    have hEq : M 0 = fun _ ↦ (1 : ℝ) := by
      ext ω
      dsimp [M, t]
      rw [dyadicGrid_zero, NNReal.coe_zero, hY.zero_of_nonpos ω le_rfl]
      norm_num
    rw [hEq, MeasureTheory.integral_const, probReal_univ, one_smul]
  let l : ℝ := Real.exp (b - v * (Real.exp c - 1 - c))
  have hl : 0 < l := Real.exp_pos _
  have hsub : {ω | ∃ k : ℕ, k ≤ 2 ^ m ∧
      b ≤ c * (Y (((k : ℝ) / (2 ^ m : ℝ)) * v) ω - ((k : ℝ) / (2 ^ m : ℝ)) * v)} ⊆
      {ω | ∃ k : ℕ, l ≤ M k ω} := by
    intro ω ⟨k, hk, hle⟩
    refine ⟨k, ?_⟩
    have htk : (t k : ℝ) = ((k : ℝ) / (2 ^ m : ℝ)) * v := by
      dsimp [t]
      rw [dyadicGrid_coe, min_eq_left hk]
    have htk_le : (t k : ℝ) ≤ v := dyadicGrid_le v hv m k
    have hphi_nonneg : 0 ≤ Real.exp c - 1 - c := by linarith [Real.add_one_le_exp c]
    have hmul_le : (t k : ℝ) * (Real.exp c - 1 - c) ≤ v * (Real.exp c - 1 - c) :=
      mul_le_mul_of_nonneg_right htk_le hphi_nonneg
    dsimp [l, M]
    apply Real.exp_le_exp.mpr
    rw [htk] at hmul_le ⊢
    linarith
  calc
    μ.real {ω | ∃ k : ℕ, k ≤ 2 ^ m ∧
        b ≤ c * (Y (((k : ℝ) / (2 ^ m : ℝ)) * v) ω - ((k : ℝ) / (2 ^ m : ℝ)) * v)}
      ≤ μ.real {ω | ∃ k : ℕ, l ≤ M k ω} := MeasureTheory.measureReal_mono hsub
    _ ≤ (∫ ω, M 0 ω ∂μ) / l := hsup.measureReal_exists_ge_le hM0 hl
    _ = Real.exp (-b + v * (Real.exp c - 1 - c)) := by
      rw [hinit, one_div, ← Real.exp_neg]
      congr 1
      ring

/-- Upper-tail exponential maximal inequality on a dyadic grid for a unit-rate Poisson process. -/
theorem unitPoisson_dyadic_upper_tail (hY : ProbabilityTheory.IsUnitPoissonProcess μ Y)
    {v : ℝ} (hv : 0 ≤ v) (m : ℕ) {c b : ℝ} (hc : 0 < c) :
    μ.real {ω | ∃ k : ℕ, k ≤ 2 ^ m ∧
      b ≤ Y (((k : ℝ) / (2 ^ m : ℝ)) * v) ω - ((k : ℝ) / (2 ^ m : ℝ)) * v} ≤
      Real.exp (-c * b + v * (Real.exp c - 1 - c)) := by
  have : IsProbabilityMeasure μ := hY.isProbabilityMeasure
  have hsub : {ω | ∃ k : ℕ, k ≤ 2 ^ m ∧
      b ≤ Y (((k : ℝ) / (2 ^ m : ℝ)) * v) ω - ((k : ℝ) / (2 ^ m : ℝ)) * v} ⊆
      {ω | ∃ k : ℕ, k ≤ 2 ^ m ∧
        c * b ≤ c * (Y (((k : ℝ) / (2 ^ m : ℝ)) * v) ω - ((k : ℝ) / (2 ^ m : ℝ)) * v)} := by
    intro ω ⟨k, hk, hle⟩
    exact ⟨k, hk, mul_le_mul_of_nonneg_left hle hc.le⟩
  calc
    μ.real {ω | ∃ k : ℕ, k ≤ 2 ^ m ∧
        b ≤ Y (((k : ℝ) / (2 ^ m : ℝ)) * v) ω - ((k : ℝ) / (2 ^ m : ℝ)) * v}
      ≤ μ.real {ω | ∃ k : ℕ, k ≤ 2 ^ m ∧
          c * b ≤ c * (Y (((k : ℝ) / (2 ^ m : ℝ)) * v) ω - ((k : ℝ) / (2 ^ m : ℝ)) * v)} :=
        MeasureTheory.measureReal_mono hsub
    _ ≤ Real.exp (-(c * b) + v * (Real.exp c - 1 - c)) :=
        unitPoisson_dyadic_exp_bound hY hv m c (c * b)
    _ = Real.exp (-c * b + v * (Real.exp c - 1 - c)) := by ring_nf

/-- Lower-tail exponential maximal inequality on a dyadic grid for a unit-rate Poisson process. -/
theorem unitPoisson_dyadic_lower_tail (hY : ProbabilityTheory.IsUnitPoissonProcess μ Y)
    {v : ℝ} (hv : 0 ≤ v) (m : ℕ) {c b : ℝ} (hc : 0 < c) :
    μ.real {ω | ∃ k : ℕ, k ≤ 2 ^ m ∧
      b ≤ -(Y (((k : ℝ) / (2 ^ m : ℝ)) * v) ω - ((k : ℝ) / (2 ^ m : ℝ)) * v)} ≤
      Real.exp (-c * b + v * (Real.exp (-c) - 1 + c)) := by
  have : IsProbabilityMeasure μ := hY.isProbabilityMeasure
  have hsub : {ω | ∃ k : ℕ, k ≤ 2 ^ m ∧
      b ≤ -(Y (((k : ℝ) / (2 ^ m : ℝ)) * v) ω - ((k : ℝ) / (2 ^ m : ℝ)) * v)} ⊆
      {ω | ∃ k : ℕ, k ≤ 2 ^ m ∧
        c * b ≤ (-c) * (Y (((k : ℝ) / (2 ^ m : ℝ)) * v) ω - ((k : ℝ) / (2 ^ m : ℝ)) * v)} := by
    intro ω ⟨k, hk, hle⟩
    refine ⟨k, hk, ?_⟩
    have hmul := mul_le_mul_of_nonneg_left hle hc.le
    linarith
  calc
    μ.real {ω | ∃ k : ℕ, k ≤ 2 ^ m ∧
        b ≤ -(Y (((k : ℝ) / (2 ^ m : ℝ)) * v) ω - ((k : ℝ) / (2 ^ m : ℝ)) * v)}
      ≤ μ.real {ω | ∃ k : ℕ, k ≤ 2 ^ m ∧
          c * b ≤ (-c) * (Y (((k : ℝ) / (2 ^ m : ℝ)) * v) ω - ((k : ℝ) / (2 ^ m : ℝ)) * v)} :=
        MeasureTheory.measureReal_mono hsub
    _ ≤ Real.exp (-(c * b) + v * (Real.exp (-c) - 1 - -c)) :=
        unitPoisson_dyadic_exp_bound hY hv m (-c) (c * b)
    _ = Real.exp (-c * b + v * (Real.exp (-c) - 1 + c)) := by ring_nf

private lemma exists_dyadic_ge_of_isRightContinuous {f : ℝ≥0 → ℝ} (hf : IsRightContinuous f)
    {v s a ε : ℝ} (hv : 0 < v) (hs0 : 0 ≤ s) (hsv : s ≤ v) (hε : 0 < ε)
    (hfa : a ≤ f ⟨s, hs0⟩) :
    ∃ m : ℕ, ∃ k : ℕ, k ≤ 2 ^ m ∧ a - ε ≤ f ⟨((k : ℝ) / (2 ^ m : ℝ)) * v, by positivity⟩ := by
  let s0 : ℝ≥0 := ⟨s, hs0⟩
  change a ≤ f s0 at hfa
  by_cases hEq : s = v
  · refine ⟨0, 1, by norm_num, ?_⟩
    have hsub : (⟨(((1 : ℕ) : ℝ) / (2 ^ 0 : ℝ)) * v, by positivity⟩ : ℝ≥0) = s0 := by
      ext
      dsimp [s0]
      subst hEq
      norm_num
    rw [hsub]
    linarith
  · have hslt : s < v := lt_of_le_of_ne hsv hEq
    have htend : Tendsto f (𝓝[>] s0) (𝓝 (f s0)) := hf s0
    have hmem : Set.Ioi (f s0 - ε) ∈ 𝓝 (f s0) := Ioi_mem_nhds (by linarith)
    have hpre : f ⁻¹' Set.Ioi (f s0 - ε) ∈ 𝓝[>] s0 := htend hmem
    rw [Metric.mem_nhdsWithin_iff] at hpre
    obtain ⟨δ, hδ, hball⟩ := hpre
    have hmin_pos : 0 < min δ (v - s) := lt_min hδ (sub_pos.mpr hslt)
    obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (div_pos hmin_pos hv) (by norm_num : (1 / 2 : ℝ) < 1)
    have hstep : v / (2 ^ m : ℝ) < min δ (v - s) := by
      have hpow : (1 / 2 : ℝ) ^ m = 1 / (2 ^ m : ℝ) := by rw [one_div_pow]
      rw [hpow] at hm
      have h1 : (1 / (2 ^ m : ℝ)) * v < (min δ (v - s) / v) * v :=
        mul_lt_mul_of_pos_right hm hv
      rw [div_mul_cancel₀ _ hv.ne'] at h1
      simpa [one_div, div_eq_inv_mul, mul_comm] using h1
    let k : ℕ := Nat.floor (s * (2 ^ m : ℝ) / v) + 1
    have h2m_pos : (0 : ℝ) < (2 ^ m : ℝ) := by positivity
    have hlt_succ : s * (2 ^ m : ℝ) / v < (k : ℝ) := by
      dsimp [k]
      exact_mod_cast Nat.lt_floor_add_one (s * (2 ^ m : ℝ) / v)
    have htk_gt : s < ((k : ℝ) / (2 ^ m : ℝ)) * v := by
      have h1 := mul_lt_mul_of_pos_right hlt_succ (div_pos hv h2m_pos)
      have hL : s * (2 ^ m : ℝ) / v * (v / (2 ^ m : ℝ)) = s := by
        field_simp [hv.ne', h2m_pos.ne']
      have hR : (k : ℝ) * (v / (2 ^ m : ℝ)) = ((k : ℝ) / (2 ^ m : ℝ)) * v := by ring
      linarith
    have htk_le : ((k : ℝ) / (2 ^ m : ℝ)) * v ≤ s + v / (2 ^ m : ℝ) := by
      have hk_cast : (k : ℝ) = (Nat.floor (s * (2 ^ m : ℝ) / v) : ℝ) + 1 := by
        dsimp [k]
        push_cast
        rfl
      rw [hk_cast, add_div, add_mul]
      have h1 : (Nat.floor (s * (2 ^ m : ℝ) / v) : ℝ) / (2 ^ m : ℝ) * v ≤
          (s * (2 ^ m : ℝ) / v) / (2 ^ m : ℝ) * v := by
        have hfl := Nat.floor_le (show 0 ≤ s * (2 ^ m : ℝ) / v by positivity)
        gcongr
      have h2 : (s * (2 ^ m : ℝ) / v) / (2 ^ m : ℝ) * v = s := by
        field_simp [hv.ne', h2m_pos.ne']
      have h3 : 1 / (2 ^ m : ℝ) * v = v / (2 ^ m : ℝ) := by ring
      linarith
    have htk_lt_v : ((k : ℝ) / (2 ^ m : ℝ)) * v < v := by
      have hlt_vs : v / (2 ^ m : ℝ) < v - s := lt_of_lt_of_le hstep (min_le_right _ _)
      linarith
    have hk_le : k ≤ 2 ^ m := by
      have hcast : (k : ℝ) ≤ (2 ^ m : ℝ) := by
        have h1 : ((k : ℝ) / (2 ^ m : ℝ)) * v ≤ 1 * v := by linarith
        have h2 : (k : ℝ) / (2 ^ m : ℝ) ≤ 1 := le_of_mul_le_mul_right h1 hv
        exact (div_le_one h2m_pos).mp h2
      exact_mod_cast hcast
    refine ⟨m, k, hk_le, ?_⟩
    let u : ℝ≥0 := ⟨((k : ℝ) / (2 ^ m : ℝ)) * v, by positivity⟩
    have hu_gt : s0 < u := by
      change s < ((k : ℝ) / (2 ^ m : ℝ)) * v
      exact htk_gt
    have hu_dist : dist u s0 < δ := by
      rw [NNReal.dist_eq, abs_of_nonneg (sub_nonneg.mpr (show (s0 : ℝ) ≤ (u : ℝ) from hu_gt.le))]
      have hlt_δ : v / (2 ^ m : ℝ) < δ := lt_of_lt_of_le hstep (min_le_left _ _)
      change ((k : ℝ) / (2 ^ m : ℝ)) * v - s < δ
      linarith
    have hmem_u : f u ∈ Set.Ioi (f s0 - ε) := hball ⟨hu_dist, hu_gt⟩
    have hlt_f : f s0 - ε < f u := hmem_u
    linarith

private lemma measureReal_sup_ge_of_dyadic [IsProbabilityMeasure μ]
    {Z : ℝ → Ω → ℝ} (hrc : ∀ ω, IsRightContinuous (fun u : ℝ≥0 ↦ Z (u : ℝ) ω))
    {v a ε B : ℝ} (hv : 0 < v) (hε : 0 < ε)
    (hdyad : ∀ m : ℕ, μ.real {ω | ∃ k : ℕ, k ≤ 2 ^ m ∧
      a - ε ≤ Z (((k : ℝ) / (2 ^ m : ℝ)) * v) ω} ≤ B) :
    μ.real {ω | ∃ s ∈ Set.Icc (0 : ℝ) v, a ≤ Z s ω} ≤ B := by
  let A : ℕ → Set Ω := fun m ↦
    {ω | ∃ k : ℕ, k ≤ 2 ^ m ∧ a - ε ≤ Z (((k : ℝ) / (2 ^ m : ℝ)) * v) ω}
  have hmono : Monotone A := by
    intro m₁ m₂ hm ω ⟨k, hk, hle⟩
    refine ⟨k * 2 ^ (m₂ - m₁), ?_, ?_⟩
    · calc
        k * 2 ^ (m₂ - m₁) ≤ 2 ^ m₁ * 2 ^ (m₂ - m₁) := Nat.mul_le_mul_right _ hk
        _ = 2 ^ m₂ := by rw [← pow_add, Nat.add_sub_of_le hm]
    · have hfrac : (((k * 2 ^ (m₂ - m₁) : ℕ) : ℝ) / (2 ^ m₂ : ℝ)) =
          (k : ℝ) / (2 ^ m₁ : ℝ) := by
        have hpow : (2 ^ m₂ : ℝ) = (2 ^ m₁ : ℝ) * (2 ^ (m₂ - m₁) : ℝ) := by
          rw [← pow_add, Nat.add_sub_of_le hm]
        rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, hpow]
        field_simp
      rw [hfrac]
      exact hle
  have hsub : {ω | ∃ s ∈ Set.Icc (0 : ℝ) v, a ≤ Z s ω} ⊆ ⋃ m : ℕ, A m := by
    intro ω ⟨s, ⟨hs0, hsv⟩, hle⟩
    obtain ⟨m, k, hk, hge⟩ := exists_dyadic_ge_of_isRightContinuous (hrc ω) hv hs0 hsv hε hle
    exact Set.mem_iUnion.mpr ⟨m, k, hk, hge⟩
  have htend : Tendsto (fun m ↦ μ.real (A m)) atTop (𝓝 (μ.real (⋃ m : ℕ, A m))) := by
    have ht := MeasureTheory.tendsto_measure_iUnion_atTop (μ := μ) hmono
    exact (ENNReal.continuousAt_toReal (measure_ne_top μ _)).tendsto.comp ht
  exact le_trans (MeasureTheory.measureReal_mono hsub)
    (le_of_tendsto htend (Filter.Eventually.of_forall hdyad))

private lemma tendsto_bennett_bound_right {v a : ℝ} (hv : 0 ≤ v) (ha : 0 < a) :
    Tendsto (fun ε : ℝ ↦ Real.exp (-((a - ε) ^ 2) / (2 * v + 2 * (a - ε) / 3)))
      (𝓝[>] (0 : ℝ)) (𝓝 (Real.exp (-(a ^ 2) / (2 * v + 2 * a / 3)))) := by
  have hden : 2 * v + 2 * a / 3 ≠ 0 := by linarith
  have hcont : ContinuousAt
      (fun ε : ℝ ↦ Real.exp (-((a - ε) ^ 2) / (2 * v + 2 * (a - ε) / 3))) 0 := by
    refine Real.continuous_exp.continuousAt.comp (ContinuousAt.div ?_ ?_ (by simpa using hden))
    · fun_prop
    · fun_prop
  simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds

/-- Continuous-time upper-tail Freedman/Bennett maximal inequality for a unit-rate Poisson
process. -/
theorem unitPoisson_sup_sub_ge_le (hY : ProbabilityTheory.IsUnitPoissonProcess μ Y)
    {v a : ℝ} (hv : 0 ≤ v) (ha : 0 < a) :
    μ.real {ω | ∃ s ∈ Set.Icc (0 : ℝ) v, a ≤ Y s ω - s} ≤
      Real.exp (-(a ^ 2) / (2 * v + 2 * a / 3)) := by
  have : IsProbabilityMeasure μ := hY.isProbabilityMeasure
  rcases eq_or_lt_of_le hv with rfl | hv_pos
  · have hempty : {ω | ∃ s ∈ Set.Icc (0 : ℝ) 0, a ≤ Y s ω - s} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_Icc, Set.mem_empty_iff_false, iff_false, not_exists,
        not_and]
      intro s ⟨hs0, hs1⟩ hle
      have hs : s = 0 := le_antisymm hs1 hs0
      subst hs
      rw [hY.zero_of_nonpos ω le_rfl, sub_zero] at hle
      linarith
    rw [hempty, measureReal_empty]
    exact (Real.exp_pos _).le
  · refine ge_of_tendsto (tendsto_bennett_bound_right hv ha) ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds ha)] with ε hε0 hεa
    have hε : 0 < ε := hε0
    have hεa' : ε < a := hεa
    have hb : 0 < a - ε := sub_pos.mpr hεa'
    let b : ℝ := a - ε
    let c : ℝ := Real.log (1 + b / v)
    have hc : 0 < c := Real.log_pos (by linarith [div_pos hb hv_pos])
    refine measureReal_sup_ge_of_dyadic (Z := fun s ω ↦ Y s ω - s)
      (fun ω ↦ ((hY.isCadlag ω).isRightContinuous).continuous_comp₂
        NNReal.continuous_coe.isRightContinuous continuous_sub) hv_pos hε fun m ↦ ?_
    calc
      μ.real {ω | ∃ k : ℕ, k ≤ 2 ^ m ∧
          b ≤ Y (((k : ℝ) / (2 ^ m : ℝ)) * v) ω - ((k : ℝ) / (2 ^ m : ℝ)) * v}
        ≤ Real.exp (-c * b + v * (Real.exp c - 1 - c)) :=
          unitPoisson_dyadic_upper_tail hY hv_pos.le m hc
      _ ≤ Real.exp (-(b ^ 2) / (2 * v + 2 * b / 3)) := by
          apply Real.exp_le_exp.mpr
          have h1bv : 0 < 1 + b / v := by positivity
          have hexp_c : Real.exp c = 1 + b / v := Real.exp_log h1bv
          have hpsi := bennett_psi_ge_bernstein (div_nonneg hb.le hv_pos.le)
          have hmul := mul_le_mul_of_nonneg_left hpsi hv_pos.le
          have hL : v * (3 * (b / v) ^ 2 / (6 + 2 * (b / v))) =
              b ^ 2 / (2 * v + 2 * b / 3) := by
            have hden1 : 6 + 2 * (b / v) ≠ 0 := by positivity
            have hden2 : 2 * v + 2 * b / 3 ≠ 0 := by positivity
            rw [mul_div_assoc', div_eq_div_iff hden1 hden2]
            field_simp [hv_pos.ne']
            ring
          have hR : -c * b + v * (Real.exp c - 1 - c) =
              -(v * ((1 + b / v) * Real.log (1 + b / v) - b / v)) := by
            rw [hexp_c]
            dsimp [c]
            field_simp [hv_pos.ne']
            ring
          rw [neg_div]
          linarith

/-- Continuous-time lower-tail Freedman/Bennett maximal inequality for a unit-rate Poisson
process. -/
theorem unitPoisson_sup_neg_sub_ge_le (hY : ProbabilityTheory.IsUnitPoissonProcess μ Y)
    {v a : ℝ} (hv : 0 ≤ v) (ha : 0 < a) :
    μ.real {ω | ∃ s ∈ Set.Icc (0 : ℝ) v, a ≤ -(Y s ω - s)} ≤
      Real.exp (-(a ^ 2) / (2 * v + 2 * a / 3)) := by
  have : IsProbabilityMeasure μ := hY.isProbabilityMeasure
  rcases eq_or_lt_of_le hv with rfl | hv_pos
  · have hempty : {ω | ∃ s ∈ Set.Icc (0 : ℝ) 0, a ≤ -(Y s ω - s)} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_Icc, Set.mem_empty_iff_false, iff_false, not_exists,
        not_and]
      intro s ⟨hs0, hs1⟩ hle
      have hs : s = 0 := le_antisymm hs1 hs0
      subst hs
      rw [hY.zero_of_nonpos ω le_rfl, sub_zero, neg_zero] at hle
      linarith
    rw [hempty, measureReal_empty]
    exact (Real.exp_pos _).le
  · refine ge_of_tendsto (tendsto_bennett_bound_right hv ha) ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds ha)] with ε hε0 hεa
    have hε : 0 < ε := hε0
    have hεa' : ε < a := hεa
    have hb : 0 < a - ε := sub_pos.mpr hεa'
    let b : ℝ := a - ε
    let c : ℝ := b / v
    have hc : 0 < c := div_pos hb hv_pos
    refine measureReal_sup_ge_of_dyadic (Z := fun s ω ↦ -(Y s ω - s))
      (fun ω ↦ (((hY.isCadlag ω).isRightContinuous).continuous_comp₂
        NNReal.continuous_coe.isRightContinuous continuous_sub).continuous_comp continuous_neg)
      hv_pos hε fun m ↦ ?_
    calc
      μ.real {ω | ∃ k : ℕ, k ≤ 2 ^ m ∧
          b ≤ -(Y (((k : ℝ) / (2 ^ m : ℝ)) * v) ω - ((k : ℝ) / (2 ^ m : ℝ)) * v)}
        ≤ Real.exp (-c * b + v * (Real.exp (-c) - 1 + c)) :=
          unitPoisson_dyadic_lower_tail hY hv_pos.le m hc
      _ ≤ Real.exp (-(b ^ 2) / (2 * v + 2 * b / 3)) := by
          apply Real.exp_le_exp.mpr
          have hquad := neg_exp_sub_one_add_le_half_sq hc.le
          have hstep1 : -c * b + v * (Real.exp (-c) - 1 + c) ≤ -c * b + v * (c ^ 2 / 2) := by
            nlinarith
          have hstep2 : -c * b + v * (c ^ 2 / 2) = -(b ^ 2) / (2 * v) := by
            dsimp [c]
            field_simp [hv_pos.ne']
            ring
          have hstep3 : -(b ^ 2) / (2 * v) ≤ -(b ^ 2) / (2 * v + 2 * b / 3) := by
            rw [neg_div, neg_div, neg_le_neg_iff]
            exact div_le_div_of_nonneg_left (sq_nonneg b) (by positivity) (by linarith)
          linarith

/-- Continuous-time two-sided Freedman/Bennett maximal inequality for a unit-rate Poisson
process. -/
theorem unitPoisson_sup_abs_sub_ge_le (hY : ProbabilityTheory.IsUnitPoissonProcess μ Y)
    {v a : ℝ} (hv : 0 ≤ v) (ha : 0 < a) :
    μ.real {ω | ∃ s ∈ Set.Icc (0 : ℝ) v, a ≤ |Y s ω - s|} ≤
      2 * Real.exp (-(a ^ 2) / (2 * v + 2 * a / 3)) := by
  have : IsProbabilityMeasure μ := hY.isProbabilityMeasure
  have hsub : {ω | ∃ s ∈ Set.Icc (0 : ℝ) v, a ≤ |Y s ω - s|} ⊆
      {ω | ∃ s ∈ Set.Icc (0 : ℝ) v, a ≤ Y s ω - s} ∪
      {ω | ∃ s ∈ Set.Icc (0 : ℝ) v, a ≤ -(Y s ω - s)} := by
    intro ω ⟨s, hs, habs⟩
    rcases le_abs.mp habs with h1 | h2
    · exact Or.inl ⟨s, hs, h1⟩
    · exact Or.inr ⟨s, hs, h2⟩
  calc
    μ.real {ω | ∃ s ∈ Set.Icc (0 : ℝ) v, a ≤ |Y s ω - s|}
      ≤ μ.real ({ω | ∃ s ∈ Set.Icc (0 : ℝ) v, a ≤ Y s ω - s} ∪
          {ω | ∃ s ∈ Set.Icc (0 : ℝ) v, a ≤ -(Y s ω - s)}) :=
        MeasureTheory.measureReal_mono hsub
    _ ≤ μ.real {ω | ∃ s ∈ Set.Icc (0 : ℝ) v, a ≤ Y s ω - s} +
        μ.real {ω | ∃ s ∈ Set.Icc (0 : ℝ) v, a ≤ -(Y s ω - s)} :=
        MeasureTheory.measureReal_union_le _ _
    _ ≤ Real.exp (-(a ^ 2) / (2 * v + 2 * a / 3)) +
        Real.exp (-(a ^ 2) / (2 * v + 2 * a / 3)) :=
        add_le_add (unitPoisson_sup_sub_ge_le hY hv ha) (unitPoisson_sup_neg_sub_ge_le hY hv ha)
    _ = 2 * Real.exp (-(a ^ 2) / (2 * v + 2 * a / 3)) := by ring

/-- Strict-inequality version of the continuous-time two-sided Freedman/Bennett maximal
inequality for a unit-rate Poisson process. -/
theorem unitPoisson_sup_abs_sub_gt_le (hY : ProbabilityTheory.IsUnitPoissonProcess μ Y)
    {v a : ℝ} (hv : 0 ≤ v) (ha : 0 < a) :
    μ.real {ω | ∃ s ∈ Set.Icc (0 : ℝ) v, a < |Y s ω - s|} ≤
      2 * Real.exp (-(a ^ 2) / (2 * v + 2 * a / 3)) := by
  have : IsProbabilityMeasure μ := hY.isProbabilityMeasure
  have hsub : {ω | ∃ s ∈ Set.Icc (0 : ℝ) v, a < |Y s ω - s|} ⊆
      {ω | ∃ s ∈ Set.Icc (0 : ℝ) v, a ≤ |Y s ω - s|} := by
    intro ω ⟨s, hs, hlt⟩
    exact ⟨s, hs, hlt.le⟩
  exact le_trans (MeasureTheory.measureReal_mono hsub) (unitPoisson_sup_abs_sub_ge_le hY hv ha)

/-- Complement form of the continuous-time two-sided Freedman/Bennett maximal inequality for a
unit-rate Poisson process. -/
theorem unitPoisson_not_forall_abs_sub_le (hY : ProbabilityTheory.IsUnitPoissonProcess μ Y)
    {v a : ℝ} (hv : 0 ≤ v) (ha : 0 < a) :
    μ.real {ω | ¬ ∀ s ∈ Set.Icc (0 : ℝ) v, |Y s ω - s| ≤ a} ≤
      2 * Real.exp (-(a ^ 2) / (2 * v + 2 * a / 3)) := by
  have hEq : {ω | ¬ ∀ s ∈ Set.Icc (0 : ℝ) v, |Y s ω - s| ≤ a} =
      {ω | ∃ s ∈ Set.Icc (0 : ℝ) v, a < |Y s ω - s|} := by
    ext ω
    change (¬ ∀ s ∈ Set.Icc (0 : ℝ) v, |Y s ω - s| ≤ a) ↔
      ∃ s ∈ Set.Icc (0 : ℝ) v, a < |Y s ω - s|
    push Not
    rfl
  rw [hEq]
  exact unitPoisson_sup_abs_sub_gt_le hY hv ha

end UnitPoissonFreedman

/-! ### Part 3: Time-Changed Lane Arrival Processes, Lemma 6, and Poisson Moments -/

section LaneArrivals

variable {M L : Type*} {T : ℕ}

private lemma memLp_finset_sum_fun {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {p : ℝ≥0∞} (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, MemLp (f i) p μ) :
    MemLp (fun ω ↦ ∑ i ∈ s, f i ω) p μ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp
  | insert a s ha ih =>
    have hEq : (fun ω ↦ ∑ i ∈ insert a s, f i ω) =
        fun ω ↦ f a ω + ∑ i ∈ s, f i ω := by
      ext ω
      exact Finset.sum_insert ha
    rw [hEq]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integrable_finset_sum_fun {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp
  | insert a s ha ih =>
    have hEq : (fun ω ↦ ∑ i ∈ insert a s, f i ω) =
        fun ω ↦ f a ω + ∑ i ∈ s, f i ω := by
      ext ω
      exact Finset.sum_insert ha
    rw [hEq]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_fun {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ ω, (∑ i ∈ s, f i ω) ∂μ = ∑ i ∈ s, ∫ ω, f i ω ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp
  | insert a s ha ih =>
    have hEq : (fun ω ↦ ∑ i ∈ insert a s, f i ω) =
        fun ω ↦ f a ω + ∑ i ∈ s, f i ω := by
      ext ω
      exact Finset.sum_insert ha
    rw [hEq, MeasureTheory.integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum_fun s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi), Finset.sum_insert ha]

/-- Cumulative fluid arrival compensator `μ_l(t) = ∫_0^t Λ_l(s) ds` for lane `l` up to time `t`. -/
def fluidCumArrival (net : FluidNetworkData M L T) (l : L) (t : ℝ) : ℝ :=
  fluidCumDispatch net.arrivalRate l t

theorem fluidCumArrival_def (net : FluidNetworkData M L T) (l : L) (t : ℝ) :
    fluidCumArrival net l t = fluidCumDispatch net.arrivalRate l t := by
  rfl

/-- Cumulative fluid arrival vanishes for nonpositive times `t ≤ 0`. -/
theorem fluidCumArrival_of_nonpos (net : FluidNetworkData M L T) (l : L) {t : ℝ} (ht : t ≤ 0) :
    fluidCumArrival net l t = 0 :=
  fluidCumDispatch_of_nonpos net.arrivalRate l ht

/-- Cumulative fluid arrival vanishes at `t = 0`. -/
@[simp]
theorem fluidCumArrival_zero (net : FluidNetworkData M L T) (l : L) :
    fluidCumArrival net l 0 = 0 :=
  fluidCumArrival_of_nonpos net l le_rfl

/-- At any integer timestamp `n : ℕ`, `μ_l(n) = ∑_{h < n} Λ_l(h)`. -/
theorem fluidCumArrival_natCast (net : FluidNetworkData M L T) (l : L) (n : ℕ) :
    fluidCumArrival net l (n : ℝ) = ∑ h : Fin T, if h.val < n then net.arrivalRate l h else 0 :=
  fluidCumDispatch_natCast net.arrivalRate l n

/-- At horizon `T`, `μ_l(T) = ∑_{h : Fin T} Λ_l(h)`. -/
theorem fluidCumArrival_horizon (net : FluidNetworkData M L T) (l : L) :
    fluidCumArrival net l (T : ℝ) = ∑ h : Fin T, net.arrivalRate l h := by
  rw [fluidCumArrival_natCast]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  simp [h.isLt]

/-- The cumulative fluid arrival increment over hour `[h, h + 1]` equals `Λ_l(h)`. -/
theorem fluidCumArrival_succ_sub (net : FluidNetworkData M L T) (l : L) (h : Fin T) :
    fluidCumArrival net l ((h.val + 1 : ℕ) : ℝ) - fluidCumArrival net l (h.val : ℝ) =
      net.arrivalRate l h := by
  rw [fluidCumArrival_natCast, fluidCumArrival_natCast, ← Finset.sum_sub_distrib]
  have hEq : (∑ j : Fin T,
      ((if j.val < h.val + 1 then net.arrivalRate l j else 0) -
        (if j.val < h.val then net.arrivalRate l j else 0))) =
      ∑ j : Fin T, if j = h then net.arrivalRate l j else 0 := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : j = h
    · subst hj
      simp
    · have hval : j.val ≠ h.val := fun hEq ↦ hj (Fin.ext hEq)
      by_cases hlt : j.val < h.val
      · have hlt1 : j.val < h.val + 1 := Nat.lt_succ_of_lt hlt
        simp [hj, hlt, hlt1]
      · have hlt1 : ¬ j.val < h.val + 1 := by omega
        simp [hj, hlt, hlt1]
  rw [hEq, Finset.sum_ite_eq' Finset.univ h]
  simp

/-- Cumulative fluid arrival is nonnegative whenever hourly arrival rates are nonnegative. -/
theorem fluidCumArrival_nonneg (net : FluidNetworkData M L T) (l : L)
    (hnonneg : ∀ h : Fin T, 0 ≤ net.arrivalRate l h) (t : ℝ) :
    0 ≤ fluidCumArrival net l t := by
  rw [fluidCumArrival_def, fluidCumDispatch_def]
  exact Finset.sum_nonneg fun h _ ↦ mul_nonneg (hnonneg h) (le_max_left _ _)

/-- Cumulative fluid arrival is monotone in `t` whenever hourly arrival rates are nonnegative. -/
theorem fluidCumArrival_mono (net : FluidNetworkData M L T) (l : L)
    (hnonneg : ∀ h : Fin T, 0 ≤ net.arrivalRate l h) :
    Monotone (fluidCumArrival net l) := by
  intro s t hst
  rw [fluidCumArrival_def, fluidCumArrival_def, fluidCumDispatch_def, fluidCumDispatch_def]
  refine Finset.sum_le_sum fun h _ ↦ ?_
  refine mul_le_mul_of_nonneg_left ?_ (hnonneg h)
  exact max_le_max_left 0 (min_le_min_left 1 (sub_le_sub_right hst _))

/-- If every hourly arrival rate on lane `l` lies in `[0, lamMax]`, then `μ_l(t) ≤ lamMax * T`
for all `t : ℝ`. -/
theorem fluidCumArrival_le_mul_T (net : FluidNetworkData M L T) (l : L) {lamMax : ℝ}
    (hnonneg : ∀ h : Fin T, 0 ≤ net.arrivalRate l h)
    (hle : ∀ h : Fin T, net.arrivalRate l h ≤ lamMax) (t : ℝ) :
    fluidCumArrival net l t ≤ lamMax * (T : ℝ) := by
  rw [fluidCumArrival_def, fluidCumDispatch_def]
  calc
    ∑ h : Fin T, net.arrivalRate l h * max 0 (min 1 (t - (h.val : ℝ)))
      ≤ ∑ h : Fin T, lamMax := by
        refine Finset.sum_le_sum fun h _ ↦ ?_
        have hcap : max (0 : ℝ) (min 1 (t - (h.val : ℝ))) ≤ 1 :=
          max_le zero_le_one (min_le_left _ _)
        calc
          net.arrivalRate l h * max 0 (min 1 (t - (h.val : ℝ)))
            ≤ net.arrivalRate l h * 1 := mul_le_mul_of_nonneg_left hcap (hnonneg h)
          _ = net.arrivalRate l h := mul_one _
          _ ≤ lamMax := hle h
    _ = lamMax * (T : ℝ) := by
      simp [Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- Time-changed inhomogeneous Poisson arrival count `N_l(t) = Y_l(K μ_l(t))` on lane `l`. -/
def laneCount {Ω : Type*} (net : FluidNetworkData M L T) (K : ℕ) (Y : L → ℝ → Ω → ℝ)
    (l : L) (t : ℝ) (ω : Ω) : ℝ :=
  Y l ((K : ℝ) * fluidCumArrival net l t) ω

theorem laneCount_def {Ω : Type*} (net : FluidNetworkData M L T) (K : ℕ) (Y : L → ℝ → Ω → ℝ)
    (l : L) (t : ℝ) :
    laneCount net K Y l t = fun ω ↦ Y l ((K : ℝ) * fluidCumArrival net l t) ω := by
  rfl

@[simp]
theorem laneCount_apply {Ω : Type*} (net : FluidNetworkData M L T) (K : ℕ) (Y : L → ℝ → Ω → ℝ)
    (l : L) (t : ℝ) (ω : Ω) :
    laneCount net K Y l t ω = Y l ((K : ℝ) * fluidCumArrival net l t) ω := by
  rfl

/-- Concentration radius `a_K = √(6 Λ_max T K log K)` from Lemma 6. -/
def arrivalConcThreshold (lamMax : ℝ) (T K : ℕ) : ℝ :=
  Real.sqrt (6 * lamMax * (T : ℝ) * (K : ℝ) * Real.log (K : ℝ))

theorem arrivalConcThreshold_def (lamMax : ℝ) (T K : ℕ) :
    arrivalConcThreshold lamMax T K =
      Real.sqrt (6 * lamMax * (T : ℝ) * (K : ℝ) * Real.log (K : ℝ)) := by
  rfl

theorem arrivalConcThreshold_nonneg (lamMax : ℝ) (T K : ℕ) :
    0 ≤ arrivalConcThreshold lamMax T K :=
  Real.sqrt_nonneg _

theorem arrivalConcThreshold_pos {lamMax : ℝ} {T K : ℕ}
    (hlam : 0 < lamMax) (hT : 0 < T) (hK : 2 ≤ K) :
    0 < arrivalConcThreshold lamMax T K := by
  rw [arrivalConcThreshold_def]
  have hTR : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hKR : (1 : ℝ) < (K : ℝ) := by
    have : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
    linarith
  have hlog : 0 < Real.log (K : ℝ) := Real.log_pos hKR
  exact Real.sqrt_pos.mpr (by positivity)

/-- Uniform arrival concentration event `E_1` from Lemma 6:
`∀ l ∈ L, ∀ t ∈ [0, T], |N_l(t) - K μ_l(t)| ≤ a_K`. -/
def arrivalConcEvent {Ω : Type*} (net : FluidNetworkData M L T) (K : ℕ) (Y : L → ℝ → Ω → ℝ)
    (lamMax : ℝ) : Set Ω :=
  {ω | ∀ l : L, ∀ t ∈ Set.Icc (0 : ℝ) (T : ℝ),
    |laneCount net K Y l t ω - (K : ℝ) * fluidCumArrival net l t| ≤
      arrivalConcThreshold lamMax T K}

theorem arrivalConcEvent_def {Ω : Type*} (net : FluidNetworkData M L T) (K : ℕ)
    (Y : L → ℝ → Ω → ℝ) (lamMax : ℝ) :
    arrivalConcEvent net K Y lamMax =
      {ω | ∀ l : L, ∀ t ∈ Set.Icc (0 : ℝ) (T : ℝ),
        |laneCount net K Y l t ω - (K : ℝ) * fluidCumArrival net l t| ≤
          arrivalConcThreshold lamMax T K} := by
  rfl

@[simp]
theorem mem_arrivalConcEvent_iff {Ω : Type*} (net : FluidNetworkData M L T) (K : ℕ)
    (Y : L → ℝ → Ω → ℝ) (lamMax : ℝ) (ω : Ω) :
    ω ∈ arrivalConcEvent net K Y lamMax ↔
      ∀ l : L, ∀ t ∈ Set.Icc (0 : ℝ) (T : ℝ),
        |laneCount net K Y l t ω - (K : ℝ) * fluidCumArrival net l t| ≤
          arrivalConcThreshold lamMax T K := by
  exact Iff.rfl

/-- Lemma 6 (`\label{lem:conc}`, Eq. (13)): Uniform arrival concentration over all lanes `l ∈ L`
and times `t ∈ [0, T]`. Whenever `8 log K ≤ 3 Λ_max T K` and `K ≥ 2`,
`Pr(E_1^c) ≤ 2 |L| / K^2`. -/
theorem measureReal_compl_arrivalConcEvent_le [Fintype L] {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (net : FluidNetworkData M L T) (K : ℕ) (Y : L → ℝ → Ω → ℝ)
    {lamMax : ℝ}
    (hY : ∀ l : L, ProbabilityTheory.IsUnitPoissonProcess μ (Y l))
    (hT : 0 < T) (hlam : 0 < lamMax)
    (hnonneg : ∀ l : L, ∀ h : Fin T, 0 ≤ net.arrivalRate l h)
    (hle : ∀ l : L, ∀ h : Fin T, net.arrivalRate l h ≤ lamMax)
    (hK : 2 ≤ K) (hreg : 8 * Real.log (K : ℝ) ≤ 3 * lamMax * (T : ℝ) * (K : ℝ)) :
    μ.real (arrivalConcEvent net K Y lamMax)ᶜ ≤ 2 * (Fintype.card L : ℝ) / (K : ℝ) ^ 2 := by
  by_cases hL : IsEmpty L
  · have hcompl : (arrivalConcEvent net K Y lamMax)ᶜ = ∅ := by
      ext ω
      simp [arrivalConcEvent_def]
    rw [hcompl, measureReal_empty, Fintype.card_eq_zero, Nat.cast_zero, mul_zero, zero_div]
  · rw [not_isEmpty_iff] at hL
    obtain ⟨l₀⟩ := hL
    have : IsProbabilityMeasure μ := (hY l₀).isProbabilityMeasure
    let v : ℝ := (K : ℝ) * (lamMax * (T : ℝ))
    let a : ℝ := arrivalConcThreshold lamMax T K
    have hTR : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
    have hKR : (1 : ℝ) < (K : ℝ) := by
      have : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
      linarith
    have hKpos : (0 : ℝ) < (K : ℝ) := by linarith
    have hlog : 0 < Real.log (K : ℝ) := Real.log_pos hKR
    have hv : 0 < v := by dsimp [v]; positivity
    have ha : 0 < a := arrivalConcThreshold_pos hlam hT hK
    have ha_sq : a ^ 2 = 6 * v * Real.log (K : ℝ) := by
      dsimp [a, v]
      rw [arrivalConcThreshold_def, Real.sq_sqrt (by positivity)]
      ring
    have hexp_le : -(a ^ 2) / (2 * v + 2 * a / 3) ≤ -2 * Real.log (K : ℝ) := by
      have hden : 0 < 2 * v + 2 * a / 3 := by positivity
      have h2a_le : 2 * a ≤ 3 * v := by
        have hsq : (2 * a) ^ 2 ≤ (3 * v) ^ 2 := by
          have hv_eq : lamMax * (T : ℝ) * (K : ℝ) = v := by dsimp [v]; ring
          have hreg' : 8 * Real.log (K : ℝ) ≤ 3 * v := by linarith
          calc
            (2 * a) ^ 2 = 4 * a ^ 2 := by ring
            _ = 4 * (6 * v * Real.log (K : ℝ)) := by rw [ha_sq]
            _ = 3 * v * (8 * Real.log (K : ℝ)) := by ring
            _ ≤ 3 * v * (3 * v) := mul_le_mul_of_nonneg_left hreg' (by positivity)
            _ = (3 * v) ^ 2 := by ring
        nlinarith
      rw [div_le_iff₀ hden]
      have h1 : 2 * (2 * v + 2 * a / 3) ≤ 6 * v := by linarith
      have h2 := mul_le_mul_of_nonneg_right h1 hlog.le
      nlinarith
    have hK_exp : Real.exp (-(a ^ 2) / (2 * v + 2 * a / 3)) ≤ 1 / (K : ℝ) ^ 2 := by
      calc
        Real.exp (-(a ^ 2) / (2 * v + 2 * a / 3))
          ≤ Real.exp (-2 * Real.log (K : ℝ)) := Real.exp_le_exp.mpr hexp_le
        _ = 1 / (K : ℝ) ^ 2 := by
          rw [show (-2 : ℝ) * Real.log (K : ℝ) = -(((2 : ℕ) : ℝ) * Real.log (K : ℝ)) by
            push_cast; ring,
            Real.exp_neg, ← Real.log_pow, Real.exp_log (pow_pos hKpos 2), one_div]
    have hsub : (arrivalConcEvent net K Y lamMax)ᶜ ⊆
        ⋃ l : L, {ω | ∃ s ∈ Set.Icc (0 : ℝ) v, a ≤ |Y l s ω - s|} := by
      intro ω hω
      rw [Set.mem_compl_iff, mem_arrivalConcEvent_iff] at hω
      push Not at hω
      obtain ⟨l, t, ht, hgt⟩ := hω
      refine Set.mem_iUnion.mpr ⟨l, (K : ℝ) * fluidCumArrival net l t, ⟨?_, ?_⟩, hgt.le⟩
      · exact mul_nonneg hKpos.le (fluidCumArrival_nonneg net l (hnonneg l) t)
      · exact mul_le_mul_of_nonneg_left (fluidCumArrival_le_mul_T net l (hnonneg l) (hle l) t)
          hKpos.le
    calc
      μ.real (arrivalConcEvent net K Y lamMax)ᶜ
        ≤ μ.real (⋃ l : L, {ω | ∃ s ∈ Set.Icc (0 : ℝ) v, a ≤ |Y l s ω - s|}) :=
          MeasureTheory.measureReal_mono hsub
      _ ≤ ∑ l : L, μ.real {ω | ∃ s ∈ Set.Icc (0 : ℝ) v, a ≤ |Y l s ω - s|} :=
          MeasureTheory.measureReal_iUnion_fintype_le _
      _ ≤ ∑ _l : L, 2 * (1 / (K : ℝ) ^ 2) := by
          refine Finset.sum_le_sum fun l _ ↦ ?_
          calc
            μ.real {ω | ∃ s ∈ Set.Icc (0 : ℝ) v, a ≤ |Y l s ω - s|}
              ≤ 2 * Real.exp (-(a ^ 2) / (2 * v + 2 * a / 3)) :=
                unitPoisson_sup_abs_sub_ge_le (hY l) hv.le ha
            _ ≤ 2 * (1 / (K : ℝ) ^ 2) := by linarith
      _ = 2 * (Fintype.card L : ℝ) / (K : ℝ) ^ 2 := by
          simp [Finset.sum_const, nsmul_eq_mul]
          ring

/-- Corollary of Lemma 6 stated directly for an independent unit-rate
Poisson family `IsIndepUnitPoissonFamily`. -/
theorem measureReal_compl_arrivalConcEvent_le_of_indep [Fintype L] {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (net : FluidNetworkData M L T) (K : ℕ) (Y : L → ℝ → Ω → ℝ)
    {lamMax : ℝ}
    (hY : ProbabilityTheory.IsIndepUnitPoissonFamily μ Y)
    (hT : 0 < T) (hlam : 0 < lamMax)
    (hnonneg : ∀ l : L, ∀ h : Fin T, 0 ≤ net.arrivalRate l h)
    (hle : ∀ l : L, ∀ h : Fin T, net.arrivalRate l h ≤ lamMax)
    (hK : 2 ≤ K) (hreg : 8 * Real.log (K : ℝ) ≤ 3 * lamMax * (T : ℝ) * (K : ℝ)) :
    μ.real (arrivalConcEvent net K Y lamMax)ᶜ ≤ 2 * (Fintype.card L : ℝ) / (K : ℝ) ^ 2 :=
  measureReal_compl_arrivalConcEvent_le net K Y
    (ProbabilityTheory.isIndepUnitPoissonFamily_iff.mp hY).2 hT hlam hnonneg hle hK hreg

/-- Asymptotic form of Lemma 6: for all sufficiently large `K`,
`Pr(E_1^c) ≤ 2 |L| / K^2`. -/
theorem eventually_measureReal_compl_arrivalConcEvent_le [Fintype L] {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (net : FluidNetworkData M L T) (Y : L → ℝ → Ω → ℝ)
    {lamMax : ℝ}
    (hY : ∀ l : L, ProbabilityTheory.IsUnitPoissonProcess μ (Y l))
    (hT : 0 < T) (hlam : 0 < lamMax)
    (hnonneg : ∀ l : L, ∀ h : Fin T, 0 ≤ net.arrivalRate l h)
    (hle : ∀ l : L, ∀ h : Fin T, net.arrivalRate l h ≤ lamMax) :
    ∀ᶠ K : ℕ in Filter.atTop,
      μ.real (arrivalConcEvent net K Y lamMax)ᶜ ≤ 2 * (Fintype.card L : ℝ) / (K : ℝ) ^ 2 := by
  have hTR : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hcoeff : 0 < 3 * lamMax * (T : ℝ) / 8 := by positivity
  have htend_real : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have htend_nat : Tendsto (fun K : ℕ ↦ Real.log (K : ℝ) / (K : ℝ)) atTop (𝓝 0) :=
    htend_real.comp tendsto_natCast_atTop_atTop
  have hev_ratio : ∀ᶠ K : ℕ in Filter.atTop,
      Real.log (K : ℝ) / (K : ℝ) < 3 * lamMax * (T : ℝ) / 8 :=
    htend_nat.eventually (Iio_mem_nhds hcoeff)
  filter_upwards [hev_ratio, eventually_ge_atTop (2 : ℕ)] with K hratio hK
  have hKpos : (0 : ℝ) < (K : ℝ) := by
    have : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
    linarith
  have hreg : 8 * Real.log (K : ℝ) ≤ 3 * lamMax * (T : ℝ) * (K : ℝ) := by
    have h1 : Real.log (K : ℝ) < (3 * lamMax * (T : ℝ) / 8) * (K : ℝ) :=
      (div_lt_iff₀ hKpos).mp hratio
    linarith
  exact measureReal_compl_arrivalConcEvent_le net K Y hY hT hlam hnonneg hle hK hreg

/-! ### Cell Arrival Counts and Poisson `L^1` / `L^2` Moments -/

/-- Number of realized arrivals in cell `(l, h)` over hour `[h, h + 1]`. -/
def cellArrivalCount {Ω : Type*} (net : FluidNetworkData M L T) (K : ℕ) (Y : L → ℝ → Ω → ℝ)
    (l : L) (h : Fin T) (ω : Ω) : ℝ :=
  laneCount net K Y l ((h.val + 1 : ℕ) : ℝ) ω - laneCount net K Y l (h.val : ℝ) ω

theorem cellArrivalCount_def {Ω : Type*} (net : FluidNetworkData M L T) (K : ℕ)
    (Y : L → ℝ → Ω → ℝ) (l : L) (h : Fin T) :
    cellArrivalCount net K Y l h =
      fun ω ↦ laneCount net K Y l ((h.val + 1 : ℕ) : ℝ) ω - laneCount net K Y l (h.val : ℝ) ω := by
  rfl

@[simp]
theorem cellArrivalCount_apply {Ω : Type*} (net : FluidNetworkData M L T) (K : ℕ)
    (Y : L → ℝ → Ω → ℝ) (l : L) (h : Fin T) (ω : Ω) :
    cellArrivalCount net K Y l h ω =
      laneCount net K Y l ((h.val + 1 : ℕ) : ℝ) ω - laneCount net K Y l (h.val : ℝ) ω := by
  rfl

/-- Cell arrival counts are nonnegative pointwise. -/
theorem nonneg_cellArrivalCount {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (net : FluidNetworkData M L T) (K : ℕ) (Y : L → ℝ → Ω → ℝ) (l : L) (h : Fin T)
    (hY : ProbabilityTheory.IsUnitPoissonProcess μ (Y l))
    (hnonneg : ∀ j : Fin T, 0 ≤ net.arrivalRate l j) (ω : Ω) :
    0 ≤ cellArrivalCount net K Y l h ω := by
  rw [cellArrivalCount_apply, laneCount_apply, laneCount_apply, sub_nonneg]
  have hs0 : 0 ≤ (K : ℝ) * fluidCumArrival net l (h.val : ℝ) :=
    mul_nonneg (Nat.cast_nonneg K) (fluidCumArrival_nonneg net l hnonneg _)
  have ht0 : 0 ≤ (K : ℝ) * fluidCumArrival net l ((h.val + 1 : ℕ) : ℝ) :=
    mul_nonneg (Nat.cast_nonneg K) (fluidCumArrival_nonneg net l hnonneg _)
  have hst : (K : ℝ) * fluidCumArrival net l (h.val : ℝ) ≤
      (K : ℝ) * fluidCumArrival net l ((h.val + 1 : ℕ) : ℝ) := by
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg K)
    exact fluidCumArrival_mono net l hnonneg (by exact_mod_cast Nat.le_succ h.val)
  exact hY.monotoneOn ω hs0 ht0 hst

/-- The arrival count in cell `(l, h)` has law `Poisson(K Λ_l(h))` pushed forward to `ℝ`. -/
theorem hasLaw_cellArrivalCount {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (net : FluidNetworkData M L T) (K : ℕ) (Y : L → ℝ → Ω → ℝ) (l : L) (h : Fin T)
    (hY : ProbabilityTheory.IsUnitPoissonProcess μ (Y l))
    (hnonneg : ∀ j : Fin T, 0 ≤ net.arrivalRate l j) :
    HasLaw (cellArrivalCount net K Y l h)
      ((poissonMeasure ((K : ℝ) * net.arrivalRate l h).toNNReal).map
        (Nat.cast : ℕ → ℝ)) μ := by
  let s : ℝ := (K : ℝ) * fluidCumArrival net l (h.val : ℝ)
  let t : ℝ := (K : ℝ) * fluidCumArrival net l ((h.val + 1 : ℕ) : ℝ)
  have hs : 0 ≤ s := mul_nonneg (Nat.cast_nonneg K) (fluidCumArrival_nonneg net l hnonneg _)
  have hts : t - s = (K : ℝ) * net.arrivalRate l h := by
    dsimp [s, t]
    rw [← mul_sub, fluidCumArrival_succ_sub]
  have hst : s ≤ t := by
    rw [← sub_nonneg, hts]
    exact mul_nonneg (Nat.cast_nonneg K) (hnonneg h)
  have hlaw := hasLaw_unitPoisson_sub hY hs hst
  rw [hts] at hlaw
  exact hlaw

/-- The expected arrival count in cell `(l, h)` equals `K Λ_l(h)`. -/
theorem integral_cellArrivalCount {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (net : FluidNetworkData M L T) (K : ℕ) (Y : L → ℝ → Ω → ℝ) (l : L) (h : Fin T)
    (hY : ProbabilityTheory.IsUnitPoissonProcess μ (Y l))
    (hnonneg : ∀ j : Fin T, 0 ≤ net.arrivalRate l j) :
    ∫ ω, cellArrivalCount net K Y l h ω ∂μ = (K : ℝ) * net.arrivalRate l h := by
  have hlaw := hasLaw_cellArrivalCount net K Y l h hY hnonneg
  rw [TauCeti.Probability.integral_of_hasLaw_map_cast_poissonMeasure hlaw,
    Real.coe_toNNReal _ (mul_nonneg (Nat.cast_nonneg K) (hnonneg h))]

/-- The variance of the arrival count in cell `(l, h)` equals `K Λ_l(h)`. -/
theorem variance_cellArrivalCount {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (net : FluidNetworkData M L T) (K : ℕ) (Y : L → ℝ → Ω → ℝ) (l : L) (h : Fin T)
    (hY : ProbabilityTheory.IsUnitPoissonProcess μ (Y l))
    (hnonneg : ∀ j : Fin T, 0 ≤ net.arrivalRate l j) :
    ProbabilityTheory.variance (cellArrivalCount net K Y l h) μ =
      (K : ℝ) * net.arrivalRate l h := by
  have hlaw := hasLaw_cellArrivalCount net K Y l h hY hnonneg
  rw [TauCeti.Probability.variance_of_hasLaw_map_cast_poissonMeasure hlaw,
    Real.coe_toNNReal _ (mul_nonneg (Nat.cast_nonneg K) (hnonneg h))]

/-- Cell arrival counts belong to `L^2(μ)`. -/
theorem memLp_two_cellArrivalCount {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (net : FluidNetworkData M L T) (K : ℕ) (Y : L → ℝ → Ω → ℝ) (l : L) (h : Fin T)
    (hY : ProbabilityTheory.IsUnitPoissonProcess μ (Y l))
    (hnonneg : ∀ j : Fin T, 0 ≤ net.arrivalRate l j) :
    MemLp (cellArrivalCount net K Y l h) 2 μ := by
  have hlaw := hasLaw_cellArrivalCount net K Y l h hY hnonneg
  exact hlaw.memLp (TauCeti.Probability.memLp_id_map_cast_poissonMeasure _ 2)

/-- Cell arrival counts are integrable. -/
theorem integrable_cellArrivalCount {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (net : FluidNetworkData M L T) (K : ℕ) (Y : L → ℝ → Ω → ℝ) (l : L) (h : Fin T)
    (hY : ProbabilityTheory.IsUnitPoissonProcess μ (Y l))
    (hnonneg : ∀ j : Fin T, 0 ≤ net.arrivalRate l j) :
    Integrable (cellArrivalCount net K Y l h) μ := by
  have : IsProbabilityMeasure μ := hY.isProbabilityMeasure
  exact (memLp_two_cellArrivalCount net K Y l h hY hnonneg).integrable one_le_two

/-- Law of the cumulative lane arrival count `N_l(t)` at any time `t : ℝ`. -/
theorem hasLaw_laneCount {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (net : FluidNetworkData M L T) (K : ℕ) (Y : L → ℝ → Ω → ℝ) (l : L) (t : ℝ)
    (hY : ProbabilityTheory.IsUnitPoissonProcess μ (Y l))
    (hnonneg : ∀ j : Fin T, 0 ≤ net.arrivalRate l j) :
    HasLaw (laneCount net K Y l t)
      ((poissonMeasure ((K : ℝ) * fluidCumArrival net l t).toNNReal).map
        (Nat.cast : ℕ → ℝ)) μ :=
  hY.hasLaw (mul_nonneg (Nat.cast_nonneg K) (fluidCumArrival_nonneg net l hnonneg t))

/-- Total realized arrival count across all lanes over `[0, T]`. -/
def totalArrivalCount [Fintype L] {Ω : Type*} (net : FluidNetworkData M L T) (K : ℕ)
    (Y : L → ℝ → Ω → ℝ) (ω : Ω) : ℝ :=
  ∑ l : L, laneCount net K Y l (T : ℝ) ω

theorem totalArrivalCount_def [Fintype L] {Ω : Type*} (net : FluidNetworkData M L T) (K : ℕ)
    (Y : L → ℝ → Ω → ℝ) :
    totalArrivalCount net K Y = fun ω ↦ ∑ l : L, laneCount net K Y l (T : ℝ) ω := by
  rfl

@[simp]
theorem totalArrivalCount_apply [Fintype L] {Ω : Type*} (net : FluidNetworkData M L T) (K : ℕ)
    (Y : L → ℝ → Ω → ℝ) (ω : Ω) :
    totalArrivalCount net K Y ω = ∑ l : L, laneCount net K Y l (T : ℝ) ω := by
  rfl

/-- Total arrival count over `[0, T]` is nonnegative for every outcome `ω`. -/
theorem nonneg_totalArrivalCount [Fintype L] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (net : FluidNetworkData M L T) (K : ℕ) (Y : L → ℝ → Ω → ℝ)
    (hY : ∀ l : L, ProbabilityTheory.IsUnitPoissonProcess μ (Y l))
    (hnonneg : ∀ l : L, ∀ h : Fin T, 0 ≤ net.arrivalRate l h) (ω : Ω) :
    0 ≤ totalArrivalCount net K Y ω := by
  rw [totalArrivalCount_apply]
  refine Finset.sum_nonneg fun l _ ↦ ?_
  exact (hY l).nonneg ω
    (mul_nonneg (Nat.cast_nonneg K) (fluidCumArrival_nonneg net l (hnonneg l) _))

/-- Total arrival count belongs to `L^2(μ)`. -/
theorem memLp_two_totalArrivalCount [Fintype L] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (net : FluidNetworkData M L T) (K : ℕ) (Y : L → ℝ → Ω → ℝ)
    (hY : ∀ l : L, ProbabilityTheory.IsUnitPoissonProcess μ (Y l))
    (hnonneg : ∀ l : L, ∀ h : Fin T, 0 ≤ net.arrivalRate l h) :
    MemLp (totalArrivalCount net K Y) 2 μ := by
  rw [totalArrivalCount_def]
  refine memLp_finset_sum_fun Finset.univ fun l _ ↦ ?_
  have hlaw := hasLaw_laneCount net K Y l (T : ℝ) (hY l) (hnonneg l)
  exact hlaw.memLp (TauCeti.Probability.memLp_id_map_cast_poissonMeasure _ 2)

/-- Total arrival count is integrable. -/
theorem integrable_totalArrivalCount [Fintype L] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (net : FluidNetworkData M L T) (K : ℕ) (Y : L → ℝ → Ω → ℝ)
    (hY : ∀ l : L, ProbabilityTheory.IsUnitPoissonProcess μ (Y l))
    (hnonneg : ∀ l : L, ∀ h : Fin T, 0 ≤ net.arrivalRate l h) :
    Integrable (totalArrivalCount net K Y) μ := by
  by_cases hL : IsEmpty L
  · have hzero : totalArrivalCount net K Y = 0 := by
      ext ω
      simp [totalArrivalCount_apply]
    rw [hzero]
    exact integrable_zero _ _ _
  · rw [not_isEmpty_iff] at hL
    obtain ⟨l₀⟩ := hL
    have : IsProbabilityMeasure μ := (hY l₀).isProbabilityMeasure
    exact (memLp_two_totalArrivalCount net K Y hY hnonneg).integrable one_le_two

/-- Expected total arrival count over `[0, T]` equals `K ∑_l μ_l(T)`. -/
theorem integral_totalArrivalCount [Fintype L] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (net : FluidNetworkData M L T) (K : ℕ) (Y : L → ℝ → Ω → ℝ)
    (hY : ∀ l : L, ProbabilityTheory.IsUnitPoissonProcess μ (Y l))
    (hnonneg : ∀ l : L, ∀ h : Fin T, 0 ≤ net.arrivalRate l h) :
    ∫ ω, totalArrivalCount net K Y ω ∂μ = (K : ℝ) * ∑ l : L, fluidCumArrival net l (T : ℝ) := by
  rw [totalArrivalCount_def, Finset.mul_sum]
  have hint : ∀ l ∈ (Finset.univ : Finset L), Integrable (laneCount net K Y l (T : ℝ)) μ := by
    intro l _
    have : IsProbabilityMeasure μ := (hY l).isProbabilityMeasure
    have hlaw := hasLaw_laneCount net K Y l (T : ℝ) (hY l) (hnonneg l)
    exact (hlaw.memLp (TauCeti.Probability.memLp_id_map_cast_poissonMeasure _ 2)).integrable
      one_le_two
  rw [integral_finset_sum_fun Finset.univ hint]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hlaw := hasLaw_laneCount net K Y l (T : ℝ) (hY l) (hnonneg l)
  rw [TauCeti.Probability.integral_of_hasLaw_map_cast_poissonMeasure hlaw,
    Real.coe_toNNReal _
      (mul_nonneg (Nat.cast_nonneg K) (fluidCumArrival_nonneg net l (hnonneg l) _))]

/-- Explicit `O(K^2)` second-moment bound for the total arrival count over `[0, T]`:
`E[(∑_l N_l(T))^2] ≤ |L| ∑_l ((K μ_l(T))^2 + K μ_l(T))`. -/
theorem integral_sq_totalArrivalCount_le [Fintype L] {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (net : FluidNetworkData M L T) (K : ℕ) (Y : L → ℝ → Ω → ℝ)
    (hY : ∀ l : L, ProbabilityTheory.IsUnitPoissonProcess μ (Y l))
    (hnonneg : ∀ l : L, ∀ h : Fin T, 0 ≤ net.arrivalRate l h) :
    ∫ ω, (totalArrivalCount net K Y ω) ^ 2 ∂μ ≤
      (Fintype.card L : ℝ) * ∑ l : L,
        (((K : ℝ) * fluidCumArrival net l (T : ℝ)) ^ 2 +
          (K : ℝ) * fluidCumArrival net l (T : ℝ)) := by
  have hint_sq_lane : ∀ l : L, Integrable (fun ω ↦ (laneCount net K Y l (T : ℝ) ω) ^ 2) μ := by
    intro l
    have hlaw := hasLaw_laneCount net K Y l (T : ℝ) (hY l) (hnonneg l)
    exact (hlaw.memLp (TauCeti.Probability.memLp_id_map_cast_poissonMeasure _ 2)).integrable_sq
  have hint_sq_tot : Integrable (fun ω ↦ (totalArrivalCount net K Y ω) ^ 2) μ :=
    (memLp_two_totalArrivalCount net K Y hY hnonneg).integrable_sq
  have hint_rhs : Integrable
      (fun ω ↦ (Fintype.card L : ℝ) * ∑ l : L, (laneCount net K Y l (T : ℝ) ω) ^ 2) μ :=
    (integrable_finset_sum_fun Finset.univ fun l _ ↦ hint_sq_lane l).const_mul _
  have hpt : ∀ ω, (totalArrivalCount net K Y ω) ^ 2 ≤
      (Fintype.card L : ℝ) * ∑ l : L, (laneCount net K Y l (T : ℝ) ω) ^ 2 := by
    intro ω
    rw [totalArrivalCount_apply]
    simpa [Finset.card_univ] using
      sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset L))
        (f := fun l ↦ laneCount net K Y l (T : ℝ) ω)
  calc
    ∫ ω, (totalArrivalCount net K Y ω) ^ 2 ∂μ
      ≤ ∫ ω, (Fintype.card L : ℝ) * ∑ l : L, (laneCount net K Y l (T : ℝ) ω) ^ 2 ∂μ :=
        MeasureTheory.integral_mono hint_sq_tot hint_rhs hpt
    _ = (Fintype.card L : ℝ) * ∑ l : L, ∫ ω, (laneCount net K Y l (T : ℝ) ω) ^ 2 ∂μ := by
        rw [MeasureTheory.integral_const_mul,
          integral_finset_sum_fun Finset.univ fun l _ ↦ hint_sq_lane l]
    _ = (Fintype.card L : ℝ) * ∑ l : L,
          (((K : ℝ) * fluidCumArrival net l (T : ℝ)) ^ 2 +
            (K : ℝ) * fluidCumArrival net l (T : ℝ)) := by
        congr 1
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        have hlaw := hasLaw_laneCount net K Y l (T : ℝ) (hY l) (hnonneg l)
        have hcomp : (fun ω ↦ (laneCount net K Y l (T : ℝ) ω) ^ 2) =
            (fun x : ℝ ↦ x ^ 2) ∘ laneCount net K Y l (T : ℝ) := rfl
        rw [hcomp, hlaw.integral_comp (by fun_prop),
          TauCeti.Probability.integral_sq_map_cast_poissonMeasure,
          Real.coe_toNNReal _
            (mul_nonneg (Nat.cast_nonneg K) (fluidCumArrival_nonneg net l (hnonneg l) _))]

/-- Uniform `O(K^2)` second-moment bound on the total arrival count when all hourly arrival
rates are bounded above by `lamMax`. -/
theorem integral_sq_totalArrivalCount_le_of_le [Fintype L] {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (net : FluidNetworkData M L T) (K : ℕ) (Y : L → ℝ → Ω → ℝ)
    {lamMax : ℝ}
    (hY : ∀ l : L, ProbabilityTheory.IsUnitPoissonProcess μ (Y l))
    (hnonneg : ∀ l : L, ∀ h : Fin T, 0 ≤ net.arrivalRate l h)
    (hle : ∀ l : L, ∀ h : Fin T, net.arrivalRate l h ≤ lamMax) :
    ∫ ω, (totalArrivalCount net K Y ω) ^ 2 ∂μ ≤
      (Fintype.card L : ℝ) ^ 2 *
        (((K : ℝ) * (lamMax * (T : ℝ))) ^ 2 + (K : ℝ) * (lamMax * (T : ℝ))) := by
  calc
    ∫ ω, (totalArrivalCount net K Y ω) ^ 2 ∂μ
      ≤ (Fintype.card L : ℝ) * ∑ l : L,
          (((K : ℝ) * fluidCumArrival net l (T : ℝ)) ^ 2 +
            (K : ℝ) * fluidCumArrival net l (T : ℝ)) :=
        integral_sq_totalArrivalCount_le net K Y hY hnonneg
    _ ≤ (Fintype.card L : ℝ) * ∑ _l : L,
          (((K : ℝ) * (lamMax * (T : ℝ))) ^ 2 + (K : ℝ) * (lamMax * (T : ℝ))) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l _ ↦ ?_) (Nat.cast_nonneg _)
        have hμ0 : 0 ≤ (K : ℝ) * fluidCumArrival net l (T : ℝ) :=
          mul_nonneg (Nat.cast_nonneg K) (fluidCumArrival_nonneg net l (hnonneg l) _)
        have hμle : (K : ℝ) * fluidCumArrival net l (T : ℝ) ≤ (K : ℝ) * (lamMax * (T : ℝ)) :=
          mul_le_mul_of_nonneg_left (fluidCumArrival_le_mul_T net l (hnonneg l) (hle l) _)
            (Nat.cast_nonneg K)
        have hsq : ((K : ℝ) * fluidCumArrival net l (T : ℝ)) ^ 2 ≤
            ((K : ℝ) * (lamMax * (T : ℝ))) ^ 2 := by
          nlinarith
        linarith
    _ = (Fintype.card L : ℝ) ^ 2 *
          (((K : ℝ) * (lamMax * (T : ℝ))) ^ 2 + (K : ℝ) * (lamMax * (T : ℝ))) := by
        simp [Finset.sum_const, nsmul_eq_mul]
        ring

end LaneArrivals

end Papers.arxiv_2607_16891
