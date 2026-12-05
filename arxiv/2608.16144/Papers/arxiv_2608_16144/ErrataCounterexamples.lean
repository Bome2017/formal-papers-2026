module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhen Fu, Jiange Li, "Central limit theorem
   in Rényi divergence for lattice random variables", arXiv:2608.16144,
   https://arxiv.org/abs/2608.16144. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2608_16144/README.md.
-/

public import PaperLib.InformationTheory.Renyi.Divergence
public import PaperLib.Probability.CentralLimitTheorem.LatticeEdgeworth.Cumulants
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2608_16144.Basic
public import Papers.arxiv_2608_16144.BulkTaylorSetup
public import Papers.arxiv_2608_16144.DivergenceBridges
public import Papers.arxiv_2608_16144.LaplaceEstimates
public import TauCeti.Probability.Distributions.Rademacher.Basic

import PaperLib.InformationTheory.Renyi.Monotonicity
import PaperLib.Probability.CentralLimitTheorem.LatticeEdgeworth.Edgeworth
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.Independence.InfinitePi
import Papers.arxiv_2608_16144.GaussianMoments

/-!
# Intended-Domain Non-Vacuity Witnesses and Source Discrepancy Counterexamples

This module provides concrete intended-domain witnesses and compiling counterexamples to source
discrepancies in Zhen Fu and Jiange Li, *"Central limit theorem in Rényi divergence for lattice
random variables"* (`arXiv:2608.16144`), verified strictly under standard Lean axioms:

1. **Joint intended-domain non-vacuity witness** on the symmetric Rademacher law
   `TauCeti.Probability.rademacherMeasure` and its canonical `Measure.infinitePi` i.i.d. process:
   zero mean, unit variance, maximal span `2` at `-1`, finite `α`-Rényi divergence at `n₀ = 1`
   for every `1 < α`, strict sub-Gaussianity for all `β ≥ 1`, and all infinite-order conditions
   `CondSG`, `CondC`, and `CondUS · 2`.
2. **Errata 1 & 2 (`Renyi_CLT.tex` Section 2.1, lines 608 and 630)**: explicit binary probability
   measures `P, Q` on `ℝ` falsifying the printed subcritical Rényi factor
   `(α / (1 - α)) * ((1 - β) / (1 - α))` at `(α, β) = (3/4, 7/8)` and falsifying `D_α ≤ T_α`
   at `α = 1/2`.
3. **Erratum 3 (`Renyi_CLT.tex` Section 3, `lem:gaussian-moment-a`, lines 910 and 945)**:
   standardized maximal-span-`5` lattice measure `wideSpanMeasure` on `{-5, 0, 5}` falsifying the
   `O(exp (-π² n / h))` rate at `f = 1`, `a = 0`, `h = 5`.
4. **Erratum 4 (`Renyi_CLT.tex` Section 8.1, line 1930)**: skewed standardized Bernoulli law
   `skewedBernoulliMeasure` on `{-1 / √3, √3}` satisfying all finite-order CLT hypotheses at
   `α = 2, β = 2` with `bulkExpansionCoeff skewedBernoulliMeasure 2 1 = 2 / 9 ≠ 0`, together
   with the asymptotic contradiction showing that `log A_{n,α}` cannot share the unlogged `b₂`
   coefficient.

## Main declarations

* `Papers.arxiv_2608_16144.rademacherIIDMeasure`, `rademacherCoord`,
  `rademacher_joint_nonvacuity_witness`.
* `Papers.arxiv_2608_16144.subcriticalSkewMeasure`,
  `erratum_sec2_subcritical_renyi_factor_false`,
  `erratum_sec2_renyi_le_tsallis_subcritical_false`.
* `Papers.arxiv_2608_16144.wideSpanMeasure`, `isMaximalLatticeSpan_wideSpanMeasure`,
  `erratum_sec3_gaussian_moment_bigO_false`.
* `Papers.arxiv_2608_16144.skewedBernoulliMeasure`, `skewedBernoulliIIDMeasure`,
  `skewedBernoulliCoord`, `bulkExpansionCoeff_skewedBernoulliMeasure_two_one_ne_zero`,
  `erratum_sec8_unlogged_coeff_false`.

## Source correspondence

* Sections 1.2, 2.1, 3 (`lem:gaussian-moment-a`), and 8.1 of
  `Renyi_CLT.tex` (`arXiv:2608.16144`).

## Formalization Notes

* Section 2.1 (`Renyi_CLT.tex` line 608 of `arXiv:2608.16144`): counterexample in
  `erratum_sec2_subcritical_renyi_factor_false`.
* Section 2.1 (`Renyi_CLT.tex` line 630 of `arXiv:2608.16144`): counterexample in
  `erratum_sec2_renyi_le_tsallis_subcritical_false`.
* Section 3 (`lem:gaussian-moment-a`, `Renyi_CLT.tex` lines 910 and 945 of `arXiv:2608.16144`):
  counterexample in `erratum_sec3_gaussian_moment_bigO_false`.
* Section 8.1 (`Renyi_CLT.tex` line 1930 of `arXiv:2608.16144`): skewed witness and algebraic
  counterexample in `bulkExpansionCoeff_skewedBernoulliMeasure_two_one_ne_zero` and
  `erratum_sec8_unlogged_coeff_false`.
-/

public section

noncomputable section

open Asymptotics Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2608_16144

/-! ### 0. Shared Infinite-Product and Finite-Support Helpers -/

private lemma iid_infinitePi_props (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (Measure.infinitePi (fun _ : ℕ ↦ μ)) ∧
      iIndepFun (fun (i : ℕ) (ω : ℕ → ℝ) ↦ ω i) (Measure.infinitePi (fun _ : ℕ ↦ μ)) ∧
      (∀ i : ℕ, Measurable (fun ω : ℕ → ℝ ↦ ω i)) ∧
      (∀ i : ℕ, (Measure.infinitePi (fun _ : ℕ ↦ μ)).map (fun ω : ℕ → ℝ ↦ ω i) = μ) := by
  refine ⟨inferInstance, ?_, fun i ↦ measurable_pi_apply i,
    fun i ↦ Measure.infinitePi_map_eval _ i⟩
  simpa using iIndepFun_infinitePi (P := fun _ : ℕ ↦ μ) (X := fun _ (x : ℝ) ↦ x)
    (fun _ ↦ measurable_id)

private lemma normalizedSumLaw_infinitePi_one (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    normalizedSumLaw (Measure.infinitePi (fun _ : ℕ ↦ μ)) (fun i ω ↦ ω i) 1 = μ := by
  have hfn : normalizedSum (fun (i : ℕ) (ω : ℕ → ℝ) ↦ ω i) 1 = fun ω ↦ ω 0 := by
    ext ω
    rw [normalizedSum_def]
    simp
  rw [normalizedSumLaw_def, hfn, Measure.infinitePi_map_eval]

private lemma renyiDiv_lt_top_of_finite_lattice_support {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {a h : ℝ} (hh : 0 < h) (hlat : IsLatticeLaw ν a h) (S : Finset ℤ)
    (hsupp : ∀ k : ℤ, k ∉ S → ν {a + (k : ℝ) * h} = 0) {α : ℝ} (hα : 1 < α) :
    renyiDiv (ENNReal.ofReal α) ν (quantizedGaussianMeasure a h 1) < ⊤ := by
  have hlat1 :
      IsLatticeLaw ν (((1 : ℕ) : ℝ) * a / Real.sqrt ((1 : ℕ) : ℝ)) (latticeSpanN h 1) := by
    simpa using hlat
  rw [renyiDiv_lt_top_iff_summable hh zero_lt_one hlat1 hα]
  refine summable_of_ne_finset_zero (s := S) fun k hk ↦ ?_
  have h0 : ν.real {latticePoint a h 1 k} = 0 := by
    rw [measureReal_def, latticePoint_one, hsupp k hk, ENNReal.toReal_zero]
  rw [h0, Real.zero_rpow (zero_lt_one.trans hα).ne', zero_div]

private lemma rademacherMeasure_eq_ofReal_dirac :
    TauCeti.Probability.rademacherMeasure =
      ENNReal.ofReal (1 / 2) • Measure.dirac (-1 : ℝ) +
        ENNReal.ofReal (1 / 2) • Measure.dirac (1 : ℝ) := by
  rw [TauCeti.Probability.rademacherMeasure_eq]
  have hhalf : ((1 / 2 : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by
    rw [← ENNReal.ofReal_coe_nnreal]
    norm_num
  change ((1 / 2 : ℝ≥0) : ℝ≥0∞) • Measure.dirac (-1 : ℝ) +
      ((1 / 2 : ℝ≥0) : ℝ≥0∞) • Measure.dirac (1 : ℝ) = _
  rw [hhalf]

private lemma bernoulliMeasure_eq_ofReal (x y : ℝ) (p : unitInterval) :
    ProbabilityTheory.bernoulliMeasure x y p =
      ENNReal.ofReal (p : ℝ) • Measure.dirac x +
        ENNReal.ofReal (1 - (p : ℝ)) • Measure.dirac y := by
  rw [ProbabilityTheory.bernoulliMeasure_def]
  have h1 : (unitInterval.toNNReal p : ℝ≥0∞) = ENNReal.ofReal (p : ℝ) := by
    rw [← unitInterval.coe_toNNReal p, ENNReal.ofReal_coe_nnreal]
  have h2 : (unitInterval.toNNReal (unitInterval.symm p) : ℝ≥0∞) =
      ENNReal.ofReal (1 - (p : ℝ)) := by
    rw [← unitInterval.coe_symm_eq p, ← unitInterval.coe_toNNReal, ENNReal.ofReal_coe_nnreal]
  change (unitInterval.toNNReal p : ℝ≥0∞) • Measure.dirac x +
      (unitInterval.toNNReal (unitInterval.symm p) : ℝ≥0∞) • Measure.dirac y = _
  rw [h1, h2]

/-! ### 1. Joint Intended-Domain Non-Vacuity Witness (Symmetric Rademacher Law) -/

/-- Canonical i.i.d. product measure on `ℕ → ℝ` with symmetric Rademacher coordinate laws. -/
def rademacherIIDMeasure : Measure (ℕ → ℝ) :=
  Measure.infinitePi (fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure)

/-- Definitional unfolding of `rademacherIIDMeasure`. -/
theorem rademacherIIDMeasure_def :
    rademacherIIDMeasure =
      Measure.infinitePi (fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure) := by
  rfl

/-- `i`-th coordinate random variable on `ℕ → ℝ`. -/
def rademacherCoord (i : ℕ) (ω : ℕ → ℝ) : ℝ := ω i

/-- Definitional unfolding of `rademacherCoord`. -/
theorem rademacherCoord_def (i : ℕ) (ω : ℕ → ℝ) : rademacherCoord i ω = ω i := by
  rfl

/-- `rademacherIIDMeasure` is a probability measure. -/
theorem isProbabilityMeasure_rademacherIIDMeasure :
    IsProbabilityMeasure rademacherIIDMeasure := by
  rw [rademacherIIDMeasure_def]
  exact (iid_infinitePi_props TauCeti.Probability.rademacherMeasure).1

/-- The coordinate variables `rademacherCoord` are mutually independent under
`rademacherIIDMeasure`. -/
theorem iIndepFun_rademacherCoord : iIndepFun rademacherCoord rademacherIIDMeasure := by
  rw [rademacherIIDMeasure_def,
    show rademacherCoord = fun i ω ↦ ω i from funext fun i ↦ funext (rademacherCoord_def i)]
  exact (iid_infinitePi_props TauCeti.Probability.rademacherMeasure).2.1

/-- Each coordinate `rademacherCoord i` is measurable. -/
theorem measurable_rademacherCoord (i : ℕ) : Measurable (rademacherCoord i) := by
  rw [show rademacherCoord i = fun ω : ℕ → ℝ ↦ ω i from funext (rademacherCoord_def i)]
  exact (iid_infinitePi_props TauCeti.Probability.rademacherMeasure).2.2.1 i

/-- Each coordinate `rademacherCoord i` has marginal law `TauCeti.Probability.rademacherMeasure`. -/
theorem map_rademacherCoord (i : ℕ) :
    rademacherIIDMeasure.map (rademacherCoord i) = TauCeti.Probability.rademacherMeasure := by
  rw [rademacherIIDMeasure_def,
    show rademacherCoord i = fun ω : ℕ → ℝ ↦ ω i from funext (rademacherCoord_def i)]
  exact (iid_infinitePi_props TauCeti.Probability.rademacherMeasure).2.2.2 i

/-- At `n = 1`, `normalizedSumLaw rademacherIIDMeasure rademacherCoord 1` has finite `α`-Rényi
divergence against `quantizedGaussianMeasure (-1) 2 1` for every `1 < α`. -/
theorem renyiDiv_rademacher_one_lt_top {α : ℝ} (hα : 1 < α) :
    renyiDiv (ENNReal.ofReal α) (normalizedSumLaw rademacherIIDMeasure rademacherCoord 1)
      (quantizedGaussianMeasure (-1) 2 1) < ⊤ := by
  have hlaw : normalizedSumLaw rademacherIIDMeasure rademacherCoord 1 =
      TauCeti.Probability.rademacherMeasure := by
    rw [normalizedSumLaw_def, rademacherIIDMeasure_def,
      show rademacherCoord = fun i ω ↦ ω i from funext fun i ↦ funext (rademacherCoord_def i)]
    exact normalizedSumLaw_infinitePi_one TauCeti.Probability.rademacherMeasure
  rw [hlaw]
  refine renyiDiv_lt_top_of_finite_lattice_support (a := -1) (h := 2) zero_lt_two
    isMaximalLatticeSpan_rademacherMeasure.isLatticeLaw {0, 1} (fun k hk ↦ ?_) hα
  rw [TauCeti.Probability.rademacherMeasure_singleton]
  have h0 : k ≠ 0 := fun h ↦ hk (by simp [h])
  have h1 : k ≠ 1 := fun h ↦ hk (by simp [h])
  have hne1 : (-1 : ℝ) + (k : ℝ) * 2 ≠ -1 := by
    intro h; apply h0; exact_mod_cast (by linarith : (k : ℝ) = 0)
  have hne2 : (-1 : ℝ) + (k : ℝ) * 2 ≠ 1 := by
    intro h; apply h1; exact_mod_cast (by linarith : (k : ℝ) = 1)
  simp [hne1, hne2]

/-- Formula `laplaceDefectA rademacherMeasure t = t^2 / 2 - log (cosh t)`. -/
theorem laplaceDefectA_rademacherMeasure_eq (t : ℝ) :
    laplaceDefectA TauCeti.Probability.rademacherMeasure t =
      t ^ 2 / 2 - Real.log (Real.cosh t) := by
  rw [laplaceDefectA_def, TauCeti.Probability.cgf_id_rademacherMeasure]

private lemma hasDerivAt_laplaceDefectA_rademacher (t : ℝ) :
    HasDerivAt (laplaceDefectA TauCeti.Probability.rademacherMeasure)
      (t - Real.sinh t / Real.cosh t) t := by
  have hfn : laplaceDefectA TauCeti.Probability.rademacherMeasure =
      fun s : ℝ ↦ s ^ 2 / 2 - Real.log (Real.cosh s) :=
    funext laplaceDefectA_rademacherMeasure_eq
  rw [hfn]
  have hq : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t := by
    convert (hasDerivAt_pow 2 t).div_const (2 : ℝ) using 1; ring
  have hc : HasDerivAt (fun s : ℝ ↦ Real.log (Real.cosh s)) (Real.sinh t / Real.cosh t) t := by
    simpa [div_eq_mul_inv] using (Real.hasDerivAt_cosh t).log (Real.cosh_pos t).ne'
  exact hq.sub hc

private lemma t_mul_cosh_sub_sinh_pos {t : ℝ} (ht : 0 < t) :
    0 < t * Real.cosh t - Real.sinh t := by
  let ψ : ℝ → ℝ := fun s ↦ s * Real.cosh s - Real.sinh s
  have hderiv : ∀ s ∈ interior (Set.Ici (0 : ℝ)), 0 < deriv ψ s := fun s hs ↦ by
    rw [interior_Ici, mem_Ioi] at hs
    have hd : HasDerivAt ψ (s * Real.sinh s) s := by
      have h1 : HasDerivAt (fun x : ℝ ↦ x * Real.cosh x) (1 * Real.cosh s + s * Real.sinh s) s :=
        (hasDerivAt_id s).mul (Real.hasDerivAt_cosh s)
      convert h1.sub (Real.hasDerivAt_sinh s) using 1
      ring
    rw [hd.deriv]
    exact mul_pos hs (Real.sinh_pos_iff.mpr hs)
  have hmono : StrictMonoOn ψ (Set.Ici 0) :=
    strictMonoOn_of_deriv_pos (convex_Ici 0) (by fun_prop) hderiv
  have h0 : ψ 0 < ψ t := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht.le) ht
  simpa [ψ] using h0

private lemma laplaceDefectA_rademacher_strictMonoOn :
    StrictMonoOn (laplaceDefectA TauCeti.Probability.rademacherMeasure) (Set.Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 0)
    (continuous_laplaceDefectA
      TauCeti.Probability.integrable_exp_mul_id_rademacherMeasure).continuousOn
    fun t ht ↦ ?_
  rw [interior_Ici, mem_Ioi] at ht
  rw [(hasDerivAt_laplaceDefectA_rademacher t).deriv]
  have hnum := t_mul_cosh_sub_sinh_pos ht
  rw [sub_pos, div_lt_iff₀ (Real.cosh_pos t)]
  linarith

private lemma laplaceDefectA_rademacher_neg (t : ℝ) :
    laplaceDefectA TauCeti.Probability.rademacherMeasure (-t) =
      laplaceDefectA TauCeti.Probability.rademacherMeasure t := by
  simp [laplaceDefectA_rademacherMeasure_eq]

/-- Strict sub-Gaussianity of `cosh`: `cosh t < exp (t^2 / 2)` for all `t ≠ 0`. -/
theorem cosh_lt_exp_half_sq {t : ℝ} (ht : t ≠ 0) :
    Real.cosh t < Real.exp (t ^ 2 / 2) := by
  have hposA : 0 < laplaceDefectA TauCeti.Probability.rademacherMeasure t := by
    have habs : 0 < |t| := abs_pos.mpr ht
    have hlt := laplaceDefectA_rademacher_strictMonoOn (Set.mem_Ici.mpr le_rfl)
      (Set.mem_Ici.mpr habs.le) habs
    rw [laplaceDefectA_zero] at hlt
    rcases le_total 0 t with h | h
    · simpa [abs_of_nonneg h] using hlt
    · simpa [abs_of_nonpos h, laplaceDefectA_rademacher_neg] using hlt
  rw [laplaceDefectA_rademacherMeasure_eq, sub_pos] at hposA
  calc Real.cosh t = Real.exp (Real.log (Real.cosh t)) := (Real.exp_log (Real.cosh_pos t)).symm
    _ < Real.exp (t ^ 2 / 2) := Real.exp_lt_exp.mpr hposA

/-- Strict sub-Gaussian MGF bound for `TauCeti.Probability.rademacherMeasure` for all `β ≥ 1` and
`t ≠ 0`. -/
theorem mgf_id_rademacherMeasure_lt_exp_mul {β t : ℝ} (hβ : 1 ≤ β) (ht : t ≠ 0) :
    mgf id TauCeti.Probability.rademacherMeasure t < Real.exp (β * t ^ 2 / 2) := by
  rw [TauCeti.Probability.mgf_id_rademacherMeasure]
  refine (cosh_lt_exp_half_sq ht).trans_le (Real.exp_le_exp.mpr ?_)
  have hsq : 0 ≤ t ^ 2 := sq_nonneg t
  nlinarith

/-- Sub-Gaussian condition `(SG)` holds for `TauCeti.Probability.rademacherMeasure`. -/
theorem condSG_rademacherMeasure : CondSG TauCeti.Probability.rademacherMeasure := by
  refine ⟨TauCeti.Probability.integrable_exp_mul_id_rademacherMeasure, fun t ↦ ?_⟩
  rw [TauCeti.Probability.mgf_id_rademacherMeasure]
  exact Real.cosh_le_exp_half_sq t

/-- Curvature condition `(C)` holds for `TauCeti.Probability.rademacherMeasure`. -/
theorem condC_rademacherMeasure : CondC TauCeti.Probability.rademacherMeasure := by
  rw [condC_iff]
  have hderiv2 : ∀ t : ℝ,
      iteratedDeriv 2 (laplaceDefectA TauCeti.Probability.rademacherMeasure) t =
        1 - (Real.cosh t)⁻¹ ^ 2 := by
    intro t
    have hd1 : deriv (laplaceDefectA TauCeti.Probability.rademacherMeasure) =
        fun s : ℝ ↦ s - Real.sinh s / Real.cosh s :=
      funext fun s ↦ (hasDerivAt_laplaceDefectA_rademacher s).deriv
    have hq : HasDerivAt (fun s : ℝ ↦ s) 1 t := hasDerivAt_id t
    have hdiv : HasDerivAt (fun s : ℝ ↦ Real.sinh s / Real.cosh s)
        ((Real.cosh t * Real.cosh t - Real.sinh t * Real.sinh t) / Real.cosh t ^ 2) t :=
      (Real.hasDerivAt_sinh t).div (Real.hasDerivAt_cosh t) (Real.cosh_pos t).ne'
    have hsub : HasDerivAt (fun s : ℝ ↦ s - Real.sinh s / Real.cosh s)
        (1 - (Real.cosh t * Real.cosh t - Real.sinh t * Real.sinh t) / Real.cosh t ^ 2) t :=
      hq.sub hdiv
    rw [iteratedDeriv_succ, iteratedDeriv_one, hd1, hsub.deriv]
    have hch : Real.cosh t ^ 2 - Real.sinh t ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq t
    rw [show Real.cosh t * Real.cosh t - Real.sinh t * Real.sinh t = 1 by nlinarith]
    ring
  have hcont :
      Continuous (iteratedDeriv 2 (laplaceDefectA TauCeti.Probability.rademacherMeasure)) :=
    continuous_iteratedDeriv_laplaceDefectA
      TauCeti.Probability.integrable_exp_mul_id_rademacherMeasure 2
  have h0 : iteratedDeriv 2 (laplaceDefectA TauCeti.Probability.rademacherMeasure) 0 = 0 := by
    rw [hderiv2]; simp
  intro ε hε
  have h0_lt :
      iteratedDeriv 2 (laplaceDefectA TauCeti.Probability.rademacherMeasure) 0 < ε := by
    rwa [h0]
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp
    (hcont.continuousAt.eventually (gt_mem_nhds h0_lt))
  let δ : ℝ := laplaceDefectA TauCeti.Probability.rademacherMeasure (r / 2)
  have hδ : 0 < δ := by
    have hlt := laplaceDefectA_rademacher_strictMonoOn (Set.mem_Ici.mpr le_rfl)
      (Set.mem_Ici.mpr (half_pos hr).le) (half_pos hr)
    simpa [δ] using hlt
  refine ⟨δ, hδ, fun t ht ↦ ?_⟩
  have hlt_r : |t| < r := by
    have hle_half : |t| ≤ r / 2 := by
      by_contra hnot
      have hgt : r / 2 < |t| := lt_of_not_ge hnot
      have hA_eq : laplaceDefectA TauCeti.Probability.rademacherMeasure |t| =
          laplaceDefectA TauCeti.Probability.rademacherMeasure t := by
        rcases le_total 0 t with h | h
        · rw [abs_of_nonneg h]
        · rw [abs_of_nonpos h, laplaceDefectA_rademacher_neg]
      have hlt_A := laplaceDefectA_rademacher_strictMonoOn
        (Set.mem_Ici.mpr (half_pos hr).le) (Set.mem_Ici.mpr (abs_nonneg t)) hgt
      linarith
    linarith
  exact (hball (by simpa [Real.dist_eq] using hlt_r)).le

/-- Uniform separation condition `(US)` holds for `TauCeti.Probability.rademacherMeasure` with
span `2`. -/
theorem condUS_rademacherMeasure : CondUS TauCeti.Probability.rademacherMeasure 2 := by
  intro η hη
  have hcos_sq_le : ∀ t : ℝ, Real.cosh t ≤ Real.exp |t| := fun t ↦ by
    rw [Real.cosh_eq]
    have h1 : Real.exp t ≤ Real.exp |t| := Real.exp_le_exp.mpr (le_abs_self t)
    have h2 : Real.exp (-t) ≤ Real.exp |t| := Real.exp_le_exp.mpr (neg_le_abs t)
    linarith
  have hA4 : 1 ≤ laplaceDefectA TauCeti.Probability.rademacherMeasure 4 := by
    rw [laplaceDefectA_rademacherMeasure_eq]
    have hc4 : Real.log (Real.cosh 4) ≤ 4 := by
      have hlog := Real.log_le_log (Real.cosh_pos 4) (hcos_sq_le 4)
      simpa [Real.log_exp] using hlog
    linarith
  have hsin_pos : 0 < Real.sin η :=
    Real.sin_pos_of_pos_of_lt_pi hη.1 (hη.2.trans (by linarith [Real.pi_pos]))
  have hsin_le_one : Real.sin η ≤ 1 := Real.sin_le_one η
  have hch4_gt1 : 1 < Real.cosh 4 := by
    simpa only [Real.cosh_zero] using Real.cosh_strictMonoOn (Set.mem_Ici.mpr le_rfl)
      (Set.mem_Ici.mpr (by norm_num : (0 : ℝ) ≤ 4)) (by norm_num : (0 : ℝ) < 4)
  have hfrac_pos : 0 < Real.sin η ^ 2 / Real.cosh 4 ^ 2 := by positivity
  have hfrac_lt_one : Real.sin η ^ 2 / Real.cosh 4 ^ 2 < 1 := by
    rw [div_lt_one (by positivity)]
    have hsq1 : Real.sin η ^ 2 ≤ 1 := pow_le_one₀ hsin_pos.le hsin_le_one
    have hsq4 : 1 < Real.cosh 4 ^ 2 := one_lt_pow₀ hch4_gt1 two_ne_zero
    linarith
  let ρ : ℝ := Real.sqrt (1 - Real.sin η ^ 2 / Real.cosh 4 ^ 2)
  have hρ_mem : ρ ∈ Set.Ioo (0 : ℝ) 1 := by
    refine ⟨Real.sqrt_pos.mpr (sub_pos.mpr hfrac_lt_one), ?_⟩
    rw [Real.sqrt_lt' zero_lt_one, one_pow]
    linarith
  refine ⟨1, zero_lt_one, ρ, hρ_mem, fun t ht u hu1 hu2 ↦ ?_⟩
  have ht_le4 : |t| ≤ 4 := by
    by_contra hnot
    have hgt4 : 4 < |t| := lt_of_not_ge hnot
    have hA_eq : laplaceDefectA TauCeti.Probability.rademacherMeasure |t| =
        laplaceDefectA TauCeti.Probability.rademacherMeasure t := by
      rcases le_total 0 t with h | h
      · rw [abs_of_nonneg h]
      · rw [abs_of_nonpos h, laplaceDefectA_rademacher_neg]
    have hlt := laplaceDefectA_rademacher_strictMonoOn
      (Set.mem_Ici.mpr (by norm_num : (0 : ℝ) ≤ 4)) (Set.mem_Ici.mpr (abs_nonneg t)) hgt4
    linarith
  have hcmgf : complexMGF id TauCeti.Probability.rademacherMeasure ((t : ℂ) + u * Complex.I) =
      Complex.cosh ((t : ℂ) + u * Complex.I) := by
    rw [complexMGF, TauCeti.Probability.integral_rademacherMeasure, Complex.cosh]
    simp only [id_eq, Complex.real_smul, Complex.ofReal_div, Complex.ofReal_one,
      Complex.ofReal_ofNat, Complex.ofReal_neg, mul_neg, mul_one]
    ring
  have hnorm_sq :
      ‖complexMGF id TauCeti.Probability.rademacherMeasure ((t : ℂ) + u * Complex.I)‖ ^ 2 =
        Real.cosh t ^ 2 - Real.sin u ^ 2 := by
    rw [hcmgf, Complex.cosh_add, Complex.cosh_mul_I, Complex.sinh_mul_I,
      ← Complex.ofReal_cosh, ← Complex.ofReal_sinh, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      ← Complex.normSq_eq_norm_sq]
    have hre : (↑(Real.cosh t) * ↑(Real.cos u) +
        ↑(Real.sinh t) * (↑(Real.sin u) * Complex.I)).re = Real.cosh t * Real.cos u := by
      rw [← Complex.ofReal_mul, ← mul_assoc, ← Complex.ofReal_mul, Complex.add_re,
        Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]
      ring
    have him : (↑(Real.cosh t) * ↑(Real.cos u) +
        ↑(Real.sinh t) * (↑(Real.sin u) * Complex.I)).im = Real.sinh t * Real.sin u := by
      rw [← Complex.ofReal_mul, ← mul_assoc, ← Complex.ofReal_mul, Complex.add_im,
        Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]
      ring
    rw [Complex.normSq_apply, hre, him]
    nlinarith [Real.sin_sq_add_cos_sq u, Real.cosh_sq_sub_sinh_sq t]
  have hsin_u : Real.sin η ^ 2 ≤ Real.sin u ^ 2 := by
    have hle := Real.strictMonoOn_sin.monotoneOn
      ⟨by linarith [hη.1, Real.pi_pos], hη.2.le⟩
      ⟨by linarith [abs_nonneg u, Real.pi_pos], hu2⟩ hu1
    have habs : Real.sin η ≤ |Real.sin u| := by
      rcases le_total 0 u with hu | hu
      · rw [abs_of_nonneg hu] at hle
        exact hle.trans (le_abs_self _)
      · rw [abs_of_nonpos hu, Real.sin_neg] at hle
        exact hle.trans (neg_le_abs _)
    rw [← sq_abs (Real.sin u)]
    exact pow_le_pow_left₀ hsin_pos.le habs 2
  have hcosh_t : Real.cosh t ^ 2 ≤ Real.cosh 4 ^ 2 := by
    have hle : Real.cosh |t| ≤ Real.cosh 4 :=
      Real.cosh_strictMonoOn.monotoneOn (Set.mem_Ici.mpr (abs_nonneg t))
        (Set.mem_Ici.mpr (by norm_num : (0 : ℝ) ≤ 4)) ht_le4
    rw [Real.cosh_abs] at hle
    exact pow_le_pow_left₀ (Real.cosh_pos t).le hle 2
  have hdiv_sq :
      (‖complexMGF id TauCeti.Probability.rademacherMeasure ((t : ℂ) + u * Complex.I)‖ /
        mgf id TauCeti.Probability.rademacherMeasure t) ^ 2 ≤ ρ ^ 2 := by
    rw [div_pow, hnorm_sq, TauCeti.Probability.mgf_id_rademacherMeasure, sub_div,
      div_self (pow_ne_zero 2 (Real.cosh_pos t).ne'),
      Real.sq_sqrt (sub_nonneg.mpr hfrac_lt_one.le)]
    refine sub_le_sub_left ?_ 1
    exact div_le_div₀ (sq_nonneg _) hsin_u (pow_pos (Real.cosh_pos t) 2) hcosh_t
  rw [← Real.sqrt_sq (div_nonneg (norm_nonneg _) mgf_nonneg),
    ← Real.sqrt_sq hρ_mem.1.le]
  exact Real.sqrt_le_sqrt hdiv_sq

/-- Joint intended-domain non-vacuity witness showing that
`(rademacherIIDMeasure, rademacherCoord, TauCeti.Probability.rademacherMeasure)` satisfies every
hypothesis of both the finite-order and infinite-order lattice Rényi CLTs simultaneously. -/
theorem rademacher_joint_nonvacuity_witness :
    IsProbabilityMeasure TauCeti.Probability.rademacherMeasure ∧
      IsProbabilityMeasure rademacherIIDMeasure ∧
      iIndepFun rademacherCoord rademacherIIDMeasure ∧
      (∀ i, Measurable (rademacherCoord i)) ∧
      (∀ i, rademacherIIDMeasure.map (rademacherCoord i) =
        TauCeti.Probability.rademacherMeasure) ∧
      (∫ x : ℝ, x ∂TauCeti.Probability.rademacherMeasure = 0) ∧
      (∫ x : ℝ, x ^ 2 ∂TauCeti.Probability.rademacherMeasure = 1) ∧
      IsMaximalLatticeSpan TauCeti.Probability.rademacherMeasure (-1) 2 ∧
      (∀ α : ℝ, 1 < α →
        renyiDiv (ENNReal.ofReal α) (normalizedSumLaw rademacherIIDMeasure rademacherCoord 1)
          (quantizedGaussianMeasure (-1) 2 1) < ⊤) ∧
      (∀ β t : ℝ, 1 ≤ β → t ≠ 0 →
        mgf id TauCeti.Probability.rademacherMeasure t < Real.exp (β * t ^ 2 / 2)) ∧
      CondSG TauCeti.Probability.rademacherMeasure ∧
      CondC TauCeti.Probability.rademacherMeasure ∧
      CondUS TauCeti.Probability.rademacherMeasure 2 :=
  ⟨inferInstance, isProbabilityMeasure_rademacherIIDMeasure, iIndepFun_rademacherCoord,
    measurable_rademacherCoord, map_rademacherCoord,
    TauCeti.Probability.integral_id_rademacherMeasure,
    by simp [TauCeti.Probability.integral_pow_rademacherMeasure 2],
    isMaximalLatticeSpan_rademacherMeasure, fun _ hα ↦ renyiDiv_rademacher_one_lt_top hα,
    fun _ _ hβ ht ↦ mgf_id_rademacherMeasure_lt_exp_mul hβ ht,
    condSG_rademacherMeasure, condC_rademacherMeasure, condUS_rademacherMeasure⟩

/-! ### 2. Errata 1 & 2 Counterexamples (`Renyi_CLT.tex` Section 2.1, lines 608 and 630) -/

/-- Asymmetric binary probability measure on `{-1, 1}` with weights `1 / 4` and `3 / 4`, used as
the reference measure `Q` in the Section 2.1 Rényi/Tsallis counterexamples. -/
def subcriticalSkewMeasure : Measure ℝ :=
  ProbabilityTheory.bernoulliMeasure (-1 : ℝ) 1 ⟨1 / 4, by norm_num⟩

/-- Definitional unfolding of `subcriticalSkewMeasure`. -/
theorem subcriticalSkewMeasure_def :
    subcriticalSkewMeasure =
      ProbabilityTheory.bernoulliMeasure (-1 : ℝ) 1 ⟨1 / 4, by norm_num⟩ := by
  rfl

/-- `subcriticalSkewMeasure` is a probability measure. -/
theorem isProbabilityMeasure_subcriticalSkewMeasure :
    IsProbabilityMeasure subcriticalSkewMeasure := by
  rw [subcriticalSkewMeasure_def]
  infer_instance

/-- `TauCeti.Probability.rademacherMeasure` and `subcriticalSkewMeasure` are distinct. -/
theorem rademacherMeasure_ne_subcriticalSkewMeasure :
    TauCeti.Probability.rademacherMeasure ≠ subcriticalSkewMeasure := by
  intro h
  have h1 := congrArg (fun m : Measure ℝ ↦ m {1}) h
  rw [TauCeti.Probability.rademacherMeasure_singleton, subcriticalSkewMeasure_def,
    bernoulliMeasure_apply_of_notMem_of_mem _ (measurableSet_singleton (1 : ℝ))
      (by norm_num) rfl] at h1
  simp only [or_true, ↓reduceIte] at h1
  have h_nn :
      (1 / 2 : ℝ≥0) = unitInterval.toNNReal (unitInterval.symm ⟨1 / 4, by norm_num⟩) := by
    exact ENNReal.coe_inj.mp (by simpa using h1)
  have h_real := congrArg (fun x : ℝ≥0 ↦ (x : ℝ)) h_nn
  rw [unitInterval.coe_toNNReal, unitInterval.coe_symm_eq] at h_real
  norm_num at h_real

private lemma rademacherMeasure_le_two_smul_subcriticalSkewMeasure :
    TauCeti.Probability.rademacherMeasure ≤ (2 : ℝ≥0∞) • subcriticalSkewMeasure := by
  rw [rademacherMeasure_eq_ofReal_dirac, subcriticalSkewMeasure_def, bernoulliMeasure_eq_ofReal]
  rw [Measure.le_iff]
  intro s _
  simp only [_root_.smul_apply, _root_.add_apply, smul_eq_mul, mul_add]
  have h1 : ENNReal.ofReal (1 / 2) =
      (2 : ℝ≥0∞) * ENNReal.ofReal ((⟨1 / 4, by norm_num⟩ : unitInterval) : ℝ) := by
    rw [← ENNReal.ofReal_ofNat (n := 2), ← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  have h2 : ENNReal.ofReal (1 / 2) ≤
      (2 : ℝ≥0∞) * ENNReal.ofReal (1 - ((⟨1 / 4, by norm_num⟩ : unitInterval) : ℝ)) := by
    rw [← ENNReal.ofReal_ofNat (n := 2), ← ENNReal.ofReal_mul (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (by norm_num)
  refine add_le_add ?_ ?_
  · rw [← mul_assoc, h1]
  · rw [← mul_assoc]; gcongr

private lemma maxDiv_rademacher_subcriticalSkew_lt_top :
    maxDiv TauCeti.Probability.rademacherMeasure subcriticalSkewMeasure < ⊤ := by
  have : IsProbabilityMeasure subcriticalSkewMeasure :=
    isProbabilityMeasure_subcriticalSkewMeasure
  have hle : maxDiv TauCeti.Probability.rademacherMeasure subcriticalSkewMeasure ≤
      ENNReal.ofReal (Real.log 2) := by
    rw [maxDiv_le_ofReal_iff (Real.log_nonneg one_le_two), Real.exp_log zero_lt_two,
      ENNReal.ofReal_ofNat]
    exact rademacherMeasure_le_two_smul_subcriticalSkewMeasure
  exact hle.trans_lt ENNReal.ofReal_lt_top

/-- **Erratum 1 counterexample (`Renyi_CLT.tex` Section 2.1, line 608)**: for `α = 3 / 4`,
`β = 7 / 8` (`0 < α < β < 1`), and distinct probability measures `P, Q` on `ℝ`,
`0 < D_β(P || Q) < ⊤` yet `((α / (1 - α)) * ((1 - β) / (1 - α))) * D_β(P || Q) ≤ D_α(P || Q)`
fails. -/
theorem erratum_sec2_subcritical_renyi_factor_false :
    let P := TauCeti.Probability.rademacherMeasure
    let Q := subcriticalSkewMeasure
    let α : ℝ := 3 / 4
    let β : ℝ := 7 / 8
    IsProbabilityMeasure P ∧ IsProbabilityMeasure Q ∧ P ≠ Q ∧
      0 < α ∧ α < β ∧ β < 1 ∧
      0 < renyiDiv (ENNReal.ofReal β) P Q ∧
      renyiDiv (ENNReal.ofReal β) P Q < ⊤ ∧
      ¬ (ENNReal.ofReal ((α / (1 - α)) * ((1 - β) / (1 - α))) *
          renyiDiv (ENNReal.ofReal β) P Q ≤ renyiDiv (ENNReal.ofReal α) P Q) := by
  have : IsProbabilityMeasure subcriticalSkewMeasure :=
    isProbabilityMeasure_subcriticalSkewMeasure
  have hβ_pos : 0 < renyiDiv (ENNReal.ofReal (7 / 8))
      TauCeti.Probability.rademacherMeasure subcriticalSkewMeasure := by
    refine pos_iff_ne_zero.mpr (mt (renyiDiv_eq_zero_iff ?_).mp
      rademacherMeasure_ne_subcriticalSkewMeasure)
    exact (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
  have hβ_top : renyiDiv (ENNReal.ofReal (7 / 8))
      TauCeti.Probability.rademacherMeasure subcriticalSkewMeasure < ⊤ :=
    (renyiDiv_le_renyiDiv (le_top : ENNReal.ofReal (7 / 8) ≤ ⊤)).trans_lt
      (by simpa [renyiDiv_top] using maxDiv_rademacher_subcriticalSkew_lt_top)
  refine ⟨inferInstance, this, rademacherMeasure_ne_subcriticalSkewMeasure, by norm_num,
    by norm_num, by norm_num, hβ_pos, hβ_top, ?_⟩
  intro hbad
  have hmono : renyiDiv (ENNReal.ofReal (3 / 4)) TauCeti.Probability.rademacherMeasure
      subcriticalSkewMeasure ≤
      renyiDiv (ENNReal.ofReal (7 / 8)) TauCeti.Probability.rademacherMeasure
        subcriticalSkewMeasure :=
    renyiDiv_le_renyiDiv (ENNReal.ofReal_le_ofReal (by norm_num))
  have hfac : ((3 / 4 : ℝ) / (1 - 3 / 4)) * ((1 - 7 / 8) / (1 - 3 / 4)) = 3 / 2 := by norm_num
  rw [hfac] at hbad
  have hstrict : renyiDiv (ENNReal.ofReal (7 / 8)) TauCeti.Probability.rademacherMeasure
        subcriticalSkewMeasure <
      ENNReal.ofReal (3 / 2) * renyiDiv (ENNReal.ofReal (7 / 8))
        TauCeti.Probability.rademacherMeasure subcriticalSkewMeasure := by
    have h1lt : (1 : ℝ≥0∞) < ENNReal.ofReal (3 / 2) := by
      rw [← ENNReal.ofReal_one]
      exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)
    simpa using ENNReal.mul_lt_mul_left hβ_pos.ne' hβ_top.ne h1lt
  exact hstrict.not_ge (hbad.trans hmono)

/-- General strict subcritical inequality `T_α(P || Q) < D_α(P || Q)` whenever `0 < α < 1`,
`P ≠ Q`, and `D_α(P || Q) < ⊤`. -/
theorem tsallisRelEntropy_lt_renyiDiv_of_subcritical {X : Type*} [MeasurableSpace X]
    (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hPQ : P ≠ Q) {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hfin : renyiDiv (ENNReal.ofReal α) P Q < ⊤) :
    tsallisRelEntropy (ENNReal.ofReal α) P Q < renyiDiv (ENNReal.ofReal α) P Q := by
  have hα_ne0 : ENNReal.ofReal α ≠ 0 := (ENNReal.ofReal_pos.mpr hα₀).ne'
  have hα_ne1 : ENNReal.ofReal α ≠ 1 := fun h ↦
    hα₁.ne (by simpa [hα₀.le] using congrArg ENNReal.toReal h)
  have hD_pos : 0 < renyiDiv (ENNReal.ofReal α) P Q :=
    pos_iff_ne_zero.mpr (mt (renyiDiv_eq_zero_iff hα_ne0).mp hPQ)
  let x : ℝ := (renyiDiv (ENNReal.ofReal α) P Q).toReal
  have hx_pos : 0 < x := ENNReal.toReal_pos hD_pos.ne' hfin.ne
  have h1α : 0 < 1 - α := sub_pos.mpr hα₁
  have hT_eq : tsallisRelEntropy (ENNReal.ofReal α) P Q =
      ENNReal.ofReal ((1 - α)⁻¹ * (1 - Real.exp (-(1 - α) * x))) := by
    rw [tsallisRelEntropy_of_ne P Q hα_ne0 hα_ne1 ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hα₀.le]
    nth_rw 1 [← ENNReal.ofReal_toReal hfin.ne]
    rw [EReal.coe_ennreal_ofReal, max_eq_left ENNReal.toReal_nonneg]
    have hmul_eq : ((α - 1 : ℝ) : EReal) * (x : EReal) = ((-(1 - α) * x : ℝ) : EReal) := by
      rw [← EReal.coe_mul]; congr 1; ring
    have hinv : ((α - 1)⁻¹ : ℝ) = -((1 - α)⁻¹ : ℝ) := by rw [← inv_neg, neg_sub]
    rw [hmul_eq, EReal.exp_coe, EReal.coe_ennreal_ofReal, max_eq_left (Real.exp_pos _).le,
      ← EReal.coe_one, ← EReal.coe_sub, hinv, EReal.coe_neg, neg_mul, ← mul_neg,
      ← EReal.coe_neg, ← EReal.coe_mul, EReal.real_coe_toENNReal]
    congr 1; ring
  have hstrict_real : (1 - α)⁻¹ * (1 - Real.exp (-(1 - α) * x)) < x := by
    have hexp_lt : -(1 - α) * x + 1 < Real.exp (-(1 - α) * x) :=
      Real.add_one_lt_exp (mul_ne_zero (neg_ne_zero.mpr h1α.ne') hx_pos.ne')
    calc (1 - α)⁻¹ * (1 - Real.exp (-(1 - α) * x))
        < (1 - α)⁻¹ * ((1 - α) * x) :=
          mul_lt_mul_of_pos_left (by linarith) (inv_pos.mpr h1α)
      _ = x := by field_simp [h1α.ne']
  rw [hT_eq, show renyiDiv (ENNReal.ofReal α) P Q = ENNReal.ofReal x from
    (ENNReal.ofReal_toReal hfin.ne).symm]
  exact (ENNReal.ofReal_lt_ofReal_iff hx_pos).mpr hstrict_real

/-- **Erratum 2 counterexample (`Renyi_CLT.tex` Section 2.1, line 630)**: at `α = 1 / 2`, the
relative Tsallis entropy is strictly smaller than the Rényi divergence on `P, Q`, falsifying
`D_α(P || Q) ≤ T_α(P || Q)`. -/
theorem erratum_sec2_renyi_le_tsallis_subcritical_false :
    let P := TauCeti.Probability.rademacherMeasure
    let Q := subcriticalSkewMeasure
    let α : ℝ≥0∞ := ENNReal.ofReal (1 / 2)
    IsProbabilityMeasure P ∧ IsProbabilityMeasure Q ∧ P ≠ Q ∧
      0 < α ∧ α < 1 ∧
      tsallisRelEntropy α P Q < renyiDiv α P Q ∧
      ¬ (renyiDiv α P Q ≤ tsallisRelEntropy α P Q) := by
  have : IsProbabilityMeasure subcriticalSkewMeasure :=
    isProbabilityMeasure_subcriticalSkewMeasure
  have hfin : renyiDiv (ENNReal.ofReal (1 / 2)) TauCeti.Probability.rademacherMeasure
      subcriticalSkewMeasure < ⊤ :=
    (renyiDiv_le_renyiDiv (le_top : ENNReal.ofReal (1 / 2) ≤ ⊤)).trans_lt
      (by simpa [renyiDiv_top] using maxDiv_rademacher_subcriticalSkew_lt_top)
  have hlt := tsallisRelEntropy_lt_renyiDiv_of_subcritical
    TauCeti.Probability.rademacherMeasure subcriticalSkewMeasure
    rademacherMeasure_ne_subcriticalSkewMeasure (α := 1 / 2) (by norm_num) (by norm_num) hfin
  refine ⟨inferInstance, this, rademacherMeasure_ne_subcriticalSkewMeasure,
    ENNReal.ofReal_pos.mpr (by norm_num), ENNReal.ofReal_lt_one.mpr (by norm_num), hlt, hlt.not_ge⟩

/-! ### 3. Erratum 3 Counterexample (`Renyi_CLT.tex` Section 3, `lem:gaussian-moment-a`) -/

/-- Standardized lattice probability measure supported on `{-5, 0, 5}` with weights
`1 / 50`, `24 / 25`, `1 / 50`, having zero mean, unit variance, and maximal span `5`. -/
def wideSpanMeasure : Measure ℝ :=
  ENNReal.ofReal (1 / 50) • Measure.dirac (-5 : ℝ) +
    ENNReal.ofReal (24 / 25) • Measure.dirac (0 : ℝ) +
    ENNReal.ofReal (1 / 50) • Measure.dirac (5 : ℝ)

/-- Definitional unfolding of `wideSpanMeasure`. -/
theorem wideSpanMeasure_def :
    wideSpanMeasure =
      ENNReal.ofReal (1 / 50) • Measure.dirac (-5 : ℝ) +
        ENNReal.ofReal (24 / 25) • Measure.dirac (0 : ℝ) +
        ENNReal.ofReal (1 / 50) • Measure.dirac (5 : ℝ) := by
  rfl

/-- `wideSpanMeasure` is a probability measure. -/
theorem isProbabilityMeasure_wideSpanMeasure : IsProbabilityMeasure wideSpanMeasure := by
  refine ⟨?_⟩
  rw [wideSpanMeasure_def]
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.mem_univ, Set.indicator_of_mem, Pi.one_apply,
    mul_one]
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
    ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

/-- Expectation formula against `wideSpanMeasure`. -/
theorem integral_wideSpanMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (f : ℝ → E) :
    ∫ x : ℝ, f x ∂wideSpanMeasure =
      (1 / 50 : ℝ) • f (-5) + (24 / 25 : ℝ) • f 0 + (1 / 50 : ℝ) • f 5 := by
  have hint_m5 : Integrable f (ENNReal.ofReal (1 / 50) • Measure.dirac (-5 : ℝ)) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  have hint_0 : Integrable f (ENNReal.ofReal (24 / 25) • Measure.dirac (0 : ℝ)) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  have hint_5 : Integrable f (ENNReal.ofReal (1 / 50) • Measure.dirac (5 : ℝ)) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  rw [wideSpanMeasure_def, integral_add_measure (hint_m5.add_measure hint_0) hint_5,
    integral_add_measure hint_m5 hint_0]
  simp only [integral_smul_measure, integral_dirac]
  rw [ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (by norm_num)]

/-- `wideSpanMeasure` has zero mean. -/
theorem integral_id_wideSpanMeasure : ∫ x : ℝ, x ∂wideSpanMeasure = 0 := by
  rw [integral_wideSpanMeasure]
  norm_num

/-- `wideSpanMeasure` has unit second moment (and variance `1`). -/
theorem integral_sq_wideSpanMeasure : ∫ x : ℝ, x ^ 2 ∂wideSpanMeasure = 1 := by
  rw [integral_wideSpanMeasure]
  norm_num

/-- `wideSpanMeasure` is a lattice law with shift `0` and maximal span `5`. -/
theorem isMaximalLatticeSpan_wideSpanMeasure : IsMaximalLatticeSpan wideSpanMeasure 0 5 := by
  have hlat : IsLatticeLaw wideSpanMeasure 0 5 := by
    rw [ProbabilityTheory.isLatticeLaw_iff]
    refine ⟨by norm_num, ?_⟩
    rw [wideSpanMeasure_def]
    have hm5 : ∃ k : ℤ, (k : ℝ) * 5 = -5 := ⟨-1, by norm_num⟩
    simp [hm5]
  refine isMaximalLatticeSpan_of_support_consecutive hlat (k₀ := 0) ?_ ?_
  · rw [wideSpanMeasure_def]
    simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, zero_add, Int.cast_zero, zero_mul]
    rw [Measure.dirac_apply' _ (measurableSet_singleton _),
      Measure.dirac_apply' _ (measurableSet_singleton _),
      Measure.dirac_apply' _ (measurableSet_singleton _)]
    norm_num
  · rw [wideSpanMeasure_def]
    simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, zero_add, Int.cast_zero, one_mul]
    rw [Measure.dirac_apply' _ (measurableSet_singleton _),
      Measure.dirac_apply' _ (measurableSet_singleton _),
      Measure.dirac_apply' _ (measurableSet_singleton _)]
    norm_num

private lemma isBigO_exp_neg_half_sq :
    (fun t : ℝ ↦ ((Real.exp (-(t ^ 2 / 2)) : ℝ) : ℂ)) =O[cocompact ℝ] (|·| ^ (-2 : ℝ)) := by
  refine IsBigO.of_bound 2 ?_
  filter_upwards [(isCompact_closedBall (0 : ℝ) 1).compl_mem_cocompact] with t ht
  have ht1 : 1 < |t| := by simpa [Metric.mem_closedBall, Real.dist_eq] using ht
  have ht0 : 0 < |t| := zero_lt_one.trans ht1
  have ht_ne : t ≠ 0 := abs_pos.mp ht0
  have hexp_ge : t ^ 2 / 2 ≤ Real.exp (t ^ 2 / 2) := by linarith [Real.add_one_le_exp (t ^ 2 / 2)]
  have hle : Real.exp (-(t ^ 2 / 2)) ≤ 2 * |t| ^ (-2 : ℝ) := by
    rw [Real.exp_neg, Real.rpow_neg ht0.le, show |t| ^ (2 : ℝ) = t ^ 2 by norm_cast; exact sq_abs t]
    have hinv := inv_anti₀ (by positivity : 0 < t ^ 2 / 2) hexp_ge
    linarith [show (t ^ 2 / 2)⁻¹ = 2 * (t ^ 2)⁻¹ by field_simp]
  rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
    Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg t) _)]
  exact hle

private lemma quantizedGaussianMassSum_zero_five_ge {n : ℕ} (hn : 1 ≤ n) :
    1 + Real.exp (-2 * Real.pi ^ 2 * (n : ℝ) / 25) ≤ quantizedGaussianMassSum 0 5 n := by
  let f : ℝ → ℂ := fun x ↦ (stdGaussianPDF x : ℂ)
  have hc : Continuous f := by
    rw [show f = fun x : ℝ ↦
        (((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2 / 2)) : ℝ) : ℂ) from
      funext fun x ↦ by dsimp [f]; rw [stdGaussianPDF_eq]]
    fun_prop
  have hf : f =O[cocompact ℝ] (|·| ^ (-2 : ℝ)) := by
    have hrew : f = fun x : ℝ ↦
        (((Real.sqrt (2 * Real.pi))⁻¹ : ℝ) : ℂ) * ((Real.exp (-(x ^ 2 / 2)) : ℝ) : ℂ) := by
      ext x; dsimp [f]; rw [stdGaussianPDF_eq, Complex.ofReal_mul]
    rw [hrew]
    exact isBigO_exp_neg_half_sq.const_mul_left _
  have hhat_eq : ∀ t : ℝ, ∫ x : ℝ, f x * Complex.exp (Complex.I * t * x) =
      ((Real.exp (-(t ^ 2 / 2)) : ℝ) : ℂ) := fun t ↦ by
    simpa [f] using stdGaussianPDF_rpow_fourierIntegral (ℓ := 1) le_rfl t
  have hfHat : (fun t : ℝ ↦ ∫ x : ℝ, f x * Complex.exp (Complex.I * t * x)) =O[cocompact ℝ]
      (|·| ^ (-2 : ℝ)) := by
    simpa [hhat_eq] using isBigO_exp_neg_half_sq
  have hδ : 0 < latticeSpanN 5 n := latticeSpanN_pos (by norm_num) hn
  have hps := poisson_summation_lattice hc hf hfHat 0 hδ
  have hlhs : (latticeSpanN 5 n : ℂ) * ∑' k : ℤ, f (0 + (k : ℝ) * latticeSpanN 5 n) =
      ((quantizedGaussianMassSum 0 5 n : ℝ) : ℂ) := by
    rw [← Complex.ofReal_tsum, ← Complex.ofReal_mul, ← tsum_mul_left]
    congr 1
    refine tsum_congr fun k ↦ ?_
    rw [quantizedGaussianWeight_def, latticePoint_eq_add, mul_zero, zero_div]
  have hrhs_term : ∀ k : ℤ,
      (∫ x : ℝ, f x * Complex.exp (Complex.I * ((2 * Real.pi * k / latticeSpanN 5 n : ℝ) : ℂ) * x))
        * Complex.exp (-Complex.I * ((2 * Real.pi * k * 0 / latticeSpanN 5 n : ℝ) : ℂ)) =
      ((Real.exp (-2 * Real.pi ^ 2 * (k : ℝ) ^ 2 * (n : ℝ) / 25) : ℝ) : ℂ) := by
    intro k
    rw [hhat_eq]
    simp only [mul_zero, zero_div, Complex.ofReal_zero, Complex.exp_zero, mul_one]
    congr 2
    rw [latticeSpanN_def, div_div_eq_mul_div, div_pow, mul_pow, mul_pow, mul_pow,
      Real.sq_sqrt (Nat.cast_nonneg n)]
    ring
  have hsum_real :
      Summable fun k : ℤ ↦ Real.exp (-2 * Real.pi ^ 2 * (k : ℝ) ^ 2 * (n : ℝ) / 25) := by
    have hs := summable_fourierIntegral_lattice_of_isBigO hfHat 0 hδ
    rw [show (fun k : ℤ ↦
        (∫ x : ℝ, f x * Complex.exp
            (Complex.I * ((2 * Real.pi * k / latticeSpanN 5 n : ℝ) : ℂ) * x))
          * Complex.exp (-Complex.I * ((2 * Real.pi * k * 0 / latticeSpanN 5 n : ℝ) : ℂ))) =
        fun k : ℤ ↦ ((Real.exp (-2 * Real.pi ^ 2 * (k : ℝ) ^ 2 * (n : ℝ) / 25) : ℝ) : ℂ) from
      funext hrhs_term] at hs
    exact Complex.summable_ofReal.mp hs
  have hQ_eq : quantizedGaussianMassSum 0 5 n =
      ∑' k : ℤ, Real.exp (-2 * Real.pi ^ 2 * (k : ℝ) ^ 2 * (n : ℝ) / 25) := by
    apply Complex.ofReal_inj.mp
    rw [← hlhs, hps]
    simp_rw [hrhs_term]
    exact (Complex.ofReal_tsum _).symm
  rw [hQ_eq]
  have hpair := hsum_real.sum_le_tsum ({0, 1} : Finset ℤ) (fun k _ ↦ (Real.exp_pos _).le)
  simpa using hpair

/-- **Erratum 3 counterexample (`Renyi_CLT.tex` Section 3, `lem:gaussian-moment-a`, lines 910 and
945)**: `wideSpanMeasure` is a standardized lattice probability law with shift `0` and maximal
span `5`, yet even for `f = 1` the quantized Gaussian error is not `O(exp (-π² n / 5))`. -/
theorem erratum_sec3_gaussian_moment_bigO_false :
    IsProbabilityMeasure wideSpanMeasure ∧
      (∫ x : ℝ, x ∂wideSpanMeasure = 0) ∧
      (∫ x : ℝ, x ^ 2 ∂wideSpanMeasure = 1) ∧
      IsMaximalLatticeSpan wideSpanMeasure 0 5 ∧
      ¬ Asymptotics.IsBigO atTop
          (fun n : ℕ ↦
            ∑' k : ℤ, (1 : Polynomial ℝ).eval (latticePoint 0 5 n k) *
                quantizedGaussianWeight 0 5 n k -
              ∫ x : ℝ, (1 : Polynomial ℝ).eval x * stdGaussianPDF x)
          (fun n : ℕ ↦ Real.exp (-Real.pi ^ 2 * (n : ℝ) / 5)) := by
  refine ⟨isProbabilityMeasure_wideSpanMeasure, integral_id_wideSpanMeasure,
    integral_sq_wideSpanMeasure, isMaximalLatticeSpan_wideSpanMeasure, fun hbigO ↦ ?_⟩
  obtain ⟨C, hC⟩ := hbigO.bound
  have h1_int : ∫ x : ℝ, stdGaussianPDF x = 1 := by
    simpa using integral_stdGaussianPDF_pow (ℓ := 1) le_rfl
  have hrew : ∀ n : ℕ,
      (∑' k : ℤ, (1 : Polynomial ℝ).eval (latticePoint 0 5 n k) *
          quantizedGaussianWeight 0 5 n k -
        ∫ x : ℝ, (1 : Polynomial ℝ).eval x * stdGaussianPDF x) =
      quantizedGaussianMassSum 0 5 n - 1 := fun n ↦ by
    simp only [Polynomial.eval_one, one_mul, quantizedGaussianMassSum_def, h1_int]
  simp_rw [hrew] at hC
  have hgrowth : Tendsto (fun n : ℕ ↦ Real.exp ((3 * Real.pi ^ 2 / 25) * (n : ℝ))) atTop atTop :=
    Real.tendsto_exp_atTop.comp
      ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop (by positivity))
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hC.and (hgrowth.eventually_gt_atTop C))
  let n : ℕ := max N 1
  obtain ⟨hbd_n, hgt_n⟩ := hN n (le_max_left N 1)
  have hQ_sub :
      Real.exp (-2 * Real.pi ^ 2 * (n : ℝ) / 25) ≤ quantizedGaussianMassSum 0 5 n - 1 := by
    linarith [quantizedGaussianMassSum_zero_five_ge (le_max_right N 1)]
  have hnorm_lhs : Real.exp (-2 * Real.pi ^ 2 * (n : ℝ) / 25) ≤
      ‖quantizedGaussianMassSum 0 5 n - 1‖ := by
    rw [Real.norm_of_nonneg (le_trans (Real.exp_pos _).le hQ_sub)]; exact hQ_sub
  rw [Real.norm_of_nonneg (Real.exp_pos _).le] at hbd_n
  have hmul := mul_le_mul_of_nonneg_right (hnorm_lhs.trans hbd_n)
    (Real.exp_pos (Real.pi ^ 2 * (n : ℝ) / 5)).le
  have h1 : Real.exp (-2 * Real.pi ^ 2 * (n : ℝ) / 25) * Real.exp (Real.pi ^ 2 * (n : ℝ) / 5) =
      Real.exp ((3 * Real.pi ^ 2 / 25) * (n : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
  have h2 : C * Real.exp (-Real.pi ^ 2 * (n : ℝ) / 5) * Real.exp (Real.pi ^ 2 * (n : ℝ) / 5) =
      C := by
    rw [mul_assoc, ← Real.exp_add, show -Real.pi ^ 2 * (n : ℝ) / 5 +
      Real.pi ^ 2 * (n : ℝ) / 5 = 0 by ring, Real.exp_zero, mul_one]
  linarith

/-! ### 4. Skewed Standardized Lattice Witness Setup for Erratum 4 -/

/-- Skewed standardized Bernoulli law assigning mass `3 / 4` to `-1 / √3` and `1 / 4` to `√3`. -/
def skewedBernoulliMeasure : Measure ℝ :=
  ProbabilityTheory.bernoulliMeasure (-1 / Real.sqrt 3) (Real.sqrt 3) ⟨3 / 4, by norm_num⟩

/-- Definitional unfolding of `skewedBernoulliMeasure`. -/
theorem skewedBernoulliMeasure_def :
    skewedBernoulliMeasure =
      ProbabilityTheory.bernoulliMeasure (-1 / Real.sqrt 3) (Real.sqrt 3) ⟨3 / 4, by norm_num⟩ := by
  rfl

/-- Explicit weighted Dirac sum form of `skewedBernoulliMeasure`. -/
theorem skewedBernoulliMeasure_eq_dirac :
    skewedBernoulliMeasure =
      ENNReal.ofReal (3 / 4) • Measure.dirac (-1 / Real.sqrt 3) +
        ENNReal.ofReal (1 / 4) • Measure.dirac (Real.sqrt 3) := by
  rw [skewedBernoulliMeasure_def, bernoulliMeasure_eq_ofReal]
  norm_num

/-- `skewedBernoulliMeasure` is a probability measure. -/
theorem isProbabilityMeasure_skewedBernoulliMeasure :
    IsProbabilityMeasure skewedBernoulliMeasure := by
  rw [skewedBernoulliMeasure_def]
  infer_instance

/-- Canonical i.i.d. product measure on `ℕ → ℝ` with coordinate law `skewedBernoulliMeasure`. -/
def skewedBernoulliIIDMeasure : Measure (ℕ → ℝ) :=
  Measure.infinitePi (fun _ : ℕ ↦ skewedBernoulliMeasure)

/-- Definitional unfolding of `skewedBernoulliIIDMeasure`. -/
theorem skewedBernoulliIIDMeasure_def :
    skewedBernoulliIIDMeasure = Measure.infinitePi (fun _ : ℕ ↦ skewedBernoulliMeasure) := by
  rfl

/-- `i`-th coordinate random variable on `ℕ → ℝ` for the skewed Bernoulli i.i.d. process. -/
def skewedBernoulliCoord (i : ℕ) (ω : ℕ → ℝ) : ℝ := ω i

/-- Definitional unfolding of `skewedBernoulliCoord`. -/
theorem skewedBernoulliCoord_def (i : ℕ) (ω : ℕ → ℝ) : skewedBernoulliCoord i ω = ω i := by
  rfl

/-- `skewedBernoulliIIDMeasure` is a probability measure. -/
theorem isProbabilityMeasure_skewedBernoulliIIDMeasure :
    IsProbabilityMeasure skewedBernoulliIIDMeasure := by
  have : IsProbabilityMeasure skewedBernoulliMeasure :=
    isProbabilityMeasure_skewedBernoulliMeasure
  rw [skewedBernoulliIIDMeasure_def]
  exact (iid_infinitePi_props skewedBernoulliMeasure).1

/-- Coordinate variables `skewedBernoulliCoord` are independent under
`skewedBernoulliIIDMeasure`. -/
theorem iIndepFun_skewedBernoulliCoord :
    iIndepFun skewedBernoulliCoord skewedBernoulliIIDMeasure := by
  have : IsProbabilityMeasure skewedBernoulliMeasure :=
    isProbabilityMeasure_skewedBernoulliMeasure
  have hfn : skewedBernoulliCoord = fun i ω ↦ ω i :=
    funext fun i ↦ funext (skewedBernoulliCoord_def i)
  rw [skewedBernoulliIIDMeasure_def, hfn]
  exact (iid_infinitePi_props skewedBernoulliMeasure).2.1

/-- Each coordinate `skewedBernoulliCoord i` is measurable. -/
theorem measurable_skewedBernoulliCoord (i : ℕ) : Measurable (skewedBernoulliCoord i) := by
  have : IsProbabilityMeasure skewedBernoulliMeasure :=
    isProbabilityMeasure_skewedBernoulliMeasure
  have hfn : skewedBernoulliCoord i = fun ω : ℕ → ℝ ↦ ω i :=
    funext (skewedBernoulliCoord_def i)
  rw [hfn]
  exact (iid_infinitePi_props skewedBernoulliMeasure).2.2.1 i

/-- Each coordinate `skewedBernoulliCoord i` has marginal law `skewedBernoulliMeasure`. -/
theorem map_skewedBernoulliCoord (i : ℕ) :
    skewedBernoulliIIDMeasure.map (skewedBernoulliCoord i) = skewedBernoulliMeasure := by
  have : IsProbabilityMeasure skewedBernoulliMeasure :=
    isProbabilityMeasure_skewedBernoulliMeasure
  have hfn : skewedBernoulliCoord i = fun ω : ℕ → ℝ ↦ ω i :=
    funext (skewedBernoulliCoord_def i)
  rw [skewedBernoulliIIDMeasure_def, hfn]
  exact (iid_infinitePi_props skewedBernoulliMeasure).2.2.2 i

/-- Expectation formula against `skewedBernoulliMeasure`. -/
theorem integral_skewedBernoulliMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (f : ℝ → E) :
    ∫ x : ℝ, f x ∂skewedBernoulliMeasure =
      (3 / 4 : ℝ) • f (-1 / Real.sqrt 3) + (1 / 4 : ℝ) • f (Real.sqrt 3) := by
  rw [skewedBernoulliMeasure_def, integral_bernoulliMeasure]
  norm_num

/-- `skewedBernoulliMeasure` has zero mean. -/
theorem integral_id_skewedBernoulliMeasure : ∫ x : ℝ, x ∂skewedBernoulliMeasure = 0 := by
  rw [integral_skewedBernoulliMeasure]
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hpos : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  simp only [smul_eq_mul]
  field_simp [hpos]
  linarith [hsq]

/-- `skewedBernoulliMeasure` has unit variance / second moment. -/
theorem integral_sq_skewedBernoulliMeasure : ∫ x : ℝ, x ^ 2 ∂skewedBernoulliMeasure = 1 := by
  rw [integral_skewedBernoulliMeasure]
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hpos : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  simp only [smul_eq_mul]
  field_simp [hpos]
  nlinarith [hsq]

/-- Third raw moment (and third cumulant) of `skewedBernoulliMeasure` equals `2 / √3`. -/
theorem integral_cube_skewedBernoulliMeasure :
    ∫ x : ℝ, x ^ 3 ∂skewedBernoulliMeasure = 2 / Real.sqrt 3 := by
  rw [integral_skewedBernoulliMeasure]
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hpos : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hcube1 : (-1 / Real.sqrt 3) ^ 3 = -1 / (3 * Real.sqrt 3) := by
    calc (-1 / Real.sqrt 3) ^ 3 = -1 / (Real.sqrt 3 ^ 2 * Real.sqrt 3) := by ring
      _ = -1 / (3 * Real.sqrt 3) := by rw [hsq]
  have hcube2 : Real.sqrt 3 ^ 3 = 3 * Real.sqrt 3 := by
    calc Real.sqrt 3 ^ 3 = Real.sqrt 3 ^ 2 * Real.sqrt 3 := by ring
      _ = 3 * Real.sqrt 3 := by rw [hsq]
  simp only [smul_eq_mul, hcube1, hcube2]
  calc (3 / 4 : ℝ) * (-1 / (3 * Real.sqrt 3)) + (1 / 4 : ℝ) * (3 * Real.sqrt 3)
      = (-1 + 3 * Real.sqrt 3 ^ 2) / (4 * Real.sqrt 3) := by field_simp [hpos]
    _ = 2 / Real.sqrt 3 := by rw [hsq]; field_simp [hpos]; norm_num

/-- Third moment cumulant of `skewedBernoulliMeasure` equals `2 / √3`. -/
theorem measureMomentCumulant_three_skewedBernoulliMeasure :
    measureMomentCumulant skewedBernoulliMeasure 3 = 2 / Real.sqrt 3 := by
  rw [measureMomentCumulant_three]
  simp only [moment_def, Pi.pow_apply, id_eq, pow_one]
  rw [integral_id_skewedBernoulliMeasure, integral_sq_skewedBernoulliMeasure,
    integral_cube_skewedBernoulliMeasure]
  ring

/-- `skewedBernoulliMeasure` is a maximal-span lattice law with shift `-1 / √3` and span
`4 / √3`. -/
theorem isMaximalLatticeSpan_skewedBernoulliMeasure :
    IsMaximalLatticeSpan skewedBernoulliMeasure (-1 / Real.sqrt 3) (4 / Real.sqrt 3) := by
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hpos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hp1 : Real.sqrt 3 = (-1 / Real.sqrt 3) + (1 : ℤ) * (4 / Real.sqrt 3) := by
    rw [Int.cast_one, one_mul]; field_simp [hpos.ne']; linarith [hsq]
  have hlat : IsLatticeLaw skewedBernoulliMeasure (-1 / Real.sqrt 3) (4 / Real.sqrt 3) := by
    rw [ProbabilityTheory.isLatticeLaw_iff]
    refine ⟨by positivity, ?_⟩
    rw [skewedBernoulliMeasure_eq_dirac]
    have h0 : (-1 / Real.sqrt 3) ∈
        Set.range fun k : ℤ ↦ (-1 / Real.sqrt 3) + (k : ℝ) * (4 / Real.sqrt 3) := ⟨0, by norm_num⟩
    have h1 : Real.sqrt 3 ∈
        Set.range fun k : ℤ ↦ (-1 / Real.sqrt 3) + (k : ℝ) * (4 / Real.sqrt 3) := ⟨1, hp1.symm⟩
    simp [h0, h1]
  have hne_pts : (-1 / Real.sqrt 3) ≠ Real.sqrt 3 := by
    have hneg : -1 / Real.sqrt 3 < 0 := div_neg_of_neg_of_pos (by norm_num) hpos
    linarith
  refine isMaximalLatticeSpan_of_support_consecutive hlat (k₀ := 0) ?_ ?_
  · rw [skewedBernoulliMeasure_eq_dirac]
    simp only [Int.cast_zero, zero_mul, add_zero, _root_.add_apply, _root_.smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ (measurableSet_singleton _)]
    rw [Set.indicator_of_mem (Set.mem_singleton _),
      Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hne_pts.symm)]
    simp only [Pi.one_apply, mul_one, mul_zero, add_zero]
    exact (ENNReal.ofReal_pos.mpr (by norm_num : (0 : ℝ) < 3 / 4)).ne'
  · rw [skewedBernoulliMeasure_eq_dirac, Int.cast_zero, zero_add, one_mul]
    rw [show (-1 / Real.sqrt 3) + (4 / Real.sqrt 3) = Real.sqrt 3 by
      simpa only [Int.cast_one, one_mul] using hp1.symm]
    simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ (measurableSet_singleton _)]
    rw [Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hne_pts),
      Set.indicator_of_mem (Set.mem_singleton _)]
    simp only [Pi.one_apply, mul_one, mul_zero, zero_add]
    exact (ENNReal.ofReal_pos.mpr (by norm_num : (0 : ℝ) < 1 / 4)).ne'

/-- At `n₀ = 1` and `α = 2`, the Rényi divergence of `normalizedSumLaw` for
`skewedBernoulliIIDMeasure` against `quantizedGaussianMeasure (-1 / √3) (4 / √3) 1` is finite. -/
theorem renyiDiv_skewedBernoulli_one_lt_top :
    renyiDiv (ENNReal.ofReal 2)
      (normalizedSumLaw skewedBernoulliIIDMeasure skewedBernoulliCoord 1)
      (quantizedGaussianMeasure (-1 / Real.sqrt 3) (4 / Real.sqrt 3) 1) < ⊤ := by
  have : IsProbabilityMeasure skewedBernoulliMeasure :=
    isProbabilityMeasure_skewedBernoulliMeasure
  have hcoord : skewedBernoulliCoord = fun i ω ↦ ω i :=
    funext fun i ↦ funext (skewedBernoulliCoord_def i)
  have hlaw : normalizedSumLaw skewedBernoulliIIDMeasure skewedBernoulliCoord 1 =
      skewedBernoulliMeasure := by
    rw [normalizedSumLaw_def, skewedBernoulliIIDMeasure_def, hcoord]
    exact normalizedSumLaw_infinitePi_one skewedBernoulliMeasure
  rw [hlaw]
  refine renyiDiv_lt_top_of_finite_lattice_support (a := -1 / Real.sqrt 3) (h := 4 / Real.sqrt 3)
    (by positivity) isMaximalLatticeSpan_skewedBernoulliMeasure.isLatticeLaw {0, 1}
    (fun k hk ↦ ?_) one_lt_two
  have h0 : k ≠ 0 := fun h ↦ hk (by simp [h])
  have h1 : k ≠ 1 := fun h ↦ hk (by simp [h])
  have hpos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hne1 : (-1 / Real.sqrt 3) + (k : ℝ) * (4 / Real.sqrt 3) ≠ -1 / Real.sqrt 3 := by
    intro h; apply h0
    have hmul : (k : ℝ) * (4 / Real.sqrt 3) = 0 := by linarith
    exact_mod_cast (mul_eq_zero.mp hmul).resolve_right (by positivity)
  have hne2 : (-1 / Real.sqrt 3) + (k : ℝ) * (4 / Real.sqrt 3) ≠ Real.sqrt 3 := by
    intro h; apply h1
    have h1eq : (-1 / Real.sqrt 3) + (1 : ℝ) * (4 / Real.sqrt 3) = Real.sqrt 3 := by
      field_simp [hpos.ne']; linarith [hsq]
    have hmul : ((k : ℝ) - 1) * (4 / Real.sqrt 3) = 0 := by linarith
    have hk1 : (k : ℝ) = 1 := sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right (by positivity))
    exact_mod_cast hk1
  rw [skewedBernoulliMeasure_def]
  exact bernoulliMeasure_apply_of_notMem_of_notMem _ (measurableSet_singleton _)
    hne1.symm hne2.symm

private lemma skewed_log_mgf_le_two_sq (u : ℝ) :
    (3 / 4 : ℝ) * Real.exp (-u) + (1 / 4 : ℝ) * Real.exp (3 * u) ≤ Real.exp (2 * u ^ 2) := by
  let φ : ℝ → ℝ := fun s ↦ (3 / 4 : ℝ) * Real.exp (-s) + (1 / 4 : ℝ) * Real.exp (3 * s)
  let g : ℝ → ℝ := fun s ↦ Real.log (φ s)
  let g' : ℝ → ℝ := fun s ↦ 3 - 12 / (3 + Real.exp (4 * s))
  have hφ_pos : ∀ s : ℝ, 0 < φ s := fun s ↦ by dsimp [φ]; positivity
  have h3e_pos : ∀ s : ℝ, 0 < 3 + Real.exp (4 * s) := fun s ↦ by positivity
  have hg_deriv : ∀ s : ℝ, HasDerivAt g (g' s) s := fun s ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ (3 / 4 : ℝ) * Real.exp (-x))
        (-(3 / 4 : ℝ) * Real.exp (-s)) s := by
      convert ((hasDerivAt_neg s).exp).const_mul (3 / 4 : ℝ) using 1; ring
    have h3s : HasDerivAt (fun x : ℝ ↦ 3 * x) 3 s := by
      simpa using (hasDerivAt_id s).const_mul (3 : ℝ)
    have h2 : HasDerivAt (fun x : ℝ ↦ (1 / 4 : ℝ) * Real.exp (3 * x))
        ((3 / 4 : ℝ) * Real.exp (3 * s)) s := by
      convert (h3s.exp).const_mul (1 / 4 : ℝ) using 1; ring
    have hφ_deriv :
        HasDerivAt φ (-(3 / 4 : ℝ) * Real.exp (-s) + (3 / 4 : ℝ) * Real.exp (3 * s)) s :=
      h1.add h2
    have hlog := hφ_deriv.log (hφ_pos s).ne'
    refine hlog.congr_deriv ?_
    have he_m1_4 : Real.exp (-s) * Real.exp (4 * s) = Real.exp (3 * s) := by
      rw [← Real.exp_add]; congr 1; ring
    dsimp [φ, g']
    field_simp [(hφ_pos s).ne', (h3e_pos s).ne']
    linear_combination -12 * he_m1_4
  have hg'_deriv : ∀ s : ℝ,
      HasDerivAt g' (48 * Real.exp (4 * s) / (3 + Real.exp (4 * s)) ^ 2) s := fun s ↦ by
    have h4s : HasDerivAt (fun x : ℝ ↦ 4 * x) 4 s := by
      simpa [mul_comm] using (hasDerivAt_id s).const_mul (4 : ℝ)
    have hden : HasDerivAt (fun x : ℝ ↦ 3 + Real.exp (4 * x)) (4 * Real.exp (4 * s)) s :=
      (h4s.exp.const_add (3 : ℝ)).congr_deriv (by ring)
    have hinv := (hden.inv (h3e_pos s).ne').const_mul (12 : ℝ)
    refine ((hasDerivAt_const s (3 : ℝ)).sub hinv).congr_deriv ?_
    simp only [zero_sub]; ring
  have hg''_le : ∀ s : ℝ, 48 * Real.exp (4 * s) / (3 + Real.exp (4 * s)) ^ 2 ≤ 4 := fun s ↦ by
    rw [div_le_iff₀ (pow_pos (h3e_pos s) 2)]
    nlinarith [sq_nonneg (3 - Real.exp (4 * s))]
  let d₁ : ℝ → ℝ := fun s ↦ 4 * s - g' s
  have hd₁_deriv : ∀ s : ℝ,
      HasDerivAt d₁ (4 - 48 * Real.exp (4 * s) / (3 + Real.exp (4 * s)) ^ 2) s := fun s ↦ by
    have h4 : HasDerivAt (fun x : ℝ ↦ 4 * x) 4 s := by
      simpa using (hasDerivAt_id s).const_mul (4 : ℝ)
    exact h4.sub (hg'_deriv s)
  have hd₁_mono : Monotone d₁ :=
    monotone_of_deriv_nonneg (fun s ↦ (hd₁_deriv s).differentiableAt) fun s ↦ by
      rw [(hd₁_deriv s).deriv]; linarith [hg''_le s]
  have hd₁_0 : d₁ 0 = 0 := by simp [d₁, g']; norm_num
  let d₂ : ℝ → ℝ := fun s ↦ 2 * s ^ 2 - g s
  have hd₂_deriv : ∀ s : ℝ, HasDerivAt d₂ (d₁ s) s := fun s ↦ by
    have hq : HasDerivAt (fun x : ℝ ↦ 2 * x ^ 2) (4 * s) s := by
      convert (hasDerivAt_pow 2 s).const_mul (2 : ℝ) using 1; ring
    exact hq.sub (hg_deriv s)
  have hd₂_cont : Continuous d₂ := by
    have hφ_cont : Continuous φ := by fun_prop
    exact (continuous_const.mul (continuous_pow 2)).sub (hφ_cont.log fun s ↦ (hφ_pos s).ne')
  have hg_le : g u ≤ 2 * u ^ 2 := by
    rcases le_total 0 u with hu | hu
    · have hmono : MonotoneOn d₂ (Set.Ici 0) :=
        monotoneOn_of_deriv_nonneg (convex_Ici 0) hd₂_cont.continuousOn
          (fun s _ ↦ (hd₂_deriv s).differentiableAt.differentiableWithinAt) fun s hs ↦ by
            rw [(hd₂_deriv s).deriv, ← hd₁_0]; exact hd₁_mono (interior_subset hs)
      have h0u := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hu) hu
      have hd₂_0 : d₂ 0 = 0 := by simp [d₂, g, φ]; norm_num
      dsimp [d₂] at h0u; linarith
    · have hanti : AntitoneOn d₂ (Set.Iic 0) :=
        antitoneOn_of_deriv_nonpos (convex_Iic 0) hd₂_cont.continuousOn
          (fun s _ ↦ (hd₂_deriv s).differentiableAt.differentiableWithinAt) fun s hs ↦ by
            rw [(hd₂_deriv s).deriv, ← hd₁_0]; exact hd₁_mono (interior_subset hs)
      have hu0 := hanti (Set.mem_Iic.mpr hu) (Set.mem_Iic.mpr le_rfl) hu
      have hd₂_0 : d₂ 0 = 0 := by simp [d₂, g, φ]; norm_num
      dsimp [d₂] at hu0; linarith
  calc φ u = Real.exp (g u) := (Real.exp_log (hφ_pos u)).symm
    _ ≤ Real.exp (2 * u ^ 2) := Real.exp_le_exp.mpr hg_le

/-- Strict sub-Gaussian MGF bound at `β = 2` for `skewedBernoulliMeasure`:
`mgf id skewedBernoulliMeasure t < exp (2 * t^2 / 2)` for all `t ≠ 0`. -/
theorem mgf_id_skewedBernoulliMeasure_lt_exp {t : ℝ} (ht : t ≠ 0) :
    mgf id skewedBernoulliMeasure t < Real.exp (2 * t ^ 2 / 2) := by
  have hpos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  let u : ℝ := t / Real.sqrt 3
  have hu : u ≠ 0 := div_ne_zero ht hpos.ne'
  have hmgf : mgf id skewedBernoulliMeasure t =
      (3 / 4 : ℝ) * Real.exp (-u) + (1 / 4 : ℝ) * Real.exp (3 * u) := by
    rw [mgf, integral_skewedBernoulliMeasure]
    simp only [id_eq, smul_eq_mul]
    congr 2
    · congr 1; dsimp [u]; ring
    · congr 1; dsimp [u]; field_simp [hpos.ne']; linarith [hsq]
  have ht2 : 3 * u ^ 2 = 2 * t ^ 2 / 2 := by
    dsimp [u]; field_simp [hpos.ne']; linarith [hsq]
  rw [hmgf, ← ht2]
  exact (skewed_log_mgf_le_two_sq u).trans_lt
    (Real.exp_lt_exp.mpr (by nlinarith [sq_pos_iff.mpr hu]))

private lemma integral_pow_mul_stdGaussianPDF_eq (r : ℕ) :
    ∫ x : ℝ, x ^ r * stdGaussianPDF x =
      (Complex.I ^ r * (Polynomial.aeval (0 : ℝ) (Polynomial.hermite r) : ℂ)).re := by
  have h0 := integral_pow_mul_gaussianPDFReal_cexp r 0
  have hlhs : (∫ x : ℝ, ((x ^ r * gaussianPDFReal 0 1 x : ℝ) : ℂ) *
      Complex.exp (Complex.I * (0 : ℝ) * x)) =
      ((∫ x : ℝ, x ^ r * stdGaussianPDF x : ℝ) : ℂ) := by
    simpa [stdGaussianPDF_def] using
      (integral_ofReal (𝕜 := ℂ) (f := fun x : ℝ ↦ x ^ r * stdGaussianPDF x))
  rw [hlhs] at h0
  simp only [Complex.ofReal_zero, zero_pow two_ne_zero, zero_div, neg_zero, Complex.exp_zero,
    mul_one] at h0
  exact congrArg Complex.re h0

private lemma integral_edgeworthPoly_two_mul_stdGaussianPDF (γ : ℕ → ℝ) :
    ∫ x : ℝ, Polynomial.eval x (edgeworthPoly γ 2) * stdGaussianPDF x = 0 := by
  have h3 : (∫ x : ℝ, edgeworthDensity γ 3 1 x) = 1 := by
    have hz := edgeworthCharFun_zero γ 3 1
    rw [← edgeworthCharFun_eq_fourierIntegral γ 3 1 0] at hz
    have hre : (∫ x : ℝ, edgeworthDensity γ 3 1 x) =
        (∫ x : ℝ, (edgeworthDensity γ 3 1 x : ℂ) * Complex.exp (Complex.I * (0 : ℝ) * x)).re := by
      have hof : (∫ x : ℝ, (edgeworthDensity γ 3 1 x : ℂ) *
          Complex.exp (Complex.I * (0 : ℝ) * x)) =
          ((∫ x : ℝ, edgeworthDensity γ 3 1 x : ℝ) : ℂ) := by
        simpa using (integral_ofReal (𝕜 := ℂ) (f := fun x : ℝ ↦ edgeworthDensity γ 3 1 x))
      rw [hof, Complex.ofReal_re]
    rw [hre, hz, Complex.one_re]
  have h4 : (∫ x : ℝ, edgeworthDensity γ 4 1 x) = 1 := by
    have hz := edgeworthCharFun_zero γ 4 1
    rw [← edgeworthCharFun_eq_fourierIntegral γ 4 1 0] at hz
    have hre : (∫ x : ℝ, edgeworthDensity γ 4 1 x) =
        (∫ x : ℝ, (edgeworthDensity γ 4 1 x : ℂ) * Complex.exp (Complex.I * (0 : ℝ) * x)).re := by
      have hof : (∫ x : ℝ, (edgeworthDensity γ 4 1 x : ℂ) *
          Complex.exp (Complex.I * (0 : ℝ) * x)) =
          ((∫ x : ℝ, edgeworthDensity γ 4 1 x : ℝ) : ℂ) := by
        simpa using (integral_ofReal (𝕜 := ℂ) (f := fun x : ℝ ↦ edgeworthDensity γ 4 1 x))
      rw [hof, Complex.ofReal_re]
    rw [hre, hz, Complex.one_re]
  have hdiff : (fun x : ℝ ↦ edgeworthDensity γ 4 1 x - edgeworthDensity γ 3 1 x) =
      fun x : ℝ ↦ Polynomial.eval x (edgeworthPoly γ 2) * stdGaussianPDF x := by
    ext x
    rw [edgeworthDensity_def, edgeworthDensity_def, stdGaussianPDF_def]
    simp only [Nat.reduceSub, Nat.cast_one, Real.sqrt_one, inv_one, one_pow, mul_one,
      show Finset.Icc 1 2 = insert 2 (Finset.Icc 1 1) by decide,
      Finset.sum_insert (by decide : 2 ∉ Finset.Icc 1 1)]
    ring
  have hzero : ∫ x : ℝ, edgeworthDensity γ 4 1 x - edgeworthDensity γ 3 1 x = 0 := by
    rw [integral_sub (integrable_edgeworthDensity γ 4 1) (integrable_edgeworthDensity γ 3 1),
      h4, h3, sub_self]
  simpa [hdiff] using hzero

private lemma finset_univ_partition_two :
    (Finset.univ : Finset (Nat.Partition 2)) =
      {Nat.Partition.indiscrete 2, Nat.Partition.ofSums 2 {1, 1} rfl} := by
  ext p
  simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
  by_cases h2 : 2 ∈ p.parts
  · left
    apply Nat.Partition.ext
    have herase : p.parts.erase 2 = 0 := Multiset.eq_zero_of_forall_notMem fun y hy ↦ by
      have hpos := p.parts_pos (Multiset.erase_subset 2 p.parts hy)
      have hsum := congrArg Multiset.sum (Multiset.cons_erase h2)
      rw [p.parts_sum, Multiset.sum_cons] at hsum
      have hle := Multiset.le_sum_of_mem hy
      omega
    have hparts : p.parts = {2} := by simpa [herase] using (Multiset.cons_erase h2).symm
    rw [hparts, Nat.Partition.indiscrete_parts (by decide)]
  · right
    apply Nat.Partition.ext
    have hall1 : ∀ r ∈ p.parts, r = 1 := fun r hr ↦ by
      have hpos := p.parts_pos hr
      have hle := Nat.Partition.le_of_mem_parts hr
      have hne2 : r ≠ 2 := fun h ↦ h2 (h ▸ hr)
      omega
    have hrep : p.parts = Multiset.replicate (Multiset.card p.parts) 1 :=
      Multiset.eq_replicate_card.mpr hall1
    have hcard : Multiset.card p.parts = 2 := by
      have hsum := congrArg Multiset.sum hrep
      rw [p.parts_sum, Multiset.sum_replicate, smul_eq_mul, mul_one] at hsum
      exact hsum.symm
    have hparts : p.parts = {1, 1} := by rw [hrep, hcard]; rfl
    rw [hparts]
    simp [Nat.Partition.ofSums, Multiset.filter_singleton]

/-- Exact formula `bulkExpansionCoeff μ α 1 = (α * (α - 1) / 12) * (measureMomentCumulant μ 3)^2`
for any measure `μ : Measure ℝ` and order `α : ℝ`. -/
theorem bulkExpansionCoeff_one_eq (μ : Measure ℝ) (α : ℝ) :
    bulkExpansionCoeff μ α 1 = (α * (α - 1) / 12) * measureMomentCumulant μ 3 ^ 2 := by
  let p₁ : Nat.Partition 2 := Nat.Partition.indiscrete 2
  let p₂ : Nat.Partition 2 := Nat.Partition.ofSums 2 {1, 1} rfl
  have hne : p₁ ≠ p₂ := by
    intro h
    have hcnt := congrArg (fun p : Nat.Partition 2 ↦ p.parts.count 2) h
    simp [p₁, p₂, Nat.Partition.indiscrete, Nat.Partition.ofSums] at hcnt
  rw [bulkExpansionCoeff_def, show 2 * 1 = 2 by rfl, finset_univ_partition_two,
    Finset.sum_pair hne]
  have hp1_parts : p₁.parts = {2} := Nat.Partition.indiscrete_parts (by decide)
  have hp2_parts : p₂.parts = {1, 1} := by simp [p₂, Nat.Partition.ofSums]
  have hterm1 :
      (∏ i ∈ Finset.range p₁.parts.card, (α - (i : ℝ))) /
        (∏ r ∈ Finset.Icc 1 2, ((p₁.parts.count r).factorial : ℝ)) *
        ∫ x : ℝ, (∏ r ∈ Finset.Icc 1 2,
          Polynomial.eval x (edgeworthPoly (measureMomentCumulant μ) r) ^ p₁.parts.count r) *
          stdGaussianPDF x = 0 := by
    have hprod_eq : ∀ x : ℝ, (∏ r ∈ Finset.Icc 1 2,
        Polynomial.eval x (edgeworthPoly (measureMomentCumulant μ) r) ^ p₁.parts.count r) =
        Polynomial.eval x (edgeworthPoly (measureMomentCumulant μ) 2) := fun x ↦ by
      rw [hp1_parts]; simp [show Finset.Icc 1 2 = {1, 2} by decide]
    simp_rw [hprod_eq, integral_edgeworthPoly_two_mul_stdGaussianPDF, mul_zero]
  have hh2 : Polynomial.hermite 2 = Polynomial.X ^ 2 - 1 := by
    rw [Polynomial.hermite_succ, Polynomial.hermite_one]; simp; ring
  have hh3 : Polynomial.hermite 3 = Polynomial.X ^ 3 - 3 * Polynomial.X := by
    rw [Polynomial.hermite_succ, hh2]; simp; ring
  have hh4 : Polynomial.hermite 4 = Polynomial.X ^ 4 - 6 * Polynomial.X ^ 2 + 3 := by
    rw [Polynomial.hermite_succ, hh3]; simp; ring
  have hh5 : Polynomial.hermite 5 =
      Polynomial.X ^ 5 - 10 * Polynomial.X ^ 3 + 15 * Polynomial.X := by
    rw [Polynomial.hermite_succ, hh4]; simp; ring
  have hh6 : Polynomial.hermite 6 =
      Polynomial.X ^ 6 - 15 * Polynomial.X ^ 4 + 45 * Polynomial.X ^ 2 - 15 := by
    rw [Polynomial.hermite_succ, hh5]; simp; ring
  have hv2 : Polynomial.aeval (0 : ℝ) (Polynomial.hermite 2) = -1 := by rw [hh2]; simp
  have hv4 : Polynomial.aeval (0 : ℝ) (Polynomial.hermite 4) = 3 := by rw [hh4]; simp [map_ofNat]
  have hv6 : Polynomial.aeval (0 : ℝ) (Polynomial.hermite 6) = -15 := by
    rw [hh6]; simp [map_ofNat]
  have hmom2 : ∫ x : ℝ, x ^ 2 * stdGaussianPDF x = 1 := by
    rw [integral_pow_mul_stdGaussianPDF_eq 2, hv2]; norm_num
  have hmom4 : ∫ x : ℝ, x ^ 4 * stdGaussianPDF x = 3 := by
    rw [integral_pow_mul_stdGaussianPDF_eq 4, hv4]; norm_num
  have hmom6 : ∫ x : ℝ, x ^ 6 * stdGaussianPDF x = 15 := by
    rw [integral_pow_mul_stdGaussianPDF_eq 6, hv6]; norm_num
  have hint_sq :
      ∫ x : ℝ, (Polynomial.eval x (edgeworthPoly (measureMomentCumulant μ) 1)) ^ 2 *
        stdGaussianPDF x = measureMomentCumulant μ 3 ^ 2 / 6 := by
    have hrew : (fun x : ℝ ↦
        (Polynomial.eval x (edgeworthPoly (measureMomentCumulant μ) 1)) ^ 2 * stdGaussianPDF x) =
        fun x : ℝ ↦ (measureMomentCumulant μ 3 / 6) ^ 2 *
          (x ^ 6 * stdGaussianPDF x - 6 * (x ^ 4 * stdGaussianPDF x) +
            9 * (x ^ 2 * stdGaussianPDF x)) := by
      ext x; rw [eval_edgeworthPoly_one]; ring
    have hi2 : Integrable (fun x : ℝ ↦ x ^ 2 * stdGaussianPDF x) := by
      convert integrable_eval_mul_stdGaussianPDF (Polynomial.X ^ 2) using 2; simp
    have hi4 : Integrable (fun x : ℝ ↦ x ^ 4 * stdGaussianPDF x) := by
      convert integrable_eval_mul_stdGaussianPDF (Polynomial.X ^ 4) using 2; simp
    have hi6 : Integrable (fun x : ℝ ↦ x ^ 6 * stdGaussianPDF x) := by
      convert integrable_eval_mul_stdGaussianPDF (Polynomial.X ^ 6) using 2; simp
    have hi64 : Integrable
        (fun x : ℝ ↦ x ^ 6 * stdGaussianPDF x - 6 * (x ^ 4 * stdGaussianPDF x)) :=
      hi6.sub (hi4.const_mul 6)
    rw [hrew, integral_const_mul, integral_add hi64 (hi2.const_mul 9),
      integral_sub hi6 (hi4.const_mul 6), integral_const_mul, integral_const_mul, hmom6, hmom4,
      hmom2]
    ring
  have hterm2 :
      (∏ i ∈ Finset.range p₂.parts.card, (α - (i : ℝ))) /
        (∏ r ∈ Finset.Icc 1 2, ((p₂.parts.count r).factorial : ℝ)) *
        ∫ x : ℝ, (∏ r ∈ Finset.Icc 1 2,
          Polynomial.eval x (edgeworthPoly (measureMomentCumulant μ) r) ^ p₂.parts.count r) *
          stdGaussianPDF x =
      (α * (α - 1) / 12) * measureMomentCumulant μ 3 ^ 2 := by
    have hcard : p₂.parts.card = 2 := by rw [hp2_parts]; decide
    have hcnt1 : p₂.parts.count 1 = 2 := by rw [hp2_parts]; decide
    have hcnt2 : p₂.parts.count 2 = 0 := by rw [hp2_parts]; decide
    have hnum : ∏ i ∈ Finset.range p₂.parts.card, (α - (i : ℝ)) = α * (α - 1) := by
      rw [hcard, Finset.prod_range_succ, Finset.prod_range_one]; simp
    have hden : (∏ r ∈ Finset.Icc 1 2, ((p₂.parts.count r).factorial : ℝ)) = 2 := by
      rw [show Finset.Icc 1 2 = insert 1 {2} by decide, Finset.prod_insert (by decide),
        Finset.prod_singleton, hcnt1, hcnt2]
      norm_num [Nat.factorial]
    have hprod_eq : ∀ x : ℝ, (∏ r ∈ Finset.Icc 1 2,
        Polynomial.eval x (edgeworthPoly (measureMomentCumulant μ) r) ^ p₂.parts.count r) =
        (Polynomial.eval x (edgeworthPoly (measureMomentCumulant μ) 1)) ^ 2 := fun x ↦ by
      rw [show Finset.Icc 1 2 = insert 1 {2} by decide, Finset.prod_insert (by decide),
        Finset.prod_singleton, hcnt1, hcnt2, pow_zero, mul_one]
    simp_rw [hnum, hden, hprod_eq, hint_sq]
    ring
  rw [hterm1, hterm2, zero_add]

/-- Exact value `bulkExpansionCoeff skewedBernoulliMeasure 2 1 = 2 / 9`. -/
theorem bulkExpansionCoeff_skewedBernoulliMeasure_two_one :
    bulkExpansionCoeff skewedBernoulliMeasure 2 1 = 2 / 9 := by
  rw [bulkExpansionCoeff_one_eq, measureMomentCumulant_three_skewedBernoulliMeasure, div_pow,
    Real.sq_sqrt (by norm_num)]
  norm_num

/-- Positivity `0 < bulkExpansionCoeff skewedBernoulliMeasure 2 1`. -/
theorem bulkExpansionCoeff_skewedBernoulliMeasure_two_one_pos :
    0 < bulkExpansionCoeff skewedBernoulliMeasure 2 1 := by
  rw [bulkExpansionCoeff_skewedBernoulliMeasure_two_one]; norm_num

/-- Non-vanishing `bulkExpansionCoeff skewedBernoulliMeasure 2 1 ≠ 0`, witnessing a nonzero `n⁻¹`
coefficient in the bulk Rényi expansion at `α = 2` (Erratum 4 setup). -/
theorem bulkExpansionCoeff_skewedBernoulliMeasure_two_one_ne_zero :
    bulkExpansionCoeff skewedBernoulliMeasure 2 1 ≠ 0 :=
  bulkExpansionCoeff_skewedBernoulliMeasure_two_one_pos.ne'

private lemma abs_log_one_add_sub_le {u : ℝ} (hu : |u| ≤ 1 / 2) :
    |Real.log (1 + u) - (u - u ^ 2 / 2)| ≤ 2 * |u| ^ 3 := by
  have hu_mem : u ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2) := Set.mem_Icc.mpr (abs_le.mp hu)
  have h0_mem : (0 : ℝ) ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2) := by constructor <;> norm_num
  have h1u : ∀ s ∈ Set.uIcc (0 : ℝ) u, 0 < 1 + s := fun s hs ↦ by
    have hs_mem := Set.uIcc_subset_Icc h0_mem hu_mem hs
    linarith [hs_mem.1]
  let F : ℝ → ℝ := fun s ↦ Real.log (1 + s) - (s - s ^ 2 / 2)
  have hF_deriv : ∀ s ∈ Set.uIcc (0 : ℝ) u, HasDerivAt F (s ^ 2 / (1 + s)) s := fun s hs ↦ by
    have h1s : HasDerivAt (fun x : ℝ ↦ 1 + x) 1 s :=
      (hasDerivAt_id s).const_add (1 : ℝ)
    have hlog : HasDerivAt (fun x : ℝ ↦ Real.log (1 + x)) ((1 + s)⁻¹) s := by
      simpa using h1s.log (h1u s hs).ne'
    have hsq : HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2) s s := by
      convert (hasDerivAt_pow 2 s).div_const (2 : ℝ) using 1; ring
    have hpoly : HasDerivAt (fun x : ℝ ↦ x - x ^ 2 / 2) (1 - s) s :=
      (hasDerivAt_id s).sub hsq
    refine (hlog.sub hpoly).congr_deriv ?_
    field_simp [(h1u s hs).ne']
    ring
  have hftc : F u - F 0 = ∫ s in (0 : ℝ)..u, s ^ 2 / (1 + s) :=
    (intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv
      (ContinuousOn.intervalIntegrable (ContinuousOn.div (by fun_prop) (by fun_prop)
        fun s hs ↦ (h1u s hs).ne'))).symm
  have hF0 : F 0 = 0 := by simp [F]
  rw [hF0, sub_zero] at hftc
  rw [show Real.log (1 + u) - (u - u ^ 2 / 2) = F u from rfl, hftc]
  have hbd : ∀ s ∈ Set.uIoc (0 : ℝ) u, ‖s ^ 2 / (1 + s)‖ ≤ 2 * u ^ 2 := fun s hs ↦ by
    have hsu := Set.uIoc_subset_uIcc hs
    have hs_mem := Set.uIcc_subset_Icc h0_mem hu_mem hsu
    have hs_abs : |s| ≤ |u| := by
      rcases le_total 0 u with hu0 | hu0
      · rw [Set.uIcc_of_le hu0] at hsu
        rw [abs_of_nonneg hsu.1, abs_of_nonneg hu0]; exact hsu.2
      · rw [Set.uIcc_of_ge hu0] at hsu
        rw [abs_of_nonpos hsu.2, abs_of_nonpos hu0]; linarith [hsu.1]
    have hs_sq : s ^ 2 ≤ u ^ 2 := by
      rw [← sq_abs s, ← sq_abs u]
      exact pow_le_pow_left₀ (abs_nonneg s) hs_abs 2
    have hden : (1 / 2 : ℝ) ≤ 1 + s := by linarith [hs_mem.1]
    rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg s) (h1u s hsu).le)]
    calc s ^ 2 / (1 + s) ≤ s ^ 2 / (1 / 2) :=
          div_le_div_of_nonneg_left (sq_nonneg s) (by norm_num) hden
      _ = 2 * s ^ 2 := by ring
      _ ≤ 2 * u ^ 2 := by gcongr
  have hint_bd := intervalIntegral.norm_integral_le_of_norm_le_const (C := 2 * u ^ 2) hbd
  rw [Real.norm_eq_abs, sub_zero] at hint_bd
  calc |∫ s in (0 : ℝ)..u, s ^ 2 / (1 + s)| ≤ 2 * u ^ 2 * |u| := hint_bd
    _ = 2 * |u| ^ 3 := by rw [← sq_abs u]; ring

/-- **Erratum 4 algebraic counterexample (`Renyi_CLT.tex` Section 8.1, line 1930)**: because
`b₁ = bulkExpansionCoeff skewedBernoulliMeasure 2 1 = 2 / 9 ≠ 0`, any sequence `A : ℕ → ℝ`
admitting the expansion `A n = 1 + b₁ * n⁻¹ + b₂ * n⁻² + o(n⁻²)` cannot simultaneously have
`log (A n) = b₁ * n⁻¹ + b₂ * n⁻² + o(n⁻²)`. -/
theorem erratum_sec8_unlogged_coeff_false (A : ℕ → ℝ) (b₂ : ℝ)
    (hA : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 2 *
      (A n - (1 + bulkExpansionCoeff skewedBernoulliMeasure 2 1 * (n : ℝ)⁻¹ +
        b₂ * (n : ℝ) ^ (-2 : ℤ)))) atTop (𝓝 0)) :
    ¬ Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 2 *
      (Real.log (A n) - (bulkExpansionCoeff skewedBernoulliMeasure 2 1 * (n : ℝ)⁻¹ +
        b₂ * (n : ℝ) ^ (-2 : ℤ)))) atTop (𝓝 0) := by
  intro hlogA
  let b₁ : ℝ := bulkExpansionCoeff skewedBernoulliMeasure 2 1
  have hb₁ : b₁ ≠ 0 := bulkExpansionCoeff_skewedBernoulliMeasure_two_one_ne_zero
  let r : ℕ → ℝ := fun n ↦
    A n - (1 + b₁ * (n : ℝ)⁻¹ + b₂ * (n : ℝ) ^ (-2 : ℤ))
  let u : ℕ → ℝ := fun n ↦ A n - 1
  have hr_lim : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 2 * r n) atTop (𝓝 0) := hA
  have hnr_lim : Tendsto (fun n : ℕ ↦ (n : ℝ) * r n) atTop (𝓝 0) := by
    have hmul : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ((n : ℝ) ^ 2 * r n)) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul hr_lim
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hn0]
  have hu_lim : Tendsto (fun n : ℕ ↦ (n : ℝ) * u n) atTop (𝓝 b₁) := by
    have hsum : Tendsto (fun n : ℕ ↦ b₁ + b₂ * (n : ℝ)⁻¹ + (n : ℝ) * r n) atTop (𝓝 b₁) := by
      simpa using (tendsto_const_nhds.add
        ((tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul b₂)).add hnr_lim
    refine hsum.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hz : (n : ℝ) ^ (-2 : ℤ) = ((n : ℝ) ^ 2)⁻¹ := by simp [zpow_neg]
    dsimp [u, r]
    rw [hz]
    field_simp [hn0]
    ring
  have hu_zero : Tendsto u atTop (𝓝 0) := by
    have hmul : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ((n : ℝ) * u n)) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul hu_lim
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hn0]
  have hrem_lim : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 2 * (Real.log (A n) - (u n - u n ^ 2 / 2)))
      atTop (𝓝 0) := by
    have hcub : Tendsto (fun n : ℕ ↦ 2 * ((n : ℝ) * |u n|) ^ 3 * (n : ℝ)⁻¹) atTop (𝓝 0) := by
      simpa using (((hu_lim.abs.pow 3).const_mul 2).mul
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop))
    refine tendsto_zero_iff_norm_tendsto_zero.mpr
      (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hcub
        (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_)
    filter_upwards [eventually_ge_atTop 1,
      hu_zero.eventually (Metric.ball_mem_nhds 0 (by norm_num : (0 : ℝ) < 1 / 2))]
      with n hn hu_ball
    have hu_half : |u n| ≤ 1 / 2 := by
      simpa [Metric.mem_ball, Real.dist_eq] using hu_ball.le
    have hAn_eq : A n = 1 + u n := by dsimp [u]; ring
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg (Nat.cast_nonneg n), hAn_eq]
    have hbd := mul_le_mul_of_nonneg_left (abs_log_one_add_sub_le hu_half) (sq_nonneg (n : ℝ))
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    calc (n : ℝ) ^ 2 * |Real.log (1 + u n) - (u n - u n ^ 2 / 2)|
        ≤ (n : ℝ) ^ 2 * (2 * |u n| ^ 3) := hbd
      _ = 2 * ((n : ℝ) * |u n|) ^ 3 * (n : ℝ)⁻¹ := by field_simp [hn0]
  have hdiff_lim : Tendsto (fun n : ℕ ↦ ((n : ℝ) * u n) ^ 2 / 2) atTop (𝓝 0) := by
    have hsub := (hr_lim.add hrem_lim).sub hlogA
    rw [add_zero, sub_zero] at hsub
    refine hsub.congr' ?_
    filter_upwards with n
    dsimp [r, u, b₁]
    ring
  have hlim_pos : Tendsto (fun n : ℕ ↦ ((n : ℝ) * u n) ^ 2 / 2) atTop (𝓝 (b₁ ^ 2 / 2)) :=
    (hu_lim.pow 2).div_const 2
  have heq0 := tendsto_nhds_unique hdiff_lim hlim_pos
  have hsq_pos : 0 < b₁ ^ 2 / 2 := div_pos (sq_pos_iff.mpr hb₁) zero_lt_two
  linarith

end Papers.arxiv_2608_16144
