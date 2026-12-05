module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Will Asness, Brendan Keith, Boyan Lazarov,
   Anton Malandii, Stan Uryasev, "Exponential Adaptive Smoothing and Importance Sampling for
   Optimization of the Conditional Value-at-Risk", arXiv:2606.11515,
   https://arxiv.org/abs/2606.11515. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_11515.Defs
public import PaperLib.Probability.Decision.RiskMeasure
public import TauCeti.InformationTheory.KullbackLeibler.Pinsker
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.InformationTheory.KullbackLeibler.KLFun

import PaperLib.Optimization.Minimax.SionMinimax
import TauCeti.InformationTheory.KullbackLeibler.Finite
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Topology.Order.IntermediateValue

/-!
# Fermi–Dirac Calculus, Generalized Pinsker Inequality, and Bregman Epi-Smoothed CVaR

This module formalizes Sections 1.2–1.3 and Section 2.3 of Will Asness, Brendan Keith,
Boyan Lazarov, Anton Malandii, and Stan Uryasev, *"Exponential Adaptive Smoothing and Importance
Sampling for Optimization of the Conditional Value-at-Risk"* (`arXiv:2606.11515`):

- Scalar and vector calculus for the generalized Fermi–Dirac entropy `fermiDiracEntropy` and its
  extended-real extension `fermiDiracEReal`: continuity on `cvarBox`, interior $C^1$ regularity
  with gradient `fermiDiracGrad`, strict convexity, boundary gradient steepness,
  `IsPaperLegendre`, `VariationalAnalysis.InGamma0`, `VariationalAnalysis.IsSupercoercive`,
  `VariationalAnalysis.IsLegendre`, and identification of `bregmanDivEReal` /
  `Optimization.erealBregmanDiv` with `fermiDiracDiv` (`eq:FermiDirac`,
  `eq:Bregman_div_formula`).
- Generalized Pinsker's inequality (`lem:gen-pinsker`) connecting `fermiDiracDiv`, `klDivFinite`,
  and `l1Norm` via discrete probability measures `probMeasureOfVec`,
  `TauCeti.klDiv_eq_ofReal_sum_log_singleton`, `MeasureTheory.etvDist_eq_two_mul_iSup_sub`, and
  `TauCeti.etvDist_sq_le_two_mul_klDiv`.
- Dual representations of coherent regret and CVaR (`eq:cvarregretdual`, `eq:CVaRPrimal`,
  `eq:cvardual2`, `eq:cvardual3`) via `ProbabilityTheory.rvExpectedShortfall` and Sion's minimax
  theorem.
- Exponentially smoothed regret and CVaR (`eq:epiregret`, `eq:expsmoothedcvar`,
  `eq:expsmoothedcvarnorm`) and Bregman epi-regularized regret and CVaR
  (`prop:Bregman epi-regularized CVaR` and `cor:optimal_t`).
-/

public section

namespace Papers.arxiv_2606_11515

open Filter InformationTheory MeasureTheory Metric PaperLib Set Topology
open scoped ENNReal InnerProductSpace NNReal

/-! ### Scalar Fermi–Dirac Calculus -/

/-- The scalar generalized Fermi–Dirac component `fermiDiracComp u` is continuous on `ℝ`. -/
@[continuity, fun_prop]
theorem continuous_fermiDiracComp (u : ℝ) : Continuous (fermiDiracComp u) := by
  rw [show fermiDiracComp u = fun q ↦ q * Real.log q + (u - q) * Real.log (u - q) from
    funext (fermiDiracComp_def u)]
  exact Real.continuous_mul_log.add
    (Real.continuous_mul_log.comp (continuous_const.sub continuous_id))

/-- `fermiDiracComp u` is continuous on `Set.Icc 0 u`. -/
theorem continuousOn_fermiDiracComp (u : ℝ) : ContinuousOn (fermiDiracComp u) (Set.Icc 0 u) :=
  (continuous_fermiDiracComp u).continuousOn

/-- Derivative of `fermiDiracComp u` on `(0, u)`: `log (q / (u - q))`. -/
theorem hasDerivAt_fermiDiracComp {u q : ℝ} (hq0 : 0 < q) (hqu : q < u) :
    HasDerivAt (fermiDiracComp u) (Real.log (q / (u - q))) q := by
  rw [show fermiDiracComp u = fun x ↦ x * Real.log x + (u - x) * Real.log (u - x) from
    funext (fermiDiracComp_def u)]
  have hdiff : 0 < u - q := sub_pos.mpr hqu
  have h1 := Real.hasDerivAt_mul_log hq0.ne'
  have h2 := (Real.hasDerivAt_mul_log hdiff.ne').comp q ((hasDerivAt_id q).const_sub u)
  have hlog : Real.log q + 1 + (Real.log (u - q) + 1) * (-1) = Real.log (q / (u - q)) := by
    rw [Real.log_div hq0.ne' hdiff.ne']; ring
  exact hlog ▸ h1.add h2

/-- `fermiDiracComp u` is strictly convex on `Set.Icc 0 u`. -/
theorem strictConvexOn_fermiDiracComp (u : ℝ) :
    StrictConvexOn ℝ (Set.Icc 0 u) (fermiDiracComp u) := by
  refine ⟨convex_Icc 0 u, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  simp only [fermiDiracComp_apply, smul_eq_mul]
  have h1 := Real.strictConvexOn_mul_log.2 hx.1 hy.1 hxy ha hb hab
  have h2 := Real.strictConvexOn_mul_log.2 (sub_nonneg.mpr hx.2) (sub_nonneg.mpr hy.2)
    (fun h ↦ hxy (by linarith)) ha hb hab
  simp only [smul_eq_mul] at h1 h2
  rw [show u - (a * x + b * y) = a * (u - x) + b * (u - y) by linear_combination -u * hab]
  linarith

/-- `fermiDiracComp u` is convex on `Set.Icc 0 u`. -/
theorem convexOn_fermiDiracComp (u : ℝ) : ConvexOn ℝ (Set.Icc 0 u) (fermiDiracComp u) :=
  (strictConvexOn_fermiDiracComp u).convexOn

/-- Representation of `fermiDiracDivComp` via `InformationTheory.klFun`. -/
theorem fermiDiracDivComp_eq_klFun {u q r : ℝ} (hr : r ∈ Set.Ioo 0 u) :
    fermiDiracDivComp u q r =
      r * klFun (q / r) + (u - r) * klFun ((u - q) / (u - r)) := by
  have hur : u - r ≠ 0 := (sub_pos.mpr hr.2).ne'
  rw [fermiDiracDivComp_def, klFun_apply, klFun_apply]
  field_simp [hr.1.ne', hur]; ring

/-- Tangent-residual expression for `fermiDiracDivComp u q r`. -/
theorem fermiDiracDivComp_eq_tangent {u q r : ℝ} (hq : q ∈ Set.Icc 0 u) (hr : r ∈ Set.Ioo 0 u) :
    fermiDiracDivComp u q r =
      fermiDiracComp u q - fermiDiracComp u r - Real.log (r / (u - r)) * (q - r) := by
  have hur : 0 < u - r := sub_pos.mpr hr.2
  rw [fermiDiracDivComp_def, fermiDiracComp_def, fermiDiracComp_def,
    Real.log_div hr.1.ne' hur.ne']
  have hl : q * Real.log (q / r) = q * (Real.log q - Real.log r) := by
    rcases eq_or_lt_of_le hq.1 with rfl | h0
    · simp
    · rw [Real.log_div h0.ne' hr.1.ne']
  have hr' : (u - q) * Real.log ((u - q) / (u - r)) =
      (u - q) * (Real.log (u - q) - Real.log (u - r)) := by
    rcases eq_or_lt_of_le hq.2 with rfl | hu
    · simp
    · rw [Real.log_div (sub_pos.mpr hu).ne' hur.ne']
  rw [hl, hr']; ring

/-- Nonnegativity of `fermiDiracDivComp u q r` for `q ∈ [0, u]` and `r ∈ (0, u)`. -/
theorem fermiDiracDivComp_nonneg {u q r : ℝ} (hq : q ∈ Set.Icc 0 u) (hr : r ∈ Set.Ioo 0 u) :
    0 ≤ fermiDiracDivComp u q r := by
  rw [fermiDiracDivComp_eq_klFun hr]
  exact add_nonneg (mul_nonneg hr.1.le (klFun_nonneg (div_nonneg hq.1 hr.1.le)))
    (mul_nonneg (sub_pos.mpr hr.2).le
      (klFun_nonneg (div_nonneg (sub_nonneg.mpr hq.2) (sub_pos.mpr hr.2).le)))

/-- Definiteness of `fermiDiracDivComp u q r` for `q ∈ [0, u]` and `r ∈ (0, u)`. -/
theorem fermiDiracDivComp_eq_zero_iff {u q r : ℝ} (hq : q ∈ Set.Icc 0 u) (hr : r ∈ Set.Ioo 0 u) :
    fermiDiracDivComp u q r = 0 ↔ q = r := by
  refine ⟨fun hz ↦ ?_, by rintro rfl; simp [div_self hr.1.ne', div_self (sub_pos.mpr hr.2).ne']⟩
  rw [fermiDiracDivComp_eq_klFun hr] at hz
  have h1 : 0 ≤ r * klFun (q / r) :=
    mul_nonneg hr.1.le (klFun_nonneg (div_nonneg hq.1 hr.1.le))
  have h2 : 0 ≤ (u - r) * klFun ((u - q) / (u - r)) := mul_nonneg (sub_pos.mpr hr.2).le
    (klFun_nonneg (div_nonneg (sub_nonneg.mpr hq.2) (sub_pos.mpr hr.2).le))
  have hkl : klFun (q / r) = 0 := (mul_eq_zero.mp (by linarith)).resolve_left hr.1.ne'
  exact (div_eq_one_iff_eq hr.1.ne').mp ((klFun_eq_zero_iff (div_nonneg hq.1 hr.1.le)).mp hkl)

/-! ### Vector Fermi–Dirac Calculus, Legendre Property, and Bregman Divergence -/

/-- Every point of `cvarEnvelope p α` lies in `cvarBox p α`. -/
theorem cvarEnvelope_subset_cvarBox {n : ℕ} (p : Fin n → ℝ) (α : ℝ) :
    cvarEnvelope p α ⊆ cvarBox p α :=
  fun _ hq ↦ mem_cvarBox_iff.mpr (mem_cvarEnvelope_iff.mp hq).1

/-- Membership characterization of `cvarEnvelopeInt` via `interior (cvarBox p α)`. -/
theorem mem_cvarEnvelopeInt_iff_interior {n : ℕ} {p : Fin n → ℝ} {α : ℝ}
    {q : EuclideanSpace ℝ (Fin n)} :
    q ∈ cvarEnvelopeInt p α ↔ q ∈ interior (cvarBox p α) ∧ ∑ i, q i = 1 := by
  rw [mem_cvarEnvelopeInt_iff, interior_cvarBox]; rfl

/-- Every point of `cvarEnvelopeInt p α` lies in `interior (cvarBox p α)`. -/
theorem cvarEnvelopeInt_subset_interior_cvarBox {n : ℕ} (p : Fin n → ℝ) (α : ℝ) :
    cvarEnvelopeInt p α ⊆ interior (cvarBox p α) := fun _ hq ↦ by
  rw [interior_cvarBox]; exact (mem_cvarEnvelopeInt_iff.mp hq).1

/-- `fermiDiracEntropy p α` is continuous on `EuclideanSpace ℝ (Fin n)`. -/
@[continuity, fun_prop]
theorem continuous_fermiDiracEntropy {n : ℕ} (p : Fin n → ℝ) (α : ℝ) :
    Continuous (fermiDiracEntropy p α) := by
  rw [show fermiDiracEntropy p α = fun q ↦ ∑ i : Fin n, fermiDiracComp (p i / (1 - α)) (q i)
    from funext (fermiDiracEntropy_def p α)]
  fun_prop

/-- `fermiDiracEntropy p α` is continuous on `cvarBox p α`. -/
theorem continuousOn_fermiDiracEntropy {n : ℕ} (p : Fin n → ℝ) (α : ℝ) :
    ContinuousOn (fermiDiracEntropy p α) (cvarBox p α) :=
  (continuous_fermiDiracEntropy p α).continuousOn

/-- Gradient of `fermiDiracEntropy p α` on `interior (cvarBox p α)`. -/
theorem hasGradientAt_fermiDiracEntropy {n : ℕ} {p : Fin n → ℝ} {α : ℝ}
    {r : EuclideanSpace ℝ (Fin n)} (hr : r ∈ interior (cvarBox p α)) :
    HasGradientAt (fermiDiracEntropy p α) (fermiDiracGrad p α r) r := by
  rw [interior_cvarBox] at hr
  rw [hasGradientAt_iff_hasFDerivAt, show fermiDiracEntropy p α =
    fun q ↦ ∑ i : Fin n, fermiDiracComp (p i / (1 - α)) (q i) from
    funext (fermiDiracEntropy_def p α)]
  let L : Fin n → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
    fun i ↦ PiLp.proj 2 (fun _ : Fin n ↦ ℝ) i
  have hsum : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin n) ↦
      ∑ i : Fin n, fermiDiracComp (p i / (1 - α)) (q i))
      (∑ i : Fin n, fermiDiracGrad p α r i • L i) r :=
    HasFDerivAt.fun_sum fun i _ ↦ by
      simpa only [Function.comp_def, fermiDiracGrad_apply, L, PiLp.proj_apply] using
        (hasDerivAt_fermiDiracComp (hr i).1 (hr i).2).comp_hasFDerivAt r (L i).hasFDerivAt
  have hdual : (∑ i : Fin n, fermiDiracGrad p α r i • L i) =
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (fermiDiracGrad p α r) := by
    ext v
    simp only [sum_apply, smul_apply, smul_eq_mul, InnerProductSpace.toDual_apply_apply,
      PiLp.inner_apply, RCLike.inner_apply, conj_trivial, L, PiLp.proj_apply]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  rwa [hdual] at hsum

/-- Continuity of `fermiDiracGrad p α` on `interior (cvarBox p α)`. -/
theorem continuousOn_fermiDiracGrad {n : ℕ} (p : Fin n → ℝ) (α : ℝ) :
    ContinuousOn (fermiDiracGrad p α) (interior (cvarBox p α)) := by
  rw [show fermiDiracGrad p α = fun r ↦
      WithLp.toLp 2 (fun i : Fin n ↦ Real.log (r i / (p i / (1 - α) - r i)))
    from funext (fermiDiracGrad_def p α)]
  refine (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).comp_continuousOn ?_
  rw [continuousOn_pi]; intro i r hr
  have hri := (interior_cvarBox p α ▸ hr) i
  have hnum : ContinuousAt (fun q : EuclideanSpace ℝ (Fin n) ↦ q i) r :=
    (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i).continuousAt
  exact ((hnum.div (continuousAt_const.sub hnum) (sub_pos.mpr hri.2).ne').log
    (div_pos hri.1 (sub_pos.mpr hri.2)).ne').continuousWithinAt

/-- `fermiDiracEntropy p α` is $C^1$ on `interior (cvarBox p α)`. -/
theorem contDiffOn_fermiDiracEntropy {n : ℕ} (p : Fin n → ℝ) (α : ℝ) :
    ContDiffOn ℝ 1 (fermiDiracEntropy p α) (interior (cvarBox p α)) := by
  intro r hr
  have h1 : ContDiffAt ℝ ((0 : ℕ) + 1) (fermiDiracEntropy p α) r := by
    rw [contDiffAt_succ_iff_hasFDerivAt]
    refine ⟨fun q ↦ InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (fermiDiracGrad p α q),
      ⟨interior (cvarBox p α), isOpen_interior.mem_nhds hr,
        fun q hq ↦ (hasGradientAt_fermiDiracEntropy hq).hasFDerivAt⟩, ?_⟩
    rw [Nat.cast_zero, contDiffAt_zero]
    exact ⟨interior (cvarBox p α), isOpen_interior.mem_nhds hr,
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).continuous.comp_continuousOn
        (continuousOn_fermiDiracGrad p α)⟩
  exact (by simpa using h1 : ContDiffAt ℝ 1 (fermiDiracEntropy p α) r).contDiffWithinAt

/-- `fermiDiracEntropy p α` is strictly convex on `cvarBox p α`. -/
theorem strictConvexOn_fermiDiracEntropy {n : ℕ} (p : Fin n → ℝ) (α : ℝ) :
    StrictConvexOn ℝ (cvarBox p α) (fermiDiracEntropy p α) := by
  refine ⟨convex_cvarBox p α, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  rw [mem_cvarBox_iff] at hx hy; simp only [fermiDiracEntropy_def, smul_eq_mul]
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin n, x i₀ ≠ y i₀ := by
    by_contra hall; push Not at hall; exact hxy (PiLp.ext hall)
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
  · simpa only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using
      (convexOn_fermiDiracComp (p i / (1 - α))).2 (hx i) (hy i) ha.le hb.le hab
  · simpa only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using
      (strictConvexOn_fermiDiracComp (p i₀ / (1 - α))).2 (hx i₀) (hy i₀) hi₀ ha hb hab

/-- `fermiDiracEntropy p α` is convex on `cvarBox p α`. -/
theorem convexOn_fermiDiracEntropy {n : ℕ} (p : Fin n → ℝ) (α : ℝ) :
    ConvexOn ℝ (cvarBox p α) (fermiDiracEntropy p α) :=
  (strictConvexOn_fermiDiracEntropy p α).convexOn

private lemma fermiDirac_line_mem_interior {n : ℕ} {p : Fin n → ℝ} {α : ℝ}
    {q₀ q₁ : EuclideanSpace ℝ (Fin n)} (hq₀ : q₀ ∈ cvarBox p α)
    (hq₁ : q₁ ∈ interior (cvarBox p α)) {t : ℝ} (ht : t ∈ Set.Ioo 0 1) :
    q₀ + t • (q₁ - q₀) ∈ interior (cvarBox p α) := by
  rw [mem_cvarBox_iff] at hq₀; rw [interior_cvarBox] at hq₁ ⊢
  intro i; have h0 := hq₀ i; have h1 := hq₁ i; have ht1 : 0 < 1 - t := sub_pos.mpr ht.2
  simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
  rw [show q₀ i + t * (q₁ i - q₀ i) = (1 - t) * q₀ i + t * q₁ i by ring]
  exact ⟨by nlinarith [ht.1, ht1, h0.1, h1.1], by nlinarith [ht.1, ht1, h0.2, h1.2]⟩

private lemma tendsto_coord_grad_nhdsGT_atBot {a b d : ℝ} (ha : a = 0 ∨ a = b)
    (hd0 : 0 < d) (hdb : d < b) :
    Tendsto (fun t : ℝ ↦ Real.log ((a + t * (d - a)) / (b - (a + t * (d - a)))) * (d - a))
      (𝓝[>] 0) atBot := by
  rcases ha with rfl | rfl
  · have hcomp : Tendsto (fun t : ℝ ↦ Real.log (t * d / (b - t * d))) (𝓝[>] 0) atBot := by
      refine Real.tendsto_log_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩)
      · have h0 : ContinuousAt (fun t : ℝ ↦ t * d / (b - t * d)) 0 :=
          (continuousAt_id.mul continuousAt_const).div
            (continuousAt_const.sub (continuousAt_id.mul continuousAt_const))
            (by simpa using (hd0.trans hdb).ne')
        simpa using h0.continuousWithinAt.tendsto
      · filter_upwards [Ioo_mem_nhdsGT (div_pos (hd0.trans hdb) hd0),
          self_mem_nhdsWithin] with t ht _
        exact div_pos (mul_pos ht.1 hd0) (sub_pos.mpr ((lt_div_iff₀ hd0).mp ht.2))
    refine (hcomp.atBot_mul_const hd0).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t _; simp [zero_add, sub_zero]
  · have had : 0 < a - d := sub_pos.mpr hdb
    have hcomp : Tendsto (fun t : ℝ ↦ Real.log (t * (a - d) / (a + t * (d - a))))
        (𝓝[>] 0) atBot := by
      refine Real.tendsto_log_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩)
      · have h0 : ContinuousAt (fun t : ℝ ↦ t * (a - d) / (a + t * (d - a))) 0 :=
          (continuousAt_id.mul continuousAt_const).div
            (continuousAt_const.add (continuousAt_id.mul continuousAt_const))
            (by simpa using (hd0.trans hdb).ne')
        simpa using h0.continuousWithinAt.tendsto
      · filter_upwards [Ioo_mem_nhdsGT (div_pos (hd0.trans hdb) had),
          self_mem_nhdsWithin] with t ht _
        have : t * (a - d) < a := (lt_div_iff₀ had).mp ht.2
        exact div_pos (mul_pos ht.1 had) (by linarith)
    refine (hcomp.atBot_mul_const had).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t _
    have hsub : a - (a + t * (d - a)) = t * (a - d) := by ring
    rw [hsub, ← inv_div (t * (a - d)) (a + t * (d - a)), Real.log_inv]; ring

private lemma eventually_coord_grad_le_nhdsGT {a b d : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hd0 : 0 < d) (hdb : d < b) :
    ∃ C : ℝ, ∀ᶠ t : ℝ in 𝓝[>] 0,
      Real.log ((a + t * (d - a)) / (b - (a + t * (d - a)))) * (d - a) ≤ C := by
  by_cases ha0 : a = 0 ∨ a = b
  · exact ⟨0, (tendsto_coord_grad_nhdsGT_atBot ha0 hd0 hdb).eventually_le_atBot 0⟩
  · push Not at ha0
    have hdiff : 0 < b - a := sub_pos.mpr (lt_of_le_of_ne hab ha0.2)
    have hpos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0.1)
    have hc : ContinuousAt
        (fun t : ℝ ↦ Real.log ((a + t * (d - a)) / (b - (a + t * (d - a)))) * (d - a)) 0 :=
      (((continuousAt_const.add (continuousAt_id.mul continuousAt_const)).div
        (continuousAt_const.sub (continuousAt_const.add (continuousAt_id.mul continuousAt_const)))
        (by simpa using hdiff.ne')).log (by simpa using (div_pos hpos hdiff).ne')).mul
        continuousAt_const
    let L := Real.log ((a + 0 * (d - a)) / (b - (a + 0 * (d - a)))) * (d - a)
    exact ⟨L + 1, (hc.continuousWithinAt.tendsto.eventually
      (Iio_mem_nhds (by linarith))).mono fun _ ht ↦ ht.le⟩

/-- Boundary steepness of `fermiDiracGrad p α`: the directional derivative along `q₁ - q₀` tends
to `-∞` as `q₀ + t • (q₁ - q₀)` approaches `q₀ ∈ frontier (cvarBox p α)` from `q₁ ∈ interior`. -/
theorem tendsto_inner_fermiDiracGrad_nhdsGT {n : ℕ} {p : Fin n → ℝ} {α : ℝ}
    {q₀ q₁ : EuclideanSpace ℝ (Fin n)} (hq₀ : q₀ ∈ frontier (cvarBox p α))
    (hq₁ : q₁ ∈ interior (cvarBox p α)) :
    Tendsto (fun t : ℝ ↦ ⟪fermiDiracGrad p α (q₀ + t • (q₁ - q₀)), q₁ - q₀⟫_ℝ)
      (𝓝[>] 0) atBot := by
  have hmem := mem_cvarBox_iff.mp ((isClosed_cvarBox p α).frontier_subset hq₀)
  have hnotint := hq₀.2; rw [interior_cvarBox] at hq₁ hnotint
  simp only [Set.mem_ofPred_eq, not_forall, not_and_or, not_lt] at hnotint
  obtain ⟨i₀, hi₀⟩ := hnotint
  have hbd : q₀ i₀ = 0 ∨ q₀ i₀ = p i₀ / (1 - α) :=
    hi₀.elim (fun h ↦ Or.inl (le_antisymm h (hmem i₀).1))
      fun h ↦ Or.inr (le_antisymm (hmem i₀).2 h)
  have hmain := tendsto_coord_grad_nhdsGT_atBot hbd (hq₁ i₀).1 (hq₁ i₀).2
  choose C hC using fun i ↦
    eventually_coord_grad_le_nhdsGT (hmem i).1 (hmem i).2 (hq₁ i).1 (hq₁ i).2
  have hrest : ∀ᶠ t : ℝ in 𝓝[>] 0,
      ∑ i ∈ Finset.univ.erase i₀, Real.log ((q₀ i + t * (q₁ i - q₀ i)) /
          (p i / (1 - α) - (q₀ i + t * (q₁ i - q₀ i)))) * (q₁ i - q₀ i) ≤
      ∑ i ∈ Finset.univ.erase i₀, C i :=
    ((Filter.eventually_all_finset (Finset.univ.erase i₀)).mpr fun i _ ↦ hC i).mono
      fun _ ht ↦ Finset.sum_le_sum ht
  refine tendsto_atBot_mono' (𝓝[>] 0) (hrest.mono fun t ht ↦ ?_)
    (hmain.atBot_add (tendsto_const_nhds (x := ∑ i ∈ Finset.univ.erase i₀, C i)))
  have hinner : ⟪fermiDiracGrad p α (q₀ + t • (q₁ - q₀)), q₁ - q₀⟫_ℝ =
      ∑ i : Fin n, Real.log ((q₀ i + t * (q₁ i - q₀ i)) /
          (p i / (1 - α) - (q₀ i + t * (q₁ i - q₀ i)))) * (q₁ i - q₀ i) := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, fermiDiracGrad_apply,
      PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  dsimp only; rw [hinner, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]; linarith

/-- On `interior (cvarBox p α)`, `fun z ↦ (fermiDiracEReal p α z).toReal` has gradient
`fermiDiracGrad p α r`. -/
theorem hasGradientAt_fermiDiracEReal_toReal {n : ℕ} {p : Fin n → ℝ} {α : ℝ}
    {r : EuclideanSpace ℝ (Fin n)} (hr : r ∈ interior (cvarBox p α)) :
    HasGradientAt (fun z ↦ (fermiDiracEReal p α z).toReal) (fermiDiracGrad p α r) r := by
  refine (hasGradientAt_fermiDiracEntropy hr).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_interior.mem_nhds hr] with z hz
  rw [fermiDiracEReal_of_mem (interior_subset hz), EReal.toReal_coe]

/-- On `interior (cvarBox p α)`, `gradient (fun z ↦ (fermiDiracEReal p α z).toReal) r` equals
`fermiDiracGrad p α r`. -/
theorem gradient_fermiDiracEReal_toReal {n : ℕ} {p : Fin n → ℝ} {α : ℝ}
    {r : EuclideanSpace ℝ (Fin n)} (hr : r ∈ interior (cvarBox p α)) :
    gradient (fun z ↦ (fermiDiracEReal p α z).toReal) r = fermiDiracGrad p α r :=
  (hasGradientAt_fermiDiracEReal_toReal hr).gradient

/-- The epigraph of `fermiDiracEReal p α` is convex. -/
theorem convex_epigraph_fermiDiracEReal {n : ℕ} (p : Fin n → ℝ) (α : ℝ) :
    Convex ℝ {z : EuclideanSpace ℝ (Fin n) × ℝ | fermiDiracEReal p α z.1 ≤ (z.2 : EReal)} := by
  intro z₁ hz₁ z₂ hz₂ a b ha hb hab
  simp only [Set.mem_ofPred_eq] at hz₁ hz₂ ⊢
  have hmem₁ : z₁.1 ∈ cvarBox p α := by_contra fun h ↦ by
    rw [fermiDiracEReal_of_notMem h] at hz₁; exact EReal.coe_ne_top z₁.2 (top_le_iff.mp hz₁)
  have hmem₂ : z₂.1 ∈ cvarBox p α := by_contra fun h ↦ by
    rw [fermiDiracEReal_of_notMem h] at hz₂; exact EReal.coe_ne_top z₂.2 (top_le_iff.mp hz₂)
  rw [fermiDiracEReal_of_mem hmem₁, EReal.coe_le_coe_iff] at hz₁
  rw [fermiDiracEReal_of_mem hmem₂, EReal.coe_le_coe_iff] at hz₂
  have hconv := (convexOn_fermiDiracEntropy p α).2 hmem₁ hmem₂ ha hb hab
  simp only [smul_eq_mul] at hconv
  change fermiDiracEReal p α (a • z₁.1 + b • z₂.1) ≤ ((a * z₁.2 + b * z₂.2 : ℝ) : EReal)
  rw [fermiDiracEReal_of_mem (convex_cvarBox p α hmem₁ hmem₂ ha hb hab), EReal.coe_le_coe_iff]
  nlinarith

/-- The extended-real generalized Fermi–Dirac entropy `fermiDiracEReal p α` is Legendre on
`cvarBox p α` in the sense of Section 2.1 of `arXiv:2606.11515`. -/
theorem isPaperLegendre_fermiDiracEReal {n : ℕ} {p : Fin n → ℝ} {α : ℝ}
    (hp : IsPositiveProbVec p) (hα : α ∈ Set.Ioo 0 1) :
    IsPaperLegendre (cvarBox p α) (fermiDiracEReal p α) := by
  rw [isPaperLegendre_def]
  have hpint := cvarEnvelopeInt_subset_interior_cvarBox p α (probVec_mem_cvarEnvelopeInt hp hα)
  have heq_box : EqOn (fun q ↦ (fermiDiracEReal p α q).toReal) (fermiDiracEntropy p α)
      (cvarBox p α) := fun q hq ↦ by dsimp only; rw [fermiDiracEReal_of_mem hq, EReal.toReal_coe]
  refine ⟨isClosed_cvarBox p α, convex_cvarBox p α, ⟨WithLp.toLp 2 p, hpint⟩,
    convex_epigraph_fermiDiracEReal p α, fun q hq ↦ fermiDiracEReal_of_notMem hq, fun q hq ↦ ?_,
    (continuousOn_fermiDiracEntropy p α).congr heq_box,
    (contDiffOn_fermiDiracEntropy p α).congr (heq_box.mono interior_subset),
    fun q₀ hq₀ q₁ hq₁ ↦ ?_, ?_⟩
  · rw [fermiDiracEReal_of_mem hq]; exact ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _⟩
  · refine (tendsto_inner_fermiDiracGrad_nhdsGT hq₀ hq₁).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    rw [gradient_fermiDiracEReal_toReal
      (fermiDirac_line_mem_interior ((isClosed_cvarBox p α).frontier_subset hq₀) hq₁ ht)]
  · refine ⟨(convex_cvarBox p α).interior, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
    have hcomb := (convex_cvarBox p α).interior hx hy ha.le hb.le hab
    rw [heq_box (interior_subset hcomb), heq_box (interior_subset hx),
      heq_box (interior_subset hy)]
    exact (strictConvexOn_fermiDiracEntropy p α).2 (interior_subset hx) (interior_subset hy)
      hxy ha hb hab

/-- Tangent-residual identity for `fermiDiracDiv p α q r`. -/
theorem fermiDiracDiv_eq_tangent {n : ℕ} {p : Fin n → ℝ} {α : ℝ}
    {q r : EuclideanSpace ℝ (Fin n)} (hq : q ∈ cvarBox p α) (hr : r ∈ interior (cvarBox p α)) :
    fermiDiracDiv p α q r =
      fermiDiracEntropy p α q - fermiDiracEntropy p α r - ⟪fermiDiracGrad p α r, q - r⟫_ℝ := by
  rw [mem_cvarBox_iff] at hq; rw [interior_cvarBox] at hr
  rw [fermiDiracDiv_def, fermiDiracEntropy_def, fermiDiracEntropy_def, PiLp.inner_apply,
    show ∑ i : Fin n, fermiDiracDivComp (p i / (1 - α)) (q i) (r i) = ∑ i : Fin n,
      (fermiDiracComp (p i / (1 - α)) (q i) - fermiDiracComp (p i / (1 - α)) (r i) -
        Real.log (r i / (p i / (1 - α) - r i)) * (q i - r i)) from
      Finset.sum_congr rfl fun i _ ↦ fermiDiracDivComp_eq_tangent (hq i) (hr i),
    Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  congr 1; exact Finset.sum_congr rfl fun i _ ↦ by
    simp only [RCLike.inner_apply, conj_trivial, fermiDiracGrad_apply, PiLp.sub_apply]; ring

/-- Nonnegativity of `fermiDiracDiv p α q r` on `cvarBox p α × interior (cvarBox p α)`. -/
theorem fermiDiracDiv_nonneg {n : ℕ} {p : Fin n → ℝ} {α : ℝ}
    {q r : EuclideanSpace ℝ (Fin n)} (hq : q ∈ cvarBox p α) (hr : r ∈ interior (cvarBox p α)) :
    0 ≤ fermiDiracDiv p α q r := by
  rw [mem_cvarBox_iff] at hq; rw [interior_cvarBox] at hr; rw [fermiDiracDiv_def]
  exact Finset.sum_nonneg fun i _ ↦ fermiDiracDivComp_nonneg (hq i) (hr i)

/-- Definiteness of `fermiDiracDiv p α q r` on `cvarBox p α × interior (cvarBox p α)`. -/
theorem fermiDiracDiv_eq_zero_iff {n : ℕ} {p : Fin n → ℝ} {α : ℝ}
    {q r : EuclideanSpace ℝ (Fin n)} (hq : q ∈ cvarBox p α) (hr : r ∈ interior (cvarBox p α)) :
    fermiDiracDiv p α q r = 0 ↔ q = r := by
  rw [mem_cvarBox_iff] at hq; rw [interior_cvarBox] at hr
  rw [fermiDiracDiv_def, Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
    fermiDiracDivComp_nonneg (hq i) (hr i)]
  refine ⟨fun h ↦ PiLp.ext fun i ↦
      (fermiDiracDivComp_eq_zero_iff (hq i) (hr i)).mp (h i (Finset.mem_univ i)), ?_⟩
  rintro rfl i _; exact (fermiDiracDivComp_eq_zero_iff (hq i) (hr i)).mpr rfl

/-- Three-point identity for `fermiDiracDiv`. -/
theorem fermiDiracDiv_three_point {n : ℕ} {p : Fin n → ℝ} {α : ℝ}
    {q r s : EuclideanSpace ℝ (Fin n)} (hq : q ∈ cvarBox p α)
    (hr : r ∈ interior (cvarBox p α)) (hs : s ∈ interior (cvarBox p α)) :
    fermiDiracDiv p α q r =
      fermiDiracDiv p α q s + fermiDiracDiv p α s r +
        ⟪fermiDiracGrad p α s - fermiDiracGrad p α r, q - s⟫_ℝ := by
  rw [fermiDiracDiv_eq_tangent hq hr, fermiDiracDiv_eq_tangent hq hs,
    fermiDiracDiv_eq_tangent (interior_subset hs) hr, inner_sub_left,
    show q - r = (q - s) + (s - r) by abel, inner_add_right]
  ring

/-- Identification of `Optimization.erealBregmanDiv (fermiDiracEReal p α)` with
`fermiDiracDiv`. -/
theorem erealBregmanDiv_fermiDirac_eq {n : ℕ} {p : Fin n → ℝ} {α : ℝ}
    {q r : EuclideanSpace ℝ (Fin n)} (hq : q ∈ cvarBox p α) (hr : r ∈ interior (cvarBox p α)) :
    Optimization.erealBregmanDiv (fermiDiracEReal p α) q r = fermiDiracDiv p α q r := by
  have hgrad := hasGradientAt_fermiDiracEReal_toReal hr
  rw [Optimization.erealBregmanDiv_eq_inner hgrad.differentiableAt q, hgrad.gradient,
    fermiDiracEReal_of_mem hq, fermiDiracEReal_of_mem (interior_subset hr),
    EReal.toReal_coe, EReal.toReal_coe, fermiDiracDiv_eq_tangent hq hr]

/-- Identification of `bregmanDivEReal (cvarBox p α) (fermiDiracEReal p α)` with
`(fermiDiracDiv p α q r : EReal)` (eq. `eq:Bregman_div_formula`). -/
theorem bregmanDivEReal_fermiDirac_eq {n : ℕ} {p : Fin n → ℝ} {α : ℝ}
    {q r : EuclideanSpace ℝ (Fin n)} (hq : q ∈ cvarBox p α) (hr : r ∈ interior (cvarBox p α)) :
    bregmanDivEReal (cvarBox p α) (fermiDiracEReal p α) q r =
      (fermiDiracDiv p α q r : EReal) := by
  rw [bregmanDivEReal_of_mem hq hr, erealBregmanDiv_fermiDirac_eq hq hr]

/-- `fermiDiracEReal p α` belongs to `VariationalAnalysis.InGamma0`. -/
theorem fermiDiracEReal_inGamma0 {n : ℕ} {p : Fin n → ℝ} {α : ℝ}
    (hp : IsPositiveProbVec p) (hα : α ∈ Set.Ioo 0 1) :
    VariationalAnalysis.InGamma0 (fermiDiracEReal p α) := by
  rw [VariationalAnalysis.inGamma0_iff]
  have hpbox : WithLp.toLp 2 p ∈ cvarBox p α := cvarEnvelope_subset_cvarBox p α
    (cvarEnvelopeInt_subset_cvarEnvelope p α (probVec_mem_cvarEnvelopeInt hp hα))
  refine ⟨VariationalAnalysis.isProperPotential_iff.mpr ⟨fun x ↦ ?_,
    ⟨WithLp.toLp 2 p, by rw [fermiDiracEReal_of_mem hpbox]; exact EReal.coe_ne_top _⟩⟩,
    ?_, convex_epigraph_fermiDiracEReal p α⟩
  · by_cases hx : x ∈ cvarBox p α
    · rw [fermiDiracEReal_of_mem hx]; exact EReal.coe_ne_bot _
    · rw [fermiDiracEReal_of_notMem hx]; exact top_ne_bot
  · intro x y hy
    by_cases hx : x ∈ cvarBox p α
    · rw [fermiDiracEReal_of_mem hx] at hy
      obtain ⟨r, hry, hrx⟩ := EReal.exists_between_coe_real hy
      filter_upwards [(isOpen_lt continuous_const (continuous_fermiDiracEntropy p α)).mem_nhds
        (EReal.coe_lt_coe_iff.mp hrx)] with z hz
      by_cases hzb : z ∈ cvarBox p α
      · rw [fermiDiracEReal_of_mem hzb]; exact hry.trans (EReal.coe_lt_coe_iff.mpr hz)
      · rw [fermiDiracEReal_of_notMem hzb]; exact hy.trans_le le_top
    · filter_upwards [(isClosed_cvarBox p α).isOpen_compl.mem_nhds hx] with z hz
      rw [fermiDiracEReal_of_notMem hz]; exact fermiDiracEReal_of_notMem hx ▸ hy

/-- `fermiDiracEReal p α` is supercoercive because its effective domain `cvarBox p α` is
compact. -/
theorem fermiDiracEReal_isSupercoercive {n : ℕ} (p : Fin n → ℝ) (α : ℝ) :
    VariationalAnalysis.IsSupercoercive (fermiDiracEReal p α) := by
  rw [VariationalAnalysis.isSupercoercive_iff]
  obtain ⟨R, hR⟩ := (isCompact_cvarBox p α).isBounded.subset_ball 0
  refine fun M ↦ ⟨max R 0, fun x hx ↦ ?_⟩
  have hnot : x ∉ cvarBox p α := fun hmem ↦ by
    have hlt : ‖x‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hR hmem
    linarith [le_max_left R 0]
  rw [fermiDiracEReal_of_notMem hnot]; exact le_top

/-- `fermiDiracEReal p α` is Legendre in the canonical sense of
`VariationalAnalysis.IsLegendre`. -/
theorem fermiDiracEReal_isLegendre {n : ℕ} {p : Fin n → ℝ} {α : ℝ}
    (hp : IsPositiveProbVec p) (hα : α ∈ Set.Ioo 0 1) :
    VariationalAnalysis.IsLegendre (fermiDiracEReal p α) := by
  have hg0 := fermiDiracEReal_inGamma0 hp hα
  have hpint := cvarEnvelopeInt_subset_interior_cvarBox p α (probVec_mem_cvarEnvelopeInt hp hα)
  have hsub_empty : ∀ x ∉ interior (cvarBox p α),
      TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) (fermiDiracEReal p α) x =
        ∅ := by
    intro x hx
    by_cases hxb : x ∈ cvarBox p α
    · have hfr : x ∈ frontier (cvarBox p α) :=
        ⟨(isClosed_cvarBox p α).closure_eq.symm ▸ subset_closure hxb, hx⟩
      rw [Set.eq_empty_iff_forall_notMem]; intro g hg
      have hsub_le : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ⟪g, WithLp.toLp 2 p - x⟫_ℝ ≤
          ⟪fermiDiracGrad p α (x + t • (WithLp.toLp 2 p - x)), WithLp.toLp 2 p - x⟫_ℝ := by
        intro t ht; set y := x + t • (WithLp.toLp 2 p - x)
        have hyint := fermiDirac_line_mem_interior hxb hpint ht
        have h1 : fermiDiracEntropy p α x + ⟪g, y - x⟫_ℝ ≤ fermiDiracEntropy p α y := by
          have hm := TauCeti.add_le_of_mem_subdifferential
            (innerₗ (EuclideanSpace ℝ (Fin n))) hg y
          rw [fermiDiracEReal_of_mem hxb, fermiDiracEReal_of_mem (interior_subset hyint)] at hm
          simpa [innerₗ_apply_apply, real_inner_comm] using
            (by exact_mod_cast hm : fermiDiracEntropy p α x + ⟪y - x, g⟫_ℝ ≤
              fermiDiracEntropy p α y)
        have h2 := fermiDiracDiv_nonneg hxb hyint
        rw [fermiDiracDiv_eq_tangent hxb hyint] at h2
        rw [show y - x = t • (WithLp.toLp 2 p - x) by simp [y], inner_smul_right] at h1
        rw [show x - y = -(t • (WithLp.toLp 2 p - x)) by simp [y],
          inner_neg_right, inner_smul_right] at h2
        exact le_of_mul_le_mul_left (by linarith) ht.1
      obtain ⟨t, htlt, htIoo⟩ :=
        ((tendsto_inner_fermiDiracGrad_nhdsGT hfr hpint).eventually_lt_atBot
          (⟪g, WithLp.toLp 2 p - x⟫_ℝ)).and (Ioo_mem_nhdsGT zero_lt_one) |>.exists
      exact not_lt_of_ge (hsub_le t htIoo) htlt
    · exact TauCeti.subdifferential_eq_empty_of_eq_top
        (B := innerₗ (EuclideanSpace ℝ (Fin n))) (fermiDiracEReal_of_notMem hxb)
  have hsub_int : ∀ x ∈ interior (cvarBox p α),
      TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) (fermiDiracEReal p α) x ⊆
        {fermiDiracGrad p α x} := by
    intro x hx g hg; rw [Set.mem_singleton_iff]
    have hgrad := hasGradientAt_fermiDiracEReal_toReal hx
    have hle : ∀ v : EuclideanSpace ℝ (Fin n), ⟪g, v⟫_ℝ ≤ ⟪fermiDiracGrad p α x, v⟫_ℝ := by
      intro v
      have hline : HasDerivAt (fun t : ℝ ↦ x + t • v) v (0 : ℝ) := by
        simpa [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x
      have hgrad0 : HasFDerivAt (fun z ↦ (fermiDiracEReal p α z).toReal)
          (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (fermiDiracGrad p α x))
          (x + (0 : ℝ) • v) := by simpa using hgrad.hasFDerivAt
      have hslope : Tendsto (fun t : ℝ ↦
          slope (fun s ↦ (fermiDiracEReal p α (x + s • v)).toReal) 0 t)
          (𝓝[>] 0) (𝓝 ⟪fermiDiracGrad p α x, v⟫_ℝ) := by
        have hs := (hasDerivAt_iff_tendsto_slope.mp
          (hgrad0.comp_hasDerivAt (0 : ℝ) hline)).mono_left
          (nhdsWithin_mono (0 : ℝ) (s := Set.Ioi (0 : ℝ)) fun _ ht ↦
            Set.mem_compl_singleton_iff.mpr (Set.mem_Ioi.mp ht).ne')
        simpa [Function.comp_def, InnerProductSpace.toDual_apply_apply] using hs
      have hge : ∀ᶠ t : ℝ in 𝓝[>] 0, ⟪g, v⟫_ℝ ≤
          slope (fun s ↦ (fermiDiracEReal p α (x + s • v)).toReal) 0 t := by
        have hmem_nhds : ∀ᶠ t : ℝ in 𝓝[>] 0, x + t • v ∈ interior (cvarBox p α) :=
          (continuousAt_const.add (continuousAt_id.smul
            continuousAt_const)).continuousWithinAt.tendsto.eventually
            (isOpen_interior.mem_nhds (by simpa using hx))
        filter_upwards [hmem_nhds, self_mem_nhdsWithin] with t ht (ht0 : 0 < t)
        have h1 := TauCeti.add_le_of_mem_subdifferential
          (innerₗ (EuclideanSpace ℝ (Fin n))) hg (x + t • v)
        rw [fermiDiracEReal_of_mem (interior_subset hx),
          fermiDiracEReal_of_mem (interior_subset ht), ← EReal.coe_add, EReal.coe_le_coe_iff,
          innerₗ_apply_apply, add_sub_cancel_left, real_inner_comm, inner_smul_right] at h1
        rw [slope_def_field, sub_zero, zero_smul, add_zero,
          fermiDiracEReal_of_mem (interior_subset ht),
          fermiDiracEReal_of_mem (interior_subset hx), EReal.toReal_coe, EReal.toReal_coe,
          le_div_iff₀ ht0]
        linarith
      exact ge_of_tendsto hslope hge
    have hnorm : ‖g - fermiDiracGrad p α x‖ ^ 2 ≤ 0 := by
      rw [← real_inner_self_eq_norm_sq, inner_sub_left]; linarith [hle (g - fermiDiracGrad p α x)]
    exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (g - fermiDiracGrad p α x)]))
  rw [VariationalAnalysis.isLegendre_iff]
  refine ⟨hg0.isEssentiallySmooth_iff_isAtMostSingleValued_subdifferential.mpr ?_,
    hg0.isEssentiallyStrictlyConvex_iff_isSetStrictlyMonotone_subdifferential.mpr
      (hg0.isSetStrictlyMonotone_subdifferential_iff_forall_strictConvexOn.mpr ?_)⟩
  · intro x g₁ hg₁ g₂ hg₂
    by_cases hx : x ∈ interior (cvarBox p α)
    · rw [Set.mem_singleton_iff.mp (hsub_int x hx hg₁),
        Set.mem_singleton_iff.mp (hsub_int x hx hg₂)]
    · rw [hsub_empty x hx] at hg₁; exact hg₁.elim
  · intro s hs_conv hs_sub
    have hsub_box : s ⊆ cvarBox p α := fun x hx ↦ by
      have hne : (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
          (fermiDiracEReal p α) x).Nonempty := hs_sub hx
      by_contra hnot
      rw [hsub_empty x (fun hi ↦ hnot (interior_subset hi))] at hne
      exact Set.not_nonempty_empty hne
    refine ⟨hs_conv, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
    have hcomb := hsub_box (hs_conv hx hy ha.le hb.le hab); dsimp only
    rw [fermiDiracEReal_of_mem hcomb, fermiDiracEReal_of_mem (hsub_box hx),
      fermiDiracEReal_of_mem (hsub_box hy), EReal.toReal_coe, EReal.toReal_coe, EReal.toReal_coe]
    exact (strictConvexOn_fermiDiracEntropy p α).2 (hsub_box hx) (hsub_box hy) hxy ha hb hab

/-! ### Discrete Probability Measures and Generalized Pinsker's Inequality (`lem:gen-pinsker`) -/

/-- Discrete measure on `Fin n` with point masses given by the coordinates of `q`. -/
noncomputable def probMeasureOfVec {n : ℕ} (q : EuclideanSpace ℝ (Fin n)) : Measure (Fin n) :=
  Measure.sum (fun i : Fin n ↦ ENNReal.ofReal (q i) • Measure.dirac i)

/-- Definitional unfolding of `probMeasureOfVec`. -/
theorem probMeasureOfVec_def {n : ℕ} (q : EuclideanSpace ℝ (Fin n)) :
    probMeasureOfVec q =
      Measure.sum (fun i : Fin n ↦ ENNReal.ofReal (q i) • Measure.dirac i) := by rfl

/-- Evaluation of `probMeasureOfVec q` on any subset `s : Set (Fin n)`. -/
theorem probMeasureOfVec_apply {n : ℕ} (q : EuclideanSpace ℝ (Fin n)) (s : Set (Fin n)) :
    probMeasureOfVec q s = ∑ i : Fin n, s.indicator (fun j ↦ ENNReal.ofReal (q j)) i := by
  rw [probMeasureOfVec_def, Measure.sum_apply_of_countable, tsum_fintype]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_apply, Measure.dirac_apply' i MeasurableSet.of_discrete]
  by_cases hi : i ∈ s <;> simp [hi]

/-- Point mass of `probMeasureOfVec q` at `{i}`. -/
@[simp] theorem probMeasureOfVec_singleton {n : ℕ} (q : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    probMeasureOfVec q {i} = ENNReal.ofReal (q i) := by simp [probMeasureOfVec_apply]

/-- Real point mass of `probMeasureOfVec q` at `{i}` when `0 ≤ q i`. -/
theorem probMeasureOfVec_real_singleton {n : ℕ} {q : EuclideanSpace ℝ (Fin n)} {i : Fin n}
    (hq : 0 ≤ q i) : (probMeasureOfVec q).real {i} = q i := by
  rw [Measure.real, probMeasureOfVec_singleton, ENNReal.toReal_ofReal hq]

/-- `probMeasureOfVec q` is a probability measure whenever `q ≥ 0` and `∑ i, q i = 1`. -/
theorem isProbabilityMeasure_probMeasureOfVec {n : ℕ} {q : EuclideanSpace ℝ (Fin n)}
    (hq0 : ∀ i, 0 ≤ q i) (hq1 : ∑ i : Fin n, q i = 1) :
    IsProbabilityMeasure (probMeasureOfVec q) := ⟨by
  rw [probMeasureOfVec_apply]; simp only [Set.indicator_univ]
  rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ hq0 i, hq1, ENNReal.ofReal_one]⟩

/-- Integration against `probMeasureOfVec q` equals the weighted sum `∑ i, q i * f i`. -/
theorem integral_probMeasureOfVec {n : ℕ} {q : EuclideanSpace ℝ (Fin n)}
    (hq0 : ∀ i, 0 ≤ q i) (hq1 : ∑ i : Fin n, q i = 1) (f : Fin n → ℝ) :
    ∫ i, f i ∂(probMeasureOfVec q) = ∑ i : Fin n, q i * f i := by
  have : IsProbabilityMeasure (probMeasureOfVec q) := isProbabilityMeasure_probMeasureOfVec hq0 hq1
  rw [integral_fintype Integrable.of_finite]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [probMeasureOfVec_real_singleton (hq0 i), smul_eq_mul]

/-- The generalized Fermi–Dirac divergence dominates the finite KL divergence on
`cvarEnvelope p α × cvarEnvelopeInt p α` (first inequality of `lem:gen-pinsker`). -/
theorem klDivFinite_le_fermiDiracDiv {n : ℕ} {p : Fin n → ℝ} {α : ℝ}
    {q r : EuclideanSpace ℝ (Fin n)} (hq : q ∈ cvarEnvelope p α) (hr : r ∈ cvarEnvelopeInt p α) :
    klDivFinite q r ≤ fermiDiracDiv p α q r := by
  rw [mem_cvarEnvelope_iff] at hq; rw [mem_cvarEnvelopeInt_iff] at hr
  have hterm : ∀ i : Fin n,
      (p i / (1 - α) - r i) * klFun ((p i / (1 - α) - q i) / (p i / (1 - α) - r i)) =
        (p i / (1 - α) - q i) *
          Real.log ((p i / (1 - α) - q i) / (p i / (1 - α) - r i)) + q i - r i := fun i ↦ by
    rw [klFun_apply]; field_simp [(sub_pos.mpr (hr.1 i).2).ne']; ring
  have hdiff : fermiDiracDiv p α q r - klDivFinite q r =
      ∑ i : Fin n, (p i / (1 - α) - r i) *
        klFun ((p i / (1 - α) - q i) / (p i / (1 - α) - r i)) := by
    rw [fermiDiracDiv_def, klDivFinite_def, ← Finset.sum_sub_distrib,
      Finset.sum_congr rfl fun i _ ↦ hterm i]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, hq.2, hr.2,
      fermiDiracDivComp_apply]; ring
  have hnn : 0 ≤ ∑ i : Fin n, (p i / (1 - α) - r i) *
      klFun ((p i / (1 - α) - q i) / (p i / (1 - α) - r i)) :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (sub_pos.mpr (hr.1 i).2).le
      (klFun_nonneg (div_nonneg (sub_nonneg.mpr (hq.1 i).2) (sub_pos.mpr (hr.1 i).2).le))
  linarith

/-- Identification of `InformationTheory.klDiv` on discrete probability measures with
`klDivFinite`. -/
theorem klDiv_probMeasureOfVec_eq {n : ℕ} {q r : EuclideanSpace ℝ (Fin n)}
    (hq0 : ∀ i, 0 ≤ q i) (hq1 : ∑ i : Fin n, q i = 1)
    (hr0 : ∀ i, 0 < r i) (hr1 : ∑ i : Fin n, r i = 1) :
    klDiv (probMeasureOfVec q) (probMeasureOfVec r) = ENNReal.ofReal (klDivFinite q r) := by
  have : IsProbabilityMeasure (probMeasureOfVec q) := isProbabilityMeasure_probMeasureOfVec hq0 hq1
  have : IsProbabilityMeasure (probMeasureOfVec r) :=
    isProbabilityMeasure_probMeasureOfVec (fun i ↦ (hr0 i).le) hr1
  have hpos : ∀ i : Fin n, probMeasureOfVec r {i} ≠ 0 := fun i ↦ by
    rw [probMeasureOfVec_singleton]; exact (ENNReal.ofReal_pos.mpr (hr0 i)).ne'
  rw [TauCeti.klDiv_eq_ofReal_sum_log_singleton hpos, klDivFinite_def]; congr 1
  rw [add_sub_assoc, show (probMeasureOfVec r).real Set.univ - (probMeasureOfVec q).real Set.univ
      = 0 by simp [Measure.real, measure_univ], add_zero]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [probMeasureOfVec_real_singleton (hq0 i), probMeasureOfVec_real_singleton (hr0 i).le]

/-- Classical finite Pinsker's inequality via `TauCeti.etvDist_sq_le_two_mul_klDiv`
(second inequality of `lem:gen-pinsker`). -/
theorem half_sq_l1Norm_le_klDivFinite {n : ℕ} {q r : EuclideanSpace ℝ (Fin n)}
    (hq0 : ∀ i, 0 ≤ q i) (hq1 : ∑ i : Fin n, q i = 1)
    (hr0 : ∀ i, 0 < r i) (hr1 : ∑ i : Fin n, r i = 1) :
    (1 / 2 : ℝ) * (l1Norm (q - r)) ^ 2 ≤ klDivFinite q r := by
  classical
  have : IsProbabilityMeasure (probMeasureOfVec q) := isProbabilityMeasure_probMeasureOfVec hq0 hq1
  have : IsProbabilityMeasure (probMeasureOfVec r) :=
    isProbabilityMeasure_probMeasureOfVec (fun i ↦ (hr0 i).le) hr1
  let A : Set (Fin n) := {i | r i ≤ q i}
  let sA : Finset (Fin n) := Finset.univ.filter (fun i ↦ r i ≤ q i)
  have hl1_eq : l1Norm (q - r) = 2 * ∑ i ∈ sA, (q i - r i) := by
    rw [l1Norm_apply, ← Finset.sum_add_sum_compl sA]
    have hpos : ∑ i ∈ sA, |(q - r) i| = ∑ i ∈ sA, (q i - r i) := Finset.sum_congr rfl fun i hi ↦
      by simp [abs_of_nonneg (sub_nonneg.mpr (Finset.mem_filter.mp hi).2)]
    have hneg : ∑ i ∈ sAᶜ, |(q - r) i| = ∑ i ∈ sAᶜ, (r i - q i) := Finset.sum_congr rfl fun i hi ↦
      by simp [abs_of_neg (sub_neg.mpr (not_le.mp fun hle ↦
        (Finset.mem_compl.mp hi) (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hle⟩)))]
    have h0 : ∑ i : Fin n, (q i - r i) = 0 := by rw [Finset.sum_sub_distrib, hq1, hr1, sub_self]
    rw [← Finset.sum_add_sum_compl sA] at h0
    have hns : ∑ i ∈ sAᶜ, (q i - r i) = -(∑ i ∈ sAᶜ, (r i - q i)) := by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    linarith
  have hmeas_A : ∀ (u : EuclideanSpace ℝ (Fin n)), (∀ i, 0 ≤ u i) →
      probMeasureOfVec u A = ENNReal.ofReal (∑ i ∈ sA, u i) := fun u hu ↦ by
    rw [probMeasureOfVec_apply, ENNReal.ofReal_sum_of_nonneg fun i _ ↦ hu i]
    simp only [Set.indicator_apply]; rw [← Finset.sum_filter]; rfl
  have hsub_meas : probMeasureOfVec q A - probMeasureOfVec r A =
      ENNReal.ofReal (∑ i ∈ sA, (q i - r i)) := by
    rw [hmeas_A q hq0, hmeas_A r fun i ↦ (hr0 i).le,
      ← ENNReal.ofReal_sub _ (Finset.sum_nonneg fun i _ ↦ (hr0 i).le), Finset.sum_sub_distrib]
  have htv_ge : ENNReal.ofReal (l1Norm (q - r)) ≤
      etvDist (probMeasureOfVec q) (probMeasureOfVec r) := by
    rw [MeasureTheory.etvDist_eq_two_mul_iSup_sub (by simp [measure_univ])]
    calc ENNReal.ofReal (l1Norm (q - r))
        = 2 * (probMeasureOfVec q A - probMeasureOfVec r A) := by
          rw [hl1_eq, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat, hsub_meas]
      _ ≤ 2 * ⨆ (B : Set (Fin n)) (_ : MeasurableSet B),
            probMeasureOfVec q B - probMeasureOfVec r B :=
          mul_le_mul_of_nonneg_left (le_iSup₂_of_le A MeasurableSet.of_discrete le_rfl)
            (by positivity)
  have hkl_nonneg : 0 ≤ klDivFinite q r := by
    have hkl_eq : klDivFinite q r = ∑ i : Fin n, r i * klFun (q i / r i) := by
      rw [klDivFinite_def, Finset.sum_congr rfl fun i _ ↦ (by
        rw [klFun_apply]; field_simp [(hr0 i).ne']; ring :
          q i * Real.log (q i / r i) = r i * klFun (q i / r i) + q i - r i)]
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, hq1, hr1]; ring
    exact hkl_eq ▸ Finset.sum_nonneg fun i _ ↦
      mul_nonneg (hr0 i).le (klFun_nonneg (div_nonneg (hq0 i) (hr0 i).le))
  have hl1_nonneg : 0 ≤ l1Norm (q - r) :=
    l1Norm_apply (q - r) ▸ Finset.sum_nonneg fun i _ ↦ abs_nonneg _
  have hineq : ENNReal.ofReal ((l1Norm (q - r)) ^ 2) ≤ ENNReal.ofReal (2 * klDivFinite q r) :=
    calc ENNReal.ofReal ((l1Norm (q - r)) ^ 2)
        = (ENNReal.ofReal (l1Norm (q - r))) ^ 2 := by rw [sq, sq, ENNReal.ofReal_mul hl1_nonneg]
      _ ≤ etvDist (probMeasureOfVec q) (probMeasureOfVec r) ^ 2 := pow_le_pow_left' htv_ge 2
      _ ≤ 2 * klDiv (probMeasureOfVec q) (probMeasureOfVec r) :=
          TauCeti.etvDist_sq_le_two_mul_klDiv
      _ = ENNReal.ofReal (2 * klDivFinite q r) := by
          rw [klDiv_probMeasureOfVec_eq hq0 hq1 hr0 hr1, ENNReal.ofReal_mul (by norm_num),
            ENNReal.ofReal_ofNat]
  linarith [(ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hineq]

/-- **Generalized Pinsker's inequality** (`lem:gen-pinsker` of `arXiv:2606.11515`): for any
$q \in \mathcal{Q}$ and $r \in \mathrm{int}\,\mathcal{Q}$,
$\frac{1}{2} \|q - r\|_1^2 \le D_{\mathrm{KL}}(q, r) \le D_\psi(q, r)$. -/
theorem generalized_pinsker_chain {n : ℕ} {p : Fin n → ℝ} {α : ℝ}
    {q r : EuclideanSpace ℝ (Fin n)} (hq : q ∈ cvarEnvelope p α) (hr : r ∈ cvarEnvelopeInt p α) :
    (1 / 2 : ℝ) * (l1Norm (q - r)) ^ 2 ≤ klDivFinite q r ∧
      klDivFinite q r ≤ fermiDiracDiv p α q r := by
  have hq' := mem_cvarEnvelope_iff.mp hq; have hr' := mem_cvarEnvelopeInt_iff.mp hr
  exact ⟨half_sq_l1Norm_le_klDivFinite (fun i ↦ (hq'.1 i).1) hq'.2 (fun i ↦ (hr'.1 i).1) hr'.2,
    klDivFinite_le_fermiDiracDiv hq hr⟩

/-- Tangent strong-convexity form of Generalized Pinsker's inequality (`lem:gen-pinsker` of
`arXiv:2606.11515`): for any $q \in \mathcal{Q}$ and $r \in \mathrm{int}\,\mathcal{Q}$,
$\psi(q) \ge \psi(r) + \langle \nabla \psi(r), q - r \rangle + \frac{1}{2} \|q - r\|_1^2$. -/
theorem generalized_pinsker_tangent {n : ℕ} {p : Fin n → ℝ} {α : ℝ}
    {q r : EuclideanSpace ℝ (Fin n)} (hq : q ∈ cvarEnvelope p α) (hr : r ∈ cvarEnvelopeInt p α) :
    fermiDiracEntropy p α r + ⟪fermiDiracGrad p α r, q - r⟫_ℝ +
        (1 / 2 : ℝ) * (l1Norm (q - r)) ^ 2 ≤
      fermiDiracEntropy p α q := by
  have hchain := generalized_pinsker_chain hq hr
  have htan := fermiDiracDiv_eq_tangent (cvarEnvelope_subset_cvarBox p α hq)
    (cvarEnvelopeInt_subset_interior_cvarBox p α hr)
  linarith [hchain.1, hchain.2]

/-! ### Coherent Regret and CVaR Dual Representations (`eq:cvarregretdual`, `eq:cvardual2`) -/

/-- Attainment and supremum characterization of coherent regret `cvarRegret` over `cvarBox p α`
(`eq:cvarregretdual` of `arXiv:2606.11515`). -/
theorem isGreatest_discreteExpectation_cvarBox {n : ℕ} {p : Fin n → ℝ} {α : ℝ}
    (hp : ∀ i, 0 ≤ p i) (hα : α ∈ Set.Ioo 0 1) (X : Fin n → ℝ) :
    IsGreatest ((fun q ↦ discreteExpectation q X) '' cvarBox p α) (cvarRegret p α X) := by
  classical
  have h1α : 0 < 1 - α := sub_pos.mpr hα.2
  let qStar : EuclideanSpace ℝ (Fin n) :=
    WithLp.toLp 2 (fun i : Fin n ↦ if 0 ≤ X i then p i / (1 - α) else 0)
  have hqStar_mem : qStar ∈ cvarBox p α := mem_cvarBox_iff.mpr fun i ↦ by
    have hu : 0 ≤ p i / (1 - α) := div_nonneg (hp i) h1α.le
    dsimp only [qStar]; split_ifs <;> exact ⟨by positivity, by linarith⟩
  have hqStar_val : discreteExpectation qStar X = cvarRegret p α X := by
    rw [discreteExpectation_def, cvarRegret_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [qStar]; split_ifs with hX
    · rw [max_eq_left hX]; ring
    · rw [max_eq_right (le_of_not_ge hX)]; ring
  refine ⟨⟨qStar, hqStar_mem, hqStar_val⟩, ?_⟩
  rintro _ ⟨q, hq, rfl⟩
  dsimp only; rw [mem_cvarBox_iff] at hq
  rw [discreteExpectation_def, cvarRegret_def, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  calc q i * X i ≤ q i * max (X i) 0 := mul_le_mul_of_nonneg_left (le_max_left _ _) (hq i).1
    _ ≤ (p i / (1 - α)) * max (X i) 0 := mul_le_mul_of_nonneg_right (hq i).2 (le_max_right _ _)
    _ = (1 - α)⁻¹ * (p i * max (X i) 0) := by ring

/-- Dual representation of coherent regret:
`cvarRegret p α X = sSup ((fun q ↦ discreteExpectation q X) '' cvarBox p α)`
(`eq:cvarregretdual` of `arXiv:2606.11515`). -/
theorem cvarRegret_eq_sSup {n : ℕ} {p : Fin n → ℝ} {α : ℝ}
    (hp : ∀ i, 0 ≤ p i) (hα : α ∈ Set.Ioo 0 1) (X : Fin n → ℝ) :
    cvarRegret p α X = sSup ((fun q ↦ discreteExpectation q X) '' cvarBox p α) :=
  (isGreatest_discreteExpectation_cvarBox hp hα X).csSup_eq.symm

/-- Bridge identifying `cvarPrimalObj` with `ProbabilityTheory.rockafellarUryasevObj` for the
discrete probability measure `probMeasureOfVec (WithLp.toLp 2 p)`. -/
theorem cvarPrimalObj_eq_rockafellarUryasevObj {n : ℕ} {p : Fin n → ℝ} {α : ℝ}
    (hp : IsPositiveProbVec p) (X : Fin n → ℝ) (t : ℝ) :
    cvarPrimalObj p α X t =
      ProbabilityTheory.rockafellarUryasevObj
        ((probMeasureOfVec (WithLp.toLp 2 p)).map X) α t := by
  have hp' := isPositiveProbVec_iff.mp hp
  have : IsProbabilityMeasure (probMeasureOfVec (WithLp.toLp 2 p)) :=
    isProbabilityMeasure_probMeasureOfVec (fun i ↦ (hp'.1 i).le) hp'.2
  rw [cvarPrimalObj_apply, ProbabilityTheory.rockafellarUryasevObj_apply]; congr 2
  have hmeas : Measurable (fun x : ℝ ↦ max (x - t) 0) :=
    (measurable_id.sub measurable_const).max measurable_const
  rw [integral_map Measurable.of_discrete.aemeasurable hmeas.aestronglyMeasurable,
    integral_probMeasureOfVec (fun i ↦ (hp'.1 i).le) hp'.2]

/-- Bridge identifying `cvarPrimal p α X` with `ProbabilityTheory.rvExpectedShortfall` on the
discrete probability measure `probMeasureOfVec (WithLp.toLp 2 p)`, together with attainment of the
Rockafellar–Uryasev minimum (`eq:CVaRPrimal` of `arXiv:2606.11515`). -/
theorem isLeast_range_cvarPrimalObj {n : ℕ} {p : Fin n → ℝ} {α : ℝ}
    (hp : IsPositiveProbVec p) (hα : α ∈ Set.Ioo 0 1) (X : Fin n → ℝ) :
    IsLeast (Set.range (cvarPrimalObj p α X))
      (ProbabilityTheory.rvExpectedShortfall (probMeasureOfVec (WithLp.toLp 2 p)) α X) := by
  have hp' := isPositiveProbVec_iff.mp hp
  have : IsProbabilityMeasure (probMeasureOfVec (WithLp.toLp 2 p)) :=
    isProbabilityMeasure_probMeasureOfVec (fun i ↦ (hp'.1 i).le) hp'.2
  have hint : Integrable id ((probMeasureOfVec (WithLp.toLp 2 p)).map X) :=
    (integrable_map_measure aestronglyMeasurable_id Measurable.of_discrete.aemeasurable).mpr
      Integrable.of_finite
  rw [show Set.range (cvarPrimalObj p α X) = Set.range (ProbabilityTheory.rockafellarUryasevObj
      ((probMeasureOfVec (WithLp.toLp 2 p)).map X) α) from by
      ext y; simp only [Set.mem_range, cvarPrimalObj_eq_rockafellarUryasevObj hp X],
    ProbabilityTheory.rvExpectedShortfall_apply]
  exact ProbabilityTheory.isLeast_range_rockafellarUryasevObj hint hα

/-- Exact equality `cvarPrimal p α X = ProbabilityTheory.rvExpectedShortfall μ α X` for the
discrete probability measure `μ = probMeasureOfVec (WithLp.toLp 2 p)`. -/
theorem cvarPrimal_eq_rvExpectedShortfall {n : ℕ} {p : Fin n → ℝ} {α : ℝ}
    (hp : IsPositiveProbVec p) (hα : α ∈ Set.Ioo 0 1) (X : Fin n → ℝ) :
    cvarPrimal p α X =
      ProbabilityTheory.rvExpectedShortfall (probMeasureOfVec (WithLp.toLp 2 p)) α X :=
  cvarPrimal_def p α X ▸ (isLeast_range_cvarPrimalObj hp hα X).csInf_eq

/-- Attainment and dual representation of CVaR over the risk envelope `cvarEnvelope p α`
(`eq:cvardual2` and `eq:cvardual3` of `arXiv:2606.11515`), proved via Sion's minimax theorem. -/
theorem isGreatest_discreteExpectation_cvarEnvelope {n : ℕ} {p : Fin n → ℝ} {α : ℝ}
    (hp : IsPositiveProbVec p) (hα : α ∈ Set.Ioo 0 1) (X : Fin n → ℝ) :
    IsGreatest ((fun q ↦ discreteExpectation q X) '' cvarEnvelope p α) (cvarPrimal p α X) := by
  have hp' := isPositiveProbVec_iff.mp hp; have hleast := isLeast_range_cvarPrimalObj hp hα X
  have hcvar_le : ∀ t : ℝ, cvarPrimal p α X ≤ cvarPrimalObj p α X t := fun t ↦ by
    rw [cvarPrimal_eq_rvExpectedShortfall hp hα X]; exact hleast.2 ⟨t, rfl⟩
  let L : ℝ → EuclideanSpace ℝ (Fin n) → ℝ := fun t q ↦
    t + discreteExpectation q (fun i ↦ X i - t)
  have hL_eq : ∀ t q, L t q = t * (1 - ∑ i : Fin n, q i) + discreteExpectation q X :=
    fun t q ↦ by
      simp only [L, discreteExpectation_apply, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
      ring
  have hbox_ne : (cvarBox p α).Nonempty := ⟨WithLp.toLp 2 p, cvarEnvelope_subset_cvarBox p α
    (cvarEnvelopeInt_subset_cvarEnvelope p α (probVec_mem_cvarEnvelopeInt hp hα))⟩
  have hcont_t : ∀ q ∈ cvarBox p α, ContinuousOn (fun t : ℝ ↦ L t q) Set.univ := fun q _ ↦ by
    rw [show (fun t ↦ L t q) = fun t ↦ t * (1 - ∑ i : Fin n, q i) + discreteExpectation q X from
      funext fun t ↦ hL_eq t q]; fun_prop
  have hconv_t : ∀ q ∈ cvarBox p α, ConvexOn ℝ Set.univ (fun t : ℝ ↦ L t q) := fun q _ ↦
    ⟨convex_univ, fun _ _ _ _ _ _ _ _ hab ↦ by
      simp only [hL_eq, smul_eq_mul]; linear_combination -(discreteExpectation q X) * hab⟩
  have hcont_q : ∀ t ∈ (Set.univ : Set ℝ), ContinuousOn (fun q ↦ L t q) (cvarBox p α) :=
    fun t _ ↦ by
      rw [show (fun q : EuclideanSpace ℝ (Fin n) ↦ L t q) =
          fun q ↦ t + ∑ i : Fin n, q i * (X i - t)
        from funext fun q ↦ by simp only [L, discreteExpectation_apply]]
      exact (continuous_const.add (by fun_prop)).continuousOn
  have hconc_q : ∀ t ∈ (Set.univ : Set ℝ), ConcaveOn ℝ (cvarBox p α) (fun q ↦ L t q) :=
    fun t _ ↦ ⟨convex_cvarBox p α, fun q₁ _ q₂ _ a b _ _ hab ↦ by
      simp only [L, discreteExpectation_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      have hlin : ∑ i : Fin n, (a * q₁ i + b * q₂ i) * (X i - t) =
          a * ∑ i : Fin n, q₁ i * (X i - t) + b * ∑ i : Fin n, q₂ i * (X i - t) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hlin]; linear_combination t * hab⟩
  have hforall : ∀ t ∈ (Set.univ : Set ℝ), ∃ q ∈ cvarBox p α, cvarPrimal p α X ≤ L t q := by
    intro t _
    obtain ⟨q, hq_mem, hq_val⟩ :=
      (isGreatest_discreteExpectation_cvarBox (fun i ↦ (hp'.1 i).le) hα (fun i ↦ X i - t)).1
    dsimp only at hq_val
    exact ⟨q, hq_mem, by dsimp only [L]; rw [hq_val, cvarRegret_apply, ← cvarPrimalObj_apply]
                         exact hcvar_le t⟩
  obtain ⟨qStar, hqStar_box, hqStar_le⟩ :=
    (Optimization.forall_exists_le_iff_exists_forall_le_of_convexOn_concaveOn
      hbox_ne (convex_cvarBox p α) (isCompact_cvarBox p α)
      hcont_t hconv_t hcont_q hconc_q).mp hforall
  have hsum_one : ∑ i : Fin n, qStar i = 1 := by
    by_contra hne; set s := 1 - ∑ i : Fin n, qStar i
    have hs : s ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
    let t₀ : ℝ := (cvarPrimal p α X - 1 - discreteExpectation qStar X) / s
    have hlt := hqStar_le t₀ (Set.mem_univ t₀); rw [hL_eq] at hlt
    have hcalc : t₀ * s + discreteExpectation qStar X = cvarPrimal p α X - 1 := by
      dsimp only [t₀]; field_simp [hs]; ring
    linarith
  have hqStar_env : qStar ∈ cvarEnvelope p α :=
    mem_cvarEnvelope_iff.mpr ⟨mem_cvarBox_iff.mp hqStar_box, hsum_one⟩
  have hub : ∀ q ∈ cvarEnvelope p α, discreteExpectation q X ≤ cvarPrimal p α X := by
    intro q hq; have hq' := mem_cvarEnvelope_iff.mp hq
    have hle_t : ∀ t : ℝ, discreteExpectation q X ≤ cvarPrimalObj p α X t := fun t ↦ by
      have hreg := (isGreatest_discreteExpectation_cvarBox (fun i ↦ (hp'.1 i).le) hα
        (fun i ↦ X i - t)).2 ⟨q, cvarEnvelope_subset_cvarBox p α hq, rfl⟩
      have hshift : discreteExpectation q X = t + discreteExpectation q (fun i ↦ X i - t) := by
        simp only [discreteExpectation_apply, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
          hq'.2, one_mul]; ring
      dsimp only at hreg; rw [hshift, cvarPrimalObj_apply, ← cvarRegret_apply]; linarith
    rw [cvarPrimal_eq_rvExpectedShortfall hp hα X]
    obtain ⟨t₀, ht₀⟩ := hleast.1; rw [← ht₀]; exact hle_t t₀
  have hqStar_eq : discreteExpectation qStar X = cvarPrimal p α X :=
    le_antisymm (hub qStar hqStar_env) (by simpa [hL_eq] using hqStar_le 0 (Set.mem_univ 0))
  exact ⟨⟨qStar, hqStar_env, hqStar_eq⟩, by rintro _ ⟨q, hq, rfl⟩; exact hub q hq⟩

/-- Dual representation of CVaR:
`cvarPrimal p α X = sSup ((fun q ↦ discreteExpectation q X) '' cvarEnvelope p α)`
(`eq:cvardual2` and `eq:cvardual3` of `arXiv:2606.11515`). -/
theorem cvarPrimal_eq_sSup {n : ℕ} {p : Fin n → ℝ} {α : ℝ}
    (hp : IsPositiveProbVec p) (hα : α ∈ Set.Ioo 0 1) (X : Fin n → ℝ) :
    cvarPrimal p α X = sSup ((fun q ↦ discreteExpectation q X) '' cvarEnvelope p α) :=
  (isGreatest_discreteExpectation_cvarEnvelope hp hα X).csSup_eq.symm

/-! ### Exponentially Smoothed CVaR (`ex:ExpSmoothCVaR`, `eq:expsmoothedcvarnorm`) -/

private lemma expSmoothed_coord_val {u γ z : ℝ} (hu : 0 < u) (hγ : 0 < γ) :
    let q := u * (Real.exp (γ * z) / (1 + Real.exp (γ * z)))
    q * z - γ⁻¹ * fermiDiracComp u q =
      (1 / γ) * u * Real.log (1 + Real.exp (γ * z)) - (1 / γ) * (u * Real.log u) := by
  intro q
  set e := Real.exp (γ * z)
  have he : 0 < e := Real.exp_pos _; have h1e : 0 < 1 + e := by linarith
  have hsub : u - q = u / (1 + e) := by dsimp only [q]; field_simp [h1e.ne']; ring
  have hlog_q : Real.log q = Real.log u + γ * z - Real.log (1 + e) := by
    dsimp only [q]; rw [Real.log_mul hu.ne' (div_pos he h1e).ne', Real.log_div he.ne' h1e.ne',
      Real.log_exp]; ring
  have hlog_sub : Real.log (u - q) = Real.log u - Real.log (1 + e) := by
    rw [hsub, Real.log_div hu.ne' h1e.ne']
  rw [fermiDiracComp_def, hlog_q, hlog_sub]; field_simp [hγ.ne']; ring

/-- Exact Bregman residual identity for `expSmoothedRegret` (`eq:epiregret` of
`arXiv:2606.11515`): the difference between `expSmoothedRegret p α γ X` and the regularized dual
objective at any `q ∈ cvarBox p α` is `γ⁻¹ * fermiDiracDiv p α q qTil`. -/
theorem expSmoothedRegret_sub_obj_eq_div {n : ℕ} {p : Fin n → ℝ} {α γ : ℝ}
    (hp : ∀ i, 0 < p i) (hα : α ∈ Set.Ioo 0 1) (hγ : 0 < γ) (X : Fin n → ℝ)
    {q : EuclideanSpace ℝ (Fin n)} (hq : q ∈ cvarBox p α) :
    let qTil := fermiDiracSigmoid p α (WithLp.toLp 2 (fun i ↦ γ * X i))
    expSmoothedRegret p α γ X - (discreteExpectation q X - γ⁻¹ * fermiDiracEntropy p α q) =
      γ⁻¹ * fermiDiracDiv p α q qTil := by
  intro qTil; have h1α : 0 < 1 - α := sub_pos.mpr hα.2
  have hval : discreteExpectation qTil X - γ⁻¹ * fermiDiracEntropy p α qTil =
      expSmoothedRegret p α γ X := by
    rw [discreteExpectation_def, fermiDiracEntropy_def, expSmoothedRegret_def,
      expSmoothedConst_def, Finset.mul_sum, ← Finset.sum_sub_distrib]
    have hsum : ∑ i : Fin n, (qTil i * X i - γ⁻¹ * fermiDiracComp (p i / (1 - α)) (qTil i)) =
        ∑ i : Fin n, ((1 / γ) * (p i / (1 - α)) * Real.log (1 + Real.exp (γ * X i)) -
          (1 / γ) * ((p i / (1 - α)) * Real.log (p i / (1 - α)))) :=
      Finset.sum_congr rfl fun i _ ↦ by
        simpa only [qTil, fermiDiracSigmoid_apply] using
          expSmoothed_coord_val (div_pos (hp i) h1α) hγ (z := X i)
    have hscale : ∀ f : Fin n → ℝ, ∑ i : Fin n, (1 / γ) * ((p i / (1 - α)) * f i) =
        (1 / (γ * (1 - α))) * ∑ i : Fin n, p i * f i := fun f ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by field_simp [hγ.ne', h1α.ne']
    have hscale' : ∀ f : Fin n → ℝ, ∑ i : Fin n, (1 / γ) * (p i / (1 - α)) * f i =
        (1 / (γ * (1 - α))) * ∑ i : Fin n, p i * f i := fun f ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by field_simp [hγ.ne', h1α.ne']
    rw [hsum, Finset.sum_sub_distrib, hscale', hscale]; ring
  have hqTil_int := fermiDiracSigmoid_mem_interior_cvarBox hp hα (WithLp.toLp 2 (fun i ↦ γ * X i))
  have hgrad := fermiDiracGrad_comp_sigmoid hp hα (WithLp.toLp 2 (fun i ↦ γ * X i))
  have htan := fermiDiracDiv_eq_tangent hq hqTil_int
  have hinner : ⟪fermiDiracGrad p α qTil, q - qTil⟫_ℝ =
      γ * (discreteExpectation q X - discreteExpectation qTil X) := by
    rw [hgrad, PiLp.inner_apply, discreteExpectation_def, discreteExpectation_def, mul_sub,
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by
      simp only [RCLike.inner_apply, conj_trivial, PiLp.sub_apply]; ring
  rw [← hval, htan, hinner]; field_simp [hγ.ne']; ring

/-- Supremum and attainment for `expSmoothedRegret` (`eq:epiregret` of `arXiv:2606.11515`). -/
theorem isGreatest_expSmoothedRegret {n : ℕ} {p : Fin n → ℝ} {α γ : ℝ}
    (hp : ∀ i, 0 < p i) (hα : α ∈ Set.Ioo 0 1) (hγ : 0 < γ) (X : Fin n → ℝ) :
    IsGreatest ((fun q ↦ discreteExpectation q X - γ⁻¹ * fermiDiracEntropy p α q) '' cvarBox p α)
      (expSmoothedRegret p α γ X) := by
  let qTil := fermiDiracSigmoid p α (WithLp.toLp 2 (fun i ↦ γ * X i))
  have hqTil_int := fermiDiracSigmoid_mem_interior_cvarBox hp hα (WithLp.toLp 2 (fun i ↦ γ * X i))
  have hqTil_box : qTil ∈ cvarBox p α := interior_subset hqTil_int
  refine ⟨⟨qTil, hqTil_box, ?_⟩, ?_⟩
  · have hdiff := expSmoothedRegret_sub_obj_eq_div hp hα hγ X hqTil_box
    dsimp only at hdiff
    rw [(fermiDiracDiv_eq_zero_iff hqTil_box hqTil_int).mpr rfl, mul_zero] at hdiff; linarith
  · rintro _ ⟨q, hq, rfl⟩
    have hdiff := expSmoothedRegret_sub_obj_eq_div hp hα hγ X hq
    have hnn := mul_nonneg (inv_nonneg.mpr hγ.le) (fermiDiracDiv_nonneg hq hqTil_int)
    dsimp only at hdiff; linarith

/-- Uniqueness of the maximizer `qTil` in `expSmoothedRegret` (`eq:epiregret`). -/
theorem expSmoothedRegret_unique_maximizer {n : ℕ} {p : Fin n → ℝ} {α γ : ℝ}
    (hp : ∀ i, 0 < p i) (hα : α ∈ Set.Ioo 0 1) (hγ : 0 < γ) (X : Fin n → ℝ)
    {q : EuclideanSpace ℝ (Fin n)} (hq : q ∈ cvarBox p α)
    (heq : discreteExpectation q X - γ⁻¹ * fermiDiracEntropy p α q = expSmoothedRegret p α γ X) :
    q = fermiDiracSigmoid p α (WithLp.toLp 2 (fun i ↦ γ * X i)) := by
  have hdiff := expSmoothedRegret_sub_obj_eq_div hp hα hγ X hq
  dsimp only at hdiff; rw [heq, sub_self, zero_eq_mul] at hdiff
  exact (fermiDiracDiv_eq_zero_iff hq (fermiDiracSigmoid_mem_interior_cvarBox hp hα _)).mp
    (hdiff.resolve_left (inv_ne_zero hγ.ne'))

/-- Exponentially smoothed CVaR formula (`eq:expsmoothedcvar` of `arXiv:2606.11515`). -/
theorem expSmoothedCVaR_eq_sInf {n : ℕ} {p : Fin n → ℝ} {α γ : ℝ}
    (hp : ∀ i, 0 < p i) (hα : α ∈ Set.Ioo 0 1) (hγ : 0 < γ) (X : Fin n → ℝ) :
    sInf (Set.range (fun t : ℝ ↦ t +
        sSup ((fun q ↦ discreteExpectation q (fun i ↦ X i - t) -
          γ⁻¹ * fermiDiracEntropy p α q) '' cvarBox p α))) =
      sInf (Set.range (fun t : ℝ ↦ t + (1 / (γ * (1 - α))) *
        ∑ i : Fin n, p i * Real.log (1 + Real.exp (γ * (X i - t))) +
        expSmoothedConst p α γ)) := by
  congr 1; ext y; simp only [Set.mem_range]
  exact exists_congr fun t ↦ by
    rw [(isGreatest_expSmoothedRegret hp hα hγ (fun i ↦ X i - t)).csSup_eq,
      expSmoothedRegret_def, add_assoc]

private lemma sSup_expSmoothed_add_const {n : ℕ} {p : Fin n → ℝ} {α γ : ℝ}
    (hp : ∀ i, 0 < p i) (hα : α ∈ Set.Ioo 0 1) (hγ : 0 < γ) (X : Fin n → ℝ) (c : ℝ) :
    sSup ((fun q ↦ discreteExpectation q X - γ⁻¹ * (fermiDiracEntropy p α q + c)) ''
        cvarBox p α) =
      expSmoothedRegret p α γ X - γ⁻¹ * c :=
  have hgr := isGreatest_expSmoothedRegret hp hα hγ X
  IsGreatest.csSup_eq ⟨let ⟨q, hq, hval⟩ := hgr.1; ⟨q, hq, by dsimp only; linarith⟩, by
    rintro _ ⟨q, hq, rfl⟩; have hle := hgr.2 ⟨q, hq, rfl⟩; dsimp only at hle ⊢; linarith⟩

/-- Adjusted Fermi–Dirac entropy eliminating the additive constant `expSmoothedConst p α γ`
(repaired Remark "Adjusted exponentially smoothed CVaR", `eq:expsmoothedcvarnorm` of
`arXiv:2606.11515`): subtracting `∑ i, (p i / (1 - α)) * Real.log (p i / (1 - α))` yields the
exact normalized log-sum-exp smoothing. -/
theorem expSmoothedAdjusted_eq {n : ℕ} {p : Fin n → ℝ} {α γ : ℝ}
    (hp : ∀ i, 0 < p i) (hα : α ∈ Set.Ioo 0 1) (hγ : 0 < γ) (X : Fin n → ℝ) :
    let adj := ∑ i : Fin n, (p i / (1 - α)) * Real.log (p i / (1 - α))
    sInf (Set.range (fun t : ℝ ↦ t +
        sSup ((fun q ↦ discreteExpectation q (fun i ↦ X i - t) -
          γ⁻¹ * (fermiDiracEntropy p α q - adj)) '' cvarBox p α))) =
      sInf (Set.range (fun t : ℝ ↦ t + (1 / (γ * (1 - α))) *
        ∑ i : Fin n, p i * Real.log (1 + Real.exp (γ * (X i - t))))) := by
  intro adj; have h1α : 0 < 1 - α := sub_pos.mpr hα.2
  have hadj : γ⁻¹ * adj = -expSmoothedConst p α γ := by
    rw [expSmoothedConst_def, neg_mul, neg_neg, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by field_simp [hγ.ne', h1α.ne']
  congr 1; ext y; simp only [Set.mem_range]; refine exists_congr fun t ↦ ?_
  have h0 := sSup_expSmoothed_add_const hp hα hγ (fun i ↦ X i - t) (-adj)
  simp only [← sub_eq_add_neg] at h0
  rw [h0, expSmoothedRegret_def, mul_neg, sub_neg_eq_add, hadj,
    add_assoc, add_neg_cancel, add_zero]

/-- Counterexample showing that adding `+ ∑ i, (p i / (1 - α)) * Real.log (p i / (1 - α))` (the
sign printed in Remark "Adjusted exponentially smoothed CVaR" of `arXiv:2606.11515`) does not
cancel `expSmoothedConst`, doubling the constant instead (`n = 2`, `p = (1/2, 1/2)`, `α = 1/3`,
`γ = 1`, `X = 0`). -/
theorem adjustedFermiDiracEntropy_plus_sign_counterexample :
    let p : Fin 2 → ℝ := fun _ ↦ 1 / 2
    let α : ℝ := 1 / 3
    let γ : ℝ := 1
    let X : Fin 2 → ℝ := 0
    let adj := ∑ i : Fin 2, (p i / (1 - α)) * Real.log (p i / (1 - α))
    IsPositiveProbVec p ∧ α ∈ Set.Ioo 0 1 ∧
      sInf (Set.range (fun t : ℝ ↦ t +
        sSup ((fun q ↦ discreteExpectation q (fun i ↦ X i - t) -
          γ⁻¹ * (fermiDiracEntropy p α q + adj)) '' cvarBox p α))) ≠
      sInf (Set.range (fun t : ℝ ↦ t + (1 / (γ * (1 - α))) *
        ∑ i : Fin 2, p i * Real.log (1 + Real.exp (γ * (X i - t))))) := by
  intro p α γ X adj
  have hp : IsPositiveProbVec p :=
    isPositiveProbVec_iff.mpr ⟨fun _ ↦ by norm_num, by norm_num [p]⟩
  have hα : α ∈ Set.Ioo 0 1 := ⟨by norm_num, by norm_num⟩; have hγ : 0 < γ := by norm_num
  have hc_pos : 0 < expSmoothedConst p α γ := by
    rw [expSmoothedConst_def, show (∑ i : Fin 2, p i * Real.log (p i / (1 - α))) =
      Real.log (3 / 4 : ℝ) by dsimp only [p, α]; norm_num [Fin.sum_univ_two]; ring]
    dsimp only [γ, α]; nlinarith [Real.log_neg (by norm_num : (0 : ℝ) < 3 / 4) (by norm_num)]
  have hadj : γ⁻¹ * adj = -expSmoothedConst p α γ := by
    rw [expSmoothedConst_def, neg_mul, neg_neg, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by dsimp only [p, γ, α]; norm_num; ring
  let g : ℝ → ℝ := fun t ↦ t + (1 / (γ * (1 - α))) *
    ∑ i : Fin 2, p i * Real.log (1 + Real.exp (γ * (X i - t)))
  have hg_nonneg : ∀ t : ℝ, 0 ≤ g t := fun t ↦ by
    dsimp only [g, p, α, γ, X]; simp only [Pi.zero_apply, Fin.sum_univ_two, zero_sub, one_mul]
    have h0 : 0 ≤ Real.log (1 + Real.exp (-t)) :=
      Real.log_nonneg (by linarith [Real.exp_pos (-t)])
    have h1 : -t ≤ Real.log (1 + Real.exp (-t)) :=
      (Real.log_exp (-t)).symm.trans_le
        (Real.log_le_log (Real.exp_pos _) (by linarith [Real.exp_pos (-t)]))
    by_cases ht : 0 ≤ t <;> linarith
  have hg_bdd : BddBelow (Set.range g) := ⟨0, by rintro _ ⟨t, rfl⟩; exact hg_nonneg t⟩
  have hg_bdd_c : BddBelow (Set.range (fun t ↦ g t + 2 * expSmoothedConst p α γ)) :=
    ⟨2 * expSmoothedConst p α γ, by rintro _ ⟨t, rfl⟩; linarith [hg_nonneg t]⟩
  have hsInf_eq : sInf (Set.range (fun t ↦ g t + 2 * expSmoothedConst p α γ)) =
      sInf (Set.range g) + 2 * expSmoothedConst p α γ :=
    le_antisymm (sub_le_iff_le_add.mp (le_csInf (Set.range_nonempty g) (by
        rintro _ ⟨t, rfl⟩; exact sub_le_iff_le_add.mpr (csInf_le hg_bdd_c ⟨t, rfl⟩))))
      (le_csInf (Set.range_nonempty _) (by rintro _ ⟨t, rfl⟩; linarith [csInf_le hg_bdd ⟨t, rfl⟩]))
  have hfun : (fun t : ℝ ↦ t + sSup ((fun q ↦ discreteExpectation q (fun i ↦ X i - t) -
      γ⁻¹ * (fermiDiracEntropy p α q + adj)) '' cvarBox p α)) =
      fun t ↦ g t + 2 * expSmoothedConst p α γ := funext fun t ↦ by
    rw [sSup_expSmoothed_add_const (isPositiveProbVec_iff.mp hp).1 hα hγ (fun i ↦ X i - t) adj,
      expSmoothedRegret_def, hadj]; dsimp only [g]; ring
  refine ⟨hp, hα, ?_⟩
  rw [hfun, hsInf_eq]
  change sInf (Set.range g) + 2 * expSmoothedConst p α γ ≠ sInf (Set.range g); linarith


/-! ### Bregman Epi-Regularized CVaR (`prop:Bregman epi-regularized CVaR`, `cor:optimal_t`) -/

private lemma bregmanRegret_coord_val {u r₀ γ z : ℝ} (hu : 0 < u) (hr : r₀ ∈ Set.Ioo 0 u)
    (hγ : 0 < γ) :
    let a := Real.log (r₀ / (u - r₀))
    let q := u * (Real.exp (a + γ * z) / (1 + Real.exp (a + γ * z)))
    q * z - γ⁻¹ * fermiDiracDivComp u q r₀ =
      (1 / γ) * u * Real.log (1 + Real.exp (a + γ * z)) +
        (1 / γ) * u * Real.log ((u - r₀) / u) := by
  intro a q
  have hur : 0 < u - r₀ := sub_pos.mpr hr.2
  set w := a + γ * z; set K := u / ((u - r₀) * (1 + Real.exp w))
  have h1w : 0 < 1 + Real.exp w := by positivity
  have hK : 0 < K := div_pos hu (mul_pos hur h1w)
  have hq_div_r : q / r₀ = K * Real.exp (γ * z) := by
    have ha_exp : Real.exp a = r₀ / (u - r₀) := Real.exp_log (div_pos hr.1 hur)
    dsimp only [q, K]; rw [show w = a + γ * z by rfl, Real.exp_add, ha_exp]
    field_simp [hr.1.ne', hur.ne', h1w.ne']
  have hsub_div : (u - q) / (u - r₀) = K := by
    dsimp only [q, K]; field_simp [hur.ne', h1w.ne']; ring
  have hlogK : Real.log K = -Real.log ((u - r₀) / u) - Real.log (1 + Real.exp w) := by
    dsimp only [K]
    rw [Real.log_div hu.ne' (mul_pos hur h1w).ne', Real.log_mul hur.ne' h1w.ne',
      Real.log_div hur.ne' hu.ne']; ring
  rw [fermiDiracDivComp_def, hq_div_r, hsub_div, Real.log_mul hK.ne' (Real.exp_pos _).ne',
    Real.log_exp, hlogK]; field_simp [hγ.ne']; ring

/-- Exact Bregman residual identity for `bregmanRegretExplicit` (`eq:Bregman q` and
`eq:Bregman regret explicit` of `arXiv:2606.11515`). -/
theorem bregmanRegret_sub_obj_eq_div {n : ℕ} {p : Fin n → ℝ} {α γ : ℝ}
    (hp : ∀ i, 0 < p i) (hα : α ∈ Set.Ioo 0 1) (hγ : 0 < γ)
    {r : EuclideanSpace ℝ (Fin n)} (hr : r ∈ interior (cvarBox p α)) (X : Fin n → ℝ)
    {q : EuclideanSpace ℝ (Fin n)} (hq : q ∈ cvarBox p α) :
    let qBreg := fermiDiracSigmoid p α (fermiDiracGrad p α r + γ • WithLp.toLp 2 X)
    bregmanRegretExplicit p α γ r X - (discreteExpectation q X - γ⁻¹ * fermiDiracDiv p α q r) =
      γ⁻¹ * fermiDiracDiv p α q qBreg := by
  intro qBreg; have h1α : 0 < 1 - α := sub_pos.mpr hα.2; have hrb := interior_cvarBox p α ▸ hr
  have hval : discreteExpectation qBreg X - γ⁻¹ * fermiDiracDiv p α qBreg r =
      bregmanRegretExplicit p α γ r X := by
    rw [discreteExpectation_def, fermiDiracDiv_def, bregmanRegretExplicit_def, bregmanConst_def,
      Finset.mul_sum, ← Finset.sum_sub_distrib]
    have hsum : ∑ i : Fin n,
          (qBreg i * X i - γ⁻¹ * fermiDiracDivComp (p i / (1 - α)) (qBreg i) (r i)) =
        ∑ i : Fin n, ((1 / γ) * (p i / (1 - α)) *
            Real.log (1 + Real.exp (fermiDiracGrad p α r i + γ * X i)) +
          (1 / γ) * (p i / (1 - α)) *
            Real.log ((p i / (1 - α) - r i) / (p i / (1 - α)))) :=
      Finset.sum_congr rfl fun i _ ↦ by
        simpa only [qBreg, fermiDiracSigmoid_apply, fermiDiracGrad_apply,
          PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using
          bregmanRegret_coord_val (div_pos (hp i) h1α) (hrb i) hγ (z := X i)
    have hscale : ∀ f : Fin n → ℝ, ∑ i : Fin n, (1 / γ) * (p i / (1 - α)) * f i =
        (1 / (γ * (1 - α))) * ∑ i : Fin n, p i * f i := fun f ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by field_simp [hγ.ne', h1α.ne']
    rw [hsum, Finset.sum_add_distrib, hscale, hscale]
  have hqBreg_int := fermiDiracSigmoid_mem_interior_cvarBox hp hα
    (fermiDiracGrad p α r + γ • WithLp.toLp 2 X)
  have hgrad := fermiDiracGrad_comp_sigmoid hp hα (fermiDiracGrad p α r + γ • WithLp.toLp 2 X)
  have h3 := fermiDiracDiv_three_point hq hr hqBreg_int
  have hinner : ⟪fermiDiracGrad p α qBreg - fermiDiracGrad p α r, q - qBreg⟫_ℝ =
      γ * (discreteExpectation q X - discreteExpectation qBreg X) := by
    rw [hgrad, add_sub_cancel_left, PiLp.inner_apply, discreteExpectation_def,
      discreteExpectation_def, mul_sub, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by
      simp only [RCLike.inner_apply, conj_trivial, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      ring
  rw [← hval, h3, hinner]; field_simp [hγ.ne']; ring

/-- `prop:Bregman epi-regularized CVaR` (`eq:Bregman q`, `eq:Bregman regret explicit`):
`qBreg` lies in `interior (cvarBox p α)` and uniquely achieves the maximum
`bregmanRegretExplicit p α γ r X` over `cvarBox p α`. -/
theorem isGreatest_bregmanRegret {n : ℕ} {p : Fin n → ℝ} {α γ : ℝ}
    (hp : ∀ i, 0 < p i) (hα : α ∈ Set.Ioo 0 1) (hγ : 0 < γ)
    {r : EuclideanSpace ℝ (Fin n)} (hr : r ∈ interior (cvarBox p α)) (X : Fin n → ℝ) :
    let qBreg := fermiDiracSigmoid p α (fermiDiracGrad p α r + γ • WithLp.toLp 2 X)
    qBreg ∈ interior (cvarBox p α) ∧
      IsGreatest ((fun q ↦ discreteExpectation q X - γ⁻¹ * fermiDiracDiv p α q r) '' cvarBox p α)
        (bregmanRegretExplicit p α γ r X) := by
  intro qBreg
  have hqBreg_int : qBreg ∈ interior (cvarBox p α) :=
    fermiDiracSigmoid_mem_interior_cvarBox hp hα _
  have hqBreg_box : qBreg ∈ cvarBox p α := interior_subset hqBreg_int
  refine ⟨hqBreg_int, ⟨qBreg, hqBreg_box, ?_⟩, ?_⟩
  · have hdiff := bregmanRegret_sub_obj_eq_div hp hα hγ hr X hqBreg_box
    dsimp only at hdiff
    rw [(fermiDiracDiv_eq_zero_iff hqBreg_box hqBreg_int).mpr rfl, mul_zero] at hdiff; linarith
  · rintro _ ⟨q, hq, rfl⟩
    have hdiff := bregmanRegret_sub_obj_eq_div hp hα hγ hr X hq
    have hnn := mul_nonneg (inv_nonneg.mpr hγ.le) (fermiDiracDiv_nonneg hq hqBreg_int)
    dsimp only at hdiff; linarith

/-- Uniqueness of the maximizer `qBreg` in `prop:Bregman epi-regularized CVaR`. -/
theorem bregmanRegret_unique_maximizer {n : ℕ} {p : Fin n → ℝ} {α γ : ℝ}
    (hp : ∀ i, 0 < p i) (hα : α ∈ Set.Ioo 0 1) (hγ : 0 < γ)
    {r : EuclideanSpace ℝ (Fin n)} (hr : r ∈ interior (cvarBox p α)) (X : Fin n → ℝ)
    {q : EuclideanSpace ℝ (Fin n)} (hq : q ∈ cvarBox p α)
    (heq : discreteExpectation q X - γ⁻¹ * fermiDiracDiv p α q r =
      bregmanRegretExplicit p α γ r X) :
    q = fermiDiracSigmoid p α (fermiDiracGrad p α r + γ • WithLp.toLp 2 X) := by
  have hdiff := bregmanRegret_sub_obj_eq_div hp hα hγ hr X hq
  dsimp only at hdiff; rw [heq, sub_self, zero_eq_mul] at hdiff
  exact (fermiDiracDiv_eq_zero_iff hq (fermiDiracSigmoid_mem_interior_cvarBox hp hα _)).mp
    (hdiff.resolve_left (inv_ne_zero hγ.ne'))

/-- Variational characterization of `bregmanCVaRObj` (`eq:Bregman CVaR formula` and
`eq:Bregman CVaR` of `arXiv:2606.11515`). -/
theorem bregmanCVaRObj_eq_add_sSup {n : ℕ} {p : Fin n → ℝ} {α γ : ℝ}
    (hp : ∀ i, 0 < p i) (hα : α ∈ Set.Ioo 0 1) (hγ : 0 < γ)
    {r : EuclideanSpace ℝ (Fin n)} (hr : r ∈ interior (cvarBox p α)) (X : Fin n → ℝ) (t : ℝ) :
    bregmanCVaRObj p α γ r X t = t +
      sSup ((fun q ↦ discreteExpectation q (fun i ↦ X i - t) -
        γ⁻¹ * fermiDiracDiv p α q r) '' cvarBox p α) := by
  rw [bregmanCVaRObj_def, (isGreatest_bregmanRegret hp hα hγ hr (fun i ↦ X i - t)).2.csSup_eq]

private lemma nonempty_fin_of_isPositiveProbVec {n : ℕ} {p : Fin n → ℝ}
    (hp : IsPositiveProbVec p) : Nonempty (Fin n) := by
  by_contra h; rw [not_nonempty_iff] at h
  have h0 : ∑ i : Fin n, p i = 0 := Finset.sum_eq_zero fun i _ ↦ (h.false i).elim
  linarith [(isPositiveProbVec_iff.mp hp).2]

/-- Existence and uniqueness of `tStar : ℝ` normalizing the Bregman sigmoid sum to `1`
(`cor:optimal_t` of `arXiv:2606.11515`). -/
theorem existsUnique_sum_fermiDiracSigmoid_eq_one {n : ℕ} {p : Fin n → ℝ} {α γ : ℝ}
    (hp : IsPositiveProbVec p) (hα : α ∈ Set.Ioo 0 1) (hγ : 0 < γ)
    (r : EuclideanSpace ℝ (Fin n)) (X : Fin n → ℝ) :
    ∃! tStar : ℝ, ∑ i : Fin n,
      fermiDiracSigmoid p α (fermiDiracGrad p α r + γ • WithLp.toLp 2 (fun i ↦ X i - tStar)) i =
        1 := by
  have hp' := isPositiveProbVec_iff.mp hp
  have : Nonempty (Fin n) := nonempty_fin_of_isPositiveProbVec hp
  have h1α : 0 < 1 - α := sub_pos.mpr hα.2
  let S : ℝ → ℝ := fun t ↦ ∑ i : Fin n,
    fermiDiracSigmoid p α (fermiDiracGrad p α r + γ • WithLp.toLp 2 (fun i ↦ X i - t)) i
  have hS_eq : ∀ t, S t = ∑ i : Fin n, (p i / (1 - α)) *
      (1 - (1 + Real.exp (fermiDiracGrad p α r i + γ * (X i - t)))⁻¹) := fun t ↦
    Finset.sum_congr rfl fun i _ ↦ by
      simp only [fermiDiracSigmoid_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      have h1e : 0 < 1 + Real.exp (fermiDiracGrad p α r i + γ * (X i - t)) := by positivity
      field_simp [h1e.ne']; ring
  have hS_anti : StrictAnti S := fun t₁ t₂ ht ↦ by
    rw [hS_eq t₁, hS_eq t₂]
    refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ ?_
    have harg : fermiDiracGrad p α r i + γ * (X i - t₂) <
        fermiDiracGrad p α r i + γ * (X i - t₁) := by nlinarith
    have hinv := inv_strictAnti₀ (by positivity)
      (by linarith [Real.exp_lt_exp.mpr harg] :
        1 + Real.exp (fermiDiracGrad p α r i + γ * (X i - t₂)) <
        1 + Real.exp (fermiDiracGrad p α r i + γ * (X i - t₁)))
    exact mul_lt_mul_of_pos_left (by linarith) (div_pos (hp'.1 i) h1α)
  have hS_cont : Continuous S := by
    rw [show S = fun t ↦ ∑ i : Fin n, (p i / (1 - α)) *
        (1 - (1 + Real.exp (fermiDiracGrad p α r i + γ * (X i - t)))⁻¹) from funext hS_eq]
    exact continuous_finsetSum Finset.univ fun i _ ↦ continuous_const.mul
      (continuous_const.sub (Continuous.inv₀ (by fun_prop) fun _ ↦ by positivity))
  have hlin : ∀ i : Fin n, (fun t : ℝ ↦ fermiDiracGrad p α r i + γ * (X i - t)) =
      fun t ↦ (fermiDiracGrad p α r i + γ * X i) + (-γ) * t := fun i ↦ funext fun _ ↦ by ring
  have hS_top : Tendsto S atTop (𝓝 0) := by
    rw [show (0 : ℝ) = ∑ _i : Fin n, 0 by simp]
    refine tendsto_finsetSum Finset.univ fun i _ ↦ ?_
    have hlim : Tendsto (fun t : ℝ ↦ Real.exp (fermiDiracGrad p α r i + γ * (X i - t)))
        atTop (𝓝 0) := Real.tendsto_exp_atBot.comp (hlin i ▸ tendsto_const_nhds.add_atBot
      (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hγ)))
    have hfrac : Tendsto (fun t : ℝ ↦
        Real.exp (fermiDiracGrad p α r i + γ * (X i - t)) /
          (1 + Real.exp (fermiDiracGrad p α r i + γ * (X i - t)))) atTop (𝓝 0) :=
      zero_div (1 + 0 : ℝ) ▸ hlim.div ((tendsto_const_nhds (x := (1 : ℝ))).add hlim) (by norm_num)
    simpa only [fermiDiracSigmoid_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      mul_zero] using (tendsto_const_nhds (x := p i / (1 - α))).mul hfrac
  have hS_bot : Tendsto S atBot (𝓝 (1 - α)⁻¹) := by
    rw [show (1 - α)⁻¹ = ∑ i : Fin n, p i / (1 - α) by rw [← Finset.sum_div, hp'.2, one_div],
      show S = fun t ↦ ∑ i : Fin n, (p i / (1 - α)) *
        (1 - (1 + Real.exp (fermiDiracGrad p α r i + γ * (X i - t)))⁻¹) from funext hS_eq]
    refine tendsto_finsetSum Finset.univ fun i _ ↦ ?_
    have hlim : Tendsto (fun t : ℝ ↦ Real.exp (fermiDiracGrad p α r i + γ * (X i - t)))
        atBot atTop := Real.tendsto_exp_atTop.comp (hlin i ▸ tendsto_const_nhds.add_atTop
      (tendsto_id.const_mul_atBot_of_neg (neg_lt_zero.mpr hγ)))
    have hinv : Tendsto (fun t : ℝ ↦
        (1 + Real.exp (fermiDiracGrad p α r i + γ * (X i - t)))⁻¹) atBot (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_const_nhds.add_atTop hlim)
    simpa only [sub_zero, mul_one] using
      (tendsto_const_nhds (x := p i / (1 - α))).mul ((tendsto_const_nhds (x := (1 : ℝ))).sub hinv)
  have hgt1 : 1 < (1 - α)⁻¹ := (one_lt_inv₀ h1α).mpr (by linarith [hα.1])
  obtain ⟨A, hA⟩ := (hS_bot.eventually (Ioi_mem_nhds hgt1)).exists_forall_of_atBot
  obtain ⟨B, hB⟩ := (hS_top.eventually (Iio_mem_nhds one_pos)).exists_forall_of_atTop
  let a := min A B - 1; let b := max A B + 1
  obtain ⟨tStar, _, htStar⟩ := intermediate_value_Icc'
    (by dsimp only [a, b]; linarith [min_le_left A B, le_max_left A B] : a ≤ b)
    hS_cont.continuousOn
    ⟨(hB b (by dsimp only [b]; linarith [le_max_right A B])).le,
      (hA a (by dsimp only [a]; linarith [min_le_left A B])).le⟩
  exact ⟨tStar, htStar, fun t ht ↦ hS_anti.injective (ht.trans htStar.symm)⟩

private lemma bregmanCVaRObj_sub_eq_div {n : ℕ} {p : Fin n → ℝ} {α γ : ℝ}
    (hp : ∀ i, 0 < p i) (hα : α ∈ Set.Ioo 0 1) (hγ : 0 < γ)
    {r : EuclideanSpace ℝ (Fin n)} (hr : r ∈ interior (cvarBox p α)) (X : Fin n → ℝ)
    (t : ℝ) {q : EuclideanSpace ℝ (Fin n)} (hq : q ∈ cvarEnvelope p α) :
    bregmanCVaRObj p α γ r X t - (discreteExpectation q X - γ⁻¹ * fermiDiracDiv p α q r) =
      γ⁻¹ * fermiDiracDiv p α q
        (fermiDiracSigmoid p α (fermiDiracGrad p α r + γ • WithLp.toLp 2 (fun i ↦ X i - t))) := by
  have hq' := mem_cvarEnvelope_iff.mp hq
  have hshift : discreteExpectation q X = t + discreteExpectation q (fun i ↦ X i - t) := by
    simp only [discreteExpectation_apply, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
      hq'.2, one_mul]; ring
  rw [bregmanCVaRObj_def, hshift]
  have hdiv := bregmanRegret_sub_obj_eq_div hp hα hγ hr (fun i ↦ X i - t)
    (cvarEnvelope_subset_cvarBox p α hq)
  dsimp only at hdiv; linarith

/-- `cor:optimal_t` and dual representation of `bregmanCVaR` (`arXiv:2606.11515`):
for `r ∈ interior (cvarBox p α)` (in particular `r ∈ cvarEnvelopeInt p α`) and `γ > 0`:
1. There exists a unique `tStar` minimizing `bregmanCVaRObj p α γ r X` on `ℝ`, characterized by
   `∑ i, q̃(tStar) i = 1`;
2. `q̃(tStar) ∈ cvarEnvelopeInt p α`;
3. `bregmanCVaR p α γ r X` equals `sSup ((fun q ↦ discreteExpectation q X -
   γ⁻¹ * fermiDiracDiv p α q r) '' cvarEnvelope p α)`, uniquely attained at `q̃(tStar)`. -/
theorem bregmanCVaR_optimality {n : ℕ} {p : Fin n → ℝ} {α γ : ℝ}
    (hp : IsPositiveProbVec p) (hα : α ∈ Set.Ioo 0 1) (hγ : 0 < γ)
    {r : EuclideanSpace ℝ (Fin n)} (hr : r ∈ interior (cvarBox p α)) (X : Fin n → ℝ) :
    ∃! tStar : ℝ,
      IsMinOn (bregmanCVaRObj p α γ r X) Set.univ tStar ∧
      bregmanCVaR p α γ r X = bregmanCVaRObj p α γ r X tStar ∧
      (∑ i : Fin n, fermiDiracSigmoid p α
        (fermiDiracGrad p α r + γ • WithLp.toLp 2 (fun i ↦ X i - tStar)) i = 1) ∧
      fermiDiracSigmoid p α
        (fermiDiracGrad p α r + γ • WithLp.toLp 2 (fun i ↦ X i - tStar)) ∈ cvarEnvelopeInt p α ∧
      IsGreatest ((fun q ↦ discreteExpectation q X - γ⁻¹ * fermiDiracDiv p α q r) ''
        cvarEnvelope p α) (bregmanCVaR p α γ r X) ∧
      (∀ q ∈ cvarEnvelope p α,
        discreteExpectation q X - γ⁻¹ * fermiDiracDiv p α q r = bregmanCVaR p α γ r X →
          q = fermiDiracSigmoid p α
            (fermiDiracGrad p α r + γ • WithLp.toLp 2 (fun i ↦ X i - tStar))) := by
  have hp' := isPositiveProbVec_iff.mp hp
  obtain ⟨tStar, htStar_sum, htStar_uniq⟩ :=
    existsUnique_sum_fermiDiracSigmoid_eq_one hp hα hγ r X
  let qStar := fermiDiracSigmoid p α
    (fermiDiracGrad p α r + γ • WithLp.toLp 2 (fun i ↦ X i - tStar))
  have hqStar_int : qStar ∈ interior (cvarBox p α) :=
    fermiDiracSigmoid_mem_interior_cvarBox hp'.1 hα _
  have hqStar_envInt : qStar ∈ cvarEnvelopeInt p α :=
    mem_cvarEnvelopeInt_iff_interior.mpr ⟨hqStar_int, htStar_sum⟩
  have hqStar_env : qStar ∈ cvarEnvelope p α :=
    cvarEnvelopeInt_subset_cvarEnvelope p α hqStar_envInt
  have hval_qStar : bregmanCVaRObj p α γ r X tStar =
      discreteExpectation qStar X - γ⁻¹ * fermiDiracDiv p α qStar r := by
    have hg := bregmanCVaRObj_sub_eq_div hp'.1 hα hγ hr X tStar hqStar_env
    rw [(fermiDiracDiv_eq_zero_iff (cvarEnvelope_subset_cvarBox p α hqStar_env)
      hqStar_int).mpr rfl, mul_zero] at hg; linarith
  have hmin_le : ∀ t : ℝ, bregmanCVaRObj p α γ r X tStar ≤ bregmanCVaRObj p α γ r X t :=
    fun t ↦ by
      have hg := bregmanCVaRObj_sub_eq_div hp'.1 hα hγ hr X t hqStar_env
      have hnn := mul_nonneg (inv_nonneg.mpr hγ.le)
        (fermiDiracDiv_nonneg (cvarEnvelope_subset_cvarBox p α hqStar_env)
          (fermiDiracSigmoid_mem_interior_cvarBox hp'.1 hα
            (fermiDiracGrad p α r + γ • WithLp.toLp 2 (fun i ↦ X i - t))))
      linarith
  have hcvar_eq : bregmanCVaR p α γ r X = bregmanCVaRObj p α γ r X tStar :=
    bregmanCVaR_def p α γ r X ▸
      IsLeast.csInf_eq ⟨⟨tStar, rfl⟩, by rintro _ ⟨t, rfl⟩; exact hmin_le t⟩
  have hgreat : IsGreatest
      ((fun q ↦ discreteExpectation q X - γ⁻¹ * fermiDiracDiv p α q r) '' cvarEnvelope p α)
      (bregmanCVaR p α γ r X) := ⟨⟨qStar, hqStar_env, by rw [hcvar_eq, hval_qStar]⟩, by
    rintro _ ⟨q, hq, rfl⟩
    have hg := bregmanCVaRObj_sub_eq_div hp'.1 hα hγ hr X tStar hq
    have hnn := mul_nonneg (inv_nonneg.mpr hγ.le)
      (fermiDiracDiv_nonneg (cvarEnvelope_subset_cvarBox p α hq) hqStar_int)
    linarith⟩
  have huniq_q : ∀ q ∈ cvarEnvelope p α,
      discreteExpectation q X - γ⁻¹ * fermiDiracDiv p α q r = bregmanCVaR p α γ r X →
        q = qStar := fun q hq heq ↦ by
    have hg := bregmanCVaRObj_sub_eq_div hp'.1 hα hγ hr X tStar hq
    rw [← hcvar_eq, heq, sub_self, zero_eq_mul] at hg
    exact (fermiDiracDiv_eq_zero_iff (cvarEnvelope_subset_cvarBox p α hq) hqStar_int).mp
      (hg.resolve_left (inv_ne_zero hγ.ne'))
  exact ⟨tStar, ⟨fun t _ ↦ hmin_le t, hcvar_eq, htStar_sum, hqStar_envInt, hgreat, huniq_q⟩,
    fun t ⟨_, _, htsum, _, _, _⟩ ↦ htStar_uniq t htsum⟩

/-- Equivalence characterizing `IsMinOn (bregmanCVaRObj p α γ r X) Set.univ t` via the unit-sum
condition (`cor:optimal_t` of `arXiv:2606.11515`). -/
theorem isMinOn_bregmanCVaRObj_iff {n : ℕ} {p : Fin n → ℝ} {α γ : ℝ}
    (hp : IsPositiveProbVec p) (hα : α ∈ Set.Ioo 0 1) (hγ : 0 < γ)
    {r : EuclideanSpace ℝ (Fin n)} (hr : r ∈ interior (cvarBox p α)) (X : Fin n → ℝ) (t : ℝ) :
    IsMinOn (bregmanCVaRObj p α γ r X) Set.univ t ↔
      ∑ i : Fin n, fermiDiracSigmoid p α
        (fermiDiracGrad p α r + γ • WithLp.toLp 2 (fun i ↦ X i - t)) i = 1 := by
  have hp' := isPositiveProbVec_iff.mp hp
  obtain ⟨tStar, ⟨hmin, _, hsum, hqStar_envInt, _, _⟩, _⟩ :=
    bregmanCVaR_optimality hp hα hγ hr X
  let qStar := fermiDiracSigmoid p α
    (fermiDiracGrad p α r + γ • WithLp.toLp 2 (fun i ↦ X i - tStar))
  have hqStar_env := cvarEnvelopeInt_subset_cvarEnvelope p α hqStar_envInt
  refine ⟨fun ht_min ↦ ?_, fun htsum ↦ ?_⟩
  · have heq : bregmanCVaRObj p α γ r X t = bregmanCVaRObj p α γ r X tStar :=
      le_antisymm (ht_min (Set.mem_univ tStar)) (hmin (Set.mem_univ t))
    have hdiff_t := bregmanCVaRObj_sub_eq_div hp'.1 hα hγ hr X t hqStar_env
    have hdiff_s := bregmanCVaRObj_sub_eq_div hp'.1 hα hγ hr X tStar hqStar_env
    rw [(fermiDiracDiv_eq_zero_iff (cvarEnvelope_subset_cvarBox p α hqStar_env)
      (fermiDiracSigmoid_mem_interior_cvarBox hp'.1 hα _)).mpr rfl, mul_zero] at hdiff_s
    have hmul : γ⁻¹ * fermiDiracDiv p α qStar (fermiDiracSigmoid p α
        (fermiDiracGrad p α r + γ • WithLp.toLp 2 (fun i ↦ X i - t))) = 0 := by linarith
    have hq_eq := (fermiDiracDiv_eq_zero_iff (cvarEnvelope_subset_cvarBox p α hqStar_env)
      (fermiDiracSigmoid_mem_interior_cvarBox hp'.1 hα _)).mp
      ((mul_eq_zero.mp hmul).resolve_left (inv_ne_zero hγ.ne'))
    simpa only [← hq_eq] using hsum
  · obtain ⟨_, _, ht'_uniq⟩ := existsUnique_sum_fermiDiracSigmoid_eq_one hp hα hγ r X
    rw [(ht'_uniq t htsum).trans (ht'_uniq tStar hsum).symm]; exact hmin

/-- Dual representation of `bregmanCVaR` over `cvarEnvelope p α` (for Wave 2 proximal optimality):
`bregmanCVaR p α γ r X = sSup ((fun q ↦ discreteExpectation q X - γ⁻¹ * fermiDiracDiv p α q r) ''
cvarEnvelope p α)`. -/
theorem bregmanCVaR_eq_sSup {n : ℕ} {p : Fin n → ℝ} {α γ : ℝ}
    (hp : IsPositiveProbVec p) (hα : α ∈ Set.Ioo 0 1) (hγ : 0 < γ)
    {r : EuclideanSpace ℝ (Fin n)} (hr : r ∈ interior (cvarBox p α)) (X : Fin n → ℝ) :
    bregmanCVaR p α γ r X =
      sSup ((fun q ↦ discreteExpectation q X - γ⁻¹ * fermiDiracDiv p α q r) ''
        cvarEnvelope p α) :=
  let ⟨_, ⟨_, _, _, _, hgreat, _⟩, _⟩ := bregmanCVaR_optimality hp hα hγ hr X
  hgreat.csSup_eq.symm

end Papers.arxiv_2606_11515

end
