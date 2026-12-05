module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ricardo Gómez-Aíza, "Young-lattice
   diagonals and a doubly graded multiple-zeta decomposition of $e^γ$", arXiv:2608.22561 (v1),
   https://arxiv.org/abs/2608.22561v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn
public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Topology.Algebra.InfiniteSum.UniformOn
public import Mathlib.Topology.MetricSpace.Basic
public import Papers.arxiv_2608_22561.Defs

import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Normed.Ring.InfiniteProd
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Factorial.Cast
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import TauCeti.Analysis.Analytic.OfScalars
import TauCeti.Analysis.Normed.Ring.InfiniteProd

/-!
# Analytic and Combinatorial Tools for Infinite Products

General holomorphic infinite-product convergence, Weierstrass commutation of higher derivatives,
Cauchy estimates, conjugation reflection, Taylor coefficient extraction from power series and
products `∏' q, (1 + f q u)`, and ordered-tuple vs partition-multiplicity summation identities for
`arXiv:2608.22561v1`.

## Main declarations

* `differentiableOn_iteratedDeriv`, `tendstoLocallyUniformlyOn_iteratedDeriv`,
  `tendsto_taylorCoeff_of_tendstoLocallyUniformlyOn`: Weierstrass theorem for all higher complex
  derivatives.
* `cauchy_taylorCoeff_norm_le`, `tendstoUniformlyOn_taylorCoeff_of_tendstoUniformlyOn`: uniform
  Cauchy estimates for parameterized Taylor coefficients.
* `im_iteratedDeriv_zero_eq_zero_of_conj`: realness of Taylor coefficients at `0` under
  conjugation symmetry `f (conj u) = conj (f u)`.
* `hasProdLocallyUniformlyOn_one_add_of_compact_bound`,
  `tendstoUniformlyOn_tprod_one_add_of_dominated`: locally uniform and parameter-dominated
  convergence of infinite products `∏' q, (1 + f q x)`.
* `iteratedDeriv_tsum_pow_div_factorial`, `iteratedDeriv_finset_prod_div_factorial`,
  `iteratedDeriv_tprod_one_add_tsum_pow`: Taylor coefficient extraction from convergent power
  series, finite products, and infinite products.
* `equivStrictMonoFinsetCard`, `equivInjectiveToPermStrictMono`, `permTupleFinset`,
  `posTupleFinset`, `tsum_injective_div_partMultProd_eq_sum_permTuple`,
  `sum_posTuple_by_partition`: ordered-tuple, injective-tuple, and partition-multiplicity
  summation bridges.

## Source correspondence

Supports Sections 3–8 of `GomezYoungLattice.tex`
(`arXiv:2608.22561v1`).

## Formalization Notes

None.
-/

public section

open Filter Finset Metric Set
open scoped BigOperators ComplexConjugate ENNReal NNReal Nat Topology

namespace Papers.arxiv_2608_22561

section WeierstrassHigherDerivatives

/-- Every iterated derivative of a function holomorphic on an open set `U ⊆ ℂ` is holomorphic
on `U`. -/
theorem differentiableOn_iteratedDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {f : ℂ → E} {U : Set ℂ} (hU : IsOpen U) (hf : DifferentiableOn ℂ f U)
    (k : ℕ) : DifferentiableOn ℂ (iteratedDeriv k f) U := by
  induction k with
  | zero => simpa only [iteratedDeriv_zero] using hf
  | succ k ih => simpa only [iteratedDeriv_succ] using ih.deriv hU

/-- Under locally uniform convergence of holomorphic functions on an open set `U ⊆ ℂ`, every
order `k` iterated derivative converges locally uniformly on `U`. -/
theorem tendstoLocallyUniformlyOn_iteratedDeriv {ι : Type*} {p : Filter ι}
    {F : ι → ℂ → ℂ} {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hF : TendstoLocallyUniformlyOn F f p U) (hdiff : ∀ᶠ n in p, DifferentiableOn ℂ (F n) U)
    (k : ℕ) :
    TendstoLocallyUniformlyOn (fun n z ↦ iteratedDeriv k (F n) z) (iteratedDeriv k f) p U := by
  induction k with
  | zero => simpa only [iteratedDeriv_zero] using hF
  | succ k ih =>
    have hdiff_k : ∀ᶠ n in p, DifferentiableOn ℂ (fun z ↦ iteratedDeriv k (F n) z) U := by
      filter_upwards [hdiff] with n hn
      exact differentiableOn_iteratedDeriv hU hn k
    simpa only [Function.comp_def, ← iteratedDeriv_succ] using ih.deriv hdiff_k hU

/-- Pointwise convergence of the `k`-th iterated derivative at `z₀ ∈ U` under locally uniform
convergence of holomorphic functions on an open set `U ⊆ ℂ`. -/
theorem tendsto_iteratedDeriv_of_tendstoLocallyUniformlyOn {ι : Type*} {p : Filter ι}
    {F : ι → ℂ → ℂ} {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hF : TendstoLocallyUniformlyOn F f p U) (hdiff : ∀ᶠ n in p, DifferentiableOn ℂ (F n) U)
    {z₀ : ℂ} (hz₀ : z₀ ∈ U) (k : ℕ) :
    Tendsto (fun n ↦ iteratedDeriv k (F n) z₀) p (𝓝 (iteratedDeriv k f z₀)) :=
  (tendstoLocallyUniformlyOn_iteratedDeriv hU hF hdiff k).tendsto_at hz₀

/-- Pointwise convergence of the normalized Taylor coefficient `[u^m] F_n(u)` at `0` under
locally uniform convergence on an open neighborhood `U` of `0`. -/
theorem tendsto_taylorCoeff_of_tendstoLocallyUniformlyOn {ι : Type*} {p : Filter ι}
    {F : ι → ℂ → ℂ} {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (h0 : (0 : ℂ) ∈ U)
    (hF : TendstoLocallyUniformlyOn F f p U) (hdiff : ∀ᶠ n in p, DifferentiableOn ℂ (F n) U)
    (m : ℕ) :
    Tendsto (fun n ↦ iteratedDeriv m (F n) 0 / (m.factorial : ℂ)) p
      (𝓝 (iteratedDeriv m f 0 / (m.factorial : ℂ))) :=
  (tendsto_iteratedDeriv_of_tendstoLocallyUniformlyOn hU hF hdiff h0 m).div_const _

/-- Every `k`-th iterated derivative of the limit `f` on `U` is holomorphic on `U`. -/
theorem differentiableOn_iteratedDeriv_of_tendstoLocallyUniformlyOn {ι : Type*} {p : Filter ι}
    [p.NeBot] {F : ι → ℂ → ℂ} {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hF : TendstoLocallyUniformlyOn F f p U) (hdiff : ∀ᶠ n in p, DifferentiableOn ℂ (F n) U)
    (k : ℕ) :
    DifferentiableOn ℂ (iteratedDeriv k f) U :=
  differentiableOn_iteratedDeriv hU (hF.differentiableOn hdiff hU) k

/-- Cauchy estimate for the `m`-th Taylor coefficient of a function holomorphic on
`Metric.closedBall 0 r` (`0 < r`). -/
theorem cauchy_taylorCoeff_norm_le {f : ℂ → ℂ} {r C : ℝ} (hr : 0 < r)
    (hf : DifferentiableOn ℂ f (Metric.closedBall 0 r))
    (hbound : ∀ z ∈ Metric.sphere (0 : ℂ) r, ‖f z‖ ≤ C) (m : ℕ) :
    ‖iteratedDeriv m f 0 / (m.factorial : ℂ)‖ ≤ C / r ^ m := by
  have hint := hf.circleIntegral_one_div_sub_center_pow_smul hr m
  simp only [sub_zero, smul_eq_mul] at hint
  have hcircle :
      ‖∮ z in C(0, r), (1 / z ^ (m + 1)) * f z‖ ≤
        2 * Real.pi * r * (C / r ^ (m + 1)) := by
    refine circleIntegral.norm_integral_le_of_norm_le_const hr.le fun z hz ↦ ?_
    have hz_norm : ‖z‖ = r := by simpa [Metric.mem_sphere, dist_zero_right] using hz
    rw [norm_mul, norm_div, norm_one, norm_pow, hz_norm]
    have hdiv : (1 : ℝ) / r ^ (m + 1) * ‖f z‖ ≤ (1 / r ^ (m + 1)) * C :=
      mul_le_mul_of_nonneg_left (hbound z hz) (by positivity)
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hdiv
  rw [hint, norm_mul, norm_div, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one,
    Complex.norm_natCast] at hcircle
  have hr_pow : r ^ (m + 1) = r * r ^ m := by ring
  have hle : (2 * Real.pi) * ((m.factorial : ℝ)⁻¹ * ‖iteratedDeriv m f 0‖) ≤
      (2 * Real.pi) * (C / r ^ m) := by
    calc
      (2 * Real.pi) * ((m.factorial : ℝ)⁻¹ * ‖iteratedDeriv m f 0‖)
        = (2 * Real.pi / (m.factorial : ℝ)) * ‖iteratedDeriv m f 0‖ := by ring
      _ ≤ 2 * Real.pi * r * (C / r ^ (m + 1)) := hcircle
      _ = (2 * Real.pi) * (C / r ^ m) := by
        rw [hr_pow]
        field_simp [hr.ne']
  rw [norm_div, Complex.norm_natCast, div_eq_mul_inv, mul_comm _ ((m.factorial : ℝ)⁻¹)]
  exact le_of_mul_le_mul_left hle (by positivity)

/-- Uniform Cauchy convergence of Taylor coefficients at `0`: if `F n u z → f u z` uniformly on
`Metric.closedBall 0 r ×ˢ K` (`0 < r`), then `[u^m] F n · z → [u^m] f · z` uniformly on `K`.
-/
theorem tendstoUniformlyOn_taylorCoeff_of_tendstoUniformlyOn
    {ι P : Type*} {p : Filter ι} {F : ι → ℂ → P → ℂ} {f : ℂ → P → ℂ} {r : ℝ} (hr : 0 < r)
    {K : Set P}
    (hF : TendstoUniformlyOn (fun n (x : ℂ × P) ↦ F n x.1 x.2)
      (fun x ↦ f x.1 x.2) p (Metric.closedBall (0 : ℂ) r ×ˢ K))
    (hdiff : ∀ᶠ n in p, ∀ z ∈ K, DifferentiableOn ℂ (fun u ↦ F n u z) (Metric.closedBall 0 r))
    (hdiff_lim : ∀ z ∈ K, DifferentiableOn ℂ (fun u ↦ f u z) (Metric.closedBall 0 r))
    (m : ℕ) :
    TendstoUniformlyOn (fun n z ↦ iteratedDeriv m (fun u ↦ F n u z) 0 / (m.factorial : ℂ))
      (fun z ↦ iteratedDeriv m (fun u ↦ f u z) 0 / (m.factorial : ℂ)) p K := by
  rw [Metric.tendstoUniformlyOn_iff] at hF ⊢
  intro ε hε
  have hδ_pos : 0 < (ε / 2) * r ^ m := by positivity
  filter_upwards [hF ((ε / 2) * r ^ m) hδ_pos, hdiff] with n hn hdn z hz
  have hdiff_sub : DifferentiableOn ℂ (fun u ↦ f u z - F n u z) (Metric.closedBall 0 r) :=
    (hdiff_lim z hz).sub (hdn z hz)
  have hbound : ∀ u ∈ Metric.sphere (0 : ℂ) r, ‖f u z - F n u z‖ ≤ (ε / 2) * r ^ m := by
    intro u hu
    have hu_mem : (u, z) ∈ Metric.closedBall (0 : ℂ) r ×ˢ K :=
      ⟨Metric.sphere_subset_closedBall hu, hz⟩
    simpa [dist_eq_norm] using (hn (u, z) hu_mem).le
  have hcoeff := cauchy_taylorCoeff_norm_le hr hdiff_sub hbound m
  have hopen_ball : Metric.ball (0 : ℂ) r ∈ 𝓝 (0 : ℂ) := Metric.ball_mem_nhds 0 hr
  have hsub_deriv : iteratedDeriv m (fun u ↦ f u z - F n u z) 0 =
      iteratedDeriv m (fun u ↦ f u z) 0 - iteratedDeriv m (fun u ↦ F n u z) 0 := by
    have hcont1 : ContDiffAt ℂ m (fun u ↦ f u z) 0 :=
      (((hdiff_lim z hz).mono Metric.ball_subset_closedBall).contDiffOn
        Metric.isOpen_ball 0 (Metric.mem_ball_self hr)).contDiffAt hopen_ball
    have hcont2 : ContDiffAt ℂ m (fun u ↦ F n u z) 0 :=
      (((hdn z hz).mono Metric.ball_subset_closedBall).contDiffOn
        Metric.isOpen_ball 0 (Metric.mem_ball_self hr)).contDiffAt hopen_ball
    exact iteratedDeriv_sub hcont1 hcont2
  rw [hsub_deriv, sub_div] at hcoeff
  rw [dist_eq_norm]
  have hrpow : (r ^ m) ≠ 0 := pow_ne_zero m hr.ne'
  calc
    ‖iteratedDeriv m (fun u ↦ f u z) 0 / (m.factorial : ℂ) -
        iteratedDeriv m (fun u ↦ F n u z) 0 / (m.factorial : ℂ)‖
      ≤ ((ε / 2) * r ^ m) / r ^ m := hcoeff
    _ = ε / 2 := by field_simp [hrpow]
    _ < ε := half_lt_self hε

end WeierstrassHigherDerivatives

section SchwarzReflectionAndPowerSeries

/-- If `f : ℂ → ℂ` is holomorphic near `0` and real-valued on a real neighborhood of `0`, then
all iterated derivatives of `f` at `0` have zero imaginary part. -/
theorem im_iteratedDeriv_zero_eq_zero_of_real {f : ℂ → ℂ}
    (hdiff : ∀ᶠ u in 𝓝 (0 : ℂ), DifferentiableAt ℂ f u)
    (him : ∀ᶠ x : ℝ in 𝓝 (0 : ℝ), (f (x : ℂ)).im = 0) (n : ℕ) :
    (iteratedDeriv n f 0).im = 0 := by
  induction n generalizing f with
  | zero =>
    rw [iteratedDeriv_zero]
    simpa [Complex.ofReal_zero] using him.self_of_nhds
  | succ n ih =>
    have hdiff' : ∀ᶠ u in 𝓝 (0 : ℂ), DifferentiableAt ℂ (deriv f) u := by
      rcases _root_.eventually_nhds_iff.mp hdiff with ⟨s, hs, hs_open, hs0⟩
      refine _root_.eventually_nhds_iff.mpr ⟨s, fun u hu ↦ ?_, hs_open, hs0⟩
      have hd : DifferentiableOn ℂ f s := fun w hw ↦ (hs w hw).differentiableWithinAt
      exact (hd.deriv hs_open u hu).differentiableAt (hs_open.mem_nhds hu)
    have him' : ∀ᶠ x : ℝ in 𝓝 (0 : ℝ), (deriv f (x : ℂ)).im = 0 := by
      have hcont : Tendsto (fun x : ℝ ↦ (x : ℂ)) (𝓝 (0 : ℝ)) (𝓝 (0 : ℂ)) :=
        Complex.ofRealCLM.continuous.continuousAt
      filter_upwards [hcont.eventually hdiff, eventually_eventually_nhds.mpr him] with x hx hfx
      have hd1 : HasDerivAt (fun t : ℝ ↦ (f (t : ℂ)).im) (deriv f (x : ℂ)).im x := by
        simpa only [Function.comp_def, Complex.imCLM_apply] using
          Complex.imCLM.hasFDerivAt.comp_hasDerivAt x hx.hasDerivAt.comp_ofReal
      have hd0 : HasDerivAt (fun t : ℝ ↦ (f (t : ℂ)).im) 0 x :=
        (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hfx
      exact hd1.unique hd0
    rw [iteratedDeriv_succ']
    exact ih hdiff' him'

/-- If `f : ℂ → ℂ` satisfies `f (conj u) = conj (f u)` near `0` and is holomorphic near `0`,
then all iterated derivatives of `f` at `0` are real. -/
theorem im_iteratedDeriv_zero_eq_zero_of_conj {f : ℂ → ℂ}
    (hdiff : ∀ᶠ u in 𝓝 (0 : ℂ), DifferentiableAt ℂ f u)
    (hconj : ∀ᶠ u in 𝓝 (0 : ℂ), f (conj u) = conj (f u)) (n : ℕ) :
    (iteratedDeriv n f 0).im = 0 := by
  have hcont : Tendsto (fun x : ℝ ↦ (x : ℂ)) (𝓝 (0 : ℝ)) (𝓝 (0 : ℂ)) :=
    Complex.ofRealCLM.continuous.continuousAt
  refine im_iteratedDeriv_zero_eq_zero_of_real hdiff ?_ n
  filter_upwards [hcont.eventually hconj] with x hx
  rw [Complex.conj_ofReal] at hx
  have him_eq := congrArg Complex.im hx
  simp only [Complex.conj_im] at him_eq
  linarith

/-- If `f : ℂ → ℂ` is holomorphic near `0` and `f (conj u) = conj (f u)` near `0`, then
`iteratedDeriv n f 0 / n!` equals the real cast of its real part. -/
theorem ofReal_re_taylorCoeff_eq_of_conj {f : ℂ → ℂ}
    (hdiff : ∀ᶠ u in 𝓝 (0 : ℂ), DifferentiableAt ℂ f u)
    (hconj : ∀ᶠ u in 𝓝 (0 : ℂ), f (conj u) = conj (f u)) (n : ℕ) :
    (((iteratedDeriv n f 0 / (n.factorial : ℂ)).re : ℝ) : ℂ) =
      iteratedDeriv n f 0 / (n.factorial : ℂ) := by
  have him : (iteratedDeriv n f 0).im = 0 :=
    im_iteratedDeriv_zero_eq_zero_of_conj hdiff hconj n
  apply Complex.ext
  · simp
  · rw [Complex.ofReal_im, Complex.div_natCast_im, him, zero_div]

private lemma ofScalars_radius_pos_of_summable {c : ℕ → ℂ} {r : ℝ} (hr : 0 < r)
    (hc : Summable fun k ↦ ‖c k‖ * r ^ k) :
    ENNReal.ofReal r ≤ (FormalMultilinearSeries.ofScalars ℂ c).radius := by
  obtain ⟨M, hM⟩ := hc.tendsto_atTop_zero.bddAbove_range
  let M₀ : ℝ≥0 := ⟨M, (mul_nonneg (norm_nonneg (c 0)) (pow_nonneg hr.le 0)).trans
    (hM (Set.mem_range_self 0))⟩
  let r₀ : ℝ≥0 := ⟨r, hr.le⟩
  have hr_eq : ENNReal.ofReal r = (r₀ : ℝ≥0∞) := ENNReal.ofReal_eq_coe_nnreal hr.le
  rw [hr_eq]
  refine (FormalMultilinearSeries.ofScalars ℂ c).le_radius_of_bound M₀ fun k ↦ ?_
  rw [FormalMultilinearSeries.ofScalars_norm]
  exact hM (Set.mem_range_self k)

/-- If `∑' k, ‖c k‖ * r ^ k` converges for some `r > 0`, then `u ↦ ∑' k, c k * u ^ k` is
holomorphic on `Metric.ball 0 r`. -/
theorem differentiableOn_tsum_pow_of_summable {c : ℕ → ℂ} {r : ℝ} (hr : 0 < r)
    (hc : Summable fun k ↦ ‖c k‖ * r ^ k) :
    DifferentiableOn ℂ (fun u : ℂ ↦ ∑' k : ℕ, c k * u ^ k) (Metric.ball 0 r) := by
  have hrad : (0 : ℝ≥0∞) < (FormalMultilinearSeries.ofScalars ℂ c).radius :=
    lt_of_lt_of_le (ENNReal.ofReal_pos.mpr hr) (ofScalars_radius_pos_of_summable hr hc)
  have hfps := (FormalMultilinearSeries.ofScalars ℂ c).hasFPowerSeriesOnBall hrad
  have han : AnalyticOnNhd ℂ (FormalMultilinearSeries.ofScalarsSum (E := ℂ) c)
      (Metric.eball 0 (FormalMultilinearSeries.ofScalars ℂ c).radius) := by
    simpa [FormalMultilinearSeries.ofScalarsSum] using hfps.analyticOnNhd
  have heq : FormalMultilinearSeries.ofScalarsSum (E := ℂ) c =
      fun u : ℂ ↦ ∑' k : ℕ, c k * u ^ k := by
    ext u
    simp [FormalMultilinearSeries.ofScalarsSum_eq_tsum, smul_eq_mul]
  rw [heq] at han
  refine (han.differentiableOn).mono fun u hu ↦ ?_
  rw [Metric.mem_ball, dist_zero_right] at hu
  rw [Metric.mem_eball, edist_dist, dist_zero_right]
  exact ((ENNReal.ofReal_lt_ofReal_iff hr).mpr hu).trans_le
    (ofScalars_radius_pos_of_summable hr hc)

/-- If `∑' k, ‖c k‖ * r ^ k` converges for all `r > 0`, then `u ↦ ∑' k, c k * u ^ k` is entire.
-/
theorem differentiable_tsum_pow_of_summable {c : ℕ → ℂ}
    (hc : ∀ r : ℝ, 0 < r → Summable fun k ↦ ‖c k‖ * r ^ k) :
    Differentiable ℂ (fun u : ℂ ↦ ∑' k : ℕ, c k * u ^ k) := by
  intro u
  have hr : 0 < ‖u‖ + 1 := by positivity
  have hd := differentiableOn_tsum_pow_of_summable hr (hc (‖u‖ + 1) hr)
  refine hd.differentiableAt (Metric.isOpen_ball.mem_nhds ?_)
  simp [Metric.mem_ball, dist_zero_right]

/-- If `∑' k, ‖c k‖ * r ^ k` converges for some `r > 0`, then the `m`-th normalized Taylor
coefficient at `0` of `u ↦ ∑' k, c k * u ^ k` equals `c m`. -/
theorem iteratedDeriv_tsum_pow_div_factorial {c : ℕ → ℂ} {r : ℝ} (hr : 0 < r)
    (hc : Summable fun k ↦ ‖c k‖ * r ^ k) (m : ℕ) :
    iteratedDeriv m (fun u : ℂ ↦ ∑' k : ℕ, c k * u ^ k) 0 / (m.factorial : ℂ) = c m := by
  have hrad : (0 : ℝ≥0∞) < (FormalMultilinearSeries.ofScalars ℂ c).radius :=
    lt_of_lt_of_le (ENNReal.ofReal_pos.mpr hr) (ofScalars_radius_pos_of_summable hr hc)
  have heq : FormalMultilinearSeries.ofScalarsSum (E := ℂ) c =
      fun u : ℂ ↦ ∑' k : ℕ, c k * u ^ k := by
    ext u
    simp [FormalMultilinearSeries.ofScalarsSum_eq_tsum, smul_eq_mul]
  rw [← heq, FormalMultilinearSeries.iteratedDeriv_ofScalarsSum_zero c hrad m]
  have hm0 : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  field_simp [hm0]

end SchwarzReflectionAndPowerSeries

section InfiniteProductsAndTaylorExpansion

/-- Locally uniform convergence of an infinite product `∏' q, (1 + f q x)` on an open subset
`U` of a locally compact space under locally summable uniform bounds. -/
theorem hasProdLocallyUniformlyOn_one_add_of_compact_bound
    {α : Type*} [TopologicalSpace α] [LocallyCompactSpace α]
    {f : ℕ → α → ℂ} {U : Set α} (hU : IsOpen U) (hcts : ∀ q : ℕ, ContinuousOn (f q) U)
    (hbound : ∀ K ⊆ U, IsCompact K → ∃ u : ℕ → ℝ, Summable u ∧
      ∀ᶠ q in atTop, ∀ x ∈ K, ‖f q x‖ ≤ u q) :
    HasProdLocallyUniformlyOn (fun q x ↦ 1 + f q x) (fun x ↦ ∏' q : ℕ, (1 + f q x)) U := by
  refine hasProdLocallyUniformlyOn_of_forall_compact hU fun K hKU hK ↦ ?_
  obtain ⟨u, hu, hle⟩ := hbound K hKU hK
  exact Summable.hasProdUniformlyOn_nat_one_add hK hu hle fun q ↦ (hcts q).mono hKU

/-- Holomorphicity of an infinite product `∏' q, (1 + f q u)` on an open set `U ⊆ ℂ` under
locally summable bounds. -/
theorem differentiableOn_tprod_one_add_of_compact_bound
    {f : ℕ → ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hf : ∀ q : ℕ, DifferentiableOn ℂ (f q) U)
    (hbound : ∀ K ⊆ U, IsCompact K → ∃ u : ℕ → ℝ, Summable u ∧
      ∀ᶠ q in atTop, ∀ z ∈ K, ‖f q z‖ ≤ u q) :
    DifferentiableOn ℂ (fun z ↦ ∏' q : ℕ, (1 + f q z)) U := by
  have hprod := hasProdLocallyUniformlyOn_one_add_of_compact_bound hU
    (fun q ↦ (hf q).continuousOn) hbound
  refine hprod.tendstoLocallyUniformlyOn_finsetRange.differentiableOn ?_ hU
  refine Eventually.of_forall fun N ↦ ?_
  induction N with
  | zero => simpa only [Finset.range_zero, Finset.prod_empty] using differentiableOn_const _
  | succ N ih =>
    have heq : (fun z ↦ ∏ i ∈ Finset.range (N + 1), (1 + f i z)) =
        fun z ↦ (∏ i ∈ Finset.range N, (1 + f i z)) * (1 + f N z) := by
      ext z; exact Finset.prod_range_succ _ N
    rw [heq]; exact ih.mul ((differentiableOn_const _).add (hf N))

private lemma tendstoUniformlyOn_mul_of_bdd {ι α : Type*} {flt : Filter ι}
    {F₁ F₂ : ι → α → ℂ} {f₁ f₂ : α → ℂ} {K : Set α} {M₁ M₂ : ℝ}
    (hM₁ : 0 < M₁) (hM₂ : 0 < M₂)
    (hF₁ : TendstoUniformlyOn F₁ f₁ flt K) (hF₂ : TendstoUniformlyOn F₂ f₂ flt K)
    (hb₁ : ∀ x ∈ K, ‖f₁ x‖ ≤ M₁) (hb₂ : ∀ᶠ t in flt, ∀ x ∈ K, ‖F₂ t x‖ ≤ M₂) :
    TendstoUniformlyOn (fun t x ↦ F₁ t x * F₂ t x) (fun x ↦ f₁ x * f₂ x) flt K := by
  rw [Metric.tendstoUniformlyOn_iff] at hF₁ hF₂ ⊢
  intro ε hε
  filter_upwards [hF₁ (ε / (2 * M₂)) (by positivity), hF₂ (ε / (2 * M₁)) (by positivity), hb₂]
    with t ht₁ ht₂ h2 x hx
  have hd : F₁ t x * F₂ t x - f₁ x * f₂ x =
      (F₁ t x - f₁ x) * F₂ t x + f₁ x * (F₂ t x - f₂ x) := by ring
  rw [dist_eq_norm, norm_sub_rev, hd]
  have h1 := ht₁ x hx; have h2' := ht₂ x hx
  rw [dist_eq_norm, norm_sub_rev] at h1 h2'
  calc
    ‖(F₁ t x - f₁ x) * F₂ t x + f₁ x * (F₂ t x - f₂ x)‖
      ≤ ‖F₁ t x - f₁ x‖ * ‖F₂ t x‖ + ‖f₁ x‖ * ‖F₂ t x - f₂ x‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
    _ ≤ ‖F₁ t x - f₁ x‖ * M₂ + M₁ * ‖F₂ t x - f₂ x‖ :=
        add_le_add (mul_le_mul_of_nonneg_left (h2 x hx) (norm_nonneg _))
          (mul_le_mul_of_nonneg_right (hb₁ x hx) (norm_nonneg _))
    _ < (ε / (2 * M₂)) * M₂ + M₁ * (ε / (2 * M₁)) :=
        add_lt_add (mul_lt_mul_of_pos_right h1 hM₂) (mul_lt_mul_of_pos_left h2' hM₁)
    _ = ε := by field_simp [hM₁.ne', hM₂.ne']; ring

private lemma tendstoUniformlyOn_const_fun {ι α : Type*} {flt : Filter ι} {K : Set α} (c : ℂ) :
    TendstoUniformlyOn (fun (_ : ι) (_ : α) ↦ c) (fun _ ↦ c) flt K :=
  Metric.tendstoUniformlyOn_iff.mpr fun _ hε ↦ Eventually.of_forall fun _ _ _ ↦ by
    simpa [dist_self] using hε

/-- Dominated uniform convergence of parameterized infinite products: if `g t q x → h q x`
uniformly on `K` for each `q` and `‖g t q x‖ ≤ w q` uniformly on `K` with `Summable w`, then
`∏' q, (1 + g t q x) → ∏' q, (1 + h q x)` uniformly on `K`. -/
theorem tendstoUniformlyOn_tprod_one_add_of_dominated {ι α : Type*} {flt : Filter ι}
    {g : ι → ℕ → α → ℂ} {h : ℕ → α → ℂ} {K : Set α} {w : ℕ → ℝ} (hw : Summable w)
    (htend : ∀ q : ℕ, TendstoUniformlyOn (fun t x ↦ g t q x) (h q) flt K)
    (hbound : ∀ᶠ t in flt, ∀ q : ℕ, ∀ x ∈ K, ‖g t q x‖ ≤ w q) :
    TendstoUniformlyOn (fun t x ↦ ∏' q : ℕ, (1 + g t q x))
      (fun x ↦ ∏' q : ℕ, (1 + h q x)) flt K := by
  rcases eq_or_neBot flt with rfl | _
  · rw [Metric.tendstoUniformlyOn_iff]; intro _ _; simp
  rcases Set.eq_empty_or_nonempty K with rfl | ⟨x₀, hx₀⟩
  · simp [Metric.tendstoUniformlyOn_iff]
  have hw_h : ∀ q : ℕ, ∀ x ∈ K, ‖h q x‖ ≤ w q := fun q x hx ↦
    le_of_tendsto ((htend q).tendsto_at hx).norm (hbound.mono fun t ht ↦ ht q x hx)
  have hw0 : ∀ q : ℕ, 0 ≤ w q := fun q ↦ (norm_nonneg (h q x₀)).trans (hw_h q x₀ hx₀)
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  let E := Real.exp (∑' q : ℕ, w q)
  have hE_pos : 0 < E := Real.exp_pos _
  have htail_lim : Tendsto (fun Q : ℕ ↦ ∑' q : ℕ, w (q + Q)) atTop (𝓝 0) := by
    have hsum_eq : (fun Q : ℕ ↦ ∑' q : ℕ, w (q + Q)) =
        fun Q : ℕ ↦ ∑' q : ℕ, w q - ∑ q ∈ Finset.range Q, w q := by
      ext Q; linarith [hw.sum_add_tsum_nat_add Q]
    rw [hsum_eq, ← sub_self (∑' q : ℕ, w q)]
    exact (tendsto_const_nhds (x := ∑' q : ℕ, w q)).sub hw.hasSum.tendsto_sum_nat
  have hexp_tail :
      Tendsto (fun Q : ℕ ↦ E * (Real.exp (∑' q : ℕ, w (q + Q)) - 1)) atTop (𝓝 0) := by
    have h0 : E * (Real.exp 0 - 1) = 0 := by simp
    rw [← h0]
    exact tendsto_const_nhds.mul ((Real.continuous_exp.tendsto 0 |>.comp htail_lim).sub
      tendsto_const_nhds)
  obtain ⟨Q, hQ⟩ := (hexp_tail.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε / 3))).exists
  have hfin : TendstoUniformlyOn (fun t x ↦ ∏ q ∈ Finset.range Q, (1 + g t q x))
      (fun x ↦ ∏ q ∈ Finset.range Q, (1 + h q x)) flt K := by
    clear hQ hexp_tail htail_lim
    induction Q with
    | zero => simpa only [Finset.range_zero, Finset.prod_empty] using tendstoUniformlyOn_const_fun 1
    | succ Q ih =>
      have heq1 : (fun t x ↦ ∏ q ∈ Finset.range (Q + 1), (1 + g t q x)) =
          fun t x ↦ (∏ q ∈ Finset.range Q, (1 + g t q x)) * (1 + g t Q x) := by
        ext t x; exact Finset.prod_range_succ _ Q
      have heq2 : (fun x ↦ ∏ q ∈ Finset.range (Q + 1), (1 + h q x)) =
          fun x ↦ (∏ q ∈ Finset.range Q, (1 + h q x)) * (1 + h Q x) := by
        ext x; exact Finset.prod_range_succ _ Q
      rw [heq1, heq2]
      refine tendstoUniformlyOn_mul_of_bdd hE_pos (by linarith [hw0 Q] : 0 < 1 + w Q) ih
        ((tendstoUniformlyOn_const_fun 1).add (htend Q)) (fun x hx ↦ ?_) ?_
      · calc
          ‖∏ q ∈ Finset.range Q, (1 + h q x)‖
            ≤ ∏ q ∈ Finset.range Q, ‖1 + h q x‖ := Finset.norm_prod_le _ _
          _ ≤ ∏ q ∈ Finset.range Q, (1 + w q) := Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _)
              fun q _ ↦ (norm_add_le _ _).trans (by simpa using hw_h q x hx)
          _ ≤ Real.exp (∑ q ∈ Finset.range Q, w q) :=
              Real.prod_one_add_le_exp_sum _ fun q ↦ hw0 q
          _ ≤ E := Real.exp_le_exp.2 (hw.sum_le_tsum _ fun q _ ↦ hw0 q)
      · filter_upwards [hbound] with t ht x hx
        exact (norm_add_le _ _).trans (by simpa using ht Q x hx)
  rw [Metric.tendstoUniformlyOn_iff] at hfin
  filter_upwards [hfin (ε / 3) (by positivity), hbound] with t ht_fin ht_bd x hx
  have hsum_g : Summable fun q ↦ ‖g t (q + Q) x‖ :=
    ((summable_nat_add_iff Q).mpr hw).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun q ↦ ht_bd (q + Q) x hx)
  have hsum_h : Summable fun q ↦ ‖h (q + Q) x‖ :=
    ((summable_nat_add_iff Q).mpr hw).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun q ↦ hw_h (q + Q) x hx)
  have hsplit_g : ∏' q : ℕ, (1 + g t q x) =
      (∏ q ∈ Finset.range Q, (1 + g t q x)) * ∏' q : ℕ, (1 + g t (q + Q) x) :=
    (Multipliable.prod_mul_tprod_nat_mul' (f := fun q ↦ 1 + g t q x) (k := Q)
      (multipliable_one_add_of_summable hsum_g)).symm
  have hsplit_h : ∏' q : ℕ, (1 + h q x) =
      (∏ q ∈ Finset.range Q, (1 + h q x)) * ∏' q : ℕ, (1 + h (q + Q) x) :=
    (Multipliable.prod_mul_tprod_nat_mul' (f := fun q ↦ 1 + h q x) (k := Q)
      (multipliable_one_add_of_summable hsum_h)).symm
  let A := ∏ q ∈ Finset.range Q, (1 + g t q x)
  let B := ∏' q : ℕ, (1 + g t (q + Q) x)
  let A' := ∏ q ∈ Finset.range Q, (1 + h q x)
  let B' := ∏' q : ℕ, (1 + h (q + Q) x)
  have hA_le : ‖A‖ ≤ E := by
    calc
      ‖A‖ ≤ ∏ q ∈ Finset.range Q, ‖1 + g t q x‖ := Finset.norm_prod_le _ _
      _ ≤ ∏ q ∈ Finset.range Q, (1 + w q) := Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _)
          fun q _ ↦ (norm_add_le _ _).trans (by simpa using ht_bd q x hx)
      _ ≤ Real.exp (∑ q ∈ Finset.range Q, w q) := Real.prod_one_add_le_exp_sum _ fun q ↦ hw0 q
      _ ≤ E := Real.exp_le_exp.2 (hw.sum_le_tsum _ fun q _ ↦ hw0 q)
  have hA'_le : ‖A'‖ ≤ E := by
    calc
      ‖A'‖ ≤ ∏ q ∈ Finset.range Q, ‖1 + h q x‖ := Finset.norm_prod_le _ _
      _ ≤ ∏ q ∈ Finset.range Q, (1 + w q) := Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _)
          fun q _ ↦ (norm_add_le _ _).trans (by simpa using hw_h q x hx)
      _ ≤ Real.exp (∑ q ∈ Finset.range Q, w q) := Real.prod_one_add_le_exp_sum _ fun q ↦ hw0 q
      _ ≤ E := Real.exp_le_exp.2 (hw.sum_le_tsum _ fun q _ ↦ hw0 q)
  have hB_le : ‖B - 1‖ ≤ Real.exp (∑' q : ℕ, w (q + Q)) - 1 :=
    (TauCeti.norm_tprod_one_add_sub_one_le hsum_g).trans (sub_le_sub_right (Real.exp_le_exp.2
      (hsum_g.tsum_le_tsum (fun q ↦ ht_bd (q + Q) x hx) ((summable_nat_add_iff Q).mpr hw))) 1)
  have hB'_le : ‖B' - 1‖ ≤ Real.exp (∑' q : ℕ, w (q + Q)) - 1 :=
    (TauCeti.norm_tprod_one_add_sub_one_le hsum_h).trans (sub_le_sub_right (Real.exp_le_exp.2
      (hsum_h.tsum_le_tsum (fun q ↦ hw_h (q + Q) x hx) ((summable_nat_add_iff Q).mpr hw))) 1)
  have hdiff_id : A * B - A' * B' = A * (B - 1) - A' * (B' - 1) + (A - A') := by ring
  have hfin_x : ‖A - A'‖ < ε / 3 := by simpa [dist_eq_norm, norm_sub_rev] using ht_fin x hx
  rw [dist_eq_norm, norm_sub_rev, hsplit_g, hsplit_h]
  change ‖A * B - A' * B'‖ < ε
  rw [hdiff_id]
  calc
    ‖A * (B - 1) - A' * (B' - 1) + (A - A')‖
      ≤ ‖A * (B - 1) - A' * (B' - 1)‖ + ‖A - A'‖ := norm_add_le _ _
    _ ≤ (‖A * (B - 1)‖ + ‖A' * (B' - 1)‖) + ‖A - A'‖ := by gcongr; exact norm_sub_le _ _
    _ ≤ (‖A‖ * ‖B - 1‖ + ‖A'‖ * ‖B' - 1‖) + ‖A - A'‖ := by
        gcongr <;> exact norm_mul_le _ _
    _ ≤ (E * (Real.exp (∑' q : ℕ, w (q + Q)) - 1) +
          E * (Real.exp (∑' q : ℕ, w (q + Q)) - 1)) + ‖A - A'‖ := by gcongr
    _ < ε / 3 + ε / 3 + ε / 3 := by linarith
    _ = ε := by ring

private lemma contDiffAt_finset_prod {ι : Type*} (s : Finset ι) {F : ι → ℂ → ℂ} {c : ℂ}
    (hF : ∀ i ∈ s, ContDiffAt ℂ (⊤ : WithTop ℕ∞) (F i) c) :
    ContDiffAt ℂ (⊤ : WithTop ℕ∞) (fun u ↦ ∏ i ∈ s, F i u) c := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using contDiffAt_const
  | @insert b t hb ih =>
    have h1 := hF b (Finset.mem_insert_self b t)
    have h2 := ih fun j hj ↦ hF j (Finset.mem_insert_of_mem hj)
    simpa only [Finset.prod_insert hb] using h1.mul h2

/-- Taylor coefficient extraction for a finite product of holomorphic functions:
`iteratedDeriv m (∏ i ∈ s, F i) c / m!` equals the `s.finsuppAntidiag m` convolution sum. -/
theorem iteratedDeriv_finset_prod_div_factorial {ι : Type*} [DecidableEq ι]
    (s : Finset ι) {F : ι → ℂ → ℂ} {c : ℂ} (m : ℕ)
    (hF : ∀ i ∈ s, ContDiffAt ℂ (⊤ : WithTop ℕ∞) (F i) c) :
    iteratedDeriv m (fun u ↦ ∏ i ∈ s, F i u) c / (m.factorial : ℂ) =
      ∑ e ∈ s.finsuppAntidiag m,
        ∏ i ∈ s, (iteratedDeriv (e i) (F i) c / ((e i).factorial : ℂ)) := by
  induction s using Finset.induction_on generalizing m with
  | empty =>
    simp only [Finset.prod_empty, Finset.finsuppAntidiag_empty]
    cases m <;> simp [iteratedDeriv_const]
  | @insert a s ha ih =>
    have ha_cd := hF a (Finset.mem_insert_self a s)
    have hs_cd : ∀ i ∈ s, ContDiffAt ℂ (⊤ : WithTop ℕ∞) (F i) c :=
      fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)
    have hprod_cd := contDiffAt_finset_prod s hs_cd
    have hfun : (fun u ↦ ∏ i ∈ insert a s, F i u) = F a * (fun u ↦ ∏ i ∈ s, F i u) := by
      ext u; exact Finset.prod_insert ha
    rw [hfun, iteratedDeriv_mul (ha_cd.of_le le_top) (hprod_cd.of_le le_top), Finset.sum_div]
    have hlhs :
        ∑ i ∈ Finset.range (m + 1),
            (m.choose i : ℂ) * iteratedDeriv i (F a) c *
              iteratedDeriv (m - i) (fun u ↦ ∏ j ∈ s, F j u) c / (m.factorial : ℂ) =
          ∑ p ∈ Finset.antidiagonal m,
            (iteratedDeriv p.1 (F a) c / (p.1.factorial : ℂ)) *
              (iteratedDeriv p.2 (fun u ↦ ∏ j ∈ s, F j u) c / (p.2.factorial : ℂ)) := by
      symm
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j ↦ (iteratedDeriv i (F a) c / (i.factorial : ℂ)) *
          (iteratedDeriv j (fun u ↦ ∏ k ∈ s, F k u) c / (j.factorial : ℂ)))]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hch : (m.choose i : ℂ) * (i.factorial : ℂ) * ((m - i).factorial : ℂ) =
          (m.factorial : ℂ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial him
      have hfac_i : (i.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
      have hfac_mi : ((m - i).factorial : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m - i))
      have hch0 : (m.choose i : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos him).ne'
      rw [← hch]; field_simp [hfac_i, hfac_mi, hch0]
    rw [hlhs, Finset.finsuppAntidiag_insert ha m, Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [ih p.2 hs_cd, Finset.mul_sum, Finset.sum_map]
      rw [← Finset.sum_attach (s.finsuppAntidiag p.2)
        (fun e ↦ iteratedDeriv p.1 (F a) c / (p.1.factorial : ℂ) *
          ∏ i ∈ s, iteratedDeriv (e i) (F i) c / ((e i).factorial : ℂ))]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      change iteratedDeriv p.1 (F a) c / (p.1.factorial : ℂ) *
          ∏ i ∈ s, iteratedDeriv (e.1 i) (F i) c / ((e.1 i).factorial : ℂ) =
        ∏ i ∈ insert a s,
          iteratedDeriv ((e.1.update a p.1) i) (F i) c / (((e.1.update a p.1) i).factorial : ℂ)
      rw [Finset.prod_insert ha]
      simp only [Finsupp.coe_update, Function.update_self]
      congr 1
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      have hja : j ≠ a := fun h ↦ ha (h ▸ hj)
      simp only [Function.update_of_ne hja]
    · intro p hp q hq hpq
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro f hf1 hf2
      rw [Finset.mem_map] at hf1 hf2
      rcases hf1 with ⟨e1, _, rfl⟩
      rcases hf2 with ⟨e2, _, hfeq⟩
      change e2.1.update a q.1 = e1.1.update a p.1 at hfeq
      have ha_eq : (e2.1.update a q.1) a = (e1.1.update a p.1) a := congrArg (· a) hfeq
      simp only [Finsupp.coe_update, Function.update_self] at ha_eq
      have hp1 := Finset.mem_antidiagonal.mp hp
      have hq1 := Finset.mem_antidiagonal.mp hq
      exact hpq (Prod.ext ha_eq.symm (by omega))

/-- If `∀ i, Summable fun n ↦ ‖c i n‖`, then the tuple product `q : Fin d → ℕ ↦ ∏ i, c i (q i)`
is norm-summable (and hence summable). -/
theorem summable_norm_finProd {d : ℕ} {c : Fin d → ℕ → ℂ}
    (hc : ∀ i : Fin d, Summable fun n : ℕ ↦ ‖c i n‖) :
    Summable fun q : Fin d → ℕ ↦ ‖∏ i : Fin d, c i (q i)‖ := by
  induction d with
  | zero =>
    have : Unique (Fin 0 → ℕ) := ⟨⟨Fin.elim0⟩, fun x ↦ funext fun i ↦ i.elim0⟩
    exact hasSum_fintype _ |>.summable
  | succ d ih =>
    have hnorm : (fun q : Fin (d + 1) → ℕ ↦ ‖∏ i : Fin (d + 1), c i (q i)‖) =
        fun q ↦ ‖c 0 (q 0)‖ * ‖∏ i : Fin d, c i.succ (q i.succ)‖ := by
      ext q; rw [Fin.prod_univ_succ, norm_mul]
    rw [hnorm]
    let e : (Fin (d + 1) → ℕ) ≃ ℕ × (Fin d → ℕ) :=
      { toFun := fun q ↦ (q 0, fun i ↦ q i.succ)
        invFun := fun p ↦ Fin.cons p.1 p.2
        left_inv := fun q ↦ by ext i; cases i using Fin.cases <;> rfl
        right_inv := fun p ↦ by ext <;> rfl }
    have hprod : Summable (fun p : ℕ × (Fin d → ℕ) ↦
        ‖c 0 p.1‖ * ‖∏ i : Fin d, c i.succ (p.2 i)‖) :=
      (hc 0).mul_of_nonneg (ih fun i ↦ hc i.succ) (fun _ ↦ norm_nonneg _)
        (fun _ ↦ norm_nonneg _)
    exact (hprod.comp_injective e.injective).congr fun _ ↦ rfl

/-- Exhausting-finset limit of a summable function: if `F n : Finset α` eventually contains every
element of `α`, then `∑ x ∈ F n, g x → ∑' x, g x`. -/
theorem tendsto_sum_of_exhausting_finset {α E : Type*} [NormedAddCommGroup E]
    {g : α → E} (hg : Summable g) {F : ℕ → Finset α}
    (hF : ∀ x : α, ∀ᶠ n in atTop, x ∈ F n) :
    Tendsto (fun n ↦ ∑ x ∈ F n, g x) atTop (𝓝 (∑' x : α, g x)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨S, hS⟩ := Filter.eventually_atTop.mp (hg.hasSum (Metric.ball_mem_nhds _ hε))
  have hcov : ∀ᶠ n in atTop, S ⊆ F n := by
    have hall : ∀ᶠ n in atTop, ∀ x ∈ S, x ∈ F n := (Finset.eventually_all S).mpr fun x _ ↦ hF x
    filter_upwards [hall] with n hn x hx using hn x hx
  obtain ⟨N, hN⟩ := eventually_atTop.mp hcov
  exact ⟨N, fun n hn ↦ hS (F n) (hN n hn)⟩

end InfiniteProductsAndTaylorExpansion

section OrderedTupleAndPartitionSums

/-- Equivalence between strictly increasing `d`-tuples of natural numbers and `d`-element finite
subsets of `ℕ`. -/
def equivStrictMonoFinsetCard (d : ℕ) :
    {q : Fin d → ℕ // StrictMono q} ≃ {s : Finset ℕ // s.card = d} where
  toFun q := ⟨Finset.image q.1 Finset.univ,
    (Finset.card_image_of_injective Finset.univ q.2.injective).trans (by simp)⟩
  invFun s := ⟨s.1.orderEmbOfFin s.2, (s.1.orderEmbOfFin s.2).strictMono⟩
  left_inv q := by
    ext i
    have hmem : ∀ x : Fin d, q.1 x ∈ Finset.image q.1 Finset.univ :=
      fun x ↦ Finset.mem_image_of_mem _ (Finset.mem_univ x)
    exact congrFun (Finset.orderEmbOfFin_unique
      ((Finset.card_image_of_injective Finset.univ q.2.injective).trans (by simp))
      hmem q.2).symm i
  right_inv s := by ext x; simp [Finset.image_orderEmbOfFin_univ]

/-- Equivalence between injective `d`-tuples of natural numbers and pairs `(σ, q₀)` of a
permutation `σ : Equiv.Perm (Fin d)` and a strictly increasing tuple `q₀`. -/
noncomputable def equivInjectiveToPermStrictMono (d : ℕ) :
    {q : Fin d → ℕ // Function.Injective q} ≃
      Equiv.Perm (Fin d) × {q₀ : Fin d → ℕ // StrictMono q₀} where
  toFun q :=
    let s := Finset.image q.1 Finset.univ
    have hs : s.card = d := (Finset.card_image_of_injective Finset.univ q.2).trans (by simp)
    let e_q : Fin d ≃ s :=
      Equiv.ofBijective (fun i ↦ ⟨q.1 i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩)
        ⟨fun i j h ↦ q.2 (congrArg Subtype.val h), fun ⟨y, hy⟩ ↦ by
          rcases Finset.mem_image.mp hy with ⟨i, _, rfl⟩; exact ⟨i, rfl⟩⟩
    (e_q.trans (s.orderIsoOfFin hs).toEquiv.symm,
      ⟨s.orderEmbOfFin hs, (s.orderEmbOfFin hs).strictMono⟩)
  invFun p := ⟨p.2.1 ∘ p.1, p.2.2.injective.comp p.1.injective⟩
  left_inv q := by
    ext i
    simp only [Function.comp_apply, Equiv.trans_apply]
    let s := Finset.image q.1 Finset.univ
    have hs : s.card = d := (Finset.card_image_of_injective Finset.univ q.2).trans (by simp)
    rw [← Finset.coe_orderIsoOfFin_apply s hs]
    change ((s.orderIsoOfFin hs) ((s.orderIsoOfFin hs).symm ⟨q.1 i, _⟩)).1 = q.1 i
    simp
  right_inv p := by
    rcases p with ⟨σ, q₀⟩
    have himg : Finset.image (q₀.1 ∘ σ) Finset.univ = Finset.image q₀.1 Finset.univ := by
      ext y; simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
      exact ⟨fun ⟨i, h⟩ ↦ ⟨σ i, h⟩, fun ⟨i, h⟩ ↦ ⟨σ.symm i, by simpa using h⟩⟩
    have hq₀ : ∀ (hcard : (Finset.image (q₀.1 ∘ ⇑σ) Finset.univ).card = d),
        (Finset.image (q₀.1 ∘ ⇑σ) Finset.univ).orderEmbOfFin hcard = q₀.1 := fun hcard ↦
      (Finset.orderEmbOfFin_unique hcard
        (fun i ↦ by rw [himg]; exact Finset.mem_image_of_mem _ (Finset.mem_univ i)) q₀.2).symm
    refine Prod.ext (Equiv.ext fun i ↦ ?_) (Subtype.ext (funext fun i ↦ congrFun (hq₀ _) i))
    have hs : (Finset.image (q₀.1 ∘ ⇑σ) Finset.univ).card = d :=
      (Finset.card_image_of_injective Finset.univ (q₀.2.injective.comp σ.injective)).trans (by simp)
    let s := Finset.image (q₀.1 ∘ ⇑σ) Finset.univ
    let e_q : Fin d ≃ s :=
      Equiv.ofBijective (fun j ↦ ⟨q₀.1 (σ j), Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩)
        ⟨fun a b h ↦ (q₀.2.injective.comp σ.injective) (congrArg Subtype.val h),
         fun ⟨y, hy⟩ ↦ by rcases Finset.mem_image.mp hy with ⟨j, _, rfl⟩; exact ⟨j, rfl⟩⟩
    have h_eq : q₀.1 (σ i) = (s.orderEmbOfFin hs)
        ((e_q.trans (s.orderIsoOfFin hs).toEquiv.symm) i) := by
      rw [Equiv.trans_apply, ← Finset.coe_orderIsoOfFin_apply s hs]
      change q₀.1 (σ i) = ((s.orderIsoOfFin hs) ((s.orderIsoOfFin hs).symm (e_q i))).1
      rw [OrderIso.apply_symm_apply]; rfl
    rw [congrFun (hq₀ hs)] at h_eq
    exact (q₀.2.injective h_eq).symm

@[simp]
theorem equivInjectiveToPermStrictMono_symm_apply (d : ℕ)
    (p : Equiv.Perm (Fin d) × {q₀ : Fin d → ℕ // StrictMono q₀}) :
    ((equivInjectiveToPermStrictMono d).symm p).1 = p.2.1 ∘ p.1 := by rfl

/-- The finite set of distinct ordered permutations `k : Fin d → ℕ` of the parts of `ν`. -/
def permTupleFinset {m : ℕ} (ν : m.Partition) :
    Finset (Fin (ν.parts.sort (· ≥ ·)).length → ℕ) :=
  (Fintype.piFinset fun _ ↦ Finset.range (m + 1)).filter
    fun k ↦ Multiset.ofList (List.ofFn k) = ν.parts

/-- Membership in `permTupleFinset ν` characterizes tuples whose multiset of entries equals
`ν.parts`. -/
theorem mem_permTupleFinset {m : ℕ} (ν : m.Partition)
    (k : Fin (ν.parts.sort (· ≥ ·)).length → ℕ) :
    k ∈ permTupleFinset ν ↔ Multiset.ofList (List.ofFn k) = ν.parts := by
  rw [permTupleFinset, Finset.mem_filter, Fintype.mem_piFinset]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨fun i ↦ ?_, h⟩⟩
  rw [Finset.mem_range, Nat.lt_succ_iff]
  have hmem : k i ∈ ν.parts := by
    rw [← h]
    exact Multiset.mem_coe.mpr (List.mem_ofFn.mpr ⟨i, rfl⟩)
  exact Nat.Partition.le_of_mem_parts hmem

/-- The finite set of `d`-tuples `k : Fin d → ℕ` with `∀ i, 1 ≤ k i` and `∑ i, k i = m`. -/
def posTupleFinset (m d : ℕ) : Finset (Fin d → ℕ) :=
  (Fintype.piFinset fun _ ↦ Finset.Icc 1 m).filter fun k ↦ ∑ i : Fin d, k i = m

/-- Membership in `posTupleFinset m d` characterizes positive `d`-tuples summing to `m`. -/
theorem mem_posTupleFinset (m d : ℕ) (k : Fin d → ℕ) :
    k ∈ posTupleFinset m d ↔ (∀ i, 1 ≤ k i) ∧ ∑ i : Fin d, k i = m := by
  rw [posTupleFinset, Finset.mem_filter, Fintype.mem_piFinset]
  refine ⟨fun h ↦ ⟨fun i ↦ (Finset.mem_Icc.mp (h.1 i)).1, h.2⟩,
    fun h ↦ ⟨fun i ↦ Finset.mem_Icc.mpr ⟨h.1 i, ?_⟩, h.2⟩⟩
  have hle : k i ≤ ∑ j : Fin d, k j :=
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  omega

private lemma exists_perm_of_multiset_eq {d : ℕ} (k₀ k : Fin d → ℕ)
    (h : Multiset.ofList (List.ofFn k) = Multiset.ofList (List.ofFn k₀)) :
    ∃ σ : Equiv.Perm (Fin d), k₀ ∘ ⇑σ⁻¹ = k := by
  classical
  have hperm : (List.ofFn k).Perm (List.ofFn k₀) := Multiset.coe_eq_coe.mp h
  have hcard : ∀ a : ℕ, Fintype.card {i : Fin d // k₀ i = a} =
      Fintype.card {i : Fin d // k i = a} := by
    intro a
    rw [Fintype.card_subtype, Fintype.card_subtype, ← List.count_ofFn, ← List.count_ofFn]
    exact (hperm.count_eq a).symm
  let bij : (a : ℕ) → {i : Fin d // k₀ i = a} ≃ {i : Fin d // k i = a} :=
    fun a ↦ Fintype.equivOfCardEq (hcard a)
  let σ : Equiv.Perm (Fin d) :=
    (Equiv.sigmaFiberEquiv k₀).symm.trans
      ((Equiv.sigmaCongrRight bij).trans (Equiv.sigmaFiberEquiv k))
  refine ⟨σ, ?_⟩
  ext i
  change k₀ (σ.symm i) = k i
  have hinv : ∀ j : Fin d, k (σ j) = k₀ j := fun j ↦ by
    have hj := ((bij (k₀ j)) ⟨j, rfl⟩).2
    simpa [σ, Equiv.sigmaFiberEquiv] using hj
  calc
    k₀ (σ.symm i) = k (σ (σ.symm i)) := (hinv (σ.symm i)).symm
    _ = k i := by simp

private lemma perm_subtype_cast_apply {α β : Type*} {p : β → Prop} (g : α → β)
    (π : (b : {b : β // p b}) → Equiv.Perm {x : α // g x = b.1})
    {b₁ b₂ : {b : β // p b}} (hb : b₁ = b₂) (x : {x : α // g x = b₁.1}) :
    (π b₂ ⟨x.1, x.2.trans (congrArg Subtype.val hb)⟩).1 = (π b₁ x).1 := by
  subst hb; rfl

private lemma perm_subtype_cast_symm_apply {α β : Type*} {p : β → Prop} (g : α → β)
    (π : (b : {b : β // p b}) → Equiv.Perm {x : α // g x = b.1})
    {b₁ b₂ : {b : β // p b}} (hb : b₁ = b₂) (x : {x : α // g x = b₁.1}) :
    ((π b₂).symm ⟨x.1, x.2.trans (congrArg Subtype.val hb)⟩).1 = ((π b₁).symm x).1 := by
  subst hb; rfl

/-- Summing over all permutations `σ : Equiv.Perm (Fin d)` of the sorted list of parts of `ν`
equals `partMultProd ν` times the sum over distinct permutations `permTupleFinset ν`. -/
theorem sum_perm_eq_partMultProd_mul_sum_permTuple {m : ℕ} (ν : m.Partition)
    (G : (Fin (ν.parts.sort (· ≥ ·)).length → ℕ) → ℝ) :
    ∑ σ : Equiv.Perm (Fin (ν.parts.sort (· ≥ ·)).length),
        G (fun j ↦ (ν.parts.sort (· ≥ ·))[σ⁻¹ j]) =
      (partMultProd ν : ℝ) * ∑ k ∈ permTupleFinset ν, G k := by
  classical
  let l := ν.parts.sort (· ≥ ·)
  let d := l.length
  let k₀ : Fin d → ℕ := fun i ↦ l[i]
  have hk₀_list : List.ofFn k₀ = l := List.ofFn_getElem
  have hk₀_ms : Multiset.ofList (List.ofFn k₀) = ν.parts := by
    rw [hk₀_list, Multiset.sort_eq]
  let toPT : Equiv.Perm (Fin d) → (Fin d → ℕ) := fun σ ↦ k₀ ∘ ⇑σ⁻¹
  have htoPT_mem : ∀ σ, toPT σ ∈ permTupleFinset ν := by
    intro σ
    rw [mem_permTupleFinset]
    have hp : (List.ofFn (k₀ ∘ ⇑σ⁻¹)).Perm (List.ofFn k₀) :=
      Equiv.Perm.ofFn_comp_perm σ⁻¹ k₀
    change Multiset.ofList (List.ofFn (k₀ ∘ ⇑σ⁻¹)) = ν.parts
    rw [← hk₀_ms]
    exact Multiset.coe_eq_coe.mpr hp
  have hfiber : ∀ k ∈ permTupleFinset ν,
      ∑ σ ∈ Finset.univ.filter (fun σ ↦ toPT σ = k),
        G (fun j ↦ l[(σ⁻¹ j : Fin d)]) = (partMultProd ν : ℝ) * G k := by
    intro k hk
    rw [mem_permTupleFinset] at hk
    have hconst : ∀ σ ∈ Finset.univ.filter (fun σ ↦ toPT σ = k),
        G (fun j ↦ l[(σ⁻¹ j : Fin d)]) = G k := by
      intro σ hσ
      rw [Finset.mem_filter] at hσ
      have heq : (fun j ↦ l[(σ⁻¹ j : Fin d)]) = k := hσ.2
      rw [heq]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
    congr 1
    have hk_ms : Multiset.ofList (List.ofFn k) = Multiset.ofList (List.ofFn k₀) :=
      hk.trans hk₀_ms.symm
    obtain ⟨σ₀, hσ₀⟩ := exists_perm_of_multiset_eq k₀ k hk_ms
    let stab := {τ : Equiv.Perm (Fin d) // k₀ ∘ ⇑τ = k₀}
    have hbij : #{σ : Equiv.Perm (Fin d) | toPT σ = k} = Fintype.card stab := by
      rw [← Fintype.card_coe]
      refine Fintype.card_congr ?_
      refine
        { toFun := fun σ ↦ ⟨σ₀⁻¹ * σ.1, ?_⟩
          invFun := fun τ ↦ ⟨σ₀ * τ.1, ?_⟩
          left_inv := fun σ ↦ Subtype.ext (by simp)
          right_inv := fun τ ↦ Subtype.ext (by simp) }
      · have hσ : k₀ ∘ ⇑(σ.1⁻¹ : Equiv.Perm (Fin d)) = k :=
          (Finset.mem_filter.mp σ.2).2
        ext i
        change k₀ ((σ₀⁻¹ * σ.1) i) = k₀ i
        have h1 : k₀ (σ.1⁻¹ (σ.1 i)) = k (σ.1 i) := congrFun hσ (σ.1 i)
        have h1' : k₀ i = k (σ.1 i) := by simpa using h1
        have h2 : k₀ (σ₀⁻¹ (σ.1 i)) = k (σ.1 i) := congrFun hσ₀ (σ.1 i)
        exact h2.trans h1'.symm
      · rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        ext i
        change k₀ ((σ₀ * τ.1)⁻¹ i) = k i
        have hτ : k₀ (τ.1⁻¹ (σ₀⁻¹ i)) = k₀ (σ₀⁻¹ i) := by
          have := congrArg (fun f ↦ f (τ.1⁻¹ (σ₀⁻¹ i))) τ.2
          simpa using this.symm
        exact hτ.trans (congrFun hσ₀ i)
    rw [hbij]
    have hmem_k₀ : ∀ i : Fin d, k₀ i ∈ ν.parts.toFinset := fun i ↦ by
      rw [Multiset.mem_toFinset, ← hk₀_ms]
      exact Multiset.mem_coe.mpr (List.mem_ofFn.mpr ⟨i, rfl⟩)
    let aOf : Fin d → ν.parts.toFinset := fun i ↦ ⟨k₀ i, hmem_k₀ i⟩
    let stabProd := ∀ a : ν.parts.toFinset, Equiv.Perm {i : Fin d // k₀ i = a.1}
    have hstab_prod : stab ≃ stabProd :=
      { toFun := fun τ a ↦
          { toFun := fun x ↦ ⟨τ.1 x.1, (congrFun τ.2 x.1).trans x.2⟩
            invFun := fun x ↦ ⟨τ.1⁻¹ x.1, by
              have hτ : k₀ (τ.1⁻¹ x.1) = k₀ x.1 := by
                have := congrArg (fun f ↦ f (τ.1⁻¹ x.1)) τ.2
                simpa using this.symm
              exact hτ.trans x.2⟩
            left_inv := fun x ↦ Subtype.ext (by simp)
            right_inv := fun x ↦ Subtype.ext (by simp) }
        invFun := fun π ↦
          ⟨{ toFun := fun i ↦ (π (aOf i) ⟨i, rfl⟩).1
             invFun := fun i ↦ ((π (aOf i)).symm ⟨i, rfl⟩).1
             left_inv := fun i ↦ by
               dsimp only
               let y := π (aOf i) ⟨i, rfl⟩
               have hy : aOf y.1 = aOf i := Subtype.ext y.2
               change ((π (aOf y.1)).symm ⟨y.1, rfl⟩).1 = i
               rw [perm_subtype_cast_symm_apply k₀ (fun a ↦ π a) hy.symm y]
               exact congrArg Subtype.val ((π (aOf i)).left_inv ⟨i, rfl⟩)
             right_inv := fun i ↦ by
               dsimp only
               let y := (π (aOf i)).symm ⟨i, rfl⟩
               have hy : aOf y.1 = aOf i := Subtype.ext y.2
               change (π (aOf y.1) ⟨y.1, rfl⟩).1 = i
               rw [perm_subtype_cast_apply k₀ (fun a ↦ π a) hy.symm y]
               exact congrArg Subtype.val ((π (aOf i)).right_inv ⟨i, rfl⟩) },
           by
             ext i
             exact (π (aOf i) ⟨i, rfl⟩).2⟩
        left_inv := fun τ ↦ Subtype.ext (Equiv.ext fun i ↦ rfl)
        right_inv := fun π ↦ funext fun a ↦ Equiv.ext fun x ↦ Subtype.ext <|
          perm_subtype_cast_apply k₀ (fun b ↦ π b) (Subtype.ext x.2 : aOf x.1 = a).symm x }
    rw [Fintype.card_congr hstab_prod, Fintype.card_pi]
    have hcard_prod : (∏ a : ν.parts.toFinset,
        Fintype.card (Equiv.Perm {i : Fin d // k₀ i = a.1})) = partMultProd ν := by
      rw [partMultProd_def, ← Finset.prod_coe_sort ν.parts.toFinset]
      refine Finset.prod_congr rfl fun a _ ↦ ?_
      rw [Fintype.card_perm, Fintype.card_subtype, ← List.count_ofFn, hk₀_list,
        ← Multiset.coe_count, Multiset.sort_eq]
    exact_mod_cast hcard_prod
  have htot :
      ∑ σ : Equiv.Perm (Fin d), G (fun j ↦ l[(σ⁻¹ j : Fin d)]) =
        ∑ k ∈ permTupleFinset ν, ∑ σ ∈ Finset.univ.filter (fun σ ↦ toPT σ = k),
          G (fun j ↦ l[(σ⁻¹ j : Fin d)]) := by
    rw [Finset.sum_fiberwise_eq_sum_filter Finset.univ (permTupleFinset ν) toPT]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext σ; simp [htoPT_mem σ]
  rw [htot, Finset.sum_congr rfl hfiber, ← Finset.mul_sum]

private lemma summable_perm_strictMono_iff {d : ℕ} (G : (Fin d → ℕ) → ℝ) :
    (Summable fun p : Equiv.Perm (Fin d) × {q₀ : Fin d → ℕ // StrictMono q₀} ↦
      G (p.2.1 ∘ p.1)) ↔
      Summable fun q : {q : Fin d → ℕ // Function.Injective q} ↦ G q.1 := by
  simpa only [Function.comp_def, equivInjectiveToPermStrictMono_symm_apply] using
    (equivInjectiveToPermStrictMono d).symm.summable_iff (f := fun q ↦ G q.1)

private lemma tsum_perm_strictMono_eq {d : ℕ} (G : (Fin d → ℕ) → ℝ) :
    ∑' p : Equiv.Perm (Fin d) × {q₀ : Fin d → ℕ // StrictMono q₀}, G (p.2.1 ∘ p.1) =
      ∑' q : {q : Fin d → ℕ // Function.Injective q}, G q.1 := by
  simpa only [Function.comp_def, equivInjectiveToPermStrictMono_symm_apply] using
    (equivInjectiveToPermStrictMono d).symm.tsum_eq (fun q ↦ G q.1)

/-- Expresses `((partMultProd ν : ℝ))⁻¹ * ∑' q : {q // Function.Injective q}, ∏ s, F l[s] (q.1 s)`
as a sum over distinct permutations `k ∈ permTupleFinset ν` of `∑' q₀ : {q₀ // StrictMono q₀},
∏ j, F (k j) (q₀.1 j)`. -/
theorem tsum_injective_div_partMultProd_eq_sum_permTuple {m : ℕ} (ν : m.Partition)
    (F : ℕ → ℕ → ℝ)
    (hsum : Summable fun q : {q : Fin (ν.parts.sort (· ≥ ·)).length → ℕ // Function.Injective q} ↦
      ∏ s : Fin (ν.parts.sort (· ≥ ·)).length, F (ν.parts.sort (· ≥ ·))[s] (q.1 s)) :
    ((partMultProd ν : ℝ))⁻¹ *
        ∑' q : {q : Fin (ν.parts.sort (· ≥ ·)).length → ℕ // Function.Injective q},
          ∏ s : Fin (ν.parts.sort (· ≥ ·)).length, F (ν.parts.sort (· ≥ ·))[s] (q.1 s) =
      ∑ k ∈ permTupleFinset ν,
        ∑' q₀ : {q₀ : Fin (ν.parts.sort (· ≥ ·)).length → ℕ // StrictMono q₀},
          ∏ j : Fin (ν.parts.sort (· ≥ ·)).length, F (k j) (q₀.1 j) := by
  let l := ν.parts.sort (· ≥ ·)
  let d := l.length
  let G : (Fin d → ℕ) → ℝ := fun q ↦ ∏ s : Fin d, F l[s] (q s)
  have hsum_e : Summable fun p : Equiv.Perm (Fin d) × {q₀ : Fin d → ℕ // StrictMono q₀} ↦
      G (p.2.1 ∘ p.1) := (summable_perm_strictMono_iff G).mpr hsum
  have htsum_eq : ∑' q : {q : Fin d → ℕ // Function.Injective q}, G q.1 =
      ∑' p : Equiv.Perm (Fin d) × {q₀ : Fin d → ℕ // StrictMono q₀}, G (p.2.1 ∘ p.1) :=
    (tsum_perm_strictMono_eq G).symm
  change ((partMultProd ν : ℝ))⁻¹ *
      ∑' q : {q : Fin d → ℕ // Function.Injective q}, G q.1 = _
  rw [htsum_eq, hsum_e.tsum_prod, tsum_fintype]
  have hswap : ∀ σ : Equiv.Perm (Fin d),
      ∑' q₀ : {q₀ : Fin d → ℕ // StrictMono q₀}, G (q₀.1 ∘ σ) =
        ∑' q₀ : {q₀ : Fin d → ℕ // StrictMono q₀},
          ∏ j : Fin d, F l[(σ⁻¹ j : Fin d)] (q₀.1 j) := fun σ ↦
    tsum_congr fun q₀ ↦ (Equiv.prod_comp σ⁻¹ fun j : Fin d ↦ F l[j] (q₀.1 (σ j))).symm.trans
      (Finset.prod_congr rfl fun j _ ↦ by simp)
  simp_rw [hswap]
  have hsum_q : ∀ σ : Equiv.Perm (Fin d),
      Summable fun q₀ : {q₀ : Fin d → ℕ // StrictMono q₀} ↦
        ∏ j : Fin d, F l[(σ⁻¹ j : Fin d)] (q₀.1 j) := fun σ ↦
    (hsum_e.comp_injective (Prod.mk_right_injective σ)).congr fun q₀ ↦
      (Equiv.prod_comp σ⁻¹ fun j : Fin d ↦ F l[j] (q₀.1 (σ j))).symm.trans
        (Finset.prod_congr rfl fun j _ ↦ by simp)
  rw [← (Summable.tsum_finsetSum (s := Finset.univ) fun σ _ ↦ hsum_q σ)]
  have hinner : (fun q₀ : {q₀ : Fin d → ℕ // StrictMono q₀} ↦
      ∑ σ : Equiv.Perm (Fin d), ∏ j : Fin d, F l[(σ⁻¹ j : Fin d)] (q₀.1 j)) =
      fun q₀ ↦ (partMultProd ν : ℝ) *
        ∑ k ∈ permTupleFinset ν, ∏ j : Fin d, F (k j) (q₀.1 j) :=
    funext fun q₀ ↦ sum_perm_eq_partMultProd_mul_sum_permTuple ν
      (fun k ↦ ∏ j : Fin d, F (k j) (q₀.1 j))
  rw [hinner, tsum_mul_left]
  have hpos : (partMultProd ν : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (partMultProd_pos ν).ne'
  rw [← mul_assoc, inv_mul_cancel₀ hpos, one_mul]
  refine Summable.tsum_finsetSum fun k hk ↦ ?_
  rw [mem_permTupleFinset] at hk
  have hk₀_ms : Multiset.ofList (List.ofFn fun i : Fin l.length ↦ l[i]) = ν.parts := by
    have hl : (List.ofFn fun i : Fin l.length ↦ l[i]) = l := List.ofFn_getElem
    rw [hl, Multiset.sort_eq]
  obtain ⟨σ, hσ⟩ := exists_perm_of_multiset_eq (fun i : Fin l.length ↦ l[i]) k
    (hk.trans hk₀_ms.symm)
  refine (hsum_q σ).congr fun q₀ ↦ Finset.prod_congr rfl fun j _ ↦ ?_
  exact congrArg (fun x ↦ F x (q₀.1 j)) (congrFun hσ j)

private lemma multiset_ofFn_comp_equiv {d₁ d₂ : ℕ} (e : Fin d₁ ≃ Fin d₂) (k : Fin d₂ → ℕ) :
    Multiset.ofList (List.ofFn (k ∘ e)) = Multiset.ofList (List.ofFn k) := by
  refine Multiset.coe_eq_coe.mpr (List.perm_iff_count.mpr fun a ↦ ?_)
  rw [List.count_ofFn, List.count_ofFn, ← Fintype.card_subtype, ← Fintype.card_subtype]
  exact Fintype.card_congr
    { toFun := fun (i : {i : Fin d₁ // (k ∘ e) i = a}) ↦ (⟨e i.1, i.2⟩ : {j : Fin d₂ // k j = a})
      invFun := fun (j : {j : Fin d₂ // k j = a}) ↦
        (⟨e.symm j.1, by simp [Function.comp_apply, j.2]⟩ : {i : Fin d₁ // (k ∘ e) i = a})
      left_inv := fun i ↦ Subtype.ext (e.symm_apply_apply i.1)
      right_inv := fun j ↦ Subtype.ext (e.apply_symm_apply j.1) }

private lemma filter_ne_zero_ofList_ofFn {d : ℕ} (k : Fin d → ℕ) (hk : ∀ i, 1 ≤ k i) :
    Multiset.filter (fun x ↦ x ≠ 0) (Multiset.ofList (List.ofFn k)) =
      Multiset.ofList (List.ofFn k) := by
  refine Multiset.filter_eq_self.mpr fun x hx ↦ ?_
  rcases List.mem_ofFn.mp (Multiset.mem_coe.mp hx) with ⟨i, rfl⟩
  exact Nat.one_le_iff_ne_zero.mp (hk i)

/-- Groups sums over positive `d`-tuples `k ∈ posTupleFinset m d` by the partition
`ν : m.Partition` with `ν.parts.card = d`. -/
theorem sum_posTuple_by_partition {m d : ℕ} {M : Type*} [AddCommMonoid M]
    (G : (Fin d → ℕ) → M) :
    ∑ k ∈ posTupleFinset m d, G k =
      ∑ ν : {ν : m.Partition // ν.parts.card = d},
        ∑ k ∈ permTupleFinset ν.1,
          G (fun i ↦ k (i.cast (by rw [Multiset.length_sort, ν.2]))) := by
  classical
  let toPart : (Fin d → ℕ) → Option {ν : m.Partition // ν.parts.card = d} := fun k ↦
    if hk : k ∈ posTupleFinset m d then
      let hk' := (mem_posTupleFinset m d k).mp hk
      let ms : Multiset ℕ := Multiset.ofList (List.ofFn k)
      have hsum : ms.sum = m := by simpa [ms, Multiset.sum_coe, List.sum_ofFn] using hk'.2
      have hcard : (Nat.Partition.ofSums m ms hsum).parts.card = d := by
        rw [Nat.Partition.ofSums_parts, filter_ne_zero_ofList_ofFn k hk'.1]
        simp
      some ⟨Nat.Partition.ofSums m ms hsum, hcard⟩
    else none
  have hmaps : ∀ k ∈ posTupleFinset m d,
      toPart k ∈ Finset.univ.image (some : {ν : m.Partition // ν.parts.card = d} → _) := by
    intro k hk
    rw [Finset.mem_image]
    have hto : ∃ ν, toPart k = some ν := by
      dsimp only [toPart]
      rw [dite_eq_left_of_eq_true (eq_true hk)]
      exact ⟨_, rfl⟩
    rcases hto with ⟨ν, hν⟩
    exact ⟨ν, Finset.mem_univ ν, hν.symm⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps G,
    Finset.sum_image (fun _ _ _ _ h ↦ Option.some.inj h)]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  have hlen : (ν.1.parts.sort (· ≥ ·)).length = d := by rw [Multiset.length_sort, ν.2]
  refine Finset.sum_bij'
    (fun k _ ↦ fun j : Fin (ν.1.parts.sort (· ≥ ·)).length ↦ k (j.cast hlen))
    (fun k' _ ↦ fun i : Fin d ↦ k' (i.cast hlen.symm))
    (fun k hk ↦ by
      rw [Finset.mem_filter] at hk
      rw [mem_permTupleFinset]
      have hto : toPart k = some ν := hk.2
      dsimp only [toPart] at hto
      rw [dite_eq_left_of_eq_true (eq_true hk.1), Option.some.injEq] at hto
      have hparts_eq := congrArg (fun x : {ν : m.Partition // ν.parts.card = d} ↦ x.1.parts) hto
      dsimp only at hparts_eq
      have hk_mem := (mem_posTupleFinset m d k).mp hk.1
      rw [Nat.Partition.ofSums_parts, filter_ne_zero_ofList_ofFn k hk_mem.1] at hparts_eq
      exact (multiset_ofFn_comp_equiv (finCongr hlen) k).trans hparts_eq)
    (fun k' hk' ↦ by
      rw [mem_permTupleFinset] at hk'
      rw [Finset.mem_filter]
      have hmem_k' : ∀ j, k' j ∈ ν.1.parts := fun j ↦ by
        rw [← hk']
        exact Multiset.mem_coe.mpr (List.mem_ofFn.mpr ⟨j, rfl⟩)
      have hlist := multiset_ofFn_comp_equiv (finCongr hlen.symm) k'
      have hpos_mem : (fun i : Fin d ↦ k' (i.cast hlen.symm)) ∈ posTupleFinset m d := by
        rw [mem_posTupleFinset]
        refine ⟨fun i ↦ ν.1.parts_pos (hmem_k' (i.cast hlen.symm)), ?_⟩
        have hsum1 : (Multiset.ofList (List.ofFn (k' ∘ ⇑(finCongr hlen.symm)))).sum = m := by
          rw [hlist, hk']; exact ν.1.parts_sum
        simpa [Multiset.sum_coe, List.sum_ofFn, Function.comp_def] using hsum1
      refine ⟨hpos_mem, ?_⟩
      dsimp only [toPart]
      rw [dite_eq_left_of_eq_true (eq_true hpos_mem), Option.some.injEq]
      apply Subtype.ext
      refine Nat.Partition.ext ?_
      dsimp only
      rw [Nat.Partition.ofSums_parts, filter_ne_zero_ofList_ofFn _
        ((mem_posTupleFinset m d _).mp hpos_mem).1]
      exact hlist.trans hk')
    (fun _ _ ↦ funext fun _ ↦ rfl)
    (fun _ _ ↦ funext fun _ ↦ rfl)
    (fun _ _ ↦ rfl)

/-- Reindexing a `tsum` over strictly increasing `d`-tuples along a dimension equality
`h : d' = d`. -/
theorem tsum_strictMono_cast {d d' : ℕ} (h : d' = d) (k : Fin d' → ℕ) (F : ℕ → ℕ → ℝ) :
    ∑' q₀ : {q₀ : Fin d → ℕ // StrictMono q₀}, ∏ i : Fin d, F (k (i.cast h.symm)) (q₀.1 i) =
      ∑' q₀ : {q₀ : Fin d' → ℕ // StrictMono q₀}, ∏ j : Fin d', F (k j) (q₀.1 j) := by
  subst h; rfl

end OrderedTupleAndPartitionSums

section InfiniteProductTaylorCoefficients

/-- Normalized `d`-th Taylor coefficient at `0` of a finite polynomial sum `∑ k ∈ s, c k * y ^ k`.
-/
theorem iteratedDeriv_sum_pow_zero_div_factorial (s : Finset ℕ) (c : ℕ → ℂ) (d : ℕ) :
    iteratedDeriv d (fun y : ℂ ↦ ∑ k ∈ s, c k * y ^ k) 0 / (d.factorial : ℂ) =
      if d ∈ s then c d else 0 := by
  have hcd : ∀ k ∈ s, ContDiffAt ℂ (d : ℕ∞) (fun y : ℂ ↦ c k * y ^ k) 0 :=
    fun k _ ↦ ((contDiff_const.mul (contDiff_id.pow k)).contDiffAt).of_le le_top
  have hfn : (fun y : ℂ ↦ ∑ k ∈ s, c k * y ^ k) = ∑ k ∈ s, fun y : ℂ ↦ c k * y ^ k := by
    ext y; simp
  rw [hfn, iteratedDeriv_sum hcd, Finset.sum_div]
  have hterm : ∀ k ∈ s,
      iteratedDeriv d (fun y : ℂ ↦ c k * y ^ k) 0 / (d.factorial : ℂ) =
        if k = d then c d else 0 := by
    intro k _
    have hpow : ContDiffAt ℂ (d : ℕ∞) (fun y : ℂ ↦ y ^ k) 0 :=
      ((contDiff_id.pow k).contDiffAt).of_le le_top
    rw [iteratedDeriv_const_mul (c k) hpow, iteratedDeriv_pow]
    split_ifs with hkd
    · subst hkd
      have hd0 : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      simp [Nat.descFactorial_self, hd0]
    · rcases lt_or_gt_of_ne hkd with hlt | hgt
      · simp [Nat.descFactorial_eq_zero_iff_lt.mpr hlt]
      · have hne : k - d ≠ 0 := by omega
        simp [zero_pow hne]
  rw [Finset.sum_congr rfl hterm]
  simp [Finset.sum_ite_eq']

private lemma finset_orderEmb_single_sum_apply_of_mem {d : ℕ} (s : Finset ℕ) (hs : s.card = d)
    (k : Fin d → ℕ) (t : Finset (Fin d)) (j : Fin d) :
    (∑ i ∈ t, Finsupp.single (s.orderEmbOfFin hs i) (k i)) (s.orderEmbOfFin hs j) =
      if j ∈ t then k j else 0 := by
  induction t using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha, Finsupp.add_apply, Finsupp.single_apply, ih]
    by_cases haj : a = j
    · subst haj; simp [ha]
    · have hne : s.orderEmbOfFin hs a ≠ s.orderEmbOfFin hs j :=
        fun h ↦ haj ((s.orderEmbOfFin hs).injective h)
      have hja : j ≠ a := Ne.symm haj
      simp [hne, hja]

private lemma finset_orderEmb_single_sum_apply {d : ℕ} (s : Finset ℕ) (hs : s.card = d)
    (k : Fin d → ℕ) (j : Fin d) :
    (∑ i : Fin d, Finsupp.single (s.orderEmbOfFin hs i) (k i)) (s.orderEmbOfFin hs j) = k j := by
  simpa using finset_orderEmb_single_sum_apply_of_mem s hs k Finset.univ j

private lemma finset_orderEmb_single_sum_eq_zero_of_notMem {d : ℕ} (s : Finset ℕ) (hs : s.card = d)
    (k : Fin d → ℕ) {q : ℕ} (hqs : q ∉ s) :
    (∑ i : Fin d, Finsupp.single (s.orderEmbOfFin hs i) (k i)) q = 0 := by
  have : ∀ t : Finset (Fin d),
      (∑ i ∈ t, Finsupp.single (s.orderEmbOfFin hs i) (k i)) q = 0 := by
    intro t
    induction t using Finset.induction_on with
    | empty => simp
    | @insert a t ha ih =>
      rw [Finset.sum_insert ha, Finsupp.add_apply, Finsupp.single_apply, ih, add_zero]
      have hne : s.orderEmbOfFin hs a ≠ q := by
        rintro rfl; exact hqs (Finset.orderEmbOfFin_mem s hs a)
      simp [hne]
  exact this Finset.univ

private lemma finset_orderEmb_single_sum_mem {d m : ℕ} (s : Finset ℕ) (hs : s.card = d)
    (k : Fin d → ℕ) (hk : k ∈ posTupleFinset m d) :
    (∑ i : Fin d, Finsupp.single (s.orderEmbOfFin hs i) (k i)) ∈
      (s.finsuppAntidiag m).filter (fun e ↦ ∀ q ∈ s, 1 ≤ e q) := by
  have hk_mem := (mem_posTupleFinset m d k).mp hk
  rw [Finset.mem_filter, Finset.mem_finsuppAntidiag]
  have hsupp : (∑ i : Fin d, Finsupp.single (s.orderEmbOfFin hs i) (k i)).support ⊆ s := by
    intro q hq
    by_contra hqs
    exact (Finsupp.mem_support_iff.mp hq) (finset_orderEmb_single_sum_eq_zero_of_notMem s hs k hqs)
  have hall : ∀ q ∈ s,
      1 ≤ (∑ i : Fin d, Finsupp.single (s.orderEmbOfFin hs i) (k i)) q := by
    intro q hq
    let j := (s.orderIsoOfFin hs).symm ⟨q, hq⟩
    have hj : s.orderEmbOfFin hs j = q := by
      rw [← Finset.coe_orderIsoOfFin_apply s hs]
      exact congrArg Subtype.val ((s.orderIsoOfFin hs).apply_symm_apply ⟨q, hq⟩)
    rw [← hj, finset_orderEmb_single_sum_apply s hs k j]
    exact hk_mem.1 j
  have hsum : s.sum (fun q ↦ (∑ i : Fin d, Finsupp.single (s.orderEmbOfFin hs i) (k i)) q) =
      m := by
    have heq : ∑ q : s, (∑ i : Fin d, Finsupp.single (s.orderEmbOfFin hs i) (k i)) q.1 =
        ∑ i : Fin d, k i := by
      refine Fintype.sum_equiv (s.orderIsoOfFin hs).symm _ _ fun ⟨q, hq⟩ ↦ ?_
      have hj : s.orderEmbOfFin hs ((s.orderIsoOfFin hs).symm ⟨q, hq⟩) = q := by
        rw [← Finset.coe_orderIsoOfFin_apply s hs]
        exact congrArg Subtype.val ((s.orderIsoOfFin hs).apply_symm_apply ⟨q, hq⟩)
      have hval := finset_orderEmb_single_sum_apply s hs k ((s.orderIsoOfFin hs).symm ⟨q, hq⟩)
      rwa [hj] at hval
    change ∑ q ∈ s, (∑ i : Fin d, Finsupp.single (s.orderEmbOfFin hs i) (k i)) q = m
    rw [← Finset.sum_coe_sort s, heq, hk_mem.2]
  exact ⟨⟨hsum, hsupp⟩, hall⟩

private def strictFinsetRange (Q d : ℕ) : Finset {q : Fin d → ℕ // StrictMono q} :=
  ((Finset.range Q).powerset.filter (fun s ↦ s.card = d)).attach.image
    fun s ↦ (equivStrictMonoFinsetCard d).symm
      ⟨s.1, by have h := s.2; rw [Finset.mem_filter] at h; exact h.2⟩

private lemma sum_finsuppAntidiag_pos_eq_posTuple (c : ℕ → ℕ → ℂ) {m d : ℕ}
    (s : Finset ℕ) (hs : s.card = d) :
    ∑ e ∈ (s.finsuppAntidiag m).filter (fun e ↦ ∀ q ∈ s, 1 ≤ e q), ∏ q ∈ s, c q (e q) =
      ∑ k ∈ posTupleFinset m d, ∏ i : Fin d, c (s.orderEmbOfFin hs i) (k i) := by
  refine Finset.sum_bij'
    (fun e _ ↦ fun i : Fin d ↦ e (s.orderEmbOfFin hs i))
    (fun k _ ↦ ∑ i : Fin d, Finsupp.single (s.orderEmbOfFin hs i) (k i))
    (fun e he ↦ by
      rw [Finset.mem_filter, Finset.mem_finsuppAntidiag] at he
      rw [mem_posTupleFinset]
      refine ⟨fun i ↦ he.2 _ (Finset.orderEmbOfFin_mem s hs i), ?_⟩
      have hsum_eq : ∑ i : Fin d, e (s.orderEmbOfFin hs i) = ∑ q : s, e q.1 :=
        Fintype.sum_equiv (s.orderIsoOfFin hs) _ _ fun i ↦
          congrArg e (Finset.coe_orderIsoOfFin_apply s hs i).symm
      rw [hsum_eq, Finset.sum_coe_sort s e, he.1.1])
    (fun k hk ↦ finset_orderEmb_single_sum_mem s hs k hk)
    (fun e he ↦ by
      rw [Finset.mem_filter, Finset.mem_finsuppAntidiag] at he
      ext q
      by_cases hqs : q ∈ s
      · let j := (s.orderIsoOfFin hs).symm ⟨q, hqs⟩
        have hj : s.orderEmbOfFin hs j = q := by
          rw [← Finset.coe_orderIsoOfFin_apply s hs]
          exact congrArg Subtype.val ((s.orderIsoOfFin hs).apply_symm_apply ⟨q, hqs⟩)
        rw [← hj, finset_orderEmb_single_sum_apply s hs _ j]
      · rw [finset_orderEmb_single_sum_eq_zero_of_notMem s hs _ hqs]
        exact (Finsupp.notMem_support_iff.mp fun hmem ↦ hqs (he.1.2 hmem)).symm)
    (fun k _ ↦ funext fun j ↦ finset_orderEmb_single_sum_apply s hs k j)
    (fun e _ ↦ by
      rw [← Finset.prod_coe_sort s]
      refine (Fintype.prod_equiv (s.orderIsoOfFin hs) _ _ fun i ↦ ?_).symm
      simp)

private lemma iteratedDeriv_prod_range_one_add_eq (c : ℕ → ℕ → ℂ) (f : ℕ → ℂ → ℂ)
    (hf_cd : ∀ q : ℕ, ContDiffAt ℂ (⊤ : WithTop ℕ∞) (f q) 0)
    (hf_coeff : ∀ q k : ℕ, iteratedDeriv k (f q) 0 / (k.factorial : ℂ) =
      if k = 0 then 0 else c q k)
    (m Q : ℕ) :
    iteratedDeriv m (fun u ↦ ∏ q ∈ Finset.range Q, (1 + f q u)) 0 / (m.factorial : ℂ) =
      ∑ d ∈ Finset.range (m + 1), ∑ k ∈ posTupleFinset m d,
        ∑ q ∈ strictFinsetRange Q d, ∏ i : Fin d, c (q.1 i) (k i) := by
  have hprod_sum : (fun u ↦ ∏ q ∈ Finset.range Q, (1 + f q u)) =
      ∑ s ∈ (Finset.range Q).powerset, fun u ↦ ∏ q ∈ s, f q u := by
    ext u; rw [Finset.sum_apply, Finset.prod_one_add]
  have hcd_s : ∀ s ∈ (Finset.range Q).powerset,
      ContDiffAt ℂ (m : ℕ∞) (fun u ↦ ∏ q ∈ s, f q u) 0 :=
    fun s _ ↦ (contDiffAt_finset_prod s fun q _ ↦ hf_cd q).of_le le_top
  rw [hprod_sum, iteratedDeriv_sum hcd_s, Finset.sum_div]
  have hterm_s : ∀ s ∈ (Finset.range Q).powerset,
      iteratedDeriv m (fun u ↦ ∏ q ∈ s, f q u) 0 / (m.factorial : ℂ) =
        ∑ e ∈ (s.finsuppAntidiag m).filter (fun e ↦ ∀ q ∈ s, 1 ≤ e q), ∏ q ∈ s, c q (e q) := by
    intro s _
    rw [iteratedDeriv_finset_prod_div_factorial s m fun q _ ↦ hf_cd q]
    simp_rw [hf_coeff]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    split_ifs with hall
    · refine Finset.prod_congr rfl fun q hq ↦ ?_
      have hq0 : e q ≠ 0 := by have := hall q hq; omega
      simp [hq0]
    · simp only [not_forall] at hall
      rcases hall with ⟨q₀, hq₀, hlt⟩
      have hq₀0 : e q₀ = 0 := by omega
      exact Finset.prod_eq_zero hq₀ (by simp [hq₀0])
  rw [Finset.sum_congr rfl hterm_s]
  have hzero_big : ∀ s ∈ (Finset.range Q).powerset, m < s.card →
      ∑ e ∈ (s.finsuppAntidiag m).filter (fun e ↦ ∀ q ∈ s, 1 ≤ e q), ∏ q ∈ s, c q (e q) = 0 := by
    intro s _ hbig
    refine Finset.sum_eq_zero fun e he ↦ ?_
    rw [Finset.mem_filter, Finset.mem_finsuppAntidiag] at he
    have hle : s.card ≤ s.sum e := by
      simpa using Finset.sum_le_sum (s := s) (f := fun _ ↦ (1 : ℕ)) (g := e) fun q hq ↦ he.2 q hq
    omega
  have hpow_filter :
      ∑ s ∈ (Finset.range Q).powerset,
        ∑ e ∈ (s.finsuppAntidiag m).filter (fun e ↦ ∀ q ∈ s, 1 ≤ e q), ∏ q ∈ s, c q (e q) =
      ∑ s ∈ (Finset.range Q).powerset.filter (fun s ↦ s.card ≤ m),
        ∑ e ∈ (s.finsuppAntidiag m).filter (fun e ↦ ∀ q ∈ s, 1 ≤ e q), ∏ q ∈ s, c q (e q) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    split_ifs with hle
    · rfl
    · exact hzero_big s hs (by omega)
  rw [hpow_filter]
  have hcard_maps : ∀ s ∈ (Finset.range Q).powerset.filter (fun s ↦ s.card ≤ m),
      s.card ∈ Finset.range (m + 1) := by
    intro s hs
    rw [Finset.mem_filter] at hs
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le hs.2)
  rw [← Finset.sum_fiberwise_of_maps_to hcard_maps]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hdm : d ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
  have hfilt_eq :
      ((Finset.range Q).powerset.filter (fun s ↦ s.card ≤ m)).filter (fun s ↦ s.card = d) =
        (Finset.range Q).powerset.filter (fun s ↦ s.card = d) := by
    ext s; simp only [Finset.mem_filter]
    exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, h.2.le.trans hdm⟩, h.2⟩⟩
  rw [hfilt_eq]
  rw [← Finset.sum_attach ((Finset.range Q).powerset.filter (fun s ↦ s.card = d)),
    Finset.sum_congr rfl fun s _ ↦ sum_finsuppAntidiag_pos_eq_posTuple (d := d) c s.1
      (by have h := s.2; rw [Finset.mem_filter] at h; exact h.2),
    Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  symm
  dsimp only [strictFinsetRange]
  refine Finset.sum_image fun _ _ _ _ h ↦ ?_
  have hinj := (equivStrictMonoFinsetCard d).symm.injective h
  exact Subtype.ext (congrArg (Subtype.val : {s : Finset ℕ // s.card = d} → Finset ℕ) hinj)

private lemma summable_col_of_bound {c : ℕ → ℕ → ℂ} {r : ℝ} (hr : 0 < r)
    {w : ℕ → ℝ} (hw : Summable w)
    (hc_sum : ∀ q : ℕ, Summable fun k : ℕ ↦ ‖c q (k + 1)‖ * r ^ (k + 1))
    (hc_le : ∀ q : ℕ, ∑' k : ℕ, ‖c q (k + 1)‖ * r ^ (k + 1) ≤ w q) (j : ℕ) :
    Summable fun q : ℕ ↦ ‖c q (j + 1)‖ := by
  have hrpow : 0 < r ^ (j + 1) := pow_pos hr (j + 1)
  have hnonneg : ∀ q : ℕ, 0 ≤ ‖c q (j + 1)‖ * r ^ (j + 1) :=
    fun q ↦ mul_nonneg (norm_nonneg _) hrpow.le
  have hle_w : ∀ q : ℕ, ‖c q (j + 1)‖ * r ^ (j + 1) ≤ w q := fun q ↦
    ((hc_sum q).le_tsum j fun k _ ↦ mul_nonneg (norm_nonneg _) (pow_nonneg hr.le _)).trans (hc_le q)
  have hsum_r := hw.of_nonneg_of_le hnonneg hle_w
  exact (hsum_r.div_const (r ^ (j + 1))).congr fun q ↦ mul_div_cancel_right₀ _ hrpow.ne'

private lemma summable_strictMono_prod_of_bound {c : ℕ → ℕ → ℂ} {r : ℝ} (hr : 0 < r)
    {w : ℕ → ℝ} (hw : Summable w)
    (hc_sum : ∀ q : ℕ, Summable fun k : ℕ ↦ ‖c q (k + 1)‖ * r ^ (k + 1))
    (hc_le : ∀ q : ℕ, ∑' k : ℕ, ‖c q (k + 1)‖ * r ^ (k + 1) ≤ w q)
    {d : ℕ} (k : Fin d → ℕ) (hk1 : ∀ i : Fin d, 1 ≤ k i) :
    Summable fun q : {q : Fin d → ℕ // StrictMono q} ↦ ∏ i : Fin d, c (q.1 i) (k i) := by
  have hprod_all : Summable fun q : Fin d → ℕ ↦ ‖∏ i : Fin d, c (q i) (k i)‖ :=
    summable_norm_finProd (c := fun i n ↦ c n (k i)) fun i ↦ by
      obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp (hk1 i))
      rw [hj]
      exact summable_col_of_bound hr hw hc_sum hc_le j
  exact (hprod_all.comp_injective Subtype.val_injective).of_norm

private lemma tendsto_finset_sum_atTop {ι E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    [ContinuousAdd E] (s : Finset ι) {f : ι → ℕ → E} {g : ι → E}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (g i))) :
    Tendsto (fun n : ℕ ↦ ∑ i ∈ s, f i n) atTop (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma eventually_mem_strictFinsetRange (d : ℕ) (q : {q : Fin d → ℕ // StrictMono q}) :
    ∀ᶠ Q in atTop, q ∈ strictFinsetRange Q d := by
  rw [eventually_atTop]
  refine ⟨(Finset.univ.sup fun i : Fin d ↦ q.1 i) + 1, fun Q hQ ↦ ?_⟩
  dsimp only [strictFinsetRange]
  refine Finset.mem_image.mpr ?_
  have hs_mem : Finset.image q.1 Finset.univ ∈
      (Finset.range Q).powerset.filter (fun s ↦ s.card = d) := by
    rw [Finset.mem_filter, Finset.mem_powerset]
    refine ⟨fun x hx ↦ ?_, (Finset.card_image_of_injective _ q.2.injective).trans (by simp)⟩
    rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
    have hle : q.1 i ≤ Finset.univ.sup fun j : Fin d ↦ q.1 j :=
      Finset.le_sup (Finset.mem_univ i)
    exact Finset.mem_range.mpr (by omega)
  exact ⟨⟨Finset.image q.1 Finset.univ, hs_mem⟩, Finset.mem_attach _ _,
    (equivStrictMonoFinsetCard d).left_inv q⟩

private lemma tendsto_taylorCoeff_tprod_one_add {f : ℕ → ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    {w : ℕ → ℝ} (hw : Summable w)
    (hf_diff : ∀ q : ℕ, DifferentiableOn ℂ (f q) (Metric.ball 0 r))
    (hf_le : ∀ q : ℕ, ∀ z ∈ Metric.ball (0 : ℂ) r, ‖f q z‖ ≤ w q) (m : ℕ) :
    Tendsto (fun Q : ℕ ↦
      iteratedDeriv m (fun u ↦ ∏ q ∈ Finset.range Q, (1 + f q u)) 0 / (m.factorial : ℂ))
      atTop
      (𝓝 (iteratedDeriv m (fun u ↦ ∏' q : ℕ, (1 + f q u)) 0 / (m.factorial : ℂ))) := by
  have hf_bound : ∀ K ⊆ Metric.ball (0 : ℂ) r, IsCompact K →
      ∃ u : ℕ → ℝ, Summable u ∧ ∀ᶠ q in atTop, ∀ z ∈ K, ‖f q z‖ ≤ u q :=
    fun K hKU _ ↦ ⟨w, hw, Eventually.of_forall fun q z hz ↦ hf_le q z (hKU hz)⟩
  have hloc := hasProdLocallyUniformlyOn_one_add_of_compact_bound Metric.isOpen_ball
    (fun q ↦ (hf_diff q).continuousOn) hf_bound
  refine tendsto_taylorCoeff_of_tendstoLocallyUniformlyOn Metric.isOpen_ball
    (Metric.mem_ball_self hr) hloc.tendstoLocallyUniformlyOn_finsetRange ?_ m
  refine Eventually.of_forall fun Q ↦ ?_
  induction Q with
  | zero => simpa only [Finset.range_zero, Finset.prod_empty] using differentiableOn_const _
  | succ Q ih =>
    have heq : (fun z ↦ ∏ i ∈ Finset.range (Q + 1), (1 + f i z)) =
        fun z ↦ (∏ i ∈ Finset.range Q, (1 + f i z)) * (1 + f Q z) := by
      ext z; exact Finset.prod_range_succ _ Q
    rw [heq]; exact ih.mul ((differentiableOn_const _).add (hf_diff Q))

/-- Taylor coefficient extraction at `0` for an infinite product of power series:
if `∑' k, ‖c q (k + 1)‖ * r ^ (k + 1) ≤ w q` with `0 < r` and `Summable w`, then
`[u^m] ∏' q, (1 + ∑' k, c q (k + 1) * u ^ (k + 1))` equals
`∑ d ∈ range (m + 1), ∑ k ∈ posTupleFinset m d, ∑' q : StrictMono, ∏ i, c (q.1 i) (k i)`. -/
theorem iteratedDeriv_tprod_one_add_tsum_pow {c : ℕ → ℕ → ℂ} {r : ℝ} (hr : 0 < r)
    {w : ℕ → ℝ} (hw : Summable w)
    (hc_sum : ∀ q : ℕ, Summable fun k : ℕ ↦ ‖c q (k + 1)‖ * r ^ (k + 1))
    (hc_le : ∀ q : ℕ, ∑' k : ℕ, ‖c q (k + 1)‖ * r ^ (k + 1) ≤ w q) (m : ℕ) :
    iteratedDeriv m (fun u : ℂ ↦ ∏' q : ℕ, (1 + ∑' k : ℕ, c q (k + 1) * u ^ (k + 1))) 0 /
        (m.factorial : ℂ) =
      ∑ d ∈ Finset.range (m + 1), ∑ k ∈ posTupleFinset m d,
        ∑' q : {q : Fin d → ℕ // StrictMono q}, ∏ i : Fin d, c (q.1 i) (k i) := by
  let c₀ : ℕ → ℕ → ℂ := fun q k ↦ if k = 0 then 0 else c q k
  let f : ℕ → ℂ → ℂ := fun q u ↦ ∑' k : ℕ, c₀ q k * u ^ k
  have hf_sum : ∀ q : ℕ, Summable fun k : ℕ ↦ ‖c₀ q k‖ * r ^ k := fun q ↦ by
    rw [← summable_nat_add_iff 1]; exact (hc_sum q).congr fun k ↦ by simp [c₀]
  have hf_diff : ∀ q : ℕ, DifferentiableOn ℂ (f q) (Metric.ball 0 r) :=
    fun q ↦ differentiableOn_tsum_pow_of_summable hr (hf_sum q)
  have hf_coeff : ∀ q k : ℕ, iteratedDeriv k (f q) 0 / (k.factorial : ℂ) = c₀ q k :=
    fun q k ↦ iteratedDeriv_tsum_pow_div_factorial hr (hf_sum q) k
  have hf_eq_ball : ∀ q : ℕ, ∀ u ∈ Metric.ball (0 : ℂ) r,
      f q u = ∑' k : ℕ, c q (k + 1) * u ^ (k + 1) := by
    intro q u hu
    have hur : ‖u‖ ≤ r := by
      simpa [Metric.mem_ball, dist_zero_right] using (le_of_lt (Metric.mem_ball.mp hu))
    have hsum_u : Summable fun k : ℕ ↦ c₀ q k * u ^ k := by
      refine ((hf_sum q).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ ?_).of_norm
      rw [norm_mul, norm_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg u) hur k) (norm_nonneg _)
    dsimp only [f]; rw [hsum_u.tsum_eq_zero_add]; simp [c₀]
  have hprod_eq_nhds :
      (fun u : ℂ ↦ ∏' q : ℕ, (1 + ∑' k : ℕ, c q (k + 1) * u ^ (k + 1))) =ᶠ[𝓝 (0 : ℂ)]
        fun u : ℂ ↦ ∏' q : ℕ, (1 + f q u) := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hr] with u hu
    exact tprod_congr fun q ↦ by rw [hf_eq_ball q u hu]
  rw [hprod_eq_nhds.iteratedDeriv_eq m]
  have hf_le : ∀ q : ℕ, ∀ z ∈ Metric.ball (0 : ℂ) r, ‖f q z‖ ≤ w q := by
    intro q z hz
    have hzr : ‖z‖ ≤ r := by
      simpa [Metric.mem_ball, dist_zero_right] using (le_of_lt (Metric.mem_ball.mp hz))
    have hsum_z : Summable fun k : ℕ ↦ ‖c₀ q k * z ^ k‖ := by
      refine (hf_sum q).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ ?_
      rw [norm_mul, norm_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hzr k) (norm_nonneg _)
    calc
      ‖f q z‖ ≤ ∑' k : ℕ, ‖c₀ q k * z ^ k‖ := norm_tsum_le_tsum_norm hsum_z
      _ ≤ ∑' k : ℕ, ‖c₀ q k‖ * r ^ k := hsum_z.tsum_le_tsum (fun k ↦ by
          rw [norm_mul, norm_pow]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hzr k)
            (norm_nonneg _)) (hf_sum q)
      _ = ∑' k : ℕ, ‖c q (k + 1)‖ * r ^ (k + 1) := by
          rw [(hf_sum q).tsum_eq_zero_add]; simp [c₀]
      _ ≤ w q := hc_le q
  have htend_lhs := tendsto_taylorCoeff_tprod_one_add hr hw hf_diff hf_le m
  have hf_cd : ∀ q : ℕ, ContDiffAt ℂ (⊤ : WithTop ℕ∞) (f q) 0 := fun q ↦
    ((hf_diff q).contDiffOn Metric.isOpen_ball).contDiffAt (Metric.ball_mem_nhds 0 hr)
  have hQ_eq : ∀ Q : ℕ,
      iteratedDeriv m (fun u ↦ ∏ q ∈ Finset.range Q, (1 + f q u)) 0 / (m.factorial : ℂ) =
        ∑ d ∈ Finset.range (m + 1), ∑ k ∈ posTupleFinset m d,
          ∑ q ∈ strictFinsetRange Q d, ∏ i : Fin d, c (q.1 i) (k i) :=
    fun Q ↦ iteratedDeriv_prod_range_one_add_eq c f hf_cd hf_coeff m Q
  have htend_rhs :
      Tendsto (fun Q : ℕ ↦ ∑ d ∈ Finset.range (m + 1), ∑ k ∈ posTupleFinset m d,
          ∑ q ∈ strictFinsetRange Q d, ∏ i : Fin d, c (q.1 i) (k i))
        atTop (𝓝 (∑ d ∈ Finset.range (m + 1), ∑ k ∈ posTupleFinset m d,
          ∑' q : {q : Fin d → ℕ // StrictMono q}, ∏ i : Fin d, c (q.1 i) (k i))) :=
    tendsto_finset_sum_atTop _ fun d _ ↦ tendsto_finset_sum_atTop _ fun k hk ↦
      tendsto_sum_of_exhausting_finset
        (summable_strictMono_prod_of_bound hr hw hc_sum hc_le k
          ((mem_posTupleFinset m d k).mp hk).1)
        (eventually_mem_strictFinsetRange d)
  exact tendsto_nhds_unique (by simpa only [← hQ_eq] using htend_lhs) htend_rhs

/-- Taylor coefficient extraction at `0` for `∏' q, (1 + ∑' k, (α (k + 1) q : ℂ) * u ^ (k + 1))`:
expresses `[u^m]` directly as a sum over partitions `ν : m.Partition` of distinct-permutation
sums over strictly increasing tuples. -/
theorem iteratedDeriv_tprod_one_add_ofReal_tsum_pow {α : ℕ → ℕ → ℝ} {r : ℝ} (hr : 0 < r)
    {w : ℕ → ℝ} (hw : Summable w)
    (hα_sum : ∀ q : ℕ, Summable fun k : ℕ ↦ |α (k + 1) q| * r ^ (k + 1))
    (hα_le : ∀ q : ℕ, ∑' k : ℕ, |α (k + 1) q| * r ^ (k + 1) ≤ w q) (m : ℕ) :
    iteratedDeriv m (fun u : ℂ ↦ ∏' q : ℕ, (1 + ∑' k : ℕ, (α (k + 1) q : ℂ) * u ^ (k + 1))) 0 /
        (m.factorial : ℂ) =
      (((∑ ν : m.Partition, ∑ k ∈ permTupleFinset ν,
        ∑' q : {q : Fin (ν.parts.sort (· ≥ ·)).length → ℕ // StrictMono q},
          ∏ j : Fin (ν.parts.sort (· ≥ ·)).length, α (k j) (q.1 j) : ℝ) : ℂ)) := by
  have hc_sum : ∀ q : ℕ, Summable fun k : ℕ ↦ ‖(α (k + 1) q : ℂ)‖ * r ^ (k + 1) := by
    simpa [Complex.norm_real, Real.norm_eq_abs] using hα_sum
  have hc_le : ∀ q : ℕ, ∑' k : ℕ, ‖(α (k + 1) q : ℂ)‖ * r ^ (k + 1) ≤ w q := by
    simpa [Complex.norm_real, Real.norm_eq_abs] using hα_le
  rw [iteratedDeriv_tprod_one_add_tsum_pow (c := fun q k ↦ (α k q : ℂ)) hr hw hc_sum hc_le m]
  have hcast :
      (∑ d ∈ Finset.range (m + 1), ∑ k ∈ posTupleFinset m d,
        ∑' q : {q : Fin d → ℕ // StrictMono q}, ∏ i : Fin d, (α (k i) (q.1 i) : ℂ)) =
      (((∑ d ∈ Finset.range (m + 1), ∑ k ∈ posTupleFinset m d,
        ∑' q : {q : Fin d → ℕ // StrictMono q}, ∏ i : Fin d, α (k i) (q.1 i) : ℝ) : ℂ)) := by
    push_cast; rfl
  rw [hcast]
  congr 1
  simp_rw [sum_posTuple_by_partition]
  have hterm : ∀ d ∈ Finset.range (m + 1),
      ∑ ν : {ν : m.Partition // ν.parts.card = d}, ∑ k ∈ permTupleFinset ν.1,
        ∑' q₀ : {q₀ : Fin d → ℕ // StrictMono q₀},
          ∏ i : Fin d, α (k (i.cast (by rw [Multiset.length_sort, ν.2]))) (q₀.1 i) =
      ∑ ν ∈ Finset.univ.filter (fun ν : m.Partition ↦ ν.parts.card = d),
        ∑ k ∈ permTupleFinset ν,
          ∑' q : {q : Fin (ν.parts.sort (· ≥ ·)).length → ℕ // StrictMono q},
            ∏ j : Fin (ν.parts.sort (· ≥ ·)).length, α (k j) (q.1 j) := fun d _ ↦ by
    rw [← Finset.sum_coe_sort (Finset.univ.filter fun ν : m.Partition ↦ ν.parts.card = d)]
    exact (Fintype.sum_equiv
      (Equiv.subtypeEquivRight fun ν ↦ by simp) _ _ fun ν ↦
      Finset.sum_congr rfl fun k _ ↦
        tsum_strictMono_cast (by rw [Multiset.length_sort, ν.2]) k α)
  rw [Finset.sum_congr rfl hterm]
  have hmaps : ∀ ν ∈ (Finset.univ : Finset m.Partition),
      ν.parts.card ∈ Finset.range (m + 1) := fun ν _ ↦
    Finset.mem_range.mpr (Nat.lt_succ_iff.mpr
      (by simpa [ν.parts_sum] using ν.parts.card_nsmul_le_sum (a := 1) fun _ hx ↦ ν.parts_pos hx))
  exact Finset.sum_fiberwise_of_maps_to hmaps
    (fun ν ↦ ∑ k ∈ permTupleFinset ν,
      ∑' q : {q : Fin (ν.parts.sort (· ≥ ·)).length → ℕ // StrictMono q},
        ∏ j : Fin (ν.parts.sort (· ≥ ·)).length, α (k j) (q.1 j))

end InfiniteProductTaylorCoefficients

end Papers.arxiv_2608_22561
