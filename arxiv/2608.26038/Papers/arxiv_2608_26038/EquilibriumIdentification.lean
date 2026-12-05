module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Renjie Feng, Dong Yao, "Rotated semicircle
   laws for permanental roots of Gaussian random matrices", arXiv:2608.26038,
   https://arxiv.org/abs/2608.26038. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_26038.WeightedChebyshev
public import TauCeti.Analysis.InnerProductSpace.Harmonic.Subharmonic

import PaperLib.Analysis.Complex.LogarithmicPotential.SpecialMeasures
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Log
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Papers.arxiv_2608_26038.HermiteBounds
import TauCeti.Analysis.InnerProductSpace.Harmonic.LogNorm
import TauCeti.Analysis.InnerProductSpace.Harmonic.MeanValue.Basic
import TauCeti.Analysis.PDE.PoissonIntegral.Ball
import TauCeti.Probability.Distributions.Semicircle.Basic
import TauCeti.Probability.Distributions.Semicircle.PDF

/-!
# Equilibrium Potential Bounds and Clamped Potentials for Weighted Extremal Polynomials

Formalizes Steps 1–2 of Part (b) of Theorem `\label{thm:Saff-Totik-specialized}`
(`\label{eq:weighted-asymptotic-extremality}`) of Feng and Yao (`arXiv:2608.26038`, Section 4):

* Interval-averaged logarithmic potential inequality along weakly convergent subsequences of
  projected zero counting measures (`intervalAverage_potential_bound_of_subseq`);
* Pointwise lower bound `1/2 - x^2 / 4 ≤ U^ν(x)` on `[-2, 2]` via Fatou's lemma and local
  integrability (`logPotential_ge_semicircle_on_Icc`);
* Truncated (clamped) logarithmic potentials `clampedLogPotential`, continuity, superharmonicity
  (subharmonicity of `-clampedLogPotential`), and uniform Dini-type lower approximation on
  `[-2, 2]` (`exists_clampedLogPotential_ge_on_Icc`);
* Global continuity of the standard semicircle logarithmic potential `U^{μ_sc}` on `ℂ`
  (`continuous_logPotential_stdSemicircle`).

## Main declarations

* `Papers.«arxiv-2608.26038».weightedSupNorm_bounds_of_natDegree_le`: nonnegativity and pointwise
  Gaussian weight bound for `weightedSupNorm`.
* `Papers.«arxiv-2608.26038».intervalAverage_potential_bound_of_subseq`: interval-averaged
  logarithmic potential bound on `[-2, 2]` for subsequential weak limits of `projReal4_# ν_{M_N}`.
* `Papers.«arxiv-2608.26038».clampedLogPotential`,
  `Papers.«arxiv-2608.26038».clampedLogPotential_def`,
  `Papers.«arxiv-2608.26038».integrable_neg_log_max_exp`,
  `Papers.«arxiv-2608.26038».continuous_clampedLogPotential`,
  `Papers.«arxiv-2608.26038».subharmonicOn_neg_clampedLogPotential`,
  `Papers.«arxiv-2608.26038».le_iSup_clampedLogPotential_on_Icc`,
  `Papers.«arxiv-2608.26038».exists_clampedLogPotential_ge_on_Icc`: truncated potential properties
  used in the subharmonic maximum principle step.
* `Papers.«arxiv-2608.26038».integrable_log_norm_sub_stdSemicircle`,
  `Papers.«arxiv-2608.26038».continuous_logPotential_stdSemicircle`: integrability and continuity
  of the semicircle potential on `ℂ`.

## Source correspondence

Corresponds to `PermanentalRoots.tex` (`arXiv:2608.26038`),
Section 4 (`\subsection{Distribution of zeros}`, Theorem `\label{thm:Saff-Totik-specialized}`,
Part (b)).

-/

public section

noncomputable section

open Complex Filter InnerProductSpace MeasureTheory Metric Polynomial ProbabilityTheory Real Set
open TauCeti TauCeti.Probability Topology
open scoped BigOperators ENNReal NNReal BoundedContinuousFunction

namespace Papers.arxiv_2608_26038

/-! ### Step 1: Interval-averaged potential bound along convergent subsequences -/

/-- Nonnegativity and pointwise Gaussian weight upper bound for `weightedSupNorm N M` when
`M.natDegree ≤ N` and `1 ≤ N`. -/
theorem weightedSupNorm_bounds_of_natDegree_le {C : ℝ} (hCpos : 0 < C)
    (hC : ∀ (N : ℕ), 1 ≤ N → ∀ x : ℝ, hermiteDiagKernel N x ≤ C * (N : ℝ))
    {N : ℕ} (hN : 1 ≤ N) {M : Polynomial ℂ} (hdeg : M.natDegree ≤ N) :
    0 ≤ weightedSupNorm N M ∧
      (∀ x : ℝ, ‖M.eval (x : ℂ)‖ * Real.exp (-((N : ℝ) * x ^ 2 / 4)) ≤ weightedSupNorm N M) := by
  have hle := norm_eval_mul_exp_le_of_natDegree_le hCpos hC hN hdeg
  have hbdd : BddAbove (Set.range fun x : ℝ ↦
      ‖M.eval (x : ℂ)‖ * Real.exp (-((N : ℝ) * x ^ 2 / 4))) :=
    ⟨_, by rintro _ ⟨x, rfl⟩; exact hle x⟩
  have hpt : ∀ x : ℝ,
      ‖M.eval (x : ℂ)‖ * Real.exp (-((N : ℝ) * x ^ 2 / 4)) ≤ weightedSupNorm N M := fun x ↦ by
    rw [weightedSupNorm_def]; exact le_csSup hbdd ⟨x, rfl⟩
  exact ⟨le_trans (by positivity) (hpt 0), hpt⟩

private lemma sq_sub_projReal4_add_dist_sq_le {x : ℝ} (hx : x ∈ Set.Icc (-2 : ℝ) 2) (z : ℂ) :
    (x - projReal4 z) ^ 2 + ‖z - (projReal4 z : ℂ)‖ ^ 2 ≤ ‖(x : ℂ) - z‖ ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
    Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, zero_sub,
    projReal4_apply]
  rcases le_total z.re 4 with hle4 | hgt4
  · rw [min_eq_right hle4]
    rcases le_total (-4) z.re with hge4 | hlt4
    · rw [max_eq_right hge4]; linarith
    · rw [max_eq_left hlt4]; nlinarith [hx.1]
  · rw [min_eq_left hgt4, max_eq_right (by norm_num : (-4 : ℝ) ≤ 4)]; nlinarith [hx.2]

private lemma intervalIntegral_log_abs_sub (a b t : ℝ) :
    (∫ x in a..b, Real.log |x - t|) =
      ((b - t) * Real.log |b - t| - (b - t)) - ((a - t) * Real.log |a - t| - (a - t)) := by
  simp_rw [Real.log_abs]
  rw [intervalIntegral.integral_comp_sub_right (f := Real.log) t, integral_log]; ring

private lemma continuous_intervalIntegral_log_abs_sub (a b : ℝ) :
    Continuous (fun t : ℝ ↦ ∫ x in a..b, Real.log |x - t|) := by
  simp_rw [intervalIntegral_log_abs_sub]
  have h1 : Continuous (fun u : ℝ ↦ u * Real.log |u|) := by
    have heq : (fun u : ℝ ↦ u * Real.log |u|) = fun u : ℝ ↦ u * Real.log u := by
      ext u; simp only [Real.log_abs]
    rw [heq]; exact Real.continuous_mul_log
  have h2 : Continuous (fun u : ℝ ↦ u * Real.log |u| - u) := h1.sub continuous_id
  exact (h2.comp (continuous_const.sub continuous_id)).sub
    (h2.comp (continuous_const.sub continuous_id))

/-- Along any weakly convergent subsequence `(projReal4)_# ν_{M_{φ(k)+1}} → ν` supported on
`[-4, 4]`, the interval-averaged logarithmic potential satisfies
`(b - a)⁻¹ ∫ (∫_a^b log |x - t| dx) dν(t) ≤ (b - a)⁻¹ ∫_a^b (x^2 / 4 - 1/2) dx`
for every `-2 ≤ a < b ≤ 2`. -/
theorem intervalAverage_potential_bound_of_subseq
    {M : ℕ → Polynomial ℂ} (hMonic : ∀ N, (M (N + 1)).Monic)
    (hdeg : ∀ N, (M (N + 1)).natDegree = N + 1)
    (hext : Filter.Tendsto
      (fun N : ℕ ↦ weightedSupNorm (N + 1) (M (N + 1)) ^ (((N + 1 : ℕ) : ℝ)⁻¹))
      Filter.atTop (nhds (Real.exp (-(1 / 2 : ℝ)))))
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {ν : ProbabilityMeasure ℝ}
    (hν_supp : (ν : Measure ℝ) (Set.Icc (-4 : ℝ) 4)ᶜ = 0)
    (hconv : Tendsto (fun k : ℕ ↦ (normZeroCountingMeasure (M (φ k + 1))
      (by rw [hdeg]; positivity)).map projReal4) atTop (nhds ν))
    (a b : ℝ) (ha : -2 ≤ a) (hab : a < b) (hb : b ≤ 2) :
    (b - a)⁻¹ * ∫ t : ℝ, (∫ x in a..b, Real.log |x - t|) ∂(ν : Measure ℝ) ≤
      (b - a)⁻¹ * ∫ x in a..b, (x ^ 2 / 4 - 1 / 2) := by
  obtain ⟨C, hCpos, hC⟩ := exists_const_hermiteDiagKernel_le
  have hlog_ext : Tendsto (fun N : ℕ ↦
      Real.log (weightedSupNorm (N + 1) (M (N + 1)) ^ (((N + 1 : ℕ) : ℝ)⁻¹)))
      atTop (nhds (-(1 / 2 : ℝ))) := by
    have h1 := ((Real.continuousAt_log (Real.exp_pos _).ne').tendsto).comp hext
    rwa [Real.log_exp] at h1
  have hba : 0 < b - a := sub_pos.mpr hab
  let g_ab : ℝ → ℝ := fun t ↦ (b - a)⁻¹ * ∫ x in a..b, Real.log |x - t|
  have hg_cont : Continuous g_ab :=
    (continuous_intervalIntegral_log_abs_sub a b).const_mul (b - a)⁻¹
  obtain ⟨B₀, hB₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hg_cont.continuousOn
  let B : ℝ := max 1 B₀
  have hB : 0 ≤ B := le_trans zero_le_one (le_max_left _ _)
  let Φ_ab : ℝ →ᵇ ℝ := BoundedContinuousFunction.mkOfBound
    ⟨fun t : ℝ ↦ max (-B) (min B (g_ab t)), by fun_prop⟩ (2 * B) fun t₁ t₂ ↦ by
      have hbd (t : ℝ) : |max (-B) (min B (g_ab t))| ≤ B := by
        rw [abs_le]; exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
      rw [Real.dist_eq]; change |max (-B) (min B (g_ab t₁)) - max (-B) (min B (g_ab t₂))| ≤ _
      linarith [abs_sub (max (-B) (min B (g_ab t₁))) (max (-B) (min B (g_ab t₂))), hbd t₁, hbd t₂]
  have hΦ_eq {t : ℝ} (ht : t ∈ Set.Icc (-4 : ℝ) 4) : Φ_ab t = g_ab t := by
    change max (-B) (min B (g_ab t)) = g_ab t
    have htB : |g_ab t| ≤ B := (hB₀ t ht).trans (le_max_right _ _)
    rw [min_eq_right (abs_le.mp htB).2, max_eq_right (abs_le.mp htB).1]
  have hlim_lhs : Tendsto (fun k : ℕ ↦ ∫ t : ℝ, g_ab t ∂(((normZeroCountingMeasure
      (M (φ k + 1)) (by rw [hdeg]; positivity)).map projReal4 :
        ProbabilityMeasure ℝ) : Measure ℝ)) atTop (nhds (∫ t : ℝ, g_ab t ∂(ν : Measure ℝ))) := by
    have ht := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hconv) Φ_ab
    have hν_eq : (∫ t : ℝ, Φ_ab t ∂(ν : Measure ℝ)) = ∫ t : ℝ, g_ab t ∂(ν : Measure ℝ) :=
      integral_congr_ae (by filter_upwards [ae_iff.mpr hν_supp] with t ht using hΦ_eq ht)
    rw [hν_eq] at ht
    refine ht.congr fun k ↦ integral_congr_ae ?_
    change ∀ᵐ y : ℝ ∂Measure.map projReal4
      (normZeroCountingMeasure (M (φ k + 1)) (by rw [hdeg]; positivity) : Measure ℂ),
      Φ_ab y = g_ab y
    rw [ae_map_iff continuous_projReal4.aemeasurable
      (measurableSet_eq_fun Φ_ab.continuous.measurable hg_cont.measurable)]
    exact Eventually.of_forall fun z ↦ hΦ_eq (projReal4_mem_Icc z)
  let rhs_seq : ℕ → ℝ := fun k ↦ (b - a)⁻¹ * ∫ x in a..b,
    (x ^ 2 / 4 + Real.log (weightedSupNorm (φ k + 1) (M (φ k + 1)) ^
      (((φ k + 1 : ℕ) : ℝ)⁻¹)))
  have hlim_rhs : Tendsto rhs_seq atTop
      (nhds ((b - a)⁻¹ * ∫ x in a..b, (x ^ 2 / 4 - 1 / 2))) := by
    have hint_eq : ∀ k : ℕ, rhs_seq k = (b - a)⁻¹ * ((∫ x in a..b, x ^ 2 / 4) +
        (b - a) * Real.log (weightedSupNorm (φ k + 1) (M (φ k + 1)) ^
          (((φ k + 1 : ℕ) : ℝ)⁻¹))) := fun k ↦ by
      dsimp only [rhs_seq]; congr 1
      rw [intervalIntegral.integral_add ((by fun_prop : Continuous fun x : ℝ ↦
        x ^ 2 / 4).intervalIntegrable _ _) intervalIntegrable_const,
        intervalIntegral.integral_const, smul_eq_mul, mul_comm (b - a)]
    have htarget : (b - a)⁻¹ * ((∫ x in a..b, x ^ 2 / 4) + (b - a) * (-(1 / 2 : ℝ))) =
        (b - a)⁻¹ * ∫ x in a..b, (x ^ 2 / 4 - 1 / 2) := by
      congr 1; rw [intervalIntegral.integral_sub ((by fun_prop : Continuous fun x : ℝ ↦
        x ^ 2 / 4).intervalIntegrable _ _) intervalIntegrable_const,
        intervalIntegral.integral_const, smul_eq_mul]; ring
    rw [funext hint_eq, ← htarget]
    exact ((hlog_ext.comp hφ.tendsto_atTop).const_mul (b - a) |>.const_add _).const_mul _
  simp_rw [g_ab, integral_const_mul] at hlim_lhs
  refine le_of_tendsto_of_tendsto hlim_lhs hlim_rhs (Eventually.of_forall fun k ↦ ?_)
  set N : ℕ := φ k
  have hdegN : 0 < (M (N + 1)).natDegree := by rw [hdeg N]; positivity
  have hmap_int : (∫ t : ℝ, g_ab t ∂(((normZeroCountingMeasure (M (N + 1)) hdegN).map
      projReal4 : ProbabilityMeasure ℝ) : Measure ℝ)) =
      ((N + 1 : ℝ)⁻¹) * ((M (N + 1)).roots.map fun w ↦ g_ab (projReal4 w)).sum := by
    rw [ProbabilityMeasure.toMeasure_map,
      integral_map continuous_projReal4.aemeasurable hg_cont.aestronglyMeasurable,
      integral_normZeroCountingMeasure_eq hdegN (g := fun x ↦ g_ab (projReal4 x))
        (hg_cont.comp continuous_projReal4).measurable,
      hdeg N]
    push_cast; rfl
  have hint_w (w : ℂ) : IntervalIntegrable (fun x : ℝ ↦ Real.log |x - projReal4 w|) volume a b := by
    simp_rw [Real.log_abs]
    simpa only [sub_add_cancel] using (intervalIntegral.intervalIntegrable_log'
      (a := a - projReal4 w) (b := b - projReal4 w)).comp_sub_right (projReal4 w)
  have hint_s (s : Multiset ℂ) : IntervalIntegrable
      (fun x : ℝ ↦ (s.map fun w ↦ Real.log |x - projReal4 w|).sum) volume a b := by
    induction s using Multiset.induction_on with
    | empty => simp
    | cons w r ih => simp only [Multiset.map_cons, Multiset.sum_cons]; exact (hint_w w).add ih
  have hsum_swap : ((N + 1 : ℝ)⁻¹) * ((M (N + 1)).roots.map fun w ↦ g_ab (projReal4 w)).sum =
      (b - a)⁻¹ * ∫ x in a..b,
        ((N + 1 : ℝ)⁻¹) * ((M (N + 1)).roots.map fun w ↦ Real.log |x - projReal4 w|).sum := by
    dsimp only [g_ab]
    have hmultiset : ∀ s : Multiset ℂ,
        (s.map fun w ↦ (b - a)⁻¹ * ∫ x in a..b, Real.log |x - projReal4 w|).sum =
          (b - a)⁻¹ * ∫ x in a..b, (s.map fun w ↦ Real.log |x - projReal4 w|).sum := by
      intro s; induction s using Multiset.induction_on with
      | empty => simp
      | cons w r ih =>
        simp only [Multiset.map_cons, Multiset.sum_cons, ih,
          intervalIntegral.integral_add (hint_w w) (hint_s r)]
        ring
    rw [hmultiset, ← mul_assoc, mul_comm ((N + 1 : ℝ)⁻¹) ((b - a)⁻¹), mul_assoc,
      ← intervalIntegral.integral_const_mul]
  have hmap_int' : (b - a)⁻¹ * ∫ t : ℝ, (∫ x in a..b, Real.log |x - t|)
      ∂(((normZeroCountingMeasure (M (N + 1)) hdegN).map projReal4 :
        ProbabilityMeasure ℝ) : Measure ℝ) =
      ((N + 1 : ℝ)⁻¹) * ((M (N + 1)).roots.map fun w ↦ g_ab (projReal4 w)).sum := by
    rw [← integral_const_mul]; exact hmap_int
  dsimp only; rw [hmap_int', hsum_swap]
  refine mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_ae_restrict hab.le
    ((hint_s _).const_mul _) ((by fun_prop : Continuous fun x : ℝ ↦ _).intervalIntegrable _ _) ?_)
    (by positivity)
  have hfin_bad : ((↑((M (N + 1)).roots.map projReal4).toFinset) : Set ℝ).Countable :=
    Finset.countable_toSet _
  have hae_good : ∀ᵐ x : ℝ ∂volume.restrict (Set.Icc a b),
      x ∉ ((M (N + 1)).roots.map projReal4).toFinset := by
    refine ae_restrict_of_ae (ae_iff.mpr ?_)
    have hset : {x : ℝ | ¬x ∉ ((M (N + 1)).roots.map projReal4).toFinset} =
        ↑((M (N + 1)).roots.map projReal4).toFinset := by
      ext x; simp only [Set.mem_ofPred, not_not, Finset.mem_coe]
    rw [hset]; exact hfin_bad.measure_zero volume
  filter_upwards [hae_good, ae_restrict_mem measurableSet_Icc] with x hx_not hx_ioc
  have hx_Icc : x ∈ Set.Icc (-2 : ℝ) 2 :=
    ⟨by linarith [hx_ioc.1], by linarith [hx_ioc.2]⟩
  have hno_root : ∀ w ∈ (M (N + 1)).roots, (x : ℂ) ≠ w := fun w hw heq ↦ by
    apply hx_not; rw [Multiset.mem_toFinset, Multiset.mem_map]
    refine ⟨w, hw, ?_⟩
    have hre : w.re = x := by simpa using congrArg Complex.re heq.symm
    rw [projReal4_apply, hre, min_eq_right (by linarith [hx_Icc.2]),
      max_eq_right (by linarith [hx_Icc.1])]
  have hterm_le : ((M (N + 1)).roots.map fun w ↦ Real.log |x - projReal4 w|).sum ≤
      ((M (N + 1)).roots.map fun w ↦ Real.log ‖(x : ℂ) - w‖).sum := by
    suffices h : ∀ s : Multiset ℂ, (∀ w ∈ s, x ≠ projReal4 w) →
        (s.map fun w ↦ Real.log |x - projReal4 w|).sum ≤
          (s.map fun w ↦ Real.log ‖(x : ℂ) - w‖).sum from
      h _ fun w hw h_eq ↦ hx_not
        (Multiset.mem_toFinset.mpr (Multiset.mem_map.mpr ⟨w, hw, h_eq.symm⟩))
    intro s hs
    induction s using Multiset.induction_on with
    | empty => simp
    | cons w r ih =>
      simp only [Multiset.map_cons, Multiset.sum_cons]
      have hle_d : |x - projReal4 w| ≤ ‖(x : ℂ) - w‖ := by
        have hsq := sq_sub_projReal4_add_dist_sq_le hx_Icc w
        nlinarith [sq_abs (x - projReal4 w), abs_nonneg (x - projReal4 w),
          norm_nonneg ((x : ℂ) - w), sq_nonneg ‖w - (projReal4 w : ℂ)‖]
      have hw_lt : Real.log |x - projReal4 w| ≤ Real.log ‖(x : ℂ) - w‖ :=
        Real.log_le_log (abs_pos.mpr (sub_ne_zero.mpr (hs w (Multiset.mem_cons_self _ _)))) hle_d
      exact add_le_add hw_lt (ih fun u hu ↦ hs u (Multiset.mem_cons_of_mem hu))
  have hlog_eval := integral_log_norm_normZeroCountingMeasure (hMonic N) hdegN hno_root
  rw [integral_normZeroCountingMeasure_eq hdegN (by fun_prop), hdeg N] at hlog_eval
  push_cast at hlog_eval
  have hN1_pos : (0 : ℝ) < N + 1 := by positivity
  have hpt_x := (weightedSupNorm_bounds_of_natDegree_le hCpos hC
    (by omega : 1 ≤ N + 1) (hdeg N).le).2 x
  have heval_pos : 0 < ‖(M (N + 1)).eval (x : ℂ)‖ := by
    rw [(IsAlgClosed.splits (M (N + 1))).eval_eq_prod_roots_of_monic (hMonic N) (x : ℂ)]
    refine norm_pos_iff.mpr (Multiset.prod_ne_zero fun h0 ↦ ?_)
    rcases Multiset.mem_map.mp h0 with ⟨a, ha, ha0⟩
    exact sub_ne_zero.mpr (hno_root a ha) ha0
  have hsup_pos : 0 < weightedSupNorm (N + 1) (M (N + 1)) := lt_of_lt_of_le (by positivity) hpt_x
  have hlog_x : ((N + 1 : ℝ)⁻¹) * Real.log ‖(M (N + 1)).eval (x : ℂ)‖ ≤
      x ^ 2 / 4 + Real.log (weightedSupNorm (N + 1) (M (N + 1)) ^
        (((N + 1 : ℕ) : ℝ)⁻¹)) := by
    rw [Real.rpow_def_of_pos hsup_pos, Real.log_exp]
    have hlog1 := Real.log_le_log (by positivity) hpt_x
    rw [Real.log_mul heval_pos.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog1
    have hmul := mul_le_mul_of_nonneg_left hlog1 (inv_nonneg.mpr hN1_pos.le)
    push_cast at hmul ⊢; nlinarith [inv_mul_cancel₀ hN1_pos.ne']
  calc ((N + 1 : ℝ)⁻¹) * ((M (N + 1)).roots.map fun w ↦ Real.log |x - projReal4 w|).sum
      ≤ ((N + 1 : ℝ)⁻¹) * ((M (N + 1)).roots.map fun w ↦ Real.log ‖(x : ℂ) - w‖).sum :=
        mul_le_mul_of_nonneg_left hterm_le (by positivity)
    _ = ((N + 1 : ℝ)⁻¹) * Real.log ‖(M (N + 1)).eval (x : ℂ)‖ := hlog_eval
    _ ≤ x ^ 2 / 4 + Real.log (weightedSupNorm (N + 1) (M (N + 1)) ^
          (((N + 1 : ℕ) : ℝ)⁻¹)) := hlog_x

/-! ### Step 2: Pointwise potential lower bound on `[-2, 2]` and truncated potentials -/

private lemma tendsto_intervalAverage_of_continuousAt {a b : ℕ → ℝ} {x₀ : ℝ} {f : ℝ → ℝ}
    (hab : ∀ n, a n < b n)
    (ha : Tendsto a atTop (nhds x₀)) (hb : Tendsto b atTop (nhds x₀))
    (hf : ContinuousAt f x₀) (hf_int : ∀ n, IntervalIntegrable f volume (a n) (b n)) :
    Tendsto (fun n : ℕ ↦ (b n - a n)⁻¹ * ∫ x in a n..b n, f x) atTop (nhds (f x₀)) := by
  rw [Metric.continuousAt_iff] at hf
  rw [Metric.tendsto_nhds] at ha hb ⊢
  intro ε hε
  obtain ⟨δ, hδ, hδf⟩ := hf (ε / 2) (half_pos hε)
  filter_upwards [ha δ hδ, hb δ hδ] with n han hbn
  have hba : 0 < b n - a n := sub_pos.mpr (hab n)
  have hsub : (b n - a n)⁻¹ * (∫ x in a n..b n, f x) - f x₀ =
      (b n - a n)⁻¹ * ∫ x in a n..b n, (f x - f x₀) := by
    rw [intervalIntegral.integral_sub (hf_int n) intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul, mul_sub, ← mul_assoc,
      inv_mul_cancel₀ hba.ne', one_mul]
  rw [Real.dist_eq, hsub, abs_mul, abs_of_pos (inv_pos.mpr hba)]
  have hint_le : ‖∫ x in a n..b n, (f x - f x₀)‖ ≤ (ε / 2) * |b n - a n| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx ↦ ?_
    rw [Set.uIoc_of_le (hab n).le] at hx
    rw [Real.dist_eq, abs_lt] at han hbn
    have hdx : dist x x₀ < δ := by
      rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [hx.1, han.1], by linarith [hx.2, hbn.2]⟩
    exact (hδf hdx).le
  rw [Real.norm_eq_abs, abs_of_pos hba] at hint_le
  calc (b n - a n)⁻¹ * |∫ x in a n..b n, (f x - f x₀)|
      ≤ (b n - a n)⁻¹ * ((ε / 2) * (b n - a n)) :=
        mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr hba.le)
    _ = ε / 2 := by field_simp [hba.ne']
    _ < ε := half_lt_self hε

/-- Truncated (clamped) logarithmic potential `∫ -log(max(e^{-M}, ‖z - t‖)) dμ(t)`. -/
def clampedLogPotential (μ : Measure ℝ) (M : ℕ) (z : ℂ) : ℝ :=
  ∫ t : ℝ, -Real.log (max (Real.exp (-(M : ℝ))) ‖z - (t : ℂ)‖) ∂μ

/-- Definitional expansion of `clampedLogPotential`. -/
theorem clampedLogPotential_def (μ : Measure ℝ) (M : ℕ) (z : ℂ) :
    clampedLogPotential μ M z =
      ∫ t : ℝ, -Real.log (max (Real.exp (-(M : ℝ))) ‖z - (t : ℂ)‖) ∂μ :=
  clampedLogPotential.eq_1 μ M z

/-- Integrability of the clamped logarithmic kernel against any finite measure supported on
`[-R, R]`. -/
theorem integrable_neg_log_max_exp {μ : Measure ℝ} [IsFiniteMeasure μ]
    {R : ℝ} (hμ : μ (Set.Icc (-R) R)ᶜ = 0) (M : ℕ) (z : ℂ) :
    Integrable (fun t : ℝ ↦ -Real.log (max (Real.exp (-(M : ℝ))) ‖z - (t : ℂ)‖)) μ := by
  refine IntegrableOn.integrable_of_ae_notMem_eq_zero (s := Set.Icc (-R) R) ?_ ?_
  · refine ContinuousOn.integrableOn_compact isCompact_Icc ?_
    exact (Continuous.neg (Continuous.log (by fun_prop) fun _ ↦
      (lt_of_lt_of_le (Real.exp_pos _) (le_max_left _ _)).ne')).continuousOn
  · filter_upwards [ae_iff.mpr hμ] with t ht hnot; exact (hnot ht).elim

private lemma clampedLogPotential_mono {μ : Measure ℝ} [IsFiniteMeasure μ]
    {R : ℝ} (hμ : μ (Set.Icc (-R) R)ᶜ = 0) {M₁ M₂ : ℕ} (hM : M₁ ≤ M₂) (z : ℂ) :
    clampedLogPotential μ M₁ z ≤ clampedLogPotential μ M₂ z := by
  rw [clampedLogPotential_def, clampedLogPotential_def]
  refine integral_mono (integrable_neg_log_max_exp hμ M₁ z) (integrable_neg_log_max_exp hμ M₂ z)
    fun t ↦ neg_le_neg (Real.log_le_log ((Real.exp_pos _).trans_le (le_max_left _ _))
      (max_le_max_right _ (Real.exp_le_exp.mpr
        (by exact_mod_cast Int.neg_le_neg (Int.ofNat_le.mpr hM)))))

/-- Continuity of `clampedLogPotential μ M` on `ℂ` for compactly supported finite measures `μ`. -/
theorem continuous_clampedLogPotential {μ : Measure ℝ} [IsFiniteMeasure μ]
    {R : ℝ} (hR : 0 ≤ R) (hμ : μ (Set.Icc (-R) R)ᶜ = 0) (M : ℕ) :
    Continuous (clampedLogPotential μ M) := by
  rw [continuous_iff_continuousAt]; intro z₀
  let B : ℝ := (M : ℝ) + |Real.log (‖z₀‖ + 1 + R)|
  have hlog_eq : clampedLogPotential μ M =
      fun z : ℂ ↦ ∫ t : ℝ, -Real.log (max (Real.exp (-(M : ℝ))) ‖z - (t : ℂ)‖) ∂μ :=
    funext fun z ↦ clampedLogPotential_def μ M z
  rw [hlog_eq]
  refine continuousAt_of_dominated (bound := fun _ ↦ B)
    (Eventually.of_forall fun z ↦ (by fun_prop : Measurable fun t : ℝ ↦
      -Real.log (max (Real.exp (-(M : ℝ))) ‖z - (t : ℂ)‖)).aestronglyMeasurable)
    ?_ (integrable_const B) (Eventually.of_forall fun t ↦ ?_)
  · filter_upwards [closedBall_mem_nhds z₀ zero_lt_one] with z hz
    filter_upwards [ae_iff.mpr hμ] with t ht
    have hz1 : ‖z‖ ≤ ‖z₀‖ + 1 := by
      have hd : ‖z - z₀‖ ≤ 1 := by rwa [mem_closedBall, dist_eq_norm] at hz
      linarith [norm_sub_norm_le z z₀]
    have htR : ‖(t : ℂ)‖ ≤ R := by rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_le.mpr ht
    set v := max (Real.exp (-(M : ℝ))) ‖z - (t : ℂ)‖
    have hv_lo : Real.exp (-(M : ℝ)) ≤ v := le_max_left _ _
    have hv_hi : v ≤ ‖z₀‖ + 1 + R := max_le
      (by linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Nat.cast_nonneg M)), norm_nonneg z₀])
      (by linarith [norm_sub_le z (t : ℂ)])
    rw [Real.norm_eq_abs, abs_neg, abs_le]
    exact ⟨by linarith [Real.log_le_log (Real.exp_pos _) hv_lo, Real.log_exp (-(M : ℝ)),
        abs_nonneg (Real.log (‖z₀‖ + 1 + R))],
      by linarith [Real.log_le_log ((Real.exp_pos _).trans_le hv_lo) hv_hi,
        le_abs_self (Real.log (‖z₀‖ + 1 + R)), (Nat.cast_nonneg M : (0 : ℝ) ≤ M)]⟩
  · exact ((Continuous.neg (Continuous.log (by fun_prop) fun _ ↦
      (lt_of_lt_of_le (Real.exp_pos _) (le_max_left _ _)).ne')).continuousAt)

/-- Negated clamped logarithmic potential `-clampedLogPotential μ M` is subharmonic on `ℂ`. -/
theorem subharmonicOn_neg_clampedLogPotential {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {R : ℝ} (hR : 0 ≤ R) (hμ : μ (Set.Icc (-R) R)ᶜ = 0) (M : ℕ) :
    TauCeti.SubharmonicOn (fun z : ℂ ↦ -clampedLogPotential μ M z) Set.univ := by
  refine ⟨(continuous_clampedLogPotential hR hμ M).neg.continuousOn, fun z _ ↦ ?_⟩
  refine (eventually_of_mem (Ioo_mem_nhdsGT (Real.exp_pos (-(M : ℝ)))) fun r hr ↦ ?_).frequently
  let k : ℂ × ℝ → ℝ := fun p ↦ Real.log (max (Real.exp (-(M : ℝ))) ‖p.1 - (p.2 : ℂ)‖)
  have hk_cont : Continuous k := Continuous.log (by fun_prop) fun _ ↦
    (lt_of_lt_of_le (Real.exp_pos _) (le_max_left _ _)).ne'
  have hk_int_t (y : ℂ) : Integrable (fun t : ℝ ↦ k (y, t)) μ :=
    (integrable_neg_log_max_exp hμ M y).neg.congr (Eventually.of_forall fun _ ↦ neg_neg _)
  have hneg_eq (y : ℂ) : -clampedLogPotential μ M y = ∫ t : ℝ, k (y, t) ∂μ := by
    rw [clampedLogPotential_def]; simp only [k, ← integral_neg, neg_neg]
  simp_rw [hneg_eq, setAverage_eq, smul_eq_mul]
  have hprod_int : Integrable k ((volume.restrict (Metric.ball z r)).prod μ) := by
    have hfin1 : IsFiniteMeasure (volume.restrict (Metric.ball z r)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
    have hsupp_prod : ((volume.restrict (Metric.ball z r)).prod μ)
        ((Metric.closedBall z r ×ˢ Set.Icc (-R) R)ᶜ) = 0 := by
      refine measure_mono_null (t := (Metric.closedBall z r)ᶜ ×ˢ Set.univ ∪
          Set.univ ×ˢ (Set.Icc (-R) R)ᶜ) (fun p hp ↦ ?_) (measure_union_null ?_ ?_)
      · rcases not_and_or.mp hp with h1 | h2
        · exact Or.inl ⟨h1, Set.mem_univ _⟩
        · exact Or.inr ⟨Set.mem_univ _, h2⟩
      · rw [Measure.prod_prod, Measure.restrict_apply measurableSet_closedBall.compl]
        have hemp : (Metric.closedBall z r)ᶜ ∩ Metric.ball z r = ∅ :=
          Set.eq_empty_of_forall_notMem fun y hy ↦ hy.1 (ball_subset_closedBall hy.2)
        simp [hemp]
      · rw [Measure.prod_prod, hμ, mul_zero]
    refine IntegrableOn.integrable_of_ae_notMem_eq_zero
      (s := Metric.closedBall z r ×ˢ Set.Icc (-R) R)
      (hk_cont.continuousOn.integrableOn_compact
        ((isCompact_closedBall z r).prod isCompact_Icc)) ?_
    filter_upwards [ae_iff.mpr hsupp_prod] with p hp hnot; exact (hnot hp).elim
  have hswap : (∫ y in Metric.ball (z : ℂ) r, ∫ t : ℝ, k (y, t) ∂μ) =
      ∫ t : ℝ, (∫ y in Metric.ball (z : ℂ) r, k (y, t)) ∂μ := integral_integral_swap hprod_int
  rw [hswap, ← integral_const_mul]
  refine integral_mono ((hk_int_t z).congr (Eventually.of_forall fun _ ↦ rfl))
    (hprod_int.integral_prod_right.const_mul _) fun t ↦ ?_
  rw [← smul_eq_mul, ← setAverage_eq]
  rcases le_or_gt ‖z - (t : ℂ)‖ (Real.exp (-(M : ℝ))) with hle | hgt
  · have hkz : k (z, t) = -(M : ℝ) := by
      dsimp only [k]; rw [max_eq_left hle, Real.log_exp]
    rw [hkz]
    have hconst : -(M : ℝ) = ⨍ _y in Metric.ball z r, -(M : ℝ) := by
      rw [setAverage_const (measure_ball_pos volume z hr.1).ne' measure_ball_lt_top.ne]
    rw [hconst, setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul]
    refine mul_le_mul_of_nonneg_left (setIntegral_mono_on
      (integrableOn_const (hs := measure_ball_lt_top.ne))
      (((hk_cont.comp (Continuous.prodMk_left t)).continuousOn.integrableOn_compact
        (isCompact_closedBall z r)).mono_set ball_subset_closedBall)
      measurableSet_ball fun y _ ↦ ?_) (by positivity)
    dsimp only [k]
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) (le_max_left _ _)
  · have hkz : k (z, t) = Real.log ‖z - (t : ℂ)‖ := by
      dsimp only [k]; rw [max_eq_right hgt.le]
    have hnotMem : (t : ℂ) ∉ Metric.closedBall z r := by
      rw [mem_closedBall, dist_eq_norm, norm_sub_rev]; linarith [hr.2]
    have hharm : HarmonicOnNhd (fun y : ℂ ↦ Real.log ‖y - (t : ℂ)‖) (Metric.closedBall z r) :=
      (TauCeti.harmonicOnNhd_log_norm_sub_of_finrank_eq_two
        Complex.finrank_real_complex (t : ℂ)).mono fun y hy hyt ↦ hnotMem (hyt ▸ hy)
    rw [hkz, ← hharm.setAverage_ball_eq (μ := volume) hr.1, setAverage_eq, setAverage_eq,
      smul_eq_mul, smul_eq_mul]
    refine mul_le_mul_of_nonneg_left (setIntegral_mono_on
      ((hharm.contDiffOn.continuousOn.integrableOn_compact
        (isCompact_closedBall z r)).mono_set ball_subset_closedBall)
      (((hk_cont.comp (Continuous.prodMk_left t)).continuousOn.integrableOn_compact
        (isCompact_closedBall z r)).mono_set ball_subset_closedBall)
      measurableSet_ball fun y hy ↦ ?_) (by positivity)
    have hne : y ≠ (t : ℂ) := fun hyt ↦ hnotMem (hyt ▸ ball_subset_closedBall hy)
    exact Real.log_le_log (norm_pos_iff.mpr (sub_ne_zero.mpr hne)) (le_max_right _ _)

/-- Monotone-supremum pointwise potential lower bound on `[-2, 2]` derived from interval-averaged
potential inequalities. -/
theorem le_iSup_clampedLogPotential_on_Icc {ν : ProbabilityMeasure ℝ}
    (hν_supp : (ν : Measure ℝ) (Set.Icc (-4 : ℝ) 4)ᶜ = 0)
    (hbound : ∀ (a b : ℝ), -2 ≤ a → a < b → b ≤ 2 →
      (b - a)⁻¹ * ∫ t : ℝ, (∫ x in a..b, Real.log |x - t|) ∂(ν : Measure ℝ) ≤
        (b - a)⁻¹ * ∫ x in a..b, (x ^ 2 / 4 - 1 / 2))
    {x₀ : ℝ} (hx₀ : x₀ ∈ Set.Icc (-2 : ℝ) 2) :
    ENNReal.ofReal (Real.log 6 + 1 / 2 - x₀ ^ 2 / 4) ≤
      ⨆ M : ℕ, ENNReal.ofReal (Real.log 6 + clampedLogPotential (ν : Measure ℝ) M (x₀ : ℂ)) := by
  let kM : ℕ → ℝ → ℝ := fun M t ↦
    Real.log 6 - Real.log (max (Real.exp (-(M : ℝ))) ‖(x₀ : ℂ) - (t : ℂ)‖)
  have hkM_meas (M : ℕ) : Measurable (fun t : ℝ ↦ ENNReal.ofReal (kM M t)) := by
    dsimp only [kM]; fun_prop
  have hkM_mono : Monotone (fun M : ℕ ↦ fun t : ℝ ↦ ENNReal.ofReal (kM M t)) :=
    fun M₁ M₂ hM t ↦ ENNReal.ofReal_le_ofReal (sub_le_sub_left
      (Real.log_le_log ((Real.exp_pos _).trans_le (le_max_left _ _))
        (max_le_max_right _ (Real.exp_le_exp.mpr
          (by exact_mod_cast Int.neg_le_neg (Int.ofNat_le.mpr hM))))) _)
  have hkM_nn (M : ℕ) : 0 ≤ᵐ[(ν : Measure ℝ)] kM M := by
    filter_upwards [ae_iff.mpr hν_supp] with t ht
    have hhi : max (Real.exp (-(M : ℝ))) ‖(x₀ : ℂ) - (t : ℂ)‖ ≤ 6 := max_le
      (by linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Nat.cast_nonneg M))])
      (by rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
          linarith [abs_sub x₀ t, abs_le.mpr hx₀, abs_le.mpr ht])
    have hlog := Real.log_le_log ((Real.exp_pos _).trans_le (le_max_left _ _)) hhi
    change 0 ≤ Real.log 6 - Real.log (max (Real.exp (-(M : ℝ))) ‖(x₀ : ℂ) - (t : ℂ)‖)
    linarith only [hlog]
  have hkM_int_eq (M : ℕ) :
      ENNReal.ofReal (Real.log 6 + clampedLogPotential (ν : Measure ℝ) M (x₀ : ℂ)) =
        ∫⁻ t : ℝ, ENNReal.ofReal (kM M t) ∂(ν : Measure ℝ) := by
    have hint : Integrable (kM M) (ν : Measure ℝ) :=
      ((integrable_const (Real.log 6)).add
        (integrable_neg_log_max_exp hν_supp M (x₀ : ℂ))).congr
        (Eventually.of_forall fun t ↦ by dsimp only [kM, Pi.add_apply]; ring)
    have heq : Real.log 6 + clampedLogPotential (ν : Measure ℝ) M (x₀ : ℂ) =
        ∫ t : ℝ, kM M t ∂(ν : Measure ℝ) := by
      have hc : Real.log 6 = ∫ _t : ℝ, Real.log 6 ∂(ν : Measure ℝ) := by simp
      rw [clampedLogPotential_def]; conv_lhs => rw [hc]
      rw [← integral_add (integrable_const _) (integrable_neg_log_max_exp hν_supp M (x₀ : ℂ))]
      exact integral_congr_ae (Eventually.of_forall fun t ↦ by dsimp only [kM, Pi.add_apply]; ring)
    rw [heq, ofReal_integral_eq_lintegral_ofReal hint (hkM_nn M)]
  simp_rw [hkM_int_eq]
  rw [← lintegral_iSup hkM_meas hkM_mono]
  let Φ : ℝ → ℝ≥0∞ := fun t ↦ ⨆ M : ℕ, ENNReal.ofReal (kM M t)
  change ENNReal.ofReal (Real.log 6 + 1 / 2 - x₀ ^ 2 / 4) ≤ ∫⁻ t : ℝ, Φ t ∂(ν : Measure ℝ)
  by_cases htop : (∫⁻ t : ℝ, Φ t ∂(ν : Measure ℝ)) = ⊤
  · rw [htop]; exact le_top
  · have hfin : (∫⁻ t : ℝ, Φ t ∂(ν : Measure ℝ)) < ⊤ := lt_top_iff_ne_top.mpr htop
    have hae_fin : ∀ᵐ t : ℝ ∂(ν : Measure ℝ), Φ t < ⊤ :=
      ae_lt_top (Measurable.iSup hkM_meas) htop
    have hae_ne : ∀ᵐ t : ℝ ∂(ν : Measure ℝ), x₀ - t ≠ 0 := by
      filter_upwards [hae_fin] with t ht h0
      have hxt : t = x₀ := (sub_eq_zero.mp h0).symm
      let M₁ : ℕ := Nat.ceil (Φ t).toReal + 1
      have hle_M : ENNReal.ofReal (kM M₁ t) ≤ Φ t := le_iSup (fun M ↦ ENNReal.ofReal (kM M t)) M₁
      have hkM_val : kM M₁ t = Real.log 6 + (M₁ : ℝ) := by
        dsimp only [kM]
        rw [hxt, sub_self, norm_zero, max_eq_left (Real.exp_pos _).le, Real.log_exp]; ring
      rw [hkM_val] at hle_M
      have hlt_M : (Φ t).toReal < Real.log 6 + (M₁ : ℝ) := by
        have h1 : (Φ t).toReal < (M₁ : ℝ) := by
          dsimp only [M₁]; push_cast; linarith [Nat.le_ceil (Φ t).toReal]
        have hlog6 : 0 < Real.log 6 := Real.log_pos (by norm_num)
        linarith only [h1, hlog6]
      have hpos_M : 0 < Real.log 6 + (M₁ : ℝ) := lt_of_le_of_lt ENNReal.toReal_nonneg hlt_M
      exact not_lt_of_ge hle_M (by
        rw [← ENNReal.ofReal_toReal ht.ne]
        exact (ENNReal.ofReal_lt_ofReal_iff hpos_M).mpr hlt_M)
    let φ : ℝ → ℝ := fun t ↦ Real.log 6 - Real.log |x₀ - t|
    have hΦ_ae : Φ =ᵐ[(ν : Measure ℝ)] fun t : ℝ ↦ ENNReal.ofReal (φ t) := by
      filter_upwards [hae_ne] with t hne
      have hpos : 0 < |x₀ - t| := abs_pos.mpr hne
      have hnorm : ‖(x₀ : ℂ) - (t : ℂ)‖ = |x₀ - t| := by
        rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      refine le_antisymm (iSup_le fun M ↦ ENNReal.ofReal_le_ofReal ?_) ?_
      · dsimp only [kM, φ]; rw [hnorm]
        exact sub_le_sub_left (Real.log_le_log hpos (le_max_right _ _)) _
      · let M₀ : ℕ := Nat.ceil (-Real.log |x₀ - t|)
        refine le_trans ?_ (le_iSup (fun M ↦ ENNReal.ofReal (kM M t)) M₀)
        have hmax : max (Real.exp (-(M₀ : ℝ))) |x₀ - t| = |x₀ - t| := max_eq_right (by
          rw [← Real.exp_log hpos]
          exact Real.exp_le_exp.mpr (by linarith [Nat.le_ceil (-Real.log |x₀ - t|)]))
        dsimp only [kM, φ]; rw [hnorm, hmax]
    have hφ_nn : 0 ≤ᵐ[(ν : Measure ℝ)] φ := by
      filter_upwards [ae_iff.mpr hν_supp, hae_ne] with t ht hne
      have hlog := Real.log_le_log (abs_pos.mpr hne)
        (by linarith [abs_sub x₀ t, abs_le.mpr hx₀, abs_le.mpr ht] : |x₀ - t| ≤ 6)
      change 0 ≤ Real.log 6 - Real.log |x₀ - t|
      linarith only [hlog]
    have hφ_int : Integrable φ (ν : Measure ℝ) := by
      refine ⟨(by dsimp only [φ]; fun_prop : Measurable φ).aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_eNorm]
      have hen : (fun t : ℝ ↦ ‖φ t‖ₑ) =ᵐ[(ν : Measure ℝ)] Φ := by
        filter_upwards [hφ_nn, hΦ_ae] with t hnn hΦt
        rw [Real.eNorm_of_nonneg hnn, hΦt]
      rwa [lintegral_congr_ae hen]
    rw [lintegral_congr_ae hΦ_ae, ← ofReal_integral_eq_lintegral_ofReal hφ_int hφ_nn]
    refine ENNReal.ofReal_le_ofReal ?_
    let a : ℕ → ℝ := fun n ↦ max (-2 : ℝ) (x₀ - ((n + 6 : ℕ) : ℝ)⁻¹)
    let b : ℕ → ℝ := fun n ↦ min (2 : ℝ) (x₀ + ((n + 6 : ℕ) : ℝ)⁻¹)
    have ha_le (n : ℕ) : a n ≤ x₀ := max_le hx₀.1
      (by linarith [inv_nonneg.mpr (Nat.cast_nonneg (n + 6) : (0 : ℝ) ≤ (n + 6 : ℕ))])
    have hb_le (n : ℕ) : x₀ ≤ b n := le_min hx₀.2
      (by linarith [inv_nonneg.mpr (Nat.cast_nonneg (n + 6) : (0 : ℝ) ≤ (n + 6 : ℕ))])
    have hab (n : ℕ) : a n < b n := by
      have hinv : (0 : ℝ) < ((n + 6 : ℕ) : ℝ)⁻¹ := by positivity
      dsimp only [a, b]
      exact max_lt_iff.mpr ⟨lt_min_iff.mpr ⟨by norm_num, by linarith [hx₀.1]⟩,
        lt_min_iff.mpr ⟨by linarith [hx₀.2], by linarith⟩⟩
    have hr3_le (n : ℕ) : 3 * (b n - a n) ≤ 1 := by
      have h6 : (6 : ℝ) ≤ (n + 6 : ℕ) := by exact_mod_cast (by omega : 6 ≤ n + 6)
      have hinv6 : ((n + 6 : ℕ) : ℝ)⁻¹ ≤ 1 / 6 := by
        simpa [one_div] using inv_anti₀ (by norm_num : (0 : ℝ) < 6) h6
      have han : x₀ - ((n + 6 : ℕ) : ℝ)⁻¹ ≤ a n := le_max_right _ _
      have hbn : b n ≤ x₀ + ((n + 6 : ℕ) : ℝ)⁻¹ := min_le_right _ _
      linarith only [han, hbn, hinv6]
    have hinv_lim : Tendsto (fun n : ℕ ↦ ((n + 6 : ℕ) : ℝ)⁻¹) atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 6))
    have ha_lim : Tendsto a atTop (nhds x₀) := by
      dsimp only [a]
      simpa [max_eq_right hx₀.1] using
        (tendsto_const_nhds (x := (-2 : ℝ))).max ((tendsto_const_nhds (x := x₀)).sub hinv_lim)
    have hb_lim : Tendsto b atTop (nhds x₀) := by
      dsimp only [b]
      simpa [min_eq_right hx₀.2] using
        (tendsto_const_nhds (x := (2 : ℝ))).min ((tendsto_const_nhds (x := x₀)).add hinv_lim)
    let g : ℕ → ℝ → ℝ := fun n t ↦
      Real.log 6 - (b n - a n)⁻¹ * ∫ x in a n..b n, Real.log |x - t|
    have hg_cont (n : ℕ) : Continuous (g n) :=
      continuous_const.sub ((continuous_intervalIntegral_log_abs_sub (a n) (b n)).const_mul _)
    have hg_nonneg (n : ℕ) {t : ℝ} (ht : t ∈ Set.Icc (-4 : ℝ) 4) : 0 ≤ g n t := by
      have hba : 0 < b n - a n := sub_pos.mpr (hab n)
      have hle6 : (∫ x in a n..b n, Real.log |x - t|) ≤ (b n - a n) * Real.log 6 := by
        have hconst : (∫ _x in a n..b n, Real.log 6) = (b n - a n) * Real.log 6 := by
          rw [intervalIntegral.integral_const, smul_eq_mul]
        rw [← hconst]
        refine intervalIntegral.integral_mono_on (hab n).le ?_ intervalIntegrable_const
          fun x hx ↦ ?_
        · simp_rw [Real.log_abs]
          simpa only [sub_add_cancel] using (intervalIntegral.intervalIntegrable_log'
            (a := a n - t) (b := b n - t)).comp_sub_right t
        · have hx2 : x ∈ Set.Icc (-2 : ℝ) 2 :=
            ⟨(le_max_left _ _).trans hx.1, hx.2.trans (min_le_left _ _)⟩
          by_cases hxt : x - t = 0
          · rw [hxt, abs_zero, Real.log_zero]; positivity
          · exact Real.log_le_log (abs_pos.mpr hxt)
              (by linarith [abs_sub x t, abs_le.mpr hx2, abs_le.mpr ht])
      dsimp only [g]
      have hdiv : (b n - a n)⁻¹ * ∫ x in a n..b n, Real.log |x - t| ≤ Real.log 6 := by
        rw [inv_mul_le_iff₀ hba]; linarith only [hle6]
      linarith only [hdiv]
    have hg_lim : Tendsto (fun n : ℕ ↦ ∫ t : ℝ, g n t ∂(ν : Measure ℝ))
        atTop (nhds (∫ t : ℝ, φ t ∂(ν : Measure ℝ))) := by
      refine tendsto_integral_of_dominated_convergence
        (bound := fun t : ℝ ↦ (6 + Real.log 6) + 6 * φ t)
        (fun n ↦ (hg_cont n).measurable.aestronglyMeasurable)
        ((integrable_const _).add (hφ_int.const_mul 6)) ?_ ?_
      · intro n
        filter_upwards [ae_iff.mpr hν_supp, hae_ne, hφ_nn] with t ht hne hφt
        rw [Real.norm_of_nonneg (hg_nonneg n ht)]
        set r : ℝ := b n - a n with hr_def
        have hr0 : 0 < r := sub_pos.mpr (hab n)
        have hr3 : 3 * r ≤ 1 := hr3_le n
        have hpos_xt : 0 < |x₀ - t| := abs_pos.mpr hne
        have hint_log (c d : ℝ) :
            IntervalIntegrable (fun x : ℝ ↦ Real.log |x - t|) volume c d := by
          simp_rw [Real.log_abs]
          simpa only [sub_add_cancel] using (intervalIntegral.intervalIntegrable_log'
            (a := c - t) (b := d - t)).comp_sub_right t
        by_cases h2r : 2 * r ≤ |x₀ - t|
        · have hge_int : r * (Real.log |x₀ - t| - Real.log 2) ≤
              ∫ x in a n..b n, Real.log |x - t| := by
            have hconst : r * (Real.log |x₀ - t| - Real.log 2) =
                ∫ _x in a n..b n, (Real.log |x₀ - t| - Real.log 2) := by
              rw [intervalIntegral.integral_const, smul_eq_mul]
            rw [hconst]
            refine intervalIntegral.integral_mono_on (hab n).le intervalIntegrable_const
              (hint_log (a n) (b n)) fun x hx ↦ ?_
            have hxx0 : |x - x₀| ≤ r := abs_le.mpr
              ⟨by linarith [hx.1, hb_le n], by linarith [hx.2, ha_le n]⟩
            have htri := abs_sub_le x₀ x t
            rw [abs_sub_comm x₀ x] at htri
            have hhalf : |x₀ - t| / 2 ≤ |x - t| := by linarith only [h2r, hxx0, htri]
            have hlog_d := Real.log_le_log (half_pos hpos_xt) hhalf
            rwa [Real.log_div hpos_xt.ne' two_ne_zero] at hlog_d
          have hdiv : Real.log |x₀ - t| - Real.log 2 ≤
              r⁻¹ * ∫ x in a n..b n, Real.log |x - t| := by
            rw [le_inv_mul_iff₀ hr0]; linarith only [hge_int]
          have hlog2_le : Real.log 2 ≤ 6 := by
            rw [Real.log_le_iff_le_exp two_pos]
            have h1 := Real.add_one_le_exp (6 : ℝ); linarith only [h1]
          have hlog6_pos : 0 < Real.log 6 := Real.log_pos (by norm_num)
          change Real.log 6 - r⁻¹ * ∫ x in a n..b n, Real.log |x - t| ≤
            (6 + Real.log 6) + 6 * (Real.log 6 - Real.log |x₀ - t|)
          have hφ_def : 0 ≤ Real.log 6 - Real.log |x₀ - t| := hφt
          linarith only [hdiv, hlog2_le, hlog6_pos, hφ_def]
        · push Not at h2r
          have hxt_b := abs_lt.mp h2r
          have ha_gt : t - 3 * r < a n := by
            have hbn := hb_le n; linarith only [hr_def, hbn, hxt_b.1]
          have hb_lt : b n < t + 3 * r := by
            have han := ha_le n; linarith only [hr_def, han, hxt_b.2]
          have hsub_Ioc : Set.Ioc (a n) (b n) ⊆ Set.Ioc (t - 3 * r) (t + 3 * r) :=
            Set.Ioc_subset_Ioc ha_gt.le hb_lt.le
          have hint_big : IntegrableOn (fun x : ℝ ↦ -Real.log |x - t|)
              (Set.Ioc (t - 3 * r) (t + 3 * r)) volume :=
            (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith only [hr0])).mp
              (hint_log (t - 3 * r) (t + 3 * r)).neg
          have hnn_big : 0 ≤ᵐ[volume.restrict (Set.Ioc (t - 3 * r) (t + 3 * r))]
              fun x : ℝ ↦ -Real.log |x - t| := by
            filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
            have hx1 : |x - t| ≤ 1 := abs_le.mpr
              ⟨by linarith only [hx.1, hr3], by linarith only [hx.2, hr3]⟩
            exact neg_nonneg.mpr (Real.log_nonpos (abs_nonneg _) hx1)
          have hle_neg : (∫ x in a n..b n, -Real.log |x - t|) ≤
              ∫ x in (t - 3 * r)..(t + 3 * r), -Real.log |x - t| := by
            rw [intervalIntegral.integral_of_le (hab n).le,
              intervalIntegral.integral_of_le (by linarith only [hr0])]
            exact setIntegral_mono_set hint_big hnn_big hsub_Ioc.eventuallySubset
          have heval_big : (∫ x in (t - 3 * r)..(t + 3 * r), -Real.log |x - t|) =
              6 * r * (1 - Real.log (3 * r)) := by
            rw [intervalIntegral.integral_neg, intervalIntegral_log_abs_sub,
              show t + 3 * r - t = 3 * r by ring, show t - 3 * r - t = -(3 * r) by ring,
              abs_neg, abs_of_pos (by positivity : 0 < 3 * r)]
            ring
          rw [heval_big, intervalIntegral.integral_neg] at hle_neg
          have hdiv_neg : -(r⁻¹ * ∫ x in a n..b n, Real.log |x - t|) ≤
              6 * (1 - Real.log (3 * r)) := by
            have h1 := mul_le_mul_of_nonneg_left hle_neg (inv_nonneg.mpr hr0.le)
            rwa [mul_neg, show r⁻¹ * (6 * r * (1 - Real.log (3 * r))) =
              6 * (1 - Real.log (3 * r)) by field_simp [hr0.ne']] at h1
          have hlog_3r : Real.log |x₀ - t| ≤ Real.log (3 * r) :=
            Real.log_le_log hpos_xt (by linarith only [h2r, hr0])
          have hlog6_pos : 0 < Real.log 6 := Real.log_pos (by norm_num)
          change Real.log 6 - r⁻¹ * ∫ x in a n..b n, Real.log |x - t| ≤
            (6 + Real.log 6) + 6 * (Real.log 6 - Real.log |x₀ - t|)
          linarith only [hdiv_neg, hlog_3r, hlog6_pos]
      · filter_upwards [hae_ne] with t hne
        have hcont_t : ContinuousAt (fun x : ℝ ↦ Real.log |x - t|) x₀ :=
          ((continuous_id.sub continuous_const).abs.continuousAt).log (abs_ne_zero.mpr hne)
        have hint_t (n : ℕ) :
            IntervalIntegrable (fun x : ℝ ↦ Real.log |x - t|) volume (a n) (b n) := by
          simp_rw [Real.log_abs]
          simpa only [sub_add_cancel] using (intervalIntegral.intervalIntegrable_log'
            (a := a n - t) (b := b n - t)).comp_sub_right t
        exact tendsto_const_nhds.sub
          (tendsto_intervalAverage_of_continuousAt hab ha_lim hb_lim hcont_t hint_t)
    have hlow_lim : Tendsto (fun n : ℕ ↦
        Real.log 6 - (b n - a n)⁻¹ * ∫ x in a n..b n, (x ^ 2 / 4 - 1 / 2))
        atTop (nhds (Real.log 6 + 1 / 2 - x₀ ^ 2 / 4)) := by
      have h1 := tendsto_const_nhds (x := Real.log 6) |>.sub
        (tendsto_intervalAverage_of_continuousAt hab ha_lim hb_lim
          (by fun_prop : Continuous fun x : ℝ ↦ x ^ 2 / 4 - 1 / 2).continuousAt
          fun n ↦ (by fun_prop : Continuous fun x : ℝ ↦ x ^ 2 / 4 - 1 / 2).intervalIntegrable _ _)
      rwa [show Real.log 6 - (x₀ ^ 2 / 4 - 1 / 2) = Real.log 6 + 1 / 2 - x₀ ^ 2 / 4 by ring] at h1
    refine le_of_tendsto_of_tendsto hlow_lim hg_lim (Eventually.of_forall fun n ↦ ?_)
    have hint_g : (∫ t : ℝ, g n t ∂(ν : Measure ℝ)) =
        Real.log 6 - (b n - a n)⁻¹ *
          ∫ t : ℝ, (∫ x in a n..b n, Real.log |x - t|) ∂(ν : Measure ℝ) := by
      dsimp only [g]
      rw [integral_sub (integrable_const _)
        (((continuous_intervalIntegral_log_abs_sub (a n) (b n)).const_mul
            (b n - a n)⁻¹).continuousOn.integrableOn_compact
          isCompact_Icc |>.integrable_of_ae_notMem_eq_zero (by
            filter_upwards [ae_iff.mpr hν_supp] with t ht hnot; exact (hnot ht).elim)),
        integral_const, integral_const_mul]
      simp
    dsimp only; rw [hint_g]
    exact sub_le_sub_left (hbound (a n) (b n) (le_max_left (-2) _) (hab n) (min_le_left 2 _)) _

/-- Uniform Dini-type approximation: for any `ε > 0`, there exists `M : ℕ` such that
`1/2 - x^2 / 4 - clampedLogPotential ν M x ≤ ε` uniformly for all `x ∈ [-2, 2]`. -/
theorem exists_clampedLogPotential_ge_on_Icc {ν : ProbabilityMeasure ℝ}
    (hν_supp : (ν : Measure ℝ) (Set.Icc (-4 : ℝ) 4)ᶜ = 0)
    (hbound : ∀ (a b : ℝ), -2 ≤ a → a < b → b ≤ 2 →
      (b - a)⁻¹ * ∫ t : ℝ, (∫ x in a..b, Real.log |x - t|) ∂(ν : Measure ℝ) ≤
        (b - a)⁻¹ * ∫ x in a..b, (x ^ 2 / 4 - 1 / 2))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℕ, ∀ x ∈ Set.Icc (-2 : ℝ) 2,
      1 / 2 - x ^ 2 / 4 - clampedLogPotential (ν : Measure ℝ) M (x : ℂ) ≤ ε := by
  have hpt : ∀ x₀ ∈ Set.Icc (-2 : ℝ) 2,
      ∃ M₀ : ℕ, 1 / 2 - x₀ ^ 2 / 4 - clampedLogPotential (ν : Measure ℝ) M₀ (x₀ : ℂ) < ε := by
    intro x₀ hx₀
    let ε' : ℝ := min ε (1 / 4)
    have hε'_pos : 0 < ε' := lt_min hε (by norm_num)
    have hε'_le : ε' ≤ ε := min_le_left _ _
    have hε'_q : ε' ≤ 1 / 4 := min_le_right _ _
    have h1_log6 : 1 ≤ Real.log 6 := by
      rw [Real.le_log_iff_exp_le (by norm_num)]
      have hm : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
        linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
      have hsq : (1 / 4 : ℝ) ≤ (Real.exp 1)⁻¹ := by
        calc (1 / 4 : ℝ) = (1 / 2 : ℝ) * (1 / 2 : ℝ) := by norm_num
          _ ≤ Real.exp (-(1 / 2 : ℝ)) * Real.exp (-(1 / 2 : ℝ)) :=
              mul_le_mul hm hm (by norm_num) (by positivity)
          _ = (Real.exp 1)⁻¹ := by
              rw [← Real.exp_add, show -(1 / 2 : ℝ) + -(1 / 2 : ℝ) = -1 by ring, Real.exp_neg]
      have hmul := mul_le_mul_of_nonneg_right hsq (Real.exp_pos 1).le
      rw [inv_mul_cancel₀ (Real.exp_pos 1).ne'] at hmul
      linarith only [hmul]
    have hx2 : x₀ ^ 2 ≤ 4 := by nlinarith [hx₀.1, hx₀.2]
    have hA_pos : 0 < Real.log 6 + 1 / 2 - x₀ ^ 2 / 4 - ε' := by
      linarith only [h1_log6, hx2, hε'_q]
    have hlt_sup : ENNReal.ofReal (Real.log 6 + 1 / 2 - x₀ ^ 2 / 4 - ε') <
        ⨆ M : ℕ, ENNReal.ofReal (Real.log 6 + clampedLogPotential (ν : Measure ℝ) M (x₀ : ℂ)) :=
      lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff (by linarith only [hA_pos, hε'_pos])).mpr
        (by linarith only [hε'_pos])) (le_iSup_clampedLogPotential_on_Icc hν_supp hbound hx₀)
    obtain ⟨M₀, hM₀⟩ := lt_iSup_iff.mp hlt_sup
    have hB_pos : 0 < Real.log 6 + clampedLogPotential (ν : Measure ℝ) M₀ (x₀ : ℂ) :=
      ENNReal.ofReal_pos.mp (lt_trans (ENNReal.ofReal_pos.mpr hA_pos) hM₀)
    have hlt_R := (ENNReal.ofReal_lt_ofReal_iff hB_pos).mp hM₀
    exact ⟨M₀, by linarith only [hlt_R, hε'_le]⟩
  choose M₀ hM₀ using fun x : Set.Icc (-2 : ℝ) 2 ↦ hpt x.1 x.2
  have hcov : Set.Icc (-2 : ℝ) 2 ⊆ ⋃ x : Set.Icc (-2 : ℝ) 2,
      {y : ℝ | 1 / 2 - y ^ 2 / 4 - clampedLogPotential (ν : Measure ℝ) (M₀ x) (y : ℂ) < ε} :=
    fun y hy ↦ Set.mem_iUnion.mpr ⟨⟨y, hy⟩, hM₀ ⟨y, hy⟩⟩
  obtain ⟨S, hScov⟩ := isCompact_Icc.elim_finite_subcover _
    (fun x : Set.Icc (-2 : ℝ) 2 ↦ isOpen_lt
      ((by fun_prop : Continuous fun y : ℝ ↦ 1 / 2 - y ^ 2 / 4).sub
        ((continuous_clampedLogPotential (by norm_num : (0 : ℝ) ≤ 4) hν_supp (M₀ x)).comp
          Complex.continuous_ofReal))
      continuous_const) hcov
  refine ⟨S.sup M₀, fun y hy ↦ ?_⟩
  rcases Set.mem_iUnion₂.mp (hScov hy) with ⟨x, hxS, hyx⟩
  have hle_M : clampedLogPotential (ν : Measure ℝ) (M₀ x) (y : ℂ) ≤
      clampedLogPotential (ν : Measure ℝ) (S.sup M₀) (y : ℂ) :=
    clampedLogPotential_mono hν_supp (Finset.le_sup hxS) (y : ℂ)
  have hlt_x : 1 / 2 - y ^ 2 / 4 - clampedLogPotential (ν : Measure ℝ) (M₀ x) (y : ℂ) < ε := hyx
  linarith

/-! ### Step 3: Continuity of `U^{μ_sc}` on `ℂ` -/

private lemma abs_log_sub_log_le {x y δ : ℝ} (hδ : 0 < δ) (hx : δ ≤ x) (hy : δ ≤ y) :
    |Real.log x - Real.log y| ≤ |x - y| / δ := by
  have hle {u v : ℝ} (hu : δ ≤ u) (huv : u ≤ v) : Real.log v - Real.log u ≤ (v - u) / δ := by
    have hup : 0 < u := hδ.trans_le hu
    have hvp : 0 < v := hup.trans_le huv
    calc Real.log v - Real.log u = Real.log (v / u) := (Real.log_div hvp.ne' hup.ne').symm
      _ ≤ v / u - 1 := Real.log_le_sub_one_of_pos (div_pos hvp hup)
      _ = (v - u) / u := by field_simp [hup.ne']
      _ ≤ (v - u) / δ := div_le_div_of_nonneg_left (sub_nonneg.mpr huv) hδ hu
  rcases le_total x y with hxy | hyx
  · rw [abs_of_nonpos (sub_nonpos.mpr (Real.log_le_log (hδ.trans_le hx) hxy)), neg_sub,
      abs_of_nonpos (sub_nonpos.mpr hxy), neg_sub]; exact hle hx hxy
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log (hδ.trans_le hy) hyx)),
      abs_of_nonneg (sub_nonneg.mpr hyx)]; exact hle hy hyx

private lemma integral_neg_log_abs_sub_Icc {c r M : ℝ} (hr0 : 0 < r) (hr2 : r ≤ 2) (hM : 0 ≤ M) :
    (∫ x in (-1 : ℝ)..1,
      Set.indicator (Set.Icc (c - r) (c + r))
        (fun x : ℝ ↦ -Real.log |c - x| + M + Real.log 2) x) ≤
      2 * (r * (1 - Real.log r) + r * (M + Real.log 2)) := by
  let C : ℝ := M + Real.log 2
  let g : ℝ → ℝ := fun x ↦ -Real.log |c - x| + C
  have hg_int : IntervalIntegrable g volume (c - r) (c + r) := by
    have h1 : IntervalIntegrable (fun x : ℝ ↦ Real.log |x - c|) volume (c - r) (c + r) := by
      simp_rw [Real.log_abs]
      simpa only [sub_add_cancel] using (intervalIntegral.intervalIntegrable_log' (a := c - r - c)
        (b := c + r - c)).comp_sub_right c
    exact (h1.congr fun x _ ↦ by rw [abs_sub_comm]).neg.add intervalIntegrable_const
  have hnonneg : ∀ x : ℝ, 0 ≤ Set.indicator (Set.Icc (c - r) (c + r)) g x := by
    intro x
    by_cases hx : x ∈ Set.Icc (c - r) (c + r)
    · rw [Set.indicator_of_mem hx]
      by_cases hcx : c - x = 0
      · simp [g, C, hcx]; linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)]
      · have hle2 : |c - x| ≤ 2 := abs_le.mpr ⟨by linarith [hx.2], by linarith [hx.1]⟩
        have hlog2 : Real.log |c - x| ≤ Real.log 2 := Real.log_le_log (abs_pos.mpr hcx) hle2
        dsimp only [g, C]; linarith
    · rw [Set.indicator_of_notMem hx]
  have hint_Icc : IntegrableOn g (Set.Icc (c - r) (c + r)) volume :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mp hg_int).congr_set_ae
      Ioc_ae_eq_Icc.symm
  have h1 : (∫ x in (-1 : ℝ)..1, Set.indicator (Set.Icc (c - r) (c + r)) g x) ≤
      ∫ x in (c - r)..(c + r), g x := by
    rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
      intervalIntegral.integral_of_le (by linarith : c - r ≤ c + r),
      ← integral_Icc_eq_integral_Ioc (x := c - r) (y := c + r),
      ← integral_indicator measurableSet_Icc]
    exact setIntegral_le_integral (s := Set.Ioc (-1 : ℝ) 1)
      (hint_Icc.integrable_indicator measurableSet_Icc) (Eventually.of_forall hnonneg)
  have h2 : (∫ x in (c - r)..(c + r), g x) = 2 * (r * (1 - Real.log r) + r * C) := by
    have hlog_eq : (∫ x in (c - r)..(c + r), Real.log |c - x|) =
        ∫ x in (c - r)..(c + r), Real.log |x - c| :=
      intervalIntegral.integral_congr fun x _ ↦ by rw [abs_sub_comm]
    have h1_int : IntervalIntegrable (fun x : ℝ ↦ -Real.log |c - x|) volume (c - r) (c + r) := by
      have h0 : IntervalIntegrable (fun x : ℝ ↦ Real.log |x - c|) volume (c - r) (c + r) := by
        simp_rw [Real.log_abs]
        simpa only [sub_add_cancel] using (intervalIntegral.intervalIntegrable_log' (a := c - r - c)
          (b := c + r - c)).comp_sub_right c
      exact (h0.congr fun x _ ↦ by rw [abs_sub_comm]).neg
    dsimp only [g]
    rw [intervalIntegral.integral_add h1_int intervalIntegrable_const,
      intervalIntegral.integral_neg, hlog_eq, intervalIntegral_log_abs_sub,
      intervalIntegral.integral_const, smul_eq_mul,
      show c + r - c = r by ring, show c - r - c = -r by ring, abs_neg, abs_of_pos hr0]
    ring
  dsimp only [g, C] at h1 h2
  simp only [add_assoc] at h1 h2 ⊢
  linarith

private lemma integrable_log_norm_sub_semicircleMeasure (w : ℂ) :
    Integrable (fun x : ℝ ↦ -Real.log ‖w - (x : ℂ)‖) semicircleMeasure := by
  rw [semicircleMeasure_eq_withDensity, integrable_withDensity_iff measurable_semicirclePDF
    (Eventually.of_forall fun _ ↦ by simp [semicirclePDF_apply])]
  have hint_dom : Integrable (Set.indicator (Set.Ioc (-1 : ℝ) 1) (fun x : ℝ ↦
      (2 / Real.pi) * (|Real.log (|w.re - x|)| + |Real.log (‖w‖ + 1)| + |Real.log (|w.im|)|))) := by
    refine IntegrableOn.integrable_indicator ?_ measurableSet_Ioc
    have h0 : IntervalIntegrable (fun x : ℝ ↦ ‖Real.log (w.re - x)‖) volume (-1 : ℝ) 1 := by
      simpa only [sub_sub_cancel] using (((intervalIntegral.intervalIntegrable_log'
        (a := w.re - 1) (b := w.re - (-1))).comp_sub_left w.re).norm).symm
    have h1 : IntegrableOn (fun x : ℝ ↦ |Real.log (|w.re - x|)|) (Set.Ioc (-1 : ℝ) 1) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mp
        (h0.congr fun x _ ↦ by simp only [Real.norm_eq_abs, Real.log_abs])
    exact ((h1.add (integrableOn_const (hs := by simp))).add
      (integrableOn_const (hs := by simp))).const_mul _
  refine hint_dom.mono' (((by fun_prop : Measurable fun x : ℝ ↦
    -Real.log ‖w - (x : ℂ)‖).mul measurable_semicirclePDF.ennreal_toReal).aestronglyMeasurable) ?_
  filter_upwards with x
  by_cases hx : x ∈ Set.Ioc (-1 : ℝ) 1
  · have hpdf : 0 ≤ (semicirclePDF x).toReal ∧ (semicirclePDF x).toReal ≤ 2 / Real.pi := by
      rw [semicirclePDF_apply, ENNReal.toReal_ofReal (semicirclePDFReal_nonneg x),
        semicirclePDFReal_apply]
      exact ⟨by positivity, mul_le_of_le_one_right (by positivity)
        (Real.sqrt_le_one.mpr (by nlinarith [hx.1, hx.2]))⟩
    rw [Set.indicator_of_mem hx]; change ‖-Real.log ‖w - (x : ℂ)‖ * (semicirclePDF x).toReal‖ ≤ _
    rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg hpdf.1, mul_comm (2 / Real.pi)]
    refine mul_le_mul ?_ hpdf.2 hpdf.1 (by positivity)
    by_cases hwx : w - (x : ℂ) = 0
    · simp only [hwx, norm_zero, Real.log_zero, abs_zero]; positivity
    · have hpos : 0 < ‖w - (x : ℂ)‖ := norm_pos_iff.mpr hwx
      have hhi : ‖w - (x : ℂ)‖ ≤ ‖w‖ + 1 := by
        have hx1 : ‖(x : ℂ)‖ ≤ 1 := by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_le]; exact ⟨hx.1.le, hx.2⟩
        linarith [norm_sub_le w (x : ℂ)]
      have hlo_bound :
          -(|Real.log (|w.re - x|)| + |Real.log (|w.im|)|) ≤ Real.log ‖w - (x : ℂ)‖ := by
        by_cases hre : w.re - x = 0
        · have him : w.im ≠ 0 := fun h ↦ hwx (Complex.ext (by simp [hre]) (by simp [h]))
          have hlo : |w.im| ≤ ‖w - (x : ℂ)‖ := by simpa using abs_im_le_norm (w - (x : ℂ))
          linarith [Real.log_le_log (abs_pos.mpr him) hlo, neg_abs_le (Real.log (|w.im|)),
            abs_nonneg (Real.log (|w.re - x|))]
        · have hlo : |w.re - x| ≤ ‖w - (x : ℂ)‖ := by simpa using abs_re_le_norm (w - (x : ℂ))
          linarith [Real.log_le_log (abs_pos.mpr hre) hlo,
            neg_abs_le (Real.log (|w.re - x|)), abs_nonneg (Real.log (|w.im|))]
      exact abs_le.mpr ⟨by linarith [abs_nonneg (Real.log (‖w‖ + 1))],
        by linarith [Real.log_le_log hpos hhi, le_abs_self (Real.log (‖w‖ + 1)),
          abs_nonneg (Real.log (|w.re - x|)), abs_nonneg (Real.log (|w.im|))]⟩
  · have hzero : (semicirclePDF x).toReal = 0 := by
      have h0 : semicirclePDFReal x = 0 := le_antisymm
        (not_lt.mp fun hp ↦ hx ⟨(TauCeti.Probability.semicirclePDFReal_pos_iff.mp hp).1,
          (TauCeti.Probability.semicirclePDFReal_pos_iff.mp hp).2.le⟩) (semicirclePDFReal_nonneg x)
      rw [semicirclePDF_apply, h0, ENNReal.ofReal_zero, ENNReal.toReal_zero]
    rw [Set.indicator_of_notMem hx, Real.norm_eq_abs, abs_mul, hzero, abs_zero, mul_zero]

private lemma ae_sub_ne_zero_semicircleMeasure (z : ℂ) :
    ∀ᵐ x : ℝ ∂semicircleMeasure, z / 2 - (x : ℂ) ≠ 0 := by
  rw [ae_iff, semicircleMeasure_eq_withDensity]
  refine measure_mono_null (t := {z.re / 2}) (fun x hx ↦ ?_)
    (withDensity_absolutelyContinuous volume semicirclePDF Real.volume_singleton)
  simp only [Set.mem_ofPred_eq, not_not, Set.mem_singleton_iff] at hx ⊢
  have hre := congrArg Complex.re hx; simp at hre; linarith

/-- Integrability of `x ↦ Real.log ‖(x : ℂ) - z‖` against `stdSemicircle` for every `z ∈ ℂ`. -/
theorem integrable_log_norm_sub_stdSemicircle (z : ℂ) :
    Integrable (fun x : ℝ ↦ Real.log ‖(x : ℂ) - z‖) (stdSemicircle : Measure ℝ) := by
  rw [stdSemicircle_def, semicircleReal_def, integrable_map_measure (by fun_prop : Measurable
    fun t : ℝ ↦ Real.log ‖(t : ℂ) - z‖).aestronglyMeasurable (by fun_prop)]
  simp only [zero_add, NNReal.coe_one, Real.sqrt_one, mul_one]
  change Integrable (fun x : ℝ ↦ Real.log ‖((2 * x : ℝ) : ℂ) - z‖) semicircleMeasure
  have hrew : (fun x : ℝ ↦ Real.log ‖((2 * x : ℝ) : ℂ) - z‖) =ᵐ[semicircleMeasure]
      fun x : ℝ ↦ Real.log 2 + -(-Real.log ‖z / 2 - (x : ℂ)‖) := by
    filter_upwards [ae_sub_ne_zero_semicircleMeasure z] with x h0
    rw [norm_sub_rev, show z - ((2 * x : ℝ) : ℂ) = (2 : ℂ) * (z / 2 - (x : ℂ)) by push_cast; ring,
      norm_mul, Complex.norm_ofNat, Real.log_mul two_ne_zero (norm_ne_zero_iff.mpr h0), neg_neg]
  exact ((integrable_const _).add (integrable_log_norm_sub_semicircleMeasure (z / 2)).neg).congr
    hrew.symm

private lemma logPotential_stdSemicircle_eq (z : ℂ) :
    logPotential (stdSemicircle : Measure ℝ) z =
      -Real.log 2 + logPotential semicircleMeasure (z / 2) := by
  rw [logPotential_def, stdSemicircle_def, semicircleReal_def, integral_map (by fun_prop)
    (by fun_prop : Measurable fun t : ℝ ↦ -Real.log ‖z - (t : ℂ)‖).aestronglyMeasurable,
    logPotential_def]
  simp only [zero_add, NNReal.coe_one, Real.sqrt_one, mul_one]
  have hrew : (fun x : ℝ ↦ -Real.log ‖z - ((2 * x : ℝ) : ℂ)‖) =ᵐ[semicircleMeasure]
      fun x : ℝ ↦ -Real.log 2 + -Real.log ‖z / 2 - (x : ℂ)‖ := by
    filter_upwards [ae_sub_ne_zero_semicircleMeasure z] with x h0
    rw [show z - ((2 * x : ℝ) : ℂ) = (2 : ℂ) * (z / 2 - (x : ℂ)) by push_cast; ring,
      norm_mul, Complex.norm_ofNat, Real.log_mul two_ne_zero (norm_ne_zero_iff.mpr h0)]; ring
  rw [integral_congr_ae hrew,
    integral_add (integrable_const _) (integrable_log_norm_sub_semicircleMeasure (z / 2)),
    integral_const]
  simp

private lemma continuous_logPotential_semicircleMeasure :
    Continuous (logPotential semicircleMeasure) := by
  rw [Metric.continuous_iff]; intro z₀ ε hε
  let M : ℝ := |Real.log (‖z₀‖ + 2)|
  have hM : 0 ≤ M := abs_nonneg _
  let C : ℝ := M + Real.log 2
  have hlim_r : Tendsto (fun r : ℝ ↦ (4 / Real.pi) * (2 * r * (1 - Real.log (2 * r)) + 2 * r * C))
      (𝓝[>] 0) (nhds 0) := by
    have h2r : Tendsto (fun r : ℝ ↦ 2 * r) (𝓝[>] 0) (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨by
        simpa using ((continuous_id.const_mul (2 : ℝ)).continuousAt (x := 0)).tendsto.mono_left
          nhdsWithin_le_nhds,
        eventually_of_mem self_mem_nhdsWithin fun r (hr : 0 < r) ↦ mul_pos two_pos hr⟩
    have hbase : Tendsto (fun x : ℝ ↦ x * Real.log x) (𝓝[>] 0) (nhds 0) :=
      (by simpa [Real.rpow_one] using tendsto_log_mul_rpow_nhdsGT_zero one_pos :
        Tendsto (fun x : ℝ ↦ Real.log x * x) (𝓝[>] 0) (nhds 0)).congr fun x ↦ mul_comm _ _
    have h1 : Tendsto (fun r : ℝ ↦ (2 * r) * Real.log (2 * r)) (𝓝[>] 0) (nhds 0) :=
      hbase.comp h2r
    have hid : Tendsto (fun r : ℝ ↦ 2 * r) (𝓝[>] 0) (nhds 0) :=
      (tendsto_nhdsWithin_iff.mp h2r).1
    have h2 : Tendsto (fun r : ℝ ↦ 2 * r * (1 - Real.log (2 * r)) + 2 * r * C)
        (𝓝[>] 0) (nhds 0) := by
      have hsub_eq : (fun r : ℝ ↦ 2 * r * (1 - Real.log (2 * r)) + 2 * r * C) =
          fun r : ℝ ↦ (2 * r - 2 * r * Real.log (2 * r)) + 2 * r * C := funext fun r ↦ by ring
      rw [hsub_eq]
      simpa using (hid.sub h1).add (hid.mul_const C)
    simpa using h2.const_mul (4 / Real.pi)
  obtain ⟨r, hr_lim, hr0, hr1⟩ :=
    ((Metric.tendsto_nhds.mp hlim_r (ε / 3) (by positivity)).and
      (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2))).exists
  have hr_small : (4 / Real.pi) * (2 * r * (1 - Real.log (2 * r)) + 2 * r * C) < ε / 3 := by
    have hlog_np : Real.log (2 * r) ≤ 0 :=
      Real.log_nonpos (by linarith) (by linarith)
    have hnn : 0 ≤ (4 / Real.pi) * (2 * r * (1 - Real.log (2 * r)) + 2 * r * C) := by
      have : 0 ≤ 2 * r * (1 - Real.log (2 * r)) + 2 * r * C := by
        have : 0 ≤ C := add_nonneg hM (Real.log_nonneg (by norm_num))
        nlinarith
      positivity
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hr_lim
  let δ : ℝ := min (r / 2) ((ε / 3) * (r / 2) / 2)
  have hδ : 0 < δ := lt_min (half_pos hr0) (by positivity)
  refine ⟨δ, hδ, fun z hz ↦ ?_⟩
  have hzz0 : ‖z - z₀‖ < δ := by rwa [dist_eq_norm] at hz
  have hzz0_r2 : ‖z - z₀‖ ≤ r / 2 := hzz0.le.trans (min_le_left _ _)
  let J : Set ℝ := Set.Icc (z₀.re - r) (z₀.re + r)
  have hmeasJ : MeasurableSet J := measurableSet_Icc
  have hint_sc := integrable_log_norm_sub_semicircleMeasure
  have hdiff_eq : logPotential semicircleMeasure z - logPotential semicircleMeasure z₀ =
      ∫ x : ℝ, (Real.log ‖z₀ - (x : ℂ)‖ - Real.log ‖z - (x : ℂ)‖) ∂semicircleMeasure := by
    rw [logPotential_def, logPotential_def, ← integral_sub (hint_sc z) (hint_sc z₀)]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ by ring)
  rw [Real.dist_eq, hdiff_eq]
  have hint_diff : Integrable (fun x : ℝ ↦ Real.log ‖z₀ - (x : ℂ)‖ - Real.log ‖z - (x : ℂ)‖)
      semicircleMeasure :=
    ((hint_sc z).sub (hint_sc z₀)).congr
      (Eventually.of_forall fun x ↦ by simp only [Pi.sub_apply]; ring)
  have hsplit : (∫ x : ℝ, (Real.log ‖z₀ - (x : ℂ)‖ - Real.log ‖z - (x : ℂ)‖) ∂semicircleMeasure) =
      (∫ x in J, (Real.log ‖z₀ - (x : ℂ)‖ - Real.log ‖z - (x : ℂ)‖) ∂semicircleMeasure) +
      ∫ x in Jᶜ, (Real.log ‖z₀ - (x : ℂ)‖ - Real.log ‖z - (x : ℂ)‖) ∂semicircleMeasure :=
    (integral_add_compl hmeasJ hint_diff).symm
  rw [hsplit]
  have hnear_bound (w : ℂ) (hw : ‖w - z₀‖ ≤ r / 2) :
      (∫ x in J, |-Real.log ‖w - (x : ℂ)‖| ∂semicircleMeasure) ≤ ε / 3 := by
    rw [semicircleMeasure_eq_withDensity,
      setIntegral_withDensity_eq_setIntegral_toReal_smul' J measurable_semicirclePDF
        (Eventually.of_forall fun _ ↦ by simp [semicirclePDF_apply])]
    simp_rw [smul_eq_mul]
    rw [← integral_indicator hmeasJ]
    let g_w : ℝ → ℝ := fun t ↦ (2 / Real.pi) * (-Real.log |w.re - t| + C)
    have hdom_int : Integrable (Set.indicator (Set.Ioc (-1 : ℝ) 1)
        (Set.indicator (Set.Icc (w.re - 2 * r) (w.re + 2 * r)) g_w)) volume := by
      refine IntegrableOn.integrable_indicator ?_ measurableSet_Ioc
      refine (IntegrableOn.integrable_indicator ?_ measurableSet_Icc).integrableOn
      have h0 : IntervalIntegrable (fun x : ℝ ↦ Real.log |x - w.re|) volume
          (w.re - 2 * r) (w.re + 2 * r) := by
        simp_rw [Real.log_abs]
        simpa only [sub_add_cancel] using (intervalIntegral.intervalIntegrable_log'
          (a := w.re - 2 * r - w.re) (b := w.re + 2 * r - w.re)).comp_sub_right w.re
      have h1 : IntervalIntegrable g_w volume (w.re - 2 * r) (w.re + 2 * r) :=
        ((h0.congr fun x _ ↦ by rw [abs_sub_comm]).neg.add
          intervalIntegrable_const).const_mul _
      exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mp h1).congr_set_ae
        Ioc_ae_eq_Icc.symm
    have hae_ne : ∀ᵐ x : ℝ ∂volume, w.re - x ≠ 0 := by
      rw [ae_iff, show {x : ℝ | ¬w.re - x ≠ 0} = {w.re} by
        ext x; simp [sub_eq_zero, eq_comm]]
      exact Real.volume_singleton
    have hdom : (fun x : ℝ ↦ Set.indicator J
        (fun t : ℝ ↦ (semicirclePDF t).toReal * |-Real.log ‖w - (t : ℂ)‖|) x) ≤ᵐ[volume]
        fun x : ℝ ↦ Set.indicator (Set.Ioc (-1 : ℝ) 1)
          (Set.indicator (Set.Icc (w.re - 2 * r) (w.re + 2 * r)) g_w) x := by
      filter_upwards [hae_ne] with x hx_ne
      by_cases hxJ : x ∈ J
      · have hxJw : x ∈ Set.Icc (w.re - 2 * r) (w.re + 2 * r) := by
          have hre_diff : |w.re - z₀.re| ≤ r / 2 := by
            have := abs_re_le_norm (w - z₀)
            rw [Complex.sub_re] at this; linarith only [this, hw]
          have hre_b := abs_le.mp hre_diff
          have hJ_mem : z₀.re - r ≤ x ∧ x ≤ z₀.re + r := hxJ
          exact ⟨by linarith only [hJ_mem.1, hre_b.2, hr0],
            by linarith only [hJ_mem.2, hre_b.1, hr0]⟩
        rw [Set.indicator_of_mem hxJ]
        by_cases hxI : x ∈ Set.Ioc (-1 : ℝ) 1
        · rw [Set.indicator_of_mem hxI, Set.indicator_of_mem hxJw]
          have hpdf : 0 ≤ (semicirclePDF x).toReal ∧ (semicirclePDF x).toReal ≤ 2 / Real.pi := by
            rw [semicirclePDF_apply, ENNReal.toReal_ofReal (semicirclePDFReal_nonneg x),
              semicirclePDFReal_apply]
            exact ⟨by positivity, mul_le_of_le_one_right (by positivity)
              (Real.sqrt_le_one.mpr (by nlinarith [hxI.1, hxI.2]))⟩
          dsimp only [g_w]
          refine mul_le_mul hpdf.2 ?_ (abs_nonneg _) (by positivity)
          have hpos : 0 < ‖w - (x : ℂ)‖ :=
            lt_of_lt_of_le (abs_pos.mpr hx_ne) (by simpa using abs_re_le_norm (w - (x : ℂ)))
          have hhi : ‖w - (x : ℂ)‖ ≤ ‖z₀‖ + 2 := by
            have hx1 : ‖(x : ℂ)‖ ≤ 1 := by
              rw [Complex.norm_real, Real.norm_eq_abs, abs_le]; exact ⟨hxI.1.le, hxI.2⟩
            have hw1 : ‖w‖ ≤ ‖z₀‖ + 1 / 2 := by
              have hns := norm_sub_norm_le w z₀; linarith only [hns, hw, hr1]
            have htri := norm_sub_le w (x : ℂ)
            linarith only [htri, hw1, hx1]
          have hre_le : |w.re - x| ≤ ‖w - (x : ℂ)‖ := by simpa using abs_re_le_norm (w - (x : ℂ))
          rw [abs_neg, abs_le]
          have hhi_log := Real.log_le_log hpos hhi
          have hlo_log := Real.log_le_log (abs_pos.mpr hx_ne) hre_le
          have hM_le : Real.log (‖z₀‖ + 2) ≤ M := le_abs_self _
          have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
          have hlog_wx2 : Real.log |w.re - x| ≤ Real.log 2 := Real.log_le_log (abs_pos.mpr hx_ne)
            (abs_le.mpr ⟨by linarith only [hxJw.2, hr1], by linarith only [hxJw.1, hr1]⟩)
          exact ⟨by dsimp only [C]; linarith only [hlo_log, hM, hlog2_nn],
            by dsimp only [C]; linarith only [hhi_log, hM_le, hlog_wx2]⟩
        · have hzero : (semicirclePDF x).toReal = 0 := by
            have h0 : semicirclePDFReal x = 0 := le_antisymm
              (not_lt.mp fun hp ↦ hxI ⟨(TauCeti.Probability.semicirclePDFReal_pos_iff.mp hp).1,
                (TauCeti.Probability.semicirclePDFReal_pos_iff.mp hp).2.le⟩)
              (semicirclePDFReal_nonneg x)
            rw [semicirclePDF_apply, h0, ENNReal.ofReal_zero, ENNReal.toReal_zero]
          rw [Set.indicator_of_notMem hxI, hzero, zero_mul]
      · rw [Set.indicator_of_notMem hxJ]
        by_cases hxI : x ∈ Set.Ioc (-1 : ℝ) 1
        · rw [Set.indicator_of_mem hxI]
          by_cases hxJw : x ∈ Set.Icc (w.re - 2 * r) (w.re + 2 * r)
          · rw [Set.indicator_of_mem hxJw]; dsimp only [g_w, C]
            by_cases hwx2 : |w.re - x| ≤ 2
            · have := Real.log_le_log (abs_pos.mpr hx_ne) hwx2
              have : 0 ≤ -Real.log |w.re - x| + (M + Real.log 2) := by linarith
              positivity
            · push Not at hwx2
              have hle_r : |w.re - x| ≤ 2 * r := abs_le.mpr
                ⟨by linarith [hxJw.2], by linarith [hxJw.1]⟩
              linarith
          · rw [Set.indicator_of_notMem hxJw]
        · rw [Set.indicator_of_notMem hxI]
    have hint_J : Integrable (Set.indicator J
        (fun t : ℝ ↦ (semicirclePDF t).toReal * |-Real.log ‖w - (t : ℂ)‖|)) volume := by
      have h1 := (hint_sc w).abs
      rw [semicircleMeasure_eq_withDensity, integrable_withDensity_iff_integrable_smul'
        measurable_semicirclePDF (Eventually.of_forall fun _ ↦ by simp [semicirclePDF_apply])]
        at h1
      simpa only [smul_eq_mul] using h1.integrableOn.integrable_indicator hmeasJ
    have hle_int := integral_mono_ae hint_J hdom_int hdom
    rw [integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le (by norm_num)]
      at hle_int
    have hfactor : (∫ x in (-1 : ℝ)..1,
        Set.indicator (Set.Icc (w.re - 2 * r) (w.re + 2 * r)) g_w x) =
        (2 / Real.pi) * ∫ x in (-1 : ℝ)..1,
          Set.indicator (Set.Icc (w.re - 2 * r) (w.re + 2 * r))
            (fun t : ℝ ↦ -Real.log |w.re - t| + M + Real.log 2) x := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      by_cases hxJw : x ∈ Set.Icc (w.re - 2 * r) (w.re + 2 * r)
      · simp [Set.indicator_of_mem hxJw, g_w, C, add_assoc]
      · simp [Set.indicator_of_notMem hxJw]
    rw [hfactor] at hle_int
    have hbound_r := integral_neg_log_abs_sub_Icc (c := w.re) (r := 2 * r) (M := M)
      (by positivity) (by linarith) hM
    have hmul_b : (2 / Real.pi) * ∫ x in (-1 : ℝ)..1,
        Set.indicator (Set.Icc (w.re - 2 * r) (w.re + 2 * r))
          (fun t : ℝ ↦ -Real.log |w.re - t| + M + Real.log 2) x ≤
        (4 / Real.pi) * (2 * r * (1 - Real.log (2 * r)) + 2 * r * C) := by
      calc (2 / Real.pi) * ∫ x in (-1 : ℝ)..1,
            Set.indicator (Set.Icc (w.re - 2 * r) (w.re + 2 * r))
              (fun t : ℝ ↦ -Real.log |w.re - t| + M + Real.log 2) x
          ≤ (2 / Real.pi) * (2 * (2 * r * (1 - Real.log (2 * r)) + 2 * r * (M + Real.log 2))) :=
            mul_le_mul_of_nonneg_left hbound_r (by positivity)
        _ = (4 / Real.pi) * (2 * r * (1 - Real.log (2 * r)) + 2 * r * C) := by
            dsimp only [C]; ring
    exact (hle_int.trans hmul_b).trans hr_small.le
  have hJ_norm : ‖∫ x in J, (Real.log ‖z₀ - (x : ℂ)‖ - Real.log ‖z - (x : ℂ)‖) ∂semicircleMeasure‖ ≤
      ε / 3 + ε / 3 := by
    calc ‖∫ x in J, (Real.log ‖z₀ - (x : ℂ)‖ - Real.log ‖z - (x : ℂ)‖) ∂semicircleMeasure‖
        ≤ ∫ x in J, ‖Real.log ‖z₀ - (x : ℂ)‖ - Real.log ‖z - (x : ℂ)‖‖ ∂semicircleMeasure :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ x in J, (|-Real.log ‖z₀ - (x : ℂ)‖| + |-Real.log ‖z - (x : ℂ)‖|)
            ∂semicircleMeasure := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
            (((hint_sc z₀).abs.add (hint_sc z).abs).integrableOn) (Eventually.of_forall fun x ↦ ?_)
          dsimp only; rw [Real.norm_eq_abs, abs_neg, abs_neg]
          exact abs_sub _ _
      _ = (∫ x in J, |-Real.log ‖z₀ - (x : ℂ)‖| ∂semicircleMeasure) +
            ∫ x in J, |-Real.log ‖z - (x : ℂ)‖| ∂semicircleMeasure :=
          integral_add (hint_sc z₀).abs.integrableOn (hint_sc z).abs.integrableOn
      _ ≤ ε / 3 + ε / 3 := add_le_add
          (hnear_bound z₀ (by simp only [sub_self, norm_zero]; positivity))
          (hnear_bound z hzz0_r2)
  have hJc_norm :
      ‖∫ x in Jᶜ, (Real.log ‖z₀ - (x : ℂ)‖ - Real.log ‖z - (x : ℂ)‖) ∂semicircleMeasure‖ <
        ε / 3 := by
    have hpt_far : ∀ x ∈ Jᶜ,
        ‖Real.log ‖z₀ - (x : ℂ)‖ - Real.log ‖z - (x : ℂ)‖‖ ≤ ‖z - z₀‖ / (r / 2) := by
      intro x hxJ
      simp only [J, Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le] at hxJ
      have hr_re : r < |z₀.re - x| := by
        rcases hxJ with h1 | h2
        · rw [abs_of_pos (by linarith)]; linarith
        · rw [abs_of_neg (by linarith)]; linarith
      have hz0_ge : r ≤ ‖z₀ - (x : ℂ)‖ :=
        le_trans hr_re.le (by simpa using abs_re_le_norm (z₀ - (x : ℂ)))
      have hz_ge : r / 2 ≤ ‖z - (x : ℂ)‖ := by
        have htri := norm_sub_norm_le (z₀ - (x : ℂ)) (z₀ - z)
        have heq : (z₀ - (x : ℂ)) - (z₀ - z) = z - (x : ℂ) := by ring
        rw [heq, norm_sub_rev z₀ z] at htri; linarith
      rw [Real.norm_eq_abs]
      refine (abs_log_sub_log_le (half_pos hr0) (by linarith) hz_ge).trans ?_
      refine div_le_div_of_nonneg_right ?_ (half_pos hr0).le
      have heq : (z₀ - (x : ℂ)) - (z - (x : ℂ)) = z₀ - z := by ring
      calc |‖z₀ - (x : ℂ)‖ - ‖z - (x : ℂ)‖|
          ≤ ‖(z₀ - (x : ℂ)) - (z - (x : ℂ))‖ := abs_norm_sub_norm_le _ _
        _ = ‖z - z₀‖ := by rw [heq, norm_sub_rev]
    have h1 := norm_setIntegral_le_of_norm_le_const (measure_lt_top semicircleMeasure Jᶜ) hpt_far
    have hmeas_le : semicircleMeasure.real Jᶜ ≤ 1 := by
      rw [← probReal_univ (μ := semicircleMeasure)]; exact measureReal_mono (Set.subset_univ _)
    have hdiv_lt : ‖z - z₀‖ / (r / 2) < ε / 3 := by
      rw [div_lt_iff₀ (half_pos hr0)]
      have hδ2 : δ ≤ (ε / 3) * (r / 2) / 2 := min_le_right _ _
      linarith
    calc ‖∫ x in Jᶜ, (Real.log ‖z₀ - (x : ℂ)‖ - Real.log ‖z - (x : ℂ)‖) ∂semicircleMeasure‖
        ≤ (‖z - z₀‖ / (r / 2)) * semicircleMeasure.real Jᶜ := h1
      _ ≤ (‖z - z₀‖ / (r / 2)) * 1 :=
          mul_le_mul_of_nonneg_left hmeas_le (div_nonneg (norm_nonneg _) (half_pos hr0).le)
      _ = ‖z - z₀‖ / (r / 2) := mul_one _
      _ < ε / 3 := hdiv_lt
  have htri_sum := norm_add_le
    (∫ x in J, (Real.log ‖z₀ - (x : ℂ)‖ - Real.log ‖z - (x : ℂ)‖) ∂semicircleMeasure)
    (∫ x in Jᶜ, (Real.log ‖z₀ - (x : ℂ)‖ - Real.log ‖z - (x : ℂ)‖) ∂semicircleMeasure)
  rw [Real.norm_eq_abs] at htri_sum
  linarith

/-- Continuity of the logarithmic potential `logPotential (stdSemicircle : Measure ℝ)` on `ℂ`. -/
theorem continuous_logPotential_stdSemicircle :
    Continuous (logPotential (stdSemicircle : Measure ℝ)) := by
  have heq : logPotential (stdSemicircle : Measure ℝ) =
      fun z : ℂ ↦ -Real.log 2 + logPotential semicircleMeasure (z / 2) := by
    ext z; exact logPotential_stdSemicircle_eq z
  rw [heq]
  exact continuous_const.add (continuous_logPotential_semicircleMeasure.comp (by fun_prop))

end Papers.arxiv_2608_26038
