module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiangtao Li, "The derived set of multiple
   star polylogarithms", arXiv:2609.03653, https://arxiv.org/abs/2609.03653. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_03653.CubeIntegral
public import TauCeti.Analysis.Complex.Conformal.Vitali

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Infinite-Depth Polylogarithms, Locally Uniform Limits, and Tail Oscillation

Formalizes Section 2 of Jiangtao Li's paper *The derived set of multiple
star polylogarithms* (`arXiv:2609.03653`) under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):
* Proposition `exi` (`\eqref{Hinftyseries}`): uniform bounds on `finH`, Vitali–Porter convergence
  to `infH k` on `halfPlaneD`, power series on `unitDiscU`, convergence on `admInfSet`, and
  divergence at `z = 1`.
* Proposition `speciallimits`: the three locally uniform limits on `halfPlaneD`.
* Lemma `tailosc` (`\eqref{tailoscineq}`): uniform prefix-tail oscillation estimates.

## Source correspondence
Corresponds to Propositions `exi`, `speciallimits`, and Lemma `tailosc` of
`The_derived_set_of_multiple_star_polylogarithms.tex`.

## Formalization Notes
None.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped unitInterval BigOperators

namespace Papers.arxiv_2609_03653

/-! ### Infinite Polylogarithms, Boundary Convergence, and Exclusions (`Proposition exi`) -/

section PropositionExi

private lemma continuous_integrable {α E : Type*} [TopologicalSpace α] [CompactSpace α]
    [MeasurableSpace α] [OpensMeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} [IsFiniteMeasure μ] {f : α → E} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- For `Re z ≤ 0`, the finite cube integral satisfies `‖finH k z‖ ≤ 1`. -/
theorem norm_finH_le_one_of_re_le_zero {k : List ℕ+} {z : ℂ} (hz : z.re ≤ 0) :
    ‖finH k z‖ ≤ 1 := by
  rw [finH_def]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hle : ∀ t : Fin (cubeWeight k) → unitInterval, ‖cubeKernel k z t‖ ≤ 1 := fun t ↦ by
    rw [cubeKernel_def, norm_prod]
    refine Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) fun j _ ↦ ?_
    rw [norm_inv]
    have hmul : z.re * cubeBlockProd k t j ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hz (cubeBlockProd_nonneg k t j)
    exact inv_le_one_of_one_le₀ ((show (1 : ℝ) ≤ (1 - z * (cubeBlockProd k t j : ℝ)).re by
      simp [Complex.sub_re, Complex.mul_re]; linarith).trans (Complex.re_le_norm _))
  have hint : Integrable (fun t ↦ ‖cubeKernel k z t‖)
      (Measure.pi fun _ : Fin (cubeWeight k) ↦ (volume : Measure unitInterval)) :=
    continuous_integrable (continuous_cubeKernel_of_mem_slitOne k
      (halfPlaneD_subset_slitOne (mem_halfPlaneD_iff.mpr (by linarith)))).norm
  simpa using integral_mono hint (integrable_const (1 : ℝ)) hle

private lemma finH_real_im_zero (k : List ℕ+) {x : ℝ} (hx : x < 1) :
    (finH k (x : ℂ)).im = 0 ∧ 0 ≤ (finH k (x : ℂ)).re := by
  have hker (t) : cubeKernel k (x : ℂ) t =
      Complex.ofReal (∏ j : Fin k.length, (1 - x * cubeBlockProd k t j)⁻¹) := by
    simp [cubeKernel_def]
  rw [finH_def]; simp_rw [hker, integral_complex_ofReal]
  exact ⟨Complex.ofReal_im _, by
    rw [Complex.ofReal_re]
    exact integral_nonneg fun t ↦ Finset.prod_nonneg fun j _ ↦
      inv_nonneg.mpr (one_sub_mul_block_pos hx k t j).le⟩

private lemma continuous_finH_mul_unitInterval (k : List ℕ+) {z : ℂ} (hz : z ∈ slitOne) :
    Continuous fun t : unitInterval ↦ finH k (z * (t : ℝ)) :=
  (differentiableOn_finH_slitOne k).continuousOn.comp_continuous (by fun_prop)
    fun t ↦ mul_unitInterval_mem_slitOne hz _ t.2.1 t.2.2

private lemma continuous_inv_one_sub_mul_finH (k : List ℕ+) {z : ℂ} (hz : z ∈ slitOne) :
    Continuous fun t : unitInterval ↦ (1 - z * (t : ℝ))⁻¹ * finH k (z * (t : ℝ)) :=
  (Continuous.inv₀ (by fun_prop) fun t ↦
    one_sub_mul_ne_zero_of_mem_slitOne hz _ t.2.1 t.2.2).mul
    (continuous_finH_mul_unitInterval k hz)

private lemma re_inv_one_sub_mul_finH_replicate (r : ℝ) (m : ℕ) (t : unitInterval) :
    ((1 - (r : ℂ) * (t : ℝ))⁻¹ * finH (List.replicate m 1) ((r : ℂ) * (t : ℝ))).re =
      (1 - r * (t : ℝ))⁻¹ * (finH (List.replicate m 1) ((r * (t : ℝ) : ℝ) : ℂ)).re := by
  rw [show (1 - (r : ℂ) * (t : ℝ))⁻¹ = Complex.ofReal (1 - r * (t : ℝ))⁻¹ by push_cast; rfl,
    Complex.re_ofReal_mul, Complex.ofReal_mul]

private lemma integral_re_one_cons_replicate {r : ℝ} (hr1 : r < 1) (m : ℕ) :
    Continuous (fun t : unitInterval ↦
      ((1 - (r : ℂ) * (t : ℝ))⁻¹ * finH (List.replicate m 1) ((r : ℂ) * (t : ℝ))).re) ∧
    (∫ t : unitInterval,
      ((1 - (r : ℂ) * (t : ℝ))⁻¹ * finH (List.replicate m 1) ((r : ℂ) * (t : ℝ))).re) =
      (finH (List.replicate (m + 1) 1) (r : ℂ)).re := by
  have hr : (r : ℂ) ∈ slitOne := halfPlaneD_subset_slitOne (mem_halfPlaneD_iff.mpr (by simp [hr1]))
  have hc := continuous_inv_one_sub_mul_finH (List.replicate m 1) hr
  refine ⟨Complex.continuous_re.comp hc, ?_⟩
  have hre := integral_re (continuous_integrable (μ := (volume : Measure unitInterval)) hc)
  simp only [RCLike.re_to_complex] at hre
  rw [hre, List.replicate_succ, ← finH_one_cons _ hr]

private lemma norm_finH_le_replicate_one_aux :
    ∀ w : ℕ, ∀ k : List ℕ+, cubeWeight k = w → ∀ (r : ℝ), 0 ≤ r → r < 1 →
      ∀ z : ℂ, z.re ≤ r → ‖finH k z‖ ≤ (finH (List.replicate w 1) (r : ℂ)).re := by
  intro w; induction w using Nat.strong_induction_on with | ind w ih =>
  intro k hw r hr0 hr1 z hz
  rcases k with _ | ⟨k₁, ks⟩
  · subst hw; simp [finH_nil]
  have hz_slit : z ∈ slitOne := halfPlaneD_subset_slitOne (mem_halfPlaneD_iff.mpr (by linarith))
  have hzt_re (t : unitInterval) : (z * (t : ℝ)).re ≤ r * (t : ℝ) := by
    simpa using mul_le_mul_of_nonneg_right hz t.2.1
  have hpos (t : unitInterval) : 0 < 1 - r * (t : ℝ) := by nlinarith [t.2.1, t.2.2]
  rcases pnat_eq_one_or_exists_succ k₁ with rfl | ⟨p, rfl⟩
  · obtain ⟨hcont_r, hint_r⟩ := integral_re_one_cons_replicate hr1 (cubeWeight ks)
    have hw_eq : w = cubeWeight ks + 1 := by rw [← hw, cubeWeight_cons, add_comm]; rfl
    rw [finH_one_cons ks hz_slit]
    refine (norm_integral_le_integral_norm _).trans ((integral_mono
      (continuous_integrable (continuous_inv_one_sub_mul_finH ks hz_slit).norm)
      (continuous_integrable hcont_r) fun t ↦ ?_).trans_eq (by rw [hint_r, ← hw_eq]))
    have h1 : ‖(1 - z * (t : ℝ))⁻¹‖ ≤ (1 - r * (t : ℝ))⁻¹ := by
      rw [norm_inv]; exact inv_anti₀ (hpos t) ((show 1 - r * (t : ℝ) ≤ (1 - z * (t : ℝ)).re by
        simp [Complex.sub_re, Complex.mul_re]; nlinarith [t.2.1]).trans (Complex.re_le_norm _))
    have h2 := ih _ (by rw [← hw, cubeWeight_cons]; simp) ks rfl (r * (t : ℝ))
      (mul_nonneg hr0 t.2.1) ((mul_le_of_le_one_right hr0 t.2.2).trans_lt hr1) _ (hzt_re t)
    rw [norm_mul, re_inv_one_sub_mul_finH_replicate]
    exact mul_le_mul h1 h2 (norm_nonneg _) (inv_nonneg.mpr (hpos t).le)
  · have hp1 : ((p + 1 : ℕ+) : ℕ) = (p : ℕ) + 1 := rfl
    have hw_lt : cubeWeight (p :: ks) < w := by
      rw [← hw, cubeWeight_cons, cubeWeight_cons, hp1]; omega
    have hw_eq : w = cubeWeight (p :: ks) + 1 := by
      rw [← hw, cubeWeight_cons, cubeWeight_cons, hp1]; omega
    obtain ⟨hcont_r, hint_r⟩ := integral_re_one_cons_replicate hr1 (cubeWeight (p :: ks))
    rw [finH_cons_add_one p ks hz_slit]
    refine (norm_integral_le_integral_norm _).trans ((integral_mono
      (continuous_integrable (continuous_finH_mul_unitInterval (p :: ks) hz_slit).norm)
      (continuous_integrable hcont_r) fun t ↦ ?_).trans_eq (by rw [hint_r, ← hw_eq]))
    have h2 := ih _ hw_lt (p :: ks) rfl (r * (t : ℝ)) (mul_nonneg hr0 t.2.1)
      ((mul_le_of_le_one_right hr0 t.2.2).trans_lt hr1) _ (hzt_re t)
    have hnn := (finH_real_im_zero (List.replicate (cubeWeight (p :: ks)) 1)
      ((mul_le_of_le_one_right hr0 t.2.2).trans_lt hr1)).2
    rw [re_inv_one_sub_mul_finH_replicate]
    exact h2.trans (le_mul_of_one_le_left hnn
      ((one_le_inv₀ (hpos t)).mpr (by nlinarith [t.2.1, hr0])))

/-- For `0 < ε < 1` and `Re z ≤ 1 - ε`, `‖finH k z‖ ≤ ε⁻¹` uniformly in `k`. -/
theorem norm_finH_le_of_re_le_one_sub {k : List ℕ+} {z : ℂ} {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hz : z.re ≤ 1 - ε) : ‖finH k z‖ ≤ ε⁻¹ := by
  have hle := norm_finH_le_replicate_one_aux (cubeWeight k) k rfl (1 - ε) (by linarith)
    (by linarith) z hz
  rcases Nat.eq_zero_or_pos (cubeWeight k) with hw | hw
  · rw [hw, List.replicate_zero, finH_nil, Complex.one_re] at hle
    exact hle.trans ((one_le_inv₀ hε0).mpr hε1.le)
  · have hne : List.replicate (cubeWeight k) (1 : ℕ+) ≠ [] := by
      simp [List.replicate_eq_nil_iff, hw.ne']
    have hball : ((1 - ε : ℝ) : ℂ) ∈ unitDiscU := by
      rw [mem_unitDiscU_iff, Complex.norm_real, Real.norm_of_nonneg (by linarith)]; linarith
    have hsum_dom : Summable fun n : ℕ ↦ (1 - ε) ^ n :=
      summable_geometric_of_lt_one (by linarith) (by linarith)
    have hbound : ∀ n, ‖(coeffA (List.replicate (cubeWeight k) 1) n : ℂ) *
        ((1 - ε : ℝ) : ℂ) ^ n‖ ≤ (1 - ε) ^ n := fun n ↦ by
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (coeffA_nonneg _ _),
        Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      exact mul_le_of_le_one_left (pow_nonneg (by linarith) _) (coeffA_le_one _ _)
    have hsum_term := hsum_dom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbound
    refine hle.trans ((Complex.re_le_norm _).trans ?_)
    rw [finH_eq_tsum_ball hne hball]
    calc ‖∑' n, (coeffA (List.replicate (cubeWeight k) 1) n : ℂ) * ((1 - ε : ℝ) : ℂ) ^ n‖
        ≤ ∑' n, ‖(coeffA (List.replicate (cubeWeight k) 1) n : ℂ) * ((1 - ε : ℝ) : ℂ) ^ n‖ :=
          norm_tsum_le_tsum_norm hsum_term
      _ ≤ ∑' n, (1 - ε) ^ n := hsum_term.tsum_le_tsum hbound hsum_dom
      _ = ε⁻¹ := by rw [tsum_geometric_of_lt_one (by linarith) (by linarith)]; ring_nf

/-- Every family `i ↦ finH (seq i)` is locally bounded on the left half-plane `halfPlaneD`. -/
theorem isLocallyBoundedOn_finH_halfPlaneD {ι : Type*} (seq : ι → List ℕ+) :
    TauCeti.IsLocallyBoundedOn (fun i ↦ finH (seq i)) halfPlaneD := by
  rw [TauCeti.isLocallyBoundedOn_def]
  intro K hKsub hKcpt
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact ⟨1, fun _ _ h ↦ h.elim⟩
  · obtain ⟨z₀, hz₀_mem, hz₀_max⟩ := hKcpt.exists_isMaxOn hKne Complex.continuous_re.continuousOn
    have hz₀_lt : z₀.re < 1 := mem_halfPlaneD_iff.mp (hKsub hz₀_mem)
    refine ⟨(min (1 / 2) (1 - z₀.re))⁻¹, fun i z hz ↦ norm_finH_le_of_re_le_one_sub
      (lt_min (by norm_num) (by linarith)) ((min_le_left _ _).trans_lt (by norm_num)) ?_⟩
    have hzre : z.re ≤ z₀.re := hz₀_max hz
    linarith [hzre, min_le_right (1 / 2 : ℝ) (1 - z₀.re)]

private lemma isPreconnected_halfPlaneD : IsPreconnected halfPlaneD := by
  have hconv : Convex ℝ halfPlaneD := fun x hx y hy a b ha hb hab ↦ by
    rw [mem_halfPlaneD_iff] at hx hy ⊢
    simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · simp only [zero_add] at hab; subst hab; simpa using hy
    · linarith [mul_lt_mul_of_pos_left hx ha_pos, mul_le_of_le_one_right hb hy.le]
  exact hconv.isPreconnected

private lemma accPt_zero_unitDiscU : AccPt (0 : ℂ) (𝓟 unitDiscU) := by
  rw [accPt_principal_iff_nhdsWithin]
  have ht0 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 (0 : ℝ)) :=
    (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (2 : ℝ))))
  have hev : ∀ n : ℕ, ((1 / ((n : ℝ) + 2) : ℝ) : ℂ) ∈ unitDiscU \ {(0 : ℂ)} := fun n ↦ ⟨by
    rw [mem_unitDiscU_iff, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      div_lt_one (by positivity)]; linarith,
    by simp only [Set.mem_singleton_iff, Complex.ofReal_eq_zero]; positivity⟩
  exact (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    (by simpa [Function.comp_def] using Complex.continuous_ofReal.continuousAt.tendsto.comp ht0)
    (Eventually.of_forall hev)).neBot

private lemma tendsto_finH_tsum_of_tendsto_coeffA (seq : ℕ → List ℕ+) (hseq : ∀ r, seq r ≠ [])
    (c : ℕ → ℝ) (ht : ∀ n, Tendsto (fun r ↦ coeffA (seq r) n) atTop (𝓝 (c n)))
    {z : ℂ} (hz : z ∈ unitDiscU) :
    Tendsto (fun r ↦ finH (seq r) z) atTop (𝓝 (∑' n : ℕ, (c n : ℂ) * z ^ n)) := by
  simp_rw [fun r ↦ finH_eq_tsum_ball (hseq r) hz]
  refine tendsto_tsum_of_dominated_convergence
    (summable_geometric_of_lt_one (norm_nonneg z) (mem_unitDiscU_iff.mp hz))
    (fun n ↦ (Complex.continuous_ofReal.continuousAt.tendsto.comp (ht n)).mul tendsto_const_nhds)
    (Eventually.of_forall fun r n ↦ ?_)
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (coeffA_nonneg _ _)]
  exact mul_le_of_le_one_left (pow_nonneg (norm_nonneg _) _) (coeffA_le_one _ _)

/-- Prefix functions `finH (infPrefix k (r + 1))` converge locally uniformly on `halfPlaneD` to
`infH k`. -/
theorem tendstoLocallyUniformlyOn_finH_infPrefix_halfPlaneD (k : ℕ → ℕ+) :
    TendstoLocallyUniformlyOn (fun r ↦ finH (infPrefix k (r + 1))) (infH k) atTop halfPlaneD := by
  obtain ⟨_, _, hconv⟩ := TauCeti.vitali isOpen_halfPlaneD isPreconnected_halfPlaneD
    (fun r ↦ (differentiableOn_finH_slitOne _).mono halfPlaneD_subset_slitOne)
    (isLocallyBoundedOn_finH_halfPlaneD fun r ↦ infPrefix k (r + 1)) unitDiscU_subset_halfPlaneD
    (mem_halfPlaneD_iff.mpr (by simp)) accPt_zero_unitDiscU
    (fun z hz ↦ ⟨_, tendsto_finH_tsum_of_tendsto_coeffA (fun r ↦ infPrefix k (r + 1))
      (infPrefix_succ_ne_nil k) (infCoeffA k) (tendsto_coeffA_infPrefix k) hz⟩)
  exact hconv.congr_right fun z hz ↦ by
    have hne1 : z ≠ 1 := fun h ↦ by subst h; simp at hz
    rw [infH_of_ne_one k hne1]; exact (hconv.tendsto_at hz).limUnder_eq.symm

/-- For every infinite index `k`, `infH k` is complex-differentiable on `halfPlaneD`. -/
theorem differentiableOn_infH_halfPlaneD (k : ℕ → ℕ+) : DifferentiableOn ℂ (infH k) halfPlaneD :=
  (tendstoLocallyUniformlyOn_finH_infPrefix_halfPlaneD k).differentiableOn
    (Eventually.of_forall fun _ ↦
      (differentiableOn_finH_slitOne _).mono halfPlaneD_subset_slitOne)
    isOpen_halfPlaneD

/-- For every infinite index `k`, `infH k` is analytic on `halfPlaneD`. -/
theorem analyticOnNhd_infH_halfPlaneD (k : ℕ → ℕ+) : AnalyticOnNhd ℂ (infH k) halfPlaneD :=
  (Complex.analyticOnNhd_iff_differentiableOn isOpen_halfPlaneD).2
    (differentiableOn_infH_halfPlaneD k)

/-- On `unitDiscU`, `∑' n, (infCoeffA k n : ℂ) * z ^ n` has sum `infH k z`. -/
theorem hasSum_infH_ball (k : ℕ → ℕ+) {z : ℂ} (hz : z ∈ unitDiscU) :
    HasSum (fun n : ℕ ↦ (infCoeffA k n : ℂ) * z ^ n) (infH k z) := by
  have hval := tendsto_nhds_unique
    ((tendstoLocallyUniformlyOn_finH_infPrefix_halfPlaneD k).tendsto_at
      (unitDiscU_subset_halfPlaneD hz))
    (tendsto_finH_tsum_of_tendsto_coeffA (fun r ↦ infPrefix k (r + 1))
      (infPrefix_succ_ne_nil k) (infCoeffA k) (tendsto_coeffA_infPrefix k) hz)
  have hsum : Summable fun n : ℕ ↦ (infCoeffA k n : ℂ) * z ^ n :=
    ((summable_geometric_of_lt_one (norm_nonneg z) (mem_unitDiscU_iff.mp hz)).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) fun n ↦ by
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (infCoeffA_pos k n).le]
        exact mul_le_of_le_one_left (pow_nonneg (norm_nonneg _) _) (infCoeffA_le_one k n)).of_norm
  rw [hval]; exact hsum.hasSum

/-- On `unitDiscU`, `infH k z` equals the power series `∑' n, (infCoeffA k n : ℂ) * z ^ n`. -/
theorem infH_eq_tsum_ball (k : ℕ → ℕ+) {z : ℂ} (hz : z ∈ unitDiscU) :
    infH k z = ∑' n : ℕ, (infCoeffA k n : ℂ) * z ^ n := (hasSum_infH_ball k hz).tsum_eq.symm

/-- When `2 ≤ k 0`, the prefix multiple zeta-star values are monotone in the prefix length. -/
theorem monotone_multipleZetaStar_infPrefix (k : ℕ → ℕ+) (hk0 : 2 ≤ (k 0 : ℕ)) :
    Monotone (fun r ↦ MultipleZeta.multipleZetaStar ((infPrefix k (r + 1)).map PNat.val)) := by
  refine monotone_nat_of_le_succ fun r ↦ ?_
  have hle (N : ℕ) : MultipleZeta.unsignedHarmonicStar N ((infPrefix k (r + 1)).map PNat.val) ≤
      MultipleZeta.unsignedHarmonicStar N ((infPrefix k (r + 2)).map PNat.val) := by
    rw [← partialStarSum_one_eq_unsignedHarmonicStar (infPrefix_succ_ne_nil k r) N,
      ← partialStarSum_one_eq_unsignedHarmonicStar (infPrefix_succ_ne_nil k (r + 1)) N]
    simp only [partialStarSum_def, one_pow, mul_one, Complex.re_sum, Complex.ofReal_re]
    exact Finset.sum_le_sum fun n _ ↦ by
      conv_rhs => rw [infPrefix_succ]
      exact coeffA_le_append_singleton (infPrefix_succ_ne_nil k r) (k (r + 1)) n
  have hhead (m : ℕ) : 2 ≤ ((infPrefix k (m + 1)).head (infPrefix_succ_ne_nil k m) : ℕ) := by
    simp [infPrefix_def, hk0]
  exact le_of_tendsto_of_tendsto'
    (MultipleZeta.tendsto_unsignedHarmonicStar (pnat_map_ge_one _)
      (pnat_map_head_ge_two (infPrefix_succ_ne_nil k r) (hhead r)))
    (MultipleZeta.tendsto_unsignedHarmonicStar (pnat_map_ge_one _)
      (pnat_map_head_ge_two (infPrefix_succ_ne_nil k (r + 1)) (hhead (r + 1)))) hle

private lemma unsignedHarmonicStar_append_add_one_le (p : List ℕ+) (q : ℕ+) (tail : List ℕ+)
    (N : ℕ) :
    MultipleZeta.unsignedHarmonicStar N ((p ++ (q + 1) :: tail).map PNat.val) ≤
      MultipleZeta.unsignedHarmonicStar N ((p ++ [q]).map PNat.val) := by
  induction p generalizing N with
  | nil =>
    rw [List.nil_append, List.nil_append,
      ← partialStarSum_one_eq_unsignedHarmonicStar (List.cons_ne_nil _ _) N,
      ← partialStarSum_one_eq_unsignedHarmonicStar (List.cons_ne_nil _ _) N]
    simp only [partialStarSum_def, one_pow, mul_one, Complex.re_sum, Complex.ofReal_re]
    refine Finset.sum_le_sum fun n _ ↦ ?_
    rw [coeffA_cons, coeffA_singleton]
    have hsum : (∑ m : MultipleZeta.BoundedAntitone tail.length n,
        ∏ i : Fin tail.length, 1 / (((m.1 i : ℕ) + 1 : ℝ) ^ (tail[i] : ℕ))) ≤ (n + 1 : ℝ) :=
      (sum_boundedAntitone_le_nestedHarmonicS (fun i ↦ tail[i]) n).trans
        (by exact_mod_cast nestedHarmonicS_le_self tail.length (n + 1))
    calc (1 / ((n + 1 : ℝ) ^ ((q + 1 : ℕ+) : ℕ))) * _
        ≤ (1 / ((n + 1 : ℝ) ^ ((q : ℕ) + 1))) * (n + 1 : ℝ) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = 1 / ((n + 1 : ℝ) ^ (q : ℕ)) := by rw [pow_succ]; field_simp
  | cons _ _ ih =>
    induction N with
    | zero =>
      simp only [List.cons_append, List.map_cons]
      rw [MultipleZeta.unsignedHarmonicStar_zero_of_ne_nil (List.cons_ne_nil _ _),
        MultipleZeta.unsignedHarmonicStar_zero_of_ne_nil (List.cons_ne_nil _ _)]
    | succ N ihN =>
      simp only [List.cons_append, List.map_cons]
      rw [MultipleZeta.unsignedHarmonicStar_cons (Nat.succ_pos N),
        MultipleZeta.unsignedHarmonicStar_cons (Nat.succ_pos N)]
      exact add_le_add ihN (mul_le_mul_of_nonneg_left (ih (N + 1)) (by positivity))

private lemma infPrefix_eq_split (k : ℕ → ℕ+) (s r : ℕ) (hsr : s + 1 ≤ r) (q : ℕ+)
    (hq : k (s + 1) = q + 1) :
    infPrefix k (r + 1) =
      infPrefix k (s + 1) ++ (q + 1) :: List.ofFn fun i : Fin (r - (s + 1)) ↦ k (s + 2 + i) := by
  refine List.ext_getElem (by simp; omega) fun i _ _ ↦ ?_
  rw [infPrefix_getElem]
  rcases lt_or_ge i (s + 1) with his | hsi
  · rw [List.getElem_append_left (by simp [his]), infPrefix_getElem]
  · rw [List.getElem_append_right (by simp [hsi])]
    by_cases h0 : i - (s + 1) = 0
    · simp [show i = s + 1 by omega, hq]
    · obtain ⟨d, hd⟩ : ∃ d, i - (s + 1) = d + 1 := Nat.exists_eq_succ_of_ne_zero h0
      simp [hd]; congr 1; omega

/-- On `admInfSet`, prefix multiple zeta-star values converge to a real limit `L > 1` matching
`infH k 1`. -/
theorem tendsto_multipleZetaStar_infPrefix_of_mem_admInfSet {k : ℕ → ℕ+} (hk : k ∈ admInfSet) :
    ∃ L : ℝ, 1 < L ∧
      Tendsto (fun r ↦ MultipleZeta.multipleZetaStar ((infPrefix k (r + 1)).map PNat.val))
        atTop (𝓝 L) ∧ infH k 1 = (L : ℂ) := by
  rw [mem_admInfSet_iff] at hk; obtain ⟨hk0, hkne⟩ := hk
  have hmono := monotone_multipleZetaStar_infPrefix k hk0
  have hbdd : BddAbove
      (Set.range fun r ↦ MultipleZeta.multipleZetaStar ((infPrefix k (r + 1)).map PNat.val)) := by
    rcases lt_or_eq_of_le hk0 with hk3 | hk2
    · refine ⟨∑' n : ℕ, 1 / (n + 1 : ℝ) ^ 2, ?_⟩
      rintro _ ⟨r, rfl⟩
      refine le_of_tendsto (MultipleZeta.tendsto_unsignedHarmonicStar (pnat_map_ge_one _)
        (pnat_map_head_ge_two (infPrefix_succ_ne_nil k r) (by simp [infPrefix_def, hk0])))
        (Eventually.of_forall fun N ↦ ?_)
      rw [← partialStarSum_one_eq_unsignedHarmonicStar (infPrefix_succ_ne_nil k r) N]
      simp only [partialStarSum_def, one_pow, mul_one, Complex.re_sum, Complex.ofReal_re]
      have hsum2 : Summable (fun n : ℕ ↦ 1 / (n + 1 : ℝ) ^ 2) := by
        simpa [one_div, Function.comp_def, Nat.cast_add, Nat.cast_one] using
          (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).comp_injective
            (add_left_injective 1)
      refine (Finset.sum_le_sum fun n _ ↦ ?_).trans
        (hsum2.sum_le_tsum (Finset.range N) fun n _ ↦ by positivity)
      have hpre : infPrefix k (r + 1) = k 0 :: List.ofFn (fun i : Fin r ↦ k (i + 1)) :=
        List.ext_getElem (by simp) fun i _ _ ↦ by cases i <;> simp
      rw [hpre, coeffA_cons]
      have hsub := (sum_boundedAntitone_le_nestedHarmonicS
        (fun i : Fin (List.ofFn fun j : Fin r ↦ k (j + 1)).length ↦
          (List.ofFn fun j : Fin r ↦ k (j + 1))[i]) n).trans
        (by exact_mod_cast nestedHarmonicS_le_self _ (n + 1))
      refine (mul_le_mul_of_nonneg_left hsub (by positivity)).trans ?_
      rw [one_div_mul_eq_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
      push_cast; rw [← pow_succ']; exact pow_le_pow_right₀ (by exact_mod_cast Nat.succ_pos n) hk3
    · have hne : ∃ s : ℕ, 2 ≤ (k (s + 1) : ℕ) := by
        by_contra h; refine hkne (funext fun j ↦ ?_)
        cases j with
        | zero => rw [twoOnesInf_zero]; exact Subtype.ext hk2.symm
        | succ s => rw [twoOnesInf_succ]; exact Subtype.ext (le_antisymm
            (Nat.lt_succ_iff.mp (not_le.mp fun hge ↦ h ⟨s, hge⟩)) (k (s + 1)).pos)
      obtain ⟨s, hs2⟩ := hne
      let p : List ℕ+ := infPrefix k (s + 1)
      obtain ⟨q, hq1⟩ : ∃ q : ℕ+, k (s + 1) = q + 1 :=
        ⟨⟨(k (s + 1) : ℕ) - 1, Nat.sub_pos_of_lt (Nat.one_lt_two.trans_le hs2)⟩,
          Subtype.ext (Nat.sub_add_cancel (by omega : 1 ≤ (k (s + 1) : ℕ))).symm⟩
      have hhead_pq : 2 ≤ ((p ++ [q]).head (by simp) : ℕ) := by
        have h0 : (p ++ [q])[0]'(by simp) = k 0 := by simp [p, List.getElem_append_left]
        rw [List.head_eq_getElem, h0]; exact hk0
      refine ⟨MultipleZeta.multipleZetaStar ((p ++ [q]).map PNat.val), ?_⟩
      rintro _ ⟨r, rfl⟩
      have hle_split (m : ℕ) (hm : s + 1 ≤ m) :
          MultipleZeta.multipleZetaStar ((infPrefix k (m + 1)).map PNat.val) ≤
            MultipleZeta.multipleZetaStar ((p ++ [q]).map PNat.val) := by
        refine le_of_tendsto_of_tendsto'
          (MultipleZeta.tendsto_unsignedHarmonicStar (pnat_map_ge_one _) (pnat_map_head_ge_two
            (infPrefix_succ_ne_nil k m) (by simp [infPrefix_def, hk0])))
          (MultipleZeta.tendsto_unsignedHarmonicStar (pnat_map_ge_one _)
            (pnat_map_head_ge_two (by simp) hhead_pq)) fun N ↦ ?_
        rw [infPrefix_eq_split k s m hm q hq1]
        exact unsignedHarmonicStar_append_add_one_le p q _ N
      rcases le_or_gt (s + 1) r with hsr | hrs
      · exact hle_split r hsr
      · exact (hmono hrs.le).trans (hle_split (s + 1) le_rfl)
  let L := ⨆ r, MultipleZeta.multipleZetaStar ((infPrefix k (r + 1)).map PNat.val)
  have hconv := tendsto_atTop_ciSup hmono hbdd
  have hgt1 : 1 < L := by
    have hsum : Summable (fun n : ℕ ↦ 1 / ((n + 1 : ℝ) ^ (k 0 : ℕ))) := by
      simpa [one_div, Function.comp_def, Nat.cast_add, Nat.cast_one] using
        (Real.summable_one_div_nat_pow.mpr hk0).comp_injective (add_left_injective 1)
    have hpair : 1 < MultipleZeta.multipleZetaStar [(k 0 : ℕ)] := by
      rw [MultipleZeta.multipleZetaStar_singleton]
      have hle := hsum.sum_le_tsum (Finset.range 2) fun n _ ↦ by positivity
      rw [Finset.sum_range_succ, Finset.sum_range_one] at hle
      have h0 : 1 / (((0 : ℕ) + 1 : ℝ) ^ (k 0 : ℕ)) = 1 := by simp
      linarith [h0, show (0 : ℝ) < 1 / (((1 : ℕ) + 1 : ℝ) ^ (k 0 : ℕ)) by positivity]
    have hpre0 : (infPrefix k (0 + 1)).map PNat.val = [(k 0 : ℕ)] := by simp [infPrefix_def]
    exact hpair.trans_le (le_trans (by rw [hpre0]) (le_ciSup hbdd 0))
  refine ⟨L, hgt1, hconv, ?_⟩; rw [infH_one, hconv.limUnder_eq]

/-- For an admissible infinite index `k ∈ admInfSet`, `1 < (infH k 1).re`. -/
theorem one_lt_infH_one_of_mem_admInfSet {k : ℕ → ℕ+} (hk : k ∈ admInfSet) :
    1 < (infH k 1).re := by
  obtain ⟨L, hL, _, hinf⟩ := tendsto_multipleZetaStar_infPrefix_of_mem_admInfSet hk
  rw [hinf, Complex.ofReal_re]; exact hL

/-- When a nonempty finite index `k` begins with `1`, `partialStarSum k 1` diverges to `+∞`. -/
theorem tendsto_partialStarSum_one_atTop_of_head_eq_one {k : List ℕ+} (hk : k ≠ [])
    (hk1 : k.head hk = 1) : Tendsto (fun N ↦ (partialStarSum k 1 N).re) atTop atTop := by
  rcases k with _ | ⟨k₁, ks⟩
  · exact (hk rfl).elim
  · simp only [List.head_cons] at hk1; subst hk1
    have hge (N : ℕ) : Real.log ((N : ℝ) + 1) ≤ (partialStarSum (1 :: ks) 1 N).re := by
      refine (show Real.log ((N : ℝ) + 1) ≤ (harmonic N : ℝ) by
        simpa using log_add_one_le_harmonic N).trans ?_
      simp only [harmonic, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast,
        partialStarSum_def, one_pow, mul_one, Complex.re_sum, Complex.ofReal_re]
      refine Finset.sum_le_sum fun n _ ↦ ?_
      have h1 : 1 / ((n : ℝ) + 1) ≤ coeffA (1 :: ks) n := by
        rw [coeffA_cons, show ((1 : ℕ+) : ℕ) = 1 from rfl, pow_one]
        refine le_mul_of_one_le_right (by positivity) ?_
        let u₀ : MultipleZeta.BoundedAntitone ks.length n :=
          ⟨fun _ ↦ ⟨0, Nat.zero_lt_succ n⟩, antitone_const⟩
        exact le_trans (by simp [u₀] : (1 : ℝ) ≤ _) (Finset.single_le_sum
          (f := fun u : MultipleZeta.BoundedAntitone ks.length n ↦
            ∏ i : Fin ks.length, 1 / (((u.1 i : ℕ) + 1 : ℝ) ^ (ks[i] : ℕ)))
          (fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ by positivity) (Finset.mem_univ u₀))
      simpa [one_div] using h1
    exact tendsto_atTop_mono hge (Real.tendsto_log_atTop.comp
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))

/-- For `twoOnesInf`, the prefix multiple zeta-star values diverge to `+∞`. -/
theorem tendsto_multipleZetaStar_twoOnesInf_atTop :
    Tendsto (fun r ↦ MultipleZeta.multipleZetaStar ((infPrefix twoOnesInf (r + 1)).map PNat.val))
      atTop atTop := by
  rw [tendsto_atTop_atTop]; intro B
  obtain ⟨M, hM⟩ := (tendsto_atTop_atTop.mp (Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))) (B + 1)
  have hharm : B + 1 ≤ ∑ n ∈ Finset.range M, (1 / (n + 1 : ℝ)) :=
    (hM M le_rfl).trans ((show Real.log ((M : ℝ) + 1) ≤ (harmonic M : ℝ) by
      simpa using log_add_one_le_harmonic M).trans_eq (by simp [harmonic, one_div]))
  have hlim_sum : Tendsto (fun r ↦ ∑ n ∈ Finset.range M,
      nestedHarmonicS r (n + 1) / (n + 1 : ℝ) ^ 2) atTop
      (𝓝 (∑ n ∈ Finset.range M, (1 / (n + 1 : ℝ)))) := by
    refine tendsto_finsetSum _ fun n _ ↦ ?_
    have hnh : Tendsto (fun r ↦ nestedHarmonicS r (n + 1)) atTop (𝓝 ((n + 1 : ℕ) : ℝ)) := by
      rw [← tendsto_add_atTop_iff_nat 1]; exact tendsto_nestedHarmonicS (Nat.succ_pos n)
    have heq : ((n + 1 : ℕ) : ℝ) / (n + 1 : ℝ) ^ 2 = 1 / (n + 1 : ℝ) := by push_cast; field_simp
    rw [← heq]; exact hnh.div_const ((n + 1 : ℝ) ^ 2)
  obtain ⟨R, hR⟩ := eventually_atTop.mp
    (hlim_sum.eventually (Ioi_mem_nhds (by linarith : B < ∑ n ∈ Finset.range M, 1 / (n + 1 : ℝ))))
  refine ⟨R, fun r hr ↦ ?_⟩
  have hpre : (infPrefix twoOnesInf (r + 1)).map PNat.val = (1 + 1) :: List.replicate r 1 :=
    List.ext_getElem (by simp) fun i _ _ ↦ by
      cases i with | zero => simp | succ _ => simp [List.getElem_replicate]
  rw [hpre, MultipleZeta.multipleZetaStar_cons_replicate_eq 1 r]
  have hterm (n : ℕ) : nestedHarmonicS r (n + 1) / (n + 1 : ℝ) ^ 2 =
      MultipleZeta.boundedAntitoneSum n r / (n + 1 : ℝ) ^ 1 := by
    rw [nestedHarmonicS_eq_mul_boundedAntitoneSum, pow_one, sq,
      mul_div_mul_left _ _ (by positivity)]
  have hgt := hR r hr; simp_rw [hterm] at hgt
  exact hgt.le.trans ((MultipleZeta.summable_boundedAntitoneSum_div_pow
    (by decide : 1 ≤ 1) r).sum_le_tsum (Finset.range M) fun n _ ↦
      div_nonneg (MultipleZeta.boundedAntitoneSum_nonneg n r) (by positivity))

end PropositionExi

/-! ### Special Locally Uniform Limits (`Proposition speciallimits`) -/

section PropositionSpeciallimits

/-- Pointwise convergence on `unitDiscU` to a holomorphic map on `halfPlaneD` upgrades to locally
uniform convergence on `halfPlaneD`. -/
theorem tendstoLocallyUniformlyOn_halfPlaneD_of_tendsto_ball {seq : ℕ → List ℕ+} {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g halfPlaneD)
    (hpoint : ∀ z ∈ unitDiscU, Tendsto (fun r ↦ finH (seq r) z) atTop (𝓝 (g z))) :
    TendstoLocallyUniformlyOn (fun r ↦ finH (seq r)) g atTop halfPlaneD := by
  obtain ⟨q, hq, hAq, hconv⟩ := TauCeti.vitali_of_tendsto isOpen_halfPlaneD
    isPreconnected_halfPlaneD
    (fun r ↦ (differentiableOn_finH_slitOne (seq r)).mono halfPlaneD_subset_slitOne)
    (isLocallyBoundedOn_finH_halfPlaneD seq) unitDiscU_subset_halfPlaneD
    (mem_halfPlaneD_iff.mpr (by simp)) accPt_zero_unitDiscU hpoint
  exact hconv.congr_right
    ((hq.analyticOnNhd isOpen_halfPlaneD).eqOn_of_preconnected_of_frequently_eq
      (hg.analyticOnNhd isOpen_halfPlaneD) isPreconnected_halfPlaneD
      (mem_halfPlaneD_iff.mpr (by simp))
      ((accPt_iff_frequently_nhdsNE.mp accPt_zero_unitDiscU).mono fun z hz ↦ hAq hz))

private lemma tendstoLocallyUniformlyOn_halfPlaneD_of_tendsto_coeffA
    (seq : ℕ → List ℕ+) (hseq : ∀ r, seq r ≠ []) (g : ℂ → ℂ)
    (hg : DifferentiableOn ℂ g halfPlaneD) (c : ℕ → ℝ)
    (ht : ∀ n, Tendsto (fun r ↦ coeffA (seq r) n) atTop (𝓝 (c n)))
    (hg_sum : ∀ z ∈ unitDiscU, g z = ∑' n : ℕ, (c n : ℂ) * z ^ n) :
    TendstoLocallyUniformlyOn (fun r ↦ finH (seq r)) g atTop halfPlaneD :=
  tendstoLocallyUniformlyOn_halfPlaneD_of_tendsto_ball hg fun z hz ↦ by
    rw [hg_sum z hz]; exact tendsto_finH_tsum_of_tendsto_coeffA seq hseq c ht hz

private lemma tendsto_coeffA_replicate_one (n : ℕ) :
    Tendsto (fun r ↦ coeffA (List.replicate (r + 1) 1) n) atTop (𝓝 1) := by
  have heq : (fun r ↦ coeffA (List.replicate (r + 1) 1) n) =
      fun r ↦ nestedHarmonicS r (n + 1) / (n + 1 : ℝ) := funext fun r ↦ by
    rw [coeffA_replicate_one, nestedHarmonicS_eq_mul_boundedAntitoneSum]
    have hn : (n + 1 : ℝ) ≠ 0 := by positivity
    field_simp
  have hnh : Tendsto (fun r ↦ nestedHarmonicS r (n + 1)) atTop (𝓝 ((n + 1 : ℕ) : ℝ)) := by
    rw [← tendsto_add_atTop_iff_nat 1]; exact tendsto_nestedHarmonicS (Nat.succ_pos n)
  have hdiv : ((n + 1 : ℕ) : ℝ) / (n + 1 : ℝ) = 1 := by push_cast; field_simp
  rw [heq]; simpa only [hdiv] using hnh.div_const (n + 1 : ℝ)

/-- As `r → ∞`, `finH (List.replicate (r + 1) 1)` converges locally uniformly on `halfPlaneD` to
`z ↦ (1 - z)⁻¹`. -/
theorem tendstoLocallyUniformlyOn_finH_replicate_one_halfPlaneD :
    TendstoLocallyUniformlyOn (fun r ↦ finH (List.replicate (r + 1) 1))
      (fun z ↦ (1 - z)⁻¹) atTop halfPlaneD := by
  have hdiff : DifferentiableOn ℂ (fun z : ℂ ↦ (1 - z)⁻¹) halfPlaneD := fun z hz ↦ by
    have hne : 1 - z ≠ 0 := sub_ne_zero.mpr fun h ↦ by
      have := congrArg Complex.re h; simp only [Complex.one_re] at this
      linarith [mem_halfPlaneD_iff.mp hz]
    exact ((differentiableAt_id.const_sub 1).inv hne).differentiableWithinAt
  exact tendstoLocallyUniformlyOn_halfPlaneD_of_tendsto_coeffA
    (fun r ↦ List.replicate (r + 1) 1) (fun _ ↦ by simp) (fun z ↦ (1 - z)⁻¹) hdiff
    (fun _ ↦ 1) tendsto_coeffA_replicate_one fun z hz ↦ by
      simp [← (hasSum_geometric_of_norm_lt_one (mem_unitDiscU_iff.mp hz)).tsum_eq]

private lemma tendsto_coeffA_cons_of_tendsto {ι : Type*} {l : Filter ι} (a : ℕ+)
    (f : ι → List ℕ+) (hf : ∀ i, f i ≠ []) (g : List ℕ+) (hg : g ≠ [])
    (ht : ∀ n, Tendsto (fun i ↦ coeffA (f i) n) l (𝓝 (coeffA g n))) :
    ∀ n, Tendsto (fun i ↦ coeffA (a :: f i) n) l (𝓝 (coeffA (a :: g) n)) := by
  induction a using pnat_induction with
  | h1 =>
    intro n; simp_rw [fun i ↦ coeffA_one_cons (hf i) n, coeffA_one_cons hg n]
    exact tendsto_const_nhds.mul (tendsto_finsetSum _ fun j _ ↦ ht j)
  | hsucc p ih =>
    intro n; simp_rw [coeffA_cons_add_one]; exact tendsto_const_nhds.mul (ih n)

/-- Coefficient limit corresponding to incrementing the last entry and appending `r` ones. -/
theorem tendsto_coeffA_tail_ones (p : List ℕ+) (k_last : ℕ+) (n : ℕ) :
    Tendsto (fun r ↦ coeffA (p ++ [k_last + 1] ++ List.replicate r 1) n) atTop
      (𝓝 (coeffA (p ++ [k_last]) n)) := by
  induction p generalizing n with
  | nil =>
    simp only [List.nil_append, List.singleton_append]
    have heq : (fun r ↦ coeffA ((k_last + 1) :: List.replicate r 1) n) =
        fun r ↦ (1 / (n + 1 : ℝ) ^ ((k_last : ℕ) + 1)) * nestedHarmonicS r (n + 1) :=
      funext fun r ↦ by
        rw [coeffA_cons, nestedHarmonicS_succ,
          show ((k_last + 1 : ℕ+) : ℕ) = (k_last : ℕ) + 1 from rfl]
        exact congrArg _ (sum_boundedAntitone_congr List.length_replicate
          (fun i x ↦ 1 / ((x + 1 : ℝ) ^ ((List.replicate r (1 : ℕ+))[i] : ℕ)))
          (fun _ x ↦ 1 / (x + 1 : ℝ)) fun i _ ↦ by simp [List.getElem_replicate])
    have hnh : Tendsto (fun r ↦ nestedHarmonicS r (n + 1)) atTop (𝓝 ((n + 1 : ℕ) : ℝ)) := by
      rw [← tendsto_add_atTop_iff_nat 1]; exact tendsto_nestedHarmonicS (Nat.succ_pos n)
    have hlim : (1 / (n + 1 : ℝ) ^ ((k_last : ℕ) + 1)) * ((n + 1 : ℕ) : ℝ) =
        1 / (n + 1 : ℝ) ^ (k_last : ℕ) := by push_cast; rw [pow_succ]; field_simp
    rw [heq, coeffA_singleton, ← hlim]; exact tendsto_const_nhds.mul hnh
  | cons a ps ih =>
    simp only [List.cons_append, List.append_assoc]
    exact tendsto_coeffA_cons_of_tendsto a (fun r ↦ ps ++ (k_last + 1) :: List.replicate r 1)
      (fun r ↦ by simp) (ps ++ [k_last]) (by simp)
      (fun m ↦ by simpa only [List.append_assoc, List.singleton_append] using ih m) n

/-- As `r → ∞`, `finH (p ++ [k_last + 1] ++ List.replicate r 1)` converges locally uniformly on
`halfPlaneD` to `finH (p ++ [k_last])`. -/
theorem tendstoLocallyUniformlyOn_finH_tail_ones_halfPlaneD (p : List ℕ+) (k_last : ℕ+) :
    TendstoLocallyUniformlyOn (fun r ↦ finH (p ++ [k_last + 1] ++ List.replicate r 1))
      (finH (p ++ [k_last])) atTop halfPlaneD :=
  tendstoLocallyUniformlyOn_halfPlaneD_of_tendsto_coeffA
    (fun r ↦ p ++ [k_last + 1] ++ List.replicate r 1) (fun _ ↦ by simp)
    (finH (p ++ [k_last])) ((differentiableOn_finH_slitOne _).mono halfPlaneD_subset_slitOne)
    (coeffA (p ++ [k_last])) (tendsto_coeffA_tail_ones p k_last)
    fun _ hz ↦ finH_eq_tsum_ball (by simp) hz

private lemma tendsto_coeffA_cons_append_singleton (ps : List ℕ+) (a : ℕ+) (n : ℕ) :
    Tendsto (fun q : ℕ ↦ coeffA ((a :: ps) ++ [⟨q + 1, Nat.succ_pos q⟩]) n) atTop
      (𝓝 (coeffA (a :: ps) n)) := by
  induction ps generalizing a n with
  | nil =>
    have hpair (b q1 : ℕ+) : coeffA [b, q1] n =
        (1 / (n + 1 : ℝ) ^ (b : ℕ)) *
          ∑ j ∈ Finset.range (n + 1), ((j + 1 : ℝ)⁻¹) ^ (q1 : ℕ) := by
      induction b using pnat_induction with
      | h1 =>
        rw [coeffA_one_cons (List.cons_ne_nil q1 []) n]
        simp only [PNat.val_ofNat, pow_one]; congr 1
        exact Finset.sum_congr rfl fun j _ ↦ by rw [coeffA_singleton, one_div, ← inv_pow]
      | hsucc p ih =>
        rw [coeffA_cons_add_one, ih, ← mul_assoc]
        congr 1; rw [show ((p + 1 : ℕ+) : ℕ) = (p : ℕ) + 1 from rfl, pow_succ']; field_simp
    have heq : (fun q : ℕ ↦ coeffA ([a] ++ [⟨q + 1, Nat.succ_pos q⟩]) n) =
        fun q : ℕ ↦ (1 / (n + 1 : ℝ) ^ (a : ℕ)) *
          (1 + ∑ j ∈ Finset.Ico 1 (n + 1), ((j + 1 : ℝ)⁻¹) ^ (q + 1)) := funext fun q ↦ by
      rw [List.singleton_append, hpair a ⟨q + 1, Nat.succ_pos q⟩, Finset.range_eq_Ico,
        Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos n)]; simp
    have hsum0 : Tendsto (fun q : ℕ ↦ ∑ j ∈ Finset.Ico 1 (n + 1),
        ((j + 1 : ℝ)⁻¹) ^ (q + 1)) atTop (𝓝 0) := by
      rw [show (0 : ℝ) = ∑ _ ∈ Finset.Ico 1 (n + 1), (0 : ℝ) by simp]
      exact tendsto_finsetSum _ fun j hj ↦
        have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
          (inv_lt_one_of_one_lt₀ (by norm_cast; omega))).comp (tendsto_add_atTop_nat 1)
    rw [heq, coeffA_singleton]
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add hsum0).const_mul
      (1 / (n + 1 : ℝ) ^ (a : ℕ))
  | cons b ps' ih =>
    exact tendsto_coeffA_cons_of_tendsto a
      (fun q ↦ (b :: ps') ++ [⟨q + 1, Nat.succ_pos q⟩]) (fun _ ↦ by simp)
      (b :: ps') (List.cons_ne_nil _ _) (fun m ↦ ih b m) n

/-- As `q → ∞`, `coeffA (p ++ [q + 1]) n` converges to `coeffA p n`. -/
theorem tendsto_coeffA_append_singleton {p : List ℕ+} (hp : p ≠ []) (n : ℕ) :
    Tendsto (fun q : ℕ ↦ coeffA (p ++ [⟨q + 1, Nat.succ_pos q⟩]) n) atTop (𝓝 (coeffA p n)) := by
  rcases p with _ | ⟨a, ps⟩
  · exact (hp rfl).elim
  · exact tendsto_coeffA_cons_append_singleton ps a n

/-- Natural-indexed locally uniform convergence `finH (p ++ [q + 1]) → finH p` on `halfPlaneD`. -/
theorem tendstoLocallyUniformlyOn_finH_append_singleton_nat_halfPlaneD {p : List ℕ+}
    (hp : p ≠ []) :
    TendstoLocallyUniformlyOn (fun q : ℕ ↦ finH (p ++ [⟨q + 1, Nat.succ_pos q⟩]))
      (finH p) atTop halfPlaneD :=
  tendstoLocallyUniformlyOn_halfPlaneD_of_tendsto_coeffA
    (fun q ↦ p ++ [⟨q + 1, Nat.succ_pos q⟩]) (fun _ ↦ by simp)
    (finH p) ((differentiableOn_finH_slitOne p).mono halfPlaneD_subset_slitOne)
    (coeffA p) (tendsto_coeffA_append_singleton hp) fun _ hz ↦ finH_eq_tsum_ball hp hz

/-- As `q → ∞` in `ℕ+`, `finH (p ++ [q])` converges locally uniformly on `halfPlaneD` to
`finH p`. -/
theorem tendstoLocallyUniformlyOn_finH_append_singleton_halfPlaneD {p : List ℕ+}
    (hp : p ≠ []) :
    TendstoLocallyUniformlyOn (fun q : ℕ+ ↦ finH (p ++ [q])) (finH p) atTop halfPlaneD := by
  let φ : ℕ+ → ℕ := fun q ↦ (q : ℕ) - 1
  have hφ : Tendsto φ atTop atTop := tendsto_atTop_atTop.2 fun N ↦
    ⟨⟨N + 1, Nat.succ_pos N⟩, fun q hq ↦ by have : N + 1 ≤ (q : ℕ) := hq; simp [φ]; omega⟩
  intro u hu x hx
  obtain ⟨t, ht, H⟩ := tendstoLocallyUniformlyOn_finH_append_singleton_nat_halfPlaneD hp u hu x hx
  refine ⟨t, ht, (hφ.eventually H).mono fun q hq y hy ↦ ?_⟩
  have hq_eq : (⟨φ q + 1, Nat.succ_pos _⟩ : ℕ+) = q := Subtype.ext (Nat.sub_add_cancel q.2)
  simpa [hq_eq] using hq y hy

end PropositionSpeciallimits

/-! ### Uniform Tail Oscillation Estimates (`Lemma tailosc`) -/

section LemmaTailosc

/-- Appending any finite tail to a nonempty index `p` cannot decrease `coeffA`. -/
theorem coeffA_le_append {p : List ℕ+} (hp : p ≠ []) (tail : List ℕ+) (n : ℕ) :
    coeffA p n ≤ coeffA (p ++ tail) n := by
  induction tail generalizing p with
  | nil => simp
  | cons q qs ih =>
    rw [← List.singleton_append, ← List.append_assoc]
    exact (coeffA_le_append_singleton hp q n).trans (ih (by simp))

/-- Extending `p` by `tail` increases `coeffA p n` by at most
`1 - coeffA (List.replicate p.length 1) n`. -/
theorem coeffA_append_sub_le {p : List ℕ+} (hp : p ≠ []) (tail : List ℕ+) (n : ℕ) :
    coeffA (p ++ tail) n - coeffA p n ≤ 1 - coeffA (List.replicate p.length 1) n := by
  rcases p with _ | ⟨p₁, ps⟩
  · exact (hp rfl).elim
  · induction ps generalizing p₁ n with
    | nil =>
      rw [List.length_singleton, List.replicate_one, coeffA_singleton_one,
        List.singleton_append, coeffA_cons, coeffA_singleton]
      have hsum : (∑ m : MultipleZeta.BoundedAntitone tail.length n,
          ∏ i : Fin tail.length, 1 / (((m.1 i : ℕ) + 1 : ℝ) ^ (tail[i] : ℕ))) ≤ (n + 1 : ℝ) :=
        (sum_boundedAntitone_le_nestedHarmonicS (fun i ↦ tail[i]) n).trans
          (by exact_mod_cast nestedHarmonicS_le_self tail.length (n + 1))
      have hpow_ge : (n + 1 : ℝ) ≤ (n + 1 : ℝ) ^ (p₁ : ℕ) :=
        le_self_pow₀ (by exact_mod_cast Nat.succ_pos n) p₁.2.ne'
      have hn : (0 : ℝ) < n + 1 := by positivity
      calc (1 / ((n + 1 : ℝ) ^ (p₁ : ℕ))) * _ - 1 / ((n + 1 : ℝ) ^ (p₁ : ℕ))
          ≤ (1 / ((n + 1 : ℝ) ^ (p₁ : ℕ))) * (n + 1 : ℝ) - 1 / ((n + 1 : ℝ) ^ (p₁ : ℕ)) := by
            gcongr
        _ = (n : ℝ) * (1 / ((n + 1 : ℝ) ^ (p₁ : ℕ))) := by ring
        _ ≤ (n : ℝ) * (1 / (n + 1 : ℝ)) :=
            mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le hn hpow_ge) (by positivity)
        _ = 1 - 1 / (n + 1 : ℝ) := by field_simp; ring
    | cons p₂ ps' ih =>
      clear hp; induction p₁ using pnat_induction with
      | h1 =>
        rw [List.cons_append, coeffA_one_cons (by simp), coeffA_one_cons (List.cons_ne_nil _ _),
          List.length_cons, List.replicate_succ, coeffA_one_cons (by simp)]
        have hn : (n + 1 : ℝ) ≠ 0 := by positivity
        calc (1 / (n + 1 : ℝ)) * ∑ j ∈ Finset.range (n + 1), coeffA ((p₂ :: ps') ++ tail) j -
              (1 / (n + 1 : ℝ)) * ∑ j ∈ Finset.range (n + 1), coeffA (p₂ :: ps') j
            = (1 / (n + 1 : ℝ)) * ∑ j ∈ Finset.range (n + 1),
                (coeffA ((p₂ :: ps') ++ tail) j - coeffA (p₂ :: ps') j) := by
              rw [← mul_sub, ← Finset.sum_sub_distrib]
          _ ≤ (1 / (n + 1 : ℝ)) * ∑ j ∈ Finset.range (n + 1),
                (1 - coeffA (List.replicate (p₂ :: ps').length 1) j) :=
              mul_le_mul_of_nonneg_left
                (Finset.sum_le_sum fun j _ ↦ ih j p₂ (List.cons_ne_nil _ _)) (by positivity)
          _ = 1 - (1 / (n + 1 : ℝ)) *
                ∑ j ∈ Finset.range (n + 1), coeffA (List.replicate (p₂ :: ps').length 1) j := by
              rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
                mul_one, mul_sub]; push_cast; rw [one_div_mul_cancel hn]
      | hsucc b ihb =>
        rw [List.cons_append, coeffA_cons_add_one, coeffA_cons_add_one, ← mul_sub]
        have hnn : 0 ≤ coeffA ((b :: p₂ :: ps') ++ tail) n - coeffA (b :: p₂ :: ps') n :=
          sub_nonneg.mpr (coeffA_le_append (List.cons_ne_nil _ _) tail n)
        exact ((mul_le_of_le_one_left hnn ((div_le_one (by positivity)).2
          (by linarith [show (0 : ℝ) ≤ n from by positivity]))).trans ihb).trans_eq (by simp)

/-- Every finite prefix coefficient bounds the infinite limit coefficient from below. -/
theorem coeffA_prefix_le_infCoeffA (k : ℕ → ℕ+) (r n : ℕ) :
    coeffA (infPrefix k (r + 1)) n ≤ infCoeffA k n :=
  ge_of_tendsto (tendsto_coeffA_infPrefix k n)
    (eventually_atTop.mpr ⟨r, fun _ hs ↦ coeffA_prefix_monotone k n hs⟩)

/-- Gap `infCoeffA k n - coeffA (infPrefix k (r + 1)) n` is at most
`1 - coeffA (List.replicate (r + 1) 1) n`. -/
theorem infCoeffA_sub_coeffA_prefix_le (k : ℕ → ℕ+) (r n : ℕ) :
    infCoeffA k n - coeffA (infPrefix k (r + 1)) n ≤
      1 - coeffA (List.replicate (r + 1) 1) n := by
  refine le_of_tendsto ((tendsto_coeffA_infPrefix k n).sub_const _)
    (eventually_atTop.mpr ⟨r, fun s hs ↦ ?_⟩)
  let tail : List ℕ+ := List.ofFn fun i : Fin (s - r) ↦ k (r + 1 + i)
  have hpre : infPrefix k (s + 1) = infPrefix k (r + 1) ++ tail :=
    List.ext_getElem (by simp [tail]; omega) fun i _ _ ↦ by
      rw [infPrefix_getElem]; rcases lt_or_ge i (r + 1) with hir | hri
      · rw [List.getElem_append_left (by simp [hir]), infPrefix_getElem]
      · rw [List.getElem_append_right (by simp [hri])]; simp [tail]; congr 1; omega
  rw [hpre]; simpa using coeffA_append_sub_le (infPrefix_succ_ne_nil k r) tail n

/-- Indices sharing a prefix of length `r + 1` satisfy a uniform coefficient oscillation bound. -/
theorem abs_infCoeffA_sub_le_of_eqOn_prefix {k l : ℕ → ℕ+} {r : ℕ}
    (hkl : ∀ i ≤ r, k i = l i) (n : ℕ) :
    |infCoeffA k n - infCoeffA l n| ≤ 1 - coeffA (List.replicate (r + 1) 1) n := by
  have hpre : infPrefix k (r + 1) = infPrefix l (r + 1) :=
    List.ext_getElem (by simp) fun i hi _ ↦ by
      simp only [infPrefix_length] at hi; simp [infPrefix_getElem, hkl i (Nat.le_of_lt_succ hi)]
  have hk1 := coeffA_prefix_le_infCoeffA k r n; have hk2 := infCoeffA_sub_coeffA_prefix_le k r n
  have hl1 := coeffA_prefix_le_infCoeffA l r n; have hl2 := infCoeffA_sub_coeffA_prefix_le l r n
  rw [← hpre] at hl1 hl2; exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

/-- The uniform tail-oscillation bound `1 - coeffA (List.replicate (r + 1) 1) n` tends to `0`. -/
theorem tendsto_one_sub_coeffA_replicate_one (n : ℕ) :
    Tendsto (fun r ↦ 1 - coeffA (List.replicate (r + 1) 1) n) atTop (𝓝 0) := by
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_coeffA_replicate_one n)

/-- The supremum of `|infCoeffA k n - infCoeffA l n|` over prefix-matching pairs tends to `0`. -/
theorem tendsto_sup_tail_osc_zero (n : ℕ) :
    Tendsto (fun r ↦ sSup {d : ℝ | ∃ k l : ℕ → ℕ+, (∀ i ≤ r, k i = l i) ∧
      d = |infCoeffA k n - infCoeffA l n|}) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_one_sub_coeffA_replicate_one n)
    (fun r ↦ le_csSup ⟨1 - coeffA (List.replicate (r + 1) 1) n,
        by rintro _ ⟨k, l, hkl, rfl⟩; exact abs_infCoeffA_sub_le_of_eqOn_prefix hkl n⟩
      ⟨fun _ ↦ 1, fun _ ↦ 1, fun _ _ ↦ rfl, by simp⟩)
    (fun r ↦ csSup_le ⟨0, ⟨fun _ ↦ 1, fun _ ↦ 1, fun _ _ ↦ rfl, by simp⟩⟩
      (by rintro _ ⟨k, l, hkl, rfl⟩; exact abs_infCoeffA_sub_le_of_eqOn_prefix hkl n))

/-- Matching prefixes of length `r + 1 ≥ R + 1` force `|infCoeffA k n - infCoeffA l n| < ε`. -/
theorem exists_forall_abs_infCoeffA_sub_lt (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℕ, ∀ r ≥ R, ∀ k l : ℕ → ℕ+, (∀ i ≤ r, k i = l i) →
      |infCoeffA k n - infCoeffA l n| < ε := by
  obtain ⟨R, hR⟩ := eventually_atTop.mp
    ((tendsto_one_sub_coeffA_replicate_one n).eventually (Iio_mem_nhds hε))
  exact ⟨R, fun r hr _ _ hkl ↦ (abs_infCoeffA_sub_le_of_eqOn_prefix hkl n).trans_lt (hR r hr)⟩

end LemmaTailosc

end Papers.arxiv_2609_03653

end
