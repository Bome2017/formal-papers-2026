module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kathryn E. Hare, Franklin Mendivil, "The
   attainable almost sure large dimensions", arXiv:2604.09899, https://arxiv.org/abs/2604.09899.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.MetricSpace.PhiDimension.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import Papers.arxiv_2604_09899.GFunctions

import PaperLib.Topology.MetricSpace.PhiDimension.Properties
import Mathlib.Analysis.PSeries
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Moments.MGFAnalytic
import Mathlib.Probability.StrongLaw
import Papers.arxiv_2604_09899.AsymptoticBridge

/-!
# Large $\Phi$-Dimensions of Random Moran Measures and Sets

This module establishes the almost sure upper and lower $\Phi$-dimensions of random Moran
probability measures $\mu_{\boldsymbol{\lambda}}$ for large dimension functions $\Phi$, together
with the almost sure Hausdorff dimension $\dim_{\mathrm{H}} F_{\boldsymbol{\lambda}} = D$ of the
random Moran attractor and the resulting dimension comparison inequalities.

## Main declarations

- `mainDimThm_upper_le`, `mainDimThm_upper_ge`,
  `mainDimThm_lower_ge`, `mainDimThm_lower_le`: uniform-in-$\Phi$ almost
  sure bounds on $\overline{\dim}_\Phi \mu_{\boldsymbol{\lambda}}$ and
  $\underline{\dim}_\Phi \mu_{\boldsymbol{\lambda}}$ from $G(\psi)$ and $G'(\psi)$.
- `ae_upperPhiDimMeasure_eq_iff`, `ae_upperPhiDimMeasure_eq_of_fixedPoint`,
  `ae_lowerPhiDimMeasure_eq_iff`, `ae_lowerPhiDimMeasure_eq_of_fixedPoint`:
  threshold and fixed-point characterizations of the almost sure large $\Phi$-dimensions.
- `ae_forall_upperPhiDimMeasure_eq_supG`, `ae_upperPhiDimMeasure_eq_supG`,
  `ae_forall_lowerPhiDimMeasure_eq_infGprime`,
  `ae_lowerPhiDimMeasure_eq_infGprime`: almost sure formulas
  $\overline{\dim}_\Phi \mu_{\boldsymbol{\lambda}} = \sup_{\theta \ge 0} G(\theta)$ and
  $\underline{\dim}_\Phi \mu_{\boldsymbol{\lambda}} = \inf_{\theta \ge 0} G'(\theta)$.
- `ae_lowerPhiDimMeasure_pos_and_upperPhiDimMeasure_lt_top`: almost sure positivity of
  $\underline{\dim}_\Phi \mu_{\boldsymbol{\lambda}}$ and finiteness of
  $\overline{\dim}_\Phi \mu_{\boldsymbol{\lambda}}$.
- `ae_upperPhiDimMeasure_eq_supH`, `supH_eq_iff_Gfunc_eq_self`,
  `ae_upperPhiDimMeasure_eq_iff_Gfunc_eq_self`,
  `ae_lowerPhiDimMeasure_eq_infH`, `infH_eq_iff_GprimeFunc_eq_self`,
  `ae_lowerPhiDimMeasure_eq_iff_GprimeFunc_eq_self`: variational $H$-function and
  diagonal fixed-point characterizations $G(t) = t$ and $G'(t) = t$.
- `ae_upperPhiDimMeasure_eq_finiteSupG`,
  `ae_lowerPhiDimMeasure_eq_finiteInfGprime`,
  `continuousOn_ofReal_finiteSupG`,
  `continuousOn_ofReal_finiteInfGprime`: parameter continuity of the almost sure large
  $\Phi$-dimensions for finite alphabets.
- `ae_dimH_moranSet_eq`, `ae_prodMeasure_dimH_moranSet_eq`: Hambly's
  almost sure Hausdorff dimension formula $\dim_{\mathrm{H}} F_{\boldsymbol{\lambda}} = D$.
- `ae_hausdorffDimParam_le_upperPhiDimMeasure`,
  `ae_upperPhiDimMeasure_eq_hausdorffDimParam_iff`,
  `ae_hausdorffDimParam_lt_upperPhiDimMeasure_of_lt_Gfunc`,
  `ae_lowerPhiDimMeasure_le_hausdorffDimParam`,
  `ae_lowerPhiDimMeasure_eq_hausdorffDimParam_iff`,
  `ae_lowerPhiDimMeasure_lt_hausdorffDimParam_of_GprimeFunc_lt`,
  `ae_lowerPhiDimMeasure_le_dimH_moranSet_le_upperPhiDimMeasure`: general comparison
  with $D$ and the almost sure sandwich
  $\underline{\dim}_\Phi \mu_{\boldsymbol{\lambda}} \le \dim_{\mathrm{H}} F_{\boldsymbol{\lambda}}
  \le \overline{\dim}_\Phi \mu_{\boldsymbol{\lambda}}$.

## Source correspondence

Formalizes Section 3.1 (`\label{MainDimThm}` and its corollary) and Section 3.2 (`\label{SupThm}`,
its corollary, `\label{thm:G(t)=t}`, `\label{prop:finite_GContinuous}`, `\label{eq:ASHausdorff}`,
`\label{prop:general_gap}`, and `\label{cor:D_bound}`) of
`RangeLargeDimFunc_arxiv.tex` (`arXiv:2604.09899v1`).
-/


public section

open scoped BigOperators ENNReal Function NNReal ProbabilityTheory Topology
open Filter MeasureTheory Metric ProbabilityTheory Set

namespace Papers.arxiv_2604_09899

/-! ### Probabilistic tail bounds, Borel–Cantelli, and SLLN -/

section ProbabilityBounds

private lemma ae_word_sum_nonpos_of_chernoff {𝒜 𝒲 : Type*} [MeasurableSpace 𝒜]
    [MeasurableSpace 𝒲] (M : RandomMoranModel 𝒜 𝒲) (f : 𝒜 × 𝒲 → ℝ) (hf_meas : Measurable f)
    (hf_neg : ∫ p, f p ∂M.P < 0)
    (hf_exp : ∃ δ > 0, Integrable (fun p ↦ Real.exp (δ * |f p|)) M.P) :
    ∃ M₀ > 0, ∀ᵐ ω ∂M.prodMeasure, ∃ N_min : ℕ,
      ∀ N ≥ N_min, ∀ k : ℕ, 1 ≤ k → M₀ * Real.log ((N : ℝ) + 2) ≤ (k : ℝ) →
        ∑ j ∈ Finset.range k, f (ω (N + j)) ≤ 0 := by
  rcases hf_exp with ⟨δ, hδ, hint_abs⟩
  have h0_mem : (0 : ℝ) ∈ interior (integrableExpSet f M.P) := by
    rw [mem_interior_iff_mem_nhds]
    refine Filter.mem_of_superset (Metric.ball_mem_nhds 0 hδ) fun s hs ↦ ?_
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hs
    refine hint_abs.mono ((hf_meas.const_mul s).exp.aestronglyMeasurable) (ae_of_all _ fun p ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg (Real.exp_pos _).le,
      Real.exp_le_exp]
    exact (le_abs_self _).trans ((abs_mul s (f p)).trans_le
      (mul_le_mul_of_nonneg_right hs.le (abs_nonneg _)))
  have hderiv : HasDerivAt (cgf f M.P) (∫ p, f p ∂M.P) 0 := by
    have hd := (analyticAt_cgf h0_mem).differentiableAt.hasDerivAt
    rwa [deriv_cgf_zero h0_mem, probReal_univ, div_one] at hd
  have hev_neg : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < s ∧ s ∈ integrableExpSet f M.P ∧ cgf f M.P s < 0 := by
    have hslope : Tendsto (fun s : ℝ ↦ s⁻¹ * cgf f M.P s) (𝓝[≠] 0) (𝓝 (∫ p, f p ∂M.P)) := by
      simpa using hderiv.tendsto_slope_zero
    have hsub_ne : (Ioi (0 : ℝ)) ⊆ ({0}ᶜ : Set ℝ) := fun _ hx ↦ (mem_Ioi.mp hx).ne'
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (mem_interior_iff_mem_nhds.mp h0_mem),
      (hslope.mono_left (nhdsWithin_mono 0 hsub_ne)).eventually (gt_mem_nhds hf_neg)] with
      s hs_pos hs_mem hs_lt
    refine ⟨hs_pos, hs_mem, ?_⟩
    have hmul := mul_lt_mul_of_pos_left hs_lt hs_pos
    rwa [mul_zero, ← mul_assoc, mul_inv_cancel₀ hs_pos.ne', one_mul] at hmul
  rcases hev_neg.exists with ⟨s, hs_pos, hs_mem, hs_cgf_neg⟩
  let γ : ℝ := -cgf f M.P s
  have hγ_pos : 0 < γ := neg_pos.mpr hs_cgf_neg
  let M₀ : ℝ := 2 / γ
  have hindep_all : iIndepFun (fun i (ω : ℕ → 𝒜 × 𝒲) ↦ f (ω i)) M.prodMeasure :=
    iIndepFun_infinitePi (P := fun _ : ℕ ↦ M.P) (X := fun _ ↦ f) (fun _ ↦ hf_meas)
  have hmp : ∀ i : ℕ, MeasurePreserving (Function.eval i) M.prodMeasure M.P := fun i ↦
    measurePreserving_eval_infinitePi (fun _ : ℕ ↦ M.P) i
  have htail_one : ∀ N k : ℕ, 1 ≤ k →
      M.prodMeasure { ω | (0 : ℝ) ≤ ∑ j ∈ Finset.range k, f (ω (N + j)) } ≤
        ENNReal.ofReal (Real.exp (-((k : ℝ) * γ))) := by
    intro N k _
    let X : ℕ → (ℕ → 𝒜 × 𝒲) → ℝ := fun j ω ↦ f (ω (N + j))
    have hindep_X : iIndepFun X M.prodMeasure := hindep_all.precomp (fun i j hij ↦ by omega)
    have hmeas_X : ∀ j, AEMeasurable (X j) M.prodMeasure := fun j ↦
      (hf_meas.comp (measurable_pi_apply (N + j))).aemeasurable
    have hident_f : ∀ j, IdentDistrib (X j) f M.prodMeasure M.P := fun j ↦
      ⟨hmeas_X j, hf_meas.aemeasurable, by
        change Measure.map (f ∘ Function.eval (N + j)) M.prodMeasure = Measure.map f M.P
        rw [← Measure.map_map hf_meas (measurable_pi_apply (N + j)), (hmp (N + j)).map_eq]⟩
    have hint_j : ∀ j ∈ Finset.range k,
        Integrable (fun ω ↦ Real.exp (s * X j ω)) M.prodMeasure := fun j _ ↦
      ((hident_f j).comp ((measurable_const_mul s).exp)).integrable_iff.mpr hs_mem
    have hsum_int : Integrable (fun ω ↦ Real.exp (s * (∑ j ∈ Finset.range k, X j) ω))
        M.prodMeasure := by
      rw [← mgf_pos_iff, hindep_X.mgf_sum₀ hmeas_X]
      exact Finset.prod_pos fun j hj ↦ mgf_pos (hint_j j hj)
    have hcgf_sum : cgf (∑ j ∈ Finset.range k, X j) M.prodMeasure s = (k : ℝ) * (-γ) := by
      rw [hindep_X.cgf_sum₀ hmeas_X hint_j]
      have hcongr : ∀ j ∈ Finset.range k, cgf (X j) M.prodMeasure s = -γ := fun j _ ↦ by
        dsimp [γ]; rw [neg_neg, cgf, cgf, mgf_congr_of_identDistrib (X j) f (hident_f j) s]
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hchern := measure_ge_le_exp_cgf (μ := M.prodMeasure)
      (X := ∑ j ∈ Finset.range k, X j) 0 hs_pos.le hsum_int
    rw [mul_zero, zero_add, hcgf_sum, mul_neg] at hchern
    have hset_eq : { ω | (0 : ℝ) ≤ ∑ j ∈ Finset.range k, f (ω (N + j)) } =
        { ω | (0 : ℝ) ≤ (∑ j ∈ Finset.range k, X j) ω } := by ext ω; simp [X]
    rw [hset_eq, ← ENNReal.ofReal_toReal (measure_ne_top M.prodMeasure _)]
    exact ENNReal.ofReal_le_ofReal hchern
  let E : ℕ → Set (ℕ → 𝒜 × 𝒲) := fun N ↦
    ⋃ k : ℕ, ⋃ (_ : 1 ≤ k ∧ M₀ * Real.log ((N : ℝ) + 2) ≤ (k : ℝ)),
      { ω | (0 : ℝ) ≤ ∑ j ∈ Finset.range k, f (ω (N + j)) }
  have hlt1 : Real.exp (-γ) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hγ_pos)
  have hE_bound : ∀ N : ℕ,
      M.prodMeasure (E N) ≤ ENNReal.ofReal ((1 - Real.exp (-γ))⁻¹ * (((N : ℝ) + 2) ^ 2)⁻¹) := by
    intro N
    let k₀ : ℕ := max 1 ⌈M₀ * Real.log ((N : ℝ) + 2)⌉₊
    have hE_sub : E N ⊆ ⋃ m : ℕ,
        { ω | (0 : ℝ) ≤ ∑ j ∈ Finset.range (k₀ + m), f (ω (N + j)) } := by
      intro ω hω
      rcases mem_iUnion.mp hω with ⟨k, hk⟩
      rcases mem_iUnion.mp hk with ⟨⟨hk1, hklog⟩, hsum⟩
      have hk₀_le : k₀ ≤ k := max_le hk1 (Nat.ceil_le.mpr hklog)
      exact mem_iUnion.mpr ⟨k - k₀, by simpa [Nat.add_sub_of_le hk₀_le] using hsum⟩
    have hgeom : ∀ m : ℕ, Real.exp (-(((k₀ + m : ℕ) : ℝ) * γ)) =
        Real.exp (-((k₀ : ℝ) * γ)) * (Real.exp (-γ)) ^ m := fun m ↦ by
      rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
    have hsumm : Summable (fun m : ℕ ↦ Real.exp (-(((k₀ + m : ℕ) : ℝ) * γ))) := by
      simp_rw [hgeom]; exact (summable_geometric_of_lt_one (Real.exp_pos _).le hlt1).mul_left _
    have hsum_le : M.prodMeasure (E N) ≤
        ENNReal.ofReal (Real.exp (-((k₀ : ℝ) * γ)) * (1 - Real.exp (-γ))⁻¹) := by
      refine (measure_mono hE_sub).trans ((measure_iUnion_le _).trans ?_)
      refine (tsum_le_tsum fun m ↦ htail_one N (k₀ + m) (by omega)).trans_eq ?_
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ (Real.exp_pos _).le) hsumm]
      congr 1; simp_rw [hgeom]
      rw [tsum_mul_left, tsum_geometric_of_lt_one (Real.exp_pos _).le hlt1]
    have hk₀_ge : M₀ * Real.log ((N : ℝ) + 2) ≤ (k₀ : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 1 _))
    have hexp_k₀ : Real.exp (-((k₀ : ℝ) * γ)) ≤ (((N : ℝ) + 2) ^ 2)⁻¹ := by
      have hN2_pos : (0 : ℝ) < (N : ℝ) + 2 := by positivity
      have hMγ : M₀ * Real.log ((N : ℝ) + 2) * γ = 2 * Real.log ((N : ℝ) + 2) := by
        dsimp [M₀]; field_simp [hγ_pos.ne']
      have hmul : 2 * Real.log ((N : ℝ) + 2) ≤ (k₀ : ℝ) * γ := by
        linarith [mul_le_mul_of_nonneg_right hk₀_ge hγ_pos.le]
      calc Real.exp (-((k₀ : ℝ) * γ))
          ≤ Real.exp (-(2 * Real.log ((N : ℝ) + 2))) := Real.exp_le_exp.mpr (by linarith)
        _ = (((N : ℝ) + 2) ^ 2)⁻¹ := by
            rw [Real.exp_neg, show (2 : ℝ) * Real.log ((N : ℝ) + 2) =
              ((2 : ℕ) : ℝ) * Real.log ((N : ℝ) + 2) by norm_num,
              Real.exp_nat_mul, Real.exp_log hN2_pos]
    refine hsum_le.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left hexp_k₀ (inv_nonneg.mpr (sub_nonneg.mpr hlt1.le))
  have htsum_ne_top : (∑' N : ℕ, M.prodMeasure (E N)) ≠ ⊤ := by
    have hsumm_p : Summable (fun N : ℕ ↦ (1 - Real.exp (-γ))⁻¹ * (((N : ℝ) + 2) ^ 2)⁻¹) :=
      (((summable_nat_add_iff 2).mpr (Real.summable_nat_pow_inv.mpr one_lt_two)).congr
        fun N ↦ by push_cast; rfl).mul_left _
    have hle : ∑' N : ℕ, M.prodMeasure (E N) ≤
        ENNReal.ofReal (∑' N : ℕ, (1 - Real.exp (-γ))⁻¹ * (((N : ℝ) + 2) ^ 2)⁻¹) := by
      rw [ENNReal.ofReal_tsum_of_nonneg (fun N ↦
        mul_nonneg (inv_nonneg.mpr (sub_nonneg.mpr hlt1.le)) (by positivity)) hsumm_p]
      exact tsum_le_tsum hE_bound
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
  refine ⟨M₀, div_pos zero_lt_two hγ_pos, ?_⟩
  filter_upwards [ae_eventually_notMem htsum_ne_top] with ω hω
  rcases eventually_atTop.mp hω with ⟨N_min, hN_min⟩
  refine ⟨N_min, fun N hN k hk hklog ↦ ?_⟩
  by_contra hgt; push Not at hgt
  exact hN_min N hN (mem_iUnion.mpr ⟨k, mem_iUnion.mpr ⟨⟨hk, hklog⟩, hgt.le⟩⟩)

private lemma exists_exp_moment_selector_score {𝒜 𝒲 : Type*} [MeasurableSpace 𝒜]
    [MeasurableSpace 𝒲] (M : RandomMoranModel 𝒜 𝒲) (χ : 𝒜 × 𝒲 → Fin M.K)
    {ψ : ℝ} (hψ : 0 ≤ ψ) (f : 𝒜 × 𝒲 → ℝ) (hf_meas : Measurable f)
    (hf_abs : ∀ᵐ p ∂M.P, |f p| ≤ |ψ * Real.log (M.toMoranIFSFamily.ratio p.1 (χ p))| +
      |Real.log (M.weight p.2 (χ p))|) :
    ∃ δ > 0, Integrable (fun p : 𝒜 × 𝒲 ↦ Real.exp (δ * |f p|)) M.P := by
  rcases M.neg_moment with ⟨t, ht, hfin⟩
  refine ⟨t, ht, ?_⟩
  have hint_w : ∀ i : Fin M.K, Integrable (fun p : 𝒜 × 𝒲 ↦ M.weight p.2 i ^ (-t)) M.P := fun i ↦ by
    have hm : Measurable (fun p : 𝒜 × 𝒲 ↦ M.weight p.2 i ^ (-t)) :=
      ((M.measurable_weight i).comp measurable_snd).pow_const (-t)
    refine ⟨hm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    have heq : (fun p : 𝒜 × 𝒲 ↦ (‖M.weight p.2 i ^ (-t)‖ₑ : ℝ≥0∞)) =ᵐ[M.P]
        (fun p ↦ (ENNReal.ofReal (M.weight p.2 i)) ^ (-t)) := by
      filter_upwards [M.ae_weight_pos i] with p hp
      rw [Real.eNorm_eq_ofReal (Real.rpow_nonneg hp.le _), ENNReal.ofReal_rpow_of_pos hp]
    rw [lintegral_congr_ae heq]
    exact hfin i
  let g : 𝒜 × 𝒲 → ℝ := fun p ↦
    Real.exp (t * (ψ * (-Real.log M.A))) * ∑ i : Fin M.K, M.weight p.2 i ^ (-t)
  have hg_int : Integrable g M.P :=
    (integrable_finsetSum Finset.univ fun i _ ↦ hint_w i).const_mul _
  have hm_exp : Measurable (fun p : 𝒜 × 𝒲 ↦ Real.exp (t * |f p|)) :=
    ((continuous_abs.measurable.comp hf_meas).const_mul t).exp
  refine Integrable.mono' hg_int hm_exp.aestronglyMeasurable ?_
  filter_upwards [M.ae_forall_weight_pos, hf_abs] with p hp habs
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  have hZ_abs : |ψ * Real.log (M.toMoranIFSFamily.ratio p.1 (χ p))| ≤ ψ * (-Real.log M.A) := by
    rw [abs_mul, abs_of_nonneg hψ]
    have hZ := (M.toMoranIFSFamily.abs_log_ratio_bounds p.1 (χ p)).2
    rw [abs_of_neg M.toMoranIFSFamily.log_A_neg] at hZ
    exact mul_le_mul_of_nonneg_left hZ hψ
  have hY_abs : |Real.log (M.weight p.2 (χ p))| = -Real.log (M.weight p.2 (χ p)) :=
    abs_of_nonpos (Real.log_nonpos (hp (χ p)).le (M.weight_le_one p.2 (χ p)))
  calc Real.exp (t * |f p|)
      ≤ Real.exp (t * (ψ * (-Real.log M.A) - Real.log (M.weight p.2 (χ p)))) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith) ht.le)
    _ = Real.exp (t * (ψ * (-Real.log M.A))) * M.weight p.2 (χ p) ^ (-t) := by
        rw [mul_sub, Real.exp_sub, Real.rpow_def_of_pos (hp (χ p)),
          show Real.log (M.weight p.2 (χ p)) * -t = -(t * Real.log (M.weight p.2 (χ p))) by ring,
          Real.exp_neg, div_eq_mul_inv]
    _ ≤ g p := mul_le_mul_of_nonneg_left
        (Finset.single_le_sum (f := fun i : Fin M.K ↦ M.weight p.2 i ^ (-t))
          (fun i _ ↦ Real.rpow_nonneg (hp i).le _) (Finset.mem_univ (χ p)))
        (Real.exp_pos _).le

private lemma ae_slln_eval_prodMeasure {𝒜 𝒲 : Type*} [MeasurableSpace 𝒜] [MeasurableSpace 𝒲]
    (M : RandomMoranModel 𝒜 𝒲) (f : 𝒜 × 𝒲 → ℝ) (hf_meas : Measurable f)
    (hf_int : Integrable f M.P) :
    ∀ᵐ ω ∂M.prodMeasure,
      Tendsto (fun n : ℕ ↦ (∑ i ∈ Finset.range n, f (ω i)) / (n : ℝ)) atTop
        (𝓝 (∫ p, f p ∂M.P)) := by
  let X : ℕ → (ℕ → 𝒜 × 𝒲) → ℝ := fun i ω ↦ f (ω i)
  have hmp : ∀ i : ℕ, MeasurePreserving (Function.eval i) M.prodMeasure M.P := fun i ↦
    measurePreserving_eval_infinitePi (fun _ : ℕ ↦ M.P) i
  have hint0 : Integrable (X 0) M.prodMeasure := (hmp 0).integrable_comp_of_integrable hf_int
  have hindep : Pairwise ((· ⟂ᵢ[M.prodMeasure] ·) on X) := fun _ _ hij ↦
    (iIndepFun_infinitePi (P := fun _ : ℕ ↦ M.P) (X := fun _ ↦ f) (fun _ ↦ hf_meas)).indepFun hij
  have hident : ∀ i, IdentDistrib (X i) (X 0) M.prodMeasure M.prodMeasure := fun i ↦
    ⟨(hf_meas.comp (measurable_pi_apply i)).aemeasurable,
      (hf_meas.comp (measurable_pi_apply 0)).aemeasurable, by
      change Measure.map (f ∘ Function.eval i) M.prodMeasure =
        Measure.map (f ∘ Function.eval 0) M.prodMeasure
      rw [← Measure.map_map hf_meas (measurable_pi_apply i),
        ← Measure.map_map hf_meas (measurable_pi_apply 0), (hmp i).map_eq, (hmp 0).map_eq]⟩
  have hmean : ∫ ω, X 0 ω ∂M.prodMeasure = ∫ p, f p ∂M.P := by
    have h := integral_map (μ := M.prodMeasure) (measurable_pi_apply (a := 0)).aemeasurable
      (f := f) (by rw [(hmp 0).map_eq]; exact hf_meas.aestronglyMeasurable)
    rw [(hmp 0).map_eq] at h
    exact h.symm
  simpa [X, hmean] using strong_law_ae_real X hint0 hindep hident

private lemma ae_bounds_of_selector {𝒜 𝒲 : Type*} [MeasurableSpace 𝒜] [MeasurableSpace 𝒲]
    (M : RandomMoranModel 𝒜 𝒲) {χ : 𝒜 × 𝒲 → Fin M.K} (hχ : Measurable χ) :
    ∀ᵐ ω ∂M.prodMeasure, ∀ Φ : ℝ → ℝ,
      ENNReal.ofReal (Hfunc M χ) ≤ upperPhiDimMeasure Φ (moranMeasure M ω) ∧
      lowerPhiDimMeasure Φ (moranMeasure M ω) ≤ ENNReal.ofReal (Hfunc M χ) := by
  have hY_slln := ae_slln_eval_prodMeasure M _
    (Real.measurable_log.comp (measurable_weight_comp M hχ)) (integrable_log_weight_comp M hχ)
  have hZ_slln := ae_slln_eval_prodMeasure M _
    (Real.measurable_log.comp (measurable_ratio_comp M hχ)) (integrable_log_ratio_comp M hχ)
  filter_upwards [M.ae_prodMeasure_weight_pos, hY_slln, hZ_slln] with ω hpos hY hZ Φ
  have hz_neg := integral_log_ratio_comp_neg M hχ
  exact ⟨le_upperPhiDimMeasure_of_slln M ω hpos (fun n ↦ χ (ω n)) hz_neg hY hZ Φ,
    lowerPhiDimMeasure_le_of_slln M ω hpos (fun n ↦ χ (ω n)) hz_neg hY hZ Φ⟩

end ProbabilityBounds

/-! ### Main dimension theorems (Section 3.1 and Section 3.2) -/

section MainTheorems

variable {𝒜 𝒲 : Type*} [MeasurableSpace 𝒜] [MeasurableSpace 𝒲] (M : RandomMoranModel 𝒜 𝒲)

/-- Upper-bound half of the basic large-dimension theorem: if `Gfunc M ψ < ψ` (necessarily
`0 < ψ`), then almost surely `upperPhiDimMeasure Φ (moranMeasure M ω) ≤ ENNReal.ofReal ψ`
simultaneously for all large dimension functions `Φ`. -/
theorem mainDimThm_upper_le {ψ : ℝ} (hψ : Gfunc M ψ < ψ) :
    ∀ᵐ ω ∂M.prodMeasure, ∀ Φ : ℝ → ℝ, IsLargeDimFunction Φ →
      upperPhiDimMeasure Φ (moranMeasure M ω) ≤ ENNReal.ofReal ψ := by
  have hψ_pos : 0 < ψ := by
    rcases Gfunc_GprimeFunc_bounds M with ⟨lo, _, hlo, _, h⟩
    exact (lt_of_lt_of_le hlo (h ψ).1).trans hψ
  let f : 𝒜 × 𝒲 → ℝ := fun p ↦ ψ * Zfunc M ψ p - Yfunc M ψ p
  have hf_meas : Measurable f :=
    ((Real.measurable_log.comp (measurable_ratio_comp M (measurable_maxIndex M ψ))).const_mul ψ).sub
      (Real.measurable_log.comp (measurable_weight_comp M (measurable_maxIndex M ψ)))
  have hf_neg : ∫ p, f p ∂M.P < 0 := by
    rw [integral_sub ((integrable_Zfunc M ψ).const_mul ψ) (integrable_Yfunc M ψ),
      integral_const_mul]
    have hZ := integral_Zfunc_neg M ψ
    have h1 : Gfunc M ψ * (-∫ p, Zfunc M ψ p ∂M.P) < ψ * (-∫ p, Zfunc M ψ p ∂M.P) :=
      mul_lt_mul_of_pos_right hψ (neg_pos.mpr hZ)
    rw [Gfunc_def, mul_neg, div_mul_cancel₀ _ hZ.ne] at h1; linarith
  rcases ae_word_sum_nonpos_of_chernoff M f hf_meas hf_neg
    (exists_exp_moment_selector_score M (maxIndex M ψ) hψ_pos.le f hf_meas
      (Eventually.of_forall fun _ ↦ abs_sub _ _)) with ⟨M₀, hM₀, hae_chern⟩
  filter_upwards [M.ae_prodMeasure_weight_pos, hae_chern] with ω hpos ⟨N_min, hN_min⟩ Φ hΦ
  have hword : ∀ N ≥ N_min, ∀ k : ℕ, 1 ≤ k → M₀ * Real.log ((N : ℝ) + 2) ≤ (k : ℝ) →
      ∀ σ : ℕ → Fin M.K,
        ψ * (∑ j ∈ Finset.range k,
          Real.log (M.toMoranIFSFamily.ratio (ω (N + j)).1 (σ (N + j)))) -
        (∑ j ∈ Finset.range k, Real.log (M.weight (ω (N + j)).2 (σ (N + j)))) ≤ 0 := by
    intro N hN k hk hklog σ
    refine le_trans ?_ (hN_min N hN k hk hklog)
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have ha_s := M.toMoranIFSFamily.ratio_pos (ω (N + j)).1 (σ (N + j))
    have ha_m := M.toMoranIFSFamily.ratio_pos (ω (N + j)).1 (maxIndex M ψ (ω (N + j)))
    have hp_s := hpos (N + j) (σ (N + j)); have hp_m := hpos (N + j) (maxIndex M ψ (ω (N + j)))
    have hlog := Real.log_le_log (div_pos (Real.rpow_pos_of_pos ha_s ψ) hp_s)
      ((maxIndex_spec M ψ (hpos (N + j))).1 (σ (N + j)))
    rw [Real.log_div (Real.rpow_pos_of_pos ha_s ψ).ne' hp_s.ne', Real.log_rpow ha_s,
      Real.log_div (Real.rpow_pos_of_pos ha_m ψ).ne' hp_m.ne', Real.log_rpow ha_m] at hlog
    exact hlog
  exact (upperPhiDimMeasure_le_of_hasUpperPhiDimMeasure
    (hasUpperPhiDimMeasure_of_word_bound M ω hpos hψ_pos.le hM₀ hword hΦ)).trans_eq
    (ENNReal.ofReal_eq_coe_nnreal hψ_pos.le).symm

/-- Lower-bound half of the basic large-dimension theorem for upper $\Phi$-dimension: if
`ψ ≤ Gfunc M ψ`, then almost surely `ENNReal.ofReal ψ ≤ upperPhiDimMeasure Φ (moranMeasure M ω)`
simultaneously for all large dimension functions `Φ`. -/
theorem mainDimThm_upper_ge {ψ : ℝ} (hψ : ψ ≤ Gfunc M ψ) :
    ∀ᵐ ω ∂M.prodMeasure, ∀ Φ : ℝ → ℝ, IsLargeDimFunction Φ →
      ENNReal.ofReal ψ ≤ upperPhiDimMeasure Φ (moranMeasure M ω) := by
  filter_upwards [ae_bounds_of_selector M (measurable_maxIndex M ψ)] with ω hω Φ _
  exact (ENNReal.ofReal_le_ofReal (by rwa [Hfunc_maxIndex])).trans (hω Φ).1

/-- Lower-bound half of the basic large-dimension theorem for lower $\Phi$-dimension: if
`ψ < GprimeFunc M ψ`, then almost surely
`ENNReal.ofReal ψ ≤ lowerPhiDimMeasure Φ (moranMeasure M ω)` simultaneously for all large
dimension functions `Φ`. -/
theorem mainDimThm_lower_ge {ψ : ℝ} (hψ : ψ < GprimeFunc M ψ) :
    ∀ᵐ ω ∂M.prodMeasure, ∀ Φ : ℝ → ℝ, IsLargeDimFunction Φ →
      ENNReal.ofReal ψ ≤ lowerPhiDimMeasure Φ (moranMeasure M ω) := by
  by_cases hψ0 : ψ ≤ 0
  · exact Eventually.of_forall fun _ _ _ ↦ by rw [ENNReal.ofReal_eq_zero.mpr hψ0]; exact zero_le
  push Not at hψ0
  let f : 𝒜 × 𝒲 → ℝ := fun p ↦ YprimeFunc M ψ p - ψ * ZprimeFunc M ψ p
  have hf_meas : Measurable f :=
    (Real.measurable_log.comp (measurable_weight_comp M (measurable_minIndex M ψ))).sub
      ((Real.measurable_log.comp (measurable_ratio_comp M (measurable_minIndex M ψ))).const_mul ψ)
  have hf_neg : ∫ p, f p ∂M.P < 0 := by
    rw [integral_sub (integrable_YprimeFunc M ψ) ((integrable_ZprimeFunc M ψ).const_mul ψ),
      integral_const_mul]
    have hZ := integral_ZprimeFunc_neg M ψ
    have hmul : ψ * (-∫ p, ZprimeFunc M ψ p ∂M.P) <
        GprimeFunc M ψ * (-∫ p, ZprimeFunc M ψ p ∂M.P) :=
      mul_lt_mul_of_pos_right hψ (neg_pos.mpr hZ)
    rw [GprimeFunc_def, mul_neg, mul_neg, div_mul_cancel₀ _ hZ.ne] at hmul; linarith
  rcases ae_word_sum_nonpos_of_chernoff M f hf_meas hf_neg
    (exists_exp_moment_selector_score M (minIndex M ψ) hψ0.le f hf_meas
      (Eventually.of_forall fun _ ↦ (abs_sub _ _).trans_eq (add_comm _ _))) with
    ⟨M₀, hM₀, hae_chern⟩
  filter_upwards [M.ae_prodMeasure_weight_pos, hae_chern] with ω hpos ⟨N_min, hN_min⟩ Φ hΦ
  have hword : ∀ N ≥ N_min, ∀ k : ℕ, 1 ≤ k → M₀ * Real.log ((N : ℝ) + 2) ≤ (k : ℝ) →
      ∀ σ : ℕ → Fin M.K,
        (∑ j ∈ Finset.range k, Real.log (M.weight (ω (N + j)).2 (σ (N + j)))) -
        ψ * (∑ j ∈ Finset.range k,
          Real.log (M.toMoranIFSFamily.ratio (ω (N + j)).1 (σ (N + j)))) ≤ 0 := by
    intro N hN k hk hklog σ
    refine le_trans ?_ (hN_min N hN k hk hklog)
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    dsimp only [f]; rw [YprimeFunc_def, ZprimeFunc_def]
    have ha_s := M.toMoranIFSFamily.ratio_pos (ω (N + j)).1 (σ (N + j))
    have ha_m := M.toMoranIFSFamily.ratio_pos (ω (N + j)).1 (minIndex M ψ (ω (N + j)))
    have hp_s := hpos (N + j) (σ (N + j)); have hp_m := hpos (N + j) (minIndex M ψ (ω (N + j)))
    have hlog := Real.log_le_log (div_pos (Real.rpow_pos_of_pos ha_m ψ) hp_m)
      ((minIndex_spec M ψ (hpos (N + j))).1 (σ (N + j)))
    rw [Real.log_div (Real.rpow_pos_of_pos ha_m ψ).ne' hp_m.ne', Real.log_rpow ha_m,
      Real.log_div (Real.rpow_pos_of_pos ha_s ψ).ne' hp_s.ne', Real.log_rpow ha_s] at hlog
    linarith
  exact (ENNReal.ofReal_eq_coe_nnreal hψ0.le).trans_le
    (le_lowerPhiDimMeasure_of_hasLowerPhiDimMeasure
      (hasLowerPhiDimMeasure_of_word_bound M ω hpos hψ0.le hM₀ hword hΦ))

/-- Upper-bound half of the basic large-dimension theorem for lower $\Phi$-dimension: if
`GprimeFunc M ψ ≤ ψ`, then almost surely
`lowerPhiDimMeasure Φ (moranMeasure M ω) ≤ ENNReal.ofReal ψ` simultaneously for all large
dimension functions `Φ`. -/
theorem mainDimThm_lower_le {ψ : ℝ} (hψ : GprimeFunc M ψ ≤ ψ) :
    ∀ᵐ ω ∂M.prodMeasure, ∀ Φ : ℝ → ℝ, IsLargeDimFunction Φ →
      lowerPhiDimMeasure Φ (moranMeasure M ω) ≤ ENNReal.ofReal ψ := by
  filter_upwards [ae_bounds_of_selector M (measurable_minIndex M ψ)] with ω hω Φ _
  exact (hω Φ).2.trans (ENNReal.ofReal_le_ofReal (by rwa [Hfunc_minIndex]))

/-- Uniform-in-`Φ` almost sure formula for the upper large $\Phi$-dimension:
almost surely, for every large dimension function `Φ`,
`upperPhiDimMeasure Φ (moranMeasure M ω) = ENNReal.ofReal (supG M)`. -/
theorem ae_forall_upperPhiDimMeasure_eq_supG :
    ∀ᵐ ω ∂M.prodMeasure, ∀ Φ : ℝ → ℝ, IsLargeDimFunction Φ →
      upperPhiDimMeasure Φ (moranMeasure M ω) = ENNReal.ofReal (supG M) := by
  have hge := mainDimThm_upper_ge M (Gfunc_supG_eq M).ge
  have hle_all : ∀ᵐ ω ∂M.prodMeasure, ∀ n : ℕ, ∀ Φ : ℝ → ℝ, IsLargeDimFunction Φ →
      upperPhiDimMeasure Φ (moranMeasure M ω) ≤ ENNReal.ofReal (supG M + 1 / ((n : ℝ) + 1)) := by
    refine ae_all_iff.mpr fun n ↦ mainDimThm_upper_le M ?_
    have hinv : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    exact (Gfunc_lt_self_iff_supG_lt M (by linarith [supG_pos M])).mpr (by linarith)
  filter_upwards [hge, hle_all] with ω hω_ge hω_le Φ hΦ
  refine le_antisymm ?_ (hω_ge Φ hΦ)
  have htend : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (supG M + 1 / ((n : ℝ) + 1))) atTop
      (𝓝 (ENNReal.ofReal (supG M))) :=
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (by simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
  exact ge_of_tendsto' htend fun n ↦ hω_le n Φ hΦ

/-- Almost sure formula for the upper $\Phi$-dimension of `moranMeasure M ω` for a fixed large
dimension function `Φ`: `upperPhiDimMeasure Φ (moranMeasure M ω) = ENNReal.ofReal (supG M)`. -/
theorem ae_upperPhiDimMeasure_eq_supG {Φ : ℝ → ℝ} (hΦ : IsLargeDimFunction Φ) :
    ∀ᵐ ω ∂M.prodMeasure, upperPhiDimMeasure Φ (moranMeasure M ω) = ENNReal.ofReal (supG M) :=
  (ae_forall_upperPhiDimMeasure_eq_supG M).mono fun _ hω ↦ hω Φ hΦ

/-- Uniform-in-`Φ` almost sure formula for the lower large $\Phi$-dimension:
almost surely, for every large dimension function `Φ`,
`lowerPhiDimMeasure Φ (moranMeasure M ω) = ENNReal.ofReal (infGprime M)`. -/
theorem ae_forall_lowerPhiDimMeasure_eq_infGprime :
    ∀ᵐ ω ∂M.prodMeasure, ∀ Φ : ℝ → ℝ, IsLargeDimFunction Φ →
      lowerPhiDimMeasure Φ (moranMeasure M ω) = ENNReal.ofReal (infGprime M) := by
  have hle := mainDimThm_lower_le M (GprimeFunc_infGprime_eq M).le
  have hge_all : ∀ᵐ ω ∂M.prodMeasure, ∀ n : ℕ, ∀ Φ : ℝ → ℝ, IsLargeDimFunction Φ →
      ENNReal.ofReal (infGprime M - 1 / ((n : ℝ) + 1)) ≤
        lowerPhiDimMeasure Φ (moranMeasure M ω) := by
    refine ae_all_iff.mpr fun n ↦ mainDimThm_lower_ge M ?_
    have hinv : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    by_cases hnn : 0 ≤ infGprime M - 1 / ((n : ℝ) + 1)
    · exact (self_lt_GprimeFunc_iff_lt_infGprime M hnn).mpr (by linarith)
    · push Not at hnn
      rcases Gfunc_GprimeFunc_bounds M with ⟨lo, _, hlo, _, h⟩
      exact hnn.trans (lt_of_lt_of_le hlo (h _).2.2.1)
  filter_upwards [hle, hge_all] with ω hω_le hω_ge Φ hΦ
  refine le_antisymm (hω_le Φ hΦ) ?_
  have htend : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (infGprime M - 1 / ((n : ℝ) + 1))) atTop
      (𝓝 (ENNReal.ofReal (infGprime M))) :=
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (by simpa using tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
  exact le_of_tendsto' htend fun n ↦ hω_ge n Φ hΦ

/-- Almost sure formula for the lower $\Phi$-dimension of `moranMeasure M ω` for a fixed large
dimension function `Φ`: `lowerPhiDimMeasure Φ (moranMeasure M ω) = ENNReal.ofReal (infGprime M)`. -/
theorem ae_lowerPhiDimMeasure_eq_infGprime {Φ : ℝ → ℝ} (hΦ : IsLargeDimFunction Φ) :
    ∀ᵐ ω ∂M.prodMeasure, lowerPhiDimMeasure Φ (moranMeasure M ω) = ENNReal.ofReal (infGprime M) :=
  (ae_forall_lowerPhiDimMeasure_eq_infGprime M).mono fun _ hω ↦ hω Φ hΦ

private lemma ae_eq_ofReal_iff_eq {f : (ℕ → 𝒜 × 𝒲) → ℝ≥0∞} {c α : ℝ} (hc : 0 ≤ c) (hα : 0 ≤ α)
    (hf : ∀ᵐ ω ∂M.prodMeasure, f ω = ENNReal.ofReal c) :
    (∀ᵐ ω ∂M.prodMeasure, f ω = ENNReal.ofReal α) ↔ c = α := by
  constructor
  · intro hae
    rcases (hf.and hae).exists with ⟨_, h1, h2⟩
    exact (ENNReal.ofReal_eq_ofReal_iff hc hα).mp (h1.symm.trans h2)
  · rintro rfl; exact hf

/-- Threshold characterization of the almost sure upper large $\Phi$-dimension: for `α ≥ 0` and
any large dimension function `Φ`, `upperPhiDimMeasure Φ (moranMeasure M ω) = ENNReal.ofReal α`
almost surely iff `Gfunc M ψ < ψ` for all `ψ > α` and `ψ ≤ Gfunc M ψ` for all `ψ ∈ [0, α)`. -/
theorem ae_upperPhiDimMeasure_eq_iff {Φ : ℝ → ℝ} (hΦ : IsLargeDimFunction Φ) {α : ℝ}
    (hα : 0 ≤ α) :
    (∀ᵐ ω ∂M.prodMeasure, upperPhiDimMeasure Φ (moranMeasure M ω) = ENNReal.ofReal α) ↔
      (∀ ψ > α, Gfunc M ψ < ψ) ∧ (∀ ψ, 0 ≤ ψ → ψ < α → ψ ≤ Gfunc M ψ) := by
  rw [ae_eq_ofReal_iff_eq M (supG_pos M).le hα (ae_upperPhiDimMeasure_eq_supG M hΦ)]
  constructor
  · rintro rfl
    exact ⟨fun ψ hψ ↦ (Gfunc_lt_self_iff_supG_lt M (hα.trans hψ.le)).mpr hψ,
      fun ψ hψ0 hψ ↦ (self_le_Gfunc_iff_le_supG M hψ0).mpr hψ.le⟩
  · rintro ⟨hgt, hlt⟩
    refine le_antisymm (le_of_forall_gt fun ψ hψ ↦
      (Gfunc_lt_self_iff_supG_lt M (hα.trans hψ.le)).mp (hgt ψ hψ)) ?_
    by_contra hlt_α; push Not at hlt_α
    let ψ : ℝ := (supG M + α) / 2
    have hψ0 : 0 ≤ ψ := by dsimp [ψ]; linarith [supG_pos M]
    exact (by dsimp [ψ]; linarith : supG M < ψ).not_ge
      ((self_le_Gfunc_iff_le_supG M hψ0).mp (hlt ψ hψ0 (by dsimp [ψ]; linarith)))

/-- Fixed-point sufficient condition for the almost sure upper large $\Phi$-dimension: if `α ≥ 0`
satisfies `Gfunc M α = α` and `Gfunc M ψ < ψ` for all `ψ > α`, then almost surely
`upperPhiDimMeasure Φ (moranMeasure M ω) = ENNReal.ofReal α`. -/
theorem ae_upperPhiDimMeasure_eq_of_fixedPoint {Φ : ℝ → ℝ} (hΦ : IsLargeDimFunction Φ) {α : ℝ}
    (hα : 0 ≤ α) (hfix : Gfunc M α = α) (hgt : ∀ ψ > α, Gfunc M ψ < ψ) :
    ∀ᵐ ω ∂M.prodMeasure, upperPhiDimMeasure Φ (moranMeasure M ω) = ENNReal.ofReal α := by
  refine (ae_upperPhiDimMeasure_eq_iff M hΦ hα).mpr ⟨hgt, fun ψ _ hψα ↦ ?_⟩
  by_contra hlt; push Not at hlt
  have hle := Hfunc_le_of_Gfunc_le_self M hlt.le (measurable_maxIndex M α)
  rw [Hfunc_maxIndex, hfix] at hle; linarith

/-- Threshold characterization of the almost sure lower large $\Phi$-dimension: for `α ≥ 0` and
any large dimension function `Φ`, `lowerPhiDimMeasure Φ (moranMeasure M ω) = ENNReal.ofReal α`
almost surely iff `GprimeFunc M ψ ≤ ψ` for all `ψ > α` and `ψ < GprimeFunc M ψ` for all
`ψ ∈ [0, α)`. -/
theorem ae_lowerPhiDimMeasure_eq_iff {Φ : ℝ → ℝ} (hΦ : IsLargeDimFunction Φ) {α : ℝ}
    (hα : 0 ≤ α) :
    (∀ᵐ ω ∂M.prodMeasure, lowerPhiDimMeasure Φ (moranMeasure M ω) = ENNReal.ofReal α) ↔
      (∀ ψ > α, GprimeFunc M ψ ≤ ψ) ∧ (∀ ψ, 0 ≤ ψ → ψ < α → ψ < GprimeFunc M ψ) := by
  rw [ae_eq_ofReal_iff_eq M (infGprime_pos M).le hα (ae_lowerPhiDimMeasure_eq_infGprime M hΦ)]
  constructor
  · rintro rfl
    exact ⟨fun ψ hψ ↦ (GprimeFunc_le_self_iff_infGprime_le M (hα.trans hψ.le)).mpr hψ.le,
      fun ψ hψ0 hψ ↦ (self_lt_GprimeFunc_iff_lt_infGprime M hψ0).mpr hψ⟩
  · rintro ⟨hgt, hlt⟩
    refine le_antisymm ?_ ?_
    · by_contra hgt_α; push Not at hgt_α
      let ψ : ℝ := (α + infGprime M) / 2
      have hψ_gt : α < ψ := by dsimp [ψ]; linarith
      exact (by dsimp [ψ]; linarith : ψ < infGprime M).not_ge
        ((GprimeFunc_le_self_iff_infGprime_le M (hα.trans hψ_gt.le)).mp (hgt ψ hψ_gt))
    · by_contra hlt_α; push Not at hlt_α
      let ψ : ℝ := (infGprime M + α) / 2
      have hψ0 : 0 ≤ ψ := by dsimp [ψ]; linarith [infGprime_pos M]
      exact (by dsimp [ψ]; linarith : infGprime M < ψ).not_ge
        ((self_lt_GprimeFunc_iff_lt_infGprime M hψ0).mp (hlt ψ hψ0 (by dsimp [ψ]; linarith))).le

/-- Fixed-point sufficient condition for the almost sure lower large $\Phi$-dimension: if `α ≥ 0`
satisfies `GprimeFunc M α = α` and `ψ < GprimeFunc M ψ` for all `ψ ∈ [0, α)`, then almost surely
`lowerPhiDimMeasure Φ (moranMeasure M ω) = ENNReal.ofReal α`. -/
theorem ae_lowerPhiDimMeasure_eq_of_fixedPoint {Φ : ℝ → ℝ} (hΦ : IsLargeDimFunction Φ) {α : ℝ}
    (hα : 0 ≤ α) (hfix : GprimeFunc M α = α) (hlt : ∀ ψ, 0 ≤ ψ → ψ < α → ψ < GprimeFunc M ψ) :
    ∀ᵐ ω ∂M.prodMeasure, lowerPhiDimMeasure Φ (moranMeasure M ω) = ENNReal.ofReal α := by
  refine (ae_lowerPhiDimMeasure_eq_iff M hΦ hα).mpr ⟨fun ψ hψα ↦ ?_, hlt⟩
  by_contra hgt; push Not at hgt
  have hge := le_Hfunc_of_self_le_GprimeFunc M hgt.le (measurable_minIndex M α)
  rw [Hfunc_minIndex, hfix] at hge; linarith

/-- For every large dimension function `Φ`, almost surely
`0 < lowerPhiDimMeasure Φ (moranMeasure M ω)` and `upperPhiDimMeasure Φ (moranMeasure M ω) < ⊤`. -/
theorem ae_lowerPhiDimMeasure_pos_and_upperPhiDimMeasure_lt_top {Φ : ℝ → ℝ}
    (hΦ : IsLargeDimFunction Φ) :
    ∀ᵐ ω ∂M.prodMeasure,
      0 < lowerPhiDimMeasure Φ (moranMeasure M ω) ∧
      upperPhiDimMeasure Φ (moranMeasure M ω) < ⊤ := by
  filter_upwards [ae_lowerPhiDimMeasure_eq_infGprime M hΦ,
    ae_upperPhiDimMeasure_eq_supG M hΦ] with ω hlow hup
  rw [hlow, hup]
  exact ⟨ENNReal.ofReal_pos.mpr (infGprime_pos M), ENNReal.ofReal_lt_top⟩

/-- Variational $H$-function characterization of the almost sure upper large $\Phi$-dimension:
`upperPhiDimMeasure Φ (moranMeasure M ω) = ENNReal.ofReal (sSup {H(χ) | Measurable χ})`. -/
theorem ae_upperPhiDimMeasure_eq_supH {Φ : ℝ → ℝ} (hΦ : IsLargeDimFunction Φ) :
    ∀ᵐ ω ∂M.prodMeasure,
      upperPhiDimMeasure Φ (moranMeasure M ω) =
        ENNReal.ofReal (sSup { y : ℝ | ∃ χ : 𝒜 × 𝒲 → Fin M.K, Measurable χ ∧ Hfunc M χ = y }) := by
  rw [supH_eq_supG M]; exact ae_upperPhiDimMeasure_eq_supG M hΦ

/-- Diagonal fixed-point equivalence for `sSup Hfunc`: for `t ≥ 0`,
`t = sSup {H(χ) | Measurable χ} ↔ Gfunc M t = t`. -/
theorem supH_eq_iff_Gfunc_eq_self {t : ℝ} (ht : 0 ≤ t) :
    t = sSup { y : ℝ | ∃ χ : 𝒜 × 𝒲 → Fin M.K, Measurable χ ∧ Hfunc M χ = y } ↔
      Gfunc M t = t := by
  rw [supH_eq_supG M, Gfunc_eq_self_iff M ht]

/-- Diagonal fixed-point characterization of the almost sure upper large $\Phi$-dimension:
for `t ≥ 0` and any large `Φ`, `upperPhiDimMeasure Φ (moranMeasure M ω) = ENNReal.ofReal t`
almost surely iff `Gfunc M t = t`. -/
theorem ae_upperPhiDimMeasure_eq_iff_Gfunc_eq_self {Φ : ℝ → ℝ} (hΦ : IsLargeDimFunction Φ)
    {t : ℝ} (ht : 0 ≤ t) :
    (∀ᵐ ω ∂M.prodMeasure, upperPhiDimMeasure Φ (moranMeasure M ω) = ENNReal.ofReal t) ↔
      Gfunc M t = t := by
  rw [ae_eq_ofReal_iff_eq M (supG_pos M).le ht (ae_upperPhiDimMeasure_eq_supG M hΦ),
    Gfunc_eq_self_iff M ht, eq_comm]

/-- Variational $H$-function characterization of the almost sure lower large $\Phi$-dimension:
`lowerPhiDimMeasure Φ (moranMeasure M ω) = ENNReal.ofReal (sInf {H(χ) | Measurable χ})`. -/
theorem ae_lowerPhiDimMeasure_eq_infH {Φ : ℝ → ℝ} (hΦ : IsLargeDimFunction Φ) :
    ∀ᵐ ω ∂M.prodMeasure,
      lowerPhiDimMeasure Φ (moranMeasure M ω) =
        ENNReal.ofReal (sInf { y : ℝ | ∃ χ : 𝒜 × 𝒲 → Fin M.K, Measurable χ ∧ Hfunc M χ = y }) := by
  rw [infH_eq_infGprime M]; exact ae_lowerPhiDimMeasure_eq_infGprime M hΦ

/-- Diagonal fixed-point equivalence for `sInf Hfunc`: for `t ≥ 0`,
`t = sInf {H(χ) | Measurable χ} ↔ GprimeFunc M t = t`. -/
theorem infH_eq_iff_GprimeFunc_eq_self {t : ℝ} (ht : 0 ≤ t) :
    t = sInf { y : ℝ | ∃ χ : 𝒜 × 𝒲 → Fin M.K, Measurable χ ∧ Hfunc M χ = y } ↔
      GprimeFunc M t = t := by
  rw [infH_eq_infGprime M, GprimeFunc_eq_self_iff M ht]

/-- Diagonal fixed-point characterization of the almost sure lower large $\Phi$-dimension:
for `t ≥ 0` and any large `Φ`, `lowerPhiDimMeasure Φ (moranMeasure M ω) = ENNReal.ofReal t`
almost surely iff `GprimeFunc M t = t`. -/
theorem ae_lowerPhiDimMeasure_eq_iff_GprimeFunc_eq_self {Φ : ℝ → ℝ} (hΦ : IsLargeDimFunction Φ)
    {t : ℝ} (ht : 0 ≤ t) :
    (∀ᵐ ω ∂M.prodMeasure, lowerPhiDimMeasure Φ (moranMeasure M ω) = ENNReal.ofReal t) ↔
      GprimeFunc M t = t := by
  rw [ae_eq_ofReal_iff_eq M (infGprime_pos M).le ht (ae_lowerPhiDimMeasure_eq_infGprime M hΦ),
    GprimeFunc_eq_self_iff M ht, eq_comm]

end MainTheorems

/-! ### Finite-alphabet continuity of almost sure large $\Phi$-dimensions -/

section FiniteAlphabetDimensionContinuity

/-- For a random Moran model over finite discrete parameter spaces `𝒜` and `𝒲`, the almost sure
upper large $\Phi$-dimension coincides with the continuous parameter function `finiteSupG`. -/
theorem ae_upperPhiDimMeasure_eq_finiteSupG {𝒜 𝒲 : Type*} [Fintype 𝒜] [Fintype 𝒲]
    [MeasurableSpace 𝒜] [MeasurableSingletonClass 𝒜]
    [MeasurableSpace 𝒲] [MeasurableSingletonClass 𝒲]
    (M : RandomMoranModel 𝒜 𝒲) {Φ : ℝ → ℝ} (hΦ : IsLargeDimFunction Φ) :
    ∀ᵐ ω ∂M.prodMeasure,
      upperPhiDimMeasure Φ (moranMeasure M ω) =
        ENNReal.ofReal (finiteSupG M.K M.P M.toMoranIFSFamily.ratio M.weight) := by
  rw [finiteSupG_eq_supG M]; exact ae_upperPhiDimMeasure_eq_supG M hΦ

/-- For a random Moran model over finite discrete parameter spaces `𝒜` and `𝒲`, the almost sure
lower large $\Phi$-dimension coincides with the continuous parameter function `finiteInfGprime`. -/
theorem ae_lowerPhiDimMeasure_eq_finiteInfGprime {𝒜 𝒲 : Type*} [Fintype 𝒜] [Fintype 𝒲]
    [MeasurableSpace 𝒜] [MeasurableSingletonClass 𝒜]
    [MeasurableSpace 𝒲] [MeasurableSingletonClass 𝒲]
    (M : RandomMoranModel 𝒜 𝒲) {Φ : ℝ → ℝ} (hΦ : IsLargeDimFunction Φ) :
    ∀ᵐ ω ∂M.prodMeasure,
      lowerPhiDimMeasure Φ (moranMeasure M ω) =
        ENNReal.ofReal (finiteInfGprime M.K M.P M.toMoranIFSFamily.ratio M.weight) := by
  rw [finiteInfGprime_eq_infGprime M]; exact ae_lowerPhiDimMeasure_eq_infGprime M hΦ

/-- The `ℝ≥0∞`-valued almost sure upper large $\Phi$-dimension formula `ENNReal.ofReal ∘ finiteSupG`
varies continuously in the scaling ratios and probability weights on `ValidFiniteParams 𝒜 𝒲 K`. -/
theorem continuousOn_ofReal_finiteSupG {𝒜 𝒲 : Type*} [Fintype 𝒜] [Fintype 𝒲]
    [MeasurableSpace 𝒜] [MeasurableSingletonClass 𝒜]
    [MeasurableSpace 𝒲] [MeasurableSingletonClass 𝒲]
    (K : ℕ) (hK : 0 < K) (P : Measure (𝒜 × 𝒲)) [IsProbabilityMeasure P] :
    ContinuousOn
      (fun ap : (𝒜 → Fin K → ℝ) × (𝒲 → Fin K → ℝ) ↦ ENNReal.ofReal (finiteSupG K P ap.1 ap.2))
      (ValidFiniteParams 𝒜 𝒲 K) :=
  ENNReal.continuous_ofReal.comp_continuousOn (continuousOn_finiteSupG K hK P)

/-- The `ℝ≥0∞`-valued almost sure lower large $\Phi$-dimension formula
`ENNReal.ofReal ∘ finiteInfGprime` varies continuously in the scaling ratios and probability
weights on `ValidFiniteParams 𝒜 𝒲 K`. -/
theorem continuousOn_ofReal_finiteInfGprime {𝒜 𝒲 : Type*} [Fintype 𝒜] [Fintype 𝒲]
    [MeasurableSpace 𝒜] [MeasurableSingletonClass 𝒜]
    [MeasurableSpace 𝒲] [MeasurableSingletonClass 𝒲]
    (K : ℕ) (hK : 0 < K) (P : Measure (𝒜 × 𝒲)) [IsProbabilityMeasure P] :
    ContinuousOn
      (fun ap : (𝒜 → Fin K → ℝ) × (𝒲 → Fin K → ℝ) ↦ ENNReal.ofReal (finiteInfGprime K P ap.1 ap.2))
      (ValidFiniteParams 𝒜 𝒲 K) :=
  ENNReal.continuous_ofReal.comp_continuousOn (continuousOn_finiteInfGprime K hK P)

end FiniteAlphabetDimensionContinuity

/-! ### Almost sure Hausdorff dimension of `moranSet` and general comparison with `D` -/

section HausdorffDimensionAndGap

private lemma naturalWeight_sum_eq_one {𝒜 : Type*} [MeasurableSpace 𝒜] (F : MoranIFSFamily 𝒜)
    (u : 𝒜) : ∑ i : Fin F.K, naturalWeight F u i = 1 := by
  simp only [naturalWeight_def, ← Finset.sum_div]
  exact div_self (sum_rpow_ratio_pos F u _).ne'

private noncomputable def naturalPair {𝒜 : Type*} [MeasurableSpace 𝒜] (F : MoranIFSFamily 𝒜)
    (u : 𝒜) : 𝒜 × ProbSimplex F.K :=
  (u, ⟨naturalWeight F u, fun i ↦ (naturalWeight_pos F u i).le, naturalWeight_sum_eq_one F u⟩)

private lemma measurable_naturalPair {𝒜 : Type*} [MeasurableSpace 𝒜] (F : MoranIFSFamily 𝒜) :
    Measurable (naturalPair F) :=
  measurable_id.prodMk (Measurable.subtype_mk (measurable_pi_iff.mpr (measurable_naturalWeight F)))

/-- The natural Gibbs dependent-weight random Moran model on `F`, assigning weight
`a(i, u)^D / ∑ j, a(j, u)^D` to branch `i`. -/
private noncomputable def naturalModel {𝒜 : Type*} [MeasurableSpace 𝒜] (F : MoranIFSFamily 𝒜) :
    RandomMoranModel 𝒜 (ProbSimplex F.K) :=
  F.dependentWeightModel (naturalWeight F) (measurable_naturalWeight F)
    (fun u i ↦ (naturalWeight_pos F u i).le) (naturalWeight_sum_eq_one F)
    (by
      refine ⟨1, zero_lt_one, fun i ↦ ?_⟩
      let D := hausdorffDimParam F; have hD0 : 0 ≤ D := hausdorffDimParam_nonneg F
      let δ : ℝ := F.A ^ D / ((F.K : ℝ) * F.B ^ D)
      have hδ_pos : 0 < δ :=
        div_pos (Real.rpow_pos_of_pos F.A_pos D)
          (mul_pos (Nat.cast_pos.mpr F.K_pos) (Real.rpow_pos_of_pos F.B_pos D))
      have hle : ∀ u : 𝒜, (ENNReal.ofReal (naturalWeight F u i)) ^ (-(1 : ℝ)) ≤
          ENNReal.ofReal δ⁻¹ := fun u ↦ by
        have hlo : δ ≤ naturalWeight F u i := by
          have hnum := Real.rpow_le_rpow F.A_pos.le (F.A_le_ratio u i) hD0
          have hden : ∑ j : Fin F.K, F.ratio u j ^ D ≤ (F.K : ℝ) * F.B ^ D :=
            (Finset.sum_le_sum fun j _ ↦
              Real.rpow_le_rpow (F.ratio_pos u j).le (F.ratio_le_B u j) hD0).trans_eq (by simp)
          exact div_le_div₀ (Real.rpow_pos_of_pos (F.ratio_pos u i) D).le hnum
            (sum_rpow_ratio_pos F u D) hden
        rw [ENNReal.rpow_neg_one, ← ENNReal.ofReal_inv_of_pos (naturalWeight_pos F u i)]
        exact ENNReal.ofReal_le_ofReal (inv_anti₀ hδ_pos hlo)
      calc ∫⁻ u, (ENNReal.ofReal (naturalWeight F u i)) ^ (-(1 : ℝ)) ∂F.Q
          ≤ ∫⁻ _u, ENNReal.ofReal δ⁻¹ ∂F.Q := lintegral_mono hle
        _ = ENNReal.ofReal δ⁻¹ := by simp
        _ < ⊤ := ENNReal.ofReal_lt_top)

private lemma naturalModel_ae_weight_eq {𝒜 : Type*} [MeasurableSpace 𝒜] (F : MoranIFSFamily 𝒜)
    {χ : 𝒜 × ProbSimplex F.K → Fin (naturalModel F).K} (hχ : Measurable χ) :
    ∀ᵐ p ∂(naturalModel F).P,
      (naturalModel F).weight p.2 (χ p) =
        (naturalModel F).toMoranIFSFamily.ratio p.1 (χ p) ^
          hausdorffDimParam (naturalModel F).toMoranIFSFamily /
          ∑ i : Fin (naturalModel F).K,
            (naturalModel F).toMoranIFSFamily.ratio p.1 i ^
              hausdorffDimParam (naturalModel F).toMoranIFSFamily := by
  let M := naturalModel F
  let D := hausdorffDimParam M.toMoranIFSFamily
  have hset : MeasurableSet { p : 𝒜 × ProbSimplex F.K |
      M.weight p.2 (χ p) =
        M.toMoranIFSFamily.ratio p.1 (χ p) ^ D /
          ∑ i : Fin M.K, M.toMoranIFSFamily.ratio p.1 i ^ D } :=
    measurableSet_eq_fun (measurable_weight_comp M hχ)
      (((measurable_ratio_comp M hχ).pow_const D).div
        (Finset.measurable_sum Finset.univ fun i _ ↦
          ((M.measurable_ratio i).comp measurable_fst).pow_const D))
  have hP_eq : M.P = F.Q.map (naturalPair F) := rfl
  change M.P { p : 𝒜 × ProbSimplex F.K |
      M.weight p.2 (χ p) =
        M.toMoranIFSFamily.ratio p.1 (χ p) ^ D /
          ∑ i : Fin M.K, M.toMoranIFSFamily.ratio p.1 i ^ D }ᶜ = 0
  rw [hP_eq, Measure.map_apply (measurable_naturalPair F) hset.compl]
  have hpre : naturalPair F ⁻¹' { p : 𝒜 × ProbSimplex F.K |
      M.weight p.2 (χ p) =
        M.toMoranIFSFamily.ratio p.1 (χ p) ^ D /
          ∑ i : Fin M.K, M.toMoranIFSFamily.ratio p.1 i ^ D }ᶜ = ∅ := by
    ext u
    simp only [mem_preimage, mem_compl_iff, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_not]
    exact naturalWeight_def F u (χ (naturalPair F u))
  rw [hpre, measure_empty]

private lemma naturalModel_supG_eq {𝒜 : Type*} [MeasurableSpace 𝒜] (F : MoranIFSFamily 𝒜) :
    supG (naturalModel F) = hausdorffDimParam F := by
  let M := naturalModel F
  have hG_D : Gfunc M (hausdorffDimParam M.toMoranIFSFamily) =
      hausdorffDimParam M.toMoranIFSFamily :=
    (Gfunc_hausdorffDimParam_eq_iff M).mpr
      (naturalModel_ae_weight_eq F (measurable_maxIndex M (hausdorffDimParam M.toMoranIFSFamily)))
  exact ((Gfunc_eq_self_iff M (hausdorffDimParam_nonneg M.toMoranIFSFamily)).mp hG_D).symm

private lemma naturalModel_infGprime_eq {𝒜 : Type*} [MeasurableSpace 𝒜] (F : MoranIFSFamily 𝒜) :
    infGprime (naturalModel F) = hausdorffDimParam F := by
  let M := naturalModel F
  have hGp_D : GprimeFunc M (hausdorffDimParam M.toMoranIFSFamily) =
      hausdorffDimParam M.toMoranIFSFamily :=
    (GprimeFunc_hausdorffDimParam_eq_iff M).mpr
      (naturalModel_ae_weight_eq F (measurable_minIndex M (hausdorffDimParam M.toMoranIFSFamily)))
  exact ((GprimeFunc_eq_self_iff M (hausdorffDimParam_nonneg M.toMoranIFSFamily)).mp hGp_D).symm

/-- Hambly's almost sure Hausdorff dimension formula for the random Moran attractor:
under the product IFS law `Measure.infinitePi (fun _ : ℕ ↦ F.Q)`, almost surely
`dimH (moranSet F u) = ENNReal.ofReal (hausdorffDimParam F)`. -/
theorem ae_dimH_moranSet_eq {𝒜 : Type*} [MeasurableSpace 𝒜] (F : MoranIFSFamily 𝒜) :
    ∀ᵐ u ∂Measure.infinitePi (fun _ : ℕ ↦ F.Q),
      dimH (moranSet F u) = ENNReal.ofReal (hausdorffDimParam F) := by
  let M := naturalModel F
  have hΦ : IsLargeDimFunction (fun _ : ℝ ↦ (1 : ℝ)) := isLargeDimFunction_const zero_lt_one
  have hae_M : ∀ᵐ ω ∂M.prodMeasure,
      dimH (moranSet F (Prod.fst ∘ ω)) = ENNReal.ofReal (hausdorffDimParam F) := by
    filter_upwards [ae_support_moranMeasure_eq_moranSet M,
      ae_lowerPhiDimMeasure_eq_infGprime M hΦ,
      ae_upperPhiDimMeasure_eq_supG M hΦ] with ω hsupp hlow hup
    rw [naturalModel_infGprime_eq F] at hlow
    rw [naturalModel_supG_eq F] at hup
    have hsupp' : (moranMeasure M ω).support = moranSet F (Prod.fst ∘ ω) := hsupp
    have hle1 : ENNReal.ofReal (hausdorffDimParam F) ≤ dimH (moranSet F (Prod.fst ∘ ω)) := by
      rw [← hlow, ← hsupp']
      exact lowerPhiDimMeasure_le_dimH_support hΦ.1 (hsupp' ▸ moranMeasure_compl_moranSet M ω)
    have hle2 : dimH (moranSet F (Prod.fst ∘ ω)) ≤ ENNReal.ofReal (hausdorffDimParam F) := by
      rw [← hup, ← hsupp']
      exact dimH_support_le_upperPhiDimMeasure hΦ.1
        (hsupp' ▸ (moranSet_compact F (Prod.fst ∘ ω)).totallyBounded)
    exact le_antisymm hle2 hle1
  let ψ : (ℕ → 𝒜) → (ℕ → 𝒜 × ProbSimplex F.K) := fun u n ↦ naturalPair F (u n)
  have hmeas_ψ : Measurable ψ :=
    measurable_pi_iff.mpr fun n ↦ (measurable_naturalPair F).comp (measurable_pi_apply n)
  have hmap_Q : (Measure.infinitePi (fun _ : ℕ ↦ F.Q)).map ψ = M.prodMeasure := by
    rw [Measure.infinitePi_map_pi (fun _ : ℕ ↦ F.Q) (fun _ ↦ measurable_naturalPair F)]; rfl
  have hmp_ψ : MeasurePreserving ψ (Measure.infinitePi (fun _ : ℕ ↦ F.Q)) M.prodMeasure :=
    ⟨hmeas_ψ, hmap_Q⟩
  exact hmp_ψ.quasiMeasurePreserving.ae hae_M

/-- Almost sure Hausdorff dimension of `moranSet M.toMoranIFSFamily (Prod.fst ∘ ω)` under the
joint product measure `M.prodMeasure`. -/
theorem ae_prodMeasure_dimH_moranSet_eq {𝒜 𝒲 : Type*} [MeasurableSpace 𝒜] [MeasurableSpace 𝒲]
    (M : RandomMoranModel 𝒜 𝒲) :
    ∀ᵐ ω ∂M.prodMeasure,
      dimH (moranSet M.toMoranIFSFamily (Prod.fst ∘ ω)) =
        ENNReal.ofReal (hausdorffDimParam M.toMoranIFSFamily) := by
  let π : (ℕ → 𝒜 × 𝒲) → (ℕ → 𝒜) := fun ω n ↦ (ω n).1
  have hmeas_π : Measurable π :=
    measurable_pi_iff.mpr fun n ↦ measurable_fst.comp (measurable_pi_apply n)
  have hmap : M.prodMeasure.map π = Measure.infinitePi (fun _ : ℕ ↦ M.Q) := by
    rw [RandomMoranModel.prodMeasure_def,
      Measure.infinitePi_map_pi (fun _ : ℕ ↦ M.P) (fun _ ↦ measurable_fst)]
    simp only [M.map_fst_P]
  have hmp_π : MeasurePreserving π M.prodMeasure (Measure.infinitePi (fun _ : ℕ ↦ M.Q)) :=
    ⟨hmeas_π, hmap⟩
  exact hmp_π.quasiMeasurePreserving.ae (ae_dimH_moranSet_eq M.toMoranIFSFamily)

section GeneralGapMeasure

variable {𝒜 𝒲 : Type*} [MeasurableSpace 𝒜] [MeasurableSpace 𝒲] (M : RandomMoranModel 𝒜 𝒲)

/-- General lower bound on the almost sure upper large $\Phi$-dimension by `D`:
for every large dimension function `Φ`, almost surely
`ENNReal.ofReal (hausdorffDimParam M.toMoranIFSFamily) ≤
upperPhiDimMeasure Φ (moranMeasure M ω)`. -/
theorem ae_hausdorffDimParam_le_upperPhiDimMeasure {Φ : ℝ → ℝ} (hΦ : IsLargeDimFunction Φ) :
    ∀ᵐ ω ∂M.prodMeasure,
      ENNReal.ofReal (hausdorffDimParam M.toMoranIFSFamily) ≤
        upperPhiDimMeasure Φ (moranMeasure M ω) := by
  filter_upwards [ae_upperPhiDimMeasure_eq_supG M hΦ] with ω hω
  rw [hω]; exact ENNReal.ofReal_le_ofReal (hausdorffDimParam_le_supG M)

/-- Equality characterization at `D` for the upper large $\Phi$-dimension:
`upperPhiDimMeasure Φ (moranMeasure M ω) = ENNReal.ofReal D` almost surely iff
`weight p.2 (maxIndex M D p) = naturalWeight p.1 (maxIndex M D p)` almost surely under `M.P`. -/
theorem ae_upperPhiDimMeasure_eq_hausdorffDimParam_iff {Φ : ℝ → ℝ} (hΦ : IsLargeDimFunction Φ) :
    let D := hausdorffDimParam M.toMoranIFSFamily
    (∀ᵐ ω ∂M.prodMeasure, upperPhiDimMeasure Φ (moranMeasure M ω) = ENNReal.ofReal D) ↔
      ∀ᵐ p ∂M.P, M.weight p.2 (maxIndex M D p) =
        M.toMoranIFSFamily.ratio p.1 (maxIndex M D p) ^ D /
          ∑ i : Fin M.K, M.toMoranIFSFamily.ratio p.1 i ^ D :=
  (ae_upperPhiDimMeasure_eq_iff_Gfunc_eq_self M hΦ
      (hausdorffDimParam_nonneg M.toMoranIFSFamily)).trans
    (Gfunc_hausdorffDimParam_eq_iff M)

/-- Strict upper gap: if `D < Gfunc M D`, then almost surely
`ENNReal.ofReal D < upperPhiDimMeasure Φ (moranMeasure M ω)` for every large `Φ`. -/
theorem ae_hausdorffDimParam_lt_upperPhiDimMeasure_of_lt_Gfunc {Φ : ℝ → ℝ}
    (hΦ : IsLargeDimFunction Φ)
    (hlt : hausdorffDimParam M.toMoranIFSFamily <
      Gfunc M (hausdorffDimParam M.toMoranIFSFamily)) :
    ∀ᵐ ω ∂M.prodMeasure,
      ENNReal.ofReal (hausdorffDimParam M.toMoranIFSFamily) <
        upperPhiDimMeasure Φ (moranMeasure M ω) := by
  filter_upwards [ae_upperPhiDimMeasure_eq_supG M hΦ] with ω hω
  rw [hω]
  exact (ENNReal.ofReal_lt_ofReal_iff (supG_pos M)).mpr
    (hausdorffDimParam_lt_supG_of_lt_Gfunc M hlt)

/-- General upper bound on the almost sure lower large $\Phi$-dimension by `D`:
for every large dimension function `Φ`, almost surely
`lowerPhiDimMeasure Φ (moranMeasure M ω) ≤
ENNReal.ofReal (hausdorffDimParam M.toMoranIFSFamily)`. -/
theorem ae_lowerPhiDimMeasure_le_hausdorffDimParam {Φ : ℝ → ℝ} (hΦ : IsLargeDimFunction Φ) :
    ∀ᵐ ω ∂M.prodMeasure,
      lowerPhiDimMeasure Φ (moranMeasure M ω) ≤
        ENNReal.ofReal (hausdorffDimParam M.toMoranIFSFamily) := by
  filter_upwards [ae_lowerPhiDimMeasure_eq_infGprime M hΦ] with ω hω
  rw [hω]; exact ENNReal.ofReal_le_ofReal (infGprime_le_hausdorffDimParam M)

/-- Equality characterization at `D` for the lower large $\Phi$-dimension:
`lowerPhiDimMeasure Φ (moranMeasure M ω) = ENNReal.ofReal D` almost surely iff
`weight p.2 (minIndex M D p) = naturalWeight p.1 (minIndex M D p)` almost surely under `M.P`. -/
theorem ae_lowerPhiDimMeasure_eq_hausdorffDimParam_iff {Φ : ℝ → ℝ} (hΦ : IsLargeDimFunction Φ) :
    let D := hausdorffDimParam M.toMoranIFSFamily
    (∀ᵐ ω ∂M.prodMeasure, lowerPhiDimMeasure Φ (moranMeasure M ω) = ENNReal.ofReal D) ↔
      ∀ᵐ p ∂M.P, M.weight p.2 (minIndex M D p) =
        M.toMoranIFSFamily.ratio p.1 (minIndex M D p) ^ D /
          ∑ i : Fin M.K, M.toMoranIFSFamily.ratio p.1 i ^ D :=
  (ae_lowerPhiDimMeasure_eq_iff_GprimeFunc_eq_self M hΦ
      (hausdorffDimParam_nonneg M.toMoranIFSFamily)).trans
    (GprimeFunc_hausdorffDimParam_eq_iff M)

/-- Strict lower gap: if `GprimeFunc M D < D`, then almost surely
`lowerPhiDimMeasure Φ (moranMeasure M ω) < ENNReal.ofReal D` for every large `Φ`. -/
theorem ae_lowerPhiDimMeasure_lt_hausdorffDimParam_of_GprimeFunc_lt {Φ : ℝ → ℝ}
    (hΦ : IsLargeDimFunction Φ)
    (hlt : GprimeFunc M (hausdorffDimParam M.toMoranIFSFamily) <
      hausdorffDimParam M.toMoranIFSFamily) :
    ∀ᵐ ω ∂M.prodMeasure,
      lowerPhiDimMeasure Φ (moranMeasure M ω) <
        ENNReal.ofReal (hausdorffDimParam M.toMoranIFSFamily) := by
  filter_upwards [ae_lowerPhiDimMeasure_eq_infGprime M hΦ] with ω hω
  rw [hω]
  exact (ENNReal.ofReal_lt_ofReal_iff (hausdorffDimParam_pos M.toMoranIFSFamily)).mpr
    (infGprime_lt_hausdorffDimParam_of_GprimeFunc_lt M hlt)

/-- Almost sure sandwich between the lower $\Phi$-dimension of `moranMeasure M ω`, the Hausdorff
dimension of `moranSet`, and the upper $\Phi$-dimension of `moranMeasure M ω` for every large
dimension function `Φ`. -/
theorem ae_lowerPhiDimMeasure_le_dimH_moranSet_le_upperPhiDimMeasure {Φ : ℝ → ℝ}
    (hΦ : IsLargeDimFunction Φ) :
    ∀ᵐ ω ∂M.prodMeasure,
      lowerPhiDimMeasure Φ (moranMeasure M ω) ≤
        dimH (moranSet M.toMoranIFSFamily (Prod.fst ∘ ω)) ∧
      dimH (moranSet M.toMoranIFSFamily (Prod.fst ∘ ω)) ≤
        upperPhiDimMeasure Φ (moranMeasure M ω) := by
  filter_upwards [ae_prodMeasure_dimH_moranSet_eq M,
    ae_lowerPhiDimMeasure_le_hausdorffDimParam M hΦ,
    ae_hausdorffDimParam_le_upperPhiDimMeasure M hΦ] with ω hdim hlow hup
  rw [hdim]; exact ⟨hlow, hup⟩

end GeneralGapMeasure

end HausdorffDimensionAndGap


end Papers.arxiv_2604_09899
