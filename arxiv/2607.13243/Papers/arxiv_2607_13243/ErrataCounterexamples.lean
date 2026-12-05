module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xuyuan Wang, Donglin Han, Michael Y. Li,
   "MCMC Methods for Parameter Inference in Structurally Nonidentifiable Models",
   arXiv:2607.13243 (v1), https://arxiv.org/abs/2607.13243. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_13243.CoordinatePartitionProposals
public import Papers.arxiv_2607_13243.PseudoMarginalMCMC

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import TauCeti.Probability.Distributions.Uniform.Basic
import TauCeti.Probability.Kernel.Composition.Power

/-!
# Errata Counterexamples: Importance Resampling Variance and Pseudo-Marginal Conditioning

Formalizes three compiling counterexamples on continuous Euclidean spaces and
`PseudoMarginalAssumptions` witnesses refuting literal errata in the importance-resampling and
pseudo-marginal analysis of `arXiv:2607.13243v1`:
1. `erratum_lem_3_4_variance_and_uniform_const`: disproves the claim in the proof of
   `\label{lem:3.4}` that `\mathrm{Var}[w \varphi] \le \mathrm{Var}[w]` when `\|\varphi\|_\infty
   \le 1`, and proves on a 1D Euclidean fiber `{1} × (1, 2] ⊂ ℝ²` with strictly positive weights
   `0 < w` that no constant `C(M_2)` depending solely on `M_2 = \int w^2\,d\mu` can yield a
   universal `N^{-1/2}` total-variation bound.
2. `erratum_thm_weak_tv_unweighted_not_invariant`: instantiates a genuine
   `PseudoMarginalAssumptions 2 1 2 (EuclideanSpace ℝ (Fin 2))` model on `Θ = [1, 2]^2` and proves
   that the literal unweighted measure `\Pi(dc, dU) \propto \tilde{\pi}_{\mathcal{C}}(c)\,
   \mu_{N, c}(dU)` from `\label{thm:weak-tv}`(i) is not invariant under `pseudoMarginalKernel`.
3. `erratum_thm_weak_tv_k0_and_coupled_conditional`: on genuine
   `PseudoMarginalAssumptions 2 1 1 (EuclideanSpace ℝ (Fin 2))` models on `Θ = [1, 2]^2`, proves
   that literal `\eqref{eq:weak-tv}` fails at `k = 0` (`tvDist = 2 > 0` while both RHS terms are
   `0`), and that under Algorithm `\label{alg:IAPMCMC}` Line 1 initialization `ρ₀ = ρ_C ⊗ₘ μ_{N, c}`
   the `k = 1` joint law `ρ₁` couples `(c₁, U₁)` so `ρ₁ ≠ (ρ₁.map Prod.fst) ⊗ₘ iidFiberKernel`.

## Main declarations
- `Papers.arxiv_2607_13243.erratum_lem_3_4_variance_and_uniform_const`
- `Papers.arxiv_2607_13243.erratum_thm_weak_tv_unweighted_not_invariant`
- `Papers.arxiv_2607_13243.erratum_thm_weak_tv_k0_and_coupled_conditional`

## Source correspondence
- `Journal_of_Computational_and_Graphical_Statistics_template.tex`:
  Lemma `\label{lem:3.4}` (L2185–2469), Assumption `\label{ass:rational}` (L2558–2628), Theorem
  `\label{thm:weak-tv}` / `\eqref{eq:weak-tv}` (L2630–2847), and Algorithm `\label{alg:IAPMCMC}`
  (L3024–3087).
-/

public section

noncomputable section

open MeasureTheory Measure Set Filter Function ProbabilityTheory MvPolynomial
open scoped ENNReal Topology

namespace Papers.arxiv_2607_13243

/-! ### Positive-Dimensional Fiber and `PseudoMarginalAssumptions` Helpers -/

private noncomputable abbrev ceFiberLine (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![1, t]

private lemma measurable_ceFiberLine : Measurable ceFiberLine :=
  (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).measurable.comp (measurable_pi_iff.mpr fun k ↦ by
    fin_cases k
    · exact measurable_const
    · exact measurable_id)

private lemma uniformMeasure_one_two_Ioc {a b : ℝ} (ha1 : 1 ≤ a) (hb2 : b ≤ 2) :
    TauCeti.Probability.uniformMeasure (1 : ℝ) 2 (Ioc a b) = ENNReal.ofReal (b - a) := by
  rw [TauCeti.Probability.uniformMeasure_apply]
  have hinter : Ioc a b ∩ Ioc (1 : ℝ) 2 = Ioc a b := by
    ext t
    simp only [mem_inter_iff, mem_Ioc]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, lt_of_le_of_lt ha1 h.1, h.2.trans hb2⟩⟩
  rw [hinter, Real.volume_Ioc, show (2 : ℝ) - 1 = 1 by norm_num, ENNReal.ofReal_one, inv_one,
    one_mul]

private lemma uniformMeasure_one_two_Iic {a : ℝ} (ha2 : a ≤ 2) :
    TauCeti.Probability.uniformMeasure (1 : ℝ) 2 {t : ℝ | t ≤ a} = ENNReal.ofReal (a - 1) := by
  rw [TauCeti.Probability.uniformMeasure_apply]
  have hinter : ({t : ℝ | t ≤ a} ∩ Ioc (1 : ℝ) 2) = Ioc 1 a := by
    ext t
    simp only [mem_inter_iff, mem_ofPred_eq, mem_Ioc]
    exact ⟨fun ⟨ht, h1, _⟩ ↦ ⟨h1, ht⟩, fun ⟨h1, ht⟩ ↦ ⟨ht, h1, ht.trans ha2⟩⟩
  rw [hinter, Real.volume_Ioc, show (2 : ℝ) - 1 = 1 by norm_num, ENNReal.ofReal_one, inv_one,
    one_mul]

private lemma uniformMeasure_one_two_Ioi {a : ℝ} (ha1 : 1 ≤ a) :
    TauCeti.Probability.uniformMeasure (1 : ℝ) 2 {t : ℝ | a < t} = ENNReal.ofReal (2 - a) := by
  rw [TauCeti.Probability.uniformMeasure_apply]
  have hinter : ({t : ℝ | a < t} ∩ Ioc (1 : ℝ) 2) = Ioc a 2 := by
    ext t
    simp only [mem_inter_iff, mem_ofPred_eq, mem_Ioc]
    exact ⟨fun ⟨ht, _, h2⟩ ↦ ⟨ht, h2⟩, fun ⟨ht, h2⟩ ↦ ⟨ht, ha1.trans_lt ht, h2⟩⟩
  rw [hinter, Real.volume_Ioc, show (2 : ℝ) - 1 = 1 by norm_num, ENNReal.ofReal_one, inv_one,
    one_mul]

private lemma integral_ite_le_uniformMeasure_one_two {a : ℝ} (ha1 : 1 ≤ a) (ha2 : a ≤ 2)
    (c₁ c₂ : ℝ) :
    ∫ t, (if t ≤ a then c₁ else c₂) ∂(TauCeti.Probability.uniformMeasure (1 : ℝ) 2) =
      (a - 1) * c₁ + (2 - a) * c₂ := by
  let U := TauCeti.Probability.uniformMeasure (1 : ℝ) 2
  have : IsProbabilityMeasure U := TauCeti.Probability.isProbabilityMeasure_uniformMeasure
    (by norm_num)
  let A : Set ℝ := {t : ℝ | t ≤ a}
  have hA : MeasurableSet A := measurableSet_le measurable_id measurable_const
  have hAc : Aᶜ = {t : ℝ | a < t} := by ext t; simp [A]
  have hsplit : (fun t ↦ if t ≤ a then c₁ else c₂) =
      fun t ↦ A.indicator (fun _ ↦ c₁) t + Aᶜ.indicator (fun _ ↦ c₂) t := by
    ext t
    by_cases ht : t ≤ a
    · simp [A, ht]
    · simp [A, ht]
  have hi1 : Integrable (A.indicator (fun _ ↦ c₁)) U := (integrable_const c₁).indicator hA
  have hi2 : Integrable (Aᶜ.indicator (fun _ ↦ c₂)) U := (integrable_const c₂).indicator hA.compl
  rw [hsplit, integral_add hi1 hi2, integral_indicator hA, integral_indicator hA.compl,
    setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul, Measure.real, Measure.real,
    hAc, uniformMeasure_one_two_Iic ha2, uniformMeasure_one_two_Ioi ha1,
    ENNReal.toReal_ofReal (sub_nonneg.mpr ha1), ENNReal.toReal_ofReal (sub_nonneg.mpr ha2)]

private noncomputable abbrev cePMMap : RationalCombinationMap 2 1 where
  num := ![MvPolynomial.X 0]
  den := ![1]

private noncomputable abbrev cePMDom : Set (EuclideanSpace ℝ (Fin 2)) := coordBox ![1, 1] ![2, 2]

private noncomputable abbrev cePMRange : Set (EuclideanSpace ℝ (Fin 1)) := cePMMap.eval '' cePMDom

private noncomputable def cePMProj : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 1) where
  toFun v := WithLp.toLp 2 ![v 0]
  map_add' u v := by ext j; fin_cases j; simp
  map_smul' r v := by ext j; fin_cases j; simp
  cont := (PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).comp (continuous_pi fun j ↦ by
    fin_cases j; exact (EuclideanSpace.proj (0 : Fin 2)).continuous)

private lemma cePMMap_eval (θ : EuclideanSpace ℝ (Fin 2)) : cePMMap.eval θ = cePMProj θ := by
  ext j; fin_cases j; simp [cePMMap, cePMProj, RationalCombinationMap.eval_apply, evalPoly_apply]

private lemma cePMRange_eq : cePMRange = coordBox ![1] ![2] := by
  ext c
  constructor
  · rintro ⟨θ, hθ, rfl⟩
    rw [mem_coordBox_iff]
    intro j; fin_cases j
    rw [cePMMap_eval]
    exact (mem_coordBox_iff ![1, 1] ![2, 2] θ).mp hθ 0
  · intro hc
    have hc0 : 1 ≤ c 0 ∧ c 0 ≤ 2 := by
      simpa only [Matrix.cons_val_zero, mem_Icc] using (mem_coordBox_iff ![1] ![2] c).mp hc 0
    refine ⟨WithLp.toLp 2 ![c 0, 1], ?_, ?_⟩
    · rw [mem_coordBox_iff]
      intro k; fin_cases k <;> simp [hc0]
    · ext j; fin_cases j; rw [cePMMap_eval]; rfl

private lemma ce_c_mem (c : ↥cePMRange) : 1 ≤ c.1 0 ∧ c.1 0 ≤ 2 := by
  simpa only [Matrix.cons_val_zero, mem_Icc] using
    (mem_coordBox_iff ![1] ![2] c.1).mp (cePMRange_eq ▸ c.2) 0

private lemma ce_vol_univ :
    (volume.comap ((↑) : ↥cePMRange → EuclideanSpace ℝ (Fin 1))) Set.univ = 1 := by
  have hmeas : MeasurableSet cePMRange := cePMRange_eq ▸ measurableSet_coordBox ![1] ![2]
  rw [comap_subtype_coe_apply hmeas, Subtype.coe_image_univ, cePMRange_eq, volume_coordBox_eq,
    Fin.prod_univ_one]
  simp; norm_num

private noncomputable def cePMKernelFun (p : ↥cePMRange × ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![p.1.1 0, p.2]

private lemma measurable_cePMKernelFun : Measurable cePMKernelFun :=
  (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).measurable.comp
    (measurable_pi_iff.mpr fun k ↦ by
      fin_cases k
      · exact ((EuclideanSpace.proj (0 : Fin 1)).continuous.measurable.comp
          measurable_subtype_coe).comp measurable_fst
      · exact measurable_snd)

private noncomputable def cePMFiberFun (c : ↥cePMRange) (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![c.1 0, t]

private lemma measurable_cePMFiberFun (c : ↥cePMRange) : Measurable (cePMFiberFun c) :=
  (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).measurable.comp (measurable_pi_iff.mpr fun k ↦ by
    fin_cases k
    · exact measurable_const
    · exact measurable_id)

private noncomputable def cePMKernel : Kernel ↥cePMRange (EuclideanSpace ℝ (Fin 2)) :=
  (Kernel.id ×ₖ Kernel.const _ (TauCeti.Probability.uniformMeasure (1 : ℝ) 2)).map cePMKernelFun

private lemma isMarkovKernel_cePMKernel : IsMarkovKernel cePMKernel := by
  have : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure (1 : ℝ) 2) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num)
  exact Kernel.IsMarkovKernel.map _ measurable_cePMKernelFun

private lemma cePMKernel_apply (c : ↥cePMRange) :
    cePMKernel c = (TauCeti.Probability.uniformMeasure (1 : ℝ) 2).map (cePMFiberFun c) := by
  have : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure (1 : ℝ) 2) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num)
  rw [cePMKernel, Kernel.map_apply _ measurable_cePMKernelFun, Kernel.prod_apply,
    Kernel.id_apply, Kernel.const_apply, Measure.dirac_prod,
    Measure.map_map measurable_cePMKernelFun measurable_prodMk_left]
  rfl

private lemma isCompact_cePMDom : IsCompact cePMDom := by
  have heq : cePMDom =
      (WithLp.toLp 2 : (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2)) ''
        Set.pi Set.univ fun j ↦ Icc ((![1, 1] : Fin 2 → ℝ) j) ((![2, 2] : Fin 2 → ℝ) j) := by
    ext x
    constructor
    · intro hx; exact ⟨x.ofLp, fun j _ ↦ (mem_coordBox_iff ![1, 1] ![2, 2] x).mp hx j, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact (mem_coordBox_iff ![1, 1] ![2, 2] _).mpr fun j ↦ hy j (Set.mem_univ j)
  rw [heq]
  exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).image (PiLp.continuous_toLp 2 _)

private lemma isConnected_cePMDom : IsConnected cePMDom := by
  have hconv : Convex ℝ cePMDom := by
    intro x hx y hy c d hc hd hcd
    rw [mem_coordBox_iff] at hx hy ⊢
    intro j
    exact convex_Icc ((![1, 1] : Fin 2 → ℝ) j) ((![2, 2] : Fin 2 → ℝ) j) (hx j) (hy j) hc hd hcd
  exact hconv.isConnected
    ⟨WithLp.toLp 2 ![1, 1], (mem_coordBox_iff _ _ _).mpr fun j ↦ by fin_cases j <;> simp⟩

private lemma cePM_ae_surjective :
    ∀ᵐ θ ∂(volume.restrict cePMDom), Surjective (fderiv ℝ cePMMap.eval θ) :=
  ae_of_all _ fun θ y ↦ by
    have hξ : cePMMap.eval = ⇑cePMProj := funext cePMMap_eval
    rw [hξ, cePMProj.fderiv]
    refine ⟨WithLp.toLp 2 ![y 0, 0], ?_⟩
    ext j; fin_cases j; rfl

private lemma cePM_pos_vol_range : 0 < volume cePMRange := by
  rw [cePMRange_eq, volume_coordBox_eq, Fin.prod_univ_one]
  simp

private lemma cePM_memLp {w : ↥cePMRange → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hw_meas : Measurable (Function.uncurry w)) (hw_pos : ∀ c θ, 0 < w c θ)
    (B : ℝ) (hw_bd : ∀ c t, t ∈ Ioc (1 : ℝ) 2 → w c (cePMFiberFun c t) ≤ B)
    (c : ↥cePMRange) : MemLp (w c) 2 (cePMKernel c) := by
  have : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure (1 : ℝ) 2) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num)
  rw [cePMKernel_apply c, memLp_map_measure_iff
    (hw_meas.of_uncurry_left (x := c)).aestronglyMeasurable
    (measurable_cePMFiberFun c).aemeasurable]
  refine MemLp.of_bound
    ((hw_meas.of_uncurry_left (x := c)).comp (measurable_cePMFiberFun c)).aestronglyMeasurable
    (max B 0) ?_
  filter_upwards [TauCeti.Probability.ae_mem_Ioc_uniformMeasure] with t ht
  rw [Function.comp_apply, Real.norm_eq_abs, abs_of_pos (hw_pos c (cePMFiberFun c t))]
  exact (hw_bd c t ht).trans (le_max_left B 0)

private lemma cePM_integrable_tildePiC {tildePiC : ↥cePMRange → ℝ}
    (htilde_meas : Measurable tildePiC) {m M_hi : ℝ} (hm_pos : 0 < m)
    (htilde_bd : ∀ c, m ≤ tildePiC c ∧ tildePiC c ≤ M_hi) :
    Integrable tildePiC (volume.comap ((↑) : ↥cePMRange → EuclideanSpace ℝ (Fin 1))) := by
  have : IsFiniteMeasure (volume.comap ((↑) : ↥cePMRange → EuclideanSpace ℝ (Fin 1))) :=
    ⟨by rw [ce_vol_univ]; exact ENNReal.one_lt_top⟩
  refine Integrable.of_bound htilde_meas.aestronglyMeasurable (max |m| |M_hi|)
    (ae_of_all _ fun c ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (hm_pos.le.trans (htilde_bd c).1)]
  exact (htilde_bd c).2.trans ((le_abs_self M_hi).trans (le_max_right _ _))

private lemma cePM_pos_integral_tildePiC {tildePiC : ↥cePMRange → ℝ}
    (htilde_meas : Measurable tildePiC) {m M_hi : ℝ} (hm_pos : 0 < m)
    (htilde_bd : ∀ c, m ≤ tildePiC c ∧ tildePiC c ≤ M_hi) :
    0 < ∫ c : ↥cePMRange, tildePiC c
      ∂(volume.comap ((↑) : ↥cePMRange → EuclideanSpace ℝ (Fin 1))) := by
  let μ_C := volume.comap ((↑) : ↥cePMRange → EuclideanSpace ℝ (Fin 1))
  have : IsFiniteMeasure μ_C := ⟨by rw [ce_vol_univ]; exact ENNReal.one_lt_top⟩
  calc (0 : ℝ) < m := hm_pos
    _ = ∫ _ : ↥cePMRange, m ∂μ_C := by
        rw [integral_const, smul_eq_mul, Measure.real, ce_vol_univ, ENNReal.toReal_one, one_mul]
    _ ≤ ∫ c, tildePiC c ∂μ_C :=
        integral_mono (integrable_const _) (cePM_integrable_tildePiC htilde_meas hm_pos htilde_bd)
          fun c ↦ (htilde_bd c).1

private lemma cePM_integrable_resamplingConst {w : ↥cePMRange → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hw_meas : Measurable (Function.uncurry w)) (hw_pos : ∀ c θ, 0 < w c θ)
    (B : ℝ) (hw_bd : ∀ c t, t ∈ Ioc (1 : ℝ) 2 → w c (cePMFiberFun c t) ≤ B)
    {tildePiC : ↥cePMRange → ℝ} (htilde_meas : Measurable tildePiC) {m M_hi : ℝ}
    (hm_pos : 0 < m) (htilde_bd : ∀ c, m ≤ tildePiC c ∧ tildePiC c ≤ M_hi) :
    Integrable (fun c ↦ resamplingTVConst (tildePiC c)
        (∫ θ, w c θ ^ 2 ∂(cePMKernel c)))
      (marginalTargetMeasure (volume.comap ((↑) : ↥cePMRange → EuclideanSpace ℝ (Fin 1)))
        tildePiC) := by
  let μ_C := volume.comap ((↑) : ↥cePMRange → EuclideanSpace ℝ (Fin 1))
  have : IsMarkovKernel cePMKernel := isMarkovKernel_cePMKernel
  have htilde_nn : ∀ᵐ c ∂μ_C, 0 ≤ tildePiC c :=
    ae_of_all _ fun c ↦ hm_pos.le.trans (htilde_bd c).1
  have : IsProbabilityMeasure (marginalTargetMeasure μ_C tildePiC) :=
    isProbabilityMeasure_marginalTargetMeasure htilde_nn
      (cePM_integrable_tildePiC htilde_meas hm_pos htilde_bd)
      (cePM_pos_integral_tildePiC htilde_meas hm_pos htilde_bd)
  let Bmax := max B 0
  have hsq_int : ∀ c, Integrable (fun θ ↦ w c θ ^ 2) (cePMKernel c) := fun c ↦
    (cePM_memLp hw_meas hw_pos B hw_bd c).integrable_sq
  have hsq_le : ∀ c, ∫ θ, w c θ ^ 2 ∂(cePMKernel c) ≤ Bmax ^ 2 := fun c ↦ by
    have : IsProbabilityMeasure (cePMKernel c) := isMarkovKernel_cePMKernel.isProbabilityMeasure c
    rw [← show ∫ _ : EuclideanSpace ℝ (Fin 2), Bmax ^ 2 ∂(cePMKernel c) = Bmax ^ 2 by
      simp [probReal_univ]]
    refine integral_mono_ae (hsq_int c) (integrable_const _) ?_
    change ∀ᵐ θ ∂(cePMKernel c), w c θ ^ 2 ≤ Bmax ^ 2
    rw [cePMKernel_apply c, ae_map_iff (measurable_cePMFiberFun c).aemeasurable
      (measurableSet_le ((hw_meas.of_uncurry_left (x := c)).pow_const 2) measurable_const)]
    filter_upwards [TauCeti.Probability.ae_mem_Ioc_uniformMeasure] with t ht
    have hnn : 0 ≤ w c (cePMFiberFun c t) := (hw_pos c _).le
    have hbd : w c (cePMFiberFun c t) ≤ Bmax := (hw_bd c t ht).trans (le_max_left B 0)
    change w c (cePMFiberFun c t) ^ 2 ≤ Bmax ^ 2
    nlinarith
  have h2_meas : Measurable fun c : ↥cePMRange ↦
      ∫ θ : EuclideanSpace ℝ (Fin 2), w c θ ^ 2 ∂(cePMKernel c) := by
    have heq : (fun c : ↥cePMRange ↦
        ∫ θ : EuclideanSpace ℝ (Fin 2), w c θ ^ 2 ∂(cePMKernel c)) =
        fun c ↦ (∫⁻ θ : EuclideanSpace ℝ (Fin 2),
          ENNReal.ofReal (w c θ ^ 2) ∂(cePMKernel c)).toReal := by
      ext c
      exact integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _)
        (hsq_int c).aestronglyMeasurable
    rw [heq]
    have hm : Measurable (Function.uncurry fun (c : ↥cePMRange)
        (θ : EuclideanSpace ℝ (Fin 2)) ↦ ENNReal.ofReal (w c θ ^ 2)) :=
      ENNReal.measurable_ofReal.comp (hw_meas.pow_const 2)
    exact hm.lintegral_kernel_prod_right.ennreal_toReal
  have hconst_meas : Measurable fun c : ↥cePMRange ↦ resamplingTVConst (tildePiC c)
      (∫ θ : EuclideanSpace ℝ (Fin 2), w c θ ^ 2 ∂(cePMKernel c)) := by
    simp_rw [resamplingTVConst_apply]
    exact (((measurable_const.mul h2_meas.sqrt).div htilde_meas).add
      ((measurable_const.mul h2_meas).div (htilde_meas.pow_const 2)))
  let C_bd : ℝ := 8 * Bmax / m + 8 * Bmax ^ 2 / m ^ 2
  refine Integrable.of_bound hconst_meas.aestronglyMeasurable C_bd (ae_of_all _ fun c ↦ ?_)
  have hnn := resamplingTVConst_nonneg (Z := tildePiC c)
    (M2 := ∫ θ, w c θ ^ 2 ∂(cePMKernel c))
    (hm_pos.le.trans (htilde_bd c).1) (integral_nonneg fun _ ↦ sq_nonneg _)
  rw [Real.norm_eq_abs, abs_of_nonneg hnn, resamplingTVConst_apply]
  have hsqrt_le : Real.sqrt (∫ θ, w c θ ^ 2 ∂(cePMKernel c)) ≤ Bmax :=
    (Real.sqrt_le_sqrt (hsq_le c)).trans_eq (Real.sqrt_sq (le_max_right B 0))
  have h1 : 8 * Real.sqrt (∫ θ, w c θ ^ 2 ∂(cePMKernel c)) / tildePiC c ≤ 8 * Bmax / m :=
    div_le_div₀ (by positivity) (by gcongr) hm_pos (htilde_bd c).1
  have h2 : 8 * (∫ θ, w c θ ^ 2 ∂(cePMKernel c)) / tildePiC c ^ 2 ≤ 8 * Bmax ^ 2 / m ^ 2 :=
    div_le_div₀ (by positivity) (by gcongr; exact hsq_le c) (by positivity)
      (by nlinarith [hm_pos, (htilde_bd c).1])
  linarith

/-! ### 1. Lemma 3.4 Variance Claim & Non-Uniform Constant -/

/-- Counterexample for `\label{lem:3.4}` on a 1D Euclidean fiber `{1} × (1, 2] ⊂ ℝ²` with strictly
positive weights `0 < w`:
1. Boundedness `|\varphi| \le 1` does not imply `\mathrm{Var}_\mu[w \varphi] \le
   \mathrm{Var}_\mu[w]` (for uniform `μ` on `{1} × (1, 2]` and `w \equiv 1`,
   `Var[w * \varphi] = 1 > 0 = Var[w]`).
2. No function `C(M_2)` of the second moment `M_2 = \int w^2\,d\mu` alone gives a universal
   `C(M_2) / \sqrt{N}` total-variation bound for importance resampling. -/
theorem erratum_lem_3_4_variance_and_uniform_const :
    (let μ : Measure (EuclideanSpace ℝ (Fin 2)) :=
       (TauCeti.Probability.uniformMeasure (1 : ℝ) 2).map
         (fun t ↦ WithLp.toLp 2 ![1, t])
     let w : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 1
     let φ : EuclideanSpace ℝ (Fin 2) → ℝ := fun θ ↦ if θ 1 ≤ 3 / 2 then 1 else -1
     IsProbabilityMeasure μ ∧ (∀ θ, 0 < w θ) ∧ (∀ θ, |φ θ| ≤ 1) ∧
       Var[w; μ] < Var[w * φ; μ]) ∧
    (let μ : Measure (EuclideanSpace ℝ (Fin 2)) :=
       (TauCeti.Probability.uniformMeasure (1 : ℝ) 2).map
         (fun t ↦ WithLp.toLp 2 ![1, t])
     ∀ C : ℝ → ℝ, ∃ (w : EuclideanSpace ℝ (Fin 2) → ℝ) (hw : Measurable w) (N : ℕ),
       0 < N ∧ (∀ θ, 0 < w θ) ∧ MemLp w 2 μ ∧ (0 < ∫ θ, w θ ∂μ) ∧
       (∫ θ, w θ ^ 2 ∂μ = 1) ∧
       C (∫ θ, w θ ^ 2 ∂μ) / Real.sqrt N <
         tvDist (resampledLaw μ N hw)
           (normalizedDensityMeasure μ (fun θ ↦ ENNReal.ofReal (w θ)))) := by
  let U := TauCeti.Probability.uniformMeasure (1 : ℝ) 2
  have hU_prob : IsProbabilityMeasure U :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num)
  let μ : Measure (EuclideanSpace ℝ (Fin 2)) := U.map ceFiberLine
  have hμ_prob : IsProbabilityMeasure μ :=
    ⟨by rw [Measure.map_apply measurable_ceFiberLine MeasurableSet.univ, Set.preimage_univ,
      measure_univ]⟩
  refine ⟨?_, ?_⟩
  · dsimp only
    let w : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 1
    let φ : EuclideanSpace ℝ (Fin 2) → ℝ := fun θ ↦ if θ 1 ≤ 3 / 2 then 1 else -1
    have hφ_bd : ∀ θ, |φ θ| ≤ 1 := fun θ ↦ by dsimp [φ]; split_ifs <;> norm_num
    have hφ_meas : Measurable φ :=
      Measurable.ite (measurableSet_le (EuclideanSpace.proj (1 : Fin 2)).continuous.measurable
        measurable_const) measurable_const measurable_const
    have hwf_lp : MemLp (w * φ) 2 μ :=
      MemLp.of_bound (measurable_const.mul hφ_meas).aestronglyMeasurable 1 (ae_of_all _ fun θ ↦ by
        rw [Real.norm_eq_abs, Pi.mul_apply, abs_mul]
        dsimp [w]; rw [abs_one, one_mul]; exact hφ_bd θ)
    have hvar_w : Var[w; μ] = 0 := by
      rw [variance_eq_sub (memLp_const 1)]
      simp [probReal_univ]
    have hE_wf : ∫ θ, (w * φ) θ ∂μ = 0 := by
      change ∫ θ, (w * φ) θ ∂(U.map ceFiberLine) = 0
      rw [integral_map measurable_ceFiberLine.aemeasurable
        (measurable_const.mul hφ_meas).aestronglyMeasurable]
      have hpt : (fun t ↦ (w * φ) (ceFiberLine t)) = fun t ↦ if t ≤ 3 / 2 then (1 : ℝ) else -1 :=
        funext fun t ↦ by simp [w, φ]
      rw [hpt, integral_ite_le_uniformMeasure_one_two (by norm_num) (by norm_num) 1 (-1)]
      norm_num
    have hE_wf_sq : ∫ θ, ((w * φ) ^ 2) θ ∂μ = 1 := by
      have hsq : ((w * φ) ^ 2 : EuclideanSpace ℝ (Fin 2) → ℝ) = fun _ ↦ 1 := funext fun θ ↦ by
        simp only [Pi.pow_apply, Pi.mul_apply, w, one_mul, φ]; split_ifs <;> norm_num
      rw [hsq, integral_const, smul_eq_mul, probReal_univ, mul_one]
    have hvar_wf : Var[w * φ; μ] = 1 := by
      rw [variance_eq_sub hwf_lp, hE_wf, hE_wf_sq]; norm_num
    change IsProbabilityMeasure μ ∧ (∀ θ, 0 < w θ) ∧ (∀ θ, |φ θ| ≤ 1) ∧ Var[w; μ] < Var[w * φ; μ]
    exact ⟨hμ_prob, fun _ ↦ zero_lt_one, hφ_bd, by rw [hvar_w, hvar_wf]; exact zero_lt_one⟩
  · dsimp only
    intro C
    let K : ℝ := max (C 1) 0
    let N : ℕ := Nat.ceil ((8 * K / 5) ^ 2) + 16
    let p : ℝ := 1 / (8 * (N : ℝ))
    have hN_ge16 : 16 ≤ N := Nat.le_add_left 16 _
    have hN_pos : 0 < N := by omega
    have hN_ge16R : (16 : ℝ) ≤ N := by exact_mod_cast hN_ge16
    have hp_pos : 0 < p := by dsimp [p]; positivity
    have hp_le : p ≤ 1 / 128 := by
      dsimp [p]
      exact one_div_le_one_div_of_le (by norm_num) (by linarith)
    have hnum_pos : 0 < (1 - (1 - p) * p ^ 2) / p := by
      have hsub_pos : 0 < 1 - (1 - p) * p ^ 2 := by nlinarith
      exact div_pos hsub_pos hp_pos
    let a : ℝ := Real.sqrt ((1 - (1 - p) * p ^ 2) / p)
    have ha_pos : 0 < a := Real.sqrt_pos.mpr hnum_pos
    have ha_sq : a ^ 2 = (1 - (1 - p) * p ^ 2) / p := Real.sq_sqrt hnum_pos.le
    have ha_ge8 : 8 ≤ a := by
      refine Real.le_sqrt_of_sq_le ?_
      have hsub : 1 / 2 ≤ 1 - (1 - p) * p ^ 2 := by nlinarith
      rw [le_div_iff₀ hp_pos]
      nlinarith
    let w : EuclideanSpace ℝ (Fin 2) → ℝ := fun θ ↦ if θ 1 ≤ 1 + p then a else p
    have hw_meas : Measurable w :=
      Measurable.ite (measurableSet_le (EuclideanSpace.proj (1 : Fin 2)).continuous.measurable
        measurable_const) measurable_const measurable_const
    have hw_pos : ∀ θ, 0 < w θ := fun θ ↦ by dsimp [w]; split_ifs <;> positivity
    have hw_nn : ∀ θ, 0 ≤ w θ := fun θ ↦ (hw_pos θ).le
    have hw_lp : MemLp w 2 μ :=
      MemLp.of_bound hw_meas.aestronglyMeasurable (max a p) (ae_of_all _ fun θ ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (hw_pos θ)]
        dsimp [w]; split_ifs <;> [exact le_max_left a p; exact le_max_right a p])
    have hw_eval : ∀ t, w (ceFiberLine t) = if t ≤ 1 + p then a else p := fun t ↦ rfl
    have hZ : ∫ θ, w θ ∂μ = p * a + (1 - p) * p := by
      change ∫ θ, w θ ∂(U.map ceFiberLine) = p * a + (1 - p) * p
      rw [integral_map measurable_ceFiberLine.aemeasurable hw_meas.aestronglyMeasurable]
      simp_rw [hw_eval]
      rw [integral_ite_le_uniformMeasure_one_two (by linarith) (by linarith) a p]
      ring
    have hZ_pos : 0 < ∫ θ, w θ ∂μ := by
      rw [hZ]
      exact add_pos (mul_pos hp_pos ha_pos) (mul_pos (sub_pos.mpr (by linarith)) hp_pos)
    have hM2 : ∫ θ, w θ ^ 2 ∂μ = 1 := by
      change ∫ θ, w θ ^ 2 ∂(U.map ceFiberLine) = 1
      rw [integral_map measurable_ceFiberLine.aemeasurable
        (hw_meas.pow_const 2).aestronglyMeasurable]
      have hsq : (fun t ↦ w (ceFiberLine t) ^ 2) = fun t ↦ if t ≤ 1 + p then a ^ 2 else p ^ 2 :=
        funext fun t ↦ by rw [hw_eval]; split_ifs <;> rfl
      rw [hsq, integral_ite_le_uniformMeasure_one_two (by linarith) (by linarith) (a ^ 2) (p ^ 2),
        ha_sq]
      have hp_ne : p ≠ 0 := hp_pos.ne'
      field_simp [hp_ne]; ring
    let πCond : Measure (EuclideanSpace ℝ (Fin 2)) :=
      normalizedDensityMeasure μ (fun θ ↦ ENNReal.ofReal (w θ))
    have : IsProbabilityMeasure πCond :=
      isProbabilityMeasure_normalizedDensity_ofReal (hw_lp.integrable one_le_two) hw_nn hZ_pos
    have : IsProbabilityMeasure (resampledLaw μ N hw_meas) :=
      isProbabilityMeasure_resampledLaw μ hN_pos hw_meas hw_nn
    let B : Set (EuclideanSpace ℝ (Fin 2)) := {θ | 1 + p < θ 1}
    have hB_meas : MeasurableSet B :=
      measurableSet_lt measurable_const (EuclideanSpace.proj (1 : Fin 2)).continuous.measurable
    have hμB : μ B = ENNReal.ofReal (1 - p) := by
      dsimp only [μ]
      rw [Measure.map_apply measurable_ceFiberLine hB_meas]
      have hpre : ceFiberLine ⁻¹' B = {t : ℝ | 1 + p < t} := rfl
      rw [hpre, uniformMeasure_one_two_Ioi (by linarith)]
      congr 1; ring
    have hπ_le : πCond.real B ≤ 1 / 8 := by
      rw [normalizedDensityMeasure_real_apply _ _ hB_meas,
        lintegral_ofReal_eq_integral_of_nonneg (hw_lp.integrable one_le_two) hw_nn,
        ENNReal.toReal_ofReal hZ_pos.le]
      have hnum_eq : ∫⁻ θ in B, ENNReal.ofReal (w θ) ∂μ = ENNReal.ofReal ((1 - p) * p) := by
        rw [← lintegral_indicator hB_meas,
          show B.indicator (fun θ ↦ ENNReal.ofReal (w θ)) =
            fun θ ↦ ENNReal.ofReal (B.indicator w θ) from
            funext fun θ ↦ by by_cases hθ : θ ∈ B <;> simp [hθ],
          lintegral_ofReal_eq_integral_of_nonneg
            ((hw_lp.integrable one_le_two).indicator hB_meas)
            (Set.indicator_nonneg fun θ _ ↦ hw_nn θ)]
        congr 1
        change ∫ θ, B.indicator w θ ∂(U.map ceFiberLine) = (1 - p) * p
        rw [integral_map measurable_ceFiberLine.aemeasurable
          (hw_meas.indicator hB_meas).aestronglyMeasurable]
        have hind : (fun t ↦ B.indicator w (ceFiberLine t)) =
            fun t ↦ if t ≤ 1 + p then (0 : ℝ) else p := funext fun t ↦ by
          by_cases ht : t ≤ 1 + p
          · have hnot : ceFiberLine t ∉ B := fun hmem ↦ by
              have : 1 + p < t := hmem; linarith
            simp [ht, hnot]
          · have hmem : ceFiberLine t ∈ B := not_le.mp ht
            simp [ht, hmem, w]
        rw [hind, integral_ite_le_uniformMeasure_one_two (by linarith) (by linarith) 0 p]
        ring
      rw [hnum_eq, ENNReal.toReal_ofReal (by nlinarith), hZ]
      have h1 : (1 - p) * p ≤ p := by nlinarith
      have h2 : p * a ≤ p * a + (1 - p) * p := by nlinarith
      calc ((1 - p) * p) / (p * a + (1 - p) * p)
          ≤ p / (p * a) := div_le_div₀ hp_pos.le h1 (by positivity) h2
        _ = 1 / a := by field_simp [hp_pos.ne']
        _ ≤ 1 / 8 := one_div_le_one_div_of_le (by norm_num) ha_ge8
    have hres_ge : (7 / 8 : ℝ) ≤ (resampledLaw μ N hw_meas).real B := by
      let μN : Measure (Fin N → EuclideanSpace ℝ (Fin 2)) := Measure.pi (fun _ ↦ μ)
      let BN : Set (Fin N → EuclideanSpace ℝ (Fin 2)) := Set.univ.pi fun _ ↦ B
      have hBN_meas : MeasurableSet BN := MeasurableSet.univ_pi fun _ ↦ hB_meas
      have hBN_prob : μN BN = ENNReal.ofReal ((1 - p) ^ N) := by
        rw [show μN = Measure.pi (fun _ : Fin N ↦ μ) from rfl, Measure.pi_pi,
          Finset.prod_const, Finset.card_fin, hμB, ENNReal.ofReal_pow (by linarith)]
      have hlow_enn : ENNReal.ofReal ((1 - p) ^ N) ≤ resampledLaw μ N hw_meas B := by
        rw [resampledLaw_def, Measure.bind_apply hB_meas (Kernel.aemeasurable _)]
        have hpt : ∀ U ∈ BN, resamplingKernel N hw_meas U B = 1 := fun U hU ↦ by
          rw [resamplingKernel_apply, resamplingMeasure_apply N w U hB_meas]
          have hmem : ∀ i : Fin N, U i ∈ B := fun i ↦ hU i (Set.mem_univ i)
          have hsum : (∑ i : Fin N, ENNReal.ofReal (normalizedImportanceWeight N w U i) *
              B.indicator (1 : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞) (U i)) =
              ∑ i : Fin N, ENNReal.ofReal (normalizedImportanceWeight N w U i) :=
            Finset.sum_congr rfl fun i _ ↦ by
              rw [Set.indicator_of_mem (hmem i), Pi.one_apply, mul_one]
          rw [hsum, ← ENNReal.ofReal_sum_of_nonneg fun i _ ↦
              normalizedImportanceWeight_nonneg N hw_nn U i,
            sum_normalizedImportanceWeight_eq_one hN_pos w U, ENNReal.ofReal_one]
        calc ENNReal.ofReal ((1 - p) ^ N)
            = ∫⁻ _ in BN, (1 : ℝ≥0∞) ∂μN := by rw [setLIntegral_const, one_mul, hBN_prob]
          _ = ∫⁻ U in BN, resamplingKernel N hw_meas U B ∂μN :=
              (setLIntegral_congr_fun hBN_meas hpt).symm
          _ ≤ ∫⁻ U, resamplingKernel N hw_meas U B ∂μN := setLIntegral_le_lintegral BN _
      have hlow_real : (1 - p) ^ N ≤ (resampledLaw μ N hw_meas).real B := by
        have hto := ENNReal.toReal_mono
          (measure_ne_top (resampledLaw μ N hw_meas) B) hlow_enn
        rwa [ENNReal.toReal_ofReal (pow_nonneg (by linarith) N)] at hto
      have hbern : (7 / 8 : ℝ) ≤ (1 - p) ^ N := by
        have h1 : 1 + (N : ℝ) * (-p) ≤ (1 + (-p)) ^ N :=
          one_add_mul_le_pow (by linarith) N
        have hcalc : 1 + (N : ℝ) * (-p) = 7 / 8 := by
          have hNne : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN_pos).ne'
          dsimp [p]; field_simp [hNne]; ring
        linarith [show (1 + (-p)) ^ N = (1 - p) ^ N by ring_nf]
      exact hbern.trans hlow_real
    have htv_ge : (3 / 4 : ℝ) ≤ tvDist (resampledLaw μ N hw_meas) πCond := by
      have habs := abs_measureReal_sub_le_tvDist (μ := resampledLaw μ N hw_meas) (ν := πCond)
        hB_meas
      have hdiff : 3 / 4 ≤ (resampledLaw μ N hw_meas).real B - πCond.real B := by linarith
      exact hdiff.trans ((le_abs_self _).trans habs)
    have hK_nn : 0 ≤ 8 * K / 5 := by dsimp [K]; positivity
    have hN_gt : (8 * K / 5) ^ 2 < (N : ℝ) := by
      have hceil : (8 * K / 5) ^ 2 ≤ Nat.ceil ((8 * K / 5) ^ 2) := Nat.le_ceil _
      have hcast : (Nat.ceil ((8 * K / 5) ^ 2) : ℝ) < (N : ℝ) := by
        dsimp [N]; push_cast; linarith
      linarith
    have hsqrt_gt : 8 * K / 5 < Real.sqrt N := by
      rw [← Real.sqrt_sq hK_nn]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) hN_gt
    have hC_lt : C (∫ θ, w θ ^ 2 ∂μ) / Real.sqrt N < 3 / 4 := by
      rw [hM2]
      have hsqrt_pos : 0 < Real.sqrt N := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN_pos)
      have hC_le : C 1 ≤ K := le_max_left _ _
      rw [div_lt_iff₀ hsqrt_pos]
      linarith
    exact ⟨w, hw_meas, N, hN_pos, hw_pos, hw_lp, hZ_pos, hM2, lt_of_lt_of_le hC_lt htv_ge⟩

/-! ### 2. Unweighted Invariant Measure in `\label{thm:weak-tv}`(i) -/

/-- Counterexample for `\label{thm:weak-tv}`(i): on a genuine `PseudoMarginalAssumptions 2 1 2`
model on `Θ = [1, 2]^2` with rational map `ξ(θ) = θ₀`, uniform `[1, 2]` fiber sampling, and
non-constant fiber weight `w(c, θ) = max 1 (θ₀ + θ₁)`, the literal unweighted measure
`\Pi(d\boldsymbol{c}, dU) \propto \tilde{\pi}_{\mathcal{C}}(\boldsymbol{c}) \,
\mu_{N, \boldsymbol{c}}(dU)` (omitting `\widehat{\tilde{\pi}}_{\mathcal{C}}(\boldsymbol{c}, U)`)
is a probability measure that is not invariant for `pseudoMarginalKernel`. -/
theorem erratum_thm_weak_tv_unweighted_not_invariant :
    ∃ (M : PseudoMarginalAssumptions 2 1 2 (EuclideanSpace ℝ (Fin 2))),
      have : IsMarkovKernel M.fiberKernel := M.isMarkovKernel_fiberKernel
      have : SigmaFinite M.rangeRefMeasure := M.sigmaFinite_rangeRefMeasure
      let κ := pseudoMarginalKernel M.rangeRefMeasure M.fiberKernel 2 M.weight M.proposalDensity
      let Pi₀ : Measure (↥(M.rationalMap.eval '' M.admissible) ×
          (Fin 2 → EuclideanSpace ℝ (Fin 2))) :=
        normalizedDensityMeasure (pseudoMarginalRefMeasure M.rangeRefMeasure M.fiberKernel 2)
          (fun x ↦ ENNReal.ofReal (M.tildePiC x.1))
      IsProbabilityMeasure Pi₀ ∧ ¬ κ.Invariant Pi₀ := by
  let w : ↥cePMRange → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ θ ↦ max 1 (θ 0 + θ 1)
  have hw_meas : Measurable (Function.uncurry w) :=
    measurable_const.max (((EuclideanSpace.proj (0 : Fin 2)).continuous.measurable.comp
      measurable_snd).add ((EuclideanSpace.proj (1 : Fin 2)).continuous.measurable.comp
      measurable_snd))
  have hw_pos : ∀ c θ, 0 < w c θ := fun _ _ ↦ lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hw_bd : ∀ c t, t ∈ Ioc (1 : ℝ) 2 → w c (cePMFiberFun c t) ≤ 4 := fun c t ht ↦
    max_le (by norm_num) (by simp [cePMFiberFun]; linarith [(ce_c_mem c).2, ht.2])
  let tildePiC : ↥cePMRange → ℝ := fun c ↦ c.1 0 + 3 / 2
  have htilde_meas : Measurable tildePiC :=
    ((EuclideanSpace.proj (0 : Fin 1)).continuous.measurable.comp measurable_subtype_coe).add
      measurable_const
  have hunb : ∀ c, ∫ θ, w c θ ∂(cePMKernel c) = tildePiC c := fun c ↦ by
    have : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure (1 : ℝ) 2) :=
      TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num)
    rw [cePMKernel_apply c, integral_map (measurable_cePMFiberFun c).aemeasurable
      (hw_meas.of_uncurry_left (x := c)).aestronglyMeasurable]
    have hcongr : (fun t ↦ w c (cePMFiberFun c t)) =ᵐ[
        TauCeti.Probability.uniformMeasure (1 : ℝ) 2] fun t ↦ c.1 0 + t := by
      filter_upwards [TauCeti.Probability.ae_mem_Ioc_uniformMeasure] with t ht
      simp only [w, cePMFiberFun, Matrix.cons_val_zero, Matrix.cons_val_one]
      exact max_eq_right (by linarith [(ce_c_mem c).1, ht.1])
    rw [integral_congr_ae hcongr]
    have hint_id : Integrable (fun t : ℝ ↦ t) (TauCeti.Probability.uniformMeasure (1 : ℝ) 2) :=
      TauCeti.Probability.integrable_uniformMeasure
        (continuousOn_id.integrableOn_compact isCompact_Icc |>.mono_set Ioc_subset_Icc_self)
    rw [integral_add (integrable_const _) hint_id, integral_const, probReal_univ, one_smul,
      TauCeti.Probability.integral_id_uniformMeasure (by norm_num)]
    dsimp only [tildePiC]; norm_num
  have htilde_bd : ∀ c, 5 / 2 ≤ tildePiC c ∧ tildePiC c ≤ 7 / 2 := fun c ↦
    ⟨by dsimp [tildePiC]; linarith [(ce_c_mem c).1], by dsimp [tildePiC]; linarith [(ce_c_mem c).2]⟩
  let M : PseudoMarginalAssumptions 2 1 2 (EuclideanSpace ℝ (Fin 2)) :=
    { admissible := cePMDom
      isCompact_admissible := isCompact_cePMDom
      isConnected_admissible := isConnected_cePMDom
      rationalMap := cePMMap
      subset_regularDomain := fun _ _ j ↦ by fin_cases j; simp [evalPoly_apply]
      ae_surjective_fderiv := cePM_ae_surjective
      pos_volume_range := cePM_pos_vol_range
      pos_sampleCount := by norm_num
      fiberKernel := cePMKernel
      isMarkovKernel_fiberKernel := isMarkovKernel_cePMKernel
      weight := w
      measurable_uncurry_weight := hw_meas
      pos_weight := hw_pos
      memLp_weight := cePM_memLp hw_meas hw_pos 4 hw_bd
      tildePiC := tildePiC
      measurable_tildePiC := htilde_meas
      unbiased_tildePiC := hunb
      integrable_tildePiC := cePM_integrable_tildePiC htilde_meas (by norm_num) htilde_bd
      pos_integral_tildePiC := cePM_pos_integral_tildePiC htilde_meas (by norm_num) htilde_bd
      integrable_resamplingConst :=
        cePM_integrable_resamplingConst hw_meas hw_pos 4 hw_bd htilde_meas (by norm_num) htilde_bd
      proposalDensity := fun _ _ ↦ 1
      measurable_uncurry_proposal := measurable_const
      pos_proposal := fun _ _ ↦ zero_lt_one
      lintegral_proposal_eq_one := fun _ ↦ by rw [ENNReal.ofReal_one, lintegral_one, ce_vol_univ] }
  have : IsMarkovKernel M.fiberKernel := M.isMarkovKernel_fiberKernel
  have : IsMarkovKernel (iidFiberKernel M.fiberKernel 2) :=
    isMarkovKernel_iidFiberKernel M.fiberKernel 2
  have : SigmaFinite M.rangeRefMeasure := M.sigmaFinite_rangeRefMeasure
  let κ := pseudoMarginalKernel M.rangeRefMeasure M.fiberKernel 2 M.weight M.proposalDensity
  let ν := pseudoMarginalRefMeasure M.rangeRefMeasure M.fiberKernel 2
  let piHat := pseudoMarginalTarget M.rangeRefMeasure M.fiberKernel 2 M.weight
  let Pi₀ : Measure (↥(M.rationalMap.eval '' M.admissible) ×
      (Fin 2 → EuclideanSpace ℝ (Fin 2))) :=
    normalizedDensityMeasure ν (fun x ↦ ENNReal.ofReal (M.tildePiC x.1))
  have hvol_M : M.rangeRefMeasure Set.univ = 1 := by
    rw [M.rangeRefMeasure_def]; exact ce_vol_univ
  have hZ_eq : ∫⁻ x, ENNReal.ofReal (M.tildePiC x.1) ∂ν =
      ∫⁻ c, ENNReal.ofReal (M.tildePiC c) ∂M.rangeRefMeasure := by
    have hm : Measurable fun x : ↥(M.rationalMap.eval '' M.admissible) ×
        (Fin 2 → EuclideanSpace ℝ (Fin 2)) ↦ ENNReal.ofReal (M.tildePiC x.1) :=
      ENNReal.measurable_ofReal.comp (M.measurable_tildePiC.comp measurable_fst)
    rw [show ν = M.rangeRefMeasure ⊗ₘ iidFiberKernel M.fiberKernel 2 from
        pseudoMarginalRefMeasure_def _ _ _,
      Measure.lintegral_compProd hm]
    simp_rw [lintegral_const, measure_univ, mul_one]
  have hZ_hat_eq : ∫⁻ x, ENNReal.ofReal (pseudoMarginalEstimator 2 M.weight x.1 x.2) ∂ν =
      ∫⁻ c, ENNReal.ofReal (M.tildePiC c) ∂M.rangeRefMeasure :=
    lintegral_ofReal_estimator_ref M.rangeRefMeasure M.fiberKernel M.pos_sampleCount
      M.measurable_uncurry_weight (fun c x ↦ (M.pos_weight c x).le)
      (ae_of_all _ fun c ↦ (M.memLp_weight c).integrable one_le_two)
      (ae_of_all _ M.unbiased_tildePiC)
  have hZ_pos : 0 < ∫⁻ c, ENNReal.ofReal (M.tildePiC c) ∂M.rangeRefMeasure := by
    have hlow : ENNReal.ofReal (5 / 2) ≤
        ∫⁻ c, ENNReal.ofReal (M.tildePiC c) ∂M.rangeRefMeasure := by
      have : ENNReal.ofReal (5 / 2) = ∫⁻ _, ENNReal.ofReal (5 / 2) ∂M.rangeRefMeasure := by
        rw [lintegral_const, hvol_M, mul_one]
      rw [this]
      exact lintegral_mono fun c ↦ ENNReal.ofReal_le_ofReal (htilde_bd c).1
    exact lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (by norm_num)) hlow
  have hZ_ne_top : ∫⁻ c, ENNReal.ofReal (M.tildePiC c) ∂M.rangeRefMeasure ≠ ⊤ := by
    have hup : ∫⁻ c, ENNReal.ofReal (M.tildePiC c) ∂M.rangeRefMeasure ≤ ENNReal.ofReal (7 / 2) := by
      calc ∫⁻ c, ENNReal.ofReal (M.tildePiC c) ∂M.rangeRefMeasure
          ≤ ∫⁻ _, ENNReal.ofReal (7 / 2) ∂M.rangeRefMeasure :=
            lintegral_mono fun c ↦ ENNReal.ofReal_le_ofReal (htilde_bd c).2
        _ = ENNReal.ofReal (7 / 2) := by
            rw [lintegral_const, hvol_M, mul_one]
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hup
  have hPi₀_prob : IsProbabilityMeasure Pi₀ :=
    isProbabilityMeasure_normalizedDensityMeasure (hZ_eq ▸ hZ_pos) (hZ_eq ▸ hZ_ne_top)
  have hpiHat_prob : IsProbabilityMeasure piHat :=
    isProbabilityMeasure_pseudoMarginalTarget M.fiberKernel M.pos_sampleCount
      M.measurable_uncurry_weight (fun c x ↦ (M.pos_weight c x).le)
      (ae_of_all _ fun c ↦ by dsimp [M, tildePiC]; linarith [(ce_c_mem c).1])
      (ae_of_all _ fun c ↦ (M.memLp_weight c).integrable one_le_two)
      (ae_of_all _ M.unbiased_tildePiC) M.integrable_tildePiC M.pos_integral_tildePiC
  refine ⟨M, hPi₀_prob, fun hinv ↦ ?_⟩
  have htend : Tendsto (fun k : ℕ ↦ tvDist ((κ ^ k : Kernel _ _) ∘ₘ Pi₀) piHat) atTop (𝓝 0) :=
    tendsto_tvDist_pow_pseudoMarginalKernel_comp_zero M.rangeRefMeasure_ne_zero M.fiberKernel
      M.pos_sampleCount M.measurable_uncurry_weight M.pos_weight
      (ae_of_all _ fun c ↦ (M.memLp_weight c).integrable one_le_two)
      (ae_of_all _ M.unbiased_tildePiC) M.integrable_tildePiC M.measurable_uncurry_proposal
      M.pos_proposal (fun c ↦ M.rangeRefMeasure_def ▸ M.lintegral_proposal_eq_one c) Pi₀
  have hpow : ∀ k : ℕ, (κ ^ k : Kernel _ _) ∘ₘ Pi₀ = Pi₀ := fun k ↦ hinv.pow_comp k
  have htv0 : tvDist Pi₀ piHat = 0 := by
    have hconst : Tendsto (fun _ : ℕ ↦ tvDist Pi₀ piHat) atTop (𝓝 0) :=
      htend.congr fun k ↦ by rw [hpow k]
    exact tendsto_const_nhds_iff.mp hconst
  let S : Set (↥(M.rationalMap.eval '' M.admissible) × (Fin 2 → EuclideanSpace ℝ (Fin 2))) :=
    {x | ∀ i : Fin 2, x.2 i 0 ≤ x.1.1 0 ∧ x.2 i 1 ∈ Ioc (1 : ℝ) (5 / 4)}
  have hS_meas : MeasurableSet S := by
    have hcoord : ∀ i : Fin 2, MeasurableSet
        {x : ↥(M.rationalMap.eval '' M.admissible) × (Fin 2 → EuclideanSpace ℝ (Fin 2)) |
          x.2 i 0 ≤ x.1.1 0 ∧ x.2 i 1 ∈ Ioc (1 : ℝ) (5 / 4)} := fun i ↦
      (measurableSet_le
        ((EuclideanSpace.proj (0 : Fin 2)).continuous.measurable.comp
          ((measurable_pi_apply i).comp measurable_snd))
        (((EuclideanSpace.proj (0 : Fin 1)).continuous.measurable.comp measurable_subtype_coe).comp
          measurable_fst)).inter
        (measurableSet_Ioc.preimage
          ((EuclideanSpace.proj (1 : Fin 2)).continuous.measurable.comp
            ((measurable_pi_apply i).comp measurable_snd)))
    simpa [S, ofPred_forall] using MeasurableSet.iInter hcoord
  have hν_S : ν S = 1 / 16 := by
    rw [show ν = M.rangeRefMeasure ⊗ₘ iidFiberKernel M.fiberKernel 2 from
        pseudoMarginalRefMeasure_def _ _ _,
      Measure.compProd_apply hS_meas]
    have hfib : ∀ c : ↥(M.rationalMap.eval '' M.admissible),
        iidFiberKernel M.fiberKernel 2 c (Prod.mk c ⁻¹' S) = 1 / 16 := fun c ↦ by
      let A_c : Set (EuclideanSpace ℝ (Fin 2)) :=
        {θ | θ 0 ≤ c.1 0 ∧ θ 1 ∈ Ioc (1 : ℝ) (5 / 4)}
      have hpre : Prod.mk c ⁻¹' S = Set.univ.pi (fun _ : Fin 2 ↦ A_c) := by
        ext U; simp [S, A_c]
      have hAc : M.fiberKernel c A_c = 1 / 4 := by
        have hAc_meas : MeasurableSet A_c :=
          (measurableSet_le (EuclideanSpace.proj (0 : Fin 2)).continuous.measurable
            measurable_const).inter
            (measurableSet_Ioc.preimage (EuclideanSpace.proj (1 : Fin 2)).continuous.measurable)
        change cePMKernel c A_c = 1 / 4
        rw [cePMKernel_apply c, Measure.map_apply (measurable_cePMFiberFun c) hAc_meas]
        have hpre_t : cePMFiberFun c ⁻¹' A_c = Ioc (1 : ℝ) (5 / 4) := by
          ext t; simp [A_c, cePMFiberFun]
        rw [hpre_t, uniformMeasure_one_two_Ioc (le_refl 1) (by norm_num),
          show (5 / 4 : ℝ) - 1 = 1 / 4 by norm_num,
          ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
      rw [iidFiberKernel_apply, hpre, Measure.pi_pi, Finset.prod_const, Finset.card_fin, hAc,
        one_div, one_div, ← ENNReal.inv_pow]
      norm_num
    simp_rw [hfib, lintegral_const, hvol_M, mul_one]
  have hnum_lt :
      ∫⁻ x in S, ENNReal.ofReal (pseudoMarginalEstimator 2 M.weight x.1 x.2) ∂ν <
        ∫⁻ x in S, ENNReal.ofReal (M.tildePiC x.1) ∂ν := by
    have hadd_le :
        (∫⁻ x in S, ENNReal.ofReal (pseudoMarginalEstimator 2 M.weight x.1 x.2) ∂ν) +
          ENNReal.ofReal (1 / 4) * ν S ≤
        ∫⁻ x in S, ENNReal.ofReal (M.tildePiC x.1) ∂ν := by
      have hconst : ENNReal.ofReal (1 / 4) * ν S = ∫⁻ _ in S, ENNReal.ofReal (1 / 4) ∂ν := by
        rw [setLIntegral_const, mul_comm]
      rw [hconst, ← lintegral_add_right _ measurable_const]
      refine setLIntegral_mono' hS_meas fun x hx ↦ ?_
      have hnn : 0 ≤ pseudoMarginalEstimator 2 M.weight x.1 x.2 :=
        pseudoMarginalEstimator_nonneg 2 (fun c θ ↦ (M.pos_weight c θ).le) x.1 x.2
      rw [← ENNReal.ofReal_add hnn (by norm_num)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hwi : ∀ i : Fin 2, M.weight x.1 (x.2 i) ≤ M.tildePiC x.1 - 1 / 4 := fun i ↦ by
        have hxi := hx i
        change max 1 (x.2 i 0 + x.2 i 1) ≤ x.1.1 0 + 3 / 2 - 1 / 4
        exact max_le (by linarith [(ce_c_mem x.1).1]) (by linarith [hxi.1, hxi.2.2])
      have hsum_le : ∑ i : Fin 2, M.weight x.1 (x.2 i) ≤ 2 * (M.tildePiC x.1 - 1 / 4) := by
        rw [Fin.sum_univ_two]; linarith [hwi 0, hwi 1]
      rw [pseudoMarginalEstimator_apply]
      norm_num at hsum_le ⊢
      linarith
    have hpos_add : 0 < ENNReal.ofReal (1 / 4) * ν S := by
      rw [hν_S]; exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by norm_num)).ne' (by norm_num)
    have htop_rhs : ∫⁻ x in S, ENNReal.ofReal (M.tildePiC x.1) ∂ν ≠ ⊤ := by
      have hle_all : ∫⁻ x in S, ENNReal.ofReal (M.tildePiC x.1) ∂ν ≤
          ∫⁻ x, ENNReal.ofReal (M.tildePiC x.1) ∂ν := setLIntegral_le_lintegral _ _
      exact ne_top_of_le_ne_top (hZ_eq ▸ hZ_ne_top) hle_all
    have htop_lhs :
        ∫⁻ x in S, ENNReal.ofReal (pseudoMarginalEstimator 2 M.weight x.1 x.2) ∂ν ≠ ⊤ := by
      have hle_all : ∫⁻ x in S, ENNReal.ofReal (pseudoMarginalEstimator 2 M.weight x.1 x.2) ∂ν ≤
          ∫⁻ x, ENNReal.ofReal (pseudoMarginalEstimator 2 M.weight x.1 x.2) ∂ν :=
        setLIntegral_le_lintegral _ _
      exact ne_top_of_le_ne_top (hZ_hat_eq ▸ hZ_ne_top) hle_all
    exact lt_of_lt_of_le (ENNReal.lt_add_right htop_lhs hpos_add.ne') hadd_le
  have hmeas_lt : piHat S < Pi₀ S := by
    rw [show piHat = normalizedDensityMeasure ν
        (fun x ↦ ENNReal.ofReal (pseudoMarginalEstimator 2 M.weight x.1 x.2)) from
        pseudoMarginalTarget_def _ _ _ _,
      normalizedDensityMeasure_apply _ _ hS_meas,
      show Pi₀ = normalizedDensityMeasure ν (fun x ↦ ENNReal.ofReal (M.tildePiC x.1)) from rfl,
      normalizedDensityMeasure_apply _ _ hS_meas, hZ_hat_eq, hZ_eq]
    have hinv_pos : 0 < (∫⁻ c, ENNReal.ofReal (M.tildePiC c) ∂M.rangeRefMeasure)⁻¹ :=
      ENNReal.inv_pos.mpr hZ_ne_top
    have hinv_top : (∫⁻ c, ENNReal.ofReal (M.tildePiC c) ∂M.rangeRefMeasure)⁻¹ ≠ ⊤ :=
      ENNReal.inv_ne_top.mpr hZ_pos.ne'
    exact ENNReal.mul_lt_mul_right hinv_pos.ne' hinv_top hnum_lt
  have hreal_lt : piHat.real S < Pi₀.real S :=
    ENNReal.toReal_strict_mono (measure_ne_top Pi₀ S) hmeas_lt
  have heq_real : Pi₀.real S = piHat.real S := by
    have habs := abs_measureReal_sub_le_tvDist (μ := Pi₀) (ν := piHat) hS_meas
    rw [htv0] at habs
    have hle := (abs_le.mp habs).2
    have hge := (abs_le.mp habs).1
    linarith
  exact hreal_lt.ne heq_real.symm

/-! ### 3. Conditioning Failure in `\label{thm:weak-tv}`(iii) (`\eqref{eq:weak-tv}`) -/

/-- Counterexample for `\label{thm:weak-tv}`(iii) (`\eqref{eq:weak-tv}`) on genuine
`PseudoMarginalAssumptions 2 1 1 (EuclideanSpace ℝ (Fin 2))` models (`Θ = [1, 2]^2`, rational map
`ξ(θ) = θ₀`, uniform `[1, 2]` fiber):
1. At `k = 0`, even with `w ≡ 1` (so fiber resampling with `N = 1` is exact) and `ρ₀.map fst =
   π_C`, initializing `ρ₀ = π_C × δ_{U_0}` yields `d_{\mathrm{TV}}(\mathcal{L}(\theta_0), \pi) = 2
   > 0`, refuting the literal `k = 0` bound `0 + 0` of `\eqref{eq:weak-tv}`.
2. At `k = 1` starting from Algorithm `\label{alg:IAPMCMC}` Line 1 initialization
   `ρ₀ = ρ_C ⊗ₘ iidFiberKernel`, MH acceptance/rejection couples `(c₁, U₁)` so that
   `ρ₁ ≠ (ρ₁.map Prod.fst) ⊗ₘ iidFiberKernel`, falsifying the proof's assumption
   `U_k \mid \boldsymbol{c}_k \sim \mu_{N, \boldsymbol{c}_k}`. -/
theorem erratum_thm_weak_tv_k0_and_coupled_conditional :
    (∃ (M : PseudoMarginalAssumptions 2 1 1 (EuclideanSpace ℝ (Fin 2)))
        (ρ₀ : Measure (↥(M.rationalMap.eval '' M.admissible) ×
          (Fin 1 → EuclideanSpace ℝ (Fin 2)))),
      have : IsMarkovKernel M.fiberKernel := M.isMarkovKernel_fiberKernel
      have : SigmaFinite M.rangeRefMeasure := M.sigmaFinite_rangeRefMeasure
      IsProbabilityMeasure ρ₀ ∧
        (∀ c, tvDist (resampledLaw (M.fiberKernel c) 1
            (M.measurable_uncurry_weight.of_uncurry_left (x := c)))
          (conditionalTargetKernel M.fiberKernel M.measurable_uncurry_weight c) = 0) ∧
        tvDist (ρ₀.map Prod.fst) (marginalTargetMeasure M.rangeRefMeasure M.tildePiC) = 0 ∧
        0 < tvDist (reconstructedChainLaw M.rangeRefMeasure M.fiberKernel 1
            M.measurable_uncurry_weight M.proposalDensity ρ₀ 0)
          (fullTargetMeasure M.rangeRefMeasure M.fiberKernel M.tildePiC
            M.measurable_uncurry_weight) ∧
        tvDist (reconstructedChainLaw M.rangeRefMeasure M.fiberKernel 1
            M.measurable_uncurry_weight M.proposalDensity ρ₀ 0)
          (fullTargetMeasure M.rangeRefMeasure M.fiberKernel M.tildePiC
            M.measurable_uncurry_weight) = 2) ∧
    (∃ (M : PseudoMarginalAssumptions 2 1 1 (EuclideanSpace ℝ (Fin 2)))
        (ρ_C : Measure ↥(M.rationalMap.eval '' M.admissible)),
      have : IsMarkovKernel M.fiberKernel := M.isMarkovKernel_fiberKernel
      have : SigmaFinite M.rangeRefMeasure := M.sigmaFinite_rangeRefMeasure
      let ρ₀ := ρ_C ⊗ₘ iidFiberKernel M.fiberKernel 1
      let ρ₁ := pseudoMarginalKernel M.rangeRefMeasure M.fiberKernel 1 M.weight M.proposalDensity ∘ₘ
        ρ₀
      IsProbabilityMeasure ρ_C ∧
        ρ₁ ≠ (ρ₁.map Prod.fst) ⊗ₘ iidFiberKernel M.fiberKernel 1) := by
  refine ⟨?_, ?_⟩
  · let w₁ : ↥cePMRange → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ _ ↦ 1
    let tildePiC₁ : ↥cePMRange → ℝ := fun _ ↦ 1
    have hunb₁ : ∀ c, ∫ θ, w₁ c θ ∂(cePMKernel c) = tildePiC₁ c := fun c ↦ by
      have : IsProbabilityMeasure (cePMKernel c) := isMarkovKernel_cePMKernel.isProbabilityMeasure c
      simp [w₁, tildePiC₁, probReal_univ]
    let M₁ : PseudoMarginalAssumptions 2 1 1 (EuclideanSpace ℝ (Fin 2)) :=
      { admissible := cePMDom
        isCompact_admissible := isCompact_cePMDom
        isConnected_admissible := isConnected_cePMDom
        rationalMap := cePMMap
        subset_regularDomain := fun _ _ j ↦ by fin_cases j; simp [evalPoly_apply]
        ae_surjective_fderiv := cePM_ae_surjective
        pos_volume_range := cePM_pos_vol_range
        pos_sampleCount := by norm_num
        fiberKernel := cePMKernel
        isMarkovKernel_fiberKernel := isMarkovKernel_cePMKernel
        weight := w₁
        measurable_uncurry_weight := measurable_const
        pos_weight := fun _ _ ↦ zero_lt_one
        memLp_weight := cePM_memLp measurable_const (fun _ _ ↦ zero_lt_one) 1 (fun _ _ _ ↦ le_rfl)
        tildePiC := tildePiC₁
        measurable_tildePiC := measurable_const
        unbiased_tildePiC := hunb₁
        integrable_tildePiC :=
          cePM_integrable_tildePiC measurable_const zero_lt_one (fun _ ↦ ⟨le_rfl, le_rfl⟩)
        pos_integral_tildePiC :=
          cePM_pos_integral_tildePiC measurable_const zero_lt_one (fun _ ↦ ⟨le_rfl, le_rfl⟩)
        integrable_resamplingConst :=
          cePM_integrable_resamplingConst measurable_const (fun _ _ ↦ zero_lt_one) 1
            (fun _ _ _ ↦ le_rfl) measurable_const zero_lt_one (fun _ ↦ ⟨le_rfl, le_rfl⟩)
        proposalDensity := fun _ _ ↦ 1
        measurable_uncurry_proposal := measurable_const
        pos_proposal := fun _ _ ↦ zero_lt_one
        lintegral_proposal_eq_one := fun _ ↦ by
          rw [ENNReal.ofReal_one, lintegral_one, ce_vol_univ] }
    have : IsMarkovKernel M₁.fiberKernel := M₁.isMarkovKernel_fiberKernel
    have : SigmaFinite M₁.rangeRefMeasure := M₁.sigmaFinite_rangeRefMeasure
    let π_C := marginalTargetMeasure M₁.rangeRefMeasure M₁.tildePiC
    have hπC_prob : IsProbabilityMeasure π_C :=
      isProbabilityMeasure_marginalTargetMeasure (ae_of_all _ fun _ ↦ zero_le_one)
        M₁.integrable_tildePiC M₁.pos_integral_tildePiC
    let u₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3 / 2, 3 / 2]
    let U₀ : Fin 1 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ u₀
    let ρ₀ : Measure (↥(M₁.rationalMap.eval '' M₁.admissible) ×
        (Fin 1 → EuclideanSpace ℝ (Fin 2))) :=
      π_C.prod (Measure.dirac U₀)
    have hρ₀_prob : IsProbabilityMeasure ρ₀ := Measure.prod.instIsProbabilityMeasure π_C _
    have hres_zero : ∀ c, tvDist (resampledLaw (M₁.fiberKernel c) 1
          (M₁.measurable_uncurry_weight.of_uncurry_left (x := c)))
        (conditionalTargetKernel M₁.fiberKernel M₁.measurable_uncurry_weight c) = 0 := fun c ↦ by
      have : IsProbabilityMeasure (M₁.fiberKernel c) :=
        M₁.isMarkovKernel_fiberKernel.isProbabilityMeasure c
      have hcond : conditionalTargetKernel M₁.fiberKernel M₁.measurable_uncurry_weight c =
          M₁.fiberKernel c := by
        rw [conditionalTargetKernel_apply, normalizedDensityMeasure_def]
        change (∫⁻ _ : EuclideanSpace ℝ (Fin 2), ENNReal.ofReal 1 ∂(M₁.fiberKernel c))⁻¹ •
            (M₁.fiberKernel c).withDensity (fun _ ↦ ENNReal.ofReal 1) = M₁.fiberKernel c
        simp [measure_univ]
      have hres : resampledLaw (M₁.fiberKernel c) 1
          (M₁.measurable_uncurry_weight.of_uncurry_left (x := c)) = M₁.fiberKernel c := by
        ext s hs
        rw [resampledLaw_def, Measure.bind_apply hs (Kernel.aemeasurable _)]
        have hpt : ∀ U : Fin 1 → EuclideanSpace ℝ (Fin 2),
            resamplingKernel 1 (M₁.measurable_uncurry_weight.of_uncurry_left (x := c)) U s =
              s.indicator (1 : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞) (U 0) := fun U ↦ by
          rw [resamplingKernel_apply, resamplingMeasure_apply 1 _ U hs, Fin.sum_univ_one]
          have hwt : normalizedImportanceWeight 1 (M₁.weight c) U 0 = 1 := by
            change normalizedImportanceWeight 1 (fun _ ↦ (1 : ℝ)) U 0 = 1
            simp [normalizedImportanceWeight_apply]
          rw [hwt, ENNReal.ofReal_one, one_mul]
        simp_rw [hpt]
        have hind_meas : Measurable (s.indicator (1 : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞)) :=
          measurable_const.indicator hs
        have hmap_eval := lintegral_map hind_meas (measurable_pi_apply (0 : Fin 1))
          (μ := Measure.pi (fun _ : Fin 1 ↦ M₁.fiberKernel c))
        rw [← hmap_eval, (measurePreserving_eval (fun _ : Fin 1 ↦ M₁.fiberKernel c) 0).map_eq,
          lintegral_indicator hs]
        simp only [Pi.one_apply, setLIntegral_one]
      rw [hres, hcond, tvDist_self]
    have hmap : ρ₀.map Prod.fst = π_C := by
      dsimp only [ρ₀]
      rw [Measure.map_fst_prod, measure_univ, one_smul]
    have hrec : reconstructedChainLaw M₁.rangeRefMeasure M₁.fiberKernel 1
        M₁.measurable_uncurry_weight M₁.proposalDensity ρ₀ 0 = Measure.dirac u₀ := by
      ext s hs
      rw [reconstructedChainLaw_def, pow_zero, show (1 : Kernel _ _) = Kernel.id from rfl,
        Measure.id_comp, Measure.bind_apply hs (Kernel.aemeasurable _)]
      have hpt : ∀ p : ↥(M₁.rationalMap.eval '' M₁.admissible) ×
          (Fin 1 → EuclideanSpace ℝ (Fin 2)),
          jointResamplingKernel 1 M₁.measurable_uncurry_weight p s =
            s.indicator (1 : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞) (p.2 0) := fun p ↦ by
        rw [jointResamplingKernel_apply, resamplingMeasure_apply 1 _ p.2 hs, Fin.sum_univ_one]
        have hwt : normalizedImportanceWeight 1 (M₁.weight p.1) p.2 0 = 1 := by
          change normalizedImportanceWeight 1 (fun _ ↦ (1 : ℝ)) p.2 0 = 1
          simp [normalizedImportanceWeight_apply]
        rw [hwt, ENNReal.ofReal_one, one_mul]
      simp_rw [hpt]
      dsimp only [ρ₀]
      have hf_prod : Measurable (fun a : ↥(M₁.rationalMap.eval '' M₁.admissible) ×
          (Fin 1 → EuclideanSpace ℝ (Fin 2)) ↦
          s.indicator (1 : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞) (a.2 0)) :=
        (measurable_const.indicator hs).comp ((measurable_pi_apply 0).comp measurable_snd)
      have hf_fst : Measurable (fun U : Fin 1 → EuclideanSpace ℝ (Fin 2) ↦
          s.indicator (1 : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞) (U 0)) :=
        (measurable_const.indicator hs).comp (measurable_pi_apply 0)
      rw [lintegral_prod _ hf_prod.aemeasurable]
      simp_rw [lintegral_dirac' _ hf_fst]
      rw [lintegral_const, measure_univ, mul_one, Measure.dirac_apply' _ hs]
    have hfull_prob : IsProbabilityMeasure
        (fullTargetMeasure M₁.rangeRefMeasure M₁.fiberKernel M₁.tildePiC
          M₁.measurable_uncurry_weight) := by
      have : IsMarkovKernel (conditionalTargetKernel M₁.fiberKernel M₁.measurable_uncurry_weight) :=
        isMarkovKernel_conditionalTargetKernel M₁.fiberKernel M₁.measurable_uncurry_weight
          (fun c θ ↦ (M₁.pos_weight c θ).le)
          (fun c ↦ (M₁.memLp_weight c).integrable one_le_two)
          (fun c ↦ by rw [M₁.unbiased_tildePiC]; exact zero_lt_one)
      rw [fullTargetMeasure_def]
      infer_instance
    have hfull_atom :
        fullTargetMeasure M₁.rangeRefMeasure M₁.fiberKernel M₁.tildePiC
          M₁.measurable_uncurry_weight {u₀} = 0 := by
      rw [fullTargetMeasure_def, Measure.bind_apply (measurableSet_singleton u₀)
        (Kernel.aemeasurable _)]
      have hpt : ∀ c : ↥(M₁.rationalMap.eval '' M₁.admissible),
          conditionalTargetKernel M₁.fiberKernel M₁.measurable_uncurry_weight c {u₀} = 0 :=
        fun c ↦ by
          have : IsProbabilityMeasure (M₁.fiberKernel c) :=
            M₁.isMarkovKernel_fiberKernel.isProbabilityMeasure c
          rw [conditionalTargetKernel_apply, normalizedDensityMeasure_def]
          have heq : (M₁.fiberKernel c).withDensity (fun _ ↦ ENNReal.ofReal 1) =
              M₁.fiberKernel c := by simp
          change (∫⁻ _ : EuclideanSpace ℝ (Fin 2), ENNReal.ofReal 1 ∂(M₁.fiberKernel c))⁻¹ •
              ((M₁.fiberKernel c).withDensity fun _ ↦ ENNReal.ofReal 1) {u₀} = 0
          rw [heq]
          change (∫⁻ _, ENNReal.ofReal 1 ∂(M₁.fiberKernel c))⁻¹ * cePMKernel c {u₀} = 0
          rw [cePMKernel_apply c, Measure.map_apply (measurable_cePMFiberFun c)
            (measurableSet_singleton u₀)]
          have hsub : cePMFiberFun c ⁻¹' {u₀} ⊆ ({(3 / 2 : ℝ)} : Set ℝ) := fun t ht ↦ by
            have ht1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) ht
            simpa [cePMFiberFun, u₀] using ht1
          have hzero : TauCeti.Probability.uniformMeasure (1 : ℝ) 2 (cePMFiberFun c ⁻¹' {u₀}) =
              0 := by
            refine measure_mono_null hsub ?_
            rw [TauCeti.Probability.uniformMeasure_apply]
            have hle : volume (({(3 / 2 : ℝ)} : Set ℝ) ∩ Ioc 1 2) ≤ volume {(3 / 2 : ℝ)} :=
              measure_mono Set.inter_subset_left
            rw [Real.volume_singleton] at hle
            simp [le_zero_iff.mp hle]
          rw [hzero, mul_zero]
      simp_rw [hpt]
      exact lintegral_zero
    have htv_eq : tvDist (reconstructedChainLaw M₁.rangeRefMeasure M₁.fiberKernel 1
          M₁.measurable_uncurry_weight M₁.proposalDensity ρ₀ 0)
        (fullTargetMeasure M₁.rangeRefMeasure M₁.fiberKernel M₁.tildePiC
          M₁.measurable_uncurry_weight) = 2 := by
      rw [hrec, tvDist_dirac_left, Measure.real, hfull_atom, ENNReal.toReal_zero, sub_zero, mul_one]
    exact ⟨M₁, ρ₀, hρ₀_prob, hres_zero, by rw [hmap, tvDist_self],
      by rw [htv_eq]; exact zero_lt_two, htv_eq⟩
  · let w₂ : ↥cePMRange → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ θ ↦ max 1 (θ 1)
    have hw₂_meas : Measurable (Function.uncurry w₂) :=
      measurable_const.max ((EuclideanSpace.proj (1 : Fin 2)).continuous.measurable.comp
        measurable_snd)
    have hw₂_pos : ∀ c θ, 0 < w₂ c θ := fun _ _ ↦ lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hw₂_bd : ∀ c t, t ∈ Ioc (1 : ℝ) 2 → w₂ c (cePMFiberFun c t) ≤ 2 := fun c t ht ↦
      max_le (by norm_num) (by change t ≤ 2; exact ht.2)
    let tildePiC₂ : ↥cePMRange → ℝ := fun _ ↦ 3 / 2
    have hunb₂ : ∀ c, ∫ θ, w₂ c θ ∂(cePMKernel c) = tildePiC₂ c := fun c ↦ by
      have : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure (1 : ℝ) 2) :=
        TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num)
      rw [cePMKernel_apply c, integral_map (measurable_cePMFiberFun c).aemeasurable
        (hw₂_meas.of_uncurry_left (x := c)).aestronglyMeasurable]
      have hcongr : (fun t ↦ w₂ c (cePMFiberFun c t)) =ᵐ[
          TauCeti.Probability.uniformMeasure (1 : ℝ) 2] fun t ↦ t := by
        filter_upwards [TauCeti.Probability.ae_mem_Ioc_uniformMeasure] with t ht
        simp only [w₂, cePMFiberFun, Matrix.cons_val_one]
        exact max_eq_right ht.1.le
      rw [integral_congr_ae hcongr, TauCeti.Probability.integral_id_uniformMeasure (by norm_num)]
      dsimp only [tildePiC₂]; norm_num
    let M₂ : PseudoMarginalAssumptions 2 1 1 (EuclideanSpace ℝ (Fin 2)) :=
      { admissible := cePMDom
        isCompact_admissible := isCompact_cePMDom
        isConnected_admissible := isConnected_cePMDom
        rationalMap := cePMMap
        subset_regularDomain := fun _ _ j ↦ by fin_cases j; simp [evalPoly_apply]
        ae_surjective_fderiv := cePM_ae_surjective
        pos_volume_range := cePM_pos_vol_range
        pos_sampleCount := by norm_num
        fiberKernel := cePMKernel
        isMarkovKernel_fiberKernel := isMarkovKernel_cePMKernel
        weight := w₂
        measurable_uncurry_weight := hw₂_meas
        pos_weight := hw₂_pos
        memLp_weight := cePM_memLp hw₂_meas hw₂_pos 2 hw₂_bd
        tildePiC := tildePiC₂
        measurable_tildePiC := measurable_const
        unbiased_tildePiC := hunb₂
        integrable_tildePiC :=
          cePM_integrable_tildePiC measurable_const (m := (3 / 2 : ℝ)) (M_hi := (3 / 2 : ℝ))
            (by norm_num) (fun _ ↦ ⟨le_rfl, le_rfl⟩)
        pos_integral_tildePiC :=
          cePM_pos_integral_tildePiC measurable_const (m := (3 / 2 : ℝ)) (M_hi := (3 / 2 : ℝ))
            (by norm_num) (fun _ ↦ ⟨le_rfl, le_rfl⟩)
        integrable_resamplingConst :=
          cePM_integrable_resamplingConst hw₂_meas hw₂_pos 2 hw₂_bd measurable_const
            (m := (3 / 2 : ℝ)) (M_hi := (3 / 2 : ℝ)) (by norm_num) (fun _ ↦ ⟨le_rfl, le_rfl⟩)
        proposalDensity := fun _ _ ↦ 1
        measurable_uncurry_proposal := measurable_const
        pos_proposal := fun _ _ ↦ zero_lt_one
        lintegral_proposal_eq_one := fun _ ↦ by
          rw [ENNReal.ofReal_one, lintegral_one, ce_vol_univ] }
    have : IsMarkovKernel M₂.fiberKernel := M₂.isMarkovKernel_fiberKernel
    have : IsMarkovKernel (iidFiberKernel M₂.fiberKernel 1) :=
      isMarkovKernel_iidFiberKernel M₂.fiberKernel 1
    have : SigmaFinite M₂.rangeRefMeasure := M₂.sigmaFinite_rangeRefMeasure
    have hvol_M₂ : M₂.rangeRefMeasure Set.univ = 1 := by
      rw [M₂.rangeRefMeasure_def]; exact ce_vol_univ
    let ρ_C : Measure ↥(M₂.rationalMap.eval '' M₂.admissible) := M₂.rangeRefMeasure
    have hρC_prob : IsProbabilityMeasure ρ_C := ⟨hvol_M₂⟩
    let ν : Measure (↥(M₂.rationalMap.eval '' M₂.admissible) ×
        (Fin 1 → EuclideanSpace ℝ (Fin 2))) :=
      pseudoMarginalRefMeasure M₂.rangeRefMeasure M₂.fiberKernel 1
    have hν_prob : IsProbabilityMeasure ν := by
      rw [show ν = ρ_C ⊗ₘ iidFiberKernel M₂.fiberKernel 1 from
        pseudoMarginalRefMeasure_def _ _ _]
      infer_instance
    let κ := pseudoMarginalKernel M₂.rangeRefMeasure M₂.fiberKernel 1 M₂.weight M₂.proposalDensity
    have hκ_mk : IsMarkovKernel κ := isMarkovKernel_pseudoMarginalKernel M₂.rangeRefMeasure
      M₂.fiberKernel 1 M₂.measurable_uncurry_weight M₂.measurable_uncurry_proposal
      (fun c ↦ M₂.rangeRefMeasure_def ▸ M₂.lintegral_proposal_eq_one c)
    let ρ₁ := κ ∘ₘ (ρ_C ⊗ₘ iidFiberKernel M₂.fiberKernel 1)
    have hρ₁_prob : IsProbabilityMeasure ρ₁ :=
      ⟨by rw [Measure.bind_apply MeasurableSet.univ κ.aemeasurable]; simp [measure_univ]⟩
    have hρ₁_fst_prob : IsProbabilityMeasure (ρ₁.map Prod.fst) :=
      ⟨by rw [Measure.map_apply measurable_fst MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
    refine ⟨M₂, ρ_C, hρC_prob, fun heq ↦ ?_⟩
    let coord1 : ↥(M₂.rationalMap.eval '' M₂.admissible) ×
        (Fin 1 → EuclideanSpace ℝ (Fin 2)) → ℝ := fun x ↦ x.2 0 1
    have hcoord1_meas : Measurable coord1 :=
      (EuclideanSpace.proj (1 : Fin 2)).continuous.measurable.comp
        ((measurable_pi_apply 0).comp measurable_snd)
    let SPos : Set (↥(M₂.rationalMap.eval '' M₂.admissible) ×
        (Fin 1 → EuclideanSpace ℝ (Fin 2))) :=
      coord1 ⁻¹' Ioc (3 / 2 : ℝ) 2
    let SNeg : Set (↥(M₂.rationalMap.eval '' M₂.admissible) ×
        (Fin 1 → EuclideanSpace ℝ (Fin 2))) :=
      coord1 ⁻¹' Ioc (1 : ℝ) (3 / 2)
    let SPos' : Set (↥(M₂.rationalMap.eval '' M₂.admissible) ×
        (Fin 1 → EuclideanSpace ℝ (Fin 2))) :=
      coord1 ⁻¹' Ioc (7 / 4 : ℝ) 2
    let SNeg' : Set (↥(M₂.rationalMap.eval '' M₂.admissible) ×
        (Fin 1 → EuclideanSpace ℝ (Fin 2))) :=
      coord1 ⁻¹' Ioc (1 : ℝ) (5 / 4)
    have hSPos_meas : MeasurableSet SPos := measurableSet_Ioc.preimage hcoord1_meas
    have hSNeg_meas : MeasurableSet SNeg := measurableSet_Ioc.preimage hcoord1_meas
    have hSPos'_meas : MeasurableSet SPos' := measurableSet_Ioc.preimage hcoord1_meas
    have hSNeg'_meas : MeasurableSet SNeg' := measurableSet_Ioc.preimage hcoord1_meas
    have hν_coord : ∀ {a b : ℝ}, 1 ≤ a → b ≤ 2 →
        ν (coord1 ⁻¹' Ioc a b) = ENNReal.ofReal (b - a) := fun {a b} ha1 hb2 ↦ by
      have hs : MeasurableSet (coord1 ⁻¹' Ioc a b) := measurableSet_Ioc.preimage hcoord1_meas
      rw [show ν = M₂.rangeRefMeasure ⊗ₘ iidFiberKernel M₂.fiberKernel 1 from
          pseudoMarginalRefMeasure_def _ _ _,
        Measure.compProd_apply hs]
      have hfib : ∀ c : ↥(M₂.rationalMap.eval '' M₂.admissible),
          iidFiberKernel M₂.fiberKernel 1 c (Prod.mk c ⁻¹' (coord1 ⁻¹' Ioc a b)) =
            ENNReal.ofReal (b - a) := fun c ↦ by
        let A_ab : Set (EuclideanSpace ℝ (Fin 2)) := {θ | θ 1 ∈ Ioc a b}
        have hpre : Prod.mk c ⁻¹' (coord1 ⁻¹' Ioc a b) = Set.univ.pi (fun _ : Fin 1 ↦ A_ab) := by
          ext U; simp [coord1, A_ab]
        have hAc : M₂.fiberKernel c A_ab = ENNReal.ofReal (b - a) := by
          have hA_meas : MeasurableSet A_ab :=
            measurableSet_Ioc.preimage (EuclideanSpace.proj (1 : Fin 2)).continuous.measurable
          change cePMKernel c A_ab = ENNReal.ofReal (b - a)
          rw [cePMKernel_apply c, Measure.map_apply (measurable_cePMFiberFun c) hA_meas]
          have hpre_t : cePMFiberFun c ⁻¹' A_ab = Ioc a b := by
            ext t; simp [A_ab, cePMFiberFun]
          rw [hpre_t, uniformMeasure_one_two_Ioc ha1 hb2]
        rw [iidFiberKernel_apply, hpre, Measure.pi_pi, Finset.prod_const, Finset.card_fin,
          pow_one, hAc]
      simp_rw [hfib, lintegral_const, hvol_M₂, mul_one]
    have hν_SPos : ν SPos = 1 / 2 := by
      rw [show SPos = coord1 ⁻¹' Ioc (3 / 2 : ℝ) 2 from rfl,
        hν_coord (by norm_num) le_rfl]
      norm_num [ENNReal.ofReal_div_of_pos]
    have hν_SNeg : ν SNeg = 1 / 2 := by
      rw [show SNeg = coord1 ⁻¹' Ioc (1 : ℝ) (3 / 2) from rfl,
        hν_coord le_rfl (by norm_num)]
      norm_num [ENNReal.ofReal_div_of_pos]
    have hν_SPos' : ν SPos' = 1 / 4 := by
      rw [show SPos' = coord1 ⁻¹' Ioc (7 / 4 : ℝ) 2 from rfl,
        hν_coord (by norm_num) le_rfl]
      norm_num [ENNReal.ofReal_div_of_pos]
    have hν_SNeg' : ν SNeg' = 1 / 4 := by
      rw [show SNeg' = coord1 ⁻¹' Ioc (1 : ℝ) (5 / 4) from rfl,
        hν_coord le_rfl (by norm_num)]
      norm_num [ENNReal.ofReal_div_of_pos]
    have hRHS : ((ρ₁.map Prod.fst) ⊗ₘ iidFiberKernel M₂.fiberKernel 1) SPos = 1 / 2 := by
      rw [Measure.compProd_apply hSPos_meas]
      have hfib : ∀ c : ↥(M₂.rationalMap.eval '' M₂.admissible),
          iidFiberKernel M₂.fiberKernel 1 c (Prod.mk c ⁻¹' SPos) = 1 / 2 := fun c ↦ by
        let A_ab : Set (EuclideanSpace ℝ (Fin 2)) := {θ | θ 1 ∈ Ioc (3 / 2 : ℝ) 2}
        have hpre : Prod.mk c ⁻¹' SPos = Set.univ.pi (fun _ : Fin 1 ↦ A_ab) := by
          ext U; simp [SPos, coord1, A_ab]
        have hAc : M₂.fiberKernel c A_ab = 1 / 2 := by
          have hA_meas : MeasurableSet A_ab :=
            measurableSet_Ioc.preimage (EuclideanSpace.proj (1 : Fin 2)).continuous.measurable
          change cePMKernel c A_ab = 1 / 2
          rw [cePMKernel_apply c, Measure.map_apply (measurable_cePMFiberFun c) hA_meas]
          have hpre_t : cePMFiberFun c ⁻¹' A_ab = Ioc (3 / 2 : ℝ) 2 := by
            ext t; simp [A_ab, cePMFiberFun]
          rw [hpre_t, uniformMeasure_one_two_Ioc (by norm_num) le_rfl]
          norm_num [ENNReal.ofReal_div_of_pos]
        rw [iidFiberKernel_apply, hpre, Measure.pi_pi, Finset.prod_const, Finset.card_fin,
          pow_one, hAc]
      simp_rw [hfib, lintegral_const, measure_univ, mul_one]
    let p : (↥(M₂.rationalMap.eval '' M₂.admissible) ×
        (Fin 1 → EuclideanSpace ℝ (Fin 2))) → ℝ≥0∞ :=
      fun x ↦ ENNReal.ofReal (pseudoMarginalEstimator 1 M₂.weight x.1 x.2)
    have hp_meas : Measurable p :=
      ENNReal.measurable_ofReal.comp
        (measurable_uncurry_pseudoMarginalEstimator 1 M₂.measurable_uncurry_weight)
    have hp_eq : ∀ x, p x = ENNReal.ofReal (max 1 (coord1 x)) := fun x ↦ by
      simp [p, pseudoMarginalEstimator_apply, M₂, w₂, coord1]
    let α := targetRatioAcceptProb p
    have hα_meas : Measurable (Function.uncurry α) :=
      measurable_uncurry_targetRatioAcceptProb hp_meas
    have hκ_eq : κ = acceptRejectKernel (Kernel.const _ ν) α := by
      dsimp only [κ]
      rw [pseudoMarginalKernel_def]
      have hprop_eq : (fun x y : ↥(M₂.rationalMap.eval '' M₂.admissible) ×
          (Fin 1 → EuclideanSpace ℝ (Fin 2)) ↦
          ENNReal.ofReal (M₂.proposalDensity x.1 y.1)) = fun _ _ ↦ 1 := by
        ext x y; simp [M₂]
      rw [hprop_eq]
      exact mhKernel_const_one_eq_acceptRejectKernel ν hp_meas
    have hdisj : Disjoint SPos SNeg := by
      rw [Set.disjoint_left]
      intro x hx₁ hx₂
      have h1 : 3 / 2 < coord1 x := hx₁.1
      have h2 : coord1 x ≤ 3 / 2 := hx₂.2
      linarith
    have hhalf_sq : (1 / 2 : ℝ≥0∞) * (1 / 2) = 1 / 4 := by
      rw [one_div, one_div, ← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
      norm_num
    have hκ_pos : ∀ x ∈ SPos,
        1 / 2 + ∫⁻ y in SNeg, (1 - α x y) ∂ν ≤ κ x SPos := fun x hx ↦ by
      rw [hκ_eq, acceptRejectKernel_apply' _ hα_meas x hSPos_meas, Set.indicator_of_mem hx,
        Pi.one_apply, one_mul, Kernel.const_apply]
      have hsub_le : ∫⁻ y in SPos ∪ SNeg, (1 - α x y) ∂ν ≤ ∫⁻ y, (1 - α x y) ∂ν :=
        setLIntegral_le_lintegral _ _
      rw [Measure.restrict_union hdisj hSNeg_meas, lintegral_add_measure] at hsub_le
      have hcancel : (∫⁻ y in SPos, α x y ∂ν) + (∫⁻ y in SPos, (1 - α x y) ∂ν) = 1 / 2 := by
        rw [← lintegral_add_left (hα_meas.of_uncurry_left (x := x))]
        have hsum1 : (fun y ↦ α x y + (1 - α x y)) = fun _ ↦ (1 : ℝ≥0∞) := funext fun y ↦
          add_tsub_cancel_of_le (targetRatioAcceptProb_le_one p x y)
        rw [hsum1, setLIntegral_one, hν_SPos]
      calc 1 / 2 + ∫⁻ y in SNeg, (1 - α x y) ∂ν
          = (∫⁻ y in SPos, α x y ∂ν) + (∫⁻ y in SPos, (1 - α x y) ∂ν) +
              ∫⁻ y in SNeg, (1 - α x y) ∂ν := by rw [hcancel]
        _ = (∫⁻ y in SPos, α x y ∂ν) +
              ((∫⁻ y in SPos, (1 - α x y) ∂ν) + ∫⁻ y in SNeg, (1 - α x y) ∂ν) := by ring
        _ ≤ (∫⁻ y in SPos, α x y ∂ν) + ∫⁻ y, (1 - α x y) ∂ν := add_le_add le_rfl hsub_le
    have hκ_neg : ∀ x, ∫⁻ y in SPos, α x y ∂ν ≤ κ x SPos := fun x ↦ by
      rw [hκ_eq, acceptRejectKernel_apply' _ hα_meas x hSPos_meas, Kernel.const_apply]
      exact le_self_add
    have hLHS_ge :
        (1 / 4 : ℝ≥0∞) + ∫⁻ x in SNeg, ∫⁻ y in SPos, ((1 - α y x) + α x y) ∂ν ∂ν ≤ ρ₁ SPos := by
      have h1 : (∫⁻ x in SPos, κ x SPos ∂ν) + (∫⁻ x in SNeg, κ x SPos ∂ν) ≤ ρ₁ SPos := by
        dsimp only [ρ₁]
        rw [show (ρ_C ⊗ₘ iidFiberKernel M₂.fiberKernel 1) = ν from
            (pseudoMarginalRefMeasure_def _ _ _).symm,
          Measure.bind_apply hSPos_meas κ.aemeasurable, ← lintegral_add_measure,
          ← Measure.restrict_union hdisj hSNeg_meas]
        exact setLIntegral_le_lintegral _ _
      have h2 : (1 / 4 : ℝ≥0∞) + ∫⁻ x in SNeg, ∫⁻ y in SPos, (1 - α y x) ∂ν ∂ν ≤
          ∫⁻ x in SPos, κ x SPos ∂ν := by
        have hmono : ∫⁻ x in SPos, (1 / 2 + ∫⁻ y in SNeg, (1 - α x y) ∂ν) ∂ν ≤
            ∫⁻ x in SPos, κ x SPos ∂ν := setLIntegral_mono' hSPos_meas hκ_pos
        have hconst : ∫⁻ _ in SPos, (1 / 2 : ℝ≥0∞) ∂ν = 1 / 4 := by
          rw [setLIntegral_const, hν_SPos, hhalf_sq]
        have hswap : (∫⁻ x in SPos, ∫⁻ y in SNeg, (1 - α x y) ∂ν ∂ν) =
            ∫⁻ x in SNeg, ∫⁻ y in SPos, (1 - α y x) ∂ν ∂ν := by
          have hm_sub : Measurable (Function.uncurry fun x y ↦ 1 - α x y) :=
            measurable_const.sub hα_meas
          exact lintegral_lintegral_swap hm_sub.aemeasurable
        rw [lintegral_add_left measurable_const, hconst, hswap] at hmono
        exact hmono
      have h3 : ∫⁻ x in SNeg, ∫⁻ y in SPos, α x y ∂ν ∂ν ≤ ∫⁻ x in SNeg, κ x SPos ∂ν :=
        setLIntegral_mono' hSNeg_meas fun x _ ↦ hκ_neg x
      have hcomb : (∫⁻ x in SNeg, ∫⁻ y in SPos, (1 - α y x) ∂ν ∂ν) +
          (∫⁻ x in SNeg, ∫⁻ y in SPos, α x y ∂ν ∂ν) =
          ∫⁻ x in SNeg, ∫⁻ y in SPos, ((1 - α y x) + α x y) ∂ν ∂ν := by
        have hm1 : Measurable fun x ↦ ∫⁻ y in SPos, (1 - α y x) ∂ν :=
          ((hα_meas.comp measurable_swap).const_sub 1).lintegral_prod_right'
        rw [← lintegral_add_left hm1]
        refine setLIntegral_congr_fun hSNeg_meas fun x _ ↦ ?_
        have hfx : Measurable fun y ↦ 1 - α y x :=
          (hα_meas.comp measurable_prodMk_right).const_sub 1
        rw [← lintegral_add_left hfx]
      calc (1 / 4 : ℝ≥0∞) + ∫⁻ x in SNeg, ∫⁻ y in SPos, ((1 - α y x) + α x y) ∂ν ∂ν
          = ((1 / 4 : ℝ≥0∞) + ∫⁻ x in SNeg, ∫⁻ y in SPos, (1 - α y x) ∂ν ∂ν) +
              ∫⁻ x in SNeg, ∫⁻ y in SPos, α x y ∂ν ∂ν := by rw [← hcomb, add_assoc]
        _ ≤ (∫⁻ x in SPos, κ x SPos ∂ν) + ∫⁻ x in SNeg, κ x SPos ∂ν := add_le_add h2 h3
        _ ≤ ρ₁ SPos := h1
    have hα_one : ∀ x ∈ SNeg, ∀ y ∈ SPos, α x y = 1 := fun x hx y hy ↦ by
      have hx1 : 1 < coord1 x := hx.1
      have hx2 : coord1 x ≤ 3 / 2 := hx.2
      have hy1 : 3 / 2 < coord1 y := hy.1
      have hpx_eq : p x = ENNReal.ofReal (coord1 x) := by
        rw [hp_eq, max_eq_right hx1.le]
      have hpy_eq : p y = ENNReal.ofReal (coord1 y) := by
        rw [hp_eq, max_eq_right (by linarith)]
      have hpx_ne0 : p x ≠ 0 := by rw [hpx_eq]; exact (ENNReal.ofReal_pos.mpr (by linarith)).ne'
      have hratio : 1 ≤ p y / p x := by
        rw [ENNReal.le_div_iff_mul_le (Or.inl hpx_ne0) (Or.inl ENNReal.ofReal_ne_top), one_mul,
          hpx_eq, hpy_eq]
        exact ENNReal.ofReal_le_ofReal (by linarith)
      dsimp only [α]
      rw [targetRatioAcceptProb_of_ne_zero hpx_ne0, min_eq_left hratio]
    have hsurplus : (1 / 4 : ℝ≥0∞) + ENNReal.ofReal (1 / 56) ≤
        ∫⁻ x in SNeg, ∫⁻ y in SPos, ((1 - α y x) + α x y) ∂ν ∂ν := by
      have hpt_eq : ∫⁻ x in SNeg, ∫⁻ y in SPos, ((1 - α y x) + α x y) ∂ν ∂ν =
          ∫⁻ x in SNeg, ∫⁻ y in SPos, (1 + (1 - α y x)) ∂ν ∂ν := by
        refine setLIntegral_congr_fun hSNeg_meas fun x hx ↦
          setLIntegral_congr_fun hSPos_meas fun y hy ↦ ?_
        rw [hα_one x hx y hy, add_comm]
      rw [hpt_eq]
      have hinner : ∀ x ∈ SNeg, ∫⁻ y in SPos, (1 + (1 - α y x)) ∂ν =
          1 / 2 + ∫⁻ y in SPos, (1 - α y x) ∂ν := fun x _ ↦ by
        rw [lintegral_add_left measurable_const, setLIntegral_one, hν_SPos]
      rw [setLIntegral_congr_fun hSNeg_meas hinner, lintegral_add_left measurable_const,
        setLIntegral_const, hν_SNeg, hhalf_sq]
      refine add_le_add le_rfl ?_
      have hsubNeg : SNeg' ⊆ SNeg := fun x hx ↦ ⟨hx.1, hx.2.trans (by norm_num)⟩
      have hsubPos : SPos' ⊆ SPos := fun y hy ↦ ⟨lt_of_le_of_lt (by norm_num) hy.1, hy.2⟩
      have hgap : ∀ x ∈ SNeg', ∀ y ∈ SPos', ENNReal.ofReal (2 / 7) ≤ 1 - α y x := fun x hx y hy ↦ by
        have hpx_eq : p x = ENNReal.ofReal (coord1 x) := by
          rw [hp_eq, max_eq_right hx.1.le]
        have hpy_eq : p y = ENNReal.ofReal (coord1 y) := by
          rw [hp_eq, max_eq_right (by linarith [hy.1])]
        have hpy_ne0 : p y ≠ 0 := by
          rw [hpy_eq]; exact (ENNReal.ofReal_pos.mpr (by linarith [hy.1])).ne'
        have hle_57 : α y x ≤ ENNReal.ofReal (5 / 7) := by
          dsimp only [α]
          rw [targetRatioAcceptProb_of_ne_zero hpy_ne0]
          refine min_le_of_right_le ?_
          rw [ENNReal.div_le_iff_le_mul (Or.inl hpy_ne0) (Or.inl ENNReal.ofReal_ne_top),
            hpx_eq, hpy_eq, ← ENNReal.ofReal_mul (by norm_num)]
          exact ENNReal.ofReal_le_ofReal (by nlinarith [hx.2, hy.1])
        calc ENNReal.ofReal (2 / 7) = 1 - ENNReal.ofReal (5 / 7) := by
              rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by norm_num)]
              congr 1; norm_num
          _ ≤ 1 - α y x := tsub_le_tsub_left hle_57 1
      have hbox_le : ENNReal.ofReal (1 / 56) ≤
          ∫⁻ x in SNeg', ∫⁻ y in SPos', (1 - α y x) ∂ν ∂ν := by
        calc ENNReal.ofReal (1 / 56) = (ENNReal.ofReal (2 / 7) * (1 / 4)) * (1 / 4) := by
              rw [show (1 / 4 : ℝ≥0∞) = ENNReal.ofReal (1 / 4) by
                    norm_num [ENNReal.ofReal_div_of_pos],
                ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num)]
              congr 1; norm_num
          _ = ∫⁻ _ in SNeg', ∫⁻ _ in SPos', ENNReal.ofReal (2 / 7) ∂ν ∂ν := by
              rw [setLIntegral_const, setLIntegral_const, hν_SPos', hν_SNeg']
          _ ≤ ∫⁻ x in SNeg', ∫⁻ y in SPos', (1 - α y x) ∂ν ∂ν :=
              setLIntegral_mono' hSNeg'_meas fun x hx ↦
                setLIntegral_mono' hSPos'_meas fun y hy ↦ hgap x hx y hy
      calc ENNReal.ofReal (1 / 56)
          ≤ ∫⁻ x in SNeg', ∫⁻ y in SPos', (1 - α y x) ∂ν ∂ν := hbox_le
        _ ≤ ∫⁻ x in SNeg', ∫⁻ y in SPos, (1 - α y x) ∂ν ∂ν :=
            setLIntegral_mono' hSNeg'_meas fun x _ ↦ lintegral_mono_set hsubPos
        _ ≤ ∫⁻ x in SNeg, ∫⁻ y in SPos, (1 - α y x) ∂ν ∂ν := lintegral_mono_set hsubNeg
    have hlt_strict : (1 / 2 : ℝ≥0∞) < ρ₁ SPos := by
      have h14 : (1 / 4 : ℝ≥0∞) = ENNReal.ofReal (1 / 4) := by
        rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
      have h12 : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by
        rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
      have hadd : (1 / 4 : ℝ≥0∞) + 1 / 4 = 1 / 2 := by
        rw [h14, h12, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
        congr 1; norm_num
      have h12_ne_top : (1 / 2 : ℝ≥0∞) ≠ ⊤ := by norm_num
      have hpos : ENNReal.ofReal (1 / 56) ≠ 0 := (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
      calc (1 / 2 : ℝ≥0∞)
          < 1 / 2 + ENNReal.ofReal (1 / 56) := ENNReal.lt_add_right h12_ne_top hpos
        _ = (1 / 4 : ℝ≥0∞) + (1 / 4 + ENNReal.ofReal (1 / 56)) := by rw [← add_assoc, hadd]
        _ ≤ (1 / 4 : ℝ≥0∞) + ∫⁻ x in SNeg, ∫⁻ y in SPos, ((1 - α y x) + α x y) ∂ν ∂ν :=
            add_le_add le_rfl hsurplus
        _ ≤ ρ₁ SPos := hLHS_ge
    have hSPos_eq : ρ₁ SPos = ((ρ₁.map Prod.fst) ⊗ₘ iidFiberKernel M₂.fiberKernel 1) SPos :=
      congrArg (fun m ↦ m SPos) heq
    rw [hRHS] at hSPos_eq
    exact hlt_strict.ne' hSPos_eq

end Papers.arxiv_2607_13243
