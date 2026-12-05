module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Milanian, Alex Dytso, Martina
   Cardone, "$\alpha$-Mutual Information for the Gaussian Noise Channel", arXiv:2604.10922 (v3),
   https://arxiv.org/abs/2604.10922. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_10922.ChannelRepresentations

import PaperLib.InformationTheory.Renyi.DataProcessing
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.InformationTheory.KullbackLeibler.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.InformationTheory.KullbackLeibler.ChainRule
import TauCeti.Probability.Distributions.Gaussian.Basic

/-!
# Discrete High-SNR Behavior (`arXiv:2604.10922v3`)

Discrete $\alpha$-mutual information upper bounds via data processing and general high-SNR
convergence $I_\alpha(\mathsf{X}; \mathrm{snr}) \to H_{1/\alpha}(\mathsf{X})$ for arbitrary purely
atomic input probability measures (`P.diffusePart = 0`) and all
$\alpha \in (0, 1) \cup (1, \infty)$ (Proposition 6, Appendix
`\label{app:ProofPropm-point}`) for Milanian, Dytso, and Cardone, *"$\alpha$-Mutual Information for
the Gaussian Noise Channel"* (`arXiv:2604.10922v3`), proved under standard Lean axioms. The Shannon
($\alpha = 1$) I-MMSE identity, discrete $\alpha = 1$ high-SNR limit, and entropic identities
(Propositions 7 and 8) live in `Papers.arxiv_2604_10922.EntropicIdentities`.

## Main results

- `awgnAlphaMI_le_renyiEntropyRV_of_diffusePart_eq_zero`: universal discrete upper bound
  $I_\alpha(\mathsf{X}; \mathrm{snr}) \le H_{1/\alpha}(\mathsf{X})$ for all $\alpha > 0$.
- `tendsto_awgnAlphaMI_atTop_of_diffusePart_eq_zero`,
  `tendsto_awgnAlphaMI_toReal_atTop_of_diffusePart_eq_zero`: high-SNR convergence for supercritical
  orders $\alpha > 1$ without finite-entropy or spacing assumptions.
- `tendsto_awgnAlphaMI_atTop_of_diffusePart_eq_zero_of_lt_one`,
  `tendsto_awgnAlphaMI_toReal_atTop_of_diffusePart_eq_zero_of_lt_one`: general subcritical
  high-SNR convergence for $0 < \alpha < 1$ via finite quantizer-decoder data processing.
- `tendsto_awgnAlphaMI_atTop_of_diffusePart_eq_zero_of_ne_one`: unified Proposition 6 for all
  $\alpha \in (0, 1) \cup (1, \infty)$ and arbitrary discrete laws.

## Source correspondence

- Proposition 6 (`\label{prop:m-point}`, `ArXiv_Revision_v2.tex:1012-1026`) and
  Appendix `\label{app:ProofPropm-point}` (`ArXiv_Revision_v2.tex:2735-3098`).
-/

public section

namespace Papers.arxiv_2604_10922

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

noncomputable section

/-! ### Section 1: Discrete Upper Bound and General Supercritical Limit ($\alpha > 1$) -/

private lemma tendsto_ennreal_sum {ι α : Type*} (s : Finset ι) {f : ι → α → ℝ≥0∞}
    {l : Filter α} {b : ι → ℝ≥0∞} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (b i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, b i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma tendsto_real_sum {ι α : Type*} (s : Finset ι) {f : ι → α → ℝ}
    {l : Filter α} {b : ι → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (b i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, b i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma awgnAlphaMI_le_renyiDiv_id (P Q : Measure ℝ) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (α snr : ℝ) :
    awgnAlphaMI α P snr ≤ renyiDiv (ENNReal.ofReal α) (P ⊗ₘ Kernel.id) (P.prod Q) := by
  let Φ : Kernel (ℝ × ℝ) (ℝ × ℝ) := Kernel.id ∥ₖ awgnKernel snr
  have hleft : Φ ∘ₘ (P ⊗ₘ Kernel.id) = P ⊗ₘ awgnKernel snr := by
    ext E hE; rw [Measure.bind_apply hE Φ.aemeasurable,
      Measure.lintegral_compProd (Φ.measurable_coe hE), Measure.compProd_apply hE]
    exact lintegral_congr fun _ ↦ by
      simp [Φ, Kernel.id_apply, Kernel.parallelComp_apply' (hs := hE)]
  have hright : Φ ∘ₘ (P.prod Q) = P.prod (awgnKernel snr ∘ₘ Q) := by
    symm; refine Measure.prod_eq fun A B hA hB ↦ ?_
    rw [Measure.bind_apply (hA.prod hB) Φ.aemeasurable,
      lintegral_prod _ (Φ.measurable_coe (hA.prod hB)).aemeasurable]
    simp_rw [fun x y ↦ show Φ (x, y) (A ×ˢ B) = A.indicator 1 x * awgnKernel snr y B by
        simp [Φ, Kernel.parallelComp_apply_prod, Kernel.id_apply, Measure.dirac_apply' _ hA],
      lintegral_const_mul _ ((awgnKernel snr).measurable_coe hB),
      ← Measure.bind_apply hB (awgnKernel snr).aemeasurable,
      lintegral_mul_const _ ((measurable_one : Measurable (1 : ℝ → ℝ≥0∞)).indicator hA),
      lintegral_indicator_one hA]
  rw [awgnAlphaMI_def]
  exact (sibsonMutualInfo_le_of_isProbabilityMeasure _ P (awgnKernel snr)
    (awgnKernel snr ∘ₘ Q)).trans (hleft ▸ hright ▸ renyiDiv_comp_right_le _ Φ)

private lemma klDiv_dirac_of_singleton_ne_zero (P : Measure ℝ) [IsProbabilityMeasure P] {x : ℝ}
    (hx : P {x} ≠ 0) : klDiv (Measure.dirac x) P = ENNReal.ofReal (-Real.log (P {x}).toReal) := by
  have hp_pos : 0 < (P {x}).toReal := ENNReal.toReal_pos hx (measure_ne_top P {x})
  let g : ℝ → ℝ≥0∞ := ({x} : Set ℝ).indicator fun _ ↦ (P {x})⁻¹
  have hmg : Measurable g := measurable_const.indicator (measurableSet_singleton x)
  have hdir : Measure.dirac x = P.withDensity g := by
    ext E hE; rw [Measure.dirac_apply' x hE, withDensity_apply g hE]; by_cases hxE : x ∈ E
    · have hind : ∫⁻ y in E, g y ∂P = ∫⁻ _ in ({x} : Set ℝ), (P {x})⁻¹ ∂P := by
        rw [← lintegral_indicator hE, ← lintegral_indicator (measurableSet_singleton x)]
        exact lintegral_congr fun y ↦ by by_cases hy : y = x <;> simp [g, hy, hxE]
      rw [Set.indicator_of_mem hxE, Pi.one_apply, hind, setLIntegral_const, mul_comm]
      exact (ENNReal.mul_inv_cancel hx (measure_ne_top P _)).symm
    · rw [Set.indicator_of_notMem hxE]; symm; rw [setLIntegral_eq_zero_iff hE hmg]
      exact ae_of_all _ fun y hy ↦ by simp [g, show y ≠ x from fun h ↦ hxE (h ▸ hy)]
  rw [klDiv_eq_lintegral_klFun_of_ac (hdir ▸ withDensity_absolutelyContinuous P g),
    lintegral_congr_ae ((hdir ▸ Measure.rnDeriv_withDensity P hmg).mono fun _ hy ↦
      congrArg (fun z : ℝ≥0∞ ↦ ENNReal.ofReal (klFun z.toReal)) hy),
    ← lintegral_add_compl _ (measurableSet_singleton x), Measure.restrict_singleton,
    lintegral_smul_measure, lintegral_dirac, smul_eq_mul,
    setLIntegral_congr_fun (measurableSet_singleton x).compl (g := fun _ ↦ 1) (fun y hy ↦ by
      have hne : y ≠ x := hy; simp [g, hne, klFun_zero]),
    setLIntegral_const, one_mul, measure_compl (measurableSet_singleton x) (measure_ne_top P _),
    measure_univ, ← ENNReal.ofReal_one, ← ENNReal.ofReal_toReal (measure_ne_top P {x}),
    ← ENNReal.ofReal_sub 1 ENNReal.toReal_nonneg, ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
  simp only [g, Set.indicator_of_mem (Set.mem_singleton x), ENNReal.toReal_inv,
    ← ENNReal.ofReal_mul ENNReal.toReal_nonneg, klFun_apply, Real.log_inv]
  have heq : (P {x}).toReal * ((P {x}).toReal⁻¹ * (-Real.log (P {x}).toReal) + 1 -
      (P {x}).toReal⁻¹) = -Real.log (P {x}).toReal + (P {x}).toReal - 1 := by
    field_simp [hp_pos.ne']
  rw [← ENNReal.ofReal_add (heq ▸ by linarith [Real.log_le_sub_one_of_pos hp_pos])
    (sub_nonneg.mpr ((ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one).trans_eq
      ENNReal.toReal_one))]
  congr 1; linarith

private lemma lintegral_eq_tsum_positiveSingletons {P : Measure ℝ} [IsProbabilityMeasure P]
    (hdiff : P.diffusePart = 0) (f : ℝ → ℝ≥0∞) :
    ∫⁻ x, f x ∂P = ∑' x : P.positiveSingletons, P {x.1} * f x.1 := by
  have hP := P.atomicPart_add_diffusePart
  rw [hdiff, add_zero, Measure.atomicPart_eq_sum_dirac] at hP
  conv_lhs => rw [← hP, lintegral_sum_measure]
  exact tsum_congr fun x ↦ by rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul]

private lemma tsum_positiveSingletons_eq (P : Measure ℝ) {f : ℝ → ℝ≥0∞}
    (hf0 : ∀ y : ℝ, P {y} = 0 → f y = 0) : ∑' y : ℝ, f y = ∑' x : P.positiveSingletons, f x.1 :=
  (Subtype.val_injective.tsum_eq fun y hy ↦ by
    rw [Function.mem_support] at hy; by_contra hmem; rw [Subtype.range_coe] at hmem
    exact hy (hf0 y (not_not.mp fun hne ↦
      hmem ((Measure.mem_positiveSingletons_iff P y).mpr hne)))).symm

/-- Universal discrete upper bound: for any purely atomic probability measure `P` on `ℝ`, any
$\alpha > 0$, and any $\mathrm{snr} \in \mathbb{R}$, $I_\alpha(\mathsf{X}; \mathrm{snr}) \le
H_{1/\alpha}(\mathsf{X})$. -/
theorem awgnAlphaMI_le_renyiEntropyRV_of_diffusePart_eq_zero (P : Measure ℝ)
    [IsProbabilityMeasure P] (hdiff : P.diffusePart = 0) {α : ℝ} (hα : 0 < α) (snr : ℝ) :
    awgnAlphaMI α P snr ≤ renyiEntropyRV (ENNReal.ofReal (1 / α)) id P := by
  classical
  have hsum : HasSum (fun x : ℝ ↦ P {x}) 1 := (diffusePart_eq_zero_iff_hasSum_singleton P).mp hdiff
  let q : PMF ℝ := ⟨fun x ↦ P {x}, hsum⟩
  have hH_eq : ∀ {r : ℝ≥0∞}, renyiEntropyRV r id P = pmfRenyiEntropy r q := fun {r} ↦
    (renyiEntropyRV_of_hasSum r hsum).trans (congrArg (pmfRenyiEntropy r) (PMF.ext fun _ ↦ rfl))
  have _ : Countable P.positiveSingletons := (Measure.countable_positiveSingletons P).to_subtype
  by_cases hα1 : α = 1
  · subst hα1; rw [one_div_one, ENNReal.ofReal_one, hH_eq, pmfRenyiEntropy_one]
    refine (awgnAlphaMI_le_renyiDiv_id P P 1 snr).trans_eq ?_
    rw [ENNReal.ofReal_one, renyiDiv_one, ← Measure.compProd_const, TauCeti.klDiv_compProd_right]
    change ∫⁻ x, klDiv (Measure.dirac x) P ∂P = _
    rw [lintegral_eq_tsum_positiveSingletons hdiff, pmfShannonEntropy_def]
    refine (tsum_congr fun x ↦ ?_).trans (tsum_positiveSingletons_eq P (f := fun y ↦
      ENNReal.ofReal (Real.negMulLog (P {y}).toReal)) fun y hy ↦ by simp [hy]).symm
    rw [klDiv_dirac_of_singleton_ne_zero P ((Measure.mem_positiveSingletons_iff P x.1).mp x.2)]
    nth_rw 1 [← ENNReal.ofReal_toReal (measure_ne_top P {x.1})]
    rw [← ENNReal.ofReal_mul ENNReal.toReal_nonneg]; simp only [Real.negMulLog]; congr 1; ring
  · by_cases htop : renyiEntropyRV (ENNReal.ofReal (1 / α)) id P = ∞
    · rw [htop]; exact le_top
    have hp0 : 0 < 1 / α := one_div_pos.mpr hα
    have hne1 : ENNReal.ofReal (1 / α) ≠ 1 := fun h ↦ hα1 ((div_eq_one_iff_eq hα.ne').mp (by
      have h1 := congrArg ENNReal.toReal h
      rwa [ENNReal.toReal_ofReal hp0.le, ENNReal.toReal_one] at h1)).symm
    let S := P.positiveSingletons; let Z : ℝ≥0∞ := ∑' x : ℝ, P {x} ^ (1 / α)
    have hZ_sub : Z = ∑' x : S, P {x.1} ^ (1 / α) :=
      tsum_positiveSingletons_eq P fun y hy ↦ by rw [hy, ENNReal.zero_rpow_of_pos hp0]
    have hZ_pos : 0 < Z := by
      obtain ⟨x0, hx0⟩ := q.support_nonempty
      exact (ENNReal.rpow_pos ((q.apply_pos_iff x0).mpr hx0) (q.apply_ne_top x0)).trans_le
        (le_tsum (fun x : ℝ ↦ P {x} ^ (1 / α)) x0)
    have hZ_ne_top : Z ≠ ∞ := by
      rcases lt_or_gt_of_ne hα1 with hlt | _
      · exact ((hsum.tsum_eq ▸ tsum_le_tsum fun x ↦ by
          simpa using ENNReal.rpow_le_rpow_of_exponent_ge (prob_le_one (μ := P))
            (one_le_one_div hα hlt.le) : Z ≤ 1).trans_lt ENNReal.one_lt_top).ne
      · have hexp := exp_one_sub_mul_pmfRenyiEntropy (ENNReal.ofReal_pos.mpr hp0).ne' hne1
          ENNReal.ofReal_ne_top q
        rw [ENNReal.toReal_ofReal hp0.le, ← hH_eq] at hexp; intro hZtop
        change _ = Z at hexp; rw [hZtop, ← EReal.coe_ennreal_toReal htop, ← EReal.coe_mul,
          EReal.exp_coe] at hexp; exact ENNReal.ofReal_ne_top hexp
    let Q : Measure ℝ := Measure.sum fun x : S ↦ (P {x.1} ^ (1 / α) * Z⁻¹) • Measure.dirac x.1
    have _ : IsProbabilityMeasure Q := ⟨by
      rw [Measure.sum_apply _ MeasurableSet.univ]; simp_rw [smul_apply, smul_eq_mul, measure_univ,
        mul_one, ENNReal.tsum_mul_right, ← hZ_sub]
      exact ENNReal.mul_inv_cancel hZ_pos.ne' hZ_ne_top⟩
    have hQ_sing : ∀ x : S, Q {x.1} = P {x.1} ^ (1 / α) * Z⁻¹ := fun x ↦ by
      rw [Measure.sum_apply _ (measurableSet_singleton x.1)]
      exact (tsum_eq_single x fun y hy ↦ by simp [Subtype.coe_injective.ne hy]).trans (by simp)
    have hQ_ne0 : ∀ x : S, Q {x.1} ≠ 0 := fun x ↦ hQ_sing x ▸ mul_ne_zero
      (ENNReal.rpow_pos (pos_iff_ne_zero.mpr ((Measure.mem_positiveSingletons_iff P x.1).mp x.2))
        (measure_ne_top P {x.1})).ne' (ENNReal.inv_ne_zero.mpr hZ_ne_top)
    have hQ_ne_top : ∀ x : S, Q {x.1} ≠ ∞ := fun x ↦ hQ_sing x ▸ ENNReal.mul_ne_top
      (ENNReal.rpow_ne_top_of_nonneg hp0.le (measure_ne_top P _))
      (ENNReal.inv_ne_top.mpr hZ_pos.ne')
    let w : ℝ × ℝ → ℝ≥0∞ := fun p ↦
      ∑' x : S, ({(x.1, x.1)} : Set (ℝ × ℝ)).indicator (fun _ ↦ (Q {x.1})⁻¹) p
    have hmw : Measurable w :=
      Measurable.tsum fun _ ↦ measurable_const.indicator (measurableSet_singleton _)
    have hw_apply : ∀ x y : S, w (x.1, y.1) = if x = y then (Q {x.1})⁻¹ else 0 := fun x y ↦ by
      by_cases hxy : x = y
      · subst hxy; rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
        refine (tsum_eq_single x fun z hz ↦ Set.indicator_of_notMem (fun hm ↦
          hz (Subtype.ext (Prod.mk.inj hm).1.symm)) _).trans (by simp)
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hxy]
        exact tsum_eq_zero_iff.mpr fun z ↦ Set.indicator_of_notMem (fun hm ↦ hxy (Subtype.ext
          ((Prod.mk.inj hm).1.trans (Prod.mk.inj hm).2.symm))) _
    have hwd_eq : P ⊗ₘ Kernel.id = (P.prod Q).withDensity w := by
      ext E hE; rw [Measure.compProd_apply hE, withDensity_apply w hE, ← lintegral_indicator hE,
        lintegral_prod _ (hmw.indicator hE).aemeasurable,
        lintegral_eq_tsum_positiveSingletons hdiff, lintegral_eq_tsum_positiveSingletons hdiff]
      refine tsum_congr fun x ↦ congrArg (P {x.1} * ·) ?_
      rw [Kernel.id_apply, Measure.dirac_apply' x.1 (measurable_prodMk_left hE)]
      dsimp [Q]; rw [lintegral_sum_measure, tsum_eq_single x (fun y hy ↦ by
        rw [lintegral_smul_measure, lintegral_dirac]
        by_cases hm : (x.1, y.1) ∈ E <;> simp [hm, hw_apply x y, hy.symm]),
        lintegral_smul_measure, lintegral_dirac, smul_eq_mul, ← hQ_sing x]
      by_cases hm : (x.1, x.1) ∈ E <;>
        simp [hm, hw_apply, ENNReal.mul_inv_cancel (hQ_ne0 x) (hQ_ne_top x)]
    have hhell : hellingerIntegral α (P ⊗ₘ Kernel.id) (P.prod Q) = Z ^ α := by
      rw [hwd_eq, hellingerIntegral_withDensity hmw.aemeasurable hα, lintegral_prod _
        (hmw.pow_const α).aemeasurable, lintegral_eq_tsum_positiveSingletons hdiff]
      have hterm : ∀ x : S, P {x.1} * ∫⁻ y, w (x.1, y) ^ α ∂Q =
          P {x.1} ^ (1 / α) * Z ^ (α - 1) := fun x ↦ by
        have hinner : ∫⁻ y, w (x.1, y) ^ α ∂Q = Q {x.1} ^ (1 - α) := by
          dsimp [Q]; rw [lintegral_sum_measure, tsum_eq_single x (fun y hy ↦ by
            rw [lintegral_smul_measure, lintegral_dirac, hw_apply,
              ite_eq_right_iff.mpr fun h ↦ absurd h hy.symm, ENNReal.zero_rpow_of_pos hα,
              smul_zero]),
            lintegral_smul_measure, lintegral_dirac, smul_eq_mul, ← hQ_sing x, hw_apply,
            ite_eq_left_iff.mpr fun h ↦ absurd rfl h, ENNReal.inv_rpow, ← ENNReal.rpow_neg]
          nth_rw 1 [← ENNReal.rpow_one (Q {x.1})]
          rw [← ENNReal.rpow_add 1 (-α) (hQ_ne0 x) (hQ_ne_top x), sub_eq_add_neg]
        rw [hinner, hQ_sing x, ENNReal.mul_rpow_of_ne_top
            (ENNReal.rpow_ne_top_of_nonneg hp0.le (measure_ne_top P _))
            (ENNReal.inv_ne_top.mpr hZ_pos.ne'), ← ENNReal.rpow_mul, ENNReal.inv_rpow,
          ← ENNReal.rpow_neg, neg_sub, ← mul_assoc]
        nth_rw 1 [← ENNReal.rpow_one (P {x.1})]
        rw [← ENNReal.rpow_add 1 (1 / α * (1 - α))
            ((Measure.mem_positiveSingletons_iff P x.1).mp x.2) (measure_ne_top P {x.1}),
          show 1 + 1 / α * (1 - α) = 1 / α by field_simp [hα.ne']; ring]
      rw [tsum_congr hterm, ENNReal.tsum_mul_right, ← hZ_sub]; nth_rw 1 [← ENNReal.rpow_one Z]
      rw [← ENNReal.rpow_add 1 (α - 1) hZ_pos.ne' hZ_ne_top, add_sub_cancel]
    refine (awgnAlphaMI_le_renyiDiv_id P Q α snr).trans_eq ?_
    rw [renyiDiv_ofReal hα hα1, hhell, hH_eq,
      pmfRenyiEntropy_of_ne (ENNReal.ofReal_pos.mpr hp0).ne' hne1 ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hp0.le, show (∑' x : ℝ, q x ^ (1 / α)) = Z from rfl, ENNReal.log_rpow,
      ← mul_assoc, ← EReal.coe_mul,
      show ((α - 1)⁻¹ * α : ℝ) = (1 - 1 / α)⁻¹ by field_simp [hα.ne', sub_ne_zero.mpr hα1]]

private lemma continuous_stdGaussian : Continuous (gaussianPDFReal 0 1) := by
  have heq : (gaussianPDFReal 0 1 : ℝ → ℝ) = fun t : ℝ ↦
      (Real.sqrt (2 * Real.pi * 1))⁻¹ * Real.exp (-(t - 0) ^ 2 / (2 * 1)) := funext fun t ↦ by
    rw [show (1 : ℝ≥0) = (1 : ℝ).toNNReal by simp, gaussianPDFReal_toNNReal_of_pos one_pos]
  rw [heq]; fun_prop

private lemma setIntegral_gaussianPDFReal_scaled_tendsto {a ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun snr : ℝ ↦ ∫ y in Set.Ioo (a - ε) (a + ε),
      Real.sqrt snr * gaussianPDFReal 0 1 (Real.sqrt snr * (y - a))) atTop (𝓝 1) := by
  have hpos := (tendsto_const_nhds (x := ε)).pos_mul_atTop hε tendsto_sqrt_atTop
  have hlim := MeasureTheory.intervalIntegral_tendsto_integral (integrable_gaussianPDFReal 0 1)
    (tendsto_neg_atTop_atBot.comp hpos) hpos
  rw [integral_gaussianPDFReal_eq_one 0 one_ne_zero] at hlim
  refine hlim.congr' ((eventually_gt_atTop 0).mono fun snr hsnr ↦ ?_)
  have hsq : 0 < Real.sqrt snr := Real.sqrt_pos.mpr hsnr; dsimp only [Function.comp_def]
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith : a - ε ≤ a + ε),
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_sub_right (fun z ↦ gaussianPDFReal 0 1 (Real.sqrt snr * z)) a,
    show a - ε - a = -ε by ring, show a + ε - a = ε by ring,
    intervalIntegral.integral_comp_mul_left (gaussianPDFReal 0 1) hsq.ne',
    smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hsq.ne', one_mul]; congr 1 <;> ring

private lemma pairwiseDisjoint_Ioo_minGap {P : Measure ℝ} (F : Finset P.positiveSingletons) :
    ∃ ε > 0, (F : Set P.positiveSingletons).PairwiseDisjoint
      fun a ↦ Set.Ioo (a.1 - ε) (a.1 + ε) := by
  classical
  let Fr := F.image Subtype.val
  let ε : ℝ := if hne : Fr.offDiag.Nonempty then
    (1 / 3 : ℝ) * Fr.offDiag.inf' hne fun p ↦ |p.1 - p.2| else 1
  have hε_pos : 0 < ε := by
    dsimp [ε]; split_ifs with hne
    · have := (Finset.lt_inf'_iff hne).mpr fun p hp ↦
        abs_pos.mpr (sub_ne_zero.mpr (Finset.mem_offDiag.mp hp).2.2); positivity
    · exact one_pos
  refine ⟨ε, hε_pos, fun a ha b hb hab ↦ ?_⟩; rw [Function.onFun, Set.disjoint_left]
  intro y hy1 hy2; have hm : (a.1, b.1) ∈ Fr.offDiag := Finset.mem_offDiag.mpr
    ⟨Finset.mem_image_of_mem _ ha, Finset.mem_image_of_mem _ hb, Subtype.coe_injective.ne hab⟩
  have hne : Fr.offDiag.Nonempty := ⟨_, hm⟩
  have hε_eq : ε = (1 / 3 : ℝ) * Fr.offDiag.inf' hne fun p ↦ |p.1 - p.2| := by
    dsimp [ε]; split_ifs; rfl
  have hle_d : 3 * ε ≤ |a.1 - b.1| := by
    linarith [Finset.inf'_le (fun p : ℝ × ℝ ↦ |p.1 - p.2|) hm]
  have h1 : |a.1 - y| < ε := abs_sub_lt_iff.mpr ⟨by linarith [hy1.1], by linarith [hy1.2]⟩
  have h2 : |y - b.1| < ε := abs_sub_lt_iff.mpr ⟨by linarith [hy2.2], by linarith [hy2.1]⟩
  linarith [abs_sub_le a.1 y b.1]

/-- General high-SNR convergence for supercritical orders ($\alpha > 1$): for **any** purely
atomic probability measure `P` on `ℝ` (`P.diffusePart = 0`, without ordering or finite-entropy
assumptions), $I_\alpha(\mathsf{X}; \mathrm{snr}) \to H_{1/\alpha}(\mathsf{X})$ as
$\mathrm{snr} \to \infty$ in `ℝ≥0∞`. -/
theorem tendsto_awgnAlphaMI_atTop_of_diffusePart_eq_zero (P : Measure ℝ) [IsProbabilityMeasure P]
    (hdiff : P.diffusePart = 0) {α : ℝ} (hα : 1 < α) :
    Tendsto (awgnAlphaMI α P) atTop (𝓝 (renyiEntropyRV (ENNReal.ofReal (1 / α)) id P)) := by
  classical
  have hα0 : 0 < α := zero_lt_one.trans hα; have hp0 : 0 < 1 / α := one_div_pos.mpr hα0
  have hsum : HasSum (fun x : ℝ ↦ P {x}) 1 := (diffusePart_eq_zero_iff_hasSum_singleton P).mp hdiff
  let q : PMF ℝ := ⟨fun x ↦ P {x}, hsum⟩; let H := renyiEntropyRV (ENNReal.ofReal (1 / α)) id P
  have hH_eq : H = pmfRenyiEntropy (ENNReal.ofReal (1 / α)) q :=
    (renyiEntropyRV_of_hasSum (ENNReal.ofReal (1 / α)) hsum).trans
      (congrArg (pmfRenyiEntropy (ENNReal.ofReal (1 / α))) (PMF.ext fun _ ↦ rfl))
  have hne1 : ENNReal.ofReal (1 / α) ≠ 1 := fun h ↦ ((div_lt_one hα0).mpr hα).ne (by
    have h1 := congrArg ENNReal.toReal h
    rwa [ENNReal.toReal_ofReal hp0.le, ENNReal.toReal_one] at h1)
  have hexp_H : EReal.exp ((((α - 1) / α : ℝ) : EReal) * (H : EReal)) =
      ∑' x : P.positiveSingletons, P {x.1} ^ (1 / α) := by
    have h := exp_one_sub_mul_pmfRenyiEntropy (ENNReal.ofReal_pos.mpr hp0).ne' hne1
      ENNReal.ofReal_ne_top q
    rwa [ENNReal.toReal_ofReal hp0.le, show 1 - 1 / α = (α - 1) / α by field_simp [hα0.ne'],
      ← hH_eq, show (∑' x : ℝ, q x ^ (1 / α)) = ∑' x : P.positiveSingletons, P {x.1} ^ (1 / α) from
        tsum_positiveSingletons_eq P fun y hy ↦ by
          change P {y} ^ (1 / α) = 0; rw [hy, ENNReal.zero_rpow_of_pos hp0]] at h
  have h_upper : Filter.limsup (awgnAlphaMI α P) atTop ≤ H :=
    (limsup_le_limsup (Eventually.of_forall
      (awgnAlphaMI_le_renyiEntropyRV_of_diffusePart_eq_zero P hdiff hα0))).trans_eq
      (limsup_const H)
  have h_lower : H ≤ Filter.liminf (awgnAlphaMI α P) atTop := by
    refine le_of_forall_lt fun c hc ↦ ?_; obtain ⟨b, hcb, hb⟩ := exists_between hc
    have hc_pos : (0 : ℝ) < (α - 1) / α := div_pos (sub_pos.mpr hα) hα0
    have hmul_lt : ∀ {u v : ℝ≥0∞}, u < v → (((α - 1) / α : ℝ) : EReal) * (u : EReal) <
        (((α - 1) / α : ℝ) : EReal) * (v : EReal) := fun {u v} huv ↦ by
      by_cases hvtop : v = ∞
      · rw [hvtop, EReal.coe_ennreal_top, EReal.coe_mul_top_of_pos hc_pos,
          ← EReal.coe_ennreal_toReal huv.ne_top, ← EReal.coe_mul]; exact EReal.coe_lt_top _
      · rw [← EReal.coe_ennreal_toReal huv.ne_top, ← EReal.coe_ennreal_toReal hvtop,
          ← EReal.coe_mul, ← EReal.coe_mul, EReal.coe_lt_coe_iff]
        exact mul_lt_mul_of_pos_left ((ENNReal.toReal_lt_toReal huv.ne_top hvtop).mpr huv) hc_pos
    have hlt_exp : EReal.exp ((((α - 1) / α : ℝ) : EReal) * (b : EReal)) <
        ∑' x : P.positiveSingletons, P {x.1} ^ (1 / α) := by
      rw [← hexp_H, EReal.exp_lt_exp_iff]; exact hmul_lt hb
    rw [tsum_eq_iSup_sum] at hlt_exp; obtain ⟨F, hF_lt⟩ := lt_iSup_iff.mp hlt_exp
    obtain ⟨ε, hε_pos, hdisj⟩ := pairwiseDisjoint_Ioo_minGap F
    let g : ℝ → ℝ → ℝ → ℝ := fun snr x y ↦
      Real.sqrt snr * gaussianPDFReal 0 1 (Real.sqrt snr * (y - x))
    have h_each : ∀ a ∈ F, ∀ᶠ snr : ℝ in atTop,
        P {a.1} ^ (1 / α) * ENNReal.ofReal (∫ y in Set.Ioo (a.1 - ε) (a.1 + ε), g snr a.1 y) ≤
          ∫⁻ y in Set.Ioo (a.1 - ε) (a.1 + ε),
            (∫⁻ x, ENNReal.ofReal (g snr x y ^ α) ∂P) ^ (1 / α) ∂volume :=
      fun a _ ↦ (eventually_gt_atTop 0).mono fun snr hsnr ↦ by
        have hsq : 0 < Real.sqrt snr := Real.sqrt_pos.mpr hsnr
        have hint_a : Integrable (g snr a.1) volume :=
          (((integrable_gaussianPDFReal 0 1).comp_mul_left' hsq.ne').comp_sub_right
            a.1).const_mul _
        have hnn_a : ∀ y, 0 ≤ g snr a.1 y := fun y ↦
          mul_nonneg hsq.le (gaussianPDFReal_nonneg 0 1 _)
        have hma : Measurable fun y : ℝ ↦ ENNReal.ofReal (g snr a.1 y) :=
          ENNReal.measurable_ofReal.comp (continuous_const.mul (continuous_stdGaussian.comp
            (continuous_const.mul (continuous_id.sub continuous_const)))).measurable
        have hmG : Measurable fun y : ℝ ↦ (∫⁻ x, ENNReal.ofReal (g snr x y ^ α) ∂P) ^ (1 / α) :=
          ((ENNReal.measurable_ofReal.comp ((continuous_const.mul (continuous_stdGaussian.comp
            (continuous_const.mul (continuous_snd.sub continuous_fst)))).measurable.pow_const
            α)).lintegral_prod_left' (μ := P)).pow_const (1 / α)
        rw [ofReal_integral_eq_lintegral_ofReal hint_a.integrableOn (ae_of_all _ hnn_a),
          ← lintegral_const_mul _ hma]
        refine setLIntegral_mono_ae hmG.aemeasurable (ae_of_all _ fun y _ ↦ ?_)
        have hpt_x : P {a.1} * ENNReal.ofReal (g snr a.1 y ^ α) ≤
            ∫⁻ x, ENNReal.ofReal (g snr x y ^ α) ∂P := by
          rw [show P {a.1} * ENNReal.ofReal (g snr a.1 y ^ α) =
              ∫⁻ x in ({a.1} : Set ℝ), ENNReal.ofReal (g snr x y ^ α) ∂P by
            rw [Measure.restrict_singleton, lintegral_smul_measure, lintegral_dirac,
              smul_eq_mul, mul_comm]]
          exact setLIntegral_le_lintegral _ _
        calc P {a.1} ^ (1 / α) * ENNReal.ofReal (g snr a.1 y)
            = (P {a.1} * ENNReal.ofReal (g snr a.1 y ^ α)) ^ (1 / α) := by
              rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le,
                ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (hnn_a y) α) hp0.le,
                ← Real.rpow_mul (hnn_a y), mul_one_div_cancel hα0.ne', Real.rpow_one]
          _ ≤ _ := ENNReal.rpow_le_rpow hpt_x hp0.le
    have h_sum_lim : Tendsto (fun snr : ℝ ↦ ∑ a ∈ F,
          P {a.1} ^ (1 / α) * ENNReal.ofReal (∫ y in Set.Ioo (a.1 - ε) (a.1 + ε), g snr a.1 y))
        atTop (𝓝 (∑ a ∈ F, P {a.1} ^ (1 / α))) :=
      tendsto_ennreal_sum F fun a _ ↦ by
        simpa only [ENNReal.ofReal_one, mul_one] using ENNReal.Tendsto.const_mul
          (ENNReal.tendsto_ofReal (setIntegral_gaussianPDFReal_scaled_tendsto (a := a.1) hε_pos))
          (Or.inr (ENNReal.rpow_ne_top_of_nonneg hp0.le (measure_ne_top P {a.1})))
    have hev_Z : ∀ᶠ snr : ℝ in atTop,
        EReal.exp ((((α - 1) / α : ℝ) : EReal) * (b : EReal)) <
          EReal.exp ((((α - 1) / α : ℝ) : EReal) * (awgnAlphaMI α P snr : EReal)) := by
      filter_upwards [(tendsto_order.mp h_sum_lim).1 _ hF_lt,
        (F.eventually_all.mpr h_each).and (eventually_gt_atTop 0)] with snr h1 ⟨hF_all, hsnr⟩
      refine h1.trans_le ?_; rw [ereal_exp_div_mul_awgnAlphaMI P hα0 hα.ne' hsnr]
      exact (Finset.sum_le_sum fun a ha ↦ hF_all a ha).trans <|
        (lintegral_biUnion_finset hdisj (fun _ _ ↦ measurableSet_Ioo) _).symm.trans_le
          (setLIntegral_le_lintegral _ _)
    refine hcb.trans_le (le_liminf_of_le (by isBoundedDefault) (hev_Z.mono fun snr hexp ↦ ?_))
    rw [EReal.exp_lt_exp_iff] at hexp; by_contra hge; rw [not_le] at hge
    exact (hmul_lt hge).not_gt hexp
  exact tendsto_of_liminf_eq_limsup
    (le_antisymm ((liminf_le_limsup (f := atTop)).trans h_upper) h_lower)
    (le_antisymm h_upper (h_lower.trans (liminf_le_limsup (f := atTop))))

/-- Real-valued high-SNR convergence for supercritical orders ($\alpha > 1$) when
$H_{1/\alpha}(\mathsf{X}) < \infty$. -/
theorem tendsto_awgnAlphaMI_toReal_atTop_of_diffusePart_eq_zero (P : Measure ℝ)
    [IsProbabilityMeasure P] (hdiff : P.diffusePart = 0) {α : ℝ} (hα : 1 < α)
    (hfin : renyiEntropyRV (ENNReal.ofReal (1 / α)) id P < ∞) :
    Tendsto (fun snr ↦ (awgnAlphaMI α P snr).toReal) atTop
      (𝓝 (renyiEntropyRV (ENNReal.ofReal (1 / α)) id P).toReal) :=
  (ENNReal.tendsto_toReal hfin.ne).comp
    (tendsto_awgnAlphaMI_atTop_of_diffusePart_eq_zero P hdiff hα)

/-! ### Section 2: Finite Quantizer-Decoder DPI and Subcritical Discrete Limit (Proposition 6) -/

private lemma awgnKernel_Ioo_eq (a : ℝ) {snr ρ : ℝ} (hsnr : 0 < snr) (hρ : 0 < ρ) :
    awgnKernel snr a (Set.Ioo (a - ρ) (a + ρ)) =
      ENNReal.ofReal (∫ t in -(ρ * Real.sqrt snr)..(ρ * Real.sqrt snr), gaussianPDFReal 0 1 t) := by
  have hinv : 0 < snr⁻¹ := inv_pos.mpr hsnr
  have hv : Real.toNNReal snr⁻¹ ≠ 0 := (Real.toNNReal_pos.mpr hinv).ne'
  have hsq : 0 < Real.sqrt snr := Real.sqrt_pos.mpr hsnr
  have hpdf : ∀ y : ℝ, gaussianPDFReal a (Real.toNNReal snr⁻¹) y =
      Real.sqrt snr * gaussianPDFReal 0 1 (Real.sqrt snr * (y - a)) := fun y ↦ by
    rw [gaussianPDFReal_toNNReal_of_pos hinv,
      show (1 : ℝ≥0) = (1 : ℝ).toNNReal by simp,
      gaussianPDFReal_toNNReal_of_pos one_pos]
    have hsq_exp : -(Real.sqrt snr * (y - a) - 0) ^ 2 / (2 * 1) =
        -(y - a) ^ 2 / (2 * snr⁻¹) := by
      rw [sub_zero, mul_pow, Real.sq_sqrt hsnr.le]
      field_simp [hsnr.ne']
    have hpre : (Real.sqrt (2 * Real.pi * snr⁻¹))⁻¹ =
        Real.sqrt snr * (Real.sqrt (2 * Real.pi * 1))⁻¹ := by
      rw [mul_one, Real.sqrt_mul (by positivity), Real.sqrt_inv, mul_inv]
      field_simp [hsq.ne']
    rw [hsq_exp, hpre, mul_assoc]
  rw [awgnKernel_of_pos hsnr a, gaussianReal_of_var_ne_zero a hv, gaussianPDF_def,
    withDensity_apply _ measurableSet_Ioo]
  simp_rw [hpdf]
  have hint : Integrable (fun y ↦ Real.sqrt snr * gaussianPDFReal 0 1 (Real.sqrt snr * (y - a)))
      volume :=
    (((integrable_gaussianPDFReal 0 1).comp_mul_left' hsq.ne').comp_sub_right a).const_mul _
  rw [← ofReal_integral_eq_lintegral_ofReal hint.integrableOn
      (ae_of_all _ fun y ↦ mul_nonneg hsq.le (gaussianPDFReal_nonneg 0 1 _)),
    ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith : a - ρ ≤ a + ρ),
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_sub_right (fun z ↦ gaussianPDFReal 0 1 (Real.sqrt snr * z)) a,
    show a - ρ - a = -ρ by ring, show a + ρ - a = ρ by ring,
    intervalIntegral.integral_comp_mul_left (gaussianPDFReal 0 1) hsq.ne',
    smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hsq.ne', one_mul]
  congr 2 <;> ring

private lemma tendsto_awgnKernel_Ioo_one (a : ℝ) {ρ : ℝ → ℝ}
    (hρ_pos : ∀ᶠ snr : ℝ in atTop, 0 < ρ snr)
    (hρ_lim : Tendsto (fun snr : ℝ ↦ ρ snr * Real.sqrt snr) atTop atTop) :
    Tendsto (fun snr : ℝ ↦ awgnKernel snr a (Set.Ioo (a - ρ snr) (a + ρ snr))) atTop (𝓝 1) := by
  have hlim := MeasureTheory.intervalIntegral_tendsto_integral (integrable_gaussianPDFReal 0 1)
    (tendsto_neg_atTop_atBot.comp hρ_lim) hρ_lim
  rw [integral_gaussianPDFReal_eq_one 0 one_ne_zero] at hlim
  simpa only [ENNReal.ofReal_one] using (ENNReal.tendsto_ofReal hlim).congr'
    (((eventually_gt_atTop 0).and hρ_pos).mono fun snr ⟨hsnr,
      hρ⟩ ↦ (awgnKernel_Ioo_eq a hsnr hρ).symm)

private def finiteQuantizer {m : ℕ} (x : Fin m → ℝ) (u : ℝ) : Fin (m + 1) := by
  classical
  exact if h : ∃ j : Fin m, u = x j then (Classical.choose h).succ else 0

private lemma finiteQuantizer_preimage_succ {m : ℕ} {x : Fin m → ℝ} (hx : Function.Injective x)
    (j : Fin m) : finiteQuantizer x ⁻¹' {j.succ} = {x j} := by
  classical
  ext u
  simp only [Set.mem_preimage, Set.mem_singleton_iff, finiteQuantizer]
  constructor
  · intro h
    split_ifs at h with hex
    · exact (Fin.succ_injective _ h) ▸ Classical.choose_spec hex
    · exact absurd h (Fin.succ_ne_zero j).symm
  · rintro rfl
    split_ifs with hex
    · exact congrArg Fin.succ (hx (Classical.choose_spec hex).symm)
    · exact absurd ⟨j, rfl⟩ hex

private lemma finiteQuantizer_preimage_zero {m : ℕ} (x : Fin m → ℝ) :
    finiteQuantizer x ⁻¹' {0} = (⋃ j : Fin m, {x j})ᶜ := by
  classical
  ext u
  simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_compl_iff, Set.mem_iUnion,
    finiteQuantizer]
  split_ifs with hex
  · exact ⟨fun h ↦ absurd h (Fin.succ_ne_zero _), fun h ↦ absurd hex h⟩
  · exact ⟨fun _ ↦ hex, fun _ ↦ rfl⟩

private lemma measurable_finiteQuantizer {m : ℕ} {x : Fin m → ℝ} (hx : Function.Injective x) :
    Measurable (finiteQuantizer x) := by
  intro s _
  rw [← Set.biUnion_of_singleton s, Set.preimage_iUnion₂]
  refine MeasurableSet.biUnion (Set.to_countable s) fun k _ ↦ ?_
  refine Fin.cases ?_ (fun j ↦ ?_) k
  · rw [finiteQuantizer_preimage_zero]
    exact (MeasurableSet.iUnion fun _ ↦ measurableSet_singleton _).compl
  · rw [finiteQuantizer_preimage_succ hx j]
    exact measurableSet_singleton _

private def minAtomSep {m : ℕ} (x : Fin m → ℝ) : ℝ :=
  if hne : (Finset.univ : Finset (Fin m)).offDiag.Nonempty then
    (Finset.univ : Finset (Fin m)).offDiag.inf' hne fun p ↦ |x p.1 - x p.2|
  else 1

private lemma minAtomSep_pos {m : ℕ} {x : Fin m → ℝ} (hx : Function.Injective x) :
    0 < minAtomSep x := by
  dsimp only [minAtomSep]
  split_ifs with hne
  · exact (Finset.lt_inf'_iff hne).mpr fun p hp ↦
      abs_pos.mpr (sub_ne_zero.mpr (hx.ne (Finset.mem_offDiag.mp hp).2.2))
  · exact one_pos

private lemma minAtomSep_le {m : ℕ} (x : Fin m → ℝ) {i j : Fin m} (hij : i ≠ j) :
    minAtomSep x ≤ |x i - x j| := by
  have hm : (i, j) ∈ (Finset.univ : Finset (Fin m)).offDiag :=
    Finset.mem_offDiag.mpr ⟨Finset.mem_univ i, Finset.mem_univ j, hij⟩
  have hne : (Finset.univ : Finset (Fin m)).offDiag.Nonempty := ⟨_, hm⟩
  dsimp only [minAtomSep]
  split_ifs
  exact Finset.inf'_le (fun p : Fin m × Fin m ↦ |x p.1 - x p.2|) hm

private def finiteDecoder {m : ℕ} (x : Fin m → ℝ) (ρ y : ℝ) : Fin (m + 1) := by
  classical
  exact if h : ∃ j : Fin m, |y - x j| < ρ / 2 then (Classical.choose h).succ else 0

private lemma finiteDecoder_preimage_succ {m : ℕ} {x : Fin m → ℝ} (hx : Function.Injective x)
    {ρ : ℝ} (hρ_le : ρ ≤ minAtomSep x / 4) (j : Fin m) :
    finiteDecoder x ρ ⁻¹' {j.succ} = Set.Ioo (x j - ρ / 2) (x j + ρ / 2) := by
  classical
  have hd : 0 < minAtomSep x := minAtomSep_pos hx
  ext y
  simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_Ioo, finiteDecoder]
  constructor
  · intro h
    split_ifs at h with hex
    · have hlt : |y - x j| < ρ / 2 := (Fin.succ_injective _ h) ▸ Classical.choose_spec hex
      exact ⟨by linarith [(abs_sub_lt_iff.mp hlt).2], by linarith [(abs_sub_lt_iff.mp hlt).1]⟩
    · exact absurd h (Fin.succ_ne_zero j).symm
  · rintro ⟨hy1, hy2⟩
    have hj : |y - x j| < ρ / 2 := abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩
    split_ifs with hex
    · refine congrArg Fin.succ ?_
      by_contra hne
      have hsep := minAtomSep_le x hne
      have hk := Classical.choose_spec hex
      have htri : |x (Classical.choose hex) - x j| ≤
          |x (Classical.choose hex) - y| + |y - x j| := abs_sub_le _ y _
      rw [abs_sub_comm (x (Classical.choose hex)) y] at htri
      linarith
    · exact absurd ⟨j, hj⟩ hex

private lemma finiteDecoder_preimage_zero {m : ℕ} (x : Fin m → ℝ) (ρ : ℝ) :
    finiteDecoder x ρ ⁻¹' {0} = (⋃ j : Fin m, Set.Ioo (x j - ρ / 2) (x j + ρ / 2))ᶜ := by
  classical
  ext y
  simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_compl_iff, Set.mem_iUnion,
    Set.mem_Ioo,
    finiteDecoder]
  have hiff : (∃ j : Fin m, |y - x j| < ρ / 2) ↔
      ∃ j : Fin m, x j - ρ / 2 < y ∧ y < x j + ρ / 2 :=
    exists_congr fun j ↦ by
      rw [abs_sub_lt_iff]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
  split_ifs with hex
  · exact ⟨fun h ↦ absurd h (Fin.succ_ne_zero _), fun h ↦ absurd (hiff.mp hex) h⟩
  · exact ⟨fun _ ↦ mt hiff.mpr hex, fun _ ↦ rfl⟩

private lemma measurable_finiteDecoder {m : ℕ} {x : Fin m → ℝ} (hx : Function.Injective x)
    {ρ : ℝ} (hρ_le : ρ ≤ minAtomSep x / 4) : Measurable (finiteDecoder x ρ) := by
  intro s _
  rw [← Set.biUnion_of_singleton s, Set.preimage_iUnion₂]
  refine MeasurableSet.biUnion (Set.to_countable s) fun k _ ↦ ?_
  refine Fin.cases ?_ (fun j ↦ ?_) k
  · rw [finiteDecoder_preimage_zero]
    exact (MeasurableSet.iUnion fun _ ↦ measurableSet_Ioo).compl
  · rw [finiteDecoder_preimage_succ hx hρ_le j]
    exact measurableSet_Ioo

private def effChannel (P : Measure ℝ) {m : ℕ} (x : Fin m → ℝ) (snr ρ : ℝ) :
    Kernel (Fin (m + 1)) (Fin (m + 1)) where
  toFun := Fin.cases
    (if P (finiteQuantizer x ⁻¹' {0}) = 0 then Measure.dirac 0
      else (awgnKernel snr ∘ₘ ((P (finiteQuantizer x ⁻¹' {0}))⁻¹ •
        P.restrict (finiteQuantizer x ⁻¹' {0}))).map (finiteDecoder x ρ))
    (fun j ↦ (awgnKernel snr (x j)).map (finiteDecoder x ρ))
  measurable' := measurable_of_countable _

private lemma isMarkovKernel_effChannel (P : Measure ℝ) [IsProbabilityMeasure P] {m : ℕ}
    {x : Fin m → ℝ} (hx : Function.Injective x) {snr ρ : ℝ} (hρ_le : ρ ≤ minAtomSep x / 4) :
    IsMarkovKernel (effChannel P x snr ρ) := by
  have hD : Measurable (finiteDecoder x ρ) := measurable_finiteDecoder hx hρ_le
  refine ⟨fun k ↦ Fin.cases ?_ (fun j ↦ ?_) k⟩
  · change IsProbabilityMeasure (if P (finiteQuantizer x ⁻¹' {0}) = 0 then Measure.dirac 0
      else (awgnKernel snr ∘ₘ ((P (finiteQuantizer x ⁻¹' {0}))⁻¹ •
        P.restrict (finiteQuantizer x ⁻¹' {0}))).map (finiteDecoder x ρ))
    split_ifs with h0
    · infer_instance
    · have _ : IsProbabilityMeasure ((P (finiteQuantizer x ⁻¹' {0}))⁻¹ •
          P.restrict (finiteQuantizer x ⁻¹' {0})) := ⟨by
        simp [smul_apply, ENNReal.inv_mul_cancel h0 (measure_ne_top P _)]⟩
      exact (Measure.isProbabilityMeasure_map_iff hD.aemeasurable).mpr inferInstance
  · exact (Measure.isProbabilityMeasure_map_iff hD.aemeasurable).mpr inferInstance

private lemma compProd_effChannel_eq_map (P : Measure ℝ) [IsProbabilityMeasure P] {m : ℕ}
    {x : Fin m → ℝ} (hx : Function.Injective x) {snr ρ : ℝ} (hρ_le : ρ ≤ minAtomSep x / 4) :
    P.map (finiteQuantizer x) ⊗ₘ effChannel P x snr ρ =
      (P ⊗ₘ awgnKernel snr).map (Prod.map (finiteQuantizer x) (finiteDecoder x ρ)) := by
  let T := finiteQuantizer x
  let D := finiteDecoder x ρ
  let κ := effChannel P x snr ρ
  have hT : Measurable T := measurable_finiteQuantizer hx
  have hD : Measurable D := measurable_finiteDecoder hx hρ_le
  have _ : IsProbabilityMeasure (P.map T) :=
    (Measure.isProbabilityMeasure_map_iff hT.aemeasurable).mpr inferInstance
  have _ : IsMarkovKernel κ := isMarkovKernel_effChannel P hx hρ_le
  ext E _
  rw [← (Set.toFinite E).coe_toFinset, ← sum_measure_singleton, ← sum_measure_singleton]
  refine Finset.sum_congr rfl fun ⟨t, k⟩ _ ↦ ?_
  rw [← Set.singleton_prod_singleton,
    Measure.compProd_apply_prod (measurableSet_singleton t) (measurableSet_singleton k),
    Measure.restrict_singleton, lintegral_smul_measure, lintegral_dirac, smul_eq_mul,
    Measure.map_apply (hT.prodMap hD)
      ((measurableSet_singleton t).prod (measurableSet_singleton k)),
    show Prod.map T D ⁻¹' ({t} ×ˢ {k}) = (T ⁻¹' {t}) ×ˢ (D ⁻¹' {k}) from rfl,
    Measure.compProd_apply_prod (hT (measurableSet_singleton t)) (hD (measurableSet_singleton k)),
    Measure.map_apply hT (measurableSet_singleton t)]
  refine Fin.cases ?_ (fun j ↦ ?_) t
  · change P (T ⁻¹' {0}) * (if P (T ⁻¹' {0}) = 0 then Measure.dirac 0
        else (awgnKernel snr ∘ₘ ((P (T ⁻¹' {0}))⁻¹ • P.restrict (T ⁻¹' {0}))).map D) {k} =
      ∫⁻ u in T ⁻¹' {0}, awgnKernel snr u (D ⁻¹' {k}) ∂P
    split_ifs with h0
    · rw [h0, zero_mul, Measure.restrict_eq_zero.mpr h0, lintegral_zero_measure]
    · rw [Measure.map_apply hD (measurableSet_singleton k),
        Measure.bind_apply (hD (measurableSet_singleton k)) (awgnKernel snr).aemeasurable,
        lintegral_smul_measure, smul_eq_mul, ← mul_assoc,
        ENNReal.mul_inv_cancel h0 (measure_ne_top P _), one_mul]
  · change P (T ⁻¹' {j.succ}) * ((awgnKernel snr (x j)).map D) {k} =
      ∫⁻ u in T ⁻¹' {j.succ}, awgnKernel snr u (D ⁻¹' {k}) ∂P
    rw [finiteQuantizer_preimage_succ hx j, Measure.map_apply hD (measurableSet_singleton k),
      Measure.restrict_singleton, lintegral_smul_measure, lintegral_dirac, smul_eq_mul]

private lemma sibsonMutualInfo_effChannel_le_awgnAlphaMI (P : Measure ℝ) [IsProbabilityMeasure P]
    {m : ℕ} {x : Fin m → ℝ} (hx : Function.Injective x) {α snr ρ : ℝ}
    (hρ_le : ρ ≤ minAtomSep x / 4) :
    sibsonMutualInfo (ENNReal.ofReal α) (P.map (finiteQuantizer x)) (effChannel P x snr ρ) ≤
      awgnAlphaMI α P snr := by
  let T := finiteQuantizer x
  let D := finiteDecoder x ρ
  have hT : Measurable T := measurable_finiteQuantizer hx
  have hD : Measurable D := measurable_finiteDecoder hx hρ_le
  have _ : IsProbabilityMeasure (P.map T) :=
    (Measure.isProbabilityMeasure_map_iff hT.aemeasurable).mpr inferInstance
  have _ : IsMarkovKernel (effChannel P x snr ρ) := isMarkovKernel_effChannel P hx hρ_le
  rw [awgnAlphaMI_def]
  conv_rhs => rw [sibsonMutualInfo_def]
  refine le_sInf ?_
  rintro _ ⟨Q, hQ, rfl⟩
  have _ : IsProbabilityMeasure Q := hQ
  have _ : IsProbabilityMeasure (Q.map D) :=
    (Measure.isProbabilityMeasure_map_iff hD.aemeasurable).mpr inferInstance
  have hprod : (P.prod Q).map (Prod.map T D) = (P.map T).prod (Q.map D) := by
    symm
    refine Measure.prod_eq fun A B hA hB ↦ ?_
    rw [Measure.map_apply (hT.prodMap hD) (hA.prod hB),
      show Prod.map T D ⁻¹' (A ×ˢ B) = (T ⁻¹' A) ×ˢ (D ⁻¹' B) from rfl, Measure.prod_prod,
      Measure.map_apply hT hA, Measure.map_apply hD hB]
  calc sibsonMutualInfo (ENNReal.ofReal α) (P.map T) (effChannel P x snr ρ)
      ≤ renyiDiv (ENNReal.ofReal α) (P.map T ⊗ₘ effChannel P x snr ρ)
          ((P.map T).prod (Q.map D)) :=
        sibsonMutualInfo_le_of_isProbabilityMeasure _ _ _ (Q.map D)
    _ = renyiDiv (ENNReal.ofReal α) ((P ⊗ₘ awgnKernel snr).map (Prod.map T D))
          ((P.prod Q).map (Prod.map T D)) := by
        rw [compProd_effChannel_eq_map P hx hρ_le, hprod]
    _ ≤ renyiDiv (ENNReal.ofReal α) (P ⊗ₘ awgnKernel snr) (P.prod Q) :=
        renyiDiv_map_le _ (hT.prodMap hD)

private def decoderRadius (d snr : ℝ) : ℝ :=
  min (d / 4) (Real.sqrt (Real.sqrt snr))⁻¹

private lemma decoderRadius_pos {d snr : ℝ} (hd : 0 < d) (hsnr : 0 < snr) :
    0 < decoderRadius d snr :=
  lt_min (by positivity) (inv_pos.mpr (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hsnr)))

private lemma decoderRadius_le {d snr : ℝ} : decoderRadius d snr ≤ d / 4 :=
  min_le_left _ _

private lemma tendsto_decoderRadius_zero (d : ℝ) (hd : 0 < d) :
    Tendsto (decoderRadius d) atTop (𝓝 0) := by
  have hinv : Tendsto (fun snr : ℝ ↦ (Real.sqrt (Real.sqrt snr))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_sqrt_atTop.comp tendsto_sqrt_atTop)
  refine hinv.congr' (((tendsto_order.mp hinv).2 (d / 4) (by positivity)).mono fun snr hlt ↦ ?_)
  exact (min_eq_right hlt.le).symm

private lemma tendsto_decoderRadius_half_mul_sqrt {d : ℝ} (hd : 0 < d) :
    Tendsto (fun snr : ℝ ↦ (decoderRadius d snr / 2) * Real.sqrt snr) atTop atTop := by
  have h1 : Tendsto (fun snr : ℝ ↦ (d / 4) * Real.sqrt snr) atTop atTop :=
    tendsto_const_nhds.pos_mul_atTop (by positivity) tendsto_sqrt_atTop
  have h2 : Tendsto (fun snr : ℝ ↦ Real.sqrt (Real.sqrt snr)) atTop atTop :=
    tendsto_sqrt_atTop.comp tendsto_sqrt_atTop
  have h12 : Tendsto (fun snr : ℝ ↦ min ((d / 4) * Real.sqrt snr) (Real.sqrt (Real.sqrt snr)))
      atTop atTop := tendsto_atTop.mpr fun b ↦
    ((tendsto_atTop.mp h1 b).and (tendsto_atTop.mp h2 b)).mono fun _ ⟨hb1, hb2⟩ ↦ le_min hb1 hb2
  have hmin : Tendsto (fun snr : ℝ ↦ decoderRadius d snr * Real.sqrt snr) atTop atTop :=
    h12.congr' ((eventually_gt_atTop 0).mono fun snr hsnr ↦ by
      have hsq : 0 < Real.sqrt snr := Real.sqrt_pos.mpr hsnr
      have hqq : 0 < Real.sqrt (Real.sqrt snr) := Real.sqrt_pos.mpr hsq
      dsimp only [decoderRadius]
      rw [min_mul_of_nonneg _ _ hsq.le]
      congr 1
      rw [eq_inv_mul_iff_mul_eq₀ hqq.ne', Real.mul_self_sqrt hsq.le])
  exact (hmin.atTop_div_const two_pos).congr fun snr ↦ by ring

private lemma tendsto_effChannel_diag_one (P : Measure ℝ) [IsProbabilityMeasure P] {m : ℕ}
    {x : Fin m → ℝ} (hx : Function.Injective x) {t : Fin (m + 1)}
    (ht : P.map (finiteQuantizer x) {t} ≠ 0) :
    Tendsto (fun snr ↦ effChannel P x snr (decoderRadius (minAtomSep x) snr) t {t}) atTop (𝓝 1)
      := by
  let d := minAtomSep x
  have hd : 0 < d := minAtomSep_pos hx
  have hT : Measurable (finiteQuantizer x) := measurable_finiteQuantizer hx
  have hρ_pos : ∀ᶠ snr : ℝ in atTop, 0 < decoderRadius d snr / 2 :=
    (eventually_gt_atTop 0).mono fun snr hsnr ↦ half_pos (decoderRadius_pos hd hsnr)
  have hρ_lim := tendsto_decoderRadius_half_mul_sqrt hd
  refine Fin.cases (motive := fun t ↦ P.map (finiteQuantizer x) {t} ≠ 0 →
      Tendsto (fun snr ↦ effChannel P x snr (decoderRadius d snr) t {t}) atTop (𝓝 1))
    ?_ (fun j _ ↦ ?_) t ht
  · intro h0
    let A₀ := finiteQuantizer x ⁻¹' {0}
    have hA₀_meas : MeasurableSet A₀ := hT (measurableSet_singleton 0)
    have hPA₀ : P A₀ ≠ 0 := by rwa [Measure.map_apply hT (measurableSet_singleton 0)] at h0
    have heq : ∀ snr : ℝ, effChannel P x snr (decoderRadius d snr) 0 {0} =
        (P A₀)⁻¹ * ∫⁻ u in A₀,
          awgnKernel snr u (finiteDecoder x (decoderRadius d snr) ⁻¹' {0}) ∂P :=
      fun snr ↦ by
        have hD : Measurable (finiteDecoder x (decoderRadius d snr)) :=
          measurable_finiteDecoder hx decoderRadius_le
        change (if P A₀ = 0 then Measure.dirac 0
          else (awgnKernel snr ∘ₘ ((P A₀)⁻¹ • P.restrict A₀)).map
            (finiteDecoder x (decoderRadius d snr))) {0} = _
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hPA₀,
          Measure.map_apply hD (measurableSet_singleton 0),
          Measure.bind_apply (hD (measurableSet_singleton 0)) (awgnKernel snr).aemeasurable,
          lintegral_smul_measure, smul_eq_mul]
    simp_rw [heq]
    have hlim_int : Tendsto (fun snr : ℝ ↦
          ∫⁻ u in A₀, awgnKernel snr u (finiteDecoder x (decoderRadius d snr) ⁻¹' {0}) ∂P)
        atTop (𝓝 (P A₀)) := by
      have hdom := tendsto_lintegral_filter_of_dominated_convergence (μ := P.restrict A₀)
        (F := fun snr u ↦ awgnKernel snr u (finiteDecoder x (decoderRadius d snr) ⁻¹' {0}))
        (f := fun _ ↦ (1 : ℝ≥0∞)) (fun _ ↦ 1)
        (Eventually.of_forall fun snr ↦
          ((awgnKernel snr).measurable_coe
            ((measurable_finiteDecoder hx decoderRadius_le) (measurableSet_singleton 0))))
        (Eventually.of_forall fun _ ↦ ae_of_all _ fun _ ↦ prob_le_one)
        (by rw [lintegral_const, one_mul, Measure.restrict_apply_univ]; exact measure_ne_top P A₀)
        ((ae_restrict_mem hA₀_meas).mono fun u hu ↦ by
          by_cases hm : m = 0
          · subst hm
            refine tendsto_const_nhds.congr fun snr ↦ ?_
            have huniv : finiteDecoder x (decoderRadius d snr) ⁻¹' {0} = Set.univ := by
              rw [finiteDecoder_preimage_zero]; ext y; simp
            rw [huniv, measure_univ]
          · have hne : (Finset.univ : Finset (Fin m)).Nonempty :=
              Finset.univ_nonempty_iff.mpr ⟨⟨0, Nat.pos_of_ne_zero hm⟩⟩
            let δu : ℝ := Finset.univ.inf' hne fun j ↦ |u - x j|
            have hδu_pos : 0 < δu := (Finset.lt_inf'_iff hne).mpr fun j _ ↦ by
              refine abs_pos.mpr (sub_ne_zero.mpr fun heq_ux ↦ ?_)
              rw [show A₀ = (⋃ j : Fin m, {x j})ᶜ from finiteQuantizer_preimage_zero x] at hu
              exact hu (Set.mem_iUnion.mpr ⟨j, heq_ux⟩)
            have hev_le : ∀ᶠ snr : ℝ in atTop,
                awgnKernel snr u (Set.Ioo (u - decoderRadius d snr / 2)
                  (u + decoderRadius d snr / 2)) ≤
                awgnKernel snr u (finiteDecoder x (decoderRadius d snr) ⁻¹' {0}) :=
              ((tendsto_order.mp (tendsto_decoderRadius_zero d hd)).2 δu hδu_pos).mono
                fun snr hr ↦ by
                  refine measure_mono fun y hy ↦ ?_
                  rw [finiteDecoder_preimage_zero, Set.mem_compl_iff, Set.mem_iUnion]
                  rintro ⟨j, hj1, hj2⟩
                  have hdu : δu ≤ |u - x j| :=
                    Finset.inf'_le (fun k ↦ |u - x k|) (Finset.mem_univ j)
                  have h1 : |u - y| < decoderRadius d snr / 2 :=
                    abs_sub_lt_iff.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
                  have h2 : |y - x j| < decoderRadius d snr / 2 :=
                    abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩
                  linarith [abs_sub_le u y (x j)]
            exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
              (tendsto_awgnKernel_Ioo_one u hρ_pos hρ_lim) tendsto_const_nhds hev_le
              (Eventually.of_forall fun _ ↦ prob_le_one))
      simpa [lintegral_const, Measure.restrict_apply_univ] using hdom
    simpa [ENNReal.inv_mul_cancel hPA₀ (measure_ne_top P A₀)] using
      ENNReal.Tendsto.const_mul hlim_int (Or.inr (ENNReal.inv_ne_top.mpr hPA₀))
  · refine (tendsto_awgnKernel_Ioo_one (x j) hρ_pos hρ_lim).congr fun snr ↦ ?_
    have hD : Measurable (finiteDecoder x (decoderRadius d snr)) :=
      measurable_finiteDecoder hx decoderRadius_le
    change awgnKernel snr (x j) (Set.Ioo (x j - decoderRadius d snr / 2)
        (x j + decoderRadius d snr / 2)) =
      ((awgnKernel snr (x j)).map (finiteDecoder x (decoderRadius d snr))) {j.succ}
    rw [Measure.map_apply hD (measurableSet_singleton j.succ),
      finiteDecoder_preimage_succ hx decoderRadius_le j]

private lemma tendsto_effChannel_toReal (P : Measure ℝ) [IsProbabilityMeasure P] {m : ℕ}
    {x : Fin m → ℝ} (hx : Function.Injective x) {t k : Fin (m + 1)}
    (ht : P.map (finiteQuantizer x) {t} ≠ 0) :
    Tendsto (fun snr ↦ (effChannel P x snr (decoderRadius (minAtomSep x) snr) t {k}).toReal)
      atTop (𝓝 (if t = k then (1 : ℝ) else 0)) := by
  have hdiag : Tendsto
      (fun snr ↦ (effChannel P x snr (decoderRadius (minAtomSep x) snr) t {t}).toReal)
      atTop (𝓝 1) := by
    rw [← ENNReal.toReal_one]
    exact (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp
      (tendsto_effChannel_diag_one P hx ht)
  by_cases htk : t = k
  · subst htk; simpa using hdiag
  · simp only [htk, ↓reduceIte]
    have hle : ∀ snr : ℝ,
        (effChannel P x snr (decoderRadius (minAtomSep x) snr) t {k}).toReal ≤
          1 - (effChannel P x snr (decoderRadius (minAtomSep x) snr) t {t}).toReal := fun snr ↦ by
      have _ : IsMarkovKernel (effChannel P x snr (decoderRadius (minAtomSep x) snr)) :=
        isMarkovKernel_effChannel P hx decoderRadius_le
      have hdisj : Disjoint ({k} : Set (Fin (m + 1))) {t} :=
        Set.disjoint_singleton.mpr (Ne.symm htk)
      have hsum_le : effChannel P x snr (decoderRadius (minAtomSep x) snr) t {k} +
          effChannel P x snr (decoderRadius (minAtomSep x) snr) t {t} ≤ 1 := by
        rw [← measure_union hdisj (measurableSet_singleton t)]
        exact prob_le_one
      have hreal := ENNReal.toReal_mono ENNReal.one_ne_top hsum_le
      rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), ENNReal.toReal_one] at hreal
      linarith
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [sub_self] using (tendsto_const_nhds (x := (1 : ℝ))).sub hdiag)
      (fun _ ↦ ENNReal.toReal_nonneg) hle

private lemma tendsto_sibsonPartition_effChannel (P : Measure ℝ) [IsProbabilityMeasure P] {m : ℕ}
    {x : Fin m → ℝ} (hx : Function.Injective x) {α : ℝ} (hα0 : 0 < α) :
    Tendsto (fun snr ↦ sibsonPartition α (P.map (finiteQuantizer x))
        (effChannel P x snr (decoderRadius (minAtomSep x) snr))) atTop
      (𝓝 (∑ k : Fin (m + 1), ((P.map (finiteQuantizer x)) {k}).toReal ^ (1 / α))) := by
  let P_T := P.map (finiteQuantizer x)
  simp_rw [sibsonPartition_def, ← one_div]
  refine tendsto_real_sum Finset.univ fun k _ ↦ ?_
  have hinner : Tendsto (fun snr ↦ ∑ t : Fin (m + 1), (P_T {t}).toReal *
        (effChannel P x snr (decoderRadius (minAtomSep x) snr) t {k}).toReal ^ α)
      atTop (𝓝 (P_T {k}).toReal) := by
    have hsum := tendsto_real_sum Finset.univ fun t (_ : t ∈ Finset.univ) ↦
      show Tendsto (fun snr ↦ (P_T {t}).toReal *
          (effChannel P x snr (decoderRadius (minAtomSep x) snr) t {k}).toReal ^ α)
        atTop (𝓝 (if t = k then (P_T {k}).toReal else 0)) by
      by_cases ht : P_T {t} = 0
      · have hzero : (if t = k then (P_T {k}).toReal else 0) = 0 := by
          split_ifs with htk
          · subst htk; simp [ht]
          · rfl
        rw [hzero]
        exact tendsto_const_nhds.congr fun snr ↦ by simp [ht]
      · have hpow := ((Real.continuousAt_rpow_const (if t = k then (1 : ℝ) else 0) α
            (Or.inr hα0.le)).tendsto.comp (tendsto_effChannel_toReal P hx ht)).const_mul
            (P_T {t}).toReal
        have hlim_eq : (P_T {t}).toReal * (if t = k then (1 : ℝ) else 0) ^ α =
            if t = k then (P_T {k}).toReal else 0 := by
          split_ifs with htk
          · subst htk; simp [Real.one_rpow]
          · simp [Real.zero_rpow hα0.ne']
        rw [← hlim_eq]
        exact hpow
    simpa [Finset.sum_ite_eq'] using hsum
  exact (Real.continuousAt_rpow_const (P_T {k}).toReal (1 / α)
    (Or.inr (one_div_nonneg.mpr hα0.le))).tendsto.comp hinner

/-- **Proposition 6, Subcritical Case ($0 < \alpha < 1$)** (`\label{prop:m-point}`, Appendix
`\label{app:ProofPropm-point}`, `ArXiv_Revision_v2.tex:1012-1026, 2735-3098`): for **any** purely
atomic probability measure `P` on `ℝ` (`P.diffusePart = 0`, without ordering, spacing, or
finite-entropy assumptions) and any $0 < \alpha < 1$,
$\lim_{\mathrm{snr} \to \infty} I_\alpha(\mathsf{X}; \mathrm{snr}) = H_{1/\alpha}(\mathsf{X})$ in
`ℝ≥0∞`. -/
theorem tendsto_awgnAlphaMI_atTop_of_diffusePart_eq_zero_of_lt_one (P : Measure ℝ)
    [IsProbabilityMeasure P] (hdiff : P.diffusePart = 0) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    Tendsto (awgnAlphaMI α P) atTop (𝓝 (renyiEntropyRV (ENNReal.ofReal (1 / α)) id P)) := by
  classical
  let S := P.positiveSingletons
  let H := renyiEntropyRV (ENNReal.ofReal (1 / α)) id P
  have hp0 : 0 < 1 / α := one_div_pos.mpr hα0
  have h1α_gt : 1 < 1 / α := one_lt_one_div hα0 hα1
  have h1α_enn : (1 : ℝ≥0∞) < ENNReal.ofReal (1 / α) := ENNReal.ofReal_one ▸
    (ENNReal.ofReal_lt_ofReal_iff_of_nonneg zero_le_one).mpr h1α_gt
  have hsum : HasSum (fun x : ℝ ↦ P {x}) 1 := (diffusePart_eq_zero_iff_hasSum_singleton P).mp hdiff
  let q : PMF ℝ := ⟨fun x ↦ P {x}, hsum⟩
  have hH_eq : H = pmfRenyiEntropy (ENNReal.ofReal (1 / α)) q :=
    (renyiEntropyRV_of_hasSum (ENNReal.ofReal (1 / α)) hsum).trans
      (congrArg (pmfRenyiEntropy (ENNReal.ofReal (1 / α))) (PMF.ext fun _ ↦ rfl))
  have hH_ne : H ≠ ∞ := hH_eq ▸ pmfRenyiEntropy_ne_top_of_one_lt h1α_enn q
  have hsum_sub_enn : HasSum (fun a : S ↦ P {a.1}) 1 :=
    (Subtype.val_injective.hasSum_iff (f := fun x : ℝ ↦ P {x}) fun y hy ↦ by
      rw [Subtype.range_coe] at hy
      by_contra hne
      exact hy ((Measure.mem_positiveSingletons_iff P y).mpr hne)).mpr hsum
  have hsum_sub : HasSum (fun a : S ↦ (P {a.1}).toReal) 1 := by
    have h1 := (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp hsum_sub_enn
    rw [ENNReal.toReal_one] at h1
    exact h1.congr fun F ↦ ENNReal.toReal_sum fun a _ ↦ measure_ne_top P {a.1}
  have hZ_summable : Summable (fun a : S ↦ (P {a.1}).toReal ^ (1 / α)) :=
    hsum_sub.summable.of_nonneg_of_le (fun _ ↦ by positivity) fun a ↦
      Real.rpow_le_self_of_le_one ENNReal.toReal_nonneg
        (ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one) h1α_gt.le
  let Z : ℝ := ∑' a : S, (P {a.1}).toReal ^ (1 / α)
  have hZ_pos : 0 < Z := by
    obtain ⟨x₀, hx₀⟩ := q.support_nonempty
    let a₀ : S := ⟨x₀, (Measure.mem_positiveSingletons_iff P x₀).mpr
      ((q.apply_pos_iff x₀).mpr hx₀).ne'⟩
    have hp_pos : 0 < (P {a₀.1}).toReal :=
      ENNReal.toReal_pos ((q.apply_pos_iff x₀).mpr hx₀).ne' (measure_ne_top P _)
    exact (Real.rpow_pos_of_pos hp_pos (1 / α)).trans_le
      (hZ_summable.le_tsum a₀ fun _ _ ↦ by positivity)
  have hH_formula : H = ENNReal.ofReal (α / (α - 1) * Real.log Z) := by
    have hexp := exp_one_sub_mul_pmfRenyiEntropy (zero_lt_one.trans h1α_enn).ne' h1α_enn.ne'
      ENNReal.ofReal_ne_top q
    rw [ENNReal.toReal_ofReal hp0.le, ← hH_eq, ← EReal.coe_ennreal_toReal hH_ne, ← EReal.coe_mul,
      EReal.exp_coe] at hexp
    have htsum_eq : (∑' x : ℝ, q x ^ (1 / α)) = ENNReal.ofReal Z := by
      calc (∑' x : ℝ, q x ^ (1 / α))
          = ∑' a : S, P {a.1} ^ (1 / α) :=
            tsum_positiveSingletons_eq P fun y hy ↦ by
              change P {y} ^ (1 / α) = 0; rw [hy, ENNReal.zero_rpow_of_pos hp0]
        _ = ∑' a : S, ENNReal.ofReal ((P {a.1}).toReal ^ (1 / α)) :=
            tsum_congr fun a ↦ by
              rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hp0.le,
                ENNReal.ofReal_toReal (measure_ne_top P {a.1})]
        _ = ENNReal.ofReal Z := (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
            hZ_summable).symm
    rw [htsum_eq] at hexp
    have hre := congrArg ENNReal.toReal hexp
    rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, ENNReal.toReal_ofReal hZ_pos.le] at hre
    have hlog : (1 - 1 / α) * H.toReal = Real.log Z := by rw [← hre, Real.log_exp]
    have hH_toReal : H.toReal = α / (α - 1) * Real.log Z := by
      have hne : (1 - 1 / α : ℝ) ≠ 0 := sub_ne_zero.mpr h1α_gt.ne
      calc H.toReal = (1 - 1 / α)⁻¹ * ((1 - 1 / α) * H.toReal) :=
            (inv_mul_cancel_left₀ hne H.toReal).symm
        _ = (1 - 1 / α)⁻¹ * Real.log Z := by rw [hlog]
        _ = α / (α - 1) * Real.log Z := by
            congr 1; field_simp [hα0.ne', sub_ne_zero.mpr hα1.ne]
    rw [← ENNReal.ofReal_toReal hH_ne, hH_toReal]
  have h_upper : Filter.limsup (awgnAlphaMI α P) atTop ≤ H :=
    (limsup_le_limsup (Eventually.of_forall
      (awgnAlphaMI_le_renyiEntropyRV_of_diffusePart_eq_zero P hdiff hα0))).trans_eq
      (limsup_const H)
  have hF_le : ∀ F : Finset S,
      ENNReal.ofReal (α / (α - 1) * Real.log
        ((1 - ∑ a ∈ F, (P {a.1}).toReal) ^ (1 / α) + ∑ a ∈ F, (P {a.1}).toReal ^ (1 / α))) ≤
      Filter.liminf (awgnAlphaMI α P) atTop := fun F ↦ by
    let e : Fin F.card ≃ F := F.equivFin.symm
    let x : Fin F.card → ℝ := fun j ↦ (e j).1.1
    have hx : Function.Injective x :=
      Subtype.val_injective.comp (Subtype.val_injective.comp e.injective)
    let T := finiteQuantizer x
    have hT : Measurable T := measurable_finiteQuantizer hx
    have _ : IsProbabilityMeasure (P.map T) :=
      (Measure.isProbabilityMeasure_map_iff hT.aemeasurable).mpr inferInstance
    have hP_succ : ∀ j : Fin F.card, (P.map T {j.succ}).toReal = (P {x j}).toReal := fun j ↦ by
      rw [Measure.map_apply hT (measurableSet_singleton j.succ),
        finiteQuantizer_preimage_succ hx j]
    have hsum_x : ∑ j : Fin F.card, (P {x j}).toReal = ∑ a ∈ F, (P {a.1}).toReal :=
      (Fintype.sum_equiv e (fun j ↦ (P {x j}).toReal) (fun a : F ↦ (P {a.1.1}).toReal)
        fun _ ↦ rfl).trans (Finset.sum_coe_sort F fun a : S ↦ (P {a.1}).toReal)
    have hsum_x_pow : ∑ j : Fin F.card, (P {x j}).toReal ^ (1 / α) =
        ∑ a ∈ F, (P {a.1}).toReal ^ (1 / α) :=
      (Fintype.sum_equiv e (fun j ↦ (P {x j}).toReal ^ (1 / α))
        (fun a : F ↦ (P {a.1.1}).toReal ^ (1 / α)) fun _ ↦ rfl).trans
        (Finset.sum_coe_sort F fun a : S ↦ (P {a.1}).toReal ^ (1 / α))
    have hP_zero : (P.map T {0}).toReal = 1 - ∑ a ∈ F, (P {a.1}).toReal := by
      have htot : ∑ k : Fin (F.card + 1), (P.map T {k}).toReal = 1 := by
        have h1 : ∑ k : Fin (F.card + 1), P.map T {k} = 1 := by
          rw [sum_measure_singleton]; simp
        rw [← ENNReal.toReal_sum fun _ _ ↦ measure_ne_top _ _, h1, ENNReal.toReal_one]
      rw [Fin.sum_univ_succ] at htot
      simp_rw [hP_succ] at htot
      linarith
    let ZF : ℝ := ∑ k : Fin (F.card + 1), (P.map T {k}).toReal ^ (1 / α)
    have hZF_eq : ZF = (1 - ∑ a ∈ F, (P {a.1}).toReal) ^ (1 / α) +
        ∑ a ∈ F, (P {a.1}).toReal ^ (1 / α) := by
      dsimp only [ZF]
      rw [Fin.sum_univ_succ, hP_zero]
      simp_rw [hP_succ]
      rw [hsum_x_pow]
    have hZF_pos : 0 < ZF := by
      have htot : ∑ k : Fin (F.card + 1), (P.map T {k}).toReal = 1 := by
        have h1 : ∑ k : Fin (F.card + 1), P.map T {k} = 1 := by
          rw [sum_measure_singleton]; simp
        rw [← ENNReal.toReal_sum fun _ _ ↦ measure_ne_top _ _, h1, ENNReal.toReal_one]
      have hex : ∃ k : Fin (F.card + 1), 0 < (P.map T {k}).toReal := by
        by_contra hle; push Not at hle
        have h0 : ∑ k : Fin (F.card + 1), (P.map T {k}).toReal = 0 :=
          Finset.sum_eq_zero fun k _ ↦ le_antisymm (hle k) ENNReal.toReal_nonneg
        linarith
      obtain ⟨k₀, hk₀⟩ := hex
      exact (Real.rpow_pos_of_pos hk₀ (1 / α)).trans_le
        (Finset.single_le_sum (f := fun k ↦ (P.map T {k}).toReal ^ (1 / α))
          (fun _ _ ↦ by positivity) (Finset.mem_univ k₀))
    have hmi_lim : Tendsto (fun snr ↦ sibsonMutualInfo (ENNReal.ofReal α) (P.map T)
          (effChannel P x snr (decoderRadius (minAtomSep x) snr))) atTop
        (𝓝 (ENNReal.ofReal (α / (α - 1) * Real.log ZF))) := by
      have hlim := ENNReal.tendsto_ofReal ((((tendsto_sibsonPartition_effChannel P hx hα0).log
        hZF_pos.ne').const_mul (α / (α - 1))))
      refine hlim.congr fun snr ↦ ?_
      have _ : IsMarkovKernel (effChannel P x snr (decoderRadius (minAtomSep x) snr)) :=
        isMarkovKernel_effChannel P hx decoderRadius_le
      exact (sibsonMutualInfo_ofReal_eq (P.map T)
        (effChannel P x snr (decoderRadius (minAtomSep x) snr)) hα0 hα1.ne).symm
    rw [← hZF_eq, ← hmi_lim.liminf_eq]
    exact liminf_le_liminf (Eventually.of_forall fun snr ↦
      sibsonMutualInfo_effChannel_le_awgnAlphaMI P hx decoderRadius_le)
  have hF_lim : Tendsto (fun F : Finset S ↦
        ENNReal.ofReal (α / (α - 1) * Real.log
          ((1 - ∑ a ∈ F, (P {a.1}).toReal) ^ (1 / α) + ∑ a ∈ F, (P {a.1}).toReal ^ (1 / α))))
      atTop (𝓝 H) := by
    rw [hH_formula]
    have htail : Tendsto (fun F : Finset S ↦ (1 - ∑ a ∈ F, (P {a.1}).toReal) ^ (1 / α))
        atTop (𝓝 0) := by
      have hsub : Tendsto (fun F : Finset S ↦ 1 - ∑ a ∈ F, (P {a.1}).toReal) atTop (𝓝 0) := by
        simpa only [sub_self] using (tendsto_const_nhds (x := (1 : ℝ)) (f := atTop)).sub hsum_sub
      simpa only [Function.comp_def, Real.zero_rpow hp0.ne'] using
        (Real.continuousAt_rpow_const 0 (1 / α) (Or.inr hp0.le)).tendsto.comp hsub
    have hZF_lim : Tendsto (fun F : Finset S ↦
          (1 - ∑ a ∈ F, (P {a.1}).toReal) ^ (1 / α) + ∑ a ∈ F, (P {a.1}).toReal ^ (1 / α))
        atTop (𝓝 Z) := by
      simpa only [zero_add] using htail.add hZ_summable.hasSum
    exact ENNReal.tendsto_ofReal ((hZF_lim.log hZ_pos.ne').const_mul (α / (α - 1)))
  have h_lower : H ≤ Filter.liminf (awgnAlphaMI α P) atTop :=
    le_of_tendsto' hF_lim hF_le
  exact tendsto_of_liminf_eq_limsup
    (le_antisymm ((liminf_le_limsup (f := atTop)).trans h_upper) h_lower)
    (le_antisymm h_upper (h_lower.trans (liminf_le_limsup (f := atTop))))

/-- Real-valued Proposition 6 for subcritical orders $0 < \alpha < 1$ and
any purely atomic probability measure `P` on `ℝ` (`P.diffusePart = 0`). -/
theorem tendsto_awgnAlphaMI_toReal_atTop_of_diffusePart_eq_zero_of_lt_one (P : Measure ℝ)
    [IsProbabilityMeasure P] (hdiff : P.diffusePart = 0) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    Tendsto (fun snr ↦ (awgnAlphaMI α P snr).toReal) atTop
      (𝓝 (renyiEntropyRV (ENNReal.ofReal (1 / α)) id P).toReal) := by
  have h1α_enn : (1 : ℝ≥0∞) < ENNReal.ofReal (1 / α) := ENNReal.ofReal_one ▸
    (ENNReal.ofReal_lt_ofReal_iff_of_nonneg zero_le_one).mpr (one_lt_one_div hα0 hα1)
  have hsum : HasSum (fun x : ℝ ↦ P {x}) 1 := (diffusePart_eq_zero_iff_hasSum_singleton P).mp hdiff
  have hH_ne : renyiEntropyRV (ENNReal.ofReal (1 / α)) id P ≠ ∞ := by
    have hH_eq : renyiEntropyRV (ENNReal.ofReal (1 / α)) id P =
        pmfRenyiEntropy (ENNReal.ofReal (1 / α)) ⟨fun x ↦ P {x}, hsum⟩ :=
      renyiEntropyRV_of_hasSum (ENNReal.ofReal (1 / α)) hsum
    exact hH_eq ▸ pmfRenyiEntropy_ne_top_of_one_lt h1α_enn _
  exact (ENNReal.tendsto_toReal hH_ne).comp
    (tendsto_awgnAlphaMI_atTop_of_diffusePart_eq_zero_of_lt_one P hdiff hα0 hα1)

/-- **Proposition 6** (`\label{prop:m-point}`,
`ArXiv_Revision_v2.tex:1012-1026`): for any purely atomic probability measure `P` on `ℝ`
(`P.diffusePart = 0`) and any $\alpha \in (0, 1) \cup (1, \infty)$,
$\lim_{\mathrm{snr} \to \infty} I_\alpha(\mathsf{X}; \mathrm{snr}) = H_{1/\alpha}(\mathsf{X})$ in
`ℝ≥0∞`. -/
theorem tendsto_awgnAlphaMI_atTop_of_diffusePart_eq_zero_of_ne_one (P : Measure ℝ)
    [IsProbabilityMeasure P] (hdiff : P.diffusePart = 0) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≠ 1) :
    Tendsto (awgnAlphaMI α P) atTop (𝓝 (renyiEntropyRV (ENNReal.ofReal (1 / α)) id P)) := by
  rcases lt_or_gt_of_ne hα1 with hlt | hgt
  · exact tendsto_awgnAlphaMI_atTop_of_diffusePart_eq_zero_of_lt_one P hdiff hα0 hlt
  · exact tendsto_awgnAlphaMI_atTop_of_diffusePart_eq_zero P hdiff hgt

end

end Papers.arxiv_2604_10922
