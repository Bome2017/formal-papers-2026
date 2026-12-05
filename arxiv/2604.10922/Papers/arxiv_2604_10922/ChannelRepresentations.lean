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

public import Papers.arxiv_2604_10922.Defs

import PaperLib.InformationTheory.Renyi.DataProcessing
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Gaussian Noise Channel $\alpha$-Mutual Information Representations (`arXiv:2604.10922v3`)

Dominated-kernel Sibson $\alpha$-mutual information formulas, Sibson infimum attainment by the
tilted output distribution, the five equivalent representations of Gaussian $\alpha$-mutual
information, and data-processing monotonicity in signal-to-noise ratio for Milanian, Dytso, and
Cardone, *"$\alpha$-Mutual Information for the Gaussian Noise Channel"* (`arXiv:2604.10922v3`),
proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2604_10922.sibson_partition_pos`,
  `Papers.arxiv_2604_10922.sibson_partition_le_one_of_lt_one`,
  `Papers.arxiv_2604_10922.one_le_sibson_partition_of_one_lt`,
  `Papers.arxiv_2604_10922.sibsonMutualInfo_ofReal_eq_of_withDensity`,
  `Papers.arxiv_2604_10922.sibsonMutualInfo_ofReal_ereal_eq_of_withDensity`,
  `Papers.arxiv_2604_10922.ereal_exp_div_mul_sibsonMutualInfo_ofReal_of_withDensity`:
  Sibson partition bounds and closed-form Sibson $\alpha$-mutual information for Lebesgue-dominated
  Markov kernels on $(\mathbb{R}, \mathbb{R})$.
- `Papers.arxiv_2604_10922.renyiDiv_compProd_awgnKernel_tiltedOutputMeasure`:
  attainment of the Sibson infimum by `tiltedOutputMeasure α P snr`.
- `Papers.arxiv_2604_10922.awgnAlphaMI_ereal_eq_first`,
  `Papers.arxiv_2604_10922.ereal_exp_div_mul_awgnAlphaMI`,
  `Papers.arxiv_2604_10922.awgnAlphaMI_ereal_eq_second`,
  `Papers.arxiv_2604_10922.hasTiltedOutputPDF_of_lt_one`,
  `Papers.arxiv_2604_10922.awgnAlphaMI_lt_top_of_hasTiltedOutputPDF`,
  `Papers.arxiv_2604_10922.hasTiltedOutputPDF_iff_awgnAlphaMI_lt_top`,
  `Papers.arxiv_2604_10922.awgnAlphaMI_eq_ofReal_second`,
  `Papers.arxiv_2604_10922.awgnAlphaMI_toReal_eq_second`,
  `Papers.arxiv_2604_10922.awgnAlphaMI_toReal_eq_norm_rep`,
  `Papers.arxiv_2604_10922.exp_mul_awgnAlphaMI`,
  `Papers.arxiv_2604_10922.exp_div_mul_awgnAlphaMI`,
  `Papers.arxiv_2604_10922.awgnAlphaMI_ereal_eq_diffEntropy_first`,
  `Papers.arxiv_2604_10922.awgnAlphaMI_toReal_eq_diffEntropy_first`,
  `Papers.arxiv_2604_10922.awgnAlphaMI_ereal_eq_diffEntropy_second`,
  `Papers.arxiv_2604_10922.awgnAlphaMI_mono_snr`:
  five equivalent representations of $I_\alpha(\mathsf{X}; \mathrm{snr})$ and monotonicity in
  $\mathrm{snr}$.

## Source correspondence

- `\label{eq:MinimizerAlphaMI}` (`ArXiv_Revision_v2.tex:216-222`) and `\label{app:GaussianAlphaMI}`
  (`ArXiv_Revision_v2.tex:1405-1435`): `sibsonMutualInfo_ofReal_eq_of_withDensity`,
  `sibsonMutualInfo_ofReal_ereal_eq_of_withDensity`,
  `ereal_exp_div_mul_sibsonMutualInfo_ofReal_of_withDensity`,
  `renyiDiv_compProd_awgnKernel_tiltedOutputMeasure`.
- `\label{lemma:GaussianAlphaMI}`,
  `\label{eq:alpha_mi_diff_entropy_Rep_Ver2}` (`ArXiv_Revision_v2.tex:324-349`, `1405-1435`):
  `awgnAlphaMI_ereal_eq_first`, `ereal_exp_div_mul_awgnAlphaMI`,
  `awgnAlphaMI_ereal_eq_second`, `hasTiltedOutputPDF_of_lt_one`,
  `awgnAlphaMI_lt_top_of_hasTiltedOutputPDF`, `hasTiltedOutputPDF_iff_awgnAlphaMI_lt_top`,
  `awgnAlphaMI_eq_ofReal_second`, `awgnAlphaMI_toReal_eq_second`,
  `awgnAlphaMI_toReal_eq_norm_rep`, `exp_mul_awgnAlphaMI`, `exp_div_mul_awgnAlphaMI`,
  `awgnAlphaMI_ereal_eq_diffEntropy_first`, `awgnAlphaMI_toReal_eq_diffEntropy_first`,
  `awgnAlphaMI_ereal_eq_diffEntropy_second`, `awgnAlphaMI_mono_snr`.
-/

public section

namespace Papers.arxiv_2604_10922

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

noncomputable section

/-! ### Lebesgue-Dominated Markov-Kernel Sibson Formula -/

private lemma compProd_eq_withDensity_of_withDensity (P : Measure ℝ) [SFinite P] (κ : Kernel ℝ ℝ)
    [IsSFiniteKernel κ] {f : ℝ → ℝ → ℝ} (hf_meas : Measurable (Function.uncurry f))
    (hκ : ∀ x, κ x = volume.withDensity (fun y ↦ ENNReal.ofReal (f x y))) :
    P ⊗ₘ κ = (P.prod volume).withDensity (fun p : ℝ × ℝ ↦ ENNReal.ofReal (f p.1 p.2)) := by
  have hm : Measurable fun p : ℝ × ℝ ↦ ENNReal.ofReal (f p.1 p.2) :=
    ENNReal.measurable_ofReal.comp hf_meas
  ext s hs
  rw [Measure.compProd_apply hs, withDensity_apply _ hs, ← lintegral_indicator hs,
    lintegral_prod _ (hm.indicator hs).aemeasurable]
  refine lintegral_congr fun x ↦ ?_
  have hsx : MeasurableSet (Prod.mk x ⁻¹' s) := measurable_prodMk_left hs
  rw [hκ x, withDensity_apply _ hsx, ← lintegral_indicator hsx]
  refine lintegral_congr fun y ↦ ?_
  by_cases hxy : (x, y) ∈ s
  · have hxmem : y ∈ Prod.mk x ⁻¹' s := hxy
    rw [Set.indicator_of_mem hxmem, Set.indicator_of_mem hxy]
  · have hxmem : y ∉ Prod.mk x ⁻¹' s := hxy
    rw [Set.indicator_of_notMem hxmem, Set.indicator_of_notMem hxy]

private lemma lintegral_lintegral_withDensity_eq_one (P : Measure ℝ) [IsProbabilityMeasure P]
    (κ : Kernel ℝ ℝ) [IsMarkovKernel κ] {f : ℝ → ℝ → ℝ}
    (hf_meas : Measurable (Function.uncurry f))
    (hκ : ∀ x, κ x = volume.withDensity (fun y ↦ ENNReal.ofReal (f x y))) :
    ∫⁻ y, (∫⁻ x, ENNReal.ofReal (f x y) ∂P) ∂volume = 1 := by
  have hm : Measurable fun p : ℝ × ℝ ↦ ENNReal.ofReal (f p.1 p.2) :=
    ENNReal.measurable_ofReal.comp hf_meas
  rw [← lintegral_prod_symm _ hm.aemeasurable, lintegral_prod _ hm.aemeasurable]
  have hx1 : ∀ x : ℝ, ∫⁻ y, ENNReal.ofReal (f x y) ∂volume = 1 := fun x ↦ by
    have h1 : κ x Set.univ = 1 := measure_univ
    rwa [hκ x, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h1
  simp_rw [hx1]
  simp

/-- Positivity of the Sibson partition integral
$\int (\mathbb{E}[f(X, y)^\alpha])^{1/\alpha}\,dy > 0$ for any Lebesgue-dominated Markov kernel on
$(\mathbb{R}, \mathbb{R})$ and $\alpha > 0$. -/
theorem sibson_partition_pos (P : Measure ℝ) [IsProbabilityMeasure P] (κ : Kernel ℝ ℝ)
    [IsMarkovKernel κ] {f : ℝ → ℝ → ℝ} (hf_meas : Measurable (Function.uncurry f))
    (hκ : ∀ x, κ x = volume.withDensity (fun y ↦ ENNReal.ofReal (f x y))) {α : ℝ}
    (hα0 : 0 < α) :
    0 < ∫⁻ y, (∫⁻ x, ENNReal.ofReal (f x y) ^ α ∂P) ^ (1 / α) ∂volume := by
  have hm : Measurable fun p : ℝ × ℝ ↦ ENNReal.ofReal (f p.1 p.2) :=
    ENNReal.measurable_ofReal.comp hf_meas
  have hmg : Measurable fun y : ℝ ↦ (∫⁻ x, ENNReal.ofReal (f x y) ^ α ∂P) ^ (1 / α) :=
    ((hm.pow_const α).lintegral_prod_left' (μ := P)).pow_const (1 / α)
  rw [pos_iff_ne_zero]
  intro h0
  rw [lintegral_eq_zero_iff hmg] at h0
  have hae1 : (fun y : ℝ ↦ ∫⁻ x, ENNReal.ofReal (f x y) ∂P) =ᵐ[volume] 0 := by
    filter_upwards [h0] with y hy
    have hdiv_pos : 0 < 1 / α := one_div_pos.mpr hα0
    have hy0 : ∫⁻ x, ENNReal.ofReal (f x y) ^ α ∂P = 0 := by
      rcases ENNReal.rpow_eq_zero_iff.mp hy with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact h1
      · linarith
    have hmy : Measurable fun x : ℝ ↦ ENNReal.ofReal (f x y) ^ α :=
      (hm.comp (measurable_id.prodMk measurable_const)).pow_const α
    rw [lintegral_eq_zero_iff hmy] at hy0
    have hmy1 : Measurable fun x : ℝ ↦ ENNReal.ofReal (f x y) :=
      hm.comp (measurable_id.prodMk measurable_const)
    change (∫⁻ x, ENNReal.ofReal (f x y) ∂P) = 0
    rw [lintegral_eq_zero_iff hmy1]
    filter_upwards [hy0] with x hx
    rcases ENNReal.rpow_eq_zero_iff.mp hx with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact h1
    · linarith
  have h1 := lintegral_lintegral_withDensity_eq_one P κ hf_meas hκ
  rw [lintegral_congr_ae hae1] at h1
  simp at h1

/-- Subcritical Sibson partition bound $\int (\mathbb{E}[f(X, y)^\alpha])^{1/\alpha}\,dy \le 1$
for $\alpha \in (0, 1)$. -/
theorem sibson_partition_le_one_of_lt_one (P : Measure ℝ) [IsProbabilityMeasure P]
    (κ : Kernel ℝ ℝ) [IsMarkovKernel κ] {f : ℝ → ℝ → ℝ}
    (hf_meas : Measurable (Function.uncurry f))
    (hκ : ∀ x, κ x = volume.withDensity (fun y ↦ ENNReal.ofReal (f x y))) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) :
    ∫⁻ y, (∫⁻ x, ENNReal.ofReal (f x y) ^ α ∂P) ^ (1 / α) ∂volume ≤ 1 := by
  have hm : Measurable fun p : ℝ × ℝ ↦ ENNReal.ofReal (f p.1 p.2) :=
    ENNReal.measurable_ofReal.comp hf_meas
  have hpq : (1 / α).HolderConjugate (1 / (1 - α)) := by
    rw [Real.holderConjugate_iff]
    refine ⟨one_lt_one_div hα0 hα1, ?_⟩
    field_simp [hα0.ne', (sub_pos.mpr hα1).ne']
    ring
  rw [← lintegral_lintegral_withDensity_eq_one P κ hf_meas hκ]
  refine lintegral_mono fun y ↦ ?_
  have hmy : Measurable fun x : ℝ ↦ ENNReal.ofReal (f x y) ^ α :=
    (hm.comp (measurable_id.prodMk measurable_const)).pow_const α
  have hhold := ENNReal.lintegral_mul_le_Lp_mul_Lq P hpq hmy.aemeasurable aemeasurable_const
    (g := fun _ ↦ (1 : ℝ≥0∞))
  simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const, measure_univ,
    one_div, inv_inv] at hhold
  have hhold' : ∫⁻ x, ENNReal.ofReal (f x y) ^ α ∂P ≤
      (∫⁻ x, (ENNReal.ofReal (f x y) ^ α) ^ α⁻¹ ∂P) ^ α * 1 := by
    simpa [mul_one] using hhold
  calc (∫⁻ x, ENNReal.ofReal (f x y) ^ α ∂P) ^ (1 / α)
      ≤ (((∫⁻ x, (ENNReal.ofReal (f x y) ^ α) ^ α⁻¹ ∂P) ^ α) * 1) ^ (1 / α) :=
        ENNReal.rpow_le_rpow hhold' (one_div_nonneg.mpr hα0.le)
    _ = ∫⁻ x, ENNReal.ofReal (f x y) ∂P := by
        rw [mul_one, ← ENNReal.rpow_mul, one_div, mul_inv_cancel₀ hα0.ne', ENNReal.rpow_one]
        refine lintegral_congr fun x ↦ ?_
        rw [← ENNReal.rpow_mul, mul_inv_cancel₀ hα0.ne', ENNReal.rpow_one]

/-- Supercritical Sibson partition bound $1 \le \int (\mathbb{E}[f(X, y)^\alpha])^{1/\alpha}\,dy$
for $\alpha > 1$. -/
theorem one_le_sibson_partition_of_one_lt (P : Measure ℝ) [IsProbabilityMeasure P]
    (κ : Kernel ℝ ℝ) [IsMarkovKernel κ] {f : ℝ → ℝ → ℝ}
    (hf_meas : Measurable (Function.uncurry f))
    (hκ : ∀ x, κ x = volume.withDensity (fun y ↦ ENNReal.ofReal (f x y))) {α : ℝ}
    (hα1 : 1 < α) :
    1 ≤ ∫⁻ y, (∫⁻ x, ENNReal.ofReal (f x y) ^ α ∂P) ^ (1 / α) ∂volume := by
  have hα0 : 0 < α := zero_lt_one.trans hα1
  have hm : Measurable fun p : ℝ × ℝ ↦ ENNReal.ofReal (f p.1 p.2) :=
    ENNReal.measurable_ofReal.comp hf_meas
  have hpq : α.HolderConjugate (α / (α - 1)) := by
    rw [Real.holderConjugate_iff]
    refine ⟨hα1, ?_⟩
    field_simp [hα0.ne', (sub_pos.mpr hα1).ne']
    ring
  rw [← lintegral_lintegral_withDensity_eq_one P κ hf_meas hκ]
  refine lintegral_mono fun y ↦ ?_
  have hmy : Measurable fun x : ℝ ↦ ENNReal.ofReal (f x y) :=
    hm.comp (measurable_id.prodMk measurable_const)
  have hhold := ENNReal.lintegral_mul_le_Lp_mul_Lq P hpq hmy.aemeasurable aemeasurable_const
    (g := fun _ ↦ (1 : ℝ≥0∞))
  simpa [Pi.mul_apply, mul_one, ENNReal.one_rpow] using hhold

private lemma prod_withDensity_snd (P : Measure ℝ) {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    P.prod (volume.withDensity g) = (P.prod volume).withDensity (fun p : ℝ × ℝ ↦ g p.2) := by
  have hg_snd : Measurable fun p : ℝ × ℝ ↦ g p.2 := hg.comp measurable_snd
  ext s hs
  rw [Measure.prod_apply hs, withDensity_apply _ hs, ← lintegral_indicator hs,
    lintegral_prod _ (hg_snd.indicator hs).aemeasurable]
  refine lintegral_congr fun x ↦ ?_
  rw [withDensity_apply _ (measurable_prodMk_left hs),
    ← lintegral_indicator (measurable_prodMk_left hs)]
  refine lintegral_congr fun y ↦ ?_
  by_cases hxy : (x, y) ∈ s
  · have hm : y ∈ Prod.mk x ⁻¹' s := hxy
    simp [Set.indicator_of_mem hxy, Set.indicator_of_mem hm]
  · have hm : y ∉ Prod.mk x ⁻¹' s := hxy
    simp [Set.indicator_of_notMem hxy, Set.indicator_of_notMem hm]

private lemma rnDeriv_compProd_prod_ae (P Q : Measure ℝ) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (κ : Kernel ℝ ℝ) [IsMarkovKernel κ] {f : ℝ → ℝ → ℝ}
    (hf_meas : Measurable (Function.uncurry f))
    (hκ : ∀ x, κ x = volume.withDensity (fun y ↦ ENNReal.ofReal (f x y))) :
    ∃ (T : Set ℝ), MeasurableSet T ∧ Q.singularPart volume T = 0 ∧ volume Tᶜ = 0 ∧
      ((P ⊗ₘ κ).restrict (Set.univ ×ˢ (T ∩ {y | Q.rnDeriv volume y = 0}))) ⟂ₘ P.prod Q ∧
      P ⊗ₘ κ =
        (P ⊗ₘ κ).restrict (Set.univ ×ˢ (T ∩ {y | Q.rnDeriv volume y = 0})) +
          (P.prod Q).withDensity
            (fun p : ℝ × ℝ ↦
              (T ∩ {y | Q.rnDeriv volume y ≠ 0 ∧ Q.rnDeriv volume y ≠ ∞}).indicator
                (fun y ↦ (Q.rnDeriv volume y)⁻¹) p.2 * ENNReal.ofReal (f p.1 p.2)) := by
  let q : ℝ → ℝ≥0∞ := Q.rnDeriv volume
  let Qs : Measure ℝ := Q.singularPart volume
  have hmq : Measurable q := Measure.measurable_rnDeriv Q volume
  have hmq_snd : Measurable fun p : ℝ × ℝ ↦ q p.2 := hmq.comp measurable_snd
  have hmF : Measurable fun p : ℝ × ℝ ↦ ENNReal.ofReal (f p.1 p.2) :=
    ENNReal.measurable_ofReal.comp hf_meas
  obtain ⟨T, hT, hQsT, hvolTc⟩ := Measure.mutuallySingular_singularPart Q volume
  let Z₀ : Set ℝ := T ∩ {y | q y = 0}
  let G : Set ℝ := T ∩ {y | q y ≠ 0 ∧ q y ≠ ∞}
  have hZ₀ : MeasurableSet Z₀ := hT.inter (measurableSet_eq_fun hmq measurable_const)
  have hG : MeasurableSet G := hT.inter
    ((measurableSet_eq_fun hmq (measurable_const (a := 0))).compl.inter
      (measurableSet_eq_fun hmq (measurable_const (a := ∞))).compl)
  have hQZ₀ : Q Z₀ = 0 := by
    conv_lhs => rw [Q.haveLebesgueDecomposition_add volume]
    rw [add_apply, add_eq_zero]
    refine ⟨measure_mono_null Set.inter_subset_left hQsT, ?_⟩
    rw [withDensity_apply _ hZ₀, setLIntegral_eq_zero_iff hZ₀ hmq]
    exact Eventually.of_forall fun y hy ↦ hy.2
  have hsing : ((P ⊗ₘ κ).restrict (Set.univ ×ˢ Z₀)) ⟂ₘ P.prod Q := by
    refine ⟨(Set.univ ×ˢ Z₀)ᶜ, (MeasurableSet.univ.prod hZ₀).compl, ?_, ?_⟩
    · rw [Measure.restrict_apply (MeasurableSet.univ.prod hZ₀).compl, compl_inter_self,
        measure_empty]
    · rw [compl_compl, Measure.prod_prod, hQZ₀, mul_zero]
  refine ⟨T, hT, hQsT, hvolTc, hsing, ?_⟩
  have hvol_bad : volume (Z₀ ∪ G)ᶜ = 0 := by
    have hsub : (Z₀ ∪ G)ᶜ ⊆ Tᶜ ∪ {y | ¬ q y ≠ ∞} := by
      intro y hy
      simp only [Z₀, G, mem_compl_iff, mem_union, mem_inter_iff, mem_ofPred_eq] at hy ⊢
      push Not at hy ⊢
      by_cases hyT : y ∈ T
      · exact Or.inr (hy.2 hyT (hy.1 hyT))
      · exact Or.inl hyT
    exact measure_mono_null hsub
      (measure_union_null hvolTc (ae_iff.mp (Measure.rnDeriv_ne_top Q volume)))
  have hcomp_bad : (P ⊗ₘ κ) (Set.univ ×ˢ (Z₀ ∪ G)ᶜ) = 0 := by
    rw [compProd_eq_withDensity_of_withDensity P κ hf_meas hκ]
    refine withDensity_absolutelyContinuous _ _ ?_
    rw [Measure.prod_prod, hvol_bad, mul_zero]
  have hdisj : Disjoint (Set.univ ×ˢ Z₀ : Set (ℝ × ℝ)) (Set.univ ×ˢ G) :=
    Set.disjoint_iff.mpr fun ⟨_, _⟩ ⟨⟨_, _, hy0⟩, ⟨_, _, hyn0, _⟩⟩ ↦ hyn0 hy0
  have hwd_eq : (P ⊗ₘ κ).restrict (Set.univ ×ˢ G) =
      (P.prod Q).withDensity (fun p : ℝ × ℝ ↦ G.indicator (fun y ↦ (q y)⁻¹) p.2 *
        ENNReal.ofReal (f p.1 p.2)) := by
    ext E hE
    rw [Measure.restrict_apply hE, compProd_eq_withDensity_of_withDensity P κ hf_meas hκ,
      withDensity_apply _ (hE.inter (MeasurableSet.univ.prod hG)), withDensity_apply _ hE]
    have hQdecomp : P.prod Q = P.prod Qs + (P.prod volume).withDensity (fun p : ℝ × ℝ ↦ q p.2) := by
      conv_lhs => rw [Q.haveLebesgueDecomposition_add volume]
      rw [Measure.prod_add]; congr 1; exact prod_withDensity_snd P hmq
    have hm_ind : Measurable fun p : ℝ × ℝ ↦
        G.indicator (fun y ↦ (q y)⁻¹) p.2 * ENNReal.ofReal (f p.1 p.2) :=
      ((hmq.inv.indicator hG).comp measurable_snd).mul hmF
    rw [hQdecomp, Measure.restrict_add, lintegral_add_measure]
    have hQs_zero : ∫⁻ p in E, G.indicator (fun y ↦ (q y)⁻¹) p.2 * ENNReal.ofReal (f p.1 p.2)
        ∂(P.prod Qs) = 0 := by
      rw [setLIntegral_eq_zero_iff hE hm_ind]
      have hnull : (P.prod Qs) (Set.univ ×ˢ T) = 0 := by rw [Measure.prod_prod, hQsT, mul_zero]
      have hae : ∀ᵐ p ∂(P.prod Qs), p ∉ Set.univ ×ˢ T :=
        ae_iff.mpr (measure_mono_null (fun p hp ↦ Classical.not_not.mp hp) hnull)
      filter_upwards [hae] with p hp _
      have hpG : p.2 ∉ G := fun hmem ↦ hp ⟨trivial, hmem.1⟩
      simp [Set.indicator_of_notMem hpG]
    rw [hQs_zero, zero_add, ← lintegral_indicator hE, lintegral_withDensity_eq_lintegral_mul₀
        hmq_snd.aemeasurable (hm_ind.indicator hE).aemeasurable,
      ← lintegral_indicator (hE.inter (MeasurableSet.univ.prod hG))]
    refine lintegral_congr fun p ↦ ?_
    dsimp only [Pi.mul_apply]
    by_cases hpE : p ∈ E
    · by_cases hpG : p.2 ∈ G
      · have hpEG : p ∈ E ∩ Set.univ ×ˢ G := ⟨hpE, trivial, hpG⟩
        rw [Set.indicator_of_mem hpEG, Set.indicator_of_mem hpE, Set.indicator_of_mem hpG,
          ← mul_assoc, ENNReal.mul_inv_cancel hpG.2.1 hpG.2.2, one_mul]
      · have hpEG : p ∉ E ∩ Set.univ ×ˢ G := fun h ↦ hpG h.2.2
        rw [Set.indicator_of_notMem hpEG, Set.indicator_of_mem hpE, Set.indicator_of_notMem hpG,
          zero_mul, mul_zero]
    · have hpEG : p ∉ E ∩ Set.univ ×ˢ G := fun h ↦ hpE h.1
      rw [Set.indicator_of_notMem hpEG, Set.indicator_of_notMem hpE, mul_zero]
  change P ⊗ₘ κ = (P ⊗ₘ κ).restrict (Set.univ ×ˢ Z₀) +
    (P.prod Q).withDensity (fun p : ℝ × ℝ ↦ G.indicator (fun y ↦ (q y)⁻¹) p.2 *
      ENNReal.ofReal (f p.1 p.2))
  rw [← hwd_eq, ← Measure.restrict_union hdisj (MeasurableSet.univ.prod hG)]
  ext E hE
  have hunion : (Set.univ : Set ℝ) ×ˢ Z₀ ∪ Set.univ ×ˢ G = Set.univ ×ˢ (Z₀ ∪ G) := by
    ext ⟨x, y⟩; simp
  rw [hunion, Measure.restrict_apply hE]
  calc (P ⊗ₘ κ) E
      = (P ⊗ₘ κ) (E ∩ Set.univ ×ˢ (Z₀ ∪ G)) + (P ⊗ₘ κ) (E \ Set.univ ×ˢ (Z₀ ∪ G)) :=
        (measure_inter_add_sdiff E (MeasurableSet.univ.prod (hZ₀.union hG))).symm
    _ = (P ⊗ₘ κ) (E ∩ Set.univ ×ˢ (Z₀ ∪ G)) := by
        have h0 : (P ⊗ₘ κ) (E \ Set.univ ×ˢ (Z₀ ∪ G)) = 0 := by
          refine measure_mono_null ?_ hcomp_bad
          exact fun p hp ↦ ⟨trivial, fun h ↦ hp.2 ⟨trivial, h⟩⟩
        rw [h0, add_zero]

private lemma hellingerIntegral_compProd_prod_eq_lintegral (P Q : Measure ℝ)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (κ : Kernel ℝ ℝ) [IsMarkovKernel κ]
    {f : ℝ → ℝ → ℝ} (hf_meas : Measurable (Function.uncurry f))
    (hκ : ∀ x, κ x = volume.withDensity (fun y ↦ ENNReal.ofReal (f x y))) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α ≠ 1) (hcond : α ≤ 1 ∨ P ⊗ₘ κ ≪ P.prod Q) :
    (1 < α → ∀ᵐ y ∂volume, Q.rnDeriv volume y = 0 →
      (∫⁻ x, ENNReal.ofReal (f x y) ^ α ∂P) ^ (1 / α) = 0) ∧
    hellingerIntegral α (P ⊗ₘ κ) (P.prod Q) =
      ∫⁻ y, (∫⁻ x, ENNReal.ofReal (f x y) ^ α ∂P) * Q.rnDeriv volume y ^ (1 - α) ∂volume := by
  let q : ℝ → ℝ≥0∞ := Q.rnDeriv volume
  have hmq : Measurable q := Measure.measurable_rnDeriv Q volume
  have hmq_snd : Measurable fun p : ℝ × ℝ ↦ q p.2 := hmq.comp measurable_snd
  have hmF : Measurable fun p : ℝ × ℝ ↦ ENNReal.ofReal (f p.1 p.2) :=
    ENNReal.measurable_ofReal.comp hf_meas
  obtain ⟨T, hT, hQsT, hvolTc, hsing, hdecomp⟩ := rnDeriv_compProd_prod_ae P Q κ hf_meas hκ
  let Z₀ : Set ℝ := T ∩ {y | q y = 0}
  let G : Set ℝ := T ∩ {y | q y ≠ 0 ∧ q y ≠ ∞}
  let r : ℝ × ℝ → ℝ≥0∞ :=
    fun p ↦ G.indicator (fun y ↦ (q y)⁻¹) p.2 * ENNReal.ofReal (f p.1 p.2)
  have hZ₀ : MeasurableSet Z₀ := hT.inter (measurableSet_eq_fun hmq measurable_const)
  have hG : MeasurableSet G := hT.inter
    ((measurableSet_eq_fun hmq (measurable_const (a := 0))).compl.inter
      (measurableSet_eq_fun hmq (measurable_const (a := ∞))).compl)
  have hmr : Measurable r := ((hmq.inv.indicator hG).comp measurable_snd).mul hmF
  have : IsFiniteMeasure ((P.prod Q).withDensity r) := ⟨by
    have hle : ((P.prod Q).withDensity r) Set.univ ≤ (P ⊗ₘ κ) Set.univ := by
      rw [hdecomp, add_apply]; exact le_add_self
    exact hle.trans_lt (by simp)⟩
  have hrn : (P ⊗ₘ κ).rnDeriv (P.prod Q) =ᵐ[P.prod Q] r := by
    have h1 : ((P.prod Q).withDensity r + (P ⊗ₘ κ).restrict (Set.univ ×ˢ Z₀)).rnDeriv (P.prod Q)
        =ᵐ[P.prod Q] ((P.prod Q).withDensity r).rnDeriv (P.prod Q) :=
      Measure.rnDeriv_add_of_mutuallySingular _ _ _ hsing
    have h2 : (P ⊗ₘ κ) = (P.prod Q).withDensity r + (P ⊗ₘ κ).restrict (Set.univ ×ˢ Z₀) := by
      rw [add_comm]; exact hdecomp
    rw [← h2] at h1
    exact h1.trans (Measure.rnDeriv_withDensity (P.prod Q) hmr)
  have hae_gt : 1 < α → ∀ᵐ y ∂volume, q y = 0 →
      (∫⁻ x, ENNReal.ofReal (f x y) ^ α ∂P) ^ (1 / α) = 0 := by
    intro hα1'
    have hac : P ⊗ₘ κ ≪ P.prod Q := hcond.resolve_left (not_le.mpr hα1')
    have hQZ₀ : (P.prod Q) (Set.univ ×ˢ Z₀) = 0 := by
      have h1 : Q Z₀ = 0 := by
        conv_lhs => rw [Q.haveLebesgueDecomposition_add volume]
        rw [add_apply, add_eq_zero]
        refine ⟨measure_mono_null Set.inter_subset_left hQsT, ?_⟩
        rw [withDensity_apply _ hZ₀, setLIntegral_eq_zero_iff hZ₀ hmq]
        exact Eventually.of_forall fun y hy ↦ hy.2
      rw [Measure.prod_prod, h1, mul_zero]
    have hPKZ₀ : (P ⊗ₘ κ) (Set.univ ×ˢ Z₀) = 0 := hac hQZ₀
    rw [compProd_eq_withDensity_of_withDensity P κ hf_meas hκ,
      withDensity_apply _ (MeasurableSet.univ.prod hZ₀),
      ← Measure.prod_restrict, lintegral_prod_symm _ hmF.aemeasurable,
      Measure.restrict_univ,
      setLIntegral_eq_zero_iff hZ₀ (hmF.lintegral_prod_left' (μ := P))] at hPKZ₀
    filter_upwards [hPKZ₀, ae_iff.mpr (show volume {y : ℝ | ¬ y ∈ T} = 0 from hvolTc)]
      with y hyZ₀ hyT hqy0
    have hy0 : ∫⁻ x, ENNReal.ofReal (f x y) ∂P = 0 := hyZ₀ ⟨hyT, hqy0⟩
    have hmy : Measurable fun x : ℝ ↦ ENNReal.ofReal (f x y) :=
      hmF.comp (measurable_id.prodMk measurable_const)
    rw [lintegral_eq_zero_iff hmy] at hy0
    have hyα : ∫⁻ x, ENNReal.ofReal (f x y) ^ α ∂P = 0 := by
      rw [lintegral_eq_zero_iff (hmy.pow_const α)]
      filter_upwards [hy0] with x hx
      simp only [Pi.zero_apply] at hx ⊢
      rw [hx, ENNReal.zero_rpow_of_pos hα0]
    rw [hyα, ENNReal.zero_rpow_of_pos (one_div_pos.mpr hα0)]
  refine ⟨hae_gt, ?_⟩
  have hhell : hellingerIntegral α (P ⊗ₘ κ) (P.prod Q) = ∫⁻ p, r p ^ α ∂(P.prod Q) := by
    have h1 : hellingerIntegral α (P ⊗ₘ κ) (P.prod Q) =
        ∫⁻ p, (P ⊗ₘ κ).rnDeriv (P.prod Q) p ^ α ∂(P.prod Q) := by
      rcases le_or_gt α 1 with hle | hgt
      · exact hellingerIntegral_of_pos_of_le_one hα0 hle _ _
      · exact hellingerIntegral_of_one_lt_of_ac hgt (hcond.resolve_left (not_le.mpr hgt))
    rw [h1]; exact lintegral_congr_ae (hrn.mono fun p hp ↦ by dsimp only; rw [hp])
  rw [hhell]
  have hQdecomp : P.prod Q = P.prod (Q.singularPart volume) +
      (P.prod volume).withDensity (fun p : ℝ × ℝ ↦ q p.2) := by
    conv_lhs => rw [Q.haveLebesgueDecomposition_add volume]
    rw [Measure.prod_add]; congr 1; exact prod_withDensity_snd P hmq
  rw [hQdecomp, lintegral_add_measure]
  have hQs0 : ∫⁻ p, r p ^ α ∂(P.prod (Q.singularPart volume)) = 0 := by
    rw [lintegral_eq_zero_iff (hmr.pow_const α)]
    have hnull : (P.prod (Q.singularPart volume)) (Set.univ ×ˢ T) = 0 := by
      rw [Measure.prod_prod, hQsT, mul_zero]
    have hae : ∀ᵐ p ∂(P.prod (Q.singularPart volume)), p ∉ Set.univ ×ˢ T :=
      ae_iff.mpr (measure_mono_null (fun p hp ↦ Classical.not_not.mp hp) hnull)
    filter_upwards [hae] with p hp
    have hpG : p.2 ∉ G := fun hmem ↦ hp ⟨trivial, hmem.1⟩
    simp [r, Set.indicator_of_notMem hpG, ENNReal.zero_rpow_of_pos hα0]
  rw [hQs0, zero_add,
    lintegral_withDensity_eq_lintegral_mul₀ hmq_snd.aemeasurable (hmr.pow_const α).aemeasurable,
    lintegral_prod_symm _ (hmq_snd.mul (hmr.pow_const α)).aemeasurable]
  have hae_vol : ∀ᵐ y ∂volume, y ∈ T ∧ q y ≠ ∞ ∧
      (1 < α → q y = 0 → (∫⁻ x, ENNReal.ofReal (f x y) ^ α ∂P) ^ (1 / α) = 0) := by
    filter_upwards [ae_iff.mpr (show volume {y : ℝ | ¬ y ∈ T} = 0 from hvolTc),
      Measure.rnDeriv_ne_top Q volume,
      if hgt : 1 < α then (hae_gt hgt).mono fun y hy _ ↦ hy
      else Eventually.of_forall fun _ h ↦ absurd h hgt] with y h1 h2 h3
    exact ⟨h1, h2, h3⟩
  refine lintegral_congr_ae (hae_vol.mono fun y ⟨hyT, hqtop, hgt0⟩ ↦ ?_)
  dsimp only [Pi.mul_apply, r]
  by_cases hq0 : q y = 0
  · have hyG : y ∉ G := fun h ↦ h.2.1 hq0
    change ∫⁻ x, q y * (G.indicator (fun z ↦ (q z)⁻¹) y * ENNReal.ofReal (f x y)) ^ α ∂P =
      (∫⁻ x, ENNReal.ofReal (f x y) ^ α ∂P) * q y ^ (1 - α)
    simp only [Set.indicator_of_notMem hyG, zero_mul, ENNReal.zero_rpow_of_pos hα0, mul_zero,
      lintegral_zero, hq0]
    rcases lt_or_gt_of_ne hα1 with hlt | hgt
    · rw [ENNReal.zero_rpow_of_pos (sub_pos.mpr hlt), mul_zero]
    · have hg0 := hgt0 hgt hq0
      have hI0 : ∫⁻ x, ENNReal.ofReal (f x y) ^ α ∂P = 0 := by
        rcases ENNReal.rpow_eq_zero_iff.mp hg0 with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact h1
        · linarith [one_div_pos.mpr hα0]
      rw [hI0, zero_mul]
  · have hyG : y ∈ G := ⟨hyT, hq0, hqtop⟩
    have hpt : ∀ x : ℝ,
        q y * (G.indicator (fun z ↦ (q z)⁻¹) y * ENNReal.ofReal (f x y)) ^ α =
          ENNReal.ofReal (f x y) ^ α * q y ^ (1 - α) := fun x ↦ by
      rw [Set.indicator_of_mem hyG, ENNReal.mul_rpow_of_nonneg _ _ hα0.le,
        ENNReal.inv_rpow, ← ENNReal.rpow_neg]
      calc q y * ((q y) ^ (-α) * ENNReal.ofReal (f x y) ^ α)
          = ENNReal.ofReal (f x y) ^ α * (q y ^ (1 : ℝ) * q y ^ (-α)) := by
            rw [ENNReal.rpow_one]; ring
        _ = ENNReal.ofReal (f x y) ^ α * q y ^ (1 - α) := by
            rw [← ENNReal.rpow_add _ _ hq0 hqtop, sub_eq_add_neg]
    simp_rw [hpt]
    exact lintegral_mul_const _
      ((hmF.comp (measurable_id.prodMk measurable_const)).pow_const α)

private lemma renyiDiv_compProd_tilted_eq (P : Measure ℝ) [IsProbabilityMeasure P]
    (κ : Kernel ℝ ℝ) [IsMarkovKernel κ] {f : ℝ → ℝ → ℝ}
    (hf_meas : Measurable (Function.uncurry f))
    (hκ : ∀ x, κ x = volume.withDensity (fun y ↦ ENNReal.ofReal (f x y))) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α ≠ 1)
    (hZtop : (∫⁻ y, (∫⁻ x, ENNReal.ofReal (f x y) ^ α ∂P) ^ (1 / α) ∂volume) ≠ ∞) :
    let g : ℝ → ℝ≥0∞ := fun y ↦ (∫⁻ x, ENNReal.ofReal (f x y) ^ α ∂P) ^ (1 / α)
    let Z : ℝ≥0∞ := ∫⁻ y, g y ∂volume
    let Qstar : Measure ℝ := volume.withDensity (fun y ↦ g y * Z⁻¹)
    IsProbabilityMeasure Qstar ∧
      renyiDiv (ENNReal.ofReal α) (P ⊗ₘ κ) (P.prod Qstar) =
        (((α / (α - 1)) : ℝ) * ENNReal.log Z).toENNReal := by
  intro g Z Qstar
  have hmF : Measurable fun p : ℝ × ℝ ↦ ENNReal.ofReal (f p.1 p.2) :=
    ENNReal.measurable_ofReal.comp hf_meas
  have hmg : Measurable g := ((hmF.pow_const α).lintegral_prod_left' (μ := P)).pow_const (1 / α)
  have hZ0 : Z ≠ 0 := (sibson_partition_pos P κ hf_meas hκ hα0).ne'
  have hQprob : IsProbabilityMeasure Qstar := ⟨by
    dsimp [Qstar]
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      lintegral_mul_const _ hmg, ENNReal.mul_inv_cancel hZ0 hZtop]⟩
  let _ : IsProbabilityMeasure Qstar := hQprob
  have hac_gt : α ≤ 1 ∨ P ⊗ₘ κ ≪ P.prod Qstar := by
    rcases le_or_gt α 1 with hle | hgt
    · exact Or.inl hle
    · refine Or.inr (Measure.AbsolutelyContinuous.mk fun E hE hQE ↦ ?_)
      have hprod_wd : P.prod Qstar = (P.prod volume).withDensity (fun p : ℝ × ℝ ↦ g p.2 * Z⁻¹) :=
        prod_withDensity_snd P (hmg.mul_const Z⁻¹)
      have hm_gz : Measurable fun p : ℝ × ℝ ↦ g p.2 * Z⁻¹ := (hmg.mul_const Z⁻¹).comp measurable_snd
      rw [hprod_wd, withDensity_apply _ hE, setLIntegral_eq_zero_iff hE hm_gz] at hQE
      let S₀ : Set ℝ := {y | g y = 0}
      have hS₀ : MeasurableSet S₀ := measurableSet_eq_fun hmg measurable_const
      have hE1 : (P ⊗ₘ κ) (E ∩ Set.univ ×ˢ S₀) = 0 := by
        refine measure_mono_null Set.inter_subset_right ?_
        rw [compProd_eq_withDensity_of_withDensity P κ hf_meas hκ,
          withDensity_apply _ (MeasurableSet.univ.prod hS₀), ← Measure.prod_restrict,
          lintegral_prod_symm _ hmF.aemeasurable, Measure.restrict_univ,
          setLIntegral_eq_zero_iff hS₀ (hmF.lintegral_prod_left' (μ := P))]
        refine Eventually.of_forall fun y hy ↦ ?_
        have hyα : ∫⁻ x, ENNReal.ofReal (f x y) ^ α ∂P = 0 := by
          rcases ENNReal.rpow_eq_zero_iff.mp (show g y = 0 from hy) with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact h1
          · linarith [one_div_pos.mpr hα0]
        have hmy : Measurable fun x : ℝ ↦ ENNReal.ofReal (f x y) :=
          hmF.comp (measurable_id.prodMk measurable_const)
        rw [lintegral_eq_zero_iff (hmy.pow_const α)] at hyα
        rw [lintegral_eq_zero_iff hmy]
        filter_upwards [hyα] with x hx
        rcases ENNReal.rpow_eq_zero_iff.mp hx with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact h1
        · linarith
      have hE2 : (P ⊗ₘ κ) (E \ Set.univ ×ˢ S₀) = 0 := by
        rw [compProd_eq_withDensity_of_withDensity P κ hf_meas hκ]
        refine withDensity_absolutelyContinuous _ _ ?_
        have hinv0 : Z⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr hZtop
        refine measure_mono_null ?_ (ae_iff.mp hQE)
        exact fun p hp h ↦ hp.2 ⟨trivial, (mul_eq_zero.mp (h hp.1)).resolve_right hinv0⟩
      rw [← measure_inter_add_sdiff E (MeasurableSet.univ.prod hS₀), hE1, hE2, add_zero]
  have hhell : hellingerIntegral α (P ⊗ₘ κ) (P.prod Qstar) = Z ^ α := by
    rw [(hellingerIntegral_compProd_prod_eq_lintegral P Qstar κ hf_meas hκ hα0 hα1 hac_gt).2]
    have hrn : Qstar.rnDeriv volume =ᵐ[volume] fun y ↦ g y * Z⁻¹ :=
      Measure.rnDeriv_withDensity volume (hmg.mul_const Z⁻¹)
    have hgtop : ∀ᵐ y ∂volume, g y ≠ ∞ := (ae_lt_top hmg hZtop).mono fun _ h ↦ h.ne
    have hcongr : (fun y ↦ (∫⁻ x, ENNReal.ofReal (f x y) ^ α ∂P) *
        Qstar.rnDeriv volume y ^ (1 - α)) =ᵐ[volume] fun y ↦ g y * Z ^ (α - 1) := by
      filter_upwards [hrn, hgtop] with y hy hg_fin
      rw [hy]
      have hgα : ∫⁻ x, ENNReal.ofReal (f x y) ^ α ∂P = g y ^ α := by
        dsimp [g]; rw [← ENNReal.rpow_mul, one_div_mul_cancel hα0.ne', ENNReal.rpow_one]
      rw [hgα]
      by_cases hg0 : g y = 0
      · simp [hg0, ENNReal.zero_rpow_of_pos hα0]
      · have hZinv0 : Z⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr hZtop
        have hZinvtop : Z⁻¹ ≠ ∞ := ENNReal.inv_ne_top.mpr hZ0
        have hrpow_mul : (g y * Z⁻¹) ^ (1 - α) = g y ^ (1 - α) * (Z⁻¹) ^ (1 - α) := by
          rw [← ENNReal.ofReal_toReal hg_fin, ← ENNReal.ofReal_toReal hZinvtop,
            ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
          have hpos1 : 0 < (g y).toReal := ENNReal.toReal_pos hg0 hg_fin
          have hpos2 : 0 < (Z⁻¹).toReal := ENNReal.toReal_pos hZinv0 hZinvtop
          rw [ENNReal.ofReal_rpow_of_pos (mul_pos hpos1 hpos2), ENNReal.ofReal_rpow_of_pos hpos1,
            ENNReal.ofReal_rpow_of_pos hpos2,
            ← ENNReal.ofReal_mul (Real.rpow_pos_of_pos hpos1 _).le,
            Real.mul_rpow hpos1.le hpos2.le]
        rw [hrpow_mul, ← mul_assoc, ← ENNReal.rpow_add _ _ hg0 hg_fin, add_sub_cancel,
          ENNReal.rpow_one, ENNReal.inv_rpow, ← ENNReal.rpow_neg, neg_sub]
    rw [lintegral_congr_ae hcongr, lintegral_mul_const _ hmg]
    change Z * Z ^ (α - 1) = Z ^ α
    conv_lhs => lhs; rw [← ENNReal.rpow_one Z]
    rw [← ENNReal.rpow_add _ _ hZ0 hZtop, add_sub_cancel]
  refine ⟨hQprob, ?_⟩
  rw [renyiDiv_ofReal hα0 hα1, hhell, ENNReal.log_rpow, ENNReal.log_pos_real hZ0 hZtop]
  norm_cast; congr 1; field_simp [(sub_ne_zero.mpr hα1)]

/-- Closed-form Sibson $\alpha$-mutual information for any Lebesgue-dominated Markov kernel
$\kappa(x, dy) = f(x, y)\,dy$ on $(\mathbb{R}, \mathbb{R})$ and $\alpha \in (0, 1) \cup
(1, \infty)$. -/
theorem sibsonMutualInfo_ofReal_eq_of_withDensity (P : Measure ℝ) [IsProbabilityMeasure P]
    (κ : Kernel ℝ ℝ) [IsMarkovKernel κ] {f : ℝ → ℝ → ℝ}
    (hf_meas : Measurable (Function.uncurry f))
    (hκ : ∀ x, κ x = volume.withDensity (fun y ↦ ENNReal.ofReal (f x y))) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α ≠ 1) :
    sibsonMutualInfo (ENNReal.ofReal α) P κ =
      (((α / (α - 1)) : ℝ) *
        ENNReal.log (∫⁻ y, (∫⁻ x, ENNReal.ofReal (f x y) ^ α ∂P) ^ (1 / α) ∂volume)).toENNReal := by
  let g : ℝ → ℝ≥0∞ := fun y ↦ (∫⁻ x, ENNReal.ofReal (f x y) ^ α ∂P) ^ (1 / α)
  let Z : ℝ≥0∞ := ∫⁻ y, g y ∂volume
  have hmF : Measurable fun p : ℝ × ℝ ↦ ENNReal.ofReal (f p.1 p.2) :=
    ENNReal.measurable_ofReal.comp hf_meas
  have hmg : Measurable g := ((hmF.pow_const α).lintegral_prod_left' (μ := P)).pow_const (1 / α)
  have hZ0 : 0 < Z := sibson_partition_pos P κ hf_meas hκ hα0
  rcases lt_or_gt_of_ne hα1 with hlt | hgt
  · have hZle1 : Z ≤ 1 := sibson_partition_le_one_of_lt_one P κ hf_meas hκ hα0 hlt
    have hZtop : Z ≠ ∞ := (hZle1.trans_lt ENNReal.one_lt_top).ne
    obtain ⟨hQprob, hQeq⟩ := renyiDiv_compProd_tilted_eq P κ hf_meas hκ hα0 hα1 hZtop
    refine le_antisymm ?_ ?_
    · let _ : IsProbabilityMeasure (volume.withDensity fun y ↦ g y * Z⁻¹) := hQprob
      exact (sibsonMutualInfo_le_of_isProbabilityMeasure _ P κ _).trans_eq hQeq
    · rw [sibsonMutualInfo_def]
      refine le_sInf ?_
      rintro _ ⟨Q, hQ, rfl⟩
      let _ : IsProbabilityMeasure Q := hQ
      dsimp only
      have hhell_le : hellingerIntegral α (P ⊗ₘ κ) (P.prod Q) ≤ Z ^ α := by
        rw [(hellingerIntegral_compProd_prod_eq_lintegral P Q κ hf_meas hκ hα0 hα1
          (Or.inl hlt.le)).2]
        have hpq : (1 / α).HolderConjugate (1 / (1 - α)) := by
          rw [Real.holderConjugate_iff]
          refine ⟨one_lt_one_div hα0 hlt, ?_⟩
          field_simp [hα0.ne', (sub_pos.mpr hlt).ne']; ring
        have hmq : Measurable (Q.rnDeriv volume) := Measure.measurable_rnDeriv Q volume
        have hhold := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hpq
          ((hmF.pow_const α).lintegral_prod_left' (μ := P)).aemeasurable
          (hmq.pow_const (1 - α)).aemeasurable
        simp only [Pi.mul_apply, one_div, inv_inv] at hhold
        have hhold' : ∫⁻ y, (∫⁻ x, ENNReal.ofReal (f x y) ^ α ∂P) *
              Q.rnDeriv volume y ^ (1 - α) ∂volume ≤
            (∫⁻ y, (∫⁻ x, ENNReal.ofReal (f x y) ^ α ∂P) ^ α⁻¹ ∂volume) ^ α *
              (∫⁻ y, (Q.rnDeriv volume y ^ (1 - α)) ^ (1 - α)⁻¹ ∂volume) ^ (1 - α) := hhold
        refine hhold'.trans ?_
        have h1 : ∫⁻ y, (∫⁻ x, ENNReal.ofReal (f x y) ^ α ∂P) ^ α⁻¹ ∂volume = Z := by
          simp_rw [← one_div]; rfl
        have h2 : ∫⁻ y, (Q.rnDeriv volume y ^ (1 - α)) ^ (1 - α)⁻¹ ∂volume ≤ 1 := by
          have hsub : 0 < 1 - α := sub_pos.mpr hlt
          have hcongr : ∀ y, (Q.rnDeriv volume y ^ (1 - α)) ^ (1 - α)⁻¹ = Q.rnDeriv volume y :=
            fun y ↦ by rw [← ENNReal.rpow_mul, mul_inv_cancel₀ hsub.ne', ENNReal.rpow_one]
          simp_rw [hcongr]
          exact (Measure.lintegral_rnDeriv_le (μ := Q) (ν := volume)).trans_eq measure_univ
        rw [h1]
        calc Z ^ α * (∫⁻ y, (Q.rnDeriv volume y ^ (1 - α)) ^ (1 - α)⁻¹ ∂volume) ^ (1 - α)
            ≤ Z ^ α * 1 ^ (1 - α) :=
              mul_le_mul_right (ENNReal.rpow_le_rpow h2 (sub_nonneg.mpr hlt.le)) _
          _ = Z ^ α := by rw [ENNReal.one_rpow, mul_one]
      rw [renyiDiv_ofReal hα0 hα1]
      refine EReal.toENNReal_le_toENNReal ?_
      have hlog_le : ENNReal.log (hellingerIntegral α (P ⊗ₘ κ) (P.prod Q)) ≤
          (α : EReal) * ENNReal.log Z := by
        rw [← ENNReal.log_rpow]; exact ENNReal.log_monotone hhell_le
      have hinv_neg : (α - 1)⁻¹ < 0 := inv_lt_zero.mpr (sub_neg.mpr hlt)
      have hmul : (((α - 1)⁻¹ : ℝ) : EReal) * ((α : EReal) * ENNReal.log Z) ≤
          (((α - 1)⁻¹ : ℝ) : EReal) * ENNReal.log (hellingerIntegral α (P ⊗ₘ κ) (P.prod Q)) := by
        rw [mul_comm (((α - 1)⁻¹ : ℝ) : EReal), mul_comm (((α - 1)⁻¹ : ℝ) : EReal)]
        exact EReal.mul_le_mul_of_nonpos_right hlog_le (EReal.coe_nonpos.mpr hinv_neg.le)
      refine (le_of_eq ?_).trans hmul
      rw [ENNReal.log_pos_real hZ0.ne' hZtop]; norm_cast; ring
  · refine le_antisymm ?_ ?_
    · by_cases hZtop : Z = ∞
      · have hpos : (0 : EReal) < ((α / (α - 1) : ℝ) : EReal) :=
          EReal.coe_pos.mpr (div_pos hα0 (sub_pos.mpr hgt))
        change _ ≤ (((α / (α - 1) : ℝ) : EReal) * ENNReal.log Z).toENNReal
        rw [hZtop, ENNReal.log_top, EReal.mul_top_of_pos hpos, EReal.toENNReal_top]
        exact le_top
      · obtain ⟨hQprob, hQeq⟩ := renyiDiv_compProd_tilted_eq P κ hf_meas hκ hα0 hα1 hZtop
        let _ : IsProbabilityMeasure (volume.withDensity fun y ↦ g y * Z⁻¹) := hQprob
        exact (sibsonMutualInfo_le_of_isProbabilityMeasure _ P κ _).trans_eq hQeq
    · rw [sibsonMutualInfo_def]
      refine le_sInf ?_
      rintro _ ⟨Q, hQ, rfl⟩
      let _ : IsProbabilityMeasure Q := hQ
      dsimp only
      have hhell_ge : Z ^ α ≤ hellingerIntegral α (P ⊗ₘ κ) (P.prod Q) := by
        by_cases hac : P ⊗ₘ κ ≪ P.prod Q
        · obtain ⟨hae0, hhell_eq⟩ :=
            hellingerIntegral_compProd_prod_eq_lintegral P Q κ hf_meas hκ hα0 hα1 (Or.inr hac)
          rw [hhell_eq]
          let q : ℝ → ℝ≥0∞ := Q.rnDeriv volume
          have hmq : Measurable q := Measure.measurable_rnDeriv Q volume
          let u : ℝ → ℝ≥0∞ :=
            {y | q y ≠ 0}.indicator (fun y ↦ g y * q y ^ ((1 - α) / α))
          let v : ℝ → ℝ≥0∞ := fun y ↦ q y ^ ((α - 1) / α)
          have hmu : Measurable u :=
            (hmg.mul (hmq.pow_const ((1 - α) / α))).indicator
              (measurableSet_eq_fun hmq measurable_const).compl
          have hmv : Measurable v := hmq.pow_const ((α - 1) / α)
          have hpq : α.HolderConjugate (α / (α - 1)) := by
            rw [Real.holderConjugate_iff]
            refine ⟨hgt, ?_⟩
            field_simp [hα0.ne', (sub_pos.mpr hgt).ne']; ring
          have hgle : g ≤ᵐ[volume] u * v := by
            filter_upwards [hae0 hgt, Measure.rnDeriv_ne_top Q volume] with y hy0 hqtop
            dsimp [u, v, g]
            by_cases hq0 : q y = 0
            · rw [hy0 hq0]; exact zero_le
            · have hmem : y ∈ {z | q z ≠ 0} := hq0
              rw [Set.indicator_of_mem hmem, mul_assoc, ← ENNReal.rpow_add _ _ hq0 hqtop]
              have hexp : (1 - α) / α + (α - 1) / α = 0 := by ring
              rw [hexp, ENNReal.rpow_zero, mul_one]
          have hZ_le : Z ≤ (∫⁻ y, u y ^ α ∂volume) ^ (1 / α) := by
            calc Z = ∫⁻ y, g y ∂volume := rfl
              _ ≤ ∫⁻ y, (u * v) y ∂volume := lintegral_mono_ae hgle
              _ ≤ (∫⁻ y, u y ^ α ∂volume) ^ (1 / α) *
                    (∫⁻ y, v y ^ (α / (α - 1)) ∂volume) ^ (1 / (α / (α - 1))) :=
                  ENNReal.lintegral_mul_le_Lp_mul_Lq volume hpq hmu.aemeasurable hmv.aemeasurable
              _ ≤ (∫⁻ y, u y ^ α ∂volume) ^ (1 / α) * 1 := by
                  refine mul_le_mul_right ?_ _
                  have hv : ∀ y, v y ^ (α / (α - 1)) = q y := fun y ↦ by
                    dsimp [v]
                    rw [← ENNReal.rpow_mul,
                      show (α - 1) / α * (α / (α - 1)) = 1 by
                        field_simp [hα0.ne', (sub_pos.mpr hgt).ne'],
                      ENNReal.rpow_one]
                  simp_rw [hv]
                  have hqle : ∫⁻ y, q y ∂volume ≤ 1 :=
                    (Measure.lintegral_rnDeriv_le (μ := Q) (ν := volume)).trans_eq measure_univ
                  exact (ENNReal.rpow_le_rpow hqle (by positivity)).trans_eq (ENNReal.one_rpow _)
              _ = (∫⁻ y, u y ^ α ∂volume) ^ (1 / α) := mul_one _
          have huα : ∀ᵐ y ∂volume,
              u y ^ α ≤ (∫⁻ x, ENNReal.ofReal (f x y) ^ α ∂P) * q y ^ (1 - α) := by
            filter_upwards [Measure.rnDeriv_ne_top Q volume] with y hqtop
            dsimp [u]
            by_cases hq0 : q y = 0
            · have hnot : y ∉ {z | q z ≠ 0} := fun h ↦ h hq0
              simp [Set.indicator_of_notMem hnot, ENNReal.zero_rpow_of_pos hα0]
            · have hmem : y ∈ {z | q z ≠ 0} := hq0
              rw [Set.indicator_of_mem hmem, ENNReal.mul_rpow_of_nonneg _ _ hα0.le]
              have hgα : g y ^ α = ∫⁻ x, ENNReal.ofReal (f x y) ^ α ∂P := by
                dsimp [g]
                rw [← ENNReal.rpow_mul, one_div_mul_cancel hα0.ne', ENNReal.rpow_one]
              have hqr : (q y ^ ((1 - α) / α)) ^ α = q y ^ (1 - α) := by
                have hqp : 0 < (q y).toReal := ENNReal.toReal_pos hq0 hqtop
                calc (q y ^ ((1 - α) / α)) ^ α
                    = (ENNReal.ofReal (q y).toReal ^ ((1 - α) / α)) ^ α := by
                      rw [ENNReal.ofReal_toReal hqtop]
                  _ = ENNReal.ofReal ((q y).toReal ^ (1 - α)) := by
                      rw [ENNReal.ofReal_rpow_of_pos hqp,
                        ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hqp _),
                        ← Real.rpow_mul hqp.le, div_mul_cancel₀ _ hα0.ne']
                  _ = q y ^ (1 - α) := by
                      rw [← ENNReal.ofReal_rpow_of_pos hqp, ENNReal.ofReal_toReal hqtop]
              rw [hgα, hqr]
          calc Z ^ α ≤ ((∫⁻ y, u y ^ α ∂volume) ^ (1 / α)) ^ α :=
                ENNReal.rpow_le_rpow hZ_le hα0.le
            _ = ∫⁻ y, u y ^ α ∂volume := by
                rw [← ENNReal.rpow_mul, one_div_mul_cancel hα0.ne', ENNReal.rpow_one]
            _ ≤ ∫⁻ y, (∫⁻ x, ENNReal.ofReal (f x y) ^ α ∂P) * q y ^ (1 - α) ∂volume :=
                lintegral_mono_ae huα
        · rw [hellingerIntegral_of_one_lt_of_not_ac hgt hac]
          exact le_top
      rw [renyiDiv_ofReal hα0 hα1]
      refine EReal.toENNReal_le_toENNReal ?_
      have hlog_ge : (α : EReal) * ENNReal.log Z ≤
          ENNReal.log (hellingerIntegral α (P ⊗ₘ κ) (P.prod Q)) := by
        rw [← ENNReal.log_rpow]
        exact ENNReal.log_monotone hhell_ge
      have hinv_pos : 0 < (α - 1)⁻¹ := inv_pos.mpr (sub_pos.mpr hgt)
      have hmul : (((α - 1)⁻¹ : ℝ) : EReal) * ((α : EReal) * ENNReal.log Z) ≤
          (((α - 1)⁻¹ : ℝ) : EReal) * ENNReal.log (hellingerIntegral α (P ⊗ₘ κ) (P.prod Q)) :=
        mul_le_mul_of_nonneg_left hlog_ge (EReal.coe_nonneg.mpr hinv_pos.le)
      refine (le_of_eq ?_).trans hmul
      by_cases hZtop : Z = ∞
      · have hp1 : (0 : EReal) < ((α / (α - 1) : ℝ) : EReal) :=
          EReal.coe_pos.mpr (div_pos hα0 (sub_pos.mpr hgt))
        have hp2 : (0 : EReal) < (α : EReal) := EReal.coe_pos.mpr hα0
        have hp3 : (0 : EReal) < (((α - 1)⁻¹ : ℝ) : EReal) := EReal.coe_pos.mpr hinv_pos
        change (((α / (α - 1) : ℝ) : EReal) * ENNReal.log Z) =
          (((α - 1)⁻¹ : ℝ) : EReal) * ((α : EReal) * ENNReal.log Z)
        rw [hZtop, ENNReal.log_top, EReal.mul_top_of_pos hp1, EReal.coe_mul_top_of_pos hα0,
          EReal.mul_top_of_pos hp3]
      · rw [ENNReal.log_pos_real hZ0.ne' hZtop]
        norm_cast
        ring

/-- Extended-real Sibson $\alpha$-mutual information formula for any Lebesgue-dominated Markov
kernel $\kappa(x, dy) = f(x, y)\,dy$ on $(\mathbb{R}, \mathbb{R})$ and
$\alpha \in (0, 1) \cup (1, \infty)$. -/
theorem sibsonMutualInfo_ofReal_ereal_eq_of_withDensity (P : Measure ℝ) [IsProbabilityMeasure P]
    (κ : Kernel ℝ ℝ) [IsMarkovKernel κ] {f : ℝ → ℝ → ℝ}
    (hf_meas : Measurable (Function.uncurry f))
    (hκ : ∀ x, κ x = volume.withDensity (fun y ↦ ENNReal.ofReal (f x y))) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α ≠ 1) :
    (sibsonMutualInfo (ENNReal.ofReal α) P κ : EReal) =
      (((α / (α - 1)) : ℝ) : EReal) *
        ENNReal.log (∫⁻ y, (∫⁻ x, ENNReal.ofReal (f x y) ^ α ∂P) ^ (1 / α) ∂volume) := by
  rw [sibsonMutualInfo_ofReal_eq_of_withDensity P κ hf_meas hκ hα0 hα1]
  refine EReal.coe_toENNReal ?_
  let Z := ∫⁻ y, (∫⁻ x, ENNReal.ofReal (f x y) ^ α ∂P) ^ (1 / α) ∂volume
  have hZ0 : 0 < Z := sibson_partition_pos P κ hf_meas hκ hα0
  rcases lt_or_gt_of_ne hα1 with hlt | hgt
  · have hZle1 : Z ≤ 1 := sibson_partition_le_one_of_lt_one P κ hf_meas hκ hα0 hlt
    have hZtop : Z ≠ ∞ := (hZle1.trans_lt ENNReal.one_lt_top).ne
    have hneg : α / (α - 1) ≤ 0 := div_nonpos_of_nonneg_of_nonpos hα0.le (sub_nonpos.mpr hlt.le)
    rw [ENNReal.log_pos_real hZ0.ne' hZtop, ← EReal.coe_mul]
    refine EReal.coe_nonneg.mpr (mul_nonneg_of_nonpos_of_nonpos hneg ?_)
    exact Real.log_nonpos ENNReal.toReal_nonneg
      (ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hZle1))
  · have h1leZ : 1 ≤ Z := one_le_sibson_partition_of_one_lt P κ hf_meas hκ hgt
    exact mul_nonneg (EReal.coe_nonneg.mpr (div_pos hα0 (sub_pos.mpr hgt)).le)
      (ENNReal.zero_le_log_iff.mpr h1leZ)

/-- Exponential form $\exp(\frac{\alpha - 1}{\alpha} I_\alpha) =
\int (\mathbb{E}[f^\alpha])^{1/\alpha}\,dy$ in `ℝ≥0∞` for any Lebesgue-dominated Markov kernel on
$(\mathbb{R}, \mathbb{R})$. -/
theorem ereal_exp_div_mul_sibsonMutualInfo_ofReal_of_withDensity (P : Measure ℝ)
    [IsProbabilityMeasure P] (κ : Kernel ℝ ℝ) [IsMarkovKernel κ] {f : ℝ → ℝ → ℝ}
    (hf_meas : Measurable (Function.uncurry f))
    (hκ : ∀ x, κ x = volume.withDensity (fun y ↦ ENNReal.ofReal (f x y))) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α ≠ 1) :
    EReal.exp ((((α - 1) / α : ℝ) : EReal) *
      (sibsonMutualInfo (ENNReal.ofReal α) P κ : EReal)) =
      ∫⁻ y, (∫⁻ x, ENNReal.ofReal (f x y) ^ α ∂P) ^ (1 / α) ∂volume := by
  let Z := ∫⁻ y, (∫⁻ x, ENNReal.ofReal (f x y) ^ α ∂P) ^ (1 / α) ∂volume
  have hZ0 : 0 < Z := sibson_partition_pos P κ hf_meas hκ hα0
  rw [sibsonMutualInfo_ofReal_ereal_eq_of_withDensity P κ hf_meas hκ hα0 hα1]
  have hmul : ((((α - 1) / α : ℝ) : EReal) *
      ((((α / (α - 1)) : ℝ) : EReal) * ENNReal.log Z)) = ENNReal.log Z := by
    by_cases hZtop : Z = ∞
    · have hgt : 1 < α := by
        by_contra hle
        have hlt : α < 1 := lt_of_le_of_ne (not_lt.mp hle) hα1
        exact ((sibson_partition_le_one_of_lt_one P κ hf_meas hκ hα0 hlt).trans_lt
          ENNReal.one_lt_top).ne hZtop
      have hp1 : (0 : EReal) < (((α / (α - 1)) : ℝ) : EReal) :=
        EReal.coe_pos.mpr (div_pos hα0 (sub_pos.mpr hgt))
      have hp2 : (0 : EReal) < (((α - 1) / α : ℝ) : EReal) :=
        EReal.coe_pos.mpr (div_pos (sub_pos.mpr hgt) hα0)
      change ((((α - 1) / α : ℝ) : EReal) * ((((α / (α - 1)) : ℝ) : EReal) * ENNReal.log Z)) =
        ENNReal.log Z
      rw [hZtop, ENNReal.log_top, EReal.mul_top_of_pos hp1, EReal.mul_top_of_pos hp2]
    · rw [ENNReal.log_pos_real hZ0.ne' hZtop]
      norm_cast; field_simp [hα0.ne', sub_ne_zero.mpr hα1]
  rw [hmul, ENNReal.exp_log]

/-! ### Pointwise Gaussian Kernel Power Identities and Tilted Attainment -/

private lemma awgnKernel_eq_withDensity_gaussianPDFReal {snr : ℝ} (hsnr : 0 < snr) (x : ℝ) :
    awgnKernel snr x =
      volume.withDensity (fun y ↦ ENNReal.ofReal (gaussianPDFReal x (Real.toNNReal snr⁻¹) y)) := by
  rw [awgnKernel_of_pos hsnr, gaussianReal_of_var_ne_zero _
    (ne_of_gt (Real.toNNReal_pos.mpr (inv_pos.mpr hsnr)))]
  rfl

private lemma measurable_uncurry_awgnPDF (snr : ℝ) :
    Measurable (Function.uncurry fun x y : ℝ ↦ gaussianPDFReal x (Real.toNNReal snr⁻¹) y) := by
  by_cases hsnr : 0 < snr
  · have hinv : 0 < snr⁻¹ := inv_pos.mpr hsnr
    have heq : (Function.uncurry fun x y : ℝ ↦ gaussianPDFReal x (Real.toNNReal snr⁻¹) y) =
        fun p : ℝ × ℝ ↦ (Real.sqrt (2 * Real.pi * snr⁻¹))⁻¹ *
          Real.exp (-(p.2 - p.1) ^ 2 / (2 * snr⁻¹)) := by
      ext ⟨x, y⟩; exact gaussianPDFReal_toNNReal_of_pos hinv x y
    rw [heq]; fun_prop
  · have h0 : Real.toNNReal snr⁻¹ = 0 :=
      Real.toNNReal_of_nonpos (inv_nonpos.mpr (not_lt.mp hsnr))
    have heq : (Function.uncurry fun x y : ℝ ↦ gaussianPDFReal x (Real.toNNReal snr⁻¹) y) = 0 := by
      ext ⟨x, y⟩; simp [h0, gaussianPDFReal]
    rw [heq]; exact measurable_const

private lemma gaussianPDFReal_eq_sqrt_mul_std {snr : ℝ} (hsnr : 0 < snr) (x y : ℝ) :
    gaussianPDFReal x (Real.toNNReal snr⁻¹) y =
      Real.sqrt snr * gaussianPDFReal 0 1 (Real.sqrt snr * (y - x)) := by
  have hinv : 0 < snr⁻¹ := inv_pos.mpr hsnr
  rw [gaussianPDFReal_toNNReal_of_pos hinv,
    show (1 : ℝ≥0) = (1 : ℝ).toNNReal by simp,
    gaussianPDFReal_toNNReal_of_pos one_pos]
  have hsq : -(Real.sqrt snr * (y - x) - 0) ^ 2 / (2 * 1) = -(y - x) ^ 2 / (2 * snr⁻¹) := by
    rw [sub_zero, mul_pow, Real.sq_sqrt hsnr.le]; field_simp [hsnr.ne']
  have hpre : (Real.sqrt (2 * Real.pi * snr⁻¹))⁻¹ =
      Real.sqrt snr * (Real.sqrt (2 * Real.pi * 1))⁻¹ := by
    rw [mul_one, Real.sqrt_mul (by positivity), Real.sqrt_inv, mul_inv]
    field_simp [(Real.sqrt_pos.mpr hsnr).ne']
  rw [hsq, hpre, mul_assoc]

private lemma gaussianPDFReal_rpow_eq_exp_awgnDelta_mul {α snr : ℝ} (hα : 0 < α) (hsnr : 0 < snr)
    (x y : ℝ) :
    gaussianPDFReal x (Real.toNNReal snr⁻¹) y ^ α =
      Real.exp ((α - 1) * awgnDelta α snr) *
        gaussianPDFReal x (Real.toNNReal (α * snr)⁻¹) y := by
  have hinv1 : 0 < snr⁻¹ := inv_pos.mpr hsnr
  have hinv2 : 0 < (α * snr)⁻¹ := inv_pos.mpr (mul_pos hα hsnr)
  have h2pi : 0 < 2 * Real.pi := by positivity
  rw [gaussianPDFReal_toNNReal_of_pos hinv1, gaussianPDFReal_toNNReal_of_pos hinv2,
    Real.mul_rpow (by positivity) (Real.exp_nonneg _), ← Real.exp_mul]
  have hexp_arg : -(y - x) ^ 2 / (2 * snr⁻¹) * α = -(y - x) ^ 2 / (2 * (α * snr)⁻¹) := by
    field_simp [hα.ne', hsnr.ne']
  rw [hexp_arg, ← mul_assoc]
  congr 1
  have hc1 : (Real.sqrt (2 * Real.pi * snr⁻¹))⁻¹ =
      (2 * Real.pi) ^ (-(1 / 2 : ℝ)) * snr ^ (1 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow, Real.mul_rpow h2pi.le hinv1.le, Real.inv_rpow hsnr.le, mul_inv,
      inv_inv, ← Real.rpow_neg h2pi.le]
  have hc2 : (Real.sqrt (2 * Real.pi * (α * snr)⁻¹))⁻¹ =
      (2 * Real.pi) ^ (-(1 / 2 : ℝ)) * (α * snr) ^ (1 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow, Real.mul_rpow h2pi.le hinv2.le, Real.inv_rpow (mul_pos hα hsnr).le,
      mul_inv, inv_inv, ← Real.rpow_neg h2pi.le]
  rw [hc1, hc2, Real.mul_rpow (Real.rpow_nonneg h2pi.le _) (Real.rpow_nonneg hsnr.le _),
    ← Real.rpow_mul h2pi.le, ← Real.rpow_mul hsnr.le, Real.mul_rpow hα.le hsnr.le]
  have hlog : Real.exp ((α - 1) * awgnDelta α snr) =
      (2 * Real.pi) ^ (-(α - 1) / 2) * snr ^ ((α - 1) / 2) * α ^ (-(1 / 2 : ℝ)) := by
    rw [awgnDelta_def]
    by_cases hα1 : α = 1
    · subst hα1; simp
    · have hexp : (α - 1) * ((2 * (1 - α))⁻¹ * Real.log α + 2⁻¹ * Real.log snr -
          2⁻¹ * Real.log (2 * Real.pi)) =
          Real.log (2 * Real.pi) * (-(α - 1) / 2) + Real.log snr * ((α - 1) / 2) +
          Real.log α * (-(1 / 2 : ℝ)) := by
        field_simp [sub_ne_zero.mpr hα1]; ring
      rw [hexp, Real.exp_add, Real.exp_add, ← Real.rpow_def_of_pos h2pi,
        ← Real.rpow_def_of_pos hsnr, ← Real.rpow_def_of_pos hα]
  rw [hlog]
  have h2pi_pow : (2 * Real.pi) ^ (-(α - 1) / 2) * (2 * Real.pi) ^ (-(1 / 2 : ℝ)) =
      (2 * Real.pi) ^ (-(1 / 2 : ℝ) * α) := by
    rw [← Real.rpow_add h2pi]; congr 1; ring
  have hsnr_pow : snr ^ ((α - 1) / 2) * snr ^ (1 / 2 : ℝ) = snr ^ ((1 / 2 : ℝ) * α) := by
    rw [← Real.rpow_add hsnr]; congr 1; ring
  have hα_pow : α ^ (-(1 / 2 : ℝ)) * α ^ (1 / 2 : ℝ) = 1 := by
    rw [← Real.rpow_add hα]; norm_num
  calc (2 * Real.pi) ^ (-(1 / 2 : ℝ) * α) * snr ^ ((1 / 2 : ℝ) * α)
      = ((2 * Real.pi) ^ (-(α - 1) / 2) * (2 * Real.pi) ^ (-(1 / 2 : ℝ))) *
          (snr ^ ((α - 1) / 2) * snr ^ (1 / 2 : ℝ)) *
          (α ^ (-(1 / 2 : ℝ)) * α ^ (1 / 2 : ℝ)) := by
        rw [h2pi_pow, hsnr_pow, hα_pow, mul_one]
    _ = ((2 * Real.pi) ^ (-(α - 1) / 2) * snr ^ ((α - 1) / 2) * α ^ (-(1 / 2 : ℝ))) *
          ((2 * Real.pi) ^ (-(1 / 2 : ℝ)) * (α ^ (1 / 2 : ℝ) * snr ^ (1 / 2 : ℝ))) := by ring

private lemma lintegral_awgnPDF_rpow_eq (P : Measure ℝ) [IsProbabilityMeasure P] {α snr : ℝ}
    (hα : 0 < α) (hsnr : 0 < snr) (y : ℝ) :
    (∫⁻ x, ENNReal.ofReal (gaussianPDFReal x (Real.toNNReal snr⁻¹) y) ^ α ∂P) ^ (1 / α) =
      ENNReal.ofReal (Real.exp (((α - 1) / α) * awgnDelta α snr)) *
        ENNReal.ofReal (awgnOutputPDF P (α * snr) y ^ (1 / α)) := by
  have hαsnr : 0 < α * snr := mul_pos hα hsnr
  have hinv2 : 0 < (α * snr)⁻¹ := inv_pos.mpr hαsnr
  have hc_pos : 0 < Real.exp ((α - 1) * awgnDelta α snr) := Real.exp_pos _
  have hint : Integrable (fun x : ℝ ↦ gaussianPDFReal x (Real.toNNReal (α * snr)⁻¹) y) P :=
    integrable_gaussianPDFReal_left P hinv2 y
  have hpt : ∀ x, ENNReal.ofReal (gaussianPDFReal x (Real.toNNReal snr⁻¹) y) ^ α =
      ENNReal.ofReal (Real.exp ((α - 1) * awgnDelta α snr) *
        gaussianPDFReal x (Real.toNNReal (α * snr)⁻¹) y) := fun x ↦ by
    rw [ENNReal.ofReal_rpow_of_nonneg (gaussianPDFReal_nonneg _ _ _) hα.le,
      gaussianPDFReal_rpow_eq_exp_awgnDelta_mul hα hsnr x y]
  simp_rw [hpt]
  rw [← ofReal_integral_eq_lintegral_ofReal (hint.const_mul _)
    (ae_of_all _ fun _ ↦ mul_nonneg hc_pos.le (gaussianPDFReal_nonneg _ _ _)),
    integral_const_mul, ← gaussianSmoothedPDF_def P (α * snr)⁻¹ y, ← awgnOutputPDF_def]
  have hpdf_nn : 0 ≤ awgnOutputPDF P (α * snr) y :=
    (gaussianSmoothedPDF_pos P hinv2 y).le
  rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hc_pos.le hpdf_nn) (one_div_nonneg.mpr hα.le),
    Real.mul_rpow hc_pos.le hpdf_nn, ← Real.exp_mul,
    ENNReal.ofReal_mul (Real.exp_pos _).le]
  congr 3; ring

private lemma tiltedOutputMeasure_eq_sibsonTilted (P : Measure ℝ) [IsProbabilityMeasure P]
    {α snr : ℝ} (hα : 0 < α) (hsnr : 0 < snr) (hfin : HasTiltedOutputPDF α P snr) :
    let g : ℝ → ℝ≥0∞ :=
      fun y ↦ (∫⁻ x, ENNReal.ofReal (gaussianPDFReal x (Real.toNNReal snr⁻¹) y) ^ α ∂P) ^ (1 / α)
    let Z : ℝ≥0∞ := ∫⁻ y, g y ∂volume
    tiltedOutputMeasure α P snr = volume.withDensity (fun y ↦ g y * Z⁻¹) := by
  intro g Z
  have hαsnr : 0 < α * snr := mul_pos hα hsnr
  have hinv2 : 0 < (α * snr)⁻¹ := inv_pos.mpr hαsnr
  have hc_pos : 0 < Real.exp (((α - 1) / α) * awgnDelta α snr) := Real.exp_pos _
  let c : ℝ≥0∞ := ENNReal.ofReal (Real.exp (((α - 1) / α) * awgnDelta α snr))
  have hc0 : c ≠ 0 := (ENNReal.ofReal_pos.mpr hc_pos).ne'
  have hctop : c ≠ ∞ := ENNReal.ofReal_ne_top
  have hg_eq : ∀ y : ℝ, g y = c * ENNReal.ofReal (awgnOutputPDF P (α * snr) y ^ (1 / α)) :=
    fun y ↦ lintegral_awgnPDF_rpow_eq P hα hsnr y
  have hZ_eq : Z = c * ENNReal.ofReal (tiltedOutputPartition α P snr) := by
    dsimp [Z]; simp_rw [hg_eq]
    have hm_smooth : Measurable (gaussianSmoothedPDF P (α * snr)⁻¹) :=
      (continuous_iff_continuousAt.mpr fun y ↦
        (hasDerivAt_gaussianSmoothedPDF P hinv2 y).continuousAt).measurable
    have hm_pdf : Measurable fun y ↦ ENNReal.ofReal (awgnOutputPDF P (α * snr) y ^ (1 / α)) := by
      rw [show (fun y ↦ ENNReal.ofReal (awgnOutputPDF P (α * snr) y ^ (1 / α))) =
          fun y ↦ ENNReal.ofReal (gaussianSmoothedPDF P (α * snr)⁻¹ y ^ (1 / α)) by
        ext y; rw [awgnOutputPDF_def]]
      exact ENNReal.measurable_ofReal.comp (hm_smooth.pow_const _)
    rw [lintegral_const_mul _ hm_pdf, tiltedOutputPartition_def,
      ofReal_integral_eq_lintegral_ofReal hfin.1
        (ae_of_all _ fun y ↦ (Real.rpow_pos_of_pos
          (gaussianSmoothedPDF_pos P hinv2 y) _).le)]
  rw [tiltedOutputMeasure_def]
  congr 1; ext y
  have hnn_y : 0 ≤ awgnOutputPDF P (α * snr) y ^ (1 / α) := by
    rw [awgnOutputPDF_def]; exact Real.rpow_nonneg (gaussianSmoothedPDF_pos P hinv2 y).le _
  rw [hg_eq y, hZ_eq, tiltedOutputPDF_def, ENNReal.mul_inv (Or.inl hc0) (Or.inl hctop),
    mul_assoc, mul_left_comm (ENNReal.ofReal (awgnOutputPDF P (α * snr) y ^ (1 / α))) c⁻¹,
    ← mul_assoc c c⁻¹, ENNReal.mul_inv_cancel hc0 hctop, one_mul,
    ← ENNReal.ofReal_inv_of_pos hfin.2, ← ENNReal.ofReal_mul hnn_y, div_eq_mul_inv]

/-- When `HasTiltedOutputPDF α P snr` holds, `tiltedOutputMeasure α P snr` attains the Sibson
infimum defining `awgnAlphaMI α P snr`. -/
theorem renyiDiv_compProd_awgnKernel_tiltedOutputMeasure (P : Measure ℝ) [IsProbabilityMeasure P]
    {α snr : ℝ} (hα0 : 0 < α) (hα1 : α ≠ 1) (hsnr : 0 < snr)
    (hfin : HasTiltedOutputPDF α P snr) :
    renyiDiv (ENNReal.ofReal α) (P ⊗ₘ awgnKernel snr) (P.prod (tiltedOutputMeasure α P snr)) =
      awgnAlphaMI α P snr := by
  have hαsnr : 0 < α * snr := mul_pos hα0 hsnr
  have hinv2 : 0 < (α * snr)⁻¹ := inv_pos.mpr hαsnr
  let g : ℝ → ℝ≥0∞ :=
    fun y ↦ (∫⁻ x, ENNReal.ofReal (gaussianPDFReal x (Real.toNNReal snr⁻¹) y) ^ α ∂P) ^ (1 / α)
  let Z : ℝ≥0∞ := ∫⁻ y, g y ∂volume
  have hm_smooth : Measurable (gaussianSmoothedPDF P (α * snr)⁻¹) :=
    (continuous_iff_continuousAt.mpr fun y ↦
      (hasDerivAt_gaussianSmoothedPDF P hinv2 y).continuousAt).measurable
  have hm_pdf : Measurable fun y ↦ ENNReal.ofReal (awgnOutputPDF P (α * snr) y ^ (1 / α)) := by
    rw [show (fun y ↦ ENNReal.ofReal (awgnOutputPDF P (α * snr) y ^ (1 / α))) =
        fun y ↦ ENNReal.ofReal (gaussianSmoothedPDF P (α * snr)⁻¹ y ^ (1 / α)) by
      ext y; rw [awgnOutputPDF_def]]
    exact ENNReal.measurable_ofReal.comp (hm_smooth.pow_const _)
  have hZtop : Z ≠ ∞ := by
    dsimp [Z, g]
    simp_rw [lintegral_awgnPDF_rpow_eq P hα0 hsnr]
    rw [lintegral_const_mul _ hm_pdf]
    refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_
    rw [← ofReal_integral_eq_lintegral_ofReal hfin.1
      (ae_of_all _ fun y ↦ (Real.rpow_pos_of_pos (gaussianSmoothedPDF_pos P hinv2 y) _).le)]
    exact ENNReal.ofReal_ne_top
  obtain ⟨_, hQeq⟩ := renyiDiv_compProd_tilted_eq P (awgnKernel snr)
    (measurable_uncurry_awgnPDF snr) (awgnKernel_eq_withDensity_gaussianPDFReal hsnr)
    hα0 hα1 hZtop
  rw [tiltedOutputMeasure_eq_sibsonTilted P hα0 hsnr hfin, hQeq, awgnAlphaMI_def,
    sibsonMutualInfo_ofReal_eq_of_withDensity P (awgnKernel snr)
      (measurable_uncurry_awgnPDF snr) (awgnKernel_eq_withDensity_gaussianPDFReal hsnr)
      hα0 hα1]

/-! ### Lemma 3: Five Representations of Gaussian $\alpha$-Mutual Information & DPI Monotonicity -/

private lemma measurable_ofReal_awgnOutputPDF_rpow (P : Measure ℝ) [IsProbabilityMeasure P]
    {s : ℝ} (hs : 0 < s) (p : ℝ) :
    Measurable fun y ↦ ENNReal.ofReal (awgnOutputPDF P s y ^ p) := by
  have hinv : 0 < s⁻¹ := inv_pos.mpr hs
  have hm_smooth : Measurable (gaussianSmoothedPDF P s⁻¹) :=
    (continuous_iff_continuousAt.mpr fun y ↦
      (hasDerivAt_gaussianSmoothedPDF P hinv y).continuousAt).measurable
  rw [show (fun y ↦ ENNReal.ofReal (awgnOutputPDF P s y ^ p)) =
      fun y ↦ ENNReal.ofReal (gaussianSmoothedPDF P s⁻¹ y ^ p) by
    ext y; rw [awgnOutputPDF_def]]
  exact ENNReal.measurable_ofReal.comp (hm_smooth.pow_const _)

private lemma renyiDiffEntropy_stdGaussian_aux {α : ℝ} (hα0 : 0 < α) (hα1 : α ≠ 1) :
    renyiDiffEntropy α (gaussianPDFReal 0 1) =
      (2 * (α - 1))⁻¹ * Real.log α + 2⁻¹ * Real.log (2 * Real.pi) := by
  have hiso : gaussianPDFReal 0 1 = (isotropicGaussianPDF (1 : ℝ) : ℝ → ℝ) := by
    ext x
    rw [show (1 : ℝ≥0) = (1 : ℝ).toNNReal by simp, gaussianPDFReal_toNNReal_of_pos one_pos,
      isotropicGaussianPDF_apply one_pos, Module.finrank_self, Real.norm_eq_abs, sq_abs]
    simp only [Nat.cast_one, mul_one, sub_zero, Real.sqrt_eq_rpow]
    rw [← Real.rpow_neg (by positivity)]
    congr 1; norm_num
  rw [hiso, renyiDiffEntropy_isotropicGaussianPDF one_pos hα0 hα1, Module.finrank_self]
  have h1α : 1 - α ≠ 0 := sub_ne_zero.mpr hα1.symm
  simp only [Nat.cast_one, mul_one]
  field_simp [h1α]
  ring

/-- Representation (1) of `awgnAlphaMI` in `EReal`:
`I_α(X; snr) = (α / (α - 1)) * log ∫ (E[(√snr * φ(√snr * (y - X))) ^ α])^(1/α) dy`. -/
theorem awgnAlphaMI_ereal_eq_first (P : Measure ℝ) [IsProbabilityMeasure P] {α snr : ℝ}
    (hα0 : 0 < α) (hα1 : α ≠ 1) (hsnr : 0 < snr) :
    (awgnAlphaMI α P snr : EReal) =
      (((α / (α - 1)) : ℝ) : EReal) *
        ENNReal.log (∫⁻ y, (∫⁻ x, ENNReal.ofReal
          ((Real.sqrt snr * gaussianPDFReal 0 1 (Real.sqrt snr * (y - x))) ^ α) ∂P) ^
          (1 / α) ∂volume) := by
  rw [awgnAlphaMI_def, sibsonMutualInfo_ofReal_ereal_eq_of_withDensity P (awgnKernel snr)
    (measurable_uncurry_awgnPDF snr) (awgnKernel_eq_withDensity_gaussianPDFReal hsnr) hα0 hα1]
  congr 2
  refine lintegral_congr fun y ↦ ?_
  congr 1
  refine lintegral_congr fun x ↦ ?_
  rw [← gaussianPDFReal_eq_sqrt_mul_std hsnr x y,
    ENNReal.ofReal_rpow_of_nonneg (gaussianPDFReal_nonneg _ _ _) hα0.le]

/-- Exponential identity `exp (((α - 1) / α) * awgnAlphaMI α P snr)` in `ℝ≥0∞` for every
probability measure `P` and `α > 0`, `α ≠ 1`, `snr > 0`. -/
theorem ereal_exp_div_mul_awgnAlphaMI (P : Measure ℝ) [IsProbabilityMeasure P] {α snr : ℝ}
    (hα0 : 0 < α) (hα1 : α ≠ 1) (hsnr : 0 < snr) :
    EReal.exp ((((α - 1) / α : ℝ) : EReal) * (awgnAlphaMI α P snr : EReal)) =
      ∫⁻ y, (∫⁻ x, ENNReal.ofReal
        ((Real.sqrt snr * gaussianPDFReal 0 1 (Real.sqrt snr * (y - x))) ^ α) ∂P) ^
        (1 / α) ∂volume := by
  rw [awgnAlphaMI_def, ereal_exp_div_mul_sibsonMutualInfo_ofReal_of_withDensity P (awgnKernel snr)
    (measurable_uncurry_awgnPDF snr) (awgnKernel_eq_withDensity_gaussianPDFReal hsnr) hα0 hα1]
  refine lintegral_congr fun y ↦ ?_
  congr 1
  refine lintegral_congr fun x ↦ ?_
  rw [← gaussianPDFReal_eq_sqrt_mul_std hsnr x y,
    ENNReal.ofReal_rpow_of_nonneg (gaussianPDFReal_nonneg _ _ _) hα0.le]

/-- Representation (2) of `awgnAlphaMI` in `EReal`:
`I_α(X; snr) = (α / (α - 1)) * log ∫ f_Y(y; α * snr)^(1/α) dy + awgnDelta α snr`. -/
theorem awgnAlphaMI_ereal_eq_second (P : Measure ℝ) [IsProbabilityMeasure P] {α snr : ℝ}
    (hα0 : 0 < α) (hα1 : α ≠ 1) (hsnr : 0 < snr) :
    (awgnAlphaMI α P snr : EReal) =
      (((α / (α - 1)) : ℝ) : EReal) *
          ENNReal.log (∫⁻ y, ENNReal.ofReal (awgnOutputPDF P (α * snr) y ^ (1 / α)) ∂volume) +
        (awgnDelta α snr : EReal) := by
  have hαsnr : 0 < α * snr := mul_pos hα0 hsnr
  have hinv2 : 0 < (α * snr)⁻¹ := inv_pos.mpr hαsnr
  have hm_pdf := measurable_ofReal_awgnOutputPDF_rpow P hαsnr (1 / α)
  let c : ℝ := Real.exp (((α - 1) / α) * awgnDelta α snr)
  have hc_pos : 0 < c := Real.exp_pos _
  let J : ℝ≥0∞ := ∫⁻ y, ENNReal.ofReal (awgnOutputPDF P (α * snr) y ^ (1 / α)) ∂volume
  have hJ0 : 0 < J := by
    rw [pos_iff_ne_zero]
    intro h0
    rw [lintegral_eq_zero_iff hm_pdf] at h0
    obtain ⟨y, hy⟩ := h0.exists
    have hpdf : 0 < awgnOutputPDF P (α * snr) y :=
      gaussianSmoothedPDF_pos P hinv2 y
    exact (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hpdf _)).ne' hy
  have hZ : ∫⁻ y, (∫⁻ x, ENNReal.ofReal
      ((Real.sqrt snr * gaussianPDFReal 0 1 (Real.sqrt snr * (y - x))) ^ α) ∂P) ^
      (1 / α) ∂volume = ENNReal.ofReal c * J := by
    have h1 : ∀ y, (∫⁻ x, ENNReal.ofReal
        ((Real.sqrt snr * gaussianPDFReal 0 1 (Real.sqrt snr * (y - x))) ^ α) ∂P) ^
        (1 / α) = ENNReal.ofReal c * ENNReal.ofReal (awgnOutputPDF P (α * snr) y ^ (1 / α)) := by
      intro y
      rw [← lintegral_awgnPDF_rpow_eq P hα0 hsnr y]
      congr 1
      refine lintegral_congr fun x ↦ ?_
      rw [← gaussianPDFReal_eq_sqrt_mul_std hsnr x y,
        ENNReal.ofReal_rpow_of_nonneg (gaussianPDFReal_nonneg _ _ _) hα0.le]
    simp_rw [h1]
    exact lintegral_const_mul _ hm_pdf
  rw [awgnAlphaMI_ereal_eq_first P hα0 hα1 hsnr, hZ, ENNReal.log_mul_add,
    ENNReal.log_ofReal_of_pos hc_pos, Real.log_exp]
  by_cases hJtop : J = ∞
  · have hgt : 1 < α := by
      by_contra hle
      have hlt : α < 1 := lt_of_le_of_ne (not_lt.mp hle) hα1
      have hZle1 : ENNReal.ofReal c * J ≤ 1 := by
        rw [← hZ]
        have heq : (fun y ↦ (∫⁻ x, ENNReal.ofReal
            ((Real.sqrt snr * gaussianPDFReal 0 1 (Real.sqrt snr * (y - x))) ^ α) ∂P) ^
            (1 / α)) = fun y ↦
            (∫⁻ x, ENNReal.ofReal (gaussianPDFReal x (Real.toNNReal snr⁻¹) y) ^ α ∂P) ^
            (1 / α) := by
          ext y; congr 1; refine lintegral_congr fun x ↦ ?_
          rw [← gaussianPDFReal_eq_sqrt_mul_std hsnr x y,
            ENNReal.ofReal_rpow_of_nonneg (gaussianPDFReal_nonneg _ _ _) hα0.le]
        rw [heq]
        exact sibson_partition_le_one_of_lt_one P (awgnKernel snr)
          (measurable_uncurry_awgnPDF snr) (awgnKernel_eq_withDensity_gaussianPDFReal hsnr)
          hα0 hlt
      rw [hJtop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hc_pos).ne'] at hZle1
      exact not_le_of_gt ENNReal.one_lt_top hZle1
    have hpos : 0 < α / (α - 1) := div_pos hα0 (sub_pos.mpr hgt)
    change _ = (((α / (α - 1)) : ℝ) : EReal) * ENNReal.log J + (awgnDelta α snr : EReal)
    rw [hJtop, ENNReal.log_top, EReal.coe_add_top, EReal.coe_mul_top_of_pos hpos,
      EReal.top_add_coe]
  · rw [ENNReal.log_pos_real hJ0.ne' hJtop]
    norm_cast
    field_simp [hα0.ne', sub_ne_zero.mpr hα1]
    ring

/-- For subcritical orders `0 < α < 1` and `snr > 0`, `HasTiltedOutputPDF α P snr` holds
unconditionally for every probability measure `P` (since `f_Y(y; α * snr)^(1/α)` is integrable). -/
theorem hasTiltedOutputPDF_of_lt_one (P : Measure ℝ) [IsProbabilityMeasure P] {α snr : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hsnr : 0 < snr) : HasTiltedOutputPDF α P snr := by
  have hαsnr : 0 < α * snr := mul_pos hα0 hsnr
  have hinv2 : 0 < (α * snr)⁻¹ := inv_pos.mpr hαsnr
  rw [hasTiltedOutputPDF_iff_integrable P hαsnr]
  have hm_smooth : Measurable (gaussianSmoothedPDF P (α * snr)⁻¹) :=
    (continuous_iff_continuousAt.mpr fun y ↦
      (hasDerivAt_gaussianSmoothedPDF P hinv2 y).continuousAt).measurable
  have hZle1 : ∫⁻ y, ENNReal.ofReal (Real.exp (((α - 1) / α) * awgnDelta α snr)) *
      ENNReal.ofReal (awgnOutputPDF P (α * snr) y ^ (1 / α)) ∂volume ≤ 1 := by
    have hcongr : (fun y ↦ ENNReal.ofReal (Real.exp (((α - 1) / α) * awgnDelta α snr)) *
        ENNReal.ofReal (awgnOutputPDF P (α * snr) y ^ (1 / α))) =
        fun y ↦ (∫⁻ x, ENNReal.ofReal (gaussianPDFReal x (Real.toNNReal snr⁻¹) y) ^ α ∂P) ^
          (1 / α) := by
      ext y; exact (lintegral_awgnPDF_rpow_eq P hα0 hsnr y).symm
    rw [hcongr]
    exact sibson_partition_le_one_of_lt_one P (awgnKernel snr) (measurable_uncurry_awgnPDF snr)
      (awgnKernel_eq_withDensity_gaussianPDFReal hsnr) hα0 hα1
  have hm_pdf := measurable_ofReal_awgnOutputPDF_rpow P hαsnr (1 / α)
  rw [lintegral_const_mul _ hm_pdf] at hZle1
  have hc_pos : 0 < ENNReal.ofReal (Real.exp (((α - 1) / α) * awgnDelta α snr)) :=
    ENNReal.ofReal_pos.mpr (Real.exp_pos _)
  have hJtop : ∫⁻ y, ENNReal.ofReal (awgnOutputPDF P (α * snr) y ^ (1 / α)) ∂volume < ∞ := by
    by_contra hge
    rw [not_lt, top_le_iff] at hge
    rw [hge, ENNReal.mul_top hc_pos.ne'] at hZle1
    exact not_le_of_gt ENNReal.one_lt_top hZle1
  have hnn : 0 ≤ᵐ[volume] fun y ↦ awgnOutputPDF P (α * snr) y ^ (1 / α) :=
    ae_of_all _ fun y ↦ (Real.rpow_pos_of_pos (gaussianSmoothedPDF_pos P hinv2 y) _).le
  have heq : (fun y ↦ awgnOutputPDF P (α * snr) y ^ (1 / α)) =
      fun y ↦ gaussianSmoothedPDF P (α * snr)⁻¹ y ^ (1 / α) := by
    ext y; rw [awgnOutputPDF_def]
  refine ⟨?_, (hasFiniteIntegral_iff_ofReal hnn).mpr hJtop⟩
  rw [heq]; exact (hm_smooth.pow_const _).aestronglyMeasurable

private lemma awgnAlphaMI_ereal_eq_coe_second (P : Measure ℝ) [IsProbabilityMeasure P]
    {α snr : ℝ} (hα0 : 0 < α) (hα1 : α ≠ 1) (hsnr : 0 < snr)
    (hfin : HasTiltedOutputPDF α P snr) :
    (awgnAlphaMI α P snr : EReal) = (((α / (α - 1)) *
      Real.log (tiltedOutputPartition α P snr) + awgnDelta α snr : ℝ) : EReal) := by
  have hinv2 : 0 < (α * snr)⁻¹ := inv_pos.mpr (mul_pos hα0 hsnr)
  have hJ : ∫⁻ y, ENNReal.ofReal (awgnOutputPDF P (α * snr) y ^ (1 / α)) ∂volume =
      ENNReal.ofReal (tiltedOutputPartition α P snr) := by
    rw [tiltedOutputPartition_def, ofReal_integral_eq_lintegral_ofReal hfin.1
      (ae_of_all _ fun y ↦ (Real.rpow_pos_of_pos (gaussianSmoothedPDF_pos P hinv2 y) _).le)]
  have hE := awgnAlphaMI_ereal_eq_second P hα0 hα1 hsnr
  rw [hJ, ENNReal.log_ofReal_of_pos hfin.2] at hE
  simpa using hE

/-- Whenever `HasTiltedOutputPDF α P snr` holds (for `α > 0`, `α ≠ 1`, `snr > 0`),
`awgnAlphaMI α P snr < ∞`. -/
theorem awgnAlphaMI_lt_top_of_hasTiltedOutputPDF (P : Measure ℝ) [IsProbabilityMeasure P]
    {α snr : ℝ} (hα0 : 0 < α) (hα1 : α ≠ 1) (hsnr : 0 < snr)
    (hfin : HasTiltedOutputPDF α P snr) : awgnAlphaMI α P snr < ∞ := by
  have hE := awgnAlphaMI_ereal_eq_coe_second P hα0 hα1 hsnr hfin
  rw [lt_top_iff_ne_top]
  intro htop
  rw [htop] at hE
  exact EReal.coe_ne_top _ hE.symm

/-- For supercritical orders `α > 1` and `snr > 0`, `HasTiltedOutputPDF α P snr` is equivalent to
`awgnAlphaMI α P snr < ∞`. -/
theorem hasTiltedOutputPDF_iff_awgnAlphaMI_lt_top (P : Measure ℝ) [IsProbabilityMeasure P]
    {α snr : ℝ} (hα1 : 1 < α) (hsnr : 0 < snr) :
    HasTiltedOutputPDF α P snr ↔ awgnAlphaMI α P snr < ∞ := by
  have hα0 : 0 < α := zero_lt_one.trans hα1
  have hαsnr : 0 < α * snr := mul_pos hα0 hsnr
  have hinv2 : 0 < (α * snr)⁻¹ := inv_pos.mpr hαsnr
  refine ⟨awgnAlphaMI_lt_top_of_hasTiltedOutputPDF P hα0 hα1.ne' hsnr, fun hlt ↦ ?_⟩
  rw [hasTiltedOutputPDF_iff_integrable P hαsnr]
  have hm_smooth : Measurable (gaussianSmoothedPDF P (α * snr)⁻¹) :=
    (continuous_iff_continuousAt.mpr fun y ↦
      (hasDerivAt_gaussianSmoothedPDF P hinv2 y).continuousAt).measurable
  have hE := awgnAlphaMI_ereal_eq_second P hα0 hα1.ne' hsnr
  have hJ_lt : ∫⁻ y, ENNReal.ofReal (awgnOutputPDF P (α * snr) y ^ (1 / α)) ∂volume < ∞ := by
    by_contra hge
    rw [not_lt, top_le_iff] at hge
    have hpos : 0 < α / (α - 1) := div_pos hα0 (sub_pos.mpr hα1)
    rw [hge, ENNReal.log_top, EReal.coe_mul_top_of_pos hpos, EReal.top_add_coe] at hE
    exact hlt.ne (EReal.coe_ennreal_eq_top_iff.mp hE)
  have hnn : 0 ≤ᵐ[volume] fun y ↦ awgnOutputPDF P (α * snr) y ^ (1 / α) :=
    ae_of_all _ fun y ↦ (Real.rpow_pos_of_pos (gaussianSmoothedPDF_pos P hinv2 y) _).le
  have heq : (fun y ↦ awgnOutputPDF P (α * snr) y ^ (1 / α)) =
      fun y ↦ gaussianSmoothedPDF P (α * snr)⁻¹ y ^ (1 / α) := by
    ext y; rw [awgnOutputPDF_def]
  refine ⟨?_, (hasFiniteIntegral_iff_ofReal hnn).mpr hJ_lt⟩
  rw [heq]; exact (hm_smooth.pow_const _).aestronglyMeasurable

/-- Exact `ENNReal.ofReal` formula for `awgnAlphaMI` under `HasTiltedOutputPDF`:
`awgnAlphaMI α P snr =
  ENNReal.ofReal ((α / (α - 1)) * log (tiltedOutputPartition α P snr) + awgnDelta α snr)`. -/
theorem awgnAlphaMI_eq_ofReal_second (P : Measure ℝ) [IsProbabilityMeasure P] {α snr : ℝ}
    (hα0 : 0 < α) (hα1 : α ≠ 1) (hsnr : 0 < snr) (hfin : HasTiltedOutputPDF α P snr) :
    awgnAlphaMI α P snr =
      ENNReal.ofReal
        ((α / (α - 1)) * Real.log (tiltedOutputPartition α P snr) + awgnDelta α snr) := by
  have hE' := awgnAlphaMI_ereal_eq_coe_second P hα0 hα1 hsnr hfin
  have hnn : 0 ≤ (α / (α - 1)) * Real.log (tiltedOutputPartition α P snr) + awgnDelta α snr :=
    EReal.coe_nonneg.mp (hE' ▸ EReal.coe_ennreal_nonneg _)
  apply EReal.coe_ennreal_injective
  rw [hE', EReal.coe_ennreal_ofReal, max_eq_left hnn]

/-- Finite real Representation (2) of `awgnAlphaMI` under `HasTiltedOutputPDF`:
`(awgnAlphaMI α P snr).toReal =
  (α / (α - 1)) * log (tiltedOutputPartition α P snr) + awgnDelta α snr`. -/
theorem awgnAlphaMI_toReal_eq_second (P : Measure ℝ) [IsProbabilityMeasure P] {α snr : ℝ}
    (hα0 : 0 < α) (hα1 : α ≠ 1) (hsnr : 0 < snr) (hfin : HasTiltedOutputPDF α P snr) :
    (awgnAlphaMI α P snr).toReal =
      (α / (α - 1)) * Real.log (tiltedOutputPartition α P snr) + awgnDelta α snr := by
  have h := congrArg ENNReal.toReal (awgnAlphaMI_eq_ofReal_second P hα0 hα1 hsnr hfin)
  have hE' := awgnAlphaMI_ereal_eq_coe_second P hα0 hα1 hsnr hfin
  have hnn : 0 ≤ (α / (α - 1)) * Real.log (tiltedOutputPartition α P snr) + awgnDelta α snr :=
    EReal.coe_nonneg.mp (hE' ▸ EReal.coe_ennreal_nonneg _)
  rwa [ENNReal.toReal_ofReal hnn] at h

/-- Representation (3) (`L^{1/\alpha}` norm form) of `awgnAlphaMI` under `HasTiltedOutputPDF`:
`(awgnAlphaMI α P snr).toReal =
  (α - 1)⁻¹ * log ((∫ f_Y(y; α * snr)^(1/α) dy) ^ α) + awgnDelta α snr`. -/
theorem awgnAlphaMI_toReal_eq_norm_rep (P : Measure ℝ) [IsProbabilityMeasure P] {α snr : ℝ}
    (hα0 : 0 < α) (hα1 : α ≠ 1) (hsnr : 0 < snr) (hfin : HasTiltedOutputPDF α P snr) :
    (awgnAlphaMI α P snr).toReal =
      (α - 1)⁻¹ * Real.log ((∫ y, awgnOutputPDF P (α * snr) y ^ (1 / α)) ^ α) +
        awgnDelta α snr := by
  have hpos : 0 < ∫ y, awgnOutputPDF P (α * snr) y ^ (1 / α) := hfin.2
  rw [awgnAlphaMI_toReal_eq_second P hα0 hα1 hsnr hfin, tiltedOutputPartition_def,
    Real.log_rpow hpos]
  ring

/-- Exponential identity `exp ((α - 1) * (awgnAlphaMI α P snr).toReal)` under
`HasTiltedOutputPDF`. -/
theorem exp_mul_awgnAlphaMI (P : Measure ℝ) [IsProbabilityMeasure P] {α snr : ℝ}
    (hα0 : 0 < α) (hα1 : α ≠ 1) (hsnr : 0 < snr) (hfin : HasTiltedOutputPDF α P snr) :
    Real.exp ((α - 1) * (awgnAlphaMI α P snr).toReal) =
      (∫ y, awgnOutputPDF P (α * snr) y ^ (1 / α)) ^ α *
        Real.exp ((α - 1) * awgnDelta α snr) := by
  have hpos : 0 < ∫ y, awgnOutputPDF P (α * snr) y ^ (1 / α) := hfin.2
  rw [awgnAlphaMI_toReal_eq_norm_rep P hα0 hα1 hsnr hfin, mul_add, ← mul_assoc,
    mul_inv_cancel₀ (sub_ne_zero.mpr hα1), one_mul, Real.exp_add,
    Real.exp_log (Real.rpow_pos_of_pos hpos _)]

/-- Exponential identity `exp (((α - 1) / α) * (awgnAlphaMI α P snr).toReal)` under
`HasTiltedOutputPDF`. -/
theorem exp_div_mul_awgnAlphaMI (P : Measure ℝ) [IsProbabilityMeasure P] {α snr : ℝ}
    (hα0 : 0 < α) (hα1 : α ≠ 1) (hsnr : 0 < snr) (hfin : HasTiltedOutputPDF α P snr) :
    Real.exp (((α - 1) / α) * (awgnAlphaMI α P snr).toReal) =
      (∫ y, awgnOutputPDF P (α * snr) y ^ (1 / α)) *
        Real.exp (((α - 1) / α) * awgnDelta α snr) := by
  have hpos : 0 < ∫ y, awgnOutputPDF P (α * snr) y ^ (1 / α) := hfin.2
  rw [awgnAlphaMI_toReal_eq_second P hα0 hα1 hsnr hfin, mul_add, ← mul_assoc,
    show ((α - 1) / α) * (α / (α - 1)) = 1 by field_simp [hα0.ne', sub_ne_zero.mpr hα1],
    one_mul, Real.exp_add, Real.exp_log hfin.2, tiltedOutputPartition_def]

/-- Representation (4) of `awgnAlphaMI` in `EReal`:
`I_α(X; snr) = h_{1/α}(X + (α * snr)^(-1/2) Z) - h_α(Z) + (1/2) log snr`. -/
theorem awgnAlphaMI_ereal_eq_diffEntropy_first (P : Measure ℝ) [IsProbabilityMeasure P]
    {α snr : ℝ} (hα0 : 0 < α) (hα1 : α ≠ 1) (hsnr : 0 < snr) :
    (awgnAlphaMI α P snr : EReal) =
      diffRenyiEntropyMeasure (ENNReal.ofReal (1 / α)) ((awgnKernel (α * snr)) ∘ₘ P) -
        (renyiDiffEntropy α (gaussianPDFReal 0 1) : EReal) +
        ((2⁻¹ * Real.log snr : ℝ) : EReal) := by
  have hαsnr : 0 < α * snr := mul_pos hα0 hsnr
  have hinv2 : 0 < (α * snr)⁻¹ := inv_pos.mpr hαsnr
  have h1α0 : ENNReal.ofReal (1 / α) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (one_div_pos.mpr hα0)).ne'
  have h1α1 : ENNReal.ofReal (1 / α) ≠ 1 := fun h ↦ by
    have h1 := congrArg ENNReal.toReal h
    rw [ENNReal.toReal_ofReal (one_div_pos.mpr hα0).le, ENNReal.toReal_one,
      div_eq_one_iff_eq hα0.ne'] at h1
    exact hα1 h1.symm
  have h1αtop : ENNReal.ofReal (1 / α) ≠ ⊤ := ENNReal.ofReal_ne_top
  have hm_out : AEMeasurable (awgnOutputPDF P (α * snr)) volume := by
    have hm_smooth : Measurable (gaussianSmoothedPDF P (α * snr)⁻¹) :=
      (continuous_iff_continuousAt.mpr fun y ↦
        (hasDerivAt_gaussianSmoothedPDF P hinv2 y).continuousAt).measurable
    have heq : awgnOutputPDF P (α * snr) = gaussianSmoothedPDF P (α * snr)⁻¹ := by
      ext y; exact awgnOutputPDF_def P (α * snr) y
    rw [heq]; exact hm_smooth.aemeasurable
  rw [awgnKernel_comp_eq_withDensity P hαsnr,
    diffRenyiEntropyMeasure_withDensity_ofReal _ hm_out,
    extendedDiffRenyiEntropy_of_ne h1α0 h1α1 h1αtop,
    ENNReal.toReal_ofReal (one_div_pos.mpr hα0).le,
    awgnAlphaMI_ereal_eq_second P hα0 hα1 hsnr, renyiDiffEntropy_stdGaussian_aux hα0 hα1]
  have hcoef : (1 - 1 / α)⁻¹ = α / (α - 1) := by field_simp [hα0.ne', sub_ne_zero.mpr hα1]
  have hdelta : awgnDelta α snr =
      -((2 * (α - 1))⁻¹ * Real.log α + 2⁻¹ * Real.log (2 * Real.pi)) + 2⁻¹ * Real.log snr := by
    rw [awgnDelta_def]; field_simp [sub_ne_zero.mpr hα1]; ring
  rw [hcoef]
  have hrpow : (fun x : ℝ ↦ ENNReal.ofReal (awgnOutputPDF P (α * snr) x) ^ (1 / α)) =
      fun x ↦ ENNReal.ofReal (awgnOutputPDF P (α * snr) x ^ (1 / α)) := by
    ext x
    have hx_nn : 0 ≤ awgnOutputPDF P (α * snr) x := by
      rw [awgnOutputPDF_def]; exact (gaussianSmoothedPDF_pos P hinv2 x).le
    exact ENNReal.ofReal_rpow_of_nonneg hx_nn (one_div_nonneg.mpr hα0.le)
  rw [hrpow]
  set X := (((α / (α - 1)) : ℝ) : EReal) *
    ENNReal.log (∫⁻ x, ENNReal.ofReal (awgnOutputPDF P (α * snr) x ^ (1 / α)) ∂volume)
  set hZ := (2 * (α - 1))⁻¹ * Real.log α + 2⁻¹ * Real.log (2 * Real.pi)
  change X + (awgnDelta α snr : EReal) = X - (hZ : EReal) + ((2⁻¹ * Real.log snr : ℝ) : EReal)
  induction X using EReal.rec with
  | bot => simp [sub_eq_add_neg]
  | coe x => rw [hdelta]; dsimp [hZ]; norm_cast; ring
  | top => rw [sub_eq_add_neg, ← EReal.coe_neg, EReal.top_add_coe, EReal.top_add_coe,
      EReal.top_add_coe]

/-- Finite real Representation (4) of `awgnAlphaMI` under `HasTiltedOutputPDF`. -/
theorem awgnAlphaMI_toReal_eq_diffEntropy_first (P : Measure ℝ) [IsProbabilityMeasure P]
    {α snr : ℝ} (hα0 : 0 < α) (hα1 : α ≠ 1) (hsnr : 0 < snr)
    (hfin : HasTiltedOutputPDF α P snr) :
    (awgnAlphaMI α P snr).toReal =
      renyiDiffEntropy (1 / α) (awgnOutputPDF P (α * snr)) -
        renyiDiffEntropy α (gaussianPDFReal 0 1) + 2⁻¹ * Real.log snr := by
  have h1α_ne : 1 / α ≠ 1 := fun h ↦ hα1 ((div_eq_one_iff_eq hα0.ne').mp h).symm
  rw [awgnAlphaMI_toReal_eq_second P hα0 hα1 hsnr hfin, renyiDiffEntropy_of_ne_one h1α_ne,
    ← tiltedOutputPartition_def, renyiDiffEntropy_stdGaussian_aux hα0 hα1, awgnDelta_def]
  field_simp [hα0.ne', sub_ne_zero.mpr hα1]; ring

/-- Representation (5) of `awgnAlphaMI` in `EReal`:
`I_α(X; snr) = h_{1/α}(√snr * X + α^(-1/2) Z) - h_α(Z)`. -/
theorem awgnAlphaMI_ereal_eq_diffEntropy_second (P : Measure ℝ) [IsProbabilityMeasure P]
    {α snr : ℝ} (hα0 : 0 < α) (hα1 : α ≠ 1) (hsnr : 0 < snr) :
    (awgnAlphaMI α P snr : EReal) =
      diffRenyiEntropyMeasure (ENNReal.ofReal (1 / α))
          ((P.map (fun x ↦ Real.sqrt snr * x)) ∗ gaussianReal 0 (Real.toNNReal α⁻¹)) -
        (renyiDiffEntropy α (gaussianPDFReal 0 1) : EReal) := by
  have hαsnr : 0 < α * snr := mul_pos hα0 hsnr
  have hsq : Real.sqrt snr ≠ 0 := (Real.sqrt_pos.mpr hsnr).ne'
  have hmap_smul :
      ((P.map (fun x ↦ Real.sqrt snr * x)) ∗ gaussianReal 0 (Real.toNNReal α⁻¹)) =
        ((awgnKernel (α * snr)) ∘ₘ P).map (fun y ↦ Real.sqrt snr • y) := by
    rw [awgnKernel_comp_eq_conv P hαsnr]
    have hgauss_map : gaussianReal 0 (Real.toNNReal α⁻¹) =
        (gaussianReal 0 (Real.toNNReal (α * snr)⁻¹)).map (fun z ↦ Real.sqrt snr * z) := by
      rw [gaussianReal_map_const_mul, mul_zero]; congr 1
      rw [← NNReal.coe_inj, NNReal.coe_mul, Real.coe_toNNReal _ (inv_pos.mpr hα0).le,
        Real.coe_toNNReal _ (inv_pos.mpr hαsnr).le]
      change α⁻¹ = Real.sqrt snr ^ 2 * (α * snr)⁻¹
      rw [Real.sq_sqrt hsnr.le]; field_simp [hα0.ne', hsnr.ne']
    rw [hgauss_map]
    refine Measure.ext_of_lintegral _ fun φ hφ ↦ ?_
    have hm_mul : Measurable fun x : ℝ ↦ Real.sqrt snr * x := measurable_const_mul _
    have hm_smul : Measurable fun y : ℝ ↦ Real.sqrt snr • y := measurable_const_smul _
    rw [Measure.lintegral_conv hφ, lintegral_map hφ hm_smul]
    change _ = ∫⁻ a, (φ ∘ fun y ↦ Real.sqrt snr • y) a
      ∂(P ∗ gaussianReal 0 (Real.toNNReal (α * snr)⁻¹))
    have hm_int : Measurable fun x : ℝ ↦ ∫⁻ y, φ (x + y)
        ∂(gaussianReal 0 (Real.toNNReal (α * snr)⁻¹)).map (fun z ↦ Real.sqrt snr * z) :=
      (hφ.comp measurable_add).lintegral_prod_right'
    rw [Measure.lintegral_conv (hφ.comp hm_smul), lintegral_map hm_int hm_mul]
    refine lintegral_congr fun x ↦ ?_
    rw [lintegral_map (f := fun y ↦ φ (Real.sqrt snr * x + y))
      (hφ.comp (measurable_const_add _)) hm_mul]
    exact lintegral_congr fun z ↦ by simp [smul_eq_mul, mul_add]
  have h1α0 : ENNReal.ofReal (1 / α) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (one_div_pos.mpr hα0)).ne'
  have h1α1 : ENNReal.ofReal (1 / α) ≠ 1 := fun h ↦ by
    have h1 := congrArg ENNReal.toReal h
    rw [ENNReal.toReal_ofReal (one_div_pos.mpr hα0).le, ENNReal.toReal_one,
      div_eq_one_iff_eq hα0.ne'] at h1
    exact hα1 h1.symm
  have hm_out : Measurable (awgnOutputPDF P (α * snr)) := by
    have hm_smooth : Measurable (gaussianSmoothedPDF P (α * snr)⁻¹) :=
      (continuous_iff_continuousAt.mpr fun y ↦
        (hasDerivAt_gaussianSmoothedPDF P (inv_pos.mpr hαsnr) y).continuousAt).measurable
    have heq : awgnOutputPDF P (α * snr) = gaussianSmoothedPDF P (α * snr)⁻¹ :=
      funext fun y ↦ awgnOutputPDF_def P (α * snr) y
    rw [heq]; exact hm_smooth
  rw [awgnAlphaMI_ereal_eq_diffEntropy_first P hα0 hα1 hsnr, hmap_smul,
    awgnKernel_comp_eq_withDensity P hαsnr,
    diffRenyiEntropyMeasure_map_smul_of_ne hsq h1α0 h1α1 ENNReal.ofReal_ne_top hm_out,
    abs_of_pos (Real.sqrt_pos.mpr hsnr), Real.log_sqrt hsnr.le]
  set A := diffRenyiEntropyMeasure (ENNReal.ofReal (1 / α))
    (volume.withDensity fun y ↦ ENNReal.ofReal (awgnOutputPDF P (α * snr) y))
  set hZ := renyiDiffEntropy α (gaussianPDFReal 0 1)
  induction A using EReal.rec with
  | bot => simp [sub_eq_add_neg]
  | coe a => norm_cast; ring
  | top => simp only [sub_eq_add_neg, ← EReal.coe_neg, EReal.top_add_coe]

/-- Data-processing monotonicity of `awgnAlphaMI` in `snr`: for every `α > 0` (including
`α = 1`), every input probability measure `P`, and `0 < snr₁ ≤ snr₂`,
`awgnAlphaMI α P snr₁ ≤ awgnAlphaMI α P snr₂`. -/
theorem awgnAlphaMI_mono_snr (P : Measure ℝ) [IsProbabilityMeasure P] {α snr₁ snr₂ : ℝ}
    (hsnr₁ : 0 < snr₁) (hle : snr₁ ≤ snr₂) :
    awgnAlphaMI α P snr₁ ≤ awgnAlphaMI α P snr₂ := by
  have hsnr₂ : 0 < snr₂ := hsnr₁.trans_le hle
  let δ : ℝ := snr₁⁻¹ - snr₂⁻¹
  have hδ : 0 ≤ δ := sub_nonneg.mpr (inv_anti₀ hsnr₁ hle)
  let η : Kernel ℝ ℝ := ⟨fun y ↦ gaussianReal y (Real.toNNReal δ),
    measurable_gaussianReal.comp (measurable_id.prodMk measurable_const)⟩
  let _ : IsMarkovKernel η := ⟨fun y ↦ by
    change IsProbabilityMeasure (gaussianReal y (Real.toNNReal δ)); infer_instance⟩
  have hdeg : η ∘ₖ awgnKernel snr₂ = awgnKernel snr₁ := by
    ext x s hs
    rw [Kernel.comp_apply' _ _ _ hs, awgnKernel_of_pos hsnr₂, awgnKernel_of_pos hsnr₁]
    have hcomp_conv : η ∘ₘ gaussianReal x (Real.toNNReal snr₂⁻¹) =
        gaussianReal x (Real.toNNReal snr₂⁻¹) ∗ gaussianReal 0 (Real.toNNReal δ) := by
      refine Measure.ext_of_lintegral _ fun φ hφ ↦ ?_
      rw [Measure.lintegral_bind η.measurable.aemeasurable hφ.aemeasurable,
        Measure.lintegral_conv hφ]
      refine lintegral_congr fun y ↦ ?_
      change ∫⁻ z, φ z ∂gaussianReal y (Real.toNNReal δ) = _
      rw [show gaussianReal y (Real.toNNReal δ) =
          (gaussianReal 0 (Real.toNNReal δ)).map (y + ·) by
        rw [gaussianReal_map_const_add, zero_add], lintegral_map hφ (measurable_const_add _)]
    rw [← Measure.bind_apply hs η.aemeasurable, hcomp_conv, gaussianReal_conv_gaussianReal,
      add_zero]
    congr 2; ext; simp only [NNReal.coe_add]
    rw [Real.coe_toNNReal _ (inv_pos.mpr hsnr₂).le, Real.coe_toNNReal _ hδ,
      Real.coe_toNNReal _ (inv_pos.mpr hsnr₁).le]
    dsimp [δ]; ring
  let Φ : Kernel (ℝ × ℝ) (ℝ × ℝ) := Kernel.id ∥ₖ η
  let _ : IsMarkovKernel Φ := inferInstance
  have hleft : Φ ∘ₘ (P ⊗ₘ awgnKernel snr₂) = P ⊗ₘ awgnKernel snr₁ := by
    ext E hE
    rw [Measure.bind_apply hE Φ.aemeasurable, Measure.lintegral_compProd (Φ.measurable_coe hE),
      Measure.compProd_apply hE]
    have hη_comp : ∀ x : ℝ, (η ∘ₘ awgnKernel snr₂ x) (Prod.mk x ⁻¹' E) =
        awgnKernel snr₁ x (Prod.mk x ⁻¹' E) := fun x ↦
      congrArg (fun μ : Measure ℝ ↦ μ (Prod.mk x ⁻¹' E)) (by rw [← Kernel.comp_apply, hdeg])
    refine lintegral_congr fun x ↦ ?_
    rw [← hη_comp x, Measure.bind_apply (measurable_prodMk_left hE) η.aemeasurable]
    refine lintegral_congr fun y ↦ ?_
    dsimp [Φ]; rw [Kernel.parallelComp_apply' (hs := hE), Kernel.id_apply, lintegral_dirac']
    exact measurable_measure_prodMk_left hE
  have hright : ∀ Q : Measure ℝ, [IsProbabilityMeasure Q] →
      Φ ∘ₘ (P.prod Q) = P.prod (η ∘ₘ Q) := fun Q _ ↦ by
    symm; refine Measure.prod_eq fun A B hA hB ↦ ?_
    rw [Measure.bind_apply (hA.prod hB) Φ.aemeasurable,
      lintegral_prod _ (Φ.measurable_coe (hA.prod hB)).aemeasurable]
    have hprod_id : ∀ x y : ℝ, Φ (x, y) (A ×ˢ B) = A.indicator 1 x * η y B := fun x y ↦ by
      dsimp [Φ]; rw [Kernel.parallelComp_apply_prod, Kernel.id_apply, Measure.dirac_apply' _ hA]
    simp_rw [hprod_id, show ∀ x : ℝ, ∫⁻ y, A.indicator 1 x * η y B ∂Q =
        A.indicator 1 x * (η ∘ₘ Q) B from fun x ↦ by
      rw [lintegral_const_mul _ (η.measurable_coe hB), Measure.bind_apply hB η.aemeasurable]]
    rw [lintegral_mul_const _ ((measurable_one : Measurable (1 : ℝ → ℝ≥0∞)).indicator hA),
      lintegral_indicator_one hA]
  rw [awgnAlphaMI_def, awgnAlphaMI_def, sibsonMutualInfo_def, sibsonMutualInfo_def]
  refine le_sInf ?_; rintro _ ⟨Q, hQ, rfl⟩
  let _ : IsProbabilityMeasure Q := hQ
  let _ : IsProbabilityMeasure (η ∘ₘ Q) := inferInstance
  dsimp only
  calc sInf ((fun Q' : Measure ℝ ↦
          renyiDiv (ENNReal.ofReal α) (P ⊗ₘ awgnKernel snr₁) (P.prod Q')) ''
          {Q' : Measure ℝ | IsProbabilityMeasure Q'})
      ≤ renyiDiv (ENNReal.ofReal α) (P ⊗ₘ awgnKernel snr₁) (P.prod (η ∘ₘ Q)) :=
        sInf_le ⟨η ∘ₘ Q, inferInstance, rfl⟩
    _ = renyiDiv (ENNReal.ofReal α) (Φ ∘ₘ (P ⊗ₘ awgnKernel snr₂)) (Φ ∘ₘ (P.prod Q)) := by
        rw [hleft, hright Q]
    _ ≤ renyiDiv (ENNReal.ofReal α) (P ⊗ₘ awgnKernel snr₂) (P.prod Q) :=
        renyiDiv_comp_right_le _ Φ

end

end Papers.arxiv_2604_10922
