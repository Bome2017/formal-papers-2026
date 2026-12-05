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

public import Papers.arxiv_2604_10922.QuantizerInfoDim
public import Papers.arxiv_2604_10922.UniformNoiseChannel

import PaperLib.Data.EReal.Scaling
import PaperLib.InformationTheory.Renyi.DataProcessing
import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Function.Floor

/-!
# Uniform-Noise Closed-Ball Bounds and High-SNR Information Dimension (`arXiv:2604.10922v3`)

Scale-tripling bounds for the additive uniform noise channel, closed-ball functional sandwich
bounds via $g_\alpha(\mathsf{X}, \varepsilon)$, two-sided comparison between Gaussian
$\alpha$-mutual information and $g_\alpha(\mathsf{X}, \varepsilon)$, and the high-SNR
characterization of Gaussian $\alpha$-mutual information in terms of Rényi information dimension
$d_{1/\alpha}(\mathsf{X})$ for Milanian, Dytso, and Cardone, *"$\alpha$-Mutual Information for the
Gaussian Noise Channel"* (`arXiv:2604.10922v3`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2604_10922.closedBallInf_three_mul_div_two`,
  `Papers.arxiv_2604_10922.uniformAlphaMI_three_mul_le`,
  `Papers.arxiv_2604_10922.uniformAlphaMI_le_three_mul_add`,
  `Papers.arxiv_2604_10922.uniformAlphaMI_lt_top_iff_three_mul_lt_top`,
  `Papers.arxiv_2604_10922.uniformAlphaMI_toReal_bounds_three_mul`:
  three-ball covering of $\mathcal{B}_\infty(y, 3\varepsilon / 2)$ and two-sided comparison
  between $I_\alpha(\mathsf{X}; \mathsf{Y}_\varepsilon)$ and
  $I_\alpha(\mathsf{X}; \mathsf{Y}_{3\varepsilon})$.
- `Papers.arxiv_2604_10922.uniformBallG`,
  `Papers.arxiv_2604_10922.uniformBallG_div_neg_log_eq_renyiBallRatio`,
  `Papers.arxiv_2604_10922.uniformBallG_le_uniformAlphaMI`,
  `Papers.arxiv_2604_10922.uniformAlphaMI_toReal_le_uniformBallG_add`,
  `Papers.arxiv_2604_10922.uniformBallG_lt_top_iff_uniformAlphaMI_lt_top`:
  closed-ball Rényi functional $g_\alpha(\mathsf{X}, \varepsilon)$, bridge to `renyiBallRatio`, and
  lower and upper bounds against $I_\alpha(\mathsf{X}; \mathsf{Y}_\varepsilon)$.
- `Papers.arxiv_2604_10922.uniformAlphaMI_lt_top_iff_floor_lt_top`,
  `Papers.arxiv_2604_10922.uniformAlphaMI_lt_top_of_floor_lt_top`,
  `Papers.arxiv_2604_10922.awgnBallLowerConst`, `Papers.arxiv_2604_10922.awgnBallUpperConst`,
  `Papers.arxiv_2604_10922.awgnAlphaMI_toReal_bounds_uniformBallG`:
  finiteness equivalence with $H_{1/\alpha}(\lfloor \mathsf{X} \rfloor)$ and
  uniform-in-$\varepsilon$ additive bounds between
  $I_\alpha(\mathsf{X}; \mathsf{X} + \varepsilon \mathsf{Z})$ and
  $g_\alpha(\mathsf{X}, \varepsilon)$.
- `Papers.arxiv_2604_10922.liminf_awgnAlphaMI_div_half_log_eq_lowerRenyiInfoDim`,
  `Papers.arxiv_2604_10922.limsup_awgnAlphaMI_div_half_log_eq_upperRenyiInfoDim`,
  `Papers.arxiv_2604_10922.hasRenyiInfoDim_iff_tendsto_awgnAlphaMI_div_half_log`,
  `Papers.arxiv_2604_10922.tendsto_awgnAlphaMI_toReal_div_half_log_of_hasRenyiInfoDim`:
  high-SNR limit $\lim_{\mathrm{snr} \to \infty} I_\alpha(\mathsf{X}; \mathrm{snr}) /
  (\frac{1}{2}\log \mathrm{snr}) = d_{1/\alpha}(\mathsf{X})$.

## Source correspondence

- Lemma 7 `\label{lemma:BoundsUnifEpsWith3Eps}`, `\label{app:BoundsUnifEpsWith3Eps}`
  (`ArXiv_Revision_v2.tex:1076-1086`, `3108-3145`): `closedBallInf_three_mul_div_two`,
  `uniformAlphaMI_three_mul_le`, `uniformAlphaMI_le_three_mul_add`,
  `uniformAlphaMI_lt_top_iff_three_mul_lt_top`, `uniformAlphaMI_toReal_bounds_three_mul`.
- Lemma 8 `\label{lemma:UBIAlphaUniWithG}`, `\label{app:UBIAlphaUniWithG}`
  (`ArXiv_Revision_v2.tex:1088-1108`, `3147-3235`): `uniformBallG`, `uniformBallG_eq_inv_rpow`,
  `uniformBallG_div_neg_log_eq_renyiBallRatio`, `uniformBallG_le_uniformAlphaMI`,
  `uniformAlphaMI_toReal_le_uniformBallG_add`, `uniformBallG_lt_top_iff_uniformAlphaMI_lt_top`.
- Proposition 9 `\label{prop:BoundsGaussian}` (`ArXiv_Revision_v2.tex:1112-1178`):
  `uniformAlphaMI_lt_top_iff_floor_lt_top`, `uniformAlphaMI_lt_top_of_floor_lt_top`,
  `awgnBallLowerConst`, `awgnBallUpperConst`, `awgnAlphaMI_toReal_bounds_uniformBallG`.
- Corollary 2 `\label{cor:InfoDim}` (`ArXiv_Revision_v2.tex:1181-1205`):
  `liminf_awgnAlphaMI_div_half_log_eq_lowerRenyiInfoDim`,
  `limsup_awgnAlphaMI_div_half_log_eq_upperRenyiInfoDim`,
  `hasRenyiInfoDim_iff_tendsto_awgnAlphaMI_div_half_log`,
  `tendsto_awgnAlphaMI_toReal_div_half_log_of_hasRenyiInfoDim`.
-/

public section

namespace Papers.arxiv_2604_10922

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

noncomputable section

/-! ### Scale-Tripling Bounds for Uniform-Noise $\alpha$-Mutual Information -/

/-- Three-ball decomposition $\mathcal{B}_\infty(y, \frac{3}{2}\varepsilon) =
\mathcal{B}_\infty(y - \varepsilon, \frac{1}{2}\varepsilon) \cup
\mathcal{B}_\infty(y, \frac{1}{2}\varepsilon) \cup
\mathcal{B}_\infty(y + \varepsilon, \frac{1}{2}\varepsilon)$ for $\varepsilon \ge 0$. -/
theorem closedBallInf_three_mul_div_two (y : ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    closedBallInf y (3 * ε / 2) = closedBallInf (y - ε) (ε / 2) ∪ closedBallInf y (ε / 2) ∪
      closedBallInf (y + ε) (ε / 2) := by
  ext x; simp only [mem_union, mem_closedBallInf]
  refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun h ↦ ?_⟩
  · by_cases hx1 : x ≤ y - ε / 2
    · exact Or.inl (Or.inl ⟨by linarith, by linarith⟩)
    · by_cases hx2 : x ≤ y + ε / 2
      · exact Or.inl (Or.inr ⟨by linarith, hx2⟩)
      · exact Or.inr ⟨by linarith, by linarith⟩
  · rcases h with (⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

private def threePointShiftKernel (ε : ℝ) : Kernel ℝ ℝ where
  toFun y := (3⁻¹ : ℝ≥0∞) • Measure.dirac (y - ε) + (3⁻¹ : ℝ≥0∞) • Measure.dirac y +
    (3⁻¹ : ℝ≥0∞) • Measure.dirac (y + ε)
  measurable' := Measure.measurable_of_measurable_coe _ fun s hs ↦ by
    simp only [add_apply, smul_apply, Measure.dirac_apply' _ hs, smul_eq_mul]
    exact ((measurable_const.mul ((measurable_one : Measurable (1 : ℝ → ℝ≥0∞)).indicator
      (hs.preimage (measurable_id.sub measurable_const)))).add
      (measurable_const.mul ((measurable_one : Measurable (1 : ℝ → ℝ≥0∞)).indicator hs))).add
      (measurable_const.mul ((measurable_one : Measurable (1 : ℝ → ℝ≥0∞)).indicator
        (hs.preimage (measurable_id.add measurable_const))))

private instance instIsMarkovKernelThreePointShiftKernel (ε : ℝ) :
    IsMarkovKernel (threePointShiftKernel ε) :=
  ⟨fun y ↦ ⟨by
    change ((3⁻¹ : ℝ≥0∞) • Measure.dirac (y - ε) + (3⁻¹ : ℝ≥0∞) • Measure.dirac y +
      (3⁻¹ : ℝ≥0∞) • Measure.dirac (y + ε)) Set.univ = 1
    simp only [add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [show (3⁻¹ : ℝ≥0∞) + 3⁻¹ + 3⁻¹ = 3 * 3⁻¹ by ring,
      ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]⟩⟩

private lemma volume_preimage_add_const_inter_Ioc {s : Set ℝ} (hs : MeasurableSet s)
    (a b c : ℝ) :
    volume ((fun y : ℝ ↦ y + c) ⁻¹' s ∩ Set.Ioc a b) = volume (s ∩ Set.Ioc (a + c) (b + c)) := by
  have heq : ((fun y : ℝ ↦ y + c) ⁻¹' s ∩ Set.Ioc a b).indicator (1 : ℝ → ℝ≥0∞) =
      fun y ↦ (s ∩ Set.Ioc (a + c) (b + c)).indicator 1 (y + c) := by
    ext y; by_cases hy : y + c ∈ s ∩ Set.Ioc (a + c) (b + c)
    · have hy' : y ∈ (fun z : ℝ ↦ z + c) ⁻¹' s ∩ Set.Ioc a b :=
        ⟨hy.1, by linarith [hy.2.1], by linarith [hy.2.2]⟩
      rw [Set.indicator_of_mem hy', Set.indicator_of_mem hy]; rfl
    · have hy' : y ∉ (fun z : ℝ ↦ z + c) ⁻¹' s ∩ Set.Ioc a b := fun h ↦
        hy ⟨h.1, by linarith [h.2.1], by linarith [h.2.2]⟩
      rw [Set.indicator_of_notMem hy', Set.indicator_of_notMem hy]
  rw [← lintegral_indicator_one ((hs.preimage (measurable_add_const c)).inter measurableSet_Ioc),
    heq, lintegral_add_right_eq_self (fun u ↦ (s ∩ Set.Ioc (a + c) (b + c)).indicator 1 u) c,
    lintegral_indicator_one (hs.inter measurableSet_Ioc)]

private lemma threePointShiftKernel_comp_uniformNoiseKernel {ε : ℝ} (hε : 0 < ε) :
    threePointShiftKernel ε ∘ₖ uniformNoiseKernel ε = uniformNoiseKernel (3 * ε) := by
  have h3ε : 0 < 3 * ε := by positivity
  ext x s hs
  rw [Kernel.comp_apply' _ _ _ hs, uniformNoiseKernel_of_pos hε, uniformNoiseKernel_of_pos h3ε,
    TauCeti.Probability.uniformMeasure_apply,
    show (x + 3 * ε / 2) - (x - 3 * ε / 2) = 3 * ε by ring]
  have hpt : ∀ y : ℝ, threePointShiftKernel ε y s =
      (3⁻¹ : ℝ≥0∞) * (s.indicator 1 (y + -ε) + s.indicator 1 (y + 0) + s.indicator 1 (y + ε)) :=
    fun y ↦ by
      change ((3⁻¹ : ℝ≥0∞) • Measure.dirac (y - ε) + (3⁻¹ : ℝ≥0∞) • Measure.dirac y +
        (3⁻¹ : ℝ≥0∞) • Measure.dirac (y + ε)) s = _
      simp only [add_apply, smul_apply, Measure.dirac_apply' _ hs, smul_eq_mul, sub_eq_add_neg,
        add_zero]; ring
  simp_rw [hpt]
  have hm_ind : ∀ c : ℝ, Measurable fun y : ℝ ↦ (s.indicator (1 : ℝ → ℝ≥0∞)) (y + c) := fun c ↦
    ((measurable_one : Measurable (1 : ℝ → ℝ≥0∞)).indicator hs).comp (measurable_add_const c)
  have hm12 : Measurable fun y : ℝ ↦
      (s.indicator (1 : ℝ → ℝ≥0∞)) (y + -ε) + s.indicator 1 (y + 0) := (hm_ind (-ε)).add (hm_ind 0)
  have hm123 : Measurable fun y : ℝ ↦ (s.indicator (1 : ℝ → ℝ≥0∞)) (y + -ε) +
      s.indicator 1 (y + 0) + s.indicator 1 (y + ε) := hm12.add (hm_ind ε)
  rw [lintegral_const_mul _ hm123, lintegral_add_left hm12, lintegral_add_left (hm_ind (-ε))]
  have hcalc : ∀ c : ℝ, ∫⁻ y, s.indicator 1 (y + c) ∂
      TauCeti.Probability.uniformMeasure (x - ε / 2) (x + ε / 2) =
      (ENNReal.ofReal ε)⁻¹ * volume (s ∩ Set.Ioc (x - ε / 2 + c) (x + ε / 2 + c)) := fun c ↦ by
    change ∫⁻ y, ((fun z : ℝ ↦ z + c) ⁻¹' s).indicator 1 y ∂_ = _
    rw [lintegral_indicator_one (hs.preimage (measurable_add_const c)),
      TauCeti.Probability.uniformMeasure_apply, show (x + ε / 2) - (x - ε / 2) = ε by ring,
      volume_preimage_add_const_inter_Ioc hs]
  rw [hcalc (-ε), hcalc 0, hcalc ε, add_zero, add_zero, ← mul_add, ← mul_add, ← mul_assoc,
    show (3⁻¹ : ℝ≥0∞) * (ENNReal.ofReal ε)⁻¹ = (ENNReal.ofReal (3 * ε))⁻¹ by
      rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3), ENNReal.ofReal_ofNat,
        ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]]
  congr 1
  have hd12 : Disjoint (s ∩ Set.Ioc (x - ε / 2 + -ε) (x + ε / 2 + -ε))
      (s ∩ Set.Ioc (x - ε / 2) (x + ε / 2)) :=
    Set.disjoint_iff.mpr fun z ⟨⟨_, _, hz1⟩, ⟨_, hz2, _⟩⟩ ↦ by linarith
  have hd123 : Disjoint
      ((s ∩ Set.Ioc (x - ε / 2 + -ε) (x + ε / 2 + -ε)) ∪ (s ∩ Set.Ioc (x - ε / 2) (x + ε / 2)))
      (s ∩ Set.Ioc (x - ε / 2 + ε) (x + ε / 2 + ε)) :=
    Set.disjoint_iff.mpr fun z ⟨hzL, ⟨_, hzR, _⟩⟩ ↦ by
      rcases hzL with ⟨_, _, h1⟩ | ⟨_, _, h2⟩ <;> linarith
  rw [← measure_union hd12 (hs.inter measurableSet_Ioc),
    ← measure_union hd123 (hs.inter measurableSet_Ioc)]
  congr 1; ext z; simp only [mem_union, mem_inter_iff, mem_Ioc]
  refine ⟨fun h ↦ ?_, fun ⟨hz, h1, h2⟩ ↦ ?_⟩
  · rcases h with (⟨hz, h1, h2⟩ | ⟨hz, h1, h2⟩) | ⟨hz, h1, h2⟩ <;>
      exact ⟨hz, by linarith, by linarith⟩
  · by_cases hz1 : z ≤ x + ε / 2 + -ε
    · exact Or.inl (Or.inl ⟨hz, by linarith, hz1⟩)
    · by_cases hz2 : z ≤ x + ε / 2
      · exact Or.inl (Or.inr ⟨hz, by linarith, hz2⟩)
      · exact Or.inr ⟨hz, by linarith, by linarith⟩

/-- Data-processing monotonicity $I_\alpha(\mathsf{X}; \mathsf{Y}_{3\varepsilon}) \le
I_\alpha(\mathsf{X}; \mathsf{Y}_\varepsilon)$ for all $\alpha \in \mathbb{R}$ and
$\varepsilon > 0$. -/
theorem uniformAlphaMI_three_mul_le (P : Measure ℝ) [IsProbabilityMeasure P] {α ε : ℝ}
    (hε : 0 < ε) : uniformAlphaMI α P (3 * ε) ≤ uniformAlphaMI α P ε := by
  let η := threePointShiftKernel ε
  let Φ : Kernel (ℝ × ℝ) (ℝ × ℝ) := Kernel.id ∥ₖ η
  have hdeg := threePointShiftKernel_comp_uniformNoiseKernel hε
  have hleft : Φ ∘ₘ (P ⊗ₘ uniformNoiseKernel ε) = P ⊗ₘ uniformNoiseKernel (3 * ε) := by
    ext E hE
    rw [Measure.bind_apply hE Φ.aemeasurable, Measure.lintegral_compProd (Φ.measurable_coe hE),
      Measure.compProd_apply hE]
    refine lintegral_congr fun x ↦ ?_
    have hη_comp : (η ∘ₘ uniformNoiseKernel ε x) (Prod.mk x ⁻¹' E) =
        uniformNoiseKernel (3 * ε) x (Prod.mk x ⁻¹' E) :=
      congrArg (fun μ : Measure ℝ ↦ μ (Prod.mk x ⁻¹' E)) (by rw [← Kernel.comp_apply, hdeg])
    rw [← hη_comp, Measure.bind_apply (measurable_prodMk_left hE) η.aemeasurable]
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
  rw [uniformAlphaMI_def, uniformAlphaMI_def, sibsonMutualInfo_def, sibsonMutualInfo_def]
  refine le_sInf ?_; rintro _ ⟨Q, hQ, rfl⟩
  let _ : IsProbabilityMeasure Q := hQ
  let _ : IsProbabilityMeasure (η ∘ₘ Q) := inferInstance
  dsimp only
  calc sInf ((fun Q' : Measure ℝ ↦
          renyiDiv (ENNReal.ofReal α) (P ⊗ₘ uniformNoiseKernel (3 * ε)) (P.prod Q')) ''
          {Q' : Measure ℝ | IsProbabilityMeasure Q'})
      ≤ renyiDiv (ENNReal.ofReal α) (P ⊗ₘ uniformNoiseKernel (3 * ε)) (P.prod (η ∘ₘ Q)) :=
        sInf_le ⟨η ∘ₘ Q, inferInstance, rfl⟩
    _ = renyiDiv (ENNReal.ofReal α) (Φ ∘ₘ (P ⊗ₘ uniformNoiseKernel ε)) (Φ ∘ₘ (P.prod Q)) := by
        rw [hleft, hright Q]
    _ ≤ renyiDiv (ENNReal.ofReal α) (P ⊗ₘ uniformNoiseKernel ε) (P.prod Q) :=
        renyiDiv_comp_right_le _ Φ

private lemma rpow_add_three_le_of_one_le {a b c p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hp : 1 ≤ p) : (a + b + c) ^ p ≤ (3 : ℝ) ^ (p - 1) * (a ^ p + b ^ p + c ^ p) := by
  have hconv := (convexOn_rpow hp).map_sum_le (t := (Finset.univ : Finset (Fin 3)))
    (w := fun _ ↦ (1 / 3 : ℝ)) (p := ![a, b, c]) (fun _ _ ↦ by norm_num)
    (by norm_num [Fin.sum_univ_three]) (fun i _ ↦ by fin_cases i <;> simp [ha, hb, hc])
  simp only [Fin.sum_univ_three, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at hconv
  have hmul := mul_le_mul_of_nonneg_left hconv (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 3) p)
  have hL : (3 : ℝ) ^ p * (1 / 3 * a + 1 / 3 * b + 1 / 3 * c) ^ p = (a + b + c) ^ p := by
    rw [← Real.mul_rpow (by norm_num) (by positivity)]; congr 1; ring
  have h3 : (3 : ℝ) ^ p * (1 / 3 : ℝ) = (3 : ℝ) ^ (p - 1) := by
    rw [one_div, ← Real.rpow_neg_one 3, ← Real.rpow_add (by norm_num : (0 : ℝ) < 3), sub_eq_add_neg]
  have hR : (3 : ℝ) ^ p * (1 / 3 * a ^ p + 1 / 3 * b ^ p + 1 / 3 * c ^ p) =
      (3 : ℝ) ^ (p - 1) * (a ^ p + b ^ p + c ^ p) := by
    rw [show (3 : ℝ) ^ p * (1 / 3 * a ^ p + 1 / 3 * b ^ p + 1 / 3 * c ^ p) =
      ((3 : ℝ) ^ p * (1 / 3)) * (a ^ p + b ^ p + c ^ p) by ring, h3]
  linarith

private lemma ennreal_rpow_add_three_le_of_one_le {A B C : ℝ≥0∞} (hA : A ≠ ∞) (hB : B ≠ ∞)
    (hC : C ≠ ∞) {p : ℝ} (hp : 1 ≤ p) :
    (A + B + C) ^ p ≤ ENNReal.ofReal ((3 : ℝ) ^ (p - 1)) * (A ^ p + B ^ p + C ^ p) := by
  have hp0 : 0 ≤ p := zero_le_one.trans hp
  rw [← ENNReal.ofReal_toReal hA, ← ENNReal.ofReal_toReal hB, ← ENNReal.ofReal_toReal hC,
    ← ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
    ← ENNReal.ofReal_add (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
      ENNReal.toReal_nonneg, ENNReal.ofReal_rpow_of_nonneg (by positivity) hp0,
    ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hp0,
    ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hp0,
    ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hp0,
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (rpow_add_three_le_of_one_le ENNReal.toReal_nonneg
    ENNReal.toReal_nonneg ENNReal.toReal_nonneg hp)

private lemma lintegral_three_shifts_closedBallInf (P : Measure ℝ) [SFinite P] {u β : ℝ} :
    ∫⁻ y, (P (closedBallInf (y - u) (u / 2)) ^ β + P (closedBallInf y (u / 2)) ^ β +
        P (closedBallInf (y + u) (u / 2)) ^ β) ∂volume =
      3 * ∫⁻ y, P (closedBallInf y (u / 2)) ^ β ∂volume := by
  have hm_pow : Measurable fun y : ℝ ↦ P (closedBallInf y (u / 2)) ^ β :=
    (measurable_measure_closedBallInf P (u / 2)).pow_const β
  have hm_sub : Measurable fun y : ℝ ↦ P (closedBallInf (y - u) (u / 2)) ^ β :=
    hm_pow.comp (measurable_id.sub measurable_const)
  have hm12 : Measurable fun y : ℝ ↦
      P (closedBallInf (y - u) (u / 2)) ^ β + P (closedBallInf y (u / 2)) ^ β := hm_sub.add hm_pow
  rw [lintegral_add_left hm12 (fun y ↦ P (closedBallInf (y + u) (u / 2)) ^ β),
    lintegral_add_left hm_sub (fun y ↦ P (closedBallInf y (u / 2)) ^ β),
    lintegral_sub_right_eq_self (fun z ↦ P (closedBallInf z (u / 2)) ^ β) u,
    lintegral_add_right_eq_self (fun z ↦ P (closedBallInf z (u / 2)) ^ β) u]; ring

/-- Scale-tripling upper bound $I_\alpha(\mathsf{X}; \mathsf{Y}_\varepsilon) \le
I_\alpha(\mathsf{X}; \mathsf{Y}_{3\varepsilon}) + \max\left\{1, \frac{\alpha}{\alpha - 1}\right\}
\log 3$ in `ℝ≥0∞` for all $\alpha \in (0, 1) \cup (1, \infty)$ and $\varepsilon > 0$. -/
theorem uniformAlphaMI_le_three_mul_add (P : Measure ℝ) [IsProbabilityMeasure P] {α ε : ℝ}
    (hα0 : 0 < α) (hα1 : α ≠ 1) (hε : 0 < ε) :
    uniformAlphaMI α P ε ≤
      uniformAlphaMI α P (3 * ε) + ENNReal.ofReal (max 1 (α / (α - 1)) * Real.log 3) := by
  have h3ε : 0 < 3 * ε := by positivity
  let J₁ : ℝ≥0∞ := ∫⁻ y, P (closedBallInf y (ε / 2)) ^ (1 / α) ∂volume
  let J₃ : ℝ≥0∞ := ∫⁻ y, P (closedBallInf y (3 * ε / 2)) ^ (1 / α) ∂volume
  have hJ₁_pos : 0 < J₁ := lintegral_closedBallInf_rpow_pos P hα0 hε
  have hJ₃_pos : 0 < J₃ := lintegral_closedBallInf_rpow_pos P hα0 h3ε
  have hlog3_nn : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  rcases lt_or_gt_of_ne hα1 with hlt1 | hgt1
  · have hmax : max 1 (α / (α - 1)) = 1 :=
      max_eq_left ((div_neg_of_pos_of_neg hα0 (sub_neg.mpr hlt1)).le.trans zero_le_one)
    have hJ₁_top : J₁ ≠ ∞ :=
      ((lintegral_closedBallInf_rpow_le_of_lt_one P hα0 hlt1 hε).trans_lt ENNReal.ofReal_lt_top).ne
    have hJ₃_top : J₃ ≠ ∞ :=
      ((lintegral_closedBallInf_rpow_le_of_lt_one P hα0 hlt1 h3ε).trans_lt ENNReal.ofReal_lt_top).ne
    have hJ₃_le : J₃ ≤ ENNReal.ofReal ((3 : ℝ) ^ (1 / α)) * J₁ := by
      have hm_pow : Measurable fun y : ℝ ↦ P (closedBallInf y (ε / 2)) ^ (1 / α) :=
        (measurable_measure_closedBallInf P (ε / 2)).pow_const (1 / α)
      have hm_sum : Measurable fun y : ℝ ↦ P (closedBallInf (y - ε) (ε / 2)) ^ (1 / α) +
          P (closedBallInf y (ε / 2)) ^ (1 / α) +
          P (closedBallInf (y + ε) (ε / 2)) ^ (1 / α) :=
        ((hm_pow.comp (measurable_id.sub measurable_const)).add hm_pow).add
          (hm_pow.comp (measurable_id.add measurable_const))
      calc J₃ ≤ ∫⁻ y, ENNReal.ofReal ((3 : ℝ) ^ (1 / α - 1)) *
              (P (closedBallInf (y - ε) (ε / 2)) ^ (1 / α) + P (closedBallInf y (ε / 2)) ^ (1 / α) +
                P (closedBallInf (y + ε) (ε / 2)) ^ (1 / α)) ∂volume := lintegral_mono fun y ↦ by
            refine (ENNReal.rpow_le_rpow ?_ (one_div_nonneg.mpr hα0.le)).trans
              (ennreal_rpow_add_three_le_of_one_le (measure_ne_top P _) (measure_ne_top P _)
                (measure_ne_top P _) (one_lt_one_div hα0 hlt1).le)
            rw [closedBallInf_three_mul_div_two y hε.le]
            exact (measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)
        _ = ENNReal.ofReal ((3 : ℝ) ^ (1 / α - 1)) * (3 * J₁) := by
            rw [lintegral_const_mul _ hm_sum, lintegral_three_shifts_closedBallInf P]
        _ = ENNReal.ofReal ((3 : ℝ) ^ (1 / α)) * J₁ := by
            rw [← mul_assoc, show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by norm_num,
              ← ENNReal.ofReal_mul (by positivity)]
            congr 2; conv_lhs => rhs; rw [← Real.rpow_one 3]
            rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 3), sub_add_cancel]
    have hfin1 := (uniformAlphaMI_lt_top_iff_lintegral_ne_top P hα0 hα1 hε).mpr hJ₁_top
    have hfin3 := (uniformAlphaMI_lt_top_iff_lintegral_ne_top P hα0 hα1 h3ε).mpr hJ₃_top
    rw [hmax, one_mul, ← ENNReal.ofReal_toReal hfin1.ne, ← ENNReal.ofReal_toReal hfin3.ne,
      ← ENNReal.ofReal_add ENNReal.toReal_nonneg hlog3_nn]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [uniformAlphaMI_toReal_eq_first P hα0 hα1 hε hJ₁_top,
      uniformAlphaMI_toReal_eq_first P hα0 hα1 h3ε hJ₃_top, Real.log_mul (by norm_num) hε.ne']
    have htr_le : J₃.toReal ≤ (3 : ℝ) ^ (1 / α) * J₁.toReal := by
      have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hJ₁_top) hJ₃_le
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at h
    have hlog_le : Real.log J₃.toReal ≤ (1 / α) * Real.log 3 + Real.log J₁.toReal :=
      (Real.log_le_log (ENNReal.toReal_pos hJ₃_pos.ne' hJ₃_top) htr_le).trans_eq
        (by rw [Real.log_mul (by positivity) (ENNReal.toReal_pos hJ₁_pos.ne' hJ₁_top).ne',
          Real.log_rpow (by norm_num)])
    have hneg : α / (α - 1) < 0 := div_neg_of_pos_of_neg hα0 (sub_neg.mpr hlt1)
    have hmul := mul_le_mul_of_nonpos_left hlog_le hneg.le
    have halg : -(α / (α - 1) * (Real.log 3 + Real.log ε)) +
        α / (α - 1) * (1 / α * Real.log 3 + Real.log J₁.toReal) + Real.log 3 =
        -(α / (α - 1) * Real.log ε) + α / (α - 1) * Real.log J₁.toReal := by
      field_simp [hα0.ne', (sub_neg.mpr hlt1).ne]; ring
    linarith
  · by_cases hJ₃_top : J₃ = ∞
    · have htop3 : uniformAlphaMI α P (3 * ε) = ∞ := by
        by_contra hne; exact ((uniformAlphaMI_lt_top_iff_lintegral_ne_top P hα0 hα1 h3ε).mp
          (lt_top_iff_ne_top.mpr hne)) hJ₃_top
      rw [htop3, top_add]; exact le_top
    · have hJ₁_le_J₃ : J₁ ≤ J₃ := lintegral_mono fun y ↦
        ENNReal.rpow_le_rpow (measure_mono fun x hx ↦ by
          rw [mem_closedBallInf] at hx ⊢; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩)
          (one_div_nonneg.mpr hα0.le)
      have hJ₁_top : J₁ ≠ ∞ := (hJ₁_le_J₃.trans_lt (lt_top_iff_ne_top.mpr hJ₃_top)).ne
      have hfin1 := (uniformAlphaMI_lt_top_iff_lintegral_ne_top P hα0 hα1 hε).mpr hJ₁_top
      have hfin3 := (uniformAlphaMI_lt_top_iff_lintegral_ne_top P hα0 hα1 h3ε).mpr hJ₃_top
      have hdiv_gt1 : 1 ≤ α / (α - 1) := by rw [le_div_iff₀ (sub_pos.mpr hgt1)]; linarith
      rw [max_eq_right hdiv_gt1, ← ENNReal.ofReal_toReal hfin1.ne, ← ENNReal.ofReal_toReal hfin3.ne,
        ← ENNReal.ofReal_add ENNReal.toReal_nonneg
          (mul_nonneg (zero_le_one.trans hdiv_gt1) hlog3_nn)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [uniformAlphaMI_toReal_eq_first P hα0 hα1 hε hJ₁_top,
        uniformAlphaMI_toReal_eq_first P hα0 hα1 h3ε hJ₃_top, Real.log_mul (by norm_num) hε.ne']
      linarith [mul_le_mul_of_nonneg_left
        (Real.log_le_log (ENNReal.toReal_pos hJ₁_pos.ne' hJ₁_top)
          (ENNReal.toReal_mono hJ₃_top hJ₁_le_J₃)) (zero_le_one.trans hdiv_gt1)]

/-- Finiteness of `uniformAlphaMI` is invariant under tripling $\varepsilon > 0$
($\alpha \ne 1$). -/
theorem uniformAlphaMI_lt_top_iff_three_mul_lt_top (P : Measure ℝ) [IsProbabilityMeasure P]
    {α ε : ℝ} (hα0 : 0 < α) (hα1 : α ≠ 1) (hε : 0 < ε) :
    uniformAlphaMI α P ε < ∞ ↔ uniformAlphaMI α P (3 * ε) < ∞ :=
  ⟨(uniformAlphaMI_three_mul_le P hε).trans_lt, fun h ↦
    (uniformAlphaMI_le_three_mul_add P hα0 hα1 hε).trans_lt
      (ENNReal.add_lt_top.mpr ⟨h, ENNReal.ofReal_lt_top⟩)⟩

/-- Finite real two-sided comparison between `uniformAlphaMI α P ε` and
`uniformAlphaMI α P (3 * ε)`. -/
theorem uniformAlphaMI_toReal_bounds_three_mul (P : Measure ℝ) [IsProbabilityMeasure P]
    {α ε : ℝ} (hα0 : 0 < α) (hα1 : α ≠ 1) (hε : 0 < ε) (hfin : uniformAlphaMI α P ε < ∞) :
    (uniformAlphaMI α P (3 * ε)).toReal ≤ (uniformAlphaMI α P ε).toReal ∧
      (uniformAlphaMI α P ε).toReal ≤
        (uniformAlphaMI α P (3 * ε)).toReal + max 1 (α / (α - 1)) * Real.log 3 := by
  have hfin3 : uniformAlphaMI α P (3 * ε) < ∞ := (uniformAlphaMI_three_mul_le P hε).trans_lt hfin
  have hc_nn : 0 ≤ max 1 (α / (α - 1)) * Real.log 3 :=
    mul_nonneg (zero_le_one.trans (le_max_left _ _)) (Real.log_nonneg (by norm_num))
  refine ⟨ENNReal.toReal_mono hfin.ne (uniformAlphaMI_three_mul_le P hε), ?_⟩
  have h := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin3.ne, ENNReal.ofReal_ne_top⟩)
    (uniformAlphaMI_le_three_mul_add P hα0 hα1 hε)
  rwa [ENNReal.toReal_add hfin3.ne ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hc_nn] at h

/-! ### Closed-Ball Functional $g_\alpha(\mathsf{X}, \varepsilon)$ and Uniform-Channel Bounds -/

/-- Closed-ball Rényi functional $g_\alpha(\mathsf{X}, \varepsilon) =
\frac{\alpha}{\alpha - 1}\log \mathbb{E}[P_{\mathsf{X}}(\mathcal{B}_\infty(\mathsf{X},
\varepsilon))^{(1 - \alpha)/\alpha}]$ in `ℝ≥0∞` ($\alpha \ne 1$), extended at $\alpha = 1$. -/
def uniformBallG (α : ℝ) (P : Measure ℝ) (ε : ℝ) : ℝ≥0∞ :=
  if α = 1 then ∫⁻ x, (-ENNReal.log (P (closedBallInf x ε))).toENNReal ∂P
  else (((α / (α - 1) : ℝ) : EReal) *
    ENNReal.log (∫⁻ x, (P (closedBallInf x ε)) ^ ((1 - α) / α) ∂P)).toENNReal

theorem uniformBallG_def (α : ℝ) (P : Measure ℝ) (ε : ℝ) :
    uniformBallG α P ε =
      if α = 1 then ∫⁻ x, (-ENNReal.log (P (closedBallInf x ε))).toENNReal ∂P
      else (((α / (α - 1) : ℝ) : EReal) *
        ENNReal.log (∫⁻ x, (P (closedBallInf x ε)) ^ ((1 - α) / α) ∂P)).toENNReal := by rfl

@[simp]
theorem uniformBallG_one (P : Measure ℝ) (ε : ℝ) :
    uniformBallG 1 P ε = ∫⁻ x, (-ENNReal.log (P (closedBallInf x ε))).toENNReal ∂P := by
  simp [uniformBallG_def]

theorem uniformBallG_of_ne_one {α : ℝ} (hα1 : α ≠ 1) (P : Measure ℝ) (ε : ℝ) :
    uniformBallG α P ε = (((α / (α - 1) : ℝ) : EReal) *
      ENNReal.log (∫⁻ x, (P (closedBallInf x ε)) ^ ((1 - α) / α) ∂P)).toENNReal := by
  simp [uniformBallG_def, hα1]

/-- Equivalence between `uniformBallG` and the reciprocal-power formula for $\alpha \ne 1$. -/
theorem uniformBallG_eq_inv_rpow {α : ℝ} (hα1 : α ≠ 1) (P : Measure ℝ) (ε : ℝ) :
    uniformBallG α P ε = (((α / (α - 1) : ℝ) : EReal) *
      ENNReal.log (∫⁻ x, (P (closedBallInf x ε))⁻¹ ^ ((α - 1) / α) ∂P)).toENNReal := by
  rw [uniformBallG_of_ne_one hα1]; congr 3; refine lintegral_congr fun x ↦ ?_
  rw [ENNReal.inv_rpow, ← ENNReal.rpow_neg]; congr 1; ring

private lemma ennreal_rpow_anti_of_nonpos {u v : ℝ≥0∞} (huv : u ≤ v) {p : ℝ} (hp : p ≤ 0) :
    v ^ p ≤ u ^ p := by
  conv_lhs => rw [← neg_neg p, ENNReal.rpow_neg]
  conv_rhs => rw [← neg_neg p, ENNReal.rpow_neg]
  exact ENNReal.inv_le_inv.mpr (ENNReal.rpow_le_rpow huv (neg_nonneg.mpr hp))

private lemma lintegral_closedBallInf_rpow_pos_self (P : Measure ℝ) [IsProbabilityMeasure P]
    {ε : ℝ} (p : ℝ) (hε : 0 < ε) : 0 < ∫⁻ x, (P (closedBallInf x ε)) ^ p ∂P := by
  rw [pos_iff_ne_zero]; intro h0
  rw [lintegral_eq_zero_iff ((measurable_measure_closedBallInf P ε).pow_const p)] at h0
  have hae : ∀ᵐ x ∂P, False := by
    filter_upwards [h0, ae_closedBallInf_pos P hε] with x hx0 hxpos
    exact (ENNReal.rpow_pos hxpos (measure_ne_top P _)).ne' hx0
  rw [ae_iff] at hae; simp at hae

private lemma ereal_coe_uniformBallG (P : Measure ℝ) [IsProbabilityMeasure P] {α ε : ℝ}
    (hα0 : 0 < α) (hα1 : α ≠ 1) :
    (uniformBallG α P ε : EReal) = ((α / (α - 1) : ℝ) : EReal) *
      ENNReal.log (∫⁻ x, (P (closedBallInf x ε)) ^ ((1 - α) / α) ∂P) := by
  rw [uniformBallG_of_ne_one hα1]
  set B : ℝ≥0∞ := ∫⁻ x, (P (closedBallInf x ε)) ^ ((1 - α) / α) ∂P
  refine EReal.coe_toENNReal ?_
  rcases lt_or_gt_of_ne hα1 with hlt1 | hgt1
  · have hB1 : B ≤ 1 := (lintegral_mono fun _ ↦ by
      simpa using ENNReal.rpow_le_rpow (prob_le_one (μ := P))
        (div_nonneg (sub_nonneg.mpr hlt1.le) hα0.le)).trans_eq (by simp)
    rw [show (0 : EReal) = ((α / (α - 1) : ℝ) : EReal) * 0 by simp,
      EReal.coe_mul_le_coe_mul_iff_of_neg (div_neg_of_pos_of_neg hα0 (sub_neg.mpr hlt1))]
    simpa using ENNReal.log_monotone hB1
  · have h1B : 1 ≤ B := (by simp : (1 : ℝ≥0∞) = ∫⁻ _, 1 ∂P).trans_le
      (lintegral_mono fun _ ↦ by
        simpa using ennreal_rpow_anti_of_nonpos (prob_le_one (μ := P))
          (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hgt1.le) hα0.le))
    exact EReal.mul_nonneg (EReal.coe_nonneg.mpr (div_nonneg hα0.le (sub_nonneg.mpr hgt1.le)))
      (ENNReal.zero_le_log_iff.mpr h1B)

/-- Bridge identity $\frac{g_\alpha(\mathsf{X}, \varepsilon)}{-\log \varepsilon} =
\text{`renyiBallRatio`}(1 / \alpha, P, \varepsilon)$ in `EReal` for $\alpha > 0$ and
$0 < \varepsilon < 1$. -/
theorem uniformBallG_div_neg_log_eq_renyiBallRatio (P : Measure ℝ) [IsProbabilityMeasure P]
    {α ε : ℝ} (hα0 : 0 < α) (hε0 : 0 < ε) (hε1 : ε < 1) :
    (uniformBallG α P ε : EReal) / ((-Real.log ε : ℝ) : EReal) = renyiBallRatio (1 / α) P ε := by
  have hlog : 0 < -Real.log ε := neg_pos.mpr (Real.log_neg hε0 hε1)
  by_cases hα1 : α = 1
  · subst hα1; rw [one_div_one, uniformBallG_one, renyiBallRatio_one hε0 hε1.ne P,
      div_eq_mul_inv, ← EReal.coe_inv, mul_comm]
  · have hinv1 : 1 / α ≠ 1 := fun h ↦ hα1 (inv_eq_one.mp (by simpa [one_div] using h))
    rw [ereal_coe_uniformBallG P hα0 hα1, renyiBallRatio_of_ne_one hinv1 hε0 hε1.ne P,
      show (1 - α) / α = 1 / α - 1 by field_simp [hα0.ne'],
      div_eq_mul_inv, ← EReal.coe_inv, mul_comm _ (((-Real.log ε)⁻¹ : ℝ) : EReal), ← mul_assoc,
      ← EReal.coe_mul]
    congr 2; field_simp [hα0.ne', hlog.ne', sub_ne_zero.mpr hα1, sub_ne_zero.mpr hinv1]; ring

/-- For subcritical orders $0 < \alpha < 1$ and $\varepsilon > 0$, `uniformBallG α P ε < ∞`. -/
theorem uniformBallG_lt_top_of_lt_one (P : Measure ℝ) [IsProbabilityMeasure P] {α ε : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hε : 0 < ε) : uniformBallG α P ε < ∞ := by
  let B : ℝ≥0∞ := ∫⁻ x, (P (closedBallInf x ε)) ^ ((1 - α) / α) ∂P
  have hB0 : 0 < B := lintegral_closedBallInf_rpow_pos_self P _ hε
  have hB1 : B ≤ 1 := (lintegral_mono fun _ ↦ by
    simpa using ENNReal.rpow_le_rpow (prob_le_one (μ := P))
      (div_nonneg (sub_nonneg.mpr hα1.le) hα0.le)).trans_eq (by simp)
  have hE := ereal_coe_uniformBallG P (ε := ε) hα0 hα1.ne
  change (uniformBallG α P ε : EReal) = ((α / (α - 1) : ℝ) : EReal) * ENNReal.log B at hE
  rw [ENNReal.log_pos_real hB0.ne' (hB1.trans_lt ENNReal.one_lt_top).ne, ← EReal.coe_mul] at hE
  rw [lt_top_iff_ne_top]; intro htop; rw [htop] at hE; exact EReal.coe_ne_top _ hE.symm

/-- Lower bound $g_\alpha(\mathsf{X}, \varepsilon) \le I_\alpha(\mathsf{X}; \mathsf{Y}_\varepsilon)$
in `ℝ≥0∞` for all $\alpha \in (0, 1) \cup (1, \infty)$ and $\varepsilon > 0$. -/
theorem uniformBallG_le_uniformAlphaMI (P : Measure ℝ) [IsProbabilityMeasure P] {α ε : ℝ}
    (hα0 : 0 < α) (hα1 : α ≠ 1) (hε : 0 < ε) : uniformBallG α P ε ≤ uniformAlphaMI α P ε := by
  rw [← EReal.coe_ennreal_le_coe_ennreal_iff, ereal_coe_uniformBallG P hα0 hα1,
    uniformAlphaMI_ereal_eq_second P hα0 hα1 hε]
  have hmG : Measurable fun y : ℝ ↦ (P (closedBallInf y (ε / 2)))⁻¹ ^ ((α - 1) / α) :=
    (measurable_inv.comp (measurable_measure_closedBallInf P (ε / 2))).pow_const _
  rw [Measure.lintegral_bind (uniformNoiseKernel ε).aemeasurable hmG.aemeasurable]
  have hae_supp : ∀ x : ℝ, ∀ᵐ y ∂(uniformNoiseKernel ε x),
      P (closedBallInf y (ε / 2)) ≤ P (closedBallInf x ε) := fun x ↦ by
    have hcompl : uniformNoiseKernel ε x (closedBallInf x (ε / 2))ᶜ = 0 := by
      rw [uniformNoiseKernel_of_pos hε, TauCeti.Probability.uniformMeasure_apply]
      have hempty : (closedBallInf x (ε / 2))ᶜ ∩ Set.Ioc (x - ε / 2) (x + ε / 2) = ∅ := by
        ext y; simp only [mem_inter_iff, mem_compl_iff, mem_closedBallInf, mem_Ioc,
          mem_empty_iff_false, iff_false]; rintro ⟨hn, h1, h2⟩; exact hn ⟨h1.le, h2⟩
      simp [hempty]
    filter_upwards [ae_iff.mpr hcompl] with y hy
    refine measure_mono fun z hz ↦ ?_
    rw [mem_closedBallInf_iff_abs_le] at hy hz ⊢
    exact (abs_sub_le z y x).trans ((add_le_add hz hy).trans_eq (add_halves ε))
  have hinv_eq : ∀ u : ℝ≥0∞, u⁻¹ ^ ((α - 1) / α) = u ^ ((1 - α) / α) := fun u ↦ by
    rw [ENNReal.inv_rpow, ← ENNReal.rpow_neg]; congr 1; ring
  rcases lt_or_gt_of_ne hα1 with hlt1 | hgt1
  · refine (EReal.coe_mul_le_coe_mul_iff_of_neg
      (div_neg_of_pos_of_neg hα0 (sub_neg.mpr hlt1))).mpr (ENNReal.log_monotone ?_)
    refine lintegral_mono fun x ↦ (lintegral_mono_ae ((hae_supp x).mono fun y hy ↦ ?_)).trans_eq
      (by simp : ∫⁻ _y, (P (closedBallInf x ε)) ^ ((1 - α) / α) ∂(uniformNoiseKernel ε x) = _)
    rw [hinv_eq]; exact ENNReal.rpow_le_rpow hy (div_nonneg (sub_nonneg.mpr hlt1.le) hα0.le)
  · refine mul_le_mul_of_nonneg_left (ENNReal.log_monotone ?_)
      (EReal.coe_nonneg.mpr (div_nonneg hα0.le (sub_nonneg.mpr hgt1.le)))
    refine lintegral_mono fun x ↦ (by simp : _ = ∫⁻ _y,
      (P (closedBallInf x ε)) ^ ((1 - α) / α) ∂(uniformNoiseKernel ε x)).trans_le
      (lintegral_mono_ae ((hae_supp x).mono fun y hy ↦ ?_))
    rw [hinv_eq]
    exact ennreal_rpow_anti_of_nonpos hy (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hgt1.le)
      hα0.le)

/-- Upper bound $I_\alpha(\mathsf{X}; \mathsf{Y}_\varepsilon) \le g_\alpha(\mathsf{X}, \varepsilon)
+ \alpha \log 3 - (\alpha - 1)\bigl(I_\alpha(\mathsf{X}; \mathsf{Y}_\varepsilon) -
I_\alpha(\mathsf{X}; \mathsf{Y}_{3\varepsilon})\bigr)$ for $\alpha \in (0, 1) \cup (1, \infty)$ and
$\varepsilon > 0$ with `uniformAlphaMI α P ε < ∞`. -/
theorem uniformAlphaMI_toReal_le_uniformBallG_add (P : Measure ℝ) [IsProbabilityMeasure P]
    {α ε : ℝ} (hα0 : 0 < α) (hα1 : α ≠ 1) (hε : 0 < ε) (hfin : uniformAlphaMI α P ε < ∞) :
    (uniformAlphaMI α P ε).toReal ≤ (uniformBallG α P ε).toReal + α * Real.log 3 -
      (α - 1) * ((uniformAlphaMI α P ε).toReal - (uniformAlphaMI α P (3 * ε)).toReal) := by
  have h3ε : 0 < 3 * ε := by positivity
  have hfin3 : uniformAlphaMI α P (3 * ε) < ∞ := (uniformAlphaMI_three_mul_le P hε).trans_lt hfin
  have hfinG : uniformBallG α P ε < ∞ := (uniformBallG_le_uniformAlphaMI P hα0 hα1 hε).trans_lt hfin
  let J₃ : ℝ≥0∞ := ∫⁻ t, P (closedBallInf t (3 * ε / 2)) ^ (1 / α) ∂volume
  have hJ₃_pos : 0 < J₃ := lintegral_closedBallInf_rpow_pos P hα0 h3ε
  have hJ₃_top : J₃ ≠ ∞ := (uniformAlphaMI_lt_top_iff_lintegral_ne_top P hα0 hα1 h3ε).mp hfin3
  let q : ℝ → ℝ≥0∞ := fun y ↦ P (closedBallInf y (3 * ε / 2)) ^ (1 / α) * J₃⁻¹
  have hmq : Measurable q :=
    ((measurable_measure_closedBallInf P (3 * ε / 2)).pow_const (1 / α)).mul_const J₃⁻¹
  let Qs : Measure ℝ := volume.withDensity q
  have hQs_prob : IsProbabilityMeasure Qs := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      lintegral_mul_const _ ((measurable_measure_closedBallInf P (3 * ε / 2)).pow_const (1 / α)),
      ENNReal.mul_inv_cancel hJ₃_pos.ne' hJ₃_top]⟩
  let _ : IsProbabilityMeasure Qs := hQs_prob
  let f : ℝ × ℝ → ℝ≥0∞ := fun p ↦ ENNReal.ofReal (ε⁻¹ * (closedBallInf p.2 (ε / 2)).indicator 1 p.1)
  have hmf : Measurable f := by
    have heq : (fun p : ℝ × ℝ ↦ (closedBallInf p.2 (ε / 2)).indicator (1 : ℝ → ℝ) p.1) =
        {p : ℝ × ℝ | |p.1 - p.2| ≤ ε / 2}.indicator 1 := by
      ext ⟨x, y⟩; by_cases h : x ∈ closedBallInf y (ε / 2)
      · rw [Set.indicator_of_mem h, Set.indicator_of_mem (mem_closedBallInf_iff_abs_le.mp h)]; rfl
      · rw [Set.indicator_of_notMem h,
          Set.indicator_of_notMem (fun hp ↦ h (mem_closedBallInf_iff_abs_le.mpr hp))]
    exact ENNReal.measurable_ofReal.comp (measurable_const.mul (heq ▸
      (measurable_const : Measurable (1 : ℝ × ℝ → ℝ)).indicator
        ((continuous_abs.comp (continuous_fst.sub continuous_snd)).measurable measurableSet_Iic)))
  have hcompProd_wd : P ⊗ₘ uniformNoiseKernel ε = (P.prod volume).withDensity f := by
    ext E hE; rw [Measure.compProd_apply hE, withDensity_apply _ hE, ← lintegral_indicator hE,
      lintegral_prod _ (hmf.indicator hE).aemeasurable]
    refine lintegral_congr fun x ↦ ?_
    rw [uniformNoiseKernel_eq_withDensity hε x, withDensity_apply _ (measurable_prodMk_left hE),
      ← lintegral_indicator (measurable_prodMk_left hE)]
    refine lintegral_congr fun y ↦ ?_; by_cases hxy : (x, y) ∈ E
    · simp [f, Set.indicator_of_mem hxy, Set.indicator_of_mem (show y ∈ Prod.mk x ⁻¹' E from hxy)]
    · simp [f, Set.indicator_of_notMem hxy,
        Set.indicator_of_notMem (show y ∉ Prod.mk x ⁻¹' E from hxy)]
  have hprod_wd : P.prod Qs = (P.prod volume).withDensity (q ∘ Prod.snd) := by
    ext E hE; rw [Measure.prod_apply hE, withDensity_apply _ hE, ← lintegral_indicator hE,
      lintegral_prod _ ((hmq.comp measurable_snd).indicator hE).aemeasurable]
    refine lintegral_congr fun x ↦ ?_
    rw [withDensity_apply _ (measurable_prodMk_left hE),
      ← lintegral_indicator (measurable_prodMk_left hE)]
    refine lintegral_congr fun y ↦ ?_; by_cases hxy : (x, y) ∈ E
    · simp [Set.indicator_of_mem hxy, Set.indicator_of_mem (show y ∈ Prod.mk x ⁻¹' E from hxy)]
    · simp [Set.indicator_of_notMem hxy,
        Set.indicator_of_notMem (show y ∉ Prod.mk x ⁻¹' E from hxy)]
  let G : Set ℝ := {y : ℝ | q y ≠ 0 ∧ q y ≠ ∞}
  have hG : MeasurableSet G := (measurableSet_eq_fun hmq (measurable_const (a := 0))).compl.inter
    (measurableSet_eq_fun hmq (measurable_const (a := ∞))).compl
  let r : ℝ × ℝ → ℝ≥0∞ := fun p ↦ G.indicator (fun y ↦ (q y)⁻¹) p.2 * f p
  have hmr : Measurable r := ((hmq.inv.indicator hG).comp measurable_snd).mul hmf
  have hball_sub : ∀ x y : ℝ, x ∈ closedBallInf y (ε / 2) →
      closedBallInf x ε ⊆ closedBallInf y (3 * ε / 2) := fun x y hxy z hz ↦ by
    rw [mem_closedBallInf_iff_abs_le] at hxy hz ⊢
    exact (abs_sub_le z x y).trans ((add_le_add hz hxy).trans_eq (by ring))
  have hq_lt_top : ∀ᵐ y ∂(volume : Measure ℝ), q y ≠ ∞ := by
    refine (ae_lt_top hmq ?_).mono fun _ h ↦ h.ne
    rw [lintegral_mul_const _ ((measurable_measure_closedBallInf P (3 * ε / 2)).pow_const (1 / α)),
      ENNReal.mul_inv_cancel hJ₃_pos.ne' hJ₃_top]; exact ENNReal.one_ne_top
  have hae_prod : ((q ∘ Prod.snd) * r) =ᵐ[P.prod (volume : Measure ℝ)] f := by
    filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := P) (ν := (volume : Measure ℝ))).ae
      (ae_closedBallInf_pos P hε), (Measure.quasiMeasurePreserving_snd (μ := P)
      (ν := (volume : Measure ℝ))).ae hq_lt_top] with ⟨x, y⟩ hx_pos hy_fin
    dsimp only [Pi.mul_apply, Function.comp_apply, r, f]
    by_cases hxy : x ∈ closedBallInf y (ε / 2)
    · have hqy0 : q y ≠ 0 := mul_ne_zero
        (ENNReal.rpow_pos (hx_pos.trans_le (measure_mono (hball_sub x y hxy)))
          (measure_ne_top P _)).ne' (ENNReal.inv_ne_zero.mpr hJ₃_top)
      have hyG : y ∈ G := ⟨hqy0, hy_fin⟩
      rw [Set.indicator_of_mem hyG, ← mul_assoc, ENNReal.mul_inv_cancel hqy0 hy_fin, one_mul]
    · simp [Set.indicator_of_notMem hxy]
  have hhell_eq : hellingerIntegral α (P ⊗ₘ uniformNoiseKernel ε) (P.prod Qs) =
      ∫⁻ x, (∫⁻ y, q y * r (x, y) ^ α ∂volume) ∂P := by
    have hjoint_eq : P ⊗ₘ uniformNoiseKernel ε = (P.prod Qs).withDensity r := by
      rw [hcompProd_wd, hprod_wd, ← withDensity_mul (P.prod volume) (hmq.comp measurable_snd) hmr]
      exact withDensity_congr_ae hae_prod.symm
    rw [hjoint_eq, hellingerIntegral_withDensity hmr.aemeasurable hα0, hprod_wd,
      lintegral_withDensity_eq_lintegral_mul₀ (hmq.comp measurable_snd).aemeasurable
        (hmr.pow_const α).aemeasurable,
      lintegral_prod _ ((hmq.comp measurable_snd).mul (hmr.pow_const α)).aemeasurable]; rfl
  let B : ℝ≥0∞ := ∫⁻ x, (P (closedBallInf x ε)) ^ ((1 - α) / α) ∂P
  have hB_pos : 0 < B := lintegral_closedBallInf_rpow_pos_self P _ hε
  have hB_top : B ≠ ∞ := by
    rcases lt_or_gt_of_ne hα1 with hlt1 | hgt1
    · exact ((lintegral_mono fun _ ↦ by
        simpa using ENNReal.rpow_le_rpow (prob_le_one (μ := P))
          (div_nonneg (sub_nonneg.mpr hlt1.le) hα0.le)).trans_eq (by simp)).trans_lt
        ENNReal.one_lt_top |>.ne
    · intro htop; have hE := ereal_coe_uniformBallG P (ε := ε) hα0 hα1
      change (uniformBallG α P ε : EReal) = ((α / (α - 1) : ℝ) : EReal) * ENNReal.log B at hE
      rw [htop, ENNReal.log_top, EReal.coe_mul_top_of_pos (div_pos hα0 (sub_pos.mpr hgt1))] at hE
      exact hfinG.ne (EReal.coe_ennreal_eq_top_iff.mp hE)
  have hG_toReal : (uniformBallG α P ε).toReal = (α / (α - 1)) * Real.log B.toReal := by
    have hE := ereal_coe_uniformBallG P (ε := ε) hα0 hα1
    change (uniformBallG α P ε : EReal) = ((α / (α - 1) : ℝ) : EReal) * ENNReal.log B at hE
    rw [ENNReal.log_pos_real hB_pos.ne' hB_top, ← ENNReal.ofReal_toReal hfinG.ne,
      EReal.coe_ennreal_ofReal, max_eq_left ENNReal.toReal_nonneg, ← EReal.coe_mul] at hE
    exact_mod_cast hE
  have hpt_qr : ∀ x y : ℝ, 0 < P (closedBallInf x ε) → q y ≠ ∞ → x ∈ closedBallInf y (ε / 2) →
      q y * r (x, y) ^ α = ENNReal.ofReal (ε ^ (-α)) * J₃ ^ (α - 1) *
        P (closedBallInf y (3 * ε / 2)) ^ ((1 - α) / α) := fun x y hx_pos hy_fin hxy ↦ by
    have hpy_pos : 0 < P (closedBallInf y (3 * ε / 2)) :=
      hx_pos.trans_le (measure_mono (hball_sub x y hxy))
    have hp0 : P (closedBallInf y (3 * ε / 2)) ^ (1 / α) ≠ 0 :=
      (ENNReal.rpow_pos hpy_pos (measure_ne_top P _)).ne'
    have hqy0 : q y ≠ 0 := mul_ne_zero hp0 (ENNReal.inv_ne_zero.mpr hJ₃_top)
    have hyG : y ∈ G := ⟨hqy0, hy_fin⟩
    dsimp only [r]
    rw [Set.indicator_of_mem hyG, show f (x, y) = ENNReal.ofReal ε⁻¹ by
        simp [f, Set.indicator_of_mem hxy], ENNReal.mul_rpow_of_nonneg _ _ hα0.le,
      ENNReal.inv_rpow, ← ENNReal.rpow_neg, ← mul_assoc]
    have hq_pow : q y * (q y) ^ (-α) = (q y) ^ (1 - α) := by
      conv_lhs => lhs; rw [← ENNReal.rpow_one (q y)]
      rw [← ENNReal.rpow_add _ _ hqy0 hy_fin, sub_eq_add_neg]
    have hε_pow : ENNReal.ofReal ε⁻¹ ^ α = ENNReal.ofReal (ε ^ (-α)) := by
      rw [ENNReal.ofReal_rpow_of_pos (inv_pos.mpr hε), Real.inv_rpow hε.le,
        ← Real.rpow_neg_one, ← Real.rpow_mul hε.le, mul_neg_one]
    have hq_expand : (q y) ^ (1 - α) =
        P (closedBallInf y (3 * ε / 2)) ^ ((1 - α) / α) * J₃ ^ (α - 1) := by
      dsimp only [q]
      rw [ENNReal.mul_rpow_of_ne_zero hp0 (ENNReal.inv_ne_zero.mpr hJ₃_top), ← ENNReal.rpow_mul,
        ENNReal.inv_rpow, ← ENNReal.rpow_neg, show (1 / α) * (1 - α) = (1 - α) / α by ring,
        show -(1 - α) = α - 1 by ring]
    rw [hq_pow, hε_pow, hq_expand]; ring
  have hε_ind : ∀ x : ℝ, ∫⁻ y, (closedBallInf x (ε / 2)).indicator
      (fun _ ↦ ENNReal.ofReal (ε ^ (-α)) * J₃ ^ (α - 1) *
        (P (closedBallInf x ε)) ^ ((1 - α) / α)) y ∂volume =
      ENNReal.ofReal (ε ^ (1 - α)) * J₃ ^ (α - 1) * (P (closedBallInf x ε)) ^ ((1 - α) / α) :=
    fun x ↦ by
      rw [lintegral_indicator_const (measurableSet_closedBallInf x (ε / 2)), volume_closedBallInf,
        show 2 * (ε / 2) = ε by ring, mul_comm, ← mul_assoc, ← mul_assoc,
        ← ENNReal.ofReal_mul hε.le]
      congr 3; conv_lhs => lhs; rw [← Real.rpow_one ε]
      rw [← Real.rpow_add hε, sub_eq_add_neg]
  let H : ℝ≥0∞ := hellingerIntegral α (P ⊗ₘ uniformNoiseKernel ε) (P.prod Qs)
  let T : ℝ≥0∞ := ENNReal.ofReal (ε ^ (1 - α)) * J₃ ^ (α - 1) * B
  have hT_eq : ∫⁻ x, ENNReal.ofReal (ε ^ (1 - α)) * J₃ ^ (α - 1) *
      (P (closedBallInf x ε)) ^ ((1 - α) / α) ∂P = T :=
    lintegral_const_mul (ENNReal.ofReal (ε ^ (1 - α)) * J₃ ^ (α - 1))
      ((measurable_measure_closedBallInf P ε).pow_const _)
  have hT_pos : 0 < T := ENNReal.mul_pos
    (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hε _)).ne'
      (ENNReal.rpow_pos hJ₃_pos hJ₃_top).ne').ne' hB_pos.ne'
  have hT_top : T ≠ ∞ := ENNReal.mul_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.rpow_ne_top_of_nonneg' hJ₃_pos hJ₃_top))
    hB_top
  have hT_toReal : T.toReal = ε ^ (1 - α) * J₃.toReal ^ (α - 1) * B.toReal := by
    simp only [T, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.rpow_pos_of_pos hε _).le,
      ← ENNReal.toReal_rpow]
  have hvar_le : uniformAlphaMI α P ε ≤
      renyiDiv (ENNReal.ofReal α) (P ⊗ₘ uniformNoiseKernel ε) (P.prod Qs) :=
    uniformAlphaMI_def α P ε ▸ sibsonMutualInfo_le_of_isProbabilityMeasure _ P _ Qs
  have hlog_step : (uniformAlphaMI α P ε).toReal ≤ (α - 1)⁻¹ * Real.log T.toReal := by
    rcases lt_or_gt_of_ne hα1 with hlt1 | hgt1
    · have hT_le_H : T ≤ H := by
        dsimp only [H]; rw [hhell_eq, ← hT_eq]
        refine lintegral_mono_ae ((ae_closedBallInf_pos P hε).mono fun x hx_pos ↦ ?_)
        rw [← hε_ind x]; refine lintegral_mono_ae (hq_lt_top.mono fun y hy_fin ↦ ?_)
        by_cases hxy : y ∈ closedBallInf x (ε / 2)
        · have hxy' : x ∈ closedBallInf y (ε / 2) := closedBallInf_symm.mpr hxy
          rw [Set.indicator_of_mem hxy, hpt_qr x y hx_pos hy_fin hxy']
          exact mul_le_mul_of_nonneg_left (ENNReal.rpow_le_rpow (measure_mono (hball_sub x y hxy'))
            (div_nonneg (sub_nonneg.mpr hlt1.le) hα0.le)) zero_le
        · rw [Set.indicator_of_notMem hxy]; exact zero_le
      have hH_le1 : H ≤ 1 := hellingerIntegral_le_one hlt1.le
      have hH_pos : 0 < H := hT_pos.trans_le hT_le_H
      have hH_top : H ≠ ∞ := (hH_le1.trans_lt ENNReal.one_lt_top).ne
      have hinv_neg : (α - 1)⁻¹ < 0 := inv_lt_zero.mpr (sub_neg.mpr hlt1)
      have hnn : 0 ≤ (α - 1)⁻¹ * Real.log T.toReal := mul_nonneg_of_nonpos_of_nonpos hinv_neg.le
        (Real.log_nonpos ENNReal.toReal_nonneg
          (by simpa using ENNReal.toReal_mono ENNReal.one_ne_top (hT_le_H.trans hH_le1)))
      have hdiv_le : uniformAlphaMI α P ε ≤ ENNReal.ofReal ((α - 1)⁻¹ * Real.log T.toReal) := by
        refine hvar_le.trans ?_; rw [renyiDiv_ofReal hα0 hα1]
        change ((((α - 1)⁻¹ : ℝ) : EReal) * ENNReal.log H).toENNReal ≤ _
        rw [ENNReal.log_pos_real hH_pos.ne' hH_top, ← EReal.coe_mul, EReal.real_coe_toENNReal]
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonpos_left
          (Real.log_le_log (ENNReal.toReal_pos hT_pos.ne' hT_top)
            (ENNReal.toReal_mono hH_top hT_le_H)) hinv_neg.le)
      simpa [ENNReal.toReal_ofReal hnn] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hdiv_le
    · have hH_le_T : H ≤ T := by
        dsimp only [H]; rw [hhell_eq, ← hT_eq]
        refine lintegral_mono_ae ((ae_closedBallInf_pos P hε).mono fun x hx_pos ↦ ?_)
        rw [← hε_ind x]; refine lintegral_mono_ae (hq_lt_top.mono fun y hy_fin ↦ ?_)
        by_cases hxy : y ∈ closedBallInf x (ε / 2)
        · have hxy' : x ∈ closedBallInf y (ε / 2) := closedBallInf_symm.mpr hxy
          rw [Set.indicator_of_mem hxy, hpt_qr x y hx_pos hy_fin hxy']
          exact mul_le_mul_of_nonneg_left (ennreal_rpow_anti_of_nonpos
            (measure_mono (hball_sub x y hxy'))
            (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hgt1.le) hα0.le)) zero_le
        · have hnot : x ∉ closedBallInf y (ε / 2) := fun h ↦ hxy (closedBallInf_symm.mpr h)
          simp [r, f, Set.indicator_of_notMem hxy, Set.indicator_of_notMem hnot,
            ENNReal.zero_rpow_of_pos hα0]
      have h1_le_H : 1 ≤ H := one_le_hellingerIntegral hgt1
      have hH_pos : 0 < H := zero_lt_one.trans_le h1_le_H
      have hH_top : H ≠ ∞ := (hH_le_T.trans_lt (lt_top_iff_ne_top.mpr hT_top)).ne
      have hinv_pos : 0 < (α - 1)⁻¹ := inv_pos.mpr (sub_pos.mpr hgt1)
      have hnn : 0 ≤ (α - 1)⁻¹ * Real.log T.toReal := mul_nonneg hinv_pos.le
        (Real.log_nonneg (by simpa using ENNReal.toReal_mono hT_top (h1_le_H.trans hH_le_T)))
      have hdiv_le : uniformAlphaMI α P ε ≤ ENNReal.ofReal ((α - 1)⁻¹ * Real.log T.toReal) := by
        refine hvar_le.trans ?_; rw [renyiDiv_ofReal hα0 hα1]
        change ((((α - 1)⁻¹ : ℝ) : EReal) * ENNReal.log H).toENNReal ≤ _
        rw [ENNReal.log_pos_real hH_pos.ne' hH_top, ← EReal.coe_mul, EReal.real_coe_toENNReal]
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
          (Real.log_le_log (ENNReal.toReal_pos hH_pos.ne' hH_top)
            (ENNReal.toReal_mono hT_top hH_le_T)) hinv_pos.le)
      simpa [ENNReal.toReal_ofReal hnn] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hdiv_le
  have hJ₃_tr_pos : 0 < J₃.toReal := ENNReal.toReal_pos hJ₃_pos.ne' hJ₃_top
  have hB_tr_pos : 0 < B.toReal := ENNReal.toReal_pos hB_pos.ne' hB_top
  have hlogT_eq : (α - 1)⁻¹ * Real.log T.toReal =
      Real.log 3 + ((α - 1) / α) * (uniformAlphaMI α P (3 * ε)).toReal +
        (1 / α) * (uniformBallG α P ε).toReal := by
    rw [hT_toReal, Real.log_mul (mul_pos (Real.rpow_pos_of_pos hε _)
        (Real.rpow_pos_of_pos hJ₃_tr_pos _)).ne' hB_tr_pos.ne',
      Real.log_mul (Real.rpow_pos_of_pos hε _).ne' (Real.rpow_pos_of_pos hJ₃_tr_pos _).ne',
      Real.log_rpow hε, Real.log_rpow hJ₃_tr_pos,
      uniformAlphaMI_toReal_eq_first P hα0 hα1 h3ε hJ₃_top, hG_toReal,
      Real.log_mul (by norm_num) hε.ne']
    field_simp [hα0.ne', sub_ne_zero.mpr hα1]; ring
  rw [hlogT_eq] at hlog_step
  have hmul := mul_le_mul_of_nonneg_left hlog_step hα0.le
  have hId : α * (Real.log 3 + (α - 1) / α * (uniformAlphaMI α P (3 * ε)).toReal +
      1 / α * (uniformBallG α P ε).toReal) = (uniformBallG α P ε).toReal + α * Real.log 3 +
        (α - 1) * (uniformAlphaMI α P (3 * ε)).toReal := by field_simp [hα0.ne']; ring
  linarith

/-! ### Floor-Entropy Finiteness Equivalence and Gaussian–Closed-Ball Sandwich -/

private lemma ennreal_rpow_add_three_le_of_le_one (a b c : ℝ≥0∞) {β : ℝ} (hβ0 : 0 < β)
    (hβ1 : β ≤ 1) : (a + b + c) ^ β ≤ a ^ β + b ^ β + c ^ β := by
  have h2 : ∀ u v : ℝ≥0∞, (u + v) ^ β ≤ u ^ β + v ^ β := fun u v ↦ by
    by_cases htop : u + v = ∞
    · rcases ENNReal.add_eq_top.mp htop with rfl | rfl <;> simp [ENNReal.top_rpow_of_pos hβ0]
    · by_cases h0 : u + v = 0
      · rcases add_eq_zero.mp h0 with ⟨rfl, rfl⟩; simp [ENNReal.zero_rpow_of_pos hβ0]
      · have hu1 : u / (u + v) ≤ 1 := ENNReal.div_le_of_le_mul (by rw [one_mul]; exact le_self_add)
        have hv1 : v / (u + v) ≤ 1 := ENNReal.div_le_of_le_mul (by rw [one_mul]; exact le_add_self)
        have h1 : 1 ≤ (u / (u + v)) ^ β + (v / (u + v)) ^ β := calc
          (1 : ℝ≥0∞) = u / (u + v) + v / (u + v) := by
            rw [← ENNReal.add_div, ENNReal.div_self h0 htop]
          _ ≤ (u / (u + v)) ^ β + (v / (u + v)) ^ β := add_le_add
            (by simpa using ENNReal.rpow_le_rpow_of_exponent_ge hu1 hβ1)
            (by simpa using ENNReal.rpow_le_rpow_of_exponent_ge hv1 hβ1)
        calc (u + v) ^ β ≤ (u + v) ^ β * ((u / (u + v)) ^ β + (v / (u + v)) ^ β) := by
              simpa using mul_le_mul_of_nonneg_left h1 (zero_le (a := (u + v) ^ β))
          _ = u ^ β + v ^ β := by
              rw [mul_add, ← ENNReal.mul_rpow_of_nonneg _ _ hβ0.le,
                ← ENNReal.mul_rpow_of_nonneg _ _ hβ0.le, div_eq_mul_inv, div_eq_mul_inv,
                mul_left_comm (u + v) u, mul_left_comm (u + v) v,
                ENNReal.mul_inv_cancel h0 htop, mul_one, mul_one]
  exact (h2 (a + b) c).trans (add_le_add (h2 a b) le_rfl)

private lemma closedBallInf_subset_three_floor_cells {δ : ℝ} (hδ : 0 < δ) {k : ℤ} {x : ℝ}
    (hx : ⌊x / δ⌋ = k) : closedBallInf x δ ⊆ {z : ℝ | ⌊z / δ⌋ = k - 1} ∪
      {z : ℝ | ⌊z / δ⌋ = k} ∪ {z : ℝ | ⌊z / δ⌋ = k + 1} := fun z hz ↦ by
  obtain ⟨hx1, hx2⟩ := Int.floor_eq_iff.mp hx
  have hx1' := (le_div_iff₀ hδ).mp hx1; have hx2' := (div_lt_iff₀ hδ).mp hx2
  rw [mem_closedBallInf] at hz
  have hz1 : k - 1 ≤ ⌊z / δ⌋ := Int.le_floor.mpr ((le_div_iff₀ hδ).mpr (by push_cast; linarith))
  have hz2 : ⌊z / δ⌋ < k + 2 := by
    by_contra hge; push Not at hge
    have hgeR : ((k + 2 : ℤ) : ℝ) ≤ (⌊z / δ⌋ : ℝ) := by exact_mod_cast hge
    have hltR : z < ((k + 2 : ℤ) : ℝ) * δ := by push_cast; linarith
    linarith [Int.floor_le (z / δ), (div_lt_iff₀ hδ).mpr hltR]
  simp only [mem_union, mem_ofPred_eq]; omega

private lemma lintegral_eq_tsum_floor_div {δ : ℝ} (μ : Measure ℝ) (g : ℝ → ℝ≥0∞) :
    ∫⁻ x, g x ∂μ = ∑' k : ℤ, ∫⁻ x in {x : ℝ | ⌊x / δ⌋ = k}, g x ∂μ := by
  let A : ℤ → Set ℝ := fun k ↦ {x : ℝ | ⌊x / δ⌋ = k}
  have hA_meas : ∀ k : ℤ, MeasurableSet (A k) := fun k ↦
    (Int.measurable_floor.comp (measurable_id.div_const δ)) (measurableSet_singleton k)
  have hdecomp : μ = Measure.sum (fun k : ℤ ↦ μ.restrict (A k)) := by
    ext s hs; rw [Measure.sum_apply _ hs]; simp_rw [Measure.restrict_apply hs]
    rw [← measure_iUnion (f := fun k : ℤ ↦ s ∩ A k)
      (fun i j hij ↦ Set.disjoint_left.mpr fun x hi hj ↦ hij (hi.2.symm.trans hj.2))
      (fun k ↦ hs.inter (hA_meas k))]; congr 1; ext x; simp [A]
  conv_lhs => rw [hdecomp]; exact lintegral_sum_measure g _

private lemma lintegral_closedBallInf_rpow_bounds_floor_div (P : Measure ℝ) {δ β : ℝ}
    (hδ : 0 < δ) (hβ0 : 0 < β) (hβ1 : β ≤ 1) :
    ENNReal.ofReal δ * (∑' k : ℤ, P {x : ℝ | ⌊x / δ⌋ = k} ^ β) ≤
        ∫⁻ y, P (closedBallInf y δ) ^ β ∂volume ∧
      ∫⁻ y, P (closedBallInf y δ) ^ β ∂volume ≤
        3 * ENNReal.ofReal δ * (∑' k : ℤ, P {x : ℝ | ⌊x / δ⌋ = k} ^ β) := by
  let A : ℤ → Set ℝ := fun k ↦ {x : ℝ | ⌊x / δ⌋ = k}
  have hA_eq : ∀ k : ℤ, A k = Set.Ico ((k : ℝ) * δ) (((k : ℝ) + 1) * δ) := fun k ↦ by
    ext x; simp only [A, mem_ofPred_eq, Int.floor_eq_iff, mem_Ico]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨(le_div_iff₀ hδ).mp h1, (div_lt_iff₀ hδ).mp h2⟩,
      fun ⟨h1, h2⟩ ↦ ⟨(le_div_iff₀ hδ).mpr h1, (div_lt_iff₀ hδ).mpr h2⟩⟩
  have hA_meas : ∀ k : ℤ, MeasurableSet (A k) := fun k ↦ by rw [hA_eq k]; exact measurableSet_Ico
  have hA_vol : ∀ k : ℤ, volume (A k) = ENNReal.ofReal δ := fun k ↦ by
    rw [hA_eq k, Real.volume_Ico, show ((k : ℝ) + 1) * δ - (k : ℝ) * δ = δ by ring]
  rw [lintegral_eq_tsum_floor_div (δ := δ) volume]; constructor
  · rw [← ENNReal.tsum_mul_left]; refine tsum_le_tsum fun k ↦ ?_
    have hsub : ∀ y ∈ A k, A k ⊆ closedBallInf y δ := fun y hy z hz ↦ by
      rw [hA_eq k, mem_Ico] at hy hz; rw [mem_closedBallInf]; exact ⟨by linarith, by linarith⟩
    rw [show ENNReal.ofReal δ * P (A k) ^ β = ∫⁻ _y in A k, P (A k) ^ β ∂volume by
      rw [lintegral_const, Measure.restrict_apply_univ, hA_vol k, mul_comm]]
    exact lintegral_mono_ae ((ae_restrict_mem (hA_meas k)).mono fun y hy ↦
      ENNReal.rpow_le_rpow (measure_mono (hsub y hy)) hβ0.le)
  · have hm1 : (∑' k : ℤ, P (A (k - 1)) ^ β) = ∑' k : ℤ, P (A k) ^ β :=
      (Equiv.subRight (1 : ℤ)).tsum_eq (fun k : ℤ ↦ P (A k) ^ β)
    have hp1 : (∑' k : ℤ, P (A (k + 1)) ^ β) = ∑' k : ℤ, P (A k) ^ β :=
      (Equiv.addRight (1 : ℤ)).tsum_eq (fun k : ℤ ↦ P (A k) ^ β)
    have hsh3 : (∑' k : ℤ, (P (A (k - 1)) ^ β + P (A k) ^ β + P (A (k + 1)) ^ β)) =
        3 * ∑' k : ℤ, P (A k) ^ β := by rw [tsum_add, tsum_add, hm1, hp1]; ring
    calc (∑' k : ℤ, ∫⁻ y in A k, P (closedBallInf y δ) ^ β ∂volume)
        ≤ ∑' k : ℤ, ENNReal.ofReal δ *
            (P (A (k - 1)) ^ β + P (A k) ^ β + P (A (k + 1)) ^ β) := tsum_le_tsum fun k ↦ by
          calc (∫⁻ y in A k, P (closedBallInf y δ) ^ β ∂volume)
              ≤ ∫⁻ _y in A k, (P (A (k - 1)) ^ β + P (A k) ^ β + P (A (k + 1)) ^ β) ∂volume :=
                lintegral_mono_ae ((ae_restrict_mem (hA_meas k)).mono fun y hy ↦
                  (ENNReal.rpow_le_rpow
                    ((measure_mono (closedBallInf_subset_three_floor_cells hδ hy)).trans
                      ((measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)))
                    hβ0.le).trans (ennreal_rpow_add_three_le_of_le_one _ _ _ hβ0 hβ1))
            _ = ENNReal.ofReal δ * (P (A (k - 1)) ^ β + P (A k) ^ β + P (A (k + 1)) ^ β) := by
                rw [lintegral_const, Measure.restrict_apply_univ, hA_vol k, mul_comm]
      _ = 3 * ENNReal.ofReal δ * ∑' k : ℤ, P (A k) ^ β := by
          rw [ENNReal.tsum_mul_left, hsh3, ← mul_assoc, mul_comm (ENNReal.ofReal δ) 3]

private lemma lintegral_closedBallInf_rpow_ne_top_iff_of_one_lt (P : Measure ℝ) [SFinite P]
    {α ε₁ ε₂ : ℝ} (hα1 : 1 < α) (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) :
    (∫⁻ y, P (closedBallInf y (ε₁ / 2)) ^ (1 / α) ∂volume) ≠ ∞ ↔
      (∫⁻ y, P (closedBallInf y (ε₂ / 2)) ^ (1 / α) ∂volume) ≠ ∞ := by
  have hα0 : 0 < α := zero_lt_one.trans hα1
  have hβ0 : 0 < 1 / α := one_div_pos.mpr hα0
  have hβ1 : 1 / α ≤ 1 := ((div_lt_one hα0).mpr hα1).le
  let J : ℝ → ℝ≥0∞ := fun ε ↦ ∫⁻ y, P (closedBallInf y (ε / 2)) ^ (1 / α) ∂volume
  have hmono : ∀ {u v : ℝ}, u ≤ v → J u ≤ J v := fun huv ↦ lintegral_mono fun y ↦
    ENNReal.rpow_le_rpow (measure_mono fun x hx ↦ by
      rw [mem_closedBallInf] at hx ⊢; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩) hβ0.le
  have h3 : ∀ {u : ℝ}, 0 < u → J (3 * u) ≤ 3 * J u := fun {u} hu ↦
    (lintegral_mono fun y ↦ (ENNReal.rpow_le_rpow (by
        rw [closedBallInf_three_mul_div_two y hu.le]
        exact (measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl))
      hβ0.le).trans (ennreal_rpow_add_three_le_of_le_one _ _ _ hβ0 hβ1)).trans_eq
      (lintegral_three_shifts_closedBallInf P)
  have hpow : ∀ {u : ℝ}, 0 < u → ∀ n : ℕ, J ((3 : ℝ) ^ n * u) ≤ (3 : ℝ≥0∞) ^ n * J u := by
    intro u hu n; induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_assoc, pow_succ']
      exact (h3 (by positivity)).trans
        ((mul_le_mul_of_nonneg_left ih zero_le).trans_eq (mul_assoc _ _ _).symm)
  have hn3 : ∀ m : ℕ, (m : ℝ) ≤ (3 : ℝ) ^ m := fun m ↦ by
    induction m with
    | zero => simp
    | succ k ihk =>
      push_cast; have h1 : (1 : ℝ) ≤ (3 : ℝ) ^ k := one_le_pow₀ (by norm_num)
      linarith [show (3 : ℝ) ^ (k + 1) = 3 * (3 : ℝ) ^ k by ring]
  have himp : ∀ {u v : ℝ}, 0 < u → 0 < v → J u ≠ ∞ → J v ≠ ∞ := fun {u v} hu hv hJu ↦ by
    obtain ⟨n, hn⟩ := exists_nat_gt (v / u)
    exact ((hmono ((div_lt_iff₀ hu).mp (hn.trans_le (hn3 n))).le).trans (hpow hu n)).trans_lt
      (ENNReal.mul_lt_top (ENNReal.pow_lt_top (by norm_num)) (lt_top_iff_ne_top.mpr hJu)) |>.ne
  exact ⟨himp hε₁ hε₂, himp hε₂ hε₁⟩

/-- For $\alpha \in (0, 1) \cup (1, \infty)$ and $\varepsilon > 0$, `uniformBallG α P ε < ∞` iff
`uniformAlphaMI α P ε < ∞`. -/
theorem uniformBallG_lt_top_iff_uniformAlphaMI_lt_top (P : Measure ℝ) [IsProbabilityMeasure P]
    {α ε : ℝ} (hα0 : 0 < α) (hα1 : α ≠ 1) (hε : 0 < ε) :
    uniformBallG α P ε < ∞ ↔ uniformAlphaMI α P ε < ∞ := by
  rcases lt_or_gt_of_ne hα1 with hlt1 | hgt1
  · exact ⟨fun _ ↦ uniformAlphaMI_lt_top_of_lt_one P hα0 hlt1 hε,
      fun _ ↦ uniformBallG_lt_top_of_lt_one P hα0 hlt1 hε⟩
  · refine ⟨fun hG ↦ ?_, (uniformBallG_le_uniformAlphaMI P hα0 hα1 hε).trans_lt⟩
    let β : ℝ := 1 / α
    have hβ0 : 0 < β := one_div_pos.mpr hα0; have hβ1 : β < 1 := (div_lt_one hα0).mpr hgt1
    let B : ℝ≥0∞ := ∫⁻ x, (P (closedBallInf x ε)) ^ ((1 - α) / α) ∂P
    have hB_top : B ≠ ∞ := by
      intro htop; have hE := ereal_coe_uniformBallG P (ε := ε) hα0 hα1
      change (uniformBallG α P ε : EReal) = ((α / (α - 1) : ℝ) : EReal) * ENNReal.log B at hE
      rw [htop, ENNReal.log_top, EReal.coe_mul_top_of_pos (div_pos hα0 (sub_pos.mpr hgt1))] at hE
      exact hG.ne (EReal.coe_ennreal_eq_top_iff.mp hE)
    let A : ℤ → Set ℝ := fun k ↦ {x : ℝ | ⌊x / ε⌋ = k}
    have hA_meas : ∀ k : ℤ, MeasurableSet (A k) := fun k ↦
      (Int.measurable_floor.comp (measurable_id.div_const ε)) (measurableSet_singleton k)
    let q : ℤ → ℝ≥0∞ := fun k ↦ P (A k)
    let S : ℤ → ℝ≥0∞ := fun k ↦ q (k - 1) + q k + q (k + 1)
    have hsum_B : (∑' k : ℤ, q k * (S k) ^ (β - 1)) ≤ B := by
      dsimp only [B]
      rw [← (show β - 1 = (1 - α) / α by dsimp [β]; field_simp [hα0.ne']),
        lintegral_eq_tsum_floor_div (δ := ε) P]
      refine tsum_le_tsum fun k ↦ ?_
      rw [show q k * (S k) ^ (β - 1) = ∫⁻ _x in A k, (S k) ^ (β - 1) ∂P by
        rw [lintegral_const, Measure.restrict_apply_univ, mul_comm]]
      exact lintegral_mono_ae ((ae_restrict_mem (hA_meas k)).mono fun x hx ↦
        ennreal_rpow_anti_of_nonpos
          ((measure_mono (closedBallInf_subset_three_floor_cells hε hx)).trans
            ((measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)))
          (sub_nonpos.mpr hβ1.le))
    let c : ℝ≥0∞ := ENNReal.ofReal ((4 : ℝ) ^ (-(1 / β)))
    have hc_pos : 0 < c := ENNReal.ofReal_pos.mpr (by positivity)
    have hc_pow : c ^ β = 4⁻¹ := by
      rw [ENNReal.ofReal_rpow_of_pos (by positivity), ← Real.rpow_mul (by positivity), neg_mul,
        one_div_mul_cancel hβ0.ne', Real.rpow_neg_one, ENNReal.ofReal_inv_of_pos (by positivity)]
      norm_num
    let M : ℝ≥0∞ := (1 + 2 * c⁻¹) ^ (1 - β)
    have hM_top : M ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.mpr hβ1.le)
      (ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top,
        ENNReal.mul_ne_top (by simp) (ENNReal.inv_ne_top.mpr hc_pos.ne')⟩)
    have hS_top : ∀ k : ℤ, S k ≠ ∞ := fun k ↦
      ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨measure_ne_top P _, measure_ne_top P _⟩,
        measure_ne_top P _⟩
    have hpt : ∀ k : ℤ, (q k) ^ β ≤
        M * (q k * (S k) ^ (β - 1)) + 4⁻¹ * ((q (k - 1)) ^ β + (q (k + 1)) ^ β) := fun k ↦ by
      by_cases hqk0 : q k = 0
      · simp [hqk0, ENNReal.zero_rpow_of_pos hβ0]
      · have hSk0 : S k ≠ 0 := fun h0 ↦ by simp only [S, add_eq_zero] at h0; exact hqk0 h0.1.2
        let u := max (q (k - 1)) (q (k + 1))
        by_cases hcu : c * u ≤ q k
        · have hu_le : u ≤ c⁻¹ * q k := by
            simpa [← mul_assoc, ENNReal.inv_mul_cancel hc_pos.ne' ENNReal.ofReal_ne_top] using
              mul_le_mul_of_nonneg_left hcu (zero_le (a := c⁻¹))
          have hSk_le : S k ≤ (1 + 2 * c⁻¹) * q k := calc
            S k ≤ u + q k + u := add_le_add (add_le_add (le_max_left _ _) le_rfl) (le_max_right _ _)
            _ ≤ q k + 2 * (c⁻¹ * q k) := by
                rw [show u + q k + u = q k + 2 * u by ring]
                exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hu_le zero_le)
            _ = (1 + 2 * c⁻¹) * q k := by ring
          have h1 : (S k) ^ (1 - β) ≤ M * (q k) ^ (1 - β) :=
            (ENNReal.rpow_le_rpow hSk_le (sub_nonneg.mpr hβ1.le)).trans_eq
              (ENNReal.mul_rpow_of_nonneg _ _ (sub_nonneg.mpr hβ1.le))
          have h2 : 1 ≤ M * (q k) ^ (1 - β) * (S k) ^ (β - 1) := by
            rw [show (1 : ℝ≥0∞) = (S k) ^ ((1 - β) + (β - 1)) by norm_num,
              ENNReal.rpow_add _ _ hSk0 (hS_top k)]
            exact mul_le_mul_of_nonneg_right h1 zero_le
          refine (?_ : (q k) ^ β ≤ M * (q k * (S k) ^ (β - 1))).trans le_self_add
          calc (q k) ^ β ≤ (q k) ^ β * (M * (q k) ^ (1 - β) * (S k) ^ (β - 1)) := by
                simpa using mul_le_mul_of_nonneg_left h2 (zero_le (a := (q k) ^ β))
            _ = M * ((q k) ^ β * (q k) ^ (1 - β)) * (S k) ^ (β - 1) := by ring
            _ = M * (q k * (S k) ^ (β - 1)) := by
                rw [← ENNReal.rpow_add _ _ hqk0 (measure_ne_top P _),
                  show β + (1 - β) = 1 by ring, ENNReal.rpow_one, mul_assoc]
        · have hu_pow : u ^ β ≤ (q (k - 1)) ^ β + (q (k + 1)) ^ β := by
            dsimp only [u]; rcases max_cases (q (k - 1)) (q (k + 1)) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
            · exact le_self_add
            · exact le_add_self
          refine ((ENNReal.rpow_le_rpow (le_of_not_ge hcu) hβ0.le).trans ?_).trans le_add_self
          rw [ENNReal.mul_rpow_of_nonneg _ _ hβ0.le, hc_pow]
          exact mul_le_mul_of_nonneg_left hu_pow zero_le
    have hQ_ne_top : (∑' k : ℤ, (q k) ^ β) ≠ ∞ := by
      refine ((?_ : (∑' k : ℤ, (q k) ^ β) ≤ 2 * M * B + 1).trans_lt (ENNReal.add_lt_top.mpr
        ⟨ENNReal.mul_lt_top (ENNReal.mul_lt_top (by simp) hM_top.lt_top)
          (lt_top_iff_ne_top.mpr hB_top), ENNReal.one_lt_top⟩)).ne
      rw [tsum_eq_iSup_sum]; refine iSup_le fun s ↦ ?_
      let N := s.sup Int.natAbs; let I := Finset.Icc (-(N : ℤ)) (N : ℤ)
      refine (Finset.sum_le_sum_of_subset fun k hk ↦ by
        have hle : |k| ≤ (N : ℤ) := by
          rw [← Int.natCast_natAbs]; exact Nat.cast_le.mpr (Finset.le_sup (f := Int.natAbs) hk)
        exact Finset.mem_Icc.mpr (abs_le.mp hle)).trans ?_
      let Z := ∑ k ∈ I, (q k) ^ β
      have hZ_top : Z ≠ ∞ := (ENNReal.sum_lt_top.mpr fun k _ ↦
        ENNReal.rpow_lt_top_of_nonneg hβ0.le (measure_ne_top P _)).ne
      have hq_le1 : ∀ k : ℤ, (q k) ^ β ≤ 1 := fun k ↦ by
        simpa using ENNReal.rpow_le_rpow (prob_le_one (μ := P)) hβ0.le
      have hsh : ∀ d : ℤ, d = -1 ∨ d = 1 → ∑ k ∈ I, (q (k + d)) ^ β ≤ Z + 1 := fun d hd ↦ by
        let b : ℤ := if d = -1 then -(N : ℤ) - 1 else (N : ℤ) + 1
        have hb : b ∉ I := by simp only [b, I, Finset.mem_Icc]; rcases hd with rfl | rfl <;> simp
        have hsub : I.image (· + d) ⊆ insert b I := fun k hk ↦ by
          rcases Finset.mem_image.mp hk with ⟨l, hl, rfl⟩
          rw [Finset.mem_Icc] at hl; simp only [b, I, Finset.mem_insert, Finset.mem_Icc]
          rcases hd with rfl | rfl <;> simp <;> omega
        rw [← Finset.sum_image (f := fun k ↦ (q k) ^ β) fun _ _ _ _ h ↦ add_left_injective d h]
        exact (Finset.sum_le_sum_of_subset hsub).trans (by
          rw [Finset.sum_insert hb, add_comm]; exact add_le_add le_rfl (hq_le1 b))
      have hsum_I : ∑ k ∈ I, q k * (S k) ^ (β - 1) ≤ B := (sum_le_tsum I).trans hsum_B
      have hZ_le : Z ≤ M * B + 4⁻¹ * ((Z + 1) + (Z + 1)) := calc
        Z ≤ ∑ k ∈ I, (M * (q k * (S k) ^ (β - 1)) +
              4⁻¹ * ((q (k - 1)) ^ β + (q (k + 1)) ^ β)) := Finset.sum_le_sum fun k _ ↦ hpt k
        _ = M * (∑ k ∈ I, q k * (S k) ^ (β - 1)) +
              4⁻¹ * ((∑ k ∈ I, (q (k + -1)) ^ β) + ∑ k ∈ I, (q (k + 1)) ^ β) := by
            simp_rw [sub_eq_add_neg]; rw [Finset.sum_add_distrib, ← Finset.mul_sum,
              ← Finset.mul_sum, Finset.sum_add_distrib]
        _ ≤ M * B + 4⁻¹ * ((Z + 1) + (Z + 1)) := add_le_add
            (mul_le_mul_of_nonneg_left hsum_I zero_le)
            (mul_le_mul_of_nonneg_left (add_le_add (hsh (-1) (Or.inl rfl))
              (hsh 1 (Or.inr rfl))) zero_le)
      have hmul := mul_le_mul_of_nonneg_left hZ_le (zero_le (a := (2 : ℝ≥0∞)))
      have h24 : (2 : ℝ≥0∞) * 4⁻¹ * 2 = 1 := by
        rw [mul_comm _ (2 : ℝ≥0∞), ← mul_assoc, show (2 : ℝ≥0∞) * 2 = 4 by norm_num,
          ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]
      have hrhs : (2 : ℝ≥0∞) * (M * B + 4⁻¹ * ((Z + 1) + (Z + 1))) = (2 * M * B + 1) + Z := by
        rw [show (2 : ℝ≥0∞) * (M * B + 4⁻¹ * ((Z + 1) + (Z + 1))) =
          2 * M * B + (2 * 4⁻¹ * 2) * (Z + 1) by ring, h24, one_mul]; ring
      rw [two_mul, hrhs] at hmul; exact (ENNReal.add_le_add_iff_right hZ_top).mp hmul
    have hJ2ε_top : (∫⁻ y, P (closedBallInf y (2 * ε / 2)) ^ (1 / α) ∂volume) ≠ ∞ := by
      rw [show 2 * ε / 2 = ε by ring]
      exact ((lintegral_closedBallInf_rpow_bounds_floor_div P hε hβ0 hβ1.le).2.trans_lt
        (ENNReal.mul_lt_top (ENNReal.mul_lt_top (by norm_num) ENNReal.ofReal_lt_top)
          (lt_top_iff_ne_top.mpr hQ_ne_top))).ne
    exact (uniformAlphaMI_lt_top_iff_lintegral_ne_top P hα0 hα1 hε).mpr
      ((lintegral_closedBallInf_rpow_ne_top_iff_of_one_lt P hgt1 (by positivity) hε).mp hJ2ε_top)

/-- For $\alpha \in (0, 1) \cup (1, \infty)$ and $\varepsilon > 0$, `uniformAlphaMI α P ε < ∞` iff
$H_{1/\alpha}(\lfloor \mathsf{X} \rfloor) < \infty$. -/
theorem uniformAlphaMI_lt_top_iff_floor_lt_top (P : Measure ℝ) [IsProbabilityMeasure P]
    {α ε : ℝ} (hα0 : 0 < α) (hα1 : α ≠ 1) (hε : 0 < ε) :
    uniformAlphaMI α P ε < ∞ ↔
      renyiEntropyRV (ENNReal.ofReal (1 / α)) (fun x : ℝ ↦ (⌊x⌋ : ℝ)) P < ∞ := by
  change uniformAlphaMI α P ε < ∞ ↔
    renyiEntropyRV (ENNReal.ofReal (1 / α)) ((Int.cast : ℤ → ℝ) ∘ Int.floor) P < ∞
  rw [renyiEntropyRV_comp_of_injective Int.cast_injective]
  rcases lt_or_gt_of_ne hα1 with hlt1 | hgt1
  · exact ⟨fun _ ↦ renyiEntropyRV_lt_top_of_one_lt
        (by rw [ENNReal.one_lt_ofReal]; exact one_lt_one_div hα0 hlt1) Int.floor P,
      fun _ ↦ uniformAlphaMI_lt_top_of_lt_one P hα0 hlt1 hε⟩
  · have hβ0 : 0 < 1 / α := one_div_pos.mpr hα0; have hβ1 : 1 / α < 1 := (div_lt_one hα0).mpr hgt1
    have hsum_fl : HasSum (fun k : ℤ ↦ P {x : ℝ | ⌊x⌋ = k}) 1 :=
      hasSum_fiber_of_countable Int.measurable_floor P
    let p : PMF ℤ := ⟨fun k ↦ P {x : ℝ | ⌊x⌋ = k}, hsum_fl⟩
    have hof_ne1 : ENNReal.ofReal (1 / α) ≠ 1 := by rw [Ne, ENNReal.ofReal_eq_one]; exact hβ1.ne
    have hpmf_lt : pmfRenyiEntropy (ENNReal.ofReal (1 / α)) p < ∞ ↔
        (∑' k : ℤ, P {x : ℝ | ⌊x⌋ = k} ^ (1 / α)) ≠ ∞ := by
      rw [pmfRenyiEntropy_of_ne (ENNReal.ofReal_pos.mpr hβ0).ne' hof_ne1 ENNReal.ofReal_ne_top,
        ENNReal.toReal_ofReal hβ0.le]
      let S : ℝ≥0∞ := ∑' k : ℤ, (p k) ^ (1 / α)
      have hS_pos : 0 < S := by
        obtain ⟨k0, hk0⟩ := p.support_nonempty
        exact (ENNReal.rpow_pos ((p.apply_pos_iff k0).mpr hk0) (p.apply_ne_top k0)).trans_le
          (le_tsum (fun k ↦ (p k) ^ (1 / α)) k0)
      change ((((1 - 1 / α)⁻¹ : ℝ) : EReal) * ENNReal.log S).toENNReal < ∞ ↔ S ≠ ∞
      refine ⟨fun hlt htop ↦ ?_, fun hfin ↦ ?_⟩
      · rw [htop, ENNReal.log_top, EReal.coe_mul_top_of_pos (inv_pos.mpr (sub_pos.mpr hβ1)),
          EReal.toENNReal_top] at hlt; exact lt_irrefl _ hlt
      · rw [ENNReal.log_pos_real hS_pos.ne' hfin, ← EReal.coe_mul, EReal.real_coe_toENNReal]
        exact ENNReal.ofReal_lt_top
    obtain ⟨hlo, hhi⟩ := lintegral_closedBallInf_rpow_bounds_floor_div P one_pos hβ0 hβ1.le
    simp only [div_one, ENNReal.ofReal_one, one_mul, mul_one] at hlo hhi
    rw [renyiEntropyRV_of_hasSum _ hsum_fl, hpmf_lt,
      uniformAlphaMI_lt_top_iff_lintegral_ne_top P hα0 hα1 hε,
      lintegral_closedBallInf_rpow_ne_top_iff_of_one_lt P hgt1 hε two_pos,
      show (2 : ℝ) / 2 = 1 by norm_num]
    exact ⟨fun hJ ↦ (hlo.trans_lt (lt_top_iff_ne_top.mpr hJ)).ne,
      fun hS ↦ (hhi.trans_lt (ENNReal.mul_lt_top (by norm_num) (lt_top_iff_ne_top.mpr hS))).ne⟩

/-- Whenever $H_{1/\alpha}(\lfloor \mathsf{X} \rfloor) < \infty$ ($\alpha \ne 1$,
$\varepsilon > 0$), `uniformAlphaMI α P ε`, `uniformBallG α P ε`, and `awgnAlphaMI α P (ε ^ 2)⁻¹`
are finite. -/
theorem uniformAlphaMI_lt_top_of_floor_lt_top (P : Measure ℝ) [IsProbabilityMeasure P]
    {α ε : ℝ} (hα0 : 0 < α) (hα1 : α ≠ 1) (hε : 0 < ε)
    (hfl : renyiEntropyRV (ENNReal.ofReal (1 / α)) (fun x : ℝ ↦ (⌊x⌋ : ℝ)) P < ∞) :
    uniformAlphaMI α P ε < ∞ ∧ uniformBallG α P ε < ∞ ∧ awgnAlphaMI α P (ε ^ 2)⁻¹ < ∞ := by
  have hu := (uniformAlphaMI_lt_top_iff_floor_lt_top P hα0 hα1 hε).mpr hfl
  exact ⟨hu, (uniformBallG_lt_top_iff_uniformAlphaMI_lt_top P hα0 hα1 hε).mpr hu,
    (awgnAlphaMI_lt_top_iff_uniformAlphaMI_lt_top P hα0 hα1 hε).mpr hu⟩

/-- Explicit $\alpha$-dependent lower additive constant $c'_\alpha$ comparing Gaussian
$\alpha$-mutual information with `uniformBallG`. -/
def awgnBallLowerConst (α : ℝ) : ℝ :=
  if α < 1 then (α / (α - 1)) * Real.log (awgnUniformUpperConst α)
  else (α / (α - 1)) * Real.log (awgnUniformLowerConst α)

theorem awgnBallLowerConst_def (α : ℝ) :
    awgnBallLowerConst α = if α < 1 then (α / (α - 1)) * Real.log (awgnUniformUpperConst α)
      else (α / (α - 1)) * Real.log (awgnUniformLowerConst α) := by rfl

/-- Explicit $\alpha$-dependent upper additive constant $C'_\alpha$ comparing Gaussian
$\alpha$-mutual information with `uniformBallG`. -/
def awgnBallUpperConst (α : ℝ) : ℝ :=
  if α < 1 then (α / (α - 1)) * Real.log (awgnUniformLowerConst α) + Real.log 3
  else (α / (α - 1)) * Real.log (awgnUniformUpperConst α) + α * Real.log 3

theorem awgnBallUpperConst_def (α : ℝ) :
    awgnBallUpperConst α =
      if α < 1 then (α / (α - 1)) * Real.log (awgnUniformLowerConst α) + Real.log 3
      else (α / (α - 1)) * Real.log (awgnUniformUpperConst α) + α * Real.log 3 := by rfl

/-- Uniform-in-$\varepsilon$ additive comparison $g_\alpha(\mathsf{X}, \varepsilon) + c'_\alpha \le
I_\alpha(\mathsf{X}; \mathsf{X} + \varepsilon \mathsf{Z}) \le g_\alpha(\mathsf{X}, \varepsilon) +
C'_\alpha$ for $\alpha \in (0, 1) \cup (1, \infty)$ and $\varepsilon > 0$ under
$H_{1/\alpha}(\lfloor \mathsf{X} \rfloor) < \infty$. -/
theorem awgnAlphaMI_toReal_bounds_uniformBallG (P : Measure ℝ) [IsProbabilityMeasure P]
    {α ε : ℝ} (hα0 : 0 < α) (hα1 : α ≠ 1) (hε : 0 < ε)
    (hfl : renyiEntropyRV (ENNReal.ofReal (1 / α)) (fun x : ℝ ↦ (⌊x⌋ : ℝ)) P < ∞) :
    (uniformBallG α P ε).toReal + awgnBallLowerConst α ≤ (awgnAlphaMI α P (ε ^ 2)⁻¹).toReal ∧
      (awgnAlphaMI α P (ε ^ 2)⁻¹).toReal ≤ (uniformBallG α P ε).toReal + awgnBallUpperConst α := by
  obtain ⟨hu_fin, _, hg_fin⟩ := uniformAlphaMI_lt_top_of_floor_lt_top P hα0 hα1 hε hfl
  obtain ⟨hexp_lo, hexp_hi⟩ :=
    real_exp_div_mul_awgnAlphaMI_bounds_uniformAlphaMI P hα0 hα1 hε hg_fin
  have hlog_lo : Real.log (awgnUniformLowerConst α) + ((α - 1) / α) * (uniformAlphaMI α P ε).toReal
      ≤ ((α - 1) / α) * (awgnAlphaMI α P (ε ^ 2)⁻¹).toReal := by
    have h := Real.log_le_log (mul_pos (awgnUniformLowerConst_pos α) (Real.exp_pos _)) hexp_lo
    rwa [Real.log_mul (awgnUniformLowerConst_pos α).ne' (Real.exp_pos _).ne',
      Real.log_exp, Real.log_exp] at h
  have hlog_hi : ((α - 1) / α) * (awgnAlphaMI α P (ε ^ 2)⁻¹).toReal ≤
      Real.log (awgnUniformUpperConst α) + ((α - 1) / α) * (uniformAlphaMI α P ε).toReal := by
    have h := Real.log_le_log (Real.exp_pos _) hexp_hi
    rwa [Real.log_mul (awgnUniformUpperConst_pos α).ne' (Real.exp_pos _).ne',
      Real.log_exp, Real.log_exp] at h
  have hG_le_u := ENNReal.toReal_mono hu_fin.ne (uniformBallG_le_uniformAlphaMI P hα0 hα1 hε)
  have hu_le_G := uniformAlphaMI_toReal_le_uniformBallG_add P hα0 hα1 hε hu_fin
  obtain ⟨hu3_lo, hu3_hi⟩ := uniformAlphaMI_toReal_bounds_three_mul P hα0 hα1 hε hu_fin
  have hcancel : ∀ x : ℝ, (α / (α - 1)) * (((α - 1) / α) * x) = x := fun x ↦ by
    field_simp [hα0.ne', sub_ne_zero.mpr hα1]
  rcases lt_or_gt_of_ne hα1 with hlt1 | hgt1
  · have hneg : α / (α - 1) < 0 := div_neg_of_pos_of_neg hα0 (sub_neg.mpr hlt1)
    rw [max_eq_left (hneg.le.trans zero_le_one), one_mul] at hu3_hi
    have h1 := mul_le_mul_of_nonpos_left hlog_hi hneg.le
    have h2 := mul_le_mul_of_nonpos_left hlog_lo hneg.le
    rw [mul_add, hcancel, hcancel] at h1 h2
    simp only [awgnBallLowerConst_def, awgnBallUpperConst_def, hlt1, ↓reduceIte]
    have hdiff_le := mul_le_mul_of_nonneg_left (by linarith :
      (uniformAlphaMI α P ε).toReal - (uniformAlphaMI α P (3 * ε)).toReal ≤ Real.log 3)
      (sub_nonneg.mpr hlt1.le)
    exact ⟨by linarith, by linarith⟩
  · have hpos : 0 < α / (α - 1) := div_pos hα0 (sub_pos.mpr hgt1)
    have h1 := mul_le_mul_of_nonneg_left hlog_lo hpos.le
    have h2 := mul_le_mul_of_nonneg_left hlog_hi hpos.le
    rw [mul_add, hcancel, hcancel] at h1 h2
    simp only [awgnBallLowerConst_def, awgnBallUpperConst_def, not_lt.mpr hgt1.le, ↓reduceIte]
    have hdiff_nn := mul_nonneg (sub_nonneg.mpr hgt1.le) (sub_nonneg.mpr hu3_lo)
    exact ⟨by linarith, by linarith⟩

/-! ### High-SNR Information Dimension Characterization -/

private lemma tendsto_inv_sqrt_nhdsGT :
    Tendsto (fun snr : ℝ ↦ (Real.sqrt snr)⁻¹) atTop (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.mpr ⟨tendsto_inv_atTop_zero.comp (Filter.tendsto_atTop_atTop.mpr fun b ↦
    ⟨max 0 (b ^ 2), fun x hx ↦ by
      by_cases hb : b ≤ 0
      · exact hb.trans (Real.sqrt_nonneg x)
      · push Not at hb
        simpa [Real.sqrt_sq hb.le] using Real.sqrt_le_sqrt ((le_max_right _ _).trans hx)⟩),
    (eventually_gt_atTop 0).mono fun _ hsnr ↦ inv_pos.mpr (Real.sqrt_pos.mpr hsnr)⟩

private lemma tendsto_inv_sq_atTop : Tendsto (fun ε : ℝ ↦ (ε ^ 2)⁻¹) (𝓝[>] 0) atTop := by
  refine Filter.tendsto_atTop.mpr fun B ↦ ?_
  let M : ℝ := max 1 B; have hM : 0 < M := lt_of_lt_of_le one_pos (le_max_left 1 B)
  filter_upwards [Ioo_mem_nhdsGT (inv_pos.mpr (Real.sqrt_pos.mpr hM))] with ε ⟨hε0, hε_lt⟩
  have h1 := pow_lt_pow_left₀ hε_lt hε0.le (by norm_num : 2 ≠ 0)
  rw [inv_pow, Real.sq_sqrt hM.le] at h1
  exact (le_max_right 1 B).trans ((le_inv_comm₀ hM (sq_pos_of_pos hε0)).mpr h1.le)

private lemma ereal_le_of_forall_pos_le {x y : EReal}
    (h : ∀ δ : ℝ, 0 < δ → x ≤ y + (δ : EReal)) : x ≤ y := by
  induction y with
  | bot => simpa using h 1 one_pos
  | top => exact le_top
  | coe r =>
    induction x with
    | bot => exact bot_le
    | top =>
      have h1 := h 1 one_pos; rw [← EReal.coe_add] at h1
      exact (EReal.coe_ne_top _ (top_unique h1)).elim
    | coe s =>
      exact EReal.coe_le_coe_iff.mpr (le_of_forall_pos_le_add fun δ hδ ↦
        EReal.coe_le_coe_iff.mp (by simpa [← EReal.coe_add] using h δ hδ))

private lemma ereal_coe_ennreal_div_coe {x : ℝ≥0∞} (hx : x ≠ ∞) (y : ℝ) :
    (x : EReal) / (y : EReal) = ((x.toReal / y : ℝ) : EReal) := by
  conv_lhs => rw [← ENNReal.ofReal_toReal hx]
  rw [EReal.coe_ennreal_ofReal, max_eq_left ENNReal.toReal_nonneg, ← EReal.coe_div]

private lemma eventually_atTop_awgnAlphaMI_ratio_sandwich (P : Measure ℝ) [IsProbabilityMeasure P]
    {α δ : ℝ} (hα0 : 0 < α) (hα1 : α ≠ 1) (hδ : 0 < δ)
    (hfl : renyiEntropyRV (ENNReal.ofReal (1 / α)) (fun x : ℝ ↦ (⌊x⌋ : ℝ)) P < ∞) :
    ∀ᶠ snr : ℝ in atTop,
      renyiBallRatio (1 / α) P (Real.sqrt snr)⁻¹ ≤
        (awgnAlphaMI α P snr : EReal) / (((1 / 2) * Real.log snr : ℝ) : EReal) + (δ : EReal) ∧
      (awgnAlphaMI α P snr : EReal) / (((1 / 2) * Real.log snr : ℝ) : EReal) ≤
        renyiBallRatio (1 / α) P (Real.sqrt snr)⁻¹ + (δ : EReal) := by
  let K : ℝ := max (|awgnBallLowerConst α|) (|awgnBallUpperConst α|)
  refine (eventually_gt_atTop (max 2 (Real.exp (2 * K / δ)))).mono fun snr hsnr ↦ ?_
  have hsnr2 : 2 < snr := (le_max_left _ _).trans_lt hsnr
  have hsnr0 : 0 < snr := by positivity
  let ε : ℝ := (Real.sqrt snr)⁻¹
  have hε0 : 0 < ε := inv_pos.mpr (Real.sqrt_pos.mpr hsnr0)
  have hε1 : ε < 1 := inv_lt_one_of_one_lt₀ (by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by linarith))
  have hε_sq : (ε ^ 2)⁻¹ = snr := by dsimp [ε]; rw [inv_pow, Real.sq_sqrt hsnr0.le, inv_inv]
  have hhalf_log_pos : 0 < (1 / 2) * Real.log snr :=
    mul_pos (by norm_num) (Real.log_pos (by linarith))
  have hneg_log_ε : -Real.log ε = (1 / 2) * Real.log snr := by
    dsimp [ε]; rw [Real.log_inv, neg_neg, Real.log_sqrt hsnr0.le]; ring
  have hK_div : K / ((1 / 2) * Real.log snr) ≤ δ := by
    rw [div_le_iff₀ hhalf_log_pos]
    have hlog := Real.log_lt_log (Real.exp_pos _) ((le_max_right _ _).trans_lt hsnr)
    rw [Real.log_exp, div_lt_iff₀ hδ] at hlog; linarith
  obtain ⟨_, hG_fin, hg_fin⟩ := uniformAlphaMI_lt_top_of_floor_lt_top P hα0 hα1 hε0 hfl
  obtain ⟨hlo, hhi⟩ := awgnAlphaMI_toReal_bounds_uniformBallG P hα0 hα1 hε0 hfl
  rw [hε_sq] at hg_fin hlo hhi
  rw [← uniformBallG_div_neg_log_eq_renyiBallRatio P hα0 hε0 hε1, hneg_log_ε,
    ereal_coe_ennreal_div_coe hG_fin.ne, ereal_coe_ennreal_div_coe hg_fin.ne,
    ← EReal.coe_add, ← EReal.coe_add]
  have hc1 : -K ≤ awgnBallLowerConst α := neg_le_of_abs_le (le_max_left _ _)
  have hc2 : awgnBallUpperConst α ≤ K := (le_abs_self _).trans (le_max_right _ _)
  refine ⟨EReal.coe_le_coe_iff.mpr ?_, EReal.coe_le_coe_iff.mpr ?_⟩
  · have hdiv := div_le_div_of_nonneg_right (by linarith : (uniformBallG α P ε).toReal - K ≤
        (awgnAlphaMI α P snr).toReal) hhalf_log_pos.le
    rw [sub_div] at hdiv; linarith
  · have hdiv := div_le_div_of_nonneg_right (by linarith : (awgnAlphaMI α P snr).toReal ≤
        (uniformBallG α P ε).toReal + K) hhalf_log_pos.le
    rw [add_div] at hdiv; linarith

private lemma eventually_awgnAlphaMI_ratio_eq_top (P : Measure ℝ) [IsProbabilityMeasure P]
    {α : ℝ} (hα0 : 0 < α) (hα1 : α ≠ 1)
    (hfl : ¬ renyiEntropyRV (ENNReal.ofReal (1 / α)) (fun x : ℝ ↦ (⌊x⌋ : ℝ)) P < ∞) :
    ∀ᶠ snr : ℝ in atTop,
      (awgnAlphaMI α P snr : EReal) / (((1 / 2) * Real.log snr : ℝ) : EReal) = ⊤ :=
  (eventually_gt_atTop 1).mono fun snr hsnr ↦ by
    have hsnr0 : 0 < snr := zero_lt_one.trans hsnr
    let ε : ℝ := (Real.sqrt snr)⁻¹; have hε0 : 0 < ε := inv_pos.mpr (Real.sqrt_pos.mpr hsnr0)
    have hε_sq : (ε ^ 2)⁻¹ = snr := by dsimp [ε]; rw [inv_pow, Real.sq_sqrt hsnr0.le, inv_inv]
    have hg_top : awgnAlphaMI α P snr = ∞ := by
      rw [← top_le_iff]; by_contra hlt; push Not at hlt
      rw [← hε_sq, awgnAlphaMI_lt_top_iff_uniformAlphaMI_lt_top P hα0 hα1 hε0,
        uniformAlphaMI_lt_top_iff_floor_lt_top P hα0 hα1 hε0] at hlt; exact hfl hlt
    rw [hg_top, EReal.coe_ennreal_top]
    exact (EReal.divRightCoeOrderIso ((1 / 2) * Real.log snr)
      (mul_pos (by norm_num) (Real.log_pos hsnr))).map_top

/-- Unconditional `liminf` identity $\liminf_{\mathrm{snr} \to \infty}
\frac{I_\alpha(\mathsf{X}; \mathrm{snr})}{\frac{1}{2}\log \mathrm{snr}} =
\underline{d}_{1/\alpha}(\mathsf{X})$ in `EReal` for $\alpha \in (0, 1) \cup (1, \infty)$. -/
theorem liminf_awgnAlphaMI_div_half_log_eq_lowerRenyiInfoDim (P : Measure ℝ)
    [IsProbabilityMeasure P] {α : ℝ} (hα0 : 0 < α) (hα1 : α ≠ 1) :
    Filter.liminf
        (fun snr : ℝ ↦ (awgnAlphaMI α P snr : EReal) / (((1 / 2) * Real.log snr : ℝ) : EReal))
        atTop = lowerRenyiInfoDim (1 / α) P := by
  let awgnRatio : ℝ → EReal :=
    fun snr ↦ (awgnAlphaMI α P snr : EReal) / (((1 / 2) * Real.log snr : ℝ) : EReal)
  by_cases hfl : renyiEntropyRV (ENNReal.ofReal (1 / α)) (fun x : ℝ ↦ (⌊x⌋ : ℝ)) P < ∞
  · have hshift : ∀ (u : ℝ → EReal) (δ : ℝ),
        Filter.liminf u atTop + (δ : EReal) = Filter.liminf (fun s ↦ u s + (δ : EReal)) atTop :=
      fun u δ ↦ by simpa using (EReal.affineCoeOrderIso 1 one_pos δ).liminf_apply (f := atTop)
    have hcomp_eq : Filter.liminf awgnRatio atTop =
        Filter.liminf (fun snr : ℝ ↦ renyiBallRatio (1 / α) P (Real.sqrt snr)⁻¹) atTop :=
      le_antisymm
        (ereal_le_of_forall_pos_le fun δ hδ ↦ hshift _ δ ▸ liminf_le_liminf
          ((eventually_atTop_awgnAlphaMI_ratio_sandwich P hα0 hα1 hδ hfl).mono fun _ h ↦ h.2))
        (ereal_le_of_forall_pos_le fun δ hδ ↦ hshift _ δ ▸ liminf_le_liminf
          ((eventually_atTop_awgnAlphaMI_ratio_sandwich P hα0 hα1 hδ hfl).mono fun _ h ↦ h.1))
    rw [hcomp_eq, lowerRenyiInfoDim_def]
    refine le_antisymm ?_ (tendsto_inv_sqrt_nhdsGT.liminf_le_liminf_comp
      (u := renyiBallRatio (1 / α) P))
    refine (tendsto_inv_sq_atTop.liminf_le_liminf_comp
      (u := fun snr : ℝ ↦ renyiBallRatio (1 / α) P (Real.sqrt snr)⁻¹)).trans_eq (liminf_congr ?_)
    filter_upwards [Ioo_mem_nhdsGT one_pos] with ε ⟨hε0, _⟩
    dsimp only [Function.comp_apply]; rw [Real.sqrt_inv, Real.sqrt_sq hε0.le, inv_inv]
  · have hlo_top : lowerRenyiInfoDim (1 / α) P = ⊤ := by
      rw [← top_le_iff]; by_contra hlt; push Not at hlt
      exact hfl (renyiEntropyRV_floor_lt_top_of_lowerRenyiInfoDim_lt_top P (one_div_pos.mpr hα0)
        hlt)
    rw [hlo_top]
    exact (liminf_congr (eventually_awgnAlphaMI_ratio_eq_top P hα0 hα1 hfl)).trans
      (Filter.liminf_const (f := (atTop : Filter ℝ)) (⊤ : EReal))

/-- Unconditional `limsup` identity $\limsup_{\mathrm{snr} \to \infty}
\frac{I_\alpha(\mathsf{X}; \mathrm{snr})}{\frac{1}{2}\log \mathrm{snr}} =
\overline{d}_{1/\alpha}(\mathsf{X})$ in `EReal` for $\alpha \in (0, 1) \cup (1, \infty)$. -/
theorem limsup_awgnAlphaMI_div_half_log_eq_upperRenyiInfoDim (P : Measure ℝ)
    [IsProbabilityMeasure P] {α : ℝ} (hα0 : 0 < α) (hα1 : α ≠ 1) :
    Filter.limsup
        (fun snr : ℝ ↦ (awgnAlphaMI α P snr : EReal) / (((1 / 2) * Real.log snr : ℝ) : EReal))
        atTop = upperRenyiInfoDim (1 / α) P := by
  let awgnRatio : ℝ → EReal :=
    fun snr ↦ (awgnAlphaMI α P snr : EReal) / (((1 / 2) * Real.log snr : ℝ) : EReal)
  by_cases hfl : renyiEntropyRV (ENNReal.ofReal (1 / α)) (fun x : ℝ ↦ (⌊x⌋ : ℝ)) P < ∞
  · have hshift : ∀ (u : ℝ → EReal) (δ : ℝ),
        Filter.limsup u atTop + (δ : EReal) = Filter.limsup (fun s ↦ u s + (δ : EReal)) atTop :=
      fun u δ ↦ by simpa using (EReal.affineCoeOrderIso 1 one_pos δ).limsup_apply (f := atTop)
    have hcomp_eq : Filter.limsup awgnRatio atTop =
        Filter.limsup (fun snr : ℝ ↦ renyiBallRatio (1 / α) P (Real.sqrt snr)⁻¹) atTop :=
      le_antisymm
        (ereal_le_of_forall_pos_le fun δ hδ ↦ hshift _ δ ▸ limsup_le_limsup
          ((eventually_atTop_awgnAlphaMI_ratio_sandwich P hα0 hα1 hδ hfl).mono fun _ h ↦ h.2))
        (ereal_le_of_forall_pos_le fun δ hδ ↦ hshift _ δ ▸ limsup_le_limsup
          ((eventually_atTop_awgnAlphaMI_ratio_sandwich P hα0 hα1 hδ hfl).mono fun _ h ↦ h.1))
    rw [hcomp_eq, upperRenyiInfoDim_def]
    refine le_antisymm (tendsto_inv_sqrt_nhdsGT.limsup_comp_le_limsup
      (u := renyiBallRatio (1 / α) P)) ?_
    refine (?_ : Filter.limsup (renyiBallRatio (1 / α) P) (𝓝[>] 0) =
      Filter.limsup (fun ε : ℝ ↦ renyiBallRatio (1 / α) P (Real.sqrt ((ε ^ 2)⁻¹))⁻¹)
        (𝓝[>] 0)).trans_le
      (tendsto_inv_sq_atTop.limsup_comp_le_limsup
        (u := fun snr : ℝ ↦ renyiBallRatio (1 / α) P (Real.sqrt snr)⁻¹))
    refine limsup_congr ?_; filter_upwards [Ioo_mem_nhdsGT one_pos] with ε ⟨hε0, _⟩
    rw [Real.sqrt_inv, Real.sqrt_sq hε0.le, inv_inv]
  · have hlo_top : lowerRenyiInfoDim (1 / α) P = ⊤ := by
      rw [← top_le_iff]; by_contra hlt; push Not at hlt
      exact hfl (renyiEntropyRV_floor_lt_top_of_lowerRenyiInfoDim_lt_top P (one_div_pos.mpr hα0)
        hlt)
    have hup_top : upperRenyiInfoDim (1 / α) P = ⊤ :=
      top_unique (hlo_top ▸ lowerRenyiInfoDim_def (1 / α) P ▸ upperRenyiInfoDim_def (1 / α) P ▸
        liminf_le_limsup)
    rw [hup_top]
    exact (limsup_congr (eventually_awgnAlphaMI_ratio_eq_top P hα0 hα1 hfl)).trans
      (Filter.limsup_const (f := (atTop : Filter ℝ)) (⊤ : EReal))

/-- Existence of finite Rényi information dimension $d_{1/\alpha}(\mathsf{X}) = d$ ($\alpha \in
(0, 1) \cup (1, \infty)$) is equivalent to convergence of
$I_\alpha(\mathsf{X}; \mathrm{snr}) / (\frac{1}{2}\log \mathrm{snr})$ to $d$ in `EReal`. -/
theorem hasRenyiInfoDim_iff_tendsto_awgnAlphaMI_div_half_log (P : Measure ℝ)
    [IsProbabilityMeasure P] {α d : ℝ} (hα0 : 0 < α) (hα1 : α ≠ 1) :
    HasRenyiInfoDim (1 / α) P d ↔
      Tendsto
        (fun snr : ℝ ↦ (awgnAlphaMI α P snr : EReal) / (((1 / 2) * Real.log snr : ℝ) : EReal))
        atTop (𝓝 (d : EReal)) := by
  rw [hasRenyiInfoDim_iff]
  exact ⟨fun h ↦ tendsto_of_liminf_eq_limsup
      ((liminf_awgnAlphaMI_div_half_log_eq_lowerRenyiInfoDim P hα0 hα1).trans h.liminf_eq)
      ((limsup_awgnAlphaMI_div_half_log_eq_upperRenyiInfoDim P hα0 hα1).trans h.limsup_eq),
    fun h ↦ tendsto_of_liminf_eq_limsup
      ((liminf_awgnAlphaMI_div_half_log_eq_lowerRenyiInfoDim P hα0 hα1).symm.trans h.liminf_eq)
      ((limsup_awgnAlphaMI_div_half_log_eq_upperRenyiInfoDim P hα0 hα1).symm.trans h.limsup_eq)⟩

/-- Real-valued high-SNR limit: if `HasRenyiInfoDim (1 / α) P d` ($\alpha \in (0, 1) \cup
(1, \infty)$), then `(awgnAlphaMI α P snr).toReal / ((1 / 2) * Real.log snr) → d`. -/
theorem tendsto_awgnAlphaMI_toReal_div_half_log_of_hasRenyiInfoDim (P : Measure ℝ)
    [IsProbabilityMeasure P] {α d : ℝ} (hα0 : 0 < α) (hα1 : α ≠ 1)
    (hd : HasRenyiInfoDim (1 / α) P d) :
    Tendsto (fun snr : ℝ ↦ (awgnAlphaMI α P snr).toReal / ((1 / 2) * Real.log snr))
      atTop (𝓝 d) := by
  have hfl : renyiEntropyRV (ENNReal.ofReal (1 / α)) (fun x : ℝ ↦ (⌊x⌋ : ℝ)) P < ∞ :=
    renyiEntropyRV_floor_lt_top_of_lowerRenyiInfoDim_lt_top P (one_div_pos.mpr hα0)
      (hd.lowerRenyiInfoDim_eq ▸ EReal.coe_lt_top d)
  have htendE := (hasRenyiInfoDim_iff_tendsto_awgnAlphaMI_div_half_log P hα0 hα1).mp hd
  have hev : (fun snr : ℝ ↦ (((awgnAlphaMI α P snr).toReal / ((1 / 2) * Real.log snr) : ℝ) : EReal))
      =ᶠ[atTop] fun snr : ℝ ↦
        (awgnAlphaMI α P snr : EReal) / (((1 / 2) * Real.log snr : ℝ) : EReal) :=
    (eventually_gt_atTop 1).mono fun snr hsnr ↦ by
      have hsnr0 : 0 < snr := zero_lt_one.trans hsnr
      let ε : ℝ := (Real.sqrt snr)⁻¹; have hε0 : 0 < ε := inv_pos.mpr (Real.sqrt_pos.mpr hsnr0)
      have hε_sq : (ε ^ 2)⁻¹ = snr := by dsimp [ε]; rw [inv_pow, Real.sq_sqrt hsnr0.le, inv_inv]
      have hg_fin : awgnAlphaMI α P snr < ∞ :=
        hε_sq ▸ (uniformAlphaMI_lt_top_of_floor_lt_top P hα0 hα1 hε0 hfl).2.2
      exact (ereal_coe_ennreal_div_coe hg_fin.ne _).symm
  have htendC := htendE.congr' hev.symm
  exact tendsto_order.mpr
    ⟨fun a ha ↦ (htendC.eventually (Ioi_mem_nhds (EReal.coe_lt_coe_iff.mpr ha))).mono
        fun _ hs ↦ EReal.coe_lt_coe_iff.mp hs,
      fun b hb ↦ (htendC.eventually (Iio_mem_nhds (EReal.coe_lt_coe_iff.mpr hb))).mono
        fun _ hs ↦ EReal.coe_lt_coe_iff.mp hs⟩

end

end Papers.arxiv_2604_10922
