module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noé Corneille, Kristin Kirchner, and Pietro
   Pezzoli Frigerio, "Convergence in Hölder norms for Markovian approximations of stochastic
   Volterra equations", arXiv:2609.17472 (v1), https://arxiv.org/abs/2609.17472. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5; see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2609_17472.PointwiseDifference
public import Papers.arxiv_2609_17472.WeakDerivIncrement
import Mathlib.MeasureTheory.Function.EssSup
import TauCeti.Probability.Process.Filtration.Progressive

/-!
# `C^β([0, T]; L^p(Ω))` and `L^p(Ω; C^ν([0, T]))` Error Bounds for Volterra Processes

Formalization (under standard Lean axioms) of Subsection 3.3 of `arXiv:2609.17472v1` (Noé
Corneille, Kristin Kirchner, Pietro Pezzoli Frigerio):

* `\label{prop:Lp_error_of_increment}` — `lp_sub_increment_nonConv_le`: `L^p(Ω)` increment error
  estimate for non-convolution continuous SVE approximations in terms of kernel-difference slice
  and increment norms.
* `\label{cor:Lp_error_of_increment_conv}` — `lp_sub_increment_conv_le`: convolution specialization
  of `lp_sub_increment_nonConv_le`.
* `\label{thm:SVE_holder_Lp_bound}` and `\label{eq:kolm-chents_difference}` —
  `holderLpNorm_sub_conv_le`: uniform `C^{α_T ∧ β_T}([0, T]; L^p(Ω))` and Kolmogorov–Chentsov
  `L^p(Ω; C^ν([0, T]))` error bounds at rate `θ_T ξ`, combining `c0LpNorm_sub_conv_le`,
  `lp_sub_increment_conv_le`, `norm_lp_conv_diff_increment_one_le`, and
  `norm_lp_conv_diff_increment_two_le` (`\label{lma:kernel_increments_holder_and_rate}` from
  `WeakDerivIncrement`).

Once continuous SVE solutions `X, XHat` are given, `α T ∈ (0, 1]` from `HasNonConvKernelBounds` /
`HasUnifNonConvKernelApprox` suffices in `lp_sub_increment_nonConv_le`, `lp_sub_increment_conv_le`,
and the first part of `holderLpNorm_sub_conv_le` (strictly generalizing `1 / p < α T`), while
`0 < ν < min (α T) (β T) - 1 / p` automatically ensures `1 / p < min (α T) (β T)` in the second
part.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_17472

open MeasureTheory ProbabilityTheory Filter Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Matrix.Norms.Frobenius Topology

/-! ### Private `L^p`, Volterra, and kernel-norm helpers -/

private lemma eLpNorm_add_two_toReal_le {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] {P : Measure Ω} {p : ℝ} (hp : 1 ≤ p) {f₁ f₂ : Ω → E}
    (hf₁ : MemLp f₁ (ENNReal.ofReal p) P) (hf₂ : MemLp f₂ (ENNReal.ofReal p) P) :
    (eLpNorm (f₁ + f₂) (ENNReal.ofReal p) P).toReal ≤
      (eLpNorm f₁ (ENNReal.ofReal p) P).toReal + (eLpNorm f₂ (ENNReal.ofReal p) P).toReal := by
  have hle := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨hf₁.eLpNorm_ne_top, hf₂.eLpNorm_ne_top⟩)
    (eLpNorm_add_le (f := f₁) (g := f₂) (ENNReal.one_le_ofReal.mpr hp))
  rwa [ENNReal.toReal_add hf₁.eLpNorm_ne_top hf₂.eLpNorm_ne_top] at hle

private lemma eLpNorm_add_four_toReal_le {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] {P : Measure Ω} {p : ℝ} (hp : 1 ≤ p) {f₁ f₂ f₃ f₄ : Ω → E}
    (hf₁ : MemLp f₁ (ENNReal.ofReal p) P) (hf₂ : MemLp f₂ (ENNReal.ofReal p) P)
    (hf₃ : MemLp f₃ (ENNReal.ofReal p) P) (hf₄ : MemLp f₄ (ENNReal.ofReal p) P) :
    (eLpNorm (f₁ + f₂ + f₃ + f₄) (ENNReal.ofReal p) P).toReal ≤
      (eLpNorm f₁ (ENNReal.ofReal p) P).toReal + (eLpNorm f₂ (ENNReal.ofReal p) P).toReal +
        (eLpNorm f₃ (ENNReal.ofReal p) P).toReal + (eLpNorm f₄ (ENNReal.ofReal p) P).toReal := by
  have h1 := eLpNorm_add_two_toReal_le hp ((hf₁.add hf₂).add hf₃) hf₄
  have h2 := eLpNorm_add_two_toReal_le hp (hf₁.add hf₂) hf₃
  have h3 := eLpNorm_add_two_toReal_le hp hf₁ hf₂
  linarith

private lemma eLpNorm_sub_comp_le_mul {Ω E F : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedAddCommGroup F] {P : Measure Ω} {p : ℝ}
    {φ : E → F} {L : ℝ} (hL : 0 ≤ L) (hcont : Continuous φ)
    (hlip : ∀ x y, ‖φ x - φ y‖ ≤ L * ‖x - y‖) {f g : Ω → E}
    (hf : MemLp f (ENNReal.ofReal p) P) (hg : MemLp g (ENNReal.ofReal p) P) :
    (eLpNorm (fun ω ↦ φ (f ω) - φ (g ω)) (ENNReal.ofReal p) P).toReal ≤
      L * (eLpNorm (f - g) (ENNReal.ofReal p) P).toReal := by
  have hsm := (hcont.comp_aestronglyMeasurable hf.aestronglyMeasurable).sub
    (hcont.comp_aestronglyMeasurable hg.aestronglyMeasurable)
  have hle : eLpNorm (fun ω ↦ φ (f ω) - φ (g ω)) (ENNReal.ofReal p) P ≤
      ENNReal.ofReal L * eLpNorm (f - g) (ENNReal.ofReal p) P := by
    refine (eLpNorm_mono_ae_real hsm (.of_forall fun ω ↦ hlip (f ω) (g ω))).trans ?_
    change eLpNorm (L • fun ω ↦ ‖(f - g) ω‖) (ENNReal.ofReal p) P ≤ _
    exact (eLpNorm_const_smul_le' (c := L) (f := fun ω ↦ ‖(f - g) ω‖)).trans_eq (by
      rw [Real.eNorm_eq_ofReal hL, eLpNorm_norm (f - g) (hf.sub hg).aestronglyMeasurable])
  have hr := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hf.sub hg).eLpNorm_ne_top) hle
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hL] at hr

private lemma sve_coeffs_prog_essSup {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 mΩ} {m d : ℕ}
    {b : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {σ : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin d) ℝ} {L : ℝ}
    (hLip : HasLipschitzSVECoeffs b σ L) {p T : ℝ} (hp1 : 1 ≤ p)
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)} (hXp : IsStronglyProgressive ℱ X)
    (hc0 : eC0LpNorm P X p T < ⊤) :
    IsStronglyProgressive ℱ (fun u ω ↦ b (X u ω)) ∧
      IsStronglyProgressive ℱ (fun u ω ↦ σ (X u ω)) ∧
      essSup (fun u : ℝ≥0 ↦ eLpNorm (fun ω ↦ b (X u ω)) (ENNReal.ofReal p) P)
        (nnvolume.restrict (Set.Icc 0 T.toNNReal)) < ⊤ ∧
      essSup (fun u : ℝ≥0 ↦ eLpNorm (fun ω ↦ σ (X u ω)) (ENNReal.ofReal p) P)
        (nnvolume.restrict (Set.Icc 0 T.toNNReal)) < ⊤ := by
  have hX_ess : essSup (fun u : ℝ≥0 ↦ eLpNorm (X u) (ENNReal.ofReal p) P)
      (nnvolume.restrict (Set.Icc 0 T.toNNReal)) < ⊤ :=
    (essSup_le_of_ae_le _ ((ae_restrict_mem measurableSet_Icc).mono fun u hu ↦
      eLpNorm_le_eC0LpNorm hu.2)).trans_lt hc0
  exact ⟨fun S ↦ hLip.continuous_drift.comp_stronglyMeasurable (hXp S),
    fun S ↦ hLip.continuous_diffusion.comp_stronglyMeasurable (hXp S),
    (hLip.essSup_drift_le_sveCoeffBoundDrift hp1 hX_ess).trans_lt ENNReal.ofReal_lt_top,
    (hLip.essSup_diffusion_le_sveCoeffBoundDiffusion hp1 hX_ess).trans_lt ENNReal.ofReal_lt_top⟩

private lemma essSup_sub_lt_top {Ω E : Type*} {mΩ : MeasurableSpace Ω} [NormedAddCommGroup E]
    {P : Measure Ω} {p T : ℝ} (hp1 : 1 ≤ p) {f g : ℝ≥0 → Ω → E}
    (hf : essSup (fun u : ℝ≥0 ↦ eLpNorm (f u) (ENNReal.ofReal p) P)
      (nnvolume.restrict (Set.Icc 0 T.toNNReal)) < ⊤)
    (hg : essSup (fun u : ℝ≥0 ↦ eLpNorm (g u) (ENNReal.ofReal p) P)
      (nnvolume.restrict (Set.Icc 0 T.toNNReal)) < ⊤) :
    essSup (fun u : ℝ≥0 ↦ eLpNorm (fun ω ↦ f u ω - g u ω) (ENNReal.ofReal p) P)
      (nnvolume.restrict (Set.Icc 0 T.toNNReal)) < ⊤ := by
  refine (essSup_le_of_ae_le _ ?_).trans_lt (ENNReal.add_lt_top.mpr ⟨hf, hg⟩)
  filter_upwards [ENNReal.ae_le_essSup (fun u : ℝ≥0 ↦ eLpNorm (f u) (ENNReal.ofReal p) P),
    ENNReal.ae_le_essSup (fun u : ℝ≥0 ↦ eLpNorm (g u) (ENNReal.ofReal p) P)] with u hu1 hu2
  exact (eLpNorm_sub_le (ENNReal.one_le_ofReal.mpr hp1)).trans (add_le_add hu1 hu2)

private lemma norm_lp_bochnerVolterra_const_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 mΩ} {m : ℕ}
    {K : ℝ → ℝ → ℝ} {V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)} {a b T p B : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hbT : b ≤ T) (hp : 1 ≤ p) (hKm : Measurable (K b))
    (hK1 : MemLp (K b) 1 (volume.restrict (Set.Ioo a b))) (hVp : IsStronglyProgressive ℱ V)
    (hV_ess : essSup (fun u : ℝ≥0 ↦ eLpNorm (V u) (ENNReal.ofReal p) P)
      (nnvolume.restrict (Set.Icc 0 T.toNNReal)) < ⊤)
    (hV_bd : ∀ u ∈ Set.Ioo a b, (eLpNorm (V u.toNNReal) (ENNReal.ofReal p) P).toReal ≤ B) :
    (∀ᵐ ω ∂P, IntegrableOn (fun u : ℝ ↦ K b u • V u.toNNReal ω) (Set.Ioo a b) volume) ∧
      MemLp (fun ω ↦ ∫ u in Set.Ioo a b, K b u • V u.toNNReal ω) (ENNReal.ofReal p) P ∧
      (eLpNorm (fun ω ↦ ∫ u in Set.Ioo a b, K b u • V u.toNNReal ω)
        (ENNReal.ofReal p) P).toReal ≤
        B * (eLpNorm (K b) 1 (volume.restrict (Set.Ioo a b))).toReal := by
  obtain ⟨hInt, hMem, hbd⟩ := norm_lp_bochnerVolterra_le ha hab hbT hp hKm hK1 hVp hV_ess
  have hK_abs : IntegrableOn (fun u ↦ |K b u|) (Set.Ioo a b) volume :=
    (memLp_one_iff_integrable.mp hK1).norm
  have hK_eq : ∫ u in Set.Ioo a b, |K b u| =
      (eLpNorm (K b) 1 (volume.restrict (Set.Ioo a b))).toReal := by
    rw [eLpNorm_one_eq_lintegral_eNorm hK1.aestronglyMeasurable,
      integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ ↦ abs_nonneg _)
        hK_abs.aestronglyMeasurable]
    congr 2; ext u; rw [← Real.eNorm_eq_ofReal_abs]
  have hleft_int : IntegrableOn
      (fun u ↦ |K b u| * (eLpNorm (V u.toNNReal) (ENNReal.ofReal p) P).toReal)
      (Set.Ioo a b) volume :=
    (hK_abs.mul_const B).mono'
      (hK_abs.aestronglyMeasurable.mul
        (((measurable_eLpNorm_of_isStronglyProgressive (P := P) hVp (ENNReal.ofReal p)).comp
          measurable_real_toNNReal).ennreal_toReal.aestronglyMeasurable.restrict))
      ((ae_restrict_mem measurableSet_Ioo).mono fun u hu ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) ENNReal.toReal_nonneg)]
        exact mul_le_mul_of_nonneg_left (hV_bd u hu) (abs_nonneg _))
  have hm := integral_mono_ae hleft_int (hK_abs.mul_const B)
    ((ae_restrict_mem measurableSet_Ioo).mono fun u hu ↦
      mul_le_mul_of_nonneg_left (hV_bd u hu) (abs_nonneg _))
  rw [integral_mul_const, hK_eq, mul_comm _ B] at hm
  exact ⟨hInt, hMem, hbd.trans hm⟩

private lemma norm_lp_volterraStochIntegralOn_const_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {m d : ℕ} {W : Fin d → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P) (hWc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    {K : ℝ → ℝ → ℝ} {Z : ℝ≥0 → Ω → Matrix (Fin m) (Fin d) ℝ} {a b T p B : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hbT : b ≤ T) (hp : 2 ≤ p) (hKm : Measurable (K b))
    (hK2 : MemLp (K b) 2 (volume.restrict (Set.Ioo a b))) (hZp : IsStronglyProgressive ℱ Z)
    (hZ_ess : essSup (fun u : ℝ≥0 ↦ eLpNorm (Z u) (ENNReal.ofReal p) P)
      (nnvolume.restrict (Set.Icc 0 T.toNNReal)) < ⊤) (hB : 0 ≤ B)
    (hZ_bd : ∀ u ∈ Set.Ioo a b, (eLpNorm (Z u.toNNReal) (ENNReal.ofReal p) P).toReal ≤ B) :
    VolterraStochIntegrable ℱ P K Z a b ∧
      MemLp (volterraStochIntegralOn hW K Z a b) (ENNReal.ofReal p) P ∧
      (eLpNorm (volterraStochIntegralOn hW K Z a b) (ENNReal.ofReal p) P).toReal ≤
        Real.sqrt (sveBdgConst p) * B *
          (eLpNorm (K b) 2 (volume.restrict (Set.Ioo a b))).toReal := by
  have := hW.isProbabilityMeasure
  obtain ⟨hInt, hMem, hbd⟩ :=
    norm_lp_volterraStochIntegralOn_slice_le hW hWc ha hab hbT hp hKm hK2 hZp hZ_ess
  have hK_sq : IntegrableOn (fun u ↦ |K b u| ^ 2) (Set.Ioo a b) volume := by
    simp_rw [sq_abs]; exact hK2.integrable_sq
  have hK_eq : ∫ u in Set.Ioo a b, |K b u| ^ 2 =
      (eLpNorm (K b) 2 (volume.restrict (Set.Ioo a b))).toReal ^ 2 := by
    have hle := eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      hK2.aestronglyMeasurable
    rw [ENNReal.toReal_ofNat] at hle
    rw [hle, ← ENNReal.toReal_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
      show (1 : ℝ) / 2 * ((2 : ℕ) : ℝ) = 1 by norm_num, ENNReal.rpow_one,
      ← ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ sq_nonneg _),
      ofReal_integral_eq_lintegral_ofReal hK_sq (.of_forall fun _ ↦ sq_nonneg _)]
    congr 2; ext u
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) zero_le_two,
      Real.rpow_two]
  have hleft_int : IntegrableOn (fun u ↦ |K b u| ^ 2 *
      (eLpNorm (Z u.toNNReal) (ENNReal.ofReal p) P).toReal ^ 2) (Set.Ioo a b) volume :=
    (hK_sq.mul_const (B ^ 2)).mono'
      (hK_sq.aestronglyMeasurable.mul
        ((((measurable_eLpNorm_matrix_of_isStronglyProgressive (P := P) hZp
          (ENNReal.ofReal p)).comp measurable_real_toNNReal).ennreal_toReal.pow_const
            2).aestronglyMeasurable.restrict))
      ((ae_restrict_mem measurableSet_Ioo).mono fun u hu ↦ by
        rw [Real.norm_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ENNReal.toReal_nonneg (hZ_bd u hu) 2)
          (sq_nonneg _))
  have hm := integral_mono_ae hleft_int (hK_sq.mul_const (B ^ 2))
    ((ae_restrict_mem measurableSet_Ioo).mono fun u hu ↦
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ENNReal.toReal_nonneg (hZ_bd u hu) 2)
        (sq_nonneg _))
  rw [integral_mul_const, hK_eq, mul_comm _ (B ^ 2)] at hm
  have hsq := (Real.sqrt_le_sqrt hm).trans_eq (by
    rw [Real.sqrt_mul (sq_nonneg B), Real.sqrt_sq hB, Real.sqrt_sq ENNReal.toReal_nonneg])
  exact ⟨hInt, hMem, hbd.trans ((mul_le_mul_of_nonneg_left hsq (Real.sqrt_nonneg _)).trans_eq
    (by ring))⟩

private lemma isContinuousSVE_increment_ae_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {m d : ℕ} {W : Fin d → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P) (hWc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    {p : ℝ} (hp : 2 ≤ p) {X₀ : Ω → EuclideanSpace ℝ (Fin m)}
    {b : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {σ : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin d) ℝ} {L : ℝ}
    (hLip : HasLipschitzSVECoeffs b σ L) {K₁ K₂ : ℝ → ℝ → ℝ} {η α : ℝ → ℝ}
    (hK : HasNonConvKernelBounds K₁ K₂ η α) {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)}
    (hX : IsContinuousSVE hW X₀ b σ K₁ K₂ X) {T s t : ℝ} (hT : 0 < T) (hc0 : eC0LpNorm P X p T < ⊤)
    (hs : 0 ≤ s) (hst : s ≤ t) (htT : t ≤ T) :
    (∀ᵐ ω ∂P, IntegrableOn (fun u : ℝ ↦ K₁ t u • b (X u.toNNReal ω)) (Set.Ioo s t) volume) ∧
      (∀ᵐ ω ∂P, IntegrableOn (fun u : ℝ ↦ (K₁ t u - K₁ s u) • b (X u.toNNReal ω))
        (Set.Ioo 0 s) volume) ∧
      VolterraStochIntegrable ℱ P K₂ (fun u ω ↦ σ (X u ω)) s t ∧
      VolterraStochIntegrable ℱ P (fun _ u ↦ K₂ t u - K₂ s u) (fun u ω ↦ σ (X u ω)) 0 s ∧
      X t.toNNReal - X s.toNNReal =ᵐ[P]
        (fun ω ↦ ∫ u in Set.Ioo s t, K₁ t u • b (X u.toNNReal ω)) +
        (fun ω ↦ ∫ u in Set.Ioo 0 s, (K₁ t u - K₁ s u) • b (X u.toNNReal ω)) +
        volterraStochIntegralOn hW K₂ (fun u ω' ↦ σ (X u ω')) s t +
        volterraStochIntegralOn hW (fun _ u ↦ K₂ t u - K₂ s u) (fun u ω' ↦ σ (X u ω')) 0 s := by
  have := hW.isProbabilityMeasure; have hp1 : 1 ≤ p := by linarith
  have hsT : s ≤ T := hst.trans htT; have ht0 : 0 ≤ t := hs.trans hst
  obtain ⟨hb_prog, hσ_prog, hb_ess, hσ_ess⟩ :=
    sve_coeffs_prog_essSup hLip hp1 hX.isStronglyPredictable.isStronglyProgressive hc0
  rcases hK.1.2.2 T hT with ⟨_, _, hdiag⟩; have hinc := hK.2 T hT
  rcases hdiag 0 t le_rfl ht0 htT with ⟨⟨hK1_0t_m, _⟩, ⟨hK2_0t_m, _⟩⟩
  rcases hdiag 0 s le_rfl hs hsT with ⟨⟨hK1_0s_m, _⟩, ⟨hK2_0s_m, _⟩⟩
  rcases hdiag s t hs hst htT with ⟨⟨hK1_st_m, _⟩, ⟨hK2_st_m, _⟩⟩
  rcases hinc s t hs hst htT with ⟨⟨hK1_inc_m, _⟩, ⟨hK2_inc_m, _⟩⟩
  have hb_int_0t := (norm_lp_bochnerVolterra_le le_rfl ht0 htT hp1 hK.1.1.1.of_uncurry_left
    hK1_0t_m hb_prog hb_ess).1
  have hb_int_0s := (norm_lp_bochnerVolterra_le le_rfl hs hsT hp1 hK.1.1.1.of_uncurry_left
    hK1_0s_m hb_prog hb_ess).1
  have hb_int_st := (norm_lp_bochnerVolterra_le hs hst htT hp1 hK.1.1.1.of_uncurry_left
    hK1_st_m hb_prog hb_ess).1
  have hb_int_inc := (norm_lp_bochnerVolterra_le (K := fun _ u ↦ K₁ t u - K₁ s u)
    le_rfl hs hsT hp1 (hK.1.1.1.of_uncurry_left.sub hK.1.1.1.of_uncurry_left)
    hK1_inc_m hb_prog hb_ess).1
  have hσ_int_0t := (norm_lp_volterraStochIntegralOn_slice_le hW hWc le_rfl ht0 htT hp
    hK.1.2.1.1.of_uncurry_left hK2_0t_m hσ_prog hσ_ess).1
  have hσ_int_0s := (norm_lp_volterraStochIntegralOn_slice_le hW hWc le_rfl hs hsT hp
    hK.1.2.1.1.of_uncurry_left hK2_0s_m hσ_prog hσ_ess).1
  have hσ_int_st := (norm_lp_volterraStochIntegralOn_slice_le hW hWc hs hst htT hp
    hK.1.2.1.1.of_uncurry_left hK2_st_m hσ_prog hσ_ess).1
  have hσ_int_inc := (norm_lp_volterraStochIntegralOn_slice_le hW hWc le_rfl hs hsT hp
    (K := fun _ u ↦ K₂ t u - K₂ s u)
    (hK.1.2.1.1.of_uncurry_left.sub hK.1.2.1.1.of_uncurry_left) hK2_inc_m hσ_prog hσ_ess).1
  let snn := s.toNNReal; let tnn := t.toNNReal
  have hs_coe : (snn : ℝ) = s := Real.coe_toNNReal s hs
  have ht_coe : (tnn : ℝ) = t := Real.coe_toNNReal t ht0
  have hloc_t := localVolterraStochIntegral_ae_eq_volterraStochIntegral hW hWc
    (t := tnn) (by rw [ht_coe]; exact hσ_int_0t)
  have hloc_s := localVolterraStochIntegral_ae_eq_volterraStochIntegral hW hWc
    (t := snn) (by rw [hs_coe]; exact hσ_int_0s)
  have hstoch_sub := volterraStochIntegral_sub_ae_eq hW hWc (Real.toNNReal_le_toNNReal hst)
    (by rw [hs_coe]; exact hσ_int_0s) (by rw [ht_coe]; exact hσ_int_0t)
  refine ⟨hb_int_st, hb_int_inc, hσ_int_st, hσ_int_inc, ?_⟩
  have hX_eq := (isContinuousSVE_iff.mp hX).2.2.2.2.2.2.2
  filter_upwards [hX_eq tnn, hX_eq snn, hloc_t, hloc_s, hstoch_sub, hb_int_0t, hb_int_0s] with
    ω hXt hXs hlt hls hss hbt hbs
  have hdrift_split : sveDriftIntegral K₁ b X tnn ω - sveDriftIntegral K₁ b X snn ω =
      (∫ u in Set.Ioo s t, K₁ t u • b (X u.toNNReal ω)) +
      ∫ u in Set.Ioo 0 s, (K₁ t u - K₁ s u) • b (X u.toNNReal ω) := by
    rw [sveDriftIntegral_apply, sveDriftIntegral_apply, hs_coe, ht_coe]
    have h0t_eq : (∫ u in Set.Ioo 0 t, K₁ t u • b (X u.toNNReal ω)) =
        (∫ u in Set.Ioo 0 s, K₁ t u • b (X u.toNNReal ω)) +
        ∫ u in Set.Ioo s t, K₁ t u • b (X u.toNNReal ω) := by
      rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
        ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht0,
        ← intervalIntegral.integral_of_le hs, ← intervalIntegral.integral_of_le hst]
      exact (intervalIntegral.integral_add_adjacent_intervals
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le hs).2
          (hbt.mono_set (Set.Ioo_subset_Ioo_right hst)))
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le hst).2
          (hbt.mono_set (Set.Ioo_subset_Ioo_left hs)))).symm
    rw [h0t_eq, add_comm (∫ u in Set.Ioo 0 s, K₁ t u • b (X u.toNNReal ω)), add_sub_assoc]
    congr 1; rw [← integral_sub (hbt.mono_set (Set.Ioo_subset_Ioo_right hst)) hbs]
    exact integral_congr_ae (.of_forall fun u ↦ (sub_smul _ _ _).symm)
  have hstoch_eq : volterraStochIntegral hW K₂ (fun u ω' ↦ σ (X u ω')) tnn ω -
      volterraStochIntegral hW K₂ (fun u ω' ↦ σ (X u ω')) snn ω =
      volterraStochIntegralOn hW K₂ (fun u ω' ↦ σ (X u ω')) s t ω +
      volterraStochIntegralOn hW (fun _ u ↦ K₂ t u - K₂ s u) (fun u ω' ↦ σ (X u ω')) 0 s ω := by
    simpa only [Pi.sub_apply, Pi.add_apply, Real.coe_toNNReal s hs, Real.coe_toNNReal t ht0]
      using hss
  change X tnn ω - X snn ω = _
  rw [hXt, hXs, hlt, hls]
  have hcancel : (X₀ ω + sveDriftIntegral K₁ b X tnn ω +
      volterraStochIntegral hW K₂ (fun u ω' ↦ σ (X u ω')) tnn ω) -
      (X₀ ω + sveDriftIntegral K₁ b X snn ω +
      volterraStochIntegral hW K₂ (fun u ω' ↦ σ (X u ω')) snn ω) =
      (sveDriftIntegral K₁ b X tnn ω - sveDriftIntegral K₁ b X snn ω) +
      (volterraStochIntegral hW K₂ (fun u ω' ↦ σ (X u ω')) tnn ω -
      volterraStochIntegral hW K₂ (fun u ω' ↦ σ (X u ω')) snn ω) := by abel
  rw [hcancel, hdrift_split, hstoch_eq]; dsimp only [Pi.add_apply]; abel

private lemma bddAbove_image_eLpNorm_kernel_sub {K KHat : ℝ → ℝ → ℝ} {q : ℝ≥0∞} (hq1 : 1 ≤ q)
    {η α T t : ℝ} (hη0 : 0 < η) (ht : t ≤ T) (hα0 : 0 ≤ α)
    (hbd : ∀ v ∈ Set.Icc 0 T, MemLp (K v) q (volume.restrict (Set.Ioo 0 v)) ∧
      (eLpNorm (K v) q (volume.restrict (Set.Ioo 0 v))).toReal ≤ η * v ^ α ∧
      MemLp (KHat v) q (volume.restrict (Set.Ioo 0 v)) ∧
      (eLpNorm (KHat v) q (volume.restrict (Set.Ioo 0 v))).toReal ≤ η * v ^ α) :
    BddAbove ((fun v ↦ (eLpNorm (fun u ↦ K v u - KHat v u) q
      (volume.restrict (Set.Ioo 0 v))).toReal) '' Set.Icc 0 t) := by
  refine ⟨2 * η * T ^ α, ?_⟩; rintro _ ⟨v, hv, rfl⟩
  rcases hbd v ⟨hv.1, hv.2.trans ht⟩ with ⟨h1a, h1b, h2a, h2b⟩
  have htri := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨h1a.eLpNorm_ne_top, h2a.eLpNorm_ne_top⟩)
    (eLpNorm_sub_le (f := K v) (g := KHat v) hq1)
  dsimp only; rw [ENNReal.toReal_add h1a.eLpNorm_ne_top h2a.eLpNorm_ne_top] at htri
  have hpow := Real.rpow_le_rpow hv.1 (hv.2.trans ht) hα0; have hη := hη0.le
  calc (eLpNorm (fun u ↦ K v u - KHat v u) q (volume.restrict (Set.Ioo 0 v))).toReal
      ≤ η * v ^ α + η * v ^ α := htri.trans (add_le_add h1b h2b)
    _ ≤ η * T ^ α + η * T ^ α := by gcongr
    _ = 2 * η * T ^ α := by ring

private lemma sSup_add_sSup_le_two_mul_sSup_sum {f₁ f₂ : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (h₁ : BddAbove (f₁ '' Set.Icc 0 t)) (h₂ : BddAbove (f₂ '' Set.Icc 0 t))
    (hf₁_nn : ∀ v, 0 ≤ f₁ v) (hf₂_nn : ∀ v, 0 ≤ f₂ v) :
    BddAbove ((fun v ↦ f₁ v + f₂ v) '' Set.Icc 0 t) ∧
      sSup (f₁ '' Set.Icc 0 t) + sSup (f₂ '' Set.Icc 0 t) ≤
        2 * sSup ((fun v ↦ f₁ v + f₂ v) '' Set.Icc 0 t) := by
  obtain ⟨B₁, hB₁⟩ := h₁; obtain ⟨B₂, hB₂⟩ := h₂
  have hbdd : BddAbove ((fun v ↦ f₁ v + f₂ v) '' Set.Icc 0 t) :=
    ⟨B₁ + B₂, by rintro _ ⟨v, hv, rfl⟩; exact add_le_add (hB₁ ⟨v, hv, rfl⟩) (hB₂ ⟨v, hv, rfl⟩)⟩
  have hne : (Set.Icc 0 t).Nonempty := ⟨0, le_rfl, ht⟩
  have hs1 : sSup (f₁ '' Set.Icc 0 t) ≤ sSup ((fun v ↦ f₁ v + f₂ v) '' Set.Icc 0 t) :=
    csSup_le (hne.image f₁) (by
      rintro _ ⟨v, hv, rfl⟩
      exact (le_add_of_nonneg_right (hf₂_nn v)).trans (le_csSup hbdd ⟨v, hv, rfl⟩))
  have hs2 : sSup (f₂ '' Set.Icc 0 t) ≤ sSup ((fun v ↦ f₁ v + f₂ v) '' Set.Icc 0 t) :=
    csSup_le (hne.image f₂) (by
      rintro _ ⟨v, hv, rfl⟩
      exact (le_add_of_nonneg_left (hf₁_nn v)).trans (le_csSup hbdd ⟨v, hv, rfl⟩))
  exact ⟨hbdd, by linarith⟩

/-! ### Proposition 3.11: `L^p(Ω)` increment bound for non-convolution SVE differences -/

/-- **Proposition 3.11** (Section 3.3): `L^p(Ω)` increment error bound
between continuous SVE solutions `X` and `XHat ξ` on `△[0, T]` under non-convolution kernel
regularity and uniform approximation bounds (`2 ≤ p`, `α T ∈ (0, 1]`), with constant `C > 0`
independent of `ξ ∈ Ξ` and `0 ≤ s ≤ t ≤ T`. -/
theorem lp_sub_increment_nonConv_le {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {m d : ℕ} {W : Fin d → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P) (hWc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    {p : ℝ} (hp : 2 ≤ p) {X₀ : Ω → EuclideanSpace ℝ (Fin m)}
    (hX₀_lp : MemLp X₀ (ENNReal.ofReal p) P)
    {b : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {σ : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin d) ℝ} {L : ℝ}
    (hLip : HasLipschitzSVECoeffs b σ L) {K₁ K₂ : ℝ → ℝ → ℝ} {η α : ℝ → ℝ}
    (hK : HasNonConvKernelBounds K₁ K₂ η α)
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)} (hX : IsContinuousSVE hW X₀ b σ K₁ K₂ X)
    {Ξ : Type*} {KHat₁ KHat₂ : Ξ → ℝ → ℝ → ℝ}
    (hKHat : HasUnifNonConvKernelApprox KHat₁ KHat₂ η α)
    {XHat : Ξ → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)}
    (hXHat : ∀ ξ : Ξ, IsContinuousSVE hW X₀ b σ (KHat₁ ξ) (KHat₂ ξ) (XHat ξ)) :
    ∀ T : ℝ, 0 < T → ∃ C : ℝ, 0 < C ∧ ∀ ξ : Ξ, ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ T →
      (eLpNorm ((X t.toNNReal - XHat ξ t.toNNReal) -
        (X s.toNNReal - XHat ξ s.toNNReal)) (ENNReal.ofReal p) P).toReal ≤
        C * (sSup ((fun v ↦ (eLpNorm (fun u ↦ K₁ v u - KHat₁ ξ v u) 1
            (volume.restrict (Set.Ioo 0 v))).toReal +
          (eLpNorm (fun u ↦ K₂ v u - KHat₂ ξ v u) 2
            (volume.restrict (Set.Ioo 0 v))).toReal) '' Set.Icc 0 t) * (t - s) ^ α T +
          (eLpNorm (fun u ↦ K₁ t u - KHat₁ ξ t u) 1 (volume.restrict (Set.Ioo s t))).toReal +
          (eLpNorm (fun u ↦ (K₁ t u - KHat₁ ξ t u) - (K₁ s u - KHat₁ ξ s u)) 1
            (volume.restrict (Set.Ioo 0 s))).toReal +
          (eLpNorm (fun u ↦ K₂ t u - KHat₂ ξ t u) 2 (volume.restrict (Set.Ioo s t))).toReal +
          (eLpNorm (fun u ↦ (K₂ t u - KHat₂ ξ t u) - (K₂ s u - KHat₂ ξ s u)) 2
            (volume.restrict (Set.Ioo 0 s))).toReal) := by
  have := hW.isProbabilityMeasure; have hp1 : 1 ≤ p := by linarith
  obtain ⟨KBar₁, KBar₂, hWith⟩ := hKHat; have hBounds := hWith.hasNonConvKernelBounds
  intro T hT
  obtain ⟨M, _, hM_unif⟩ := c0LpNorm_xi_unif_bound hW hWc hp hX₀_lp hLip
    ⟨KBar₁, KBar₂, hWith⟩ hXHat T hT
  obtain ⟨C_c0, hC_c0, hpt_err⟩ := c0LpNorm_sub_nonConv_le hW hWc hp hX₀_lp hLip hK hX
    ⟨KBar₁, KBar₂, hWith⟩ hXHat T hT
  have hc0_X := hX.eC0LpNorm_lt_top hW hWc hp hX₀_lp hLip hK.1 hT
  let bHat := sveApproxCoeffBoundDrift P b L XHat p T
  let σHat := sveApproxCoeffBoundDiffusion P σ L XHat p T
  have hbHat_nn : 0 ≤ bHat := sveApproxCoeffBoundDrift_nonneg hLip.pos.le XHat p T
  have hσHat_nn : 0 ≤ σHat := sveApproxCoeffBoundDiffusion_nonneg hLip.pos.le XHat p T
  have hbdd_XHat : BddAbove (Set.range fun ξ : Ξ ↦ c0LpNorm P (XHat ξ) p T) :=
    ⟨M, by rintro _ ⟨ξ, rfl⟩; exact (hM_unif ξ).2⟩
  obtain ⟨hb_unif, hσ_unif⟩ :=
    hLip.c0LpNorm_approx_drift_and_diffusion_le hp1 (fun ξ ↦ (hM_unif ξ).1) hbdd_XHat
  have hX_sp := hX.isStronglyPredictable.isStronglyProgressive
  obtain ⟨hbX_prog, hσX_prog, hbX_ess, hσX_ess⟩ :=
    sve_coeffs_prog_essSup hLip hp1 hX_sp hc0_X
  rcases hK.1.2.2 T hT with ⟨hη, hαT, hK_slice⟩; have hK_inc := hK.2 T hT
  let C := max 1 (max (4 * (1 + Real.sqrt (sveBdgConst p)) * L * C_c0 * η T)
    (max bHat (Real.sqrt (sveBdgConst p) * σHat)))
  refine ⟨C, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun ξ s t hs hst htT ↦ ?_⟩
  have hsT : s ≤ T := hst.trans htT; have ht0 : 0 ≤ t := hs.trans hst
  have hc0_ξ := (hM_unif ξ).1; have hKξ := hBounds ξ
  have hXH_sp := (hXHat ξ).isStronglyPredictable.isStronglyProgressive
  obtain ⟨hbXH_prog, hσXH_prog, hbXH_ess, hσXH_ess⟩ :=
    sve_coeffs_prog_essSup hLip hp1 hXH_sp hc0_ξ
  have hmem_X (u : ℝ) (hu : u ∈ Set.Icc 0 T) : MemLp (X u.toNNReal) (ENNReal.ofReal p) P :=
    memLp_iff.mpr ((eLpNorm_le_eC0LpNorm (Real.toNNReal_le_toNNReal hu.2)).trans_lt hc0_X)
  have hmem_XH (u : ℝ) (hu : u ∈ Set.Icc 0 T) : MemLp (XHat ξ u.toNNReal) (ENNReal.ofReal p) P :=
    memLp_iff.mpr ((eLpNorm_le_eC0LpNorm (Real.toNNReal_le_toNNReal hu.2)).trans_lt hc0_ξ)
  let f₁ : ℝ → ℝ :=
    fun v ↦ (eLpNorm (fun u ↦ K₁ v u - KHat₁ ξ v u) 1 (volume.restrict (Set.Ioo 0 v))).toReal
  let f₂ : ℝ → ℝ :=
    fun v ↦ (eLpNorm (fun u ↦ K₂ v u - KHat₂ ξ v u) 2 (volume.restrict (Set.Ioo 0 v))).toReal
  have hS₁_bdd : BddAbove (f₁ '' Set.Icc 0 t) :=
    bddAbove_image_eLpNorm_kernel_sub le_rfl hη htT hαT.1.le fun v hv ↦ by
      rcases hK_slice 0 v le_rfl hv.1 hv.2 with ⟨⟨h1a, h1b⟩, _⟩
      rcases (hKξ.1.2.2 T hT).2.2 0 v le_rfl hv.1 hv.2 with ⟨⟨h2a, h2b⟩, _⟩
      rw [sub_zero] at h1b h2b; exact ⟨h1a, h1b, h2a, h2b⟩
  have hS₂_bdd : BddAbove (f₂ '' Set.Icc 0 t) :=
    bddAbove_image_eLpNorm_kernel_sub one_le_two hη htT hαT.1.le fun v hv ↦ by
      rcases hK_slice 0 v le_rfl hv.1 hv.2 with ⟨_, ⟨h1a, h1b⟩⟩
      rcases (hKξ.1.2.2 T hT).2.2 0 v le_rfl hv.1 hv.2 with ⟨_, ⟨h2a, h2b⟩⟩
      rw [sub_zero] at h1b h2b; exact ⟨h1a, h1b, h2a, h2b⟩
  obtain ⟨hSsum_bdd, hS_le⟩ := sSup_add_sSup_le_two_mul_sSup_sum ht0 hS₁_bdd hS₂_bdd
    (fun _ ↦ ENNReal.toReal_nonneg) (fun _ ↦ ENNReal.toReal_nonneg)
  let D_t : ℝ := sSup ((fun v ↦ f₁ v + f₂ v) '' Set.Icc 0 t)
  have hDt_nn : 0 ≤ D_t := le_trans (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
    (le_csSup hSsum_bdd ⟨0, ⟨le_rfl, ht0⟩, rfl⟩)
  have hdiff_bd {a' b' : ℝ} (ha' : 0 ≤ a') (hb' : b' ≤ t) {u : ℝ} (hu : u ∈ Set.Ioo a' b') :
      (eLpNorm (X u.toNNReal - XHat ξ u.toNNReal) (ENNReal.ofReal p) P).toReal ≤
        2 * C_c0 * D_t := by
    have hu_t : u ∈ Set.Icc 0 t := ⟨ha'.trans hu.1.le, hu.2.le.trans hb'⟩
    have hu_T : u ∈ Set.Icc 0 T := ⟨hu_t.1, hu_t.2.trans htT⟩
    have hs1 : sSup (f₁ '' Set.Icc 0 u) ≤ sSup (f₁ '' Set.Icc 0 t) :=
      csSup_le_csSup hS₁_bdd ⟨f₁ 0, 0, ⟨le_rfl, hu_t.1⟩, rfl⟩
        (Set.image_mono (Set.Icc_subset_Icc_right hu_t.2))
    have hs2 : sSup (f₂ '' Set.Icc 0 u) ≤ sSup (f₂ '' Set.Icc 0 t) :=
      csSup_le_csSup hS₂_bdd ⟨f₂ 0, 0, ⟨le_rfl, hu_t.1⟩, rfl⟩
        (Set.image_mono (Set.Icc_subset_Icc_right hu_t.2))
    exact (hpt_err ξ u hu_T).trans (mul_le_mul_of_nonneg_left
      ((add_le_add hs1 hs2).trans hS_le) hC_c0.le |>.trans_eq (by ring))
  have hb_diff_bd {a' b' : ℝ} (ha' : 0 ≤ a') (hb' : b' ≤ t) {u : ℝ} (hu : u ∈ Set.Ioo a' b') :
      (eLpNorm (fun ω ↦ b (X u.toNNReal ω) - b (XHat ξ u.toNNReal ω))
        (ENNReal.ofReal p) P).toReal ≤ L * (2 * C_c0 * D_t) := by
    have huT : u ∈ Set.Icc 0 T := ⟨ha'.trans hu.1.le, (hu.2.le.trans hb').trans htT⟩
    exact (eLpNorm_sub_comp_le_mul hLip.pos.le hLip.continuous_drift
      (hasLipschitzSVECoeffs_iff.mp hLip).2.1 (hmem_X u huT) (hmem_XH u huT)).trans
      (mul_le_mul_of_nonneg_left (hdiff_bd ha' hb' hu) hLip.pos.le)
  have hσ_diff_bd {a' b' : ℝ} (ha' : 0 ≤ a') (hb' : b' ≤ t) {u : ℝ} (hu : u ∈ Set.Ioo a' b') :
      (eLpNorm (fun ω ↦ σ (X u.toNNReal ω) - σ (XHat ξ u.toNNReal ω))
        (ENNReal.ofReal p) P).toReal ≤ L * (2 * C_c0 * D_t) := by
    have huT : u ∈ Set.Icc 0 T := ⟨ha'.trans hu.1.le, (hu.2.le.trans hb').trans htT⟩
    exact (eLpNorm_sub_comp_le_mul hLip.pos.le hLip.continuous_diffusion
      (hasLipschitzSVECoeffs_iff.mp hLip).2.2 (hmem_X u huT) (hmem_XH u huT)).trans
      (mul_le_mul_of_nonneg_left (hdiff_bd ha' hb' hu) hLip.pos.le)
  have hb_u_bd {u : ℝ} (hu : u ∈ Set.Ioo 0 T) :
      (eLpNorm (fun ω ↦ b (XHat ξ u.toNNReal ω)) (ENNReal.ofReal p) P).toReal ≤ bHat :=
    (toReal_eLpNorm_le_c0LpNorm (hb_unif ξ).1 (Real.toNNReal_le_toNNReal hu.2.le)).trans
      (hb_unif ξ).2
  have hσ_u_bd {u : ℝ} (hu : u ∈ Set.Ioo 0 T) :
      (eLpNorm (fun ω ↦ σ (XHat ξ u.toNNReal ω)) (ENNReal.ofReal p) P).toReal ≤ σHat :=
    (toReal_eLpNorm_le_c0LpNorm (hσ_unif ξ).1 (Real.toNNReal_le_toNNReal hu.2.le)).trans
      (hσ_unif ξ).2
  obtain ⟨hDX_st, hDX_0s, hSX_st, hSX_0s, hX_split⟩ :=
    isContinuousSVE_increment_ae_eq hW hWc hp hLip hK hX hT hc0_X hs hst htT
  obtain ⟨hDXH_st, hDXH_0s, hSXH_st, hSXH_0s, hXH_split⟩ :=
    isContinuousSVE_increment_ae_eq hW hWc hp hLip hKξ (hXHat ξ) hT hc0_ξ hs hst htT
  rcases hK_slice s t hs hst htT with ⟨⟨hK1_st_m, hK1_st_b⟩, ⟨hK2_st_m, hK2_st_b⟩⟩
  rcases hK_inc s t hs hst htT with ⟨⟨hK1_inc_m, hK1_inc_b⟩, ⟨hK2_inc_m, hK2_inc_b⟩⟩
  rcases (hKξ.1.2.2 T hT).2.2 s t hs hst htT with ⟨⟨hKH1_st_m, _⟩, ⟨hKH2_st_m, _⟩⟩
  rcases (hKξ.2 T hT) s t hs hst htT with ⟨⟨hKH1_inc_m, _⟩, ⟨hKH2_inc_m, _⟩⟩
  have hK1_inc_diff_m : MemLp (fun u ↦ (K₁ t u - KHat₁ ξ t u) - (K₁ s u - KHat₁ ξ s u)) 1
      (volume.restrict (Set.Ioo 0 s)) := by
    rw [show (fun u ↦ (K₁ t u - KHat₁ ξ t u) - (K₁ s u - KHat₁ ξ s u)) =
        (fun u ↦ K₁ t u - K₁ s u) - (fun u ↦ KHat₁ ξ t u - KHat₁ ξ s u) by ext u; dsimp; ring]
    exact hK1_inc_m.sub hKH1_inc_m
  have hK2_inc_diff_m : MemLp (fun u ↦ (K₂ t u - KHat₂ ξ t u) - (K₂ s u - KHat₂ ξ s u)) 2
      (volume.restrict (Set.Ioo 0 s)) := by
    rw [show (fun u ↦ (K₂ t u - KHat₂ ξ t u) - (K₂ s u - KHat₂ ξ s u)) =
        (fun u ↦ K₂ t u - K₂ s u) - (fun u ↦ KHat₂ ξ t u - KHat₂ ξ s u) by ext u; dsimp; ring]
    exact hK2_inc_m.sub hKH2_inc_m
  obtain ⟨hB1a_int, hB1a_mem, hB1a_bd⟩ := norm_lp_bochnerVolterra_const_le
    (K := fun r u ↦ K₁ r u - KHat₁ ξ r u) hs hst htT hp1
    (hK.1.1.1.of_uncurry_left.sub hKξ.1.1.1.of_uncurry_left) (hK1_st_m.sub hKH1_st_m)
    hbXH_prog hbXH_ess fun _ hu ↦ hb_u_bd ⟨hs.trans_lt hu.1, hu.2.trans_le htT⟩
  obtain ⟨hB1b_int, hB1b_mem, hB1b_bd⟩ := norm_lp_bochnerVolterra_const_le
    (K := K₁) (V := fun u ω ↦ b (X u ω) - b (XHat ξ u ω)) hs hst htT hp1
    hK.1.1.1.of_uncurry_left hK1_st_m (hbX_prog.sub hbXH_prog)
    (essSup_sub_lt_top hp1 hbX_ess hbXH_ess) fun _ hu ↦ hb_diff_bd hs le_rfl hu
  obtain ⟨hB3a_int, hB3a_mem, hB3a_bd⟩ := norm_lp_bochnerVolterra_const_le
    (K := fun _ u ↦ (K₁ t u - KHat₁ ξ t u) - (K₁ s u - KHat₁ ξ s u)) le_rfl hs hsT hp1
    ((hK.1.1.1.of_uncurry_left.sub hKξ.1.1.1.of_uncurry_left).sub
      (hK.1.1.1.of_uncurry_left.sub hKξ.1.1.1.of_uncurry_left))
    hK1_inc_diff_m hbXH_prog hbXH_ess fun _ hu ↦ hb_u_bd ⟨hu.1, hu.2.trans_le hsT⟩
  obtain ⟨hB3b_int, hB3b_mem, hB3b_bd⟩ := norm_lp_bochnerVolterra_const_le
    (K := fun _ u ↦ K₁ t u - K₁ s u) (V := fun u ω ↦ b (X u ω) - b (XHat ξ u ω))
    le_rfl hs hsT hp1 (hK.1.1.1.of_uncurry_left.sub hK.1.1.1.of_uncurry_left) hK1_inc_m
    (hbX_prog.sub hbXH_prog) (essSup_sub_lt_top hp1 hbX_ess hbXH_ess) fun _ hu ↦
      hb_diff_bd le_rfl hst hu
  have hL0 : 0 < L := hLip.pos
  have hB_diff_nn : 0 ≤ L * (2 * C_c0 * D_t) := by positivity
  obtain ⟨_, hS2a_mem, hS2a_bd⟩ := norm_lp_volterraStochIntegralOn_const_le hW hWc
    (K := fun r u ↦ K₂ r u - KHat₂ ξ r u) hs hst htT hp
    (hK.1.2.1.1.of_uncurry_left.sub hKξ.1.2.1.1.of_uncurry_left) (hK2_st_m.sub hKH2_st_m)
    hσXH_prog hσXH_ess hσHat_nn fun _ hu ↦ hσ_u_bd ⟨hs.trans_lt hu.1, hu.2.trans_le htT⟩
  obtain ⟨_, hS2b_mem, hS2b_bd⟩ := norm_lp_volterraStochIntegralOn_const_le hW hWc
    (K := K₂) (Z := fun u ω ↦ σ (X u ω) - σ (XHat ξ u ω)) hs hst htT hp
    hK.1.2.1.1.of_uncurry_left hK2_st_m (hσX_prog.sub hσXH_prog)
    (essSup_sub_lt_top hp1 hσX_ess hσXH_ess) hB_diff_nn fun _ hu ↦ hσ_diff_bd hs le_rfl hu
  obtain ⟨_, hS4a_mem, hS4a_bd⟩ := norm_lp_volterraStochIntegralOn_const_le hW hWc
    (K := fun _ u ↦ (K₂ t u - KHat₂ ξ t u) - (K₂ s u - KHat₂ ξ s u)) le_rfl hs hsT hp
    ((hK.1.2.1.1.of_uncurry_left.sub hKξ.1.2.1.1.of_uncurry_left).sub
      (hK.1.2.1.1.of_uncurry_left.sub hKξ.1.2.1.1.of_uncurry_left))
    hK2_inc_diff_m hσXH_prog hσXH_ess hσHat_nn fun _ hu ↦ hσ_u_bd ⟨hu.1, hu.2.trans_le hsT⟩
  obtain ⟨_, hS4b_mem, hS4b_bd⟩ := norm_lp_volterraStochIntegralOn_const_le hW hWc
    (K := fun _ u ↦ K₂ t u - K₂ s u) (Z := fun u ω ↦ σ (X u ω) - σ (XHat ξ u ω))
    le_rfl hs hsT hp (hK.1.2.1.1.of_uncurry_left.sub hK.1.2.1.1.of_uncurry_left) hK2_inc_m
    (hσX_prog.sub hσXH_prog) (essSup_sub_lt_top hp1 hσX_ess hσXH_ess) hB_diff_nn
    fun _ hu ↦ hσ_diff_bd le_rfl hst hu
  have hσ_cross_st := (norm_lp_volterraStochIntegralOn_slice_le hW hWc hs hst htT hp
    hK.1.2.1.1.of_uncurry_left hK2_st_m hσXH_prog hσXH_ess).1
  have hσ_cross_0s := (norm_lp_volterraStochIntegralOn_slice_le hW hWc le_rfl hs hsT hp
    (K := fun _ u ↦ K₂ t u - K₂ s u)
    (hK.1.2.1.1.of_uncurry_left.sub hK.1.2.1.1.of_uncurry_left) hK2_inc_m hσXH_prog hσXH_ess).1
  have hst_int := volterraStochIntegralOn_sub_integrand_ae_eq hW hWc hSX_st hσ_cross_st
  have hst_ker := volterraStochIntegralOn_sub_kernel_ae_eq hW hWc hσ_cross_st hSXH_st
  have h0s_int := volterraStochIntegralOn_sub_integrand_ae_eq hW hWc hSX_0s hσ_cross_0s
  have h0s_ker := volterraStochIntegralOn_sub_kernel_ae_eq hW hWc hσ_cross_0s hSXH_0s
  let B1a : Ω → EuclideanSpace ℝ (Fin m) :=
    fun ω ↦ ∫ u in Set.Ioo s t, (K₁ t u - KHat₁ ξ t u) • b (XHat ξ u.toNNReal ω)
  let B1b : Ω → EuclideanSpace ℝ (Fin m) :=
    fun ω ↦ ∫ u in Set.Ioo s t, K₁ t u • (b (X u.toNNReal ω) - b (XHat ξ u.toNNReal ω))
  let B3a : Ω → EuclideanSpace ℝ (Fin m) := fun ω ↦
    ∫ u in Set.Ioo 0 s, ((K₁ t u - KHat₁ ξ t u) - (K₁ s u - KHat₁ ξ s u)) • b (XHat ξ u.toNNReal ω)
  let B3b : Ω → EuclideanSpace ℝ (Fin m) :=
    fun ω ↦ ∫ u in Set.Ioo 0 s, (K₁ t u - K₁ s u) • (b (X u.toNNReal ω) - b (XHat ξ u.toNNReal ω))
  let S2a : Ω → EuclideanSpace ℝ (Fin m) :=
    volterraStochIntegralOn hW (fun r u ↦ K₂ r u - KHat₂ ξ r u) (fun u ω' ↦ σ (XHat ξ u ω')) s t
  let S2b : Ω → EuclideanSpace ℝ (Fin m) :=
    volterraStochIntegralOn hW K₂ (fun u ω' ↦ σ (X u ω') - σ (XHat ξ u ω')) s t
  let S4a : Ω → EuclideanSpace ℝ (Fin m) :=
    volterraStochIntegralOn hW (fun _ u ↦ (K₂ t u - KHat₂ ξ t u) - (K₂ s u - KHat₂ ξ s u))
      (fun u ω' ↦ σ (XHat ξ u ω')) 0 s
  let S4b : Ω → EuclideanSpace ℝ (Fin m) :=
    volterraStochIntegralOn hW (fun _ u ↦ K₂ t u - K₂ s u)
      (fun u ω' ↦ σ (X u ω') - σ (XHat ξ u ω')) 0 s
  have hdiff_ae : (X t.toNNReal - XHat ξ t.toNNReal) - (X s.toNNReal - XHat ξ s.toNNReal) =ᵐ[P]
      (B1a + B1b) + (B3a + B3b) + (S2a + S2b) + (S4a + S4b) := by
    filter_upwards [hX_split, hXH_split, hDX_st, hDXH_st, hDX_0s, hDXH_0s,
      hB1a_int, hB1b_int, hB3a_int, hB3b_int, hst_int, hst_ker, h0s_int, h0s_ker] with ω
      hXs_eq hXHs_eq hdx_st hdxh_st hdx_0s hdxh_0s hb1a hb1b hb3a hb3b hsi2 hsk2 hsi4 hsk4
    have hB1 : (∫ u in Set.Ioo s t, K₁ t u • b (X u.toNNReal ω)) -
        (∫ u in Set.Ioo s t, KHat₁ ξ t u • b (XHat ξ u.toNNReal ω)) = B1a ω + B1b ω := by
      rw [← integral_sub hdx_st hdxh_st]; dsimp only [B1a, B1b]; rw [← integral_add hb1a hb1b]
      refine integral_congr_ae (.of_forall fun u ↦ ?_); dsimp only; rw [sub_smul, smul_sub]; abel
    have hB3 : (∫ u in Set.Ioo 0 s, (K₁ t u - K₁ s u) • b (X u.toNNReal ω)) -
        (∫ u in Set.Ioo 0 s, (KHat₁ ξ t u - KHat₁ ξ s u) • b (XHat ξ u.toNNReal ω)) =
        B3a ω + B3b ω := by
      rw [← integral_sub hdx_0s hdxh_0s]; dsimp only [B3a, B3b]; rw [← integral_add hb3a hb3b]
      refine integral_congr_ae (.of_forall fun u ↦ ?_)
      dsimp only; simp only [sub_smul, smul_sub]; abel
    have hS2 : volterraStochIntegralOn hW K₂ (fun u ω' ↦ σ (X u ω')) s t ω -
        volterraStochIntegralOn hW (KHat₂ ξ) (fun u ω' ↦ σ (XHat ξ u ω')) s t ω =
        S2a ω + S2b ω := by
      have hsi' : S2b ω = _ := hsi2; have hsk' : S2a ω = _ := hsk2
      dsimp only [Pi.sub_apply] at hsi' hsk'; rw [hsi', hsk']; abel
    have hS4 : volterraStochIntegralOn hW (fun _ u ↦ K₂ t u - K₂ s u)
          (fun u ω' ↦ σ (X u ω')) 0 s ω -
        volterraStochIntegralOn hW (fun _ u ↦ KHat₂ ξ t u - KHat₂ ξ s u)
          (fun u ω' ↦ σ (XHat ξ u ω')) 0 s ω = S4a ω + S4b ω := by
      have hsi' : S4b ω = _ := hsi4
      have hsk' : volterraStochIntegralOn hW (fun r u ↦ (K₂ t u - K₂ s u) -
          (KHat₂ ξ t u - KHat₂ ξ s u)) (fun u ω' ↦ σ (XHat ξ u ω')) 0 s ω = _ := hsk4
      rw [show (fun r u ↦ (K₂ t u - K₂ s u) - (KHat₂ ξ t u - KHat₂ ξ s u)) =
          (fun _ u ↦ (K₂ t u - KHat₂ ξ t u) - (K₂ s u - KHat₂ ξ s u)) by ext; ring] at hsk'
      dsimp only [Pi.sub_apply] at hsi' hsk'; dsimp only [S4b] at hsi'; dsimp only [S4a, S4b]
      rw [hsi', hsk']; abel
    have hrearr : ((X t.toNNReal - XHat ξ t.toNNReal) - (X s.toNNReal - XHat ξ s.toNNReal)) ω =
        (X t.toNNReal - X s.toNNReal) ω - (XHat ξ t.toNNReal - XHat ξ s.toNNReal) ω := by
      simp only [Pi.sub_apply]; abel
    rw [hrearr, hXs_eq, hXHs_eq]; dsimp only [Pi.add_apply]
    have h4 : ((∫ u in Set.Ioo s t, K₁ t u • b (X u.toNNReal ω)) +
        (∫ u in Set.Ioo 0 s, (K₁ t u - K₁ s u) • b (X u.toNNReal ω)) +
        volterraStochIntegralOn hW K₂ (fun u ω' ↦ σ (X u ω')) s t ω +
        volterraStochIntegralOn hW (fun _ u ↦ K₂ t u - K₂ s u) (fun u ω' ↦ σ (X u ω')) 0 s ω) -
        ((∫ u in Set.Ioo s t, KHat₁ ξ t u • b (XHat ξ u.toNNReal ω)) +
        (∫ u in Set.Ioo 0 s, (KHat₁ ξ t u - KHat₁ ξ s u) • b (XHat ξ u.toNNReal ω)) +
        volterraStochIntegralOn hW (KHat₂ ξ) (fun u ω' ↦ σ (XHat ξ u ω')) s t ω +
        volterraStochIntegralOn hW (fun _ u ↦ KHat₂ ξ t u - KHat₂ ξ s u)
          (fun u ω' ↦ σ (XHat ξ u ω')) 0 s ω) =
        ((∫ u in Set.Ioo s t, K₁ t u • b (X u.toNNReal ω)) -
        (∫ u in Set.Ioo s t, KHat₁ ξ t u • b (XHat ξ u.toNNReal ω))) +
        ((∫ u in Set.Ioo 0 s, (K₁ t u - K₁ s u) • b (X u.toNNReal ω)) -
        (∫ u in Set.Ioo 0 s, (KHat₁ ξ t u - KHat₁ ξ s u) • b (XHat ξ u.toNNReal ω))) +
        (volterraStochIntegralOn hW K₂ (fun u ω' ↦ σ (X u ω')) s t ω -
        volterraStochIntegralOn hW (KHat₂ ξ) (fun u ω' ↦ σ (XHat ξ u ω')) s t ω) +
        (volterraStochIntegralOn hW (fun _ u ↦ K₂ t u - K₂ s u) (fun u ω' ↦ σ (X u ω')) 0 s ω -
        volterraStochIntegralOn hW (fun _ u ↦ KHat₂ ξ t u - KHat₂ ξ s u)
          (fun u ω' ↦ σ (XHat ξ u ω')) 0 s ω) := by abel
    rw [h4, hB1, hB3, hS2, hS4]
  have htri : (eLpNorm ((X t.toNNReal - XHat ξ t.toNNReal) -
        (X s.toNNReal - XHat ξ s.toNNReal)) (ENNReal.ofReal p) P).toReal ≤
      (eLpNorm B1a (ENNReal.ofReal p) P).toReal + (eLpNorm B1b (ENNReal.ofReal p) P).toReal +
        (eLpNorm B3a (ENNReal.ofReal p) P).toReal + (eLpNorm B3b (ENNReal.ofReal p) P).toReal +
        (eLpNorm S2a (ENNReal.ofReal p) P).toReal + (eLpNorm S2b (ENNReal.ofReal p) P).toReal +
        (eLpNorm S4a (ENNReal.ofReal p) P).toReal + (eLpNorm S4b (ENNReal.ofReal p) P).toReal := by
    rw [eLpNorm_congr_ae hdiff_ae]
    have h4 := eLpNorm_add_four_toReal_le hp1 (hB1a_mem.add hB1b_mem) (hB3a_mem.add hB3b_mem)
      (hS2a_mem.add hS2b_mem) (hS4a_mem.add hS4b_mem)
    linarith [eLpNorm_add_two_toReal_le hp1 hB1a_mem hB1b_mem,
      eLpNorm_add_two_toReal_le hp1 hB3a_mem hB3b_mem,
      eLpNorm_add_two_toReal_le hp1 hS2a_mem hS2b_mem,
      eLpNorm_add_two_toReal_le hp1 hS4a_mem hS4b_mem]
  have hB1b_ts := hB1b_bd.trans (mul_le_mul_of_nonneg_left hK1_st_b hB_diff_nn)
  have hB3b_ts := hB3b_bd.trans (mul_le_mul_of_nonneg_left hK1_inc_b hB_diff_nn)
  have hS2b_ts := hS2b_bd.trans (mul_le_mul_of_nonneg_left hK2_st_b (by positivity))
  have hS4b_ts := hS4b_bd.trans (mul_le_mul_of_nonneg_left hK2_inc_b (by positivity))
  have hsum_ts : L * (2 * C_c0 * D_t) * (η T * (t - s) ^ α T) +
      L * (2 * C_c0 * D_t) * (η T * (t - s) ^ α T) +
      Real.sqrt (sveBdgConst p) * (L * (2 * C_c0 * D_t)) * (η T * (t - s) ^ α T) +
      Real.sqrt (sveBdgConst p) * (L * (2 * C_c0 * D_t)) * (η T * (t - s) ^ α T) ≤
      C * (D_t * (t - s) ^ α T) := by
    have hcoef : 4 * (1 + Real.sqrt (sveBdgConst p)) * L * C_c0 * η T ≤ C :=
      (le_max_left _ _).trans (le_max_right _ _)
    have hnn_D : 0 ≤ D_t * (t - s) ^ α T :=
      mul_nonneg hDt_nn (Real.rpow_nonneg (sub_nonneg.2 hst) _)
    calc _ = (4 * (1 + Real.sqrt (sveBdgConst p)) * L * C_c0 * η T) * (D_t * (t - s) ^ α T) :=
          by ring
      _ ≤ C * (D_t * (t - s) ^ α T) := mul_le_mul_of_nonneg_right hcoef hnn_D
  have hbHat_C : bHat ≤ C := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hσHat_C : Real.sqrt (sveBdgConst p) * σHat ≤ C :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hB1a_C : (eLpNorm B1a (ENNReal.ofReal p) P).toReal ≤
      C * (eLpNorm (fun u ↦ K₁ t u - KHat₁ ξ t u) 1 (volume.restrict (Set.Ioo s t))).toReal :=
    hB1a_bd.trans (mul_le_mul_of_nonneg_right hbHat_C ENNReal.toReal_nonneg)
  have hB3a_C : (eLpNorm B3a (ENNReal.ofReal p) P).toReal ≤
      C * (eLpNorm (fun u ↦ (K₁ t u - KHat₁ ξ t u) - (K₁ s u - KHat₁ ξ s u)) 1
        (volume.restrict (Set.Ioo 0 s))).toReal :=
    hB3a_bd.trans (mul_le_mul_of_nonneg_right hbHat_C ENNReal.toReal_nonneg)
  have hS2a_C : (eLpNorm S2a (ENNReal.ofReal p) P).toReal ≤
      C * (eLpNorm (fun u ↦ K₂ t u - KHat₂ ξ t u) 2 (volume.restrict (Set.Ioo s t))).toReal :=
    hS2a_bd.trans (mul_le_mul_of_nonneg_right hσHat_C ENNReal.toReal_nonneg)
  have hS4a_C : (eLpNorm S4a (ENNReal.ofReal p) P).toReal ≤
      C * (eLpNorm (fun u ↦ (K₂ t u - KHat₂ ξ t u) - (K₂ s u - KHat₂ ξ s u)) 2
        (volume.restrict (Set.Ioo 0 s))).toReal :=
    hS4a_bd.trans (mul_le_mul_of_nonneg_right hσHat_C ENNReal.toReal_nonneg)
  dsimp only [B1a, B1b, B3a, B3b] at htri hB1a_C hB1b_ts hB3a_C hB3b_ts
  dsimp only [S2a, S2b, S4a, S4b] at htri hS2a_C hS2b_ts hS4a_C hS4b_ts
  dsimp only [D_t, f₁, f₂] at hsum_ts
  simp only [mul_add]
  linarith

/-! ### Corollary 3.12: `L^p(Ω)` increment bound for convolution SVE differences -/

private lemma eLpNorm_convVolterraKernel_sub_Ioo {k kHat : ℝ → ℝ} (hk : Measurable k)
    (hkHat : Measurable kHat) {q : ℝ≥0∞} (hq0 : q ≠ 0) (hqtop : q ≠ ⊤) {s t : ℝ} (hs : 0 ≤ s) :
    eLpNorm (fun u ↦ convVolterraKernel k t u - convVolterraKernel kHat t u) q
        (volume.restrict (Set.Ioo s t)) =
      eLpNorm (k - kHat) q (volume.restrict (Set.Ioo 0 (t - s))) := by
  have hae : (fun u ↦ convVolterraKernel k t u - convVolterraKernel kHat t u) =ᵐ[
      volume.restrict (Set.Ioo s t)] fun u ↦ (k - kHat) (t - u) :=
    (ae_restrict_mem measurableSet_Ioo).mono fun u hu ↦ by
      simp [convVolterraKernel_apply, hs.trans hu.1.le, hu.2]
  have hm : Measurable fun u ↦ (k - kHat) (t - u) :=
    (hk.sub hkHat).comp (measurable_const.sub measurable_id)
  rw [eLpNorm_congr_ae hae,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hqtop hm.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hqtop (hk.sub hkHat).aestronglyMeasurable]
  congr 1; rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo]
  conv_rhs => rw [← lintegral_sub_left_eq_self _ t]
  refine lintegral_congr fun u ↦ ?_; by_cases hu : u ∈ Set.Ioo s t
  · rw [Set.indicator_of_mem hu, Set.indicator_of_mem (show t - u ∈ Set.Ioo 0 (t - s) from
      ⟨sub_pos.mpr hu.2, sub_lt_sub_left hu.1 t⟩)]
  · rw [Set.indicator_of_notMem hu, Set.indicator_of_notMem
      fun (h : t - u ∈ Set.Ioo 0 (t - s)) ↦ hu ⟨by linarith [h.2], by linarith [h.1]⟩]

/-- **Corollary 3.12** (Section 3.3): convolution specialization of
`lp_sub_increment_nonConv_le` under `HasConvKernelBounds` and `HasUnifConvKernelApprox`
(`2 ≤ p`, `α T ∈ (0, 1]`), with constant `C > 0` independent of `ξ ∈ Ξ` and `0 ≤ s ≤ t ≤ T`. -/
theorem lp_sub_increment_conv_le {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {m d : ℕ} {W : Fin d → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P) (hWc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    {p : ℝ} (hp : 2 ≤ p) {X₀ : Ω → EuclideanSpace ℝ (Fin m)}
    (hX₀_lp : MemLp X₀ (ENNReal.ofReal p) P)
    {b : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {σ : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin d) ℝ} {L : ℝ}
    (hLip : HasLipschitzSVECoeffs b σ L) {k₁ k₂ : ℝ → ℝ} {η α : ℝ → ℝ}
    (hk : HasConvKernelBounds k₁ k₂ η α)
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)} (hX : IsContinuousConvSVE hW X₀ b σ k₁ k₂ X)
    {Ξ : Type*} {kHat₁ kHat₂ : Ξ → ℝ → ℝ}
    (hkHat : HasUnifConvKernelApprox kHat₁ kHat₂ η α)
    {XHat : Ξ → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)}
    (hXHat : ∀ ξ : Ξ, IsContinuousConvSVE hW X₀ b σ (kHat₁ ξ) (kHat₂ ξ) (XHat ξ)) :
    ∀ T : ℝ, 0 < T → ∃ C : ℝ, 0 < C ∧ ∀ ξ : Ξ, ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ T →
      (eLpNorm ((X t.toNNReal - XHat ξ t.toNNReal) -
        (X s.toNNReal - XHat ξ s.toNNReal)) (ENNReal.ofReal p) P).toReal ≤
        C * (((eLpNorm (k₁ - kHat₁ ξ) 1 (volume.restrict (Set.Ioo 0 t))).toReal +
            (eLpNorm (k₂ - kHat₂ ξ) 2 (volume.restrict (Set.Ioo 0 t))).toReal) * (t - s) ^ α T +
          (eLpNorm (k₁ - kHat₁ ξ) 1 (volume.restrict (Set.Ioo 0 (t - s)))).toReal +
          (eLpNorm (fun u ↦ (k₁ (t - u) - kHat₁ ξ (t - u)) -
            (k₁ (s - u) - kHat₁ ξ (s - u))) 1 (volume.restrict (Set.Ioo 0 s))).toReal +
          (eLpNorm (k₂ - kHat₂ ξ) 2 (volume.restrict (Set.Ioo 0 (t - s)))).toReal +
          (eLpNorm (fun u ↦ (k₂ (t - u) - kHat₂ ξ (t - u)) -
            (k₂ (s - u) - kHat₂ ξ (s - u))) 2 (volume.restrict (Set.Ioo 0 s))).toReal) := by
  have hK := hasNonConvKernelBounds_convVolterraKernel hk
  have hKHat := hasUnifNonConvKernelApprox_convVolterraKernel hkHat
  obtain ⟨_, _, hWithConv⟩ := hkHat; intro T hT
  obtain ⟨C, hC, hbound⟩ := lp_sub_increment_nonConv_le hW hWc hp hX₀_lp hLip hK
    (isContinuousConvSVE_iff.mp hX).2.2 hKHat (fun ξ ↦ (isContinuousConvSVE_iff.mp (hXHat ξ)).2.2)
    T hT
  refine ⟨C, hC, fun ξ s t hs hst htT ↦ ?_⟩
  have hk₁ξ := (hWithConv.2.1 ξ).1; have hk₂ξ := (hWithConv.2.1 ξ).2.1
  have h1t := (hK.1.2.2 T hT).2.2 0 t le_rfl (hs.trans hst) htT
  have h2t := ((hKHat.hasNonConvKernelBounds ξ).1.2.2 T hT).2.2 0 t le_rfl (hs.trans hst) htT
  have hfin₁ : eLpNorm (k₁ - kHat₁ ξ) 1 (volume.restrict (Set.Ioo 0 t)) < ⊤ := by
    rw [← sub_zero t,
      ← eLpNorm_convVolterraKernel_sub_Ioo hk.1 hk₁ξ one_ne_zero ENNReal.one_ne_top le_rfl]
    exact (eLpNorm_sub_le le_rfl).trans_lt (ENNReal.add_lt_top.mpr ⟨h1t.1.1.eLpNorm_lt_top,
      h2t.1.1.eLpNorm_lt_top⟩)
  have hfin₂ : eLpNorm (k₂ - kHat₂ ξ) 2 (volume.restrict (Set.Ioo 0 t)) < ⊤ := by
    rw [← sub_zero t,
      ← eLpNorm_convVolterraKernel_sub_Ioo hk.2.1 hk₂ξ two_ne_zero ENNReal.ofNat_ne_top le_rfl]
    exact (eLpNorm_sub_le one_le_two).trans_lt (ENNReal.add_lt_top.mpr ⟨h1t.2.1.eLpNorm_lt_top,
      h2t.2.1.eLpNorm_lt_top⟩)
  have hsup_le : sSup ((fun v ↦ (eLpNorm (fun u ↦ convVolterraKernel k₁ v u -
        convVolterraKernel (kHat₁ ξ) v u) 1 (volume.restrict (Set.Ioo 0 v))).toReal +
        (eLpNorm (fun u ↦ convVolterraKernel k₂ v u - convVolterraKernel (kHat₂ ξ) v u) 2
          (volume.restrict (Set.Ioo 0 v))).toReal) '' Set.Icc 0 t) ≤
      (eLpNorm (k₁ - kHat₁ ξ) 1 (volume.restrict (Set.Ioo 0 t))).toReal +
        (eLpNorm (k₂ - kHat₂ ξ) 2 (volume.restrict (Set.Ioo 0 t))).toReal := by
    refine csSup_le ⟨_, 0, ⟨le_rfl, hs.trans hst⟩, rfl⟩ ?_; rintro _ ⟨v, hv, rfl⟩; dsimp only
    rw [eLpNorm_convVolterraKernel_sub_Ioo hk.1 hk₁ξ one_ne_zero ENNReal.one_ne_top le_rfl,
      eLpNorm_convVolterraKernel_sub_Ioo hk.2.1 hk₂ξ two_ne_zero ENNReal.ofNat_ne_top le_rfl,
      sub_zero]
    exact add_le_add
      (ENNReal.toReal_mono hfin₁.ne (eLpNorm_mono_measure _ (Measure.restrict_mono_set volume
        (Set.Ioo_subset_Ioo_right hv.2))))
      (ENNReal.toReal_mono hfin₂.ne (eLpNorm_mono_measure _ (Measure.restrict_mono_set volume
        (Set.Ioo_subset_Ioo_right hv.2))))
  have hdiag₁ : eLpNorm (fun u ↦ convVolterraKernel k₁ t u - convVolterraKernel (kHat₁ ξ) t u) 1
      (volume.restrict (Set.Ioo s t)) =
      eLpNorm (k₁ - kHat₁ ξ) 1 (volume.restrict (Set.Ioo 0 (t - s))) :=
    eLpNorm_convVolterraKernel_sub_Ioo hk.1 hk₁ξ one_ne_zero ENNReal.one_ne_top hs
  have hdiag₂ : eLpNorm (fun u ↦ convVolterraKernel k₂ t u - convVolterraKernel (kHat₂ ξ) t u) 2
      (volume.restrict (Set.Ioo s t)) =
      eLpNorm (k₂ - kHat₂ ξ) 2 (volume.restrict (Set.Ioo 0 (t - s))) :=
    eLpNorm_convVolterraKernel_sub_Ioo hk.2.1 hk₂ξ two_ne_zero ENNReal.ofNat_ne_top hs
  have hshift_eq (k kHat : ℝ → ℝ) (q : ℝ≥0∞) :
      eLpNorm (fun u ↦ (convVolterraKernel k t u - convVolterraKernel kHat t u) -
          (convVolterraKernel k s u - convVolterraKernel kHat s u)) q
          (volume.restrict (Set.Ioo 0 s)) =
        eLpNorm (fun u ↦ (k (t - u) - kHat (t - u)) - (k (s - u) - kHat (s - u))) q
          (volume.restrict (Set.Ioo 0 s)) :=
    eLpNorm_congr_ae ((ae_restrict_mem measurableSet_Ioo).mono fun u hu ↦ by
      simp [convVolterraKernel_apply, hu.1.le, hu.2, hu.2.trans_le hst])
  refine (hbound ξ s t hs hst htT).trans (mul_le_mul_of_nonneg_left ?_ hC.le)
  rw [hdiag₁, hdiag₂, hshift_eq k₁ (kHat₁ ξ) 1, hshift_eq k₂ (kHat₂ ξ) 2]
  have hrp : 0 ≤ (t - s) ^ α T := Real.rpow_nonneg (sub_nonneg.2 hst) _
  gcongr

/-! ### Theorem 3.15: `C^{α_T ∧ β_T}([0, T]; L^p(Ω))` and `L^p(Ω; C^ν([0, T]))` error bounds -/

private lemma rpow_le_const_mul_rpow_of_pos {x T a b : ℝ} (hx0 : 0 < x) (hxT : x ≤ T)
    (hab : a ≤ b) : x ^ b ≤ T ^ (b - a) * x ^ a := by
  calc x ^ b = x ^ (b - a) * x ^ a := by rw [← Real.rpow_add hx0, sub_add_cancel]
    _ ≤ T ^ (b - a) * x ^ a :=
        mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hx0.le hxT (sub_nonneg.2 hab))
          (Real.rpow_nonneg hx0.le a)

/-- **Theorem 3.15** (Section 3.3):
under `HasConvKernelHolderApprox` (`2 ≤ p`, `α T ∈ (0, 1]`, `β T ∈ (0, 1]`), the difference
`X - XHat ξ` lies in `C^{α T ∧ β T}([0, T]; L^p(Ω))` with norm `≤ C * θ T ξ` uniformly over
`ξ ∈ Ξ`. Moreover, for every `ν ∈ (0, (α T ∧ β T) - 1 / p)`, `X - XHat ξ` has almost surely
`ν`-Hölder paths on `[0, T]` and satisfies `lpHolderNorm ≤ C_ν * θ T ξ` uniformly over `ξ ∈ Ξ`. -/
theorem holderLpNorm_sub_conv_le {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {m d : ℕ} {W : Fin d → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P) (hWc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    {p : ℝ} (hp : 2 ≤ p) {X₀ : Ω → EuclideanSpace ℝ (Fin m)}
    (hX₀_lp : MemLp X₀ (ENNReal.ofReal p) P)
    {b : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {σ : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin d) ℝ} {L : ℝ}
    (hLip : HasLipschitzSVECoeffs b σ L) {k₁ k₂ : ℝ → ℝ} {Ξ : Type*}
    {kHat₁ kHat₂ : Ξ → ℝ → ℝ} {η α η' β : ℝ → ℝ} {θ : ℝ → Ξ → ℝ} {g : ℝ → ℝ → ℝ}
    (hkHat : HasConvKernelHolderApprox k₁ k₂ kHat₁ kHat₂ η α η' β θ g)
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)} (hX : IsContinuousConvSVE hW X₀ b σ k₁ k₂ X)
    {XHat : Ξ → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)}
    (hXHat : ∀ ξ : Ξ, IsContinuousConvSVE hW X₀ b σ (kHat₁ ξ) (kHat₂ ξ) (XHat ξ)) :
    ∀ T : ℝ, 0 < T →
      (∃ C : ℝ, 0 < C ∧ ∀ ξ : Ξ,
        eHolderLpNorm P (fun t ω ↦ X t ω - XHat ξ t ω) p (min (α T) (β T)) T < ⊤ ∧
        holderLpNorm P (fun t ω ↦ X t ω - XHat ξ t ω) p (min (α T) (β T)) T ≤ C * θ T ξ) ∧
      (∀ ν ∈ Set.Ioo 0 (min (α T) (β T) - 1 / p), ∃ C_ν : ℝ, 0 < C_ν ∧ ∀ ξ : Ξ,
        (∀ᵐ ω ∂P, MemHolder ν.toNNReal
          (fun t : Set.Icc (0 : ℝ≥0) T.toNNReal ↦ X t.1 ω - XHat ξ t.1 ω)) ∧
        eLpHolderNorm P (fun t ω ↦ X t ω - XHat ξ t ω) p ν T < ⊤ ∧
        lpHolderNorm P (fun t ω ↦ X t ω - XHat ξ t ω) p ν T ≤ C_ν * θ T ξ) := by
  have := hW.isProbabilityMeasure; have hp1 : 1 ≤ p := by linarith
  rcases hasConvKernelHolderApprox_iff.mp hkHat with ⟨hk, hkHat_u, htail_all⟩
  have hK := hasNonConvKernelBounds_convVolterraKernel hk
  have hKHat := hasUnifNonConvKernelApprox_convVolterraKernel hkHat_u
  have hX_s := (isContinuousConvSVE_iff.mp hX).2.2
  intro T hT
  have hc0_X := hX_s.eC0LpNorm_lt_top hW hWc hp hX₀_lp hLip hK.1 hT
  rcases htail_all T hT with ⟨hpt_err, hwd⟩
  have hα := (hk.2.2.2.2 T hT).2.1; have hβ := hwd.exponent_mem_Ioc
  have hη' := hwd.rateConst_pos; have hθ := hwd.errorRate_pos
  let γ := min (α T) (β T)
  obtain ⟨C_pt, hC_pt, hc0_bd⟩ :=
    c0LpNorm_sub_conv_le hW hWc hp hX₀_lp hLip hk hX hkHat_u hXHat T hT
  obtain ⟨C_inc, hC_inc, hinc_bd⟩ :=
    lp_sub_increment_conv_le hW hWc hp hX₀_lp hLip hk hX hkHat_u hXHat T hT
  let C₀ := 2 * C_pt * T ^ β T
  let C₁ := C_inc * (2 * T ^ β T * T ^ (α T - γ) + 2 * T ^ (β T - γ) +
    2 * η' T * T ^ (β T - γ))
  have hC₀ : 0 < C₀ := mul_pos (mul_pos zero_lt_two hC_pt) (Real.rpow_pos_of_pos hT _)
  have hC₁ : 0 < C₁ := by
    have ha1 := Real.rpow_pos_of_pos hT (β T)
    have ha2 := Real.rpow_pos_of_pos hT (α T - γ)
    have ha3 := Real.rpow_pos_of_pos hT (β T - γ)
    dsimp [C₁]; positivity
  let C := C₀ + C₁; have hC : 0 < C := add_pos hC₀ hC₁
  have hpart1 : ∀ ξ : Ξ, eHolderLpNorm P (fun t ω ↦ X t ω - XHat ξ t ω) p γ T < ⊤ ∧
      holderLpNorm P (fun t ω ↦ X t ω - XHat ξ t ω) p γ T ≤ C * θ T ξ := by
    intro ξ
    have hθξ : 0 < θ T ξ := hθ ξ
    have hTβ : 0 ≤ T ^ β T := Real.rpow_nonneg hT.le _
    have hXH_s := (isContinuousConvSVE_iff.mp (hXHat ξ)).2.2
    have hc0_XH := hXH_s.eC0LpNorm_lt_top hW hWc hp hX₀_lp hLip
      (hKHat.hasNonConvKernelBounds ξ).1 hT
    refine (eHolderLpNorm_lt_top_and_holderLpNorm_le
      (M₀ := C₀ * θ T ξ) (M₁ := C₁ * θ T ξ) (mul_pos hC₀ hθξ).le
      (mul_pos hC₁ hθξ).le (fun t ht ↦ ?_) (fun s t hst htT ↦ ?_)).imp id
      fun h ↦ h.trans_eq (by dsimp [C]; ring)
    · have htT' : (t : ℝ) ≤ T := (NNReal.coe_le_coe.2 ht).trans_eq (Real.coe_toNNReal T hT.le)
      have hmX := memLp_iff.mpr ((eLpNorm_le_eC0LpNorm ht).trans_lt hc0_X)
      have hmXH := memLp_iff.mpr ((eLpNorm_le_eC0LpNorm ht).trans_lt hc0_XH)
      refine ⟨hmX.sub hmXH, ?_⟩
      have h1 := hc0_bd ξ (t : ℝ) ⟨t.coe_nonneg, htT'⟩
      rw [Real.toNNReal_coe] at h1
      rcases hpt_err ξ (t : ℝ) ⟨t.coe_nonneg, htT'⟩ with ⟨⟨_, h1b⟩, ⟨_, h2b⟩⟩
      change (eLpNorm (k₁ - kHat₁ ξ) 1 (volume.restrict (Set.Ioo 0 (t : ℝ)))).toReal ≤ _ at h1b
      change (eLpNorm (k₂ - kHat₂ ξ) 2 (volume.restrict (Set.Ioo 0 (t : ℝ)))).toReal ≤ _ at h2b
      have htb : (t : ℝ) ^ β T ≤ T ^ β T := Real.rpow_le_rpow t.coe_nonneg htT' hβ.1.le
      have hsum : (eLpNorm (k₁ - kHat₁ ξ) 1 (volume.restrict (Set.Ioo 0 (t : ℝ)))).toReal +
          (eLpNorm (k₂ - kHat₂ ξ) 2 (volume.restrict (Set.Ioo 0 (t : ℝ)))).toReal ≤
          2 * θ T ξ * T ^ β T := by
        have := mul_le_mul_of_nonneg_left htb hθξ.le
        linarith
      exact h1.trans ((mul_le_mul_of_nonneg_left hsum hC_pt.le).trans_eq (by dsimp [C₀]; ring))
    · have hs0 : 0 ≤ (s : ℝ) := s.coe_nonneg
      have hst' : (s : ℝ) < (t : ℝ) := NNReal.coe_lt_coe.2 hst
      have htT' : (t : ℝ) ≤ T := (NNReal.coe_le_coe.2 htT).trans_eq (Real.coe_toNNReal T hT.le)
      have hts0 : 0 < (t : ℝ) - (s : ℝ) := sub_pos.2 hst'
      have htsT : (t : ℝ) - (s : ℝ) ≤ T := by linarith
      have h1 := hinc_bd ξ (s : ℝ) (t : ℝ) hs0 hst'.le htT'
      rw [Real.toNNReal_coe, Real.toNNReal_coe] at h1
      rcases hpt_err ξ (t : ℝ) ⟨hs0.trans hst'.le, htT'⟩ with ⟨⟨_, ht1⟩, ⟨_, ht2⟩⟩
      rcases hpt_err ξ ((t : ℝ) - (s : ℝ)) ⟨hts0.le, htsT⟩ with ⟨⟨_, hts1⟩, ⟨_, hts2⟩⟩
      change (eLpNorm (k₁ - kHat₁ ξ) 1 (volume.restrict (Set.Ioo 0 (t : ℝ)))).toReal ≤ _ at ht1
      change (eLpNorm (k₂ - kHat₂ ξ) 2 (volume.restrict (Set.Ioo 0 (t : ℝ)))).toReal ≤ _ at ht2
      change (eLpNorm (k₁ - kHat₁ ξ) 1
        (volume.restrict (Set.Ioo 0 ((t : ℝ) - (s : ℝ))))).toReal ≤ _ at hts1
      change (eLpNorm (k₂ - kHat₂ ξ) 2
        (volume.restrict (Set.Ioo 0 ((t : ℝ) - (s : ℝ))))).toReal ≤ _ at hts2
      have hwd1 := (norm_lp_conv_diff_increment_one_le hwd ξ hs0 hst'.le htT').2
      have hwd2 := (norm_lp_conv_diff_increment_two_le hwd ξ hs0 hst'.le htT').2
      have htb : (t : ℝ) ^ β T ≤ T ^ β T :=
        Real.rpow_le_rpow (hs0.trans hst'.le) htT' hβ.1.le
      have hrα := rpow_le_const_mul_rpow_of_pos hts0 htsT (min_le_left (α T) (β T))
      have hrβ := rpow_le_const_mul_rpow_of_pos hts0 htsT (min_le_right (α T) (β T))
      have hterm1 : ((eLpNorm (k₁ - kHat₁ ξ) 1 (volume.restrict (Set.Ioo 0 (t : ℝ)))).toReal +
            (eLpNorm (k₂ - kHat₂ ξ) 2 (volume.restrict (Set.Ioo 0 (t : ℝ)))).toReal) *
            ((t : ℝ) - (s : ℝ)) ^ α T ≤
          (2 * T ^ β T * T ^ (α T - γ)) * θ T ξ * ((t : ℝ) - (s : ℝ)) ^ γ := by
        have hs_le : (eLpNorm (k₁ - kHat₁ ξ) 1 (volume.restrict (Set.Ioo 0 (t : ℝ)))).toReal +
            (eLpNorm (k₂ - kHat₂ ξ) 2 (volume.restrict (Set.Ioo 0 (t : ℝ)))).toReal ≤
            2 * T ^ β T * θ T ξ := by
          have := mul_le_mul_of_nonneg_left htb hθξ.le
          linarith
        calc _ ≤ (2 * T ^ β T * θ T ξ) * ((t : ℝ) - (s : ℝ)) ^ α T :=
              mul_le_mul_of_nonneg_right hs_le (Real.rpow_nonneg hts0.le _)
          _ ≤ (2 * T ^ β T * θ T ξ) * (T ^ (α T - γ) * ((t : ℝ) - (s : ℝ)) ^ γ) :=
              mul_le_mul_of_nonneg_left hrα (by positivity)
          _ = (2 * T ^ β T * T ^ (α T - γ)) * θ T ξ * ((t : ℝ) - (s : ℝ)) ^ γ := by ring
      have hterm23 : (eLpNorm (k₁ - kHat₁ ξ) 1
              (volume.restrict (Set.Ioo 0 ((t : ℝ) - (s : ℝ))))).toReal +
            (eLpNorm (k₂ - kHat₂ ξ) 2
              (volume.restrict (Set.Ioo 0 ((t : ℝ) - (s : ℝ))))).toReal ≤
          2 * T ^ (β T - γ) * θ T ξ * ((t : ℝ) - (s : ℝ)) ^ γ := by
        have ha : _ ≤ 2 * θ T ξ * ((t : ℝ) - (s : ℝ)) ^ β T := (add_le_add hts1 hts2).trans_eq
          (by ring)
        calc _ ≤ 2 * θ T ξ * ((t : ℝ) - (s : ℝ)) ^ β T := ha
          _ ≤ 2 * θ T ξ * (T ^ (β T - γ) * ((t : ℝ) - (s : ℝ)) ^ γ) :=
              mul_le_mul_of_nonneg_left hrβ (by positivity)
          _ = 2 * T ^ (β T - γ) * θ T ξ * ((t : ℝ) - (s : ℝ)) ^ γ := by ring
      have hterm45 : (eLpNorm (fun u ↦ (k₁ ((t : ℝ) - u) - kHat₁ ξ ((t : ℝ) - u)) -
              (k₁ ((s : ℝ) - u) - kHat₁ ξ ((s : ℝ) - u))) 1
              (volume.restrict (Set.Ioo 0 (s : ℝ)))).toReal +
            (eLpNorm (fun u ↦ (k₂ ((t : ℝ) - u) - kHat₂ ξ ((t : ℝ) - u)) -
              (k₂ ((s : ℝ) - u) - kHat₂ ξ ((s : ℝ) - u))) 2
              (volume.restrict (Set.Ioo 0 (s : ℝ)))).toReal ≤
          2 * η' T * T ^ (β T - γ) * θ T ξ * ((t : ℝ) - (s : ℝ)) ^ γ := by
        have ha : _ ≤ 2 * η' T * θ T ξ * ((t : ℝ) - (s : ℝ)) ^ β T :=
          (add_le_add hwd1 hwd2).trans_eq (by ring)
        calc _ ≤ 2 * η' T * θ T ξ * ((t : ℝ) - (s : ℝ)) ^ β T := ha
          _ ≤ 2 * η' T * θ T ξ * (T ^ (β T - γ) * ((t : ℝ) - (s : ℝ)) ^ γ) :=
              mul_le_mul_of_nonneg_left hrβ (by positivity)
          _ = 2 * η' T * T ^ (β T - γ) * θ T ξ * ((t : ℝ) - (s : ℝ)) ^ γ := by ring
      have h_all : ((eLpNorm (k₁ - kHat₁ ξ) 1 (volume.restrict (Set.Ioo 0 (t : ℝ)))).toReal +
            (eLpNorm (k₂ - kHat₂ ξ) 2 (volume.restrict (Set.Ioo 0 (t : ℝ)))).toReal) *
            ((t : ℝ) - (s : ℝ)) ^ α T +
          (eLpNorm (k₁ - kHat₁ ξ) 1 (volume.restrict (Set.Ioo 0 ((t : ℝ) - (s : ℝ))))).toReal +
          (eLpNorm (fun u ↦ (k₁ ((t : ℝ) - u) - kHat₁ ξ ((t : ℝ) - u)) -
            (k₁ ((s : ℝ) - u) - kHat₁ ξ ((s : ℝ) - u))) 1
            (volume.restrict (Set.Ioo 0 (s : ℝ)))).toReal +
          (eLpNorm (k₂ - kHat₂ ξ) 2 (volume.restrict (Set.Ioo 0 ((t : ℝ) - (s : ℝ))))).toReal +
          (eLpNorm (fun u ↦ (k₂ ((t : ℝ) - u) - kHat₂ ξ ((t : ℝ) - u)) -
            (k₂ ((s : ℝ) - u) - kHat₂ ξ ((s : ℝ) - u))) 2
            (volume.restrict (Set.Ioo 0 (s : ℝ)))).toReal ≤
          (2 * T ^ β T * T ^ (α T - γ) + 2 * T ^ (β T - γ) + 2 * η' T * T ^ (β T - γ)) *
            θ T ξ * ((t : ℝ) - (s : ℝ)) ^ γ := by
        calc _ ≤ (2 * T ^ β T * T ^ (α T - γ)) * θ T ξ * ((t : ℝ) - (s : ℝ)) ^ γ +
              2 * T ^ (β T - γ) * θ T ξ * ((t : ℝ) - (s : ℝ)) ^ γ +
              2 * η' T * T ^ (β T - γ) * θ T ξ * ((t : ℝ) - (s : ℝ)) ^ γ := by
                linarith [hterm1, hterm23, hterm45]
          _ = _ := by ring
      exact h1.trans ((mul_le_mul_of_nonneg_left h_all hC_inc.le).trans_eq
        (by dsimp [C₁]; ring))
  refine ⟨⟨C, hC, hpart1⟩, fun ν hν ↦ ?_⟩
  refine ⟨kcHolderConst p γ ν T * C, mul_pos (kcHolderConst_pos p γ ν T) hC, fun ξ ↦ ?_⟩
  have hXH_s := (isContinuousConvSVE_iff.mp (hXHat ξ)).2.2
  have hYc : ∀ ω, Continuous (fun t ↦ X t ω - XHat ξ t ω) := fun ω ↦
    ((isContinuousSVE_iff.mp hX_s).2.2.2.2.2.2.1 ω).sub
      ((isContinuousSVE_iff.mp hXH_s).2.2.2.2.2.2.1 ω)
  have hYm : ∀ t, AEStronglyMeasurable (fun ω ↦ X t ω - XHat ξ t ω) P := fun t ↦
    (((hX_s.isStronglyPredictable.stronglyAdapted t).mono (ℱ.le t)).sub
      ((hXH_s.isStronglyPredictable.stronglyAdapted t).mono (ℱ.le t))).aestronglyMeasurable
  obtain ⟨haem, hlt, hle⟩ :=
    lpHolderNorm_le_kcHolderConst_mul hp1 hT hν hYc hYm (hpart1 ξ).1
  exact ⟨haem, hlt, hle.trans ((mul_le_mul_of_nonneg_left (hpart1 ξ).2
    (kcHolderConst_pos p γ ν T).le).trans_eq (by ring))⟩

end Papers.arxiv_2609_17472

end
