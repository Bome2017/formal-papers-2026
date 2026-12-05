module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bumsu Park, Chanho Park, Youngmok Park,
   Namyoon Lee, "PrismQuant: Rate-Distortion-Optimal Vector Quantization for Gaussian-Mixture
   Sources", arXiv:2605.15507 (v1), https://arxiv.org/abs/2605.15507v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_15507.Defs
public import PaperLib.InformationTheory.RateDistortion.EuclideanCoding
public import TauCeti.Probability.Distributions.Mixture.Basic

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Order.Disjointed
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Papers.arxiv_2605_15507.GaussianRD
import TauCeti.InformationTheory.KullbackLeibler.ChainRule
import TauCeti.InformationTheory.KullbackLeibler.Finite

/-!
# Operational Gaussian-Mixture and Two-Stage PrismQuant Achievability

Forward augmented Gaussian-mixture test channel, finite-cell quantization discretization,
and operational achievability for both unaugmented Gaussian-mixture sources and two-stage
label-aware PrismQuant coding (`arXiv:2605.15507v1`, Section 5 and Appendix C).

## Main declarations
- `Papers.arxiv_2605_15507.isAchievableEuclideanRDRate_mix_of_jointModeDistortion_le`,
  `Papers.arxiv_2605_15507.operationalEuclideanRD_mix_le_of_jointModeDistortion_le`,
  `Papers.arxiv_2605_15507.operationalEuclideanRD_mix_le_condERDFunction_add_labelRate`
- `Papers.arxiv_2605_15507.isAchievablePrismQuantRDRate_of_jointModeDistortion_le`,
  `Papers.arxiv_2605_15507.prismQuantOperationalRD_le_of_jointModeDistortion_le`,
  `Papers.arxiv_2605_15507.prismQuantOperationalRD_le_condERDFunction_add_labelRate`

## Source correspondence
`arXiv:2605.15507v1`, Sec. 5,
App. C. Formalization notes: None.
-/

public section
noncomputable section
namespace Papers.arxiv_2605_15507

open Convexity Filter InformationTheory MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped BigOperators ENNReal Matrix NNReal RealInnerProductSpace Topology

/-! ### Operational Gaussian-Mixture and Two-Stage PrismQuant Achievability -/

section OperationalAchievability

private lemma kltEigenvalues_pos_ach {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosDef) (i : ι) :
    0 < kltEigenvalues hS.isHermitian i := kltEigenvalues_def hS.isHermitian ▸ hS.eigenvalues_pos i

private lemma modeRate_nonneg_ach (lam d : ℝ) : 0 ≤ modeRate lam d := by
  rw [modeRate_def]; positivity

private lemma ofReal_componentModeRateSum_ach {ι : Type*} [Fintype ι] [Nonempty ι]
    (lam_c : ι → ℝ) {d : ι → ℝ} (hd : ∀ i, 0 < d i) :
    ENNReal.ofReal (componentModeRateSum lam_c d) =
      ∑ i : ι, (Fintype.card ι : ℝ≥0∞)⁻¹ * eModeRate (lam_c i) (d i) := by
  have hn_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  rw [componentModeRateSum_def]
  simp_rw [eModeRate_of_pos _ (hd _), ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_inv_of_pos hn_pos,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr hn_pos.le), ← ENNReal.ofReal_sum_of_nonneg fun i _ ↦
      mul_nonneg (inv_nonneg.mpr hn_pos.le) (modeRate_nonneg_ach _ _), ← Finset.mul_sum]

private lemma ofReal_jointModeRate_ach {κ ι : Type*} [Fintype κ] [Fintype ι] [Nonempty ι]
    (p : StdSimplex ℝ≥0 κ) (lam d : κ → ι → ℝ) :
    ENNReal.ofReal (jointModeRate p lam d) =
      ∑ c : κ, (p.weights c : ℝ≥0∞) * ENNReal.ofReal (componentModeRateSum (lam c) (d c)) := by
  have hn_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  simp_rw [componentModeRateSum_def, ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_mul (NNReal.coe_nonneg _)]
  rw [← ENNReal.ofReal_sum_of_nonneg fun c _ ↦ mul_nonneg (NNReal.coe_nonneg _)
    (mul_nonneg (inv_nonneg.mpr hn_pos.le) (Finset.sum_nonneg fun i _ ↦ modeRate_nonneg_ach _ _))]
  congr 1; rw [jointModeRate_def, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma priorEntropyBits_nonneg_aux {κ : Type*} [Fintype κ] (p : StdSimplex ℝ≥0 κ) :
    0 ≤ priorEntropyBits p := by
  rw [priorEntropyBits_def]; refine Finset.sum_nonneg fun c _ ↦ ?_
  rcases eq_or_lt_of_le (p.weights c).coe_nonneg with h0 | hp; · simp [← h0]
  nlinarith [Real.logb_nonpos one_lt_two hp.le ((Finset.single_le_sum (fun d _ ↦
    (p.weights d).coe_nonneg) (Finset.mem_univ c)).trans_eq p.sum_coe_weights)]

private lemma jointModeRate_nonneg_aux {κ ι : Type*} [Fintype κ] [Fintype ι]
    (p : StdSimplex ℝ≥0 κ) (lam d : κ → ι → ℝ) : 0 ≤ jointModeRate p lam d :=
  jointModeRate_def p lam d ▸ mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (NNReal.coe_nonneg _)
      (Finset.sum_nonneg fun _ _ ↦ modeRate_nonneg_ach _ _))

private lemma norm_add_sq_le_one_add_aux {E : Type*} [NormedAddCommGroup E] (v w : E)
    {α : ℝ} (hα : 0 < α) : ‖v + w‖ ^ 2 ≤ (1 + α) * ‖v‖ ^ 2 + (1 + α⁻¹) * ‖w‖ ^ 2 := by
  have : 0 ≤ α⁻¹ * (α * ‖v‖ - ‖w‖) ^ 2 := by positivity
  have : α⁻¹ * (α * ‖v‖ - ‖w‖) ^ 2 = α * ‖v‖ ^ 2 + α⁻¹ * ‖w‖ ^ 2 - 2 * ‖v‖ * ‖w‖ := by
    field_simp [hα.ne']; ring
  linarith [pow_le_pow_left₀ (norm_nonneg _) (norm_add_le v w) 2, add_sq ‖v‖ ‖w‖]

private lemma norm_add3_sq_le_one_add_aux {E : Type*} [NormedAddCommGroup E] (v w₁ w₂ : E)
    {α : ℝ} (hα : 0 < α) :
    ‖v + (w₁ + w₂)‖ ^ 2 ≤ (1 + α) * ‖v‖ ^ 2 + 2 * (1 + α⁻¹) * (‖w₁‖ ^ 2 + ‖w₂‖ ^ 2) := by
  linarith [norm_add_sq_le_one_add_aux v (w₁ + w₂) hα, mul_le_mul_of_nonneg_left
    (norm_add_sq_le_one_add_aux w₁ w₂ one_pos) (by positivity : 0 ≤ 1 + α⁻¹)]

private lemma dirac_prod_eq_map_prodMk {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (c : α) (ν : Measure β) [SFinite ν] : (Measure.dirac c).prod ν = ν.map (Prod.mk c) :=
  Measure.ext fun _ hs ↦ by rw [Measure.prod_apply hs, lintegral_dirac' _
    (measurable_measure_prodMk_left hs), Measure.map_apply measurable_prodMk_left hs]

private def augmentedForwardCoupling {κ ι : Type*} [Fintype κ] [MeasurableSpace κ]
    [Fintype ι] [DecidableEq ι] (p : StdSimplex ℝ≥0 κ) (μ : κ → EuclideanSpace ℝ ι)
    {R : κ → Matrix ι ι ℝ} (hR : ∀ c, (R c).PosDef) (d : κ → ι → ℝ) :
    Measure ((κ × EuclideanSpace ℝ ι) × (κ × EuclideanSpace ℝ ι)) :=
  finiteMixtureMeasure p fun c ↦
    (vectorGaussianForwardCoupling (μ c) (hR c) (d c)).map fun z ↦ ((c, z.1), (c, z.2))

private lemma isProbabilityMeasure_augmentedForwardCoupling {κ ι : Type*} [Fintype κ]
    [MeasurableSpace κ] [Fintype ι] [DecidableEq ι] (p : StdSimplex ℝ≥0 κ)
    (μ : κ → EuclideanSpace ℝ ι) {R : κ → Matrix ι ι ℝ} (hR : ∀ c, (R c).PosDef) (d : κ → ι → ℝ) :
    IsProbabilityMeasure (augmentedForwardCoupling p μ hR d) :=
  have _ : ∀ c : κ, IsProbabilityMeasure ((vectorGaussianForwardCoupling (μ c) (hR c) (d c)).map
      fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ ((c, z.1), (c, z.2))) := fun _ ↦
    (Measure.isProbabilityMeasure_map_iff (by fun_prop : Measurable fun z :
      EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ ((_, z.1), (_, z.2))).aemeasurable).mpr
      inferInstance
  isProbabilityMeasure_finiteMixtureMeasure

private lemma fst_augmentedForwardCoupling {κ ι : Type*} [Fintype κ] [MeasurableSpace κ]
    [Fintype ι] [DecidableEq ι] (p : StdSimplex ℝ≥0 κ) (μ : κ → EuclideanSpace ℝ ι)
    {R : κ → Matrix ι ι ℝ} (hR : ∀ c, (R c).PosDef) (d : κ → ι → ℝ) :
    (augmentedForwardCoupling p μ hR d).fst = augmentedSourceMeasure p μ R := by
  rw [augmentedForwardCoupling, finiteMixtureMeasure_def, Measure.fst,
    Measure.map_finset_sum' measurable_fst.aemeasurable, augmentedSourceMeasure_def]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [Measure.map_smul _ measurable_fst.aemeasurable, Measure.map_map measurable_fst (by fun_prop),
    show Prod.fst ∘ (fun z ↦ ((c, z.1), (c, z.2))) = Prod.mk c ∘ Prod.fst from rfl,
    ← Measure.map_map (by fun_prop) measurable_fst, ← Measure.fst,
    fst_vectorGaussianForwardCoupling, dirac_prod_eq_map_prodMk]

private lemma snd_augmentedForwardCoupling {κ ι : Type*} [Fintype κ] [MeasurableSpace κ]
    [Fintype ι] [DecidableEq ι] (p : StdSimplex ℝ≥0 κ) (μ : κ → EuclideanSpace ℝ ι)
    {R : κ → Matrix ι ι ℝ} (hR : ∀ c, (R c).PosDef) (d : κ → ι → ℝ) :
    (augmentedForwardCoupling p μ hR d).snd = ∑ c : κ, (p.weights c : ℝ≥0∞) •
      ((Measure.dirac c).prod (vectorGaussianForwardCoupling (μ c) (hR c) (d c)).snd) := by
  rw [augmentedForwardCoupling, finiteMixtureMeasure_def, Measure.snd,
    Measure.map_finset_sum' measurable_snd.aemeasurable]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [Measure.map_smul _ measurable_snd.aemeasurable, Measure.map_map measurable_snd (by fun_prop),
    show Prod.snd ∘ (fun z ↦ ((c, z.1), (c, z.2))) = Prod.mk c ∘ Prod.snd from rfl,
    ← Measure.map_map (by fun_prop) measurable_snd, ← Measure.snd, dirac_prod_eq_map_prodMk]

private lemma mutualInfo_augmentedForwardCoupling_le {κ ι : Type*} [Fintype κ]
    [MeasurableSpace κ] [MeasurableSingletonClass κ] [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (p : StdSimplex ℝ≥0 κ) (μ : κ → EuclideanSpace ℝ ι) {R : κ → Matrix ι ι ℝ}
    (hR : ∀ c, (R c).PosDef) {d : κ → ι → ℝ} (hd : ∀ c i, 0 < d c i) :
    let lam := fun c ↦ kltEigenvalues (hR c).isHermitian
    mutualInfo (augmentedForwardCoupling p μ hR d) ≤ ENNReal.ofReal ((Fintype.card ι : ℝ) *
      Real.log 2 * (jointModeRate p lam d + normalizedLabelRate (Fintype.card ι) p)) := by
  classical
  intro lam; let E := EuclideanSpace ℝ ι; let n := Fintype.card ι
  have _ : DiscreteMeasurableSpace κ := ⟨fun s ↦ s.toFinite.measurableSet⟩
  have _ : DiscreteMeasurableSpace (κ × κ) := ⟨fun s ↦ s.toFinite.measurableSet⟩
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr Fintype.card_pos; have hl2 := Real.log_pos one_lt_two
  let γ_c c := vectorGaussianForwardCoupling (μ c) (hR c) (d c)
  let γ_aug := augmentedForwardCoupling p μ hR d
  have _ : IsProbabilityMeasure γ_aug := isProbabilityMeasure_augmentedForwardCoupling p μ hR d
  let e : ((κ × κ) × (E × E)) ≃ᵐ ((κ × E) × (κ × E)) :=
    { toEquiv := ⟨fun q ↦ ((q.1.1, q.2.1), (q.1.2, q.2.2)),
        fun q ↦ ((q.1.1, q.2.1), (q.1.2, q.2.2)),
        fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl, fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl⟩
      measurable_toFun := by dsimp; fun_prop
      measurable_invFun := by dsimp; fun_prop }
  let ν₁ : Measure (κ × κ) := ∑ c : κ, (p.weights c : ℝ≥0∞) • Measure.dirac (c, c)
  let ν₂ : Measure (κ × κ) := (categoricalMeasure p).prod (categoricalMeasure p)
  have hν₁_sum : ν₁ = ∑ c : κ, (p.weights c : ℝ≥0∞) • Measure.dirac (c, c) := rfl
  have _ : IsProbabilityMeasure ν₁ := ⟨by
    rw [hν₁_sum, ← Measure.sum_fintype, Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
    simp only [smul_apply, smul_eq_mul, measure_univ, mul_one]
    exact_mod_cast p.total_of_fintype⟩
  let κ₁ : Kernel (κ × κ) (E × E) := ⟨fun z ↦ γ_c z.1, Measurable.of_discrete⟩
  let κ₂ : Kernel (κ × κ) (E × E) :=
    ⟨fun z ↦ (multivariateGaussian (μ z.1) (R z.1)).prod (γ_c z.2).snd, Measurable.of_discrete⟩
  have _ : IsMarkovKernel κ₁ := ⟨fun z ↦ by change IsProbabilityMeasure (γ_c z.1); infer_instance⟩
  have _ : IsMarkovKernel κ₂ := ⟨fun z ↦ by
    change IsProbabilityMeasure ((multivariateGaussian (μ z.1) (R z.1)).prod (γ_c z.2).snd)
    infer_instance⟩
  have hmap₁ : (ν₁ ⊗ₘ κ₁).map e = γ_aug := Measure.ext fun s hs ↦ by
    rw [Measure.map_apply e.measurable hs, Measure.compProd_apply (e.measurable hs), hν₁_sum,
      lintegral_finsetSum_measure]
    simp only [γ_aug, augmentedForwardCoupling, finiteMixtureMeasure_def, ← Measure.sum_fintype,
      Measure.sum_apply _ hs, tsum_fintype]
    exact Finset.sum_congr rfl fun c _ ↦ by
      rw [lintegral_smul_measure, lintegral_dirac' _ Measurable.of_discrete, smul_apply,
        smul_eq_mul, Measure.map_apply (by fun_prop) hs]; rfl
  have hmap₂ : (ν₂ ⊗ₘ κ₂).map e = γ_aug.fst.prod γ_aug.snd :=
      Measure.ext_prod fun {s} {t} hs ht ↦ by
    have hcat (f : κ → ℝ≥0∞) :
        ∫⁻ c, f c ∂categoricalMeasure p = ∑ c, (p.weights c : ℝ≥0∞) * f c := by
      rw [categoricalMeasure_def, lintegral_finsetSum_measure]
      exact Finset.sum_congr rfl fun _ _ ↦ by
        rw [lintegral_smul_measure, lintegral_dirac' _ Measurable.of_discrete, smul_eq_mul]
    rw [Measure.map_apply e.measurable (hs.prod ht), Measure.compProd_apply (e.measurable
      (hs.prod ht))]
    simp_rw [show ∀ c₁ c₂, Prod.mk (c₁, c₂) ⁻¹' (e ⁻¹' (s ×ˢ t)) =
      {x : E | (c₁, x) ∈ s} ×ˢ {y : E | (c₂, y) ∈ t} from fun _ _ ↦ by ext ⟨_, _⟩; simp [e],
      κ₂, Kernel.coe_mk, Measure.prod_prod]
    dsimp only [ν₂]
    rw [lintegral_prod_mul (f := fun c ↦ (multivariateGaussian (μ c) (R c)) {x | (c, x) ∈ s})
        (g := fun c ↦ (γ_c c).snd {y | (c, y) ∈ t})
        Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable,
      hcat, hcat, fst_augmentedForwardCoupling, augmentedSourceMeasure_apply p μ R hs,
      snd_augmentedForwardCoupling, ← Measure.sum_fintype, Measure.sum_apply _ ht, tsum_fintype]
    congr 1; exact Finset.sum_congr rfl fun c _ ↦ by
      rw [smul_apply, smul_eq_mul, dirac_prod_eq_map_prodMk, Measure.map_apply (by fun_prop) ht]
      rfl
  have hν₁_mi : klDiv ν₁ ν₂ = ENNReal.ofReal (Real.log 2 * priorEntropyBits p) := by
    let Pmat : Matrix κ κ ℝ := Matrix.of fun c₁ c₂ ↦ if c₁ = c₂ then (p.weights c₁ : ℝ) else 0
    let Kmat : Matrix κ κ ℝ := Matrix.of fun c₁ c₂ ↦ (p.weights c₁ : ℝ) * (p.weights c₂ : ℝ)
    have hP_mass c₁ c₂ : ν₁.real {(c₁, c₂)} = Pmat c₁ c₂ := by
      simp only [Measure.real, ν₁, ← Measure.sum_fintype,
        Measure.sum_apply _ (measurableSet_singleton _), tsum_fintype, smul_apply, smul_eq_mul,
        Measure.dirac_apply' _ (measurableSet_singleton _), Set.indicator_singleton,
        Pi.single_apply, Prod.mk.injEq, Pmat, Matrix.of_apply]
      by_cases h : c₁ = c₂
      · subst h; simp
      · simp only [h, ↓reduceIte]; convert ENNReal.toReal_zero
        exact Finset.sum_eq_zero fun x _ ↦ by
          split_ifs with hx <;> [exact absurd (hx.1.symm.trans hx.2) h; simp]
    have hK_mass c₁ c₂ : ν₂.real {(c₁, c₂)} = Kmat c₁ c₂ := by
      simp only [Measure.real, ν₂, ← Set.singleton_prod_singleton, Measure.prod_prod,
        categoricalMeasure_singleton, ENNReal.toReal_mul, ENNReal.coe_toReal, Kmat,
        Matrix.of_apply]
    have hPK c₁ c₂ (hK : Kmat c₁ c₂ = 0) : Pmat c₁ c₂ = 0 := by
      dsimp only [Pmat, Kmat, Matrix.of_apply] at hK ⊢
      split_ifs with h
      · subst h; exact mul_self_eq_zero.mp hK
      · rfl
    rw [Measure.klDiv_eq_ofReal_relEntropy_add_mass_correction_of_real_singleton
      ν₁ ν₂ Pmat Kmat hP_mass hK_mass hPK, probReal_univ, probReal_univ, add_sub_cancel_right,
      Matrix.relEntropy_def, priorEntropyBits_def, Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun c₁ _ ↦ ?_
    rw [Finset.sum_eq_single c₁ (fun c₂ _ hne ↦ by simp [Pmat, hne.symm]) (by simp)]
    dsimp only [Pmat, Kmat, Matrix.of_apply]
    simp only [↓reduceIte]; rw [Real.logb]
    by_cases hw : (p.weights c₁ : ℝ) = 0
    · simp [hw]
    · rw [Real.log_mul hw hw]; field_simp [hl2.ne']; ring
  have hcond_le : ∫⁻ z, klDiv (κ₁ z) (κ₂ z) ∂ν₁ ≤ ∑ c : κ, (p.weights c : ℝ≥0∞) *
      ENNReal.ofReal ((n : ℝ) * Real.log 2 * componentModeRateSum (lam c) (d c)) := by
    rw [hν₁_sum, lintegral_finsetSum_measure]; refine Finset.sum_le_sum fun c _ ↦ ?_
    rw [lintegral_smul_measure, lintegral_dirac' _ Measurable.of_discrete, smul_eq_mul]
    refine mul_le_mul_of_nonneg_left ?_ zero_le
    have hmi_c : klDiv (κ₁ (c, c)) (κ₂ (c, c)) = mutualInfo (γ_c c) := by
      change klDiv (γ_c c) ((multivariateGaussian (μ c) (R c)).prod (γ_c c).snd) = mutualInfo _
      rw [← fst_vectorGaussianForwardCoupling (μ c) (hR c) (d c), mutualInfo_def]
    exact hmi_c ▸ mutualInfo_vectorGaussianForwardCoupling (μ c) (hR c) (hd c)
  have hsum_eq : ENNReal.ofReal (Real.log 2 * priorEntropyBits p) + ∑ c : κ, (p.weights c : ℝ≥0∞) *
      ENNReal.ofReal ((n : ℝ) * Real.log 2 * componentModeRateSum (lam c) (d c)) =
      ENNReal.ofReal ((n : ℝ) * Real.log 2 *
        (jointModeRate p lam d + normalizedLabelRate n p)) := by
    have hnn c : 0 ≤ (p.weights c : ℝ) * ((n : ℝ) * Real.log 2 * componentModeRateSum (lam c)
        (d c)) := mul_nonneg (NNReal.coe_nonneg _) (mul_nonneg (mul_nonneg hn.le hl2.le)
      (componentModeRateSum_def (lam c) (d c) ▸ mul_nonneg (inv_nonneg.mpr hn.le)
        (Finset.sum_nonneg fun _ _ ↦ modeRate_nonneg_ach _ _)))
    simp_rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg _)]
    rw [← ENNReal.ofReal_sum_of_nonneg fun c _ ↦ hnn c, ← ENNReal.ofReal_add
      (mul_nonneg hl2.le (priorEntropyBits_nonneg_aux p)) (Finset.sum_nonneg fun c _ ↦ hnn c)]
    congr 1; simp_rw [componentModeRateSum_def, jointModeRate_def, normalizedLabelRate_def,
      mul_add, Finset.mul_sum]; rw [add_comm]
    exact congr_arg₂ (· + ·) (Finset.sum_congr rfl fun _ _ ↦ by field_simp [hn.ne'])
      (by field_simp [hn.ne'])
  calc mutualInfo γ_aug = klDiv ((ν₁ ⊗ₘ κ₁).map e) ((ν₂ ⊗ₘ κ₂).map e) := by
        rw [mutualInfo_def, hmap₁, hmap₂]
    _ ≤ klDiv (ν₁ ⊗ₘ κ₁) (ν₂ ⊗ₘ κ₂) := klDiv_map_le _ _ e.measurable
    _ = klDiv ν₁ ν₂ + ∫⁻ z, klDiv (κ₁ z) (κ₂ z) ∂ν₁ := TauCeti.klDiv_compProd_eq_add_lintegral
    _ ≤ ENNReal.ofReal ((n : ℝ) * Real.log 2 * (jointModeRate p lam d + normalizedLabelRate n p)) :=
        by rw [hν₁_mi, ← hsum_eq]; exact add_le_add le_rfl hcond_le

private lemma le_condERDFunction_add_of_forall {κ ι : Type*} [Fintype κ] [Fintype ι] [Nonempty ι]
    (p : StdSimplex ℝ≥0 κ) {lam : κ → ι → ℝ} (hlam : ∀ c i, 0 < lam c i) (D : ℝ) (f : ℝ≥0∞)
    (hf : ∀ d : κ → ι → ℝ, (∀ c i, 0 < d c i) → jointModeDistortion p d ≤ D →
      f ≤ ENNReal.ofReal (jointModeRate p lam d + normalizedLabelRate (Fintype.card ι) p)) :
    f ≤ condERDFunction p lam D + ENNReal.ofReal (normalizedLabelRate (Fintype.card ι) p) := by
  classical
  rcases le_or_gt D 0 with hD | hD
  · rw [condERDFunction_of_nonpos p hlam hD, top_add]; exact le_top
  let n := Fintype.card ι; have hn : (0 : ℝ) < n := Nat.cast_pos.mpr Fintype.card_pos
  let r_lbl := ENNReal.ofReal (normalizedLabelRate n p)
  have hlbl_nn : 0 ≤ normalizedLabelRate n p :=
    normalizedLabelRate_def n p ▸ div_nonneg (priorEntropyBits_nonneg_aux p) hn.le
  rw [condERDFunction_def]; refine tsub_le_iff_right.mp (le_sInf ?_)
  rintro _ ⟨D_c, ⟨hD_c_nn, hD_c_sum⟩, rfl⟩; refine tsub_le_iff_right.mpr ?_
  let R_c := ∑ c : κ, (p.weights c : ℝ≥0∞) * componentERDFunction (lam c) (D_c c)
  by_cases htop : R_c = ⊤; · change f ≤ R_c + r_lbl; rw [htop, top_add]; exact le_top
  have hle_eps (ε : ℝ) (hε : 0 < ε) : f ≤ R_c + r_lbl + ENNReal.ofReal ε := by
    have hex_c (c : κ) : ∃ d_c : ι → ℝ, (∀ i, 0 < d_c i) ∧
        (0 < p.weights c → componentModeDistortionSum d_c ≤ D_c c ∧
          ∑ i : ι, (n : ℝ≥0∞)⁻¹ * eModeRate (lam c i) (d_c i) <
            componentERDFunction (lam c) (D_c c) + ENNReal.ofReal ε) := by
      by_cases hc : 0 < p.weights c
      · have hc_ne : (p.weights c : ℝ≥0∞) ≠ 0 := by simpa [ENNReal.coe_eq_zero] using hc.ne'
        have hfin_c : componentERDFunction (lam c) (D_c c) ≠ ⊤ := fun htc ↦ htop <| top_le_iff.mp <|
          by have hle := Finset.single_le_sum (f := fun c ↦ (p.weights c : ℝ≥0∞) *
              componentERDFunction (lam c) (D_c c)) (fun _ _ ↦ zero_le) (Finset.mem_univ c)
             rwa [htc, ENNReal.mul_top hc_ne] at hle
        have hlt := ENNReal.lt_add_right hfin_c (ENNReal.ofReal_pos.mpr hε).ne'
        rw [componentERDFunction_def, sInf_lt_iff] at hlt
        rcases hlt with ⟨_, ⟨d_c, ⟨_, hd_sum⟩, rfl⟩, hd_lt⟩
        dsimp only at hd_lt; rw [← componentERDFunction_def] at hd_lt
        refine ⟨d_c, fun i ↦ ?_, fun _ ↦ ⟨hd_sum, hd_lt⟩⟩
        by_contra hle0; push Not at hle0
        have hinv : (n : ℝ≥0∞)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)
        have hle := Finset.single_le_sum (f := fun j ↦ (n : ℝ≥0∞)⁻¹ * eModeRate (lam c j) (d_c j))
          (fun _ _ ↦ zero_le) (Finset.mem_univ i)
        rw [eModeRate_of_nonpos_of_pos hle0 (hlam c i), ENNReal.mul_top hinv] at hle
        exact not_lt_of_ge (hle.trans hd_lt.le) (ENNReal.add_lt_top.mpr
          ⟨lt_top_iff_ne_top.mpr hfin_c, ENNReal.ofReal_lt_top⟩)
      · exact ⟨fun _ ↦ 1, fun _ ↦ one_pos, fun hc' ↦ absurd hc' hc⟩
    choose d hd_pos hd_spec using hex_c
    have hd_dist : jointModeDistortion p d ≤ D := by
      rw [jointModeDistortion_def, Finset.mul_sum]; refine (Finset.sum_le_sum fun c _ ↦ ?_).trans
        hD_c_sum
      by_cases hc : 0 < p.weights c
      · have h1 := mul_le_mul_of_nonneg_left (hd_spec c hc).1 (p.weights c).coe_nonneg
        rw [componentModeDistortionSum_def] at h1; exact le_trans (le_of_eq (by ring)) h1
      · simp [show (p.weights c : ℝ) = 0 by simpa [pos_iff_ne_zero] using hc]
    have hrate_enn : ENNReal.ofReal (jointModeRate p lam d) ≤ R_c + ENNReal.ofReal ε := by
      rw [ofReal_jointModeRate_ach]
      refine (Finset.sum_le_sum fun c _ ↦ ?_).trans_eq (show ∑ c : κ, ((p.weights c : ℝ≥0∞) *
          componentERDFunction (lam c) (D_c c) + (p.weights c : ℝ≥0∞) * ENNReal.ofReal ε) =
          R_c + ENNReal.ofReal ε from by rw [Finset.sum_add_distrib, ← Finset.sum_mul,
            show (∑ c : κ, (p.weights c : ℝ≥0∞)) = 1 from by exact_mod_cast p.total_of_fintype,
            one_mul])
      by_cases hc : 0 < p.weights c
      · rw [← mul_add, ofReal_componentModeRateSum_ach (lam c) (hd_pos c)]
        exact mul_le_mul_of_nonneg_left (hd_spec c hc).2.le zero_le
      · simp [show p.weights c = 0 from le_antisymm (not_lt.mp hc) zero_le]
    have hf_d := hf d hd_pos hd_dist
    rw [ENNReal.ofReal_add (jointModeRate_nonneg_aux p lam d) hlbl_nn] at hf_d
    exact hf_d.trans ((add_le_add hrate_enn le_rfl).trans_eq (by ring))
  have hfin_f : f ≠ ∞ := ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr
    ⟨htop, ENNReal.ofReal_ne_top⟩, ENNReal.ofReal_ne_top⟩) (hle_eps 1 zero_lt_one)
  have hfin_r : R_c + r_lbl ≠ ∞ := ENNReal.add_ne_top.mpr ⟨htop, ENNReal.ofReal_ne_top⟩
  rw [← ENNReal.ofReal_toReal hfin_f, ← ENNReal.ofReal_toReal hfin_r]
  refine ENNReal.ofReal_le_ofReal (le_of_forall_pos_le_add fun ε hε ↦ ?_)
  have h1 := (ENNReal.toReal_le_toReal hfin_f
    (ENNReal.add_ne_top.mpr ⟨hfin_r, ENNReal.ofReal_ne_top⟩)).mpr (hle_eps ε hε)
  rwa [ENNReal.toReal_add hfin_r ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hε.le] at h1

private lemma integral_sq_sub_augmentedForwardCoupling_le {κ ι : Type*} [Fintype κ]
    [MeasurableSpace κ] [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (p : StdSimplex ℝ≥0 κ) (μ : κ → EuclideanSpace ℝ ι) {R : κ → Matrix ι ι ℝ}
    (hR : ∀ c, (R c).PosDef) {d : κ → ι → ℝ} (hd_pos : ∀ c i, 0 < d c i) :
    ∫ w : (κ × EuclideanSpace ℝ ι) × (κ × EuclideanSpace ℝ ι), ‖w.1.2 - w.2.2‖ ^ 2
        ∂(augmentedForwardCoupling p μ hR d) ≤ (Fintype.card ι : ℝ) * jointModeDistortion p d := by
  let E := EuclideanSpace ℝ ι
  have hn : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hint : Integrable (fun w : (κ × E) × (κ × E) ↦ ‖w.1.2 - w.2.2‖ ^ 2)
      (augmentedForwardCoupling p μ hR d) := by
    rw [augmentedForwardCoupling, integrable_finiteMixtureMeasure_iff]; intro c _
    rw [integrable_map_measure (by fun_prop) (by fun_prop)]
    have hdiff := ((IsGaussian.memLp_two_id (μ := multivariateGaussian (μ c)
      (R c))).comp_measurePreserving ⟨measurable_fst, by rw [← Measure.fst,
        fst_vectorGaussianForwardCoupling]⟩).sub (memLp_snd_vectorGaussianForwardCoupling
          (μ c) (hR c) (d c))
    exact (memLp_two_iff_integrable_sq_norm hdiff.aestronglyMeasurable).mp hdiff
  rw [augmentedForwardCoupling, integral_finiteMixtureMeasure hint]
  calc ∑ c : κ, (p.weights c : ℝ) • ∫ w : (κ × E) × (κ × E), ‖w.1.2 - w.2.2‖ ^ 2
        ∂((vectorGaussianForwardCoupling (μ c) (hR c) (d c)).map fun z : E × E ↦
          ((c, z.1), (c, z.2)))
      ≤ ∑ c : κ, (p.weights c : ℝ) * ∑ i : ι, d c i := Finset.sum_le_sum fun c _ ↦
        mul_le_mul_of_nonneg_left (by rw [integral_map (by fun_prop) (by fun_prop)]; exact
          integral_sq_sub_vectorGaussianForwardCoupling_le (μ c) (hR c) fun i ↦ (hd_pos c i).le)
          (NNReal.coe_nonneg _)
    _ = (Fintype.card ι : ℝ) * jointModeDistortion p d := by
        rw [jointModeDistortion_def]; field_simp [hn.ne']

/-- **Unaugmented Gaussian-mixture operational achievability**: any positive per-eigenmode
distortion table `d` satisfying
`jointModeDistortion p d ≤ D` makes rate `jointModeRate p lam d + normalizedLabelRate n p`
operationally achievable on `multivariateGaussianMixtureMeasure p μ R`. -/
theorem isAchievableEuclideanRDRate_mix_of_jointModeDistortion_le {κ ι : Type*}
    [Fintype κ] [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (p : StdSimplex ℝ≥0 κ) (μ : κ → EuclideanSpace ℝ ι) {R : κ → Matrix ι ι ℝ}
    (hR : ∀ c, (R c).PosDef) {D : ℝ} {d : κ → ι → ℝ}
    (hd_pos : ∀ c i, 0 < d c i) (hd_dist : jointModeDistortion p d ≤ D) :
    let lam := fun c ↦ kltEigenvalues (hR c).isHermitian
    IsAchievableEuclideanRDRate (multivariateGaussianMixtureMeasure p μ R) D
      (jointModeRate p lam d + normalizedLabelRate (Fintype.card ι) p) := by
  intro lam; let _ : MeasurableSpace κ := ⊤
  have _ : MeasurableSingletonClass κ := ⟨fun _ ↦ trivial⟩
  let E := EuclideanSpace ℝ ι; let n := Fintype.card ι
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr Fintype.card_pos
  let γ_aug := augmentedForwardCoupling p μ hR d
  have _ : IsProbabilityMeasure γ_aug := isProbabilityMeasure_augmentedForwardCoupling p μ hR d
  let γ_mix : Measure (E × E) := γ_aug.map (Prod.map Prod.snd Prod.snd)
  have hm : Measurable (Prod.map (Prod.snd : κ × E → E) (Prod.snd : κ × E → E)) := by fun_prop
  have _ : IsProbabilityMeasure γ_mix :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  have hfst : γ_mix.fst = multivariateGaussianMixtureMeasure p μ R := by
    rw [Measure.fst, Measure.map_map measurable_fst hm]; change γ_aug.map (Prod.snd ∘ Prod.fst) = _
    rw [← Measure.map_map measurable_snd measurable_fst, ← Measure.fst,
      fst_augmentedForwardCoupling, ← Measure.snd, snd_augmentedSourceMeasure]
  have hsnd : MemLp Prod.snd 2 γ_mix := (memLp_map_measure_iff measurable_snd.aestronglyMeasurable
    hm.aemeasurable).mpr <| by
      change MemLp (fun w : (κ × E) × (κ × E) ↦ w.2.2) 2 γ_aug
      dsimp only [γ_aug]; rw [augmentedForwardCoupling]
      exact memLp_finiteMixtureMeasure fun c _ ↦ (memLp_map_measure_iff
        (measurable_snd.comp measurable_snd).aestronglyMeasurable
        (by fun_prop)).mpr (memLp_snd_vectorGaussianForwardCoupling _ _ _)
  have hmse : ∫ z : E × E, ‖z.1 - z.2‖ ^ 2 ∂γ_mix ≤ (Module.finrank ℝ E : ℝ) * D := by
    rw [show ∫ z : E × E, ‖z.1 - z.2‖ ^ 2 ∂γ_mix = ∫ w : (κ × E) × (κ × E),
      ‖w.1.2 - w.2.2‖ ^ 2 ∂γ_aug from integral_map hm.aemeasurable (by fun_prop),
      finrank_euclideanSpace]
    exact (integral_sq_sub_augmentedForwardCoupling_le p μ hR hd_pos).trans
      (mul_le_mul_of_nonneg_left hd_dist hn.le)
  have hmi : mutualInfo γ_mix ≤ ENNReal.ofReal ((Module.finrank ℝ E : ℝ) * Real.log 2 *
      (jointModeRate p lam d + normalizedLabelRate n p)) := by
    rw [finrank_euclideanSpace]; exact (mutualInfo_map_prodMap_le γ_aug measurable_snd
      measurable_snd).trans (mutualInfo_augmentedForwardCoupling_le p μ hR hd_pos)
  exact isAchievableEuclideanRDRate_of_coupling (memLp_id_multivariateGaussianMixtureMeasure p μ R
    ENNReal.ofNat_ne_top) (by rw [finrank_euclideanSpace]; exact Fintype.card_pos) hfst hsnd
    (normalizedLabelRate_def n p ▸ add_nonneg (jointModeRate_nonneg_aux p lam d)
      (div_nonneg (priorEntropyBits_nonneg_aux p) hn.le)) hmse hmi

/-- Upper bound `operationalEuclideanRD (multivariateGaussianMixtureMeasure p μ R) D ≤
ENNReal.ofReal (jointModeRate p lam d + normalizedLabelRate n p)` for positive feasible `d`. -/
theorem operationalEuclideanRD_mix_le_of_jointModeDistortion_le {κ ι : Type*}
    [Fintype κ] [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (p : StdSimplex ℝ≥0 κ) (μ : κ → EuclideanSpace ℝ ι) {R : κ → Matrix ι ι ℝ}
    (hR : ∀ c, (R c).PosDef) {D : ℝ} {d : κ → ι → ℝ} (hd_pos : ∀ c i, 0 < d c i)
    (hd_dist : jointModeDistortion p d ≤ D) :
    operationalEuclideanRD (multivariateGaussianMixtureMeasure p μ R) D ≤ ENNReal.ofReal
      (jointModeRate p (fun c ↦ kltEigenvalues (hR c).isHermitian) d +
        normalizedLabelRate (Fintype.card ι) p) :=
  operationalEuclideanRD_le_of_isAchievableEuclideanRDRate
    (isAchievableEuclideanRDRate_mix_of_jointModeDistortion_le p μ hR hd_pos hd_dist)

/-- **Unaugmented Gaussian-mixture operational upper bound**:
$R^\star(D) \le R_{\mathrm{cond}}(D) + H(C)/n$ for every distortion threshold `D : ℝ`. -/
theorem operationalEuclideanRD_mix_le_condERDFunction_add_labelRate {κ ι : Type*}
    [Fintype κ] [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (p : StdSimplex ℝ≥0 κ) (μ : κ → EuclideanSpace ℝ ι) {R : κ → Matrix ι ι ℝ}
    (hR : ∀ c, (R c).PosDef) (D : ℝ) :
    operationalEuclideanRD (multivariateGaussianMixtureMeasure p μ R) D ≤ condERDFunction p
      (fun c ↦ kltEigenvalues (hR c).isHermitian) D +
      ENNReal.ofReal (normalizedLabelRate (Fintype.card ι) p) :=
  le_condERDFunction_add_of_forall p (lam := fun c ↦ kltEigenvalues (hR c).isHermitian)
    (fun c i ↦ kltEigenvalues_pos_ach (hR c) i) D _ fun _ hd_pos hd_dist ↦
      operationalEuclideanRD_mix_le_of_jointModeDistortion_le p μ hR hd_pos hd_dist

private lemma exists_finite_cell_quantizer_mix {κ E : Type*} [Finite κ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {P_c Q_c : κ → Measure E}
    [∀ c, IsProbabilityMeasure (P_c c)] [∀ c, IsProbabilityMeasure (Q_c c)]
    (h2P : ∀ c, MemLp id 2 (P_c c)) (h2Q : ∀ c, MemLp id 2 (Q_c c)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (k : ℕ) (q : E → Fin (k + 1)) (rep : Fin (k + 1) → E), Measurable q ∧
      (∀ x : E, rep (q x) = 0 ∨ ‖x - rep (q x)‖ < 1) ∧
      (∀ c : κ, ∫ x, ‖x - rep (q x)‖ ^ 2 ∂(P_c c) < δ) ∧
      (∀ c : κ, ∫ y, ‖y - rep (q y)‖ ^ 2 ∂(Q_c c) < δ) := by
  classical
  let _ := Fintype.ofFinite κ; let s (r : ℕ) : Set E := (Metric.closedBall 0 r)ᶜ
  have hs_m r : MeasurableSet (s r) := measurableSet_closedBall.compl
  have htail (ν : κ → Measure E) [∀ c, IsProbabilityMeasure (ν c)] (h2 : ∀ c, MemLp id 2 (ν c)) :
      (∀ c, Integrable (fun x : E ↦ ‖x‖ ^ 2) (ν c)) ∧
        ∃ r₀ : κ → ℕ, ∀ c, ∀ B ≥ r₀ c, ∫ x in s B, ‖x‖ ^ 2 ∂(ν c) < δ / 2 := by
    have hx c := (memLp_two_iff_integrable_sq_norm measurable_id.aestronglyMeasurable).mp (h2 c)
    choose r₀ hr₀ using fun c ↦ ((tendsto_order.1 (by
      simpa [show (⋂ r : ℕ, s r) = ∅ by ext x; simpa [s] using ⟨⌈‖x‖⌉₊, Nat.le_ceil ‖x‖⟩]
        using Antitone.tendsto_setIntegral hs_m (fun _ _ hab _ hm hb ↦ hm
          (Metric.closedBall_subset_closedBall (by exact_mod_cast hab) hb)) (hx c).integrableOn :
          Tendsto (fun r : ℕ ↦ ∫ x in s r, ‖x‖ ^ 2 ∂(ν c)) atTop (𝓝 0))).2
      (δ / 2) (by positivity)).exists_forall_of_atTop
    exact ⟨hx, r₀, hr₀⟩
  obtain ⟨hx2P, rP, hrP⟩ := htail P_c h2P; obtain ⟨hx2Q, rQ, hrQ⟩ := htail Q_c h2Q
  let B := max (Finset.univ.sup rP) (Finset.univ.sup rQ); let rR := min (1 / 2) (Real.sqrt (δ / 2))
  have hrR_pos : 0 < rR := lt_min (by norm_num) (Real.sqrt_pos.mpr (by positivity))
  have hrR_sq : rR ^ 2 ≤ δ / 2 :=
    (pow_le_pow_left₀ hrR_pos.le (min_le_right _ _) 2).trans_eq (Real.sq_sqrt (by positivity))
  obtain ⟨t, ht_cov⟩ := (isCompact_closedBall (0 : E) B).elim_finite_subcover
    (fun c : E ↦ Metric.ball c rR) (fun _ ↦ Metric.isOpen_ball)
    fun x _ ↦ Set.mem_iUnion.mpr ⟨x, Metric.mem_ball_self hrR_pos⟩
  let k := t.card; let e : Fin k ≃ t := t.equivFin.symm
  let Cset : Fin (k + 1) → Set E := Fin.lastCases Set.univ fun j ↦ Metric.ball (e j).1 rR
  let rep : Fin (k + 1) → E := Fin.lastCases 0 fun j ↦ (e j).1; let A := disjointed Cset
  have hC_m a : MeasurableSet (Cset a) := by
    induction a using Fin.lastCases <;> simp [Cset, Metric.isOpen_ball.measurableSet]
  have hA_m a : MeasurableSet (A a) := disjointedRec (fun _ j h ↦ h.diff (hC_m j)) (hC_m a)
  have hA_last : A (Fin.last k) ⊆ s B := fun x hx hxB ↦ by
    rcases Set.mem_iUnion₂.mp (ht_cov (by simpa [s] using hxB)) with ⟨c, hct, hxc⟩
    let j : Fin k := e.symm ⟨c, hct⟩; dsimp only [A] at hx; rw [disjointed_eq_inter_compl] at hx
    exact (Set.mem_iInter₂.mp hx.2 j.castSucc (Fin.castSucc_lt_last j))
      (by simpa [Cset, j] using hxc)
  have hA_u : (⋃ a : Fin (k + 1), A a) = Set.univ := by
    rw [iUnion_disjointed]; exact Set.eq_univ_of_univ_subset
      ((by simp [Cset] : Cset (Fin.last k) = Set.univ) ▸ Set.subset_iUnion Cset (Fin.last k))
  let q x := Classical.choose (Set.mem_iUnion.mp (hA_u ▸ Set.mem_univ x))
  have hq_mem x : x ∈ A (q x) := Classical.choose_spec (Set.mem_iUnion.mp (hA_u ▸ Set.mem_univ x))
  have hq_m : Measurable q := fun U _ ↦ by
    rw [show q ⁻¹' U = ⋃ a ∈ U, A a by
      ext x; refine ⟨fun hx ↦ Set.mem_iUnion₂.mpr ⟨q x, hx, hq_mem x⟩, fun hx ↦ ?_⟩
      rcases Set.mem_iUnion₂.mp hx with ⟨a, haU, hxa⟩
      rwa [Set.mem_preimage, (by_contra fun hne ↦
        (disjoint_disjointed Cset hne).le_bot ⟨hq_mem x, hxa⟩ : q x = a)]]
    exact MeasurableSet.biUnion (Set.to_countable U) fun a _ ↦ hA_m a
  have hcell x : (rep (q x) = 0 ∧ x ∈ s B) ∨ ‖x - rep (q x)‖ < rR := by
    induction ha : q x using Fin.lastCases with
    | last => exact Or.inl ⟨by simp [rep, Fin.lastCases_last], hA_last (ha ▸ hq_mem x)⟩
    | cast j => right; simpa [rep, Cset, Fin.lastCases_castSucc, dist_eq_norm] using
      disjointed_subset Cset j.castSucc (ha ▸ hq_mem x)
  have herr_comp {ν : Measure E} [IsProbabilityMeasure ν] (hx2 : Integrable (fun x ↦ ‖x‖ ^ 2) ν)
      (ht : ∫ x in s B, ‖x‖ ^ 2 ∂ν < δ / 2) : ∫ x, ‖x - rep (q x)‖ ^ 2 ∂ν < δ := by
    have hpt x : ‖x - rep (q x)‖ ^ 2 ≤ rR ^ 2 + (s B).indicator (fun z ↦ ‖z‖ ^ 2) x := by
      rcases hcell x with ⟨h0, hxB⟩ | hlt
      · rw [h0, sub_zero, Set.indicator_of_mem hxB]; linarith [sq_nonneg rR]
      · linarith [pow_le_pow_left₀ (norm_nonneg _) hlt.le 2,
          Set.indicator_nonneg (s := s B) (fun (z : E) _ ↦ sq_nonneg ‖z‖) x]
    have hdom : Integrable (fun x : E ↦ rR ^ 2 + (s B).indicator (fun z ↦ ‖z‖ ^ 2) x) ν :=
      (integrable_const _).add (hx2.indicator (hs_m B))
    have hm := integral_mono (hdom.mono' (((measurable_id.sub ((Measurable.of_discrete).comp
      hq_m)).norm).pow_const 2).aestronglyMeasurable (ae_of_all _ fun x ↦
        (Real.norm_of_nonneg (sq_nonneg _)).symm ▸ hpt x)) hdom hpt
    rw [integral_add (integrable_const _) (hx2.indicator (hs_m B)), integral_const,
      probReal_univ, one_smul, integral_indicator (hs_m B)] at hm
    change ∫ x, ‖x - rep (q x)‖ ^ 2 ∂ν ≤ rR ^ 2 + ∫ x in s B, ‖x‖ ^ 2 ∂ν at hm
    linarith [hrR_sq, ht, hm]
  exact ⟨k, q, rep, hq_m, fun x ↦ (hcell x).imp And.left fun h ↦ h.trans_le
    ((min_le_left _ _).trans (by norm_num)), fun c ↦ herr_comp (hx2P c) (hrP c B (le_trans
      (Finset.le_sup (Finset.mem_univ c)) (le_max_left _ _))), fun c ↦ herr_comp (hx2Q c)
      (hrQ c B (le_trans (Finset.le_sup (Finset.mem_univ c)) (le_max_right _ _)))⟩

private lemma isAchievablePrismQuantRDRate_of_forall_add {κ ι : Type*} [Fintype κ]
    [MeasurableSpace κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
    {p : StdSimplex ℝ≥0 κ} {μ : κ → EuclideanSpace ℝ ι} {R : κ → Matrix ι ι ℝ} {D rate : ℝ}
    (hrate0 : 0 ≤ rate) (h : ∀ k : ℕ, ∃ (Mk : ℕ → ℕ)
      (Ck : ∀ m, AugmentedLossyBlockCode κ (EuclideanSpace ℝ ι) m (Mk m)),
      (∀ m, 1 ≤ m → 1 ≤ Mk m) ∧ (∀ᶠ m in atTop,
        Real.logb 2 (Mk m) / ((m : ℝ) * (Fintype.card ι : ℝ)) ≤ rate + 1 / ((k : ℝ) + 1)) ∧
      (∀ᶠ m in atTop, augmentedBlockMSE p μ R (Ck m) ≤ D + 1 / ((k : ℝ) + 1)) ∧
      (∀ᶠ m in atTop, augmentedBlockLabelError p μ R (Ck m) ≤ 1 / ((k : ℝ) + 1))) :
    IsAchievablePrismQuantRDRate p μ R D rate := by
  classical
  choose Mk Ck hM hr hd hl using h
  choose n0 hn0 using fun k ↦ eventually_atTop.mp ((hr k).and ((hd k).and (hl k)))
  let N : ℕ → ℕ := Nat.rec (n0 0) fun k prev ↦ max (prev + 1) (n0 (k + 1))
  have hN_ge k : n0 k ≤ N k := by cases k <;> [exact le_rfl; exact le_max_right _ _]
  have hN_strict : StrictMono N := strictMono_nat_of_lt_succ fun k ↦
    Nat.lt_of_lt_of_le (Nat.lt_succ_self (N k)) (le_max_left _ _)
  have h_ex m : ∃ k, m < N k := ⟨m + 1, (Nat.lt_succ_self m).trans_le (hN_strict.id_le _)⟩
  let idx m := @Nat.find (fun k ↦ m < N k) (Classical.decPred _) (h_ex m) - 1
  have hidx m (hm0 : N 0 ≤ m) : N (idx m) ≤ m ∧ ∀ k, N k ≤ m → k ≤ idx m := by
    have hs := @Nat.find_spec (fun k ↦ m < N k) (Classical.decPred _) (h_ex m)
    have hpos : 0 < @Nat.find (fun k ↦ m < N k) (Classical.decPred _) (h_ex m) :=
      Nat.pos_of_ne_zero fun h0 ↦ (not_lt_of_ge hm0) (h0 ▸ hs)
    refine ⟨not_lt.mp (@Nat.find_min (fun k ↦ m < N k) (Classical.decPred _) (h_ex m) (idx m)
      (Nat.sub_lt hpos Nat.zero_lt_one)), fun k hk ↦ not_lt.mp fun hlt ↦ not_lt_of_ge hk ?_⟩
    exact (by dsimp only [idx]; rwa [Nat.sub_add_cancel hpos] : m < N (idx m + 1)).trans_le
      (hN_strict.monotone hlt)
  rw [isAchievablePrismQuantRDRate_iff]
  refine ⟨hrate0, fun m ↦ Mk (idx m) m, fun m ↦ Ck (idx m) m, fun m hm ↦ hM (idx m) m hm,
    fun ε hε ↦ ?_, fun ε hε ↦ ?_, fun ε hε ↦ ?_⟩
  all_goals
    obtain ⟨K, hK⟩ := exists_nat_one_div_lt hε
    refine eventually_atTop.mpr ⟨max (N 0) (N K), fun m hm ↦ ?_⟩
    obtain ⟨hN_le, hmax⟩ := hidx m ((le_max_left _ _).trans hm)
    have hinv : (1 : ℝ) / ((Nat.cast (idx m) : ℝ) + 1) ≤ 1 / ((K : ℝ) + 1) := by
      gcongr; exact Nat.cast_le.mpr (hmax K ((le_max_right _ _).trans hm))
    have hb := hn0 (idx m) m ((hN_ge (idx m)).trans hN_le)
  · exact hb.1.trans (by linarith)
  · exact hb.2.1.trans (by linarith)
  · exact hb.2.2.trans (by linarith)

private lemma integrable_quant_err_sq {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] {k : ℕ} {q : E → Fin (k + 1)}
    {rep : Fin (k + 1) → E} (hq : Measurable q)
    (hrep : ∀ x : E, rep (q x) = 0 ∨ ‖x - rep (q x)‖ < 1) {ν : Measure E}
    [IsProbabilityMeasure ν] (h2ν : MemLp id 2 ν) :
    Integrable (fun x : E ↦ ‖x - rep (q x)‖ ^ 2) ν := by
  refine ((integrable_const 1).add ((memLp_two_iff_integrable_sq_norm
    h2ν.aestronglyMeasurable).mp h2ν)).mono' (((measurable_id.sub
    ((Measurable.of_discrete).comp hq)).norm).pow_const 2).aestronglyMeasurable
    (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), Pi.add_apply]; dsimp only [id]
  rcases hrep x with h0 | hlt; · rw [h0, sub_zero]; linarith
  · nlinarith [norm_nonneg (x - rep (q x)), sq_nonneg ‖x‖]

private def liftedAugCode {κ E : Type*} [Finite κ] [MeasurableSpace κ]
    [MeasurableSingletonClass κ] [MeasurableSpace E] {k m M : ℕ} (q : E → Fin (k + 1))
    (rep : Fin (k + 1) → E) (hq : Measurable q)
    (Cd : RateDistortionCode (κ × Fin (k + 1)) (κ × Fin (k + 1)) m M) :
    AugmentedLossyBlockCode κ E m M where
  encoder z := Cd.encoder fun t ↦ ((z t).1, q (z t).2)
  labelDecoder idx t := (Cd.decoder idx t).1; vecDecoder idx t := rep (Cd.decoder idx t).2
  measurable_encoder := by
    classical
    have _ : DiscreteMeasurableSpace κ := ⟨fun s ↦ s.toFinite.measurableSet⟩
    have _ : DiscreteMeasurableSpace (Fin m → κ × Fin (k + 1)) := ⟨fun s ↦ s.toFinite.measurableSet⟩
    exact (Measurable.of_discrete).comp (measurable_pi_iff.mpr fun t ↦
      (measurable_fst.prodMk (hq.comp measurable_snd)).comp (measurable_pi_apply t))

private lemma augSource_quantErr_lt {κ ι : Type*} [Fintype κ] [MeasurableSpace κ]
    [Fintype ι] [DecidableEq ι] (p : StdSimplex ℝ≥0 κ) (μ : κ → EuclideanSpace ℝ ι)
    (R : κ → Matrix ι ι ℝ) {k : ℕ} {q : EuclideanSpace ℝ ι → Fin (k + 1)}
    {rep : Fin (k + 1) → EuclideanSpace ℝ ι} (hq : Measurable q)
    (hrep : ∀ x, rep (q x) = 0 ∨ ‖x - rep (q x)‖ < 1) {δ : ℝ}
    (herrP : ∀ c, ∫ x, ‖x - rep (q x)‖ ^ 2 ∂(multivariateGaussian (μ c) (R c)) < δ) :
    Integrable (fun w : κ × EuclideanSpace ℝ ι ↦ ‖w.2 - rep (q w.2)‖ ^ 2)
        (augmentedSourceMeasure p μ R) ∧
      ∫ w : κ × EuclideanSpace ℝ ι, ‖w.2 - rep (q w.2)‖ ^ 2 ∂(augmentedSourceMeasure p μ R) <
        δ := by
  let E := EuclideanSpace ℝ ι; have hm_mk c : Measurable (Prod.mk c : E → κ × E) := by fun_prop
  have hq_w : Measurable fun w : κ × E ↦ ‖w.2 - rep (q w.2)‖ ^ 2 :=
    ((measurable_snd.sub ((Measurable.of_discrete).comp (hq.comp measurable_snd))).norm).pow_const 2
  have hint : Integrable (fun w : κ × E ↦ ‖w.2 - rep (q w.2)‖ ^ 2) (finiteMixtureMeasure p fun c ↦
      (Measure.dirac c).prod (multivariateGaussian (μ c) (R c))) :=
    integrable_finiteMixtureMeasure_iff.mpr fun c _ ↦ by
      rw [dirac_prod_eq_map_prodMk, integrable_map_measure hq_w.aestronglyMeasurable
        (hm_mk c).aemeasurable]; exact integrable_quant_err_sq hq hrep IsGaussian.memLp_two_id
  refine ⟨by rwa [augmentedSourceMeasure_def, ← finiteMixtureMeasure_def], ?_⟩
  rw [augmentedSourceMeasure_def, ← finiteMixtureMeasure_def, integral_finiteMixtureMeasure hint]
  obtain ⟨c₀, hc₀⟩ := p.support_weights_nonempty
  have hint_c c : ∫ w : κ × E, ‖w.2 - rep (q w.2)‖ ^ 2
      ∂((Measure.dirac c).prod (multivariateGaussian (μ c) (R c))) =
      ∫ x, ‖x - rep (q x)‖ ^ 2 ∂(multivariateGaussian (μ c) (R c)) := by
    rw [dirac_prod_eq_map_prodMk, integral_map (hm_mk c).aemeasurable
      (hq_w.aestronglyMeasurable (μ := (multivariateGaussian (μ c) (R c)).map (Prod.mk c)))]
  simp_rw [smul_eq_mul, hint_c]
  exact (Finset.sum_lt_sum (fun c _ ↦ mul_le_mul_of_nonneg_left (herrP c).le (NNReal.coe_nonneg _))
    ⟨c₀, Finset.mem_univ c₀, mul_lt_mul_of_pos_left (herrP c₀) (NNReal.coe_pos.mpr
      (pos_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hc₀)))⟩).trans_eq
    (by rw [← Finset.sum_mul, p.sum_coe_weights, one_mul])

private lemma integral_discBlock_eq {κ E : Type*} [Finite κ] [MeasurableSpace κ]
    [MeasurableSingletonClass κ] [MeasurableSpace E] (P_aug : Measure (κ × E))
    [IsProbabilityMeasure P_aug] {k m M : ℕ} {q : E → Fin (k + 1)} (hq : Measurable q)
    (dDisc : (κ × Fin (k + 1)) → (κ × Fin (k + 1)) → ℝ)
    (Cd : RateDistortionCode (κ × Fin (k + 1)) (κ × Fin (k + 1)) m M) :
    ∫ z : Fin m → κ × E, (∑ t : Fin m, dDisc ((z t).1, q (z t).2)
        (Cd.decoder (Cd.encoder fun s ↦ ((z s).1, q (z s).2)) t)) / (m : ℝ)
      ∂(Measure.pi fun _ : Fin m ↦ P_aug) =
      avgBlockDistortion (P_aug.map fun w : κ × E ↦ (w.1, q w.2)) dDisc Cd := by
  classical
  let A := κ × Fin (k + 1)
  have _ : DiscreteMeasurableSpace (Fin m → A) := ⟨fun s ↦ s.toFinite.measurableSet⟩
  have hqP : Measurable fun w : κ × E ↦ (w.1, q w.2) :=
    measurable_fst.prodMk (hq.comp measurable_snd)
  have _ : IsProbabilityMeasure (P_aug.map fun w : κ × E ↦ (w.1, q w.2)) :=
    (Measure.isProbabilityMeasure_map_iff hqP.aemeasurable).mpr inferInstance
  rw [avgBlockDistortion_def, ← Measure.pi_map_pi fun _ ↦ hqP.aemeasurable,
    integral_map (by fun_prop) (Measurable.of_discrete (f := fun a : Fin m → A ↦
      (∑ t : Fin m, dDisc (a t) (Cd.decoder (Cd.encoder a) t)) / (m : ℝ))).aestronglyMeasurable]

private lemma integrable_comp_finite {Ω A : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] [Finite A] [Nonempty A] [MeasurableSpace A]
    [DiscreteMeasurableSpace A] (f : A → ℝ) {g : Ω → A} (hg : Measurable g) :
    Integrable (fun x ↦ f (g x)) μ :=
  let _ := Fintype.ofFinite A
  Integrable.of_bound (Measurable.of_discrete.comp hg).aestronglyMeasurable
    (Finset.univ.sup' Finset.univ_nonempty fun a ↦ |f a|)
    (ae_of_all _ fun x ↦ Finset.le_sup' (fun a ↦ |f a|) (Finset.mem_univ (g x)))

private lemma liftedCode_mse_and_labelError_le {κ ι : Type*} [Fintype κ] [MeasurableSpace κ]
    [MeasurableSingletonClass κ] [DecidableEq κ] [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (p : StdSimplex ℝ≥0 κ) (μ : κ → EuclideanSpace ℝ ι) (R : κ → Matrix ι ι ℝ)
    {k : ℕ} {q : EuclideanSpace ℝ ι → Fin (k + 1)} {rep : Fin (k + 1) → EuclideanSpace ℝ ι}
    (hq : Measurable q) {m M : ℕ} (hm1 : 1 ≤ m)
    (Cd : RateDistortionCode (κ × Fin (k + 1)) (κ × Fin (k + 1)) m M)
    {D η α δ : ℝ} (hD : 0 ≤ D) (hη : 0 < η) (hη_le : η ≤ 1) (hα : 0 < α) (hα_half : α ≤ 1 / 2)
    (hα_eta : α ≤ η / (6 * (D + 1))) (hδ_eq : (1 + α⁻¹) * δ = η / 20)
    (hPaug : Integrable (fun w : κ × EuclideanSpace ℝ ι ↦ ‖w.2 - rep (q w.2)‖ ^ 2)
        (augmentedSourceMeasure p μ R) ∧
      ∫ w : κ × EuclideanSpace ℝ ι, ‖w.2 - rep (q w.2)‖ ^ 2 ∂(augmentedSourceMeasure p μ R) < δ)
    (hm_dist : avgBlockDistortion ((augmentedSourceMeasure p μ R).map fun w ↦ (w.1, q w.2))
      (fun a b ↦ (if b.1 = a.1 then 0 else (D + 1) / (η / 2)) +
        ‖rep a.2 - rep b.2‖ ^ 2 / (Fintype.card ι : ℝ)) Cd ≤ D + (11 / 30 : ℝ) * η + η / 10) :
    augmentedBlockMSE p μ R (liftedAugCode q rep hq Cd) ≤ D + η ∧
      augmentedBlockLabelError p μ R (liftedAugCode q rep hq Cd) ≤ η := by
  obtain ⟨c₀, _⟩ := p.support_weights_nonempty; let E := EuclideanSpace ℝ ι
  let n := Fintype.card ι; let A := κ × Fin (k + 1)
  have _ : Nonempty A := ⟨(c₀, 0)⟩; have _ : Nonempty (Fin m → A) := ⟨fun _ ↦ (c₀, 0)⟩
  have _ : DiscreteMeasurableSpace κ := ⟨fun s ↦ s.toFinite.measurableSet⟩
  have _ : DiscreteMeasurableSpace A := ⟨fun s ↦ s.toFinite.measurableSet⟩
  have _ : DiscreteMeasurableSpace (Fin m → A) := ⟨fun s ↦ s.toFinite.measurableSet⟩
  have _ : DiscreteMeasurableSpace (κ × κ) := ⟨fun s ↦ s.toFinite.measurableSet⟩
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr Fintype.card_pos
  have h1n : (1 : ℝ) ≤ n := by exact_mod_cast Fintype.card_pos
  have hm : (0 : ℝ) < m := by exact_mod_cast hm1
  let P_aug := augmentedSourceMeasure p μ R; let Pm := Measure.pi fun _ : Fin m ↦ P_aug
  let qP : κ × E → A := fun w ↦ (w.1, q w.2); let qB : (Fin m → κ × E) → _ := fun z t ↦ qP (z t)
  let P_disc := P_aug.map qP
  have hqB : Measurable qB := measurable_pi_iff.mpr fun t ↦
    (measurable_fst.prodMk (hq.comp measurable_snd)).comp (measurable_pi_apply t)
  let C_lbl := (D + 1) / (η / 2); have hClbl : 0 < C_lbl := by positivity
  let dDisc (a b : A) : ℝ := (if b.1 = a.1 then 0 else C_lbl) + ‖rep a.2 - rep b.2‖ ^ 2 / n
  let C_m := liftedAugCode q rep hq Cd; have hF := integral_discBlock_eq P_aug hq dDisc Cd
  have hcd t := integrable_comp_finite Pm (fun a ↦ dDisc (a t) (Cd.decoder (Cd.encoder a) t)) hqB
  let dd z t := dDisc (qP (z t)) (Cd.decoder (Cd.encoder (qB z)) t)
  let e2 : (Fin m → κ × E) → Fin m → ℝ := fun z t ↦ ‖(z t).2 - rep (q (z t).2)‖ ^ 2
  let yh : (Fin m → κ × E) → Fin m → E := fun z t ↦ C_m.vecDecoder (C_m.encoder z) t
  refine ⟨?_, ?_⟩
  · have herr t : Integrable (fun z ↦ e2 z t) Pm ∧
        ∫ z, e2 z t ∂Pm = ∫ w : κ × E, ‖w.2 - rep (q w.2)‖ ^ 2 ∂P_aug := by
      have h := measurePreserving_eval (fun _ : Fin m ↦ P_aug) t
      have hev : (fun z : Fin m → κ × E ↦ e2 z t) =
          (fun w : κ × E ↦ ‖w.2 - rep (q w.2)‖ ^ 2) ∘ Function.eval t := rfl
      have hP_eval : AEStronglyMeasurable (fun w : κ × E ↦ ‖w.2 - rep (q w.2)‖ ^ 2)
          (Pm.map (Function.eval t)) := by
        rw [show Pm.map (Function.eval t) = P_aug from h.map_eq]
        exact hPaug.1.aestronglyMeasurable
      have hint_ev : Integrable (fun z : Fin m → κ × E ↦ e2 z t) Pm := by
        rw [hev]
        exact (integrable_map_measure hP_eval (measurable_pi_apply t).aemeasurable).mp
          (by rw [show Pm.map (Function.eval t) = P_aug from h.map_eq]; exact hPaug.1)
      refine ⟨hint_ev, ?_⟩
      have hmeas : Measurable (Function.eval t : (Fin m → κ × E) → κ × E) := measurable_pi_apply t
      change ∫ z : Fin m → κ × E, (fun w : κ × E ↦ ‖w.2 - rep (q w.2)‖ ^ 2)
        (Function.eval t z) ∂Pm = _
      rw [← integral_map hmeas.aemeasurable hP_eval, h.map_eq]
    have hi1 : Integrable (fun z ↦ (1 + α) * ((∑ t : Fin m, dd z t) / (m : ℝ))) Pm :=
      ((integrable_finsetSum Finset.univ fun t _ ↦ hcd t).div_const _).const_mul _
    have hi2 : Integrable (fun z ↦ (1 + α⁻¹) * ((∑ t : Fin m, e2 z t) / ((m : ℝ) * n))) Pm :=
      ((integrable_finsetSum Finset.univ fun t _ ↦ (herr t).1).div_const _).const_mul _
    have hpt z : (∑ t : Fin m, ‖(z t).2 - yh z t‖ ^ 2) / ((m : ℝ) * n) ≤
        (1 + α) * ((∑ t : Fin m, dd z t) / (m : ℝ)) +
        (1 + α⁻¹) * ((∑ t : Fin m, e2 z t) / ((m : ℝ) * n)) := by
      have hterm t : ‖(z t).2 - yh z t‖ ^ 2 ≤ (1 + α) * (n * dd z t) + (1 + α⁻¹) * e2 z t := by
        have hnd : ‖rep (q (z t).2) - yh z t‖ ^ 2 ≤ n * dd z t := by
          dsimp [dd, yh, dDisc, C_m, liftedAugCode, qB, qP]; rw [mul_add, mul_div_cancel₀ _ hn.ne']
          exact le_add_of_nonneg_left (mul_nonneg hn.le (by split_ifs <;> linarith))
        rw [show (z t).2 - yh z t =
          (rep (q (z t).2) - yh z t) + ((z t).2 - rep (q (z t).2)) by abel]
        exact (norm_add_sq_le_one_add_aux _ _ hα).trans
          (add_le_add (mul_le_mul_of_nonneg_left hnd (by positivity)) le_rfl)
      calc (∑ t : Fin m, ‖(z t).2 - yh z t‖ ^ 2) / ((m : ℝ) * n)
          ≤ (∑ t : Fin m, ((1 + α) * (n * dd z t) + (1 + α⁻¹) * e2 z t)) / ((m : ℝ) * n) :=
            div_le_div_of_nonneg_right (Finset.sum_le_sum fun t _ ↦ hterm t) (by positivity)
        _ = _ := by simp only [Finset.sum_add_distrib, ← Finset.mul_sum]; dsimp only [n]
                    field_simp [hm.ne', hn.ne']
    have hmse_int : Integrable (fun z ↦ (∑ t : Fin m, ‖(z t).2 - yh z t‖ ^ 2) / ((m : ℝ) * n)) Pm :=
      (hi1.add hi2).mono' ((Finset.measurable_sum Finset.univ fun t _ ↦ (((measurable_snd.comp
        (measurable_pi_apply t)).sub ((measurable_pi_apply t).comp C_m.measurable_vecComp)).norm
        ).pow_const 2).div_const _).aestronglyMeasurable (ae_of_all _ fun z ↦ by
          rw [Real.norm_of_nonneg (div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
            (by positivity)), Pi.add_apply]; exact hpt z)
    have hmse_eq :
        (∫ z, (1 + α) * ((∑ t : Fin m, dd z t) / (m : ℝ)) +
            (1 + α⁻¹) * ((∑ t : Fin m, e2 z t) / ((m : ℝ) * n)) ∂Pm) =
          (1 + α) * avgBlockDistortion P_disc dDisc Cd +
            ((1 + α⁻¹) * ∫ w : κ × E, ‖w.2 - rep (q w.2)‖ ^ 2 ∂P_aug) / (n : ℝ) := by
      rw [integral_add hi1 hi2, integral_const_mul, integral_const_mul,
        integral_div, integral_div, integral_finsetSum Finset.univ fun t _ ↦ (herr t).1,
        Finset.sum_congr rfl fun t _ ↦ (herr t).2, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      change (1 + α) * ((∫ z : Fin m → κ × E, ∑ t : Fin m, dDisc ((z t).1, q (z t).2)
        (Cd.decoder (Cd.encoder fun s ↦ ((z s).1, q (z s).2)) t) ∂Pm) / (m : ℝ)) +
        (1 + α⁻¹) * ((m : ℝ) * (∫ w : κ × E, ‖w.2 - rep (q w.2)‖ ^ 2 ∂P_aug) /
          ((m : ℝ) * (n : ℝ))) = _
      rw [← integral_div, hF]; dsimp only [P_disc, qP]; field_simp [hm.ne', hn.ne']; ring
    have hmse_le := (integral_mono hmse_int (hi1.add hi2) hpt).trans_eq hmse_eq
    have herr_term : ((1 + α⁻¹) * ∫ w : κ × E, ‖w.2 - rep (q w.2)‖ ^ 2 ∂P_aug) / (n : ℝ) ≤
        η / 20 := (div_le_div_of_nonneg_left (mul_nonneg (add_pos zero_lt_one (inv_pos.mpr hα)).le
      (integral_nonneg fun _ ↦ sq_nonneg _)) zero_lt_one h1n).trans
      (by rw [div_one]; nlinarith [hPaug.2, add_pos zero_lt_one (inv_pos.mpr hα)])
    have hαD : α * D ≤ η / 6 := (mul_le_mul_of_nonneg_left (by linarith : D ≤ D + 1) hα.le).trans
      ((mul_le_mul_of_nonneg_right hα_eta (by linarith)).trans_eq
        (by field_simp [(by linarith : (0 : ℝ) < D + 1).ne']))
    rw [← augmentedBlockMSE_def] at hmse_le
    change avgBlockDistortion P_disc dDisc Cd ≤ D + (11 / 30 : ℝ) * η + η / 10 at hm_dist
    change augmentedBlockMSE p μ R C_m ≤ D + η; nlinarith
  · let lblInd (z : Fin m → κ × E) : ℝ := (∑ t : Fin m, if C_m.labelDecoder
        (C_m.encoder z) t = (z t).1 then (0 : ℝ) else 1) / (m : ℝ)
    have hlbl_int : Integrable lblInd Pm := Integrable.of_bound ((Finset.measurable_sum Finset.univ
      fun t _ ↦ (Measurable.of_discrete (f := fun w : κ × κ ↦ if w.1 = w.2 then (0 : ℝ) else 1))
        |>.comp (((measurable_pi_apply t).comp C_m.measurable_labelComp).prodMk
          (measurable_fst.comp (measurable_pi_apply t)))).div_const _).aestronglyMeasurable 1
      (ae_of_all _ fun z ↦ by
        dsimp only [lblInd]; rw [Real.norm_of_nonneg (div_nonneg (Finset.sum_nonneg fun _ _ ↦ by
          split_ifs <;> norm_num) hm.le), div_le_one hm]
        exact (Finset.sum_le_sum (g := fun _ ↦ (1 : ℝ)) fun _ _ ↦ by
          split_ifs <;> norm_num).trans_eq (by simp))
    have hmul_le := (integral_const_mul C_lbl lblInd).symm.trans_le (integral_mono
      (hlbl_int.const_mul C_lbl) ((integrable_finsetSum Finset.univ fun t _ ↦ hcd t).div_const _)
      fun z ↦ by
        dsimp only [lblInd, qB, qP, dDisc]; rw [mul_div_assoc', Finset.mul_sum]
        refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun t _ ↦ le_add_of_le_of_nonneg ?_
          (div_nonneg (sq_nonneg _) hn.le)) hm.le
        change C_lbl * (if (Cd.decoder (Cd.encoder (qB z)) t).1 = (z t).1 then 0 else 1) ≤ _
        split_ifs <;> simp)
    rw [show ∫ z : Fin m → κ × E, lblInd z ∂Pm = augmentedBlockLabelError p μ R C_m from
      (augmentedBlockLabelError_def p μ R C_m).symm,
      show ∫ z : Fin m → κ × E, (∑ t : Fin m, dDisc (qB z t) (Cd.decoder (Cd.encoder (qB z)) t)) /
        (m : ℝ) ∂Pm = avgBlockDistortion P_disc dDisc Cd from hF] at hmul_le
    change avgBlockDistortion P_disc dDisc Cd ≤ D + (11 / 30 : ℝ) * η + η / 10 at hm_dist
    have hdiv_le : augmentedBlockLabelError p μ R C_m ≤ (D + 1) / C_lbl :=
      (le_div_iff₀ hClbl).mpr (by rw [mul_comm]; exact hmul_le.trans (by nlinarith))
    have hhalf_eq : (D + 1) / C_lbl = η / 2 := by
      dsimp [C_lbl]; field_simp [(by linarith : (0 : ℝ) < D + 1).ne']
    change augmentedBlockLabelError p μ R C_m ≤ η; linarith

/-- **Theorem 3 operational achievability for two-stage label-aware PrismQuant coding**
(`\label{thm:ach}`, Appendix C `\label{app:proof_ach}`): for positive `d` with
`jointModeDistortion p d ≤ D`, `jointModeRate p lam d + normalizedLabelRate n p` is operationally
achievable on `augmentedSourceMeasure p μ R` with normalized MSE `≤ D` and vanishing label error. -/
theorem isAchievablePrismQuantRDRate_of_jointModeDistortion_le {κ ι : Type*}
    [Fintype κ] [MeasurableSpace κ] [MeasurableSingletonClass κ] [DecidableEq κ]
    [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (p : StdSimplex ℝ≥0 κ) (μ : κ → EuclideanSpace ℝ ι) {R : κ → Matrix ι ι ℝ}
    (hR : ∀ c, (R c).PosDef) {D : ℝ} {d : κ → ι → ℝ}
    (hd_pos : ∀ c i, 0 < d c i) (hd_dist : jointModeDistortion p d ≤ D) :
    let lam := fun c ↦ kltEigenvalues (hR c).isHermitian
    IsAchievablePrismQuantRDRate p μ R D
      (jointModeRate p lam d + normalizedLabelRate (Fintype.card ι) p) := by
  classical
  intro lam; obtain ⟨c₀, hc₀⟩ := p.support_weights_nonempty
  have _ : Nonempty κ := ⟨c₀⟩; let E := EuclideanSpace ℝ ι; let n := Fintype.card ι
  have _ : DiscreteMeasurableSpace κ := ⟨fun s ↦ s.toFinite.measurableSet⟩
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr Fintype.card_pos
  have h1n : (1 : ℝ) ≤ n := by exact_mod_cast Fintype.card_pos
  let rate := jointModeRate p lam d + normalizedLabelRate n p
  have hrate0 : 0 ≤ rate := add_nonneg (jointModeRate_nonneg_aux p lam d)
    (normalizedLabelRate_def n p ▸ div_nonneg (priorEntropyBits_nonneg_aux p) hn.le)
  have hD_pos : 0 < D := (jointModeDistortion_def p d ▸ mul_pos (inv_pos.mpr hn) ((mul_pos
    (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hc₀))) (Finset.sum_pos
      (fun _ _ ↦ hd_pos c₀ _) Finset.univ_nonempty)).trans_le (Finset.single_le_sum (fun c _ ↦
        mul_nonneg (NNReal.coe_nonneg _) (Finset.sum_nonneg fun _ _ ↦ (hd_pos c _).le))
        (Finset.mem_univ c₀)))).trans_le hd_dist
  let P_c c := multivariateGaussian (μ c) (R c); let P_aug := augmentedSourceMeasure p μ R
  let γ_c c := vectorGaussianForwardCoupling (μ c) (hR c) (d c); let Q_c c := (γ_c c).snd
  have h2P c : MemLp id 2 (P_c c) := IsGaussian.memLp_two_id
  have h2Q c : MemLp id 2 (Q_c c) := (memLp_map_measure_iff measurable_id.aestronglyMeasurable
    measurable_snd.aemeasurable).mpr (memLp_snd_vectorGaussianForwardCoupling (μ c) (hR c) (d c))
  let γ_aug := augmentedForwardCoupling p μ hR d
  have _ : IsProbabilityMeasure γ_aug := isProbabilityMeasure_augmentedForwardCoupling p μ hR d
  refine isAchievablePrismQuantRDRate_of_forall_add hrate0 fun k_step ↦ ?_
  set η : ℝ := 1 / ((k_step : ℝ) + 1); have hη : 0 < η := by positivity
  have hη_le : η ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
  let α := min (1 / 2) (η / (6 * (D + 1))); have hα : 0 < α := by positivity
  let δ := η / (20 * (1 + α⁻¹)); have hδ : (1 + α⁻¹) * δ = η / 20 := by dsimp [δ]; field_simp
  obtain ⟨k, q, rep, hq, hrep, herrP, herrQ⟩ :=
    exists_finite_cell_quantizer_mix h2P h2Q (by positivity : 0 < δ)
  let A := κ × Fin (k + 1); have _ : Nonempty A := ⟨(c₀, 0)⟩
  have _ : DiscreteMeasurableSpace A := ⟨fun s ↦ s.toFinite.measurableSet⟩
  have _ : DiscreteMeasurableSpace (A × A) := ⟨fun s ↦ s.toFinite.measurableSet⟩
  let qPair : κ × E → A := fun w ↦ (w.1, q w.2)
  have hqP : Measurable qPair := measurable_fst.prodMk (hq.comp measurable_snd)
  let P_disc : Measure A := P_aug.map qPair
  have _ : IsProbabilityMeasure P_disc :=
    (Measure.isProbabilityMeasure_map_iff hqP.aemeasurable).mpr inferInstance
  let γ_disc : Measure (A × A) := γ_aug.map (Prod.map qPair qPair)
  have _ : IsProbabilityMeasure γ_disc :=
    (Measure.isProbabilityMeasure_map_iff (hqP.prodMap hqP).aemeasurable).mpr inferInstance
  have hγ_fst : γ_disc.fst = P_disc := by
    rw [Measure.fst, Measure.map_map measurable_fst (hqP.prodMap hqP)]
    exact (Measure.map_map hqP measurable_fst).symm.trans
      (by rw [← Measure.fst, fst_augmentedForwardCoupling])
  let dDisc (a b : A) : ℝ :=
    (if b.1 = a.1 then 0 else (D + 1) / (η / 2)) + ‖rep a.2 - rep b.2‖ ^ 2 / n
  have hdDisc_nn (a b : A) : 0 ≤ dDisc a b :=
    add_nonneg (by split_ifs <;> positivity) (div_nonneg (sq_nonneg _) hn.le)
  have hdist_disc : ∫ z : A × A, dDisc z.1 z.2 ∂γ_disc ≤ D + (11 / 30 : ℝ) * η := by
    have hd_m : Measurable fun z : A × A ↦ dDisc z.1 z.2 := Measurable.of_discrete
    have hf_disc : Measurable fun w : (κ × E) × (κ × E) ↦ dDisc (qPair w.1) (qPair w.2) :=
      hd_m.comp (hqP.prodMap hqP)
    change ∫ z : A × A, dDisc z.1 z.2 ∂(γ_aug.map (Prod.map qPair qPair)) ≤ _
    rw [integral_map (hqP.prodMap hqP).aemeasurable hd_m.aestronglyMeasurable]
    let f_c (c : κ) (z : E × E) : (κ × E) × (κ × E) := ((c, z.1), (c, z.2))
    have hint_aug : Integrable (fun w ↦ dDisc (qPair w.1) (qPair w.2))
        (finiteMixtureMeasure p fun c ↦ (γ_c c).map (f_c c)) :=
      integrable_comp_finite _ (fun p : A × A ↦ dDisc p.1 p.2) (hqP.prodMap hqP)
    dsimp only [Prod.map]
    rw [show γ_aug = finiteMixtureMeasure p fun c ↦ (γ_c c).map (f_c c) from rfl,
      integral_finiteMixtureMeasure hint_aug]
    have hcomp c : ∫ w, dDisc (qPair w.1) (qPair w.2) ∂((γ_c c).map (f_c c)) ≤
        ((1 + α) * (∑ i : ι, d c i) + 2 * (1 + α⁻¹) * (δ + δ)) / n := by
      rw [integral_map (by fun_prop : Measurable (f_c c)).aemeasurable hf_disc.aestronglyMeasurable]
      have hlhs : Integrable (fun z : E × E ↦ dDisc (qPair (c, z.1)) (qPair (c, z.2))) (γ_c c) :=
        integrable_comp_finite _ (fun p : A × A ↦ dDisc p.1 p.2)
          ((hqP.prodMap hqP).comp (by fun_prop : Measurable (f_c c)))
      have h1_fst : (γ_c c).fst = P_c c := fst_vectorGaussianForwardCoupling (μ c) (hR c) (d c)
      have hdiff := (memLp_two_iff_integrable_sq_norm (measurable_fst.sub
        measurable_snd).aestronglyMeasurable).mp (((h2P c).comp_measurePreserving
          (⟨measurable_fst, by rw [← Measure.fst, h1_fst]⟩ :
            MeasurePreserving Prod.fst (γ_c c) (P_c c))).sub
        (memLp_snd_vectorGaussianForwardCoupling (μ c) (hR c) (d c)))
      have hproj (f : E × E → E) (hf : Measurable f) {ν : Measure E} [IsProbabilityMeasure ν]
          (hν : (γ_c c).map f = ν) (h2ν : MemLp id 2 ν) :
          Integrable (fun z ↦ ‖f z - rep (q (f z))‖ ^ 2) (γ_c c) ∧
          ∫ z, ‖f z - rep (q (f z))‖ ^ 2 ∂(γ_c c) = ∫ x, ‖x - rep (q x)‖ ^ 2 ∂ν := by
        have hE := integrable_quant_err_sq hq hrep h2ν; rw [← hν] at hE
        exact ⟨(integrable_map_measure hE.aestronglyMeasurable hf.aemeasurable).mp hE,
          by rw [← hν, integral_map hf.aemeasurable hE.aestronglyMeasurable]⟩
      have h1 := hproj Prod.fst measurable_fst (by rw [← Measure.fst, h1_fst]) (h2P c)
      have h2 := hproj Prod.snd measurable_snd (by rfl : (γ_c c).map Prod.snd = Q_c c) (h2Q c)
      have hi1 : Integrable (fun z : E × E ↦ (1 + α) * ‖z.1 - z.2‖ ^ 2) (γ_c c) :=
        hdiff.const_mul (1 + α)
      have hi2 : Integrable (fun z : E × E ↦
          2 * (1 + α⁻¹) * (‖z.1 - rep (q z.1)‖ ^ 2 + ‖z.2 - rep (q z.2)‖ ^ 2)) (γ_c c) :=
        (h1.1.add h2.1).const_mul (2 * (1 + α⁻¹))
      have hmono := integral_mono hlhs ((hi1.add hi2).div_const (n : ℝ)) fun z ↦ by
        simp only [dDisc, qPair, ↓reduceIte, zero_add, Pi.add_apply]
        refine div_le_div_of_nonneg_right ?_ hn.le
        rw [show rep (q z.1) - rep (q z.2) =
          (z.1 - z.2) + ((rep (q z.1) - z.1) + (z.2 - rep (q z.2))) by abel]
        simpa [norm_sub_rev (rep (q z.1)) z.1] using norm_add3_sq_le_one_add_aux (z.1 - z.2)
          (rep (q z.1) - z.1) (z.2 - rep (q z.2)) hα
      simp_rw [Pi.add_apply] at hmono
      rw [integral_div, integral_add hi1 hi2, integral_const_mul, integral_const_mul,
        integral_add h1.1 h2.1] at hmono
      change ∫ z : E × E, dDisc (qPair (c, z.1)) (qPair (c, z.2)) ∂(γ_c c) ≤
        ((1 + α) * ∫ z : E × E, ‖z.1 - z.2‖ ^ 2 ∂(γ_c c) +
          2 * (1 + α⁻¹) * ((∫ z : E × E, ‖z.1 - rep (q z.1)‖ ^ 2 ∂(γ_c c)) +
            ∫ z : E × E, ‖z.2 - rep (q z.2)‖ ^ 2 ∂(γ_c c))) / (n : ℝ) at hmono
      rw [h1.2, h2.2] at hmono
      exact hmono.trans (div_le_div_of_nonneg_right (add_le_add (mul_le_mul_of_nonneg_left
        (integral_sq_sub_vectorGaussianForwardCoupling_le (μ c) (hR c) fun i ↦ (hd_pos c i).le)
        (by positivity)) (mul_le_mul_of_nonneg_left (add_le_add (herrP c).le (herrQ c).le)
          (by positivity))) hn.le)
    have hsum_le : ∑ c : κ, (p.weights c : ℝ) • ∫ w, dDisc (qPair w.1) (qPair w.2)
        ∂((γ_c c).map (f_c c)) ≤ (1 + α) * D + 2 * (1 + α⁻¹) * (δ + δ) / n := by
      simp_rw [smul_eq_mul]; refine (Finset.sum_le_sum fun c _ ↦
        mul_le_mul_of_nonneg_left (hcomp c) (NNReal.coe_nonneg _)).trans ?_
      simp_rw [mul_div_assoc', mul_add, ← Finset.sum_div, Finset.sum_add_distrib, ← Finset.sum_mul,
        p.sum_coe_weights, one_mul, add_div]
      rw [show (∑ c : κ, (p.weights c : ℝ) * ((1 + α) * ∑ i : ι, d c i)) / n =
          (1 + α) * jointModeDistortion p d by
        rw [jointModeDistortion_def, Finset.sum_div, Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun c _ ↦ by dsimp only [n]; ring]; gcongr
    have hterm2 : 2 * (1 + α⁻¹) * (δ + δ) / n ≤ η / 5 := (div_le_div_of_nonneg_left (by positivity)
      zero_lt_one h1n).trans (by rw [div_one]; nlinarith [hδ])
    have hαD : α * D ≤ η / 6 := (mul_le_mul_of_nonneg_left (by linarith : D ≤ D + 1) hα.le).trans
      ((mul_le_mul_of_nonneg_right (min_le_right _ _) (by linarith)).trans_eq
        (by field_simp [(by linarith : (0 : ℝ) < D + 1).ne']))
    linarith
  have hrate_disc : mutualInfo γ_disc ≤ ENNReal.ofReal (Real.log 2 * ((n : ℝ) * rate)) :=
    (mutualInfo_map_prodMap_le γ_aug hqP hqP).trans
      ((mutualInfo_augmentedForwardCoupling_le p μ hR hd_pos).trans_eq (by congr 1; ring))
  obtain ⟨M, Cd, hM_ge1, hCd_rate, hCd_dist⟩ := exists_rateDistortionCode_seq_of_finite_coupling
    hγ_fst hdDisc_nn (by positivity) (mul_nonneg hn.le hrate0) (by positivity : 0 < η / 10)
    hdist_disc hrate_disc
  have hm_both : ∀ᶠ m in atTop, augmentedBlockMSE p μ R (liftedAugCode q rep hq (Cd m)) ≤
      D + η ∧ augmentedBlockLabelError p μ R (liftedAugCode q rep hq (Cd m)) ≤ η := by
    filter_upwards [eventually_ge_atTop 1, hCd_dist] with m hm1 hm_dist
    exact liftedCode_mse_and_labelError_le p μ R hq hm1 (Cd m) hD_pos.le hη hη_le hα
      (min_le_left _ _) (min_le_right _ _) hδ (augSource_quantErr_lt p μ R hq hrep herrP)
      hm_dist
  refine ⟨M, fun m ↦ liftedAugCode q rep hq (Cd m), fun m _ ↦ hM_ge1 m, ?_,
    hm_both.mono fun _ h ↦ h.1, hm_both.mono fun _ h ↦ h.2⟩
  filter_upwards [eventually_ge_atTop 1] with m hm1
  have hm : Real.logb 2 (M m : ℝ) / (m : ℝ) ≤ (n : ℝ) * rate + (n : ℝ) * η :=
    (hCd_rate m hm1).trans (by nlinarith)
  rw [← show ((n : ℝ) * rate + (n : ℝ) * η) / n = rate + η by field_simp [hn.ne']]
  change Real.logb 2 (M m : ℝ) / ((m : ℝ) * n) ≤ _; rw [div_mul_eq_div_div]
  exact div_le_div_of_nonneg_right hm hn.le

/-- Upper bound `prismQuantOperationalRD p μ R D ≤ ENNReal.ofReal (jointModeRate p lam d +
normalizedLabelRate n p)` for positive feasible per-mode distortion `d`. -/
theorem prismQuantOperationalRD_le_of_jointModeDistortion_le {κ ι : Type*}
    [Fintype κ] [MeasurableSpace κ] [MeasurableSingletonClass κ] [DecidableEq κ]
    [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (p : StdSimplex ℝ≥0 κ) (μ : κ → EuclideanSpace ℝ ι) {R : κ → Matrix ι ι ℝ}
    (hR : ∀ c, (R c).PosDef) {D : ℝ} {d : κ → ι → ℝ} (hd_pos : ∀ c i, 0 < d c i)
    (hd_dist : jointModeDistortion p d ≤ D) :
    prismQuantOperationalRD p μ R D ≤ ENNReal.ofReal (jointModeRate p
      (fun c ↦ kltEigenvalues (hR c).isHermitian) d + normalizedLabelRate (Fintype.card ι) p) :=
  prismQuantOperationalRD_def p μ R D ▸
    sInf_le ⟨_, isAchievablePrismQuantRDRate_of_jointModeDistortion_le p μ hR hd_pos hd_dist, rfl⟩

/-- **Theorem 3 operational upper bound** (`\label{thm:ach}`, Appendix C `\label{app:proof_ach}`):
$R_{\mathrm{PQ}}(D) \le R_{\mathrm{cond}}(D) + H(C)/n$ for every distortion threshold `D : ℝ`. -/
theorem prismQuantOperationalRD_le_condERDFunction_add_labelRate {κ ι : Type*}
    [Fintype κ] [MeasurableSpace κ] [MeasurableSingletonClass κ] [DecidableEq κ]
    [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (p : StdSimplex ℝ≥0 κ) (μ : κ → EuclideanSpace ℝ ι) {R : κ → Matrix ι ι ℝ}
    (hR : ∀ c, (R c).PosDef) (D : ℝ) :
    prismQuantOperationalRD p μ R D ≤ condERDFunction p
      (fun c ↦ kltEigenvalues (hR c).isHermitian) D +
      ENNReal.ofReal (normalizedLabelRate (Fintype.card ι) p) :=
  le_condERDFunction_add_of_forall p (lam := fun c ↦ kltEigenvalues (hR c).isHermitian)
    (fun c i ↦ kltEigenvalues_pos_ach (hR c) i) D _ fun _ hd_pos hd_dist ↦
      prismQuantOperationalRD_le_of_jointModeDistortion_le p μ hR hd_pos hd_dist

end OperationalAchievability

end Papers.arxiv_2605_15507

end
