module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Osvaldo Angtuncio Hernández, Oscar
   Peralta, "Matrix Representations for Scale Functions of Spectrally Negative Lévy Processes
   with Rational Jumps", arXiv:2604.08889v1, https://arxiv.org/abs/2604.08889. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Distributions.MatrixExponentialExt
public import PaperLib.Probability.LevyProcess.Basic
public import PaperLib.Probability.LevyProcess.CanonicalScaleFunction
public import PaperLib.Probability.LevyProcess.ScaleFunctionExistence
public import PaperLib.Probability.LevyProcess.SpectrallyOneSided
public import Papers.arxiv_2604_08889.Defs

import PaperLib.Probability.BrownianMotion.WienerHopfExt
import PaperLib.Probability.FunctionalLimit.BrownianGluing
import PaperLib.Probability.FunctionalLimit.Donsker
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Probability.Independence.Basic

/-!
# Concrete Spectrally Negative Lévy Processes with Matrix-Exponential Jumps

This module constructs concrete bounded-variation and unbounded-variation spectrally negative Lévy
processes (`eqnXTrajectories`) with matrix-exponential jumps for Angtuncio Hernández and Peralta,
*Matrix Representations for Scale Functions of Spectrally Negative Lévy Processes with Rational
Jumps* (arXiv:2604.08889v1), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2604_08889.isSubordinatorLevyMeasure_smul_matrixExpMeasure`: the scaled
  matrix-exponential measure `λ • matrixExpMeasure α T t` is a subordinator Lévy measure.
* `Papers.arxiv_2604_08889.hasLaplaceExponent_drift_sub_of_hasZeroDriftSubordinatorLaw`:
  subtracting a driftless subordinator from linear drift `d * t` produces a spectrally negative
  Lévy process with the Lévy–Khintchine Laplace exponent.
* `Papers.arxiv_2604_08889.hasLaplaceExponent_prod_add`: independent sum of two spectrally
  negative Lévy processes on the product space has Laplace exponent `ψ₁ + ψ₂`.
* `Papers.arxiv_2604_08889.exists_meLevyProcess_bv`,
  `Papers.arxiv_2604_08889.exists_meLevyProcess_uv`: existence of concrete bounded-variation and
  unbounded-variation spectrally negative Lévy processes (`eqnXTrajectories`) with
  matrix-exponential jumps and canonical `q`-scale functions for every `q > 0`.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped ENNReal Matrix NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2604_08889

/-- For any `λ : ℝ` and any matrix-exponential representation `(α, T, t)`, the scaled measure
`λ • matrixExpMeasure α T t` is a subordinator Lévy measure. -/
theorem isSubordinatorLevyMeasure_smul_matrixExpMeasure {ι : Type*} [Fintype ι] [DecidableEq ι]
    (lam : ℝ) {α : ι → ℝ} {T : Matrix ι ι ℝ} {t : ι → ℝ}
    (hME : IsMatrixExponentialRep α T t) :
    IsSubordinatorLevyMeasure (ENNReal.ofReal lam • matrixExpMeasure α T t) := by
  have : IsProbabilityMeasure (matrixExpMeasure α T t) := hME.isProbabilityMeasure
  set Q : Measure ℝ := ENNReal.ofReal lam • matrixExpMeasure α T t
  have hQ_univ : Q univ < ∞ := by
    simp [Q, ENNReal.ofReal_lt_top]
  have hIic : Q (Iic 0) = 0 := by
    simp [Q, matrixExpMeasure_Iic_zero]
  have hzero : Q {0} = 0 :=
    measure_mono_null (singleton_subset_iff.mpr (le_rfl : (0 : ℝ) ∈ Iic 0)) hIic
  rw [isSubordinatorLevyMeasure_iff, isSpectrallyPositiveLevyMeasure_iff, isLevyMeasure_iff]
  refine ⟨⟨⟨hzero, ?_⟩, hIic⟩, ?_⟩
  · refine lt_of_le_of_lt (lintegral_mono (g := fun _ ↦ (1 : ℝ≥0∞)) fun x ↦ ?_) ?_
    · exact ENNReal.ofReal_le_one.mpr (min_le_right _ _)
    · simpa using hQ_univ
  · refine lt_of_le_of_lt (setLIntegral_mono' (g := fun _ ↦ (1 : ℝ≥0∞)) measurableSet_Ioo
        fun x hx ↦ ?_) ?_
    · exact ENNReal.ofReal_le_one.mpr hx.2.le
    · simpa using (measure_mono (subset_univ (Ioo (0 : ℝ) 1))).trans_lt hQ_univ

/-- Any driftless subordinator `S` with Lévy measure `Q` yields a spectrally negative Lévy process
`d * t - S_t` with Laplace exponent `w ↦ d * w - ∫_{x > 0} (1 - e^{-w x}) dQ`. -/
theorem hasLaplaceExponent_drift_sub_of_hasZeroDriftSubordinatorLaw {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {S : ℝ → Ω → ℝ} {Q : Measure ℝ}
    (h : HasZeroDriftSubordinatorLaw P S Q) (d : ℝ) :
    HasLaplaceExponent P (fun t ω ↦ d * t - S t ω)
      (fun w ↦ d * w - ∫ x in Ioi (0 : ℝ), (1 - Real.exp (-w * x)) ∂Q) := by
  have := h.1.isLevyProcess.isProbabilityMeasure
  have hneg : IsSpectrallyNegativeLevyProcess P (fun t ω ↦ -S t ω) :=
    isSpectrallyNegativeLevyProcess_neg_iff.mpr h.1.isSpectrallyPositiveLevyProcess
  have hlevy : IsLevyProcess P (fun t ω ↦ d * t - S t ω) := by
    have hadd := isLevyProcess_add_mul_const hneg.1 d
    convert hadd using 1
    ext t ω; simp [smul_eq_mul]; ring
  have hsn : IsSpectrallyNegativeLevyProcess P (fun t ω ↦ d * t - S t ω) := by
    rw [isSpectrallyNegativeLevyProcess_iff]
    refine ⟨hlevy, fun ω ↦ ?_⟩
    rw [isSpectrallyNegativePath_iff]
    refine ⟨hlevy.isCadlag ω, fun t ht ↦ ?_⟩
    have hlimS := tendsto_pathLeftLim (f := fun s ↦ S s ω) (h.1.isLevyProcess.isCadlag ω) ht
    have hlimD : Tendsto (fun s : ℝ ↦ d * s) (𝓝[<] t) (𝓝 (d * t)) :=
      ((continuous_const.mul continuous_id).tendsto t).mono_left nhdsWithin_le_nhds
    have hlim : Tendsto (fun s : ℝ ↦ d * s - S s ω) (𝓝[<] t)
        (𝓝 (d * t - pathLeftLim (S · ω) t)) := hlimD.sub hlimS
    rw [pathLeftLim_eq_of_tendsto ht hlim]
    have hjump := (isSpectrallyPositivePath_iff.mp
      ((isSpectrallyPositiveLevyProcess_iff.mp h.1.isSpectrallyPositiveLevyProcess).2 ω)).2 ht
    linarith
  rw [hasLaplaceExponent_iff]
  refine ⟨hsn, fun t ht w hw ↦ ?_⟩
  have hexp_eq (ω : Ω) : Real.exp (w * (d * t - S t ω)) =
      Real.exp (w * d * t) * Real.exp (-w * S t ω) := by
    rw [← Real.exp_add]; congr 1; ring
  have hint : Integrable (fun ω ↦ Real.exp (w * (d * t - S t ω))) P := by
    have hm : Measurable (fun ω ↦ Real.exp (w * (d * t - S t ω))) :=
      Real.continuous_exp.measurable.comp
        (measurable_const.mul (measurable_const.sub (h.1.isLevyProcess.measurable_eval ht)))
    refine Integrable.of_bound hm.aestronglyMeasurable (Real.exp (w * d * t))
      (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_nonneg _), hexp_eq]
    refine mul_le_of_le_one_right (Real.exp_nonneg _) ?_
    rw [Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hw) (h.1.nonneg ω ht)
  refine ⟨hint, ?_⟩
  simp_rw [hexp_eq]
  rw [integral_const_mul, h.2.2 ht hw, ← Real.exp_add]
  congr 1; ring

private lemma lintegral_pi_prod_eq_prod :
    ∀ (n : ℕ) (μ : Fin n → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
      (f : Fin n → ℝ → ℝ≥0∞) (_ : ∀ i, Measurable (f i)),
      ∫⁻ x : Fin n → ℝ, ∏ i : Fin n, f i (x i) ∂(Measure.pi μ) =
        ∏ i : Fin n, ∫⁻ y : ℝ, f i y ∂(μ i)
  | 0, μ, _, f, _ => by
      have : IsProbabilityMeasure (Measure.pi μ) := Measure.pi.instIsProbabilityMeasure μ
      simp
  | n + 1, μ, hμ, f, hf => by
      have : ∀ j : Fin n, IsProbabilityMeasure (μ (Fin.succAbove 0 j)) :=
        fun j ↦ hμ (Fin.succAbove 0 j)
      have hmp := (MeasureTheory.measurePreserving_piFinSuccAbove μ 0).symm
      have hmeas_prod : Measurable (fun x : Fin (n + 1) → ℝ ↦ ∏ i : Fin (n + 1), f i (x i)) :=
        Finset.measurable_prod _ fun i _ ↦ (hf i).comp (measurable_pi_apply i)
      rw [← hmp.map_eq, lintegral_map hmeas_prod hmp.measurable]
      have hprod_eq (p : ℝ × (Fin n → ℝ)) :
          ∏ i : Fin (n + 1), f i ((MeasurableEquiv.piFinSuccAbove (fun _ ↦ ℝ) 0).symm p i) =
            f 0 p.1 * ∏ j : Fin n, f j.succ (p.2 j) := by
        rw [Fin.prod_univ_succ]
        simp [MeasurableEquiv.piFinSuccAbove]
      simp_rw [hprod_eq]
      have hm1 : Measurable (fun p : ℝ × (Fin n → ℝ) ↦ f 0 p.1) := (hf 0).comp measurable_fst
      have hm2 : Measurable (fun p : ℝ × (Fin n → ℝ) ↦ ∏ j : Fin n, f j.succ (p.2 j)) :=
        Finset.measurable_prod _ fun j _ ↦ (hf j.succ).comp ((measurable_pi_apply j).comp
          measurable_snd)
      have hmul : Measurable (fun p : ℝ × (Fin n → ℝ) ↦
          f 0 p.1 * ∏ j : Fin n, f j.succ (p.2 j)) := hm1.mul hm2
      rw [lintegral_prod _ hmul.aemeasurable]
      have hm_inner : Measurable (fun y : Fin n → ℝ ↦ ∏ j : Fin n, f j.succ (y j)) :=
        Finset.measurable_prod _ fun j _ ↦ (hf j.succ).comp (measurable_pi_apply j)
      simp_rw [lintegral_const_mul _ hm_inner]
      rw [lintegral_mul_const _ (hf 0),
        lintegral_pi_prod_eq_prod n (fun j ↦ μ (Fin.succAbove 0 j))
          (fun j ↦ f j.succ) (fun j ↦ hf j.succ), Fin.prod_univ_succ]
      rfl

private lemma map_add_pi_prod_eq_pi_map_add {n : ℕ} (μ₁ μ₂ : Fin n → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ₁ i)] [∀ i, IsProbabilityMeasure (μ₂ i)] :
    ((Measure.pi μ₁).prod (Measure.pi μ₂)).map
        (fun q : (Fin n → ℝ) × (Fin n → ℝ) ↦ fun i : Fin n ↦ q.1 i + q.2 i) =
      Measure.pi (fun i : Fin n ↦ ((μ₁ i).prod (μ₂ i)).map (fun p : ℝ × ℝ ↦ p.1 + p.2)) := by
  have : IsProbabilityMeasure (Measure.pi μ₁) := Measure.pi.instIsProbabilityMeasure μ₁
  have : IsProbabilityMeasure (Measure.pi μ₂) := Measure.pi.instIsProbabilityMeasure μ₂
  have hadd_m : Measurable fun p : ℝ × ℝ ↦ p.1 + p.2 := measurable_fst.add measurable_snd
  have : ∀ i, IsProbabilityMeasure (((μ₁ i).prod (μ₂ i)).map (fun p : ℝ × ℝ ↦ p.1 + p.2)) :=
    fun i ↦ (Measure.isProbabilityMeasure_map_iff hadd_m.aemeasurable).mpr inferInstance
  let Φ : (Fin n → ℝ) × (Fin n → ℝ) → (Fin n → ℝ) := fun q i ↦ q.1 i + q.2 i
  have hΦ : Measurable Φ := measurable_pi_iff.mpr fun i ↦
    ((measurable_pi_apply i).comp measurable_fst).add ((measurable_pi_apply i).comp measurable_snd)
  refine (Measure.pi_eq fun S hS ↦ ?_).symm
  rw [Measure.map_apply hΦ (MeasurableSet.univ_pi hS),
    Measure.prod_apply (hΦ (MeasurableSet.univ_pi hS))]
  have hslice (x : Fin n → ℝ) :
      Prod.mk x ⁻¹' (Φ ⁻¹' Set.univ.pi S) = Set.univ.pi (fun i ↦ (fun z ↦ x i + z) ⁻¹' S i) := by
    ext y; simp [Φ]
  simp_rw [hslice, Measure.pi_pi]
  have hf_meas (i : Fin n) : Measurable (fun u : ℝ ↦ μ₂ i ((fun z ↦ u + z) ⁻¹' S i)) := by
    have hset : MeasurableSet ((fun p : ℝ × ℝ ↦ p.1 + p.2) ⁻¹' S i) := hadd_m (hS i)
    exact measurable_measure_prodMk_left hset
  rw [lintegral_pi_prod_eq_prod n μ₁ _ hf_meas]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Measure.map_apply hadd_m (hS i), Measure.prod_apply (hadd_m (hS i))]
  rfl

/-- Independent sum of two spectrally negative Lévy processes on the product probability space
`P₁.prod P₂` has Laplace exponent `ψ₁ + ψ₂`. -/
theorem hasLaplaceExponent_prod_add {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} {L₁ : ℝ → Ω₁ → ℝ} {L₂ : ℝ → Ω₂ → ℝ}
    {ψ₁ ψ₂ : ℝ → ℝ} (h₁ : HasLaplaceExponent P₁ L₁ ψ₁) (h₂ : HasLaplaceExponent P₂ L₂ ψ₂) :
    HasLaplaceExponent (P₁.prod P₂) (fun t p ↦ L₁ t p.1 + L₂ t p.2) (fun w ↦ ψ₁ w + ψ₂ w) := by
  have := h₁.isProbabilityMeasure
  have := h₂.isProbabilityMeasure
  have hL₁ := h₁.isLevyProcess
  have hL₂ := h₂.isLevyProcess
  let L : ℝ → Ω₁ × Ω₂ → ℝ := fun t p ↦ L₁ t p.1 + L₂ t p.2
  have hmeas : ∀ ⦃t : ℝ⦄, 0 ≤ t → Measurable (L t) := fun t ht ↦
    ((hL₁.measurable_eval ht).comp measurable_fst).add
      ((hL₂.measurable_eval ht).comp measurable_snd)
  have hzero : ∀ p, L 0 p = 0 := fun p ↦ by simp [L, hL₁.zero_apply p.1, hL₂.zero_apply p.2]
  have hind : HasIndepIncrements (fun t : ℝ≥0 ↦ L t) (P₁.prod P₂) := by
    intro n τ hτ
    let Δ₁ (i : Fin n) (ω₁ : Ω₁) : ℝ := L₁ (τ i.succ : ℝ) ω₁ - L₁ (τ i.castSucc : ℝ) ω₁
    let Δ₂ (i : Fin n) (ω₂ : Ω₂) : ℝ := L₂ (τ i.succ : ℝ) ω₂ - L₂ (τ i.castSucc : ℝ) ω₂
    have hΔ₁_m (i : Fin n) : Measurable (Δ₁ i) :=
      (hL₁.measurable_eval (τ i.succ).2).sub (hL₁.measurable_eval (τ i.castSucc).2)
    have hΔ₂_m (i : Fin n) : Measurable (Δ₂ i) :=
      (hL₂.measurable_eval (τ i.succ).2).sub (hL₂.measurable_eval (τ i.castSucc).2)
    have hΔsum_m (i : Fin n) : Measurable (fun p : Ω₁ × Ω₂ ↦ Δ₁ i p.1 + Δ₂ i p.2) :=
      ((hΔ₁_m i).comp measurable_fst).add ((hΔ₂_m i).comp measurable_snd)
    have hrew : (fun i : Fin n ↦ fun p : Ω₁ × Ω₂ ↦ L (τ i.succ : ℝ) p - L (τ i.castSucc : ℝ) p) =
        fun i p ↦ Δ₁ i p.1 + Δ₂ i p.2 := by
      ext i p; simp only [L, Δ₁, Δ₂]; ring
    rw [hrew, iIndepFun_iff_map_fun_eq_pi_map fun i ↦ (hΔsum_m i).aemeasurable]
    have h1_pi := (iIndepFun_iff_map_fun_eq_pi_map fun i ↦ (hΔ₁_m i).aemeasurable).mp
      (hL₁.hasIndepIncrements n τ hτ)
    have h2_pi := (iIndepFun_iff_map_fun_eq_pi_map fun i ↦ (hΔ₂_m i).aemeasurable).mp
      (hL₂.hasIndepIncrements n τ hτ)
    let X₁ : Ω₁ → Fin n → ℝ := fun ω₁ i ↦ Δ₁ i ω₁
    let X₂ : Ω₂ → Fin n → ℝ := fun ω₂ i ↦ Δ₂ i ω₂
    have hX₁ : Measurable X₁ := measurable_pi_iff.mpr hΔ₁_m
    have hX₂ : Measurable X₂ := measurable_pi_iff.mpr hΔ₂_m
    let Φ : (Fin n → ℝ) × (Fin n → ℝ) → (Fin n → ℝ) := fun q i ↦ q.1 i + q.2 i
    have hΦ : Measurable Φ := measurable_pi_iff.mpr fun i ↦
      ((measurable_pi_apply i).comp measurable_fst).add
        ((measurable_pi_apply i).comp measurable_snd)
    have : ∀ i, IsProbabilityMeasure (P₁.map (Δ₁ i)) :=
      fun i ↦ (Measure.isProbabilityMeasure_map_iff (hΔ₁_m i).aemeasurable).mpr inferInstance
    have : ∀ i, IsProbabilityMeasure (P₂.map (Δ₂ i)) :=
      fun i ↦ (Measure.isProbabilityMeasure_map_iff (hΔ₂_m i).aemeasurable).mpr inferInstance
    have hcomp_lhs : (fun p : Ω₁ × Ω₂ ↦ fun i : Fin n ↦ Δ₁ i p.1 + Δ₂ i p.2) =
        Φ ∘ Prod.map X₁ X₂ := rfl
    have hadd_m : Measurable fun p : ℝ × ℝ ↦ p.1 + p.2 := measurable_fst.add measurable_snd
    rw [hcomp_lhs, ← Measure.map_map hΦ (hX₁.prodMap hX₂),
      ← Measure.map_prod_map P₁ P₂ hX₁ hX₂, h1_pi, h2_pi,
      map_add_pi_prod_eq_pi_map_add (fun i ↦ P₁.map (Δ₁ i)) (fun i ↦ P₂.map (Δ₂ i))]
    congr 1
    ext i
    rw [Measure.map_prod_map P₁ P₂ (hΔ₁_m i) (hΔ₂_m i),
      Measure.map_map hadd_m ((hΔ₁_m i).prodMap (hΔ₂_m i))]
    rfl
  have hstat : ∀ ⦃s t : ℝ⦄, 0 ≤ s → s ≤ t →
      (P₁.prod P₂).map (fun p ↦ L t p - L s p) = (P₁.prod P₂).map (L (t - s)) := by
    intro s t hs hst
    have hadd_m : Measurable fun p : ℝ × ℝ ↦ p.1 + p.2 := measurable_fst.add measurable_snd
    have hsub : (fun p : Ω₁ × Ω₂ ↦ L t p - L s p) =
        (fun q : ℝ × ℝ ↦ q.1 + q.2) ∘
          Prod.map (fun ω₁ ↦ L₁ t ω₁ - L₁ s ω₁) (fun ω₂ ↦ L₂ t ω₂ - L₂ s ω₂) := by
      ext p; dsimp only [L, Function.comp_apply, Prod.map]; ring
    have hm1 : Measurable (fun ω₁ ↦ L₁ t ω₁ - L₁ s ω₁) :=
      (hL₁.measurable_eval (hs.trans hst)).sub (hL₁.measurable_eval hs)
    have hm2 : Measurable (fun ω₂ ↦ L₂ t ω₂ - L₂ s ω₂) :=
      (hL₂.measurable_eval (hs.trans hst)).sub (hL₂.measurable_eval hs)
    rw [hsub, ← Measure.map_map hadd_m (hm1.prodMap hm2),
      ← Measure.map_prod_map P₁ P₂ hm1 hm2,
      hL₁.map_sub_eq hs hst, hL₂.map_sub_eq hs hst,
      Measure.map_prod_map P₁ P₂ (hL₁.measurable_eval (sub_nonneg.mpr hst))
        (hL₂.measurable_eval (sub_nonneg.mpr hst)),
      Measure.map_map hadd_m
        ((hL₁.measurable_eval (sub_nonneg.mpr hst)).prodMap
          (hL₂.measurable_eval (sub_nonneg.mpr hst)))]
    rfl
  have hsc : ∀ ⦃t : ℝ⦄, 0 ≤ t → ∀ ⦃ε : ℝ⦄, 0 < ε →
      Tendsto (fun s ↦ (P₁.prod P₂) {p | ε < ‖L s p - L t p‖}) (𝓝[Ici 0] t) (𝓝 0) := by
    intro t ht ε hε
    have h1 := hL₁.tendsto_measure_norm_sub_gt ht (half_pos hε)
    have h2 := hL₂.tendsto_measure_norm_sub_gt ht (half_pos hε)
    have hsum : Tendsto (fun s ↦ P₁ {ω₁ | ε / 2 < ‖L₁ s ω₁ - L₁ t ω₁‖} +
        P₂ {ω₂ | ε / 2 < ‖L₂ s ω₂ - L₂ t ω₂‖}) (𝓝[Ici 0] t) (𝓝 0) := by
      simpa using h1.add h2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
      (fun _ ↦ bot_le) (fun s ↦ ?_)
    have hsub : {p : Ω₁ × Ω₂ | ε < ‖L s p - L t p‖} ⊆
        ({ω₁ | ε / 2 < ‖L₁ s ω₁ - L₁ t ω₁‖} ×ˢ (univ : Set Ω₂)) ∪
          ((univ : Set Ω₁) ×ˢ {ω₂ | ε / 2 < ‖L₂ s ω₂ - L₂ t ω₂‖}) := by
      intro p hp
      simp only [L, mem_ofPred_eq, mem_union, mem_prod, mem_univ, and_true, true_and] at hp ⊢
      have htri : ‖(L₁ s p.1 + L₂ s p.2) - (L₁ t p.1 + L₂ t p.2)‖ ≤
          ‖L₁ s p.1 - L₁ t p.1‖ + ‖L₂ s p.2 - L₂ t p.2‖ := by
        rw [show (L₁ s p.1 + L₂ s p.2) - (L₁ t p.1 + L₂ t p.2) =
            (L₁ s p.1 - L₁ t p.1) + (L₂ s p.2 - L₂ t p.2) by ring]
        exact norm_add_le _ _
      by_contra hnot
      push Not at hnot
      linarith [hnot.1, hnot.2]
    exact (measure_mono hsub).trans ((measure_union_le _ _).trans (by
      simp [Measure.prod_prod]))
  have hlevy : IsLevyProcess (P₁.prod P₂) L :=
    ⟨⟨inferInstance, hmeas, ae_of_all _ hzero, hind, hstat, hsc⟩,
      fun p ↦ (hL₁.isCadlag p.1).add (hL₂.isCadlag p.2), hzero⟩
  have hsn : IsSpectrallyNegativeLevyProcess (P₁.prod P₂) L := by
    rw [isSpectrallyNegativeLevyProcess_iff]
    refine ⟨hlevy, fun p ↦ ?_⟩
    rw [isSpectrallyNegativePath_iff]
    refine ⟨hlevy.isCadlag p, fun t ht ↦ ?_⟩
    have hlim : Tendsto (fun r ↦ L r p) (𝓝[<] t)
        (𝓝 (pathLeftLim (fun r ↦ L₁ r p.1) t + pathLeftLim (fun r ↦ L₂ r p.2) t)) :=
      (tendsto_pathLeftLim (f := fun r ↦ L₁ r p.1) (hL₁.isCadlag p.1) ht).add
        (tendsto_pathLeftLim (f := fun r ↦ L₂ r p.2) (hL₂.isCadlag p.2) ht)
    rw [pathLeftLim_eq_of_tendsto ht hlim]
    have hj1 := (isSpectrallyNegativePath_iff.mp
      ((isSpectrallyNegativeLevyProcess_iff.mp h₁.isSpectrallyNegativeLevyProcess).2 p.1)).2 ht
    have hj2 := (isSpectrallyNegativePath_iff.mp
      ((isSpectrallyNegativeLevyProcess_iff.mp h₂.isSpectrallyNegativeLevyProcess).2 p.2)).2 ht
    exact add_le_add hj1 hj2
  rw [hasLaplaceExponent_iff]
  refine ⟨hsn, fun t ht w hw ↦ ?_⟩
  have hexp (p : Ω₁ × Ω₂) : Real.exp (w * (L₁ t p.1 + L₂ t p.2)) =
      Real.exp (w * L₁ t p.1) * Real.exp (w * L₂ t p.2) := by
    rw [mul_add, Real.exp_add]
  simp_rw [hexp]
  refine ⟨(h₁.integrable_exp ht hw).mul_prod (h₂.integrable_exp ht hw), ?_⟩
  rw [integral_prod_mul (fun ω₁ ↦ Real.exp (w * L₁ t ω₁)) (fun ω₂ ↦ Real.exp (w * L₂ t ω₂)),
    h₁.integral_exp_eq ht hw, h₂.integral_exp_eq ht hw, ← Real.exp_add, ← mul_add]

private lemma integral_Ioi_one_sub_exp_smul_matrixExpMeasure {ι : Type*} [Fintype ι]
    [DecidableEq ι] {lam : ℝ} (hlam : 0 < lam) {α : ι → ℝ} {T : Matrix ι ι ℝ} {t : ι → ℝ}
    (hME : IsMatrixExponentialRep α T t) {w : ℝ} (hw : 0 ≤ w) :
    -(∫ x in Ioi (0 : ℝ), (1 - Real.exp (-w * x)) ∂(ENNReal.ofReal lam • matrixExpMeasure α T t)) =
      lam * (matrixExpLST α T t w - 1) := by
  have : IsProbabilityMeasure (matrixExpMeasure α T t) := hME.isProbabilityMeasure
  rw [Measure.restrict_smul, integral_smul_measure, ENNReal.toReal_ofReal hlam.le, smul_eq_mul]
  have hrestrict : (matrixExpMeasure α T t).restrict (Ioi 0) = matrixExpMeasure α T t :=
    Measure.restrict_eq_self_of_ae_mem (ae_pos_matrixExpMeasure α T t)
  rw [hrestrict]
  have hint_exp : Integrable (fun x : ℝ ↦ Real.exp (-w * x)) (matrixExpMeasure α T t) := by
    have hm : Measurable (fun x : ℝ ↦ Real.exp (-w * x)) :=
      Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id)
    refine Integrable.of_bound hm.aestronglyMeasurable 1 ?_
    filter_upwards [ae_pos_matrixExpMeasure α T t] with x hx
    rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_one_iff]
    nlinarith
  rw [integral_sub (integrable_const 1) hint_exp, integral_const, probReal_univ, smul_eq_mul,
    one_mul, hME.integral_exp_neg_mul_matrixExpMeasure hw]
  ring

/-- **Existence of a concrete bounded-variation ME Lévy process (`eqnXTrajectories`, `σ = 0`)**:
for any `d > 0`, `λ > 0`, and matrix-exponential representation `(α, T, t)`, there exists a
probability space `(Ω, P)` and spectrally negative Lévy process `X` with Laplace exponent
`meLaplaceExponent d 0 lam α T t`, whose `canonicalScaleFunction` satisfies `IsScaleFunction` for
every `q > 0`. -/
theorem exists_meLevyProcess_bv {ι : Type*} [Fintype ι] [DecidableEq ι]
    {d lam : ℝ} (hd : 0 < d) (hlam : 0 < lam)
    {α : ι → ℝ} {T : Matrix ι ι ℝ} {t : ι → ℝ} (hME : IsMatrixExponentialRep α T t) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (X : ℝ → Ω → ℝ),
      IsProbabilityMeasure P ∧
      HasLaplaceExponent P X (meLaplaceExponent d 0 lam α T t) ∧
      ∀ ⦃q : ℝ⦄, 0 < q →
        IsScaleFunction (meLaplaceExponent d 0 lam α T t) q
          (canonicalScaleFunction P X (meLaplaceExponent d 0 lam α T t) q) := by
  let Q : Measure ℝ := ENNReal.ofReal lam • matrixExpMeasure α T t
  have hQ : IsSubordinatorLevyMeasure Q := isSubordinatorLevyMeasure_smul_matrixExpMeasure lam hME
  have : SigmaFinite Q := sigmaFinite_of_isLevyMeasure hQ.1.1
  let P : Measure (Measure (ℝ × ℝ)) := ((volume.restrict (Ioi (0 : ℝ))).prod Q).poissonLaw
  let X : ℝ → Measure (ℝ × ℝ) → ℝ := fun s ω ↦ d * s - prmSubordinator Q s ω
  have hsub := hasZeroDriftSubordinatorLaw_prmSubordinator hQ
  have hraw := hasLaplaceExponent_drift_sub_of_hasZeroDriftSubordinatorLaw hsub d
  have hψ_eq : ∀ w ≥ (0 : ℝ),
      d * w - ∫ x in Ioi (0 : ℝ), (1 - Real.exp (-w * x)) ∂Q =
        meLaplaceExponent d 0 lam α T t w := fun w hw ↦ by
    rw [meLaplaceExponent_apply]
    have hi := integral_Ioi_one_sub_exp_smul_matrixExpMeasure hlam hME hw
    dsimp only [Q]
    linarith
  have hX : HasLaplaceExponent P X (meLaplaceExponent d 0 lam α T t) := by
    rw [hasLaplaceExponent_iff] at hraw ⊢
    refine ⟨hraw.1, fun s hs w hw ↦ ?_⟩
    obtain ⟨hint, heq⟩ := hraw.2 hs hw
    exact ⟨hint, heq.trans (by rw [hψ_eq w hw])⟩
  have htop : Tendsto (meLaplaceExponent d 0 lam α T t) atTop atTop :=
    tendsto_meLaplaceExponent_atTop (Or.inl ⟨rfl, hd⟩) lam α T t
  exact ⟨Measure (ℝ × ℝ), inferInstance, P, X, hX.isProbabilityMeasure, hX,
    fun q hq ↦ isScaleFunction_canonicalScaleFunction hX htop hq⟩

/-- **Existence of a concrete unbounded-variation ME Lévy process (`eqnXTrajectories`, `σ > 0`)**:
for any `d ∈ ℝ`, `σ > 0`, `λ > 0`, and matrix-exponential representation `(α, T, t)`, there exists
a probability space `(Ω, P)` and spectrally negative Lévy process `X` (realized on the product of
canonical Wiener space and the PRM subordinator space) with Laplace exponent
`meLaplaceExponent d σ lam α T t`, whose `canonicalScaleFunction` satisfies `IsScaleFunction` for
every `q > 0`. -/
theorem exists_meLevyProcess_uv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ℝ) {σ lam : ℝ} (hσ : 0 < σ) (hlam : 0 < lam)
    {α : ι → ℝ} {T : Matrix ι ι ℝ} {t : ι → ℝ} (hME : IsMatrixExponentialRep α T t) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (X : ℝ → Ω → ℝ),
      IsProbabilityMeasure P ∧
      HasLaplaceExponent P X (meLaplaceExponent d σ lam α T t) ∧
      ∀ ⦃q : ℝ⦄, 0 < q →
        IsScaleFunction (meLaplaceExponent d σ lam α T t) q
          (canonicalScaleFunction P X (meLaplaceExponent d σ lam α T t) q) := by
  let Q : Measure ℝ := ENNReal.ofReal lam • matrixExpMeasure α T t
  have hQ : IsSubordinatorLevyMeasure Q := isSubordinatorLevyMeasure_smul_matrixExpMeasure lam hME
  have : SigmaFinite Q := sigmaFinite_of_isLevyMeasure hQ.1.1
  let P₁ : Measure (ℕ → C(unitInterval, ℝ)) := stdWienerInfinitePi
  let P₂ : Measure (Measure (ℝ × ℝ)) := ((volume.restrict (Ioi (0 : ℝ))).prod Q).poissonLaw
  let L₁ : ℝ → (ℕ → C(unitInterval, ℝ)) → ℝ := driftedBrownianReal d σ gluedWienerProcess
  let L₂ : ℝ → Measure (ℝ × ℝ) → ℝ := fun s ω ↦ 0 * s - prmSubordinator Q s ω
  have h₁ : HasLaplaceExponent P₁ L₁ (fun w ↦ d * w + (1 / 2) * σ ^ 2 * w ^ 2) :=
    isBrownianReal_gluedWienerProcess.hasLaplaceExponent_driftedBrownianReal
      measurable_gluedWienerProcess continuous_gluedWienerProcess gluedWienerProcess_zero d σ
  have h₂_raw := hasLaplaceExponent_drift_sub_of_hasZeroDriftSubordinatorLaw
    (hasZeroDriftSubordinatorLaw_prmSubordinator hQ) 0
  have hsum := hasLaplaceExponent_prod_add h₁ h₂_raw
  have hψ_eq : ∀ w ≥ (0 : ℝ),
      (d * w + (1 / 2) * σ ^ 2 * w ^ 2) +
        (0 * w - ∫ x in Ioi (0 : ℝ), (1 - Real.exp (-w * x)) ∂Q) =
        meLaplaceExponent d σ lam α T t w := fun w hw ↦ by
    rw [meLaplaceExponent_apply]
    have hi := integral_Ioi_one_sub_exp_smul_matrixExpMeasure hlam hME hw
    dsimp only [Q]
    linarith
  have hX : HasLaplaceExponent (P₁.prod P₂) (fun s p ↦ L₁ s p.1 + L₂ s p.2)
      (meLaplaceExponent d σ lam α T t) := by
    rw [hasLaplaceExponent_iff] at hsum ⊢
    refine ⟨hsum.1, fun s hs w hw ↦ ?_⟩
    obtain ⟨hint, heq⟩ := hsum.2 hs hw
    exact ⟨hint, heq.trans (by rw [hψ_eq w hw])⟩
  have htop : Tendsto (meLaplaceExponent d σ lam α T t) atTop atTop :=
    tendsto_meLaplaceExponent_atTop (Or.inr hσ.ne') lam α T t
  exact ⟨(ℕ → C(unitInterval, ℝ)) × Measure (ℝ × ℝ), inferInstance, P₁.prod P₂,
    fun s p ↦ L₁ s p.1 + L₂ s p.2, hX.isProbabilityMeasure, hX,
    fun q hq ↦ isScaleFunction_canonicalScaleFunction hX htop hq⟩

end Papers.arxiv_2604_08889
