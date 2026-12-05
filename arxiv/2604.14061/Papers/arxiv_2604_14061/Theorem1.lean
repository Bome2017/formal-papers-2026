module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingbo Liu, "Two-Sided Bounds for Entropic
   Optimal Transport via a Rate-Distortion Integral", arXiv:2604.14061 (v1),
   https://arxiv.org/abs/2604.14061. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2604.14061/README.md.
-/

public import Papers.arxiv_2604_14061.MajorizingBridge
public import Papers.arxiv_2604_14061.OptimalTransport
public import Papers.arxiv_2604_14061.RateDistortion

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Papers.arxiv_2604_14061.EmpiricalBallConcentration
import Papers.arxiv_2604_14061.Lifting
import Papers.arxiv_2604_14061.WassersteinApprox
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# Theorem 1: Rate-Distortion Integral Lower Bound for Information-Constrained Optimal Transport

This module formalizes Theorem 1 (`\label{thm1}`, eq. `\eqref{e16}`) of Jingbo Liu,
*Two-Sided Bounds for Entropic Optimal Transport via a Rate-Distortion Integral*
(`arXiv:2604.14061v1`, `CC0 1.0`):

* `infoConstrainedOT_ge_mul_integral_param`: for any constant `c > 0` satisfying
  `c * majorizingDelta2 A ≤ ProbabilityTheory.gaussianWidthFinset A` across all finite subsets
  `A : Finset F` of finite-dimensional real inner product spaces `F : Type u`,
  `c * ∫ σ in Set.Ioi 0, Real.sqrt (min R (selfRateDistortion μ σ)) ≤
    infoConstrainedOT (ProbabilityTheory.stdGaussian E) μ R`.
* `infoConstrainedOT_ge_mul_integral`: unconditional instantiation with `c = delta2LowerConst`.

## Main declarations

* `Papers.«arxiv-2604.14061».infoConstrainedOT_ge_mul_integral_param`
* `Papers.«arxiv-2604.14061».infoConstrainedOT_ge_mul_integral`

## Source correspondence

* `ISIT2026.tex`:
  - Theorem 1 (`\label{thm1}`, lines 290–300, eq. `\eqref{e16}`), proof (Section IV-A,
    lines 502–628): `infoConstrainedOT_ge_mul_integral_param`,
    `infoConstrainedOT_ge_mul_integral`.

## Formalization notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

universe u

namespace Papers.arxiv_2604_14061

section ProductGaussianWidth

private lemma pi_stdGaussian_map_toLp
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (N : ℕ) :
    (Measure.pi fun _ : Fin N ↦ ProbabilityTheory.stdGaussian E).map
        (WithLp.toLp 2 : (Fin N → E) → PiLp 2 (fun _ : Fin N ↦ E)) =
      ProbabilityTheory.stdGaussian (PiLp 2 (fun _ : Fin N ↦ E)) := by
  let F := PiLp 2 (fun _ : Fin N ↦ E)
  have _ : IsProbabilityMeasure
      ((Measure.pi fun _ : Fin N ↦ ProbabilityTheory.stdGaussian E).map
        (WithLp.toLp 2 : (Fin N → E) → F)) :=
    (Measure.isProbabilityMeasure_map_iff
      (WithLp.measurable_toLp 2 (Fin N → E)).aemeasurable).2 inferInstance
  refine Measure.ext_of_charFun (funext fun t ↦ ?_)
  rw [MeasureTheory.charFun_pi, ProbabilityTheory.charFun_stdGaussian]
  simp_rw [ProbabilityTheory.charFun_stdGaussian, ← Complex.exp_sum]
  congr 1
  have hsq : (‖t‖ : ℂ) ^ 2 = ∑ x : Fin N, (‖t.ofLp x‖ : ℂ) ^ 2 := by
    exact_mod_cast PiLp.norm_sq_eq_of_L2 (fun _ : Fin N ↦ E) t
  rw [hsq]
  simp [Finset.sum_neg_distrib, ← Finset.sum_div]

private lemma inv_mul_gaussianWidthFinset_image_toLp
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {N L : ℕ} [Nonempty (Fin L)]
    [DecidableEq (PiLp 2 (fun _ : Fin N ↦ E))]
    (ω : Fin L → (Fin N → E)) :
    (N : ℝ)⁻¹ * ProbabilityTheory.gaussianWidthFinset
        (Finset.univ.image (fun j : Fin L ↦ WithLp.toLp 2 (ω j))) =
      ∫ y : Fin N → E,
        Finset.univ.sup' Finset.univ_nonempty (fun j : Fin L ↦ normalizedSeqInner y (ω j))
        ∂(Measure.pi fun _ : Fin N ↦ ProbabilityTheory.stdGaussian E) := by
  let F := PiLp 2 (fun _ : Fin N ↦ E)
  let A : Finset F := Finset.univ.image (fun j : Fin L ↦ WithLp.toLp 2 (ω j))
  have hA_ne : A.Nonempty := Finset.univ_nonempty.image _
  rw [ProbabilityTheory.gaussianWidthFinset_of_nonempty hA_ne, ← pi_stdGaussian_map_toLp N]
  have hf_meas : Measurable (fun g : F ↦ A.sup' hA_ne (fun t ↦ ⟪t, g⟫)) := by
    let G : F → F → ℝ := fun t g ↦ ⟪t, g⟫
    have hc : Continuous (A.sup' hA_ne G) :=
      Continuous.finset_sup' hA_ne fun t _ ↦ by dsimp only [G]; fun_prop
    rw [show (fun g : F ↦ A.sup' hA_ne (fun t ↦ ⟪t, g⟫)) = A.sup' hA_ne G from
      funext fun g ↦ by rw [Finset.sup'_apply]]
    exact hc.measurable
  rw [integral_map (WithLp.measurable_toLp 2 (Fin N → E)).aemeasurable
      hf_meas.aestronglyMeasurable, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  have hsup : A.sup' hA_ne (fun t ↦ ⟪t, WithLp.toLp 2 y⟫) =
      Finset.univ.sup' Finset.univ_nonempty
        (fun j : Fin L ↦ ∑ i : Fin N, ⟪y i, ω j i⟫) := by
    refine le_antisymm (Finset.sup'_le hA_ne _ fun t ht ↦ ?_)
      (Finset.sup'_le Finset.univ_nonempty _ fun j _ ↦ ?_)
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp ht
      refine (le_of_eq ?_).trans (Finset.le_sup'
        (fun j ↦ ∑ i : Fin N, ⟪y i, ω j i⟫) (Finset.mem_univ j))
      rw [PiLp.inner_apply]
      exact Finset.sum_congr rfl fun i _ ↦ by
        simpa using real_inner_comm (y i) (ω j i)
    · refine (le_of_eq ?_).trans (Finset.le_sup'
        (fun t ↦ ⟪t, WithLp.toLp 2 y⟫)
        (Finset.mem_image_of_mem (fun j : Fin L ↦ WithLp.toLp 2 (ω j)) (Finset.mem_univ j)))
      rw [PiLp.inner_apply]
      exact Finset.sum_congr rfl fun i _ ↦ by
        simpa using real_inner_comm (ω j i) (y i)
  dsimp only
  rw [hsup]
  refine le_antisymm ?_ (Finset.sup'_le Finset.univ_nonempty _ fun j _ ↦ by
    rw [normalizedSeqInner_def]
    exact mul_le_mul_of_nonneg_left
      (Finset.le_sup' (fun j : Fin L ↦ ∑ i : Fin N, ⟪y i, ω j i⟫) (Finset.mem_univ j))
      (inv_nonneg.mpr (Nat.cast_nonneg N)))
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun j : Fin L ↦ ∑ i : Fin N, ⟪y i, ω j i⟫)
  rw [hj, ← normalizedSeqInner_def]
  exact Finset.le_sup' (fun j : Fin L ↦ normalizedSeqInner y (ω j)) (Finset.mem_univ j)

private lemma sup'_normalizedSeqInner_pi_stdGaussian_le
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {γ_bar : Measure E} {N L : ℕ} (hN : 0 < N)
    [Nonempty (Fin L)]
    (hN_int : IsIntMultipleMeasure N γ_bar) {ρ_N : Measure ((Fin N → E) × (Fin N → E))}
    (hρ_N : TauCeti.IsCoupling ρ_N (uniformTypeClassMeasure N γ_bar)
      (Measure.pi fun _ : Fin N ↦ ProbabilityTheory.stdGaussian E))
    (hdist_int : Integrable (fun q : (Fin N → E) × (Fin N → E) ↦
      (N : ℝ)⁻¹ * ∑ i : Fin N, dist (q.1 i) (q.2 i) ^ 2) ρ_N)
    {δ₀ : ℝ}
    (hdist_le : ∫ q : (Fin N → E) × (Fin N → E),
      (N : ℝ)⁻¹ * ∑ i : Fin N, dist (q.1 i) (q.2 i) ^ 2 ∂ρ_N ≤ δ₀)
    {C_S : ℝ} (hC_S : 0 ≤ C_S) (ω : Fin L → (Fin N → E)) (hω : ∀ j i, ‖ω j i‖ ≤ C_S) :
    (∫ y : Fin N → E,
      Finset.univ.sup' Finset.univ_nonempty (fun j : Fin L ↦ normalizedSeqInner y (ω j))
      ∂(Measure.pi fun _ : Fin N ↦ ProbabilityTheory.stdGaussian E)) ≤
    (∫ y_bar : Fin N → E,
      Finset.univ.sup' Finset.univ_nonempty (fun j : Fin L ↦ normalizedSeqInner y_bar (ω j))
      ∂uniformTypeClassMeasure N γ_bar) + C_S * Real.sqrt δ₀ := by
  let j₀ : Fin L := Classical.arbitrary (Fin L)
  have _ := hN_int.isProbabilityMeasure
  have _ := isProbabilityMeasure_uniformTypeClassMeasure hN_int
  have _ := hρ_N.isProbabilityMeasure
  let f : (Fin N → E) → ℝ := fun y ↦
    Finset.univ.sup' Finset.univ_nonempty (fun j : Fin L ↦ normalizedSeqInner y (ω j))
  have hf_cont : Continuous f := by
    let F : Fin L → (Fin N → E) → ℝ := fun j y ↦ normalizedSeqInner y (ω j)
    have hc : Continuous (Finset.univ.sup' Finset.univ_nonempty F) :=
      Continuous.finset_sup' Finset.univ_nonempty fun j _ ↦ by
        dsimp only [F]; simp_rw [normalizedSeqInner_def]; fun_prop
    rwa [show f = Finset.univ.sup' Finset.univ_nonempty F from
      funext fun y ↦ by rw [Finset.sup'_apply]]
  have hf_int_unif : Integrable f (uniformTypeClassMeasure N γ_bar) := by
    rw [uniformTypeClassMeasure_def, MeasureTheory.uniformProbMeasure_def]
    exact MeasureTheory.integrable_finiteProbMeasure _ _ _
  have hnorm_std : Integrable (fun z : E ↦ ‖z‖) (ProbabilityTheory.stdGaussian E) := by
    have h2 : Integrable (fun z : E ↦ ‖‖z‖‖ ^ 2) (ProbabilityTheory.stdGaussian E) := by
      simpa using (integrable_norm_sq_stdGaussian (E := E))
    exact ((memLp_two_iff_integrable_sq_norm
      continuous_norm.aestronglyMeasurable).2 h2).integrable one_le_two
  have hbound_int : Integrable (fun y : Fin N → E ↦ C_S * ((N : ℝ)⁻¹ * ∑ i : Fin N, ‖y i‖))
      (Measure.pi fun _ : Fin N ↦ ProbabilityTheory.stdGaussian E) := by
    refine (integrable_finsetSum _ fun i _ ↦ ?_).const_mul _ |>.const_mul _
    have hmp :=
      (measurePreserving_eval (fun _ : Fin N ↦ ProbabilityTheory.stdGaussian E) i).map_eq.symm
    exact (hmp ▸ hnorm_std).comp_measurable (measurable_pi_apply i)
  have hf_int_pi : Integrable f (Measure.pi fun _ : Fin N ↦ ProbabilityTheory.stdGaussian E) := by
    refine hbound_int.mono' hf_cont.measurable.aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_eq_abs, abs_le]
    have hle_B : ∀ j : Fin L, |normalizedSeqInner y (ω j)| ≤
        C_S * ((N : ℝ)⁻¹ * ∑ i : Fin N, ‖y i‖) := fun j ↦ by
      rw [normalizedSeqInner_def, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))]
      calc (N : ℝ)⁻¹ * |∑ i : Fin N, ⟪y i, ω j i⟫|
          ≤ (N : ℝ)⁻¹ * ∑ i : Fin N, |⟪y i, ω j i⟫| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _)
              (inv_nonneg.mpr (Nat.cast_nonneg N))
        _ ≤ (N : ℝ)⁻¹ * ∑ i : Fin N, ‖y i‖ * C_S := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_)
              (inv_nonneg.mpr (Nat.cast_nonneg N))
            exact (abs_real_inner_le_norm (y i) (ω j i)).trans
              (mul_le_mul_of_nonneg_left (hω j i) (norm_nonneg (y i)))
        _ = C_S * ((N : ℝ)⁻¹ * ∑ i : Fin N, ‖y i‖) := by rw [← Finset.sum_mul]; ring
    refine ⟨?_, Finset.sup'_le _ _ fun j _ ↦ (le_abs_self _).trans (hle_B j)⟩
    have hj0 := Finset.le_sup' (fun j : Fin L ↦ normalizedSeqInner y (ω j)) (Finset.mem_univ j₀)
    linarith [neg_abs_le (normalizedSeqInner y (ω j₀)), hle_B j₀]
  let g : (Fin N → E) × (Fin N → E) → ℝ := fun q ↦ (N : ℝ)⁻¹ * ∑ i : Fin N, dist (q.1 i) (q.2 i)
  have hg_cont : Continuous g :=
    continuous_const.mul (continuous_finsetSum _ fun i _ ↦
      ((continuous_apply i).comp continuous_fst).dist ((continuous_apply i).comp continuous_snd))
  have hg_nonneg : ∀ q, 0 ≤ g q := fun q ↦
    mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N)) (Finset.sum_nonneg fun _ _ ↦ dist_nonneg)
  have hg_sq_le : ∀ q, g q ^ 2 ≤ (N : ℝ)⁻¹ * ∑ i : Fin N, dist (q.1 i) (q.2 i) ^ 2 := fun q ↦ by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin N))
      (fun _ ↦ (1 : ℝ)) (fun i ↦ dist (q.1 i) (q.2 i))
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one] at hcs
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    calc g q ^ 2 = (N : ℝ)⁻¹ ^ 2 * (∑ i : Fin N, dist (q.1 i) (q.2 i)) ^ 2 := by
          dsimp only [g]; rw [mul_pow]
      _ ≤ (N : ℝ)⁻¹ ^ 2 * ((N : ℝ) * ∑ i : Fin N, dist (q.1 i) (q.2 i) ^ 2) :=
          mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
      _ = (N : ℝ)⁻¹ * ∑ i : Fin N, dist (q.1 i) (q.2 i) ^ 2 := by field_simp [hN_pos.ne']
  have hgL2 : MemLp g 2 ρ_N := by
    refine (memLp_two_iff_integrable_sq_norm hg_cont.measurable.aestronglyMeasurable).2 ?_
    refine hdist_int.mono' ((hg_cont.norm.pow 2).measurable.aestronglyMeasurable)
      (ae_of_all _ fun q ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (hg_nonneg q)]
    exact hg_sq_le q
  have hg_int_le : ∫ q, g q ∂ρ_N ≤ Real.sqrt δ₀ := by
    have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq hgL2 (memLp_const (1 : ℝ))
    simp only [mul_one, one_pow, integral_const, probReal_univ, smul_eq_mul] at hcs
    have hsq_le : (∫ q, g q ∂ρ_N) ^ 2 ≤ δ₀ := by
      refine hcs.trans ((integral_mono ?_ hdist_int hg_sq_le).trans hdist_le)
      exact ((memLp_two_iff_integrable_sq_norm
        hg_cont.measurable.aestronglyMeasurable).1 hgL2).congr
        (ae_of_all _ fun q ↦ by simp [Real.norm_of_nonneg (hg_nonneg q)])
    exact (Real.sqrt_sq (integral_nonneg hg_nonneg)).symm.le.trans (Real.sqrt_le_sqrt hsq_le)
  have hpt : ∀ q : (Fin N → E) × (Fin N → E), f q.2 - f q.1 ≤ C_S * g q := fun q ↦ by
    refine sub_le_iff_le_add'.mpr (Finset.sup'_le Finset.univ_nonempty _ fun j _ ↦ ?_)
    have hfq1 : normalizedSeqInner q.1 (ω j) ≤ f q.1 :=
      Finset.le_sup' (fun j ↦ normalizedSeqInner q.1 (ω j)) (Finset.mem_univ j)
    have hdiff : normalizedSeqInner q.2 (ω j) - normalizedSeqInner q.1 (ω j) ≤ C_S * g q := by
      rw [normalizedSeqInner_def, normalizedSeqInner_def, ← mul_sub, ← Finset.sum_sub_distrib]
      have hsum : ∑ i : Fin N, (⟪q.2 i, ω j i⟫ - ⟪q.1 i, ω j i⟫) ≤
          C_S * ∑ i : Fin N, dist (q.1 i) (q.2 i) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [← inner_sub_left, dist_comm, dist_eq_norm]
        exact (le_abs_self _).trans ((abs_real_inner_le_norm (q.2 i - q.1 i) (ω j i)).trans
          ((mul_le_mul_of_nonneg_left (hω j i) (norm_nonneg _)).trans_eq (mul_comm _ _)))
      exact (mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr (Nat.cast_nonneg N))).trans_eq
        (by dsimp only [g]; ring)
    linarith
  have hf1 : Integrable (fun q : (Fin N → E) × (Fin N → E) ↦ f q.1) ρ_N :=
    hρ_N.integrable_comp_fst hf_int_unif
  have hf2 : Integrable (fun q : (Fin N → E) × (Fin N → E) ↦ f q.2) ρ_N :=
    hρ_N.integrable_comp_snd hf_int_pi
  calc ∫ y : Fin N → E, f y ∂(Measure.pi fun _ : Fin N ↦ ProbabilityTheory.stdGaussian E)
      = ∫ q : (Fin N → E) × (Fin N → E), f q.2 ∂ρ_N :=
        (hρ_N.integral_comp_snd hf_cont.measurable.aestronglyMeasurable).symm
    _ = ∫ q : (Fin N → E) × (Fin N → E), (f q.1 + (f q.2 - f q.1)) ∂ρ_N :=
        integral_congr_ae (ae_of_all _ fun q ↦ by ring)
    _ = ∫ q : (Fin N → E) × (Fin N → E), f q.1 ∂ρ_N +
          ∫ q : (Fin N → E) × (Fin N → E), (f q.2 - f q.1) ∂ρ_N :=
        integral_add hf1 (hf2.sub hf1)
    _ ≤ ∫ y_bar : Fin N → E, f y_bar ∂uniformTypeClassMeasure N γ_bar +
          ∫ q : (Fin N → E) × (Fin N → E), C_S * g q ∂ρ_N := by
        rw [hρ_N.integral_comp_fst hf_cont.measurable.aestronglyMeasurable]
        exact add_le_add le_rfl (integral_mono (hf2.sub hf1)
          ((hgL2.integrable one_le_two).const_mul C_S) hpt)
    _ ≤ ∫ y_bar : Fin N → E, f y_bar ∂uniformTypeClassMeasure N γ_bar + C_S * Real.sqrt δ₀ := by
        rw [integral_const_mul]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hg_int_le hC_S)

private lemma pi_uniformTypeClassMeasure_eq
    {E : Type*} [MeasurableSpace E] [MeasurableSingletonClass E] {N L : ℕ} {μ : Measure E}
    (hN : IsIntMultipleMeasure N μ) :
    (Measure.pi fun _ : Fin L ↦ uniformTypeClassMeasure N μ) =
      MeasureTheory.uniformProbMeasure
        (fun v : Fin L → measureTypeClassFinset N μ ↦ fun j : Fin L ↦ (v j).1) := by
  classical
  have _ : Nonempty (measureTypeClassFinset N μ) :=
    (measureTypeClassFinset_nonempty hN).to_subtype
  have _ : IsProbabilityMeasure (uniformTypeClassMeasure N μ) :=
    isProbabilityMeasure_uniformTypeClassMeasure hN
  refine Measure.pi_eq fun A _ ↦ ?_
  rw [MeasureTheory.uniformProbMeasure_def,
    MeasureTheory.finiteProbMeasure_apply_of_measurableSingletonClass]
  have hcard : ENNReal.ofReal ((Fintype.card (Fin L → measureTypeClassFinset N μ) : ℝ)⁻¹) =
      ∏ _ : Fin L, ENNReal.ofReal ((Fintype.card (measureTypeClassFinset N μ) : ℝ)⁻¹) := by
    rw [Finset.prod_const, Finset.card_univ, ← ENNReal.ofReal_pow (by positivity),
      inv_pow, ← Nat.cast_pow, Fintype.card_fun]
  simp_rw [show ∀ j : Fin L, uniformTypeClassMeasure N μ (A j) =
      ∑ a : measureTypeClassFinset N μ,
        ENNReal.ofReal ((Fintype.card (measureTypeClassFinset N μ) : ℝ)⁻¹) *
          (A j).indicator 1 a.1 from fun j ↦ by
    rw [uniformTypeClassMeasure_def, MeasureTheory.uniformProbMeasure_def,
      MeasureTheory.finiteProbMeasure_apply_of_measurableSingletonClass], Fintype.prod_sum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  by_cases hv : ∀ j, (v j).1 ∈ A j
  · rw [Set.indicator_of_mem (fun j _ ↦ hv j), Pi.one_apply, mul_one, hcard]
    exact Finset.prod_congr rfl fun j _ ↦ by
      rw [Set.indicator_of_mem (hv j), Pi.one_apply, mul_one]
  · obtain ⟨j₀, hj₀⟩ := not_forall.mp hv
    have hnot : (fun j ↦ (v j).1) ∉ Set.univ.pi A := fun hm ↦ hj₀ (hm j₀ trivial)
    rw [Set.indicator_of_notMem hnot, mul_zero]
    exact (Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [hj₀])).symm

private lemma lintegral_Ioi_avgEmpiricalBallMin_le {E : Type u} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {γ_bar μ : Measure E} {R : ℝ} (hR : 0 ≤ R)
    {c : ℝ} (hc : 0 < c)
    (hdelta : ∀ {F : Type u} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
      [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] (A : Finset F),
      c * majorizingDelta2 A ≤ ProbabilityTheory.gaussianWidthFinset A)
    {S : Finset E} (hS_ne : S.Nonempty) (hS_compl : μ (S : Set E)ᶜ = 0)
    {N : ℕ} (hN_int_γ : IsIntMultipleMeasure N γ_bar) (hN_int_μ : IsIntMultipleMeasure N μ)
    {ρ_N : Measure ((Fin N → E) × (Fin N → E))}
    (hρ_N : TauCeti.IsCoupling ρ_N (uniformTypeClassMeasure N γ_bar)
      (Measure.pi fun _ : Fin N ↦ ProbabilityTheory.stdGaussian E))
    (hdist_int : Integrable (fun q : (Fin N → E) × (Fin N → E) ↦
      (N : ℝ)⁻¹ * ∑ i : Fin N, dist (q.1 i) (q.2 i) ^ 2) ρ_N)
    {δ₀ : ℝ}
    (hdist_le : ∫ q : (Fin N → E) × (Fin N → E),
      (N : ℝ)⁻¹ * ∑ i : Fin N, dist (q.1 i) (q.2 i) ^ 2 ∂ρ_N ≤ δ₀) :
    let C_S : ℝ := S.sup' hS_ne fun z ↦ ‖z‖
    ∫⁻ σ in Set.Ioi (0 : ℝ), avgEmpiricalBallMin μ R hR N σ ≤
      ENNReal.ofReal ((liftingSampleExpectation γ_bar μ R N + C_S * Real.sqrt δ₀) / c) := by
  classical
  intro C_S
  have _ := hN_int_γ.isProbabilityMeasure
  have _ := hN_int_μ.isProbabilityMeasure
  have _ := isProbabilityMeasure_uniformTypeClassMeasure hN_int_γ
  have _ := isProbabilityMeasure_uniformTypeClassMeasure hN_int_μ
  have _ : Nonempty (measureTypeClassFinset N μ) :=
    (measureTypeClassFinset_nonempty hN_int_μ).to_subtype
  have _ : Nonempty (measureTypeClassFinset N γ_bar) :=
    (measureTypeClassFinset_nonempty hN_int_γ).to_subtype
  let L : ℕ := Nat.floor (Real.exp ((N : ℝ) * R))
  have _ : Nonempty (Fin L) := ⟨⟨0, floor_exp_mul_pos hR⟩⟩
  let V := Fin L → measureTypeClassFinset N μ
  let φ : V → (Fin L → (Fin N → E)) := fun v j ↦ (v j).1
  have hPi_eq : (Measure.pi fun _ : Fin L ↦ uniformTypeClassMeasure N μ) =
      MeasureTheory.uniformProbMeasure φ := pi_uniformTypeClassMeasure_eq hN_int_μ
  have havg_eq : ∀ σ : ℝ, avgEmpiricalBallMin μ R hR N σ =
      ∑ v : V, ENNReal.ofReal ((Fintype.card V : ℝ)⁻¹) *
        empiricalBallMin N L (φ v) σ := fun σ ↦ by
    rw [avgEmpiricalBallMin_def]
    dsimp only
    rw [hPi_eq, MeasureTheory.uniformProbMeasure_def, MeasureTheory.lintegral_finiteProbMeasure]
  have hfubini : (∫⁻ σ in Set.Ioi (0 : ℝ), avgEmpiricalBallMin μ R hR N σ) =
      ∑ v : V, ENNReal.ofReal ((Fintype.card V : ℝ)⁻¹) *
        ∫⁻ σ in Set.Ioi (0 : ℝ), empiricalBallMin N L (φ v) σ := by
    simp_rw [havg_eq]
    rw [MeasureTheory.lintegral_finsetSum' Finset.univ fun v _ ↦
      (aemeasurable_empiricalBallMin N L (φ v)).const_mul _]
    exact Finset.sum_congr rfl fun v _ ↦
      MeasureTheory.lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  have hC_S_nn : 0 ≤ C_S :=
    (norm_nonneg hS_ne.choose).trans (Finset.le_sup' (fun z ↦ ‖z‖) hS_ne.choose_spec)
  have hterm_le : ∀ v : V, (∫⁻ σ in Set.Ioi (0 : ℝ), empiricalBallMin N L (φ v) σ).toReal ≤
      ((∫ y_bar : Fin N → E, Finset.univ.sup' Finset.univ_nonempty
          (fun j : Fin L ↦ normalizedSeqInner y_bar (φ v j))
          ∂uniformTypeClassMeasure N γ_bar) + C_S * Real.sqrt δ₀) / c := fun v ↦ by
    let A := Finset.univ.image (fun j : Fin L ↦ WithLp.toLp 2 (φ v j))
    have h1 := (setLIntegral_empiricalBallMin_lt_top_and_le hN_int_μ.pos (φ v)).2
    have h2 : majorizingDelta2 A ≤ ProbabilityTheory.gaussianWidthFinset A / c :=
      (le_div_iff₀' hc).mpr (hdelta A)
    have h4 := sup'_normalizedSeqInner_pi_stdGaussian_le hN_int_μ.pos hN_int_γ hρ_N hdist_int
      hdist_le hC_S_nn (φ v) fun j i ↦ Finset.le_sup' (fun z ↦ ‖z‖)
        (mem_measureTypeClassFinset_mem_support hN_int_μ hS_compl (v j).2 i)
    rw [← inv_mul_gaussianWidthFinset_image_toLp (φ v)] at h4
    calc (∫⁻ σ in Set.Ioi (0 : ℝ), empiricalBallMin N L (φ v) σ).toReal
        ≤ majorizingDelta2 A / (N : ℝ) := h1
      _ ≤ ((N : ℝ)⁻¹ * ProbabilityTheory.gaussianWidthFinset A) / c :=
          (div_le_div_of_nonneg_right h2 (Nat.cast_nonneg N)).trans_eq (by ring)
      _ ≤ _ := div_le_div_of_nonneg_right h4 hc.le
  have hsum_enn : (∑ v : V, ENNReal.ofReal ((Fintype.card V : ℝ)⁻¹) *
        ∫⁻ σ in Set.Ioi (0 : ℝ), empiricalBallMin N L (φ v) σ) =
      ENNReal.ofReal (∑ v : V, (Fintype.card V : ℝ)⁻¹ *
        (∫⁻ σ in Set.Ioi (0 : ℝ), empiricalBallMin N L (φ v) σ).toReal) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun v _ ↦ mul_nonneg (by positivity) ENNReal.toReal_nonneg]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_toReal (setLIntegral_empiricalBallMin_lt_top_and_le hN_int_μ.pos (φ v)).1]
  have hlift_eq : ∑ v : V, (Fintype.card V : ℝ)⁻¹ *
      (∫ y_bar : Fin N → E, Finset.univ.sup' Finset.univ_nonempty
        (fun j : Fin L ↦ normalizedSeqInner y_bar (φ v j))
        ∂uniformTypeClassMeasure N γ_bar) = liftingSampleExpectation γ_bar μ R N := by
    let f : (Fin N → E) × (Fin L → (Fin N → E)) → ℝ := fun p ↦
      Finset.univ.sup' Finset.univ_nonempty fun j : Fin L ↦ normalizedSeqInner p.1 (p.2 j)
    let G : Fin L → (Fin N → E) × (Fin L → (Fin N → E)) → ℝ :=
      fun j p ↦ normalizedSeqInner p.1 (p.2 j)
    have hf_cont : Continuous f := by
      have hc : Continuous (Finset.univ.sup' Finset.univ_nonempty G) :=
        Continuous.finset_sup' Finset.univ_nonempty fun j _ ↦ by
          dsimp only [G]; simp_rw [normalizedSeqInner_def]; fun_prop
      rwa [show f = Finset.univ.sup' Finset.univ_nonempty G from
        funext fun p ↦ by rw [Finset.sup'_apply]]
    let Pi_N := Measure.pi fun _ : Fin L ↦ uniformTypeClassMeasure N μ
    let ν_γ := uniformTypeClassMeasure N γ_bar
    let B_γ := (measureTypeClassFinset N γ_bar).sup'
      (measureTypeClassFinset_nonempty hN_int_γ) fun y_bar ↦ (N : ℝ)⁻¹ * ∑ i : Fin N, ‖y_bar i‖
    have : IsProbabilityMeasure ν_γ :=
      inferInstanceAs (IsProbabilityMeasure (uniformTypeClassMeasure N γ_bar))
    have : IsProbabilityMeasure Pi_N := inferInstanceAs
      (IsProbabilityMeasure (Measure.pi fun _ : Fin L ↦ uniformTypeClassMeasure N μ))
    have hν_ae : ν_γ (measureTypeClassFinset N γ_bar : Set (Fin N → E))ᶜ = 0 := by
      dsimp only [ν_γ]; rw [uniformTypeClassMeasure_def, MeasureTheory.uniformProbMeasure_def,
        MeasureTheory.finiteProbMeasure_apply_of_measurableSingletonClass]
      exact Finset.sum_eq_zero fun y _ ↦ by simp
    have hPi_ae : Pi_N {ω : Fin L → (Fin N → E) | ∃ v : V, φ v = ω}ᶜ = 0 := by
      dsimp only [Pi_N]; rw [hPi_eq, MeasureTheory.uniformProbMeasure_def,
        MeasureTheory.finiteProbMeasure_apply_of_measurableSingletonClass]
      exact Finset.sum_eq_zero fun v _ ↦ by
        simp [Set.indicator_of_notMem, show ∃ w : V, φ w = φ v from ⟨v, rfl⟩]
    have hp1 : ∀ᵐ p ∂(ν_γ.prod Pi_N),
        p.1 ∈ (measureTypeClassFinset N γ_bar : Set (Fin N → E)) :=
      ae_iff.mpr (measure_mono_null
        (t := (measureTypeClassFinset N γ_bar : Set (Fin N → E))ᶜ ×ˢ Set.univ)
        (fun _ hp ↦ ⟨hp, Set.mem_univ _⟩) (by rw [Measure.prod_prod, hν_ae, zero_mul]))
    have hp2 : ∀ᵐ p ∂(ν_γ.prod Pi_N), ∃ v : V, φ v = p.2 :=
      ae_iff.mpr (measure_mono_null
        (t := Set.univ ×ˢ {ω : Fin L → (Fin N → E) | ∃ v : V, φ v = ω}ᶜ)
        (fun _ hp ↦ ⟨Set.mem_univ _, hp⟩) (by rw [Measure.prod_prod, hPi_ae, mul_zero]))
    have hf_bd : ∀ᵐ p ∂(ν_γ.prod Pi_N), ‖f p‖ ≤ B_γ * C_S := by
      filter_upwards [hp1, hp2] with p hp1 ⟨v, hv⟩
      have hle_j : ∀ j : Fin L, |normalizedSeqInner p.1 (p.2 j)| ≤ B_γ * C_S := fun j ↦ by
        rw [normalizedSeqInner_def, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))]
        have hsum : |∑ i : Fin N, ⟪p.1 i, p.2 j i⟫| ≤ (∑ i : Fin N, ‖p.1 i‖) * C_S := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ ↦ ?_).trans_eq
            (Finset.sum_mul _ _ _).symm)
          exact (abs_real_inner_le_norm (p.1 i) (p.2 j i)).trans (mul_le_mul_of_nonneg_left
            (hv ▸ Finset.le_sup' (fun z ↦ ‖z‖)
              (mem_measureTypeClassFinset_mem_support hN_int_μ hS_compl (v j).2 i))
            (norm_nonneg _))
        exact (mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr (Nat.cast_nonneg N))).trans
          ((by ring : (N : ℝ)⁻¹ * ((∑ i, ‖p.1 i‖) * C_S) =
            ((N : ℝ)⁻¹ * ∑ i, ‖p.1 i‖) * C_S).trans_le (mul_le_mul_of_nonneg_right
            (Finset.le_sup' (fun y_bar ↦ (N : ℝ)⁻¹ * ∑ i, ‖y_bar i‖)
              (Finset.mem_coe.mp hp1)) hC_S_nn))
      rw [Real.norm_eq_abs, abs_le]
      have hmin := Finset.le_sup' (fun j : Fin L ↦ normalizedSeqInner p.1 (p.2 j))
        (Finset.mem_univ (Classical.arbitrary (Fin L)))
      refine ⟨?_, Finset.sup'_le _ _ fun j _ ↦ (le_abs_self _).trans (hle_j j)⟩
      linarith [neg_abs_le (normalizedSeqInner p.1 (p.2 (Classical.arbitrary (Fin L)))),
        hle_j (Classical.arbitrary (Fin L))]
    have hf_int := Integrable.of_bound hf_cont.measurable.aestronglyMeasurable (B_γ * C_S) hf_bd
    rw [liftingSampleExpectation_eq_of_nonneg γ_bar μ hR N]
    change _ = ∫ p, f p ∂(ν_γ.prod Pi_N)
    rw [MeasureTheory.integral_prod_symm _ hf_int]
    dsimp only [Pi_N]
    rw [hPi_eq, MeasureTheory.integral_uniformProbMeasure, smul_eq_mul, ← Finset.mul_sum]
  rw [hfubini, hsum_enn]
  refine ENNReal.ofReal_le_ofReal ?_
  calc ∑ v : V, (Fintype.card V : ℝ)⁻¹ *
          (∫⁻ σ in Set.Ioi (0 : ℝ), empiricalBallMin N L (φ v) σ).toReal
      ≤ ∑ v : V, (Fintype.card V : ℝ)⁻¹ * (((∫ y_bar : Fin N → E,
          Finset.univ.sup' Finset.univ_nonempty (fun j ↦ normalizedSeqInner y_bar (φ v j))
          ∂uniformTypeClassMeasure N γ_bar) + C_S * Real.sqrt δ₀) / c) :=
        Finset.sum_le_sum fun v _ ↦ mul_le_mul_of_nonneg_left (hterm_le v) (by positivity)
    _ = ((∑ v : V, (Fintype.card V : ℝ)⁻¹ * ∫ y_bar : Fin N → E,
          Finset.univ.sup' Finset.univ_nonempty (fun j ↦ normalizedSeqInner y_bar (φ v j))
          ∂uniformTypeClassMeasure N γ_bar) + C_S * Real.sqrt δ₀) / c := by
        simp_rw [add_div, mul_add, Finset.sum_add_distrib, ← mul_div_assoc, ← Finset.sum_div,
          Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          mul_inv_cancel_left₀ ((Nat.cast_pos (α := ℝ)).mpr (Fintype.card_pos (α := V))).ne']
    _ = (liftingSampleExpectation γ_bar μ R N + C_S * Real.sqrt δ₀) / c := by rw [hlift_eq]

end ProductGaussianWidth

section MainTheorem

private lemma infoConstrainedOT_ge_mul_integral_param_rational
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ] (hμ_rat : IsRationalMeasure μ)
    {R : ℝ} (hR : 0 ≤ R) {c : ℝ} (hc : 0 < c)
    (hdelta : ∀ {F : Type u} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
      [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] (A : Finset F),
      c * majorizingDelta2 A ≤ ProbabilityTheory.gaussianWidthFinset A) :
    c * ∫ σ in Set.Ioi 0, Real.sqrt (min R (selfRateDistortion μ σ)) ≤
      infoConstrainedOT (ProbabilityTheory.stdGaussian E) μ R := by
  classical
  have hμ : Integrable (fun z : E ↦ ‖z‖ ^ 2) μ := hμ_rat.integrable _
  let I_val : ℝ := ∫ σ in Set.Ioi 0, Real.sqrt (min R (selfRateDistortion μ σ))
  by_cases hI0 : I_val ≤ 0
  · exact (mul_nonpos_of_nonneg_of_nonpos hc.le hI0).trans
      (infoConstrainedOT_stdGaussian_nonneg R hμ)
  push Not at hI0
  obtain ⟨_, hN₀⟩ := isRationalMeasure_iff.mp hμ_rat
  let S : Finset E := hN₀.finite_atoms.toFinset
  have hS_compl : μ (S : Set E)ᶜ = 0 :=
    hN₀.compl_eq_zero_of_atoms_subset fun z hz ↦ hN₀.finite_atoms.mem_toFinset.mpr hz
  have hS_ne : S.Nonempty := by
    by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h; simp [h] at hS_compl
  let C_S : ℝ := S.sup' hS_ne fun z ↦ ‖z‖
  have hC_S_nn : 0 ≤ C_S :=
    (norm_nonneg hS_ne.choose).trans (Finset.le_sup' (fun z ↦ ‖z‖) hS_ne.choose_spec)
  let K_err : ℝ := Real.sqrt (∫ z : E, ‖z‖ ^ 2 ∂μ) + C_S * Real.sqrt 2 + 1
  have hK_err : 0 < K_err := by positivity
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let ε₁ : ℝ := ε / K_err
  have hε₁ : 0 < ε₁ := div_pos hε hK_err
  obtain ⟨γ_bar, π₀, hγ_rat, hπ₀, _, hπ₀_dist⟩ :=
    exists_isRationalMeasure_coupling_dist_sq_le (integrable_norm_sq_stdGaussian (E := E)) hε₁
  have _ := hγ_rat.isProbabilityMeasure
  have hγ_int : Integrable (fun y : E ↦ ‖y‖ ^ 2) γ_bar := hγ_rat.integrable _
  have hOT_le : infoConstrainedOT γ_bar μ R ≤
      infoConstrainedOT (ProbabilityTheory.stdGaussian E) μ R +
        ε₁ * Real.sqrt (∫ z : E, ‖z‖ ^ 2 ∂μ) := by
    linarith [(abs_sub_le_iff.mp (abs_infoConstrainedOT_sub_le_of_isCoupling_left
      (integrable_norm_sq_stdGaussian (E := E)) hγ_int hμ hπ₀ hε₁.le hπ₀_dist R)).2]
  let F : Filter ℕ := atTop ⊓ 𝓟 (commonMeasureIntMultiples γ_bar μ)
  have _ := neBot_atTop_inf_commonMeasureIntMultiples hγ_rat hμ_rat
  have hF_γ : ∀ᶠ N in F, IsIntMultipleMeasure N γ_bar :=
    eventually_inf_principal.mpr (Eventually.of_forall fun _ hN ↦
      (mem_commonMeasureIntMultiples_iff.mp hN).1)
  have hF_μ : ∀ᶠ N in F, IsIntMultipleMeasure N μ :=
    eventually_inf_principal.mpr (Eventually.of_forall fun _ hN ↦
      (mem_commonMeasureIntMultiples_iff.mp hN).2)
  have hπ₀_swap : TauCeti.IsCoupling (π₀.map Prod.swap) γ_bar (ProbabilityTheory.stdGaussian E) :=
    TauCeti.isCoupling_map_swap_iff.2 hπ₀
  have hπ₀_swap_dist : ∫ p : E × E, dist p.1 p.2 ^ 2 ∂(π₀.map Prod.swap) ≤ ε₁ ^ 2 := by
    have hint := integrable_dist_sq_of_isCoupling hπ₀_swap hγ_int
      (integrable_norm_sq_stdGaussian (E := E))
    rw [integral_map measurable_swap.aemeasurable hint.aestronglyMeasurable]
    simpa [dist_comm] using hπ₀_dist
  have hev_coupl := Filter.Eventually.filter_mono (f₁ := F) inf_le_left
    (exists_eventually_isCoupling_uniformTypeClassMeasure_pi
      (integrable_norm_sq_stdGaussian (E := E)) hγ_rat hπ₀_swap hε₁.le hπ₀_swap_dist
        (sq_pos_of_pos hε₁))
  have hF_upper : ∀ᶠ N in F,
      ∫⁻ σ in Set.Ioi (0 : ℝ), avgEmpiricalBallMinPos μ R hR N σ ≤
        ENNReal.ofReal ((liftingSampleExpectation γ_bar μ R N +
          C_S * Real.sqrt (2 * ε₁ ^ 2)) / c) := by
    filter_upwards [hev_coupl, hF_γ, hF_μ] with N hcoupl hN_γ hN_μ
    obtain ⟨ρ_N, hρ_N, hdist_int, hdist_le⟩ := hcoupl hN_γ
    have heq_pos : ∫⁻ σ in Set.Ioi (0 : ℝ), avgEmpiricalBallMinPos μ R hR N σ =
        ∫⁻ σ in Set.Ioi (0 : ℝ), avgEmpiricalBallMin μ R hR N σ :=
      setLIntegral_congr_fun measurableSet_Ioi fun σ hσ ↦ by
        simp [avgEmpiricalBallMinPos_def, Set.mem_Ioi.mp hσ]
    rw [heq_pos]
    exact lintegral_Ioi_avgEmpiricalBallMin_le hR hc hdelta hS_ne hS_compl hN_γ hN_μ hρ_N
      hdist_int (δ₀ := 2 * ε₁ ^ 2) (by linarith)
  have hfatou := MeasureTheory.lintegral_liminf_le (μ := volume.restrict (Set.Ioi (0 : ℝ)))
    (u := F) (fun N ↦ measurable_avgEmpiricalBallMinPos μ R hR N)
  have hlhs_le : ∫⁻ σ in Set.Ioi (0 : ℝ),
      ENNReal.ofReal (Real.sqrt (min R (selfRateDistortion μ σ))) ≤
      ∫⁻ σ in Set.Ioi (0 : ℝ), Filter.liminf (fun N ↦ avgEmpiricalBallMinPos μ R hR N σ) F := by
    refine setLIntegral_mono' measurableSet_Ioi fun σ hσ ↦ ?_
    rw [show (fun N ↦ avgEmpiricalBallMinPos μ R hR N σ) = fun N ↦ avgEmpiricalBallMin μ R hR N σ
      from funext fun N ↦ by simp [avgEmpiricalBallMinPos_def, Set.mem_Ioi.mp hσ]]
    exact le_liminf_avgEmpiricalBallMin hμ_rat
      (fun _ hN ↦ (mem_commonMeasureIntMultiples_iff.mp hN).2) inferInstance hR hσ
  have htend_rhs : Tendsto (fun N ↦ ENNReal.ofReal ((liftingSampleExpectation γ_bar μ R N +
      C_S * Real.sqrt (2 * ε₁ ^ 2)) / c)) F
      (nhds (ENNReal.ofReal ((infoConstrainedOT γ_bar μ R +
        C_S * Real.sqrt (2 * ε₁ ^ 2)) / c))) :=
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (((tendsto_liftingSampleExpectation hγ_rat hμ_rat hR).add tendsto_const_nhds).div_const c)
  have h_enn : ENNReal.ofReal I_val ≤
      ENNReal.ofReal ((infoConstrainedOT γ_bar μ R + C_S * Real.sqrt (2 * ε₁ ^ 2)) / c) :=
    (ofReal_integral_eq_lintegral_ofReal (integrableOn_sqrt_min_selfRateDistortion hμ R)
      (ae_of_all _ fun _ ↦ Real.sqrt_nonneg _)) ▸
        (hlhs_le.trans (hfatou.trans (htend_rhs.liminf_eq ▸ Filter.liminf_le_liminf hF_upper)))
  have hpos_rhs : 0 < (infoConstrainedOT γ_bar μ R + C_S * Real.sqrt (2 * ε₁ ^ 2)) / c :=
    ENNReal.ofReal_pos.mp ((ENNReal.ofReal_pos.mpr hI0).trans_le h_enn)
  have hc_mul : c * I_val ≤ infoConstrainedOT γ_bar μ R + C_S * (Real.sqrt 2 * ε₁) := by
    rw [← Real.sqrt_sq hε₁.le, ← Real.sqrt_mul zero_le_two]
    exact (le_div_iff₀' hc).mp ((ENNReal.ofReal_le_ofReal_iff hpos_rhs.le).mp h_enn)
  have hK_sub : Real.sqrt (∫ z : E, ‖z‖ ^ 2 ∂μ) + C_S * Real.sqrt 2 ≤ K_err := by
    dsimp only [K_err]; linarith
  have hK_le : ε₁ * (Real.sqrt (∫ z : E, ‖z‖ ^ 2 ∂μ) + C_S * Real.sqrt 2) ≤ ε :=
    (mul_le_mul_of_nonneg_left hK_sub hε₁.le).trans_eq
      (by dsimp only [ε₁]; exact div_mul_cancel₀ ε hK_err.ne')
  linarith

/-- **Information-constrained optimal transport lower bound (parametric form)**: for any
probability measure `μ` with finite second moment on a finite-dimensional Borel real inner product
space `E`, any mutual-information budget `R ≥ 0`, and any universal constant `c > 0` satisfying
`c * majorizingDelta2 A ≤ ProbabilityTheory.gaussianWidthFinset A` across all finite subsets
`A : Finset F` of finite-dimensional Borel real inner product spaces `F : Type u`,
`c * ∫ σ in Set.Ioi 0, Real.sqrt (min R (selfRateDistortion μ σ)) ≤
  infoConstrainedOT (ProbabilityTheory.stdGaussian E) μ R`. -/
theorem infoConstrainedOT_ge_mul_integral_param
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ]
    (hμ : Integrable (fun z : E ↦ ‖z‖ ^ 2) μ)
    {R : ℝ} (hR : 0 ≤ R)
    {c : ℝ} (hc : 0 < c)
    (hdelta : ∀ {F : Type u} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
      [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] (A : Finset F),
      c * majorizingDelta2 A ≤ ProbabilityTheory.gaussianWidthFinset A) :
    c * ∫ σ in Set.Ioi 0, Real.sqrt (min R (selfRateDistortion μ σ)) ≤
      infoConstrainedOT (ProbabilityTheory.stdGaussian E) μ R := by
  let K_err : ℝ := c * (2 * Real.sqrt (max R 0)) +
    Real.sqrt (∫ y : E, ‖y‖ ^ 2 ∂ProbabilityTheory.stdGaussian E) + 1
  have hK_err : 0 < K_err := by positivity
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let ε₁ : ℝ := ε / K_err
  have hε₁ : 0 < ε₁ := div_pos hε hK_err
  obtain ⟨ν, piCoupl, hν_rat, hpi, _, hpi_dist⟩ :=
    exists_isRationalMeasure_coupling_dist_sq_le hμ hε₁
  have _ := hν_rat.isProbabilityMeasure
  have hν_int : Integrable (fun z : E ↦ ‖z‖ ^ 2) ν := hν_rat.integrable _
  have h_int := abs_setIntegral_sqrt_min_selfRateDistortion_sub_le hμ hν_int hpi hε₁.le hpi_dist R
  have h_ot := abs_infoConstrainedOT_sub_le_of_isCoupling_right
    (integrable_norm_sq_stdGaussian (E := E)) hμ hν_int hpi hε₁.le hpi_dist R
  have h_rat := infoConstrainedOT_ge_mul_integral_param_rational hν_rat hR hc hdelta
  have h1 : c * (∫ σ in Set.Ioi 0, Real.sqrt (min R (selfRateDistortion μ σ))) ≤
      c * (∫ σ in Set.Ioi 0, Real.sqrt (min R (selfRateDistortion ν σ))) +
        c * (2 * ε₁ * Real.sqrt (max R 0)) := by
    have hsub := mul_le_mul_of_nonneg_left (abs_sub_le_iff.mp h_int).1 hc.le
    rw [mul_sub] at hsub; linarith
  have h2 : infoConstrainedOT (ProbabilityTheory.stdGaussian E) ν R ≤
      infoConstrainedOT (ProbabilityTheory.stdGaussian E) μ R +
        ε₁ * Real.sqrt (∫ y : E, ‖y‖ ^ 2 ∂ProbabilityTheory.stdGaussian E) := by
    linarith [(abs_sub_le_iff.mp h_ot).2]
  have hK_le : c * (2 * ε₁ * Real.sqrt (max R 0)) +
      ε₁ * Real.sqrt (∫ y : E, ‖y‖ ^ 2 ∂ProbabilityTheory.stdGaussian E) ≤ ε :=
    (show c * (2 * ε₁ * Real.sqrt (max R 0)) +
        ε₁ * Real.sqrt (∫ y : E, ‖y‖ ^ 2 ∂ProbabilityTheory.stdGaussian E) =
      ε₁ * (c * (2 * Real.sqrt (max R 0)) +
        Real.sqrt (∫ y : E, ‖y‖ ^ 2 ∂ProbabilityTheory.stdGaussian E)) by ring).trans_le
      ((mul_le_mul_of_nonneg_left (by dsimp only [K_err]; linarith :
          c * (2 * Real.sqrt (max R 0)) +
            Real.sqrt (∫ y : E, ‖y‖ ^ 2 ∂ProbabilityTheory.stdGaussian E) ≤ K_err)
        hε₁.le).trans_eq (by dsimp only [ε₁]; exact div_mul_cancel₀ ε hK_err.ne'))
  linarith

/-- **Information-constrained optimal transport lower bound**: for any probability measure `μ`
with finite second moment on a finite-dimensional Borel real inner product space `E` and any
mutual-information budget `R ≥ 0`,
`delta2LowerConst * ∫ σ in Set.Ioi 0, Real.sqrt (min R (selfRateDistortion μ σ)) ≤
  infoConstrainedOT (ProbabilityTheory.stdGaussian E) μ R`. -/
theorem infoConstrainedOT_ge_mul_integral
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ]
    (hμ : Integrable (fun z : E ↦ ‖z‖ ^ 2) μ)
    {R : ℝ} (hR : 0 ≤ R) :
    delta2LowerConst * ∫ σ in Set.Ioi 0, Real.sqrt (min R (selfRateDistortion μ σ)) ≤
      infoConstrainedOT (ProbabilityTheory.stdGaussian E) μ R :=
  infoConstrainedOT_ge_mul_integral_param hμ hR delta2LowerConst_pos
    fun {_} _ _ _ _ _ A ↦ delta2LowerConst_mul_majorizingDelta2_le_gaussianWidthFinset A

end MainTheorem

end Papers.arxiv_2604_14061

end
