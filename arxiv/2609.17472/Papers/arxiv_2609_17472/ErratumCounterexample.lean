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

public import Mathlib.MeasureTheory.Measure.NullMeasurable
public import Papers.arxiv_2609_17472.SveDefs
import Mathlib.MeasureTheory.Function.EssSup
import Mathlib.Topology.Order.IsLUB
import TauCeti.Probability.BrownianMotion.UsualFiltration
import TauCeti.Probability.Independence.Completion
import TauCeti.Probability.Independence.Limit
import TauCeti.Probability.Process.Filtration.RightCont

/-!
# Counterexample to Uniqueness of Measurable SVEs Without Local `essSup` Bounds

This module proves that Proposition 3.1 (`\label{prop:existence_uniqueness_SVE}`) in
`arXiv:2609.17472v1` requires the local `essSup_{t ∈ [0, T]} ‖Y_t‖_{L^p(Ω)} < ∞` condition for
uniqueness among measurable `ℱ`-adapted SVE solutions (`IsMeasurableSVE`): even for a
deterministic 1-dimensional drift-only SVE (`X₀ = 0`, `b = id`, `σ = 0`, `K₂ = 0`) with bounded
Volterra kernel `K₁` satisfying `HasNonConvKernelDiagBounds`, both `Y₁ = 0` and the nontrivial
blow-up process `Y₂(t) = exp(1 / t)` (`0` at `t = 0`) solve `IsMeasurableSVE` on a complete
probability space with a right-continuous, null-augmented filtration.

## Main declarations

* `Papers.arxiv_2609_17472.exists_nonunique_isMeasurableSVE_without_essSup_bound`

## Source correspondence

Documents the necessity of the local `essSup_{t ∈ [0, T]} ‖Y_t‖_{L^p(Ω)} < ∞` hypothesis in the
uniqueness clause of Proposition 3.1 (Section 3.1) of Noé Corneille, Kristin Kirchner, and Pietro
Pezzoli Frigerio, *Convergence in Hölder norms for Markovian approximations of stochastic Volterra
equations* (`arXiv:2609.17472v1`). Specifically,
`exists_nonunique_isMeasurableSVE_without_essSup_bound` exhibits distinct measurable `ℱ`-adapted
solutions under all stated standing assumptions (`Measure.IsComplete P`, `ℱ.IsRightContinuous`,
and null-completeness of `ℱ 0`) when that bound is omitted.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_17472

open MeasureTheory ProbabilityTheory Filter Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Matrix.Norms.Frobenius Topology

private lemma isFilteredIndepPreBrownian_nullAugment {ι Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ι → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P) :
    @IsFilteredIndepPreBrownian ι (NullMeasurableSpace Ω P) inferInstance (ℱ.nullAugment P)
      (fun i t (ω : NullMeasurableSpace Ω P) ↦ W i t ω) P.completion := by
  have := hW.isProbabilityMeasure
  have hPc : IsProbabilityMeasure P.completion := ⟨by change P univ = 1; exact measure_univ⟩
  refine ⟨hPc, fun i ↦ (hW.coord_isFilteredPreBrownianReal i).nullAugment.toIsPreBrownianReal,
    fun i ↦ (hW.coord_isFilteredPreBrownianReal i).nullAugment.adapted, fun s t hst ↦ ⟨?_, ?_⟩⟩
  · rw [iIndepFun_iff]; intro S f' hf'
    exact (hW.2.2.2 hst).1.meas_biInter hf'
  · have hind : Indep (MeasurableSpace.comap (fun ω i ↦ W i t ω - W i s ω) inferInstance)
        (ℱ.nullAugment P s) P := by
      rw [Filtration.nullAugment_apply]
      exact ProbabilityTheory.Indep.eventuallyMeasurableSpace_right (hW.2.2.2 hst).2
    exact ProbabilityTheory.indep_completion_iff.mpr hind

private lemma isFilteredIndepPreBrownian_rightCont {ι Ω : Type*} [Finite ι]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ι → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hWc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ W i t ω)) :
    IsFilteredIndepPreBrownian ℱ.rightCont W P := by
  have := hW.isProbabilityMeasure
  have : Fintype ι := Fintype.ofFinite ι
  refine ⟨hW.isProbabilityMeasure, hW.2.1,
    fun i t ↦ (hW.2.2.1 i t).mono (ℱ.le_rightCont t) le_rfl, fun s t hst ↦ ⟨(hW.2.2.2 hst).1, ?_⟩⟩
  rcases hst.eq_or_lt with rfl | hst
  · have hzero : (fun (ω : Ω) (i : ι) ↦ W i s ω - W i s ω) = fun _ _ ↦ (0 : ℝ) := by
      ext ω i; exact sub_self _
    rw [hzero, MeasurableSpace.comap_const]
    exact indep_bot_left (ℱ.rightCont s)
  obtain ⟨u, -, hu, hlim⟩ := exists_seq_strictAnti_tendsto' hst
  have hind (n : ℕ) :
      Indep (ℱ.rightCont s)
        (.comap (fun (ω : Ω) (i : ι) ↦ W i t ω - W i (u n) ω) inferInstance) P :=
    indep_of_indep_of_le_left (hW.2.2.2 (hu n).2.le).2.symm (ℱ.rightCont_le_of_lt (hu n).1)
  refine (ProbabilityTheory.indep_comap_of_ae_tendsto (ℱ.rightCont.le s) ?_ ?_ hind ?_).symm
  · intro n
    refine (Measurable.of_eval fun i ↦ ?_).aemeasurable
    exact (hW.2.2.1 i).measurable.sub (hW.2.2.1 i).measurable
  · refine (Measurable.of_eval fun i ↦ ?_).aemeasurable
    exact (hW.2.2.1 i).measurable.sub (hW.2.2.1 i).measurable
  · filter_upwards [ae_all_iff.mpr hWc] with ω hω
    exact tendsto_pi_nhds.mpr fun i ↦
      tendsto_const_nhds.sub ((hω i).continuousAt.tendsto.comp hlim)

/-- Counterexample showing that omitting the local `essSup_{t ∈ [0, T]} ‖Y_t‖_{L^p(Ω)} < ∞`
condition in `IsMeasurableSVE` destroys uniqueness even for deterministic `m = 1` drift-only SVEs
with `X₀ = 0`, `b = id`, `σ = 0`, `K₂ = 0`, and bounded smooth-away-from-0 Volterra kernel `K₁`
on a complete probability space with a right-continuous, null-complete filtration. -/
theorem exists_nonunique_isMeasurableSVE_without_essSup_bound :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ) (ℱ : Filtration ℝ≥0 mΩ)
      (W : Fin 1 → ℝ≥0 → Ω → ℝ) (hW : IsFilteredIndepPreBrownian ℱ W P)
      (X₀ : Ω → EuclideanSpace ℝ (Fin 1))
      (b : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (σ : EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ)
      (K₁ K₂ : ℝ → ℝ → ℝ) (η α : ℝ → ℝ)
      (Y₁ Y₂ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 1)),
      Measure.IsComplete P ∧ ℱ.IsRightContinuous ∧
      (∀ s : Set Ω, P s = 0 → MeasurableSet[ℱ 0] s) ∧
      (∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω)) ∧
      MemLp X₀ (ENNReal.ofReal 2) P ∧ Measurable[ℱ 0] X₀ ∧
      HasLipschitzSVECoeffs b σ 1 ∧ HasNonConvKernelDiagBounds K₁ K₂ η α ∧
      IsMeasurableSVE hW X₀ b σ K₁ K₂ Y₁ ∧ IsMeasurableSVE hW X₀ b σ K₁ K₂ Y₂ ∧
      ¬ (∀ᵐ t : ℝ≥0 ∂nnvolume, Y₁ t =ᵐ[P] Y₂ t) := by
  let Ω₀ := Fin 1 → ℕ → C(unitInterval, ℝ)
  let P₀ : Measure Ω₀ := piGluedWienerMeasure (Fin 1)
  let W₀ : Fin 1 → ℝ≥0 → Ω₀ → ℝ := piGluedWienerProcess (Fin 1)
  let ℱ₀ : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω₀) :=
    Filtration.natural (fun u (ω : Ω₀) (i : Fin 1) ↦ W₀ i u ω) fun u ↦
      (Measurable.of_eval fun i ↦
        (measurable_gluedWienerProcess u).comp (measurable_pi_apply i)).stronglyMeasurable
  have hW₀ : IsFilteredIndepPreBrownian ℱ₀ W₀ P₀ :=
    isFilteredIndepPreBrownian_piGluedWienerProcess _
  have hWc₀ : ∀ j : Fin 1, ∀ᵐ ω ∂P₀, Continuous (fun t ↦ W₀ j t ω) :=
    fun j ↦ .of_forall fun ω ↦ continuous_gluedWienerProcess (ω j)
  let Ω := NullMeasurableSpace Ω₀ P₀
  let P : Measure Ω := P₀.completion
  let ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω) := (ℱ₀.nullAugment P₀).rightCont
  let W : Fin 1 → ℝ≥0 → Ω → ℝ := fun j t ω ↦ W₀ j t ω
  have hWc : ∀ j : Fin 1, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω) := fun j ↦ by
    change ∀ᵐ ω ∂P₀, Continuous (fun t ↦ W₀ j t ω)
    exact hWc₀ j
  have hW : IsFilteredIndepPreBrownian ℱ W P :=
    isFilteredIndepPreBrownian_rightCont (isFilteredIndepPreBrownian_nullAugment hW₀) hWc
  have hcomp : Measure.IsComplete P :=
    (inferInstance : Measure.IsComplete P₀.completion)
  have hrc : ℱ.IsRightContinuous :=
    (inferInstance : (ℱ₀.nullAugment P₀).rightCont.IsRightContinuous)
  have hnull : ∀ s : Set Ω, P s = 0 → MeasurableSet[ℱ 0] s := fun s hs ↦ by
    change P₀ s = 0 at hs
    exact (ℱ₀.nullAugment P₀).le_rightCont 0 _
      (Filtration.measurableSet_nullAugment_of_null ℱ₀ P₀ 0 hs)
  have := hW.isProbabilityMeasure
  let X₀ : Ω → EuclideanSpace ℝ (Fin 1) := 0
  let b : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := id
  let σ : EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ := 0
  let K₁ (t u : ℝ) : ℝ :=
    if 0 < t ∧ t / 4 < u ∧ u < t / 2 then (4 / t) * Real.exp (1 / t - 1 / u) else 0
  let K₂ : ℝ → ℝ → ℝ := fun _ _ ↦ 0
  have hLip : HasLipschitzSVECoeffs b σ 1 :=
    hasLipschitzSVECoeffs_iff.mpr
      ⟨zero_lt_one, fun x y ↦ by simp [b], fun x y ↦ by simp [σ]⟩
  have hK₁_m : Measurable (Function.uncurry K₁) := by
    refine Measurable.ite ?_ ((measurable_const.div measurable_fst).mul
      (Real.continuous_exp.measurable.comp
        ((measurable_const.div measurable_fst).sub (measurable_const.div measurable_snd))))
      measurable_const
    exact (measurableSet_lt measurable_const measurable_fst).inter
      ((measurableSet_lt (measurable_fst.div_const 4) measurable_snd).inter
        (measurableSet_lt measurable_snd (measurable_fst.div_const 2)))
  have hK₁_v : IsVolterraKernel (Set.Ici 0) K₁ :=
    isVolterraKernel_iff.mpr ⟨hK₁_m,
      (ae_restrict_mem ((measurableSet_Ici.prod measurableSet_Ici).diff
        (measurableSet_volterraTriangle measurableSet_Ici))).mono fun p hp ↦ by
        dsimp only [K₁]
        refine ite_eq_right_iff.mpr fun hc ↦ (hp.2 ⟨hc.1.le, ?_, ?_⟩).elim
        · exact (div_pos hc.1 zero_lt_four).le.trans hc.2.1.le
        · exact hc.2.2.le.trans (half_le_self hc.1.le)⟩
  have hK₂_v : IsVolterraKernel (Set.Ici 0) K₂ :=
    isVolterraKernel_iff.mpr ⟨measurable_const, .of_forall fun _ ↦ rfl⟩
  have hK₁_bd (t u : ℝ) : 0 ≤ K₁ t u ∧ K₁ t u ≤ 4 := by
    dsimp only [K₁]; by_cases hc : 0 < t ∧ t / 4 < u ∧ u < t / 2
    · rw [ite_eq_left hc]
      have ht0 : 0 < t := hc.1
      have hu0 : 0 < u := (div_pos ht0 zero_lt_four).trans hc.2.1
      refine ⟨mul_nonneg (div_nonneg zero_le_four ht0.le) (Real.exp_pos _).le, ?_⟩
      have hexp : Real.exp (1 / t - 1 / u) ≤ t := by
        have hlt : 1 / t - 1 / u ≤ -(1 / t) := by
          have h2u : 2 / t < 1 / u := (div_lt_div_iff₀ ht0 hu0).mpr (by linarith [hc.2.2])
          have hsub : 2 / t = 1 / t + 1 / t := by ring
          linarith
        have htinv : (0 : ℝ) < 1 / t := one_div_pos.mpr ht0
        calc Real.exp (1 / t - 1 / u) ≤ Real.exp (-(1 / t)) := Real.exp_le_exp.2 hlt
          _ = (Real.exp (1 / t))⁻¹ := Real.exp_neg (1 / t)
          _ ≤ (1 / t + 1)⁻¹ := inv_anti₀ (by positivity) (Real.add_one_le_exp (1 / t))
          _ ≤ (1 / t)⁻¹ := inv_anti₀ htinv (by linarith)
          _ = t := (one_div t).symm ▸ inv_inv t
      calc (4 / t) * Real.exp (1 / t - 1 / u) ≤ (4 / t) * t :=
            mul_le_mul_of_nonneg_left hexp (div_nonneg zero_le_four ht0.le)
        _ = 4 := div_mul_cancel₀ 4 ht0.ne'
    · rw [ite_eq_right hc]; exact ⟨le_rfl, by norm_num⟩
  have hdiag : HasNonConvKernelDiagBounds K₁ K₂ (fun _ ↦ 4) (fun _ ↦ 1) := by
    refine hasNonConvKernelDiagBounds_iff.mpr
      ⟨hK₁_v, hK₂_v, fun T hT ↦ ⟨by norm_num, ⟨zero_lt_one, le_rfl⟩, fun s t hs hst htT ↦ ?_⟩⟩
    rw [Real.rpow_one]
    have h1_le :
        eLpNorm (K₁ t) 1 (volume.restrict (Set.Ioo s t)) ≤ ENNReal.ofReal (4 * (t - s)) := by
      rw [eLpNorm_one_eq_lintegral_eNorm hK₁_m.of_uncurry_left.aestronglyMeasurable]
      refine (setLIntegral_mono (g := fun _ ↦ ENNReal.ofReal 4) measurable_const
        fun u _ ↦ ?_).trans_eq ?_
      · rw [Real.eNorm_eq_ofReal (hK₁_bd t u).1]
        exact ENNReal.ofReal_le_ofReal (hK₁_bd t u).2
      · rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo,
          ← ENNReal.ofReal_mul (by norm_num)]
    exact ⟨⟨memLp_iff.mpr (h1_le.trans_lt ENNReal.ofReal_lt_top),
        (ENNReal.toReal_mono ENNReal.ofReal_ne_top h1_le).trans_eq
          (ENNReal.toReal_ofReal (mul_nonneg (by norm_num) (sub_nonneg.2 hst)))⟩,
      ⟨MemLp.zero, by
        simpa [K₂] using mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (sub_nonneg.2 hst)⟩⟩
  let Y₁ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 1) := 0
  let Y₂ (t : ℝ≥0) (_ : Ω) : EuclideanSpace ℝ (Fin 1) :=
    if (t : ℝ) = 0 then 0 else WithLp.toLp 2 fun _ ↦ Real.exp (1 / (t : ℝ))
  have hV0 (t : ℝ≥0) :
      volterraStochIntegral (m := 1) hW K₂ (fun _ _ ↦ 0) t =ᵐ[P] 0 := by
    have h0 := (eLpNorm_volterraStochIntegralOn_le_bdg hW hWc le_rfl t.coe_nonneg le_rfl
      (K := K₂) (Z := (0 : ℝ≥0 → Ω → Matrix (Fin 1) (Fin 1) ℝ)) measurable_const
      (fun _ ↦ stronglyMeasurable_const) (by simp [K₂])).2
    simp only [K₂, abs_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      ENNReal.ofReal_zero, zero_mul, lintegral_zero,
      ENNReal.zero_rpow_of_pos (by positivity : (0 : ℝ) < 1 / 2), mul_zero,
      nonpos_iff_eq_zero] at h0
    exact (eLpNorm_eq_zero_iff (ENNReal.ofReal_pos.2 zero_lt_two).ne').1 h0
  have hY₁_sve : IsMeasurableSVE hW X₀ b σ K₁ K₂ Y₁ :=
    isMeasurableSVE_iff.mpr
      ⟨hK₁_v, hK₂_v, measurable_id, measurable_const, measurable_const, measurable_const,
        fun _ ↦ stronglyMeasurable_const, .of_forall fun t ↦ ⟨.of_forall fun _ ↦ by simp [Y₁, b],
          ⟨measurable_const, fun _ ↦ stronglyMeasurable_const, by simp [K₂]⟩,
          (hV0 t).mono fun ω hω ↦ by
            have hσ0 :
                (fun u ω' ↦ σ (Y₁ u ω')) = (0 : ℝ≥0 → Ω → Matrix (Fin 1) (Fin 1) ℝ) := rfl
            rw [hσ0]
            have hω' :
                volterraStochIntegral (m := 1) hW K₂
                  (0 : ℝ≥0 → Ω → Matrix (Fin 1) (Fin 1) ℝ) t ω = 0 := hω
            simp only [Y₁, X₀, b, Pi.zero_apply, sveDriftIntegral_apply, id_eq, smul_zero,
              integral_zero, add_zero, zero_add]
            exact hω'.symm⟩⟩
  have hY₂_prog : IsStronglyProgressive ℱ Y₂ := fun T ↦ by
    let _ : MeasurableSpace Ω := ℱ T
    have ht : Measurable fun p : Set.Iic T × Ω ↦ (p.1.1 : ℝ) :=
      NNReal.continuous_coe.measurable.comp (measurable_subtype_coe.comp measurable_fst)
    exact StronglyMeasurable.ite (p := fun p : Set.Iic T × Ω ↦ (p.1.1 : ℝ) = 0)
      (ht (measurableSet_singleton 0))
      (stronglyMeasurable_const (b := (0 : EuclideanSpace ℝ (Fin 1))))
      ((PiLp.continuous_toLp 2 _).comp_stronglyMeasurable (measurable_pi_iff.2 fun _ ↦
        Real.continuous_exp.measurable.comp (measurable_const.div ht)).stronglyMeasurable)
  have hY₂_m : Measurable (Function.uncurry Y₂) := by
    have ht : Measurable fun p : ℝ≥0 × Ω ↦ (p.1 : ℝ) :=
      NNReal.continuous_coe.measurable.comp measurable_fst
    exact (StronglyMeasurable.ite (p := fun p : ℝ≥0 × Ω ↦ (p.1 : ℝ) = 0)
      (ht (measurableSet_singleton 0))
      (stronglyMeasurable_const (b := (0 : EuclideanSpace ℝ (Fin 1))))
      ((PiLp.continuous_toLp 2 _).comp_stronglyMeasurable (measurable_pi_iff.2 fun _ ↦
        Real.continuous_exp.measurable.comp
          (measurable_const.div ht)).stronglyMeasurable)).measurable
  have hY₂_sve : IsMeasurableSVE hW X₀ b σ K₁ K₂ Y₂ := by
    refine isMeasurableSVE_iff.mpr
      ⟨hK₁_v, hK₂_v, measurable_id, measurable_const, measurable_const,
        hY₂_m, hY₂_prog, .of_forall fun t ↦ ?_⟩
    have hσ0 :
        (fun u ω' ↦ σ (Y₂ u ω')) = (0 : ℝ≥0 → Ω → Matrix (Fin 1) (Fin 1) ℝ) := rfl
    rw [hσ0]
    rcases (t.coe_nonneg).eq_or_lt with ht0 | ht_pos
    · have ht_eq : t = 0 := NNReal.eq ht0.symm
      subst ht_eq
      exact ⟨.of_forall fun _ ↦ by simp, ⟨measurable_const, fun _ ↦ stronglyMeasurable_const,
          by simp [K₂]⟩, (hV0 0).mono fun ω hω ↦ by
            have hω' :
                volterraStochIntegral (m := 1) hW K₂
                  (0 : ℝ≥0 → Ω → Matrix (Fin 1) (Fin 1) ℝ) 0 ω = 0 := hω
            simp only [Y₂, X₀, Pi.zero_apply, NNReal.coe_zero, ↓reduceIte,
              sveDriftIntegral_apply, Set.Ioo_self, setIntegral_empty, zero_add]
            exact hω'.symm⟩
    · have hfn_eq (ω : Ω) : Set.EqOn (fun u : ℝ ↦ K₁ (t : ℝ) u • b (Y₂ u.toNNReal ω))
          ((Set.Ioo ((t : ℝ) / 4) ((t : ℝ) / 2)).indicator
            fun _ ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ (4 / (t : ℝ)) * Real.exp (1 / (t : ℝ)))
          (Set.Ioo 0 (t : ℝ)) := fun u hu ↦ by
        by_cases hsub : (t : ℝ) / 4 < u ∧ u < (t : ℝ) / 2
        · have hu_pos : u ≠ 0 := hu.1.ne'
          have hmem : u ∈ Set.Ioo ((t : ℝ) / 4) ((t : ℝ) / 2) := hsub
          ext i
          simp only [K₁, ht_pos, hsub, and_self, ↓reduceIte, b, id_eq, Y₂,
            Real.coe_toNNReal u hu.1.le, hu_pos, Set.indicator_of_mem hmem, PiLp.smul_apply,
            PiLp.toLp_apply, smul_eq_mul]
          rw [mul_assoc, ← Real.exp_add]; ring_nf
        · have hnot : u ∉ Set.Ioo ((t : ℝ) / 4) ((t : ℝ) / 2) := hsub
          simp only [K₁, ht_pos, hsub, and_false, ↓reduceIte, zero_smul,
            Set.indicator_of_notMem hnot]
      have hint_ind : IntegrableOn
          ((Set.Ioo ((t : ℝ) / 4) ((t : ℝ) / 2)).indicator
            fun _ : ℝ ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ (4 / (t : ℝ)) * Real.exp (1 / (t : ℝ)))
          (Set.Ioo 0 (t : ℝ)) volume := by
        rw [IntegrableOn, integrable_indicator_iff measurableSet_Ioo]
        refine integrableOn_const (hs := ?_)
        rw [Measure.restrict_apply measurableSet_Ioo]
        exact (measure_mono Set.inter_subset_left).trans_lt
          (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top) |>.ne
      refine ⟨.of_forall fun ω ↦ hint_ind.congr_fun (fun u hu ↦ (hfn_eq ω hu).symm)
        measurableSet_Ioo, ⟨measurable_const, fun _ ↦ stronglyMeasurable_const, by simp [K₂]⟩,
        (hV0 t).mono fun ω hω ↦ ?_⟩
      have hω' :
          volterraStochIntegral (m := 1) hW K₂
            (0 : ℝ≥0 → Ω → Matrix (Fin 1) (Fin 1) ℝ) t ω = 0 := hω
      dsimp only [X₀, Pi.zero_apply]; rw [zero_add, hω', add_zero]
      rw [sveDriftIntegral_apply, setIntegral_congr_fun measurableSet_Ioo (hfn_eq ω),
        integral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
        Set.inter_eq_left.2 (Set.Ioo_subset_Ioo (by linarith) (by linarith)),
        setIntegral_const, Measure.real, Real.volume_Ioo,
        ENNReal.toReal_ofReal (by linarith)]
      ext i
      simp only [Y₂, ht_pos.ne', ↓reduceIte, PiLp.toLp_apply, PiLp.smul_apply, smul_eq_mul]
      field_simp [ht_pos.ne']; ring
  refine ⟨Ω, inferInstance, P, ℱ, W, hW, X₀, b, σ, K₁, K₂, fun _ ↦ 4, fun _ ↦ 1, Y₁, Y₂,
    hcomp, hrc, hnull, hWc, MemLp.zero, measurable_const, hLip, hdiag, hY₁_sve, hY₂_sve,
    fun hae ↦ ?_⟩
  have hpos_m : 0 < nnvolume (Set.Ioo (1 : ℝ≥0) 2) := by
    have himg : ((↑) : ℝ≥0 → ℝ) '' Set.Ioo (1 : ℝ≥0) 2 = Set.Ioo (1 : ℝ) 2 := by
      ext x
      refine ⟨by rintro ⟨u, hu, rfl⟩; exact ⟨by exact_mod_cast hu.1, by exact_mod_cast hu.2⟩,
        fun hx ↦ ⟨x.toNNReal, ⟨Real.lt_toNNReal_iff_coe_lt.2 hx.1,
          (Real.toNNReal_lt_iff_lt_coe (by linarith [hx.1])).2 hx.2⟩,
          Real.coe_toNNReal x (by linarith [hx.1])⟩⟩
    rw [nnvolume_def, Measure.comap_apply _ NNReal.coe_injective
      (fun _ hs ↦ NNReal.isClosedEmbedding_coe.measurableEmbedding.measurableSet_image.2 hs) _
      measurableSet_Ioo, himg, Real.volume_Ioo]
    norm_num
  have hex : ∃ t ∈ Set.Ioo (1 : ℝ≥0) 2, Y₁ t =ᵐ[P] Y₂ t := by
    by_contra h; push Not at h
    exact hpos_m.ne' (measure_mono_null (fun t ht ↦ h t ht) (ae_iff.1 hae))
  obtain ⟨t, ht, hPt⟩ := hex
  obtain ⟨ω, hω⟩ := hPt.exists
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hω
  have ht0 : (t : ℝ) ≠ 0 := by exact_mod_cast (zero_lt_one.trans ht.1).ne'
  simp only [Y₁, Y₂, ht0, ↓reduceIte, Pi.zero_apply, PiLp.zero_apply, PiLp.toLp_apply] at h0
  exact (Real.exp_pos _).ne' h0.symm

end Papers.arxiv_2609_17472

end
