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

public import Papers.arxiv_2609_17472.SveProgressive
import Mathlib.MeasureTheory.Function.EssSup
import TauCeti.Probability.Process.Filtration.Progressive

/-!
# Existence and Uniqueness of Measurable Stochastic Volterra Processes

This module formalizes Proposition 3.1 (`\label{prop:existence_uniqueness_SVE}`) and Remark 3.2
(`\label{rmk:def_bT_sigmaT}`, `\label{eq:bbar_sigmabar}`) of `arXiv:2609.17472v1`:
1. `sve_diff_norm_bound`: `L^p(Ω)` difference bound on `[0, T]` between two strongly
   progressive processes whose difference solves a Volterra equation.
2. `exists_unique_isMeasurableSVE`: Picard-iteration existence, local `C^0([0, T]; L^p(Ω))` and
   `essSup_{t ∈ [0, T]} ‖Y_t‖_{L^p(Ω)} < ∞` stability, and uniqueness within the local `essSup`
   class under `HasLipschitzSVECoeffs` and `HasNonConvKernelDiagBounds`.
3. `IsMeasurableSVE.essSup_drift_and_diffusion_le`: Remark 3.2 linear-growth `essSup` bounds
   `b̄_T` and `σ̄_T` (`sveCoeffBoundDrift` / `sveCoeffBoundDiffusion`) for the SVE solution.

## Main declarations

* `Papers.arxiv_2609_17472.sve_diff_norm_bound`
* `Papers.arxiv_2609_17472.exists_unique_isMeasurableSVE`
* `Papers.arxiv_2609_17472.IsMeasurableSVE.essSup_drift_and_diffusion_le`

## Source correspondence

Formalizes material from Noé Corneille, Kristin Kirchner, and Pietro Pezzoli Frigerio,
*Convergence in Hölder norms for Markovian approximations of stochastic Volterra equations*
(`arXiv:2609.17472v1`), Subsection 3.1:

* Proposition 3.1 — `exists_unique_isMeasurableSVE` (uniqueness holds within the class satisfying
  `essSup_{t ∈ [0, T]} ‖Y_t‖_{L^p(Ω)} < ∞` for all `T > 0`; see
  `Papers/arxiv_2609_17472/ErratumCounterexample.lean`).
* Remark 3.2 — `IsMeasurableSVE.essSup_drift_and_diffusion_le`.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_17472

open MeasureTheory ProbabilityTheory Filter Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Matrix.Norms.Frobenius Topology

private abbrev MatL2ER (m d : ℕ) := PiLp 2 fun _ : Fin m ↦ EuclideanSpace ℝ (Fin d)

private def matToL2ER {m d : ℕ} (M : Matrix (Fin m) (Fin d) ℝ) : MatL2ER m d :=
  WithLp.toLp 2 fun i ↦ WithLp.toLp 2 fun j ↦ M i j

private lemma continuous_matToL2ER {m d : ℕ} : Continuous (@matToL2ER m d) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ (PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun j ↦ (continuous_apply j).comp (continuous_apply i)))

private lemma continuous_l2ToMatER {m d : ℕ} :
    Continuous (fun X : MatL2ER m d ↦ Matrix.of fun i j ↦ X i j) :=
  continuous_matrix fun i j ↦
    ((continuous_apply j).comp (PiLp.continuous_ofLp 2 _)).comp
      ((continuous_apply i).comp (PiLp.continuous_ofLp 2 _))

private lemma eLpNorm_matToL2ER_comp {m d : ℕ} {α : Type*} {mα : MeasurableSpace α}
    (f : α → Matrix (Fin m) (Fin d) ℝ) (p : ℝ≥0∞) (μ : Measure α) :
    eLpNorm (fun a ↦ matToL2ER (f a)) p μ = eLpNorm f p μ := by
  have hiff : AEStronglyMeasurable (fun a ↦ matToL2ER (f a)) μ ↔ AEStronglyMeasurable f μ :=
    ⟨continuous_l2ToMatER.comp_aestronglyMeasurable,
      continuous_matToL2ER.comp_aestronglyMeasurable⟩
  classical simp only [eLpNorm, hiff, eLpNormEssSup, eLpNorm']; rfl

private lemma measurable_eLpNorm_comp_mat {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 mΩ} {m d : ℕ}
    {Z : ℝ≥0 → Ω → Matrix (Fin m) (Fin d) ℝ} (hZp : IsStronglyProgressive ℱ Z) (p : ℝ≥0∞) :
    Measurable (fun u : ℝ≥0 ↦ eLpNorm (Z u) p P) :=
  measurable_eLpNorm_matrix_of_isStronglyProgressive hZp p

/-- `L^p(Ω)` Volterra difference bound on `(0, t)` for two strongly progressive processes
`Y₁, Y₂` whose difference satisfies
`U_t =ᵐ ∫_0^t K₁(t, u)(b(Y₁) - b(Y₂)) du + ∫_0^t K₂(t, u)(σ(Y₁) - σ(Y₂)) dW_u`. -/
theorem sve_diff_norm_bound {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {m d : ℕ} {W : Fin d → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P) (hWc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    {b : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {σ : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin d) ℝ} {L : ℝ}
    (hLip : HasLipschitzSVECoeffs b σ L) {K₁ K₂ : ℝ → ℝ → ℝ} {η α : ℝ → ℝ}
    (hdiag : HasNonConvKernelDiagBounds K₁ K₂ η α) {p T : ℝ} (hp : 2 ≤ p) (hT : 0 < T)
    {Y₁ Y₂ U : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)} (hY₁ : IsStronglyProgressive ℱ Y₁)
    (hY₂ : IsStronglyProgressive ℱ Y₂)
    (hess₁ : essSup (fun u : ℝ≥0 ↦ eLpNorm (Y₁ u) (ENNReal.ofReal p) P)
      (nnvolume.restrict (Set.Icc 0 T.toNNReal)) < ⊤)
    (hess₂ : essSup (fun u : ℝ≥0 ↦ eLpNorm (Y₂ u) (ENNReal.ofReal p) P)
      (nnvolume.restrict (Set.Icc 0 T.toNNReal)) < ⊤)
    {t : ℝ≥0} (ht : (t : ℝ) ≤ T)
    (hU_ae : U t =ᵐ[P] fun ω ↦ (sveDriftIntegral K₁ b Y₁ t ω - sveDriftIntegral K₁ b Y₂ t ω) +
      (volterraStochIntegral hW K₂ (fun u ω' ↦ σ (Y₁ u ω')) t ω -
        volterraStochIntegral hW K₂ (fun u ω' ↦ σ (Y₂ u ω')) t ω)) :
    MemLp (U t) (ENNReal.ofReal p) P ∧ (eLpNorm (U t) (ENNReal.ofReal p) P).toReal ≤
      L * (∫ u in Set.Ioo 0 (t : ℝ),
        |K₁ (t : ℝ) u| * (eLpNorm (Y₁ u.toNNReal - Y₂ u.toNNReal) (ENNReal.ofReal p) P).toReal) +
      L * Real.sqrt (sveBdgConst p) * Real.sqrt (∫ u in Set.Ioo 0 (t : ℝ),
        |K₂ (t : ℝ) u| ^ 2 *
          (eLpNorm (Y₁ u.toNNReal - Y₂ u.toNNReal) (ENNReal.ofReal p) P).toReal ^ 2) := by
  have := hW.isProbabilityMeasure; have hp1 : 1 ≤ p := by linarith
  have hK₁t : MemLp (K₁ (t : ℝ)) 1 (volume.restrict (Set.Ioo 0 (t : ℝ))) :=
    ((hdiag.2.2 T hT).2.2 0 t le_rfl t.coe_nonneg ht).1.1
  have hK₂t : MemLp (K₂ (t : ℝ)) 2 (volume.restrict (Set.Ioo 0 (t : ℝ))) :=
    ((hdiag.2.2 T hT).2.2 0 t le_rfl t.coe_nonneg ht).2.1
  let Db (u : ℝ≥0) (ω : Ω) := b (Y₁ u ω) - b (Y₂ u ω)
  let Dσ (u : ℝ≥0) (ω : Ω) := σ (Y₁ u ω) - σ (Y₂ u ω)
  have hDb_p : IsStronglyProgressive ℱ Db := fun S ↦
    (hLip.continuous_drift.comp_stronglyMeasurable (hY₁ S)).sub
      (hLip.continuous_drift.comp_stronglyMeasurable (hY₂ S))
  have hDσ_p : IsStronglyProgressive ℱ Dσ := fun S ↦
    (hLip.continuous_diffusion.comp_stronglyMeasurable (hY₁ S)).sub
      (hLip.continuous_diffusion.comp_stronglyMeasurable (hY₂ S))
  have hDY_ess : essSup (fun u : ℝ≥0 ↦ eLpNorm (Y₁ u - Y₂ u) (ENNReal.ofReal p) P)
      (nnvolume.restrict (Set.Icc 0 T.toNNReal)) < ⊤ := by
    refine (essSup_le_of_ae_le _ ?_).trans_lt (ENNReal.add_lt_top.2 ⟨hess₁, hess₂⟩)
    filter_upwards [ENNReal.ae_le_essSup (fun u : ℝ≥0 ↦ eLpNorm (Y₁ u) (ENNReal.ofReal p) P),
      ENNReal.ae_le_essSup (fun u : ℝ≥0 ↦ eLpNorm (Y₂ u) (ENNReal.ofReal p) P)] with u hu1 hu2
    exact (eLpNorm_sub_le (ENNReal.one_le_ofReal.2 hp1)).trans (add_le_add hu1 hu2)
  have hDb_le (u : ℝ≥0) : eLpNorm (Db u) (ENNReal.ofReal p) P ≤
      ENNReal.ofReal L * eLpNorm (Y₁ u - Y₂ u) (ENNReal.ofReal p) P := by
    refine (eLpNorm_mono_ae_real (g := L • fun ω ↦ ‖(Y₁ u - Y₂ u) ω‖)
      (aestronglyMeasurable_eval_of_isStronglyProgressive hDb_p u)
      (.of_forall fun ω ↦ (hasLipschitzSVECoeffs_iff.mp hLip).2.1 (Y₁ u ω) (Y₂ u ω))).trans ?_
    exact (eLpNorm_const_smul_le' (c := L)).trans_eq (by
      rw [Real.eNorm_eq_ofReal hLip.pos.le]
      exact congrArg _ (eLpNorm_norm _
        (aestronglyMeasurable_eval_of_isStronglyProgressive (hY₁.sub hY₂) u)))
  have hDσ_le (u : ℝ≥0) : eLpNorm (Dσ u) (ENNReal.ofReal p) P ≤
      ENNReal.ofReal L * eLpNorm (Y₁ u - Y₂ u) (ENNReal.ofReal p) P := by
    rw [← eLpNorm_matToL2ER_comp]
    refine (eLpNorm_mono_ae_real (g := L • fun ω ↦ ‖(Y₁ u - Y₂ u) ω‖)
      (continuous_matToL2ER.comp_aestronglyMeasurable
        (aestronglyMeasurable_eval_of_isStronglyProgressive hDσ_p u))
      (.of_forall fun ω ↦ (hasLipschitzSVECoeffs_iff.mp hLip).2.2 (Y₁ u ω) (Y₂ u ω))).trans ?_
    exact (eLpNorm_const_smul_le' (c := L)).trans_eq (by
      rw [Real.eNorm_eq_ofReal hLip.pos.le]
      exact congrArg _ (eLpNorm_norm _
        (aestronglyMeasurable_eval_of_isStronglyProgressive (hY₁.sub hY₂) u)))
  have hDb_ess : essSup (fun u : ℝ≥0 ↦ eLpNorm (Db u) (ENNReal.ofReal p) P)
      (nnvolume.restrict (Set.Icc 0 T.toNNReal)) < ⊤ :=
    (essSup_le_of_ae_le _ ((ENNReal.ae_le_essSup _).mono fun u hu ↦
      (hDb_le u).trans (mul_le_mul_of_nonneg_left hu zero_le))).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hDY_ess)
  have hDσ_ess : essSup (fun u : ℝ≥0 ↦ eLpNorm (Dσ u) (ENNReal.ofReal p) P)
      (nnvolume.restrict (Set.Icc 0 T.toNNReal)) < ⊤ :=
    (essSup_le_of_ae_le _ ((ENNReal.ae_le_essSup _).mono fun u hu ↦
      (hDσ_le u).trans (mul_le_mul_of_nonneg_left hu zero_le))).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hDY_ess)
  rcases norm_lp_bochnerVolterra_le (P := P) (ℱ := ℱ) (K := K₁) (V := fun u ω ↦ b (Y₁ u ω))
    le_rfl t.coe_nonneg ht hp1 hdiag.1.1.of_uncurry_left hK₁t
    (fun S ↦ hLip.continuous_drift.comp_stronglyMeasurable (hY₁ S))
    ((hLip.essSup_drift_le_sveCoeffBoundDrift hp1 hess₁).trans_lt ENNReal.ofReal_lt_top)
    with ⟨hb₁_int, _, _⟩
  rcases norm_lp_bochnerVolterra_le (P := P) (ℱ := ℱ) (K := K₁) (V := fun u ω ↦ b (Y₂ u ω))
    le_rfl t.coe_nonneg ht hp1 hdiag.1.1.of_uncurry_left hK₁t
    (fun S ↦ hLip.continuous_drift.comp_stronglyMeasurable (hY₂ S))
    ((hLip.essSup_drift_le_sveCoeffBoundDrift hp1 hess₂).trans_lt ENNReal.ofReal_lt_top)
    with ⟨hb₂_int, _, _⟩
  rcases norm_lp_bochnerVolterra_le (P := P) (ℱ := ℱ) (K := K₁) (V := Db)
    le_rfl t.coe_nonneg ht hp1 hdiag.1.1.of_uncurry_left hK₁t hDb_p hDb_ess
    with ⟨_, hDb_mem, hDb_bd⟩
  have hσ_ess_fn (Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)) (hYp : IsStronglyProgressive ℱ Y)
      (hess : essSup (fun u : ℝ≥0 ↦ eLpNorm (Y u) (ENNReal.ofReal p) P)
        (nnvolume.restrict (Set.Icc 0 T.toNNReal)) < ⊤) :
      essSup (fun u : ℝ≥0 ↦ eLpNorm (fun ω ↦ σ (Y u ω)) (ENNReal.ofReal p) P)
        (nnvolume.restrict (Set.Icc 0 T.toNNReal)) < ⊤ :=
    (hLip.essSup_diffusion_le_sveCoeffBoundDiffusion hp1 hess).trans_lt ENNReal.ofReal_lt_top
  rcases norm_lp_volterraStochIntegralOn_slice_le hW hWc le_rfl t.coe_nonneg ht hp
    hdiag.2.1.1.of_uncurry_left hK₂t
    (fun S ↦ hLip.continuous_diffusion.comp_stronglyMeasurable (hY₁ S)) (hσ_ess_fn Y₁ hY₁ hess₁)
    with ⟨hσ₁_int, _, _⟩
  rcases norm_lp_volterraStochIntegralOn_slice_le hW hWc le_rfl t.coe_nonneg ht hp
    hdiag.2.1.1.of_uncurry_left hK₂t
    (fun S ↦ hLip.continuous_diffusion.comp_stronglyMeasurable (hY₂ S)) (hσ_ess_fn Y₂ hY₂ hess₂)
    with ⟨hσ₂_int, _, _⟩
  rcases norm_lp_volterraStochIntegralOn_slice_le hW hWc le_rfl t.coe_nonneg ht hp
    hdiag.2.1.1.of_uncurry_left hK₂t hDσ_p hDσ_ess with ⟨_, hDσ_mem, hDσ_bd⟩
  have hU_eq : U t =ᵐ[P] (fun ω ↦ ∫ u in Set.Ioo 0 (t : ℝ), K₁ (t : ℝ) u • Db u.toNNReal ω) +
      volterraStochIntegralOn hW K₂ Dσ 0 (t : ℝ) := by
    filter_upwards [hU_ae, hb₁_int, hb₂_int,
      volterraStochIntegralOn_sub_integrand_ae_eq hW hWc hσ₁_int hσ₂_int] with ω hU hb1 hb2 hsub
    rw [hU, Pi.add_apply]; congr 1
    · rw [sveDriftIntegral_apply, sveDriftIntegral_apply, ← integral_sub hb1 hb2]
      exact integral_congr_ae (.of_forall fun u ↦ (smul_sub _ _ _).symm)
    · simp only [volterraStochIntegral_apply, Pi.sub_apply] at hsub ⊢; exact hsub.symm
  have hU_mem : MemLp (U t) (ENNReal.ofReal p) P := (hDb_mem.add hDσ_mem).ae_eq hU_eq.symm
  let F_dy (u : ℝ≥0) : ℝ≥0∞ := eLpNorm ((Y₁ - Y₂) u) (ENNReal.ofReal p) P
  have hF_dy_m : Measurable F_dy := measurable_eLpNorm_of_isStronglyProgressive (hY₁.sub hY₂) _
  have hDY_r : eLpNormEssSup (fun u : ℝ ↦ F_dy u.toNNReal) (volume.restrict (Set.Icc 0 T)) < ⊤ :=
    (essSup_nnvolume_Icc_eq_eLpNormEssSup hT.le hF_dy_m).trans_lt hDY_ess
  have hDY_int_fin : ∀ᵐ u ∂volume.restrict (Set.Ioo 0 (t : ℝ)),
      eLpNorm (Y₁ u.toNNReal - Y₂ u.toNNReal) (ENNReal.ofReal p) P < ⊤ := by
    filter_upwards [((ae_le_eLpNormEssSup (f := fun r : ℝ ↦ F_dy r.toNNReal)
      (μ := volume.restrict (Set.Icc 0 T))).filter_mono (ae_mono (Measure.restrict_mono
        (Set.Ioo_subset_Icc_self.trans (Set.Icc_subset_Icc_right ht)) le_rfl)))] with u hu
    rw [eNorm_eq_self] at hu; exact hu.trans_lt hDY_r
  have hK₁_int : IntegrableOn (fun u ↦ |K₁ (t : ℝ) u| *
      (eLpNorm (Y₁ u.toNNReal - Y₂ u.toNNReal) (ENNReal.ofReal p) P).toReal)
      (Set.Ioo 0 (t : ℝ)) volume := by
    let M := (essSup F_dy (nnvolume.restrict (Set.Icc 0 T.toNNReal))).toReal
    have hDY_eq : eLpNormEssSup (fun u : ℝ ↦ F_dy u.toNNReal) (volume.restrict (Set.Icc 0 T)) =
        ENNReal.ofReal M := by
      rw [essSup_nnvolume_Icc_eq_eLpNormEssSup hT.le hF_dy_m,
        ENNReal.ofReal_toReal (by simpa [F_dy] using hDY_ess.ne)]
    exact ((memLp_one_iff_integrable.1 hK₁t).norm.mul_const M).mono'
      ((memLp_one_iff_integrable.1 hK₁t).norm.aestronglyMeasurable.mul
        ((hF_dy_m.comp measurable_real_toNNReal).ennreal_toReal.aestronglyMeasurable.restrict))
      (((ae_le_eLpNormEssSup (f := fun r : ℝ ↦ F_dy r.toNNReal)
        (μ := volume.restrict (Set.Icc 0 T))).filter_mono (ae_mono (Measure.restrict_mono
          (Set.Ioo_subset_Icc_self.trans (Set.Icc_subset_Icc_right ht)) le_rfl))).mono
        fun u hu ↦ by
          rw [eNorm_eq_self, hDY_eq] at hu
          rw [Real.norm_of_nonneg (by positivity)]
          exact mul_le_mul_of_nonneg_left ((ENNReal.toReal_mono ENNReal.ofReal_ne_top hu).trans_eq
            (ENNReal.toReal_ofReal ENNReal.toReal_nonneg)) (abs_nonneg _))
  have hK₂_int : IntegrableOn (fun u ↦ |K₂ (t : ℝ) u| ^ 2 *
      (eLpNorm (Y₁ u.toNNReal - Y₂ u.toNNReal) (ENNReal.ofReal p) P).toReal ^ 2)
      (Set.Ioo 0 (t : ℝ)) volume := by
    let M := (essSup F_dy (nnvolume.restrict (Set.Icc 0 T.toNNReal))).toReal
    have hDY_eq : eLpNormEssSup (fun u : ℝ ↦ F_dy u.toNNReal) (volume.restrict (Set.Icc 0 T)) =
        ENNReal.ofReal M := by
      rw [essSup_nnvolume_Icc_eq_eLpNormEssSup hT.le hF_dy_m,
        ENNReal.ofReal_toReal (by simpa [F_dy] using hDY_ess.ne)]
    have hK2s : IntegrableOn (fun u ↦ |K₂ (t : ℝ) u| ^ 2) (Set.Ioo 0 (t : ℝ)) volume := by
      simp_rw [sq_abs]; exact hK₂t.integrable_sq
    exact (hK2s.mul_const (M ^ 2)).mono' (hK2s.aestronglyMeasurable.mul
      (((hF_dy_m.comp measurable_real_toNNReal).ennreal_toReal.pow_const 2
        ).aestronglyMeasurable.restrict))
      (((ae_le_eLpNormEssSup (f := fun r : ℝ ↦ F_dy r.toNNReal)
        (μ := volume.restrict (Set.Icc 0 T))).filter_mono (ae_mono (Measure.restrict_mono
          (Set.Ioo_subset_Icc_self.trans (Set.Icc_subset_Icc_right ht)) le_rfl))).mono
        fun u hu ↦ by
          rw [eNorm_eq_self, hDY_eq] at hu
          rw [Real.norm_of_nonneg (by positivity)]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ENNReal.toReal_nonneg
            ((ENNReal.toReal_mono ENNReal.ofReal_ne_top hu).trans_eq
              (ENNReal.toReal_ofReal ENNReal.toReal_nonneg)) 2) (sq_nonneg _))
  refine ⟨hU_mem, ?_⟩
  have htri : (eLpNorm (U t) (ENNReal.ofReal p) P).toReal ≤
      (eLpNorm (fun ω ↦ ∫ u in Set.Ioo 0 (t : ℝ), K₁ (t : ℝ) u • Db u.toNNReal ω)
        (ENNReal.ofReal p) P).toReal +
      (eLpNorm (volterraStochIntegralOn hW K₂ Dσ 0 (t : ℝ)) (ENNReal.ofReal p) P).toReal := by
    rw [eLpNorm_congr_ae hU_eq, ← ENNReal.toReal_add hDb_mem.eLpNorm_ne_top hDσ_mem.eLpNorm_ne_top]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hDb_mem.eLpNorm_ne_top,
      hDσ_mem.eLpNorm_ne_top⟩) (eLpNorm_add_le (ENNReal.one_le_ofReal.2 hp1))
  refine htri.trans (add_le_add (hDb_bd.trans ?_) (hDσ_bd.trans ?_))
  · rw [← integral_const_mul]
    refine integral_mono_ae ?_ (hK₁_int.const_mul L) (hDY_int_fin.mono fun u hu ↦ ?_)
    · exact hK₁_int.const_mul L |>.mono'
        (((memLp_one_iff_integrable.1 hK₁t).norm.aestronglyMeasurable).mul
          (((measurable_eLpNorm_of_isStronglyProgressive hDb_p _).comp
            measurable_real_toNNReal).ennreal_toReal.aestronglyMeasurable.restrict))
        (hDY_int_fin.mono fun u hu ↦ by
          rw [Real.norm_of_nonneg (by positivity)]
          have h1 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hu.ne)
            (hDb_le u.toNNReal)
          rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hLip.pos.le] at h1
          exact (mul_le_mul_of_nonneg_left h1 (abs_nonneg _)).trans_eq (by ring))
    · dsimp only
      have h1 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hu.ne)
        (hDb_le u.toNNReal)
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hLip.pos.le] at h1
      exact (mul_le_mul_of_nonneg_left h1 (abs_nonneg _)).trans_eq (by ring)
  · rw [mul_comm L (Real.sqrt (sveBdgConst p)), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
    rw [← Real.sqrt_sq hLip.pos.le, ← Real.sqrt_mul (sq_nonneg L)]
    refine Real.sqrt_le_sqrt ?_
    rw [← integral_const_mul]
    have hDσ_int_sq : IntegrableOn (fun u ↦ |K₂ (t : ℝ) u| ^ 2 *
        (eLpNorm (Dσ u.toNNReal) (ENNReal.ofReal p) P).toReal ^ 2)
        (Set.Ioo 0 (t : ℝ)) volume := by
      have hK2s : IntegrableOn (fun u ↦ |K₂ (t : ℝ) u| ^ 2) (Set.Ioo 0 (t : ℝ)) volume := by
        simp_rw [sq_abs]; exact hK₂t.integrable_sq
      have hm := measurable_eLpNorm_comp_mat (P := P) hDσ_p (ENNReal.ofReal p)
      exact (hK₂_int.const_mul (L ^ 2)).mono' (hK2s.aestronglyMeasurable.mul
        (((hm.comp measurable_real_toNNReal).ennreal_toReal.pow_const 2
          ).aestronglyMeasurable.restrict)) (hDY_int_fin.mono fun u hu ↦ by
        rw [Real.norm_of_nonneg (by positivity)]
        have h1 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hu.ne)
          (hDσ_le u.toNNReal)
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hLip.pos.le] at h1
        have hsq := pow_le_pow_left₀ ENNReal.toReal_nonneg h1 2
        exact (mul_le_mul_of_nonneg_left hsq (sq_nonneg _)).trans_eq (by ring))
    exact integral_mono_ae hDσ_int_sq (hK₂_int.const_mul (L ^ 2)) (hDY_int_fin.mono fun u hu ↦ by
      dsimp only
      have h1 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hu.ne)
        (hDσ_le u.toNNReal)
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hLip.pos.le] at h1
      have hsq := pow_le_pow_left₀ ENNReal.toReal_nonneg h1 2
      exact (mul_le_mul_of_nonneg_left hsq (sq_nonneg _)).trans_eq (by ring))

private def picard_step_sve {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {m d : ℕ} {W : Fin d → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P) (hWc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    {p : ℝ} (hp : 2 ≤ p) {X₀ : Ω → EuclideanSpace ℝ (Fin m)}
    (hX₀_lp : MemLp X₀ (ENNReal.ofReal p) P) (hX₀_m : Measurable[ℱ 0] X₀)
    {b : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {σ : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin d) ℝ} {L : ℝ}
    (hLip : HasLipschitzSVECoeffs b σ L) {K₁ K₂ : ℝ → ℝ → ℝ} {η α : ℝ → ℝ}
    (hdiag : HasNonConvKernelDiagBounds K₁ K₂ η α)
    (Z : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)) (hZp : IsStronglyProgressive ℱ Z)
    (hZc0 : ∀ T > 0, eC0LpNorm P Z p T < ⊤) :
    {Y' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m) // IsStronglyProgressive ℱ Y' ∧
      (∀ T > 0, eC0LpNorm P Y' p T < ⊤) ∧ ∀ t : ℝ≥0, Y' t =ᵐ[P] fun ω ↦
        X₀ ω + sveDriftIntegral K₁ b Z t ω +
          volterraStochIntegral hW K₂ (fun u ω' ↦ σ (Z u ω')) t ω} := by
  have := hW.isProbabilityMeasure; have hp1 : 1 ≤ p := by linarith
  have hX₀_prog : IsStronglyProgressive ℱ (fun _ ω ↦ X₀ ω) := fun T ↦ by
    let _ : MeasurableSpace Ω := ℱ T
    exact ((hX₀_m.mono (ℱ.mono zero_le) le_rfl).comp measurable_snd).stronglyMeasurable
  have hZ_ess (T : ℝ) (hT : 0 < T) : essSup (fun u : ℝ≥0 ↦ eLpNorm (Z u) (ENNReal.ofReal p) P)
      (nnvolume.restrict (Set.Icc 0 T.toNNReal)) < ⊤ :=
    (essSup_le_of_ae_le _ ((ae_restrict_mem measurableSet_Icc).mono fun u hu ↦
      eLpNorm_le_eC0LpNorm hu.2)).trans_lt (hZc0 T hT)
  have hσ_ess2 (T : ℝ) (hT : 0 < T) : essSup (fun u : ℝ≥0 ↦
      eLpNorm (fun ω ↦ σ (Z u ω)) 2 P) (nnvolume.restrict (Set.Icc 0 T.toNNReal)) < ⊤ := by
    refine (essSup_le_of_ae_le _ ((ENNReal.ae_le_essSup (fun u : ℝ≥0 ↦
      eLpNorm (fun ω ↦ σ (Z u ω)) (ENNReal.ofReal p) P)).mono fun u hu ↦ ?_)).trans_lt
      ((hLip.essSup_diffusion_le_sveCoeffBoundDiffusion hp1 (hZ_ess T hT)).trans_lt
        ENNReal.ofReal_lt_top)
    dsimp only at hu ⊢
    have h1 := (eLpNorm_le_eLpNorm_of_exponent_le (μ := P)
      (f := fun ω ↦ matToL2ER (σ (Z u ω))) (p := 2) (q := ENNReal.ofReal p)
      (by norm_num; exact hp)).trans (by simpa only [eLpNorm_matToL2ER_comp] using hu)
    simpa only [eLpNorm_matToL2ER_comp] using h1
  have hex := exists_stronglyProgressive_modification_volterraStochIntegral hW hWc hdiag
    (Z := fun u ω ↦ σ (Z u ω))
    (fun S ↦ hLip.continuous_diffusion.comp_stronglyMeasurable (hZp S)) hσ_ess2
  let V := hex.choose
  have hVp : IsStronglyProgressive ℱ V := hex.choose_spec.1
  have hV_ae : ∀ t : ℝ≥0, V t =ᵐ[P] volterraStochIntegral hW K₂ (fun u ω' ↦ σ (Z u ω')) t :=
    hex.choose_spec.2
  let Y' (t : ℝ≥0) (ω : Ω) := X₀ ω + sveDriftIntegral K₁ b Z t ω + V t ω
  have hY'p : IsStronglyProgressive ℱ Y' :=
    (hX₀_prog.add (isStronglyProgressive_sveDriftIntegral hdiag.1.1 hLip.continuous_drift
      hZp)).add hVp
  refine ⟨Y', hY'p, fun T hT ↦ ?_, fun t ↦ (hV_ae t).mono fun ω hω ↦ by
    change X₀ ω + sveDriftIntegral K₁ b Z t ω + V t ω = _
    rw [hω]⟩
  rcases hdiag.2.2 T hT with ⟨hη, hα, hslice⟩
  rcases hLip.c0LpNorm_drift_and_diffusion_le hp1 (hZc0 T hT) with ⟨⟨_, hb_bd⟩, ⟨_, hσ_bd⟩⟩
  let Mb := ‖b 0‖ + L * c0LpNorm P Z p T
  let Mσ := ‖σ 0‖ + L * c0LpNorm P Z p T
  have hM0 : 0 ≤ (eLpNorm X₀ (ENNReal.ofReal p) P).toReal +
      Mb * (η T * T ^ α T) + Real.sqrt (sveBdgConst p) * (Mσ * (η T * T ^ α T)) := by
    have : 0 ≤ Mb := (c0LpNorm_nonneg P (fun t ω ↦ b (Z t ω)) p T).trans hb_bd
    have : 0 ≤ Mσ := (c0LpNorm_nonneg P (fun t ω ↦ σ (Z t ω)) p T).trans hσ_bd
    have : 0 ≤ η T * T ^ α T := mul_nonneg hη.le (Real.rpow_nonneg hT.le _)
    positivity
  refine (eC0LpNorm_le_and_c0LpNorm_le hM0 fun t ht ↦ ?_).1.trans_lt ENNReal.ofReal_lt_top
  have htT : (t : ℝ) ≤ T := (NNReal.coe_le_coe.2 ht).trans_eq (Real.coe_toNNReal T hT.le)
  rcases hslice 0 t le_rfl t.coe_nonneg htT with ⟨⟨hK₁m, hK₁b⟩, ⟨hK₂m, hK₂b⟩⟩
  rcases norm_lp_bochnerVolterra_le (P := P) (ℱ := ℱ) (K := K₁) (V := fun u ω ↦ b (Z u ω))
    le_rfl t.coe_nonneg htT hp1 hdiag.1.1.of_uncurry_left hK₁m
    (fun S ↦ hLip.continuous_drift.comp_stronglyMeasurable (hZp S))
    ((hLip.essSup_drift_le_sveCoeffBoundDrift hp1 (hZ_ess T hT)).trans_lt ENNReal.ofReal_lt_top)
    with ⟨_, hbI_mem, hbI_bd⟩
  have hσ_ess_Z : essSup (fun u : ℝ≥0 ↦ eLpNorm (fun ω ↦ σ (Z u ω)) (ENNReal.ofReal p) P)
      (nnvolume.restrict (Set.Icc 0 T.toNNReal)) < ⊤ :=
    (hLip.essSup_diffusion_le_sveCoeffBoundDiffusion hp1 (hZ_ess T hT)).trans_lt
      ENNReal.ofReal_lt_top
  rcases norm_lp_volterraStochIntegralOn_slice_le hW hWc le_rfl t.coe_nonneg htT hp
    hdiag.2.1.1.of_uncurry_left hK₂m
    (fun S ↦ hLip.continuous_diffusion.comp_stronglyMeasurable (hZp S)) hσ_ess_Z
    with ⟨_, hσI_mem, hσI_bd⟩
  have hbI_mem' : MemLp (sveDriftIntegral K₁ b Z t) (ENNReal.ofReal p) P := by
    have heq : sveDriftIntegral K₁ b Z t =
        fun ω ↦ ∫ u in Set.Ioo 0 (t : ℝ), K₁ (t : ℝ) u • b (Z u.toNNReal ω) :=
      funext fun ω ↦ sveDriftIntegral_apply K₁ b Z t ω
    rwa [heq]
  have hσI_mem' : MemLp (volterraStochIntegral hW K₂ (fun u ω' ↦ σ (Z u ω')) t)
      (ENNReal.ofReal p) P := by
    rwa [volterraStochIntegral_def]
  have hVt_mem : MemLp (V t) (ENNReal.ofReal p) P := hσI_mem'.ae_eq (hV_ae t).symm
  have hY't_mem : MemLp (Y' t) (ENNReal.ofReal p) P := (hX₀_lp.add hbI_mem').add hVt_mem
  refine ⟨hY't_mem, ?_⟩
  have htri : (eLpNorm (Y' t) (ENNReal.ofReal p) P).toReal ≤
      (eLpNorm X₀ (ENNReal.ofReal p) P).toReal +
      (eLpNorm (sveDriftIntegral K₁ b Z t) (ENNReal.ofReal p) P).toReal +
      (eLpNorm (volterraStochIntegralOn hW K₂ (fun u ω' ↦ σ (Z u ω')) 0 (t : ℝ))
        (ENNReal.ofReal p) P).toReal := by
    have h12 := hX₀_lp.add hbI_mem'
    have ha : (eLpNorm (Y' t) (ENNReal.ofReal p) P).toReal ≤
        (eLpNorm (X₀ + sveDriftIntegral K₁ b Z t) (ENNReal.ofReal p) P).toReal +
        (eLpNorm (V t) (ENNReal.ofReal p) P).toReal := by
      rw [← ENNReal.toReal_add h12.eLpNorm_ne_top hVt_mem.eLpNorm_ne_top]
      exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨h12.eLpNorm_ne_top,
        hVt_mem.eLpNorm_ne_top⟩) (eLpNorm_add_le (ENNReal.one_le_ofReal.2 hp1))
    have hb : (eLpNorm (X₀ + sveDriftIntegral K₁ b Z t) (ENNReal.ofReal p) P).toReal ≤
        (eLpNorm X₀ (ENNReal.ofReal p) P).toReal +
        (eLpNorm (sveDriftIntegral K₁ b Z t) (ENNReal.ofReal p) P).toReal := by
      rw [← ENNReal.toReal_add hX₀_lp.eLpNorm_ne_top hbI_mem'.eLpNorm_ne_top]
      exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hX₀_lp.eLpNorm_ne_top,
        hbI_mem'.eLpNorm_ne_top⟩) (eLpNorm_add_le (ENNReal.one_le_ofReal.2 hp1))
    rw [eLpNorm_congr_ae (hV_ae t)] at ha
    change _ ≤ _ + (eLpNorm (volterraStochIntegral hW K₂ (fun u ω' ↦ σ (Z u ω')) t)
        (ENNReal.ofReal p) P).toReal at ha
    rw [volterraStochIntegral_def] at ha
    exact ha.trans (add_le_add hb le_rfl)
  have hb_int_le : ∫ u in Set.Ioo 0 (t : ℝ), |K₁ (t : ℝ) u| *
      (eLpNorm (fun ω ↦ b (Z u.toNNReal ω)) (ENNReal.ofReal p) P).toReal ≤
      Mb * (η T * T ^ α T) := by
    have hMb : 0 ≤ Mb := (c0LpNorm_nonneg P (fun s ω ↦ b (Z s ω)) p T).trans hb_bd
    have hFbm : Measurable fun r : ℝ≥0 ↦ eLpNorm (fun ω ↦ b (Z r ω)) (ENNReal.ofReal p) P :=
      measurable_eLpNorm_of_isStronglyProgressive
        (fun S ↦ hLip.continuous_drift.comp_stronglyMeasurable (hZp S)) _
    have hbd_u (u : ℝ) (hu : u ∈ Set.Ioo 0 (t : ℝ)) :
        (eLpNorm (fun ω ↦ b (Z u.toNNReal ω)) (ENNReal.ofReal p) P).toReal ≤ Mb :=
      (toReal_eLpNorm_le_c0LpNorm (hLip.c0LpNorm_drift_and_diffusion_le hp1 (hZc0 T hT)).1.1
        (Real.toNNReal_le_toNNReal (hu.2.le.trans htT))).trans hb_bd
    have h1 : ∫ u in Set.Ioo 0 (t : ℝ), |K₁ (t : ℝ) u| *
        (eLpNorm (fun ω ↦ b (Z u.toNNReal ω)) (ENNReal.ofReal p) P).toReal ≤
        ∫ u in Set.Ioo 0 (t : ℝ), |K₁ (t : ℝ) u| * Mb := by
      refine setIntegral_mono_on ?_ ((memLp_one_iff_integrable.1 hK₁m).norm.mul_const Mb)
        measurableSet_Ioo fun u hu ↦ mul_le_mul_of_nonneg_left (hbd_u u hu) (abs_nonneg _)
      exact ((memLp_one_iff_integrable.1 hK₁m).norm.mul_const Mb).mono'
        ((memLp_one_iff_integrable.1 hK₁m).norm.aestronglyMeasurable.mul
          ((hFbm.comp measurable_real_toNNReal).ennreal_toReal.aestronglyMeasurable.restrict))
        ((ae_restrict_mem measurableSet_Ioo).mono fun u hu ↦ by
          rw [Real.norm_of_nonneg (by positivity)]
          exact mul_le_mul_of_nonneg_left (hbd_u u hu) (abs_nonneg _))
    rw [integral_mul_const, mul_comm _ Mb] at h1
    have hK1_eq : ∫ u in Set.Ioo 0 (t : ℝ), |K₁ (t : ℝ) u| =
        (eLpNorm (K₁ (t : ℝ)) 1 (volume.restrict (Set.Ioo 0 (t : ℝ)))).toReal := by
      rw [eLpNorm_one_eq_lintegral_eNorm hK₁m.aestronglyMeasurable,
        integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ ↦ abs_nonneg _)
          (memLp_one_iff_integrable.1 hK₁m).norm.aestronglyMeasurable]
      congr 2; ext u; rw [← Real.eNorm_eq_ofReal_abs]
    rw [hK1_eq] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (hK₁b.trans (mul_le_mul_of_nonneg_left
      (by rw [sub_zero]; exact Real.rpow_le_rpow t.coe_nonneg htT hα.1.le) hη.le)) hMb)
  have hσ_int_le : Real.sqrt (∫ u in Set.Ioo 0 (t : ℝ), |K₂ (t : ℝ) u| ^ 2 *
      (eLpNorm (fun ω ↦ σ (Z u.toNNReal ω)) (ENNReal.ofReal p) P).toReal ^ 2) ≤
      Mσ * (η T * T ^ α T) := by
    have hMσ : 0 ≤ Mσ := (c0LpNorm_nonneg P (fun s ω ↦ σ (Z s ω)) p T).trans hσ_bd
    have hK2s : IntegrableOn (fun u ↦ |K₂ (t : ℝ) u| ^ 2) (Set.Ioo 0 (t : ℝ)) volume := by
      simp_rw [sq_abs]; exact hK₂m.integrable_sq
    have hmσ := measurable_eLpNorm_comp_mat (P := P) (Z := fun u ω ↦ σ (Z u ω))
      (fun S ↦ hLip.continuous_diffusion.comp_stronglyMeasurable (hZp S)) (ENNReal.ofReal p)
    have hbd_u (u : ℝ) (hu : u ∈ Set.Ioo 0 (t : ℝ)) :
        (eLpNorm (fun ω ↦ σ (Z u.toNNReal ω)) (ENNReal.ofReal p) P).toReal ≤ Mσ :=
      (toReal_eLpNorm_le_c0LpNorm (hLip.c0LpNorm_drift_and_diffusion_le hp1 (hZc0 T hT)).2.1
        (Real.toNNReal_le_toNNReal (hu.2.le.trans htT))).trans hσ_bd
    have h1 : ∫ u in Set.Ioo 0 (t : ℝ), |K₂ (t : ℝ) u| ^ 2 *
        (eLpNorm (fun ω ↦ σ (Z u.toNNReal ω)) (ENNReal.ofReal p) P).toReal ^ 2 ≤
        ∫ u in Set.Ioo 0 (t : ℝ), |K₂ (t : ℝ) u| ^ 2 * Mσ ^ 2 := by
      refine setIntegral_mono_on ?_ (hK2s.mul_const (Mσ ^ 2)) measurableSet_Ioo fun u hu ↦
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ENNReal.toReal_nonneg (hbd_u u hu) 2)
          (sq_nonneg _)
      exact (hK2s.mul_const (Mσ ^ 2)).mono' (hK2s.aestronglyMeasurable.mul
        (((hmσ.comp measurable_real_toNNReal).ennreal_toReal.pow_const 2
          ).aestronglyMeasurable.restrict))
        ((ae_restrict_mem measurableSet_Ioo).mono fun u hu ↦ by
          rw [Real.norm_of_nonneg (by positivity)]
          exact mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ ENNReal.toReal_nonneg (hbd_u u hu) 2) (sq_nonneg _))
    rw [integral_mul_const, mul_comm _ (Mσ ^ 2)] at h1
    have hK2_eq : ∫ u in Set.Ioo 0 (t : ℝ), |K₂ (t : ℝ) u| ^ 2 =
        (eLpNorm (K₂ (t : ℝ)) 2 (volume.restrict (Set.Ioo 0 (t : ℝ)))).toReal ^ 2 := by
      have hle := eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
        hK₂m.aestronglyMeasurable
      rw [ENNReal.toReal_ofNat] at hle
      rw [hle, ← ENNReal.toReal_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
        show (1 : ℝ) / 2 * ((2 : ℕ) : ℝ) = 1 by norm_num, ENNReal.rpow_one,
        ← ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ sq_nonneg _),
        ofReal_integral_eq_lintegral_ofReal hK2s (.of_forall fun _ ↦ sq_nonneg _)]
      congr 2; ext u
      rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) zero_le_two,
        Real.rpow_two]
    rw [hK2_eq] at h1
    refine (Real.sqrt_le_sqrt h1).trans ?_
    rw [Real.sqrt_mul (sq_nonneg Mσ), Real.sqrt_sq hMσ, Real.sqrt_sq ENNReal.toReal_nonneg]
    exact mul_le_mul_of_nonneg_left (hK₂b.trans (mul_le_mul_of_nonneg_left
      (by rw [sub_zero]; exact Real.rpow_le_rpow t.coe_nonneg htT hα.1.le) hη.le)) hMσ
  have hbI_bd' : (eLpNorm (sveDriftIntegral K₁ b Z t) (ENNReal.ofReal p) P).toReal ≤
      ∫ u in Set.Ioo 0 (t : ℝ), |K₁ (t : ℝ) u| *
        (eLpNorm (fun ω ↦ b (Z u.toNNReal ω)) (ENNReal.ofReal p) P).toReal := by
    have heq : sveDriftIntegral K₁ b Z t =
        fun ω ↦ ∫ u in Set.Ioo 0 (t : ℝ), K₁ (t : ℝ) u • b (Z u.toNNReal ω) :=
      funext fun ω ↦ sveDriftIntegral_apply K₁ b Z t ω
    rwa [heq]
  exact htri.trans (add_le_add (add_le_add le_rfl (hbI_bd'.trans hb_int_le))
    (hσI_bd.trans (mul_le_mul_of_nonneg_left hσ_int_le (Real.sqrt_nonneg _))))

private lemma exists_prog_sve_all_t {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {m d : ℕ} {W : Fin d → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P) (hWc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    {p : ℝ} (hp : 2 ≤ p) {X₀ : Ω → EuclideanSpace ℝ (Fin m)}
    (hX₀_lp : MemLp X₀ (ENNReal.ofReal p) P) (hX₀_m : Measurable[ℱ 0] X₀)
    {b : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {σ : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin d) ℝ} {L : ℝ}
    (hLip : HasLipschitzSVECoeffs b σ L) {K₁ K₂ : ℝ → ℝ → ℝ} {η α : ℝ → ℝ}
    (hdiag : HasNonConvKernelDiagBounds K₁ K₂ η α) :
    ∃ Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m), IsStronglyProgressive ℱ Y ∧
      (∀ T > 0, eC0LpNorm P Y p T < ⊤ ∧
        essSup (fun t : ℝ≥0 ↦ eLpNorm (Y t) (ENNReal.ofReal p) P)
          (nnvolume.restrict (Set.Icc 0 T.toNNReal)) < ⊤) ∧
      ∀ t : ℝ≥0,
        (∀ᵐ ω ∂P, IntegrableOn (fun u : ℝ ↦ K₁ (t : ℝ) u • b (Y u.toNNReal ω))
          (Set.Ioo 0 (t : ℝ)) volume) ∧
        VolterraStochIntegrable ℱ P K₂ (fun u ω ↦ σ (Y u ω)) 0 (t : ℝ) ∧
        Y t =ᵐ[P] fun ω ↦ X₀ ω + sveDriftIntegral K₁ b Y t ω +
          volterraStochIntegral hW K₂ (fun u ω' ↦ σ (Y u ω')) t ω := by
  have := hW.isProbabilityMeasure; have hp1 : 1 ≤ p := by linarith
  have hX₀_prog : IsStronglyProgressive ℱ (fun _ ω ↦ X₀ ω) := fun T ↦ by
    let _ : MeasurableSpace Ω := ℱ T
    exact ((hX₀_m.mono (ℱ.mono zero_le) le_rfl).comp measurable_snd).stronglyMeasurable
  let step := picard_step_sve hW hWc hp hX₀_lp hX₀_m hLip hdiag
  let iter : ℕ → {Z : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m) //
      IsStronglyProgressive ℱ Z ∧ ∀ T > 0, eC0LpNorm P Z p T < ⊤} :=
    Nat.rec
      ⟨fun _ ω ↦ X₀ ω, hX₀_prog, fun T _ ↦ (eC0LpNorm_le_and_c0LpNorm_le
        ENNReal.toReal_nonneg fun _ _ ↦ ⟨hX₀_lp, le_rfl⟩).1.trans_lt ENNReal.ofReal_lt_top⟩
      fun _ prev ↦
        let nxt := step prev.1 prev.2.1 prev.2.2
        ⟨nxt.1, nxt.2.1, nxt.2.2.1⟩
  let Yn (n : ℕ) := (iter n).1
  have hYn_p (n : ℕ) : IsStronglyProgressive ℱ (Yn n) := (iter n).2.1
  have hYn_c0 (n : ℕ) (T : ℝ) (hT : 0 < T) : eC0LpNorm P (Yn n) p T < ⊤ := (iter n).2.2 T hT
  have hYn_ess (n : ℕ) (T : ℝ) (hT : 0 < T) :
      essSup (fun u : ℝ≥0 ↦ eLpNorm (Yn n u) (ENNReal.ofReal p) P)
        (nnvolume.restrict (Set.Icc 0 T.toNNReal)) < ⊤ :=
    (essSup_le_of_ae_le _ ((ae_restrict_mem measurableSet_Icc).mono fun u hu ↦
      eLpNorm_le_eC0LpNorm hu.2)).trans_lt (hYn_c0 n T hT)
  have hYn_step (n : ℕ) (t : ℝ≥0) : Yn (n + 1) t =ᵐ[P] fun ω ↦
      X₀ ω + sveDriftIntegral K₁ b (Yn n) t ω +
        volterraStochIntegral hW K₂ (fun u ω' ↦ σ (Yn n u ω')) t ω :=
    (step (iter n).1 (iter n).2.1 (iter n).2.2).2.2.2 t
  let Y (t : ℝ≥0) (ω : Ω) : EuclideanSpace ℝ (Fin m) := limUnder atTop (fun n ↦ Yn n t ω)
  have hYp : IsStronglyProgressive ℱ Y := fun T ↦ by
    let _ : MeasurableSpace Ω := ℱ T
    exact StronglyMeasurable.limUnder (l := atTop) fun n ↦ hYn_p n T
  have hconv (T : ℝ) (hT : 0 < T) :
      ∃ A ≥ 0, (∀ n : ℕ, ∀ t : ℝ≥0, (t : ℝ) ≤ T →
        eLpNorm (Yn (n + 1) t - Yn n t) (ENNReal.ofReal p) P ≤ ENNReal.ofReal (A * (3 / 4) ^ n)) ∧
      ∀ t : ℝ≥0, (t : ℝ) ≤ T →
        (∀ᵐ ω ∂P, Tendsto (fun n ↦ Yn n t ω) atTop (𝓝 (Y t ω))) ∧
        ∀ n, eLpNorm (Y t - Yn n t) (ENNReal.ofReal p) P ≤
          ENNReal.ofReal (A * (3 / 4) ^ n / (1 - 3 / 4)) := by
    rcases hdiag.2.2 T hT with ⟨hη, hα, hslice⟩
    let g (n : ℕ) (u : ℝ) : ℝ :=
      (eLpNorm (Yn (n + 1) u.toNNReal - Yn n u.toNNReal) (ENNReal.ofReal p) P).toReal
    have B0_fin : eC0LpNorm P (Yn 1 - Yn 0) p T < ⊤ := by
      have hneg : eC0LpNorm P (-Yn 0) p T < ⊤ := by
        convert hYn_c0 0 T hT using 1
        exact iSup_congr fun t ↦ iSup_congr fun _ ↦ eLpNorm_neg (Yn 0 t) _ P
      rw [sub_eq_add_neg]
      exact (c0LpNorm_add_le hp1 (hYn_c0 1 T hT) hneg).1.trans_lt
        (ENNReal.add_lt_top.2 ⟨hYn_c0 1 T hT, hneg⟩)
    obtain ⟨A, hA0, hA⟩ := volterra_slab_seq_geom hT hη hα hLip.pos.le
      (mul_nonneg hLip.pos.le (Real.sqrt_nonneg _)) hdiag.1.1 hdiag.2.1.1 hslice
      (g := g) (B₀ := c0LpNorm P (Yn 1 - Yn 0) p T) (c0LpNorm_nonneg _ _ _ _)
      (fun _ _ ↦ ENNReal.toReal_nonneg)
      (fun u hu ↦ toReal_eLpNorm_le_c0LpNorm B0_fin (Real.toNNReal_le_toNNReal hu.2))
      (fun n u hu ↦ by
        have hu_c : (u.toNNReal : ℝ) = u := Real.coe_toNNReal u hu.1
        have hdiff_ae : (Yn (n + 2) - Yn (n + 1)) u.toNNReal =ᵐ[P] fun ω ↦
            (sveDriftIntegral K₁ b (Yn (n + 1)) u.toNNReal ω -
              sveDriftIntegral K₁ b (Yn n) u.toNNReal ω) +
            (volterraStochIntegral hW K₂ (fun r ω' ↦ σ (Yn (n + 1) r ω')) u.toNNReal ω -
              volterraStochIntegral hW K₂ (fun r ω' ↦ σ (Yn n r ω')) u.toNNReal ω) := by
          filter_upwards [hYn_step (n + 1) u.toNNReal, hYn_step n u.toNNReal] with ω h1 h2
          dsimp only [Pi.sub_apply]; rw [h1, h2]; abel_nf
        have hbd := (sve_diff_norm_bound hW hWc hLip hdiag hp hT (hYn_p (n + 1)) (hYn_p n)
          (hYn_ess (n + 1) T hT) (hYn_ess n T hT) (hu_c.trans_le hu.2) hdiff_ae).2
        simpa only [g, Pi.sub_apply, hu_c] using hbd)
    have hstep_e (n : ℕ) (t : ℝ≥0) (ht : (t : ℝ) ≤ T) :
        eLpNorm (Yn (n + 1) t - Yn n t) (ENNReal.ofReal p) P ≤
          ENNReal.ofReal (A * (3 / 4) ^ n) := by
      have hmem : MemLp (Yn (n + 1) t - Yn n t) (ENNReal.ofReal p) P := by
        have ht' : t ≤ T.toNNReal := (Real.le_toNNReal_iff_coe_le hT.le).2 ht
        exact MemLp.sub ((eLpNorm_le_eC0LpNorm ht').trans_lt (hYn_c0 (n + 1) T hT))
          ((eLpNorm_le_eC0LpNorm ht').trans_lt (hYn_c0 n T hT))
      rw [← ENNReal.ofReal_toReal hmem.eLpNorm_ne_top]
      have hg_t := hA n (t : ℝ) ⟨t.coe_nonneg, ht⟩
      dsimp only [g] at hg_t; rw [Real.toNNReal_coe] at hg_t
      exact ENNReal.ofReal_le_ofReal hg_t
    refine ⟨A, hA0, hstep_e, fun t ht ↦ ae_tendsto_and_eLpNorm_limUnder_of_geom
      (fun k ↦ aestronglyMeasurable_eval_of_isStronglyProgressive (hYn_p k) t) hp1 hA0
      (by positivity) (by norm_num) fun k ↦ hstep_e k t ht⟩
  have hYc0 (T : ℝ) (hT : 0 < T) : eC0LpNorm P Y p T < ⊤ := by
    obtain ⟨A, hA0, _, hlim⟩ := hconv T hT
    have hM : 0 ≤ c0LpNorm P (Yn 0) p T + A * 1 / (1 - 3 / 4) :=
      add_nonneg (c0LpNorm_nonneg _ _ _ _) (by positivity)
    refine (eC0LpNorm_le_and_c0LpNorm_le hM fun t ht ↦ ?_).1.trans_lt ENNReal.ofReal_lt_top
    have htT : (t : ℝ) ≤ T := (NNReal.coe_le_coe.2 ht).trans_eq (Real.coe_toNNReal T hT.le)
    have h0_mem : MemLp (Yn 0 t) (ENNReal.ofReal p) P :=
      (eLpNorm_le_eC0LpNorm ht).trans_lt (hYn_c0 0 T hT)
    have hd_le := (hlim t htT).2 0
    rw [pow_zero] at hd_le
    have hd_mem : MemLp (Y t - Yn 0 t) (ENNReal.ofReal p) P := hd_le.trans_lt ENNReal.ofReal_lt_top
    have hYt_eq : Y t = Yn 0 t + (Y t - Yn 0 t) := by ext ω; simp
    have hYt_mem : MemLp (Y t) (ENNReal.ofReal p) P := hYt_eq ▸ h0_mem.add hd_mem
    refine ⟨hYt_mem, ?_⟩
    have htri : (eLpNorm (Y t) (ENNReal.ofReal p) P).toReal ≤
        (eLpNorm (Yn 0 t) (ENNReal.ofReal p) P).toReal +
        (eLpNorm (Y t - Yn 0 t) (ENNReal.ofReal p) P).toReal := by
      conv_lhs => rw [hYt_eq]
      rw [← ENNReal.toReal_add h0_mem.eLpNorm_ne_top hd_mem.eLpNorm_ne_top]
      exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨h0_mem.eLpNorm_ne_top,
        hd_mem.eLpNorm_ne_top⟩) (eLpNorm_add_le (ENNReal.one_le_ofReal.2 hp1))
    exact htri.trans (add_le_add (toReal_eLpNorm_le_c0LpNorm (hYn_c0 0 T hT) ht)
      ((ENNReal.toReal_mono ENNReal.ofReal_ne_top hd_le).trans_eq
        (ENNReal.toReal_ofReal (by positivity))))
  have hYess (T : ℝ) (hT : 0 < T) : essSup (fun u : ℝ≥0 ↦ eLpNorm (Y u) (ENNReal.ofReal p) P)
      (nnvolume.restrict (Set.Icc 0 T.toNNReal)) < ⊤ :=
    (essSup_le_of_ae_le _ ((ae_restrict_mem measurableSet_Icc).mono fun u hu ↦
      eLpNorm_le_eC0LpNorm hu.2)).trans_lt (hYc0 T hT)
  refine ⟨Y, hYp, fun T hT ↦ ⟨hYc0 T hT, hYess T hT⟩, fun t ↦ ?_⟩
  let T : ℝ := (t : ℝ) + 1; have hT : 0 < T := by positivity
  have htT : (t : ℝ) ≤ T := by dsimp [T]; linarith
  rcases hdiag.2.2 T hT with ⟨hη, hα, hslice⟩
  rcases hslice 0 t le_rfl t.coe_nonneg htT with ⟨⟨hK₁m, hK₁b⟩, ⟨hK₂m, hK₂b⟩⟩
  rcases norm_lp_bochnerVolterra_le (P := P) (ℱ := ℱ) (K := K₁) (V := fun u ω ↦ b (Y u ω))
    le_rfl t.coe_nonneg htT hp1 hdiag.1.1.of_uncurry_left hK₁m
    (fun S ↦ hLip.continuous_drift.comp_stronglyMeasurable (hYp S))
    ((hLip.essSup_drift_le_sveCoeffBoundDrift hp1 (hYess T hT)).trans_lt ENNReal.ofReal_lt_top)
    with ⟨hb_int, _, _⟩
  have hσY_ess : essSup (fun u : ℝ≥0 ↦ eLpNorm (fun ω ↦ σ (Y u ω)) (ENNReal.ofReal p) P)
      (nnvolume.restrict (Set.Icc 0 T.toNNReal)) < ⊤ :=
    (hLip.essSup_diffusion_le_sveCoeffBoundDiffusion hp1 (hYess T hT)).trans_lt
      ENNReal.ofReal_lt_top
  rcases norm_lp_volterraStochIntegralOn_slice_le hW hWc le_rfl t.coe_nonneg htT hp
    hdiag.2.1.1.of_uncurry_left hK₂m
    (fun S ↦ hLip.continuous_diffusion.comp_stronglyMeasurable (hYp S)) hσY_ess
    with ⟨hσ_int, _, _⟩
  refine ⟨hb_int, hσ_int, ?_⟩
  obtain ⟨A, hA0, _, hlim⟩ := hconv T hT
  let R (ω : Ω) := X₀ ω + sveDriftIntegral K₁ b Y t ω +
    volterraStochIntegral hW K₂ (fun u ω' ↦ σ (Y u ω')) t ω
  have h_err (n : ℕ) : eLpNorm (Y t - R) (ENNReal.ofReal p) P ≤
      ENNReal.ofReal (A * (3 / 4) ^ (n + 1) / (1 - 3 / 4)) +
      ENNReal.ofReal ((L * (η T * T ^ α T) + L * Real.sqrt (sveBdgConst p) * (η T * T ^ α T)) *
        (A * (3 / 4) ^ n / (1 - 3 / 4))) := by
    let Un (s : ℝ≥0) (ω : Ω) := (sveDriftIntegral K₁ b (Yn n) s ω - sveDriftIntegral K₁ b Y s ω) +
      (volterraStochIntegral hW K₂ (fun u ω' ↦ σ (Yn n u ω')) s ω -
        volterraStochIntegral hW K₂ (fun u ω' ↦ σ (Y u ω')) s ω)
    rcases sve_diff_norm_bound hW hWc hLip hdiag hp hT (hYn_p n) hYp (hYn_ess n T hT) (hYess T hT)
      htT (U := Un) (t := t) EventuallyEq.rfl with ⟨hUn_mem, hUn_bd⟩
    have hsplit : Y t - R =ᵐ[P] (Y t - Yn (n + 1) t) + Un t := by
      filter_upwards [hYn_step n t] with ω hst
      dsimp only [Pi.sub_apply, Pi.add_apply, R, Un]; rw [hst]; abel_nf
    rw [eLpNorm_congr_ae hsplit]
    refine (eLpNorm_add_le (ENNReal.one_le_ofReal.2 hp1)).trans
      (add_le_add ((hlim t htT).2 (n + 1)) ?_)
    rw [← ENNReal.ofReal_toReal hUn_mem.eLpNorm_ne_top]
    refine ENNReal.ofReal_le_ofReal (hUn_bd.trans ?_)
    let Mn := A * (3 / 4) ^ n / (1 - 3 / 4)
    have hMn : 0 ≤ Mn := by dsimp [Mn]; positivity
    have hpt_u (u : ℝ) (hu : u ∈ Set.Ioo 0 (t : ℝ)) :
        (eLpNorm (Yn n u.toNNReal - Y u.toNNReal) (ENNReal.ofReal p) P).toReal ≤ Mn := by
      rw [← eLpNorm_neg, neg_sub]
      have hd := (hlim u.toNNReal ((Real.coe_toNNReal u hu.1.le).trans_le (hu.2.le.trans htT))).2 n
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hd).trans_eq (ENNReal.toReal_ofReal hMn)
    have hI1 : ∫ u in Set.Ioo 0 (t : ℝ), |K₁ (t : ℝ) u| *
        (eLpNorm (Yn n u.toNNReal - Y u.toNNReal) (ENNReal.ofReal p) P).toReal ≤
        Mn * (η T * T ^ α T) := by
      have h1 : ∫ u in Set.Ioo 0 (t : ℝ), |K₁ (t : ℝ) u| *
          (eLpNorm (Yn n u.toNNReal - Y u.toNNReal) (ENNReal.ofReal p) P).toReal ≤
          ∫ u in Set.Ioo 0 (t : ℝ), |K₁ (t : ℝ) u| * Mn := by
        refine setIntegral_mono_on ?_ ((memLp_one_iff_integrable.1 hK₁m).norm.mul_const Mn)
          measurableSet_Ioo fun u hu ↦ mul_le_mul_of_nonneg_left (hpt_u u hu) (abs_nonneg _)
        exact ((memLp_one_iff_integrable.1 hK₁m).norm.mul_const Mn).mono'
          ((memLp_one_iff_integrable.1 hK₁m).norm.aestronglyMeasurable.mul
            (((measurable_eLpNorm_of_isStronglyProgressive ((hYn_p n).sub hYp) _).comp
              measurable_real_toNNReal).ennreal_toReal.aestronglyMeasurable.restrict))
          ((ae_restrict_mem measurableSet_Ioo).mono fun u hu ↦ by
            rw [Real.norm_of_nonneg (by positivity)]
            exact mul_le_mul_of_nonneg_left (hpt_u u hu) (abs_nonneg _))
      rw [integral_mul_const, mul_comm _ Mn] at h1
      have hK1_eq : ∫ u in Set.Ioo 0 (t : ℝ), |K₁ (t : ℝ) u| =
          (eLpNorm (K₁ (t : ℝ)) 1 (volume.restrict (Set.Ioo 0 (t : ℝ)))).toReal := by
        rw [eLpNorm_one_eq_lintegral_eNorm hK₁m.aestronglyMeasurable,
          integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ ↦ abs_nonneg _)
            (memLp_one_iff_integrable.1 hK₁m).norm.aestronglyMeasurable]
        congr 2; ext u; rw [← Real.eNorm_eq_ofReal_abs]
      rw [hK1_eq] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left (hK₁b.trans (mul_le_mul_of_nonneg_left
        (by rw [sub_zero]; exact Real.rpow_le_rpow t.coe_nonneg htT hα.1.le) hη.le)) hMn)
    have hI2 : Real.sqrt (∫ u in Set.Ioo 0 (t : ℝ), |K₂ (t : ℝ) u| ^ 2 *
        (eLpNorm (Yn n u.toNNReal - Y u.toNNReal) (ENNReal.ofReal p) P).toReal ^ 2) ≤
        Mn * (η T * T ^ α T) := by
      have hK2s : IntegrableOn (fun u ↦ |K₂ (t : ℝ) u| ^ 2) (Set.Ioo 0 (t : ℝ)) volume := by
        simp_rw [sq_abs]; exact hK₂m.integrable_sq
      have h1 : ∫ u in Set.Ioo 0 (t : ℝ), |K₂ (t : ℝ) u| ^ 2 *
          (eLpNorm (Yn n u.toNNReal - Y u.toNNReal) (ENNReal.ofReal p) P).toReal ^ 2 ≤
          ∫ u in Set.Ioo 0 (t : ℝ), |K₂ (t : ℝ) u| ^ 2 * Mn ^ 2 := by
        refine setIntegral_mono_on ?_ (hK2s.mul_const (Mn ^ 2)) measurableSet_Ioo fun u hu ↦
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ENNReal.toReal_nonneg (hpt_u u hu) 2)
            (sq_nonneg _)
        exact (hK2s.mul_const (Mn ^ 2)).mono' (hK2s.aestronglyMeasurable.mul
          ((((measurable_eLpNorm_of_isStronglyProgressive ((hYn_p n).sub hYp) _).comp
            measurable_real_toNNReal).ennreal_toReal.pow_const 2).aestronglyMeasurable.restrict))
          ((ae_restrict_mem measurableSet_Ioo).mono fun u hu ↦ by
            rw [Real.norm_of_nonneg (by positivity)]
            exact mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ ENNReal.toReal_nonneg (hpt_u u hu) 2) (sq_nonneg _))
      rw [integral_mul_const, mul_comm _ (Mn ^ 2)] at h1
      have hK2_eq : ∫ u in Set.Ioo 0 (t : ℝ), |K₂ (t : ℝ) u| ^ 2 =
          (eLpNorm (K₂ (t : ℝ)) 2 (volume.restrict (Set.Ioo 0 (t : ℝ)))).toReal ^ 2 := by
        have hle := eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
          hK₂m.aestronglyMeasurable
        rw [ENNReal.toReal_ofNat] at hle
        rw [hle, ← ENNReal.toReal_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
          show (1 : ℝ) / 2 * ((2 : ℕ) : ℝ) = 1 by norm_num, ENNReal.rpow_one,
          ← ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ sq_nonneg _),
          ofReal_integral_eq_lintegral_ofReal hK2s (.of_forall fun _ ↦ sq_nonneg _)]
        congr 2; ext u
        rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) zero_le_two,
          Real.rpow_two]
      rw [hK2_eq] at h1
      refine (Real.sqrt_le_sqrt h1).trans ?_
      rw [Real.sqrt_mul (sq_nonneg Mn), Real.sqrt_sq hMn, Real.sqrt_sq ENNReal.toReal_nonneg]
      exact mul_le_mul_of_nonneg_left (hK₂b.trans (mul_le_mul_of_nonneg_left
        (by rw [sub_zero]; exact Real.rpow_le_rpow t.coe_nonneg htT hα.1.le) hη.le)) hMn
    calc L * (∫ u in Set.Ioo 0 (t : ℝ), |K₁ (t : ℝ) u| *
            (eLpNorm (Yn n u.toNNReal - Y u.toNNReal) (ENNReal.ofReal p) P).toReal) +
          L * Real.sqrt (sveBdgConst p) * Real.sqrt (∫ u in Set.Ioo 0 (t : ℝ), |K₂ (t : ℝ) u| ^ 2 *
            (eLpNorm (Yn n u.toNNReal - Y u.toNNReal) (ENNReal.ofReal p) P).toReal ^ 2)
        ≤ L * (Mn * (η T * T ^ α T)) +
            L * Real.sqrt (sveBdgConst p) * (Mn * (η T * T ^ α T)) :=
          add_le_add (mul_le_mul_of_nonneg_left hI1 hLip.pos.le)
            (mul_le_mul_of_nonneg_left hI2 (mul_nonneg hLip.pos.le (Real.sqrt_nonneg _)))
      _ = (L * (η T * T ^ α T) + L * Real.sqrt (sveBdgConst p) * (η T * T ^ α T)) * Mn := by ring
  have ht0 : Tendsto (fun n : ℕ ↦ (3 / 4 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
  have ht1 : Tendsto (fun n : ℕ ↦ A * (3 / 4 : ℝ) ^ (n + 1) / (1 - 3 / 4)) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := A)).mul (ht0.comp (tendsto_add_atTop_nat 1))).div_const
      (1 - 3 / 4 : ℝ)
  let C_R := L * (η T * T ^ α T) + L * Real.sqrt (sveBdgConst p) * (η T * T ^ α T)
  have ht2 : Tendsto (fun n : ℕ ↦ C_R * (A * (3 / 4) ^ n / (1 - 3 / 4))) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := C_R)).mul
      (((tendsto_const_nhds (x := A)).mul ht0).div_const (1 - 3 / 4 : ℝ))
  have ht_sum : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (A * (3 / 4) ^ (n + 1) / (1 - 3 / 4)) +
      ENNReal.ofReal (C_R * (A * (3 / 4) ^ n / (1 - 3 / 4)))) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (ENNReal.continuous_ofReal.continuousAt.tendsto.comp ht1).add
      (ENNReal.continuous_ofReal.continuousAt.tendsto.comp ht2)
  have heLp0 : eLpNorm (Y t - R) (ENNReal.ofReal p) P = 0 :=
    nonpos_iff_eq_zero.1 (ge_of_tendsto ht_sum (Eventually.of_forall h_err))
  exact ((eLpNorm_eq_zero_iff (ENNReal.ofReal_pos.2 (by linarith)).ne').1 heLp0).mono fun ω hω ↦
    sub_eq_zero.1 hω

/-- **Proposition 3.1** (`\label{prop:existence_uniqueness_SVE}`): existence, local `essSup`
`L^p(Ω)` stability, and uniqueness within the local `essSup` class for measurable `ℱ`-adapted
stochastic Volterra processes under `HasLipschitzSVECoeffs` and `HasNonConvKernelDiagBounds`. -/
theorem exists_unique_isMeasurableSVE {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {m d : ℕ} {W : Fin d → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P) (hWc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    {p : ℝ} (hp : 2 ≤ p) {X₀ : Ω → EuclideanSpace ℝ (Fin m)}
    (hX₀_lp : MemLp X₀ (ENNReal.ofReal p) P) (hX₀_m : Measurable[ℱ 0] X₀)
    {b : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {σ : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin d) ℝ} {L : ℝ}
    (hLip : HasLipschitzSVECoeffs b σ L) {K₁ K₂ : ℝ → ℝ → ℝ} {η α : ℝ → ℝ}
    (hdiag : HasNonConvKernelDiagBounds K₁ K₂ η α) :
    ∃ Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m), IsMeasurableSVE hW X₀ b σ K₁ K₂ Y ∧
      (∀ T : ℝ, 0 < T → eC0LpNorm P Y p T < ⊤ ∧
        essSup (fun t : ℝ≥0 ↦ eLpNorm (Y t) (ENNReal.ofReal p) P)
          (nnvolume.restrict (Set.Icc 0 T.toNNReal)) < ⊤) ∧
      ∀ Y' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m), IsMeasurableSVE hW X₀ b σ K₁ K₂ Y' →
        (∀ T : ℝ, 0 < T → essSup (fun t : ℝ≥0 ↦ eLpNorm (Y' t) (ENNReal.ofReal p) P)
          (nnvolume.restrict (Set.Icc 0 T.toNNReal)) < ⊤) →
        ∀ᵐ t : ℝ≥0 ∂nnvolume, Y' t =ᵐ[P] Y t := by
  have := hW.isProbabilityMeasure; have hp1 : 1 ≤ p := by linarith
  obtain ⟨Y, hYp, hYbds, hY_sve⟩ := exists_prog_sve_all_t hW hWc hp hX₀_lp hX₀_m hLip hdiag
  refine ⟨Y, isMeasurableSVE_iff.mpr ⟨hdiag.1, hdiag.2.1, hLip.measurable_drift,
    hLip.measurable_diffusion, hX₀_m,
    hYp.isProgressive.measurable, hYp, .of_forall hY_sve⟩,
    hYbds, fun Y' hY' hY'ess ↦ ?_⟩
  rcases isMeasurableSVE_iff.mp hY' with ⟨_, _, _, _, _, _, hY'p, hY'_ae⟩
  have hN_all (N : ℕ) : ∀ᵐ t : ℝ≥0 ∂nnvolume.restrict (Set.Icc 0 (((N : ℝ) + 1).toNNReal)),
      Y' t =ᵐ[P] Y t := by
    let T : ℝ := (N : ℝ) + 1; have hT : 0 < T := by positivity
    rcases hdiag.2.2 T hT with ⟨hη, hα, hslice⟩
    let F_d (u : ℝ≥0) : ℝ≥0∞ := eLpNorm ((Y' - Y) u) (ENNReal.ofReal p) P
    have hF_dm : Measurable F_d := measurable_eLpNorm_of_isStronglyProgressive (hY'p.sub hYp) _
    let g (u : ℝ) : ℝ := (eLpNorm (Y' u.toNNReal - Y u.toNNReal) (ENNReal.ofReal p) P).toReal
    have hDY_ess : essSup F_d (nnvolume.restrict (Set.Icc 0 T.toNNReal)) < ⊤ := by
      refine (essSup_le_of_ae_le _ ?_).trans_lt (ENNReal.add_lt_top.2 ⟨hY'ess T hT, (hYbds T hT).2⟩)
      filter_upwards [ENNReal.ae_le_essSup (fun u : ℝ≥0 ↦ eLpNorm (Y' u) (ENNReal.ofReal p) P),
        ENNReal.ae_le_essSup (fun u : ℝ≥0 ↦ eLpNorm (Y u) (ENNReal.ofReal p) P)] with u hu1 hu2
      exact (eLpNorm_sub_le (ENNReal.one_le_ofReal.2 hp1)).trans (add_le_add hu1 hu2)
    have hg_ess : essSup (fun u ↦ ENNReal.ofReal (g u)) (volume.restrict (Set.Icc 0 T)) < ⊤ := by
      have hDY_r : eLpNormEssSup (fun u : ℝ ↦ F_d u.toNNReal) (volume.restrict (Set.Icc 0 T)) < ⊤ :=
        (essSup_nnvolume_Icc_eq_eLpNormEssSup hT.le hF_dm).trans_lt hDY_ess
      refine (essSup_le_of_ae_le _ (((ae_le_eLpNormEssSup (f := fun r : ℝ ↦ F_d r.toNNReal)
        (μ := volume.restrict (Set.Icc 0 T)))).mono fun u hu ↦ ?_)).trans_lt hDY_r
      rw [eNorm_eq_self] at hu
      exact ENNReal.ofReal_toReal_le.trans hu
    have hmp : MeasurePreserving ((↑) : ℝ≥0 → ℝ) (nnvolume.restrict (Set.Icc 0 T.toNNReal))
        (volume.restrict (Set.Icc 0 T)) := ⟨NNReal.continuous_coe.measurable, by
      have hpre : ((↑) : ℝ≥0 → ℝ) ⁻¹' Set.Icc 0 T = Set.Icc 0 T.toNNReal := by
        ext u; simp [Real.le_toNNReal_iff_coe_le hT.le]
      rw [← hpre, ← Measure.restrict_map NNReal.continuous_coe.measurable measurableSet_Icc,
        map_coe_nnvolume, Measure.restrict_restrict measurableSet_Icc,
        Set.inter_eq_left.2 fun u (hu : u ∈ Set.Icc 0 T) ↦ hu.1]⟩
    have hg_ineq : ∀ᵐ t ∂volume.restrict (Set.Icc 0 T), g t ≤
        L * (∫ u in Set.Ioo 0 t, |K₁ t u| * g u) +
        (L * Real.sqrt (sveBdgConst p)) *
          Real.sqrt (∫ u in Set.Ioo 0 t, |K₂ t u| ^ 2 * g u ^ 2) := by
      have hae_nn : ∀ᵐ s : ℝ≥0 ∂nnvolume.restrict (Set.Icc 0 T.toNNReal),
          Y' s =ᵐ[P] fun ω ↦ X₀ ω + sveDriftIntegral K₁ b Y' s ω +
            volterraStochIntegral hW K₂ (fun u ω' ↦ σ (Y' u ω')) s ω :=
        (ae_restrict_of_ae hY'_ae).mono fun s hs ↦ hs.2.2
      rw [← hmp.map_eq]
      have hmeas_set : MeasurableSet {t : ℝ | g t ≤ L * (∫ u in Set.Ioo 0 t, |K₁ t u| * g u) +
          (L * Real.sqrt (sveBdgConst p)) *
            Real.sqrt (∫ u in Set.Ioo 0 t, |K₂ t u| ^ 2 * g u ^ 2)} := by
        have hgm : Measurable g := ((measurable_eLpNorm_of_isStronglyProgressive
          (hY'p.sub hYp) _).comp measurable_real_toNNReal).ennreal_toReal
        have hi1 : Measurable fun t : ℝ ↦ ∫ u in Set.Ioo 0 t, |K₁ t u| * g u := by
          have hF1 : StronglyMeasurable (Function.uncurry fun t u : ℝ ↦
              (Set.Ioo 0 t).indicator (fun r ↦ |K₁ t r| * g r) u) :=
            ((hdiag.1.1.norm.mul (hgm.comp measurable_snd)).indicator
              ((measurableSet_lt measurable_const measurable_snd).inter
                (measurableSet_lt measurable_snd measurable_fst))).stronglyMeasurable
          have hm1 : Measurable fun t : ℝ ↦
              ∫ u, (Set.Ioo 0 t).indicator (fun r ↦ |K₁ t r| * g r) u :=
            (hF1.integral_prod_right' (ν := volume)).measurable
          have heq1 : (fun t : ℝ ↦ ∫ u in Set.Ioo 0 t, |K₁ t u| * g u) =
              fun t : ℝ ↦ ∫ u, (Set.Ioo 0 t).indicator (fun r ↦ |K₁ t r| * g r) u :=
            funext fun t ↦ (integral_indicator measurableSet_Ioo).symm
          exact heq1 ▸ hm1
        have hi2 : Measurable fun t : ℝ ↦ ∫ u in Set.Ioo 0 t, |K₂ t u| ^ 2 * g u ^ 2 := by
          have hF2 : StronglyMeasurable (Function.uncurry fun t u : ℝ ↦
              (Set.Ioo 0 t).indicator (fun r ↦ |K₂ t r| ^ 2 * g r ^ 2) u) :=
            (((hdiag.2.1.1.norm.pow_const 2).mul ((hgm.pow_const 2).comp measurable_snd)).indicator
              ((measurableSet_lt measurable_const measurable_snd).inter
                (measurableSet_lt measurable_snd measurable_fst))).stronglyMeasurable
          have hm2 : Measurable fun t : ℝ ↦
              ∫ u, (Set.Ioo 0 t).indicator (fun r ↦ |K₂ t r| ^ 2 * g r ^ 2) u :=
            (hF2.integral_prod_right' (ν := volume)).measurable
          have heq2 : (fun t : ℝ ↦ ∫ u in Set.Ioo 0 t, |K₂ t u| ^ 2 * g u ^ 2) =
              fun t : ℝ ↦ ∫ u, (Set.Ioo 0 t).indicator (fun r ↦ |K₂ t r| ^ 2 * g r ^ 2) u :=
            funext fun t ↦ (integral_indicator measurableSet_Ioo).symm
          exact heq2 ▸ hm2
        exact measurableSet_le hgm ((measurable_const.mul hi1).add
          (measurable_const.mul (Real.continuous_sqrt.measurable.comp hi2)))
      rw [ae_map_iff NNReal.continuous_coe.measurable.aemeasurable hmeas_set]
      filter_upwards [hae_nn, ae_restrict_mem measurableSet_Icc] with s hs hs_mem
      have hsT : (s : ℝ) ≤ T := (NNReal.coe_le_coe.2 hs_mem.2).trans_eq (Real.coe_toNNReal T hT.le)
      have hdiff : (Y' - Y) s =ᵐ[P] fun ω ↦
          (sveDriftIntegral K₁ b Y' s ω - sveDriftIntegral K₁ b Y s ω) +
          (volterraStochIntegral hW K₂ (fun u ω' ↦ σ (Y' u ω')) s ω -
            volterraStochIntegral hW K₂ (fun u ω' ↦ σ (Y u ω')) s ω) := by
        filter_upwards [hs, (hY_sve s).2.2] with ω h1 h2
        dsimp only [Pi.sub_apply]; rw [h1, h2]; abel_nf
      have hbd := (sve_diff_norm_bound hW hWc hLip hdiag hp hT hY'p hYp
        (hY'ess T hT) (hYbds T hT).2 hsT hdiff).2
      dsimp only [Set.mem_preimage, Set.mem_ofPred_eq, g]
      simpa only [Real.toNNReal_coe, Pi.sub_apply] using hbd
    have hg0 := volterra_slab_ae_zero hT hη hα hLip.pos.le
      (mul_nonneg hLip.pos.le (Real.sqrt_nonneg _)) hdiag.1.1 hdiag.2.1.1 hslice
      (fun _ ↦ ENNReal.toReal_nonneg) hg_ess hg_ineq
    have hgm_zero : MeasurableSet {t : ℝ | g t = 0} :=
      measurableSet_eq_fun (((measurable_eLpNorm_of_isStronglyProgressive
        (hY'p.sub hYp) _).comp measurable_real_toNNReal).ennreal_toReal)
        measurable_const
    rw [← hmp.map_eq, ae_map_iff NNReal.continuous_coe.measurable.aemeasurable hgm_zero] at hg0
    filter_upwards [hg0, ENNReal.ae_le_essSup F_d] with s hs hle
    dsimp only [Set.mem_preimage, Set.mem_ofPred_eq, g] at hs
    rw [Real.toNNReal_coe] at hs
    have he0 : eLpNorm (Y' s - Y s) (ENNReal.ofReal p) P = 0 :=
      (ENNReal.toReal_eq_zero_iff _).1 hs |>.resolve_right (hle.trans_lt hDY_ess).ne
    exact ((eLpNorm_eq_zero_iff (ENNReal.ofReal_pos.2 (by linarith)).ne').1 he0).mono fun ω hω ↦
      sub_eq_zero.1 hω
  have hall := ae_all_iff.2 fun N ↦ (ae_restrict_iff' measurableSet_Icc).1 (hN_all N)
  filter_upwards [hall] with t ht
  exact ht ⌊(t : ℝ)⌋₊ ⟨zero_le, (Real.le_toNNReal_iff_coe_le (by positivity)).2
    (Nat.lt_floor_add_one (t : ℝ)).le⟩

/-- **Remark 3.2** (`\label{rmk:def_bT_sigmaT}`, `\label{eq:bbar_sigmabar}`): linear-growth
`essSup` bounds on `[0, T]` for `b ∘ Y` and `σ ∘ Y` whenever `Y` has locally finite
`essSup_{t ∈ [0, T]} ‖Y_t‖_{L^p(Ω)} < ∞` under `HasLipschitzSVECoeffs`. -/
theorem IsMeasurableSVE.essSup_drift_and_diffusion_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {m d : ℕ} {W : Fin d → ℝ≥0 → Ω → ℝ}
    {hW : IsFilteredIndepPreBrownian ℱ W P} {X₀ : Ω → EuclideanSpace ℝ (Fin m)}
    {b : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {σ : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin d) ℝ} {L : ℝ}
    (hLip : HasLipschitzSVECoeffs b σ L) {K₁ K₂ : ℝ → ℝ → ℝ}
    {Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)} (_ : IsMeasurableSVE hW X₀ b σ K₁ K₂ Y)
    {p T : ℝ} (hp : 1 ≤ p)
    (hess : essSup (fun t : ℝ≥0 ↦ eLpNorm (Y t) (ENNReal.ofReal p) P)
      (nnvolume.restrict (Set.Icc 0 T.toNNReal)) < ⊤) :
    essSup (fun t : ℝ≥0 ↦ eLpNorm (fun ω ↦ b (Y t ω)) (ENNReal.ofReal p) P)
        (nnvolume.restrict (Set.Icc 0 T.toNNReal)) ≤
      ENNReal.ofReal (sveCoeffBoundDrift P b L Y p T) ∧
    essSup (fun t : ℝ≥0 ↦ eLpNorm (fun ω ↦ σ (Y t ω)) (ENNReal.ofReal p) P)
        (nnvolume.restrict (Set.Icc 0 T.toNNReal)) ≤
      ENNReal.ofReal (sveCoeffBoundDiffusion P σ L Y p T) := by
  have := hW.isProbabilityMeasure
  exact ⟨hLip.essSup_drift_le_sveCoeffBoundDrift hp hess,
    hLip.essSup_diffusion_le_sveCoeffBoundDiffusion hp hess⟩

end Papers.arxiv_2609_17472

end
