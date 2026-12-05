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

public import Papers.arxiv_2609_17472.SveStability
import Mathlib.MeasureTheory.Function.EssSup
import TauCeti.Probability.Process.Filtration.Progressive

/-!
# Existence and Hölder Regularity of Continuous Stochastic Volterra Processes

This module completes Proposition 3.3 (`\label{prop:X_ct_holder_Lp}`) of `arXiv:2609.17472v1`:
from the strongly progressive measurable SVE solution `Y` of `exists_unique_isMeasurableSVE`,
we reconstruct its progressive integral modification `Z = X₀ + ∫ K₁ b(Y) du + V`, verify
`eHolderLpNorm P Z p (α T) T < ∞` for `α T ∈ (1/p, 1]`, pass to a global continuous adapted
modification `X` via `exists_adapted_continuous_modification_of_eHolderLpNorm_lt_top`, show `X`
is an `IsContinuousSVE` solution, deduce uniqueness up to indistinguishability via
`IsContinuousSVE.indistinguishable`, and inherit `eHolderLpNorm P X p (α T) T < ∞` as well as
pathwise `ν`-Hölder continuity for every `ω : Ω` and finite `L^p(Ω; C^ν([0, T]))` norms.

## Main declarations

* `Papers.«arxiv-2609.17472».exists_unique_isContinuousSVE_holder`

## Source correspondence

Formalizes material from Noé Corneille, Kristin Kirchner, and Pietro Pezzoli Frigerio,
*Convergence in Hölder norms for Markovian approximations of stochastic Volterra equations*
(`arXiv:2609.17472v1`), Subsection 3.1:

* `\label{prop:X_ct_holder_Lp}` — `exists_unique_isContinuousSVE_holder`.
* `\label{eq:SVE_increment_decomposition}`, `\label{eq:decompose_Yts_in_4}` — increment splitting
  and four-term `L^p(Ω)` estimate on `[0, T]`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_17472

open MeasureTheory ProbabilityTheory Filter Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Matrix.Norms.Frobenius Topology

private abbrev MatL2HR (m d : ℕ) := PiLp 2 fun _ : Fin m ↦ EuclideanSpace ℝ (Fin d)

private def matToL2HR {m d : ℕ} (M : Matrix (Fin m) (Fin d) ℝ) : MatL2HR m d :=
  WithLp.toLp 2 fun i ↦ WithLp.toLp 2 fun j ↦ M i j

private lemma continuous_matToL2HR {m d : ℕ} : Continuous (@matToL2HR m d) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ (PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun j ↦ (continuous_apply j).comp (continuous_apply i)))

private lemma continuous_l2ToMatHR {m d : ℕ} :
    Continuous (fun X : MatL2HR m d ↦ Matrix.of fun i j ↦ X i j) :=
  continuous_matrix fun i j ↦
    ((continuous_apply j).comp (PiLp.continuous_ofLp 2 _)).comp
      ((continuous_apply i).comp (PiLp.continuous_ofLp 2 _))

private lemma eLpNorm_matToL2HR_comp {m d : ℕ} {α : Type*} {mα : MeasurableSpace α}
    (f : α → Matrix (Fin m) (Fin d) ℝ) (p : ℝ≥0∞) (μ : Measure α) :
    eLpNorm (fun a ↦ matToL2HR (f a)) p μ = eLpNorm f p μ := by
  have hiff : AEStronglyMeasurable (fun a ↦ matToL2HR (f a)) μ ↔ AEStronglyMeasurable f μ :=
    ⟨continuous_l2ToMatHR.comp_aestronglyMeasurable,
      continuous_matToL2HR.comp_aestronglyMeasurable⟩
  classical simp only [eLpNorm, hiff, eLpNormEssSup, eLpNorm']; rfl

/-- **Proposition 3.3** (`\label{prop:X_ct_holder_Lp}`): existence, uniqueness up to
indistinguishability, local `C^{α_T}([0, T]; L^p(Ω))` stability, and pathwise `ν`-Hölder
continuity + finite `L^p(Ω; C^ν([0, T]))` norms for continuous stochastic Volterra processes under
`HasLipschitzSVECoeffs`, `HasNonConvKernelBounds` with `α_T ∈ (1/p, 1]`, and null-complete `ℱ 0`. -/
theorem exists_unique_isContinuousSVE_holder {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {m d : ℕ} {W : Fin d → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P) (hWc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    (hnull : ∀ s : Set Ω, P s = 0 → MeasurableSet[ℱ 0] s) {p : ℝ} (hp : 2 ≤ p)
    {X₀ : Ω → EuclideanSpace ℝ (Fin m)} (hX₀_lp : MemLp X₀ (ENNReal.ofReal p) P)
    (hX₀_m : Measurable[ℱ 0] X₀) {b : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {σ : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin d) ℝ} {L : ℝ}
    (hLip : HasLipschitzSVECoeffs b σ L) {K₁ K₂ : ℝ → ℝ → ℝ} {η α : ℝ → ℝ}
    (hK : HasNonConvKernelBounds K₁ K₂ η α) (hα : ∀ T : ℝ, 0 < T → 1 / p < α T) :
    ∃ X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m), IsContinuousSVE hW X₀ b σ K₁ K₂ X ∧
      (∀ X', IsContinuousSVE hW X₀ b σ K₁ K₂ X' → X' ≡ᵐ[P] X) ∧
      ∀ T : ℝ, 0 < T → eHolderLpNorm P X p (α T) T < ⊤ ∧
        ∀ ν ∈ Set.Ioo 0 (α T - 1 / p),
          (∀ ω, MemHolder ν.toNNReal
            (fun t : Set.Icc (0 : ℝ≥0) T.toNNReal ↦ X t.1 ω)) ∧
          eLpHolderNorm P X p ν T < ⊤ := by
  have := hW.isProbabilityMeasure
  have hp1 : 1 ≤ p := by linarith
  have hp0 : 0 < p := by linarith
  obtain ⟨Y, hYm, hYbds, _⟩ := exists_unique_isMeasurableSVE hW hWc hp hX₀_lp hX₀_m hLip hK.1
  rcases isMeasurableSVE_iff.mp hYm with ⟨_, _, _, _, _, hYm_unc, hYp, hY_ae⟩
  have hσ_ess (T : ℝ) (hT : 0 < T) : essSup (fun u : ℝ≥0 ↦ eLpNorm (fun ω ↦ σ (Y u ω)) 2 P)
      (nnvolume.restrict (Set.Icc 0 T.toNNReal)) < ⊤ := by
    refine (essSup_le_of_ae_le _ ((ENNReal.ae_le_essSup (fun u : ℝ≥0 ↦
      eLpNorm (fun ω ↦ σ (Y u ω)) (ENNReal.ofReal p) P)).mono fun u hu ↦ ?_)).trans_lt
      ((hLip.essSup_diffusion_le_sveCoeffBoundDiffusion hp1 (hYbds T hT).2).trans_lt
        ENNReal.ofReal_lt_top)
    dsimp only at hu ⊢
    have h1 := (eLpNorm_le_eLpNorm_of_exponent_le (μ := P)
      (f := fun ω ↦ matToL2HR (σ (Y u ω))) (p := 2) (q := ENNReal.ofReal p)
      (by norm_num; exact hp)).trans (by simpa only [eLpNorm_matToL2HR_comp] using hu)
    simpa only [eLpNorm_matToL2HR_comp] using h1
  obtain ⟨V, hVp, hV_ae⟩ := exists_stronglyProgressive_modification_volterraStochIntegral hW hWc
    hK.1 (fun S ↦ hLip.continuous_diffusion.comp_stronglyMeasurable (hYp S)) hσ_ess
  let Z (t : ℝ≥0) (ω : Ω) : EuclideanSpace ℝ (Fin m) :=
    X₀ ω + sveDriftIntegral K₁ b Y t ω + V t ω
  have hX₀_prog : IsStronglyProgressive ℱ (fun _ ω ↦ X₀ ω) := fun T ↦ by
    let _ : MeasurableSpace Ω := ℱ T
    exact ((hX₀_m.mono (ℱ.mono zero_le) le_rfl).comp measurable_snd).stronglyMeasurable
  have hZp : IsStronglyProgressive ℱ Z :=
    (hX₀_prog.add (isStronglyProgressive_sveDriftIntegral hK.1.1.1 hLip.continuous_drift
      hYp)).add hVp
  have hZm_unc : Measurable (Function.uncurry Z) := hZp.isProgressive.measurable
  have hZY_ae : ∀ᵐ t : ℝ≥0 ∂nnvolume, Z t =ᵐ[P] Y t := by
    filter_upwards [hY_ae] with t ht
    filter_upwards [hV_ae t, ht.2.2] with ω hv hy
    dsimp only [Z]; rw [hv, ← hy]
  have hZY_time (T : ℝ≥0) : Function.uncurry Z =ᵐ[(timeMeasure T).prod P] Function.uncurry Y := by
    have htm : Measure.AbsolutelyContinuous (timeMeasure T) nnvolume := by
      rw [timeMeasure_def, ← nnvolume_def]; exact Measure.restrict_le_self.absolutelyContinuous
    have hset : MeasurableSet {q : ℝ≥0 × Ω | Function.uncurry Z q = Function.uncurry Y q} :=
      measurableSet_eq_fun hZm_unc hYm_unc
    exact (Measure.ae_prod_iff_ae_ae (p := fun q : ℝ≥0 × Ω ↦
      Function.uncurry Z q = Function.uncurry Y q) hset).2 (htm.ae_le hZY_ae)
  have hZ_eq (t : ℝ≥0) : Z t =ᵐ[P] fun ω ↦
      X₀ ω + sveDriftIntegral K₁ b Z t ω +
        volterraStochIntegral hW K₂ (fun u ω' ↦ σ (Z u ω')) t ω := by
    let T : ℝ := (t : ℝ) + 1; have hT : 0 < T := by positivity
    have htT : (t : ℝ) ≤ T := by dsimp [T]; linarith
    rcases hK.1.2.2 T hT with ⟨_, _, hslice⟩
    rcases hslice 0 t le_rfl t.coe_nonneg htT with ⟨⟨hK1m, _⟩, ⟨hK2m, _⟩⟩
    have hσY_ess : essSup (fun u : ℝ≥0 ↦ eLpNorm (fun ω ↦ σ (Y u ω)) (ENNReal.ofReal p) P)
        (nnvolume.restrict (Set.Icc 0 T.toNNReal)) < ⊤ :=
      (hLip.essSup_diffusion_le_sveCoeffBoundDiffusion hp1 (hYbds T hT).2).trans_lt
        ENNReal.ofReal_lt_top
    have hσY_int := (norm_lp_volterraStochIntegralOn_slice_le hW hWc le_rfl t.coe_nonneg htT hp
      hK.1.2.1.1.of_uncurry_left hK2m
      (fun S ↦ hLip.continuous_diffusion.comp_stronglyMeasurable (hYp S)) hσY_ess).1
    have hZ_ess : essSup (fun u : ℝ≥0 ↦ eLpNorm (Z u) (ENNReal.ofReal p) P)
        (nnvolume.restrict (Set.Icc 0 T.toNNReal)) < ⊤ := by
      have hae_norm : (fun u : ℝ≥0 ↦ eLpNorm (Z u) (ENNReal.ofReal p) P) =ᵐ[nnvolume]
          fun u : ℝ≥0 ↦ eLpNorm (Y u) (ENNReal.ofReal p) P :=
        hZY_ae.mono fun u hu ↦ eLpNorm_congr_ae hu
      rw [essSup_congr_ae (ae_restrict_of_ae hae_norm)]
      exact (hYbds T hT).2
    have hσZ_ess : essSup (fun u : ℝ≥0 ↦ eLpNorm (fun ω ↦ σ (Z u ω)) (ENNReal.ofReal p) P)
        (nnvolume.restrict (Set.Icc 0 T.toNNReal)) < ⊤ :=
      (hLip.essSup_diffusion_le_sveCoeffBoundDiffusion hp1 hZ_ess).trans_lt ENNReal.ofReal_lt_top
    have hσZ_int := (norm_lp_volterraStochIntegralOn_slice_le hW hWc le_rfl t.coe_nonneg htT hp
      hK.1.2.1.1.of_uncurry_left hK2m
      (fun S ↦ hLip.continuous_diffusion.comp_stronglyMeasurable (hZp S)) hσZ_ess).1
    have hstoch_eq : volterraStochIntegral hW K₂ (fun u ω' ↦ σ (Z u ω')) t =ᵐ[P]
        volterraStochIntegral hW K₂ (fun u ω' ↦ σ (Y u ω')) t :=
      volterraStochIntegral_congr_ae hW hWc hσZ_int hσY_int
        ((hZY_time t).mono fun q hq ↦ by dsimp only [Function.uncurry] at hq ⊢; rw [hq])
    have hmp : MeasurePreserving (Real.toNNReal) (volume.restrict (Set.Ioo 0 (t : ℝ)))
        (nnvolume.restrict (Set.Ioo 0 t)) := by
      have h1 : MeasurePreserving ((↑) : ℝ≥0 → ℝ) (nnvolume.restrict (Set.Ioo 0 t))
          (volume.restrict (Set.Ioo 0 (t : ℝ))) := ⟨NNReal.continuous_coe.measurable, by
        have hpre : ((↑) : ℝ≥0 → ℝ) ⁻¹' Set.Ioo 0 (t : ℝ) = Set.Ioo 0 t := rfl
        rw [← hpre, ← Measure.restrict_map NNReal.continuous_coe.measurable measurableSet_Ioo,
          map_coe_nnvolume, Measure.restrict_restrict measurableSet_Ioo,
          Set.inter_eq_left.2 fun u (hu : u ∈ Set.Ioo 0 (t : ℝ)) ↦ hu.1.le]⟩
      refine ⟨measurable_real_toNNReal, ?_⟩
      rw [← h1.map_eq, Measure.map_map measurable_real_toNNReal NNReal.continuous_coe.measurable]
      simp [Function.comp_def, Real.toNNReal_coe]
    have hdrift_ae_u : ∀ᵐ u : ℝ ∂volume.restrict (Set.Ioo 0 (t : ℝ)),
        Z u.toNNReal =ᵐ[P] Y u.toNNReal :=
      hmp.quasiMeasurePreserving.ae (ae_restrict_of_ae (μ := nnvolume) hZY_ae)
    have hdrift_ae_ω : ∀ᵐ ω ∂P, ∀ᵐ u : ℝ ∂volume.restrict (Set.Ioo 0 (t : ℝ)),
        Z u.toNNReal ω = Y u.toNNReal ω := by
      have hset : MeasurableSet {q : ℝ × Ω | Z q.1.toNNReal q.2 = Y q.1.toNNReal q.2} :=
        measurableSet_eq_fun
          (hZm_unc.comp ((measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd))
          (hYm_unc.comp ((measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd))
      have hprod_ae : ∀ᵐ q ∂(volume.restrict (Set.Ioo 0 (t : ℝ))).prod P,
          Z q.1.toNNReal q.2 = Y q.1.toNNReal q.2 :=
        (Measure.ae_prod_iff_ae_ae (p := fun q : ℝ × Ω ↦
          Z q.1.toNNReal q.2 = Y q.1.toNNReal q.2) hset).2 hdrift_ae_u
      exact Measure.ae_ae_of_ae_prod
        ((Measure.measurePreserving_swap (μ := P)
          (ν := volume.restrict (Set.Ioo 0 (t : ℝ)))).quasiMeasurePreserving.ae_eq_comp
            hprod_ae)
    have hdrift_eq : sveDriftIntegral K₁ b Z t =ᵐ[P] sveDriftIntegral K₁ b Y t :=
      hdrift_ae_ω.mono fun ω hω ↦ by
        rw [sveDriftIntegral_apply, sveDriftIntegral_apply]
        exact integral_congr_ae (hω.mono fun u hu ↦ by dsimp only; rw [hu])
    filter_upwards [hV_ae t, hstoch_eq, hdrift_eq] with ω hv hs hd
    dsimp only [Z]; rw [hv, hs, hd]
  have hZ_c0 (T : ℝ) (hT : 0 < T) : eC0LpNorm P Z p T < ⊤ := by
    have hZ_ess_T : essSup (fun u : ℝ≥0 ↦ eLpNorm (Z u) (ENNReal.ofReal p) P)
        (nnvolume.restrict (Set.Icc 0 T.toNNReal)) < ⊤ := by
      have hae_norm : (fun u : ℝ≥0 ↦ eLpNorm (Z u) (ENNReal.ofReal p) P) =ᵐ[nnvolume]
          fun u : ℝ≥0 ↦ eLpNorm (Y u) (ENNReal.ofReal p) P :=
        hZY_ae.mono fun u hu ↦ eLpNorm_congr_ae hu
      rw [essSup_congr_ae (ae_restrict_of_ae hae_norm)]
      exact (hYbds T hT).2
    rcases hK.1.2.2 T hT with ⟨hη, _, hslice⟩
    have hbBar_nn : 0 ≤ sveCoeffBoundDrift P b L Z p T :=
      sveCoeffBoundDrift_nonneg hLip.pos.le
    have hσBar_nn : 0 ≤ sveCoeffBoundDiffusion P σ L Z p T :=
      sveCoeffBoundDiffusion_nonneg hLip.pos.le
    let bBar := sveCoeffBoundDrift P b L Z p T
    let σBar := sveCoeffBoundDiffusion P σ L Z p T
    have hb_ess : essSup (fun u : ℝ≥0 ↦ eLpNorm (fun ω ↦ b (Z u ω)) (ENNReal.ofReal p) P)
        (nnvolume.restrict (Set.Icc 0 T.toNNReal)) ≤ ENNReal.ofReal bBar :=
      hLip.essSup_drift_le_sveCoeffBoundDrift hp1 hZ_ess_T
    have hσ_ess_T : essSup (fun u : ℝ≥0 ↦ eLpNorm (fun ω ↦ σ (Z u ω)) (ENNReal.ofReal p) P)
        (nnvolume.restrict (Set.Icc 0 T.toNNReal)) ≤ ENNReal.ofReal σBar :=
      hLip.essSup_diffusion_le_sveCoeffBoundDiffusion hp1 hZ_ess_T
    let M₀ : ℝ := (eLpNorm X₀ (ENNReal.ofReal p) P).toReal +
      (bBar + Real.sqrt (sveBdgConst p) * σBar) * (η T * T ^ α T)
    have hM₀ : 0 ≤ M₀ := by
      have : 0 ≤ η T * T ^ α T := mul_nonneg hη.le (Real.rpow_nonneg hT.le _)
      dsimp [M₀]; positivity
    refine (eC0LpNorm_le_and_c0LpNorm_le hM₀ fun t ht ↦ ?_).1.trans_lt ENNReal.ofReal_lt_top
    have htT : (t : ℝ) ≤ T := (NNReal.coe_le_coe.2 ht).trans_eq (Real.coe_toNNReal T hT.le)
    rcases hslice 0 t le_rfl t.coe_nonneg htT with ⟨⟨hK1m, hK1b⟩, ⟨hK2m, hK2b⟩⟩
    have hb_prog : IsStronglyProgressive ℱ (fun u ω ↦ b (Z u ω)) := fun S ↦
      hLip.continuous_drift.comp_stronglyMeasurable (hZp S)
    have hσ_prog : IsStronglyProgressive ℱ (fun u ω ↦ σ (Z u ω)) := fun S ↦
      hLip.continuous_diffusion.comp_stronglyMeasurable (hZp S)
    rcases norm_lp_bochnerVolterra_le (P := P) (ℱ := ℱ) (K := K₁) (V := fun u ω ↦ b (Z u ω))
      le_rfl t.coe_nonneg htT hp1 hK.1.1.1.of_uncurry_left hK1m hb_prog
      (hb_ess.trans_lt ENNReal.ofReal_lt_top) with ⟨_, hb_mem, hb_bd⟩
    rcases norm_lp_volterraStochIntegralOn_slice_le hW hWc le_rfl t.coe_nonneg htT hp
      hK.1.2.1.1.of_uncurry_left hK2m hσ_prog (hσ_ess_T.trans_lt ENNReal.ofReal_lt_top)
      with ⟨_, hσ_mem, hσ_bd⟩
    have hZ_eq_t : Z t =ᵐ[P] X₀ +
        (fun ω ↦ ∫ u in Set.Ioo 0 (t : ℝ), K₁ (t : ℝ) u • b (Z u.toNNReal ω)) +
        volterraStochIntegralOn hW K₂ (fun u ω' ↦ σ (Z u ω')) 0 (t : ℝ) := by
      filter_upwards [hZ_eq t] with ω hω
      simpa only [Pi.add_apply, sveDriftIntegral_apply, volterraStochIntegral_apply] using hω
    have hZt_mem : MemLp (Z t) (ENNReal.ofReal p) P :=
      ((hX₀_lp.add hb_mem).add hσ_mem).ae_eq hZ_eq_t.symm
    refine ⟨hZt_mem, ?_⟩
    have htri : (eLpNorm (Z t) (ENNReal.ofReal p) P).toReal ≤
        (eLpNorm X₀ (ENNReal.ofReal p) P).toReal +
        (eLpNorm (fun ω ↦ ∫ u in Set.Ioo 0 (t : ℝ), K₁ (t : ℝ) u • b (Z u.toNNReal ω))
          (ENNReal.ofReal p) P).toReal +
        (eLpNorm (volterraStochIntegralOn hW K₂ (fun u ω' ↦ σ (Z u ω')) 0 (t : ℝ))
          (ENNReal.ofReal p) P).toReal := by
      rw [eLpNorm_congr_ae hZ_eq_t]
      have h12 := hX₀_lp.add hb_mem
      have ha : (eLpNorm
            ((X₀ + fun ω ↦ ∫ u in Set.Ioo 0 (t : ℝ), K₁ (t : ℝ) u • b (Z u.toNNReal ω)) +
              volterraStochIntegralOn hW K₂ (fun u ω' ↦ σ (Z u ω')) 0 (t : ℝ))
            (ENNReal.ofReal p) P).toReal ≤
          (eLpNorm (X₀ + fun ω ↦ ∫ u in Set.Ioo 0 (t : ℝ), K₁ (t : ℝ) u • b (Z u.toNNReal ω))
            (ENNReal.ofReal p) P).toReal +
          (eLpNorm (volterraStochIntegralOn hW K₂ (fun u ω' ↦ σ (Z u ω')) 0 (t : ℝ))
            (ENNReal.ofReal p) P).toReal := by
        rw [← ENNReal.toReal_add h12.eLpNorm_ne_top hσ_mem.eLpNorm_ne_top]
        exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨h12.eLpNorm_ne_top,
          hσ_mem.eLpNorm_ne_top⟩) (eLpNorm_add_le (ENNReal.one_le_ofReal.2 hp1))
      have hb : (eLpNorm (X₀ + fun ω ↦ ∫ u in Set.Ioo 0 (t : ℝ), K₁ (t : ℝ) u • b (Z u.toNNReal ω))
            (ENNReal.ofReal p) P).toReal ≤
          (eLpNorm X₀ (ENNReal.ofReal p) P).toReal +
          (eLpNorm (fun ω ↦ ∫ u in Set.Ioo 0 (t : ℝ), K₁ (t : ℝ) u • b (Z u.toNNReal ω))
            (ENNReal.ofReal p) P).toReal := by
        rw [← ENNReal.toReal_add hX₀_lp.eLpNorm_ne_top hb_mem.eLpNorm_ne_top]
        exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hX₀_lp.eLpNorm_ne_top,
          hb_mem.eLpNorm_ne_top⟩) (eLpNorm_add_le (ENNReal.one_le_ofReal.2 hp1))
      linarith
    have hFb_m := measurable_eLpNorm_of_isStronglyProgressive (P := P) hb_prog (ENNReal.ofReal p)
    have hFσ_m := measurable_eLpNorm_matrix_of_isStronglyProgressive (P := P) hσ_prog
      (ENNReal.ofReal p)
    have hFb_le : ∀ᵐ u ∂volume.restrict (Set.Icc 0 T),
        (eLpNorm (fun ω ↦ b (Z u.toNNReal ω)) (ENNReal.ofReal p) P).toReal ≤ bBar := by
      have hre := essSup_nnvolume_Icc_eq_eLpNormEssSup hT.le hFb_m
      refine ((ae_le_eLpNormEssSup (f := fun r : ℝ ↦
        eLpNorm (fun ω ↦ b (Z r.toNNReal ω)) (ENNReal.ofReal p) P)
        (μ := volume.restrict (Set.Icc 0 T)))).mono fun u hu ↦ ?_
      rw [eNorm_eq_self, hre] at hu
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hu.trans hb_ess)).trans_eq
        (ENNReal.toReal_ofReal hbBar_nn)
    have hFσ_le : ∀ᵐ u ∂volume.restrict (Set.Icc 0 T),
        (eLpNorm (fun ω ↦ σ (Z u.toNNReal ω)) (ENNReal.ofReal p) P).toReal ≤ σBar := by
      have hre := essSup_nnvolume_Icc_eq_eLpNormEssSup hT.le hFσ_m
      refine ((ae_le_eLpNormEssSup (f := fun r : ℝ ↦
        eLpNorm (fun ω ↦ σ (Z r.toNNReal ω)) (ENNReal.ofReal p) P)
        (μ := volume.restrict (Set.Icc 0 T)))).mono fun u hu ↦ ?_
      rw [eNorm_eq_self, hre] at hu
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hu.trans hσ_ess_T)).trans_eq
        (ENNReal.toReal_ofReal hσBar_nn)
    have hsub : Set.Ioo 0 (t : ℝ) ⊆ Set.Icc 0 T :=
      Set.Ioo_subset_Icc_self.trans (Set.Icc_subset_Icc le_rfl htT)
    have hK1_le : (eLpNorm (K₁ (t : ℝ)) 1 (volume.restrict (Set.Ioo 0 (t : ℝ)))).toReal ≤
        η T * T ^ α T :=
      hK1b.trans (mul_le_mul_of_nonneg_left
        (by rw [sub_zero]; exact Real.rpow_le_rpow t.coe_nonneg htT (hK.1.2.2 T hT).2.1.1.le)
        hη.le)
    have hK2_le : (eLpNorm (K₂ (t : ℝ)) 2 (volume.restrict (Set.Ioo 0 (t : ℝ)))).toReal ≤
        η T * T ^ α T :=
      hK2b.trans (mul_le_mul_of_nonneg_left
        (by rw [sub_zero]; exact Real.rpow_le_rpow t.coe_nonneg htT (hK.1.2.2 T hT).2.1.1.le)
        hη.le)
    have hIb : ∫ u in Set.Ioo 0 (t : ℝ), |K₁ (t : ℝ) u| *
        (eLpNorm (fun ω ↦ b (Z u.toNNReal ω)) (ENNReal.ofReal p) P).toReal ≤
        bBar * (η T * T ^ α T) := by
      have hfa := (memLp_one_iff_integrable.1 hK1m).norm
      have hint : IntegrableOn (fun u ↦ |K₁ (t : ℝ) u| *
          (eLpNorm (fun ω ↦ b (Z u.toNNReal ω)) (ENNReal.ofReal p) P).toReal)
          (Set.Ioo 0 (t : ℝ)) volume :=
        (hfa.mul_const bBar).mono' (hfa.aestronglyMeasurable.mul
          ((hFb_m.comp measurable_real_toNNReal).ennreal_toReal.aestronglyMeasurable.restrict))
          ((ae_restrict_of_ae_restrict_of_subset hsub hFb_le).mono fun u hu ↦ by
            rw [Real.norm_of_nonneg (by positivity)]
            exact mul_le_mul_of_nonneg_left hu (abs_nonneg _))
      have h1 : ∫ u in Set.Ioo 0 (t : ℝ), |K₁ (t : ℝ) u| *
          (eLpNorm (fun ω ↦ b (Z u.toNNReal ω)) (ENNReal.ofReal p) P).toReal ≤
          ∫ u in Set.Ioo 0 (t : ℝ), |K₁ (t : ℝ) u| * bBar :=
        integral_mono_ae hint (hfa.mul_const bBar)
          ((ae_restrict_of_ae_restrict_of_subset hsub hFb_le).mono fun u hu ↦
            mul_le_mul_of_nonneg_left hu (abs_nonneg _))
      rw [integral_mul_const, mul_comm _ bBar] at h1
      have hfn : ∫ u in Set.Ioo 0 (t : ℝ), |K₁ (t : ℝ) u| =
          (eLpNorm (K₁ (t : ℝ)) 1 (volume.restrict (Set.Ioo 0 (t : ℝ)))).toReal := by
        rw [eLpNorm_one_eq_lintegral_eNorm hK1m.aestronglyMeasurable,
          integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ ↦ abs_nonneg _)
            hfa.aestronglyMeasurable]
        congr 2; ext u; rw [← Real.eNorm_eq_ofReal_abs]
      rw [hfn] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left hK1_le hbBar_nn)
    have hIσ : Real.sqrt (sveBdgConst p) * Real.sqrt (∫ u in Set.Ioo 0 (t : ℝ),
        |K₂ (t : ℝ) u| ^ 2 *
          (eLpNorm (fun ω ↦ σ (Z u.toNNReal ω)) (ENNReal.ofReal p) P).toReal ^ 2) ≤
        Real.sqrt (sveBdgConst p) * σBar * (η T * T ^ α T) := by
      have hfs : IntegrableOn (fun u ↦ |K₂ (t : ℝ) u| ^ 2) (Set.Ioo 0 (t : ℝ)) volume := by
        simp_rw [sq_abs]; exact hK2m.integrable_sq
      have hint : IntegrableOn (fun u ↦ |K₂ (t : ℝ) u| ^ 2 *
          (eLpNorm (fun ω ↦ σ (Z u.toNNReal ω)) (ENNReal.ofReal p) P).toReal ^ 2)
          (Set.Ioo 0 (t : ℝ)) volume :=
        (hfs.mul_const (σBar ^ 2)).mono' (hfs.aestronglyMeasurable.mul
          (((hFσ_m.comp measurable_real_toNNReal).ennreal_toReal.pow_const 2
            ).aestronglyMeasurable.restrict))
          ((ae_restrict_of_ae_restrict_of_subset hsub hFσ_le).mono fun u hu ↦ by
            rw [Real.norm_of_nonneg (by positivity)]
            exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ENNReal.toReal_nonneg hu 2)
              (sq_nonneg _))
      have h1 : ∫ u in Set.Ioo 0 (t : ℝ), |K₂ (t : ℝ) u| ^ 2 *
          (eLpNorm (fun ω ↦ σ (Z u.toNNReal ω)) (ENNReal.ofReal p) P).toReal ^ 2 ≤
          ∫ u in Set.Ioo 0 (t : ℝ), |K₂ (t : ℝ) u| ^ 2 * σBar ^ 2 :=
        integral_mono_ae hint (hfs.mul_const (σBar ^ 2))
          ((ae_restrict_of_ae_restrict_of_subset hsub hFσ_le).mono fun u hu ↦
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ENNReal.toReal_nonneg hu 2) (sq_nonneg _))
      rw [integral_mul_const, mul_comm _ (σBar ^ 2)] at h1
      have hfn : ∫ u in Set.Ioo 0 (t : ℝ), |K₂ (t : ℝ) u| ^ 2 =
          (eLpNorm (K₂ (t : ℝ)) 2 (volume.restrict (Set.Ioo 0 (t : ℝ)))).toReal ^ 2 := by
        have hle := eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
          hK2m.aestronglyMeasurable
        rw [ENNReal.toReal_ofNat] at hle
        rw [hle, ← ENNReal.toReal_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
          show (1 : ℝ) / 2 * ((2 : ℕ) : ℝ) = 1 by norm_num, ENNReal.rpow_one,
          ← ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ sq_nonneg _),
          ofReal_integral_eq_lintegral_ofReal hfs (.of_forall fun _ ↦ sq_nonneg _)]
        congr 2; ext u
        rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) zero_le_two,
          Real.rpow_two]
      rw [hfn] at h1
      have hsq : Real.sqrt (∫ u in Set.Ioo 0 (t : ℝ), |K₂ (t : ℝ) u| ^ 2 *
          (eLpNorm (fun ω ↦ σ (Z u.toNNReal ω)) (ENNReal.ofReal p) P).toReal ^ 2) ≤
          σBar * (η T * T ^ α T) := (Real.sqrt_le_sqrt h1).trans (by
        rw [Real.sqrt_mul (sq_nonneg σBar), Real.sqrt_sq hσBar_nn,
          Real.sqrt_sq ENNReal.toReal_nonneg]
        exact mul_le_mul_of_nonneg_left hK2_le hσBar_nn)
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hsq (Real.sqrt_nonneg _)
    calc (eLpNorm (Z t) (ENNReal.ofReal p) P).toReal
        ≤ (eLpNorm X₀ (ENNReal.ofReal p) P).toReal +
            bBar * (η T * T ^ α T) + Real.sqrt (sveBdgConst p) * σBar * (η T * T ^ α T) := by
          linarith [htri, hb_bd.trans hIb, hσ_bd.trans hIσ]
      _ = M₀ := by dsimp [M₀]; ring
  have hZ_hold (T : ℝ) (hT : 0 < T) : eHolderLpNorm P Z p (α T) T < ⊤ := by
    have hc0_fin : eC0LpNorm P Z p T < ⊤ := hZ_c0 T hT
    rcases hK.1.2.2 T hT with ⟨hη, _, hdiag⟩
    have hinc_K := hK.2 T hT
    have hess_Z : essSup (fun u : ℝ≥0 ↦ eLpNorm (Z u) (ENNReal.ofReal p) P)
        (nnvolume.restrict (Set.Icc 0 T.toNNReal)) < ⊤ :=
      (essSup_le_of_ae_le _ ((ae_restrict_mem measurableSet_Icc).mono fun u hu ↦
        eLpNorm_le_eC0LpNorm hu.2)).trans_lt hc0_fin
    have hb_prog : IsStronglyProgressive ℱ (fun u ω ↦ b (Z u ω)) := fun S ↦
      hLip.continuous_drift.comp_stronglyMeasurable (hZp S)
    have hσ_prog : IsStronglyProgressive ℱ (fun u ω ↦ σ (Z u ω)) := fun S ↦
      hLip.continuous_diffusion.comp_stronglyMeasurable (hZp S)
    let bBar := sveCoeffBoundDrift P b L Z p T
    let σBar := sveCoeffBoundDiffusion P σ L Z p T
    have hbBar_nn : 0 ≤ bBar := sveCoeffBoundDrift_nonneg hLip.pos.le
    have hσBar_nn : 0 ≤ σBar := sveCoeffBoundDiffusion_nonneg hLip.pos.le
    have hb_ess : essSup (fun u : ℝ≥0 ↦ eLpNorm (fun ω ↦ b (Z u ω)) (ENNReal.ofReal p) P)
        (nnvolume.restrict (Set.Icc 0 T.toNNReal)) ≤ ENNReal.ofReal bBar :=
      hLip.essSup_drift_le_sveCoeffBoundDrift hp1 hess_Z
    have hσ_ess_T : essSup (fun u : ℝ≥0 ↦ eLpNorm (fun ω ↦ σ (Z u ω)) (ENNReal.ofReal p) P)
        (nnvolume.restrict (Set.Icc 0 T.toNNReal)) ≤ ENNReal.ofReal σBar :=
      hLip.essSup_diffusion_le_sveCoeffBoundDiffusion hp1 hess_Z
    let M₁ : ℝ := 2 * η T * Real.sqrt (2 * bBar ^ 2 + 2 * sveBdgConst p * σBar ^ 2)
    refine (eHolderLpNorm_lt_top_and_holderLpNorm_le (M₁ := M₁)
      (c0LpNorm_nonneg P Z p T) (by positivity)
      (fun r hr ↦ ⟨(eLpNorm_le_eC0LpNorm hr).trans_lt hc0_fin,
        toReal_eLpNorm_le_c0LpNorm hc0_fin hr⟩) fun s t hst htT ↦ ?_).1
    have hs_nn : 0 ≤ (s : ℝ) := s.coe_nonneg
    have hst' : (s : ℝ) ≤ (t : ℝ) := NNReal.coe_le_coe.2 hst.le
    have htT' : (t : ℝ) ≤ T := (NNReal.coe_le_coe.2 htT).trans_eq (Real.coe_toNNReal T hT.le)
    have hsT' : (s : ℝ) ≤ T := hst'.trans htT'
    rcases hdiag 0 t le_rfl t.coe_nonneg htT' with ⟨⟨hK1_0t_m, _⟩, ⟨hK2_0t_m, _⟩⟩
    rcases hdiag s t hs_nn hst' htT' with ⟨⟨hK1_st_m, hK1_st_b⟩, ⟨hK2_st_m, hK2_st_b⟩⟩
    rcases hdiag 0 s le_rfl s.coe_nonneg hsT' with ⟨⟨hK1_0s_m, _⟩, ⟨hK2_0s_m, _⟩⟩
    rcases hinc_K s t hs_nn hst' htT' with ⟨⟨hK1_inc_m, hK1_inc_b⟩, ⟨hK2_inc_m, hK2_inc_b⟩⟩
    rcases norm_lp_bochnerVolterra_le (P := P) (ℱ := ℱ) (K := K₁) (V := fun u ω ↦ b (Z u ω))
      le_rfl t.coe_nonneg htT' hp1 hK.1.1.1.of_uncurry_left hK1_0t_m hb_prog
      (hb_ess.trans_lt ENNReal.ofReal_lt_top) with ⟨hb_int_0t, _, _⟩
    rcases norm_lp_bochnerVolterra_le (P := P) (ℱ := ℱ) (K := K₁) (V := fun u ω ↦ b (Z u ω))
      le_rfl s.coe_nonneg hsT' hp1 hK.1.1.1.of_uncurry_left hK1_0s_m hb_prog
      (hb_ess.trans_lt ENNReal.ofReal_lt_top) with ⟨hb_int_0s, _, _⟩
    rcases norm_lp_bochnerVolterra_le (P := P) (ℱ := ℱ) (K := K₁) (V := fun u ω ↦ b (Z u ω))
      hs_nn hst' htT' hp1 hK.1.1.1.of_uncurry_left hK1_st_m hb_prog
      (hb_ess.trans_lt ENNReal.ofReal_lt_top) with ⟨_, hb_mem_st, hb_bd_st⟩
    rcases norm_lp_bochnerVolterra_le (P := P) (ℱ := ℱ) (K := fun _ u ↦ K₁ t u - K₁ s u)
      (V := fun u ω ↦ b (Z u ω)) le_rfl s.coe_nonneg hsT' hp1
      (hK.1.1.1.of_uncurry_left.sub hK.1.1.1.of_uncurry_left) hK1_inc_m hb_prog
      (hb_ess.trans_lt ENNReal.ofReal_lt_top) with ⟨_, hb_mem_inc, hb_bd_inc⟩
    rcases norm_lp_volterraStochIntegralOn_slice_le hW hWc le_rfl t.coe_nonneg htT' hp
      hK.1.2.1.1.of_uncurry_left hK2_0t_m hσ_prog (hσ_ess_T.trans_lt ENNReal.ofReal_lt_top)
      with ⟨hσ_int_0t, _, _⟩
    rcases norm_lp_volterraStochIntegralOn_slice_le hW hWc le_rfl s.coe_nonneg hsT' hp
      hK.1.2.1.1.of_uncurry_left hK2_0s_m hσ_prog (hσ_ess_T.trans_lt ENNReal.ofReal_lt_top)
      with ⟨hσ_int_0s, _, _⟩
    rcases norm_lp_volterraStochIntegralOn_slice_le hW hWc hs_nn hst' htT' hp
      hK.1.2.1.1.of_uncurry_left hK2_st_m hσ_prog (hσ_ess_T.trans_lt ENNReal.ofReal_lt_top)
      with ⟨_, hσ_mem_st, hσ_bd_st⟩
    rcases norm_lp_volterraStochIntegralOn_slice_le hW hWc le_rfl s.coe_nonneg hsT' hp
      (K := fun _ u ↦ K₂ (t : ℝ) u - K₂ (s : ℝ) u)
      (hK.1.2.1.1.of_uncurry_left.sub hK.1.2.1.1.of_uncurry_left) hK2_inc_m hσ_prog
      (hσ_ess_T.trans_lt ENNReal.ofReal_lt_top) with ⟨_, hσ_mem_inc, hσ_bd_inc⟩
    have hstoch_sub := volterraStochIntegral_sub_ae_eq hW hWc hst.le hσ_int_0s hσ_int_0t
    have hZ_sub : Z t - Z s =ᵐ[P]
        (fun ω ↦ ∫ u in Set.Ioo (s : ℝ) (t : ℝ), K₁ (t : ℝ) u • b (Z u.toNNReal ω)) +
        (fun ω ↦ ∫ u in Set.Ioo 0 (s : ℝ), (K₁ (t : ℝ) u - K₁ (s : ℝ) u) • b (Z u.toNNReal ω)) +
        volterraStochIntegralOn hW K₂ (fun u ω' ↦ σ (Z u ω')) (s : ℝ) (t : ℝ) +
        volterraStochIntegralOn hW (fun _ u ↦ K₂ (t : ℝ) u - K₂ (s : ℝ) u)
          (fun u ω' ↦ σ (Z u ω')) 0 (s : ℝ) := by
      filter_upwards [hZ_eq t, hZ_eq s, hstoch_sub, hb_int_0t, hb_int_0s]
        with ω ht hs hss hbt hbs
      have hdrift_split : sveDriftIntegral K₁ b Z t ω - sveDriftIntegral K₁ b Z s ω =
          (∫ u in Set.Ioo (s : ℝ) (t : ℝ), K₁ (t : ℝ) u • b (Z u.toNNReal ω)) +
          ∫ u in Set.Ioo 0 (s : ℝ), (K₁ (t : ℝ) u - K₁ (s : ℝ) u) • b (Z u.toNNReal ω) := by
        rw [sveDriftIntegral_apply, sveDriftIntegral_apply]
        have h0t_eq : (∫ u in Set.Ioo 0 (t : ℝ), K₁ (t : ℝ) u • b (Z u.toNNReal ω)) =
            (∫ u in Set.Ioo 0 (s : ℝ), K₁ (t : ℝ) u • b (Z u.toNNReal ω)) +
            ∫ u in Set.Ioo (s : ℝ) (t : ℝ), K₁ (t : ℝ) u • b (Z u.toNNReal ω) := by
          rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
            ← integral_Ioc_eq_integral_Ioo,
            ← intervalIntegral.integral_of_le t.coe_nonneg,
            ← intervalIntegral.integral_of_le s.coe_nonneg,
            ← intervalIntegral.integral_of_le hst']
          exact (intervalIntegral.integral_add_adjacent_intervals
            ((intervalIntegrable_iff_integrableOn_Ioo_of_le s.coe_nonneg).2
              (hbt.mono_set (Set.Ioo_subset_Ioo_right hst')))
            ((intervalIntegrable_iff_integrableOn_Ioo_of_le hst').2
              (hbt.mono_set (Set.Ioo_subset_Ioo_left hs_nn)))).symm
        rw [h0t_eq, add_comm (∫ u in Set.Ioo 0 (s : ℝ), K₁ (t : ℝ) u • b (Z u.toNNReal ω)),
          add_sub_assoc]
        congr 1
        rw [← integral_sub (hbt.mono_set (Set.Ioo_subset_Ioo_right hst')) hbs]
        exact integral_congr_ae (.of_forall fun u ↦ (sub_smul _ _ _).symm)
      change Z t ω - Z s ω = _
      rw [ht, hs]
      have hstoch_eq : volterraStochIntegral hW K₂ (fun u ω' ↦ σ (Z u ω')) t ω -
          volterraStochIntegral hW K₂ (fun u ω' ↦ σ (Z u ω')) s ω =
          volterraStochIntegralOn hW K₂ (fun u ω' ↦ σ (Z u ω')) (s : ℝ) (t : ℝ) ω +
          volterraStochIntegralOn hW (fun _ u ↦ K₂ (t : ℝ) u - K₂ (s : ℝ) u)
            (fun u ω' ↦ σ (Z u ω')) 0 (s : ℝ) ω := hss
      have hcancel : (X₀ ω + sveDriftIntegral K₁ b Z t ω +
          volterraStochIntegral hW K₂ (fun u ω' ↦ σ (Z u ω')) t ω) -
          (X₀ ω + sveDriftIntegral K₁ b Z s ω +
          volterraStochIntegral hW K₂ (fun u ω' ↦ σ (Z u ω')) s ω) =
          (sveDriftIntegral K₁ b Z t ω - sveDriftIntegral K₁ b Z s ω) +
          (volterraStochIntegral hW K₂ (fun u ω' ↦ σ (Z u ω')) t ω -
          volterraStochIntegral hW K₂ (fun u ω' ↦ σ (Z u ω')) s ω) := by abel
      rw [hcancel, hdrift_split, hstoch_eq]
      dsimp only [Pi.add_apply]; abel
    have h_tri : (eLpNorm (Z t - Z s) (ENNReal.ofReal p) P).toReal ≤
        (eLpNorm (fun ω ↦ ∫ u in Set.Ioo (s : ℝ) (t : ℝ), K₁ (t : ℝ) u • b (Z u.toNNReal ω))
          (ENNReal.ofReal p) P).toReal +
        (eLpNorm (fun ω ↦ ∫ u in Set.Ioo 0 (s : ℝ), (K₁ (t : ℝ) u - K₁ (s : ℝ) u) •
          b (Z u.toNNReal ω)) (ENNReal.ofReal p) P).toReal +
        (eLpNorm (volterraStochIntegralOn hW K₂ (fun u ω' ↦ σ (Z u ω')) (s : ℝ) (t : ℝ))
          (ENNReal.ofReal p) P).toReal +
        (eLpNorm (volterraStochIntegralOn hW (fun _ u ↦ K₂ (t : ℝ) u - K₂ (s : ℝ) u)
          (fun u ω' ↦ σ (Z u ω')) 0 (s : ℝ)) (ENNReal.ofReal p) P).toReal := by
      rw [eLpNorm_congr_ae hZ_sub]
      let A : Ω → EuclideanSpace ℝ (Fin m) :=
        fun ω ↦ ∫ u in Set.Ioo (s : ℝ) (t : ℝ), K₁ (t : ℝ) u • b (Z u.toNNReal ω)
      let B : Ω → EuclideanSpace ℝ (Fin m) :=
        fun ω ↦ ∫ u in Set.Ioo 0 (s : ℝ), (K₁ (t : ℝ) u - K₁ (s : ℝ) u) • b (Z u.toNNReal ω)
      let C : Ω → EuclideanSpace ℝ (Fin m) :=
        volterraStochIntegralOn hW K₂ (fun u ω' ↦ σ (Z u ω')) (s : ℝ) (t : ℝ)
      let D : Ω → EuclideanSpace ℝ (Fin m) :=
        volterraStochIntegralOn hW (fun _ u ↦ K₂ (t : ℝ) u - K₂ (s : ℝ) u)
          (fun u ω' ↦ σ (Z u ω')) 0 (s : ℝ)
      have hp_e : 1 ≤ ENNReal.ofReal p := ENNReal.one_le_ofReal.2 hp1
      have m1 : MemLp (A + B) (ENNReal.ofReal p) P := hb_mem_st.add hb_mem_inc
      have m2 : MemLp (A + B + C) (ENNReal.ofReal p) P := m1.add hσ_mem_st
      have t1 : (eLpNorm ((A + B + C) + D) (ENNReal.ofReal p) P).toReal ≤
          (eLpNorm (A + B + C) (ENNReal.ofReal p) P).toReal +
          (eLpNorm D (ENNReal.ofReal p) P).toReal := by
        rw [← ENNReal.toReal_add m2.eLpNorm_ne_top hσ_mem_inc.eLpNorm_ne_top]
        exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨m2.eLpNorm_ne_top,
          hσ_mem_inc.eLpNorm_ne_top⟩) (eLpNorm_add_le hp_e)
      have t2 : (eLpNorm ((A + B) + C) (ENNReal.ofReal p) P).toReal ≤
          (eLpNorm (A + B) (ENNReal.ofReal p) P).toReal +
          (eLpNorm C (ENNReal.ofReal p) P).toReal := by
        rw [← ENNReal.toReal_add m1.eLpNorm_ne_top hσ_mem_st.eLpNorm_ne_top]
        exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨m1.eLpNorm_ne_top,
          hσ_mem_st.eLpNorm_ne_top⟩) (eLpNorm_add_le hp_e)
      have t3 : (eLpNorm (A + B) (ENNReal.ofReal p) P).toReal ≤
          (eLpNorm A (ENNReal.ofReal p) P).toReal +
          (eLpNorm B (ENNReal.ofReal p) P).toReal := by
        rw [← ENNReal.toReal_add hb_mem_st.eLpNorm_ne_top hb_mem_inc.eLpNorm_ne_top]
        exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hb_mem_st.eLpNorm_ne_top,
          hb_mem_inc.eLpNorm_ne_top⟩) (eLpNorm_add_le hp_e)
      linarith
    have hFb_m := measurable_eLpNorm_of_isStronglyProgressive (P := P) hb_prog (ENNReal.ofReal p)
    have hFσ_m := measurable_eLpNorm_matrix_of_isStronglyProgressive (P := P) hσ_prog
      (ENNReal.ofReal p)
    have hFb_le : ∀ᵐ u ∂volume.restrict (Set.Icc 0 T),
        (eLpNorm (fun ω ↦ b (Z u.toNNReal ω)) (ENNReal.ofReal p) P).toReal ≤ bBar := by
      have hre := essSup_nnvolume_Icc_eq_eLpNormEssSup hT.le hFb_m
      refine ((ae_le_eLpNormEssSup (f := fun r : ℝ ↦
        eLpNorm (fun ω ↦ b (Z r.toNNReal ω)) (ENNReal.ofReal p) P)
        (μ := volume.restrict (Set.Icc 0 T)))).mono fun u hu ↦ ?_
      rw [eNorm_eq_self, hre] at hu
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hu.trans hb_ess)).trans_eq
        (ENNReal.toReal_ofReal hbBar_nn)
    have hFσ_le : ∀ᵐ u ∂volume.restrict (Set.Icc 0 T),
        (eLpNorm (fun ω ↦ σ (Z u.toNNReal ω)) (ENNReal.ofReal p) P).toReal ≤ σBar := by
      have hre := essSup_nnvolume_Icc_eq_eLpNormEssSup hT.le hFσ_m
      refine ((ae_le_eLpNormEssSup (f := fun r : ℝ ↦
        eLpNorm (fun ω ↦ σ (Z r.toNNReal ω)) (ENNReal.ofReal p) P)
        (μ := volume.restrict (Set.Icc 0 T)))).mono fun u hu ↦ ?_
      rw [eNorm_eq_self, hre] at hu
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hu.trans hσ_ess_T)).trans_eq
        (ENNReal.toReal_ofReal hσBar_nn)
    have h_l1_bd {f : ℝ → ℝ} {a b' B : ℝ} (ha : 0 ≤ a) (_ : a ≤ b') (hbT : b' ≤ T)
        (hfm : MemLp f 1 (volume.restrict (Set.Ioo a b')))
        (hfb : (eLpNorm f 1 (volume.restrict (Set.Ioo a b'))).toReal ≤ B) :
        ∫ u in Set.Ioo a b', |f u| *
          (eLpNorm (fun ω ↦ b (Z u.toNNReal ω)) (ENNReal.ofReal p) P).toReal ≤ bBar * B := by
      have hfa := (memLp_one_iff_integrable.1 hfm).norm
      have hsub : Set.Ioo a b' ⊆ Set.Icc 0 T :=
        Set.Ioo_subset_Icc_self.trans (Set.Icc_subset_Icc ha hbT)
      have hint : IntegrableOn (fun u ↦ |f u| *
          (eLpNorm (fun ω ↦ b (Z u.toNNReal ω)) (ENNReal.ofReal p) P).toReal)
          (Set.Ioo a b') volume :=
        (hfa.mul_const bBar).mono' (hfa.aestronglyMeasurable.mul
          ((hFb_m.comp measurable_real_toNNReal).ennreal_toReal.aestronglyMeasurable.restrict))
          ((ae_restrict_of_ae_restrict_of_subset hsub hFb_le).mono fun u hu ↦ by
            rw [Real.norm_of_nonneg (by positivity)]
            exact mul_le_mul_of_nonneg_left hu (abs_nonneg _))
      have h1 : ∫ u in Set.Ioo a b', |f u| *
          (eLpNorm (fun ω ↦ b (Z u.toNNReal ω)) (ENNReal.ofReal p) P).toReal ≤
          ∫ u in Set.Ioo a b', |f u| * bBar :=
        integral_mono_ae hint (hfa.mul_const bBar)
          ((ae_restrict_of_ae_restrict_of_subset hsub hFb_le).mono fun u hu ↦
            mul_le_mul_of_nonneg_left hu (abs_nonneg _))
      rw [integral_mul_const, mul_comm _ bBar] at h1
      have hfn : ∫ u in Set.Ioo a b', |f u| =
          (eLpNorm f 1 (volume.restrict (Set.Ioo a b'))).toReal := by
        rw [eLpNorm_one_eq_lintegral_eNorm hfm.aestronglyMeasurable,
          integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ ↦ abs_nonneg _)
            hfa.aestronglyMeasurable]
        congr 2; ext u; rw [← Real.eNorm_eq_ofReal_abs]
      rw [hfn] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left hfb hbBar_nn)
    have h_l2_bd {f : ℝ → ℝ} {a b' B : ℝ} (ha : 0 ≤ a) (_ : a ≤ b') (hbT : b' ≤ T)
        (hfm : MemLp f 2 (volume.restrict (Set.Ioo a b')))
        (hfb : (eLpNorm f 2 (volume.restrict (Set.Ioo a b'))).toReal ≤ B) :
        Real.sqrt (sveBdgConst p) * Real.sqrt (∫ u in Set.Ioo a b', |f u| ^ 2 *
          (eLpNorm (fun ω ↦ σ (Z u.toNNReal ω)) (ENNReal.ofReal p) P).toReal ^ 2) ≤
          Real.sqrt (sveBdgConst p) * σBar * B := by
      have hfs : IntegrableOn (fun u ↦ |f u| ^ 2) (Set.Ioo a b') volume := by
        simp_rw [sq_abs]; exact hfm.integrable_sq
      have hsub : Set.Ioo a b' ⊆ Set.Icc 0 T :=
        Set.Ioo_subset_Icc_self.trans (Set.Icc_subset_Icc ha hbT)
      have hint : IntegrableOn (fun u ↦ |f u| ^ 2 *
          (eLpNorm (fun ω ↦ σ (Z u.toNNReal ω)) (ENNReal.ofReal p) P).toReal ^ 2)
          (Set.Ioo a b') volume :=
        (hfs.mul_const (σBar ^ 2)).mono' (hfs.aestronglyMeasurable.mul
          (((hFσ_m.comp measurable_real_toNNReal).ennreal_toReal.pow_const 2
            ).aestronglyMeasurable.restrict))
          ((ae_restrict_of_ae_restrict_of_subset hsub hFσ_le).mono fun u hu ↦ by
            rw [Real.norm_of_nonneg (by positivity)]
            exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ENNReal.toReal_nonneg hu 2)
              (sq_nonneg _))
      have h1 : ∫ u in Set.Ioo a b', |f u| ^ 2 *
          (eLpNorm (fun ω ↦ σ (Z u.toNNReal ω)) (ENNReal.ofReal p) P).toReal ^ 2 ≤
          ∫ u in Set.Ioo a b', |f u| ^ 2 * σBar ^ 2 :=
        integral_mono_ae hint (hfs.mul_const (σBar ^ 2))
          ((ae_restrict_of_ae_restrict_of_subset hsub hFσ_le).mono fun u hu ↦
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ENNReal.toReal_nonneg hu 2) (sq_nonneg _))
      rw [integral_mul_const, mul_comm _ (σBar ^ 2)] at h1
      have hfn : ∫ u in Set.Ioo a b', |f u| ^ 2 =
          (eLpNorm f 2 (volume.restrict (Set.Ioo a b'))).toReal ^ 2 := by
        have hle := eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
          hfm.aestronglyMeasurable
        rw [ENNReal.toReal_ofNat] at hle
        rw [hle, ← ENNReal.toReal_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
          show (1 : ℝ) / 2 * ((2 : ℕ) : ℝ) = 1 by norm_num, ENNReal.rpow_one,
          ← ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ sq_nonneg _),
          ofReal_integral_eq_lintegral_ofReal hfs (.of_forall fun _ ↦ sq_nonneg _)]
        congr 2; ext u
        rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) zero_le_two,
          Real.rpow_two]
      rw [hfn] at h1
      have hsq : Real.sqrt (∫ u in Set.Ioo a b', |f u| ^ 2 *
          (eLpNorm (fun ω ↦ σ (Z u.toNNReal ω)) (ENNReal.ofReal p) P).toReal ^ 2) ≤
          σBar * B := (Real.sqrt_le_sqrt h1).trans (by
        rw [Real.sqrt_mul (sq_nonneg σBar), Real.sqrt_sq hσBar_nn,
          Real.sqrt_sq ENNReal.toReal_nonneg]
        exact mul_le_mul_of_nonneg_left hfb hσBar_nn)
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hsq (Real.sqrt_nonneg _)
    have hI1 := hb_bd_st.trans (h_l1_bd hs_nn hst' htT' hK1_st_m hK1_st_b)
    have hI2 := hb_bd_inc.trans (h_l1_bd le_rfl s.coe_nonneg hsT' hK1_inc_m hK1_inc_b)
    have hI3 := hσ_bd_st.trans (h_l2_bd hs_nn hst' htT' hK2_st_m hK2_st_b)
    have hI4 := hσ_bd_inc.trans (h_l2_bd le_rfl s.coe_nonneg hsT' hK2_inc_m hK2_inc_b)
    let R : ℝ := η T * ((t : ℝ) - (s : ℝ)) ^ α T
    have hsum4 : bBar * R + bBar * R + Real.sqrt (sveBdgConst p) * σBar * R +
        Real.sqrt (sveBdgConst p) * σBar * R ≤
        M₁ * ((t : ℝ) - (s : ℝ)) ^ α T := by
      have hcs : bBar + Real.sqrt (sveBdgConst p) * σBar ≤
          Real.sqrt (2 * bBar ^ 2 + 2 * sveBdgConst p * σBar ^ 2) := by
        have hsq : (bBar + Real.sqrt (sveBdgConst p) * σBar) ^ 2 ≤
            2 * bBar ^ 2 + 2 * sveBdgConst p * σBar ^ 2 := by
          have hbdg_eq : (Real.sqrt (sveBdgConst p)) ^ 2 = sveBdgConst p :=
            Real.sq_sqrt (sveBdgConst_pos p).le
          nlinarith [sq_nonneg (bBar - Real.sqrt (sveBdgConst p) * σBar), hbdg_eq]
        exact (Real.sqrt_sq (by positivity)).symm.trans_le (Real.sqrt_le_sqrt hsq)
      calc bBar * R + bBar * R + Real.sqrt (sveBdgConst p) * σBar * R +
            Real.sqrt (sveBdgConst p) * σBar * R
          = 2 * (bBar + Real.sqrt (sveBdgConst p) * σBar) * R := by ring
        _ ≤ 2 * Real.sqrt (2 * bBar ^ 2 + 2 * sveBdgConst p * σBar ^ 2) * R := by gcongr
        _ = M₁ * ((t : ℝ) - (s : ℝ)) ^ α T := by dsimp [M₁, R]; ring
    exact (h_tri.trans (add_le_add (add_le_add (add_le_add hI1 hI2) hI3) hI4)).trans
      (by convert hsum4)
  have hZa : Adapted ℱ Z := fun t ↦
    ((hZp t).comp_measurable ((measurable_const (a := (⟨t, le_rfl⟩ : Set.Iic t))).prodMk
      measurable_id)).measurable
  obtain ⟨X, hX_ad, hX_ct, hX_mod, hX_bds⟩ :=
    exists_adapted_continuous_modification_of_eHolderLpNorm_lt_top hnull hp1
      (fun T hT ↦ ⟨hα T hT, (hK.1.2.2 T hT).2.1.2⟩) hZa hZ_hold
  have hX_sp : IsStronglyPredictable ℱ X :=
    hX_ad.stronglyAdapted.isStronglyPredictable_of_continuous hX_ct
  have hXm_unc : Measurable (Function.uncurry X) :=
    hX_sp.isStronglyProgressive.isProgressive.measurable
  have hX_eq (t : ℝ≥0) : X t =ᵐ[P] fun ω ↦
      X₀ ω + sveDriftIntegral K₁ b X t ω +
        localVolterraStochIntegral hW K₂ (fun u ω' ↦ σ (X u ω')) t ω := by
    let T : ℝ := (t : ℝ) + 1; have hT : 0 < T := by positivity
    have htT : (t : ℝ) ≤ T := by dsimp [T]; linarith
    rcases hK.1.2.2 T hT with ⟨_, _, hslice⟩
    rcases hslice 0 t le_rfl t.coe_nonneg htT with ⟨⟨_, _⟩, ⟨hK2m, _⟩⟩
    have hZ_ess : essSup (fun u : ℝ≥0 ↦ eLpNorm (Z u) (ENNReal.ofReal p) P)
        (nnvolume.restrict (Set.Icc 0 T.toNNReal)) < ⊤ :=
      (essSup_le_of_ae_le _ ((ae_restrict_mem measurableSet_Icc).mono fun u hu ↦
        eLpNorm_le_eC0LpNorm hu.2)).trans_lt (hZ_c0 T hT)
    have hX_ess : essSup (fun u : ℝ≥0 ↦ eLpNorm (X u) (ENNReal.ofReal p) P)
        (nnvolume.restrict (Set.Icc 0 T.toNNReal)) < ⊤ := by
      have hae_norm : ∀ u : ℝ≥0, eLpNorm (X u) (ENNReal.ofReal p) P =
          eLpNorm (Z u) (ENNReal.ofReal p) P := fun u ↦ eLpNorm_congr_ae (hX_mod u)
      simpa only [hae_norm] using hZ_ess
    have hσZ_ess : essSup (fun u : ℝ≥0 ↦ eLpNorm (fun ω ↦ σ (Z u ω)) (ENNReal.ofReal p) P)
        (nnvolume.restrict (Set.Icc 0 T.toNNReal)) < ⊤ :=
      (hLip.essSup_diffusion_le_sveCoeffBoundDiffusion hp1 hZ_ess).trans_lt ENNReal.ofReal_lt_top
    have hσZ_int := (norm_lp_volterraStochIntegralOn_slice_le hW hWc le_rfl t.coe_nonneg htT hp
      hK.1.2.1.1.of_uncurry_left hK2m
      (fun S ↦ hLip.continuous_diffusion.comp_stronglyMeasurable (hZp S)) hσZ_ess).1
    have hσX_ess : essSup (fun u : ℝ≥0 ↦ eLpNorm (fun ω ↦ σ (X u ω)) (ENNReal.ofReal p) P)
        (nnvolume.restrict (Set.Icc 0 T.toNNReal)) < ⊤ :=
      (hLip.essSup_diffusion_le_sveCoeffBoundDiffusion hp1 hX_ess).trans_lt ENNReal.ofReal_lt_top
    have hσX_int := (norm_lp_volterraStochIntegralOn_slice_le hW hWc le_rfl t.coe_nonneg htT hp
      hK.1.2.1.1.of_uncurry_left hK2m
      (fun S ↦ hLip.continuous_diffusion.comp_stronglyMeasurable (hX_sp.isStronglyProgressive S))
      hσX_ess).1
    have hXZ_time : Function.uncurry X =ᵐ[(timeMeasure t).prod P] Function.uncurry Z := by
      have hset : MeasurableSet {q : ℝ≥0 × Ω | Function.uncurry X q = Function.uncurry Z q} :=
        measurableSet_eq_fun hXm_unc hZm_unc
      exact (Measure.ae_prod_iff_ae_ae (p := fun q : ℝ≥0 × Ω ↦
        Function.uncurry X q = Function.uncurry Z q) hset).2 (Filter.Eventually.of_forall hX_mod)
    have hstoch_eq : localVolterraStochIntegral hW K₂ (fun u ω' ↦ σ (X u ω')) t =ᵐ[P]
        volterraStochIntegral hW K₂ (fun u ω' ↦ σ (Z u ω')) t :=
      (localVolterraStochIntegral_ae_eq_volterraStochIntegral hW hWc hσX_int).trans
        (volterraStochIntegral_congr_ae hW hWc hσX_int hσZ_int
          (hXZ_time.mono fun q hq ↦ by dsimp only [Function.uncurry] at hq ⊢; rw [hq]))
    have hdrift_ae_ω : ∀ᵐ ω ∂P, ∀ᵐ u : ℝ ∂volume.restrict (Set.Ioo 0 (t : ℝ)),
        X u.toNNReal ω = Z u.toNNReal ω := by
      have hset : MeasurableSet {q : ℝ × Ω | X q.1.toNNReal q.2 = Z q.1.toNNReal q.2} :=
        measurableSet_eq_fun
          (hXm_unc.comp ((measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd))
          (hZm_unc.comp ((measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd))
      have hprod_ae : ∀ᵐ q ∂(volume.restrict (Set.Ioo 0 (t : ℝ))).prod P,
          X q.1.toNNReal q.2 = Z q.1.toNNReal q.2 :=
        (Measure.ae_prod_iff_ae_ae (p := fun q : ℝ × Ω ↦
          X q.1.toNNReal q.2 = Z q.1.toNNReal q.2) hset).2
          (Filter.Eventually.of_forall fun u ↦ hX_mod u.toNNReal)
      exact Measure.ae_ae_of_ae_prod
        ((Measure.measurePreserving_swap (μ := P)
          (ν := volume.restrict (Set.Ioo 0 (t : ℝ)))).quasiMeasurePreserving.ae_eq_comp
            hprod_ae)
    have hdrift_eq : sveDriftIntegral K₁ b X t =ᵐ[P] sveDriftIntegral K₁ b Z t :=
      hdrift_ae_ω.mono fun ω hω ↦ by
        rw [sveDriftIntegral_apply, sveDriftIntegral_apply]
        exact integral_congr_ae (hω.mono fun u hu ↦ by dsimp only; rw [hu])
    filter_upwards [hX_mod t, hZ_eq t, hdrift_eq, hstoch_eq] with ω hxz hz hd hs
    rw [hxz, hz, hd, hs]
  have hX_sve : IsContinuousSVE hW X₀ b σ K₁ K₂ X :=
    isContinuousSVE_iff.mpr ⟨hK.1.1, hK.1.2.1, hLip.measurable_drift, hLip.measurable_diffusion,
      hX₀_m, hX_ad, hX_ct, hX_eq⟩
  refine ⟨X, hX_sve, fun X' hX' ↦ hX'.indistinguishable hWc hLip hK.1 hX_sve, fun T hT ↦ ?_⟩
  rcases hX_bds T hT with ⟨hXZ_eq, hν_all⟩
  exact ⟨hXZ_eq.symm ▸ hZ_hold T hT, hν_all⟩

end Papers.arxiv_2609_17472

end
