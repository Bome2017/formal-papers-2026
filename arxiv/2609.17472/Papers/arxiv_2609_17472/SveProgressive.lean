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

public import Papers.arxiv_2609_17472.SvePicardBounds
import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Basic
import Mathlib.MeasureTheory.Function.EssSup
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import TauCeti.Probability.Process.Filtration.Progressive

/-!
# Strongly Progressive Versions of Volterra Drift and Stochastic Integrals

This module establishes strong progressivity and `L²`-simple-function progressive modification
for deterministic Volterra drift integrals and Volterra Brownian stochastic integrals under
`HasNonConvKernelDiagBounds`:
1. `isStronglyProgressive_sveDriftIntegral`: strong progressivity of `sveDriftIntegral K₁ b Y`
   for any measurable Volterra kernel `K₁`, continuous drift `b`, and strongly progressive `Y`.
2. `exists_stronglyProgressive_modification_volterraStochIntegral`: existence of a strongly
   progressive process `V` satisfying `V t =ᵐ[P] volterraStochIntegral hW K₂ Z t` for every
   `t : ℝ≥0`, constructed via `Lp ℝ 2`-valued simple-function approximation of `K₂(t, ·)`.

## Main declarations

* `Papers.«arxiv-2609.17472».isStronglyProgressive_sveDriftIntegral`
* `Papers.«arxiv-2609.17472».exists_stronglyProgressive_modification_volterraStochIntegral`

## Source correspondence

Supports the Picard iteration construction in Section 3.1 (`\label{prop:existence_uniqueness_SVE}`)
of Noé Corneille, Kristin Kirchner, and Pietro Pezzoli Frigerio,
*Convergence in Hölder norms for Markovian approximations of stochastic Volterra equations*
(`arXiv:2609.17472v1`).

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_17472

open MeasureTheory ProbabilityTheory Filter Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Matrix.Norms.Frobenius Topology

private abbrev MatL2Prog (m d : ℕ) := PiLp 2 fun _ : Fin m ↦ EuclideanSpace ℝ (Fin d)

private def matToL2Prog {m d : ℕ} (M : Matrix (Fin m) (Fin d) ℝ) : MatL2Prog m d :=
  WithLp.toLp 2 fun i ↦ WithLp.toLp 2 fun j ↦ M i j

private lemma continuous_matToL2Prog {m d : ℕ} : Continuous (@matToL2Prog m d) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ (PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun j ↦ (continuous_apply j).comp (continuous_apply i)))

private lemma continuous_l2ToMatProg {m d : ℕ} :
    Continuous (fun X : MatL2Prog m d ↦ Matrix.of fun i j ↦ X i j) :=
  continuous_matrix fun i j ↦
    ((continuous_apply j).comp (PiLp.continuous_ofLp 2 _)).comp
      ((continuous_apply i).comp (PiLp.continuous_ofLp 2 _))

private lemma eLpNorm_matToL2Prog_comp {m d : ℕ} {α : Type*} {mα : MeasurableSpace α}
    (f : α → Matrix (Fin m) (Fin d) ℝ) (p : ℝ≥0∞) (μ : Measure α) :
    eLpNorm (fun a ↦ matToL2Prog (f a)) p μ = eLpNorm f p μ := by
  have hiff : AEStronglyMeasurable (fun a ↦ matToL2Prog (f a)) μ ↔ AEStronglyMeasurable f μ :=
    ⟨continuous_l2ToMatProg.comp_aestronglyMeasurable,
      continuous_matToL2Prog.comp_aestronglyMeasurable⟩
  classical simp only [eLpNorm, hiff, eLpNormEssSup, eLpNorm']; rfl

private lemma continuous_l2EntryProg {m d : ℕ} (i : Fin m) (j : Fin d) :
    Continuous (fun X : MatL2Prog m d ↦ X i j) :=
  ((continuous_apply j).comp (PiLp.continuous_ofLp 2 _)).comp
    ((continuous_apply i).comp (PiLp.continuous_ofLp 2 _))

/-- Strong progressivity of the deterministic Volterra drift integral `sveDriftIntegral K₁ b Y`
for any measurable kernel `K₁`, continuous drift `b`, and strongly progressive process `Y`. -/
theorem isStronglyProgressive_sveDriftIntegral {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {m : ℕ} {K₁ : ℝ → ℝ → ℝ} (hK₁m : Measurable (Function.uncurry K₁))
    {b : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)} (hb : Continuous b)
    {Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)} (hYp : IsStronglyProgressive ℱ Y) :
    IsStronglyProgressive ℱ (sveDriftIntegral K₁ b Y) := fun T ↦ by
  let _ : MeasurableSpace (Set.Iic T × Ω) := MeasurableSpace.prod inferInstance (ℱ T)
  let G (p : Set.Iic T × Ω) (u : ℝ) : EuclideanSpace ℝ (Fin m) :=
    (Set.Ioo 0 (p.1.1 : ℝ)).indicator
      (fun u ↦ K₁ (p.1.1 : ℝ) u • b (Y (min u.toNNReal T) p.2)) u
  have hG : StronglyMeasurable (Function.uncurry G) := by
    have ht : Measurable fun q : (Set.Iic T × Ω) × ℝ ↦ (q.1.1.1 : ℝ) :=
      NNReal.continuous_coe.measurable.comp (measurable_subtype_coe.comp measurable_fst.fst)
    have hin : Measurable (fun q : (Set.Iic T × Ω) × ℝ ↦
        ((⟨min q.2.toNNReal T, min_le_right _ _⟩ : Set.Iic T), q.1.2)) :=
      (((measurable_real_toNNReal.comp measurable_snd).min measurable_const).subtype_mk).prodMk
        measurable_fst.snd
    exact (((hK₁m.comp (ht.prodMk measurable_snd)).stronglyMeasurable).smul
      (hb.comp_stronglyMeasurable ((hYp T).comp_measurable hin))).indicator
      ((measurableSet_lt measurable_const measurable_snd).inter
        (measurableSet_lt measurable_snd ht))
  have hint_eq (p : Set.Iic T × Ω) :
      (∫ u in Set.Ioo 0 (T : ℝ), G p u) = sveDriftIntegral K₁ b Y p.1.1 p.2 := by
    rw [sveDriftIntegral_apply]
    have heq : G p = (Set.Ioo 0 (p.1.1 : ℝ)).indicator
        (fun u ↦ K₁ (p.1.1 : ℝ) u • b (Y u.toNNReal p.2)) := by
      ext u; by_cases hu : u ∈ Set.Ioo 0 (p.1.1 : ℝ)
      · have hmin : min u.toNNReal T = u.toNNReal :=
          min_eq_left ((Real.toNNReal_le_toNNReal hu.2.le).trans
            (by rw [Real.toNNReal_coe]; exact Set.mem_Iic.1 p.1.2))
        simp [G, indicator_of_mem hu, hmin]
      · simp [G, indicator_of_notMem hu]
    rw [heq, integral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
      Set.inter_eq_left.2 (Set.Ioo_subset_Ioo_right (NNReal.coe_le_coe.2 p.1.2))]
  simpa only [Function.uncurry, hint_eq] using
    hG.integral_prod_right' (ν := volume.restrict (Set.Ioo 0 (T : ℝ)))

private lemma stronglyMeasurable_nat_apply {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [CompleteSpace E] {f : ℕ → α → E}
    (hf : ∀ n, StronglyMeasurable (f n)) {idx : α → ℕ} (hidx : Measurable idx) :
    StronglyMeasurable (fun x ↦ f (idx x) x) := by
  let g (N : ℕ) (x : α) : E := ∑ n ∈ Finset.range N, if idx x = n then f n x else 0
  have hgm (N : ℕ) : StronglyMeasurable (g N) := by
    have hs := Finset.stronglyMeasurable_sum (Finset.range N)
      (f := fun (n : ℕ) (x : α) ↦ if idx x = n then f n x else (0 : E)) fun n _ ↦
        StronglyMeasurable.ite (p := fun x : α ↦ idx x = n) (hidx (measurableSet_singleton n))
          (hf n) (stronglyMeasurable_const (b := (0 : E)))
    rwa [show (∑ n ∈ Finset.range N, fun x ↦ if idx x = n then f n x else 0) = g N by
      ext x; simp [g]] at hs
  have hlim (x : α) : limUnder atTop (fun N ↦ g N x) = f (idx x) x :=
    (tendsto_atTop_of_eventually_const (i₀ := idx x + 1) fun N hN ↦ by
      dsimp only [g]; rw [Finset.sum_ite_eq _ _ (fun n ↦ f n x),
        ite_eq_left (Finset.mem_range.2 (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hN))]).limUnder_eq
  simpa only [funext hlim] using StronglyMeasurable.limUnder (l := atTop) hgm

private lemma measurePreserving_coe_timeMeasure_ex (T : ℝ≥0) :
    MeasurePreserving ((↑) : ℝ≥0 → ℝ) (timeMeasure T) (volume.restrict (Set.Ioc 0 (T : ℝ))) := by
  let me := NNReal.isClosedEmbedding_coe.measurableEmbedding
  refine ⟨NNReal.continuous_coe.measurable, ?_⟩
  rw [timeMeasure_def, ← NNReal.comap_volume_restrict_Ioc T, me.map_comap,
    Measure.restrict_restrict me.measurableSet_range]
  exact congrArg _ (Set.inter_eq_right.2 fun u hu ↦ ⟨u.toNNReal, Real.coe_toNNReal u hu.1.le⟩)

private lemma brownianIntegrable_pv_slice {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [SFinite P] {ℱ : Filtration ℝ≥0 mΩ} {m d : ℕ} {K : ℝ → ℝ → ℝ}
    {Z : ℝ≥0 → Ω → Matrix (Fin m) (Fin d) ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hInt : VolterraStochIntegrable ℱ P K Z 0 t) (i : Fin m) (j : Fin d) :
    IsStronglyProgressive ℱ
        (fun u ω ↦ if (u : ℝ) ∈ Set.Ioc 0 t then K t (u : ℝ) * Z u ω i j else 0) ∧
      BrownianIntegrable ℱ P (predictableVersion ℱ P
        (fun u ω ↦ if (u : ℝ) ∈ Set.Ioc 0 t then K t (u : ℝ) * Z u ω i j else 0)) := by
  let Φ (u : ℝ≥0) (ω : Ω) : ℝ := if (u : ℝ) ∈ Set.Ioc 0 t then K t (u : ℝ) * Z u ω i j else 0
  have hprog : IsStronglyProgressive ℱ Φ := fun T ↦ by
    let _ : MeasurableSpace (Set.Iic T × Ω) := MeasurableSpace.prod inferInstance (ℱ T)
    have hcoe : Measurable fun p : Set.Iic T × Ω ↦ (p.1.1 : ℝ) :=
      NNReal.continuous_coe.measurable.comp (measurable_subtype_coe.comp measurable_fst)
    exact StronglyMeasurable.ite (hcoe measurableSet_Ioc)
      ((hInt.1.comp hcoe).stronglyMeasurable.mul
        ((continuous_l2EntryProg i j).comp_stronglyMeasurable
          (continuous_matToL2Prog.comp_stronglyMeasurable (hInt.2.1 T))))
      stronglyMeasurable_const
  have hpred := isStronglyPredictable_predictableVersion ℱ P Φ
  refine ⟨hprog, hpred, fun T ↦ ?_⟩
  rw [memLp_iff, NNReal.comap_volume_restrict_Ioc T, ← timeMeasure_def]
  have hΦ_m : AEStronglyMeasurable (Function.uncurry Φ) ((timeMeasure T).prod P) :=
    (((hprog T).mono (MeasurableSpace.prod_mono le_rfl (ℱ.le T))).comp_measurable
      (((measurable_fst.min measurable_const).subtype_mk (h := fun _ ↦ min_le_right _ _)).prodMk
        measurable_snd)).aestronglyMeasurable.congr <| (Measure.quasiMeasurePreserving_fst.ae
          (by rw [timeMeasure_def]; exact (ae_restrict_mem measurableSet_Ioc).mono fun _ u ↦ u.2)
          ).mono fun _ hp ↦ by simp [Function.uncurry, min_eq_left hp]
  refine (eLpNorm_mono_ae (hpred.mono ℱ.predictable_le_prod).aestronglyMeasurable
    ((predictableVersion_ae_prod hprog T).mono fun p hp ↦ by rw [hp])).trans_lt ?_
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hΦ_m,
    ENNReal.toReal_ofNat]
  refine ENNReal.rpow_lt_top_of_nonneg (by positivity) ?_
  rw [lintegral_prod _ (hΦ_m.eNorm.pow_const 2)]
  have hpt : ∀ᵐ u ∂timeMeasure T, ∫⁻ ω, ‖Φ u ω‖ₑ ^ (2 : ℝ) ∂P ≤ (Set.Ioc 0 t).indicator
      (fun r : ℝ ↦ ENNReal.ofReal (|K t r| ^ 2) * eLpNorm (Z r.toNNReal) 2 P ^ 2) (u : ℝ) := by
    filter_upwards [hΦ_m.prodMk_left] with u _
    by_cases hut : (u : ℝ) ∈ Set.Ioc 0 t
    · rw [Set.indicator_of_mem hut, Real.toNNReal_coe]
      have hZu : AEStronglyMeasurable (fun ω ↦ Z u ω i j) P :=
        ((continuous_l2EntryProg i j).comp_stronglyMeasurable
          (continuous_matToL2Prog.comp_stronglyMeasurable
            (((hInt.2.1 u).mono (MeasurableSpace.prod_mono le_rfl (ℱ.le u))).comp_measurable
              ((measurable_const (a := (⟨u, le_rfl⟩ : Set.Iic u))).prodMk measurable_id)))
          ).aestronglyMeasurable
      refine ((lintegral_mono fun ω ↦ show ‖Φ u ω‖ₑ ^ (2 : ℝ) ≤
          ENNReal.ofReal (|K t (u : ℝ)| ^ 2) * ‖Z u ω i j‖ₑ ^ (2 : ℝ) by
            dsimp [Φ]; rw [ite_eq_left_iff.2 fun h ↦ (h hut).elim, eNorm_mul,
              ENNReal.mul_rpow_of_nonneg _ _ zero_le_two, Real.eNorm_eq_ofReal_abs,
              ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) zero_le_two, Real.rpow_two]).trans_eq
        (lintegral_const_mul'' _ (hZu.eNorm.pow_const 2))).trans
          (mul_le_mul_of_nonneg_left ?_ zero_le)
      have hn : eLpNorm (fun ω ↦ Z u ω i j) 2 P ≤ eLpNorm (Z u) 2 P :=
        eLpNorm_mono_ae hZu (.of_forall fun ω ↦ Matrix.norm_apply_le_frobenius_norm (Z u ω) i j)
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hZu,
        ENNReal.toReal_ofNat] at hn
      have hsq := ENNReal.rpow_le_rpow hn zero_le_two
      rwa [← ENNReal.rpow_mul, one_div_mul_cancel (two_ne_zero' ℝ), ENNReal.rpow_one,
        ENNReal.rpow_two] at hsq
    · rw [Set.indicator_of_notMem hut]
      have h0 : ∀ ω, Φ u ω = 0 := fun ω ↦ ite_eq_right hut
      simp [h0]
  have hsub : timeMeasure T ≤ timeMeasure (max T t.toNNReal) := by
    rw [timeMeasure_def, timeMeasure_def]
    exact Measure.restrict_mono_set _ (Set.Ioc_subset_Ioc_right (le_max_left _ _))
  refine (((lintegral_mono_ae hpt).trans (lintegral_mono' hsub le_rfl)).trans ?_).trans_lt hInt.2.2
    |>.ne
  rw [← NNReal.isClosedEmbedding_coe.measurableEmbedding.lintegral_map,
    (measurePreserving_coe_timeMeasure_ex (max T t.toNNReal)).map_eq, NNReal.coe_max,
    Real.coe_toNNReal t ht]
  exact (lintegral_mono' Measure.restrict_le_self le_rfl).trans_eq
    (by rw [lintegral_indicator measurableSet_Ioc, Measure.restrict_congr_set Ioo_ae_eq_Ioc])

/-- Existence of a strongly progressive joint version `V` agreeing `P`-almost surely with
`volterraStochIntegral hW K₂ Z t` at every `t : ℝ≥0`, for any strongly progressive `Z` with
locally finite `essSup` of `L²(Ω)` norms under `HasNonConvKernelDiagBounds`. -/
theorem exists_stronglyProgressive_modification_volterraStochIntegral {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {m d : ℕ}
    {W : Fin d → ℝ≥0 → Ω → ℝ} (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hWc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω)) {K₁ K₂ : ℝ → ℝ → ℝ} {η α : ℝ → ℝ}
    (hdiag : HasNonConvKernelDiagBounds K₁ K₂ η α)
    {Z : ℝ≥0 → Ω → Matrix (Fin m) (Fin d) ℝ} (hZp : IsStronglyProgressive ℱ Z)
    (hZ_ess : ∀ T : ℝ, 0 < T → essSup (fun u : ℝ≥0 ↦ eLpNorm (Z u) 2 P)
      (nnvolume.restrict (Set.Icc 0 T.toNNReal)) < ⊤) :
    ∃ V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m), IsStronglyProgressive ℱ V ∧
      ∀ t : ℝ≥0, V t =ᵐ[P] volterraStochIntegral hW K₂ Z t := by
  classical
  have := hW.isProbabilityMeasure
  have hFn_m : Measurable (fun u : ℝ≥0 ↦ eLpNorm (Z u) 2 P) :=
    measurable_eLpNorm_matrix_of_isStronglyProgressive hZp 2
  have hloc (N : ℕ) : ∃ U : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m), IsStronglyProgressive ℱ U ∧
      ∀ t : ℝ≥0, (t : ℝ) ≤ (N : ℝ) + 1 → U t =ᵐ[P] volterraStochIntegral hW K₂ Z t := by
    let H : ℝ := (N : ℝ) + 1; have hH : 0 < H := by positivity
    let μH := volume.restrict (Set.Ioo 0 H)
    have _ : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
    have _ : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.ofNat_ne_top⟩
    let _ : MeasurableSpace (Lp ℝ 2 μH) := borel (Lp ℝ 2 μH)
    have _ : BorelSpace (Lp ℝ 2 μH) := ⟨rfl⟩
    let kH (t : ℝ≥0) (u : ℝ) : ℝ :=
      if (t : ℝ) ≤ H ∧ u ∈ Set.Ioo 0 (t : ℝ) then K₂ (t : ℝ) u else 0
    have hkH_m : Measurable (Function.uncurry kH) := by
      have ht : Measurable fun q : ℝ≥0 × ℝ ↦ (q.1 : ℝ) :=
        NNReal.continuous_coe.measurable.comp measurable_fst
      exact Measurable.ite ((measurableSet_le ht measurable_const).inter
        ((measurableSet_lt measurable_const measurable_snd).inter
          (measurableSet_lt measurable_snd ht)))
        (hdiag.2.1.1.comp (ht.prodMk measurable_snd)) measurable_const
    have hkH_eq (t : ℝ≥0) (ht : (t : ℝ) ≤ H) :
        kH t = (Set.Ioo 0 (t : ℝ)).indicator (K₂ (t : ℝ)) := by
      ext u; by_cases hu : u ∈ Set.Ioo 0 (t : ℝ)
      · rw [Set.indicator_of_mem hu]; dsimp only [kH]; exact ite_eq_left ⟨ht, hu⟩
      · rw [Set.indicator_of_notMem hu]; dsimp only [kH]; exact ite_eq_right fun h ↦ hu h.2
    have hk_mem (t : ℝ≥0) : MemLp (kH t) 2 μH := by
      by_cases ht : (t : ℝ) ≤ H
      · rw [hkH_eq t ht, memLp_indicator_iff_restrict measurableSet_Ioo.nullMeasurableSet,
          Measure.restrict_restrict measurableSet_Ioo,
          Set.inter_eq_left.2 (Set.Ioo_subset_Ioo_right ht)]
        exact ((hdiag.2.2 H hH).2.2 0 t le_rfl t.coe_nonneg ht).2.1
      · simp [kH, ht]
    let κ (t : ℝ≥0) : Lp ℝ 2 μH := (hk_mem t).toLp (kH t)
    have hκ_m : Measurable κ := by
      refine measurable_generateFrom fun U hU ↦ ?_
      have hball_m (g : Lp ℝ 2 μH) (r : ℝ) : MeasurableSet (κ ⁻¹' Metric.ball g r) := by
        let gm : ℝ → ℝ := (Lp.memLp g).aestronglyMeasurable.mk g
        have hdist_eq (t : ℝ≥0) :
            dist (κ t) g = (eLpNorm (fun u ↦ kH t u - gm u) 2 μH).toReal := by
          rw [dist_eq_norm, Lp.norm_def]; congr 1; refine eLpNorm_congr_ae ?_
          filter_upwards [Lp.coeFn_sub (κ t) g, (hk_mem t).coeFn_toLp,
            (Lp.memLp g).aestronglyMeasurable.ae_eq_mk] with u h1 h2 h3
          rw [h1, Pi.sub_apply, h2, h3]
        have hdm : Measurable fun t : ℝ≥0 ↦ dist (κ t) g := by
          simp_rw [hdist_eq]
          have h2m : Measurable (Function.uncurry fun (t : ℝ≥0) (u : ℝ) ↦ kH t u - gm u) :=
            hkH_m.sub ((Lp.memLp g).aestronglyMeasurable.measurable_mk.comp measurable_snd)
          have heq (t : ℝ≥0) : eLpNorm (fun u ↦ kH t u - gm u) 2 μH =
              eLpNorm (fun u ↦ ‖kH t u - gm u‖ₑ) 2 μH :=
            (eLpNorm_eNorm (fun u ↦ kH t u - gm u)
              (h2m.of_uncurry_left (x := t)).aestronglyMeasurable).symm
          simp_rw [heq]
          exact (h2m.eNorm.eLpNorm_prod_right (ν := μH) (p := 2)).ennreal_toReal
        exact measurableSet_lt hdm measurable_const
      let d := TopologicalSpace.denseSeq (Lp ℝ 2 μH)
      have hU_eq : U = ⋃ (n : ℕ) (q : ℚ) (_ : Metric.ball (d n) (q : ℝ) ⊆ U),
          Metric.ball (d n) (q : ℝ) := by
        refine le_antisymm (fun x hx ↦ ?_)
          (Set.iUnion₂_subset fun _ _ ↦ Set.iUnion_subset fun h ↦ h)
        obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU x hx
        obtain ⟨q, hq0, hqε⟩ := exists_rat_btwn (half_pos hε)
        obtain ⟨n, hn⟩ := (TopologicalSpace.denseRange_denseSeq (Lp ℝ 2 μH)).exists_dist_lt x hq0
        have hdn : dist x (d n) < (q : ℝ) := by simpa [d, dist_comm] using hn
        refine Set.mem_iUnion₂.2
          ⟨n, q, Set.mem_iUnion.2 ⟨fun y hy ↦ hball ?_, Metric.mem_ball.2 hdn⟩⟩
        have hdx : dist (d n) x < (q : ℝ) := by rw [dist_comm]; exact hdn
        exact Metric.mem_ball.2 ((dist_triangle y (d n) x).trans_lt
          (by linarith [Metric.mem_ball.1 hy]))
      rw [hU_eq, Set.preimage_iUnion]; refine MeasurableSet.iUnion fun n ↦ ?_
      rw [Set.preimage_iUnion]; refine MeasurableSet.iUnion fun q ↦ ?_
      by_cases hsub : Metric.ball (d n) (q : ℝ) ⊆ U
      · simpa [hsub] using hball_m (d n) (q : ℝ)
      · simp [hsub]
    let κn (n : ℕ) : SimpleFunc ℝ≥0 (Lp ℝ 2 μH) :=
      SimpleFunc.approxOn κ hκ_m Set.univ 0 (Set.mem_univ 0) n
    have hZ_essH : eLpNormEssSup (fun u : ℝ ↦ eLpNorm (Z u.toNNReal) (ENNReal.ofReal 2) P)
        (volume.restrict (Set.Icc 0 H)) < ⊤ := by
      simpa [ENNReal.ofReal_ofNat] using
        (essSup_nnvolume_Icc_eq_eLpNormEssSup hH.le hFn_m).trans_lt (hZ_ess H hH)
    let gm_of (g : Lp ℝ 2 μH) : ℝ → ℝ := (Lp.memLp g).aestronglyMeasurable.mk g
    have hgm_int (g : Lp ℝ 2 μH) : VolterraStochIntegrable ℱ P (fun _ u ↦ gm_of g u) Z 0 H :=
      (norm_lp_volterraStochIntegralOn_le_of_essSup hW hWc le_rfl hH.le le_rfl le_rfl
        (Lp.memLp g).aestronglyMeasurable.measurable_mk
        ((memLp_congr_ae (Lp.memLp g).aestronglyMeasurable.ae_eq_mk).1 (Lp.memLp g)) hZp
        hZ_essH).1
    let Ig (g : Lp ℝ 2 μH) : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m) := progMultiIto hW
      (fun u ω ↦ if (u : ℝ) ∈ Set.Ioc 0 H then gm_of g (u : ℝ) • Z u ω else 0)
    have hIg_prog (g : Lp ℝ 2 μH) : IsStronglyProgressive ℱ (Ig g) := by
      have hpred : IsStronglyPredictable ℱ (Ig g) := by
        let _ : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
        have hfn (i : Fin m) (j : Fin d) :
            (fun (u : ℝ≥0) ω' ↦ (if (u : ℝ) ∈ Set.Ioc 0 H then gm_of g (u : ℝ) • Z u ω'
              else 0) i j) = fun (u : ℝ≥0) ω' ↦ if (u : ℝ) ∈ Set.Ioc 0 H then
              gm_of g (u : ℝ) * Z u ω' i j else 0 := by ext u ω'; split_ifs <;> simp [smul_eq_mul]
        change StronglyMeasurable (fun x : ℝ≥0 × Ω ↦ Ig g x.1 x.2)
        dsimp only [Ig, progMultiIto_def]
        exact (PiLp.continuous_toLp 2 _).comp_stronglyMeasurable (measurable_pi_iff.2 fun i ↦ by
          simp_rw [hfn i]
          exact (hW.isStronglyPredictable_indepMultiIto hWc fun j ↦
            (brownianIntegrable_pv_slice hH.le (hgm_int g) i j).2).measurable).stronglyMeasurable
      exact hpred.isStronglyProgressive
    have hIg_eval (g : Lp ℝ 2 μH) (t : ℝ≥0) (ht : (t : ℝ) ≤ H) :
        Ig g t =ᵐ[P] volterraStochIntegral hW (fun _ u ↦ gm_of g u) Z t := by
      let hWj (j : Fin d) := hW.coord_isFilteredPreBrownianReal j
      have hgt : VolterraStochIntegrable ℱ P (fun _ u ↦ gm_of g u) Z 0 (t : ℝ) :=
        ⟨(hgm_int g).1, hZp, (lintegral_mono_set (Set.Ioo_subset_Ioo_right ht)).trans_lt
          (hgm_int g).2.2⟩
      have hcoord (i : Fin m) (j : Fin d) :
          (hWj j).itoIntegral (predictableVersion ℱ P fun u ω' ↦
            if (u : ℝ) ∈ Set.Ioc 0 H then gm_of g (u : ℝ) * Z u ω' i j else 0) t =ᵐ[P]
          (hWj j).itoIntegral (predictableVersion ℱ P fun u ω' ↦
            if (u : ℝ) ∈ Set.Ioc 0 (t : ℝ) then gm_of g (u : ℝ) * Z u ω' i j else 0) t := by
        rcases brownianIntegrable_pv_slice hH.le (hgm_int g) i j with ⟨hpH, hbiH⟩
        rcases brownianIntegrable_pv_slice t.coe_nonneg hgt i j with ⟨hpt, hbit⟩
        filter_upwards [((hWj j).itoIntegral_indicator_Iic_indist (hWc j) hbiH t).ae_eq_eval t,
          ((hWj j).itoIntegral_congr_indist (hWc j) (hbiH.ite_le_const t) hbit.isStronglyPredictable
            fun T ↦ by
              filter_upwards [predictableVersion_ae_prod hpH T, predictableVersion_ae_prod hpt T]
                with q hq1 hq2
              dsimp only [Function.uncurry] at hq1 hq2 ⊢; rw [hq1, hq2]
              by_cases hqt : q.1 ≤ t
              · simp [hqt, show ((q.1 : ℝ) ∈ Set.Ioc 0 H) ↔ ((q.1 : ℝ) ∈ Set.Ioc 0 (t : ℝ)) from
                  ⟨fun h ↦ ⟨h.1, NNReal.coe_le_coe.2 hqt⟩,
                   fun h ↦ ⟨h.1, (NNReal.coe_le_coe.2 hqt).trans ht⟩⟩]
              · simp [hqt, show ¬ (q.1 : ℝ) ≤ (t : ℝ) from not_le.2 (NNReal.coe_lt_coe.2
                  (lt_of_not_ge hqt))]).ae_eq_eval t] with ω hw1 hw2
        rw [min_self] at hw1; exact hw1.symm.trans hw2
      filter_upwards [ae_all_iff.2 fun i ↦ ae_all_iff.2 (hcoord i)] with ω hω; ext i
      simp only [Ig, volterraStochIntegral_apply, volterraStochIntegralOn_apply, le_rfl,
        t.coe_nonneg, and_self, ↓reduceIte, Real.toNNReal_coe, progMultiIto_apply,
        indepMultiIto_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hf1 : (fun (r : ℝ≥0) ω' ↦ (if (r : ℝ) ∈ Set.Ioc 0 H then gm_of g (r : ℝ) • Z r ω'
          else 0) i j) = fun (r : ℝ≥0) ω' ↦ if (r : ℝ) ∈ Set.Ioc 0 H then
          gm_of g (r : ℝ) * Z r ω' i j else 0 := by ext r ω'; split_ifs <;> simp [smul_eq_mul]
      have hf2 : (fun (r : ℝ≥0) ω' ↦ (if (r : ℝ) ∈ Set.Ioc 0 (t : ℝ) then gm_of g (r : ℝ) • Z r ω'
          else 0) i j) = fun (r : ℝ≥0) ω' ↦ if (r : ℝ) ∈ Set.Ioc 0 (t : ℝ) then
          gm_of g (r : ℝ) * Z r ω' i j else 0 := by ext r ω'; split_ifs <;> simp [smul_eq_mul]
      rw [hf1, hf2]; exact hω i j
    let midx (k : ℕ) (t : ℝ≥0) : ℕ := sInf {n : ℕ | ‖κn n t - κ t‖ ≤ (1 / 2 : ℝ) ^ k}
    have hmidx_ne (k : ℕ) (t : ℝ≥0) : {n : ℕ | ‖κn n t - κ t‖ ≤ (1 / 2 : ℝ) ^ k}.Nonempty := by
      have htend := ((SimpleFunc.tendsto_approxOn hκ_m (Set.mem_univ 0)
        (by simp : κ t ∈ closure Set.univ)).sub (tendsto_const_nhds (x := κ t))).norm
      rw [sub_self, norm_zero] at htend
      exact (htend.eventually (ge_mem_nhds (by positivity))).exists
    have hmidx_le (k : ℕ) (t : ℝ≥0) : ‖κn (midx k t) t - κ t‖ ≤ (1 / 2 : ℝ) ^ k :=
      Nat.sInf_mem (hmidx_ne k t)
    have hmidx_m (k : ℕ) : Measurable (midx k) := measurable_of_Iic fun n ↦ by
      have heq : midx k ⁻¹' Set.Iic n =
          ⋃ j ≤ n, {t : ℝ≥0 | ‖κn j t - κ t‖ ≤ (1 / 2 : ℝ) ^ k} := by
        ext t; simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_iUnion, Set.mem_ofPred_eq]
        exact ⟨fun h ↦ ⟨midx k t, h, hmidx_le k t⟩, fun ⟨j, hjn, hj⟩ ↦ (Nat.sInf_le hj).trans hjn⟩
      rw [heq]; exact MeasurableSet.biUnion (Set.finite_le_nat n).countable fun j _ ↦
        measurableSet_le ((κn j).measurable.sub hκ_m).norm measurable_const
    let Vn (n : ℕ) (t : ℝ≥0) (ω : Ω) : EuclideanSpace ℝ (Fin m) :=
      ∑ g ∈ (κn n).range, if κn n t = g then Ig g t ω else 0
    have hVn_eq (n : ℕ) (t : ℝ≥0) (ω : Ω) : Vn n t ω = Ig (κn n t) t ω := by
      dsimp only [Vn]; rw [Finset.sum_ite_eq (κn n).range (κn n t) (fun g ↦ Ig g t ω),
        ite_eq_left ((κn n).mem_range_self t)]
    have hVn_prog (n : ℕ) : IsStronglyProgressive ℱ (Vn n) := fun T ↦ by
      let _ : MeasurableSpace Ω := ℱ T
      have hs := Finset.stronglyMeasurable_sum (κn n).range
        (f := fun (g : Lp ℝ 2 μH) (p : Set.Iic T × Ω) ↦
          if κn n p.1.1 = g then Ig g p.1.1 p.2 else (0 : EuclideanSpace ℝ (Fin m))) fun g _ ↦
        StronglyMeasurable.ite (p := fun p : Set.Iic T × Ω ↦ κn n p.1.1 = g)
          (((κn n).measurable.comp (measurable_subtype_coe.comp measurable_fst))
            (measurableSet_singleton g)) (hIg_prog g T)
          (stronglyMeasurable_const (b := (0 : EuclideanSpace ℝ (Fin m))))
      rwa [show (∑ g ∈ (κn n).range, fun p : Set.Iic T × Ω ↦
        if κn n p.1.1 = g then Ig g p.1.1 p.2 else 0) =
          fun p ↦ Vn n p.1.1 p.2 by ext p; simp [Vn]] at hs
    let WH (k : ℕ) (t : ℝ≥0) (ω : Ω) : EuclideanSpace ℝ (Fin m) := Vn (midx k t) t ω
    have hWH_prog (k : ℕ) : IsStronglyProgressive ℱ (WH k) := fun T ↦ by
      let _ : MeasurableSpace Ω := ℱ T
      exact stronglyMeasurable_nat_apply (fun n ↦ hVn_prog n T)
        ((hmidx_m k).comp (measurable_subtype_coe.comp measurable_fst))
    let UH (t : ℝ≥0) (ω : Ω) : EuclideanSpace ℝ (Fin m) := limUnder atTop (fun k ↦ WH k t ω)
    refine ⟨UH, fun T ↦ by let _ : MeasurableSpace Ω := ℱ T
                           exact StronglyMeasurable.limUnder (l := atTop) fun k ↦ hWH_prog k T,
      fun t ht ↦ ?_⟩
    let MZ : ℝ := (eLpNormEssSup (fun u : ℝ ↦ eLpNorm (Z u.toNNReal) (ENNReal.ofReal 2) P)
      (volume.restrict (Set.Icc 0 H))).toReal
    let CH : ℝ := Real.sqrt (sveBdgConst 2) * MZ
    have hk_t : MemLp (K₂ (t : ℝ)) 2 (volume.restrict (Set.Ioo 0 (t : ℝ))) :=
      ((hdiag.2.2 H hH).2.2 0 t le_rfl t.coe_nonneg ht).2.1
    have hZ_esst : eLpNormEssSup (fun u : ℝ ↦ eLpNorm (Z u.toNNReal) (ENNReal.ofReal 2) P)
        (volume.restrict (Set.Icc 0 (t : ℝ))) < ⊤ :=
      (eLpNormEssSup_mono_measure _
        (Measure.restrict_mono_set _ (Set.Icc_subset_Icc_right ht)).absolutelyContinuous
        ).trans_lt hZ_essH
    have hKt_res := norm_lp_volterraStochIntegralOn_le_of_essSup hW hWc le_rfl t.coe_nonneg le_rfl
      le_rfl hdiag.2.1.1.of_uncurry_left hk_t hZp hZ_esst
    have hWH_err (k : ℕ) : eLpNorm (WH k t - volterraStochIntegral hW K₂ Z t) (ENNReal.ofReal 2) P ≤
        ENNReal.ofReal (CH * (1 / 2 : ℝ) ^ k) := by
      rw [ENNReal.ofReal_ofNat]
      let g := κn (midx k t) t
      have hgt_int : VolterraStochIntegrable ℱ P (fun _ u ↦ gm_of g u) Z 0 (t : ℝ) :=
        ⟨(hgm_int g).1, hZp, (lintegral_mono_set (Set.Ioo_subset_Ioo_right ht)).trans_lt
          (hgm_int g).2.2⟩
      have hkH_int : VolterraStochIntegrable ℱ P (fun _ u ↦ kH t u) Z 0 (t : ℝ) :=
        ⟨hkH_m.of_uncurry_left, hZp, (lintegral_congr_ae ((ae_restrict_mem
          measurableSet_Ioo).mono fun u hu ↦ by dsimp only [kH]; rw [ite_eq_left ⟨ht, hu⟩])
            ).trans_lt hKt_res.1.2.2⟩
      have hkH_eq_v : volterraStochIntegralOn hW (fun _ u ↦ kH t u) Z 0 (t : ℝ) =ᵐ[P]
          volterraStochIntegralOn hW K₂ Z 0 (t : ℝ) := by
        have hzero_int : ∫⁻ u in Set.Ioo 0 (t : ℝ), ENNReal.ofReal (|kH t u - K₂ (t : ℝ) u| ^ 2) *
            eLpNorm (Z u.toNNReal) (ENNReal.ofReal 2) P ^ (2 : ℝ) = 0 :=
          (lintegral_congr_ae ((ae_restrict_mem measurableSet_Ioo).mono fun u hu ↦ by
            dsimp only [kH]; rw [ite_eq_left ⟨ht, hu⟩, sub_self]; simp)).trans lintegral_zero
        have h0_le := (eLpNorm_volterraStochIntegralOn_le_bdg hW hWc le_rfl t.coe_nonneg le_rfl
          (K := fun r u ↦ kH t u - K₂ r u) (hkH_m.of_uncurry_left.sub hdiag.2.1.1.of_uncurry_left)
          hZp (hzero_int.trans_lt ENNReal.zero_lt_top)).2
        rw [hzero_int, ENNReal.zero_rpow_of_pos (by positivity : (0 : ℝ) < 1 / 2),
          mul_zero, nonpos_iff_eq_zero] at h0_le
        filter_upwards [(eLpNorm_eq_zero_iff (ENNReal.ofReal_pos.2 zero_lt_two).ne').1 h0_le,
          volterraStochIntegralOn_sub_kernel_ae_eq hW hWc hkH_int hKt_res.1] with ω h0 hsub
        dsimp only [Pi.zero_apply, Pi.sub_apply] at h0 hsub
        exact sub_eq_zero.1 (hsub.symm.trans h0)
      have hae_d : WH k t - volterraStochIntegral hW K₂ Z t =ᵐ[P]
          volterraStochIntegralOn hW (fun _ u ↦ gm_of g u - kH t u) Z 0 (t : ℝ) := by
        have hsubk := volterraStochIntegralOn_sub_kernel_ae_eq (K₁ := fun _ u ↦ gm_of g u)
          (K₂ := fun _ u ↦ kH t u) hW hWc hgt_int hkH_int
        filter_upwards [hIg_eval g t ht, hkH_eq_v, hsubk] with ω h1 hk h2
        change WH k t ω - volterraStochIntegral hW K₂ Z t ω =
          volterraStochIntegralOn hW (fun _ u ↦ gm_of g u - kH t u) Z 0 (t : ℝ) ω
        dsimp only [WH]
        rw [hVn_eq, h1, volterraStochIntegral_apply, volterraStochIntegral_apply]
        dsimp only [Pi.sub_apply] at h2
        rw [h2, hk]
      have hdiff_m : Measurable (fun u ↦ gm_of g u - kH t u) :=
        (Lp.memLp g).aestronglyMeasurable.measurable_mk.sub hkH_m.of_uncurry_left
      have hdiff_2 : MemLp (fun u ↦ gm_of g u - kH t u) 2 μH :=
        ((memLp_congr_ae (Lp.memLp g).aestronglyMeasurable.ae_eq_mk).1 (Lp.memLp g)).sub (hk_mem t)
      rcases norm_lp_volterraStochIntegralOn_le_of_essSup (K := fun _ u ↦ gm_of g u - kH t u)
        hW hWc le_rfl t.coe_nonneg ht le_rfl hdiff_m hdiff_2 hZp hZ_essH with ⟨_, hmem_d, hbd_d⟩
      rw [ENNReal.ofReal_ofNat] at hmem_d hbd_d
      rw [eLpNorm_congr_ae hae_d, ← ENNReal.ofReal_toReal hmem_d.ne]
      refine ENNReal.ofReal_le_ofReal (hbd_d.trans ?_)
      have hsub_tH : Set.Ioo 0 (t : ℝ) ⊆ Set.Ioo 0 H := Set.Ioo_subset_Ioo_right ht
      have hMZ_ae : ∀ᵐ u ∂volume.restrict (Set.Ioo 0 (t : ℝ)),
          (eLpNorm (Z u.toNNReal) 2 P).toReal ≤ MZ := by
        filter_upwards [((ae_le_eLpNormEssSup (f := fun r : ℝ ↦ eLpNorm (Z r.toNNReal)
          (ENNReal.ofReal 2) P) (μ := volume.restrict (Set.Icc 0 H))).filter_mono
          (ae_mono (Measure.restrict_mono (hsub_tH.trans Set.Ioo_subset_Icc_self) le_rfl)))]
          with u hu
        rw [eNorm_eq_self] at hu
        have hu' : (eLpNorm (Z u.toNNReal) (ENNReal.ofReal 2) P).toReal ≤ MZ :=
          ENNReal.toReal_mono hZ_essH.ne hu
        rwa [ENNReal.ofReal_ofNat] at hu'
      have hint_sq : ∫ u in Set.Ioo 0 (t : ℝ),
          |gm_of g u - kH t u| ^ 2 * (eLpNorm (Z u.toNNReal) 2 P).toReal ^ 2 ≤
          MZ ^ 2 * ‖g - κ t‖ ^ 2 := by
        have hL : ∫⁻ u in Set.Ioo 0 (t : ℝ),
            ‖|gm_of g u - kH t u| ^ 2 * (eLpNorm (Z u.toNNReal) 2 P).toReal ^ 2‖ₑ ≤
            ENNReal.ofReal (MZ ^ 2 * ‖g - κ t‖ ^ 2) := by
          refine ((lintegral_mono_ae (hMZ_ae.mono fun u hu ↦ show
              ‖|gm_of g u - kH t u| ^ 2 * (eLpNorm (Z u.toNNReal) 2 P).toReal ^ 2‖ₑ ≤
              ENNReal.ofReal (MZ ^ 2) * ‖gm_of g u - kH t u‖ₑ ^ (2 : ℝ) by
                have hsq := pow_le_pow_left₀ ENNReal.toReal_nonneg hu 2
                rw [Real.eNorm_eq_ofReal (by positivity), Real.eNorm_eq_ofReal_abs,
                  ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) zero_le_two, Real.rpow_two,
                  ← ENNReal.ofReal_mul (sq_nonneg MZ)]
                exact ENNReal.ofReal_le_ofReal
                  (by nlinarith [sq_nonneg |gm_of g u - kH t u|]))).trans
            (lintegral_mono_set hsub_tH)).trans ?_
          rw [lintegral_const_mul _ ((hdiff_m.eNorm).pow_const 2)]
          have hae_gk : (fun u ↦ gm_of g u - kH t u) =ᵐ[μH] ⇑(g - κ t) := by
            filter_upwards [Lp.coeFn_sub g (κ t), (Lp.memLp g).aestronglyMeasurable.ae_eq_mk,
              (hk_mem t).coeFn_toLp] with u h1 h2 h3
            rw [h1, Pi.sub_apply, h2, h3]
          have he := eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
            hdiff_2.aestronglyMeasurable
          rw [ENNReal.toReal_ofNat, eLpNorm_congr_ae hae_gk, ← ENNReal.ofReal_toReal
            (Lp.memLp (g - κ t)).eLpNorm_ne_top, ← Lp.norm_def] at he
          have hsq := congrArg (· ^ (2 : ℝ)) he
          rw [← ENNReal.rpow_mul, one_div_mul_cancel (two_ne_zero' ℝ), ENNReal.rpow_one,
            ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) zero_le_two, Real.rpow_two] at hsq
          change ENNReal.ofReal (MZ ^ 2) * ∫⁻ a, ‖gm_of g a - kH t a‖ₑ ^ (2 : ℝ) ∂μH ≤ _
          rw [← hsq, ← ENNReal.ofReal_mul (sq_nonneg MZ)]
        exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 ((ENNReal.ofReal_le_ofReal
          (le_abs_self _)).trans (Real.eNorm_eq_ofReal_abs _ ▸
            (eNorm_integral_le_lintegral_eNorm _).trans hL))
      dsimp only [CH]; rw [mul_assoc]; refine mul_le_mul_of_nonneg_left ((Real.sqrt_le_sqrt hint_sq
        ).trans ((by rw [Real.sqrt_mul (sq_nonneg MZ), Real.sqrt_sq ENNReal.toReal_nonneg,
          Real.sqrt_sq (norm_nonneg _)] : _ ≤ MZ * ‖g - κ t‖).trans
          (mul_le_mul_of_nonneg_left (hmidx_le k t) ENNReal.toReal_nonneg))) (Real.sqrt_nonneg _)
    have hWH_m (k : ℕ) : AEStronglyMeasurable (WH k t) P :=
      (((hWH_prog k t).mono (MeasurableSpace.prod_mono le_rfl (ℱ.le t))).comp_measurable
        ((measurable_const (a := (⟨t, le_rfl⟩ : Set.Iic t))).prodMk measurable_id)
        ).aestronglyMeasurable
    have hch : 0 ≤ CH := mul_nonneg (Real.sqrt_nonneg _) ENNReal.toReal_nonneg
    have hstep (k : ℕ) : eLpNorm (WH (k + 1) t - WH k t) (ENNReal.ofReal 2) P ≤
        ENNReal.ofReal (2 * CH * (1 / 2 : ℝ) ^ k) := by
      have hdecomp : WH (k + 1) t - WH k t =
          (WH (k + 1) t - volterraStochIntegral hW K₂ Z t) +
            (volterraStochIntegral hW K₂ Z t - WH k t) := by
        ext ω i; simp only [Pi.sub_apply, Pi.add_apply, PiLp.sub_apply, PiLp.add_apply]; ring
      have herr_neg : eLpNorm (volterraStochIntegral hW K₂ Z t - WH k t) (ENNReal.ofReal 2) P ≤
          ENNReal.ofReal (CH * (1 / 2 : ℝ) ^ k) := by
        rw [← eLpNorm_neg, neg_sub]; exact hWH_err k
      rw [hdecomp]
      refine (eLpNorm_add_le (ENNReal.one_le_ofReal.2 one_le_two)).trans
        ((add_le_add (hWH_err (k + 1)) herr_neg).trans ?_)
      rw [← ENNReal.ofReal_add (mul_nonneg hch (by positivity)) (mul_nonneg hch (by positivity))]
      have hhalf : CH * (1 / 2 : ℝ) ^ (k + 1) = (1 / 2) * (CH * (1 / 2 : ℝ) ^ k) := by
        rw [pow_succ]; ring
      have hnn : 0 ≤ CH * (1 / 2 : ℝ) ^ k := mul_nonneg hch (by positivity)
      exact ENNReal.ofReal_le_ofReal (by rw [hhalf]; linarith)
    obtain ⟨_, htail_0⟩ := ae_tendsto_and_eLpNorm_limUnder_of_geom (W := fun k ↦ WH k t)
      hWH_m (q := 2) one_le_two (A := 2 * CH) (r := 1 / 2) (mul_nonneg zero_le_two hch)
      (by positivity) (by norm_num) hstep
    have heLp0 : eLpNorm (UH t - volterraStochIntegral hW K₂ Z t) (ENNReal.ofReal 2) P = 0 := by
      have ht0 : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
      have ht1 : Tendsto (fun n : ℕ ↦ 2 * CH * (1 / 2 : ℝ) ^ n / (1 - 1 / 2)) atTop (𝓝 0) := by
        simpa using ((tendsto_const_nhds (x := 2 * CH)).mul ht0).div_const (1 - 1 / 2 : ℝ)
      have ht2 : Tendsto (fun n : ℕ ↦ CH * (1 / 2 : ℝ) ^ n) atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := CH)).mul ht0
      have ht_sum : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (2 * CH * (1 / 2 : ℝ) ^ n / (1 - 1 / 2)) +
          ENNReal.ofReal (CH * (1 / 2 : ℝ) ^ n)) atTop (𝓝 0) := by
        simpa [Function.comp_def] using (ENNReal.continuous_ofReal.continuousAt.tendsto.comp
          ht1).add (ENNReal.continuous_ofReal.continuousAt.tendsto.comp ht2)
      refine nonpos_iff_eq_zero.1 (ge_of_tendsto ht_sum (Eventually.of_forall fun n ↦ ?_))
      have hsplit : UH t - volterraStochIntegral hW K₂ Z t =
          (UH t - WH n t) + (WH n t - volterraStochIntegral hW K₂ Z t) := by
        ext ω i; simp only [Pi.sub_apply, Pi.add_apply, PiLp.sub_apply, PiLp.add_apply]; ring
      rw [hsplit]
      exact (eLpNorm_add_le (ENNReal.one_le_ofReal.2 one_le_two)).trans
        (add_le_add (htail_0 n) (hWH_err n))
    exact ((eLpNorm_eq_zero_iff (ENNReal.ofReal_pos.2 zero_lt_two).ne').1 heLp0).mono fun ω hω ↦
      sub_eq_zero.1 hω
  choose U hU_prog hU_ae using hloc
  refine ⟨fun t ω ↦ U ⌊(t : ℝ)⌋₊ t ω, fun T ↦ ?_, fun t ↦ hU_ae ⌊(t : ℝ)⌋₊ t
    (Nat.lt_floor_add_one (t : ℝ)).le⟩
  let _ : MeasurableSpace Ω := ℱ T
  exact stronglyMeasurable_nat_apply (fun N ↦ hU_prog N T)
    (_root_.Measurable.nat_floor (NNReal.continuous_coe.measurable.comp
      (measurable_subtype_coe.comp measurable_fst)))

end Papers.arxiv_2609_17472

end
