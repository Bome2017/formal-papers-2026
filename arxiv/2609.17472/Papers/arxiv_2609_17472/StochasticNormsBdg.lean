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
public import Papers.arxiv_2609_17472.StochasticNorms
public import PaperLib.Probability.BrownianMotion.BesselProcess
public import PaperLib.Probability.ParabolicSPDE.MartingaleBDG
public import PaperLib.Probability.StochasticCalculus.MultiIto
public import TauCeti.Probability.BrownianMotion.UsualFiltration
public import TauCeti.Probability.Process.TimeAverage
import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Probability.Distributions.Gaussian.Multivariate
/-! # Progressive Volterra Itô Integral and Dimension-Free BDG Inequality
Progressive Volterra Itô integral calculus and dimension-free Burkholder–Davis–Gundy inequality in
`EuclideanSpace ℝ (Fin m)` (`\label{subsec:notation}`, `\label{lma:BDG_SVE}`). -/
@[expose] public section
noncomputable section
namespace Papers.arxiv_2609_17472
open MeasureTheory ProbabilityTheory Set Filter TauCeti TauCeti.Probability
open scoped ENNReal NNReal Matrix.Norms.Frobenius InnerProductSpace Topology
section VolterraStochasticIntegralBdg
private abbrev MatL2 (m d : ℕ) := PiLp 2 fun _ : Fin m ↦ EuclideanSpace ℝ (Fin d)
private def matToL2 {m d : ℕ} (M : Matrix (Fin m) (Fin d) ℝ) : MatL2 m d :=
  WithLp.toLp 2 fun i ↦ WithLp.toLp 2 fun j ↦ M i j
private lemma continuous_matToL2 {m d : ℕ} : Continuous (@matToL2 m d) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ (PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun j ↦ (continuous_apply j).comp (continuous_apply i)))
private lemma continuous_l2ToMat {m d : ℕ} :
    Continuous (fun X : MatL2 m d ↦ Matrix.of fun i j ↦ X i j) := continuous_matrix fun i j ↦
  ((continuous_apply j).comp (PiLp.continuous_ofLp 2 _)).comp
    ((continuous_apply i).comp (PiLp.continuous_ofLp 2 _))
private lemma enorm_matToL2 {m d : ℕ} (M : Matrix (Fin m) (Fin d) ℝ) : ‖matToL2 M‖ₑ = ‖M‖ₑ := rfl
private lemma eLpNorm_matToL2_comp {m d : ℕ} {α : Type*} {mα : MeasurableSpace α}
    (f : α → Matrix (Fin m) (Fin d) ℝ) (p : ℝ≥0∞) (μ : Measure α) :
    eLpNorm (fun a ↦ matToL2 (f a)) p μ = eLpNorm f p μ := by
  have hiff : AEStronglyMeasurable (fun a ↦ matToL2 (f a)) μ ↔ AEStronglyMeasurable f μ :=
    ⟨continuous_l2ToMat.comp_aestronglyMeasurable, continuous_matToL2.comp_aestronglyMeasurable⟩
  classical simp only [eLpNorm, hiff, eLpNormEssSup, eLpNorm', enorm_matToL2]
private lemma aemeasurable_enorm_matrix {m d : ℕ} {α : Type*} {mα : MeasurableSpace α}
    {μ : Measure α} {f : α → Matrix (Fin m) (Fin d) ℝ} (hf : AEStronglyMeasurable f μ) :
    AEMeasurable (fun a ↦ ‖f a‖ₑ) μ := (continuous_matToL2.comp_aestronglyMeasurable hf).eNorm
private lemma measurePreserving_coe_timeMeasure (T : ℝ≥0) :
    MeasurePreserving ((↑) : ℝ≥0 → ℝ) (timeMeasure T) (volume.restrict (Set.Ioc 0 (T : ℝ))) := by
  let me := NNReal.isClosedEmbedding_coe.measurableEmbedding
  refine ⟨NNReal.continuous_coe.measurable, ?_⟩; rw [timeMeasure_def,
    ← NNReal.comap_volume_restrict_Ioc T, me.map_comap,
    Measure.restrict_restrict me.measurableSet_range]
  exact congrArg _ (Set.inter_eq_right.mpr fun u hu ↦ ⟨u.toNNReal, Real.coe_toNNReal u hu.1.le⟩)
/-- Canonical strongly predictable representative of progressive `Φ` wrt `(ℱ, P)`. -/
def predictableVersion {Ω : Type*} {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℝ≥0 mΩ)
    (P : Measure Ω) (Φ : ℝ≥0 → Ω → ℝ) : ℝ≥0 → Ω → ℝ := by
  classical exact if h : IsStronglyProgressive ℱ Φ ∧ SFinite P then
    (have := h.2; h.1.exists_isStronglyPredictable_ae_prod P).choose else 0
/-- Definitional formula for `predictableVersion`. -/
theorem predictableVersion_def {Ω : Type*} {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℝ≥0 mΩ)
    (P : Measure Ω) (Φ : ℝ≥0 → Ω → ℝ) : predictableVersion ℱ P Φ = by
      classical exact if h : IsStronglyProgressive ℱ Φ ∧ SFinite P then
        (have := h.2; h.1.exists_isStronglyPredictable_ae_prod P).choose else 0 := rfl
/-- `predictableVersion ℱ P Φ` is always strongly predictable. -/
theorem isStronglyPredictable_predictableVersion {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (Φ : ℝ≥0 → Ω → ℝ) :
    IsStronglyPredictable ℱ (predictableVersion ℱ P Φ) := by
  classical rw [predictableVersion_def]; split_ifs with h
  · exact (have := h.2; h.1.exists_isStronglyPredictable_ae_prod P).choose_spec.1
  · exact stronglyMeasurable_const
/-- `predictableVersion ℱ P Φ` agrees `(timeMeasure T).prod P`-a.e. with progressive `Φ`. -/
theorem predictableVersion_ae_prod {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {P : Measure Ω} [hP : SFinite P] {Φ : ℝ≥0 → Ω → ℝ} (hΦ : IsStronglyProgressive ℱ Φ) (T : ℝ≥0) :
    Function.uncurry (predictableVersion ℱ P Φ) =ᵐ[(timeMeasure T).prod P] Function.uncurry Φ := by
  classical rw [predictableVersion_def]; split_ifs with h
  · exact (((measurePreserving_coe_timeMeasure T).prod
      (MeasurePreserving.id P)).quasiMeasurePreserving.ae_eq_comp
      ((h.1.exists_isStronglyPredictable_ae_prod P).choose_spec.2 T)).mono fun _ hp ↦ by
        simpa [Function.uncurry, Real.toNNReal_coe] using hp
  · exact (h ⟨hΦ, hP⟩).elim
/-- Explicit dimension-free Burkholder–Davis–Gundy constant `(bdgConst p) ^ (2 / p)` (`p ≥ 2`). -/
def sveBdgConst (p : ℝ) : ℝ := (bdgConst p) ^ (2 / p)
/-- Definitional formula for `sveBdgConst`. -/
theorem sveBdgConst_def (p : ℝ) : sveBdgConst p = (bdgConst p) ^ (2 / p) := rfl
/-- `sveBdgConst p` is strictly positive for every `p : ℝ`. -/
theorem sveBdgConst_pos (p : ℝ) : 0 < sveBdgConst p := Real.rpow_pos_of_pos (bdgConst_pos p) _
variable {m d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {W : Fin d → ℝ≥0 → Ω → ℝ}
/-- Progressive `m × d` matrix integrand domain with finite expected `L²` energy on all `[0, T]`. -/
def ProgIntegrable (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω)
    (Ψ : ℝ≥0 → Ω → Matrix (Fin m) (Fin d) ℝ) : Prop :=
  IsStronglyProgressive ℱ Ψ ∧ ∀ T : ℝ≥0, eLpNorm (Function.uncurry Ψ) 2 ((timeMeasure T).prod P) < ⊤
/-- Unfolding equivalence for `ProgIntegrable`. -/
@[simp, grind =] theorem progIntegrable_iff {Ψ : ℝ≥0 → Ω → Matrix (Fin m) (Fin d) ℝ} :
    ProgIntegrable ℱ P Ψ ↔ IsStronglyProgressive ℱ Ψ ∧
      ∀ T : ℝ≥0, eLpNorm (Function.uncurry Ψ) 2 ((timeMeasure T).prod P) < ⊤ := Iff.rfl
private lemma isStronglyProgressive_entry {Ψ : ℝ≥0 → Ω → Matrix (Fin m) (Fin d) ℝ}
    (hΨ : IsStronglyProgressive ℱ Ψ) (i : Fin m) (j : Fin d) :
    IsStronglyProgressive ℱ (fun u ω ↦ Ψ u ω i j) := fun T ↦
  (show Continuous fun M : Matrix (Fin m) (Fin d) ℝ ↦ M i j from
    (continuous_apply j).comp (continuous_apply i)).comp_stronglyMeasurable (hΨ T)
private lemma aestronglyMeasurable_uncurry_of_isStronglyProgressive {E : Type*} [TopologicalSpace E]
    (P : Measure Ω) {Ψ : ℝ≥0 → Ω → E} (hΨ : IsStronglyProgressive ℱ Ψ) (T : ℝ≥0) :
    AEStronglyMeasurable (Function.uncurry Ψ) ((timeMeasure T).prod P) :=
  (((hΨ T).mono (MeasurableSpace.prod_mono le_rfl (ℱ.le T))).comp_measurable
    (((measurable_fst.min measurable_const).subtype_mk (h := fun _ ↦ min_le_right _ _)).prodMk
      measurable_snd)).aestronglyMeasurable.congr <| (Measure.quasiMeasurePreserving_fst.ae
        (by rw [timeMeasure_def]; exact (ae_restrict_mem measurableSet_Ioc).mono fun _ u ↦ u.2)
          ).mono fun _ hp ↦ by simp [Function.uncurry, min_eq_left hp]
private lemma brownianIntegrable_predictableVersion_entry [SFinite P]
    {Ψ : ℝ≥0 → Ω → Matrix (Fin m) (Fin d) ℝ} (hΨ : ProgIntegrable ℱ P Ψ) (i : Fin m) (j : Fin d) :
    BrownianIntegrable ℱ P (predictableVersion ℱ P (fun u ω ↦ Ψ u ω i j)) := by
  have hpred := isStronglyPredictable_predictableVersion ℱ P (fun u ω ↦ Ψ u ω i j)
  refine ⟨hpred, fun T ↦ ?_⟩; rw [memLp_iff, NNReal.comap_volume_restrict_Ioc T, ← timeMeasure_def]
  refine (eLpNorm_mono_ae (hpred.mono ℱ.predictable_le_prod).aestronglyMeasurable <|
    (predictableVersion_ae_prod (isStronglyProgressive_entry hΨ.1 i j) T).mono fun p hp ↦ by
      rw [hp]; exact Matrix.norm_apply_le_frobenius_norm (Ψ p.1 p.2) i j).trans_lt (hΨ.2 T)
/-- Progressive multidimensional Itô integral `∫_0^t Ψ_u dW_u` in `EuclideanSpace ℝ (Fin m)`. -/
def progMultiIto (hW : IsFilteredIndepPreBrownian ℱ W P)
    (Ψ : ℝ≥0 → Ω → Matrix (Fin m) (Fin d) ℝ) (t : ℝ≥0) (ω : Ω) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 fun i ↦
    indepMultiIto hW (fun j ↦ predictableVersion ℱ P (fun u ω' ↦ Ψ u ω' i j)) t ω
/-- Definitional formula for `progMultiIto`. -/
theorem progMultiIto_def (hW : IsFilteredIndepPreBrownian ℱ W P)
    (Ψ : ℝ≥0 → Ω → Matrix (Fin m) (Fin d) ℝ) : progMultiIto hW Ψ = fun t ω ↦ WithLp.toLp 2 fun i ↦
      indepMultiIto hW (fun j ↦ predictableVersion ℱ P (fun u ω' ↦ Ψ u ω' i j)) t ω := rfl
/-- Coordinatewise evaluation formula for `progMultiIto`. -/
@[simp, grind =] theorem progMultiIto_apply (hW : IsFilteredIndepPreBrownian ℱ W P)
    (Ψ : ℝ≥0 → Ω → Matrix (Fin m) (Fin d) ℝ) (t : ℝ≥0) (ω : Ω) (i : Fin m) : progMultiIto hW Ψ t ω i
      = indepMultiIto hW (fun j ↦ predictableVersion ℱ P (fun u ω' ↦ Ψ u ω' i j)) t ω := rfl
/-- `progMultiIto hW Ψ` is strongly adapted to `ℱ` when `Ψ` is `ProgIntegrable`. -/
theorem stronglyAdapted_progMultiIto (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun r ↦ W j r ω)) {Ψ : ℝ≥0 → Ω → Matrix (Fin m) (Fin d) ℝ}
    (hΨ : ProgIntegrable ℱ P Ψ) : StronglyAdapted ℱ (progMultiIto hW Ψ) := by
  have := hW.isProbabilityMeasure; intro t; let _ : MeasurableSpace Ω := ℱ t
  exact (PiLp.continuous_toLp 2 _).comp_stronglyMeasurable (measurable_pi_iff.mpr fun i ↦
    ((hW.isStronglyPredictable_indepMultiIto hc fun j ↦
      brownianIntegrable_predictableVersion_entry hΨ i j).stronglyAdapted t).measurable
      ).stronglyMeasurable
/-- Progressive Volterra stochastic integral `∫_s^t K(t, u) Z_u dW_u` on `(s, t]` (`0 ≤ s ≤ t`). -/
def volterraStochIntegralOn (hW : IsFilteredIndepPreBrownian ℱ W P) (K : ℝ → ℝ → ℝ)
    (Z : ℝ≥0 → Ω → Matrix (Fin m) (Fin d) ℝ) (s t : ℝ) (ω : Ω) : EuclideanSpace ℝ (Fin m) :=
  if 0 ≤ s ∧ s ≤ t then progMultiIto hW
    (fun u ω' ↦ if (u : ℝ) ∈ Set.Ioc s t then K t (u : ℝ) • Z u ω' else 0) t.toNNReal ω else 0
/-- Function-level definitional formula for `volterraStochIntegralOn`. -/
theorem volterraStochIntegralOn_def (hW : IsFilteredIndepPreBrownian ℱ W P) (K : ℝ → ℝ → ℝ)
    (Z : ℝ≥0 → Ω → Matrix (Fin m) (Fin d) ℝ) (s t : ℝ) : volterraStochIntegralOn hW K Z s t =
      fun ω ↦ if 0 ≤ s ∧ s ≤ t then progMultiIto hW (fun u ω' ↦
        if (u : ℝ) ∈ Set.Ioc s t then K t (u : ℝ) • Z u ω' else 0) t.toNNReal ω else 0 := rfl
/-- Pointwise evaluation formula for `volterraStochIntegralOn`. -/
@[simp, grind =] theorem volterraStochIntegralOn_apply (hW : IsFilteredIndepPreBrownian ℱ W P)
    (K : ℝ → ℝ → ℝ) (Z : ℝ≥0 → Ω → Matrix (Fin m) (Fin d) ℝ) (s t : ℝ) (ω : Ω) :
    volterraStochIntegralOn hW K Z s t ω = if 0 ≤ s ∧ s ≤ t then progMultiIto hW (fun u ω' ↦
      if (u : ℝ) ∈ Set.Ioc s t then K t (u : ℝ) • Z u ω' else 0) t.toNNReal ω else 0 := rfl
/-- Progressive Volterra stochastic integral `∫_0^t K(t, u) Z_u dW_u` for `t : ℝ≥0`. -/
def volterraStochIntegral (hW : IsFilteredIndepPreBrownian ℱ W P) (K : ℝ → ℝ → ℝ)
    (Z : ℝ≥0 → Ω → Matrix (Fin m) (Fin d) ℝ) (t : ℝ≥0) (ω : Ω) : EuclideanSpace ℝ (Fin m) :=
  volterraStochIntegralOn hW K Z 0 (t : ℝ) ω
/-- Function-level definitional formula for `volterraStochIntegral`. -/
theorem volterraStochIntegral_def (hW : IsFilteredIndepPreBrownian ℱ W P) (K : ℝ → ℝ → ℝ)
    (Z : ℝ≥0 → Ω → Matrix (Fin m) (Fin d) ℝ) (t : ℝ≥0) :
    volterraStochIntegral hW K Z t = volterraStochIntegralOn hW K Z 0 (t : ℝ) := rfl
/-- Pointwise evaluation formula for `volterraStochIntegral`. -/
@[simp, grind =] theorem volterraStochIntegral_apply (hW : IsFilteredIndepPreBrownian ℱ W P)
    (K : ℝ → ℝ → ℝ) (Z : ℝ≥0 → Ω → Matrix (Fin m) (Fin d) ℝ) (t : ℝ≥0) (ω : Ω) :
    volterraStochIntegral hW K Z t ω = volterraStochIntegralOn hW K Z 0 (t : ℝ) ω := rfl
/-- Integrability domain on `(s, t]` ensuring the Volterra integrand is `ProgIntegrable`. -/
def VolterraStochIntegrable (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (K : ℝ → ℝ → ℝ)
    (Z : ℝ≥0 → Ω → Matrix (Fin m) (Fin d) ℝ) (s t : ℝ) : Prop := Measurable (K t) ∧
  IsStronglyProgressive ℱ Z ∧
    ∫⁻ u in Set.Ioo s t, ENNReal.ofReal (|K t u| ^ 2) * eLpNorm (Z u.toNNReal) 2 P ^ 2 < ⊤
/-- Unfolding equivalence for `VolterraStochIntegrable`. -/
@[simp, grind =] theorem volterraStochIntegrable_iff {K : ℝ → ℝ → ℝ}
    {Z : ℝ≥0 → Ω → Matrix (Fin m) (Fin d) ℝ} {s t : ℝ} : VolterraStochIntegrable ℱ P K Z s t ↔
      Measurable (K t) ∧ IsStronglyProgressive ℱ Z ∧ ∫⁻ u in Set.Ioo s t,
        ENNReal.ofReal (|K t u| ^ 2) * eLpNorm (Z u.toNNReal) 2 P ^ 2 < ⊤ := Iff.rfl
private lemma lintegral_eLpNorm_sq_volterraIntegrand_le {K : ℝ → ℝ → ℝ}
    {Z : ℝ≥0 → Ω → Matrix (Fin m) (Fin d) ℝ} {s t : ℝ} {q : ℝ≥0∞} (hs : 0 ≤ s) (hst : s ≤ t)
    (T : ℝ≥0) : ∫⁻ u, eLpNorm (fun ω ↦ if (u : ℝ) ∈ Set.Ioc s t then K t (u : ℝ) • Z u ω else 0)
      q P ^ (2 : ℝ) ∂timeMeasure T ≤
      ∫⁻ u in Set.Ioo s t, ENNReal.ofReal (|K t u| ^ 2) * eLpNorm (Z u.toNNReal) q P ^ (2 : ℝ) := by
  let F (r : ℝ) : ℝ≥0∞ := ENNReal.ofReal (|K t r| ^ 2) * eLpNorm (Z r.toNNReal) q P ^ (2 : ℝ)
  have hpt (u : ℝ≥0) : eLpNorm (fun ω ↦ if (u : ℝ) ∈ Set.Ioc s t then K t (u : ℝ) • Z u ω else 0)
      q P ^ (2 : ℝ) ≤ (Set.Ioc s t).indicator F (u : ℝ) := by
    by_cases hust : (u : ℝ) ∈ Set.Ioc s t
    · rw [show (fun ω ↦ if (u : ℝ) ∈ Set.Ioc s t then K t (u : ℝ) • Z u ω else 0) =
          K t (u : ℝ) • Z u by ext ω; simp [hust], Set.indicator_of_mem hust]; dsimp only [F]
      rw [Real.toNNReal_coe, ← eLpNorm_matToL2_comp, ← eLpNorm_matToL2_comp (Z u), show (fun a ↦
        matToL2 ((K t (u : ℝ) • Z u) a)) = K t (u : ℝ) • fun a ↦ matToL2 (Z u a) from rfl]
      exact (ENNReal.rpow_le_rpow eLpNorm_const_smul_le zero_le_two).trans_eq
        (by rw [ENNReal.mul_rpow_of_nonneg _ _ zero_le_two, Real.eNorm_eq_ofReal_abs,
          ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) zero_le_two, Real.rpow_two])
    · rw [show (fun w ↦ if (u : ℝ) ∈ Ioc s t then K t (u : ℝ) • Z u w else 0) = 0 by
        ext; simp [hust], ← eLpNorm_matToL2_comp,
        show (fun a ↦ matToL2 ((0 : Ω → Matrix _ _ ℝ) a)) = 0 from rfl, eLpNorm_zero,
        ENNReal.zero_rpow_of_pos zero_lt_two]; exact zero_le
  have hsub : timeMeasure T ≤ timeMeasure (max T t.toNNReal) := by
    rw [timeMeasure_def, timeMeasure_def]
    exact Measure.restrict_mono_set _ (Ioc_subset_Ioc_right (le_max_left _ _))
  refine ((lintegral_mono hpt).trans (lintegral_mono' hsub le_rfl)).trans ?_
  rw [← NNReal.isClosedEmbedding_coe.measurableEmbedding.lintegral_map,
    (measurePreserving_coe_timeMeasure (max T t.toNNReal)).map_eq, NNReal.coe_max,
    Real.coe_toNNReal t (hs.trans hst)]
  exact (lintegral_mono' Measure.restrict_le_self le_rfl).trans_eq
    (by rw [lintegral_indicator measurableSet_Ioc, Measure.restrict_congr_set Ioo_ae_eq_Ioc])
private lemma progIntegrable_volterraIntegrand [SFinite P] {K : ℝ → ℝ → ℝ}
    {Z : ℝ≥0 → Ω → Matrix (Fin m) (Fin d) ℝ} {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (hInt : VolterraStochIntegrable ℱ P K Z s t) : ProgIntegrable ℱ P
      (fun u ω ↦ if (u : ℝ) ∈ Set.Ioc s t then K t (u : ℝ) • Z u ω else 0) := by
  let Ψ (u : ℝ≥0) (ω : Ω) := if (u : ℝ) ∈ Set.Ioc s t then K t (u : ℝ) • Z u ω else 0
  have hprog : IsStronglyProgressive ℱ Ψ := fun T ↦ by
    let _ : MeasurableSpace (Set.Iic T × Ω) := MeasurableSpace.prod inferInstance (ℱ T)
    have hcoe : Measurable fun p : Set.Iic T × Ω ↦ (p.1.1 : ℝ) :=
      NNReal.continuous_coe.measurable.comp (measurable_subtype_coe.comp measurable_fst)
    exact StronglyMeasurable.ite (hcoe measurableSet_Ioc)
      ((hInt.1.comp hcoe).stronglyMeasurable.smul (hInt.2.1 T)) stronglyMeasurable_const
  refine ⟨hprog, fun T ↦ ?_⟩
  have hΨ_m := aestronglyMeasurable_uncurry_of_isStronglyProgressive P hprog T
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hΨ_m,
    ENNReal.toReal_ofNat]; refine ENNReal.rpow_lt_top_of_nonneg (by positivity) ?_
  rw [lintegral_prod _ ((aemeasurable_enorm_matrix hΨ_m).pow_const 2),
    lintegral_congr_ae (g := fun u ↦ eLpNorm (Ψ u) 2 P ^ (2 : ℝ))
      (hΨ_m.prodMk_left.mono fun u (hu : AEStronglyMeasurable (Ψ u) P) ↦ by
        dsimp only; rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hu,
          ENNReal.toReal_ofNat, ← ENNReal.rpow_mul, one_div_mul_cancel two_ne_zero,
          ENNReal.rpow_one]; rfl)]
  exact ((lintegral_eLpNorm_sq_volterraIntegrand_le hs hst T).trans_lt
    (by simpa only [ENNReal.rpow_two] using hInt.2.2)).ne
/-- `ℱ t.toNNReal`-strong measurability of `volterraStochIntegralOn hW K Z s t`. -/
theorem stronglyMeasurable_volterraStochIntegralOn (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun r ↦ W j r ω)) {K : ℝ → ℝ → ℝ}
    {Z : ℝ≥0 → Ω → Matrix (Fin m) (Fin d) ℝ} {s t : ℝ}
    (hInt : 0 ≤ s → s ≤ t → VolterraStochIntegrable ℱ P K Z s t) :
    StronglyMeasurable[ℱ t.toNNReal] (volterraStochIntegralOn hW K Z s t) := by
  have := hW.isProbabilityMeasure; by_cases h : 0 ≤ s ∧ s ≤ t
  · simpa only [volterraStochIntegralOn_def, h, and_self, ↓reduceIte] using
      stronglyAdapted_progMultiIto hW hc
        (progIntegrable_volterraIntegrand h.1 h.2 (hInt h.1 h.2)) t.toNNReal
  · rw [show volterraStochIntegralOn hW K Z s t = 0 by ext; simp [volterraStochIntegralOn_apply, h]]
    exact stronglyMeasurable_const
/-- `volterraStochIntegral hW K Z` is strongly adapted to `ℱ`. -/
theorem stronglyAdapted_volterraStochIntegral (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun r ↦ W j r ω)) {K : ℝ → ℝ → ℝ}
    {Z : ℝ≥0 → Ω → Matrix (Fin m) (Fin d) ℝ}
    (hInt : ∀ t : ℝ≥0, VolterraStochIntegrable ℱ P K Z 0 (t : ℝ)) :
    StronglyAdapted ℱ (volterraStochIntegral hW K Z) := fun t ↦ by
  have h := stronglyMeasurable_volterraStochIntegralOn hW hc (s := 0) (t := (t : ℝ)) fun _ _ ↦
    hInt t
  rwa [Real.toNNReal_coe, ← volterraStochIntegral_def] at h
private lemma progIntegrable_linear (a b : ℝ) {Ψ₁ Ψ₂ : ℝ≥0 → Ω → Matrix (Fin m) (Fin d) ℝ}
    (h₁ : ProgIntegrable ℱ P Ψ₁) (h₂ : ProgIntegrable ℱ P Ψ₂) :
    ProgIntegrable ℱ P (fun u ω ↦ a • Ψ₁ u ω + b • Ψ₂ u ω) := by
  refine ⟨fun T ↦ ((h₁.1 T).const_smul a).add ((h₂.1 T).const_smul b), fun T ↦ ?_⟩
  have hsm (c : ℝ) {Ψ : ℝ≥0 → Ω → Matrix (Fin m) (Fin d) ℝ} (h : ProgIntegrable ℱ P Ψ) :
      eLpNorm (c • fun q ↦ matToL2 (Function.uncurry Ψ q)) 2 ((timeMeasure T).prod P) < ⊤ :=
    eLpNorm_const_smul_le.trans_lt (ENNReal.mul_lt_top (by simp)
      ((eLpNorm_matToL2_comp _ _ _).trans_lt (h.2 T)))
  rw [← eLpNorm_matToL2_comp, show (fun q ↦ matToL2 (Function.uncurry _ q)) =
    a • (fun q ↦ matToL2 (Function.uncurry Ψ₁ q)) + b • fun q ↦ matToL2 (Function.uncurry Ψ₂ q)
      from rfl]
  exact (eLpNorm_add_le one_le_two).trans_lt (ENNReal.add_lt_top.mpr ⟨hsm a h₁, hsm b h₂⟩)
private lemma progMultiIto_linear_stop_congr_ae_eq (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun r ↦ W j r ω)) (a b : ℝ)
    {Ψ₀ Ψ₁ Ψ₂ : ℝ≥0 → Ω → Matrix (Fin m) (Fin d) ℝ} (h₀ : ProgIntegrable ℱ P Ψ₀)
    (h₁ : ProgIntegrable ℱ P Ψ₁) (h₂ : ProgIntegrable ℱ P Ψ₂) {s t : ℝ≥0} (hst : s ≤ t)
    (heq : ∀ T : ℝ≥0, Function.uncurry Ψ₀ =ᵐ[(timeMeasure T).prod P]
      Function.uncurry (fun u ω ↦ a • Ψ₁ u ω + b • Ψ₂ u ω))
    (hsupp₁ : ∀ u : ℝ≥0, s < u → ∀ ω, Ψ₁ u ω = 0) :
    progMultiIto hW Ψ₀ t =ᵐ[P] fun ω ↦ a • progMultiIto hW Ψ₁ s ω + b • progMultiIto hW Ψ₂ t ω := by
  have := hW.isProbabilityMeasure; let hWj (j : Fin d) := hW.coord_isFilteredPreBrownianReal j
  let pv (Ψ : ℝ≥0 → Ω → Matrix (Fin m) (Fin d) ℝ) (i : Fin m) (j : Fin d) :=
    predictableVersion ℱ P (fun u ω' ↦ Ψ u ω' i j)
  have hcoord (i : Fin m) (j : Fin d) : ∀ᵐ ω ∂P, (hWj j).itoIntegral (pv Ψ₀ i j) t ω =
      a * (hWj j).itoIntegral (pv Ψ₁ i j) s ω + b * (hWj j).itoIntegral (pv Ψ₂ i j) t ω := by
    have hBI₀ := brownianIntegrable_predictableVersion_entry h₀ i j
    have hBI₁ := brownianIntegrable_predictableVersion_entry h₁ i j
    have hBI₂ := brownianIntegrable_predictableVersion_entry h₂ i j
    have hT_eq (T : ℝ≥0) : Function.uncurry (pv Ψ₀ i j) =ᵐ[(timeMeasure T).prod P]
        Function.uncurry (fun u ω ↦ a * (if u ≤ s then pv Ψ₁ i j u ω else 0) +
          b * pv Ψ₂ i j u ω) := by
      filter_upwards [predictableVersion_ae_prod (isStronglyProgressive_entry h₀.1 i j) T, heq T,
        predictableVersion_ae_prod (isStronglyProgressive_entry h₁.1 i j) T,
        predictableVersion_ae_prod (isStronglyProgressive_entry h₂.1 i j) T] with p hg0 h012 hg1 hg2
      dsimp only [Function.uncurry, pv] at hg0 h012 hg1 hg2 ⊢
      rw [hg0, congrFun (congrFun h012 i) j, hg2]; by_cases hps : p.1 ≤ s
      · simp [hps, hg1, Matrix.add_apply, Matrix.smul_apply]
      · simp [hps, hsupp₁ p.1 (lt_of_not_ge hps) p.2, Matrix.add_apply, Matrix.smul_apply]
    filter_upwards [((hWj j).itoIntegral_congr_indist (hc j) hBI₀
      (((hBI₁.ite_le_const s).const_mul a).add (hBI₂.const_mul b)).isStronglyPredictable
      hT_eq).ae_eq_eval t, ((hWj j).itoIntegral_add_indist (hc j)
        ((hBI₁.ite_le_const s).const_mul a) (hBI₂.const_mul b)).ae_eq_eval t,
      ((hWj j).itoIntegral_const_mul_indist (hc j) (hBI₁.ite_le_const s) a).ae_eq_eval t,
      ((hWj j).itoIntegral_indicator_Iic_indist (hc j) hBI₁ s).ae_eq_eval t,
      ((hWj j).itoIntegral_const_mul_indist (hc j) hBI₂ b).ae_eq_eval t] with ω hc0 hadd hma his hmb
    simp only [Pi.add_apply] at hadd; exact hc0.trans <| hadd.trans <| by
      rw [hma, hmb, show (hWj j).itoIntegral (fun u ω' ↦ if u ≤ s then pv Ψ₁ i j u ω' else 0) t ω =
        (hWj j).itoIntegral (pv Ψ₁ i j) s ω by simpa [min_eq_right hst] using his]
  filter_upwards [ae_all_iff.mpr fun i ↦ ae_all_iff.mpr (hcoord i)] with ω hω
  ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, progMultiIto_apply,
    indepMultiIto_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ hω i j
/-- `volterraStochIntegral hW K Z 0` vanishes `P`-almost surely. -/
theorem volterraStochIntegral_zero_ae_eq (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun r ↦ W j r ω)) (K : ℝ → ℝ → ℝ)
    (Z : ℝ≥0 → Ω → Matrix (Fin m) (Fin d) ℝ) (hK0 : Measurable (K 0))
    (hZ : IsStronglyProgressive ℱ Z) : volterraStochIntegral hW K Z 0 =ᵐ[P] 0 := by
  have := hW.isProbabilityMeasure
  have hΨ := progIntegrable_volterraIntegrand le_rfl le_rfl (P := P) ⟨hK0, hZ, by simp⟩
  filter_upwards [ae_all_iff.mpr fun i : Fin m ↦ hW.indepMultiIto_zero_time_ae_eq hc fun j ↦
    brownianIntegrable_predictableVersion_entry hΨ i j] with ω hω
  ext i; simpa [volterraStochIntegral_apply, volterraStochIntegralOn_apply] using hω i
/-- Splitting `volterraStochIntegralOn hW K Z 0 t` at `s ∈ [0, t]` into `(0, s]` and `(s, t]`. -/
theorem volterraStochIntegralOn_split_ae_eq (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun r ↦ W j r ω)) {K : ℝ → ℝ → ℝ}
    {Z : ℝ≥0 → Ω → Matrix (Fin m) (Fin d) ℝ} {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (hInt : VolterraStochIntegrable ℱ P K Z 0 t) : volterraStochIntegralOn hW K Z 0 t =ᵐ[P]
      volterraStochIntegralOn hW (fun _ u ↦ K t u) Z 0 s + volterraStochIntegralOn hW K Z s t := by
  have := hW.isProbabilityMeasure
  have h₀ := progIntegrable_volterraIntegrand le_rfl (hs.trans hst) hInt
  have h₁ := progIntegrable_volterraIntegrand le_rfl hs (K := fun _ u ↦ K t u)
    ⟨hInt.1, hInt.2.1, (lintegral_mono_set (Set.Ioo_subset_Ioo_right hst)).trans_lt hInt.2.2⟩
  have h₂ := progIntegrable_volterraIntegrand hs hst
    ⟨hInt.1, hInt.2.1, (lintegral_mono_set (Set.Ioo_subset_Ioo_left hs)).trans_lt hInt.2.2⟩
  filter_upwards [progMultiIto_linear_stop_congr_ae_eq hW hc 1 1 h₀ h₁ h₂
    (Real.toNNReal_le_toNNReal hst) (fun _ ↦ .of_forall fun p ↦ by
      simp only [Function.uncurry, one_smul, Set.mem_Ioc]; by_cases hu0 : 0 < (p.1 : ℝ)
      · by_cases hus : (p.1 : ℝ) ≤ s
        · simp [hu0, hus, hus.trans hst, not_lt.mpr hus]
        · by_cases hut : (p.1 : ℝ) ≤ t <;> simp [hu0, hus, lt_of_not_ge hus, hut]
      · simp [hu0, show ¬ s < (p.1 : ℝ) by linarith]) fun u hu _ ↦ by
      simp [Set.mem_Ioc, not_le_of_gt ((Real.coe_toNNReal s hs).symm.trans_lt
        (NNReal.coe_lt_coe.2 hu))]] with ω hω
  simpa [volterraStochIntegralOn_apply, hs, hst, hs.trans hst] using hω
private lemma volterraStochIntegralOn_linear_ae_eq (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun r ↦ W j r ω)) (a b : ℝ)
    {K₁ K₂ K₃ : ℝ → ℝ → ℝ} {Z₁ Z₂ Z₃ : ℝ≥0 → Ω → Matrix (Fin m) (Fin d) ℝ} {s t : ℝ}
    (h₁ : VolterraStochIntegrable ℱ P K₁ Z₁ s t) (h₂ : VolterraStochIntegrable ℱ P K₂ Z₂ s t)
    (hpt : ∀ (u : ℝ≥0) (ω : Ω), (u : ℝ) ∈ Set.Ioc s t →
      K₃ t (u : ℝ) • Z₃ u ω = a • (K₁ t (u : ℝ) • Z₁ u ω) + b • (K₂ t (u : ℝ) • Z₂ u ω)) :
    volterraStochIntegralOn hW K₃ Z₃ s t =ᵐ[P]
      a • volterraStochIntegralOn hW K₁ Z₁ s t + b • volterraStochIntegralOn hW K₂ Z₂ s t := by
  have := hW.isProbabilityMeasure; by_cases h : 0 ≤ s ∧ s ≤ t
  · let Ψ₁ (u : ℝ≥0) (ω : Ω) := if (u : ℝ) ∈ Set.Ioc s t then K₁ t (u : ℝ) • Z₁ u ω else 0
    let Ψ₂ (u : ℝ≥0) (ω : Ω) := if (u : ℝ) ∈ Set.Ioc s t then K₂ t (u : ℝ) • Z₂ u ω else 0
    have h₁' := progIntegrable_volterraIntegrand h.1 h.2 h₁
    have h₂' := progIntegrable_volterraIntegrand h.1 h.2 h₂
    have heq : (fun (u : ℝ≥0) ω ↦ if (u : ℝ) ∈ Set.Ioc s t then K₃ t (u : ℝ) • Z₃ u ω else 0) =
        fun u ω ↦ a • Ψ₁ u ω + b • Ψ₂ u ω := by
      funext u ω; by_cases hu : (u : ℝ) ∈ Set.Ioc s t
      · simpa only [Ψ₁, Ψ₂, hu, ↓reduceIte] using hpt u ω hu
      · simp only [Ψ₁, Ψ₂, hu, ↓reduceIte, smul_zero, add_zero]
    filter_upwards [progMultiIto_linear_stop_congr_ae_eq hW hc a b
      (progIntegrable_linear a b h₁' h₂') h₁' h₂' le_rfl (fun _ ↦ EventuallyEq.rfl) fun u hu _ ↦ by
        simp [Set.mem_Ioc, not_le_of_gt ((Real.coe_toNNReal t (h.1.trans h.2)).symm.trans_lt
          (NNReal.coe_lt_coe.2 hu))]] with ω hlin
    simpa only [volterraStochIntegralOn_apply, h, and_self, ↓reduceIte, Pi.add_apply,
      Pi.smul_apply, heq] using hlin
  · exact .of_forall fun ω ↦ by simp [volterraStochIntegralOn_apply, h]
/-- Kernel addition linearity (`K₁ + K₂`) of `volterraStochIntegralOn` (`P`-a.e.). -/
theorem volterraStochIntegralOn_add_kernel_ae_eq (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun r ↦ W j r ω)) {K₁ K₂ : ℝ → ℝ → ℝ}
    {Z : ℝ≥0 → Ω → Matrix (Fin m) (Fin d) ℝ} {s t : ℝ} (h₁ : VolterraStochIntegrable ℱ P K₁ Z s t)
    (h₂ : VolterraStochIntegrable ℱ P K₂ Z s t) :
    volterraStochIntegralOn hW (fun r u ↦ K₁ r u + K₂ r u) Z s t =ᵐ[P]
      volterraStochIntegralOn hW K₁ Z s t + volterraStochIntegralOn hW K₂ Z s t := by
  simpa only [one_smul] using volterraStochIntegralOn_linear_ae_eq hW hc 1 1 h₁ h₂
    fun _ _ _ ↦ by simp [add_smul]
/-- Kernel subtraction linearity (`K₁ - K₂`) of `volterraStochIntegralOn` (`P`-a.e.). -/
theorem volterraStochIntegralOn_sub_kernel_ae_eq (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun r ↦ W j r ω)) {K₁ K₂ : ℝ → ℝ → ℝ}
    {Z : ℝ≥0 → Ω → Matrix (Fin m) (Fin d) ℝ} {s t : ℝ} (h₁ : VolterraStochIntegrable ℱ P K₁ Z s t)
    (h₂ : VolterraStochIntegrable ℱ P K₂ Z s t) :
    volterraStochIntegralOn hW (fun r u ↦ K₁ r u - K₂ r u) Z s t =ᵐ[P]
      volterraStochIntegralOn hW K₁ Z s t - volterraStochIntegralOn hW K₂ Z s t := by
  simpa only [one_smul, neg_one_smul, ← sub_eq_add_neg] using volterraStochIntegralOn_linear_ae_eq
    hW hc 1 (-1) h₁ h₂ fun _ _ _ ↦ by rw [sub_smul, one_smul, neg_one_smul, sub_eq_add_neg]
/-- Increment decomposition `∫_0^t K(t,u)Z_u dW_u - ∫_0^s K(s,u)Z_u dW_u` (`0 ≤ s ≤ t`). -/
theorem volterraStochIntegral_sub_ae_eq (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun r ↦ W j r ω)) {K : ℝ → ℝ → ℝ}
    {Z : ℝ≥0 → Ω → Matrix (Fin m) (Fin d) ℝ} {s t : ℝ≥0} (hst : s ≤ t)
    (hInt_s : VolterraStochIntegrable ℱ P K Z 0 (s : ℝ))
    (hInt_t : VolterraStochIntegrable ℱ P K Z 0 (t : ℝ)) :
    volterraStochIntegral hW K Z t - volterraStochIntegral hW K Z s =ᵐ[P]
      volterraStochIntegralOn hW K Z (s : ℝ) (t : ℝ) +
        volterraStochIntegralOn hW (fun _ u ↦ K (t : ℝ) u - K (s : ℝ) u) Z 0 (s : ℝ) := by
  have hst' : (s : ℝ) ≤ (t : ℝ) := NNReal.coe_le_coe.mpr hst
  filter_upwards [volterraStochIntegralOn_split_ae_eq hW hc s.coe_nonneg hst' hInt_t,
    volterraStochIntegralOn_sub_kernel_ae_eq hW hc (K₁ := fun _ u ↦ K (t : ℝ) u) (s := 0)
      ⟨hInt_t.1, hInt_t.2.1, (lintegral_mono_set (Set.Ioo_subset_Ioo_right hst')).trans_lt
        hInt_t.2.2⟩ (K₂ := fun _ u ↦ K (s : ℝ) u) hInt_s] with ω hsp hker
  simp only [volterraStochIntegral_apply, Pi.sub_apply, Pi.add_apply] at hsp hker ⊢
  rw [hsp, hker, show volterraStochIntegralOn hW (fun _ u ↦ K (s : ℝ) u) Z 0 (s : ℝ) ω =
      volterraStochIntegralOn hW K Z 0 (s : ℝ) ω by simp [volterraStochIntegralOn_apply],
    add_comm (volterraStochIntegralOn hW _ Z 0 (s : ℝ) ω), add_sub_assoc]
/-- Integrand subtraction linearity (`Z₁ - Z₂`) of `volterraStochIntegralOn` (`P`-a.e.). -/
theorem volterraStochIntegralOn_sub_integrand_ae_eq (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun r ↦ W j r ω)) {K : ℝ → ℝ → ℝ}
    {Z₁ Z₂ : ℝ≥0 → Ω → Matrix (Fin m) (Fin d) ℝ} {s t : ℝ}
    (h₁ : VolterraStochIntegrable ℱ P K Z₁ s t) (h₂ : VolterraStochIntegrable ℱ P K Z₂ s t) :
    volterraStochIntegralOn hW K (Z₁ - Z₂) s t =ᵐ[P]
      volterraStochIntegralOn hW K Z₁ s t - volterraStochIntegralOn hW K Z₂ s t := by
  simpa only [one_smul, neg_one_smul, ← sub_eq_add_neg] using
    volterraStochIntegralOn_linear_ae_eq hW hc 1 (-1) h₁ h₂ fun _ _ _ ↦ by
      rw [Pi.sub_apply, Pi.sub_apply, smul_sub, one_smul, neg_one_smul, sub_eq_add_neg]
/-- `(timeMeasure t.toNNReal).prod P`-almost-everywhere congruence of `volterraStochIntegralOn`. -/
theorem volterraStochIntegralOn_congr_ae (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun r ↦ W j r ω)) {K : ℝ → ℝ → ℝ}
    {Z₁ Z₂ : ℝ≥0 → Ω → Matrix (Fin m) (Fin d) ℝ} {s t : ℝ}
    (h₁ : VolterraStochIntegrable ℱ P K Z₁ s t) (h₂ : VolterraStochIntegrable ℱ P K Z₂ s t)
    (heq : Function.uncurry Z₁ =ᵐ[(timeMeasure t.toNNReal).prod P] Function.uncurry Z₂) :
    volterraStochIntegralOn hW K Z₁ s t =ᵐ[P] volterraStochIntegralOn hW K Z₂ s t := by
  have := hW.isProbabilityMeasure; by_cases h : 0 ≤ s ∧ s ≤ t
  · have h₂' := progIntegrable_volterraIntegrand h.1 h.2 h₂
    filter_upwards [progMultiIto_linear_stop_congr_ae_eq hW hc 0 1
      (progIntegrable_volterraIntegrand h.1 h.2 h₁) h₂' h₂' le_rfl (fun T ↦ by
        have htm : timeMeasure (min t.toNNReal T) ≤ timeMeasure t.toNNReal := by
          rw [timeMeasure_def, timeMeasure_def]
          exact Measure.restrict_mono_set _ (Set.Ioc_subset_Ioc_right (min_le_left _ _))
        have hae := heq.filter_mono (ae_mono (Measure.prod_mono htm le_rfl))
        rw [← timeMeasure_restrict T t.toNNReal, Measure.restrict_prod_eq_prod_univ] at hae
        filter_upwards [(ae_restrict_iff' (measurableSet_Ioc.prod .univ)).mp hae] with p hp
        by_cases hpt : (p.1 : ℝ) ∈ Set.Ioc s t
        · have hz := hp ⟨⟨by exact_mod_cast h.1.trans_lt hpt.1,
            (Real.le_toNNReal_iff_coe_le (h.1.trans h.2)).mpr hpt.2⟩, trivial⟩
          dsimp only [Function.uncurry] at hz; simp [Function.uncurry, hpt, hz]
        · simp [Function.uncurry, hpt]) fun u hu _ ↦ by
        simp [Set.mem_Ioc, not_le_of_gt ((Real.coe_toNNReal t (h.1.trans h.2)).symm.trans_lt
          (NNReal.coe_lt_coe.2 hu))]] with ω hω
    simpa [volterraStochIntegralOn_apply, h] using hω
  · exact .of_forall fun ω ↦ by simp [volterraStochIntegralOn_apply, h]
/-- `(timeMeasure t).prod P`-almost-everywhere congruence of `volterraStochIntegral`. -/
theorem volterraStochIntegral_congr_ae (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun r ↦ W j r ω)) {K : ℝ → ℝ → ℝ}
    {Z₁ Z₂ : ℝ≥0 → Ω → Matrix (Fin m) (Fin d) ℝ} {t : ℝ≥0}
    (h₁ : VolterraStochIntegrable ℱ P K Z₁ 0 (t : ℝ))
    (h₂ : VolterraStochIntegrable ℱ P K Z₂ 0 (t : ℝ))
    (heq : Function.uncurry Z₁ =ᵐ[(timeMeasure t).prod P] Function.uncurry Z₂) :
    volterraStochIntegral hW K Z₁ t =ᵐ[P] volterraStochIntegral hW K Z₂ t :=
  volterraStochIntegralOn_congr_ae hW hc h₁ h₂ (by rwa [Real.toNNReal_coe])
private lemma martingale_ambientNullAugmentation_of_ae_eq [IsFiniteMeasure P] {X Y : ℝ≥0 → Ω → ℝ}
    (hX : Martingale X ℱ P) (hY_sa : StronglyAdapted (ℱ.ambientNullAugmentation P) Y)
    (hXY : ∀ t, Y t =ᵐ[P] X t) : Martingale Y (ℱ.ambientNullAugmentation P) P := by
  have hYi (t : ℝ≥0) : Integrable (Y t) P := (hX.integrable t).congr (hXY t).symm
  refine ⟨hY_sa, fun s t hst ↦ (ae_eq_condExp_of_forall_setIntegral_eq
    ((ℱ.ambientNullAugmentation P).le s) (hYi t) (fun _ _ _ ↦ (hYi s).integrableOn)
    (fun E hE _ ↦ ?_) (hY_sa s).aestronglyMeasurable).symm⟩
  obtain ⟨_, F, hF, hEF⟩ := (ℱ.measurableSet_ambientNullAugmentation_iff P s E).mp hE
  exact ((setIntegral_congr_set hEF).trans (setIntegral_congr_ae (ℱ.le s F hF)
    ((hXY s).mono fun _ h _ ↦ h))).trans <| ((setIntegral_congr_ae (ℱ.le s F hF)
      ((hX.condExp_ae_eq hst).symm.mono fun _ h _ ↦ h)).trans (setIntegral_condExp (ℱ.le s)
        (hX.integrable t) hF)).trans ((setIntegral_congr_ae (ℱ.le s F hF)
          ((hXY t).symm.mono fun _ h _ ↦ h)).trans (setIntegral_congr_set hEF.symm))
private lemma lintegral_enorm_rpow_indepMultiIto_le_bdg (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun r ↦ W j r ω)) {H : Fin d → ℝ≥0 → Ω → ℝ}
    (hH : ∀ j, BrownianIntegrable ℱ P (H j)) (t : ℝ≥0) {p : ℝ} (hp : 0 < p) :
    ∫⁻ ω, ‖indepMultiIto hW H t ω‖ₑ ^ p ∂P ≤
      ENNReal.ofReal (bdgConst p) * ∫⁻ ω, ENNReal.ofReal (multiItoQuadVar H t ω) ^ (p / 2) ∂P := by
  classical
  have := hW.isProbabilityMeasure; let M₀ := indepMultiIto hW H; let A₀ := multiItoQuadVar H
  have hbad : ∀ᵐ ω ∂P, Monotone (fun r ↦ A₀ r ω) ∧ Continuous (fun r ↦ M₀ r ω) ∧
      M₀ 0 ω = 0 ∧ Continuous (fun r ↦ A₀ r ω) := by
    filter_upwards [hW.ae_continuous_indepMultiIto hc hH, hW.indepMultiIto_zero_time_ae_eq hc hH,
      ae_continuous_multiItoQuadVar fun j ↦ (hH j).locallyBrownianIntegrable,
      ae_monotone_multiItoQuadVar fun j ↦ (hH j).locallyBrownianIntegrable] with _ a b c d
    exact ⟨d, a, b, c⟩
  obtain ⟨N, hsub, hN_m, hPN⟩ := exists_measurable_superset_of_null (ae_iff.mp hbad)
  let 𝒢 := ℱ.ambientNullAugmentation P; have hg {ω : Ω} (h : ω ∉ N) := not_not.mp fun n ↦ h (hsub n)
  have hite (F : ℝ≥0 → Ω → ℝ) (hF : IsStronglyPredictable ℱ F) :
      StronglyAdapted 𝒢 (fun r ω ↦ if ω ∈ N then 0 else F r ω) := fun r ↦ by
    let _ : MeasurableSpace Ω := 𝒢 r; exact StronglyMeasurable.ite
      (ℱ.measurableSet_ambientNullAugmentation_of_null P r hN_m hPN) stronglyMeasurable_const
      ((hF.stronglyAdapted r).mono (ℱ.le_ambientNullAugmentation P r))
  let M (r : ℝ≥0) (ω : Ω) := if ω ∈ N then (0 : ℝ) else M₀ r ω; have hN := compl_mem_ae_iff.2 hPN
  let A (r : ℝ≥0) (ω : Ω) := if ω ∈ N then (0 : ℝ) else A₀ r ω
  have hM_sa : StronglyAdapted 𝒢 M := hite M₀ (hW.isStronglyPredictable_indepMultiIto hc hH)
  have hA_sa : StronglyAdapted 𝒢 A :=
    hite A₀ (isStronglyPredictable_multiItoQuadVar fun j ↦ (hH j).isStronglyPredictable)
  have hM_ae (r : ℝ≥0) : M r =ᵐ[P] M₀ r := Eventually.mono hN fun _ h ↦ by simp [M, h]
  have hA_ae (r : ℝ≥0) : A r =ᵐ[P] A₀ r := Eventually.mono hN fun _ h ↦ by simp [A, h]
  have hQV_mart := martingale_ambientNullAugmentation_of_ae_eq
    (hW.martingale_sq_indepMultiIto_sub_quadVar hc hH) (fun r ↦ ((hM_sa r).pow 2).sub (hA_sa r))
    fun r ↦ (hM_ae r).mp ((hA_ae r).mono fun _ ha hm ↦ by dsimp [M₀, A₀] at *; simp [hm, ha])
  have hbdg := lintegral_enorm_rpow_le_of_martingale_quadVar
    (martingale_ambientNullAugmentation_of_ae_eq (hW.martingale_indepMultiIto hc hH) hM_sa hM_ae)
    (fun ω ↦ if h : ω ∈ N then by simp [M, h, continuous_const]
             else by simpa [M, h] using (hg h).2.1)
    (fun ω ↦ if h : ω ∈ N then by simp [M, h] else by simpa [M, h] using (hg h).2.2.1) hA_sa
    (fun ω ↦ if h : ω ∈ N then by simp [A, h, continuous_const]
             else by simpa [A, h] using (hg h).2.2.2)
    (fun ω ↦ if h : ω ∈ N then by simp [A, h, monotone_const] else by simpa [A, h] using (hg h).1)
    (fun _ ↦ by dsimp only [A, A₀]; rw [multiItoQuadVar_zero_time, ite_self]) hQV_mart t hp
  rwa [lintegral_congr_ae ((hM_ae t).mono fun _ h ↦ congrArg (‖·‖ₑ ^ p) h), lintegral_congr_ae
    ((hA_ae t).mono fun _ h ↦ congrArg (fun x ↦ ENNReal.ofReal x ^ (p / 2)) h)] at hbdg
private lemma stdGaussian_inner_moment {p : ℝ} (hp : 0 < p) :
    let c := ∫⁻ z : ℝ, ‖z‖ₑ ^ p ∂(gaussianReal 0 1); c ≠ 0 ∧ c ≠ ⊤ ∧
      ∀ v : EuclideanSpace ℝ (Fin m),
        ∫⁻ x, ‖⟪v, x⟫_ℝ‖ₑ ^ p ∂(stdGaussian (EuclideanSpace ℝ (Fin m))) = c * ‖v‖ₑ ^ p := by
  intro c; have hc_top : c ≠ ⊤ := fun htop ↦ by
    have hm := memLp_id_gaussianReal' (μ := 0) (v := 1) (ENNReal.ofReal p) ENNReal.ofReal_ne_top
    have hl : eLpNorm (id : ℝ → ℝ) (ENNReal.ofReal p) (gaussianReal 0 1) < ⊤ := hm
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top
      hm.aestronglyMeasurable, ENNReal.toReal_ofReal hp.le,
      show (∫⁻ x, ‖id x‖ₑ ^ p ∂gaussianReal 0 1) = ⊤ from htop,
      ENNReal.top_rpow_of_pos (one_div_pos.mpr hp)] at hl; exact lt_irrefl _ hl
  have hc_ne0 : c ≠ 0 := fun hc0 ↦ by
    have hae0 : (id : ℝ → ℝ) =ᵐ[gaussianReal 0 1] 0 :=
      ((lintegral_eq_zero_iff (measurable_id.eNorm.pow_const p)).mp hc0).mono fun z hz ↦ by
        by_contra hzne; exact (ENNReal.rpow_pos (eNorm_pos.mpr hzne) eNorm_ne_top).ne' hz
    have hvar := (variance_congr hae0).trans (variance_zero _)
    rw [variance_id_gaussianReal] at hvar; norm_num at hvar
  refine ⟨hc_ne0, hc_top, fun v ↦ ?_⟩
  have hlaw : (stdGaussian (EuclideanSpace ℝ (Fin m))).map (innerSL ℝ v) =
      (gaussianReal 0 1).map (‖v‖ * ·) := by
    rw [IsGaussian.map_eq_gaussianReal, gaussianReal_map_const_mul, gaussianReal_ext_iff]
    refine ⟨by simpa using integral_strongDual_stdGaussian (innerSL ℝ v), NNReal.eq ?_⟩
    rw [Real.coe_toNNReal _ (variance_nonneg _ _), variance_dual_stdGaussian (innerSL ℝ v),
      innerSL_apply_norm]; simp
  have hm_pow : Measurable fun z : ℝ ↦ ‖z‖ₑ ^ p := measurable_id.eNorm.pow_const p
  have hl1 := (lintegral_map hm_pow (innerSL ℝ v).measurable (μ := stdGaussian _)).symm
  rw [hlaw, lintegral_map hm_pow (measurable_const_mul ‖v‖)] at hl1
  simpa only [innerSL_apply_apply, eNorm_mul, ENNReal.mul_rpow_of_nonneg _ _ hp.le,
    Real.eNorm_eq_ofReal (norm_nonneg v), ofReal_norm, mul_comm (‖v‖ₑ ^ p),
    lintegral_mul_const _ hm_pow] using hl1
private lemma lintegral_Lp_finset_sum_le {α ι : Type*} {mα : MeasurableSpace α} {μ : Measure α}
    {q : ℝ} (hq : 1 ≤ q) (s : Finset ι) {f : ι → α → ℝ≥0∞} (hf : ∀ i ∈ s, AEMeasurable (f i) μ) :
    (∫⁻ a, (∑ i ∈ s, f i a) ^ q ∂μ) ^ (1 / q) ≤ ∑ i ∈ s, (∫⁻ a, f i a ^ q ∂μ) ^ (1 / q) := by
  classical
  have hq0 : 0 < q := zero_lt_one.trans_le hq; induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, ENNReal.zero_rpow_of_pos hq0, lintegral_zero,
      ENNReal.zero_rpow_of_pos (one_div_pos.mpr hq0), le_rfl]
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]; exact (ENNReal.lintegral_Lp_add_le
      (hf i (Finset.mem_insert_self i s)) (Finset.aemeasurable_fun_sum s fun j hj ↦
        hf j (Finset.mem_insert_of_mem hj)) hq).trans
      (add_le_add le_rfl (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)))
/-- **Dimension-Free Progressive BDG Inequality** on `EuclideanSpace ℝ (Fin m)` (`2 ≤ p`). -/
theorem eLpNorm_progMultiIto_le_bdg (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun r ↦ W j r ω)) {Ψ : ℝ≥0 → Ω → Matrix (Fin m) (Fin d) ℝ}
    (hΨ : ProgIntegrable ℱ P Ψ) (t : ℝ≥0) {p : ℝ} (hp : 2 ≤ p) :
    eLpNorm (progMultiIto hW Ψ t) (ENNReal.ofReal p) P ≤ ENNReal.ofReal (Real.sqrt (sveBdgConst p))
      * (∫⁻ u, eLpNorm (Ψ u) (ENNReal.ofReal p) P ^ (2 : ℝ) ∂timeMeasure t) ^ ((1 : ℝ) / 2) := by
  have := hW.isProbabilityMeasure; have hp0 : 0 < p := by linarith
  have hp2 := (one_le_div zero_lt_two).2 hp; have hp_ne0 := (ENNReal.ofReal_pos.2 hp0).ne'
  obtain ⟨hc_ne0, hc_top, hgauss⟩ := stdGaussian_inner_moment (m := m) hp0
  set c := ∫⁻ z : ℝ, ‖z‖ₑ ^ p ∂(gaussianReal 0 1); let γ := stdGaussian (EuclideanSpace ℝ (Fin m))
  let Y : Ω → EuclideanSpace ℝ (Fin m) := progMultiIto hW Ψ t
  have hY_sm : StronglyMeasurable Y := (stronglyAdapted_progMultiIto hW hc hΨ t).mono (ℱ.le t)
  let G (i : Fin m) (j : Fin d) := predictableVersion ℱ P (fun u ω ↦ Ψ u ω i j)
  have hBI (i : Fin m) (j : Fin d) := brownianIntegrable_predictableVersion_entry hΨ i j
  have hG_ae : ∀ᵐ ω ∂P, ∀ (i : Fin m) (j : Fin d), (fun u ↦ G i j u ω) =ᵐ[timeMeasure t]
      fun u ↦ Ψ u ω i j := ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ Measure.ae_ae_of_ae_prod
    (Measure.measurePreserving_swap.quasiMeasurePreserving.ae_eq_comp
      (predictableVersion_ae_prod (isStronglyProgressive_entry hΨ.1 i j) t))
  let colVec (M : Matrix (Fin m) (Fin d) ℝ) (j : Fin d) : EuclideanSpace ℝ (Fin m) :=
    WithLp.toLp 2 fun i ↦ M i j
  have hcol_cont (j : Fin d) : Continuous fun M : Matrix (Fin m) (Fin d) ℝ ↦ colVec M j :=
    (PiLp.continuous_toLp 2 _).comp
      (continuous_pi fun i ↦ (continuous_apply j).comp (continuous_apply i))
  have hΨ_prod := aestronglyMeasurable_uncurry_of_isStronglyProgressive P hΨ.1 t
  have hΨ_swap := hΨ_prod.comp_measurePreserving Measure.measurePreserving_swap
  have hpt_bdg (x : EuclideanSpace ℝ (Fin m)) : ∫⁻ ω, ‖⟪Y ω, x⟫_ℝ‖ₑ ^ p ∂P ≤
      ENNReal.ofReal (bdgConst p) * ∫⁻ ω,
        (∑ j : Fin d, ∫⁻ u, ‖⟪colVec (Ψ u ω) j, x⟫_ℝ‖ₑ ^ (2 : ℝ) ∂timeMeasure t) ^ (p / 2) ∂P := by
    let Hx (j : Fin d) (u : ℝ≥0) (ω : Ω) : ℝ := ∑ i : Fin m, x i * G i j u ω
    let hWj (j : Fin d) := hW.coord_isFilteredPreBrownianReal j
    have hrec (j : Fin d) (s : Finset (Fin m)) :
        BrownianIntegrable ℱ P (fun u ω ↦ ∑ i ∈ s, x i * G i j u ω) ∧
          ∀ᵐ ω ∂P, ∑ i ∈ s, x i * (hWj j).itoIntegral (G i j) t ω =
            (hWj j).itoIntegral (fun u ω' ↦ ∑ i ∈ s, x i * G i j u ω') t ω := by
      classical induction s using Finset.induction_on with
      | empty => exact ⟨(brownianIntegrable_const_iff (P := P)).mpr ⟨stronglyMeasurable_const,
          memLp_const 0⟩, (((hWj j).itoIntegral_zero_indist (hc j)).ae_eq_eval t).symm⟩
      | @insert i s hi ih =>
        refine ⟨by simpa only [Finset.sum_insert hi] using ((hBI i j).const_mul (x i)).add ih.1, ?_⟩
        filter_upwards [((hWj j).itoIntegral_const_mul_indist (hc j) (hBI i j) (x i)).ae_eq_eval t,
          ih.2, ((hWj j).itoIntegral_add_indist (hc j) ((hBI i j).const_mul (x i)) ih.1).ae_eq_eval
            t] with ω hm hs_eq ha
        simp only [Pi.add_apply] at ha; rw [Finset.sum_insert hi, ← hm, hs_eq, show (fun u ω' ↦
          ∑ k ∈ insert i s, x k * G k j u ω') = (fun u ω' ↦ x i * G i j u ω') + fun u ω' ↦
            ∑ k ∈ s, x k * G k j u ω' by ext u ω'; simp [Finset.sum_insert hi], ha]
    have hproj_ae : (fun ω ↦ ⟪Y ω, x⟫_ℝ) =ᵐ[P] indepMultiIto hW Hx t := by
      filter_upwards [ae_all_iff.mpr fun j ↦ (hrec j Finset.univ).2] with ω hω
      simp only [Y, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, progMultiIto_apply,
        indepMultiIto_apply, Finset.mul_sum]
      exact Finset.sum_comm.trans (Finset.sum_congr rfl fun j _ ↦ hω j)
    have hqv_le : ∀ᵐ ω ∂P, ENNReal.ofReal (multiItoQuadVar Hx t ω) ≤
        ∑ j : Fin d, ∫⁻ u, ‖⟪colVec (Ψ u ω) j, x⟫_ℝ‖ₑ ^ (2 : ℝ) ∂timeMeasure t := by
      filter_upwards [hG_ae] with ω hω
      rw [multiItoQuadVar_apply, ENNReal.ofReal_sum_of_nonneg fun j _ ↦ itoQuadVar_nonneg _ _ _]
      refine Finset.sum_le_sum fun j _ ↦ ?_; rw [itoQuadVar_apply,
        show nnvolume.restrict (Set.Ioc 0 t) = timeMeasure t by rw [nnvolume_def, timeMeasure_def]]
      by_cases hint : Integrable (fun s ↦ Hx j s ω ^ 2) (timeMeasure t)
      · rw [ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ sq_nonneg _)]
        refine (lintegral_congr_ae ((ae_all_iff.mpr fun i ↦ hω i j).mono fun u hu ↦ ?_)).le
        rw [show Hx j u ω = ⟪colVec (Ψ u ω) j, x⟫_ℝ by
            simp [Hx, colVec, PiLp.inner_apply, RCLike.inner_apply, mul_comm, fun i ↦ hu i],
          Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) zero_le_two,
          Real.rpow_two, sq_abs]
      · rw [integral_undef hint, ENNReal.ofReal_zero]; exact zero_le
    exact (lintegral_congr_ae (hproj_ae.mono fun _ h ↦ by dsimp only at h ⊢; rw [h])).trans_le <|
      (lintegral_enorm_rpow_indepMultiIto_le_bdg hW hc (fun j ↦ (hrec j Finset.univ).1) t hp0).trans
        (mul_le_mul_of_nonneg_left (lintegral_mono_ae (hqv_le.mono fun _ h ↦
          ENNReal.rpow_le_rpow h (by positivity))) zero_le)
  have hLHS : ∫⁻ x, (∫⁻ ω, ‖⟪Y ω, x⟫_ℝ‖ₑ ^ p ∂P) ∂γ = c * ∫⁻ ω, ‖Y ω‖ₑ ^ p ∂P := by
    rw [lintegral_lintegral_swap ((continuous_inner.measurable.comp
      ((hY_sm.measurable.comp measurable_snd).prodMk measurable_fst)).eNorm.pow_const p
        ).aemeasurable]; dsimp only [γ]; simp_rw [hgauss]
    exact lintegral_const_mul'' c (hY_sm.measurable.eNorm.pow_const p).aemeasurable
  have hRHS_pt (ω : Ω) (hΨω : AEStronglyMeasurable (fun u ↦ Ψ u ω) (timeMeasure t)) :
      ∫⁻ x, (∑ j : Fin d, ∫⁻ u, ‖⟪colVec (Ψ u ω) j, x⟫_ℝ‖ₑ ^ (2 : ℝ) ∂timeMeasure t) ^ (p / 2) ∂γ ≤
        c * (∫⁻ u, ‖Ψ u ω‖ₑ ^ (2 : ℝ) ∂timeMeasure t) ^ (p / 2) := by
    let g (x : EuclideanSpace ℝ (Fin m)) (u : ℝ≥0) : ℝ≥0∞ :=
      ∑ j : Fin d, ‖⟪colVec (Ψ u ω) j, x⟫_ℝ‖ₑ ^ (2 : ℝ)
    have hsum_int (x : EuclideanSpace ℝ (Fin m)) :
        (∑ j : Fin d, ∫⁻ u, ‖⟪colVec (Ψ u ω) j, x⟫_ℝ‖ₑ ^ (2 : ℝ) ∂timeMeasure t) =
          ∫⁻ u, g x u ∂timeMeasure t := (lintegral_finsetSum' Finset.univ fun j _ ↦
      (((continuous_inner.comp ((hcol_cont j).prodMk continuous_const)).comp_aestronglyMeasurable
        hΨω).eNorm).pow_const 2).symm
    simp_rw [hsum_int]; have hg_m : AEMeasurable (Function.uncurry g) (γ.prod (timeMeasure t)) :=
      Finset.aemeasurable_fun_sum Finset.univ fun j _ ↦ ((continuous_inner.comp_aestronglyMeasurable
        ((((hcol_cont j).comp_aestronglyMeasurable hΨω).comp_quasiMeasurePreserving
          Measure.quasiMeasurePreserving_snd).prodMk
            measurable_fst.aestronglyMeasurable)).eNorm).pow_const 2
    have hpt_u (u : ℝ≥0) :
        (∫⁻ x, g x u ^ (p / 2) ∂γ) ^ (1 / (p / 2)) ≤ c ^ (2 / p) * ‖Ψ u ω‖ₑ ^ (2 : ℝ) := by
      have htri := lintegral_Lp_finset_sum_le (μ := γ) hp2 Finset.univ
        (f := fun j x ↦ ‖⟪colVec (Ψ u ω) j, x⟫_ℝ‖ₑ ^ (2 : ℝ)) fun j _ ↦
          (((continuous_const.inner continuous_id).eNorm.measurable).pow_const 2).aemeasurable
      have hj (j : Fin d) : (∫⁻ x, (‖⟪colVec (Ψ u ω) j, x⟫_ℝ‖ₑ ^ (2 : ℝ)) ^ (p / 2) ∂γ) ^
          (1 / (p / 2)) = c ^ (2 / p) * ‖colVec (Ψ u ω) j‖ₑ ^ (2 : ℝ) := by
        dsimp only [γ]; simp_rw [← ENNReal.rpow_mul, show (2 : ℝ) * (p / 2) = p by ring, hgauss,
          one_div_div, ENNReal.mul_rpow_of_nonneg _ _ (by positivity : 0 ≤ 2 / p),
          ← ENNReal.rpow_mul, show p * (2 / p) = 2 by field_simp]
      refine htri.trans_eq ?_; simp_rw [hj, ← Finset.mul_sum]; congr 1
      have hfrob : ‖Ψ u ω‖ ^ 2 = ∑ j : Fin d, ‖colVec (Ψ u ω) j‖ ^ 2 := by
        rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow,
          Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
        simp_rw [Real.rpow_two]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ ↦ by simp [colVec, PiLp.norm_sq_eq_of_L2]
      rw [show (∑ j : Fin d, ‖colVec (Ψ u ω) j‖ₑ ^ (2 : ℝ)) =
          ENNReal.ofReal (∑ j : Fin d, ‖colVec (Ψ u ω) j‖ ^ 2) by
        rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ sq_nonneg _]
        exact Finset.sum_congr rfl fun _ _ ↦ by
          rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) zero_le_two,
            Real.rpow_two], ← hfrob, ← Real.rpow_two,
        ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) zero_le_two, ofReal_norm]
    have hmink := ENNReal.rpow_le_rpow
      ((TauCeti.lintegral_Lp_lintegral_le (μ := γ) (ν := timeMeasure t) hg_m hp2).trans
        (lintegral_mono hpt_u)) (by positivity : 0 ≤ p / 2)
    rwa [← ENNReal.rpow_mul, one_div_mul_cancel (by positivity : p / 2 ≠ 0), ENNReal.rpow_one,
      lintegral_const_mul'' _ ((aemeasurable_enorm_matrix hΨω).pow_const 2),
      ENNReal.mul_rpow_of_nonneg _ _ (by positivity : 0 ≤ p / 2), ← ENNReal.rpow_mul,
      div_mul_div_cancel₀ hp0.ne', div_self two_ne_zero, ENNReal.rpow_one] at hmink
  have hswap_m : AEMeasurable (fun z : EuclideanSpace ℝ (Fin m) × Ω ↦
      (∑ j : Fin d, ∫⁻ u, ‖⟪colVec (Ψ u z.2) j, z.1⟫_ℝ‖ₑ ^ (2 : ℝ) ∂timeMeasure t) ^ (p / 2))
      (γ.prod P) := (Finset.aemeasurable_fun_sum Finset.univ fun j _ ↦ by
    have hcol_m := ((hcol_cont j).comp_aestronglyMeasurable hΨ_prod).comp_measurePreserving
      (Measure.measurePreserving_swap.comp ((MeasureTheory.measurePreserving_snd (μ := γ)
        (ν := P)).prod (MeasurePreserving.id (timeMeasure t))))
    exact (((continuous_inner.comp_aestronglyMeasurable (hcol_m.prodMk
      (measurable_fst.comp measurable_fst).aestronglyMeasurable)).eNorm).pow_const 2
        ).lintegral_prod_right').pow_const (p / 2)
  let I := ∫⁻ ω, (∫⁻ u, ‖Ψ u ω‖ₑ ^ (2 : ℝ) ∂timeMeasure t) ^ (p / 2) ∂P
  have hcancel : ∫⁻ ω, ‖Y ω‖ₑ ^ p ∂P ≤ ENNReal.ofReal (bdgConst p) * I := by
    have hmul : c * ∫⁻ ω, ‖Y ω‖ₑ ^ p ∂P ≤ c * (ENNReal.ofReal (bdgConst p) * I) := by
      rw [← hLHS]; refine (lintegral_mono hpt_bdg).trans ?_
      rw [lintegral_const_mul'' _ hswap_m.lintegral_prod_right',
        lintegral_lintegral_swap hswap_m, mul_left_comm]
      exact mul_le_mul_of_nonneg_left ((lintegral_mono_ae
        (hΨ_swap.prodMk_left.mono fun ω hω ↦ hRHS_pt ω hω)).trans_eq (lintegral_const_mul'' c
          (((aemeasurable_enorm_matrix hΨ_swap).pow_const 2).lintegral_prod_right'.pow_const _)))
        zero_le
    simpa [← mul_assoc, ENNReal.inv_mul_cancel hc_ne0 hc_top] using
      mul_le_mul_of_nonneg_left hmul (zero_le : 0 ≤ c⁻¹)
  have hR_pow := ENNReal.rpow_le_rpow hcancel (one_div_pos.mpr hp0).le
  rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_pos.mpr hp0).le,
    ENNReal.ofReal_rpow_of_pos (bdgConst_pos p), show bdgConst p ^ (1 / p) =
      Real.sqrt (sveBdgConst p) by rw [sveBdgConst_def, Real.sqrt_eq_rpow,
        ← Real.rpow_mul (bdgConst_pos p).le]; ring_nf] at hR_pow
  have hexp_eq : I ^ (1 / p) ≤
      (∫⁻ u, eLpNorm (Ψ u) (ENNReal.ofReal p) P ^ (2 : ℝ) ∂timeMeasure t) ^ ((1 : ℝ) / 2) := by
    have h1 := ENNReal.rpow_le_rpow (TauCeti.lintegral_Lp_lintegral_le (μ := P) (ν := timeMeasure t)
      (f := fun ω u ↦ ‖Ψ u ω‖ₑ ^ (2 : ℝ)) ((aemeasurable_enorm_matrix hΨ_swap).pow_const 2) hp2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rw [← ENNReal.rpow_mul, show 1 / (p / 2) * (1 / 2) = 1 / p by field_simp] at h1
    refine h1.trans_eq (congrArg (· ^ ((1 : ℝ) / 2)) (lintegral_congr_ae ?_))
    filter_upwards [hΨ_prod.prodMk_left] with u (hu : AEStronglyMeasurable (Ψ u) P)
    simp_rw [← ENNReal.rpow_mul, show (2 : ℝ) * (p / 2) = p by ring, one_div_div]
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 ENNReal.ofReal_ne_top hu,
      ENNReal.toReal_ofReal hp0.le, ← ENNReal.rpow_mul, show 1 / p * 2 = 2 / p by ring]
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 ENNReal.ofReal_ne_top
    hY_sm.aestronglyMeasurable, ENNReal.toReal_ofReal hp0.le]
  exact hR_pow.trans (mul_le_mul_of_nonneg_left hexp_eq zero_le)
/-- Extended `L^p` BDG inequality for `volterraStochIntegralOn` (`0 ≤ s ≤ t`, `2 ≤ p`). -/
theorem eLpNorm_volterraStochIntegralOn_le_bdg (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun r ↦ W j r ω)) {K : ℝ → ℝ → ℝ}
    {Z : ℝ≥0 → Ω → Matrix (Fin m) (Fin d) ℝ} {s t p : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (hp : 2 ≤ p)
    (hKm : Measurable (K t)) (hZp : IsStronglyProgressive ℱ Z) (hfin : ∫⁻ u in Set.Ioo s t,
      ENNReal.ofReal (|K t u| ^ 2) * eLpNorm (Z u.toNNReal) (ENNReal.ofReal p) P ^ (2 : ℝ) < ⊤) :
    VolterraStochIntegrable ℱ P K Z s t ∧ eLpNorm (volterraStochIntegralOn hW K Z s t)
      (ENNReal.ofReal p) P ≤ ENNReal.ofReal (Real.sqrt (sveBdgConst p)) *
        (∫⁻ u in Set.Ioo s t, ENNReal.ofReal (|K t u| ^ 2) *
          eLpNorm (Z u.toNNReal) (ENNReal.ofReal p) P ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) := by
  have := hW.isProbabilityMeasure
  have hInt : VolterraStochIntegrable ℱ P K Z s t := ⟨hKm, hZp, (lintegral_mono fun u ↦
    mul_le_mul_of_nonneg_left (ENNReal.rpow_two _ ▸ ENNReal.rpow_le_rpow (by
      rw [← eLpNorm_matToL2_comp, ← eLpNorm_matToL2_comp (Z u.toNNReal)]
      exact eLpNorm_le_eLpNorm_of_exponent_le
        (ENNReal.ofReal_ofNat 2 ▸ ENNReal.ofReal_le_ofReal hp)) zero_le_two)
      zero_le).trans_lt hfin⟩
  refine ⟨hInt, ?_⟩; rw [show volterraStochIntegralOn hW K Z s t = progMultiIto hW
    (fun u ω ↦ if (u : ℝ) ∈ Set.Ioc s t then K t (u : ℝ) • Z u ω else 0) t.toNNReal by
      ext ω; simp [volterraStochIntegralOn_apply, hs, hst]]
  exact (eLpNorm_progMultiIto_le_bdg hW hc (progIntegrable_volterraIntegrand hs hst hInt)
    t.toNNReal hp).trans (mul_le_mul_of_nonneg_left (ENNReal.rpow_le_rpow
      (lintegral_eLpNorm_sq_volterraIntegrand_le hs hst t.toNNReal) (by positivity)) zero_le)
/-- **Real-Valued Dimension-Free Volterra BDG Inequality** (`0 ≤ s ≤ t`, `2 ≤ p`). -/
theorem norm_lp_volterraStochIntegralOn_le_bdg (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun r ↦ W j r ω)) {K : ℝ → ℝ → ℝ}
    {Z : ℝ≥0 → Ω → Matrix (Fin m) (Fin d) ℝ} {s t p : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (hp : 2 ≤ p)
    (hKm : Measurable (K t)) (hZp : IsStronglyProgressive ℱ Z)
    (hZ_fin : ∀ᵐ u ∂volume.restrict (Set.Ioo s t),
      K t u ≠ 0 → MemLp (Z u.toNNReal) (ENNReal.ofReal p) P)
    (hInt_rhs : IntegrableOn
      (fun u ↦ |K t u| ^ 2 * (eLpNorm (Z u.toNNReal) (ENNReal.ofReal p) P).toReal ^ 2)
      (Set.Ioo s t) volume) :
    VolterraStochIntegrable ℱ P K Z s t ∧
      MemLp (volterraStochIntegralOn hW K Z s t) (ENNReal.ofReal p) P ∧
      (eLpNorm (volterraStochIntegralOn hW K Z s t) (ENNReal.ofReal p) P).toReal ≤
        Real.sqrt (sveBdgConst p) * Real.sqrt (∫ u in Set.Ioo s t,
          |K t u| ^ 2 * (eLpNorm (Z u.toNNReal) (ENNReal.ofReal p) P).toReal ^ 2) := by
  let f (u : ℝ) := |K t u| ^ 2 * (eLpNorm (Z u.toNNReal) (ENNReal.ofReal p) P).toReal ^ 2
  have heq_lint : ∫⁻ u in Set.Ioo s t, ENNReal.ofReal (|K t u| ^ 2) *
      eLpNorm (Z u.toNNReal) (ENNReal.ofReal p) P ^ (2 : ℝ) =
        ENNReal.ofReal (∫ u in Set.Ioo s t, f u) := by
    rw [ofReal_integral_eq_lintegral_ofReal hInt_rhs (.of_forall fun _ ↦ by positivity)]
    refine lintegral_congr_ae (hZ_fin.mono fun u hu ↦ ?_); dsimp only [f]
    by_cases hku : K t u = 0; · simp [hku]
    rw [ENNReal.ofReal_mul (sq_nonneg _), ← Real.rpow_two (eLpNorm _ _ _).toReal,
      ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg zero_le_two,
      ENNReal.ofReal_toReal (memLp_iff.mp (hu hku)).ne]
  obtain ⟨hV, he⟩ := eLpNorm_volterraStochIntegralOn_le_bdg hW hc hs hst hp hKm hZp
    (heq_lint.trans_lt ENNReal.ofReal_lt_top)
  rw [heq_lint, ENNReal.ofReal_rpow_of_nonneg (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦
    by positivity) (by positivity), ← Real.sqrt_eq_rpow, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
      at he
  exact ⟨hV, memLp_iff.mpr (he.trans_lt ENNReal.ofReal_lt_top), (ENNReal.toReal_mono
    ENNReal.ofReal_ne_top he).trans_eq (ENNReal.toReal_ofReal (by positivity))⟩
/-- **Dimension-Free Volterra BDG Inequality under `essSup` Moment Bound** (`0 ≤ s ≤ t ≤ T`). -/
theorem norm_lp_volterraStochIntegralOn_le_of_essSup (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun r ↦ W j r ω)) {K : ℝ → ℝ → ℝ}
    {Z : ℝ≥0 → Ω → Matrix (Fin m) (Fin d) ℝ} {s t T p : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (htT : t ≤ T) (hp : 2 ≤ p) (hKm : Measurable (K t))
    (hK2 : MemLp (K t) 2 (volume.restrict (Set.Ioo 0 T))) (hZp : IsStronglyProgressive ℱ Z)
    (hZ_ess : eLpNormEssSup (fun u : ℝ ↦ eLpNorm (Z u.toNNReal) (ENNReal.ofReal p) P)
      (volume.restrict (Set.Icc 0 T)) < ⊤) :
    VolterraStochIntegrable ℱ P K Z s t ∧
      MemLp (volterraStochIntegralOn hW K Z s t) (ENNReal.ofReal p) P ∧
      (eLpNorm (volterraStochIntegralOn hW K Z s t) (ENNReal.ofReal p) P).toReal ≤
        Real.sqrt (sveBdgConst p) * Real.sqrt (∫ u in Set.Ioo s t,
          |K t u| ^ 2 * (eLpNorm (Z u.toNNReal) (ENNReal.ofReal p) P).toReal ^ 2) := by
  have := hW.isProbabilityMeasure
  have hae_le : ∀ᵐ u ∂volume.restrict (Set.Ioo s t), eLpNorm (Z u.toNNReal) (ENNReal.ofReal p) P ≤
      eLpNormEssSup (fun r : ℝ ↦ eLpNorm (Z r.toNNReal) (ENNReal.ofReal p) P)
        (volume.restrict (Set.Icc 0 T)) :=
    ((ae_le_eLpNormEssSup (f := fun r : ℝ ↦ eLpNorm (Z r.toNNReal) (ENNReal.ofReal p) P)
      (μ := volume.restrict (Icc 0 T))).filter_mono (ae_mono (Measure.restrict_mono
        (Ioo_subset_Icc_self.trans (Icc_subset_Icc hs htT)) le_rfl))).mono fun _ hu ↦
          (eNorm_eq_self _).symm.trans_le hu
  let ZcapL2 (q : ℝ × Ω) : MatL2 m d := matToL2 (Z (min q.1.toNNReal T.toNNReal) q.2)
  have hZcap_sm : StronglyMeasurable ZcapL2 := continuous_matToL2.comp_stronglyMeasurable <|
    ((hZp T.toNNReal).mono (MeasurableSpace.prod_mono le_rfl (ℱ.le T.toNNReal))).comp_measurable
      ((((measurable_real_toNNReal.comp measurable_fst).min measurable_const).subtype_mk
        (h := fun _ ↦ min_le_right _ _)).prodMk measurable_snd)
  have hae_cap : AEStronglyMeasurable (fun u : ℝ ↦
      (eLpNorm (Z u.toNNReal) (ENNReal.ofReal p) P).toReal ^ 2) (volume.restrict (Ioo s t)) :=
    (((hZcap_sm.measurable.eNorm).eLpNorm_prod_right (ν := P)
      (p := ENNReal.ofReal p)).ennreal_toReal.pow_const 2).aestronglyMeasurable.congr <|
      (ae_restrict_mem measurableSet_Ioo).mono fun u hu ↦ by
        dsimp only; rw [(eLpNorm_eNorm (fun ω ↦ ZcapL2 (u, ω)) (hZcap_sm.comp_measurable
          (measurable_const.prodMk measurable_id)).aestronglyMeasurable).trans
            (eLpNorm_matToL2_comp _ _ _)]
        dsimp only; rw [min_eq_left (Real.toNNReal_le_toNNReal (hu.2.le.trans htT))]
  have hK_int : IntegrableOn (fun u ↦ |K t u| ^ 2) (Set.Ioo s t) volume := by
    simp_rw [sq_abs]; exact IntegrableOn.mono_set hK2.integrable_sq (Set.Ioo_subset_Ioo hs htT)
  refine norm_lp_volterraStochIntegralOn_le_bdg hW hc hs hst hp hKm hZp
    (hae_le.mono fun u hu _ ↦ memLp_iff.mpr (hu.trans_lt hZ_ess))
    ((hK_int.mul_const ((eLpNormEssSup (fun r : ℝ ↦ eLpNorm (Z r.toNNReal) (ENNReal.ofReal p) P)
      (volume.restrict (Set.Icc 0 T))).toReal ^ 2)).mono'
        (hK_int.aestronglyMeasurable.mul hae_cap) <| hae_le.mono fun u hu ↦ by
          rw [Real.norm_of_nonneg (by positivity)]; exact mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ ENNReal.toReal_nonneg (ENNReal.toReal_mono hZ_ess.ne hu) 2)
            (sq_nonneg _))
end VolterraStochasticIntegralBdg
end Papers.arxiv_2609_17472
end
