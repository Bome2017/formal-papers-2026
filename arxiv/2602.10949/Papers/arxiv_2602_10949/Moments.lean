module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Constantin Kogler, Tassilo Schwarz, Samuel
   Kittle, "Optimal Initialization in Depth: Lyapunov Initialization and Limit Theorems for Deep
   Leaky ReLU Networks", arXiv:2602.10949 (v2), https://arxiv.org/abs/2602.10949v2. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.DiscreteRandomMatrix.Basic
public import PaperLib.Probability.RandomWalk.AdditiveCocycle
public import Papers.arxiv_2602_10949.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.MvPolynomial
import Mathlib.MeasureTheory.Integral.Layercake
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Measure.MvPolynomialZeroLocus

/-!
# Logarithmic Moments and Smallest Singular Value Bounds

Pullback of matrix laws onto `GL_d(ℝ)`, finite logarithmic moments of the positively homogeneous
cocycle supremum norm, linear smallest singular value tail estimate together with a `d = 2`
exponent-sharpness witness
(`not_smallestSingularValue_pow_d_bound`), and finite `k`-th logarithmic moments under entrywise
and scaled-orthogonal density assumptions for `arXiv:2602.10949v2`
(Kogler–Schwarz–Kittle, 2026), formalized under standard Lean axioms.

- **Source correspondence (`arXiv:2602.10949v2`)**: `\label{lemma:finmom}`
  (`LLNandCLTProof.tex:243-245`), `\label{FinitenessofMoment}` (`LLNandCLTProof.tex:430-437`),
  `\label{lemma:singularity}` (`LLNandCLTProof.tex:441-448`).
-/

public section
noncomputable section
namespace Papers.arxiv_2602_10949
open MeasureTheory ProbabilityTheory Topology Set Filter
open scoped ENNReal NNReal Matrix Papers.arxiv_2602_10949

local notation "Euc[" d "]" => EuclideanSpace ℝ (Fin d)
local notation "Mat[" d "]" => Matrix (Fin d) (Fin d) ℝ
local notation "GLMat[" d "]" => Matrix.GeneralLinearGroup (Fin d) ℝ
local notation "Orth[" d "]" => Matrix.orthogonalGroup (Fin d) ℝ
local notation "USphere[" d "]" => Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1

/-! ### 1. Canonical Pullback to `GL_d(ℝ)` and Induced Action Measure -/

private lemma measurableEmbedding_unitsVal (d : ℕ) :
    MeasurableEmbedding (Units.val : GLMat[d] → Mat[d]) :=
  (IsOpenUnits.isOpenEmbedding_unitsVal (M := Mat[d])).measurableEmbedding

private lemma range_unitsVal_eq_setOf_isUnit_det (d : ℕ) :
    range (Units.val : GLMat[d] → Mat[d]) = {W : Mat[d] | IsUnit W.det} := by
  ext W; simp only [mem_range, mem_ofPred_eq, ← Matrix.isUnit_iff_isUnit_det]
  exact ⟨fun ⟨u, hu⟩ ↦ hu ▸ u.isUnit, fun h ↦ ⟨h.unit, rfl⟩⟩

private lemma measurableSet_setOf_isUnit_det (d : ℕ) :
    MeasurableSet {W : Mat[d] | IsUnit W.det} := by
  have heq : {W : Mat[d] | IsUnit W.det} = (fun W : Mat[d] ↦ W.det) ⁻¹' {x : ℝ | x ≠ 0} := by
    ext W; simp [isUnit_iff_ne_zero]
  rw [heq]; exact isOpen_ne.measurableSet.preimage (Continuous.matrix_det continuous_id).measurable

/-- Canonical pullback of a measure on `Matrix (Fin d) (Fin d) ℝ` to `GL_d(ℝ)` via `Units.val`. -/
@[expose] def matrixToGLMeasure {d : ℕ} (μ : Measure Mat[d]) : Measure GLMat[d] :=
  μ.comap (Units.val : GLMat[d] → Mat[d])

theorem matrixToGLMeasure_def {d : ℕ} (μ : Measure Mat[d]) :
    matrixToGLMeasure μ = μ.comap (Units.val : GLMat[d] → Mat[d]) := rfl

theorem matrixToGLMeasure_apply {d : ℕ} (μ : Measure Mat[d]) (s : Set GLMat[d]) :
    matrixToGLMeasure μ s = μ (Units.val '' s) :=
  (measurableEmbedding_unitsVal d).comap_apply μ s

theorem matrixToGLMeasure_map_val_eq_restrict {d : ℕ} (μ : Measure Mat[d]) :
    (matrixToGLMeasure μ).map (Units.val : GLMat[d] → Mat[d]) =
      μ.restrict {W : Mat[d] | IsUnit W.det} := by
  rw [matrixToGLMeasure_def, (measurableEmbedding_unitsVal d).map_comap,
    range_unitsVal_eq_setOf_isUnit_det]

theorem matrixToGLMeasure_map_val {d : ℕ} {μ : Measure Mat[d]}
    (hae : μ {W : Mat[d] | IsUnit W.det}ᶜ = 0) :
    (matrixToGLMeasure μ).map (Units.val : GLMat[d] → Mat[d]) = μ := by
  rw [matrixToGLMeasure_map_val_eq_restrict]
  ext s hs
  rw [Measure.restrict_apply hs, ← measure_inter_add_sdiff s (measurableSet_setOf_isUnit_det d),
    Set.sdiff_eq, measure_inter_null_of_null_right s hae, add_zero]

theorem isProbabilityMeasure_matrixToGLMeasure {d : ℕ} {μ : Measure Mat[d]}
    [IsProbabilityMeasure μ] (hae : μ {W : Mat[d] | IsUnit W.det}ᶜ = 0) :
    IsProbabilityMeasure (matrixToGLMeasure μ) := by
  refine ⟨?_⟩
  rw [matrixToGLMeasure_apply, image_univ, range_unitsVal_eq_setOf_isUnit_det]
  have hcompl : μ {W : Mat[d] | IsUnit W.det} + μ {W : Mat[d] | IsUnit W.det}ᶜ = 1 :=
    (measure_add_measure_compl (measurableSet_setOf_isUnit_det d)).trans measure_univ
  rwa [hae, add_zero] at hcompl

theorem EntryDensityAssumptions.isProbabilityMeasure_matrixToGLMeasure {d : ℕ}
    {μ : Measure Mat[d]} (hμ : EntryDensityAssumptions d μ) :
    IsProbabilityMeasure (matrixToGLMeasure μ) := by
  have _ : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  exact Papers.arxiv_2602_10949.isProbabilityMeasure_matrixToGLMeasure hμ.ae_isUnit_det

theorem OrthogonalDensityAssumptions.ae_isUnit_det {d : ℕ} {η : ℝ} {μ : Measure Mat[d]}
    (hμ : OrthogonalDensityAssumptions d η μ) : μ {W : Mat[d] | IsUnit W.det}ᶜ = 0 := by
  rcases hμ with ⟨hη, p, _, _, _, hμ_eq, -⟩
  have hmeas : Measurable (fun Q : Orth[d] ↦ η • (Q : Mat[d])) :=
    (continuous_subtype_val.const_smul η).measurable
  rw [hμ_eq, Measure.map_apply hmeas (measurableSet_setOf_isUnit_det d).compl]
  have hemp : ((fun Q : Orth[d] ↦ η • (Q : Mat[d])) ⁻¹' {W : Mat[d] | IsUnit W.det}ᶜ) = ∅ := by
    ext Q; simp only [mem_preimage, mem_compl_iff, mem_ofPred_eq, mem_empty_iff_false, iff_false,
      not_not, isUnit_iff_ne_zero, Matrix.det_smul, Fintype.card_fin]
    refine mul_ne_zero (pow_ne_zero d hη.ne') fun hQ0 ↦ ?_
    have hmul : (Q : Mat[d]).det * (Q : Mat[d]).det = 1 := by
      calc (Q : Mat[d]).det * (Q : Mat[d]).det
          = (Q : Mat[d]).det * (Q : Mat[d]).transpose.det := by rw [Matrix.det_transpose]
        _ = ((Q : Mat[d]) * (Q : Mat[d]).transpose).det := (Matrix.det_mul _ _).symm
        _ = 1 := by rw [(Matrix.mem_orthogonalGroup_iff (Fin d) ℝ).mp Q.2, Matrix.det_one]
    rw [hQ0, zero_mul] at hmul; exact zero_ne_one hmul
  rw [hemp, measure_empty]

theorem OrthogonalDensityAssumptions.isProbabilityMeasure_matrixToGLMeasure {d : ℕ} {η : ℝ}
    {μ : Measure Mat[d]} (hμ : OrthogonalDensityAssumptions d η μ) :
    IsProbabilityMeasure (matrixToGLMeasure μ) := by
  have _ : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  exact Papers.arxiv_2602_10949.isProbabilityMeasure_matrixToGLMeasure hμ.ae_isUnit_det

/-- Induced law on `PosHomMap d` of `x ↦ applyActivation (genLeakyReLU α₁ α₂) (W x)`. -/
@[expose] def leakyActionMeasure {d : ℕ} (α₁ α₂ : ℝ) (h₁ : α₁ ≠ 0) (h₂ : α₂ ≠ 0)
    (μ : Measure Mat[d]) : Measure (PosHomMap d) :=
  (matrixToGLMeasure μ).map (genLeakyReLUPosHom α₁ α₂ h₁ h₂)

theorem leakyActionMeasure_def {d : ℕ} (α₁ α₂ : ℝ) (h₁ : α₁ ≠ 0) (h₂ : α₂ ≠ 0)
    (μ : Measure Mat[d]) :
    leakyActionMeasure α₁ α₂ h₁ h₂ μ =
      (matrixToGLMeasure μ).map (genLeakyReLUPosHom α₁ α₂ h₁ h₂) := rfl

/-- `leakyActionMeasure α₁ α₂ h₁ h₂ μ` is a probability measure whenever `matrixToGLMeasure μ`
is a probability measure. -/
scoped instance instIsProbabilityMeasureLeakyActionMeasure {d : ℕ} (α₁ α₂ : ℝ) (h₁ : α₁ ≠ 0)
    (h₂ : α₂ ≠ 0) (μ : Measure Mat[d]) [IsProbabilityMeasure (matrixToGLMeasure μ)] :
    IsProbabilityMeasure (leakyActionMeasure α₁ α₂ h₁ h₂ μ) := by
  rw [leakyActionMeasure_def]
  exact (Measure.isProbabilityMeasure_map_iff
    (continuous_genLeakyReLUPosHom α₁ α₂ h₁ h₂).measurable.aemeasurable).2 inferInstance

/-! ### 2. Finite Logarithmic Moments of the Cocycle Supremum Norm -/

private lemma abs_log_sub_log_le {a b c : ℝ} (hc : 0 < c) (ha : c ≤ a) (hb : c ≤ b) :
    |Real.log a - Real.log b| ≤ |a - b| / c := by
  have ha_pos : 0 < a := hc.trans_le ha
  have hb_pos : 0 < b := hc.trans_le hb
  rw [abs_le]; constructor
  · have h1 : Real.log b - Real.log a ≤ (b - a) / a := by
      rw [← Real.log_div hb_pos.ne' ha_pos.ne']
      exact (Real.log_le_sub_one_of_pos (div_pos hb_pos ha_pos)).trans_eq (by field_simp)
    have h2 : (b - a) / a ≤ |a - b| / c := by
      rw [abs_sub_comm]
      exact div_le_div₀ (abs_nonneg _) (le_abs_self _) hc ha
    linarith
  · have h1 : Real.log a - Real.log b ≤ (a - b) / b := by
      rw [← Real.log_div ha_pos.ne' hb_pos.ne']
      exact (Real.log_le_sub_one_of_pos (div_pos ha_pos hb_pos)).trans_eq (by field_simp)
    have h2 : (a - b) / b ≤ |a - b| / c :=
      div_le_div₀ (abs_nonneg _) (le_abs_self _) hc hb
    linarith

private lemma continuous_cocycleSupNorm_homCocycle (d : ℕ) :
    Continuous (cocycleSupNorm (homCocycle (d := d))) := by
  rcases isEmpty_or_nonempty USphere[d] with hEmpty | hNonempty
  · have hzero : cocycleSupNorm (homCocycle (d := d)) = fun _ ↦ 0 := by
      ext f; rw [cocycleSupNorm_def]
      have : IsEmpty (RaySpace d) := ⟨fun r ↦ hEmpty.elim ((sphereHomeomorphRaySpace d).symm r)⟩
      exact Real.iSup_of_isEmpty _
    rw [hzero]; exact continuous_const
  · have : Nonempty (RaySpace d) := ⟨sphereHomeomorphRaySpace d hNonempty.some⟩
    rw [Metric.continuous_iff]; intro f₀ ε hε
    let n₀ : USphere[d] → ℝ := fun u ↦ ‖f₀ u.1‖
    have hn₀_cont : Continuous n₀ :=
      continuous_norm.comp (f₀.continuous.comp continuous_subtype_val)
    obtain ⟨u_min, _, hu_min⟩ := isCompact_univ.exists_isMinOn univ_nonempty hn₀_cont.continuousOn
    let m₀ : ℝ := n₀ u_min
    have hm₀_pos : 0 < m₀ := norm_pos_iff.mpr (f₀.map_ne_zero (norm_ne_zero_iff.mp (by
      rw [norm_eq_of_mem_sphere u_min]; exact one_ne_zero)))
    let δ : ℝ := min (m₀ / 2) ((m₀ / 2) * (ε / 2))
    have hδ_pos : 0 < δ := lt_min (half_pos hm₀_pos) (mul_pos (half_pos hm₀_pos) (half_pos hε))
    refine ⟨δ, hδ_pos, fun f hf ↦ ?_⟩
    have hf_lt1 : dist f f₀ < m₀ / 2 := hf.trans_le (min_le_left _ _)
    have hf_lt2 : dist f f₀ < (m₀ / 2) * (ε / 2) := hf.trans_le (min_le_right _ _)
    have hpoint (u : USphere[d]) : |Real.log ‖f u.1‖ - Real.log ‖f₀ u.1‖| ≤ ε / 2 := by
      have hu0_ge : m₀ ≤ ‖f₀ u.1‖ := hu_min (mem_univ u)
      have hdiff_u : |‖f u.1‖ - ‖f₀ u.1‖| ≤ dist f f₀ := by
        refine (abs_norm_sub_norm_le _ _).trans ?_
        simpa [norm_eq_of_mem_sphere u] using PosHomMap.norm_sub_apply_le_dist_mul_norm f f₀ u.1
      have hu_ge : m₀ / 2 ≤ ‖f u.1‖ := by
        linarith [(abs_le.mp (hdiff_u.trans hf_lt1.le)).1]
      refine (abs_log_sub_log_le (half_pos hm₀_pos) hu_ge (by linarith)).trans ?_
      rw [div_le_iff₀ (half_pos hm₀_pos)]
      exact (hdiff_u.trans hf_lt2.le).trans_eq (mul_comm _ _)
    have hbdd_ray (g : PosHomMap d) :
        BddAbove (range fun r : RaySpace d ↦ |homCocycle g r|) :=
      (isCompact_range ((continuous_homCocycle.comp
        (continuous_const.prodMk continuous_id)).abs)).bddAbove
    have hbdd_diff (g₁ g₂ : PosHomMap d) :
        BddAbove (range fun u : USphere[d] ↦ |Real.log ‖g₁ u.1‖ - Real.log ‖g₂ u.1‖|) :=
      (isCompact_range
        (((continuous_norm.comp (g₁.continuous.comp continuous_subtype_val)).log fun v ↦
            norm_ne_zero_iff.mpr (g₁.map_ne_zero (norm_ne_zero_iff.mp
              (by rw [norm_eq_of_mem_sphere v]; exact one_ne_zero)))).sub
          ((continuous_norm.comp (g₂.continuous.comp continuous_subtype_val)).log fun v ↦
            norm_ne_zero_iff.mpr (g₂.map_ne_zero (norm_ne_zero_iff.mp
              (by rw [norm_eq_of_mem_sphere v]; exact one_ne_zero))))).abs).bddAbove
    have hsup_le (g₁ g₂ : PosHomMap d) :
        cocycleSupNorm homCocycle g₁ ≤ cocycleSupNorm homCocycle g₂ +
          ⨆ u : USphere[d], |Real.log ‖g₁ u.1‖ - Real.log ‖g₂ u.1‖| := by
      rw [cocycleSupNorm_def, cocycleSupNorm_def]
      refine ciSup_le fun r ↦ ?_
      have htri : |homCocycle g₁ r| ≤
          |homCocycle g₂ r| + |homCocycle g₁ r - homCocycle g₂ r| := by
        simpa [sub_eq_add_neg, add_comm] using
          abs_add_le (homCocycle g₂ r) (homCocycle g₁ r - homCocycle g₂ r)
      let u : USphere[d] := (sphereHomeomorphRaySpace d).symm r
      have hr : sphereHomeomorphRaySpace d u = r := (sphereHomeomorphRaySpace d).apply_symm_apply r
      have hterm2 : |homCocycle g₁ r - homCocycle g₂ r| ≤
          ⨆ u : USphere[d], |Real.log ‖g₁ u.1‖ - Real.log ‖g₂ u.1‖| := by
        rw [← hr, homCocycle_sphereHomeomorphRaySpace, homCocycle_sphereHomeomorphRaySpace]
        exact le_ciSup (hbdd_diff g₁ g₂) u
      exact htri.trans (add_le_add (le_ciSup (hbdd_ray g₂) r) hterm2)
    have hdiff_sup : (⨆ u : USphere[d], |Real.log ‖f u.1‖ - Real.log ‖f₀ u.1‖|) ≤ ε / 2 :=
      ciSup_le hpoint
    have hdiff_sup' : (⨆ u : USphere[d], |Real.log ‖f₀ u.1‖ - Real.log ‖f u.1‖|) ≤ ε / 2 := by
      simpa only [abs_sub_comm] using hdiff_sup
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [hsup_le f₀ f], by linarith [hsup_le f f₀]⟩

private lemma add_pow_le_two_pow_mul_add_pow {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (k : ℕ) :
    (a + b) ^ k ≤ (2 : ℝ) ^ k * (a ^ k + b ^ k) := by
  have hm : a + b ≤ 2 * max a b := by linarith [le_max_left a b, le_max_right a b]
  have h1 : (a + b) ^ k ≤ (2 * max a b) ^ k :=
    pow_le_pow_left₀ (add_nonneg ha hb) hm k
  rw [mul_pow] at h1
  have h2 : max a b ^ k ≤ a ^ k + b ^ k := by
    rcases le_total a b with hab | hba
    · rw [max_eq_right hab]; linarith [pow_nonneg ha k]
    · rw [max_eq_left hba]; linarith [pow_nonneg hb k]
  exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))

/-- `Lemma \ref{lemma:finmom}` (unmapped form): finite `k`-th logarithmic moment of `matrixNormMax`
implies `Integrable` of `(cocycleSupNorm homCocycle (genLeakyReLUPosHom α₁ α₂ h₁ h₂ W)) ^ k`. -/
theorem integrable_cocycleSupNorm_pow_genLeakyReLU_comp {d : ℕ} [NeZero d]
    {μ : Measure GLMat[d]} [IsProbabilityMeasure μ] {k : ℕ}
    {α₁ α₂ : ℝ} (h₁ : α₁ ≠ 0) (h₂ : α₂ ≠ 0)
    (hint : Integrable (fun W : GLMat[d] ↦ (Real.log (matrixNormMax W)) ^ k) μ) :
    Integrable (fun W : GLMat[d] ↦
      (cocycleSupNorm homCocycle (genLeakyReLUPosHom α₁ α₂ h₁ h₂ W)) ^ k) μ := by
  let C : ℝ := max |Real.log (min |α₁| |α₂|)| |Real.log (max |α₁| |α₂|)|
  have hC : 0 ≤ C := le_trans (abs_nonneg _) (le_max_left _ _)
  have hdom : Integrable
      (fun W : GLMat[d] ↦ (2 : ℝ) ^ k * (C ^ k + (Real.log (matrixNormMax W)) ^ k)) μ :=
    ((integrable_const (C ^ k)).add hint).const_mul ((2 : ℝ) ^ k)
  refine hdom.mono'
    (((continuous_cocycleSupNorm_homCocycle d).comp
      (continuous_genLeakyReLUPosHom α₁ α₂ h₁ h₂)).pow k).measurable.aestronglyMeasurable
    (Filter.Eventually.of_forall fun W ↦ ?_)
  have hsup_nn : 0 ≤ cocycleSupNorm homCocycle (genLeakyReLUPosHom α₁ α₂ h₁ h₂ W) := by
    obtain ⟨r₀⟩ := instNonemptyRaySpace d
    exact (abs_nonneg _).trans (le_ciSup
      ((isCompact_range ((continuous_homCocycle.comp
        (continuous_const.prodMk continuous_id)).abs)).bddAbove) r₀)
  have hsup_le : cocycleSupNorm homCocycle (genLeakyReLUPosHom α₁ α₂ h₁ h₂ W) ≤
      C + Real.log (matrixNormMax W) :=
    ciSup_le fun r ↦ abs_homCocycle_genLeakyReLUPosHom_le α₁ α₂ h₁ h₂ W r
  rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hsup_nn k)]
  exact (pow_le_pow_left₀ hsup_nn hsup_le k).trans
    (add_pow_le_two_pow_mul_add_pow hC (log_matrixNormMax_nonneg W) k)

/-- `Lemma \ref{lemma:finmom}`: if `∫ (log N(W))^k dμ(W) < ∞`, then
`∫ c_{hom,sup}(φ_W)^k dμ(W) < ∞` under the pushforward law on `PosHomMap d`. -/
theorem integrable_cocycleSupNorm_pow_genLeakyReLU {d : ℕ} [NeZero d]
    {μ : Measure GLMat[d]} [IsProbabilityMeasure μ] {k : ℕ}
    {α₁ α₂ : ℝ} (h₁ : α₁ ≠ 0) (h₂ : α₂ ≠ 0)
    (hint : Integrable (fun W : GLMat[d] ↦ (Real.log (matrixNormMax W)) ^ k) μ) :
    Integrable (fun f : PosHomMap d ↦ (cocycleSupNorm homCocycle f) ^ k)
      (μ.map (genLeakyReLUPosHom α₁ α₂ h₁ h₂)) :=
  (integrable_map_measure
    (((continuous_cocycleSupNorm_homCocycle d).pow k).measurable.aestronglyMeasurable)
    (continuous_genLeakyReLUPosHom α₁ α₂ h₁ h₂).measurable.aemeasurable).2
    (integrable_cocycleSupNorm_pow_genLeakyReLU_comp h₁ h₂ hint)

/-! ### 3. Smallest Singular Value, Exponent Sharpness,
  and Linear Tail Bound -/

theorem euclidOpNorm_inv_eq_inv_smallestSingularValue {d : ℕ} [NeZero d] (W : GLMat[d]) :
    euclidOpNorm ((W⁻¹ : GLMat[d]) : Mat[d]) = (W.1.smallestSingularValue)⁻¹ := by
  have hdet : IsUnit W.1.det := (Matrix.isUnit_iff_isUnit_det W.1).mp W.isUnit
  have hs_pos : 0 < W.1.smallestSingularValue :=
    (Matrix.smallestSingularValue_pos_iff_isUnit W.1).mpr hdet
  have hinv_eq : ((W⁻¹ : GLMat[d]) : Mat[d]) = W.1⁻¹ := by
    rw [Matrix.GeneralLinearGroup.coe_inv]
  refine le_antisymm ?_ ?_
  · rw [euclidOpNorm_def, hinv_eq]
    refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hs_pos.le) fun x ↦ ?_
    change ‖WithLp.toLp 2 (W.1⁻¹ *ᵥ x.ofLp)‖ ≤ (W.1.smallestSingularValue)⁻¹ * ‖x‖
    exact Matrix.norm_inv_mulVec_le hdet x
  · obtain ⟨u, hu_norm, hu_eq⟩ := Matrix.exists_norm_eq_one_and_eq_smallestSingularValue W.1
    have hact_eq : matAct W.1 u = WithLp.toLp 2 (W.1 *ᵥ u.ofLp) := by ext i; rfl
    have h1 : (1 : ℝ) ≤ euclidOpNorm W⁻¹.1 * W.1.smallestSingularValue := by
      calc (1 : ℝ) = ‖u‖ := hu_norm.symm
        _ = ‖matAct W⁻¹.1 (matAct W.1 u)‖ := by
            rw [← matAct_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, matAct_one]
        _ ≤ euclidOpNorm W⁻¹.1 * ‖matAct W.1 u‖ := norm_matAct_le W⁻¹.1 (matAct W.1 u)
        _ = euclidOpNorm W⁻¹.1 * W.1.smallestSingularValue := by rw [hact_eq, hu_eq]
    exact (inv_le_iff_one_le_mul₀ hs_pos).mpr
      (by linarith [mul_comm (euclidOpNorm W⁻¹.1) W.1.smallestSingularValue])

/-! #### 3a. Exponent Sharpness Witness at `d = 2` -/

private def matTwoMeasurableEquivProd : Mat[2] ≃ᵐ (ℝ × ℝ) × (ℝ × ℝ) where
  toFun W := ((W 0 0, W 0 1), (W 1 0, W 1 1))
  invFun q := Matrix.of ![![q.1.1, q.1.2], ![q.2.1, q.2.2]]
  left_inv W := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  right_inv q := by rcases q with ⟨⟨a, b⟩, ⟨c, d⟩⟩; rfl
  measurable_toFun :=
    ((Matrix.measurable_apply (i := 0) (j := 0)).prodMk
      (Matrix.measurable_apply (i := 0) (j := 1))).prodMk
    ((Matrix.measurable_apply (i := 1) (j := 0)).prodMk
      (Matrix.measurable_apply (i := 1) (j := 1)))
  measurable_invFun := Matrix.measurable_iff.mpr fun i j ↦ by
    fin_cases i <;> fin_cases j <;> dsimp <;> fun_prop

private lemma volume_preserving_matTwoMeasurableEquivProd :
    MeasurePreserving matTwoMeasurableEquivProd (volume : Measure Mat[2])
      (((volume : Measure ℝ).prod (volume : Measure ℝ)).prod
        ((volume : Measure ℝ).prod (volume : Measure ℝ))) := by
  have h1 := (Matrix.volume_preserving_ofMeasurableEquiv (Fin 2) (Fin 2) ℝ).symm
  have h2 := volume_preserving_finTwoArrow (Fin 2 → ℝ)
  have h3 := (volume_preserving_finTwoArrow ℝ).prod (volume_preserving_finTwoArrow ℝ)
  have hcomp := (h3.comp h2).comp h1
  refine hcomp.congr (matTwoMeasurableEquivProd.measurable) (Filter.Eventually.of_forall fun W ↦ ?_)
  rfl

private lemma hasEntryDensities_uniformMatrixMeasure_two :
    HasEntryDensities 2 (uniformMatrixMeasure 2 (fun _ _ ↦ 2) (fun _ _ ↦ 2))
      (fun _ _ ↦ (Icc (-2 : ℝ) 2).indicator (fun _ ↦ 1 / 4)) := by
  let s : Set ℝ := Icc (-2 : ℝ) 2
  let p : Fin 2 → Fin 2 → ℝ → ℝ := fun _ _ ↦ s.indicator (fun _ ↦ 1 / 4)
  refine ⟨fun i j ↦ ⟨measurable_const.indicator measurableSet_Icc,
    fun u ↦ indicator_nonneg (fun _ _ ↦ by norm_num) u, ?_⟩, ?_⟩
  · rw [integral_indicator measurableSet_Icc, setIntegral_const,
    Real.volume_real_Icc_of_le (by norm_num)]
    norm_num
  · rw [uniformMatrixMeasure_def]; congr 2; ext ⟨i, j⟩ : 1; ext A hA
    rw [cond_apply measurableSet_Icc, withDensity_apply _ hA, ← lintegral_indicator hA]
    have hvol : volume s = ENNReal.ofReal 4 := by simp [s, Real.volume_Icc]; norm_num
    have hind : ∀ u : ℝ, A.indicator (fun x ↦ ENNReal.ofReal (p i j x)) u =
        (s ∩ A).indicator (fun _ ↦ ENNReal.ofReal (1 / 4)) u := fun u ↦ by
      by_cases huA : u ∈ A <;> by_cases hus : u ∈ s <;> simp [p, huA, hus]
    rw [lintegral_congr hind, lintegral_indicator (measurableSet_Icc.inter hA),
      setLIntegral_const, hvol, ← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 4)]
    congr 2; norm_num

/-- **Exponent sharpness witness for `smallestSingularValue_linear_bound`**: at `d = 2`, for i.i.d.
`Unif[-2, 2]` entries (`M = 1/4`) and `ε = 1/32`, `(2 √2 M ε)^2 = 1/2048 < 1/1024 ≤
ℙ(s_min(W) ≤ 1/32)`, showing that `ℙ(s_min(W) ≤ ε)` does not satisfy an `O(ε^d)` bound of the form
`(2 √d M ε)^d` and illustrating why the linear-in-`ε` exponent in `Lemma \ref{lemma:singularity}`
is sharp. -/
theorem not_smallestSingularValue_pow_d_bound :
    let μ : Measure Mat[2] := uniformMatrixMeasure 2 (fun _ _ ↦ 2) (fun _ _ ↦ 2)
    let p : Fin 2 → Fin 2 → ℝ → ℝ := fun _ _ ↦ (Icc (-2 : ℝ) 2).indicator (fun _ ↦ 1 / 4)
    HasEntryDensities 2 μ p ∧ EntryDensityAssumptions 2 μ ∧
      (∀ i j u, |p i j u| ≤ 1 / 4) ∧
      (2 * Real.sqrt 2 * (1 / 4 : ℝ) * (1 / 32)) ^ 2 <
        μ.real {W : Mat[2] | W.smallestSingularValue ≤ 1 / 32} := by
  intro μ p
  have hp : HasEntryDensities 2 μ p := hasEntryDensities_uniformMatrixMeasure_two
  have hEDA : EntryDensityAssumptions 2 μ :=
    uniformMatrixMeasure_entryDensityAssumptions 2 _ _ (fun _ _ ↦ by norm_num)
      (fun _ _ ↦ by norm_num)
  have hbnd : ∀ i j u, |p i j u| ≤ 1 / 4 := fun i j u ↦ by
    by_cases hu : u ∈ Icc (-2 : ℝ) 2 <;> simp [p, hu]
  refine ⟨hp, hEDA, hbnd, ?_⟩
  let E : Set Mat[2] := {W : Mat[2] | W 0 0 ∈ Icc 1 2 ∧ W 0 1 ∈ Icc (-1) 1 ∧
    W 1 0 ∈ Icc (-1) 1 ∧
    W 1 1 ∈ Icc (W 0 1 * W 1 0 / W 0 0 - 1 / 32) (W 0 1 * W 1 0 / W 0 0 + 1 / 32)}
  have hE_meas : MeasurableSet E := by
    have hm00 : Measurable fun W : Mat[2] ↦ W 0 0 := Matrix.measurable_apply (i := 0) (j := 0)
    have hm01 : Measurable fun W : Mat[2] ↦ W 0 1 := Matrix.measurable_apply (i := 0) (j := 1)
    have hm10 : Measurable fun W : Mat[2] ↦ W 1 0 := Matrix.measurable_apply (i := 1) (j := 0)
    have hm11 : Measurable fun W : Mat[2] ↦ W 1 1 := Matrix.measurable_apply (i := 1) (j := 1)
    have hmid : Measurable fun W : Mat[2] ↦ W 0 1 * W 1 0 / W 0 0 := (hm01.mul hm10).div hm00
    exact (measurableSet_Icc.preimage hm00).inter
      ((measurableSet_Icc.preimage hm01).inter
        ((measurableSet_Icc.preimage hm10).inter
          ((measurableSet_le (hmid.sub measurable_const) hm11).inter
            (measurableSet_le hm11 (hmid.add measurable_const)))))
  have hE_sub : E ⊆ {W : Mat[2] | W.smallestSingularValue ≤ 1 / 32} := by
    intro W hW
    rcases hW with ⟨⟨h00_lo, _⟩, _, _, ⟨h11_lo, h11_hi⟩⟩
    have h00_pos : 0 < W 0 0 := by linarith
    let v : Euc[2] := WithLp.toLp 2 ![-W 0 1, W 0 0]
    have hv_sq : ‖v‖ ^ 2 = (-W 0 1) ^ 2 + (W 0 0) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [v]
    have hv_ge_one : 1 ≤ ‖v‖ := by
      have h1 : (1 : ℝ) ^ 2 ≤ ‖v‖ ^ 2 := by nlinarith [sq_nonneg (-W 0 1)]
      nlinarith [norm_nonneg v]
    have hv_ne : v ≠ 0 := norm_ne_zero_iff.mp (by linarith)
    have hw00_le_v : W 0 0 ≤ ‖v‖ := by
      have h1 : (W 0 0) ^ 2 ≤ ‖v‖ ^ 2 := by nlinarith [sq_nonneg (-W 0 1)]
      nlinarith [norm_nonneg v]
    have hWv0 : (matAct W v).ofLp 0 = 0 := by
      change (W *ᵥ ![-W 0 1, W 0 0]) 0 = 0
      simp [Matrix.mulVec, Fin.sum_univ_two, dotProduct]; ring
    have hWv1 : (matAct W v).ofLp 1 = W 0 0 * (W 1 1 - W 0 1 * W 1 0 / W 0 0) := by
      change (W *ᵥ ![-W 0 1, W 0 0]) 1 = _
      simp [Matrix.mulVec, Fin.sum_univ_two, dotProduct]
      field_simp [h00_pos.ne']; ring
    have hWv_norm : ‖matAct W v‖ = W 0 0 * |W 1 1 - W 0 1 * W 1 0 / W 0 0| := by
      have hsq : ‖matAct W v‖ ^ 2 = (W 0 0 * |W 1 1 - W 0 1 * W 1 0 / W 0 0|) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, hWv0, hWv1]
        simp [mul_pow, sq_abs]
      have hrhs : 0 ≤ W 0 0 * |W 1 1 - W 0 1 * W 1 0 / W 0 0| := by positivity
      nlinarith [norm_nonneg (matAct W v)]
    have habs_le : |W 1 1 - W 0 1 * W 1 0 / W 0 0| ≤ 1 / 32 :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    let u : USphere[2] := ⟨‖v‖⁻¹ • v, mem_sphere_zero_iff_norm.mpr
      (by simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv_ne)])⟩
    have hWu : ‖matAct W u.1‖ ≤ 1 / 32 := by
      change ‖matAct W (‖v‖⁻¹ • v)‖ ≤ 1 / 32
      rw [matAct_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg v)),
        inv_mul_eq_div, div_le_iff₀ (by linarith), hWv_norm]
      calc W 0 0 * |W 1 1 - W 0 1 * W 1 0 / W 0 0|
          ≤ ‖v‖ * (1 / 32) := mul_le_mul hw00_le_v habs_le (abs_nonneg _) (norm_nonneg v)
        _ = 1 / 32 * ‖v‖ := mul_comm _ _
    have hact_eq : WithLp.toLp 2 (W *ᵥ u.1.ofLp) = matAct W u.1 := by ext i; rfl
    exact (Matrix.smallestSingularValue_le_of_norm_eq_one W (norm_eq_of_mem_sphere u)).trans
      (by rw [hact_eq]; exact hWu)
  have hE_cube : ∀ W ∈ E, ∀ i j : Fin 2, W i j ∈ Icc (-2 : ℝ) 2 := by
    intro W hW i j
    rcases hW with ⟨⟨h00_lo, h00_hi⟩, ⟨h01_lo, h01_hi⟩, ⟨h10_lo, h10_hi⟩, ⟨h11_lo, h11_hi⟩⟩
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one]
    · exact ⟨by linarith, h00_hi⟩
    · exact ⟨by linarith, by linarith⟩
    · exact ⟨by linarith, by linarith⟩
    · have hprod_abs : |W 0 1 * W 1 0| ≤ 1 := by
        rw [abs_mul]; nlinarith [abs_le.mpr ⟨h01_lo, h01_hi⟩, abs_le.mpr ⟨h10_lo, h10_hi⟩,
          abs_nonneg (W 0 1), abs_nonneg (W 1 0)]
      have hdiv_abs : |W 0 1 * W 1 0 / W 0 0| ≤ 1 := by
        rw [abs_div, abs_of_pos (by linarith : 0 < W 0 0), div_le_iff₀ (by linarith)]
        linarith
      have hdiv_b := abs_le.mp hdiv_abs
      exact ⟨by linarith, by linarith⟩
  have hvol_E : (volume : Measure Mat[2]) E = ENNReal.ofReal (1 / 4) := by
    let E' : Set ((ℝ × ℝ) × (ℝ × ℝ)) :=
      {q | q.1.1 ∈ Icc 1 2 ∧ q.1.2 ∈ Icc (-1) 1 ∧ q.2.1 ∈ Icc (-1) 1 ∧
        q.2.2 ∈ Icc (q.1.2 * q.2.1 / q.1.1 - 1 / 32) (q.1.2 * q.2.1 / q.1.1 + 1 / 32)}
    have hpre : matTwoMeasurableEquivProd.symm ⁻¹' E = E' := by
      ext q; rcases q with ⟨⟨a, b⟩, ⟨c, d⟩⟩; rfl
    have hE'_meas : MeasurableSet E' :=
      hpre ▸ matTwoMeasurableEquivProd.symm.measurable hE_meas
    rw [← volume_preserving_matTwoMeasurableEquivProd.symm.measure_preimage
        hE_meas.nullMeasurableSet,
      hpre, ← lintegral_indicator_one hE'_meas]
    change (∫⁻ q, E'.indicator (fun _ ↦ 1) q ∂_) = _
    rw [lintegral_prod _ (measurable_const.indicator hE'_meas).aemeasurable]
    have hprod2 : ∀ ab : ℝ × ℝ,
        (∫⁻ cd : ℝ × ℝ, E'.indicator (fun _ ↦ 1) (ab, cd) ∂(volume.prod volume)) =
          ∫⁻ c : ℝ, ∫⁻ d : ℝ, E'.indicator (fun _ ↦ 1) (ab, (c, d)) ∂volume ∂volume := fun ab ↦
      lintegral_prod _ ((measurable_const.indicator hE'_meas).comp
        (measurable_const.prodMk measurable_id)).aemeasurable
    simp_rw [hprod2]
    have hinner : ∀ (a b c : ℝ),
        (∫⁻ d : ℝ, E'.indicator (fun _ ↦ 1) ((a, b), (c, d)) ∂volume) =
          (Icc (1 : ℝ) 2).indicator (fun _ ↦
            (Icc (-1 : ℝ) 1).indicator (fun _ ↦
              (Icc (-1 : ℝ) 1).indicator (fun _ ↦ ENNReal.ofReal (1 / 16)) c) b) a := by
      intro a b c
      by_cases ha : a ∈ Icc (1 : ℝ) 2
      · by_cases hb : b ∈ Icc (-1 : ℝ) 1
        · by_cases hc : c ∈ Icc (-1 : ℝ) 1
          · simp only [ha, hb, hc, indicator_of_mem]
            have heq : ∀ d : ℝ, E'.indicator (fun _ ↦ (1 : ℝ≥0∞)) ((a, b), (c, d)) =
                (Icc (b * c / a - 1 / 32) (b * c / a + 1 / 32)).indicator (fun _ ↦ 1) d := by
              intro d; by_cases hd : d ∈ Icc (b * c / a - 1 / 32) (b * c / a + 1 / 32)
              · rw [indicator_of_mem (⟨ha, hb, hc, hd⟩ : ((a, b), (c, d)) ∈ E'),
                  indicator_of_mem hd]
              · rw [indicator_of_notMem (s := E') (fun h ↦ hd h.2.2.2), indicator_of_notMem hd]
            rw [lintegral_congr heq]
            change (∫⁻ d : ℝ, (Icc (b * c / a - 1 / 32) (b * c / a + 1 / 32)).indicator 1 d
              ∂volume) = _
            rw [lintegral_indicator_one measurableSet_Icc, Real.volume_Icc]
            congr 1; ring
          · have heq : ∀ d : ℝ, E'.indicator (fun _ ↦ (1 : ℝ≥0∞)) ((a, b), (c, d)) = 0 :=
              fun d ↦ indicator_of_notMem (s := E') (fun h ↦ hc h.2.2.1) _
            rw [lintegral_congr heq]; simp [ha, hb, hc]
        · have heq : ∀ d : ℝ, E'.indicator (fun _ ↦ (1 : ℝ≥0∞)) ((a, b), (c, d)) = 0 :=
            fun d ↦ indicator_of_notMem (s := E') (fun h ↦ hb h.2.1) _
          rw [lintegral_congr heq]; simp [ha, hb]
      · have heq : ∀ d : ℝ, E'.indicator (fun _ ↦ (1 : ℝ≥0∞)) ((a, b), (c, d)) = 0 :=
          fun d ↦ indicator_of_notMem (s := E') (fun h ↦ ha h.1) _
        rw [lintegral_congr heq]; simp [ha]
    simp_rw [hinner]
    have hstep1 : ∀ (a b : ℝ),
        (∫⁻ c : ℝ, (Icc (1 : ℝ) 2).indicator (fun _ ↦
          (Icc (-1 : ℝ) 1).indicator (fun _ ↦
            (Icc (-1 : ℝ) 1).indicator (fun _ ↦ ENNReal.ofReal (1 / 16)) c) b) a ∂volume) =
          (Icc (1 : ℝ) 2).indicator (fun _ ↦
            (Icc (-1 : ℝ) 1).indicator (fun _ ↦ ENNReal.ofReal (1 / 8)) b) a := by
      intro a b
      by_cases ha : a ∈ Icc (1 : ℝ) 2 <;> by_cases hb : b ∈ Icc (-1 : ℝ) 1
      · simp only [ha, hb, indicator_of_mem, lintegral_indicator measurableSet_Icc,
          setLIntegral_const, Real.volume_Icc]
        rw [← ENNReal.ofReal_mul (by norm_num)]
        congr 1; norm_num
      · simp [ha, hb]
      · simp [ha]
      · simp [ha]
    simp_rw [hstep1]
    have hstep2 : ∀ a : ℝ,
        (∫⁻ b : ℝ, (Icc (1 : ℝ) 2).indicator (fun _ ↦
          (Icc (-1 : ℝ) 1).indicator (fun _ ↦ ENNReal.ofReal (1 / 8)) b) a ∂volume) =
          (Icc (1 : ℝ) 2).indicator (fun _ ↦ ENNReal.ofReal (1 / 4)) a := by
      intro a
      by_cases ha : a ∈ Icc (1 : ℝ) 2
      · simp only [ha, indicator_of_mem, lintegral_indicator measurableSet_Icc,
          setLIntegral_const, Real.volume_Icc]
        rw [← ENNReal.ofReal_mul (by norm_num)]
        congr 1; norm_num
      · have hzero : ∀ b : ℝ, (Icc (1 : ℝ) 2).indicator (fun _ ↦
            (Icc (-1 : ℝ) 1).indicator (fun _ ↦ ENNReal.ofReal (1 / 8)) b) a = 0 :=
          fun b ↦ indicator_of_notMem ha _
        rw [lintegral_congr hzero, lintegral_zero, indicator_of_notMem ha]
    have hprod1 :
        (∫⁻ ab : ℝ × ℝ, (Icc (1 : ℝ) 2).indicator (fun _ ↦
          (Icc (-1 : ℝ) 1).indicator (fun _ ↦ ENNReal.ofReal (1 / 8)) ab.2) ab.1
          ∂(volume.prod volume)) =
          ∫⁻ a : ℝ, ∫⁻ b : ℝ, (Icc (1 : ℝ) 2).indicator (fun _ ↦
            (Icc (-1 : ℝ) 1).indicator (fun _ ↦ ENNReal.ofReal (1 / 8)) b) a
            ∂volume ∂volume :=
      lintegral_prod _
        (((measurable_const.indicator measurableSet_Icc).comp measurable_snd).indicator
          (measurableSet_Icc.preimage measurable_fst)).aemeasurable
    rw [hprod1, lintegral_congr hstep2, lintegral_indicator measurableSet_Icc, setLIntegral_const,
      Real.volume_Icc, ← ENNReal.ofReal_mul (by norm_num)]
    congr 1; norm_num
  have hμ_E : μ E = ENNReal.ofReal (1 / 1024) := by
    rw [hp.eq_volume_withDensity, withDensity_apply _ hE_meas]
    have hd_eq : ∀ W ∈ E,
        ENNReal.ofReal (∏ ij : Fin 2 × Fin 2, p ij.1 ij.2 (W ij.1 ij.2)) =
          ENNReal.ofReal (1 / 256) := by
      intro W hW
      have hprod : (∏ ij : Fin 2 × Fin 2, p ij.1 ij.2 (W ij.1 ij.2)) = 1 / 256 := by
        simp only [Fintype.prod_prod_type, Fin.prod_univ_two, p]
        rw [indicator_of_mem (hE_cube W hW 0 0), indicator_of_mem (hE_cube W hW 0 1),
          indicator_of_mem (hE_cube W hW 1 0), indicator_of_mem (hE_cube W hW 1 1)]
        norm_num
      rw [hprod]
    rw [setLIntegral_congr_fun hE_meas hd_eq,
      setLIntegral_const, hvol_E, ← ENNReal.ofReal_mul (by norm_num)]
    congr 1; norm_num
  have _ : IsProbabilityMeasure μ := hp.isProbabilityMeasure
  have hμ_real_ge : (1 / 1024 : ℝ) ≤ μ.real {W : Mat[2] | W.smallestSingularValue ≤ 1 / 32} := by
    have hle : ENNReal.ofReal (1 / 1024) ≤ μ {W : Mat[2] | W.smallestSingularValue ≤ 1 / 32} :=
      hμ_E ▸ measure_mono hE_sub
    exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top μ _)).mp hle
  have hlhs_val : (2 * Real.sqrt 2 * (1 / 4 : ℝ) * (1 / 32)) ^ 2 = 1 / 2048 := by
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    calc (2 * Real.sqrt 2 * (1 / 4 : ℝ) * (1 / 32)) ^ 2
        = Real.sqrt 2 ^ 2 * (1 / 64) ^ 2 := by ring
      _ = 2 * (1 / 64) ^ 2 := by rw [hsq]
      _ = 1 / 2048 := by norm_num
  linarith

/-! #### 3b. Linear Tail Upper Bound -/

private def cofRow {d : ℕ} (j : Fin d) (W : Mat[d]) (i : Fin d) : ℝ :=
  W.adjugate j i

private lemma cofRow_eq_of_col_ne {d : ℕ} (j : Fin d) {W₁ W₂ : Mat[d]}
    (h : ∀ r s, s ≠ j → W₁ r s = W₂ r s) : cofRow j W₁ = cofRow j W₂ := by
  ext i
  have h1 : cofRow j W₁ i = (W₁.transpose.updateRow j (Pi.single i 1)).det := by
    change W₁.adjugate.transpose i j = _
    rw [Matrix.adjugate_transpose, Matrix.adjugate_apply]
  have h2 : cofRow j W₂ i = (W₂.transpose.updateRow j (Pi.single i 1)).det := by
    change W₂.adjugate.transpose i j = _
    rw [Matrix.adjugate_transpose, Matrix.adjugate_apply]
  rw [h1, h2]
  congr 1; ext r s
  by_cases hr : r = j
  · subst hr; simp [Matrix.updateRow_self]
  · simp only [Matrix.updateRow_ne hr, Matrix.transpose_apply]
    exact h s r hr

private lemma sum_cofRow_mul_col_eq_zero {d : ℕ} (j : Fin d) (W : Mat[d]) {k : Fin d}
    (hk : k ≠ j) : ∑ i : Fin d, cofRow j W i * W i k = 0 := by
  have h := congrFun (congrFun (Matrix.adjugate_mul W) j) k
  simpa [cofRow, Matrix.mul_apply, Matrix.one_apply, hk.symm] using h

private lemma sum_cofRow_mul_col_self {d : ℕ} (j : Fin d) (W : Mat[d]) :
    ∑ i : Fin d, cofRow j W i * W i j = W.det := by
  have h := congrFun (congrFun (Matrix.adjugate_mul W) j) j
  simpa [cofRow, Matrix.mul_apply, Matrix.one_apply] using h

private lemma sum_cofRow_mul_matAct {d : ℕ} (j : Fin d) (W : Mat[d]) (x : Euc[d]) :
    ∑ i : Fin d, cofRow j W i * (matAct W x).ofLp i = W.det * x.ofLp j := by
  have hact : ∀ i : Fin d, (matAct W x).ofLp i = ∑ k : Fin d, W i k * x.ofLp k := fun _ ↦ rfl
  simp_rw [hact, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hterm : ∀ k : Fin d, (∑ i : Fin d, cofRow j W i * (W i k * x.ofLp k)) =
      (∑ i : Fin d, cofRow j W i * W i k) * x.ofLp k := fun k ↦ by
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ by ring
  simp_rw [hterm]
  rw [Finset.sum_eq_single j]
  · rw [sum_cofRow_mul_col_self]
  · intro k _ hk; rw [sum_cofRow_mul_col_eq_zero j W hk, zero_mul]
  · intro hj; exact absurd (Finset.mem_univ j) hj

private def argmaxAbsAux (d : ℕ) [NeZero d] (v : Fin d → ℝ) : ℕ → Fin d
  | 0 => 0
  | k + 1 =>
    let prev := argmaxAbsAux d v k
    let cur : Fin d := Fin.ofNat d k
    if |v prev| < |v cur| then cur else prev

private def argmaxAbs {d : ℕ} [NeZero d] (v : Fin d → ℝ) : Fin d :=
  argmaxAbsAux d v d

private lemma abs_le_abs_argmaxAbs {d : ℕ} [NeZero d] (v : Fin d → ℝ) (i : Fin d) :
    |v i| ≤ |v (argmaxAbs v)| := by
  have hinv : ∀ k : ℕ, ∀ j : Fin d, j.1 < k → |v j| ≤ |v (argmaxAbsAux d v k)| := by
    intro k
    induction k with
    | zero => intro j hj; omega
    | succ k ih =>
      intro j hj
      dsimp only [argmaxAbsAux]
      split_ifs with hlt
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hjk | rfl
        · exact (ih j hjk).trans hlt.le
        · have hcur : Fin.ofNat d j.1 = j := Fin.ext (Nat.mod_eq_of_lt j.2)
          rw [hcur]
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hjk | hjeq
        · exact ih j hjk
        · have hcur : Fin.ofNat d k = j := Fin.ext (by rw [← hjeq]; exact Nat.mod_eq_of_lt j.2)
          rw [← hcur]; exact le_of_not_gt hlt
  exact hinv d i i.2

private def cofCenter {d : ℕ} (j i₀ : Fin d) (W : Mat[d]) : ℝ :=
  -(∑ i ∈ Finset.univ.erase i₀, cofRow j W i * W i j) / cofRow j W i₀

private lemma cofCenter_eq_of_ne {d : ℕ} (j i₀ : Fin d) {W₁ W₂ : Mat[d]}
    (h : ∀ r s, (r, s) ≠ (i₀, j) → W₁ r s = W₂ r s) : cofCenter j i₀ W₁ = cofCenter j i₀ W₂ := by
  have hrow : cofRow j W₁ = cofRow j W₂ := cofRow_eq_of_col_ne j fun r s hs ↦
    h r s (fun heq ↦ hs (congrArg Prod.snd heq))
  simp only [cofCenter, hrow]
  congr 2
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi_ne : i ≠ i₀ := (Finset.mem_erase.mp hi).1
  rw [h i j (fun heq ↦ hi_ne (congrArg Prod.fst heq))]

private lemma measurable_cofRow {d : ℕ} (j i : Fin d) :
    Measurable (fun W : Mat[d] ↦ cofRow j W i) := by
  simp only [cofRow, Matrix.adjugate_apply]
  refine (Continuous.matrix_det (R := ℝ) ?_).measurable
  refine continuous_pi fun r ↦ continuous_pi fun s ↦ ?_
  by_cases hr : r = i
  · subst hr; simp only [Matrix.updateRow_self]; exact continuous_const
  · simp only [Matrix.updateRow_ne hr]; exact continuous_apply_apply _ _

private lemma measurable_argmaxAbs_cofRow {d : ℕ} [NeZero d] (j : Fin d) :
    Measurable (fun W : Mat[d] ↦ argmaxAbs (cofRow j W)) := by
  have hind : ∀ k : ℕ, Measurable (fun W : Mat[d] ↦ argmaxAbsAux d (cofRow j W) k) := by
    intro k
    induction k with
    | zero => exact measurable_const
    | succ k ih =>
      dsimp only [argmaxAbsAux]
      have hpred : MeasurableSet
          {W : Mat[d] | |cofRow j W (argmaxAbsAux d (cofRow j W) k)| <
            |cofRow j W (Fin.ofNat d k)|} := by
        have hprev_val :
            Measurable (fun W : Mat[d] ↦ cofRow j W (argmaxAbsAux d (cofRow j W) k)) := by
          have heq : (fun W : Mat[d] ↦ cofRow j W (argmaxAbsAux d (cofRow j W) k)) =
              fun W ↦ ∑ r : Fin d,
                if argmaxAbsAux d (cofRow j W) k = r then cofRow j W r else 0 := by
            ext W
            rw [Finset.sum_eq_single (argmaxAbsAux d (cofRow j W) k)]
            · simp
            · intro r _ hr; simp [Ne.symm hr]
            · intro hmem; exact absurd (Finset.mem_univ _) hmem
          rw [heq]
          refine Finset.measurable_sum _ fun r _ ↦ ?_
          exact (measurable_cofRow j r).ite (ih (measurableSet_singleton r)) measurable_const
        exact measurableSet_lt (continuous_abs.measurable.comp hprev_val)
          (continuous_abs.measurable.comp (measurable_cofRow j (Fin.ofNat d k)))
      exact measurable_const.ite hpred ih
  exact hind d

private lemma measurable_cofCenter {d : ℕ} (j i₀ : Fin d) :
    Measurable (fun W : Mat[d] ↦ cofCenter j i₀ W) :=
  ((Finset.measurable_sum _ fun i _ ↦
    (measurable_cofRow j i).mul (Matrix.measurable_apply (i := i) (j := j))).neg).div
    (measurable_cofRow j i₀)

private lemma mem_Icc_cofCenter_of_norm_matAct_le {d : ℕ} [NeZero d] {W : Mat[d]}
    (hdet : W.det ≠ 0) {x : USphere[d]} {ε : ℝ} (hε : 0 < ε) (hx : ‖matAct W x.1‖ ≤ ε)
    {j : Fin d} (hxj : 1 / Real.sqrt d ≤ |x.1.ofLp j|) :
    let i₀ := argmaxAbs (cofRow j W)
    cofRow j W i₀ ≠ 0 ∧
      W i₀ j ∈ Icc (cofCenter j i₀ W - (d : ℝ) * ε) (cofCenter j i₀ W + (d : ℝ) * ε) := by
  intro i₀
  let c : Fin d → ℝ := cofRow j W
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  have hsqrt_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd_pos
  have hdet_sum : W.det = ∑ i : Fin d, c i * W i j := (sum_cofRow_mul_col_self j W).symm
  have hci₀_ne : c i₀ ≠ 0 := by
    intro h0; apply hdet; rw [hdet_sum]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hi : |c i| ≤ 0 := by simpa [i₀, c, h0] using abs_le_abs_argmaxAbs c i
    rw [abs_eq_zero.mp (le_antisymm hi (abs_nonneg _)), zero_mul]
  have hcs : (∑ i : Fin d, c i * (matAct W x.1).ofLp i) ^ 2 ≤
      (Real.sqrt d * |c i₀| * ε) ^ 2 := by
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d))
      (fun i ↦ c i) (fun i ↦ (matAct W x.1).ofLp i)
    have h2 : ∑ i : Fin d, c i ^ 2 ≤ (d : ℝ) * c i₀ ^ 2 := by
      calc ∑ i : Fin d, c i ^ 2 ≤ ∑ _ : Fin d, c i₀ ^ 2 :=
            Finset.sum_le_sum fun i _ ↦ by
              rw [← sq_abs (c i), ← sq_abs (c i₀)]
              exact pow_le_pow_left₀ (abs_nonneg _) (abs_le_abs_argmaxAbs c i) 2
        _ = (d : ℝ) * c i₀ ^ 2 := by simp
    have h3 : ∑ i : Fin d, (matAct W x.1).ofLp i ^ 2 ≤ ε ^ 2 := by
      have hnorm_sq : ∑ i : Fin d, (matAct W x.1).ofLp i ^ 2 = ‖matAct W x.1‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]; simp_rw [Real.norm_eq_abs, sq_abs]
      rw [hnorm_sq]
      exact pow_le_pow_left₀ (norm_nonneg _) hx 2
    calc (∑ i : Fin d, c i * (matAct W x.1).ofLp i) ^ 2
        ≤ (∑ i : Fin d, c i ^ 2) * (∑ i : Fin d, (matAct W x.1).ofLp i ^ 2) := h1
      _ ≤ ((d : ℝ) * c i₀ ^ 2) * ε ^ 2 :=
          mul_le_mul h2 h3 (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)
      _ = (Real.sqrt d * |c i₀| * ε) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt hd_pos.le, sq_abs]
  have habs_inner : |∑ i : Fin d, c i * (matAct W x.1).ofLp i| ≤ Real.sqrt d * |c i₀| * ε := by
    have hrhs : 0 ≤ Real.sqrt d * |c i₀| * ε := by positivity
    nlinarith [sq_abs (∑ i : Fin d, c i * (matAct W x.1).ofLp i),
      abs_nonneg (∑ i : Fin d, c i * (matAct W x.1).ofLp i)]
  have hdet_le : |W.det| ≤ (d : ℝ) * |c i₀| * ε := by
    have h1 : |W.det| * (1 / Real.sqrt d) ≤ Real.sqrt d * |c i₀| * ε := by
      calc |W.det| * (1 / Real.sqrt d)
          ≤ |W.det| * |x.1.ofLp j| :=
            mul_le_mul_of_nonneg_left hxj (abs_nonneg _)
        _ = |W.det * x.1.ofLp j| := (abs_mul _ _).symm
        _ = |∑ i : Fin d, c i * (matAct W x.1).ofLp i| := by
            rw [sum_cofRow_mul_matAct]
        _ ≤ Real.sqrt d * |c i₀| * ε := habs_inner
    have h2 := mul_le_mul_of_nonneg_right h1 hsqrt_pos.le
    have hcancel : |W.det| * (1 / Real.sqrt d) * Real.sqrt d = |W.det| := by
      field_simp [hsqrt_pos.ne']
    have hrhs_eq : Real.sqrt d * |c i₀| * ε * Real.sqrt d = (d : ℝ) * |c i₀| * ε := by
      calc Real.sqrt d * |c i₀| * ε * Real.sqrt d
          = (Real.sqrt d * Real.sqrt d) * |c i₀| * ε := by ring
        _ = (d : ℝ) * |c i₀| * ε := by rw [Real.mul_self_sqrt hd_pos.le]
    linarith
  have hsplit : W.det = c i₀ * W i₀ j + ∑ i ∈ Finset.univ.erase i₀, c i * W i j := by
    rw [hdet_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
  have hdiff_le : |W i₀ j - cofCenter j i₀ W| ≤ (d : ℝ) * ε := by
    have hci₀_pos : 0 < |c i₀| := abs_pos.mpr hci₀_ne
    have hmul_eq : c i₀ * (W i₀ j - cofCenter j i₀ W) = W.det := by
      rw [hsplit]; dsimp only [cofCenter, c]
      have hne' : cofRow j W i₀ ≠ 0 := hci₀_ne
      field_simp [hne']; ring
    have heq : |c i₀| * |W i₀ j - cofCenter j i₀ W| = |W.det| := by
      rw [← abs_mul, hmul_eq]
    rw [← mul_le_mul_iff_right₀ hci₀_pos, heq]
    calc |W.det| ≤ (d : ℝ) * |c i₀| * ε := hdet_le
      _ = |c i₀| * ((d : ℝ) * ε) := by ring
  refine ⟨hci₀_ne, ?_⟩
  rcases abs_le.mp hdiff_le with ⟨hlo, hhi⟩
  exact ⟨by linarith, by linarith⟩

private lemma measure_det_eq_zero_of_hasEntryDensities {d : ℕ} {μ : Measure Mat[d]}
    {p : Fin d → Fin d → ℝ → ℝ} (hp : HasEntryDensities d μ p) :
    μ {W : Mat[d] | W.det = 0} = 0 := by
  have hμ_ac : μ ≪ (volume : Measure Mat[d]) :=
    hp.eq_volume_withDensity ▸ withDensity_absolutelyContinuous _ _
  refine hμ_ac ?_
  let e : (Fin d × Fin d → ℝ) ≃ᵐ Mat[d] :=
    { toFun := fun f ↦ Matrix.of fun i j ↦ f (i, j)
      invFun := fun W pq ↦ W pq.1 pq.2
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      measurable_toFun := Matrix.measurable_iff.mpr fun i j ↦ measurable_pi_apply (i, j)
      measurable_invFun := Measurable.of_eval fun pq ↦ Matrix.measurable_apply (i := pq.1) (j :=
        pq.2) }
  have hmp : MeasurePreserving e (Measure.pi fun _ : Fin d × Fin d ↦ (volume : Measure ℝ))
      (volume : Measure Mat[d]) := by
    let s : (Fin d × Fin d) ≃ (Σ _ : Fin d, Fin d) := (Equiv.sigmaEquivProd (Fin d) (Fin d)).symm
    have h1 := measurePreserving_piCongrLeft (fun _ : (Σ _ : Fin d, Fin d) ↦ (volume : Measure ℝ)) s
    have h2 := TauCeti.measurePreserving_piCurry
      (fun _ : Fin d ↦ fun _ : Fin d ↦ (volume : Measure ℝ))
    have h3 := Matrix.volume_preserving_ofMeasurableEquiv (Fin d) (Fin d) ℝ
    simp only [volume_pi] at h3
    refine ((h3.comp h2).comp h1).congr e.measurable (Filter.Eventually.of_forall fun f ↦ ?_)
    ext i j; simp only [Function.comp_apply, e, MeasurableEquiv.coe_mk, Matrix.of_apply,
      Matrix.ofMeasurableEquiv_apply, MeasurableEquiv.coe_piCurry, Sigma.curry, s]
    exact (MeasurableEquiv.piCongrLeft_apply_apply
      (β := fun _ : (Σ _ : Fin d, Fin d) ↦ ℝ) s f ⟨i, j⟩).symm
  rw [← hmp.measure_preimage_equiv]
  let P : MvPolynomial (Fin d × Fin d) ℝ := (Matrix.mvPolynomialX (Fin d) (Fin d) ℝ).det
  have hpre : (e ⁻¹' {W : Mat[d] | W.det = 0}) =
      {f : Fin d × Fin d → ℝ | MvPolynomial.eval f P = 0} := by
    ext f; change (Matrix.of fun i j ↦ f (i, j)).det = 0 ↔ MvPolynomial.eval f P = 0
    have hev : (MvPolynomial.eval f).mapMatrix (Matrix.mvPolynomialX (Fin d) (Fin d) ℝ) =
        Matrix.of fun i j ↦ f (i, j) := by ext i j; simp [Matrix.mvPolynomialX]
    rw [← hev, RingHom.map_det]
  rw [hpre]
  exact MvPolynomial.measure_pi_setOfPred_eval_eq_zero (fun _ ↦ (volume : Measure ℝ)) P
    (Matrix.det_mvPolynomialX_ne_zero (Fin d) ℝ)

/-- **Lemma `\label{lemma:singularity}` (`LLNandCLTProof.tex:441-448`)**:
under independent entry densities bounded above by `M > 0`, for every `ε > 0` and `d ≥ 1`,
`ℙ(s_min(W) ≤ ε) ≤ 2 d^2 M ε`. -/
theorem smallestSingularValue_linear_bound {d : ℕ} [NeZero d] {μ : Measure Mat[d]}
    {p : Fin d → Fin d → ℝ → ℝ} (hp : HasEntryDensities d μ p) {M : ℝ} (hM0 : 0 < M)
    (hM : ∀ i j u, p i j u ≤ M) {ε : ℝ} (hε : 0 < ε) :
    μ.real {W : Mat[d] | W.smallestSingularValue ≤ ε} ≤ 2 * (d : ℝ) ^ 2 * M * ε := by
  have _ : IsProbabilityMeasure μ := hp.isProbabilityMeasure
  rw [Measure.real]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  let ν : Fin d × Fin d → Measure ℝ := fun pq ↦
    volume.withDensity (fun u ↦ ENNReal.ofReal (p pq.1 pq.2 u))
  have hν_prob : ∀ pq : Fin d × Fin d, IsProbabilityMeasure (ν pq) := by
    intro pq
    have hint : Integrable (p pq.1 pq.2) volume := by
      by_contra hnot; linarith [integral_undef hnot, (hp.1 pq.1 pq.2).2.2]
    refine ⟨?_⟩; rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall (hp.1 pq.1 pq.2).2.1),
      (hp.1 pq.1 pq.2).2.2, ENNReal.ofReal_one]
  let toMat : (Fin d × Fin d → ℝ) → Mat[d] := fun f ↦ Matrix.of fun i j ↦ f (i, j)
  have htoMat_meas : Measurable toMat :=
    Matrix.measurable_iff.mpr fun i j ↦ measurable_pi_apply (i, j)
  let S : Set Mat[d] := {W : Mat[d] | W.smallestSingularValue ≤ ε}
  let E : Fin d → Set Mat[d] := fun j ↦
    {W : Mat[d] | W.det ≠ 0 ∧ ∃ x : USphere[d], ‖matAct W x.1‖ ≤ ε ∧ 1 / Real.sqrt d ≤ |x.1.ofLp j|}
  have hS_sub : S ⊆ {W : Mat[d] | W.det = 0} ∪ ⋃ j : Fin d, E j := by
    intro W hW
    by_cases hdet : W.det = 0
    · exact Or.inl hdet
    · right
      obtain ⟨v, hv_norm, hv_eq⟩ := Matrix.exists_norm_eq_one_and_eq_smallestSingularValue W
      let x : USphere[d] := ⟨v, mem_sphere_zero_iff_norm.mpr hv_norm⟩
      have hW_le : W.smallestSingularValue ≤ ε := hW
      have hact_eq : matAct W x.1 = WithLp.toLp 2 (W *ᵥ v.ofLp) := by ext i; rfl
      have hx_le : ‖matAct W x.1‖ ≤ ε := by
        rw [hact_eq, hv_eq]; exact hW_le
      have hsum_sq : ∑ j : Fin d, x.1.ofLp j ^ 2 = 1 := by
        have h1 : ‖x.1‖ ^ 2 = 1 := by rw [norm_eq_of_mem_sphere x]; norm_num
        rw [EuclideanSpace.norm_sq_eq] at h1
        simpa only [Real.norm_eq_abs, sq_abs] using h1
      have hex_j : ∃ j : Fin d, 1 ≤ (d : ℝ) * x.1.ofLp j ^ 2 := by
        by_contra hall; push Not at hall
        have hlt : ∑ j : Fin d, (d : ℝ) * x.1.ofLp j ^ 2 < ∑ _ : Fin d, (1 : ℝ) :=
          Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ ↦ hall j
        rw [← Finset.mul_sum, hsum_sq, mul_one, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, mul_one] at hlt
        exact lt_irrefl _ hlt
      obtain ⟨j, hj⟩ := hex_j
      have hxj : 1 / Real.sqrt d ≤ |x.1.ofLp j| := by
        have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
        have hsqrt_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd_pos
        rw [div_le_iff₀ hsqrt_pos]
        have hsq : (1 : ℝ) ^ 2 ≤ (|x.1.ofLp j| * Real.sqrt d) ^ 2 := by
          rw [mul_pow, sq_abs, Real.sq_sqrt hd_pos.le]; linarith
        have hprod_nn : 0 ≤ |x.1.ofLp j| * Real.sqrt d := by positivity
        nlinarith
      exact mem_iUnion.mpr ⟨j, hdet, x, hx_le, hxj⟩
  have hEj_bound (j : Fin d) : μ (E j) ≤ ENNReal.ofReal (2 * (d : ℝ) * M * ε) := by
    let B : Fin d → Set Mat[d] := fun i₀ ↦
      {W : Mat[d] | argmaxAbs (cofRow j W) = i₀ ∧ cofRow j W i₀ ≠ 0 ∧
        W i₀ j ∈ Icc (cofCenter j i₀ W - (d : ℝ) * ε) (cofCenter j i₀ W + (d : ℝ) * ε)}
    have hEj_sub : E j ⊆ ⋃ i₀ : Fin d, B i₀ := by
      intro W ⟨hdet, x, hx, hxj⟩
      refine mem_iUnion.mpr ⟨argmaxAbs (cofRow j W), rfl, ?_⟩
      exact mem_Icc_cofCenter_of_norm_matAct_le hdet hε hx hxj
    have hB_meas (i₀ : Fin d) : MeasurableSet (B i₀) :=
      ((measurableSet_singleton i₀).preimage (measurable_argmaxAbs_cofRow j)).inter
        ((isOpen_ne.measurableSet.preimage (measurable_cofRow j i₀)).inter
          ((measurableSet_le ((measurable_cofCenter j i₀).sub measurable_const)
              (Matrix.measurable_apply (i := i₀) (j := j))).inter
            (measurableSet_le (Matrix.measurable_apply (i := i₀) (j := j))
              ((measurable_cofCenter j i₀).add measurable_const))))
    let G : Fin d → Set Mat[d] := fun i₀ ↦
      {W : Mat[d] | argmaxAbs (cofRow j W) = i₀ ∧ cofRow j W i₀ ≠ 0}
    have hG_meas (i₀ : Fin d) : MeasurableSet (G i₀) :=
      ((measurableSet_singleton i₀).preimage (measurable_argmaxAbs_cofRow j)).inter
        (isOpen_ne.measurableSet.preimage (measurable_cofRow j i₀))
    have hBi₀_le (i₀ : Fin d) :
        μ (B i₀) ≤ ENNReal.ofReal (2 * (d : ℝ) * M * ε) * μ (G i₀) := by
      let idx : Fin d × Fin d := (i₀, j)
      let eSplit := Equiv.piSplitAt idx (fun _ : Fin d × Fin d ↦ ℝ)
      have hsymm_self (z : ℝ × ({pq : Fin d × Fin d // pq ≠ idx} → ℝ)) :
          eSplit.symm z idx = z.1 := by
        simp [eSplit, Equiv.piSplitAt_symm_apply]
      have hsymm_ne (z : ℝ × ({pq : Fin d × Fin d // pq ≠ idx} → ℝ)) {pq : Fin d × Fin d}
          (hpq : pq ≠ idx) : eSplit.symm z pq = z.2 ⟨pq, hpq⟩ := by
        simp [eSplit, Equiv.piSplitAt_symm_apply, hpq]
      let meSplit : (Fin d × Fin d → ℝ) ≃ᵐ ℝ × ({pq : Fin d × Fin d // pq ≠ idx} → ℝ) :=
        { toEquiv := eSplit
          measurable_toFun := (measurable_pi_apply idx).prodMk
            (Measurable.of_eval fun pq ↦ measurable_pi_apply pq.1)
          measurable_invFun := Measurable.of_eval fun pq ↦ by
            by_cases hpq : pq = idx
            · have heq : (fun z : ℝ × ({pq : Fin d × Fin d // pq ≠ idx} → ℝ) ↦ eSplit.symm z pq) =
                  Prod.fst := funext fun z ↦ hpq ▸ hsymm_self z
              rw [heq]; exact measurable_fst
            · have heq : (fun z : ℝ × ({pq : Fin d × Fin d // pq ≠ idx} → ℝ) ↦ eSplit.symm z pq) =
                  fun z ↦ z.2 ⟨pq, hpq⟩ := funext fun z ↦ hsymm_ne z hpq
              rw [heq]
              exact (measurable_pi_apply (⟨pq, hpq⟩ : {pq : Fin d × Fin d // pq ≠ idx})).comp
                measurable_snd }
      have hmp : MeasurePreserving meSplit (Measure.pi ν)
          ((ν idx).prod (Measure.pi fun pq : {pq // pq ≠ idx} ↦ ν pq)) :=
        TauCeti.measurePreserving_piSplitAt ν idx
      let φ : ℝ × ({pq : Fin d × Fin d // pq ≠ idx} → ℝ) → Mat[d] :=
        fun z ↦ toMat (meSplit.symm z)
      have hφ_meas : Measurable φ := htoMat_meas.comp meSplit.symm.measurable
      have hμ_eq : μ = ((ν idx).prod (Measure.pi fun pq : {pq // pq ≠ idx} ↦ ν pq)).map φ := by
        have hφ_comp : φ ∘ meSplit = toMat := funext fun f ↦ by simp [φ, toMat]
        rw [hp.2]
        change Measure.map toMat (Measure.pi ν) =
          Measure.map φ ((ν idx).prod (Measure.pi fun pq : {pq // pq ≠ idx} ↦ ν pq))
        rw [← hφ_comp, ← Measure.map_map hφ_meas meSplit.measurable, hmp.map_eq]
      have hB_eq : μ (B i₀) = ∫⁻ y,
          (ν idx) {t : ℝ | φ (t, y) ∈ B i₀} ∂(Measure.pi fun pq : {pq // pq ≠ idx} ↦ ν pq) := by
        rw [hμ_eq, Measure.map_apply hφ_meas (hB_meas i₀),
          Measure.prod_apply_symm (hφ_meas (hB_meas i₀))]
        rfl
      have hG_eq : μ (G i₀) = ∫⁻ y,
          (ν idx) {t : ℝ | φ (t, y) ∈ G i₀} ∂(Measure.pi fun pq : {pq // pq ≠ idx} ↦ ν pq) := by
        rw [hμ_eq, Measure.map_apply hφ_meas (hG_meas i₀),
          Measure.prod_apply_symm (hφ_meas (hG_meas i₀))]
        rfl
      rw [hB_eq, hG_eq, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono fun y ↦ ?_
      let W₀ : Mat[d] := φ (0, y)
      have hagree : ∀ t : ℝ, ∀ r s, (r, s) ≠ (i₀, j) → φ (t, y) r s = W₀ r s := by
        intro t r s hrs
        change eSplit.symm (t, y) (r, s) = eSplit.symm (0, y) (r, s)
        rw [hsymm_ne (t, y) hrs, hsymm_ne (0, y) hrs]
      have ht_val : ∀ t : ℝ, φ (t, y) i₀ j = t := fun t ↦ hsymm_self (t, y)
      have hrow (t : ℝ) : cofRow j (φ (t, y)) = cofRow j W₀ :=
        cofRow_eq_of_col_ne j fun r s hs ↦ hagree t r s (fun heq ↦ hs (congrArg Prod.snd heq))
      by_cases hGy : argmaxAbs (cofRow j W₀) = i₀ ∧ cofRow j W₀ i₀ ≠ 0
      · have hG_fib : {t : ℝ | φ (t, y) ∈ G i₀} = univ := by
          ext t; simp [G, hrow t, hGy]
        have hB_fib : {t : ℝ | φ (t, y) ∈ B i₀} =
            Icc (cofCenter j i₀ W₀ - (d : ℝ) * ε) (cofCenter j i₀ W₀ + (d : ℝ) * ε) := by
          ext t; simp [B, hrow t, cofCenter_eq_of_ne j i₀ (hagree t), ht_val t, hGy]
        rw [hG_fib, hB_fib, measure_univ, mul_one, withDensity_apply _ measurableSet_Icc]
        calc ∫⁻ t in Icc (cofCenter j i₀ W₀ - (d : ℝ) * ε) (cofCenter j i₀ W₀ + (d : ℝ) * ε),
              ENNReal.ofReal (p i₀ j t) ∂volume
            ≤ ∫⁻ _ in Icc (cofCenter j i₀ W₀ - (d : ℝ) * ε) (cofCenter j i₀ W₀ + (d : ℝ) * ε),
              ENNReal.ofReal M ∂volume :=
              setLIntegral_mono' measurableSet_Icc fun t _ ↦ ENNReal.ofReal_le_ofReal (hM i₀ j t)
          _ = ENNReal.ofReal M *
              volume (Icc (cofCenter j i₀ W₀ - (d : ℝ) * ε) (cofCenter j i₀ W₀ + (d : ℝ) * ε)) :=
              setLIntegral_const _ _
          _ = ENNReal.ofReal (2 * (d : ℝ) * M * ε) := by
              rw [Real.volume_Icc, ← ENNReal.ofReal_mul hM0.le]; congr 1; ring
      · have hB_fib : {t : ℝ | φ (t, y) ∈ B i₀} = ∅ := by
          ext t; simp only [mem_ofPred_eq, B, hrow t, mem_empty_iff_false, iff_false]
          exact fun h ↦ hGy ⟨h.1, h.2.1⟩
        rw [hB_fib, measure_empty]; exact bot_le
    have hG_disj : ((Finset.univ : Finset (Fin d)) : Set (Fin d)).PairwiseDisjoint G := by
      intro i₁ _ i₂ _ hne; change Disjoint (G i₁) (G i₂)
      rw [Set.disjoint_left]; intro W h1 h2; exact hne (h1.1.symm.trans h2.1)
    calc μ (E j) ≤ μ (⋃ i₀ : Fin d, B i₀) := measure_mono hEj_sub
      _ ≤ ∑ i₀ : Fin d, μ (B i₀) := measure_iUnion_fintype_le (μ := μ) (s := B)
      _ ≤ ∑ i₀ : Fin d, ENNReal.ofReal (2 * (d : ℝ) * M * ε) * μ (G i₀) :=
          Finset.sum_le_sum fun i₀ _ ↦ hBi₀_le i₀
      _ = ENNReal.ofReal (2 * (d : ℝ) * M * ε) * ∑ i₀ : Fin d, μ (G i₀) :=
          (Finset.mul_sum _ _ _).symm
      _ = ENNReal.ofReal (2 * (d : ℝ) * M * ε) * μ (⋃ i₀ ∈ (Finset.univ : Finset (Fin d)),
        G i₀) := by rw [measure_biUnion_finset hG_disj (fun i₀ _ ↦ hG_meas i₀)]
      _ ≤ ENNReal.ofReal (2 * (d : ℝ) * M * ε) * 1 :=
          mul_le_mul_of_nonneg_left ((measure_mono (subset_univ _)).trans measure_univ.le) bot_le
      _ = ENNReal.ofReal (2 * (d : ℝ) * M * ε) := mul_one _
  calc μ S ≤ μ ({W : Mat[d] | W.det = 0} ∪ ⋃ j : Fin d, E j) := measure_mono hS_sub
    _ ≤ μ {W : Mat[d] | W.det = 0} + μ (⋃ j : Fin d, E j) := measure_union_le _ _
    _ = μ (⋃ j : Fin d, E j) := by rw [measure_det_eq_zero_of_hasEntryDensities hp, zero_add]
    _ ≤ ∑ j : Fin d, μ (E j) := measure_iUnion_fintype_le (μ := μ) (s := E)
    _ ≤ ∑ _ : Fin d, ENNReal.ofReal (2 * (d : ℝ) * M * ε) :=
        Finset.sum_le_sum fun j _ ↦ hEj_bound j
    _ = ENNReal.ofReal (2 * (d : ℝ) ^ 2 * M * ε) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg d)]
        congr 1; ring

/-! ### 4. Finiteness of All Logarithmic Moments -/

private lemma euclidOpNorm_sq_le_sum_sq {d : ℕ} (W : Mat[d]) :
    euclidOpNorm W ^ 2 ≤ ∑ i : Fin d, ∑ j : Fin d, W i j ^ 2 := by
  have hF_nn : 0 ≤ ∑ i : Fin d, ∑ j : Fin d, W i j ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hop_le : euclidOpNorm W ≤ Real.sqrt (∑ i : Fin d, ∑ j : Fin d, W i j ^ 2) := by
    rw [euclidOpNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x ↦ ?_
    set y : Euc[d] := (Matrix.toEuclideanLin W).toContinuousLinearMap x
    have hsq : ‖y‖ ^ 2 ≤ (Real.sqrt (∑ i : Fin d, ∑ j : Fin d, W i j ^ 2) * ‖x‖) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt hF_nn, EuclideanSpace.norm_sq_eq,
        Finset.sum_mul]
      simp_rw [Real.norm_eq_abs, sq_abs]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      exact Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d))
        (fun j ↦ W i j) (fun j ↦ x.ofLp j)
    have hrhs_nn : 0 ≤ Real.sqrt (∑ i : Fin d, ∑ j : Fin d, W i j ^ 2) * ‖x‖ := by positivity
    nlinarith [norm_nonneg y]
  exact (pow_le_pow_left₀ (euclidOpNorm_nonneg W) hop_le 2).trans_eq (Real.sq_sqrt hF_nn)

private lemma integrable_sum_of_forall {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun a ↦ ∑ i ∈ s, f i a) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    have h1 : Integrable (fun x ↦ f a x + ∑ i ∈ t, f i x) μ :=
      (hf a (Finset.mem_insert_self a t)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    exact h1.congr (Filter.Eventually.of_forall fun x ↦ (Finset.sum_insert (f :=
      fun i ↦ f i x) ha).symm)

private lemma integrable_sum_sq_of_hasEntryDensities {d : ℕ} {μ : Measure Mat[d]}
    {p : Fin d → Fin d → ℝ → ℝ} (hp : HasEntryDensities d μ p)
    (hsec : ∀ i j, Integrable (fun u : ℝ ↦ u ^ 2 * p i j u) volume) :
    Integrable (fun W : Mat[d] ↦ ∑ i : Fin d, ∑ j : Fin d, W i j ^ 2) μ := by
  refine integrable_sum_of_forall Finset.univ _ fun i _ ↦
    integrable_sum_of_forall Finset.univ _ fun j _ ↦ ?_
  let ν : Fin d × Fin d → Measure ℝ := fun pq ↦
    volume.withDensity (fun u ↦ ENNReal.ofReal (p pq.1 pq.2 u))
  have hν_prob : ∀ pq : Fin d × Fin d, IsProbabilityMeasure (ν pq) := by
    intro pq
    have hint : Integrable (p pq.1 pq.2) volume := by
      by_contra hnot; linarith [integral_undef hnot, (hp.1 pq.1 pq.2).2.2]
    refine ⟨?_⟩; rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall (hp.1 pq.1 pq.2).2.1),
      (hp.1 pq.1 pq.2).2.2, ENNReal.ofReal_one]
  let toMat : (Fin d × Fin d → ℝ) → Mat[d] := fun f ↦ Matrix.of fun r s ↦ f (r, s)
  have htoMat_meas : Measurable toMat :=
    Matrix.measurable_iff.mpr fun r s ↦ measurable_pi_apply (r, s)
  have hcoord : (fun W : Mat[d] ↦ W i j ^ 2) ∘ toMat = fun f : Fin d × Fin d → ℝ ↦ f (i, j) ^ 2 :=
    rfl
  rw [hp.2]
  change Integrable (fun W : Mat[d] ↦ W i j ^ 2) ((Measure.pi ν).map toMat)
  rw [integrable_map_measure
    ((Matrix.measurable_apply (i := i) (j := j)).pow_const 2).aestronglyMeasurable
    htoMat_meas.aemeasurable, hcoord]
  have heval : MeasurePreserving (fun f : Fin d × Fin d → ℝ ↦ f (i, j)) (Measure.pi ν) (ν (i, j)) :=
    measurePreserving_eval ν (i, j)
  refine (heval.integrable_comp (g := fun u : ℝ ↦ u ^ 2) (by fun_prop)).mpr ?_
  dsimp [ν]
  rw [integrable_withDensity_iff ((hp.1 i j).1.ennreal_ofReal)
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine (hsec i j).congr (Filter.Eventually.of_forall fun u ↦ ?_)
  simp [ENNReal.toReal_ofReal ((hp.1 i j).2.1 u)]

private lemma integrableOn_exp_neg_half_Ioi :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * t)) (Ioi (0 : ℝ)) volume := by
  have hdom : IntegrableOn (fun t : ℝ ↦ (8 : ℝ) * (1 + t ^ 2)⁻¹) (Ioi (0 : ℝ)) volume :=
    (integrable_inv_one_add_sq.const_mul (8 : ℝ)).integrableOn
  refine hdom.mono' (by fun_prop) (ae_restrict_mem measurableSet_Ioi |>.mono fun t ht ↦ ?_)
  have ht0 : 0 ≤ t := (mem_Ioi.mp ht).le
  have hsum3 := Real.sum_le_exp_of_nonneg (show 0 ≤ t / 2 by positivity) 3
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
    at hsum3
  norm_num at hsum3
  have hexp_lo : (1 + t ^ 2) / 8 ≤ Real.exp (t / 2) := by nlinarith
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le,
    show -(1 / 2 : ℝ) * t = -(t / 2) by ring, Real.exp_neg, inv_le_comm₀ (Real.exp_pos _)
      (by positivity)]
  calc ((8 : ℝ) * (1 + t ^ 2)⁻¹)⁻¹ = (1 + t ^ 2) / 8 := by field_simp
    _ ≤ Real.exp (t / 2) := hexp_lo

private lemma integrableOn_nat_pow_mul_exp_neg_Ioi (m : ℕ) :
    IntegrableOn (fun t : ℝ ↦ t ^ m * Real.exp (-t)) (Ioi (0 : ℝ)) volume := by
  have hdom : IntegrableOn (fun t : ℝ ↦
      (m.factorial : ℝ) * (2 : ℝ) ^ m * Real.exp (-(1 / 2 : ℝ) * t)) (Ioi (0 : ℝ)) volume :=
    integrableOn_exp_neg_half_Ioi.const_mul _
  refine hdom.mono' (by fun_prop) (ae_restrict_mem measurableSet_Ioi |>.mono fun t ht ↦ ?_)
  have ht0 : 0 ≤ t := (mem_Ioi.mp ht).le
  have hexp_ge : (t / 2) ^ m / (m.factorial : ℝ) ≤ Real.exp (t / 2) :=
    (Finset.single_le_sum (f := fun i : ℕ ↦ (t / 2) ^ i / (i.factorial : ℝ))
      (fun k _ ↦ by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self m))).trans
      (Real.sum_le_exp_of_nonneg (by positivity) (m + 1))
  have hpow_le : t ^ m ≤ (m.factorial : ℝ) * (2 : ℝ) ^ m * Real.exp (t / 2) := by
    have h1 := (div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos m))).mp hexp_ge
    rw [div_pow] at h1
    calc t ^ m = (t ^ m / (2 : ℝ) ^ m) * (2 : ℝ) ^ m := by field_simp
      _ ≤ (Real.exp (t / 2) * (m.factorial : ℝ)) * (2 : ℝ) ^ m :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = (m.factorial : ℝ) * (2 : ℝ) ^ m * Real.exp (t / 2) := by ring
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  calc t ^ m * Real.exp (-t)
      ≤ ((m.factorial : ℝ) * (2 : ℝ) ^ m * Real.exp (t / 2)) * Real.exp (-t) :=
        mul_le_mul_of_nonneg_right hpow_le (Real.exp_pos _).le
    _ = (m.factorial : ℝ) * (2 : ℝ) ^ m * (Real.exp (t / 2) * Real.exp (-t)) := by ring
    _ = (m.factorial : ℝ) * (2 : ℝ) ^ m * Real.exp (-(1 / 2 : ℝ) * t) := by
        rw [← Real.exp_add]; congr 2; ring

private lemma continuous_matrixNormMax {d : ℕ} : Continuous (matrixNormMax (d := d)) :=
  (continuous_euclidOpNorm.comp Units.continuous_val).max
    (continuous_euclidOpNorm.comp (Units.continuous_val.comp continuous_inv))

/-- `Proposition \ref{FinitenessofMoment}` (absolute `k`-th logarithmic moment): under independent
bounded entry densities with finite second moments, `∫ |log N(W)|^k dμ(W) < ∞` for all `k : ℕ`. -/
theorem integrable_abs_log_matrixNormMax_pow {d : ℕ} [NeZero d] {μ : Measure Mat[d]}
    {p : Fin d → Fin d → ℝ → ℝ} (hp : HasEntryDensities d μ p)
    (hbdd : ∀ i j, ∃ M ≥ 0, ∀ u, |p i j u| ≤ M)
    (hsec : ∀ i j, Integrable (fun u : ℝ ↦ u ^ 2 * p i j u) volume) (k : ℕ) :
    Integrable (fun W : GLMat[d] ↦ |Real.log (matrixNormMax W)| ^ k) (matrixToGLMeasure μ) := by
  have _ : IsProbabilityMeasure μ := hp.isProbabilityMeasure
  have hae_det : μ {W : Mat[d] | IsUnit W.det}ᶜ = 0 := by
    have hc : ({W : Mat[d] | IsUnit W.det}ᶜ : Set Mat[d]) = {W | W.det = 0} := by
      ext W; simp [isUnit_iff_ne_zero]
    rw [hc]; exact measure_det_eq_zero_of_hasEntryDensities hp
  have _ : IsProbabilityMeasure (matrixToGLMeasure μ) :=
    isProbabilityMeasure_matrixToGLMeasure hae_det
  by_cases hk : k = 0
  · subst hk; simp
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
  let Y : GLMat[d] → ℝ := fun W ↦ Real.log (matrixNormMax W)
  have hY_nn : ∀ W : GLMat[d], 0 ≤ Y W := fun W ↦ log_matrixNormMax_nonneg W
  have hY_cont : Continuous Y :=
    continuous_matrixNormMax.log fun W ↦ (zero_lt_one.trans_le (one_le_matrixNormMax W)).ne'
  have habs_eq : (fun W : GLMat[d] ↦ |Y W| ^ k) = fun W ↦ Y W ^ k :=
    funext fun W ↦ by rw [abs_of_nonneg (hY_nn W)]
  rw [habs_eq]
  refine ⟨(hY_cont.pow k).measurable.aestronglyMeasurable, ?_⟩
  have henorm : (fun W : GLMat[d] ↦ ‖Y W ^ k‖ₑ) = fun W ↦ ENNReal.ofReal (Y W ^ k) :=
    funext fun W ↦ Real.eNorm_eq_ofReal (pow_nonneg (hY_nn W) k)
  rw [HasFiniteIntegral, henorm]
  have hlayer : (∫⁻ W : GLMat[d], ENNReal.ofReal (Y W ^ k) ∂(matrixToGLMeasure μ)) =
      ∫⁻ t in Ioi (0 : ℝ),
        (matrixToGLMeasure μ) {W : GLMat[d] | t < Y W} *
          ENNReal.ofReal ((k : ℝ) * t ^ (k - 1)) := by
    have hcomp := lintegral_comp_eq_lintegral_meas_lt_mul (matrixToGLMeasure μ)
      (Filter.Eventually.of_forall hY_nn) hY_cont.measurable.aemeasurable
      (fun t _ ↦ (continuous_const.mul (continuous_pow (k - 1))).intervalIntegrable 0 t)
      (ae_restrict_mem measurableSet_Ioi |>.mono fun t ht ↦
        mul_nonneg hk_pos.le (pow_nonneg (mem_Ioi.mp ht).le (k - 1)))
    dsimp only [Pi.mul_apply] at hcomp
    rw [← hcomp]; refine lintegral_congr fun W ↦ ?_; congr 1
    rw [intervalIntegral.integral_const_mul, integral_pow,
      Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hk), zero_pow hk, sub_zero,
      Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hk), Nat.cast_one, sub_add_cancel]
    field_simp [hk_pos.ne']
  rw [hlayer]
  let F2 : Mat[d] → ℝ := fun W ↦ ∑ i : Fin d, ∑ j : Fin d, W i j ^ 2
  have hF2_nn : ∀ W : Mat[d], 0 ≤ F2 W := fun _ ↦
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hF2_int : Integrable F2 μ := integrable_sum_sq_of_hasEntryDensities hp hsec
  let C₁ : ℝ := ∫ W : Mat[d], F2 W ∂μ
  have hC₁_nn : 0 ≤ C₁ := integral_nonneg hF2_nn
  let M : ℝ := 1 + ∑ i : Fin d, ∑ j : Fin d, (hbdd i j).choose
  have hM_pos : 0 < M := by
    have hsum_nn : 0 ≤ ∑ i : Fin d, ∑ j : Fin d, (hbdd i j).choose :=
      Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ (hbdd i j).choose_spec.1
    linarith
  have hM_le : ∀ i j u, p i j u ≤ M := fun i j u ↦ by
    have h1 : p i j u ≤ (hbdd i j).choose := (le_abs_self _).trans ((hbdd i j).choose_spec.2 u)
    have h2 : (hbdd i j).choose ≤ ∑ r : Fin d, ∑ s : Fin d, (hbdd r s).choose :=
      (Finset.single_le_sum (fun s _ ↦ (hbdd i s).choose_spec.1) (Finset.mem_univ j)).trans
        (Finset.single_le_sum (fun r _ ↦ Finset.sum_nonneg fun s _ ↦ (hbdd r s).choose_spec.1)
          (Finset.mem_univ i))
    linarith
  let C₂ : ℝ := C₁ + 2 * (d : ℝ) ^ 2 * M
  have hC₂_nn : 0 ≤ C₂ := by positivity
  have htail : ∀ t ∈ Ioi (0 : ℝ),
      (matrixToGLMeasure μ) {W : GLMat[d] | t < Y W} ≤ ENNReal.ofReal (C₂ * Real.exp (-t)) := by
    intro t ht; have ht_pos : 0 < t := mem_Ioi.mp ht
    have hsub : {W : GLMat[d] | t < Y W} ⊆
        {W : GLMat[d] | Real.exp t < euclidOpNorm W.1} ∪
          {W : GLMat[d] | Real.exp t < euclidOpNorm W⁻¹.1} := by
      intro W hW
      have hN_lt : Real.exp t < matrixNormMax W :=
        (Real.lt_log_iff_exp_lt (zero_lt_one.trans_le (one_le_matrixNormMax W))).mp hW
      rcases lt_max_iff.mp hN_lt with h1 | h2
      · exact Or.inl h1
      · exact Or.inr h2
    have hmap : (matrixToGLMeasure μ).map (Units.val : GLMat[d] → Mat[d]) = μ :=
      matrixToGLMeasure_map_val hae_det
    have hmap_apply (s : Set Mat[d]) (hs : MeasurableSet s) :
        (matrixToGLMeasure μ) ((Units.val : GLMat[d] → Mat[d]) ⁻¹' s) = μ s := by
      rw [← Measure.map_apply Units.continuous_val.measurable hs, hmap]
    have hpiece1' : (matrixToGLMeasure μ) {W : GLMat[d] | Real.exp t < euclidOpNorm W.1} ≤
        ENNReal.ofReal (C₁ * Real.exp (-t)) := by
      have hsub1 : {W : GLMat[d] | Real.exp t < euclidOpNorm W.1} ⊆
          (Units.val : GLMat[d] → Mat[d]) ⁻¹' {W : Mat[d] | Real.exp (2 * t) ≤ F2 W} := by
        intro W hW
        have hsq : Real.exp (2 * t) ≤ euclidOpNorm W.1 ^ 2 := by
          rw [show 2 * t = t + t by ring, Real.exp_add, ← sq]
          exact pow_le_pow_left₀ (Real.exp_pos t).le hW.le 2
        exact hsq.trans (euclidOpNorm_sq_le_sum_sq W.1)
      have hmeas1 : MeasurableSet {W : Mat[d] | Real.exp (2 * t) ≤ F2 W} :=
        measurableSet_le measurable_const
          (Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun j _ ↦
            (Matrix.measurable_apply (i := i) (j := j)).pow_const 2)
      have hmark := mul_meas_ge_le_lintegral₀ (μ := μ)
        (Finset.measurable_sum Finset.univ fun i : Fin d ↦ fun _ ↦
          Finset.measurable_sum Finset.univ fun j : Fin d ↦ fun _ ↦
            (Matrix.measurable_apply (i := i) (j := j)).pow_const 2).ennreal_ofReal.aemeasurable
        (ENNReal.ofReal (Real.exp (2 * t)))
      have hlint_eq : (∫⁻ W, ENNReal.ofReal (F2 W) ∂μ) = ENNReal.ofReal C₁ :=
        (ofReal_integral_eq_lintegral_ofReal hF2_int (Filter.Eventually.of_forall hF2_nn)).symm
      change ENNReal.ofReal (Real.exp (2 * t)) * μ {W : Mat[d] | ENNReal.ofReal (Real.exp (2 * t)) ≤
          ENNReal.ofReal (F2 W)} ≤ ∫⁻ W, ENNReal.ofReal (F2 W) ∂μ at hmark
      have hset_eq : {W : Mat[d] | ENNReal.ofReal (Real.exp (2 * t)) ≤ ENNReal.ofReal (F2 W)} =
          {W : Mat[d] | Real.exp (2 * t) ≤ F2 W} := by
        ext W; exact ENNReal.ofReal_le_ofReal_iff (hF2_nn W)
      rw [hset_eq, hlint_eq] at hmark
      have hμ_le : μ {W : Mat[d] | Real.exp (2 * t) ≤ F2 W} ≤
          ENNReal.ofReal (C₁ * Real.exp (-t)) := by
        have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal (Real.exp (2 * t)) :=
          ENNReal.ofReal_pos.mpr (Real.exp_pos _)
        have h1 : μ {W : Mat[d] | Real.exp (2 * t) ≤ F2 W} ≤
            ENNReal.ofReal C₁ / ENNReal.ofReal (Real.exp (2 * t)) :=
          (ENNReal.le_div_iff_mul_le (Or.inl hpos.ne') (Or.inl ENNReal.ofReal_ne_top)).mpr
            (by simpa [mul_comm] using hmark)
        refine h1.trans ?_
        rw [ENNReal.div_eq_inv_mul, ← ENNReal.ofReal_inv_of_pos (Real.exp_pos _),
          ← Real.exp_neg, ← ENNReal.ofReal_mul (Real.exp_pos _).le, mul_comm]
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (by linarith)) hC₁_nn)
      calc (matrixToGLMeasure μ) {W : GLMat[d] | Real.exp t < euclidOpNorm W.1}
          ≤ (matrixToGLMeasure μ) ((Units.val : GLMat[d] → Mat[d]) ⁻¹'
              {W : Mat[d] | Real.exp (2 * t) ≤ F2 W}) := measure_mono hsub1
        _ = μ {W : Mat[d] | Real.exp (2 * t) ≤ F2 W} := hmap_apply _ hmeas1
        _ ≤ ENNReal.ofReal (C₁ * Real.exp (-t)) := hμ_le
    have hpiece2 : (matrixToGLMeasure μ) {W : GLMat[d] | Real.exp t < euclidOpNorm W⁻¹.1} ≤
        ENNReal.ofReal (2 * (d : ℝ) ^ 2 * M * Real.exp (-t)) := by
      have hsub2 : {W : GLMat[d] | Real.exp t < euclidOpNorm W⁻¹.1} ⊆
          (Units.val : GLMat[d] → Mat[d]) ⁻¹'
            {W : Mat[d] | W.smallestSingularValue ≤ Real.exp (-t)} := by
        intro W hW; simp only [mem_preimage, mem_ofPred_eq] at hW ⊢
        rw [euclidOpNorm_inv_eq_inv_smallestSingularValue W] at hW
        have hs_pos : 0 < W.1.smallestSingularValue :=
          (Matrix.smallestSingularValue_pos_iff_isUnit W.1).mpr
            ((Matrix.isUnit_iff_isUnit_det W.1).mp W.isUnit)
        have hlt : W.1.smallestSingularValue < Real.exp (-t) := by
          rw [Real.exp_neg]
          exact (lt_inv_comm₀ (Real.exp_pos t) hs_pos).mp hW
        exact hlt.le
      have hmeas2 : MeasurableSet {W : Mat[d] | W.smallestSingularValue ≤ Real.exp (-t)} :=
        measurableSet_le Matrix.measurable_smallestSingularValue measurable_const
      have hlin := smallestSingularValue_linear_bound hp hM_pos hM_le (Real.exp_pos (-t))
      have hμ_le2 : μ {W : Mat[d] | W.smallestSingularValue ≤ Real.exp (-t)} ≤
          ENNReal.ofReal (2 * (d : ℝ) ^ 2 * M * Real.exp (-t)) :=
        (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top μ _) (by positivity)).mpr hlin
      calc (matrixToGLMeasure μ) {W : GLMat[d] | Real.exp t < euclidOpNorm W⁻¹.1}
          ≤ (matrixToGLMeasure μ) ((Units.val : GLMat[d] → Mat[d]) ⁻¹'
              {W : Mat[d] | W.smallestSingularValue ≤ Real.exp (-t)}) := measure_mono hsub2
        _ = μ {W : Mat[d] | W.smallestSingularValue ≤ Real.exp (-t)} := hmap_apply _ hmeas2
        _ ≤ ENNReal.ofReal (2 * (d : ℝ) ^ 2 * M * Real.exp (-t)) := hμ_le2
    calc (matrixToGLMeasure μ) {W : GLMat[d] | t < Y W}
        ≤ (matrixToGLMeasure μ) ({W : GLMat[d] | Real.exp t < euclidOpNorm W.1} ∪
            {W : GLMat[d] | Real.exp t < euclidOpNorm W⁻¹.1}) := measure_mono hsub
      _ ≤ (matrixToGLMeasure μ) {W : GLMat[d] | Real.exp t < euclidOpNorm W.1} +
          (matrixToGLMeasure μ) {W : GLMat[d] | Real.exp t < euclidOpNorm W⁻¹.1} :=
          measure_union_le _ _
      _ ≤ ENNReal.ofReal (C₁ * Real.exp (-t)) +
          ENNReal.ofReal (2 * (d : ℝ) ^ 2 * M * Real.exp (-t)) :=
          add_le_add hpiece1' hpiece2
      _ = ENNReal.ofReal (C₂ * Real.exp (-t)) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; dsimp [C₂]; ring
  have hint_dom : IntegrableOn (fun t : ℝ ↦ (k : ℝ) * C₂ * (t ^ (k - 1) * Real.exp (-t)))
      (Ioi (0 : ℝ)) volume :=
    (integrableOn_nat_pow_mul_exp_neg_Ioi (k - 1)).const_mul ((k : ℝ) * C₂)
  calc (∫⁻ t in Ioi (0 : ℝ),
          (matrixToGLMeasure μ) {W : GLMat[d] | t < Y W} *
            ENNReal.ofReal ((k : ℝ) * t ^ (k - 1)))
      ≤ ∫⁻ t in Ioi (0 : ℝ),
          ENNReal.ofReal ((k : ℝ) * C₂ * (t ^ (k - 1) * Real.exp (-t))) := by
        refine setLIntegral_mono' measurableSet_Ioi fun t ht ↦ ?_
        have ht_pos : 0 < t := mem_Ioi.mp ht
        calc (matrixToGLMeasure μ) {W : GLMat[d] | t < Y W} * ENNReal.ofReal ((k : ℝ) * t ^ (k - 1))
            ≤ ENNReal.ofReal (C₂ * Real.exp (-t)) * ENNReal.ofReal ((k : ℝ) * t ^ (k - 1)) :=
              mul_le_mul_of_nonneg_right (htail t ht) (by positivity)
          _ = ENNReal.ofReal ((k : ℝ) * C₂ * (t ^ (k - 1) * Real.exp (-t))) := by
              rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
    _ < ∞ := by
        have hfin : (∫⁻ t in Ioi (0 : ℝ),
            ‖(k : ℝ) * C₂ * (t ^ (k - 1) * Real.exp (-t))‖ₑ) < ∞ := hint_dom.2
        refine (lintegral_congr_ae
          ((ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ ?_)).trans_lt hfin
        have ht_pos : 0 < t := mem_Ioi.mp ht
        exact (Real.eNorm_eq_ofReal (by positivity)).symm

/-- `Proposition \ref{FinitenessofMoment}` (signed `k`-th logarithmic moment): under
`HasEntryDensities` with bounded densities and finite second moments,
`∫ (log N(W))^k dμ(W) < ∞` for all `k : ℕ`. -/
theorem integrable_log_matrixNormMax_pow {d : ℕ} [NeZero d] {μ : Measure Mat[d]}
    {p : Fin d → Fin d → ℝ → ℝ} (hp : HasEntryDensities d μ p)
    (hbdd : ∀ i j, ∃ M ≥ 0, ∀ u, |p i j u| ≤ M)
    (hsec : ∀ i j, Integrable (fun u : ℝ ↦ u ^ 2 * p i j u) volume) (k : ℕ) :
    Integrable (fun W : GLMat[d] ↦ (Real.log (matrixNormMax W)) ^ k) (matrixToGLMeasure μ) := by
  refine (integrable_abs_log_matrixNormMax_pow hp hbdd hsec k).congr
    (Filter.Eventually.of_forall fun W ↦ ?_)
  dsimp only; rw [abs_of_nonneg (log_matrixNormMax_nonneg W)]

/-- Corollary of `Proposition \ref{FinitenessofMoment}` under `EntryDensityAssumptions`. -/
theorem integrable_abs_log_matrixNormMax_pow_of_entryDensity {d : ℕ} [NeZero d]
    {μ : Measure Mat[d]} (hμ : EntryDensityAssumptions d μ) (k : ℕ) :
    Integrable (fun W : GLMat[d] ↦ |Real.log (matrixNormMax W)| ^ k) (matrixToGLMeasure μ) := by
  rcases hμ with ⟨p, hp, hbdd, hsec, -⟩
  exact integrable_abs_log_matrixNormMax_pow hp hbdd hsec k

theorem integrable_log_matrixNormMax_pow_of_entryDensity {d : ℕ} [NeZero d]
    {μ : Measure Mat[d]} (hμ : EntryDensityAssumptions d μ) (k : ℕ) :
    Integrable (fun W : GLMat[d] ↦ (Real.log (matrixNormMax W)) ^ k) (matrixToGLMeasure μ) := by
  rcases hμ with ⟨p, hp, hbdd, hsec, -⟩
  exact integrable_log_matrixNormMax_pow hp hbdd hsec k

private lemma euclidOpNorm_smul_orth {d : ℕ} [NeZero d] {c : ℝ} (hc : 0 < c) (Q : Orth[d]) :
    euclidOpNorm (c • (Q : Mat[d])) = c := by
  have hnorm_act : ∀ x : Euc[d], ‖matAct (c • (Q : Mat[d])) x‖ = c * ‖x‖ := by
    intro x
    have hact : matAct (c • (Q : Mat[d])) x =
        c • (MeasureTheory.orthToLinearIsometryEquiv Q x) := by
      ext i
      simp [MeasureTheory.orthToLinearIsometryEquiv_apply]
    rw [hact, norm_smul, Real.norm_of_nonneg hc.le, LinearIsometryEquiv.norm_map]
  rw [euclidOpNorm_def]
  refine ContinuousLinearMap.opNorm_eq_of_bounds hc.le (fun x ↦ ?_) (fun N _ hN ↦ ?_)
  · simpa [matAct_apply] using (hnorm_act x).le
  · let u : USphere[d] := ⟨WithLp.toLp 2 (Pi.single 0 (1 : ℝ)),
      mem_sphere_zero_iff_norm.mpr (by rw [EuclideanSpace.norm_eq]; simp [Pi.single_apply])⟩
    have h1 := hN u.1
    simp only [LinearMap.coe_toContinuousLinearMap'] at h1
    change ‖matAct (c • (Q : Mat[d])) u.1‖ ≤ N * ‖u.1‖ at h1
    rw [hnorm_act u.1, norm_eq_of_mem_sphere u, mul_one, mul_one] at h1
    exact h1

/-- Finite `k`-th logarithmic moment under `OrthogonalDensityAssumptions` (`N(W) = max η η⁻¹`). -/
theorem integrable_abs_log_matrixNormMax_pow_of_orthogonalDensity {d : ℕ} [NeZero d] {η : ℝ}
    {μ : Measure Mat[d]} (hμ : OrthogonalDensityAssumptions d η μ) (k : ℕ) :
    Integrable (fun W : GLMat[d] ↦ |Real.log (matrixNormMax W)| ^ k) (matrixToGLMeasure μ) := by
  have _ : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  have _ : IsProbabilityMeasure (matrixToGLMeasure μ) :=
    hμ.isProbabilityMeasure_matrixToGLMeasure
  have hae_det := hμ.ae_isUnit_det
  rcases hμ with ⟨hη, p, _, _, _, hμ_eq, -⟩
  have hae_orth : ∀ᵐ W : GLMat[d] ∂(matrixToGLMeasure μ),
      ∃ Q : Orth[d], (W : Mat[d]) = η • (Q : Mat[d]) := by
    have hset : MeasurableSet {W : Mat[d] | ∃ Q : Orth[d], W = η • (Q : Mat[d])} := by
      have heq : {W : Mat[d] | ∃ Q : Orth[d], W = η • (Q : Mat[d])} =
          range (fun Q : Orth[d] ↦ η • (Q : Mat[d])) := by ext W; simp [eq_comm]
      rw [heq]; exact (isCompact_range (continuous_subtype_val.const_smul η)).isClosed.measurableSet
    rw [ae_iff]
    have hpre : {W : GLMat[d] | ¬ ∃ Q : Orth[d], (W : Mat[d]) = η • (Q : Mat[d])} =
        (Units.val : GLMat[d] → Mat[d]) ⁻¹' {W : Mat[d] | ∃ Q : Orth[d], W = η • (Q : Mat[d])}ᶜ :=
          rfl
    have hmeas_smul : Measurable (fun Q : Orth[d] ↦ η • (Q : Mat[d])) :=
      (continuous_subtype_val.const_smul η).measurable
    rw [hpre, ← Measure.map_apply Units.continuous_val.measurable hset.compl,
      matrixToGLMeasure_map_val hae_det, hμ_eq, Measure.map_apply hmeas_smul hset.compl]
    have hemp : ((fun Q : Orth[d] ↦ η • (Q : Mat[d])) ⁻¹'
        {W : Mat[d] | ∃ Q : Orth[d], W = η • (Q : Mat[d])}ᶜ) = ∅ := by
      ext Q; simp only [mem_preimage, mem_compl_iff, mem_ofPred_eq, mem_empty_iff_false, iff_false,
        not_not]
      exact ⟨Q, rfl⟩
    rw [hemp, measure_empty]
  refine (integrable_const (|Real.log (max η η⁻¹)| ^ k)).congr ?_
  filter_upwards [hae_orth] with W ⟨Q, hWQ⟩
  have hopW : euclidOpNorm (W : Mat[d]) = η := by rw [hWQ]; exact euclidOpNorm_smul_orth hη Q
  have hopWinv : euclidOpNorm ((W⁻¹ : GLMat[d]) : Mat[d]) = η⁻¹ := by
    have hmul : (W : Mat[d]) * (η⁻¹ • ((Q⁻¹ : Orth[d]) : Mat[d])) = 1 := by
      rw [hWQ, smul_mul_smul_comm, mul_inv_cancel₀ hη.ne', one_smul,
        ← Submonoid.coe_mul, mul_inv_cancel, Submonoid.coe_one]
    have hWinvQ : ((W⁻¹ : GLMat[d]) : Mat[d]) = η⁻¹ • ((Q⁻¹ : Orth[d]) : Mat[d]) := by
      rw [← Matrix.mul_one ((W⁻¹ : GLMat[d]) : Mat[d]), ← hmul, ← Matrix.mul_assoc,
        ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul]
    rw [hWinvQ]; exact euclidOpNorm_smul_orth (inv_pos.mpr hη) Q⁻¹
  rw [matrixNormMax_def, hopW, hopWinv]

theorem integrable_log_matrixNormMax_pow_of_orthogonalDensity {d : ℕ} [NeZero d] {η : ℝ}
    {μ : Measure Mat[d]} (hμ : OrthogonalDensityAssumptions d η μ) (k : ℕ) :
    Integrable (fun W : GLMat[d] ↦ (Real.log (matrixNormMax W)) ^ k) (matrixToGLMeasure μ) :=
  (integrable_abs_log_matrixNormMax_pow_of_orthogonalDensity hμ k).congr
    (.of_forall fun W ↦ by dsimp only; rw [abs_of_nonneg (log_matrixNormMax_nonneg W)])

end Papers.arxiv_2602_10949
end
