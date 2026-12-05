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

public import PaperLib.Probability.RandomWalk.AdditiveCocycle
public import Papers.arxiv_2602_10949.Defs
public import Papers.arxiv_2602_10949.Moments
public import Papers.arxiv_2602_10949.SphericalStationary

import Mathlib.LinearAlgebra.Matrix.MvPolynomial
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.MeasureTheory.Constructions.HaarToSphere
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Measure.MvPolynomialZeroLocus

/-!
# Helper Lemmas for Multi-Step Doeblin Minorization on Ray Space

One-step global and local linear spherical minorization under entrywise
(`EntryDensityAssumptions`) and scaled-orthogonal (`OrthogonalDensityAssumptions`) density
assumptions, together with `phiSphere` conjugacy lemmas on the unit sphere, for
`arXiv:2602.10949v2` (Kogler–Schwarz–Kittle, 2026), formalized under standard Lean axioms.
-/

public section
noncomputable section
namespace Papers.arxiv_2602_10949
open MeasureTheory ProbabilityTheory Topology Set Filter TauCeti TauCeti.Probability
open scoped ENNReal NNReal Matrix MatrixGroups Pointwise Papers.arxiv_2602_10949

local notation "Euc[" d "]" => EuclideanSpace ℝ (Fin d)
local notation "Mat[" d "]" => Matrix (Fin d) (Fin d) ℝ
local notation "GLMat[" d "]" => Matrix.GeneralLinearGroup (Fin d) ℝ
local notation "Orth[" d "]" => Matrix.orthogonalGroup (Fin d) ℝ
local notation "USphere[" d "]" => Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1

/-! ### 1. Sphere Actions, `O(d)`-Orbit Uniformity, and `RaySpace` Conjugacy -/

/-- Normalization of a nonzero Euclidean vector onto the unit sphere `USphere[d]`. -/
@[expose] def normalizeSphere {d : ℕ} (v : Euc[d]) (hv : v ≠ 0) : USphere[d] :=
  ⟨‖v‖⁻¹ • v, mem_sphere_zero_iff_norm.mpr
    (by rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg v)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)])⟩

@[simp, grind =] theorem coe_normalizeSphere {d : ℕ} (v : Euc[d]) (hv : v ≠ 0) :
    ((normalizeSphere v hv : USphere[d]) : Euc[d]) = ‖v‖⁻¹ • v := rfl

theorem normalizeSphere_smul_of_pos {d : ℕ} {c : ℝ} (hc : 0 < c) (v : Euc[d]) (hv : v ≠ 0)
    (hcv : c • v ≠ 0 := smul_ne_zero hc.ne' hv) :
    normalizeSphere (c • v) hcv = normalizeSphere v hv := by
  ext i
  simp only [coe_normalizeSphere, norm_smul, Real.norm_of_nonneg hc.le, mul_inv_rev,
    smul_smul, PiLp.smul_apply, smul_eq_mul]
  field_simp [hc.ne']

theorem normalizeSphere_coe_sphere {d : ℕ} (u : USphere[d])
    (hu : (u : Euc[d]) ≠ 0 :=
      norm_ne_zero_iff.mp (by rw [norm_eq_of_mem_sphere u]; exact one_ne_zero)) :
    normalizeSphere (u : Euc[d]) hu = u := by
  ext i
  simp [norm_eq_of_mem_sphere u]

theorem dist_normalizeSphere_le {d : ℕ} {u v : Euc[d]} (hu : u ≠ 0) (hv : v ≠ 0)
    {m : ℝ} (hm : 0 < m) (hmu : m ≤ ‖u‖) :
    dist (normalizeSphere u hu) (normalizeSphere v hv) ≤ (2 / m) * ‖u - v‖ := by
  change ‖‖u‖⁻¹ • u - ‖v‖⁻¹ • v‖ ≤ (2 / m) * ‖u - v‖
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hsplit : ‖u‖⁻¹ • u - ‖v‖⁻¹ • v = ‖u‖⁻¹ • (u - v) + (‖u‖⁻¹ - ‖v‖⁻¹) • v := by module
  rw [hsplit]
  have h1 : ‖‖u‖⁻¹ • (u - v)‖ = ‖u‖⁻¹ * ‖u - v‖ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hu_pos.le)]
  have h2 : ‖(‖u‖⁻¹ - ‖v‖⁻¹) • v‖ ≤ ‖u‖⁻¹ * ‖u - v‖ := by
    rw [norm_smul, Real.norm_eq_abs, show ‖u‖⁻¹ - ‖v‖⁻¹ = (‖v‖ - ‖u‖) / (‖u‖ * ‖v‖) by
      field_simp [hu_pos.ne', hv_pos.ne'], abs_div, abs_of_pos (mul_pos hu_pos hv_pos),
      div_mul_eq_mul_div, mul_div_mul_right _ _ hv_pos.ne', div_eq_inv_mul, abs_sub_comm]
    exact mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le u v) (inv_nonneg.mpr hu_pos.le)
  have h3 : ‖u‖⁻¹ * ‖u - v‖ + ‖u‖⁻¹ * ‖u - v‖ = (2 / ‖u‖) * ‖u - v‖ := by ring
  have h4 : 2 / ‖u‖ ≤ 2 / m := div_le_div_of_nonneg_left zero_le_two hm hmu
  calc ‖‖u‖⁻¹ • (u - v) + (‖u‖⁻¹ - ‖v‖⁻¹) • v‖
      ≤ ‖‖u‖⁻¹ • (u - v)‖ + ‖(‖u‖⁻¹ - ‖v‖⁻¹) • v‖ := norm_add_le _ _
    _ ≤ ‖u‖⁻¹ * ‖u - v‖ + ‖u‖⁻¹ * ‖u - v‖ := add_le_add h1.le h2
    _ = (2 / ‖u‖) * ‖u - v‖ := h3
    _ ≤ (2 / m) * ‖u - v‖ := mul_le_mul_of_nonneg_right h4 (norm_nonneg _)

/-- Normalized linear action of `W : GL_d(ℝ)` on the unit sphere `USphere[d]`. -/
@[expose] def glActSphere {d : ℕ} (W : GLMat[d]) (u : USphere[d]) : USphere[d] :=
  normalizeSphere (matAct (W : Mat[d]) u.1)
    (matAct_generalLinearGroup_ne_zero W (norm_ne_zero_iff.mp
      (by rw [norm_eq_of_mem_sphere u]; exact one_ne_zero)))

/-- Normalized generalized Leaky ReLU action on the unit sphere `USphere[d]`. -/
@[expose] def phiSphere {d : ℕ} (α₁ α₂ : ℝ) (h₁ : α₁ ≠ 0) (h₂ : α₂ ≠ 0)
    (u : USphere[d]) : USphere[d] :=
  normalizeSphere (applyActivation (genLeakyReLU α₁ α₂) u.1)
    ((applyActivation_ne_zero_iff h₁ h₂ u.1).mpr (norm_ne_zero_iff.mp
      (by rw [norm_eq_of_mem_sphere u]; exact one_ne_zero)))

theorem glActSphere_def {d : ℕ} (W : GLMat[d]) (u : USphere[d]) :
    glActSphere W u = normalizeSphere (matAct (W : Mat[d]) u.1)
      (matAct_generalLinearGroup_ne_zero W (norm_ne_zero_iff.mp
        (by rw [norm_eq_of_mem_sphere u]; exact one_ne_zero))) := rfl

theorem phiSphere_def {d : ℕ} (α₁ α₂ : ℝ) (h₁ : α₁ ≠ 0) (h₂ : α₂ ≠ 0) (u : USphere[d]) :
    phiSphere α₁ α₂ h₁ h₂ u = normalizeSphere (applyActivation (genLeakyReLU α₁ α₂) u.1)
      ((applyActivation_ne_zero_iff h₁ h₂ u.1).mpr (norm_ne_zero_iff.mp
        (by rw [norm_eq_of_mem_sphere u]; exact one_ne_zero))) := rfl

@[continuity, fun_prop]
theorem continuous_glActSphere_left {d : ℕ} (u : USphere[d]) :
    Continuous (fun W : GLMat[d] ↦ glActSphere W u) := by
  refine Continuous.subtype_mk ?_ _
  have hmat : Continuous fun W : GLMat[d] ↦ matAct (W : Mat[d]) u.1 := by
    have heq : (fun W : GLMat[d] ↦ matAct (W : Mat[d]) u.1) =
        fun W : GLMat[d] ↦ (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) W.1) u.1 := by
      ext W i; rfl
    rw [heq]
    exact Continuous.clm_apply (Matrix.continuous_toEuclideanCLM.comp Units.continuous_val)
      continuous_const
  exact (continuous_norm.comp hmat |>.inv₀ fun W ↦ norm_ne_zero_iff.mpr
    (matAct_generalLinearGroup_ne_zero W (norm_ne_zero_iff.mp
      (by rw [norm_eq_of_mem_sphere u]; exact one_ne_zero)))).smul hmat

@[continuity, fun_prop]
theorem continuous_phiSphere {d : ℕ} (α₁ α₂ : ℝ) (h₁ : α₁ ≠ 0) (h₂ : α₂ ≠ 0) :
    Continuous (phiSphere (d := d) α₁ α₂ h₁ h₂) := by
  refine Continuous.subtype_mk ?_ _
  have hact : Continuous fun u : USphere[d] ↦ applyActivation (genLeakyReLU α₁ α₂) u.1 :=
    (continuous_applyActivation (continuous_genLeakyReLU α₁ α₂)).comp continuous_subtype_val
  exact (continuous_norm.comp hact |>.inv₀ fun u ↦ norm_ne_zero_iff.mpr
    ((applyActivation_ne_zero_iff h₁ h₂ u.1).mpr (norm_ne_zero_iff.mp
      (by rw [norm_eq_of_mem_sphere u]; exact one_ne_zero)))).smul hact

theorem sphereHomeomorphRaySpace_symm_smul {d : ℕ} (α₁ α₂ : ℝ) (h₁ : α₁ ≠ 0) (h₂ : α₂ ≠ 0)
    (W : GLMat[d]) (u : USphere[d]) :
    let _ : SMul GLMat[d] (RaySpace d) := genLeakyReLUSMul α₁ α₂ h₁ h₂
    (sphereHomeomorphRaySpace d).symm (W • sphereHomeomorphRaySpace d u) =
      phiSphere α₁ α₂ h₁ h₂ (glActSphere W u) := by
  dsimp only
  let _ : SMul GLMat[d] (RaySpace d) := genLeakyReLUSMul α₁ α₂ h₁ h₂
  have hu0 : (u : Euc[d]) ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [norm_eq_of_mem_sphere u]; exact one_ne_zero)
  have hWu0 : matAct (W : Mat[d]) u.1 ≠ 0 := matAct_generalLinearGroup_ne_zero W hu0
  have hnorm_pos : 0 < ‖matAct (W : Mat[d]) u.1‖ := norm_pos_iff.mpr hWu0
  have hact_eq : applyActivation (genLeakyReLU α₁ α₂) (matAct (W : Mat[d]) u.1) =
      ‖matAct (W : Mat[d]) u.1‖ •
        applyActivation (genLeakyReLU α₁ α₂) (glActSphere W u).1 := by
    have h1 : matAct (W : Mat[d]) u.1 = ‖matAct (W : Mat[d]) u.1‖ • (glActSphere W u).1 := by
      rw [glActSphere, coe_normalizeSphere, smul_smul, mul_inv_cancel₀ hnorm_pos.ne', one_smul]
    conv_lhs => rw [h1, applyActivation_genLeakyReLU_smul_of_pos α₁ α₂ hnorm_pos]
  have hray : (genLeakyReLUSMul α₁ α₂ h₁ h₂).smul W (sphereHomeomorphRaySpace d u) =
      rayMk (applyActivation (genLeakyReLU α₁ α₂) (matAct (W : Mat[d]) u.1))
        ((applyActivation_ne_zero_iff h₁ h₂ _).mpr hWu0) := rfl
  change (sphereHomeomorphRaySpace d).symm
      ((genLeakyReLUSMul α₁ α₂ h₁ h₂).smul W (sphereHomeomorphRaySpace d u)) = _
  rw [hray, ← Homeomorph.eq_symm_apply, Homeomorph.symm_symm]
  change _ = rayMk (phiSphere α₁ α₂ h₁ h₂ (glActSphere W u)).1 _
  rw [rayMk_eq_iff]
  refine ⟨‖applyActivation (genLeakyReLU α₁ α₂) (matAct (W : Mat[d]) u.1)‖,
    norm_pos_iff.mpr ((applyActivation_ne_zero_iff h₁ h₂ _).mpr hWu0), ?_⟩
  have hphi_norm : 0 < ‖applyActivation (genLeakyReLU α₁ α₂) (glActSphere W u).1‖ :=
    norm_pos_iff.mpr ((applyActivation_ne_zero_iff h₁ h₂ _).mpr (norm_ne_zero_iff.mp
      (by rw [norm_eq_of_mem_sphere (glActSphere W u)]; exact one_ne_zero)))
  rw [hact_eq, norm_smul, Real.norm_of_nonneg hnorm_pos.le, phiSphere, coe_normalizeSphere]
  simp only [smul_smul]
  congr 1
  field_simp [hnorm_pos.ne', hphi_norm.ne']

theorem smul_sphereHomeomorphRaySpace {d : ℕ} (α₁ α₂ : ℝ) (h₁ : α₁ ≠ 0) (h₂ : α₂ ≠ 0)
    (W : GLMat[d]) (u : USphere[d]) :
    let _ : SMul GLMat[d] (RaySpace d) := genLeakyReLUSMul α₁ α₂ h₁ h₂
    W • sphereHomeomorphRaySpace d u =
      sphereHomeomorphRaySpace d (phiSphere α₁ α₂ h₁ h₂ (glActSphere W u)) := by
  let _ : SMul GLMat[d] (RaySpace d) := genLeakyReLUSMul α₁ α₂ h₁ h₂
  exact (sphereHomeomorphRaySpace d).symm.injective
    (by rw [Homeomorph.symm_apply_apply]; exact sphereHomeomorphRaySpace_symm_smul α₁ α₂ h₁ h₂ W u)

theorem exists_orth_smul_eq {d : ℕ} (x y : USphere[d]) :
    ∃ Q : Orth[d], orthToLinearIsometryEquiv Q • x = y := by
  obtain ⟨U, hU⟩ := MulAction.exists_smul_eq (Euc[d] ≃ₗᵢ[ℝ] Euc[d]) x y
  obtain ⟨Q, rfl⟩ := orthToLinearIsometryEquiv_surjective d U
  exact ⟨Q, hU⟩

private lemma continuous_orth_smul_sphere {d : ℕ} (x : USphere[d]) :
    Continuous fun Q : Orth[d] ↦ orthToLinearIsometryEquiv Q • x := by
  refine continuous_induced_rng.mpr ?_
  have heq : (Subtype.val ∘ fun Q : Orth[d] ↦ orthToLinearIsometryEquiv Q • x) =
      fun Q ↦ ((orthToLinearIsometryEquiv Q).toContinuousLinearEquiv :
        Euc[d] →L[ℝ] Euc[d]) x.1 := by
    ext Q i
    change (orthToLinearIsometryEquiv Q • x : USphere[d]).1.ofLp i = _
    rw [LinearIsometryEquiv.coe_smul_unitSphere]; rfl
  rw [heq]
  exact (continuous_orthToLinearIsometryEquiv d).clm_apply continuous_const

theorem map_orth_smul_uniformSphereMeasure {d : ℕ} [NeZero d] (x : USphere[d]) :
    (orthogonalHaarProbMeasure d).map (fun Q : Orth[d] ↦ orthToLinearIsometryEquiv Q • x) =
      uniformSphereMeasure Euc[d] := by
  have _ : Nontrivial Euc[d] := ⟨0, WithLp.toLp 2 fun _ ↦ 1,
    fun h ↦ zero_ne_one (congrArg (fun v : Euc[d] ↦ v.ofLp ⟨0, NeZero.pos d⟩) h)⟩
  let mO : Measure Orth[d] := orthogonalHaarProbMeasure d
  let mS : Measure USphere[d] := uniformSphereMeasure Euc[d]
  have hact_cont : Continuous fun p : Orth[d] × USphere[d] ↦
      orthToLinearIsometryEquiv p.1 • p.2 := by
    refine continuous_induced_rng.mpr ?_
    have heq : (Subtype.val ∘ fun p : Orth[d] × USphere[d] ↦
          orthToLinearIsometryEquiv p.1 • p.2) =
        fun p ↦ ((orthToLinearIsometryEquiv p.1).toContinuousLinearEquiv :
          Euc[d] →L[ℝ] Euc[d]) p.2.1 := by
      ext p i
      change (orthToLinearIsometryEquiv p.1 • p.2 : USphere[d]).1.ofLp i = _
      rw [LinearIsometryEquiv.coe_smul_unitSphere]; rfl
    rw [heq]
    exact ((continuous_orthToLinearIsometryEquiv d).comp continuous_fst).clm_apply
      (continuous_subtype_val.comp continuous_snd)
  have hleft_meas : Measurable fun Q : Orth[d] ↦ orthToLinearIsometryEquiv Q • x :=
    (continuous_orth_smul_sphere x).measurable
  ext A hA
  rw [Measure.map_apply hleft_meas hA]
  let f : Orth[d] × USphere[d] → ℝ≥0∞ :=
    fun p ↦ A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (orthToLinearIsometryEquiv p.1 • p.2)
  have hf_meas : Measurable f := (measurable_const.indicator hA).comp hact_cont.measurable
  have hLHS : ∫⁻ Q : Orth[d], ∫⁻ y : USphere[d], f (Q, y) ∂mS ∂mO = mS A := by
    have hinner (Q : Orth[d]) : ∫⁻ y : USphere[d], f (Q, y) ∂mS = mS A := by
      let g : USphere[d] → USphere[d] := Subtype.map (orthToLinearIsometryEquiv Q)
        fun v hv ↦ by simpa only [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map] using hv
      have hg_eq (y : USphere[d]) : orthToLinearIsometryEquiv Q • y = g y :=
        Subtype.ext (LinearIsometryEquiv.coe_smul_unitSphere (orthToLinearIsometryEquiv Q) y)
      have hg_meas : Measurable g :=
        (orthToLinearIsometryEquiv Q).continuous.measurable.subtype_map _
      have hmap : mS.map g = mS :=
        LinearIsometryEquiv.map_uniformSphereMeasure (orthToLinearIsometryEquiv Q)
      have hfeq : (fun y : USphere[d] ↦ f (Q, y)) =
          fun y ↦ A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (g y) := by
        ext y; simp only [f, hg_eq]
      rw [hfeq, ← lintegral_map (measurable_const.indicator hA) hg_meas, hmap,
        lintegral_indicator hA, setLIntegral_const, one_mul]
    simp_rw [hinner]; simp [mO]
  have hRHS : ∫⁻ y : USphere[d], ∫⁻ Q : Orth[d], f (Q, y) ∂mO ∂mS =
      mO {Q : Orth[d] | orthToLinearIsometryEquiv Q • x ∈ A} := by
    have hinner (y : USphere[d]) :
        ∫⁻ Q : Orth[d], f (Q, y) ∂mO = mO {Q : Orth[d] | orthToLinearIsometryEquiv Q • x ∈ A} := by
      obtain ⟨R, rfl⟩ := exists_orth_smul_eq x y
      have heq (Q : Orth[d]) : f (Q, orthToLinearIsometryEquiv R • x) =
          {Q' : Orth[d] | orthToLinearIsometryEquiv Q' • x ∈ A}.indicator (fun _ ↦ 1) (Q * R) := by
        change A.indicator (fun _ ↦ 1) (orthToLinearIsometryEquiv Q •
            (orthToLinearIsometryEquiv R • x)) = _
        rw [← mul_smul, ← map_mul orthToLinearIsometryEquiv Q R]
        rfl
      simp_rw [heq]
      rw [lintegral_mul_right_eq_self (μ := mO)
        (fun Q ↦ {Q' : Orth[d] | orthToLinearIsometryEquiv Q' • x ∈ A}.indicator (fun _ ↦ 1) Q) R]
      exact lintegral_indicator_one (hleft_meas hA)
    simp_rw [hinner]; simp [mS]
  have hfub := (lintegral_prod (μ := mO) (ν := mS) f hf_meas.aemeasurable).symm.trans
    (lintegral_prod_symm (μ := mO) (ν := mS) f hf_meas.aemeasurable)
  rw [hLHS, hRHS] at hfub
  exact hfub.symm

/-! ### 2. Linear One-Step Spherical Minorization (`OrthogonalDensity` and `EntryDensity`) -/

private def eZero (d : ℕ) [NeZero d] : USphere[d] :=
  ⟨EuclideanSpace.single (0 : Fin d) 1, mem_sphere_zero_iff_norm.mpr (by simp)⟩

private lemma glActSphere_smul_orth {d : ℕ} {η : ℝ} (hη : 0 < η) (Q : Orth[d]) (x : USphere[d])
    (W : GLMat[d]) (hW : (W : Mat[d]) = η • (Q : Mat[d])) :
    glActSphere W x = orthToLinearIsometryEquiv Q • x := by
  ext i
  rw [glActSphere, coe_normalizeSphere]
  have hW_eq : matAct (W : Mat[d]) x.1 = η • (orthToLinearIsometryEquiv Q x.1) := by
    rw [hW]; ext j; simp [matAct_apply, orthToLinearIsometryEquiv_apply]
  have hnorm : ‖matAct (W : Mat[d]) x.1‖ = η := by
    rw [hW_eq, norm_smul, Real.norm_of_nonneg hη.le,
      (orthToLinearIsometryEquiv Q).norm_map, norm_eq_of_mem_sphere x, mul_one]
  rw [hnorm, hW_eq, smul_smul, inv_mul_cancel₀ hη.ne', one_smul,
    LinearIsometryEquiv.coe_smul_unitSphere]

/-- One-step global spherical minorization on `USphere[d]` (`d ≥ 1`) under
`OrthogonalDensityAssumptions d η μ` (`Proposition \label{UniquenessofStationaryMeasure}`,
`LLNandCLTProof.tex:398-421`). -/
theorem oneStep_global_minorization_orthogonalDensity {d : ℕ} [NeZero d] {η : ℝ}
    {μ : Measure Mat[d]} (hμ : OrthogonalDensityAssumptions d η μ) :
    ∃ c > 0, ∀ x : USphere[d], ∀ ⦃A : Set USphere[d]⦄, MeasurableSet A →
      ENNReal.ofReal c * uniformSphereMeasure Euc[d] A ≤
        (matrixToGLMeasure μ) {W : GLMat[d] | glActSphere W x ∈ A} := by
  rcases hμ with ⟨hη, p, _, _, _, hμ_eq, δ, hδ, hp_glob⟩
  let mO : Measure Orth[d] := orthogonalHaarProbMeasure d
  let mS : Measure USphere[d] := uniformSphereMeasure Euc[d]
  refine ⟨δ, hδ, fun x A hA ↦ ?_⟩
  have hmS_eq : mS A = mO {Q : Orth[d] | orthToLinearIsometryEquiv Q • x ∈ A} := by
    dsimp only [mS, mO]
    rw [← map_orth_smul_uniformSphereMeasure x,
      Measure.map_apply (continuous_orth_smul_sphere x).measurable hA]
    rfl
  have hS_meas : MeasurableSet {W : GLMat[d] | glActSphere W x ∈ A} :=
    hA.preimage (continuous_glActSphere_left x).measurable
  have hS_img :
      (fun Q : Orth[d] ↦ η • (Q : Mat[d])) ⁻¹'
        (Units.val '' {W : GLMat[d] | glActSphere W x ∈ A}) =
      {Q : Orth[d] | orthToLinearIsometryEquiv Q • x ∈ A} := by
    ext Q; simp only [mem_preimage, mem_image, mem_ofPred_eq]
    constructor
    · rintro ⟨W, hW, hWQ⟩
      rwa [← glActSphere_smul_orth hη Q x W hWQ]
    · intro hQ
      let W : GLMat[d] := ⟨η • (Q : Mat[d]), η⁻¹ • ((Q⁻¹ : Orth[d]) : Mat[d]),
        by rw [smul_mul_smul_comm, mul_inv_cancel₀ hη.ne', one_smul, ← Submonoid.coe_mul,
          mul_inv_cancel, Submonoid.coe_one],
        by rw [smul_mul_smul_comm, inv_mul_cancel₀ hη.ne', one_smul, ← Submonoid.coe_mul,
          inv_mul_cancel, Submonoid.coe_one]⟩
      refine ⟨W, ?_, rfl⟩
      rwa [glActSphere_smul_orth hη Q x W rfl]
  have hS_pre_meas : MeasurableSet {Q : Orth[d] | orthToLinearIsometryEquiv Q • x ∈ A} :=
    hA.preimage (continuous_orth_smul_sphere x).measurable
  have hmap_meas : Measurable fun Q : Orth[d] ↦ η • (Q : Mat[d]) := by fun_prop
  rw [show uniformSphereMeasure Euc[d] A = mS A from rfl, hmS_eq, matrixToGLMeasure_apply, hμ_eq,
    Measure.map_apply hmap_meas
      ((IsOpenUnits.isOpenEmbedding_unitsVal (M :=
        Mat[d])).measurableEmbedding.measurableSet_image.mpr hS_meas)]
  change ENNReal.ofReal δ * mO {Q : Orth[d] | orthToLinearIsometryEquiv Q • x ∈ A} ≤
    (mO.withDensity fun Q ↦ ENNReal.ofReal (p Q))
      ((fun Q : Orth[d] ↦ η • (Q : Mat[d])) ⁻¹'
        (Units.val '' {W : GLMat[d] | glActSphere W x ∈ A}))
  rw [hS_img, withDensity_apply _ hS_pre_meas]
  calc ENNReal.ofReal δ * mO {Q : Orth[d] | orthToLinearIsometryEquiv Q • x ∈ A}
      = ∫⁻ _ in {Q : Orth[d] | orthToLinearIsometryEquiv Q • x ∈ A},
          ENNReal.ofReal δ ∂mO := (setLIntegral_const _ _).symm
    _ ≤ ∫⁻ Q in {Q : Orth[d] | orthToLinearIsometryEquiv Q • x ∈ A},
          ENNReal.ofReal (p Q) ∂mO :=
        setLIntegral_mono' hS_pre_meas fun Q _ ↦ ENNReal.ofReal_le_ofReal (hp_glob Q)

/-- One-step local linear spherical minorization on small balls under
`OrthogonalDensityAssumptions d η μ` (`d ≥ 1`), deduced from
`oneStep_global_minorization_orthogonalDensity`. -/
theorem oneStep_linear_minorization_orthogonalDensity {d : ℕ} [NeZero d] {η : ℝ}
    {μ : Measure Mat[d]} (hμ : OrthogonalDensityAssumptions d η μ) :
    ∃ r > 0, ∃ c > 0, ∀ x : USphere[d], ∀ ⦃A : Set USphere[d]⦄,
      MeasurableSet A → A ⊆ Metric.ball x r →
      ENNReal.ofReal c * uniformSphereMeasure Euc[d] A ≤
        (matrixToGLMeasure μ) {W : GLMat[d] | glActSphere W x ∈ A} := by
  obtain ⟨c, hc, hglob⟩ := oneStep_global_minorization_orthogonalDensity hμ
  exact ⟨1, zero_lt_one, c, hc, fun x A hA _ ↦ hglob x hA⟩

private def matRowEquiv (d : ℕ) : Mat[d] ≃ᵐ (Fin d → Euc[d]) where
  toFun W i := WithLp.toLp 2 fun j ↦ W i j
  invFun f := Matrix.of fun i j ↦ (f i).ofLp j
  left_inv W := by ext i j; rfl
  right_inv f := by ext i j; rfl
  measurable_toFun := measurable_pi_iff.mpr fun i ↦
    (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurable.comp
      (measurable_pi_iff.mpr fun j ↦ Matrix.measurable_apply (i := i) (j := j))
  measurable_invFun := Matrix.measurable_iff.mpr fun i j ↦
    (measurable_pi_apply j).comp
      ((MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.measurable.comp (measurable_pi_apply i))

private def matColEquiv (d : ℕ) : Mat[d] ≃ᵐ (Fin d → Euc[d]) where
  toFun W j := WithLp.toLp 2 fun i ↦ W i j
  invFun f := Matrix.of fun i j ↦ (f j).ofLp i
  left_inv W := by ext i j; rfl
  right_inv f := by ext i j; rfl
  measurable_toFun := measurable_pi_iff.mpr fun j ↦
    (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurable.comp
      (measurable_pi_iff.mpr fun i ↦ Matrix.measurable_apply (i := i) (j := j))
  measurable_invFun := Matrix.measurable_iff.mpr fun i j ↦
    (measurable_pi_apply i).comp
      ((MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.measurable.comp (measurable_pi_apply j))

private lemma volume_preserving_matRowEquiv (d : ℕ) :
    MeasurePreserving (matRowEquiv d) (volume : Measure Mat[d])
      (Measure.pi fun _ : Fin d ↦ (volume : Measure Euc[d])) := by
  have h1 := (Matrix.volume_preserving_ofMeasurableEquiv (Fin d) (Fin d) ℝ).symm
  have h2 : MeasurePreserving (fun f : Fin d → Fin d → ℝ ↦
      fun i : Fin d ↦ WithLp.toLp 2 (f i))
      (Measure.pi fun _ : Fin d ↦ (volume : Measure (Fin d → ℝ)))
      (Measure.pi fun _ : Fin d ↦ (volume : Measure Euc[d])) :=
    measurePreserving_pi _ _ fun _ ↦
      MeasurePreserving.symm _ (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d))
  have hcomp := h2.comp h1
  refine hcomp.congr (matRowEquiv d).measurable (Filter.Eventually.of_forall fun W ↦ ?_)
  ext i j; rfl

private lemma volume_preserving_transpose (d : ℕ) :
    MeasurePreserving (Matrix.transpose : Mat[d] → Mat[d])
      (volume : Measure Mat[d]) (volume : Measure Mat[d]) := by
  let e1 : (Fin d × Fin d) ≃ (Σ _ : Fin d, Fin d) := (Equiv.sigmaEquivProd (Fin d) (Fin d)).symm
  let e2 : (Fin d × Fin d) ≃ (Fin d × Fin d) := Equiv.prodComm (Fin d) (Fin d)
  let prodToMat : (Fin d × Fin d → ℝ) ≃ᵐ Mat[d] :=
    (MeasurableEquiv.piCongrLeft (fun _ : Σ _ : Fin d, Fin d ↦ ℝ) e1).trans
      ((MeasurableEquiv.piCurry (fun _ _ ↦ ℝ)).trans (Matrix.ofMeasurableEquiv (Fin d) (Fin d) ℝ))
  have hmp : MeasurePreserving prodToMat
      (Measure.pi fun _ : Fin d × Fin d ↦ (volume : Measure ℝ)) (volume : Measure Mat[d]) := by
    have h1 := measurePreserving_piCongrLeft (fun _ : Σ _ : Fin d, Fin d ↦ (volume : Measure ℝ)) e1
    have h2 := TauCeti.measurePreserving_piCurry (fun _ _ : Fin d ↦ (volume : Measure ℝ))
    have h3 := Matrix.volume_preserving_ofMeasurableEquiv (Fin d) (Fin d) ℝ
    simp only [volume_pi] at h3
    exact ((h3.comp h2).comp h1).congr prodToMat.measurable
      (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hswap : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ : Fin d × Fin d ↦ ℝ) e2)
      (Measure.pi fun _ : Fin d × Fin d ↦ (volume : Measure ℝ))
      (Measure.pi fun _ : Fin d × Fin d ↦ (volume : Measure ℝ)) :=
    measurePreserving_piCongrLeft (fun _ : Fin d × Fin d ↦ (volume : Measure ℝ)) e2
  have hcomp := (hmp.comp hswap).comp hmp.symm
  refine hcomp.congr (Continuous.matrix_transpose continuous_id).measurable
    (Filter.Eventually.of_forall fun W ↦ ?_)
  have h1 (g : Fin d × Fin d → ℝ) (i j : Fin d) : prodToMat g i j = g (i, j) := by
    change Equiv.piCongrLeft (fun _ : Σ _ : Fin d, Fin d ↦ ℝ) e1 g (e1 (i, j)) = g (i, j)
    exact Equiv.piCongrLeft_apply_apply (fun _ : Σ _ : Fin d, Fin d ↦ ℝ) (e := e1) g (i, j)
  ext i j
  change prodToMat
    ((MeasurableEquiv.piCongrLeft (fun _ : Fin d × Fin d ↦ ℝ) e2) (prodToMat.symm W)) i j = W j i
  rw [h1]
  have h2 :
      (MeasurableEquiv.piCongrLeft (fun _ : Fin d × Fin d ↦ ℝ) e2) (prodToMat.symm W) (i, j) =
        (prodToMat.symm W) (j, i) := by
    change Equiv.piCongrLeft (fun _ : Fin d × Fin d ↦ ℝ) e2 (prodToMat.symm W) (e2 (j, i)) = _
    exact Equiv.piCongrLeft_apply_apply (fun _ : Fin d × Fin d ↦ ℝ) (e := e2)
      (prodToMat.symm W) (j, i)
  have h3 : (prodToMat.symm W) (j, i) = W j i := by
    have hap := congrFun (congrFun (prodToMat.apply_symm_apply W) j) i
    rwa [h1] at hap
  exact h2.trans h3

private lemma volume_preserving_matColEquiv (d : ℕ) :
    MeasurePreserving (matColEquiv d) (volume : Measure Mat[d])
      (Measure.pi fun _ : Fin d ↦ (volume : Measure Euc[d])) := by
  have hcomp := (volume_preserving_matRowEquiv d).comp (volume_preserving_transpose d)
  refine hcomp.congr (matColEquiv d).measurable (Filter.Eventually.of_forall fun W ↦ ?_)
  ext j i; rfl

private lemma volume_preserving_mul_orth_right (d : ℕ) (P : Orth[d]) :
    MeasurePreserving (fun W : Mat[d] ↦ W * (P : Mat[d]))
      (volume : Measure Mat[d]) (volume : Measure Mat[d]) := by
  let U := orthToLinearIsometryEquiv P⁻¹
  have hpi : MeasurePreserving (fun f : Fin d → Euc[d] ↦ fun i ↦ U (f i))
      (Measure.pi fun _ : Fin d ↦ (volume : Measure Euc[d]))
      (Measure.pi fun _ : Fin d ↦ (volume : Measure Euc[d])) :=
    measurePreserving_pi _ _ fun _ ↦ U.measurePreserving
  have hcomp :=
    ((volume_preserving_matRowEquiv d).symm.comp hpi).comp (volume_preserving_matRowEquiv d)
  refine hcomp.congr (continuous_id.matrix_mul continuous_const).measurable
    (Filter.Eventually.of_forall fun W ↦ ?_)
  ext i j
  have hPinv : ((P⁻¹ : Orth[d]) : Mat[d]) = (P : Mat[d])ᵀ := rfl
  dsimp [matRowEquiv]
  change (U (WithLp.toLp 2 fun j ↦ W i j)).ofLp j = (W * (P : Mat[d])) i j
  rw [show U = orthToLinearIsometryEquiv P⁻¹ from rfl, orthToLinearIsometryEquiv_apply,
    WithLp.ofLp_toLp]
  simp only [hPinv, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun r _ ↦ mul_comm ((P : Mat[d]) r j) (W i r)

private lemma abs_orth_entry_le_one {d : ℕ} (P : Orth[d]) (i j : Fin d) :
    |(P : Mat[d]) i j| ≤ 1 := by
  have hmul := congrFun (congrFun ((Matrix.mem_orthogonalGroup_iff (Fin d) ℝ).mp P.2) i) i
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq] at hmul
  have hsq : ((P : Mat[d]) i j) ^ 2 ≤ 1 := by
    have hle : ((P : Mat[d]) i j) ^ 2 ≤ ∑ k : Fin d, ((P : Mat[d]) i k) ^ 2 :=
      Finset.single_le_sum (fun k _ ↦ sq_nonneg _) (Finset.mem_univ j)
    simp_rw [← sq] at hmul
    linarith
  exact (sq_le_one_iff_abs_le_one _).mp hsq

private lemma col_ball_implies_entry_cube {d : ℕ} [NeZero d] {ε r₁ : ℝ} (hε : 0 < ε)
    (hr₁ : r₁ ≤ ε / (d : ℝ)) (P : Orth[d]) (W' : Mat[d])
    (hW' : ∀ k : Fin d, ‖matColEquiv d W' k - matColEquiv d P.1 k‖ < r₁) (i j : Fin d) :
    |(W' * ((P⁻¹ : Orth[d]) : Mat[d])) i j - (1 : Mat[d]) i j| ≤ ε := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (NeZero.pos d)
  have hsub : W' * ((P⁻¹ : Orth[d]) : Mat[d]) - 1 = (W' - P.1) * ((P⁻¹ : Orth[d]) : Mat[d]) := by
    rw [sub_mul, ← Submonoid.coe_mul, mul_inv_cancel, Submonoid.coe_one]
  have hPinv : ((P⁻¹ : Orth[d]) : Mat[d]) = P.1ᵀ := rfl
  have hdiff : (W' * ((P⁻¹ : Orth[d]) : Mat[d])) i j - (1 : Mat[d]) i j =
      ∑ k : Fin d, (W' i k - P.1 i k) * P.1 j k := by
    change (W' * ((P⁻¹ : Orth[d]) : Mat[d]) - 1) i j = _
    rw [hsub, hPinv]
    simp [Matrix.mul_apply, Matrix.transpose_apply]
  rw [hdiff]
  have hterm (k : Fin d) : |(W' i k - P.1 i k) * P.1 j k| ≤ ε / (d : ℝ) := by
    rw [abs_mul]
    have h1 : |W' i k - P.1 i k| ≤ ‖matColEquiv d W' k - matColEquiv d P.1 k‖ :=
      PiLp.norm_apply_le (matColEquiv d W' k - matColEquiv d P.1 k) i
    have h2 : |W' i k - P.1 i k| ≤ ε / (d : ℝ) := h1.trans ((hW' k).le.trans hr₁)
    calc |W' i k - P.1 i k| * |P.1 j k|
        ≤ (ε / (d : ℝ)) * 1 := mul_le_mul h2 (abs_orth_entry_le_one P j k)
          (abs_nonneg _) (div_pos hε hd_pos).le
      _ = ε / (d : ℝ) := mul_one _
  calc |∑ k : Fin d, (W' i k - P.1 i k) * P.1 j k|
      ≤ ∑ k : Fin d, |(W' i k - P.1 i k) * P.1 j k| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Fin d, (ε / (d : ℝ)) := Finset.sum_le_sum fun k _ ↦ hterm k
    _ = ε := by simp [Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hd_pos.ne']

private lemma measurableSet_cone_smul {d : ℕ} (I : Set ℝ) (hI : MeasurableSet I)
    (hI_pos : ∀ t ∈ I, 0 < t) {A : Set USphere[d]} (hA : MeasurableSet A) :
    MeasurableSet (I • ((↑) '' A : Set Euc[d])) := by
  have heq : I • ((↑) '' A : Set Euc[d]) = Subtype.val '' ((homeomorphUnitSphereProd Euc[d]) ⁻¹'
      (A ×ˢ (Subtype.val ⁻¹' I))) := by
    ext y
    simp only [mem_image, mem_preimage, mem_prod, Subtype.exists]
    constructor
    · rintro ⟨t, htI, _, ⟨u, huA, rfl⟩, rfl⟩
      have ht_pos : 0 < t := hI_pos t htI
      have hu0 : (u : Euc[d]) ≠ 0 :=
        norm_ne_zero_iff.mp (by rw [norm_eq_of_mem_sphere u]; exact one_ne_zero)
      have hy0 : t • (u : Euc[d]) ≠ 0 := smul_ne_zero ht_pos.ne' hu0
      refine ⟨t • u.1, hy0, ⟨?_, ?_⟩, rfl⟩
      · have hnorm : ‖t • (u : Euc[d])‖ = t := by
          rw [norm_smul, Real.norm_of_nonneg ht_pos.le, norm_eq_of_mem_sphere u, mul_one]
        have hu_eq : (homeomorphUnitSphereProd Euc[d] ⟨t • u.1, hy0⟩).1 = u := by
          ext i
          rw [homeomorphUnitSphereProd_apply_fst_coe, hnorm, smul_smul,
            inv_mul_cancel₀ ht_pos.ne', one_smul]
        rwa [hu_eq]
      · have hnorm : ‖t • (u : Euc[d])‖ = t := by
          rw [norm_smul, Real.norm_of_nonneg ht_pos.le, norm_eq_of_mem_sphere u, mul_one]
        rw [homeomorphUnitSphereProd_apply_snd_coe, hnorm]; exact htI
    · rintro ⟨y, hy0, ⟨huA, htI⟩, rfl⟩
      have h_snd : ((homeomorphUnitSphereProd Euc[d] ⟨y, hy0⟩).2 : ℝ) = ‖y‖ :=
        homeomorphUnitSphereProd_apply_snd_coe Euc[d] ⟨y, hy0⟩
      refine ⟨‖y‖, ?_, (homeomorphUnitSphereProd Euc[d] ⟨y, hy0⟩).1.1, ⟨_, huA, rfl⟩, ?_⟩
      · rwa [← h_snd]
      · rw [← h_snd]
        exact homeomorphUnitSphereProd_snd_smul_fst ⟨y, hy0⟩
  rw [heq]
  exact ((MeasurableEmbedding.subtype_coe
    (measurableSet_singleton (0 : Euc[d])).compl).measurableSet_image).mpr
    ((hA.prod (hI.preimage measurable_subtype_coe)).preimage
      (homeomorphUnitSphereProd Euc[d]).continuous.measurable)

private lemma measurableSet_matAct_cone {d : ℕ} (x : USphere[d]) {A : Set USphere[d]}
    (hA : MeasurableSet A) :
    MeasurableSet {W : Mat[d] |
      ∃ h : matAct W x.1 ≠ 0, normalizeSphere (matAct W x.1) h ∈ A} := by
  have heq : {W : Mat[d] | ∃ h : matAct W x.1 ≠ 0, normalizeSphere (matAct W x.1) h ∈ A} =
      {W : Mat[d] | matAct W x.1 ∈
        Subtype.val '' ((homeomorphUnitSphereProd Euc[d]) ⁻¹' (A ×ˢ univ))} := by
    ext W
    simp only [mem_ofPred_eq, mem_image, mem_preimage, mem_prod, mem_univ, and_true, Subtype.exists]
    constructor
    · rintro ⟨h, hA_mem⟩
      refine ⟨matAct W x.1, h, ?_, rfl⟩
      have hfst : (homeomorphUnitSphereProd Euc[d] ⟨matAct W x.1, h⟩).1 =
          normalizeSphere (matAct W x.1) h := by
        ext i; simp [homeomorphUnitSphereProd_apply_fst_coe]
      rwa [hfst]
    · rintro ⟨v, hv, hA_mem, rfl⟩
      refine ⟨hv, ?_⟩
      have hfst : (homeomorphUnitSphereProd Euc[d] ⟨matAct W x.1, hv⟩).1 =
          normalizeSphere (matAct W x.1) hv := by
        ext i; simp [homeomorphUnitSphereProd_apply_fst_coe]
      rwa [← hfst]
  rw [heq]
  have himg_meas : MeasurableSet
      (Subtype.val '' ((homeomorphUnitSphereProd Euc[d]) ⁻¹' (A ×ˢ univ))) :=
    ((MeasurableEmbedding.subtype_coe
      (measurableSet_singleton (0 : Euc[d])).compl).measurableSet_image).mpr
      ((hA.prod .univ).preimage (homeomorphUnitSphereProd Euc[d]).continuous.measurable)
  have hact_cont : Continuous fun W : Mat[d] ↦ matAct W x.1 := by
    have h1 : (fun W : Mat[d] ↦ matAct W x.1) =
        fun W : Mat[d] ↦ (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) W) x.1 := by ext W i; rfl
    rw [h1]
    exact Matrix.continuous_toEuclideanCLM.clm_apply continuous_const
  exact himg_meas.preimage hact_cont.measurable

private lemma volume_cone_ball_ge {d : ℕ} [NeZero d] {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1 / 2)
    {A : Set USphere[d]} (hA : MeasurableSet A) :
    ENNReal.ofReal (2 * ρ * (1 / 2 : ℝ) ^ (d - 1)) * (volume : Measure Euc[d]).toSphere A ≤
      (volume : Measure Euc[d]) (Ioo (1 - ρ) (1 + ρ) • ((↑) '' A)) := by
  let S : Set Euc[d] := Ioo (1 - ρ) (1 + ρ) • ((↑) '' A)
  have hS_meas : MeasurableSet S :=
    measurableSet_cone_smul (Ioo (1 - ρ) (1 + ρ)) measurableSet_Ioo
      (fun t ht ↦ by linarith [ht.1]) hA
  have hind : (volume : Measure Euc[d]) S =
      ∫⁻ x : Euc[d], S.indicator (fun _ ↦ (1 : ℝ≥0∞)) x := by
    rw [lintegral_indicator hS_meas, setLIntegral_const, one_mul]
  rw [show (volume : Measure Euc[d]) (Ioo (1 - ρ) (1 + ρ) • ((↑) '' A)) =
      (volume : Measure Euc[d]) S from rfl,
    hind, TauCeti.lintegral_eq_lintegral_toSphere_lintegral_Ioi
      (measurable_const.indicator hS_meas)]
  simp_rw [finrank_euclideanSpace_fin]
  have hinner (u : USphere[d]) :
      A.indicator (fun _ ↦ ENNReal.ofReal (2 * ρ * (1 / 2 : ℝ) ^ (d - 1))) u ≤
        ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (d - 1)) *
          S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (t • (u : Euc[d])) := by
    by_cases hu : u ∈ A
    · rw [indicator_of_mem hu]
      have hsub_t : Ioo (1 - ρ) (1 + ρ) ⊆ Ioi (0 : ℝ) := fun t ht ↦ by
        obtain ⟨ht1, _⟩ := Set.mem_Ioo.mp ht
        change (0 : ℝ) < t; linarith
      have hmin : ∫⁻ _ in Ioo (1 - ρ) (1 + ρ), ENNReal.ofReal ((1 / 2 : ℝ) ^ (d - 1)) ∂volume ≤
          ∫⁻ t in Ioi (0 : ℝ),
            ENNReal.ofReal (t ^ (d - 1)) *
              S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (t • (u : Euc[d])) ∂volume := by
        refine le_trans ?_ (lintegral_mono_set hsub_t)
        refine setLIntegral_mono' measurableSet_Ioo fun t ht ↦ ?_
        obtain ⟨ht1, _⟩ := Set.mem_Ioo.mp ht
        have hmem_S : t • (u : Euc[d]) ∈ S := ⟨t, ht, u.1, ⟨u, hu, rfl⟩, rfl⟩
        rw [indicator_of_mem hmem_S, mul_one]
        exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by norm_num) (by linarith) (d - 1))
      refine le_trans (le_of_eq ?_) hmin
      rw [setLIntegral_const, Real.volume_Ioo,
        show (1 + ρ) - (1 - ρ) = 2 * ρ by ring,
        ← ENNReal.ofReal_mul (by positivity : 0 ≤ (1 / 2 : ℝ) ^ (d - 1))]
      congr 1; ring
    · simp [hu]
  calc ENNReal.ofReal (2 * ρ * (1 / 2 : ℝ) ^ (d - 1)) * (volume : Measure Euc[d]).toSphere A
      = ∫⁻ u : USphere[d],
          A.indicator (fun _ ↦ ENNReal.ofReal (2 * ρ * (1 / 2 : ℝ) ^ (d - 1))) u
            ∂(volume : Measure Euc[d]).toSphere := by
        rw [lintegral_indicator hA, setLIntegral_const]
    _ ≤ ∫⁻ u : USphere[d],
          (∫⁻ t in Ioi (0 : ℝ),
            ENNReal.ofReal (t ^ (d - 1)) *
              S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (t • (u : Euc[d])))
            ∂(volume : Measure Euc[d]).toSphere := lintegral_mono hinner

private lemma volume_colSplit_cone {d : ℕ} [NeZero d] (P : Orth[d]) {S_cone : Set Euc[d]}
    (hS : MeasurableSet S_cone) {r₁ : ℝ} (hr₁ : 0 < r₁) :
    (volume : Measure Mat[d])
        {W' : Mat[d] | matColEquiv d W' 0 ∈ S_cone ∧
          ∀ k : Fin d, k ≠ 0 → matColEquiv d W' k ∈ Metric.ball (matColEquiv d P.1 k) r₁} =
      (volume : Measure Euc[d]) S_cone * (volume (Metric.ball (0 : Euc[d]) r₁)) ^ (d - 1) := by
  let E' : Set Mat[d] := {W' : Mat[d] | matColEquiv d W' 0 ∈ S_cone ∧
    ∀ k : Fin d, k ≠ 0 → matColEquiv d W' k ∈ Metric.ball (matColEquiv d P.1 k) r₁}
  have hsplit := (TauCeti.measurePreserving_piSplitAt
    (fun _ : Fin d ↦ (volume : Measure Euc[d])) 0).comp (volume_preserving_matColEquiv d)
  have hE'_pre :
      ((Equiv.piSplitAt 0 fun _ : Fin d ↦ Euc[d]) ∘ matColEquiv d) ⁻¹'
        (S_cone ×ˢ Set.univ.pi fun k : {k : Fin d // k ≠ 0} ↦
          Metric.ball (matColEquiv d P.1 k.1) r₁) = E' := by
    ext W'
    simp only [Function.comp_apply, Equiv.piSplitAt_apply, mem_preimage, mem_prod, Set.mem_pi,
      E', mem_ofPred_eq]
    constructor
    · rintro ⟨h0, hk⟩; exact ⟨h0, fun k hk0 ↦ hk ⟨k, hk0⟩ (mem_univ _)⟩
    · rintro ⟨h0, hk⟩; exact ⟨h0, fun k _ ↦ hk k.1 k.2⟩
  have h_eq : {W' : Mat[d] | matColEquiv d W' 0 ∈ S_cone ∧
      ∀ k : Fin d, k ≠ 0 → matColEquiv d W' k ∈ Metric.ball (matColEquiv d P.1 k) r₁} = E' := rfl
  rw [h_eq, ← hE'_pre, hsplit.measure_preimage
    (hS.prod (MeasurableSet.univ_pi fun _ ↦ measurableSet_ball)).nullMeasurableSet,
    Measure.prod_prod, Measure.pi_pi]
  congr 1
  have hvol_k (k : {k : Fin d // k ≠ 0}) :
      (volume : Measure Euc[d]) (Metric.ball (matColEquiv d P.1 k.1) r₁) =
        (volume : Measure Euc[d]) (Metric.ball (0 : Euc[d]) r₁) := by
    rw [Measure.addHaar_ball_of_pos (volume : Measure Euc[d]) (matColEquiv d P.1 k.1) hr₁,
      Measure.addHaar_ball_of_pos (volume : Measure Euc[d]) (0 : Euc[d]) hr₁]
  simp_rw [hvol_k, Finset.prod_const, Finset.card_univ]
  have hcard' : Fintype.card {k : Fin d // k ≠ 0} = d - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
  rw [hcard']

private lemma measurableSet_colSplit_cone {d : ℕ} [NeZero d] (P : Orth[d]) {S_cone : Set Euc[d]}
    (hS : MeasurableSet S_cone) (r₁ : ℝ) :
    MeasurableSet {W' : Mat[d] | matColEquiv d W' 0 ∈ S_cone ∧
      ∀ k : Fin d, k ≠ 0 → matColEquiv d W' k ∈ Metric.ball (matColEquiv d P.1 k) r₁} := by
  have h0 : MeasurableSet {W' : Mat[d] | matColEquiv d W' 0 ∈ S_cone} :=
    hS.preimage ((measurable_pi_apply 0).comp (matColEquiv d).measurable)
  have hrest : MeasurableSet (⋂ k : Fin d, ⋂ (_ : k ≠ 0),
      {W' : Mat[d] | matColEquiv d W' k ∈ Metric.ball (matColEquiv d P.1 k) r₁}) :=
    MeasurableSet.iInter fun k ↦ MeasurableSet.iInter fun _ ↦
      measurableSet_ball.preimage ((measurable_pi_apply k).comp (matColEquiv d).measurable)
  convert h0.inter hrest using 1
  ext W'
  simp

private lemma cone_subset_ball {d : ℕ} {r₁ ρ : ℝ} (hρ : ρ ≤ r₁ / 3) (x : USphere[d])
    {A : Set USphere[d]} (hA_ball : A ⊆ Metric.ball x (r₁ / 3)) :
    Ioo (1 - ρ) (1 + ρ) • ((↑) '' A : Set Euc[d]) ⊆ Metric.ball x.1 r₁ := by
  rintro v ⟨t, ⟨ht1, ht2⟩, _, ⟨u, huA, rfl⟩, rfl⟩
  rw [Metric.mem_ball, dist_eq_norm]
  have htu : ‖t • u.1 - u.1‖ = |t - 1| := by
    have hsub : t • u.1 - u.1 = (t - 1) • u.1 := by rw [sub_smul, one_smul]
    rw [hsub, norm_smul, Real.norm_eq_abs, norm_eq_of_mem_sphere u, mul_one]
  have hux : ‖u.1 - x.1‖ < r₁ / 3 := hA_ball huA
  have htri : ‖t • u.1 - x.1‖ ≤ ‖t • u.1 - u.1‖ + ‖u.1 - x.1‖ := by
    have h := norm_add_le (t • u.1 - u.1) (u.1 - x.1)
    rwa [show (t • u.1 - u.1) + (u.1 - x.1) = t • u.1 - x.1 by abel] at h
  have hlt_rho : |t - 1| < ρ := abs_lt.mpr ⟨by linarith, by linarith⟩
  linarith

private lemma entryDensity_cube_loc {d : ℕ} [NeZero d] {ε r₁ : ℝ} (hε : 0 < ε)
    (hr₁ : r₁ ≤ ε / (d : ℝ)) (P : Orth[d]) {x : USphere[d]}
    (hPx : orthToLinearIsometryEquiv P • eZero d = x) {q : Mat[d] → ℝ} {δ₀ : ℝ}
    (hq_loc : ∀ M : Mat[d], (∀ i j : Fin d, |M i j - (1 : Mat[d]) i j| ≤ ε) → δ₀ ≤ q M)
    (W : Mat[d]) (hW0 : matColEquiv d (W * P.1) 0 ∈ Metric.ball x.1 r₁)
    (hWk : ∀ k : Fin d, k ≠ 0 → matColEquiv d (W * P.1) k ∈ Metric.ball (matColEquiv d P.1 k) r₁) :
    δ₀ ≤ q W := by
  have hcolP0 : matColEquiv d P.1 0 = x.1 := by
    ext i
    rw [← hPx, LinearIsometryEquiv.coe_smul_unitSphere]
    change (P : Mat[d]) i 0 = ((orthToLinearIsometryEquiv P) (eZero d).1).ofLp i
    simp [orthToLinearIsometryEquiv_apply, eZero]
  have hW_ball : ∀ k : Fin d, ‖matColEquiv d (W * P.1) k - matColEquiv d P.1 k‖ < r₁ := fun k ↦ by
    by_cases hk : k = 0
    · subst hk; rw [hcolP0]; exact hW0
    · exact hWk k hk
  have hW_eq : W = (W * P.1) * ((P⁻¹ : Orth[d]) : Mat[d]) := by
    rw [Matrix.mul_assoc, ← Submonoid.coe_mul, mul_inv_cancel, Submonoid.coe_one, Matrix.mul_one]
  rw [hW_eq]
  exact hq_loc _ (col_ball_implies_entry_cube hε hr₁ P (W * P.1) hW_ball)

private lemma volume_compl_isUnit_det_eq_zero (d : ℕ) :
    (volume : Measure Mat[d]) {W : Mat[d] | IsUnit W.det}ᶜ = 0 := by
  have hc : ({W : Mat[d] | IsUnit W.det}ᶜ : Set Mat[d]) = {W | W.det = 0} := by
    ext W; simp [isUnit_iff_ne_zero]
  let e : (Fin d × Fin d → ℝ) ≃ᵐ Mat[d] :=
    { toFun := fun f ↦ Matrix.of fun i j ↦ f (i, j)
      invFun := fun W pq ↦ W pq.1 pq.2
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      measurable_toFun := Matrix.measurable_iff.mpr fun i j ↦ measurable_pi_apply (i, j)
      measurable_invFun :=
        Measurable.of_eval fun pq ↦ Matrix.measurable_apply (i := pq.1) (j := pq.2) }
  have hmp : MeasurePreserving e (Measure.pi fun _ : Fin d × Fin d ↦ (volume : Measure ℝ))
      (volume : Measure Mat[d]) := by
    let s : (Fin d × Fin d) ≃ (Σ _ : Fin d, Fin d) := (Equiv.sigmaEquivProd (Fin d) (Fin d)).symm
    have h1 := measurePreserving_piCongrLeft (fun _ : (Σ _ : Fin d, Fin d) ↦ (volume : Measure ℝ)) s
    have h2 := TauCeti.measurePreserving_piCurry
      (fun _ : Fin d ↦ fun _ : Fin d ↦ (volume : Measure ℝ))
    have h3 := Matrix.volume_preserving_ofMeasurableEquiv (Fin d) (Fin d) ℝ
    simp only [volume_pi] at h3
    refine ((h3.comp h2).comp h1).congr e.measurable (Filter.Eventually.of_forall fun f ↦ ?_)
    ext i j
    simp only [Function.comp_apply, e, MeasurableEquiv.coe_mk, Matrix.of_apply,
      Matrix.ofMeasurableEquiv_apply, MeasurableEquiv.coe_piCurry, Sigma.curry, s]
    exact (MeasurableEquiv.piCongrLeft_apply_apply
      (β := fun _ : (Σ _ : Fin d, Fin d) ↦ ℝ) s f ⟨i, j⟩).symm
  rw [hc, ← hmp.measure_preimage_equiv]
  let P : MvPolynomial (Fin d × Fin d) ℝ := (Matrix.mvPolynomialX (Fin d) (Fin d) ℝ).det
  have hpre : (e ⁻¹' {W : Mat[d] | W.det = 0}) =
      {f : Fin d × Fin d → ℝ | MvPolynomial.eval f P = 0} := by
    ext f
    change (Matrix.of fun i j ↦ f (i, j)).det = 0 ↔ MvPolynomial.eval f P = 0
    have hev : (MvPolynomial.eval f).mapMatrix (Matrix.mvPolynomialX (Fin d) (Fin d) ℝ) =
        Matrix.of fun i j ↦ f (i, j) := by ext i j; simp [Matrix.mvPolynomialX]
    rw [← hev, RingHom.map_det]
  rw [hpre]
  exact MvPolynomial.measure_pi_setOfPred_eval_eq_zero (fun _ ↦ (volume : Measure ℝ)) P
    (Matrix.det_mvPolynomialX_ne_zero (Fin d) ℝ)

/-- Any measure on `Mat[d]` with a Lebesgue density gives measure zero to singular matrices. -/
theorem ae_isUnit_det_of_eq_withDensity {d : ℕ} {μ : Measure Mat[d]} {q : Mat[d] → ℝ}
    (hμ_eq : μ = (volume : Measure Mat[d]).withDensity (fun W ↦ ENNReal.ofReal (q W))) :
    μ {W : Mat[d] | IsUnit W.det}ᶜ = 0 := by
  rw [hμ_eq]
  exact withDensity_absolutelyContinuous _ _ (volume_compl_isUnit_det_eq_zero d)

private lemma euclidOpNorm_le_of_entry_le {d : ℕ} (M : Mat[d]) {c : ℝ} (hc : 0 ≤ c)
    (hM : ∀ i j : Fin d, |M i j| ≤ c) :
    euclidOpNorm M ≤ (d : ℝ) * c := by
  rw [euclidOpNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
  set y : Euc[d] := (Matrix.toEuclideanLin M).toContinuousLinearMap x
  have hsq : ‖y‖ ^ 2 ≤ ((d : ℝ) * c * ‖x‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, mul_pow, EuclideanSpace.norm_sq_eq]
    simp_rw [Real.norm_eq_abs, sq_abs]
    have hrow (i : Fin d) : (y.ofLp i) ^ 2 ≤ (d : ℝ) * c ^ 2 * ∑ j : Fin d, (x.ofLp j) ^ 2 := by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d))
        (fun j ↦ M i j) (fun j ↦ x.ofLp j)
      have hMi : ∑ j : Fin d, (M i j) ^ 2 ≤ (d : ℝ) * c ^ 2 := by
        calc ∑ j : Fin d, (M i j) ^ 2
            ≤ ∑ _ : Fin d, c ^ 2 := Finset.sum_le_sum fun j _ ↦ by
              rw [← sq_abs]
              exact pow_le_pow_left₀ (abs_nonneg _) (hM i j) 2
          _ = (d : ℝ) * c ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
      calc (y.ofLp i) ^ 2
          = (∑ j : Fin d, M i j * x.ofLp j) ^ 2 := rfl
        _ ≤ (∑ j : Fin d, (M i j) ^ 2) * (∑ j : Fin d, (x.ofLp j) ^ 2) := hcs
        _ ≤ ((d : ℝ) * c ^ 2) * (∑ j : Fin d, (x.ofLp j) ^ 2) :=
            mul_le_mul_of_nonneg_right hMi (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    calc ∑ i : Fin d, (y.ofLp i) ^ 2
        ≤ ∑ _ : Fin d, ((d : ℝ) * c ^ 2 * ∑ j : Fin d, (x.ofLp j) ^ 2) :=
          Finset.sum_le_sum fun i _ ↦ hrow i
      _ = (d : ℝ) ^ 2 * c ^ 2 * ∑ j : Fin d, (x.ofLp j) ^ 2 := by
          simp [Finset.sum_const, nsmul_eq_mul]; ring
  have hrhs_nn : 0 ≤ (d : ℝ) * c * ‖x‖ := by positivity
  nlinarith [norm_nonneg y]

private lemma oneStep_linear_minorization_of_withDensity_cube {d : ℕ} [NeZero d]
    {μ : Measure Mat[d]} {q : Mat[d] → ℝ}
    (hμ_eq : μ = (volume : Measure Mat[d]).withDensity (fun W ↦ ENNReal.ofReal (q W)))
    {ε δ₀ : ℝ} (hε : 0 < ε) (hδ₀ : 0 < δ₀)
    (hq_loc : ∀ M : Mat[d], (∀ i j : Fin d, |M i j - (1 : Mat[d]) i j| ≤ ε) → δ₀ ≤ q M) :
    ∃ r > 0, ∃ c > 0, ∀ x : USphere[d], ∀ ⦃A : Set USphere[d]⦄,
      MeasurableSet A → A ⊆ Metric.ball x r →
      ENNReal.ofReal c * uniformSphereMeasure Euc[d] A ≤
        (matrixToGLMeasure μ) {W : GLMat[d] | glActSphere W x ∈ A} := by
  have _ : Nontrivial Euc[d] := ⟨0, WithLp.toLp 2 fun _ ↦ 1,
    fun h ↦ zero_ne_one (congrArg (fun v : Euc[d] ↦ v.ofLp ⟨0, NeZero.pos d⟩) h)⟩
  have hae_det := ae_isUnit_det_of_eq_withDensity hμ_eq
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (NeZero.pos d)
  let r₁ : ℝ := min (ε / (d : ℝ)) (1 / 2)
  have hr₁ : 0 < r₁ := lt_min (div_pos hε hd_pos) (by norm_num)
  let ρ : ℝ := min (r₁ / 3) (1 / 4)
  have hρ0 : 0 < ρ := lt_min (div_pos hr₁ (by norm_num)) (by norm_num)
  have hρ1 : ρ < 1 / 2 := (min_le_right _ _).trans_lt (by norm_num)
  let r : ℝ := r₁ / 3
  have hr : 0 < r := div_pos hr₁ (by norm_num)
  let V_other : ℝ≥0∞ := (volume (Metric.ball (0 : Euc[d]) r₁)) ^ (d - 1)
  have hV_pos : 0 < V_other := ENNReal.pow_pos (Metric.measure_ball_pos _ 0 hr₁) _
  have hV_top : V_other ≠ ∞ := ENNReal.pow_ne_top (measure_ball_lt_top.ne)
  have hS_pos : 0 < (volume : Measure Euc[d]).toSphere univ :=
    (Measure.measure_univ_ne_zero.mpr (Measure.toSphere_ne_zero _)).bot_lt
  have hS_top : (volume : Measure Euc[d]).toSphere univ ≠ ∞ := measure_ne_top _ _
  let c : ℝ := δ₀ * (2 * ρ * (1 / 2 : ℝ) ^ (d - 1)) * V_other.toReal *
    ((volume : Measure Euc[d]).toSphere univ).toReal
  have hc : 0 < c :=
    mul_pos (mul_pos (mul_pos hδ₀ (by positivity))
      (ENNReal.toReal_pos hV_pos.ne' hV_top))
      (ENNReal.toReal_pos hS_pos.ne' hS_top)
  refine ⟨r, hr, c, hc, fun x A hA hA_ball ↦ ?_⟩
  obtain ⟨P, hPx⟩ := exists_orth_smul_eq (eZero d) x
  let S_cone : Set Euc[d] := Ioo (1 - ρ) (1 + ρ) • ((↑) '' A)
  have hS_cone_meas : MeasurableSet S_cone :=
    measurableSet_cone_smul (Ioo (1 - ρ) (1 + ρ)) measurableSet_Ioo
      (fun t ht ↦ by linarith [ht.1]) hA
  have hS_cone_ball : S_cone ⊆ Metric.ball x.1 r₁ :=
    cone_subset_ball (min_le_left _ _) x hA_ball
  have hS_cone_ne : ∀ v ∈ S_cone, v ≠ 0 := by
    rintro v ⟨t, ⟨ht1, _⟩, _, ⟨u, _, rfl⟩, rfl⟩
    have hu0 : (u : Euc[d]) ≠ 0 :=
      norm_ne_zero_iff.mp (by rw [norm_eq_of_mem_sphere u]; exact one_ne_zero)
    exact smul_ne_zero (by linarith) hu0
  have hS_cone_norm : ∀ v ∈ S_cone, ∀ hv : v ≠ 0, normalizeSphere v hv ∈ A := by
    rintro v ⟨t, ⟨ht1, _⟩, _, ⟨u, huA, rfl⟩, rfl⟩ hv
    have hu0 : (u : Euc[d]) ≠ 0 :=
      norm_ne_zero_iff.mp (by rw [norm_eq_of_mem_sphere u]; exact one_ne_zero)
    rw [normalizeSphere_smul_of_pos (by linarith) u.1 hu0, normalizeSphere_coe_sphere u]
    exact huA
  let E' : Set Mat[d] :=
    {W' : Mat[d] | matColEquiv d W' 0 ∈ S_cone ∧
      ∀ k : Fin d, k ≠ 0 → matColEquiv d W' k ∈ Metric.ball (matColEquiv d P.1 k) r₁}
  let E : Set Mat[d] := (fun W : Mat[d] ↦ W * (P : Mat[d])) ⁻¹' E'
  have hE'_meas : MeasurableSet E' := measurableSet_colSplit_cone P hS_cone_meas r₁
  have hE_meas : MeasurableSet E :=
    hE'_meas.preimage (continuous_id.matrix_mul continuous_const).measurable
  have hE_loc : ∀ W ∈ E, δ₀ ≤ q W := fun W hW ↦
    entryDensity_cube_loc hε (min_le_left _ _) P hPx hq_loc W (hS_cone_ball hW.1) hW.2
  let T : Set Mat[d] :=
    {W : Mat[d] | ∃ h : matAct W x.1 ≠ 0, normalizeSphere (matAct W x.1) h ∈ A}
  have hT_pre : (Units.val : GLMat[d] → Mat[d]) ⁻¹' T = {W : GLMat[d] | glActSphere W x ∈ A} := by
    ext W; simp only [mem_preimage, T, mem_ofPred_eq]
    exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨_, h⟩⟩
  have hE_sub_T : E ⊆ T := by
    intro W hW
    have hact : matAct W x.1 = matColEquiv d (W * P.1) 0 := by
      have hPx_mat : x.1 = matAct P.1 (eZero d).1 := by
        rw [← hPx, LinearIsometryEquiv.coe_smul_unitSphere]
        ext i; simp [orthToLinearIsometryEquiv_apply, matAct_apply]
      rw [hPx_mat, ← matAct_mul]
      ext i
      simp [matAct_apply, matColEquiv, eZero, Matrix.mulVec, dotProduct, Matrix.mul_apply]
    have hmemS : matAct W x.1 ∈ S_cone := by rw [hact]; exact hW.1
    exact ⟨hS_cone_ne _ hmemS, hS_cone_norm _ hmemS _⟩
  have hT_meas : MeasurableSet T := measurableSet_matAct_cone x hA
  have hvol_E : (volume : Measure Mat[d]) E = (volume : Measure Euc[d]) S_cone * V_other := by
    rw [(volume_preserving_mul_orth_right d P).measure_preimage hE'_meas.nullMeasurableSet]
    exact volume_colSplit_cone P hS_cone_meas hr₁
  have hgl_eq : (matrixToGLMeasure μ) {W : GLMat[d] | glActSphere W x ∈ A} = μ T := by
    rw [← hT_pre, ← Measure.map_apply Units.continuous_val.measurable hT_meas,
      matrixToGLMeasure_map_val hae_det]
  rw [hgl_eq, hμ_eq, withDensity_apply _ hT_meas]
  calc ENNReal.ofReal c * uniformSphereMeasure Euc[d] A
      = ENNReal.ofReal δ₀ * (ENNReal.ofReal (2 * ρ * (1 / 2 : ℝ) ^ (d - 1)) *
          (volume : Measure Euc[d]).toSphere A) * V_other := by
        have hc_eq : ENNReal.ofReal c * ((volume : Measure Euc[d]).toSphere univ)⁻¹ =
            ENNReal.ofReal δ₀ * ENNReal.ofReal (2 * ρ * (1 / 2 : ℝ) ^ (d - 1)) * V_other := by
          rw [← ENNReal.ofReal_toReal hS_top,
            ← ENNReal.ofReal_inv_of_pos (ENNReal.toReal_pos hS_pos.ne' hS_top),
            ← ENNReal.ofReal_mul hc.le, ← ENNReal.ofReal_toReal hV_top,
            ← ENNReal.ofReal_mul hδ₀.le, ← ENNReal.ofReal_mul (by positivity)]
          congr 1; dsimp [c]
          rw [mul_assoc, mul_inv_cancel₀ (ENNReal.toReal_pos hS_pos.ne' hS_top).ne', mul_one]
        rw [uniformSphereMeasure_def, _root_.smul_apply, smul_eq_mul, ← mul_assoc, hc_eq]
        ring
    _ ≤ ENNReal.ofReal δ₀ * ((volume : Measure Euc[d]) S_cone * V_other) := by
        rw [mul_assoc]; gcongr; exact volume_cone_ball_ge hρ0 hρ1 hA
    _ = ENNReal.ofReal δ₀ * (volume : Measure Mat[d]) E := by rw [← hvol_E]
    _ = ∫⁻ _ in E, ENNReal.ofReal δ₀ ∂(volume : Measure Mat[d]) := (setLIntegral_const _ _).symm
    _ ≤ ∫⁻ W in E, ENNReal.ofReal (q W) ∂(volume : Measure Mat[d]) :=
        setLIntegral_mono' hE_meas fun W hW ↦ ENNReal.ofReal_le_ofReal (hE_loc W hW)
    _ ≤ ∫⁻ W in T, ENNReal.ofReal (q W) ∂(volume : Measure Mat[d]) := lintegral_mono_set hE_sub_T

/-- One-step linear spherical minorization on small balls for any measure on `Mat[d]` with a
Lebesgue density bounded below by a positive constant on an operator-norm neighborhood of the
identity (`Proposition \label{UniquenessofStationaryMeasure}`, `LLNandCLTProof.tex:298-304`). -/
theorem oneStep_linear_minorization_of_glDensity {d : ℕ} [NeZero d] {μ : Measure Mat[d]}
    {q : Mat[d] → ℝ}
    (hμ_eq : μ = (volume : Measure Mat[d]).withDensity (fun W ↦ ENNReal.ofReal (q W)))
    (hloc : ∃ ε > 0, ∃ δ > 0, ∀ W : Mat[d], euclidOpNorm (W - 1) < ε → δ ≤ q W) :
    ∃ r > 0, ∃ c > 0, ∀ x : USphere[d], ∀ ⦃A : Set USphere[d]⦄,
      MeasurableSet A → A ⊆ Metric.ball x r →
      ENNReal.ofReal c * uniformSphereMeasure Euc[d] A ≤
        (matrixToGLMeasure μ) {W : GLMat[d] | glActSphere W x ∈ A} := by
  rcases hloc with ⟨ε, hε, δ, hδ, hq_loc⟩
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (NeZero.pos d)
  have hε' : 0 < ε / (2 * (d : ℝ)) := div_pos hε (by positivity)
  refine oneStep_linear_minorization_of_withDensity_cube hμ_eq hε' hδ fun M hM ↦ hq_loc M ?_
  have hop := euclidOpNorm_le_of_entry_le (M - 1) hε'.le (fun i j ↦ hM i j)
  have hmul : (d : ℝ) * (ε / (2 * (d : ℝ))) = ε / 2 := by field_simp [hd_pos.ne']
  linarith

private lemma volume_map_const_smul_mat {d : ℕ} {r : ℝ} (hr : r ≠ 0) :
    (volume : Measure Mat[d]).map (fun W : Mat[d] ↦ r • W) =
      ENNReal.ofReal (|r ^ (d * d)|⁻¹) • (volume : Measure Mat[d]) := by
  let e : Mat[d] ≃ᵐ EuclideanSpace ℝ (Fin d × Fin d) := TauCeti.matrixVecMeasurableEquiv 2
  have he : MeasurePreserving e (volume : Measure Mat[d])
      (volume : Measure (EuclideanSpace ℝ (Fin d × Fin d))) :=
    TauCeti.volume_preserving_matrixVecMeasurableEquiv
  have hcomp : (fun W : Mat[d] ↦ r • W) =
      e.symm ∘ (fun v : EuclideanSpace ℝ (Fin d × Fin d) ↦ r • v) ∘ e := by
    funext W
    have hsmul : e (r • W) = r • e W := by
      dsimp only [e]
      rw [TauCeti.matrixVecMeasurableEquiv_apply, TauCeti.matrixVecMeasurableEquiv_apply,
        Matrix.vec_smul]
      rfl
    change r • W = e.symm (r • e W)
    rw [← hsmul, e.symm_apply_apply]
  rw [hcomp, ← Measure.map_map e.symm.measurable ((measurable_const_smul r).comp e.measurable),
    ← Measure.map_map (measurable_const_smul r) e.measurable, he.map_eq,
    Measure.map_addHaar_smul volume hr, finrank_euclideanSpace, Fintype.card_prod,
    Fintype.card_fin, Measure.map_smul _ e.symm.measurable.aemeasurable, he.symm.map_eq, abs_inv]

/-- One-step local linear spherical minorization on small balls under `0`-centered
`EntryDensityAssumptions d μ` (`d ≥ 1`, `Proposition \label{UniquenessofStationaryMeasure}`,
`LLNandCLTProof.tex:298-304`). -/
theorem oneStep_linear_minorization_entryDensity {d : ℕ} [NeZero d] {μ : Measure Mat[d]}
    (hμ : EntryDensityAssumptions d μ) :
    ∃ r > 0, ∃ c > 0, ∀ x : USphere[d], ∀ ⦃A : Set USphere[d]⦄,
      MeasurableSet A → A ⊆ Metric.ball x r →
      ENNReal.ofReal c * uniformSphereMeasure Euc[d] A ≤
        (matrixToGLMeasure μ) {W : GLMat[d] | glActSphere W x ∈ A} := by
  obtain ⟨_, q, hq_meas, _, _, hμ_eq, ε, hε, δ₀, hδ₀, hq_loc⟩ :=
    hμ.exists_jointDensity_and_absolutelyContinuous
  let s : ℝ := ε / 2
  have hs : 0 < s := half_pos hε
  let Φ : Mat[d] ≃ᵐ Mat[d] :=
    { toFun := fun W ↦ s⁻¹ • W
      invFun := fun M ↦ s • M
      left_inv := fun W ↦ by ext i j; exact mul_inv_cancel_left₀ hs.ne' (W i j)
      right_inv := fun M ↦ by ext i j; exact inv_mul_cancel_left₀ hs.ne' (M i j)
      measurable_toFun := (continuous_const_smul s⁻¹).measurable
      measurable_invFun := (continuous_const_smul s).measurable }
  let μ' : Measure Mat[d] := μ.map Φ
  have hvol_map : (volume : Measure Mat[d]).map Φ =
      ENNReal.ofReal (s ^ (d * d)) • (volume : Measure Mat[d]) := by
    rw [show (Φ : Mat[d] → Mat[d]) = fun W ↦ s⁻¹ • W from rfl,
      volume_map_const_smul_mat (inv_ne_zero hs.ne')]
    congr 2
    rw [inv_pow, abs_inv, abs_of_pos (pow_pos hs (d * d)), inv_inv]
  let q' : Mat[d] → ℝ := fun M ↦ s ^ (d * d) * q (s • M)
  have hμ'_eq : μ' = (volume : Measure Mat[d]).withDensity (fun M ↦ ENNReal.ofReal (q' M)) := by
    rw [show μ' = μ.map Φ from rfl, hμ_eq,
      Φ.map_withDensity (volume : Measure Mat[d]) (fun W ↦ ENNReal.ofReal (q W)), hvol_map]
    ext B hB
    have hmeas_q : Measurable fun M : Mat[d] ↦ ENNReal.ofReal (q (Φ.symm M)) :=
      (hq_meas.comp Φ.symm.measurable).ennreal_ofReal
    rw [withDensity_apply _ hB, withDensity_apply _ hB, Measure.restrict_smul,
      lintegral_smul_measure, smul_eq_mul, ← lintegral_const_mul _ hmeas_q]
    refine lintegral_congr fun M ↦ ?_
    dsimp only [Φ, q']
    exact (ENNReal.ofReal_mul (pow_nonneg hs.le _)).symm
  have hq'_loc : ∀ M : Mat[d], (∀ i j : Fin d, |M i j - (1 : Mat[d]) i j| ≤ 1) →
      s ^ (d * d) * δ₀ ≤ q' M := by
    intro M hM
    refine mul_le_mul_of_nonneg_left (hq_loc (s • M) fun i j ↦ ?_) (pow_nonneg hs.le _)
    have hMij := hM i j
    have h1ij : |(1 : Mat[d]) i j| ≤ 1 := by
      rw [Matrix.one_apply]; split_ifs <;> norm_num
    have hle2 : |M i j| ≤ 2 := by
      have htri : |M i j| ≤ |M i j - (1 : Mat[d]) i j| + |(1 : Mat[d]) i j| := by
        simpa [sub_add_cancel] using abs_add_le (M i j - (1 : Mat[d]) i j) ((1 : Mat[d]) i j)
      linarith
    change |s * M i j| ≤ ε
    rw [abs_mul, abs_of_pos hs]
    calc s * |M i j| ≤ s * 2 := mul_le_mul_of_nonneg_left hle2 hs.le
      _ = ε := by dsimp [s]; ring
  obtain ⟨r, hr, c, hc, hmin⟩ := oneStep_linear_minorization_of_withDensity_cube hμ'_eq
    zero_lt_one (mul_pos (pow_pos hs (d * d)) hδ₀) hq'_loc
  refine ⟨r, hr, c, hc, fun x A hA hA_ball ↦ ?_⟩
  refine (hmin x hA hA_ball).trans_eq ?_
  let T : Set Mat[d] :=
    {W : Mat[d] | ∃ h : matAct W x.1 ≠ 0, normalizeSphere (matAct W x.1) h ∈ A}
  have hT_meas : MeasurableSet T := measurableSet_matAct_cone x hA
  have hT_pre : (Units.val : GLMat[d] → Mat[d]) ⁻¹' T =
      {W : GLMat[d] | glActSphere W x ∈ A} := by
    ext W; simp only [mem_preimage, T, mem_ofPred_eq]
    exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨_, h⟩⟩
  have hT_scale : Φ ⁻¹' T = T := by
    ext W
    have hΦ : Φ W = s⁻¹ • W := rfl
    simp only [mem_preimage, T, mem_ofPred_eq, hΦ]
    have hact : matAct (s⁻¹ • W) x.1 = s⁻¹ • matAct W x.1 := by
      rw [matAct_apply, map_smul, LinearMap.smul_apply, matAct_apply]
    have hs_inv : 0 < s⁻¹ := inv_pos.mpr hs
    constructor
    · rintro ⟨h1, h2⟩
      have h0 : matAct W x.1 ≠ 0 := fun hW0 ↦ h1 (by rw [hact, hW0, smul_zero])
      refine ⟨h0, ?_⟩
      have hnorm_eq : normalizeSphere (matAct (s⁻¹ • W) x.1) h1 =
          normalizeSphere (matAct W x.1) h0 := by
        simp_rw [hact]
        exact normalizeSphere_smul_of_pos hs_inv (matAct W x.1) h0
      rw [← hnorm_eq]
      exact h2
    · rintro ⟨h0, h2⟩
      have h1 : matAct (s⁻¹ • W) x.1 ≠ 0 := by rw [hact]; exact smul_ne_zero hs_inv.ne' h0
      refine ⟨h1, ?_⟩
      have hnorm_eq : normalizeSphere (matAct (s⁻¹ • W) x.1) h1 =
          normalizeSphere (matAct W x.1) h0 := by
        simp_rw [hact]
        exact normalizeSphere_smul_of_pos hs_inv (matAct W x.1) h0
      rw [hnorm_eq]
      exact h2
  have hgl' : (matrixToGLMeasure μ') {W : GLMat[d] | glActSphere W x ∈ A} = μ' T := by
    rw [← hT_pre, ← Measure.map_apply Units.continuous_val.measurable hT_meas,
      matrixToGLMeasure_map_val (ae_isUnit_det_of_eq_withDensity hμ'_eq)]
  have hgl : (matrixToGLMeasure μ) {W : GLMat[d] | glActSphere W x ∈ A} = μ T := by
    rw [← hT_pre, ← Measure.map_apply Units.continuous_val.measurable hT_meas,
      matrixToGLMeasure_map_val (ae_isUnit_det_of_eq_withDensity hμ_eq)]
  rw [hgl', hgl, show μ' = μ.map Φ from rfl, Measure.map_apply Φ.measurable hT_meas, hT_scale]

private def matOneEquiv : Mat[1] ≃ᵐ ℝ where
  toFun W := W 0 0
  invFun t := Matrix.of fun _ _ ↦ t
  left_inv W := by ext i j; fin_cases i; fin_cases j; rfl
  right_inv _ := rfl
  measurable_toFun := Matrix.measurable_apply (i := 0) (j := 0)
  measurable_invFun := Matrix.measurable_iff.mpr fun _ _ ↦ measurable_id

private lemma volume_preserving_matOneEquiv :
    MeasurePreserving matOneEquiv (volume : Measure Mat[1]) (volume : Measure ℝ) := by
  have h1 := (Matrix.volume_preserving_ofMeasurableEquiv (Fin 1) (Fin 1) ℝ).symm
  have h2 := volume_preserving_funUnique (Fin 1) (Fin 1 → ℝ)
  have h3 := volume_preserving_funUnique (Fin 1) ℝ
  have hcomp := (h3.comp h2).comp h1
  refine hcomp.congr matOneEquiv.measurable (Filter.Eventually.of_forall fun _ ↦ rfl)

private lemma uSphere_one_eq_or_neg (x y : USphere[1]) : y = x ∨ y = -x := by
  have hsq (u : USphere[1]) : u.1.ofLp 0 ^ 2 = 1 := by
    have h1 := EuclideanSpace.norm_sq_eq u.1
    rw [norm_eq_of_mem_sphere u, one_pow, Fin.sum_univ_one] at h1
    simp only [Real.norm_eq_abs, sq_abs] at h1
    exact h1.symm
  rcases sq_eq_one_iff.mp (hsq x) with hx | hx <;>
    rcases sq_eq_one_iff.mp (hsq y) with hy | hy
  · left; ext i; rw [Subsingleton.elim i 0, hx, hy]
  · right; ext i; rw [Subsingleton.elim i 0]; change y.1.ofLp 0 = -(x.1.ofLp 0); linarith
  · right; ext i; rw [Subsingleton.elim i 0]; change y.1.ofLp 0 = -(x.1.ofLp 0); linarith
  · left; ext i; rw [Subsingleton.elim i 0, hx, hy]

private lemma uSphere_one_ne_neg (x : USphere[1]) : x ≠ -x := by
  intro h
  have h1 : x.1.ofLp 0 = -(x.1.ofLp 0) := congrArg (fun u : USphere[1] ↦ u.1.ofLp 0) h
  have h0 : x.1.ofLp 0 = 0 := by linarith
  have hsq : x.1.ofLp 0 ^ 2 = 1 := by
    have h2 := EuclideanSpace.norm_sq_eq x.1
    rw [norm_eq_of_mem_sphere x, one_pow, Fin.sum_univ_one] at h2
    simp only [Real.norm_eq_abs, sq_abs] at h2
    exact h2.symm
  rw [h0] at hsq; norm_num at hsq

private lemma uniformSphereMeasure_one_singleton (x : USphere[1]) :
    uniformSphereMeasure Euc[1] {x} = (2 : ℝ≥0∞)⁻¹ := by
  have _ : Nontrivial Euc[1] := ⟨0, WithLp.toLp 2 fun _ ↦ 1,
    fun h ↦ zero_ne_one (congrArg (fun v : Euc[1] ↦ v.ofLp 0) h)⟩
  let mS : Measure USphere[1] := uniformSphereMeasure Euc[1]
  let negIso : Euc[1] ≃ₗᵢ[ℝ] Euc[1] := LinearIsometryEquiv.neg ℝ
  let g : USphere[1] → USphere[1] := Subtype.map negIso fun v hv ↦ by
    simpa only [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map] using hv
  have hg_eq (y : USphere[1]) : g y = -y := by ext i; rfl
  have hg_meas : Measurable g := negIso.continuous.measurable.subtype_map _
  have hmap : mS.map g = mS := LinearIsometryEquiv.map_uniformSphereMeasure negIso
  have hpre : g ⁻¹' {x} = {-x} := by
    ext y; simp only [mem_preimage, mem_singleton_iff, hg_eq]
    exact ⟨fun h ↦ by rw [← h, neg_neg], fun h ↦ by rw [h, neg_neg]⟩
  have hm_eq : mS {x} = mS {-x} := by
    calc mS {x} = (mS.map g) {x} := by rw [hmap]
      _ = mS (g ⁻¹' {x}) := Measure.map_apply hg_meas (measurableSet_singleton x)
      _ = mS {-x} := by rw [hpre]
  have huniv : (univ : Set USphere[1]) = {x} ∪ {-x} := by
    ext y; simp only [mem_univ, mem_union, mem_singleton_iff, true_iff]
    exact uSphere_one_eq_or_neg x y
  have hdisj : Disjoint ({x} : Set USphere[1]) {-x} :=
    disjoint_singleton.mpr (uSphere_one_ne_neg x)
  have htwo : (2 : ℝ≥0∞) * mS {x} = 1 := by
    calc (2 : ℝ≥0∞) * mS {x} = mS {x} + mS {x} := two_mul _
      _ = mS {x} + mS {-x} := by rw [hm_eq]
      _ = mS ({x} ∪ {-x}) := (measure_union hdisj (measurableSet_singleton (-x))).symm
      _ = mS univ := by rw [← huniv]
      _ = 1 := measure_univ
  calc mS {x} = (2 : ℝ≥0∞)⁻¹ * ((2 : ℝ≥0∞) * mS {x}) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
    _ = (2 : ℝ≥0∞)⁻¹ := by rw [htwo, mul_one]

/-- One-step global spherical minorization on `USphere[1]` (`d = 1`) under `0`-centered
`EntryDensityAssumptions 1 μ` (`Proposition \label{UniquenessofStationaryMeasure}`,
`LLNandCLTProof.tex:298-304`). -/
theorem oneStep_global_minorization_entryDensity_one {μ : Measure Mat[1]}
    (hμ : EntryDensityAssumptions 1 μ) :
    ∃ c > 0, ∀ x : USphere[1], ∀ ⦃A : Set USphere[1]⦄, MeasurableSet A →
      ENNReal.ofReal c * uniformSphereMeasure Euc[1] A ≤
        (matrixToGLMeasure μ) {W : GLMat[1] | glActSphere W x ∈ A} := by
  obtain ⟨_, q, _, _, _, hμ_eq, ε, hε, δ₀, hδ₀, hq_loc⟩ :=
    hμ.exists_jointDensity_and_absolutelyContinuous
  have hae_det := ae_isUnit_det_of_eq_withDensity hμ_eq
  let c : ℝ := 2 * δ₀ * ε
  have hc : 0 < c := by positivity
  refine ⟨c, hc, fun x A hA ↦ ?_⟩
  let mS : Measure USphere[1] := uniformSphereMeasure Euc[1]
  let E_pos : Set Mat[1] := matOneEquiv ⁻¹' Ioc 0 ε
  let E_neg : Set Mat[1] := matOneEquiv ⁻¹' Ico (-ε) 0
  have hE_pos_meas : MeasurableSet E_pos := measurableSet_Ioc.preimage matOneEquiv.measurable
  have hE_neg_meas : MeasurableSet E_neg := measurableSet_Ico.preimage matOneEquiv.measurable
  have hE_disj : Disjoint E_pos E_neg := by
    rw [Set.disjoint_iff_inter_eq_empty]
    ext W
    simp only [E_pos, E_neg, mem_inter_iff, mem_preimage, mem_Ioc, mem_Ico, mem_empty_iff_false,
      iff_false]
    rintro ⟨⟨h1, _⟩, ⟨_, h2⟩⟩
    linarith
  have hvol_pos : (volume : Measure Mat[1]) E_pos = ENNReal.ofReal ε := by
    rw [volume_preserving_matOneEquiv.measure_preimage measurableSet_Ioc.nullMeasurableSet,
      Real.volume_Ioc, sub_zero]
  have hvol_neg : (volume : Measure Mat[1]) E_neg = ENNReal.ofReal ε := by
    rw [volume_preserving_matOneEquiv.measure_preimage measurableSet_Ico.nullMeasurableSet,
      Real.volume_Ico, zero_sub, neg_neg]
  have hμ_pos : ENNReal.ofReal (δ₀ * ε) ≤ μ E_pos := by
    rw [hμ_eq, withDensity_apply _ hE_pos_meas, ENNReal.ofReal_mul hδ₀.le, ← hvol_pos]
    calc ENNReal.ofReal δ₀ * (volume : Measure Mat[1]) E_pos
        = ∫⁻ _ in E_pos, ENNReal.ofReal δ₀ ∂(volume : Measure Mat[1]) :=
          (setLIntegral_const _ _).symm
      _ ≤ ∫⁻ W in E_pos, ENNReal.ofReal (q W) ∂(volume : Measure Mat[1]) := by
          refine setLIntegral_mono' hE_pos_meas fun W hW ↦ ENNReal.ofReal_le_ofReal (hq_loc W ?_)
          intro i j
          rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
          obtain ⟨hW1, hW2⟩ : 0 < W 0 0 ∧ W 0 0 ≤ ε := hW
          exact abs_le.mpr ⟨by linarith, hW2⟩
  have hμ_neg : ENNReal.ofReal (δ₀ * ε) ≤ μ E_neg := by
    rw [hμ_eq, withDensity_apply _ hE_neg_meas, ENNReal.ofReal_mul hδ₀.le, ← hvol_neg]
    calc ENNReal.ofReal δ₀ * (volume : Measure Mat[1]) E_neg
        = ∫⁻ _ in E_neg, ENNReal.ofReal δ₀ ∂(volume : Measure Mat[1]) :=
          (setLIntegral_const _ _).symm
      _ ≤ ∫⁻ W in E_neg, ENNReal.ofReal (q W) ∂(volume : Measure Mat[1]) := by
          refine setLIntegral_mono' hE_neg_meas fun W hW ↦ ENNReal.ofReal_le_ofReal (hq_loc W ?_)
          intro i j
          rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
          obtain ⟨hW1, hW2⟩ : -ε ≤ W 0 0 ∧ W 0 0 < 0 := hW
          exact abs_le.mpr ⟨hW1, by linarith⟩
  let T : Set Mat[1] :=
    {W : Mat[1] | ∃ h : matAct W x.1 ≠ 0, normalizeSphere (matAct W x.1) h ∈ A}
  have hT_meas : MeasurableSet T := measurableSet_matAct_cone x hA
  have hT_pre : (Units.val : GLMat[1] → Mat[1]) ⁻¹' T =
      {W : GLMat[1] | glActSphere W x ∈ A} := by
    ext W; simp only [mem_preimage, T, mem_ofPred_eq]
    exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨_, h⟩⟩
  have hgl_eq : (matrixToGLMeasure μ) {W : GLMat[1] | glActSphere W x ∈ A} = μ T := by
    rw [← hT_pre, ← Measure.map_apply Units.continuous_val.measurable hT_meas,
      matrixToGLMeasure_map_val hae_det]
  have hmat_eq : ∀ W : Mat[1], matAct W x.1 = (W 0 0) • x.1 := fun W ↦ by
    ext i
    rw [Subsingleton.elim i 0, matAct_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, PiLp.smul_apply, smul_eq_mul]
  have hx0 : (x : Euc[1]) ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [norm_eq_of_mem_sphere x]; exact one_ne_zero)
  have hE_pos_sub : x ∈ A → E_pos ⊆ T := fun hxA W hW ↦ by
    have ht : 0 < W 0 0 := hW.1
    have hne : matAct W x.1 ≠ 0 := by rw [hmat_eq]; exact smul_ne_zero ht.ne' hx0
    refine ⟨hne, ?_⟩
    have hnorm_eq : normalizeSphere (matAct W x.1) hne = x := by
      simp_rw [hmat_eq]
      rw [normalizeSphere_smul_of_pos ht x.1 hx0, normalizeSphere_coe_sphere x]
    rw [hnorm_eq]
    exact hxA
  have hE_neg_sub : -x ∈ A → E_neg ⊆ T := fun hnxA W hW ↦ by
    have ht : 0 < -W 0 0 := neg_pos.mpr hW.2
    have hact_neg : matAct W x.1 = (-W 0 0) • (-x).1 := by
      rw [hmat_eq]; change (W 0 0) • x.1 = (-W 0 0) • (-x.1); rw [smul_neg, neg_smul, neg_neg]
    have hnx0 : ((-x : USphere[1]) : Euc[1]) ≠ 0 :=
      norm_ne_zero_iff.mp (by rw [norm_eq_of_mem_sphere (-x)]; exact one_ne_zero)
    have hne : matAct W x.1 ≠ 0 := by rw [hact_neg]; exact smul_ne_zero ht.ne' hnx0
    refine ⟨hne, ?_⟩
    have hnorm_eq : normalizeSphere (matAct W x.1) hne = -x := by
      simp_rw [hact_neg]
      rw [normalizeSphere_smul_of_pos ht (-x).1 hnx0, normalizeSphere_coe_sphere (-x)]
    rw [hnorm_eq]
    exact hnxA
  have hc_half : ENNReal.ofReal c * (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (δ₀ * ε) := by
    rw [show c = 2 * (δ₀ * ε) by dsimp [c]; ring,
      ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, mul_assoc,
      mul_comm (ENNReal.ofReal (δ₀ * ε)), ← mul_assoc,
      ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
  rw [hgl_eq]
  have hA_split : A = (A ∩ {x}) ∪ (A ∩ {-x}) := by
    ext y
    simp only [mem_union, mem_inter_iff, mem_singleton_iff]
    refine ⟨fun hy ↦ ?_, fun h ↦ h.elim And.left And.left⟩
    rcases uSphere_one_eq_or_neg x y with rfl | rfl
    · exact Or.inl ⟨hy, rfl⟩
    · exact Or.inr ⟨hy, rfl⟩
  have hA_disj : Disjoint (A ∩ {x}) (A ∩ {-x}) :=
    Disjoint.mono inter_subset_right inter_subset_right
      (disjoint_singleton.mpr (uSphere_one_ne_neg x))
  have hmS_A : mS A = mS (A ∩ {x}) + mS (A ∩ {-x}) := by
    conv_lhs => rw [hA_split]
    exact measure_union hA_disj (hA.inter (measurableSet_singleton (-x)))
  change ENNReal.ofReal c * mS A ≤ μ T
  by_cases hxA : x ∈ A <;> by_cases hnxA : -x ∈ A
  · have hm1 : A ∩ {x} = {x} := inter_eq_right.mpr (singleton_subset_iff.mpr hxA)
    have hm2 : A ∩ {-x} = {-x} := inter_eq_right.mpr (singleton_subset_iff.mpr hnxA)
    rw [hmS_A, hm1, hm2, uniformSphereMeasure_one_singleton x,
      uniformSphereMeasure_one_singleton (-x), mul_add, hc_half]
    calc ENNReal.ofReal (δ₀ * ε) + ENNReal.ofReal (δ₀ * ε)
        ≤ μ E_pos + μ E_neg := add_le_add hμ_pos hμ_neg
      _ = μ (E_pos ∪ E_neg) := (measure_union hE_disj hE_neg_meas).symm
      _ ≤ μ T := measure_mono (union_subset (hE_pos_sub hxA) (hE_neg_sub hnxA))
  · have hm1 : A ∩ {x} = {x} := inter_eq_right.mpr (singleton_subset_iff.mpr hxA)
    have hm2 : A ∩ {-x} = ∅ := eq_empty_iff_forall_notMem.mpr fun y hy ↦ hnxA (hy.2 ▸ hy.1)
    rw [hmS_A, hm1, hm2, uniformSphereMeasure_one_singleton x, measure_empty, add_zero, hc_half]
    exact hμ_pos.trans (measure_mono (hE_pos_sub hxA))
  · have hm1 : A ∩ {x} = ∅ := eq_empty_iff_forall_notMem.mpr fun y hy ↦ hxA (hy.2 ▸ hy.1)
    have hm2 : A ∩ {-x} = {-x} := inter_eq_right.mpr (singleton_subset_iff.mpr hnxA)
    rw [hmS_A, hm1, hm2, uniformSphereMeasure_one_singleton (-x), measure_empty, zero_add, hc_half]
    exact hμ_neg.trans (measure_mono (hE_neg_sub hnxA))
  · have hm1 : A ∩ {x} = ∅ := eq_empty_iff_forall_notMem.mpr fun y hy ↦ hxA (hy.2 ▸ hy.1)
    have hm2 : A ∩ {-x} = ∅ := eq_empty_iff_forall_notMem.mpr fun y hy ↦ hnxA (hy.2 ▸ hy.1)
    rw [hmS_A, hm1, hm2, measure_empty, add_zero, mul_zero]
    exact zero_le

end Papers.arxiv_2602_10949
end
