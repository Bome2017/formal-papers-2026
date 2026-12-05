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

import PaperLib.Probability.RandomWalk.CocycleLimitTheorems
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Moments.Variance
import Papers.arxiv_2602_10949.GaussianIntegral
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Independence.CondExp
import TauCeti.Topology.Algebra.OrthogonalGroup

/-!
# Gaussian and Orthogonal Lyapunov Formulas

Right-`O(d)`-invariance of i.i.d. Gaussian and scaled-orthogonal Haar matrix laws, unique
spherical stationarity of `leakyUniformRayMeasure`, and closed-form Lyapunov exponent formulas for
generalized and standard Leaky ReLU networks under Gaussian and orthogonal initialization
(`\label{LyapunovGaussianFormula}` and `\label{LyapunovOrthogonalFormula}`, `main.tex:336-351`)
for `arXiv:2602.10949v2` (Kogler–Schwarz–Kittle, 2026), formalized under standard Lean axioms.
-/

public section
noncomputable section
namespace Papers.arxiv_2602_10949
open MeasureTheory ProbabilityTheory Topology Set Filter TauCeti.Probability
open scoped ENNReal NNReal Matrix MatrixGroups Papers.arxiv_2602_10949

local notation "Euc[" d "]" => EuclideanSpace ℝ (Fin d)
local notation "Mat[" d "]" => Matrix (Fin d) (Fin d) ℝ
local notation "GLMat[" d "]" => Matrix.GeneralLinearGroup (Fin d) ℝ
local notation "Orth[" d "]" => Matrix.orthogonalGroup (Fin d) ℝ
local notation "USphere[" d "]" => Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1

/-! ### 1. Right-`O(d)`-Invariance and Sphere Transitivity -/

private def orthToGL {d : ℕ} (Q : Orth[d]) : GLMat[d] :=
  ⟨(Q : Mat[d]), ((Q⁻¹ : Orth[d]) : Mat[d]),
    by rw [← Submonoid.coe_mul, mul_inv_cancel, Submonoid.coe_one],
    by rw [← Submonoid.coe_mul, inv_mul_cancel, Submonoid.coe_one]⟩

private lemma exists_orth_matAct_eq {d : ℕ} (x y : USphere[d]) :
    ∃ Q : Orth[d], matAct (Q : Mat[d]) x.1 = y.1 := by
  by_cases h : y = -x
  · refine ⟨(-1 : Orth[d]), ?_⟩; subst h
    have hneg : ((-1 : Orth[d]) : Mat[d]) = -1 := rfl
    ext i; simp [matAct_apply, Matrix.toEuclideanLin, hneg]
  · let R := TauCeti.sphereRotation x y
    refine ⟨⟨(R : Mat[d]), R.2.1⟩, ?_⟩
    have hmul := TauCeti.sphereRotation_mulVec (b := x) (y := y) h
    ext i; simpa [matAct_apply, Matrix.toEuclideanLin, R] using congrFun hmul i

private lemma map_transpose_stdGaussianMatrixMeasure (d : ℕ) :
    (stdGaussianMatrixMeasure d d).map Matrix.transpose = stdGaussianMatrixMeasure d d := by
  let toMat : (Fin d × Fin d → ℝ) → Mat[d] := fun f ↦ Matrix.of fun i j ↦ f (i, j)
  have htoMat_meas : Measurable toMat :=
    Matrix.measurable_iff.mpr fun i j ↦ measurable_pi_apply (i, j)
  have hmt : Measurable (Matrix.transpose : Mat[d] → Mat[d]) :=
    continuous_id.matrix_transpose.measurable
  let e : (Fin d × Fin d) ≃ (Fin d × Fin d) := Equiv.prodComm (Fin d) (Fin d)
  have hmp : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ : Fin d × Fin d ↦ ℝ) e)
      (Measure.pi fun _ : Fin d × Fin d ↦ gaussianReal 0 1)
      (Measure.pi fun _ : Fin d × Fin d ↦ gaussianReal 0 1) :=
    measurePreserving_piCongrLeft (fun _ : Fin d × Fin d ↦ gaussianReal 0 1) e
  have hcomm : Matrix.transpose ∘ toMat =
      toMat ∘ MeasurableEquiv.piCongrLeft (fun _ : Fin d × Fin d ↦ ℝ) e := by
    ext f i j
    change f (j, i) = (Equiv.piCongrLeft (fun _ : Fin d × Fin d ↦ ℝ) e f) (i, j)
    rw [Equiv.piCongrLeft_apply]; rfl
  rw [stdGaussianMatrixMeasure_def, Measure.map_map hmt htoMat_meas, hcomm,
    ← Measure.map_map htoMat_meas (MeasurableEquiv.measurable _), hmp.map_eq]

private lemma map_mul_right_stdGaussianMatrixMeasure (d : ℕ) (Q : Orth[d]) :
    (stdGaussianMatrixMeasure d d).map (fun W : Mat[d] ↦ W * (Q : Mat[d])) =
      stdGaussianMatrixMeasure d d := by
  have hinvQ : ((Q⁻¹ : Orth[d]) : Mat[d]) = (Q : Mat[d])ᵀ := by
    rw [Matrix.UnitaryGroup.inv_val, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial]
  have hmt : Measurable (Matrix.transpose : Mat[d] → Mat[d]) :=
    continuous_id.matrix_transpose.measurable
  have hlm : Measurable (fun W : Mat[d] ↦ ((Q⁻¹ : Orth[d]) : Mat[d]) * W) :=
    (continuous_const.matrix_mul continuous_id).measurable
  have hcomp : (fun W : Mat[d] ↦ W * (Q : Mat[d])) =
      Matrix.transpose ∘ (fun W : Mat[d] ↦ ((Q⁻¹ : Orth[d]) : Mat[d]) * W) ∘
        Matrix.transpose := by
    ext W i j; simp [hinvQ, Matrix.mul_apply, mul_comm]
  rw [hcomp, ← Measure.map_map hmt (hlm.comp hmt), ← Measure.map_map hlm hmt,
    map_transpose_stdGaussianMatrixMeasure,
    (measurePreserving_mul_stdGaussianMatrixMeasure d d Q⁻¹).map_eq,
    map_transpose_stdGaussianMatrixMeasure]

private lemma iidGaussianMatrixMeasure_eq_map_smul (d : ℕ) (σ : ℝ) :
    iidGaussianMatrixMeasure d σ =
      (stdGaussianMatrixMeasure d d).map (fun W : Mat[d] ↦ σ • W) := by
  let toMat : (Fin d × Fin d → ℝ) → Mat[d] := fun f ↦ Matrix.of fun i j ↦ f (i, j)
  have htoMat_meas : Measurable toMat :=
    Matrix.measurable_iff.mpr fun i j ↦ measurable_pi_apply (i, j)
  have hm_mul : Measurable (fun (f : Fin d × Fin d → ℝ) p ↦ σ * f p) :=
    measurable_pi_iff.mpr fun p ↦ measurable_const.mul (measurable_pi_apply p)
  have hpi : (Measure.pi fun _ : Fin d × Fin d ↦ gaussianReal 0 (1 : ℝ≥0)).map
      (fun f p ↦ σ * f p) =
      Measure.pi fun _ : Fin d × Fin d ↦ gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩ := by
    rw [Measure.pi_map_pi (μ := fun _ : Fin d × Fin d ↦ gaussianReal 0 (1 : ℝ≥0))
      (f := fun _ : Fin d × Fin d ↦ fun u : ℝ ↦ σ * u)
      fun _ ↦ (measurable_const.mul measurable_id).aemeasurable]
    congr 1; ext p; rw [gaussianReal_map_const_mul, mul_zero, mul_one]; rfl
  have hcomm : (fun W : Mat[d] ↦ σ • W) ∘ toMat = toMat ∘ fun f p ↦ σ * f p := by
    ext f i j; simp [toMat]
  rw [stdGaussianMatrixMeasure_def, Measure.map_map (measurable_const_smul σ) htoMat_meas,
    hcomm, ← Measure.map_map htoMat_meas hm_mul, hpi, iidGaussianMatrixMeasure_def,
    gaussianMatrixMeasure_def]

/-- **Right-`O(d)`-invariance for i.i.d. centered Gaussian matrices**: if
`W ~ iidGaussianMatrixMeasure d σ` and `Q ∈ O(d)`, then `W * Q` has the same law as `W`. -/
theorem map_mul_right_iidGaussianMatrixMeasure (d : ℕ) (σ : ℝ) (Q : Orth[d]) :
    (iidGaussianMatrixMeasure d σ).map (fun W : Mat[d] ↦ W * (Q : Mat[d])) =
      iidGaussianMatrixMeasure d σ := by
  have hm_mul : Measurable (fun W : Mat[d] ↦ W * (Q : Mat[d])) :=
    (continuous_id.matrix_mul continuous_const).measurable
  have hcomm : (fun W : Mat[d] ↦ W * (Q : Mat[d])) ∘ (fun W : Mat[d] ↦ σ • W) =
      (fun W : Mat[d] ↦ σ • W) ∘ (fun W : Mat[d] ↦ W * (Q : Mat[d])) := by
    ext W i j; simp
  rw [iidGaussianMatrixMeasure_eq_map_smul,
    Measure.map_map hm_mul (measurable_const_smul σ), hcomm,
    ← Measure.map_map (measurable_const_smul σ) hm_mul,
    map_mul_right_stdGaussianMatrixMeasure]

/-- **Right-`O(d)`-invariance for scaled orthogonal Haar matrices**: if
`W ~ scaledOrthogonalHaar d η` and `Q ∈ O(d)`, then `W * Q` has the same law as `W`. -/
theorem map_mul_right_scaledOrthogonalHaar (d : ℕ) (η : ℝ) (Q : Orth[d]) :
    (scaledOrthogonalHaar d η).map (fun W : Mat[d] ↦ W * (Q : Mat[d])) =
      scaledOrthogonalHaar d η := by
  have hm_mul : Measurable (fun W : Mat[d] ↦ W * (Q : Mat[d])) :=
    (continuous_id.matrix_mul continuous_const).measurable
  have hmeas_smul : Measurable (fun R : Orth[d] ↦ η • (R : Mat[d])) :=
    (continuous_subtype_val.const_smul η).measurable
  have hcomm : (fun W : Mat[d] ↦ W * (Q : Mat[d])) ∘ (fun R : Orth[d] ↦ η • (R : Mat[d])) =
      (fun R : Orth[d] ↦ η • (R : Mat[d])) ∘ (· * Q) := by
    ext R i j; simp [Submonoid.coe_mul]
  rw [scaledOrthogonalHaar_def, Measure.map_map hm_mul hmeas_smul, hcomm,
    ← Measure.map_map hmeas_smul (measurable_mul_const Q),
    map_mul_right_eq_self (orthogonalHaarProbMeasure d) Q]

private lemma map_mul_right_matrixToGLMeasure {d : ℕ} {μ : Measure Mat[d]}
    (hae : μ {W : Mat[d] | IsUnit W.det}ᶜ = 0)
    (hinv : ∀ Q : Orth[d], μ.map (fun W : Mat[d] ↦ W * (Q : Mat[d])) = μ) (Q : Orth[d]) :
    (matrixToGLMeasure μ).map (fun W : GLMat[d] ↦ W * orthToGL Q) = matrixToGLMeasure μ := by
  have hemb : MeasurableEmbedding (Units.val : GLMat[d] → Mat[d]) :=
    (IsOpenUnits.isOpenEmbedding_unitsVal (M := Mat[d])).measurableEmbedding
  have hm_mul : Measurable (fun W : Mat[d] ↦ W * (Q : Mat[d])) :=
    (continuous_id.matrix_mul continuous_const).measurable
  apply hemb.map_injective
  rw [Measure.map_map hemb.measurable (measurable_mul_const (orthToGL Q))]
  have hcomm : Units.val ∘ (fun W : GLMat[d] ↦ W * orthToGL Q) =
      (fun W : Mat[d] ↦ W * (Q : Mat[d])) ∘ Units.val := by
    ext W i j; rfl
  rw [hcomm, ← Measure.map_map hm_mul hemb.measurable, matrixToGLMeasure_map_val hae, hinv Q]

/-! ### 2. Stationary Spherical Law `leakyUniformRayMeasure` -/

/-- The pushed-forward uniform ray measure `Φ_*(m_{S^{d-1}})` under the positively homogeneous
activation `Φ(x) = applyActivation (genLeakyReLU α₁ α₂) x`, which is the true unique stationary
probability measure on `RaySpace d` for both Gaussian and orthogonal weight laws. -/
def leakyUniformRayMeasure (d : ℕ) (α₁ α₂ : ℝ) (h₁ : α₁ ≠ 0) (h₂ : α₂ ≠ 0) :
    Measure (RaySpace d) :=
  (uniformRayMeasure d).map (fun r : RaySpace d ↦ genLeakyReLUPosHom (d := d) α₁ α₂ h₁ h₂ 1 • r)

theorem leakyUniformRayMeasure_def (d : ℕ) (α₁ α₂ : ℝ) (h₁ : α₁ ≠ 0) (h₂ : α₂ ≠ 0) :
    leakyUniformRayMeasure d α₁ α₂ h₁ h₂ =
      (uniformRayMeasure d).map
        (fun r : RaySpace d ↦ genLeakyReLUPosHom (d := d) α₁ α₂ h₁ h₂ 1 • r) := by
  rw [leakyUniformRayMeasure]

scoped instance instIsProbabilityMeasureLeakyUniformRayMeasure (d : ℕ) [NeZero d] (α₁ α₂ : ℝ)
    (h₁ : α₁ ≠ 0) (h₂ : α₂ ≠ 0) :
    IsProbabilityMeasure (leakyUniformRayMeasure d α₁ α₂ h₁ h₂) := by
  rw [leakyUniformRayMeasure_def]
  exact (Measure.isProbabilityMeasure_map_iff
    (continuous_const_smul (genLeakyReLUPosHom (d := d) α₁ α₂ h₁ h₂ 1)).measurable.aemeasurable).2
    inferInstance

/-- First standard basis vector `e₁` on the unit sphere `USphere[d]`. -/
def unitBasisZero (d : ℕ) [NeZero d] : USphere[d] :=
  ⟨EuclideanSpace.single (0 : Fin d) 1, mem_sphere_zero_iff_norm.mpr (by simp)⟩

theorem unitBasisZero_def (d : ℕ) [NeZero d] :
    unitBasisZero d =
      ⟨EuclideanSpace.single (0 : Fin d) 1, mem_sphere_zero_iff_norm.mpr (by simp)⟩ := by
  rw [unitBasisZero]

private lemma nontrivial_euc (d : ℕ) [NeZero d] : Nontrivial Euc[d] := by
  refine ⟨0, (unitBasisZero d).1, fun h ↦ ?_⟩
  have hnorm := norm_eq_of_mem_sphere (unitBasisZero d)
  rw [← h, norm_zero] at hnorm; exact zero_ne_one hnorm

private lemma matAct_unitBasisZero {d : ℕ} [NeZero d] (W : Mat[d]) :
    matAct W (unitBasisZero d).1 = WithLp.toLp 2 (fun i : Fin d ↦ W i 0) := by
  ext i; simp [unitBasisZero, matAct_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply]

private lemma map_col_zero_iidGaussianMatrixMeasure_one (d : ℕ) [NeZero d] :
    (iidGaussianMatrixMeasure d 1).map (fun W : Mat[d] ↦ matAct W (unitBasisZero d).1) =
      stdGaussian Euc[d] := by
  let emb : Fin d ↪ Fin d × Fin d := ⟨fun i ↦ (i, 0), fun _ _ h ↦ congrArg Prod.fst h⟩
  have h1 := TauCeti.measurePreserving_pi_comp_embedding
    (fun _ : Fin d × Fin d ↦ gaussianReal 0 (1 : ℝ≥0)) emb
  have htoMat_meas : Measurable (fun f : Fin d × Fin d → ℝ ↦ Matrix.of fun i j ↦ f (i, j)) :=
    Matrix.measurable_iff.mpr fun i j ↦ measurable_pi_apply (i, j)
  have hm_col : Measurable (fun W : Mat[d] ↦ fun i : Fin d ↦ W i 0) :=
    measurable_pi_iff.mpr fun i ↦ Matrix.measurable_apply (i := i) (j := 0)
  have hcol : (iidGaussianMatrixMeasure d 1).map (fun W : Mat[d] ↦ fun i : Fin d ↦ W i 0) =
      Measure.pi fun _ : Fin d ↦ gaussianReal 0 1 := by
    have hvar : (⟨(1 : ℝ) ^ 2, sq_nonneg 1⟩ : ℝ≥0) = 1 := by ext; norm_num
    rw [iidGaussianMatrixMeasure_def, gaussianMatrixMeasure_def]
    simp_rw [hvar]; rw [Measure.map_map hm_col htoMat_meas]; exact h1.map_eq
  rw [stdGaussian_eq_map_pi_orthonormalBasis (EuclideanSpace.basisFun (Fin d) ℝ)]
  have hsum_eq : (fun x : Fin d → ℝ ↦ ∑ i : Fin d, x i • EuclideanSpace.basisFun (Fin d) ℝ i) =
      fun x : Fin d → ℝ ↦ WithLp.toLp 2 x := by
    ext x j; simp [EuclideanSpace.basisFun_apply, Pi.single_apply]
  have hcomp_mat : (WithLp.toLp 2 : (Fin d → ℝ) → Euc[d]) ∘ (fun W : Mat[d] ↦ fun i ↦ W i 0) =
      fun W : Mat[d] ↦ matAct W (unitBasisZero d).1 :=
    funext fun W ↦ (matAct_unitBasisZero W).symm
  rw [hsum_eq, ← hcol, Measure.map_map (PiLp.continuous_toLp 2 _).measurable hm_col, hcomp_mat]

private lemma sphereDirection_smul_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (e : Metric.sphere (0 : E) 1) {c : ℝ} (hc : 0 < c) (v : E) :
    TauCeti.sphereDirection e (c • v) = TauCeti.sphereDirection e v := by
  by_cases hv : v = 0
  · simp [hv]
  · ext1; rw [TauCeti.coe_sphereDirection_of_ne_zero e (smul_ne_zero hc.ne' hv),
      TauCeti.coe_sphereDirection_of_ne_zero e hv, NormedSpace.normalize_smul_of_pos hc]

/-- **Orthogonal Haar first-column sphere law**: for `Q ~ orthogonalHaarProbMeasure d` (`d ≥ 1`),
the normalized column `Q e₁` has law `uniformSphereMeasure Euc[d]`, coinciding with the
radial direction of a standard Gaussian column `W e₁` under `iidGaussianMatrixMeasure d 1`. -/
theorem orthogonalHaar_col_zero_eq_uniformSphereMeasure (d : ℕ) [NeZero d] :
    (orthogonalHaarProbMeasure d).map
        (fun Q : Orth[d] ↦
          TauCeti.sphereDirection (unitBasisZero d) (matAct (Q : Mat[d]) (unitBasisZero d).1)) =
      uniformSphereMeasure Euc[d] ∧
      (iidGaussianMatrixMeasure d 1).map
          (fun W : Mat[d] ↦
            TauCeti.sphereDirection (unitBasisZero d) (matAct W (unitBasisZero d).1)) =
        uniformSphereMeasure Euc[d] := by
  have _ := nontrivial_euc d
  let act : Orth[d] → USphere[d] → USphere[d] := fun Q u ↦
    ⟨orthToLinearIsometryEquiv Q u.1,
      mem_sphere_zero_iff_norm.mpr (by rw [LinearIsometryEquiv.norm_map, norm_eq_of_mem_sphere u])⟩
  have hact_cont : Continuous (Function.uncurry act) :=
    Continuous.subtype_mk
      (((continuous_orthToLinearIsometryEquiv d).comp continuous_fst).clm_apply
        (continuous_subtype_val.comp continuous_snd)) _
  have hact_meas : Measurable (Function.uncurry act) := hact_cont.measurable
  let γ := orthogonalHaarProbMeasure d
  let σ := uniformSphereMeasure Euc[d]
  have hleft : (γ.prod σ).map (Function.uncurry act) = σ := by
    ext s hs
    rw [Measure.map_apply hact_meas hs, Measure.prod_apply (hact_meas hs)]
    have hinner (Q : Orth[d]) : σ ((fun u : USphere[d] ↦ (Q, u)) ⁻¹' (Function.uncurry act ⁻¹' s)) =
        σ s := by
      have hmap : σ.map (act Q) = σ := by
        have h := (orthToLinearIsometryEquiv Q).map_uniformSphereMeasure
        have heq : (Subtype.map (orthToLinearIsometryEquiv Q) fun x hx ↦
            mem_sphere_zero_iff_norm.mpr (by
              rw [LinearIsometryEquiv.norm_map]; exact mem_sphere_zero_iff_norm.mp hx)) =
            act Q := by
          ext u i; simp [act, orthToLinearIsometryEquiv_apply]
        rwa [heq] at h
      have hmQ : Measurable (act Q) :=
        (hact_cont.comp (continuous_const.prodMk continuous_id)).measurable
      have hpre : ((fun u : USphere[d] ↦ (Q, u)) ⁻¹' (Function.uncurry act ⁻¹' s)) =
          act Q ⁻¹' s := rfl
      rw [hpre, ← Measure.map_apply hmQ hs, hmap]
    simp_rw [hinner, lintegral_const, measure_univ, mul_one]
  have hright : (γ.prod σ).map (Function.uncurry act) =
      γ.map (fun Q : Orth[d] ↦ act Q (unitBasisZero d)) := by
    ext s hs
    have hmap_R : (γ.map (fun Q : Orth[d] ↦ act Q (unitBasisZero d))) s =
        γ {Q : Orth[d] | act Q (unitBasisZero d) ∈ s} :=
      Measure.map_apply (hact_cont.comp (continuous_id.prodMk continuous_const)).measurable hs
    rw [Measure.map_apply hact_meas hs, Measure.prod_apply_symm (hact_meas hs), hmap_R]
    have hinner (u : USphere[d]) :
        γ ((fun Q : Orth[d] ↦ (Q, u)) ⁻¹' (Function.uncurry act ⁻¹' s)) =
          γ {Q : Orth[d] | act Q (unitBasisZero d) ∈ s} := by
      obtain ⟨Q₀, hQ₀⟩ := exists_orth_matAct_eq (unitBasisZero d) u
      have hu : act Q₀ (unitBasisZero d) = u := by
        apply Subtype.ext
        have h1 : (orthToLinearIsometryEquiv Q₀ (unitBasisZero d).1 : Euc[d]) =
            matAct (Q₀ : Mat[d]) (unitBasisZero d).1 := by
          ext i; simp [orthToLinearIsometryEquiv_apply, matAct_apply, Matrix.toEuclideanLin]
        exact h1.trans hQ₀
      have hset : ((fun Q : Orth[d] ↦ (Q, u)) ⁻¹' (Function.uncurry act ⁻¹' s)) =
          (· * Q₀) ⁻¹' {Q : Orth[d] | act Q (unitBasisZero d) ∈ s} := by
        ext Q; simp only [mem_preimage, mem_ofPred_eq, Function.uncurry_apply_pair]
        have hmul : act Q u = act (Q * Q₀) (unitBasisZero d) := by
          apply Subtype.ext; rw [← hu]; simp [act, map_mul]
        rw [hmul]
      rw [hset]
      have hmap_γ := map_mul_right_eq_self γ Q₀
      calc γ ((· * Q₀) ⁻¹' {Q : Orth[d] | act Q (unitBasisZero d) ∈ s})
          = (γ.map (· * Q₀)) {Q : Orth[d] | act Q (unitBasisZero d) ∈ s} :=
            (Measure.map_apply (measurable_mul_const Q₀)
              ((hact_cont.comp (continuous_id.prodMk continuous_const)).measurable hs)).symm
        _ = γ {Q : Orth[d] | act Q (unitBasisZero d) ∈ s} := by rw [hmap_γ]
    simp_rw [hinner, lintegral_const, measure_univ, mul_one]
  have heq_orth : (fun Q : Orth[d] ↦
      TauCeti.sphereDirection (unitBasisZero d) (matAct (Q : Mat[d]) (unitBasisZero d).1)) =
      fun Q : Orth[d] ↦ act Q (unitBasisZero d) := by
    funext Q
    have hactQ : matAct (Q : Mat[d]) (unitBasisZero d).1 = (act Q (unitBasisZero d)).1 := by
      ext j; simp [act, orthToLinearIsometryEquiv_apply]
    rw [hactQ, TauCeti.sphereDirection_coe]
  refine ⟨by rw [heq_orth, ← hright, hleft], ?_⟩
  have hmeas_act0 : Measurable (fun W : Mat[d] ↦ matAct W (unitBasisZero d).1) :=
    ((Matrix.continuous_toEuclideanCLM (ι := Fin d) (𝕜 := ℝ)).clm_apply
      continuous_const).measurable
  change ((iidGaussianMatrixMeasure d 1).map
    (TauCeti.sphereDirection (unitBasisZero d) ∘
      fun W : Mat[d] ↦ matAct W (unitBasisZero d).1)) = uniformSphereMeasure Euc[d]
  rw [← Measure.map_map (TauCeti.measurable_sphereDirection _) hmeas_act0,
    map_col_zero_iidGaussianMatrixMeasure_one d, stdGaussian_map_sphereDirection]

private lemma map_sphereDirection_iidGaussianMatrixMeasure (d : ℕ) [NeZero d] {σ : ℝ}
    (hσ : 0 < σ) :
    (matrixToGLMeasure (iidGaussianMatrixMeasure d σ)).map
      (fun W : GLMat[d] ↦ TauCeti.sphereDirection (unitBasisZero d)
        (matAct (W : Mat[d]) (unitBasisZero d).1)) =
      uniformSphereMeasure Euc[d] := by
  have hae_det := (iidGaussianMatrixMeasure_entryDensityAssumptions d hσ).ae_isUnit_det
  have hmeas_dir : Measurable (TauCeti.sphereDirection (unitBasisZero d)) :=
    TauCeti.measurable_sphereDirection _
  have hmeas_act : Measurable (fun W : Mat[d] ↦ matAct W (unitBasisZero d).1) :=
    ((Matrix.continuous_toEuclideanCLM (ι := Fin d) (𝕜 := ℝ)).clm_apply
      continuous_const).measurable
  let dir0 : Mat[d] → USphere[d] :=
    fun W ↦ TauCeti.sphereDirection (unitBasisZero d) (matAct W (unitBasisZero d).1)
  have hdir_meas : Measurable dir0 := hmeas_dir.comp hmeas_act
  have hcomp_map :
      (matrixToGLMeasure (iidGaussianMatrixMeasure d σ)).map
        (fun W : GLMat[d] ↦ TauCeti.sphereDirection (unitBasisZero d)
          (matAct (W : Mat[d]) (unitBasisZero d).1)) =
      ((matrixToGLMeasure (iidGaussianMatrixMeasure d σ)).map Units.val).map dir0 :=
    (Measure.map_map hdir_meas Units.continuous_val.measurable).symm
  rw [hcomp_map, matrixToGLMeasure_map_val hae_det]
  have hσ_eq : iidGaussianMatrixMeasure d σ =
      (iidGaussianMatrixMeasure d 1).map (fun W : Mat[d] ↦ σ • W) := by
    rw [iidGaussianMatrixMeasure_eq_map_smul,
      iidGaussianMatrixMeasure_one_eq_stdGaussianMatrixMeasure]
  rw [hσ_eq, Measure.map_map hdir_meas (measurable_const_smul σ)]
  have heq_fn : dir0 ∘ (fun W : Mat[d] ↦ σ • W) = dir0 := by
    funext W; dsimp only [Function.comp_apply, dir0]
    rw [show matAct (σ • W) (unitBasisZero d).1 = σ • matAct W (unitBasisZero d).1 by
      ext j; simp [matAct_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec,
        dotProduct, Finset.mul_sum], sphereDirection_smul_eq _ hσ]
  rw [heq_fn]
  exact (orthogonalHaar_col_zero_eq_uniformSphereMeasure d).2

private lemma map_sphereDirection_scaledOrthogonalHaar (d : ℕ) [NeZero d] {η : ℝ} (hη : 0 < η) :
    (matrixToGLMeasure (scaledOrthogonalHaar d η)).map
      (fun W : GLMat[d] ↦ TauCeti.sphereDirection (unitBasisZero d)
        (matAct (W : Mat[d]) (unitBasisZero d).1)) =
      uniformSphereMeasure Euc[d] := by
  have hae_det := (scaledOrthogonalHaar_orthogonalDensityAssumptions d hη).ae_isUnit_det
  have hmeas_dir : Measurable (TauCeti.sphereDirection (unitBasisZero d)) :=
    TauCeti.measurable_sphereDirection _
  have hmeas_act : Measurable (fun W : Mat[d] ↦ matAct W (unitBasisZero d).1) :=
    ((Matrix.continuous_toEuclideanCLM (ι := Fin d) (𝕜 := ℝ)).clm_apply
      continuous_const).measurable
  have hmeas_smul : Measurable (fun Q : Orth[d] ↦ η • (Q : Mat[d])) :=
    (continuous_subtype_val.const_smul η).measurable
  let dir0 : Mat[d] → USphere[d] :=
    fun W ↦ TauCeti.sphereDirection (unitBasisZero d) (matAct W (unitBasisZero d).1)
  have hdir_meas : Measurable dir0 := hmeas_dir.comp hmeas_act
  have hcomp_map :
      (matrixToGLMeasure (scaledOrthogonalHaar d η)).map
        (fun W : GLMat[d] ↦ TauCeti.sphereDirection (unitBasisZero d)
          (matAct (W : Mat[d]) (unitBasisZero d).1)) =
      ((matrixToGLMeasure (scaledOrthogonalHaar d η)).map Units.val).map dir0 :=
    (Measure.map_map hdir_meas Units.continuous_val.measurable).symm
  rw [hcomp_map, matrixToGLMeasure_map_val hae_det, scaledOrthogonalHaar_def,
    Measure.map_map hdir_meas hmeas_smul]
  have heq_fn : dir0 ∘ (fun Q : Orth[d] ↦ η • (Q : Mat[d])) =
      fun Q : Orth[d] ↦
        TauCeti.sphereDirection (unitBasisZero d) (matAct (Q : Mat[d]) (unitBasisZero d).1) := by
    funext Q; dsimp only [Function.comp_apply, dir0]
    rw [show matAct (η • (Q : Mat[d])) (unitBasisZero d).1 =
        η • matAct (Q : Mat[d]) (unitBasisZero d).1 by
      ext j; simp [matAct_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec,
        dotProduct, Finset.mul_sum], sphereDirection_smul_eq _ hη]
  rw [heq_fn]
  exact (orthogonalHaar_col_zero_eq_uniformSphereMeasure d).1

private lemma map_smul_eq_leakyUniformRayMeasure_of_inv {d : ℕ} [NeZero d] (α₁ α₂ : ℝ)
    (h₁ : α₁ ≠ 0) (h₂ : α₂ ≠ 0) {μ : Measure Mat[d]}
    (hae : μ {W : Mat[d] | IsUnit W.det}ᶜ = 0)
    (hinv : ∀ Q : Orth[d], μ.map (fun W : Mat[d] ↦ W * (Q : Mat[d])) = μ)
    (hdir0 : (matrixToGLMeasure μ).map
      (fun W : GLMat[d] ↦ TauCeti.sphereDirection (unitBasisZero d)
        (matAct (W : Mat[d]) (unitBasisZero d).1)) =
      uniformSphereMeasure Euc[d]) :
    ∀ r : RaySpace d,
      (leakyActionMeasure α₁ α₂ h₁ h₂ μ).map (fun f : PosHomMap d ↦ f • r) =
        leakyUniformRayMeasure d α₁ α₂ h₁ h₂ := by
  intro r
  let x : USphere[d] := (sphereHomeomorphRaySpace d).symm r
  have hx : sphereHomeomorphRaySpace d x = r := (sphereHomeomorphRaySpace d).apply_symm_apply r
  obtain ⟨Q, hQ⟩ := exists_orth_matAct_eq (unitBasisZero d) x
  have hmeas_dir : Measurable (TauCeti.sphereDirection (unitBasisZero d)) :=
    TauCeti.measurable_sphereDirection _
  have hmeas_act0 : Measurable (fun W : GLMat[d] ↦ matAct (W : Mat[d]) (unitBasisZero d).1) :=
    (((Matrix.continuous_toEuclideanCLM (ι := Fin d) (𝕜 := ℝ)).comp
      Units.continuous_val).clm_apply continuous_const).measurable
  have hdirx : (matrixToGLMeasure μ).map
      (fun W : GLMat[d] ↦ TauCeti.sphereDirection (unitBasisZero d) (matAct (W : Mat[d]) x.1)) =
      uniformSphereMeasure Euc[d] := by
    let dir0GL : GLMat[d] → USphere[d] :=
      fun W ↦ TauCeti.sphereDirection (unitBasisZero d) (matAct (W : Mat[d]) (unitBasisZero d).1)
    have hdir0_meas : Measurable dir0GL := hmeas_dir.comp hmeas_act0
    have hcomp_map :
        (matrixToGLMeasure μ).map
          (fun W : GLMat[d] ↦ TauCeti.sphereDirection (unitBasisZero d) (matAct (W : Mat[d]) x.1)) =
        ((matrixToGLMeasure μ).map (fun W : GLMat[d] ↦ W * orthToGL Q)).map dir0GL := by
      rw [Measure.map_map hdir0_meas (measurable_mul_const (orthToGL Q))]
      congr 1; funext W; dsimp only [Function.comp_apply, dir0GL]
      rw [show matAct (W : Mat[d]) x.1 =
        matAct ((W * orthToGL Q : GLMat[d]) : Mat[d]) (unitBasisZero d).1 by
        rw [← hQ, ← matAct_mul]; rfl]
    rw [hcomp_map, map_mul_right_matrixToGLMeasure hae hinv Q]
    exact hdir0
  have hpoint (W : GLMat[d]) :
      genLeakyReLUPosHom α₁ α₂ h₁ h₂ W • r =
        genLeakyReLUPosHom (d := d) α₁ α₂ h₁ h₂ 1 •
          sphereHomeomorphRaySpace d
            (TauCeti.sphereDirection (unitBasisZero d) (matAct (W : Mat[d]) x.1)) := by
    have hx_ne : x.1 ≠ 0 := norm_ne_zero_iff.mp (by rw [norm_eq_of_mem_sphere x]; exact one_ne_zero)
    have hWx_ne : matAct (W : Mat[d]) x.1 ≠ 0 := matAct_generalLinearGroup_ne_zero W hx_ne
    have hWx_pos : 0 < ‖matAct (W : Mat[d]) x.1‖ := norm_pos_iff.mpr hWx_ne
    have hdir_eq : (TauCeti.sphereDirection (unitBasisZero d) (matAct (W : Mat[d]) x.1) : Euc[d]) =
        ‖matAct (W : Mat[d]) x.1‖⁻¹ • matAct (W : Mat[d]) x.1 :=
      TauCeti.coe_sphereDirection_of_ne_zero _ hWx_ne
    rw [← hx]
    change genLeakyReLUPosHom α₁ α₂ h₁ h₂ W • rayMk x.1 hx_ne =
      genLeakyReLUPosHom (d := d) α₁ α₂ h₁ h₂ 1 •
        rayMk (TauCeti.sphereDirection (unitBasisZero d) (matAct (W : Mat[d]) x.1) : Euc[d]) _
    rw [posHomMap_smul_rayMk, posHomMap_smul_rayMk, rayMk_eq_iff]
    refine ⟨‖matAct (W : Mat[d]) x.1‖, hWx_pos, ?_⟩
    rw [genLeakyReLUPosHom_apply, genLeakyReLUPosHom_apply, Units.val_one, matAct_one,
      hdir_eq, applyActivation_genLeakyReLU_smul_of_pos α₁ α₂ (inv_pos.mpr hWx_pos),
      smul_smul, mul_inv_cancel₀ hWx_pos.ne', one_smul]
  have hmeas_dirx : Measurable (fun W : GLMat[d] ↦
      TauCeti.sphereDirection (unitBasisZero d) (matAct (W : Mat[d]) x.1)) :=
    hmeas_dir.comp (((Matrix.continuous_toEuclideanCLM (ι := Fin d) (𝕜 := ℝ)).comp
      Units.continuous_val).clm_apply continuous_const).measurable
  let act1 : RaySpace d → RaySpace d := fun u ↦ genLeakyReLUPosHom (d := d) α₁ α₂ h₁ h₂ 1 • u
  have hm_leaky : Measurable act1 :=
    (continuous_const_smul (genLeakyReLUPosHom (d := d) α₁ α₂ h₁ h₂ 1)).measurable
  have hcomp_eq : (fun f : PosHomMap d ↦ f • r) ∘ genLeakyReLUPosHom α₁ α₂ h₁ h₂ =
      (act1 ∘ sphereHomeomorphRaySpace d) ∘
        (fun W : GLMat[d] ↦
          TauCeti.sphereDirection (unitBasisZero d) (matAct (W : Mat[d]) x.1)) :=
    funext hpoint
  rw [leakyActionMeasure_def, Measure.map_map (ProbabilityTheory.measurable_smul_const r)
    (continuous_genLeakyReLUPosHom α₁ α₂ h₁ h₂).measurable, hcomp_eq,
    ← Measure.map_map (hm_leaky.comp (sphereHomeomorphRaySpace d).continuous.measurable) hmeas_dirx,
    hdirx, ← Measure.map_map hm_leaky (sphereHomeomorphRaySpace d).continuous.measurable,
    ← uniformRayMeasure_def, ← leakyUniformRayMeasure_def]

/-- `leakyUniformRayMeasure d α₁ α₂ h₁ h₂` is stationary for `matrixToGLMeasure μ`, unique among
probability measures on `RaySpace d`, and equal to `actionConv (matrixToGLMeasure μ) ν` for every
probability measure `ν` on `RaySpace d`. -/
def IsUniqueLeakyStationary (d : ℕ) (α₁ α₂ : ℝ) (h₁ : α₁ ≠ 0) (h₂ : α₂ ≠ 0)
    (μ : Measure Mat[d]) : Prop :=
  let _ : SMul GLMat[d] (RaySpace d) := genLeakyReLUSMul α₁ α₂ h₁ h₂
  IsActionStationary (matrixToGLMeasure μ) (leakyUniformRayMeasure d α₁ α₂ h₁ h₂) ∧
    HasUniqueActionStationaryProb (matrixToGLMeasure μ) (RaySpace d) ∧
    (∀ ν : Measure (RaySpace d), IsProbabilityMeasure ν →
      actionConv (matrixToGLMeasure μ) ν = leakyUniformRayMeasure d α₁ α₂ h₁ h₂) ∧
    (∀ ν' : Measure (RaySpace d), IsProbabilityMeasure ν' →
      IsActionStationary (matrixToGLMeasure μ) ν' →
      ν' = leakyUniformRayMeasure d α₁ α₂ h₁ h₂)

theorem isUniqueLeakyStationary_iff (d : ℕ) (α₁ α₂ : ℝ) (h₁ : α₁ ≠ 0)
    (h₂ : α₂ ≠ 0) (μ : Measure Mat[d]) :
    let _ : SMul GLMat[d] (RaySpace d) := genLeakyReLUSMul α₁ α₂ h₁ h₂
    IsUniqueLeakyStationary d α₁ α₂ h₁ h₂ μ ↔
      IsActionStationary (matrixToGLMeasure μ) (leakyUniformRayMeasure d α₁ α₂ h₁ h₂) ∧
        HasUniqueActionStationaryProb (matrixToGLMeasure μ) (RaySpace d) ∧
        (∀ ν : Measure (RaySpace d), IsProbabilityMeasure ν →
          actionConv (matrixToGLMeasure μ) ν = leakyUniformRayMeasure d α₁ α₂ h₁ h₂) ∧
        (∀ ν' : Measure (RaySpace d), IsProbabilityMeasure ν' →
          IsActionStationary (matrixToGLMeasure μ) ν' →
          ν' = leakyUniformRayMeasure d α₁ α₂ h₁ h₂) :=
  Iff.rfl

private lemma hasUniqueActionStationaryProb_of_inv {d : ℕ} [NeZero d] (α₁ α₂ : ℝ) (h₁ : α₁ ≠ 0)
    (h₂ : α₂ ≠ 0) {μ : Measure Mat[d]}
    [IsProbabilityMeasure (μ.comap (Units.val : GLMat[d] → Mat[d]))]
    (hae : μ {W : Mat[d] | IsUnit W.det}ᶜ = 0)
    (hinv : ∀ Q : Orth[d], μ.map (fun W : Mat[d] ↦ W * (Q : Mat[d])) = μ)
    (hdir0 : (matrixToGLMeasure μ).map
      (fun W : GLMat[d] ↦ TauCeti.sphereDirection (unitBasisZero d)
        (matAct (W : Mat[d]) (unitBasisZero d).1)) =
      uniformSphereMeasure Euc[d]) :
    IsUniqueLeakyStationary d α₁ α₂ h₁ h₂ μ := by
  let _ : SMul GLMat[d] (RaySpace d) := genLeakyReLUSMul α₁ α₂ h₁ h₂
  have _ : ContinuousSMul GLMat[d] (RaySpace d) := continuousSMul_genLeakyReLUSMul α₁ α₂ h₁ h₂
  have _ : IsProbabilityMeasure (matrixToGLMeasure μ) := by
    change IsProbabilityMeasure (μ.comap Units.val); infer_instance
  have hconst := map_smul_eq_leakyUniformRayMeasure_of_inv α₁ α₂ h₁ h₂ hae hinv hdir0
  have hstat_leaky := hasUniqueActionStationaryProb_of_const_map
    (leakyActionMeasure α₁ α₂ h₁ h₂ μ) hconst
  have hconv_eq (ν : Measure (RaySpace d)) [IsProbabilityMeasure ν] :
      actionConv (matrixToGLMeasure μ) ν = actionConv (leakyActionMeasure α₁ α₂ h₁ h₂ μ) ν := by
    rw [actionConv_def, actionConv_def, leakyActionMeasure_def]
    have hprod : ((matrixToGLMeasure μ).map (genLeakyReLUPosHom α₁ α₂ h₁ h₂)).prod ν =
        ((matrixToGLMeasure μ).prod ν).map (Prod.map (genLeakyReLUPosHom α₁ α₂ h₁ h₂) id) := by
      simpa only [Measure.map_id] using
        Measure.map_prod_map (μa := matrixToGLMeasure μ) (μc := ν)
          (continuous_genLeakyReLUPosHom α₁ α₂ h₁ h₂).measurable measurable_id
    rw [hprod, Measure.map_map measurable_action_uncurry
      ((continuous_genLeakyReLUPosHom α₁ α₂ h₁ h₂).measurable.prodMap measurable_id)]
    rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [isActionStationary_iff, hconv_eq, ← isActionStationary_iff]; exact hstat_leaky.1
  · exact (hasUniqueActionStationaryProb_gl_iff_leakyActionMeasure α₁ α₂ h₁ h₂ μ).mpr
      hstat_leaky.2.1
  · intro ν hν; rw [hconv_eq]; exact actionConv_eq_of_forall_map_eq _ hconst ν
  · intro ν' hν' hst
    rw [isActionStationary_iff, hconv_eq, ← isActionStationary_iff] at hst
    exact hstat_leaky.2.2 ν' hν' hst

/-- **Unique stationary spherical probability measure (Gaussian case)**: for `d ≥ 1`, `σ > 0`,
and `α₁, α₂ ≠ 0`, `leakyUniformRayMeasure d α₁ α₂ h₁ h₂` is the unique stationary probability
measure for `iidGaussianMatrixMeasure d σ` on `RaySpace d`. -/
theorem hasUniqueActionStationaryProb_iidGaussianMatrixMeasure {d : ℕ} [NeZero d] {σ : ℝ}
    (hσ : 0 < σ) {α₁ α₂ : ℝ} (h₁ : α₁ ≠ 0) (h₂ : α₂ ≠ 0) :
    IsUniqueLeakyStationary d α₁ α₂ h₁ h₂ (iidGaussianMatrixMeasure d σ) := by
  have hEDA := iidGaussianMatrixMeasure_entryDensityAssumptions d hσ
  have _ : IsProbabilityMeasure
      ((iidGaussianMatrixMeasure d σ).comap (Units.val : GLMat[d] → Mat[d])) :=
    hEDA.isProbabilityMeasure_matrixToGLMeasure
  exact hasUniqueActionStationaryProb_of_inv α₁ α₂ h₁ h₂ hEDA.ae_isUnit_det
    (map_mul_right_iidGaussianMatrixMeasure d σ)
    (map_sphereDirection_iidGaussianMatrixMeasure d hσ)

/-- **Unique stationary spherical probability measure (orthogonal Haar case)**: for `d ≥ 1`,
`η > 0`, and `α₁, α₂ ≠ 0`, `leakyUniformRayMeasure d α₁ α₂ h₁ h₂` is the unique stationary
probability measure for `scaledOrthogonalHaar d η` on `RaySpace d`. -/
theorem hasUniqueActionStationaryProb_scaledOrthogonalHaar {d : ℕ} [NeZero d] {η : ℝ}
    (hη : 0 < η) {α₁ α₂ : ℝ} (h₁ : α₁ ≠ 0) (h₂ : α₂ ≠ 0) :
    IsUniqueLeakyStationary d α₁ α₂ h₁ h₂ (scaledOrthogonalHaar d η) := by
  have hODA := scaledOrthogonalHaar_orthogonalDensityAssumptions d hη
  have _ : IsProbabilityMeasure
      ((scaledOrthogonalHaar d η).comap (Units.val : GLMat[d] → Mat[d])) :=
    hODA.isProbabilityMeasure_matrixToGLMeasure
  exact hasUniqueActionStationaryProb_of_inv α₁ α₂ h₁ h₂ hODA.ae_isUnit_det
    (map_mul_right_scaledOrthogonalHaar d η)
    (map_sphereDirection_scaledOrthogonalHaar d hη)

/-- **Non-stationarity of `uniformRayMeasure` for asymmetric Leaky ReLU**: for `d = 2` and
`α = 1 / 2` (`genLeakyReLU 1 (1 / 2)`), `uniformRayMeasure 2` is not stationary for
`iidGaussianMatrixMeasure 2 1` or for `scaledOrthogonalHaar 2 1` (the stationary measure is
`leakyUniformRayMeasure`). -/
theorem not_isActionStationary_uniformRayMeasure_leakyReLU :
    let _ : SMul GLMat[2] (RaySpace 2) :=
      genLeakyReLUSMul (1 : ℝ) (1 / 2) one_ne_zero (by norm_num)
    ¬ IsActionStationary (matrixToGLMeasure (iidGaussianMatrixMeasure 2 1))
        (uniformRayMeasure 2) ∧
      ¬ IsActionStationary (matrixToGLMeasure (scaledOrthogonalHaar 2 1))
        (uniformRayMeasure 2) := by
  let _ : SMul GLMat[2] (RaySpace 2) :=
    genLeakyReLUSMul (1 : ℝ) (1 / 2) one_ne_zero (by norm_num)
  have hneq : leakyUniformRayMeasure 2 1 (1 / 2) one_ne_zero (by norm_num) ≠
      uniformRayMeasure 2 := by
    let cone : Set Euc[2] := {v | v.ofLp 0 < 0 ∧ 0 < v.ofLp 1 ∧ v.ofLp 1 < -v.ofLp 0}
    have hcone_scale : ∀ {c : ℝ}, 0 < c → ∀ v : Euc[2], c • v ∈ cone ↔ v ∈ cone := by
      intro c hc v; simp only [cone, mem_ofPred_eq, PiLp.smul_apply, smul_eq_mul]
      exact ⟨fun ⟨a, b, d⟩ ↦ ⟨by nlinarith, by nlinarith, by nlinarith⟩,
        fun ⟨a, b, d⟩ ↦ ⟨by nlinarith, by nlinarith, by nlinarith⟩⟩
    have hc0 : Continuous (fun v : Euc[2] ↦ v.ofLp 0) :=
      (continuous_apply 0).comp (PiLp.continuous_ofLp 2 _)
    have hc1 : Continuous (fun v : Euc[2] ↦ v.ofLp 1) :=
      (continuous_apply 1).comp (PiLp.continuous_ofLp 2 _)
    have hcone_open : IsOpen cone :=
      (isOpen_lt hc0 continuous_const).inter
        ((isOpen_lt continuous_const hc1).inter (isOpen_lt hc1 hc0.neg))
    let R₁ : Set (RaySpace 2) := {r | ((sphereHomeomorphRaySpace 2).symm r : Euc[2]) ∈ cone}
    have hR₁_open : IsOpen R₁ :=
      hcone_open.preimage (continuous_subtype_val.comp (sphereHomeomorphRaySpace 2).symm.continuous)
    let Φ : RaySpace 2 → RaySpace 2 :=
      fun r ↦ genLeakyReLUPosHom (d := 2) 1 (1 / 2) one_ne_zero (by norm_num) 1 • r
    let B : Set USphere[2] := {u | u.1 ∈ cone}
    let A : Set USphere[2] := {u | applyActivation (genLeakyReLU 1 (1 / 2)) u.1 ∈ cone}
    have hB_open : IsOpen B := hcone_open.preimage continuous_subtype_val
    have hA_open : IsOpen A :=
      hcone_open.preimage ((continuous_applyActivation (continuous_genLeakyReLU 1 (1 / 2))).comp
        continuous_subtype_val)
    have hA_sub_B : A ⊆ B := by
      intro u hu
      simp only [A, B, mem_ofPred_eq, cone, applyActivation_ofLp, genLeakyReLU_apply] at hu ⊢
      rcases hu with ⟨h0, h1, hlt⟩
      have hu0 : u.1.ofLp 0 < 0 := by
        by_contra hge; push Not at hge
        have hle0 : (1 / 2 : ℝ) * u.1.ofLp 0 ≤ 1 * u.1.ofLp 0 := by linarith
        rw [max_eq_left hle0] at h0; linarith
      have hu1 : 0 < u.1.ofLp 1 := by
        by_contra hle; push Not at hle
        have hle1 : (1 : ℝ) * u.1.ofLp 1 ≤ (1 / 2 : ℝ) * u.1.ofLp 1 := by linarith
        rw [max_eq_right hle1] at h1; linarith
      have hmax0 : max (1 * u.1.ofLp 0) ((1 / 2 : ℝ) * u.1.ofLp 0) = (1 / 2) * u.1.ofLp 0 := by
        rw [one_mul]; exact max_eq_right (by linarith)
      have hmax1 : max (1 * u.1.ofLp 1) ((1 / 2 : ℝ) * u.1.ofLp 1) = u.1.ofLp 1 := by
        rw [one_mul]; exact max_eq_left (by linarith)
      rw [hmax0, hmax1] at hlt; exact ⟨hu0, hu1, by linarith⟩
    let u₀vec : Euc[2] := WithLp.toLp 2 ![-4 / 5, 3 / 5]
    have hu₀_norm : ‖u₀vec‖ = 1 := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; norm_num [u₀vec]
    let u₀ : USphere[2] := ⟨u₀vec, mem_sphere_zero_iff_norm.mpr hu₀_norm⟩
    let U : Set USphere[2] :=
      {u | u.1.ofLp 0 < 0 ∧ -(1 / 2 : ℝ) * u.1.ofLp 0 < u.1.ofLp 1 ∧ u.1.ofLp 1 < -u.1.ofLp 0}
    have hU_open : IsOpen U :=
      (isOpen_lt (hc0.comp continuous_subtype_val) continuous_const).inter
        ((isOpen_lt (continuous_const.mul (hc0.comp continuous_subtype_val))
          (hc1.comp continuous_subtype_val)).inter
          (isOpen_lt (hc1.comp continuous_subtype_val) (hc0.comp continuous_subtype_val).neg))
    have hu₀_mem_U : u₀ ∈ U := by simp [U, u₀, u₀vec]; norm_num
    have hU_sub : U ⊆ B \ A := by
      intro u ⟨hu0, hu1_lo, hu1_hi⟩
      refine ⟨⟨hu0, by linarith, hu1_hi⟩, fun hA ↦ ?_⟩
      simp only [A, mem_ofPred_eq, cone, applyActivation_ofLp, genLeakyReLU_apply] at hA
      have hu1_pos : 0 < u.1.ofLp 1 := by linarith
      have hmax0 : max (1 * u.1.ofLp 0) ((1 / 2 : ℝ) * u.1.ofLp 0) = (1 / 2) * u.1.ofLp 0 := by
        rw [one_mul]; exact max_eq_right (by linarith)
      have hmax1 : max (1 * u.1.ofLp 1) ((1 / 2 : ℝ) * u.1.ofLp 1) = u.1.ofLp 1 := by
        rw [one_mul]; exact max_eq_left (by linarith)
      rw [hmax0, hmax1] at hA; linarith [hA.2.2]
    have hU_pos : 0 < uniformSphereMeasure Euc[2] U := by
      have hsupp : u₀ ∈ (uniformSphereMeasure Euc[2]).support := by
        rw [support_uniformSphereMeasure]; exact mem_univ u₀
      exact (Measure.mem_support_iff_forall u₀).mp hsupp U (hU_open.mem_nhds hu₀_mem_U)
    have hpre_B : (sphereHomeomorphRaySpace 2) ⁻¹' R₁ = B := by ext u; simp [R₁, B]
    have hpre_A : (sphereHomeomorphRaySpace 2) ⁻¹' (Φ ⁻¹' R₁) = A := by
      ext u
      have hu_ne : u.1 ≠ 0 :=
        norm_ne_zero_iff.mp (by rw [norm_eq_of_mem_sphere u]; exact one_ne_zero)
      change ((sphereHomeomorphRaySpace 2).symm
        (genLeakyReLUPosHom (d := 2) 1 (1 / 2) one_ne_zero (by norm_num) 1 •
          rayMk u.1 hu_ne)).1 ∈ cone ↔ u ∈ A
      rw [posHomMap_smul_rayMk, sphereHomeomorphRaySpace_symm_rayMk]
      have hnorm_pos : 0 < ‖(genLeakyReLUPosHom (d := 2) 1 (1 / 2) one_ne_zero
          (by norm_num) 1) u.1‖ := norm_pos_iff.mpr
        ((genLeakyReLUPosHom 1 (1 / 2) one_ne_zero (by norm_num) 1).map_ne_zero hu_ne)
      rw [hcone_scale (inv_pos.mpr hnorm_pos)]; simp [A]
    have h_unif_R₁ : uniformRayMeasure 2 R₁ = uniformSphereMeasure Euc[2] B := by
      rw [uniformRayMeasure_def,
        Measure.map_apply (sphereHomeomorphRaySpace 2).continuous.measurable
          hR₁_open.measurableSet, hpre_B]
    have hmΦ : Measurable Φ :=
      (continuous_const_smul (genLeakyReLUPosHom (d := 2) 1 (1 / 2) one_ne_zero
        (by norm_num) 1)).measurable
    have h_leaky_R₁ : leakyUniformRayMeasure 2 1 (1 / 2) one_ne_zero (by norm_num) R₁ =
        uniformSphereMeasure Euc[2] A := by
      rw [leakyUniformRayMeasure_def, Measure.map_apply hmΦ hR₁_open.measurableSet,
        uniformRayMeasure_def, Measure.map_apply (sphereHomeomorphRaySpace 2).continuous.measurable
          (hmΦ hR₁_open.measurableSet), hpre_A]
    have h_lt : uniformSphereMeasure Euc[2] A < uniformSphereMeasure Euc[2] B := by
      have _ := nontrivial_euc 2
      have hsum : uniformSphereMeasure Euc[2] B =
          uniformSphereMeasure Euc[2] A + uniformSphereMeasure Euc[2] (B \ A) := by
        conv_lhs => rw [← Set.union_sdiff_cancel hA_sub_B]
        exact measure_union disjoint_sdiff_self_right
          (hB_open.measurableSet.diff hA_open.measurableSet)
      rw [hsum]
      exact ENNReal.lt_add_right (measure_ne_top _ A)
        (hU_pos.trans_le (measure_mono hU_sub)).ne'
    intro heq
    have hR := congrArg (· R₁) heq
    rw [h_leaky_R₁, h_unif_R₁] at hR
    exact h_lt.ne hR
  exact ⟨fun h ↦ hneq (((isUniqueLeakyStationary_iff ..).mp
      (hasUniqueActionStationaryProb_iidGaussianMatrixMeasure (d := 2) zero_lt_one
        one_ne_zero (by norm_num : (1 / 2 : ℝ) ≠ 0))).2.2.2
          (uniformRayMeasure 2) inferInstance h).symm,
    fun h ↦ hneq (((isUniqueLeakyStationary_iff ..).mp
      (hasUniqueActionStationaryProb_scaledOrthogonalHaar (d := 2) zero_lt_one
        one_ne_zero (by norm_num : (1 / 2 : ℝ) ≠ 0))).2.2.2
          (uniformRayMeasure 2) inferInstance h).symm⟩

private lemma continuous_matAct_pair_lf (d : ℕ) :
    Continuous (fun p : Mat[d] × Euc[d] ↦ matAct p.1 p.2) := by
  have h : Continuous (fun p : Mat[d] × Euc[d] ↦ WithLp.toLp 2 fun i : Fin d ↦
      ∑ j : Fin d, p.1 i j * p.2.ofLp j) :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ by fun_prop)
  have heq : (fun p : Mat[d] × Euc[d] ↦ matAct p.1 p.2) =
      fun p : Mat[d] × Euc[d] ↦
        WithLp.toLp 2 fun i : Fin d ↦ ∑ j : Fin d, p.1 i j * p.2.ofLp j := by
    ext p i; rfl
  rwa [heq]

private def logPhiSphere {d : ℕ} (α₁ α₂ : ℝ) (u : USphere[d]) (W : Mat[d]) : ℝ :=
  Real.log ‖applyActivation (genLeakyReLU α₁ α₂) (matAct W u.1)‖

private lemma measurable_logPhiSphere {d : ℕ} (α₁ α₂ : ℝ) (u : USphere[d]) :
    Measurable (logPhiSphere α₁ α₂ u) := by
  have hcont : Continuous fun W : Mat[d] ↦
      ‖applyActivation (genLeakyReLU α₁ α₂) (matAct W u.1)‖ :=
    continuous_norm.comp ((continuous_applyActivation (continuous_genLeakyReLU α₁ α₂)).comp
      ((continuous_matAct_pair_lf d).comp (continuous_id.prodMk continuous_const)))
  exact Real.measurable_log.comp hcont.measurable

private lemma cocycleLyapunovExponent_eq_integral_sphere_of_inv {d : ℕ}
    (α₁ α₂ : ℝ) (h₁ : α₁ ≠ 0) (h₂ : α₂ ≠ 0) {μ : Measure Mat[d]} [IsProbabilityMeasure μ]
    (hae : μ {W : Mat[d] | IsUnit W.det}ᶜ = 0)
    (hinv : ∀ Q : Orth[d], μ.map (fun W : Mat[d] ↦ W * (Q : Mat[d])) = μ)
    (ν : Measure (RaySpace d)) [IsProbabilityMeasure ν] (x : USphere[d]) :
    cocycleLyapunovExponent (leakyActionMeasure α₁ α₂ h₁ h₂ μ) ν homCocycle =
      ∫ W : Mat[d], Real.log ‖applyActivation (genLeakyReLU α₁ α₂) (matAct W x.1)‖ ∂μ := by
  have _ : IsProbabilityMeasure (matrixToGLMeasure μ) := isProbabilityMeasure_matrixToGLMeasure hae
  have heq_x (y : USphere[d]) :
      ∫ W : Mat[d], logPhiSphere α₁ α₂ y W ∂μ = ∫ W : Mat[d], logPhiSphere α₁ α₂ x W ∂μ := by
    obtain ⟨Q, hQ⟩ := exists_orth_matAct_eq x y
    have hm_mul : Measurable (fun W : Mat[d] ↦ W * (Q : Mat[d])) :=
      (continuous_id.matrix_mul continuous_const).measurable
    have hcomp : logPhiSphere α₁ α₂ y =
        fun W : Mat[d] ↦ logPhiSphere α₁ α₂ x (W * (Q : Mat[d])) := by
      funext W; dsimp only [logPhiSphere]; rw [← hQ, ← matAct_mul]
    have hae_x : AEStronglyMeasurable (logPhiSphere α₁ α₂ x)
        (μ.map (fun W : Mat[d] ↦ W * (Q : Mat[d]))) := by
      rw [hinv Q]; exact (measurable_logPhiSphere α₁ α₂ x).aestronglyMeasurable
    have hint_map := integral_map (μ := μ) (φ := fun W : Mat[d] ↦ W * (Q : Mat[d]))
      hm_mul.aemeasurable hae_x
    rw [hcomp, ← hint_map, hinv Q]
  have havg (r : RaySpace d) :
      cocycleAverage (leakyActionMeasure α₁ α₂ h₁ h₂ μ) homCocycle r =
        ∫ W : Mat[d], logPhiSphere α₁ α₂ x W ∂μ := by
    let u : USphere[d] := (sphereHomeomorphRaySpace d).symm r
    have hr : sphereHomeomorphRaySpace d u = r := (sphereHomeomorphRaySpace d).apply_symm_apply r
    have hmeas_r : Measurable (fun g : PosHomMap d ↦ homCocycle g r) :=
      (continuous_homCocycle.comp (continuous_id.prodMk continuous_const)).measurable
    have hpt (W : GLMat[d]) : homCocycle (genLeakyReLUPosHom α₁ α₂ h₁ h₂ W) r =
        logPhiSphere α₁ α₂ u (Units.val W) := by
      dsimp only [logPhiSphere]
      rw [← hr, homCocycle_sphereHomeomorphRaySpace, genLeakyReLUPosHom_apply]
    have hae_u : AEStronglyMeasurable (logPhiSphere α₁ α₂ u)
        ((matrixToGLMeasure μ).map (Units.val : GLMat[d] → Mat[d])) := by
      rw [matrixToGLMeasure_map_val hae]
      exact (measurable_logPhiSphere α₁ α₂ u).aestronglyMeasurable
    have hint_val := integral_map (μ := matrixToGLMeasure μ)
      (φ := (Units.val : GLMat[d] → Mat[d])) Units.continuous_val.measurable.aemeasurable hae_u
    rw [cocycleAverage_def, leakyActionMeasure_def,
      integral_map (continuous_genLeakyReLUPosHom α₁ α₂ h₁ h₂).measurable.aemeasurable
        hmeas_r.aestronglyMeasurable]
    simp_rw [hpt]
    rw [← hint_val, matrixToGLMeasure_map_val hae]
    exact heq_x u
  rw [cocycleLyapunovExponent_def]
  have havg_fn : cocycleAverage (leakyActionMeasure α₁ α₂ h₁ h₂ μ) homCocycle =
      fun _ ↦ ∫ W : Mat[d], logPhiSphere α₁ α₂ x W ∂μ := funext havg
  rw [havg_fn, integral_const, probReal_univ, one_smul]
  rfl

/-- For any `x : USphere[d]`, the Lyapunov exponent of `iidGaussianMatrixMeasure d σ` equals
`E[log ‖φ(W x)‖]`, used in deriving the explicit Gaussian Lyapunov formula (`main.tex:336-341`). -/
theorem cocycleLyapunovExponent_iidGaussianMatrixMeasure_eq_integral {d : ℕ} [NeZero d] {σ : ℝ}
    (hσ : 0 < σ) {α₁ α₂ : ℝ} (h₁ : α₁ ≠ 0) (h₂ : α₂ ≠ 0) (x : USphere[d]) :
    cocycleLyapunovExponent (leakyActionMeasure α₁ α₂ h₁ h₂ (iidGaussianMatrixMeasure d σ))
        (leakyUniformRayMeasure d α₁ α₂ h₁ h₂) homCocycle =
      ∫ W : Mat[d], Real.log ‖applyActivation (genLeakyReLU α₁ α₂) (matAct W x.1)‖
        ∂(iidGaussianMatrixMeasure d σ) :=
  cocycleLyapunovExponent_eq_integral_sphere_of_inv α₁ α₂ h₁ h₂
    (iidGaussianMatrixMeasure_entryDensityAssumptions d hσ).ae_isUnit_det
    (map_mul_right_iidGaussianMatrixMeasure d σ) _ x

/-- For any `x : USphere[d]`, the Lyapunov exponent of `scaledOrthogonalHaar d η` equals
`E[log ‖φ(W x)‖]`, used in deriving the explicit orthogonal Lyapunov formula
(`main.tex:346-351`). -/
theorem cocycleLyapunovExponent_scaledOrthogonalHaar_eq_integral {d : ℕ} [NeZero d] {η : ℝ}
    (hη : 0 < η) {α₁ α₂ : ℝ} (h₁ : α₁ ≠ 0) (h₂ : α₂ ≠ 0) (x : USphere[d]) :
    cocycleLyapunovExponent (leakyActionMeasure α₁ α₂ h₁ h₂ (scaledOrthogonalHaar d η))
        (leakyUniformRayMeasure d α₁ α₂ h₁ h₂) homCocycle =
      ∫ W : Mat[d], Real.log ‖applyActivation (genLeakyReLU α₁ α₂) (matAct W x.1)‖
        ∂(scaledOrthogonalHaar d η) :=
  cocycleLyapunovExponent_eq_integral_sphere_of_inv α₁ α₂ h₁ h₂
    (scaledOrthogonalHaar_orthogonalDensityAssumptions d hη).ae_isUnit_det
    (map_mul_right_scaledOrthogonalHaar d η) _ x

/-! ### 3. Gaussian and Orthogonal Lyapunov Formulas (`main.tex:336-351`) -/

private lemma networkActivation_eq_prefixProd {d : ℕ} (α₁ α₂ : ℝ) (h₁ : α₁ ≠ 0) (h₂ : α₂ ≠ 0)
    (x₀ : Euc[d]) (ω : ℕ → GLMat[d]) (l : ℕ) :
    networkActivation (genLeakyReLU α₁ α₂) x₀ (fun k ↦ (ω k : Mat[d])) l =
      prefixProd (fun k ↦ genLeakyReLUPosHom α₁ α₂ h₁ h₂ (ω k)) l x₀ := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [networkActivation_succ, prefixProd_succ, PosHomMap.mul_apply, ih, genLeakyReLUPosHom_apply]

private lemma measurable_networkActivation_gen {d : ℕ} (α₁ α₂ : ℝ) (x₀ : Euc[d]) (l : ℕ) :
    Measurable (fun ω : ℕ → Mat[d] ↦ networkActivation (genLeakyReLU α₁ α₂) x₀ ω l) := by
  induction l with
  | zero => exact measurable_const
  | succ l ih =>
    have hcoord (j : Fin d) : Measurable (fun ω : ℕ → Mat[d] ↦
        (networkActivation (genLeakyReLU α₁ α₂) x₀ ω l).ofLp j) :=
      ((continuous_apply j).comp (PiLp.continuous_ofLp 2 _)).measurable.comp ih
    have hmat : Measurable (fun ω : ℕ → Mat[d] ↦
        matAct (ω l) (networkActivation (genLeakyReLU α₁ α₂) x₀ ω l)) := by
      have heq : (fun ω : ℕ → Mat[d] ↦
          matAct (ω l) (networkActivation (genLeakyReLU α₁ α₂) x₀ ω l)) =
          fun ω ↦ WithLp.toLp 2 fun i : Fin d ↦
            ∑ j : Fin d, ω l i j * (networkActivation (genLeakyReLU α₁ α₂) x₀ ω l).ofLp j := by
        ext ω i; rfl
      rw [heq]
      exact (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_iff.mpr fun i ↦
        Finset.measurable_sum _ fun j _ ↦
          ((Matrix.measurable_apply (i := i) (j := j)).comp (measurable_pi_apply l)).mul
            (hcoord j))
    exact (continuous_applyActivation (continuous_genLeakyReLU α₁ α₂)).measurable.comp hmat

private lemma cocycle_lln_networkActivation_of_inv {d : ℕ} [NeZero d] {α₁ α₂ : ℝ} (h₁ : α₁ ≠ 0)
    (h₂ : α₂ ≠ 0) {μ : Measure Mat[d]} [IsProbabilityMeasure μ]
    (hae : μ {W : Mat[d] | IsUnit W.det}ᶜ = 0)
    (hint : Integrable (fun W : GLMat[d] ↦ Real.log (matrixNormMax W)) (matrixToGLMeasure μ))
    (hunique : HasUniqueActionStationaryProb (leakyActionMeasure α₁ α₂ h₁ h₂ μ) (RaySpace d))
    {ν : Measure (RaySpace d)} [IsProbabilityMeasure ν]
    (hstat : IsActionStationary (leakyActionMeasure α₁ α₂ h₁ h₂ μ) ν) :
    let lam := cocycleLyapunovExponent (leakyActionMeasure α₁ α₂ h₁ h₂ μ) ν homCocycle
    (∀ x₀ : Euc[d], x₀ ≠ 0 → ∀ᵐ ω ∂(matrixPathMeasure μ),
      Tendsto (fun l : ℕ ↦ (l : ℝ)⁻¹ * Real.log ‖networkActivation (genLeakyReLU α₁ α₂) x₀ ω l‖)
        atTop (𝓝 lam)) ∧
      Tendsto (fun l : ℕ ↦ ⨆ x₀ : {x : Euc[d] // x ≠ 0}, ∫ ω,
        |(l : ℝ)⁻¹ * Real.log (‖networkActivation (genLeakyReLU α₁ α₂) x₀.1 ω l‖ / ‖x₀.1‖) - lam|
          ∂(matrixPathMeasure μ)) atTop (𝓝 0) := by
  intro lam
  have _ : IsProbabilityMeasure (matrixToGLMeasure μ) := isProbabilityMeasure_matrixToGLMeasure hae
  let η : Measure (PosHomMap d) := leakyActionMeasure α₁ α₂ h₁ h₂ μ
  have _ : IsProbabilityMeasure η := inferInstance
  have hcocycle : IsAdditiveCocycle (homCocycle (d := d)) := ⟨continuous_homCocycle, homCocycle_mul⟩
  have hsup_int : Integrable (cocycleSupNorm homCocycle) η := by
    have h1 := integrable_cocycleSupNorm_pow_genLeakyReLU (k := 1) h₁ h₂
      (hint.congr (.of_forall fun W ↦ (pow_one _).symm))
    simpa only [pow_one, ← leakyActionMeasure_def] using h1
  have hlln := cocycle_lln_ae_and_iSup_L1 (G := PosHomMap d) (X := RaySpace d) (μ := η) (ν := ν)
    hunique hstat hcocycle hsup_int
  let PGL : Measure (ℕ → GLMat[d]) := Measure.infinitePi (fun _ : ℕ ↦ matrixToGLMeasure μ)
  let coeSeq : (ℕ → GLMat[d]) → (ℕ → Mat[d]) := fun ω k ↦ (ω k : Mat[d])
  let actSeq : (ℕ → GLMat[d]) → (ℕ → PosHomMap d) := fun ω k ↦ genLeakyReLUPosHom α₁ α₂ h₁ h₂ (ω k)
  have hcoe_meas : Measurable coeSeq :=
    measurable_pi_iff.mpr fun k ↦ Units.continuous_val.measurable.comp (measurable_pi_apply k)
  have hact_meas : Measurable actSeq := measurable_pi_iff.mpr fun k ↦
    (continuous_genLeakyReLUPosHom α₁ α₂ h₁ h₂).measurable.comp (measurable_pi_apply k)
  have hmap_coe : PGL.map coeSeq = matrixPathMeasure μ := by
    rw [matrixPathMeasure_def]
    calc (Measure.infinitePi fun _ : ℕ ↦ matrixToGLMeasure μ).map
          (fun ω k ↦ Units.val (ω k))
        = Measure.infinitePi fun _ : ℕ ↦ (matrixToGLMeasure μ).map Units.val :=
          Measure.infinitePi_map_pi (μ := fun _ : ℕ ↦ matrixToGLMeasure μ)
            (Y := fun _ : ℕ ↦ Mat[d]) (fun _ ↦ Units.continuous_val.measurable)
      _ = Measure.infinitePi fun _ : ℕ ↦ μ := by simp_rw [matrixToGLMeasure_map_val hae]
  have hmap_act : PGL.map actSeq = Measure.infinitePi (fun _ : ℕ ↦ η) :=
    Measure.infinitePi_map_pi (μ := fun _ : ℕ ↦ matrixToGLMeasure μ)
      (Y := fun _ : ℕ ↦ PosHomMap d)
      (fun _ ↦ (continuous_genLeakyReLUPosHom α₁ α₂ h₁ h₂).measurable)
  constructor
  · intro x₀ hx₀
    have hae_act := hlln.1 (rayMk x₀ hx₀)
    have hlog_x₀ : Tendsto (fun l : ℕ ↦ (l : ℝ)⁻¹ * Real.log ‖x₀‖) atTop (𝓝 0) := by
      simpa only [Function.comp_def, zero_mul] using
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul_const (Real.log ‖x₀‖)
    have hae_gl : ∀ᵐ ω ∂PGL,
        Tendsto (fun l : ℕ ↦
          (l : ℝ)⁻¹ * Real.log ‖networkActivation (genLeakyReLU α₁ α₂) x₀ (coeSeq ω) l‖)
          atTop (𝓝 lam) := by
      rw [← hmap_act] at hae_act
      filter_upwards [ae_of_ae_map hact_meas.aemeasurable hae_act] with ω hω
      have hrew : (fun l : ℕ ↦
          (l : ℝ)⁻¹ * Real.log ‖networkActivation (genLeakyReLU α₁ α₂) x₀ (coeSeq ω) l‖) =
          fun l : ℕ ↦ (l : ℝ)⁻¹ * homCocycle (prefixProd (actSeq ω) l) (rayMk x₀ hx₀) +
            (l : ℝ)⁻¹ * Real.log ‖x₀‖ := by
        ext l; rw [networkActivation_eq_prefixProd α₁ α₂ h₁ h₂, homCocycle_rayMk]
        have hxpos : 0 < ‖x₀‖ := norm_pos_iff.mpr hx₀
        have hfl_pos : 0 < ‖prefixProd (actSeq ω) l x₀‖ :=
          norm_pos_iff.mpr ((prefixProd (actSeq ω) l).map_ne_zero hx₀)
        rw [Real.log_div hfl_pos.ne' hxpos.ne']; ring
      rw [hrew]; simpa only [add_zero] using hω.add hlog_x₀
    have hmeas_set : MeasurableSet {ω : ℕ → Mat[d] |
        Tendsto (fun l : ℕ ↦ (l : ℝ)⁻¹ * Real.log ‖networkActivation (genLeakyReLU α₁ α₂) x₀ ω l‖)
          atTop (𝓝 lam)} :=
      measurableSet_tendsto _ fun l ↦ measurable_const.mul
        (Real.measurable_log.comp (continuous_norm.measurable.comp
          (measurable_networkActivation_gen α₁ α₂ x₀ l)))
    rw [← hmap_coe, ae_map_iff hcoe_meas.aemeasurable hmeas_set]; exact hae_gl
  · have h_eq_iSup (l : ℕ) :
        (⨆ x₀ : {x : Euc[d] // x ≠ 0}, ∫ ω,
          |(l : ℝ)⁻¹ * Real.log (‖networkActivation (genLeakyReLU α₁ α₂) x₀.1 ω l‖ / ‖x₀.1‖) - lam|
            ∂(matrixPathMeasure μ)) =
          ⨆ r : RaySpace d, ∫ fseq, |(l : ℝ)⁻¹ * homCocycle (prefixProd fseq l) r - lam|
            ∂(Measure.infinitePi (fun _ : ℕ ↦ leakyActionMeasure α₁ α₂ h₁ h₂ μ)) := by
      have h_each (x₀ : {x : Euc[d] // x ≠ 0}) :
          (∫ ω, |(l : ℝ)⁻¹ * Real.log (‖networkActivation (genLeakyReLU α₁ α₂) x₀.1 ω l‖ / ‖x₀.1‖) -
            lam| ∂(matrixPathMeasure μ)) =
            ∫ fseq, |(l : ℝ)⁻¹ * homCocycle (prefixProd fseq l) (rayMk x₀.1 x₀.2) - lam|
              ∂(Measure.infinitePi (fun _ : ℕ ↦ leakyActionMeasure α₁ α₂ h₁ h₂ μ)) := by
        have hmeas_mat : Measurable (fun ω : ℕ → Mat[d] ↦
            |(l : ℝ)⁻¹ * Real.log (‖networkActivation (genLeakyReLU α₁ α₂) x₀.1 ω l‖ / ‖x₀.1‖) -
              lam|) :=
          continuous_abs.measurable.comp (((measurable_const.mul (Real.measurable_log.comp
            ((continuous_norm.measurable.comp
              (measurable_networkActivation_gen α₁ α₂ x₀.1 l)).div_const _))).sub
            measurable_const))
        have hmeas_pos : Measurable (fun fseq : ℕ → PosHomMap d ↦
            |(l : ℝ)⁻¹ * homCocycle (prefixProd fseq l) (rayMk x₀.1 x₀.2) - lam|) :=
          continuous_abs.measurable.comp (((measurable_const.mul
            (hcocycle.measurable_comp_prefixProd (rayMk x₀.1 x₀.2) l)).sub measurable_const))
        rw [← hmap_coe, integral_map hcoe_meas.aemeasurable
            (by rw [hmap_coe]; exact hmeas_mat.aestronglyMeasurable),
          ← hmap_act, integral_map hact_meas.aemeasurable
            (by rw [hmap_act]; exact hmeas_pos.aestronglyMeasurable)]
        refine integral_congr_ae (.of_forall fun ω ↦ ?_)
        dsimp only [coeSeq, actSeq]
        rw [networkActivation_eq_prefixProd α₁ α₂ h₁ h₂, homCocycle_rayMk]
      simp_rw [h_each]
      exact Quotient.mk_surjective.iSup_comp (g := fun r : RaySpace d ↦
        ∫ fseq, |(l : ℝ)⁻¹ * homCocycle (prefixProd fseq l) r - lam|
          ∂(Measure.infinitePi (fun _ : ℕ ↦ leakyActionMeasure α₁ α₂ h₁ h₂ μ)))
    simp_rw [h_eq_iSup]; exact hlln.2

/-- Exact value of the Gaussian Lyapunov exponent `λ = log σ + I(d, α₁, α₂)` (`d ≥ 1`, `σ > 0`,
`α₁, α₂ ≠ 0`). -/
theorem cocycleLyapunovExponent_iidGaussianMatrixMeasure {d : ℕ} [NeZero d] {σ : ℝ} (hσ : 0 < σ)
    {α₁ α₂ : ℝ} (h₁ : α₁ ≠ 0) (h₂ : α₂ ≠ 0) :
    cocycleLyapunovExponent (leakyActionMeasure α₁ α₂ h₁ h₂ (iidGaussianMatrixMeasure d σ))
        (leakyUniformRayMeasure d α₁ α₂ h₁ h₂) homCocycle =
      Real.log σ + lyapunovIntegralGen d α₁ α₂ := by
  rw [cocycleLyapunovExponent_iidGaussianMatrixMeasure_eq_integral hσ h₁ h₂ (unitBasisZero d)]
  exact integral_log_norm_applyActivation_genLeakyReLU_eq hσ h₁ h₂

/-- **Generalized Gaussian Lyapunov formula** (generalizing `\label{LyapunovGaussianFormula}`,
`main.tex:336-341` to `genLeakyReLU α₁ α₂`): for `d ≥ 1`, `σ > 0`, `α₁, α₂ ≠ 0`, under
`matrixPathMeasure (iidGaussianMatrixMeasure d σ)`, for every `x₀ ≠ 0`,
`(1 / l) * log ‖X_l(ω)‖ → log σ + I(d, α₁, α₂)` a.s. and uniformly in `L¹`. -/
theorem GeneralLyapunovGaussianFormula {d : ℕ} [NeZero d] {σ : ℝ} (hσ : 0 < σ)
    {α₁ α₂ : ℝ} (h₁ : α₁ ≠ 0) (h₂ : α₂ ≠ 0) :
    (∀ x₀ : Euc[d], x₀ ≠ 0 → ∀ᵐ ω ∂(matrixPathMeasure (iidGaussianMatrixMeasure d σ)),
      Tendsto (fun l : ℕ ↦ (l : ℝ)⁻¹ * Real.log ‖networkActivation (genLeakyReLU α₁ α₂) x₀ ω l‖)
        atTop (𝓝 (Real.log σ + lyapunovIntegralGen d α₁ α₂))) ∧
      Tendsto (fun l : ℕ ↦ ⨆ x₀ : {x : Euc[d] // x ≠ 0}, ∫ ω,
        |(l : ℝ)⁻¹ * Real.log (‖networkActivation (genLeakyReLU α₁ α₂) x₀.1 ω l‖ / ‖x₀.1‖) -
          (Real.log σ + lyapunovIntegralGen d α₁ α₂)|
          ∂(matrixPathMeasure (iidGaussianMatrixMeasure d σ))) atTop (𝓝 0) := by
  have hEDA := iidGaussianMatrixMeasure_entryDensityAssumptions d hσ
  have _ := hEDA.isProbabilityMeasure_matrixToGLMeasure
  have _ : IsProbabilityMeasure
      ((iidGaussianMatrixMeasure d σ).comap (Units.val : GLMat[d] → Mat[d])) :=
    hEDA.isProbabilityMeasure_matrixToGLMeasure
  have hG := hasUniqueActionStationaryProb_iidGaussianMatrixMeasure (d := d) hσ h₁ h₂
  have hunique : HasUniqueActionStationaryProb
      (leakyActionMeasure α₁ α₂ h₁ h₂ (iidGaussianMatrixMeasure d σ)) (RaySpace d) :=
    (hasUniqueActionStationaryProb_gl_iff_leakyActionMeasure α₁ α₂ h₁ h₂ _).mp
      ((isUniqueLeakyStationary_iff ..).mp hG).2.1
  have hstat : IsActionStationary
      (leakyActionMeasure α₁ α₂ h₁ h₂ (iidGaussianMatrixMeasure d σ))
      (leakyUniformRayMeasure d α₁ α₂ h₁ h₂) := by
    rw [isActionStationary_iff]
    exact actionConv_eq_of_forall_map_eq _
      (map_smul_eq_leakyUniformRayMeasure_of_inv α₁ α₂ h₁ h₂ hEDA.ae_isUnit_det
        (map_mul_right_iidGaussianMatrixMeasure d σ)
        (map_sphereDirection_iidGaussianMatrixMeasure d hσ)) _
  have hint : Integrable (fun W : GLMat[d] ↦ Real.log (matrixNormMax W))
      (matrixToGLMeasure (iidGaussianMatrixMeasure d σ)) := by
    simpa only [pow_one] using integrable_log_matrixNormMax_pow_of_entryDensity hEDA 1
  have hlln := cocycle_lln_networkActivation_of_inv h₁ h₂ hEDA.ae_isUnit_det hint hunique hstat
  rwa [cocycleLyapunovExponent_iidGaussianMatrixMeasure hσ h₁ h₂] at hlln

/-- **Theorem `\label{LyapunovGaussianFormula}` (`main.tex:336-341`)**: specialization of
`GeneralLyapunovGaussianFormula` to `leakyReLU α` (`α ≠ 0`), giving Lyapunov exponent
`log σ + I(d, α)`. -/
theorem LyapunovGaussianFormula {d : ℕ} [NeZero d] {σ α : ℝ} (hσ : 0 < σ) (hα : α ≠ 0) :
    (∀ x₀ : Euc[d], x₀ ≠ 0 → ∀ᵐ ω ∂(matrixPathMeasure (iidGaussianMatrixMeasure d σ)),
      Tendsto (fun l : ℕ ↦ (l : ℝ)⁻¹ * Real.log ‖networkActivation (leakyReLU α) x₀ ω l‖)
        atTop (𝓝 (Real.log σ + lyapunovIntegral d α))) ∧
      Tendsto (fun l : ℕ ↦ ⨆ x₀ : {x : Euc[d] // x ≠ 0}, ∫ ω,
        |(l : ℝ)⁻¹ * Real.log (‖networkActivation (leakyReLU α) x₀.1 ω l‖ / ‖x₀.1‖) -
          (Real.log σ + lyapunovIntegral d α)|
          ∂(matrixPathMeasure (iidGaussianMatrixMeasure d σ))) atTop (𝓝 0) := by
  simpa only [leakyReLU_eq_genLeakyReLU, lyapunovIntegral_def] using
    GeneralLyapunovGaussianFormula (d := d) hσ one_ne_zero hα

/-- **Gaussian Lyapunov initialization**: at `σ = sigmaCrit d α`, the
Gaussian Lyapunov exponent vanishes (`= 0`) and `(1 / l) * log ‖X_l(ω)‖ → 0` a.s. and uniformly in
`L¹`. -/
theorem lyapunovGaussian_sigmaCrit_eq_zero {d : ℕ} [NeZero d] {α : ℝ} (hα : α ≠ 0) :
    cocycleLyapunovExponent
        (leakyActionMeasure 1 α one_ne_zero hα (iidGaussianMatrixMeasure d (sigmaCrit d α)))
        (leakyUniformRayMeasure d 1 α one_ne_zero hα) homCocycle = 0 ∧
      (∀ x₀ : Euc[d], x₀ ≠ 0 →
        ∀ᵐ ω ∂(matrixPathMeasure (iidGaussianMatrixMeasure d (sigmaCrit d α))),
          Tendsto (fun l : ℕ ↦ (l : ℝ)⁻¹ * Real.log ‖networkActivation (leakyReLU α) x₀ ω l‖)
            atTop (𝓝 0)) ∧
      Tendsto (fun l : ℕ ↦ ⨆ x₀ : {x : Euc[d] // x ≠ 0}, ∫ ω,
        |(l : ℝ)⁻¹ * Real.log (‖networkActivation (leakyReLU α) x₀.1 ω l‖ / ‖x₀.1‖)|
          ∂(matrixPathMeasure (iidGaussianMatrixMeasure d (sigmaCrit d α)))) atTop (𝓝 0) := by
  have hσ := sigmaCrit_pos d α
  have h0 := log_sigmaCrit_add_lyapunovIntegral d α
  have hexp := cocycleLyapunovExponent_iidGaussianMatrixMeasure (d := d) hσ one_ne_zero hα
  rw [← lyapunovIntegral_def, h0] at hexp
  have hform := LyapunovGaussianFormula (d := d) hσ hα
  rw [h0] at hform
  simp only [sub_zero] at hform
  exact ⟨hexp, hform⟩

/-- Closed-form orthogonal expectation `E[log ‖φ(W e₁)‖] = log η + I(d, α₁, α₂) - I(d, 1, 1)`
for `W ~ scaledOrthogonalHaar d η` (`d ≥ 1`, `η > 0`, `α₁, α₂ ≠ 0`). -/
theorem integral_log_norm_applyActivation_genLeakyReLU_scaledOrthogonalHaar_eq {d : ℕ} [NeZero d]
    {η α₁ α₂ : ℝ} (hη : 0 < η) (h₁ : α₁ ≠ 0) (h₂ : α₂ ≠ 0) :
    ∫ W : Mat[d], Real.log ‖applyActivation (genLeakyReLU α₁ α₂)
        (matAct W (EuclideanSpace.single (0 : Fin d) (1 : ℝ)))‖ ∂(scaledOrthogonalHaar d η) =
      Real.log η + lyapunovIntegralGen d α₁ α₂ - lyapunovIntegralGen d 1 1 := by
  have _ := nontrivial_euc d
  let e₀ := unitBasisZero d
  let ψ : USphere[d] → ℝ := fun u ↦ Real.log ‖applyActivation (genLeakyReLU α₁ α₂) u.1‖
  have hψ_cont : Continuous ψ :=
    Continuous.log (continuous_norm.comp
      ((continuous_applyActivation (continuous_genLeakyReLU α₁ α₂)).comp continuous_subtype_val))
      fun u ↦ norm_ne_zero_iff.mpr ((applyActivation_ne_zero_iff h₁ h₂ u.1).mpr
        (norm_ne_zero_iff.mp (by rw [norm_eq_of_mem_sphere u]; exact one_ne_zero)))
  have hψ_int_unif : Integrable ψ (uniformSphereMeasure Euc[d]) :=
    hψ_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace ψ)
  have hmeas_act : Measurable (fun W : Mat[d] ↦ matAct W e₀.1) :=
    ((Matrix.continuous_toEuclideanCLM (ι := Fin d) (𝕜 := ℝ)).clm_apply continuous_const).measurable
  have hmeas_dir : Measurable (TauCeti.sphereDirection e₀) := TauCeti.measurable_sphereDirection e₀
  have hlaw_orth := (orthogonalHaar_col_zero_eq_uniformSphereMeasure d).1
  have hlaw_gauss := (orthogonalHaar_col_zero_eq_uniformSphereMeasure d).2
  have h_orth_eq :
      (∫ W : Mat[d], Real.log ‖applyActivation (genLeakyReLU α₁ α₂) (matAct W e₀.1)‖
          ∂(scaledOrthogonalHaar d η)) =
        Real.log η + ∫ u : USphere[d], ψ u ∂(uniformSphereMeasure Euc[d]) := by
    have hsmul_meas : Measurable (fun Q : Orth[d] ↦ η • (Q : Mat[d])) :=
      (continuous_subtype_val.const_smul η).measurable
    have hf_meas : Measurable
        (fun W : Mat[d] ↦ Real.log ‖applyActivation (genLeakyReLU α₁ α₂) (matAct W e₀.1)‖) :=
      Real.measurable_log.comp (continuous_norm.comp
        ((continuous_applyActivation (continuous_genLeakyReLU α₁ α₂)).comp
          ((Matrix.continuous_toEuclideanCLM (ι := Fin d) (𝕜 := ℝ)).clm_apply
            continuous_const))).measurable
    rw [scaledOrthogonalHaar_def, integral_map hsmul_meas.aemeasurable hf_meas.aestronglyMeasurable]
    have hpt (Q : Orth[d]) :
        Real.log ‖applyActivation (genLeakyReLU α₁ α₂) (matAct (η • (Q : Mat[d])) e₀.1)‖ =
          Real.log η + ψ (TauCeti.sphereDirection e₀ (matAct (Q : Mat[d]) e₀.1)) := by
      have hmat : matAct (η • (Q : Mat[d])) e₀.1 = η • matAct (Q : Mat[d]) e₀.1 := by
        ext i; simp [matAct_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec,
          dotProduct, Finset.mul_sum]
      have hnorm1 : ‖matAct (Q : Mat[d]) e₀.1‖ = 1 := by
        have hact : matAct (Q : Mat[d]) e₀.1 = orthToLinearIsometryEquiv Q e₀.1 := by
          ext i; simp [orthToLinearIsometryEquiv_apply]
        rw [hact, LinearIsometryEquiv.norm_map, norm_eq_of_mem_sphere e₀]
      have hne0 : matAct (Q : Mat[d]) e₀.1 ≠ 0 :=
        norm_ne_zero_iff.mp (by rw [hnorm1]; exact one_ne_zero)
      have hact_ne : applyActivation (genLeakyReLU α₁ α₂) (matAct (Q : Mat[d]) e₀.1) ≠ 0 :=
        (applyActivation_ne_zero_iff h₁ h₂ _).mpr hne0
      have hdir_coe : (TauCeti.sphereDirection e₀ (matAct (Q : Mat[d]) e₀.1) : Euc[d]) =
          matAct (Q : Mat[d]) e₀.1 := by
        rw [TauCeti.coe_sphereDirection_of_ne_zero _ hne0,
          NormedSpace.normalize_eq_self_of_norm_eq_one hnorm1]
      rw [hmat, applyActivation_genLeakyReLU_smul_of_pos α₁ α₂ hη, norm_smul,
        Real.norm_of_nonneg hη.le, Real.log_mul hη.ne' (norm_pos_iff.mpr hact_ne).ne']
      congr 1
      change Real.log ‖applyActivation (genLeakyReLU α₁ α₂) (matAct (Q : Mat[d]) e₀.1)‖ =
        Real.log ‖applyActivation (genLeakyReLU α₁ α₂)
          (TauCeti.sphereDirection e₀ (matAct (Q : Mat[d]) e₀.1) : Euc[d])‖
      rw [hdir_coe]
    simp_rw [hpt]
    have hm_orth : Measurable (fun Q : Orth[d] ↦
        TauCeti.sphereDirection e₀ (matAct (Q : Mat[d]) e₀.1)) :=
      hmeas_dir.comp (hmeas_act.comp continuous_subtype_val.measurable)
    have hcomp_int : Integrable
        (fun Q : Orth[d] ↦ ψ (TauCeti.sphereDirection e₀ (matAct (Q : Mat[d]) e₀.1)))
        (orthogonalHaarProbMeasure d) := by
      have hψ_orth : Integrable ψ ((orthogonalHaarProbMeasure d).map
          (fun Q : Orth[d] ↦ TauCeti.sphereDirection e₀ (matAct (Q : Mat[d]) e₀.1))) := by
        rw [show (fun Q : Orth[d] ↦ TauCeti.sphereDirection e₀ (matAct (Q : Mat[d]) e₀.1)) =
          fun Q : Orth[d] ↦ TauCeti.sphereDirection (unitBasisZero d)
            (matAct (Q : Mat[d]) (unitBasisZero d).1) from rfl, hlaw_orth]
        exact hψ_int_unif
      exact (integrable_map_measure
        (by rw [hlaw_orth]; exact hψ_cont.measurable.aestronglyMeasurable)
        hm_orth.aemeasurable).mp hψ_orth
    rw [integral_add (integrable_const (Real.log η)) hcomp_int, integral_const, probReal_univ,
      one_smul]
    congr 1
    have hint_orth := integral_map (μ := orthogonalHaarProbMeasure d)
      (φ := fun Q : Orth[d] ↦ TauCeti.sphereDirection e₀ (matAct (Q : Mat[d]) e₀.1))
      hm_orth.aemeasurable (by rw [hlaw_orth]; exact hψ_cont.measurable.aestronglyMeasurable)
    rw [← hint_orth, hlaw_orth]
  have h_gauss_split :
      (∫ W : Mat[d], Real.log ‖applyActivation (genLeakyReLU α₁ α₂) (matAct W e₀.1)‖
          ∂(iidGaussianMatrixMeasure d 1)) =
        (∫ W : Mat[d], Real.log ‖matAct W e₀.1‖ ∂(iidGaussianMatrixMeasure d 1)) +
          ∫ u : USphere[d], ψ u ∂(uniformSphereMeasure Euc[d]) := by
    have hae_ne : ∀ᵐ W ∂(iidGaussianMatrixMeasure d 1), matAct W e₀.1 ≠ 0 := by
      let toVec : Mat[d] → (Fin d → ℝ) := fun W i ↦ W i 0
      have hmeas_vec : Measurable toVec :=
        measurable_pi_iff.mpr fun i ↦ Matrix.measurable_apply (i := i) (j := 0)
      have hmp : (iidGaussianMatrixMeasure d 1).map toVec = stdGaussianVecMeasure d := by
        let emb : Fin d ↪ Fin d × Fin d := ⟨fun i ↦ (i, 0), fun _ _ h ↦ congrArg Prod.fst h⟩
        have h1 := TauCeti.measurePreserving_pi_comp_embedding
          (fun _ : Fin d × Fin d ↦ gaussianReal 0 (1 : ℝ≥0)) emb
        have htoMat_meas : Measurable (fun f : Fin d × Fin d → ℝ ↦ Matrix.of fun i j ↦ f (i, j)) :=
          Matrix.measurable_iff.mpr fun i j ↦ measurable_pi_apply (i, j)
        have hvar : (⟨(1 : ℝ) ^ 2, sq_nonneg 1⟩ : ℝ≥0) = 1 := by ext; norm_num
        rw [iidGaussianMatrixMeasure_def, gaussianMatrixMeasure_def]
        simp_rw [hvar]; rw [Measure.map_map hmeas_vec htoMat_meas, stdGaussianVecMeasure_def]
        exact h1.map_eq
      have hae_pos := ae_pos_sum_sq_genLeakyReLU (d := d) one_ne_zero one_ne_zero
      rw [← hmp] at hae_pos
      filter_upwards [ae_of_ae_map hmeas_vec.aemeasurable hae_pos] with W hW hzero
      have h0 : toVec W = 0 := by
        ext i; have hi := congrArg (fun v : Euc[d] ↦ v.ofLp i) hzero
        rwa [matAct_unitBasisZero] at hi
      simp [h0] at hW
    have hpt_ae : ∀ᵐ W ∂(iidGaussianMatrixMeasure d 1),
        Real.log ‖applyActivation (genLeakyReLU α₁ α₂) (matAct W e₀.1)‖ =
          Real.log ‖matAct W e₀.1‖ + ψ (TauCeti.sphereDirection e₀ (matAct W e₀.1)) := by
      filter_upwards [hae_ne] with W hW
      have hnorm_pos : 0 < ‖matAct W e₀.1‖ := norm_pos_iff.mpr hW
      have hdecomp : matAct W e₀.1 =
          ‖matAct W e₀.1‖ • (TauCeti.sphereDirection e₀ (matAct W e₀.1) : Euc[d]) :=
        (TauCeti.norm_smul_sphereDirection e₀ (matAct W e₀.1)).symm
      have hact_ne : applyActivation (genLeakyReLU α₁ α₂)
            (TauCeti.sphereDirection e₀ (matAct W e₀.1) : Euc[d]) ≠ 0 :=
        (applyActivation_ne_zero_iff h₁ h₂ _).mpr
          (norm_ne_zero_iff.mp (by rw [norm_eq_of_mem_sphere]; exact one_ne_zero))
      conv_lhs => rw [hdecomp, applyActivation_genLeakyReLU_smul_of_pos α₁ α₂ hnorm_pos, norm_smul,
        Real.norm_of_nonneg hnorm_pos.le,
        Real.log_mul hnorm_pos.ne' (norm_pos_iff.mpr hact_ne).ne']
    have hint1 : Integrable (fun W : Mat[d] ↦ Real.log ‖matAct W e₀.1‖)
        (iidGaussianMatrixMeasure d 1) := by
      have hid : applyActivation (d := d) (genLeakyReLU 1 1) = id := by
        ext v i; simp [genLeakyReLU_apply]
      simpa [hid, e₀, unitBasisZero] using
        integrable_log_norm_applyActivation_genLeakyReLU (d := d)
          zero_lt_one one_ne_zero one_ne_zero
    have hint2 : Integrable (fun W : Mat[d] ↦ ψ (TauCeti.sphereDirection e₀ (matAct W e₀.1)))
        (iidGaussianMatrixMeasure d 1) := by
      have hψ_gauss : Integrable ψ ((iidGaussianMatrixMeasure d 1).map
          (fun W : Mat[d] ↦ TauCeti.sphereDirection e₀ (matAct W e₀.1))) := by
        change Integrable ψ ((iidGaussianMatrixMeasure d 1).map
          (fun W : Mat[d] ↦ TauCeti.sphereDirection (unitBasisZero d)
            (matAct W (unitBasisZero d).1)))
        rw [hlaw_gauss]
        exact hψ_int_unif
      exact (integrable_map_measure
        (by
          have hlaw' : (iidGaussianMatrixMeasure d 1).map
              (TauCeti.sphereDirection e₀ ∘ fun W ↦ matAct W e₀.1) =
              uniformSphereMeasure Euc[d] := hlaw_gauss
          rw [hlaw']; exact hψ_cont.measurable.aestronglyMeasurable)
        (hmeas_dir.comp hmeas_act).aemeasurable).mp hψ_gauss
    rw [integral_congr_ae hpt_ae, integral_add hint1 hint2]
    congr 1
    have hlaw' : (iidGaussianMatrixMeasure d 1).map
        (fun W : Mat[d] ↦ TauCeti.sphereDirection e₀ (matAct W e₀.1)) =
        uniformSphereMeasure Euc[d] := hlaw_gauss
    have hint_g := integral_map (μ := iidGaussianMatrixMeasure d 1)
      (φ := fun W : Mat[d] ↦ TauCeti.sphereDirection e₀ (matAct W e₀.1))
      (hmeas_dir.comp hmeas_act).aemeasurable
      (by rw [hlaw']; exact hψ_cont.measurable.aestronglyMeasurable)
    rw [← hint_g, hlaw']
  have h1 :
      (∫ W : Mat[d], Real.log ‖applyActivation (genLeakyReLU α₁ α₂) (matAct W e₀.1)‖
          ∂(iidGaussianMatrixMeasure d 1)) = lyapunovIntegralGen d α₁ α₂ := by
    simpa [e₀, unitBasisZero] using
      integral_log_norm_applyActivation_genLeakyReLU_eq (d := d) zero_lt_one h₁ h₂
  have h2 :
      (∫ W : Mat[d], Real.log ‖matAct W e₀.1‖ ∂(iidGaussianMatrixMeasure d 1)) =
        lyapunovIntegralGen d 1 1 := by
    have heq : lyapunovIntegralGen d 1 1 = lyapunovIntegral d 1 := rfl
    simpa [e₀, unitBasisZero, heq] using
      integral_log_norm_matAct_eq (d := d) (σ := 1) zero_lt_one
  change ∫ W : Mat[d], Real.log ‖applyActivation (genLeakyReLU α₁ α₂) (matAct W e₀.1)‖
    ∂(scaledOrthogonalHaar d η) = _
  rw [h_orth_eq]; linarith [h_gauss_split, h1, h2]

/-- Exact value of the orthogonal Lyapunov exponent
`λ = log η + I(d, α₁, α₂) - I(d, 1, 1)` (`d ≥ 1`, `η > 0`, `α₁, α₂ ≠ 0`). -/
theorem cocycleLyapunovExponent_scaledOrthogonalHaar {d : ℕ} [NeZero d] {η : ℝ} (hη : 0 < η)
    {α₁ α₂ : ℝ} (h₁ : α₁ ≠ 0) (h₂ : α₂ ≠ 0) :
    cocycleLyapunovExponent (leakyActionMeasure α₁ α₂ h₁ h₂ (scaledOrthogonalHaar d η))
        (leakyUniformRayMeasure d α₁ α₂ h₁ h₂) homCocycle =
      Real.log η + lyapunovIntegralGen d α₁ α₂ - lyapunovIntegralGen d 1 1 := by
  rw [cocycleLyapunovExponent_scaledOrthogonalHaar_eq_integral hη h₁ h₂ (unitBasisZero d)]
  exact integral_log_norm_applyActivation_genLeakyReLU_scaledOrthogonalHaar_eq hη h₁ h₂

/-- **Generalized orthogonal Lyapunov formula** (generalizing `\label{LyapunovOrthogonalFormula}`,
`main.tex:346-351` to `genLeakyReLU α₁ α₂`): for `d ≥ 1`, `η > 0`, `α₁, α₂ ≠ 0`, under
`matrixPathMeasure (scaledOrthogonalHaar d η)`, for every nonzero input `x₀ ≠ 0`,
`(1 / l) * log ‖X_l(ω)‖ → log η + I(d, α₁, α₂) - I(d, 1, 1)` a.s. and uniformly in `L¹`. -/
theorem GeneralLyapunovOrthogonalFormula {d : ℕ} [NeZero d] {η : ℝ} (hη : 0 < η)
    {α₁ α₂ : ℝ} (h₁ : α₁ ≠ 0) (h₂ : α₂ ≠ 0) :
    (∀ x₀ : Euc[d], x₀ ≠ 0 → ∀ᵐ ω ∂(matrixPathMeasure (scaledOrthogonalHaar d η)),
      Tendsto (fun l : ℕ ↦ (l : ℝ)⁻¹ * Real.log ‖networkActivation (genLeakyReLU α₁ α₂) x₀ ω l‖)
        atTop (𝓝 (Real.log η + lyapunovIntegralGen d α₁ α₂ - lyapunovIntegralGen d 1 1))) ∧
      Tendsto (fun l : ℕ ↦ ⨆ x₀ : {x : Euc[d] // x ≠ 0}, ∫ ω,
        |(l : ℝ)⁻¹ * Real.log (‖networkActivation (genLeakyReLU α₁ α₂) x₀.1 ω l‖ / ‖x₀.1‖) -
          (Real.log η + lyapunovIntegralGen d α₁ α₂ - lyapunovIntegralGen d 1 1)|
          ∂(matrixPathMeasure (scaledOrthogonalHaar d η))) atTop (𝓝 0) := by
  have hODA := scaledOrthogonalHaar_orthogonalDensityAssumptions d hη
  have _ := hODA.isProbabilityMeasure_matrixToGLMeasure
  have _ : IsProbabilityMeasure
      ((scaledOrthogonalHaar d η).comap (Units.val : GLMat[d] → Mat[d])) :=
    hODA.isProbabilityMeasure_matrixToGLMeasure
  have hO := hasUniqueActionStationaryProb_scaledOrthogonalHaar (d := d) hη h₁ h₂
  have hunique : HasUniqueActionStationaryProb
      (leakyActionMeasure α₁ α₂ h₁ h₂ (scaledOrthogonalHaar d η)) (RaySpace d) :=
    (hasUniqueActionStationaryProb_gl_iff_leakyActionMeasure α₁ α₂ h₁ h₂ _).mp
      ((isUniqueLeakyStationary_iff ..).mp hO).2.1
  have hstat : IsActionStationary
      (leakyActionMeasure α₁ α₂ h₁ h₂ (scaledOrthogonalHaar d η))
      (leakyUniformRayMeasure d α₁ α₂ h₁ h₂) := by
    rw [isActionStationary_iff]
    exact actionConv_eq_of_forall_map_eq _
      (map_smul_eq_leakyUniformRayMeasure_of_inv α₁ α₂ h₁ h₂ hODA.ae_isUnit_det
        (map_mul_right_scaledOrthogonalHaar d η)
        (map_sphereDirection_scaledOrthogonalHaar d hη)) _
  have hint : Integrable (fun W : GLMat[d] ↦ Real.log (matrixNormMax W))
      (matrixToGLMeasure (scaledOrthogonalHaar d η)) := by
    simpa only [pow_one] using integrable_log_matrixNormMax_pow_of_orthogonalDensity hODA 1
  have hlln := cocycle_lln_networkActivation_of_inv h₁ h₂ hODA.ae_isUnit_det hint hunique hstat
  rwa [cocycleLyapunovExponent_scaledOrthogonalHaar hη h₁ h₂] at hlln

/-- **Theorem `\label{LyapunovOrthogonalFormula}` (`main.tex:346-351`)**: specialization of
`GeneralLyapunovOrthogonalFormula` to `leakyReLU α` (`α ≠ 0`), giving Lyapunov exponent
`log η + I(d, α) - I(d, 1)`. -/
theorem LyapunovOrthogonalFormula {d : ℕ} [NeZero d] {η α : ℝ} (hη : 0 < η) (hα : α ≠ 0) :
    (∀ x₀ : Euc[d], x₀ ≠ 0 → ∀ᵐ ω ∂(matrixPathMeasure (scaledOrthogonalHaar d η)),
      Tendsto (fun l : ℕ ↦ (l : ℝ)⁻¹ * Real.log ‖networkActivation (leakyReLU α) x₀ ω l‖)
        atTop (𝓝 (Real.log η + lyapunovIntegral d α - lyapunovIntegral d 1))) ∧
      Tendsto (fun l : ℕ ↦ ⨆ x₀ : {x : Euc[d] // x ≠ 0}, ∫ ω,
        |(l : ℝ)⁻¹ * Real.log (‖networkActivation (leakyReLU α) x₀.1 ω l‖ / ‖x₀.1‖) -
          (Real.log η + lyapunovIntegral d α - lyapunovIntegral d 1)|
          ∂(matrixPathMeasure (scaledOrthogonalHaar d η))) atTop (𝓝 0) := by
  simpa only [leakyReLU_eq_genLeakyReLU, lyapunovIntegral_def] using
    GeneralLyapunovOrthogonalFormula (d := d) hη one_ne_zero hα

/-- **Orthogonal Lyapunov initialization**: at `η = etaCrit d α`, the
orthogonal Lyapunov exponent vanishes (`= 0`) and `(1 / l) * log ‖X_l(ω)‖ → 0` a.s. and uniformly
in `L¹`. -/
theorem lyapunovOrthogonal_etaCrit_eq_zero {d : ℕ} [NeZero d] {α : ℝ} (hα : α ≠ 0) :
    cocycleLyapunovExponent
        (leakyActionMeasure 1 α one_ne_zero hα (scaledOrthogonalHaar d (etaCrit d α)))
        (leakyUniformRayMeasure d 1 α one_ne_zero hα) homCocycle = 0 ∧
      (∀ x₀ : Euc[d], x₀ ≠ 0 →
        ∀ᵐ ω ∂(matrixPathMeasure (scaledOrthogonalHaar d (etaCrit d α))),
          Tendsto (fun l : ℕ ↦ (l : ℝ)⁻¹ * Real.log ‖networkActivation (leakyReLU α) x₀ ω l‖)
            atTop (𝓝 0)) ∧
      Tendsto (fun l : ℕ ↦ ⨆ x₀ : {x : Euc[d] // x ≠ 0}, ∫ ω,
        |(l : ℝ)⁻¹ * Real.log (‖networkActivation (leakyReLU α) x₀.1 ω l‖ / ‖x₀.1‖)|
          ∂(matrixPathMeasure (scaledOrthogonalHaar d (etaCrit d α)))) atTop (𝓝 0) := by
  have hη := etaCrit_pos d α
  have h0 := log_etaCrit_add_lyapunovIntegral_sub d α
  have hexp := cocycleLyapunovExponent_scaledOrthogonalHaar (d := d) hη one_ne_zero hα
  rw [← lyapunovIntegral_def, ← lyapunovIntegral_def, h0] at hexp
  have hform := LyapunovOrthogonalFormula (d := d) hη hα
  rw [h0] at hform
  simp only [sub_zero] at hform
  exact ⟨hexp, hform⟩

end Papers.arxiv_2602_10949
end
