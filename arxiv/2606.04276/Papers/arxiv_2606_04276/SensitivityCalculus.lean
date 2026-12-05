module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongseok Namkoong, "Local Sensitivity Under
   Transport Restrictions", arXiv:2606.04276, https://arxiv.org/abs/2606.04276. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.OptimalTransport.LionsDerivative
public import PaperLib.Optimization.Conic.ProperCone
public import PaperLib.Statistics.Semiparametric.CanonicalGradient.Basic
public import PaperLib.Statistics.Semiparametric.CanonicalGradient.EfficientScore
public import Mathlib.LinearAlgebra.Trace
public import TauCeti.Analysis.Calculus.Gradient

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.MetricSpace.Thickening
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# Spatial Divergence, Stratified Transport Definitions, and Single-Stratum DQM Calculus

This module establishes the basis-free differential and stratified transport building blocks for
`arXiv:2606.04276` under standard Lean axioms:

1. **Basis-free spatial divergence and Jacobi's formula**: `spatialDiv`, orthonormal-basis trace
   expansion (`spatialDiv_eq_sum_orthonormalBasis`), scalar-vector product rule (`spatialDiv_smul`),
   and differentiation of `t ↦ det(I + t A)` at `t = 0` (`hasDerivAt_clm_det_id_add_smul`).
2. **Stratified transport setup and regularity**: `transportMap`, `pushforwardLaw`,
   `transportScore`, `stratumMeasure`, `stratumGrad`, `IsStratifiedC1Density`, `IsRegularEIF`, and
   `IsRegularVelocity`.
3. **Single-stratum pushforward differentiability**: change-of-variables density transport and
   dominated-convergence quadratic-mean differentiability (`stratum_pushforward_dqm`).

## Main declarations

- `Papers.arxiv_2606_04276.spatialDiv`, `Papers.arxiv_2606_04276.spatialDiv_smul`,
  `Papers.arxiv_2606_04276.hasDerivAt_det_id_add_smul`,
  `Papers.arxiv_2606_04276.hasDerivAt_clm_det_id_add_smul`.
- `Papers.arxiv_2606_04276.transportMap`, `Papers.arxiv_2606_04276.pushforwardLaw`,
  `Papers.arxiv_2606_04276.transportScore`, `Papers.arxiv_2606_04276.stratumMeasure`,
  `Papers.arxiv_2606_04276.stratumGrad`.
- `Papers.arxiv_2606_04276.IsStratifiedC1Density`, `Papers.arxiv_2606_04276.IsRegularEIF`,
  `Papers.arxiv_2606_04276.IsRegularVelocity`.

## Source correspondence

Source: `sensitivity.tex`.

- `\label{sec:sensitivity}`, `\label{eq:pushforward}`: `transportMap`, `pushforwardLaw`.
- `\label{ass:reg}`: `IsStratifiedC1Density`, `IsRegularEIF`, `IsRegularVelocity`.
- `\label{eq:gv}`: `spatialDiv`, `transportScore`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Gradient InnerProductSpace NNReal Topology

namespace Papers.arxiv_2606_04276

/-! ### Basis-free spatial divergence and Jacobi's determinant derivative -/

section SpatialDiv

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Spatial divergence $\nabla \cdot w(z) = \mathrm{tr}(Dw(z))$ of a vector field $w : F \to F$ on a
finite-dimensional real normed space. -/
def spatialDiv (w : F → F) (z : F) : ℝ :=
  LinearMap.trace ℝ F (fderiv ℝ w z).toLinearMap

/-- Definitional unfolding of `spatialDiv`. -/
lemma spatialDiv_def (w : F → F) (z : F) :
    spatialDiv w z = LinearMap.trace ℝ F (fderiv ℝ w z).toLinearMap := rfl

/-- The spatial divergence of a constant vector field vanishes everywhere. -/
@[simp]
theorem spatialDiv_const (c : F) (z : F) :
    spatialDiv (fun _ : F ↦ c) z = 0 := by
  rw [spatialDiv_def, fderiv_const_apply]
  simp

/-- The spatial divergence of the zero vector field vanishes everywhere. -/
@[simp, grind =]
theorem spatialDiv_zero (z : F) : spatialDiv (0 : F → F) z = 0 := by
  change spatialDiv (fun _ : F ↦ (0 : F)) z = 0
  exact spatialDiv_const 0 z

/-- Expansion of `LinearMap.trace` along any finite orthonormal basis. -/
theorem trace_eq_sum_orthonormalBasis {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [Fintype ι]
    (b : OrthonormalBasis ι ℝ E) (A : E →ₗ[ℝ] E) :
    LinearMap.trace ℝ E A = ∑ i, ⟪b i, A (b i)⟫_ℝ := by
  classical
  rw [LinearMap.trace_eq_matrix_trace ℝ b.toBasis, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [Matrix.diag, LinearMap.toMatrix_apply, b.coe_toBasis_repr_apply,
    OrthonormalBasis.repr_apply_apply]

/-- Orthonormal-basis expansion of `spatialDiv`. -/
theorem spatialDiv_eq_sum_orthonormalBasis {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [Fintype ι]
    (b : OrthonormalBasis ι ℝ E) (w : E → E) (z : E) :
    spatialDiv w z = ∑ i, ⟪b i, fderiv ℝ w z (b i)⟫_ℝ :=
  trace_eq_sum_orthonormalBasis b (fderiv ℝ w z).toLinearMap

/-- Product rule $\nabla \cdot (p v) = \langle \nabla p, v \rangle + p (\nabla \cdot v)$ for the
spatial divergence of a scalar-multiplied vector field. -/
theorem spatialDiv_smul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {p : E → ℝ} {v : E → E} {z : E}
    (hp : DifferentiableAt ℝ p z) (hv : DifferentiableAt ℝ v z) :
    spatialDiv (fun y ↦ p y • v y) z = ⟪∇ p z, v z⟫_ℝ + p z * spatialDiv v z := by
  let b := stdOrthonormalBasis ℝ E
  have hfd : fderiv ℝ (fun y ↦ p y • v y) z =
      p z • fderiv ℝ v z + (fderiv ℝ p z).smulRight (v z) :=
    (hp.hasFDerivAt.smul hv.hasFDerivAt).fderiv
  rw [spatialDiv_eq_sum_orthonormalBasis b, spatialDiv_eq_sum_orthonormalBasis b, hfd]
  have hsum : (∑ i, ⟪b i, (p z • fderiv ℝ v z + (fderiv ℝ p z).smulRight (v z)) (b i)⟫_ℝ) =
      p z * (∑ i, ⟪b i, fderiv ℝ v z (b i)⟫_ℝ) +
        ∑ i, ⟪∇ p z, b i⟫_ℝ * ⟪b i, v z⟫_ℝ := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, inner_add_right,
      inner_smul_right]
    have hgrad : fderiv ℝ p z (b i) = ⟪∇ p z, b i⟫_ℝ := by
      rw [gradient, InnerProductSpace.toDual_symm_apply]
    rw [hgrad, mul_comm (⟪∇ p z, b i⟫_ℝ) (⟪b i, v z⟫_ℝ)]
  rw [hsum, b.sum_inner_mul_inner, add_comm]

private lemma prod_erase_one_add_zero_of_ne_one {n : ℕ} {σ : Equiv.Perm (Fin n)}
    (hσ : σ ≠ 1) (j : Fin n) :
    ∏ i ∈ Finset.univ.erase j, ((1 : Matrix (Fin n) (Fin n) ℝ) (σ i) i) = 0 := by
  have hex : ∃ k : Fin n, σ k ≠ k := by
    by_contra hall
    push Not at hall
    exact hσ (Equiv.ext hall)
  obtain ⟨k, hk⟩ := hex
  by_cases hkj : k = j
  · subst hkj
    have hmem : σ k ∈ Finset.univ.erase k := Finset.mem_erase.mpr ⟨hk, Finset.mem_univ _⟩
    have hne : σ (σ k) ≠ σ k := fun heq ↦ hk (σ.injective heq)
    exact Finset.prod_eq_zero hmem (Matrix.one_apply_ne hne)
  · have hmem : k ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hkj, Finset.mem_univ _⟩
    exact Finset.prod_eq_zero hmem (Matrix.one_apply_ne hk)

private lemma hasDerivAt_matrix_det_one_add_smul {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (s : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (1 + t • M).det)
      (∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℝ) *
        ∑ j : Fin n, (∏ i ∈ Finset.univ.erase j, (1 + s • M) (σ i) i) * M (σ j) j) s := by
  have hentry (σ : Equiv.Perm (Fin n)) (i : Fin n) :
      HasDerivAt (fun t : ℝ ↦ (1 + t • M) (σ i) i) (M (σ i) i) s := by
    change HasDerivAt (fun t : ℝ ↦ (1 : Matrix (Fin n) (Fin n) ℝ) (σ i) i + t * M (σ i) i)
      (M (σ i) i) s
    simpa using ((hasDerivAt_id s).mul_const (M (σ i) i)).const_add
      ((1 : Matrix (Fin n) (Fin n) ℝ) (σ i) i)
  have hprod (σ : Equiv.Perm (Fin n)) :
      HasDerivAt (fun t : ℝ ↦ ∏ i : Fin n, (1 + t • M) (σ i) i)
        (∑ j : Fin n, (∏ i ∈ Finset.univ.erase j, (1 + s • M) (σ i) i) * M (σ j) j) s := by
    simpa [smul_eq_mul] using HasDerivAt.fun_finsetProd (u := Finset.univ)
      (fun i _ ↦ hentry σ i)
  have hterm (σ : Equiv.Perm (Fin n)) :
      HasDerivAt (fun t : ℝ ↦ (Equiv.Perm.sign σ : ℝ) * ∏ i : Fin n, (1 + t • M) (σ i) i)
        ((Equiv.Perm.sign σ : ℝ) *
          ∑ j : Fin n, (∏ i ∈ Finset.univ.erase j, (1 + s • M) (σ i) i) * M (σ j) j) s :=
    (hprod σ).const_mul _
  have hsum := HasDerivAt.sum (u := Finset.univ) fun σ _ ↦ hterm σ
  refine hsum.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)
  dsimp only
  rw [Matrix.det_apply, Finset.sum_apply]
  refine Finset.sum_congr (rfl : (Finset.univ : Finset (Equiv.Perm (Fin n))) = Finset.univ)
    fun σ _ ↦ ?_
  change Equiv.Perm.sign σ • ∏ i : Fin n, (1 + t • M) (σ i) i =
    (Equiv.Perm.sign σ : ℝ) * ∏ i : Fin n, (1 + t • M) (σ i) i
  rw [Units.smul_def, zsmul_eq_mul]

private lemma exists_abs_det_id_add_smul_sub_one_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (L : ℝ) :
    ∃ C ≥ 0, ∀ (A : E →L[ℝ] E), ‖A‖ ≤ L → ∀ t : ℝ, |t| ≤ 1 →
      |(ContinuousLinearMap.id ℝ E + t • A).det - 1| ≤ C * |t| := by
  classical
  let n : ℕ := Module.finrank ℝ E
  let b : Module.Basis (Fin n) ℝ E := Module.finBasis ℝ E
  let coordCLM (i j : Fin n) : (E →L[ℝ] E) →L[ℝ] ℝ :=
    ((b.coord i).toContinuousLinearMap.comp
      (ContinuousLinearMap.apply ℝ E (b j)))
  let B0 : ℝ := ∑ i : Fin n, ∑ j : Fin n, ‖coordCLM i j‖
  let B : ℝ := B0 * max L 0
  have hB0 : 0 ≤ B0 := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hB : 0 ≤ B := mul_nonneg hB0 (le_max_right _ _)
  let C : ℝ := Fintype.card (Equiv.Perm (Fin n)) * (n * ((1 + B) ^ n * B))
  refine ⟨C, by positivity, fun A hA t ht ↦ ?_⟩
  let M : Matrix (Fin n) (Fin n) ℝ := LinearMap.toMatrix b b A.toLinearMap
  have hM_entry (i j : Fin n) : |M i j| ≤ B := by
    have hcoord : M i j = coordCLM i j A := by
      simp [M, coordCLM, LinearMap.toMatrix_apply]
    rw [hcoord, ← Real.norm_eq_abs]
    have hle1 : ‖coordCLM i j A‖ ≤ ‖coordCLM i j‖ * ‖A‖ := (coordCLM i j).le_opNorm A
    have hle2 : ‖coordCLM i j‖ ≤ B0 := by
      calc ‖coordCLM i j‖ ≤ ∑ k : Fin n, ‖coordCLM i k‖ :=
            Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ j)
        _ ≤ ∑ r : Fin n, ∑ k : Fin n, ‖coordCLM r k‖ :=
            Finset.single_le_sum (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
              (Finset.mem_univ i)
    calc ‖coordCLM i j A‖ ≤ ‖coordCLM i j‖ * ‖A‖ := hle1
      _ ≤ B0 * max L 0 :=
          mul_le_mul hle2 (hA.trans (le_max_left _ _)) (norm_nonneg _) hB0
  have hdet_eq (s : ℝ) : (ContinuousLinearMap.id ℝ E + s • A).det = (1 + s • M).det := by
    change LinearMap.det (LinearMap.id + s • A.toLinearMap) = (1 + s • M).det
    rw [← LinearMap.det_toMatrix b, map_add, LinearMap.toMatrix_id, map_smul]
  have hf_deriv : ∀ s ∈ uIcc 0 t,
      HasDerivWithinAt (fun r : ℝ ↦ (1 + r • M).det)
        (∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℝ) *
          ∑ j : Fin n, (∏ i ∈ Finset.univ.erase j, (1 + s • M) (σ i) i) * M (σ j) j)
        (uIcc 0 t) s :=
    fun s _ ↦ (hasDerivAt_matrix_det_one_add_smul M s).hasDerivWithinAt
  have hf_bound : ∀ s ∈ uIcc 0 t,
      ‖∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℝ) *
        ∑ j : Fin n, (∏ i ∈ Finset.univ.erase j, (1 + s • M) (σ i) i) * M (σ j) j‖ ≤ C := by
    intro s hs
    have hs1 : |s| ≤ 1 := by
      rcases mem_uIcc.mp hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [abs_of_nonneg h1]; exact h2.trans ((le_abs_self t).trans ht)
      · rw [abs_of_nonpos h2]; linarith [(neg_le_abs t).trans ht]
    calc ‖∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℝ) *
            ∑ j : Fin n, (∏ i ∈ Finset.univ.erase j, (1 + s • M) (σ i) i) * M (σ j) j‖
        ≤ ∑ σ : Equiv.Perm (Fin n), ‖(Equiv.Perm.sign σ : ℝ) *
            ∑ j : Fin n, (∏ i ∈ Finset.univ.erase j, (1 + s • M) (σ i) i) * M (σ j) j‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _σ : Equiv.Perm (Fin n), (n * ((1 + B) ^ n * B) : ℝ) := by
          refine Finset.sum_le_sum fun σ _ ↦ ?_
          have hsign : ‖(Equiv.Perm.sign σ : ℝ)‖ = 1 := by
            rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
          rw [norm_mul, hsign, one_mul]
          calc ‖∑ j : Fin n, (∏ i ∈ Finset.univ.erase j, (1 + s • M) (σ i) i) * M (σ j) j‖
              ≤ ∑ j : Fin n, ‖(∏ i ∈ Finset.univ.erase j, (1 + s • M) (σ i) i) * M (σ j) j‖ :=
                norm_sum_le _ _
            _ ≤ ∑ _j : Fin n, (1 + B) ^ n * B := by
                refine Finset.sum_le_sum fun j _ ↦ ?_
                rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Finset.abs_prod]
                refine mul_le_mul ?_ (hM_entry (σ j) j) (abs_nonneg _) (by positivity)
                have hprod_le :
                    ∏ i ∈ Finset.univ.erase j, |(1 + s • M) (σ i) i| ≤
                      ∏ _i ∈ Finset.univ.erase j, (1 + B) := by
                  have hfactor (i : Fin n) : |(1 + s • M) (σ i) i| ≤ 1 + B := by
                    have h1 : |(1 : Matrix (Fin n) (Fin n) ℝ) (σ i) i| ≤ 1 := by
                      by_cases h : σ i = i
                      · rw [h, Matrix.one_apply_eq]; simp
                      · rw [Matrix.one_apply_ne h]; simp
                    have h2 : |s * M (σ i) i| ≤ B := by
                      rw [abs_mul]
                      calc |s| * |M (σ i) i| ≤ 1 * B :=
                            mul_le_mul hs1 (hM_entry (σ i) i) (abs_nonneg _) zero_le_one
                        _ = B := one_mul B
                    calc |(1 : Matrix (Fin n) (Fin n) ℝ) (σ i) i + s * M (σ i) i|
                        ≤ |(1 : Matrix (Fin n) (Fin n) ℝ) (σ i) i| + |s * M (σ i) i| :=
                          abs_add_le _ _
                      _ ≤ 1 + B := add_le_add h1 h2
                  have hgen (t : Finset (Fin n)) :
                      ∏ i ∈ t, |(1 + s • M) (σ i) i| ≤ ∏ _i ∈ t, (1 + B) := by
                    induction t using Finset.induction_on with
                    | empty => simp
                    | @insert i t hit ih =>
                      rw [Finset.prod_insert hit, Finset.prod_insert hit]
                      exact mul_le_mul (hfactor i) ih
                        (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _) (by linarith)
                  exact hgen _
                calc ∏ i ∈ Finset.univ.erase j, |(1 + s • M) (σ i) i|
                    ≤ ∏ _i ∈ Finset.univ.erase j, (1 + B) := hprod_le
                  _ = (1 + B) ^ (Finset.univ.erase j).card := Finset.prod_const _
                  _ ≤ (1 + B) ^ n := by
                      refine pow_le_pow_right₀ (by linarith) ?_
                      exact (Finset.card_erase_le).trans (by simp)
            _ = n * ((1 + B) ^ n * B) := by simp
      _ = C := by simp [C]
  have hmvt := (convex_uIcc 0 t).norm_image_sub_le_of_norm_hasDerivWithin_le
    hf_deriv hf_bound left_mem_uIcc right_mem_uIcc
  have h1 : |(ContinuousLinearMap.id ℝ E + t • A).det - 1| =
      ‖(1 + t • M).det - (1 + (0 : ℝ) • M).det‖ := by
    rw [hdet_eq t, zero_smul, add_zero, Matrix.det_one, Real.norm_eq_abs]
  rw [h1]
  simpa [Real.norm_eq_abs] using hmvt

/-- Jacobi's formula at the identity: $\left.\frac{d}{dt}\det(I + t A)\right|_{t=0} =
\mathrm{tr}(A)$ for any endomorphism $A : F \toₗ[ℝ] F$. -/
theorem hasDerivAt_det_id_add_smul [FiniteDimensional ℝ F] (A : F →ₗ[ℝ] F) :
    HasDerivAt (fun t : ℝ ↦ LinearMap.det (LinearMap.id + t • A)) (LinearMap.trace ℝ F A) 0 := by
  classical
  let b := Module.finBasis ℝ F
  let M := LinearMap.toMatrix b b A
  have hdet (t : ℝ) : LinearMap.det (LinearMap.id + t • A) = (1 + t • M).det := by
    rw [← LinearMap.det_toMatrix b, map_add, LinearMap.toMatrix_id, map_smul]
  have hd := hasDerivAt_matrix_det_one_add_smul M 0
  have hval : (∑ σ : Equiv.Perm (Fin (Module.finrank ℝ F)), (Equiv.Perm.sign σ : ℝ) *
      ∑ j, (∏ i ∈ Finset.univ.erase j, (1 + (0 : ℝ) • M) (σ i) i) * M (σ j) j) =
      LinearMap.trace ℝ F A := by
    rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin (Module.finrank ℝ F)))]
    · simp [M, LinearMap.trace_eq_matrix_trace ℝ b, Matrix.trace]
    · intro σ _ hσ
      simp only [zero_smul, add_zero, prod_erase_one_add_zero_of_ne_one hσ, zero_mul,
        Finset.sum_const_zero, mul_zero]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  rw [hval] at hd
  exact hd.congr_of_eventuallyEq (Eventually.of_forall hdet)

/-- Continuous-linear-map form of Jacobi's formula at the identity. -/
theorem hasDerivAt_clm_det_id_add_smul [FiniteDimensional ℝ F] (A : F →L[ℝ] F) :
    HasDerivAt (fun t : ℝ ↦ (ContinuousLinearMap.id ℝ F + t • A).det)
      (LinearMap.trace ℝ F A.toLinearMap) 0 :=
  hasDerivAt_det_id_add_smul A.toLinearMap

end SpatialDiv

/-! ### Stratified pushforward paths, regularity, and Otto–Wasserstein score -/

section StratifiedTransport

variable {𝒜 : Type*} {Z : 𝒜 → Type*}

/-- Stratified displacement map $o = (a, z) \mapsto (a, z + t v_a(z))$ fixing the discrete stratum
coordinate and displacing the continuous fiber coordinate along $v_a$. -/
def transportMap [∀ a, Add (Z a)] [∀ a, SMul ℝ (Z a)]
    (v : (a : 𝒜) → Z a → Z a) (t : ℝ) (o : (a : 𝒜) × Z a) : (a : 𝒜) × Z a :=
  ⟨o.1, o.2 + t • v o.1 o.2⟩

/-- Definitional unfolding of `transportMap`. -/
lemma transportMap_def [∀ a, Add (Z a)] [∀ a, SMul ℝ (Z a)]
    (v : (a : 𝒜) → Z a → Z a) (t : ℝ) (o : (a : 𝒜) × Z a) :
    transportMap v t o = ⟨o.1, o.2 + t • v o.1 o.2⟩ := rfl

/-- Evaluation of `transportMap` on a pair `⟨a, z⟩`. -/
@[simp, grind =]
theorem transportMap_apply [∀ a, Add (Z a)] [∀ a, SMul ℝ (Z a)]
    (v : (a : 𝒜) → Z a → Z a) (t : ℝ) (a : 𝒜) (z : Z a) :
    transportMap v t ⟨a, z⟩ = ⟨a, z + t • v a z⟩ := rfl

/-- At scale $t = 0$, `transportMap` is the identity map. -/
@[simp, grind =]
theorem transportMap_zero_right [∀ a, AddCommMonoid (Z a)] [∀ a, Module ℝ (Z a)]
    (v : (a : 𝒜) → Z a → Z a) :
    transportMap v 0 = id := by
  funext ⟨a, z⟩
  simp [transportMap_def]

/-- Under the zero velocity field, `transportMap` is the identity map at every scale $t$. -/
@[simp, grind =]
theorem transportMap_zero_left [∀ a, AddCommMonoid (Z a)] [∀ a, Module ℝ (Z a)] (t : ℝ) :
    transportMap (fun (a : 𝒜) (_ : Z a) ↦ (0 : Z a)) t = id := by
  funext ⟨a, z⟩
  simp [transportMap_def]

/-- Pushforward perturbation law $P_t = (\mathrm{Id} + t v)_\# P_0$ on the stratified observation
space `(a : 𝒜) × Z a`. -/
def pushforwardLaw [∀ a, MeasurableSpace (Z a)] [∀ a, Add (Z a)] [∀ a, SMul ℝ (Z a)]
    (P₀ : Measure ((a : 𝒜) × Z a)) (v : (a : 𝒜) → Z a → Z a) (t : ℝ) :
    Measure ((a : 𝒜) × Z a) :=
  P₀.map (transportMap v t)

/-- Definitional unfolding of `pushforwardLaw`. -/
lemma pushforwardLaw_def [∀ a, MeasurableSpace (Z a)] [∀ a, Add (Z a)] [∀ a, SMul ℝ (Z a)]
    (P₀ : Measure ((a : 𝒜) × Z a)) (v : (a : 𝒜) → Z a → Z a) (t : ℝ) :
    pushforwardLaw P₀ v t = P₀.map (transportMap v t) := rfl

/-- At $t = 0$, `pushforwardLaw` equals the reference law $P_0$. -/
@[simp, grind =]
theorem pushforwardLaw_zero [∀ a, MeasurableSpace (Z a)] [∀ a, AddCommMonoid (Z a)]
    [∀ a, Module ℝ (Z a)] (P₀ : Measure ((a : 𝒜) × Z a)) (v : (a : 𝒜) → Z a → Z a) :
    pushforwardLaw P₀ v 0 = P₀ := by
  rw [pushforwardLaw_def, transportMap_zero_right, Measure.map_id]

/-- Under the zero velocity field, `pushforwardLaw` is constantly $P_0$. -/
@[simp, grind =]
theorem pushforwardLaw_zero_velocity [∀ a, MeasurableSpace (Z a)] [∀ a, AddCommMonoid (Z a)]
    [∀ a, Module ℝ (Z a)] (P₀ : Measure ((a : 𝒜) × Z a)) (t : ℝ) :
    pushforwardLaw P₀ (fun (a : 𝒜) (_ : Z a) ↦ (0 : Z a)) t = P₀ := by
  rw [pushforwardLaw_def, transportMap_zero_left, Measure.map_id]

/-- Continuity-equation score $g_v(a, z) = -\nabla \cdot (p_a v_a)(z) / p_a(z)$ of the pushforward
perturbation along $v$. -/
def transportScore [∀ a, NormedAddCommGroup (Z a)] [∀ a, NormedSpace ℝ (Z a)]
    (p : (a : 𝒜) → Z a → ℝ) (v : (a : 𝒜) → Z a → Z a) (o : (a : 𝒜) × Z a) : ℝ :=
  -spatialDiv (fun z ↦ p o.1 z • v o.1 z) o.2 / p o.1 o.2

/-- Definitional unfolding of `transportScore`. -/
lemma transportScore_def [∀ a, NormedAddCommGroup (Z a)] [∀ a, NormedSpace ℝ (Z a)]
    (p : (a : 𝒜) → Z a → ℝ) (v : (a : 𝒜) → Z a → Z a) (o : (a : 𝒜) × Z a) :
    transportScore p v o = -spatialDiv (fun z ↦ p o.1 z • v o.1 z) o.2 / p o.1 o.2 := rfl

/-- Evaluation of `transportScore` on a pair `⟨a, z⟩`. -/
@[simp, grind =]
theorem transportScore_mk [∀ a, NormedAddCommGroup (Z a)] [∀ a, NormedSpace ℝ (Z a)]
    (p : (a : 𝒜) → Z a → ℝ) (v : (a : 𝒜) → Z a → Z a) (a : 𝒜) (z : Z a) :
    transportScore p v ⟨a, z⟩ = -spatialDiv (fun w ↦ p a w • v a w) z / p a z := rfl

/-- The transport score of the zero velocity field vanishes identically. -/
@[simp, grind =]
theorem transportScore_zero_velocity [∀ a, NormedAddCommGroup (Z a)] [∀ a, NormedSpace ℝ (Z a)]
    (p : (a : 𝒜) → Z a → ℝ) (o : (a : 𝒜) × Z a) :
    transportScore p (fun (a : 𝒜) (_ : Z a) ↦ (0 : Z a)) o = 0 := by
  simp [transportScore_def]

/-- Stratum fiber measure induced on `Z a` by pulling back $P_0$ along `Sigma.mk a`. -/
def stratumMeasure [∀ a, MeasurableSpace (Z a)]
    (P₀ : Measure ((a : 𝒜) × Z a)) (a : 𝒜) : Measure (Z a) :=
  P₀.comap (Sigma.mk a)

/-- Definitional unfolding of `stratumMeasure`. -/
lemma stratumMeasure_def [∀ a, MeasurableSpace (Z a)]
    (P₀ : Measure ((a : 𝒜) × Z a)) (a : 𝒜) :
    stratumMeasure P₀ a = P₀.comap (Sigma.mk a) := rfl

/-- Spatial gradient $\nabla_z \psi(a, z)$ of an observation function $\psi$ within stratum $a$. -/
def stratumGrad [∀ a, NormedAddCommGroup (Z a)] [∀ a, InnerProductSpace ℝ (Z a)]
    [∀ a, CompleteSpace (Z a)]
    (ψ : ((a : 𝒜) × Z a) → ℝ) (a : 𝒜) (z : Z a) : Z a :=
  ∇ (fun w ↦ ψ ⟨a, w⟩) z

/-- Definitional unfolding of `stratumGrad`. -/
lemma stratumGrad_def [∀ a, NormedAddCommGroup (Z a)] [∀ a, InnerProductSpace ℝ (Z a)]
    [∀ a, CompleteSpace (Z a)]
    (ψ : ((a : 𝒜) × Z a) → ℝ) (a : 𝒜) (z : Z a) :
    stratumGrad ψ a z = ∇ (fun w ↦ ψ ⟨a, w⟩) z := rfl

/-- Pointwise evaluation of `stratumGrad`. -/
@[simp, grind =]
theorem stratumGrad_apply [∀ a, NormedAddCommGroup (Z a)] [∀ a, InnerProductSpace ℝ (Z a)]
    [∀ a, CompleteSpace (Z a)]
    (ψ : ((a : 𝒜) × Z a) → ℝ) (a : 𝒜) (z : Z a) :
    stratumGrad ψ a z = ∇ (fun w ↦ ψ ⟨a, w⟩) z := rfl

/-- Stratified $C^1$ baseline density condition: within each discrete stratum $a \in \mathcal{A}$,
the continuous coordinate has open support $U_a \subseteq Z_a$ and a $C^1$ density $p_a$ strictly
positive on $U_a$ and vanishing outside $U_a$, summing to a probability measure $P_0$. -/
structure IsStratifiedC1Density [Fintype 𝒜] [∀ a, NormedAddCommGroup (Z a)]
    [∀ a, InnerProductSpace ℝ (Z a)] [∀ a, FiniteDimensional ℝ (Z a)]
    [∀ a, MeasurableSpace (Z a)] [∀ a, BorelSpace (Z a)]
    (U : (a : 𝒜) → Set (Z a)) (p : (a : 𝒜) → Z a → ℝ)
    (P₀ : Measure ((a : 𝒜) × Z a)) : Prop where
  isOpen : ∀ a, IsOpen (U a)
  pos_on : ∀ a, ∀ z ∈ U a, 0 < p a z
  eq_zero_of_notMem : ∀ a, ∀ z ∉ U a, p a z = 0
  contDiffOn : ∀ a, ContDiffOn ℝ 1 (p a) (U a)
  measure_eq : P₀ = ∑ a : 𝒜,
    ((volume.restrict (U a)).withDensity (fun z ↦ ENNReal.ofReal (p a z))).map (Sigma.mk a)
  isProbabilityMeasure : IsProbabilityMeasure P₀

/-- Characterization of `IsStratifiedC1Density`. -/
@[simp, grind =]
theorem isStratifiedC1Density_iff [Fintype 𝒜] [∀ a, NormedAddCommGroup (Z a)]
    [∀ a, InnerProductSpace ℝ (Z a)] [∀ a, FiniteDimensional ℝ (Z a)]
    [∀ a, MeasurableSpace (Z a)] [∀ a, BorelSpace (Z a)]
    {U : (a : 𝒜) → Set (Z a)} {p : (a : 𝒜) → Z a → ℝ}
    {P₀ : Measure ((a : 𝒜) × Z a)} :
    IsStratifiedC1Density U p P₀ ↔
      (∀ a, IsOpen (U a)) ∧
      (∀ a, ∀ z ∈ U a, 0 < p a z) ∧
      (∀ a, ∀ z ∉ U a, p a z = 0) ∧
      (∀ a, ContDiffOn ℝ 1 (p a) (U a)) ∧
      P₀ = ∑ a : 𝒜,
        ((volume.restrict (U a)).withDensity (fun z ↦ ENNReal.ofReal (p a z))).map (Sigma.mk a) ∧
      IsProbabilityMeasure P₀ :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5, h.6⟩,
   fun ⟨h1, h2, h3, h4, h5, h6⟩ ↦ ⟨h1, h2, h3, h4, h5, h6⟩⟩

/-- Stratified $C^1$ regularity of an efficient influence function $\psi \in L^2_0(P_0)$ with
square-integrable spatial gradient in each stratum. -/
structure IsRegularEIF [∀ a, NormedAddCommGroup (Z a)] [∀ a, InnerProductSpace ℝ (Z a)]
    [∀ a, FiniteDimensional ℝ (Z a)] [∀ a, MeasurableSpace (Z a)]
    (U : (a : 𝒜) → Set (Z a)) (P₀ : Measure ((a : 𝒜) × Z a))
    (ψ : ((a : 𝒜) × Z a) → ℝ) : Prop where
  memLp : MemLp ψ 2 P₀
  integral_eq_zero : ∫ o, ψ o ∂P₀ = 0
  contDiffOn : ∀ a, ContDiffOn ℝ 1 (fun z ↦ ψ ⟨a, z⟩) (U a)
  memLp_stratumGrad : ∀ a, MemLp (stratumGrad ψ a) 2 (stratumMeasure P₀ a)

/-- Characterization of `IsRegularEIF`. -/
@[simp, grind =]
theorem isRegularEIF_iff [∀ a, NormedAddCommGroup (Z a)] [∀ a, InnerProductSpace ℝ (Z a)]
    [∀ a, FiniteDimensional ℝ (Z a)] [∀ a, MeasurableSpace (Z a)]
    {U : (a : 𝒜) → Set (Z a)} {P₀ : Measure ((a : 𝒜) × Z a)}
    {ψ : ((a : 𝒜) × Z a) → ℝ} :
    IsRegularEIF U P₀ ψ ↔
      MemLp ψ 2 P₀ ∧
      ∫ o, ψ o ∂P₀ = 0 ∧
      (∀ a, ContDiffOn ℝ 1 (fun z ↦ ψ ⟨a, z⟩) (U a)) ∧
      (∀ a, MemLp (stratumGrad ψ a) 2 (stratumMeasure P₀ a)) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4⟩, fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩

/-- Stratified $C^1_c(U_a)$ regularity of a velocity field $v$, ensuring smoothness in the
continuous coordinates and compact support strictly inside each open stratum support $U_a$. -/
structure IsRegularVelocity [∀ a, NormedAddCommGroup (Z a)] [∀ a, NormedSpace ℝ (Z a)]
    (U : (a : 𝒜) → Set (Z a)) (v : (a : 𝒜) → Z a → Z a) : Prop where
  contDiff : ∀ a, ContDiff ℝ 1 (v a)
  hasCompactSupport : ∀ a, HasCompactSupport (v a)
  tsupport_subset : ∀ a, tsupport (v a) ⊆ U a

/-- Characterization of `IsRegularVelocity`. -/
@[simp, grind =]
theorem isRegularVelocity_iff [∀ a, NormedAddCommGroup (Z a)] [∀ a, NormedSpace ℝ (Z a)]
    {U : (a : 𝒜) → Set (Z a)} {v : (a : 𝒜) → Z a → Z a} :
    IsRegularVelocity U v ↔
      (∀ a, ContDiff ℝ 1 (v a)) ∧
      (∀ a, HasCompactSupport (v a)) ∧
      (∀ a, tsupport (v a) ⊆ U a) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

end StratifiedTransport

section SingleSpaceHelpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- Spatial divergence of a $C^1$ vector field is continuous. -/
lemma continuous_spatialDiv_of_contDiff {w : E → E} (hw : ContDiff ℝ 1 w) :
    Continuous (spatialDiv w) := by
  let trL : (E →L[ℝ] E) →ₗ[ℝ] ℝ :=
    (LinearMap.trace ℝ E).comp (ContinuousLinearMap.coeLM ℝ)
  have htr : Continuous (fun A : E →L[ℝ] E ↦ trL A) := trL.continuous_of_finiteDimensional
  have heq : spatialDiv w = fun z ↦ trL (fderiv ℝ w z) := rfl
  rw [heq]
  exact htr.comp (hw.continuous_fderiv one_ne_zero)

omit [FiniteDimensional ℝ E] in
/-- Spatial divergence vanishes outside the topological support of the vector field. -/
lemma spatialDiv_eq_zero_of_notMem_tsupport {w : E → E} {z : E}
    (hz : z ∉ tsupport w) : spatialDiv w z = 0 := by
  rw [spatialDiv_def, fderiv_of_notMem_tsupport ℝ hz]
  simp

/-- The spatial divergence of a compactly supported $C^1$ vector field integrates to zero. -/
lemma integral_spatialDiv_eq_zero_of_hasCompactSupport
    [MeasurableSpace E] [BorelSpace E] {w : E → E}
    (hw : ContDiff ℝ 1 w) (hcpt : HasCompactSupport w) :
    ∫ z, spatialDiv w z ∂(volume : Measure E) = 0 := by
  let b := stdOrthonormalBasis ℝ E
  have heq : (fun z ↦ spatialDiv w z) = fun z ↦ ∑ i, ⟪b i, fderiv ℝ w z (b i)⟫_ℝ := by
    ext z
    exact spatialDiv_eq_sum_orthonormalBasis b w z
  rw [heq, integral_finsetSum _ fun i _ ↦ ?_]
  · refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hint := TauCeti.integrable_fderiv_apply_of_hasCompactSupport
      (μ := volume) hw hcpt (b i)
    have hcomm := (innerSL ℝ (b i)).integral_comp_comm hint
    dsimp only [Function.comp_def, innerSL_apply_apply] at hcomm
    rw [hcomm, TauCeti.integral_fderiv_apply_eq_zero_of_hasCompactSupport hw hcpt (b i),
      inner_zero_right]
  · exact ((innerSL ℝ (b i)).integrable_comp
      (TauCeti.integrable_fderiv_apply_of_hasCompactSupport (μ := volume) hw hcpt (b i)))

omit [FiniteDimensional ℝ E] in
/-- Multiplying a $C^1(U)$ density by a compactly supported $C^1$ field in $U$ gives a $C^1$
flux. -/
lemma contDiff_flux_of_regular {U : Set E} {q : E → ℝ} {w : E → E}
    (hU : IsOpen U) (hq : ContDiffOn ℝ 1 q U) (hw : ContDiff ℝ 1 w) (hsub : tsupport w ⊆ U) :
    ContDiff ℝ 1 (fun z ↦ q z • w z) :=
  (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] E →L[ℝ] E).contDiff_of_tsupport_subset_right
    hq hw.contDiffOn hU hsub

/-- The stratum continuity-equation score is continuous everywhere on the fiber. -/
lemma continuous_stratum_score {U : Set E} {q : E → ℝ} {w : E → E}
    (hU : IsOpen U) (hq_pos : ∀ z ∈ U, 0 < q z) (hq_c1 : ContDiffOn ℝ 1 q U)
    (hw_c1 : ContDiff ℝ 1 w) (hw_sub : tsupport w ⊆ U) :
    Continuous (fun z ↦ -spatialDiv (fun y ↦ q y • w y) z / q z) := by
  have hflux := contDiff_flux_of_regular hU hq_c1 hw_c1 hw_sub
  have hdiv_cont := continuous_spatialDiv_of_contDiff hflux
  rw [continuous_iff_continuousAt]
  intro z
  by_cases hz : z ∈ U
  · have hq_at : ContinuousAt q z := hq_c1.continuousOn.continuousAt (hU.mem_nhds hz)
    exact (hdiv_cont.neg.continuousAt).div hq_at (hq_pos z hz).ne'
  · have hnot : z ∉ tsupport w := fun hm ↦ hz (hw_sub hm)
    have hev : (fun y ↦ -spatialDiv (fun x ↦ q x • w x) y / q y) =ᶠ[𝓝 z] 0 := by
      filter_upwards [(isClosed_tsupport w).isOpen_compl.mem_nhds hnot] with y hy
      have hy' : y ∉ tsupport (fun x ↦ q x • w x) :=
        fun hm ↦ hy (tsupport_smul_subset_right q w hm)
      simp [spatialDiv_eq_zero_of_notMem_tsupport hy']
    exact continuousAt_const.congr hev.symm

omit [FiniteDimensional ℝ E] in
/-- The stratum continuity-equation score inherits compact support from the velocity field. -/
lemma hasCompactSupport_stratum_score {q : E → ℝ} {w : E → E}
    (hw_cpt : HasCompactSupport w) :
    HasCompactSupport (fun z ↦ -spatialDiv (fun y ↦ q y • w y) z / q z) := by
  refine HasCompactSupport.of_support_subset_isCompact hw_cpt fun z hz ↦ ?_
  by_contra hnot
  have hnot' : z ∉ tsupport (fun y ↦ q y • w y) :=
    fun hm ↦ hnot (tsupport_smul_subset_right q w hm)
  exact hz (by simp [spatialDiv_eq_zero_of_notMem_tsupport hnot'])

private lemma hasDerivAt_mul_continuousAt_zero {φ : ℝ → ℝ} (hφ : ContinuousAt φ 0) :
    HasDerivAt (fun t : ℝ ↦ t * φ t) (φ 0) 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  refine (hφ.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht0 : t ≠ 0 := ht
  simp [smul_eq_mul, inv_mul_cancel_left₀ ht0]

private lemma abs_sqrt_sub_sqrt_le {A B m : ℝ} (hA : 0 ≤ A) (hm : 0 < m) (hmB : m ≤ B) :
    |√A - √B| ≤ |A - B| / √m := by
  have hB : 0 ≤ B := hm.le.trans hmB
  have hsm_pos : 0 < √m := Real.sqrt_pos.mpr hm
  have hsm_le : √m ≤ √A + √B := by
    linarith [Real.sqrt_nonneg A, Real.sqrt_le_sqrt hmB]
  rw [le_div_iff₀ hsm_pos]
  calc |√A - √B| * √m ≤ |√A - √B| * (√A + √B) :=
        mul_le_mul_of_nonneg_left hsm_le (abs_nonneg _)
    _ = |(√A - √B) * (√A + √B)| := by
        rw [abs_mul, abs_of_pos (hsm_pos.trans_le hsm_le)]
    _ = |A - B| := by
        congr 1
        nlinarith [Real.sq_sqrt hA, Real.sq_sqrt hB]

/-- Single-stratum pushforward quadratic-mean differentiability and $L^2$ remainder bound. -/
lemma stratum_pushforward_dqm [MeasurableSpace E] [BorelSpace E]
    {U : Set E} {q : E → ℝ} {w : E → E}
    (hU : IsOpen U) (hq_pos : ∀ z ∈ U, 0 < q z) (hq_zero : ∀ z ∉ U, q z = 0)
    (hq_c1 : ContDiffOn ℝ 1 q U) (hw_c1 : ContDiff ℝ 1 w)
    (hw_cpt : HasCompactSupport w) (hw_sub : tsupport w ⊆ U) :
    let g_w : E → ℝ := fun z ↦ -spatialDiv (fun y ↦ q y • w y) z / q z
    (∃ δ > 0, ∀ t : ℝ, |t| < δ →
      ∃ q_t : E → ℝ, Measurable q_t ∧ (∀ y, 0 ≤ q_t y) ∧
        (volume.withDensity (fun z ↦ ENNReal.ofReal (q z))).map (fun z ↦ z + t • w z) =
          volume.withDensity (fun y ↦ ENNReal.ofReal (q_t y)) ∧
        ∫ y, (√(q_t y) - √(q y) - (t / 2) * g_w y * √(q y)) ^ 2 ∂volume =
          ∫ z, (√(q z) - √(q (z + t • w z) *
            (ContinuousLinearMap.id ℝ E + t • fderiv ℝ w z).det) *
            (1 + (t / 2) * g_w (z + t • w z))) ^ 2 ∂volume) ∧
    Tendsto (fun t : ℝ ↦ t⁻¹ ^ 2 * ∫ z, (√(q z) - √(q (z + t • w z) *
      (ContinuousLinearMap.id ℝ E + t • fderiv ℝ w z).det) *
      (1 + (t / 2) * g_w (z + t • w z))) ^ 2 ∂volume) (𝓝[≠] 0) (𝓝 0) := by
  intro g_w
  classical
  have hq_nonneg (z : E) : 0 ≤ q z :=
    if hz : z ∈ U then (hq_pos z hz).le else by rw [hq_zero z hz]
  have hq_meas : Measurable q := by
    have heq : U.piecewise q 0 = q := by
      ext z; by_cases hz : z ∈ U <;> simp [Set.piecewise, hz, hq_zero]
    rw [← heq]
    exact hq_c1.continuousOn.measurable_piecewise continuous_zero.continuousOn hU.measurableSet
  have hg_cont : Continuous g_w := continuous_stratum_score hU hq_pos hq_c1 hw_c1 hw_sub
  have hg_cpt : HasCompactSupport g_w := hasCompactSupport_stratum_score hw_cpt
  obtain ⟨L_w, hLw⟩ := hw_c1.lipschitzWith_of_hasCompactSupport hw_cpt one_ne_zero
  let L₁ : ℝ := max (L_w : ℝ) 1
  have hL₁_pos : 0 < L₁ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hfd_bound (z : E) : ‖fderiv ℝ w z‖ ≤ L₁ :=
    (norm_fderiv_le_of_lipschitz ℝ hLw).trans (le_max_left _ _)
  have hdet_id : (ContinuousLinearMap.id ℝ E).det = 1 := by
    change LinearMap.det (LinearMap.id : E →ₗ[ℝ] E) = 1
    exact LinearMap.det_id
  have hdet_cont : ContinuousAt (ContinuousLinearMap.det : (E →L[ℝ] E) → ℝ)
      (ContinuousLinearMap.id ℝ E) := ContinuousLinearMap.continuous_det.continuousAt
  have hdet_nhds : {A : E →L[ℝ] E | 1 / 2 < A.det} ∈ 𝓝 (ContinuousLinearMap.id ℝ E) :=
    hdet_cont.preimage_mem_nhds (isOpen_Ioi.mem_nhds (by
      change (1 / 2 : ℝ) < (ContinuousLinearMap.id ℝ E).det
      rw [hdet_id]; norm_num))
  obtain ⟨r_det, hr_det_pos, hr_det⟩ := Metric.mem_nhds_iff.mp hdet_nhds
  let δ₀ : ℝ := min ((2 * L₁)⁻¹) (r_det / (2 * L₁))
  have hδ₀_pos : 0 < δ₀ := lt_min (by positivity) (by positivity)
  constructor
  · refine ⟨δ₀, hδ₀_pos, fun t ht ↦ ?_⟩
    let T : E → E := fun z ↦ z + t • w z
    let DT : E → (E →L[ℝ] E) := fun z ↦ ContinuousLinearMap.id ℝ E + t • fderiv ℝ w z
    have hT_fderiv (z : E) : HasFDerivAt T (DT z) z :=
      (hasFDerivAt_id z).add (((hw_c1.differentiable one_ne_zero z).hasFDerivAt).const_smul t)
    have htL : |t| * (L_w : ℝ) ≤ 1 / 2 := by
      have h1 : |t| < (2 * L₁)⁻¹ := ht.trans_le (min_le_left _ _)
      have h2 : |t| * (2 * L₁) < 1 := by
        rcases eq_or_lt_of_le (abs_nonneg t) with h0 | hpos
        · rw [← h0]; norm_num
        · have hinv : 2 * L₁ < |t|⁻¹ := (lt_inv_comm₀ hpos (by positivity)).mp h1
          calc |t| * (2 * L₁) < |t| * |t|⁻¹ := mul_lt_mul_of_pos_left hinv hpos
            _ = 1 := mul_inv_cancel₀ hpos.ne'
      have h3 : (L_w : ℝ) ≤ L₁ := le_max_left _ _
      nlinarith [abs_nonneg t]
    have hT_expand (z₁ z₂ : E) : (1 / 2 : ℝ) * ‖z₁ - z₂‖ ≤ ‖T z₁ - T z₂‖ := by
      have hdiff : z₁ - z₂ = (T z₁ - T z₂) - t • (w z₁ - w z₂) := by
        simp only [T]; module
      have hlip_z : ‖t • (w z₁ - w z₂)‖ ≤ (1 / 2 : ℝ) * ‖z₁ - z₂‖ := by
        rw [norm_smul, Real.norm_eq_abs]
        have hw12 : ‖w z₁ - w z₂‖ ≤ (L_w : ℝ) * ‖z₁ - z₂‖ := by
          simpa [dist_eq_norm] using hLw.dist_le_mul z₁ z₂
        calc |t| * ‖w z₁ - w z₂‖ ≤ |t| * ((L_w : ℝ) * ‖z₁ - z₂‖) :=
              mul_le_mul_of_nonneg_left hw12 (abs_nonneg t)
          _ = (|t| * (L_w : ℝ)) * ‖z₁ - z₂‖ := by ring
          _ ≤ (1 / 2 : ℝ) * ‖z₁ - z₂‖ :=
              mul_le_mul_of_nonneg_right htL (norm_nonneg _)
      have htri : ‖z₁ - z₂‖ ≤ ‖T z₁ - T z₂‖ + ‖t • (w z₁ - w z₂)‖ := by
        conv_lhs => rw [hdiff]
        exact norm_sub_le _ _
      linarith
    have hT_inj : Function.Injective T := fun z₁ z₂ heq ↦ by
      have h0 : (1 / 2 : ℝ) * ‖z₁ - z₂‖ ≤ 0 := by
        simpa [heq] using hT_expand z₁ z₂
      exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (by linarith) (norm_nonneg _)))
    have hT_surj : Function.Surjective T := fun y ↦ by
      let Φ : E → E := fun z ↦ y - t • w z
      have hcontr : ContractingWith (1 / 2 : ℝ≥0) Φ := by
        refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ ?_⟩
        simp only [Φ, dist_eq_norm]
        rw [show (y - t • w z₁) - (y - t • w z₂) = t • (w z₂ - w z₁) by module,
          norm_smul, Real.norm_eq_abs, norm_sub_rev (w z₂) (w z₁)]
        have hw12 : ‖w z₁ - w z₂‖ ≤ (L_w : ℝ) * ‖z₁ - z₂‖ := by
          simpa [dist_eq_norm] using hLw.dist_le_mul z₁ z₂
        have hhalf : ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 := by norm_num
        rw [hhalf]
        calc |t| * ‖w z₁ - w z₂‖ ≤ (|t| * (L_w : ℝ)) * ‖z₁ - z₂‖ := by
              nlinarith [abs_nonneg t]
          _ ≤ (1 / 2 : ℝ) * ‖z₁ - z₂‖ :=
              mul_le_mul_of_nonneg_right htL (norm_nonneg _)
      let z := ContractingWith.fixedPoint Φ hcontr
      have hfp : Φ z = z := ContractingWith.fixedPoint_isFixedPt hcontr
      have hz_eq : z = y - t • w z := hfp.symm
      exact ⟨z, by
        change z + t • w z = y
        conv_lhs => arg 1; rw [hz_eq]
        exact sub_add_cancel y (t • w z)⟩
    let S : E → E := Function.surjInv hT_surj
    have hTS (y : E) : T (S y) = y := Function.surjInv_eq hT_surj y
    have hST (z : E) : S (T z) = z := hT_inj (hTS (T z))
    have hS_lip : LipschitzWith 2 S := LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ by
      simp only [NNReal.coe_ofNat, dist_eq_norm]
      have hexp := hT_expand (S y₁) (S y₂)
      rw [hTS y₁, hTS y₂] at hexp
      linarith
    have hDT_pos (z : E) : 1 / 2 < (DT z).det := by
      refine hr_det ?_
      rw [Metric.mem_ball, dist_eq_norm]
      have hsub_id : DT z - ContinuousLinearMap.id ℝ E = t • fderiv ℝ w z := by
        dsimp [DT]; abel
      rw [hsub_id, norm_smul, Real.norm_eq_abs]
      have ht_r : |t| < r_det / (2 * L₁) := ht.trans_le (min_le_right _ _)
      have hmul : |t| * (2 * L₁) < r_det := (lt_div_iff₀ (by positivity)).mp ht_r
      nlinarith [hfd_bound z, abs_nonneg t]
    let q_t : E → ℝ := fun y ↦ q (S y) / (DT (S y)).det
    have hDT_cont : Continuous DT :=
      continuous_const.add ((hw_c1.continuous_fderiv one_ne_zero).const_smul t)
    have hqt_meas : Measurable q_t :=
      (hq_meas.comp hS_lip.continuous.measurable).div
        ((ContinuousLinearMap.continuous_det.comp hDT_cont).measurable.comp
          hS_lip.continuous.measurable)
    have hqt_nonneg (y : E) : 0 ≤ q_t y :=
      div_nonneg (hq_nonneg (S y)) (by linarith [hDT_pos (S y)])
    refine ⟨q_t, hqt_meas, hqt_nonneg, ?_, ?_⟩
    · have hT_meas : Measurable T := (continuous_id.add (hw_c1.continuous.const_smul t)).measurable
      ext B hB
      rw [Measure.map_apply hT_meas hB, withDensity_apply _ (hT_meas hB), withDensity_apply _ hB]
      have himg : T '' (T ⁻¹' B) = B := Set.image_preimage_eq B hT_surj
      conv_rhs => rw [← himg]
      rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume (hT_meas hB)
        (fun z _ ↦ (hT_fderiv z).hasFDerivWithinAt) hT_inj.injOn]
      refine setLIntegral_congr_fun (hT_meas hB) fun z _ ↦ ?_
      have hd_pos : 0 < (DT z).det := by linarith [hDT_pos z]
      rw [abs_of_pos hd_pos, show q_t (T z) = q z / (DT z).det by dsimp [q_t]; rw [hST z],
        ← ENNReal.ofReal_mul hd_pos.le, mul_div_cancel₀ _ hd_pos.ne']
    · have huniv : T '' (univ : Set E) = univ := Set.image_univ_of_surjective hT_surj
      rw [← setIntegral_univ, ← huniv,
        integral_image_eq_integral_abs_det_fderiv_smul volume MeasurableSet.univ
          (fun z _ ↦ (hT_fderiv z).hasFDerivWithinAt) hT_inj.injOn,
        setIntegral_univ]
      refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
      have hd_pos : 0 < (DT z).det := by linarith [hDT_pos z]
      have hqt_Tz : q_t (T z) = q z / (DT z).det := by dsimp [q_t]; rw [hST z]
      change |(DT z).det| • (√(q_t (T z)) - √(q (T z)) - t / 2 * g_w (T z) * √(q (T z))) ^ 2 = _
      rw [abs_of_pos hd_pos, smul_eq_mul, hqt_Tz]
      set d := (DT z).det
      set a := q z
      set b := q (T z)
      have hsd : √d ^ 2 = d := Real.sq_sqrt hd_pos.le
      have hsa : √d * √(a / d) = √a := by
        rw [← Real.sqrt_mul hd_pos.le, mul_div_cancel₀ _ hd_pos.ne']
      have hsb : √d * √b = √(b * d) := by
        rw [← Real.sqrt_mul hd_pos.le, mul_comm]
      have halg : d * (√(a / d) - √b - t / 2 * g_w (T z) * √b) ^ 2 =
          (√d * (√(a / d) - √b - t / 2 * g_w (T z) * √b)) ^ 2 := by
        rw [mul_pow, hsd]
      rw [halg]
      have hlin : √d * (√(a / d) - √b - t / 2 * g_w (T z) * √b) =
          √a - √(b * d) * (1 + t / 2 * g_w (T z)) := by
        calc √d * (√(a / d) - √b - t / 2 * g_w (T z) * √b)
            = (√d * √(a / d)) - (√d * √b) * (1 + t / 2 * g_w (T z)) := by ring
          _ = √a - √(b * d) * (1 + t / 2 * g_w (T z)) := by rw [hsa, hsb]
      rw [hlin]
  · let K : Set E := tsupport w
    have hK_cpt : IsCompact K := hw_cpt
    let R : ℝ → E → ℝ := fun t z ↦
      √(q z) - √(q (z + t • w z) * (ContinuousLinearMap.id ℝ E + t • fderiv ℝ w z).det) *
        (1 + (t / 2) * g_w (z + t • w z))
    have hR_notMem (t : ℝ) {z : E} (hz : z ∉ K) : R t z = 0 := by
      have hw0 : w z = 0 := image_eq_zero_of_notMem_tsupport hz
      have hfd0 : fderiv ℝ w z = 0 := fderiv_of_notMem_tsupport ℝ hz
      have hg0 : g_w z = 0 := by
        have hnot' : z ∉ tsupport (fun y ↦ q y • w y) :=
          fun hm ↦ hz (tsupport_smul_subset_right q w hm)
        simp [g_w, spatialDiv_eq_zero_of_notMem_tsupport hnot']
      simp [R, hw0, hfd0, hg0, hdet_id]
    rcases K.eq_empty_or_nonempty with hK_empty | hK_ne
    · have hzero : ∀ t : ℝ, t⁻¹ ^ 2 * ∫ z, (R t z) ^ 2 ∂volume = 0 := fun t ↦ by
        have hfn : (fun z ↦ (R t z) ^ 2) = 0 := by
          ext z
          have hz : z ∉ K := by simp [hK_empty]
          simp [hR_notMem t hz]
        simp [hfn]
      change Tendsto (fun t : ℝ ↦ t⁻¹ ^ 2 * ∫ z, (R t z) ^ 2 ∂volume) (𝓝[≠] 0) (𝓝 0)
      simp_rw [hzero]
      exact tendsto_const_nhds
    · obtain ⟨ε, hε_pos, hK'_sub⟩ := hK_cpt.exists_cthickening_subset_open hU hw_sub
      let K' : Set E := Metric.cthickening ε K
      have hK'_cpt : IsCompact K' := hK_cpt.cthickening
      have hK'_ne : K'.Nonempty := hK_ne.mono (Metric.self_subset_cthickening (E := K))
      obtain ⟨z_min, hz_min_mem, hz_min⟩ :=
        hK'_cpt.exists_isMinOn hK'_ne (hq_c1.continuousOn.mono hK'_sub)
      let m : ℝ := q z_min
      have hm_pos : 0 < m := hq_pos z_min (hK'_sub hz_min_mem)
      obtain ⟨z_max, hz_max_mem, hz_max⟩ :=
        hK'_cpt.exists_isMaxOn hK'_ne (hq_c1.continuousOn.mono hK'_sub)
      let M_q : ℝ := max (q z_max) 1
      have hMq_pos : 0 < M_q := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
      obtain ⟨χ, hχ_smooth, -, hχ_one, hχ_cpt, hχ_sub⟩ :=
        hK'_cpt.exists_contDiff_cutoff_eventuallyEq_one hU hK'_sub
      let q_cut : E → ℝ := fun y ↦ χ y * q y
      have hq_cut_c1 : ContDiff ℝ 1 q_cut := by
        simpa only [q_cut, smul_eq_mul] using
          hq_c1.contDiff_smul_of_tsupport_subset hU (hχ_smooth.of_le (by simp)).contDiffOn hχ_sub
      obtain ⟨L_q, hLq⟩ :=
        hq_cut_c1.lipschitzWith_of_hasCompactSupport hχ_cpt.mul_right one_ne_zero
      have hq_cut_eq {y : E} (hy : y ∈ K') : q_cut y = q y := by
        have h1 : χ y = 1 := (hχ_one y hy).self_of_nhds
        simp [q_cut, h1]
      obtain ⟨B_w0, hBw0⟩ := hw_c1.continuous.norm.bddAbove_range_of_hasCompactSupport hw_cpt.norm
      let B_w : ℝ := max B_w0 1
      have hBw_pos : 0 < B_w := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
      have hw_bound (z : E) : ‖w z‖ ≤ B_w := (hBw0 ⟨z, rfl⟩).trans (le_max_left _ _)
      obtain ⟨B_g0, hBg0⟩ := hg_cont.norm.bddAbove_range_of_hasCompactSupport hg_cpt.norm
      let B_g : ℝ := max B_g0 0
      have hBg_nonneg : 0 ≤ B_g := le_max_right _ _
      have hg_bound (y : E) : |g_w y| ≤ B_g := by
        have h1 : ‖g_w y‖ ≤ B_g0 := hBg0 ⟨y, rfl⟩
        rw [Real.norm_eq_abs] at h1
        exact h1.trans (le_max_left _ _)
      obtain ⟨C_det, hCdet_nonneg, hCdet⟩ := exists_abs_det_id_add_smul_sub_one_le (E := E) L₁
      let δ₁ : ℝ := min (min 1 (ε / (2 * B_w))) ((2 * (C_det + 1))⁻¹)
      have hδ₁_pos : 0 < δ₁ := lt_min (lt_min zero_lt_one (by positivity)) (by positivity)
      let C_num : ℝ := M_q * C_det + (L_q : ℝ) * B_w
      let C_tot : ℝ := C_num / √m + (1 / 2) * B_g * √(M_q * (1 + C_det))
      have hCtot_nonneg : 0 ≤ C_tot := by positivity
      have hbound_pt : ∀ t : ℝ, 0 < |t| → |t| < δ₁ → ∀ z : E,
          ‖(t⁻¹ * R t z) ^ 2‖ ≤ K.indicator (fun _ ↦ C_tot ^ 2) z := by
        intro t ht0 htδ z
        by_cases hz : z ∈ K
        · rw [Set.indicator_of_mem hz, Real.norm_of_nonneg (sq_nonneg _)]
          have ht1 : |t| ≤ 1 := (htδ.trans_le ((min_le_left _ _).trans (min_le_left _ _))).le
          have ht_eps : |t| ≤ ε / (2 * B_w) :=
            (htδ.trans_le ((min_le_left _ _).trans (min_le_right _ _))).le
          have ht_det : |t| < (2 * (C_det + 1))⁻¹ := htδ.trans_le (min_le_right _ _)
          have hz_K' : z ∈ K' := Metric.self_subset_cthickening K hz
          have hTz_K' : z + t • w z ∈ K' := by
            refine Metric.mem_cthickening_of_dist_le (z + t • w z) z ε K hz ?_
            rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
            have hmul : |t| * B_w ≤ ε / 2 := by
              have h := mul_le_mul_of_nonneg_right ht_eps hBw_pos.le
              have hsimp : ε / (2 * B_w) * B_w = ε / 2 := by field_simp [hBw_pos.ne']
              linarith
            calc |t| * ‖w z‖ ≤ |t| * B_w := mul_le_mul_of_nonneg_left (hw_bound z) (abs_nonneg t)
              _ ≤ ε / 2 := hmul
              _ ≤ ε := by linarith
          have hqz_ge : m ≤ q z := isMinOn_iff.mp hz_min z hz_K'
          have hqTz_le : q (z + t • w z) ≤ M_q :=
            (isMaxOn_iff.mp hz_max _ hTz_K').trans (le_max_left _ _)
          have hqTz_nonneg : 0 ≤ q (z + t • w z) := hq_nonneg _
          have hdet_sub : |(ContinuousLinearMap.id ℝ E + t • fderiv ℝ w z).det - 1| ≤
              C_det * |t| := hCdet (fderiv ℝ w z) (hfd_bound z) t ht1
          have hdet_pos : 0 ≤ (ContinuousLinearMap.id ℝ E + t • fderiv ℝ w z).det := by
            have hlt : C_det * |t| < 1 / 2 := by
              have h1 : |t| < (2 * (C_det + 1))⁻¹ := ht_det
              have h2 : 2 * (C_det + 1) < |t|⁻¹ := (lt_inv_comm₀ ht0 (by positivity)).mp h1
              have hmul : |t| * (2 * (C_det + 1)) < 1 := by
                calc |t| * (2 * (C_det + 1)) < |t| * |t|⁻¹ := mul_lt_mul_of_pos_left h2 ht0
                  _ = 1 := mul_inv_cancel₀ ht0.ne'
              nlinarith [abs_nonneg t]
            have hl := (abs_sub_le_iff.mp hdet_sub).2
            linarith
          have hdet_le : (ContinuousLinearMap.id ℝ E + t • fderiv ℝ w z).det ≤ 1 + C_det := by
            have hu := (abs_sub_le_iff.mp hdet_sub).1
            nlinarith [ht1]
          have hq_diff : |q (z + t • w z) - q z| ≤ (L_q : ℝ) * B_w * |t| := by
            rw [← hq_cut_eq hTz_K', ← hq_cut_eq hz_K']
            have hd := hLq.dist_le_mul (z + t • w z) z
            rw [Real.dist_eq, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs] at hd
            calc |q_cut (z + t • w z) - q_cut z|
                ≤ (L_q : ℝ) * (|t| * ‖w z‖) := hd
              _ ≤ (L_q : ℝ) * (|t| * B_w) :=
                  mul_le_mul_of_nonneg_left
                    (mul_le_mul_of_nonneg_left (hw_bound z) (abs_nonneg t)) L_q.coe_nonneg
              _ = (L_q : ℝ) * B_w * |t| := by ring
          set J := (ContinuousLinearMap.id ℝ E + t • fderiv ℝ w z).det
          have hprod_diff : |q (z + t • w z) * J - q z| ≤ C_num * |t| := by
            have hsplit : q (z + t • w z) * J - q z =
                q (z + t • w z) * (J - 1) + (q (z + t • w z) - q z) := by ring
            rw [hsplit]
            calc |q (z + t • w z) * (J - 1) + (q (z + t • w z) - q z)|
                ≤ |q (z + t • w z) * (J - 1)| + |q (z + t • w z) - q z| := abs_add_le _ _
              _ = q (z + t • w z) * |J - 1| + |q (z + t • w z) - q z| := by
                  rw [abs_mul, abs_of_nonneg hqTz_nonneg]
              _ ≤ M_q * (C_det * |t|) + (L_q : ℝ) * B_w * |t| :=
                  add_le_add (mul_le_mul hqTz_le hdet_sub (abs_nonneg _) hMq_pos.le) hq_diff
              _ = C_num * |t| := by dsimp [C_num]; ring
          have hsqrt_diff : |√(q (z + t • w z) * J) - √(q z)| ≤ (C_num / √m) * |t| := by
            calc |√(q (z + t • w z) * J) - √(q z)|
                ≤ |q (z + t • w z) * J - q z| / √m :=
                  abs_sqrt_sub_sqrt_le (mul_nonneg hqTz_nonneg hdet_pos) hm_pos hqz_ge
              _ ≤ (C_num * |t|) / √m :=
                  div_le_div_of_nonneg_right hprod_diff (Real.sqrt_nonneg m)
              _ = (C_num / √m) * |t| := by ring
          have htail : |(t / 2) * g_w (z + t • w z) * √(q (z + t • w z) * J)| ≤
              ((1 / 2) * B_g * √(M_q * (1 + C_det))) * |t| := by
            have hsq_le : √(q (z + t • w z) * J) ≤ √(M_q * (1 + C_det)) :=
              Real.sqrt_le_sqrt (mul_le_mul hqTz_le hdet_le hdet_pos hMq_pos.le)
            rw [abs_mul, abs_mul, abs_div, abs_of_pos (zero_lt_two : (0 : ℝ) < 2),
              abs_of_nonneg (Real.sqrt_nonneg _)]
            calc (|t| / 2) * |g_w (z + t • w z)| * √(q (z + t • w z) * J)
                ≤ (|t| / 2) * B_g * √(M_q * (1 + C_det)) :=
                  mul_le_mul (mul_le_mul_of_nonneg_left (hg_bound _) (by positivity))
                    hsq_le (Real.sqrt_nonneg _) (by positivity)
              _ = ((1 / 2) * B_g * √(M_q * (1 + C_det))) * |t| := by ring
          have hR_le : |R t z| ≤ C_tot * |t| := by
            have hR_eq : R t z = -(√(q (z + t • w z) * J) - √(q z) +
                (t / 2) * g_w (z + t • w z) * √(q (z + t • w z) * J)) := by
              dsimp [R, J]; ring
            rw [hR_eq, abs_neg]
            calc |√(q (z + t • w z) * J) - √(q z) +
                    (t / 2) * g_w (z + t • w z) * √(q (z + t • w z) * J)|
                ≤ |√(q (z + t • w z) * J) - √(q z)| +
                    |(t / 2) * g_w (z + t • w z) * √(q (z + t • w z) * J)| := abs_add_le _ _
              _ ≤ C_tot * |t| := by dsimp [C_tot]; linarith
          have hquot : |t⁻¹ * R t z| ≤ C_tot := by
            rw [abs_mul, abs_inv]
            calc |t|⁻¹ * |R t z| ≤ |t|⁻¹ * (C_tot * |t|) :=
                  mul_le_mul_of_nonneg_left hR_le (inv_nonneg.mpr (abs_nonneg t))
              _ = C_tot := by field_simp [ht0.ne']
          exact sq_le_sq.mpr (by rwa [abs_of_nonneg hCtot_nonneg])
        · rw [Set.indicator_of_notMem hz, hR_notMem t hz, mul_zero, zero_pow two_ne_zero, norm_zero]
      have hpt_lim (z : E) : Tendsto (fun t : ℝ ↦ (t⁻¹ * R t z) ^ 2) (𝓝[≠] 0) (𝓝 0) := by
        by_cases hz : z ∈ K
        · have hzU : z ∈ U := hw_sub hz
          have hqz_pos : 0 < q z := hq_pos z hzU
          have hq_diffAt : DifferentiableAt ℝ q z :=
            (hq_c1.differentiableOn one_ne_zero z hzU).differentiableAt (hU.mem_nhds hzU)
          have hw_diffAt : DifferentiableAt ℝ w z := hw_c1.differentiable one_ne_zero z
          have hline : HasDerivAt (fun t : ℝ ↦ z + t • w z) (w z) 0 := by
            simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (w z)).const_add z
          have hA_deriv : HasDerivAt (fun t : ℝ ↦ q (z + t • w z)) (inner ℝ (∇ q z) (w z)) 0 := by
            have hq0 : HasFDerivAt q (fderiv ℝ q z) (z + (0 : ℝ) • w z) := by
              rw [zero_smul, add_zero]
              exact hq_diffAt.hasFDerivAt
            have hf := hq0.comp_hasDerivAt 0 hline
            have hgrad : fderiv ℝ q z (w z) = inner ℝ (∇ q z) (w z) := by
              rw [gradient, InnerProductSpace.toDual_symm_apply]
            exact hgrad ▸ hf
          have hJ_deriv : HasDerivAt
              (fun t : ℝ ↦ (ContinuousLinearMap.id ℝ E + t • fderiv ℝ w z).det)
              (spatialDiv w z) 0 :=
            hasDerivAt_clm_det_id_add_smul (fderiv ℝ w z)
          have hAJ_deriv : HasDerivAt
              (fun t : ℝ ↦ q (z + t • w z) *
                (ContinuousLinearMap.id ℝ E + t • fderiv ℝ w z).det)
              (-q z * g_w z) 0 := by
            have hm := hA_deriv.mul hJ_deriv
            have hval : inner ℝ (∇ q z) (w z) *
                (ContinuousLinearMap.id ℝ E + (0 : ℝ) • fderiv ℝ w z).det +
                q (z + (0 : ℝ) • w z) * spatialDiv w z = -q z * g_w z := by
              simp only [zero_smul, add_zero, hdet_id, mul_one, g_w,
                spatialDiv_smul hq_diffAt hw_diffAt]
              field_simp [hqz_pos.ne']
            rwa [hval] at hm
          have hsqrt_deriv : HasDerivAt
              (fun t : ℝ ↦ √(q (z + t • w z) *
                (ContinuousLinearMap.id ℝ E + t • fderiv ℝ w z).det))
              (-(1 / 2) * √(q z) * g_w z) 0 := by
            have hs := hAJ_deriv.sqrt (by simp [hqz_pos.ne', hdet_id])
            have hval : (-q z * g_w z) / (2 * √(q (z + (0 : ℝ) • w z) *
                (ContinuousLinearMap.id ℝ E + (0 : ℝ) • fderiv ℝ w z).det)) =
                -(1 / 2) * √(q z) * g_w z := by
              simp only [zero_smul, add_zero, hdet_id, mul_one]
              have hsq : q z = √(q z) * √(q z) := (Real.mul_self_sqrt hqz_pos.le).symm
              have hne : √(q z) ≠ 0 := (Real.sqrt_pos.mpr hqz_pos).ne'
              calc (-q z * g_w z) / (2 * √(q z))
                  = (-(√(q z) * √(q z)) * g_w z) / (2 * √(q z)) := by rw [← hsq]
                _ = -(1 / 2) * √(q z) * g_w z := by field_simp [hne]
            rwa [hval] at hs
          have hlin_deriv : HasDerivAt
              (fun t : ℝ ↦ 1 + (t / 2) * g_w (z + t • w z)) ((1 / 2) * g_w z) 0 := by
            have hc : ContinuousAt (fun t : ℝ ↦ (1 / 2) * g_w (z + t • w z)) 0 := by
              have hc1 : Continuous (fun t : ℝ ↦ (1 / 2) * g_w (z + t • w z)) :=
                continuous_const.mul (hg_cont.comp (continuous_const.add
                  (continuous_id.smul continuous_const)))
              exact hc1.continuousAt
            have hm := (hasDerivAt_mul_continuousAt_zero hc).const_add 1
            simpa [mul_div_right_comm, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hm
          have hprod_deriv : HasDerivAt
              (fun t : ℝ ↦ √(q (z + t • w z) *
                (ContinuousLinearMap.id ℝ E + t • fderiv ℝ w z).det) *
                (1 + (t / 2) * g_w (z + t • w z))) 0 0 := by
            have hm := hsqrt_deriv.mul hlin_deriv
            have hval : (-(1 / 2) * √(q z) * g_w z) *
                (1 + ((0 : ℝ) / 2) * g_w (z + (0 : ℝ) • w z)) +
                √(q (z + (0 : ℝ) • w z) *
                  (ContinuousLinearMap.id ℝ E + (0 : ℝ) • fderiv ℝ w z).det) *
                ((1 / 2) * g_w z) = 0 := by
              simp only [zero_smul, add_zero, zero_div, zero_mul, hdet_id, mul_one]
              ring
            rwa [hval] at hm
          have hR_deriv : HasDerivAt (fun t : ℝ ↦ R t z) 0 0 := by
            simpa [R] using (hasDerivAt_const (0 : ℝ) √(q z)).fun_sub hprod_deriv
          have hslope : Tendsto (fun t : ℝ ↦ t⁻¹ * R t z) (𝓝[≠] 0) (𝓝 0) := by
            have hs := hasDerivAt_iff_tendsto_slope_zero.mp hR_deriv
            have hR0 : R 0 z = 0 := by simp [R, hdet_id]
            simpa [hR0, smul_eq_mul] using hs
          simpa using hslope.pow 2
        · have hpt_zero : (fun t : ℝ ↦ (t⁻¹ * R t z) ^ 2) = fun _ ↦ 0 := by
            ext t
            simp [hR_notMem t hz]
          rw [hpt_zero]
          exact tendsto_const_nhds
      have hdom_int : Integrable (K.indicator (fun _ : E ↦ C_tot ^ 2)) volume :=
        (integrableOn_const (hs := hK_cpt.measure_lt_top.ne)).integrable_indicator
          (isClosed_tsupport w).measurableSet
      have hmeas_F (t : ℝ) : AEStronglyMeasurable (fun z : E ↦ (t⁻¹ * R t z) ^ 2) volume := by
        have hT_m : Measurable (fun z : E ↦ z + t • w z) :=
          (continuous_id.add (hw_c1.continuous.const_smul t)).measurable
        have hDT_m : Measurable (fun z : E ↦
            (ContinuousLinearMap.id ℝ E + t • fderiv ℝ w z).det) :=
          ContinuousLinearMap.continuous_det.measurable.comp
            ((continuous_const.add
              ((hw_c1.continuous_fderiv one_ne_zero).const_smul t)).measurable)
        have hR_m : Measurable (R t) :=
          (Real.continuous_sqrt.measurable.comp hq_meas).sub
            ((Real.continuous_sqrt.measurable.comp ((hq_meas.comp hT_m).mul hDT_m)).mul
              (measurable_const.add (measurable_const.mul (hg_cont.measurable.comp hT_m))))
        exact ((measurable_const.mul hR_m).pow_const 2).aestronglyMeasurable
      have hlim_int : Tendsto (fun t : ℝ ↦ ∫ z, (t⁻¹ * R t z) ^ 2 ∂volume) (𝓝[≠] 0)
          (𝓝 (∫ _z : E, (0 : ℝ) ∂volume)) := by
        refine tendsto_integral_filter_of_dominated_convergence
          (K.indicator (fun _ ↦ C_tot ^ 2))
          (Eventually.of_forall hmeas_F) ?_ hdom_int (Eventually.of_forall hpt_lim)
        filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) hδ₁_pos),
          self_mem_nhdsWithin] with t ht_ball ht_ne
        rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht_ball
        exact Eventually.of_forall (hbound_pt t (abs_pos.mpr ht_ne) ht_ball)
      rw [integral_zero] at hlim_int
      have heq_int : (fun t : ℝ ↦ t⁻¹ ^ 2 * ∫ z, (R t z) ^ 2 ∂volume) =
          fun t : ℝ ↦ ∫ z, (t⁻¹ * R t z) ^ 2 ∂volume := by
        ext t
        rw [← integral_const_mul]
        congr 1 with z
        ring
      change Tendsto (fun t : ℝ ↦ t⁻¹ ^ 2 * ∫ z, (R t z) ^ 2 ∂volume) (𝓝[≠] 0) (𝓝 0)
      rw [heq_int]
      exact hlim_int

end SingleSpaceHelpers


end Papers.arxiv_2606_04276
