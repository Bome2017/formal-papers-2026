module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingdong Zhang, Xinze Li, Yize Jiang, Luan
   Yang, Minkai Xu, Junhong Liu, "Lyapunov Guidance: A Unified Framework for Stabilizing
   Generative Flows", arXiv:2607.14272 (v1), https://arxiv.org/abs/2607.14272. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Trace
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Papers.arxiv_2607_14272.Stability

import TauCeti.Analysis.Calculus.Gradient
import TauCeti.MeasureTheory.Integral.DivergenceTheorem.CompactSupport

/-!
# Weighted Divergence PDE and Orthogonal Control Decomposition (`arXiv:2607.14272v1`)

Formalization of the weighted divergence PDE characterization of exponentially reweighted
probability paths and the normal/tangential orthogonal control decomposition in Section IV-A and
Appendix B-B of Jingdong Zhang, Xinze Li, Yize Jiang, Luan Yang, Minkai Xu, and Junhong Liu,
*Lyapunov Guidance: A Unified Framework for Stabilizing Generative Flows* (`arXiv:2607.14272v1`).

## Main declarations

- **Spatial divergence and full-space divergence theorem**:
  - `divField`, `divField_def`, `divField_apply`, `divField_eq_sum`, `divField_add`,
    `divField_neg`, `divField_sub`, `divField_smul`, `integral_divField_eq_zero`: spatial
    divergence `\nabla \cdot v(x) = \mathrm{tr}(Dv(x))` on `EuclideanSpace ℝ (Fin d)` and zero
    global integral for `C¹` compactly supported vector fields via
    `MeasureTheory.integral_divergence_eq_zero`.
- **Reweighted probability path and weighted divergence PDE**:
  - `reweightedDensity`, `reweightedDensity_def`, `reweightedDensity_apply`,
    `hasDerivAt_reweightedDensity`, `divField_reweightedDensity_smul`: exponentially reweighted
    density `p'_t(x) = Z_t^{-1} e^{-J(x)} p_t(x)` and its time-derivative and spatial-divergence
    identities.
  - `reweighted_continuity_sub_weighted_divergence`, `weighted_divergence_iff`,
    `zero_integral_compatibility`: equivalence between `\partial_t p'_t + \nabla \cdot (p'_t (u_t +
    c_t)) = 0` and `\nabla \cdot (p'_t c_t) = p'_t (\langle \nabla J, u_t \rangle + \dot{Z}_t /
    Z_t)`, together with global zero-integral compatibility.
- **Orthogonal decomposition, affine potential rescaling, and nullspace perturbations**:
  - `normalControl`, `normalControl_def`, `normalControl_apply`,
    `normalControl_of_gradient_eq_zero`, `normalControl_of_gradient_ne_zero`,
    `inner_gradient_normalControl`: pointwise normal Lyapunov control `c_t^\perp(x)`.
  - `gradient_const_mul_add`, `isLocalLyapunovOn_const_mul_add_iff`: invariance of
    `IsLocalLyapunovOn` under positive affine rescalings `V(x) = k (J(x) + c_0)` (`k > 0`).
  - `orthogonal_decomposition_lyapunov_and_residual`,
    `guided_flow_equiv_weighted_div_and_lyapunov`,
    `guided_flow_equiv_weighted_div_and_lyapunov_affine`,
    `orthogonal_decomposition_equiv_weighted_div_and_lyapunov`,
    `nullspace_weighted_div_preserves_guidance_and_lyapunov`: weighted-divergence equivalence and
    normal/tangential decomposition theorems.

## Source correspondence

- `main.tex` (`arXiv:2607.14272v1`):
  - Section IV-A, Theorem 2 (`\label{main thm}`, lines 307–315):
    `reweightedDensity`, `weighted_divergence_iff`, `isLocalLyapunovOn_const_mul_add_iff`,
    `guided_flow_equiv_weighted_div_and_lyapunov`,
    `guided_flow_equiv_weighted_div_and_lyapunov_affine`.
  - Appendix B-B (`\label{proof main}`, `\eqref{eq1 in appen}`, `\eqref{eq:dt-ptprime}`,
    `\eqref{eq:div-ptprime-ut}`, `\eqref{eq:key-balance}`, `\eqref{eq appen proof 1}`,
    `\eqref{eq appen proof 2}`, lines 876–1031):
    `hasDerivAt_reweightedDensity`, `divField_reweightedDensity_smul`,
    `reweighted_continuity_sub_weighted_divergence`, `zero_integral_compatibility`,
    `normalControl`, `orthogonal_decomposition_lyapunov_and_residual`,
    `orthogonal_decomposition_equiv_weighted_div_and_lyapunov`,
    `nullspace_weighted_div_preserves_guidance_and_lyapunov`.

## Formalization notes

1. In Appendix B-B Step 2 (lines 971–978), `c_t^\perp` is defined with rate `\delta_t(\vx)` while
   the next display writes `-\gamma_t(\vx_t) V(\vx_t)`; `normalControl` and
   `orthogonal_decomposition_lyapunov_and_residual` use a single consistent rate function `\delta`.
2. Global zero-integral compatibility does not by itself imply solvability of the coupled
   weighted-divergence PDE under local tangency (`\langle \nabla V, c_t^\top \rangle = 0`) or local
   Lyapunov inequality constraints (for instance, for a stationary 1D Gaussian path with `u_t = 0`
   and `J(x) = V(x) = \frac{1}{2} x^2`; see `erratum_thm2_stationary_no_joint_control` in
   `Papers.arxiv_2607_14272.Errata` and `README.md#formalization-notes`). Accordingly,
   `orthogonal_decomposition_equiv_weighted_div_and_lyapunov` and
   `nullspace_weighted_div_preserves_guidance_and_lyapunov` state the tangential PDE conditions
   explicitly, while `gaussian_joint_lyapunov_guidance_witness` in
   `Papers.arxiv_2607_14272.LyapunovEquivalence` exhibits a concrete contracting Gaussian flow
   satisfying all conditions jointly.
-/

public section

noncomputable section

namespace Papers.arxiv_2607_14272

open Filter MeasureTheory Set Topology
open scoped Gradient InnerProductSpace

section Equivalence

/-- Spatial divergence `divField v x = tr(Dv(x))` of a vector field on
`EuclideanSpace ℝ (Fin d)`. -/
@[expose]
def divField {d : ℕ} (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) (fderiv ℝ v x)

/-- Definitional equation for `divField`. -/
lemma divField_def {d : ℕ} (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    divField v x = LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) (fderiv ℝ v x) := rfl

@[simp, grind =]
theorem divField_apply {d : ℕ} (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    divField v x = LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) (fderiv ℝ v x) := rfl

/-- Coordinate sum representation of `divField` along the standard orthonormal basis of
`EuclideanSpace ℝ (Fin d)`. -/
theorem divField_eq_sum {d : ℕ} (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    divField v x =
      ∑ i : Fin d, ⟪EuclideanSpace.single i (1 : ℝ),
        fderiv ℝ v x (EuclideanSpace.single i (1 : ℝ))⟫_ℝ := by
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  rw [divField_apply, LinearMap.trace_eq_matrix_trace ℝ b.toBasis]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    OrthonormalBasis.coe_toBasis]
  have hbi : b i = EuclideanSpace.single i (1 : ℝ) := by
    ext j; simp [b, EuclideanSpace.basisFun_apply]
  rw [hbi, EuclideanSpace.basisFun_repr, PiLp.inner_apply]; simp

/-- Additivity of `divField` for differentiable vector fields. -/
theorem divField_add {d : ℕ} {v w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} (hv : DifferentiableAt ℝ v x)
    (hw : DifferentiableAt ℝ w x) :
    divField (fun y ↦ v y + w y) x = divField v x + divField w x := by
  have hfd : fderiv ℝ (fun y ↦ v y + w y) x = fderiv ℝ v x + fderiv ℝ w x :=
    (hv.hasFDerivAt.add hw.hasFDerivAt).fderiv
  rw [divField_apply, divField_apply, divField_apply, hfd,
    ContinuousLinearMap.toLinearMap_add, map_add]

/-- Negation law for `divField`. -/
theorem divField_neg {d : ℕ} (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    divField (fun y ↦ -v y) x = -divField v x := by
  have hfd : fderiv ℝ (fun y ↦ -v y) x = -fderiv ℝ v x := by
    change fderiv ℝ (-v) x = -fderiv ℝ v x; exact fderiv_neg
  rw [divField_apply, divField_apply, hfd, ContinuousLinearMap.toLinearMap_neg, map_neg]

/-- Subtractivity of `divField` for differentiable vector fields. -/
theorem divField_sub {d : ℕ} {v w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} (hv : DifferentiableAt ℝ v x)
    (hw : DifferentiableAt ℝ w x) :
    divField (fun y ↦ v y - w y) x = divField v x - divField w x := by
  have hneg := divField_neg w x
  have hadd_div := divField_add (v := v) (w := fun z ↦ -w z) hv hw.neg
  have hadd : (fun y ↦ v y - w y) = fun y ↦ v y + (fun z ↦ -w z) y := by
    ext y; simp [sub_eq_add_neg]
  rw [hadd, hadd_div, hneg, sub_eq_add_neg]

/-- Product rule for `divField`: `div(f • v) = f * div(v) + ⟪∇ f, v⟫_ℝ`. -/
theorem divField_smul {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} (hf : DifferentiableAt ℝ f x)
    (hv : DifferentiableAt ℝ v x) :
    divField (fun y ↦ f y • v y) x = f x * divField v x + ⟪∇ f x, v x⟫_ℝ := by
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  have hfd : fderiv ℝ (fun y ↦ f y • v y) x =
      f x • fderiv ℝ v x + (fderiv ℝ f x).smulRight (v x) :=
    (hf.hasFDerivAt.smul hv.hasFDerivAt).fderiv
  rw [divField_eq_sum, divField_eq_sum, hfd]
  have hterm : ∀ i : Fin d,
      ⟪EuclideanSpace.single i (1 : ℝ),
        (f x • fderiv ℝ v x + (fderiv ℝ f x).smulRight (v x))
          (EuclideanSpace.single i (1 : ℝ))⟫_ℝ =
      f x * ⟪EuclideanSpace.single i (1 : ℝ),
        fderiv ℝ v x (EuclideanSpace.single i (1 : ℝ))⟫_ℝ +
      ⟪∇ f x, b i⟫_ℝ * ⟪b i, v x⟫_ℝ := fun i ↦ by
    have hbi : b i = EuclideanSpace.single i (1 : ℝ) := by
      ext j; simp [b, EuclideanSpace.basisFun_apply]
    have hip : ⟪∇ f x, b i⟫_ℝ = (fderiv ℝ f x) (b i) := by
      rw [← InnerProductSpace.toDual_apply_apply, toDual_gradient]
    rw [hip]
    simp only [add_apply, FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.smulRight_apply,
      inner_add_right, inner_smul_right, hbi]
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, b.sum_inner_mul_inner]

/-- Full-space divergence theorem on `EuclideanSpace ℝ (Fin d)` for `C¹` compactly supported
vector fields, bridging to `MeasureTheory.integral_divergence_eq_zero`. -/
theorem integral_divField_eq_zero {d : ℕ}
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hF : ContDiff ℝ 1 F) (hc : HasCompactSupport F) :
    Integrable (divField F) ∧ ∫ x, divField F x = 0 := by
  cases d with
  | zero =>
    have hzero : divField F = 0 := by
      ext x; rw [divField_eq_sum, Finset.univ_eq_empty, Finset.sum_empty]; rfl
    rw [hzero]
    exact ⟨integrable_zero _ _ _, @integral_zero (EuclideanSpace ℝ (Fin 0)) ℝ _ _ _ volume⟩
  | succ n =>
    let e : EuclideanSpace ℝ (Fin (n + 1)) ≃L[ℝ] (Fin (n + 1) → ℝ) :=
      EuclideanSpace.equiv (Fin (n + 1)) ℝ
    let f : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) := fun u ↦ e (F (e.symm u))
    have hf : ContDiff ℝ 1 f := e.contDiff.comp (hF.comp e.symm.contDiff)
    have hfc : HasCompactSupport f := by
      change HasCompactSupport ((e ∘ F) ∘ e.toHomeomorph.symm)
      exact (hc.comp_left (map_zero e)).comp_homeomorph e.toHomeomorph.symm
    obtain ⟨hfi, hfz⟩ := MeasureTheory.integral_divergence_eq_zero hf hfc
    have hdiv_eq : ∀ u : Fin (n + 1) → ℝ,
        (∑ j : Fin (n + 1), fderiv ℝ f u (Pi.single j 1) j) = divField F (e.symm u) := by
      intro u
      rw [divField_eq_sum]
      have hfd : DifferentiableAt ℝ f u := hf.differentiable one_ne_zero u
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      let pj : (Fin (n + 1) → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj j
      have hproj := pj.hasFDerivAt.comp u hfd.hasFDerivAt
      let qj : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ := EuclideanSpace.proj j
      have hFj := (qj.contDiff.comp hF).differentiable one_ne_zero (e.symm u)
      have happ := DFunLike.congr_fun
        (hproj.unique (hFj.hasFDerivAt.comp u e.symm.hasFDerivAt)) (Pi.single j 1)
      have hsingle : e.symm (Pi.single j 1) = EuclideanSpace.single j 1 := by ext k; simp [e]
      have hcomp_qj : fderiv ℝ (qj ∘ F) (e.symm u) =
          qj.comp (fderiv ℝ F (e.symm u)) :=
        (qj.hasFDerivAt.comp (e.symm u)
          (hF.differentiable one_ne_zero (e.symm u)).hasFDerivAt).fderiv
      rw [hcomp_qj] at happ
      have hinner : ⟪EuclideanSpace.single j (1 : ℝ),
          fderiv ℝ F (e.symm u) (EuclideanSpace.single j (1 : ℝ))⟫_ℝ =
          qj (fderiv ℝ F (e.symm u) (EuclideanSpace.single j (1 : ℝ))) := by
        rw [PiLp.inner_apply]; simp [qj]
      rw [hinner]
      simpa [pj, Function.comp_def, ContinuousLinearMap.comp_apply, hsingle] using happ
    let me : (Fin (n + 1) → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin (n + 1)) :=
      MeasurableEquiv.toLp 2 (Fin (n + 1) → ℝ)
    have hmp : MeasurePreserving me volume volume :=
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (n + 1))).symm
    have hme_eq : ∀ u : Fin (n + 1) → ℝ, me u = e.symm u := fun _ ↦ rfl
    refine ⟨?_, ?_⟩
    · rw [← hmp.integrable_comp_emb me.measurableEmbedding]
      exact hfi.congr (ae_of_all _ fun u ↦ by simp only [Function.comp_apply, hme_eq, hdiv_eq])
    · rw [← hmp.integral_comp me.measurableEmbedding]
      simpa only [Function.comp_def, hme_eq, ← hdiv_eq] using hfz

/-- Exponentially reweighted conditional probability path
`p'_t(x) = (Z t)⁻¹ * exp (-J x) * p t x`. -/
@[expose]
def reweightedDensity {F : Type*} (p : ℝ → F → ℝ) (J : F → ℝ) (Z : ℝ → ℝ)
    (t : ℝ) (x : F) : ℝ :=
  (Z t)⁻¹ * Real.exp (-J x) * p t x

/-- Definitional equation for `reweightedDensity`. -/
lemma reweightedDensity_def {F : Type*} (p : ℝ → F → ℝ) (J : F → ℝ) (Z : ℝ → ℝ)
    (t : ℝ) (x : F) :
    reweightedDensity p J Z t x = (Z t)⁻¹ * Real.exp (-J x) * p t x := rfl

@[simp, grind =]
theorem reweightedDensity_apply {F : Type*} (p : ℝ → F → ℝ) (J : F → ℝ) (Z : ℝ → ℝ)
    (t : ℝ) (x : F) :
    reweightedDensity p J Z t x = (Z t)⁻¹ * Real.exp (-J x) * p t x := rfl

private lemma differentiableAt_reweighted_smul {d : ℕ}
    {p : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {J : EuclideanSpace ℝ (Fin d) → ℝ}
    {Z : ℝ → ℝ} {v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {t : ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hJ : DifferentiableAt ℝ J x) (hp : DifferentiableAt ℝ (p t) x)
    (hv : DifferentiableAt ℝ v x) :
    DifferentiableAt ℝ (fun y ↦ reweightedDensity p J Z t y • v y) x :=
  ((hJ.neg.exp.const_mul (Z t)⁻¹).mul hp).smul hv

/-- Time derivative of `reweightedDensity p J Z` at `(t, x)`. -/
theorem hasDerivAt_reweightedDensity {F : Type*} {p : ℝ → F → ℝ} {J : F → ℝ} {Z : ℝ → ℝ}
    {t Z' p_t : ℝ} {x : F} (hZ : Z t ≠ 0) (hZd : HasDerivAt Z Z' t)
    (hpd : HasDerivAt (fun s ↦ p s x) p_t t) :
    HasDerivAt (fun s ↦ reweightedDensity p J Z s x)
      ((Z t)⁻¹ * Real.exp (-J x) * p_t - (Z' / Z t) * reweightedDensity p J Z t x) t := by
  refine ((hZd.inv hZ).mul (hpd.const_mul (Real.exp (-J x)))).congr_of_eventuallyEq
    (Eventually.of_forall fun s ↦ by simp [reweightedDensity_apply, mul_assoc]) |>.congr_deriv ?_
  simp only [reweightedDensity_apply, Pi.inv_apply]; field_simp [hZ]; ring

/-- Spatial divergence of `reweightedDensity p J Z t y • u t y`. -/
theorem divField_reweightedDensity_smul {d : ℕ}
    {p : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {J : EuclideanSpace ℝ (Fin d) → ℝ}
    {Z : ℝ → ℝ} {u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {t : ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hJ : DifferentiableAt ℝ J x) (hp : DifferentiableAt ℝ (p t) x)
    (hu : DifferentiableAt ℝ (u t) x) :
    divField (fun y ↦ reweightedDensity p J Z t y • u t y) x =
      (Z t)⁻¹ * Real.exp (-J x) * divField (fun y ↦ p t y • u t y) x -
        reweightedDensity p J Z t x * ⟪∇ J x, u t x⟫_ℝ := by
  let w : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ (Z t)⁻¹ * Real.exp (-J y)
  have hw_diff : DifferentiableAt ℝ w x := (hJ.neg.exp).const_mul (Z t)⁻¹
  have hw_grad : HasGradientAt w ((-(Z t)⁻¹ * Real.exp (-J x)) • ∇ J x) x := by
    have h1 : HasDerivAt (fun r : ℝ ↦ (Z t)⁻¹ * Real.exp (-r))
        ((Z t)⁻¹ * (-Real.exp (-J x))) (J x) := by
      simpa [mul_comm] using ((hasDerivAt_id (J x)).neg.exp).const_mul (Z t)⁻¹
    rw [hasGradientAt_iff_hasFDerivAt]
    refine (h1.comp_hasGradientAt hJ.hasGradientAt).hasFDerivAt.congr_fderiv ?_
    ext v; simp only [InnerProductSpace.toDual_apply_apply, real_inner_smul_left]; ring
  have hprod := divField_smul (f := w) (v := fun z ↦ p t z • u t z) hw_diff (hp.smul hu)
  have heq : (fun y ↦ reweightedDensity p J Z t y • u t y) =
      fun y ↦ w y • (fun z ↦ p t z • u t z) y := funext fun y ↦ by
    simp [w, reweightedDensity_apply, mul_smul]
  rw [heq, hprod, hw_grad.gradient]
  simp only [w, reweightedDensity_apply, real_inner_smul_left, real_inner_smul_right]; ring

/-- Pointwise normal control `c_t^⊥(x) = -((⟪∇ V x, u t x⟫_ℝ + δ t x * V x) / ‖∇ V x‖ ^ 2) • ∇ V x`
(with `0` at critical points `∇ V x = 0`). -/
def normalControl {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (u : ℝ → F → F) (V : F → ℝ) (δ : ℝ → F → ℝ) (t : ℝ) (x : F) : F :=
  let _ := Classical.propDecidable (∇ V x = 0)
  if ∇ V x = 0 then 0
  else -((⟪∇ V x, u t x⟫_ℝ + δ t x * V x) / ‖∇ V x‖ ^ 2) • ∇ V x

/-- Definitional equation for `normalControl`. -/
lemma normalControl_def {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (u : ℝ → F → F) (V : F → ℝ) (δ : ℝ → F → ℝ) (t : ℝ) (x : F) :
    normalControl u V δ t x =
      let _ := Classical.propDecidable (∇ V x = 0)
      if ∇ V x = 0 then 0
      else -((⟪∇ V x, u t x⟫_ℝ + δ t x * V x) / ‖∇ V x‖ ^ 2) • ∇ V x := by
  rfl

@[simp, grind =]
theorem normalControl_apply {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] (u : ℝ → F → F) (V : F → ℝ) (δ : ℝ → F → ℝ) (t : ℝ) (x : F) :
    normalControl u V δ t x =
      let _ := Classical.propDecidable (∇ V x = 0)
      if ∇ V x = 0 then 0
      else -((⟪∇ V x, u t x⟫_ℝ + δ t x * V x) / ‖∇ V x‖ ^ 2) • ∇ V x := by
  rfl

/-- `normalControl` vanishes at critical points `∇ V x = 0`. -/
theorem normalControl_of_gradient_eq_zero {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [CompleteSpace F] {u : ℝ → F → F} {V : F → ℝ}
    {δ : ℝ → F → ℝ} {t : ℝ} {x : F} (h : ∇ V x = 0) :
    normalControl u V δ t x = 0 := by
  classical
  simp [normalControl_apply, h]

/-- Formula for `normalControl` away from critical points. -/
theorem normalControl_of_gradient_ne_zero {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [CompleteSpace F] {u : ℝ → F → F} {V : F → ℝ}
    {δ : ℝ → F → ℝ} {t : ℝ} {x : F} (h : ∇ V x ≠ 0) :
    normalControl u V δ t x = -((⟪∇ V x, u t x⟫_ℝ + δ t x * V x) / ‖∇ V x‖ ^ 2) • ∇ V x := by
  classical
  simp [normalControl_apply, h]

/-- Directional inner product of `∇ V x` with `normalControl` away from critical points. -/
theorem inner_gradient_normalControl {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [CompleteSpace F] {u : ℝ → F → F} {V : F → ℝ}
    {δ : ℝ → F → ℝ} {t : ℝ} {x : F} (h : ∇ V x ≠ 0) :
    ⟪∇ V x, normalControl u V δ t x⟫_ℝ = -(⟪∇ V x, u t x⟫_ℝ + δ t x * V x) := by
  rw [normalControl_of_gradient_ne_zero h, inner_smul_right, real_inner_self_eq_norm_sq]
  have hnorm : ‖∇ V x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr h)
  field_simp [hnorm]

/-- Gradient of an affine rescaling `fun y ↦ k * (J y + c₀)`. -/
theorem gradient_const_mul_add {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] (J : F → ℝ) (k c₀ : ℝ) (x : F) :
    ∇ (fun y ↦ k * (J y + c₀)) x = k • ∇ J x := by
  rcases eq_or_ne k 0 with rfl | hk
  · have hzero : (fun y : F ↦ (0 : ℝ) * (J y + c₀)) = fun _ ↦ 0 := by ext y; simp
    rw [hzero, zero_smul, (hasGradientAt_const x (0 : ℝ)).gradient]
  · by_cases hJ : DifferentiableAt ℝ J x
    · have hf := (hJ.hasFDerivAt.add_const c₀).const_mul k
      change (InnerProductSpace.toDual ℝ F).symm (fderiv ℝ (fun y ↦ k * (J y + c₀)) x) =
        k • (InnerProductSpace.toDual ℝ F).symm (fderiv ℝ J x)
      rw [hf.fderiv, map_smul]
    · have hnd : ¬ DifferentiableAt ℝ (fun y ↦ k * (J y + c₀)) x := fun h ↦
        hJ (((h.const_mul k⁻¹).sub_const c₀).congr_of_eventuallyEq
          (Eventually.of_forall fun y ↦ by field_simp [hk]; ring))
      rw [gradient_eq_zero_of_not_differentiableAt hnd,
        gradient_eq_zero_of_not_differentiableAt hJ, smul_zero]

/-- Positive affine rescaling invariance of `IsLocalLyapunovOn`: for any `k > 0` and constant
offset `c₀ : ℝ`, `fun x ↦ k * (J x + c₀)` satisfies `IsLocalLyapunovOn` with rate `δ` if and only
if `J` does. -/
theorem isLocalLyapunovOn_const_mul_add_iff {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [CompleteSpace F] {u c : ℝ → F → F} {J : F → ℝ}
    {xStar : F} {U : Set F} {δ k c₀ : ℝ} (hk : 0 < k) :
    IsLocalLyapunovOn u c (fun x ↦ k * (J x + c₀)) xStar U δ ↔
      IsLocalLyapunovOn u c J xStar U δ := by
  simp only [isLocalLyapunovOn_iff, gradient_const_mul_add, real_inner_smul_left]
  refine forall₂_congr fun t x ↦ imp_congr_right fun _ ↦ ?_
  have hrhs : -δ * (k * (J x + c₀) - k * (J xStar + c₀)) = k * (-δ * (J x - J xStar)) := by ring
  rw [hrhs, mul_le_mul_iff_right₀ hk]

/-- Exact PDE residual identity: when `∂_t p + div(p u) = 0`, the continuity equation residual of
`p' = reweightedDensity p J Z` along `u + c` equals `div(p' c) - p' (⟪∇ J, u⟫ + Z' / Z)`. -/
theorem reweighted_continuity_sub_weighted_divergence {d : ℕ}
    {p : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {J : EuclideanSpace ℝ (Fin d) → ℝ}
    {Z : ℝ → ℝ} {u c : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {t : ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hZ_pos : 0 < Z t) (hZ_diff : DifferentiableAt ℝ Z t)
    (hp_t : DifferentiableAt ℝ (fun s ↦ p s x) t)
    (hJ_x : DifferentiableAt ℝ J x) (hp_x : DifferentiableAt ℝ (p t) x)
    (hu_x : DifferentiableAt ℝ (u t) x) (hc_x : DifferentiableAt ℝ (c t) x)
    (hbase : deriv (fun s ↦ p s x) t + divField (fun y ↦ p t y • u t y) x = 0) :
    deriv (fun s ↦ reweightedDensity p J Z s x) t +
        divField (fun y ↦ reweightedDensity p J Z t y • (u t y + c t y)) x =
      divField (fun y ↦ reweightedDensity p J Z t y • c t y) x -
        reweightedDensity p J Z t x * (⟪∇ J x, u t x⟫_ℝ + deriv Z t / Z t) := by
  have hdt := (hasDerivAt_reweightedDensity (J := J) hZ_pos.ne' hZ_diff.hasDerivAt
    hp_t.hasDerivAt).deriv
  have hadd := divField_add (v := fun y ↦ reweightedDensity p J Z t y • u t y)
    (w := fun y ↦ reweightedDensity p J Z t y • c t y)
    (differentiableAt_reweighted_smul hJ_x hp_x hu_x)
    (differentiableAt_reweighted_smul hJ_x hp_x hc_x)
  have hsplit : (fun y ↦ reweightedDensity p J Z t y • (u t y + c t y)) =
      fun y ↦ reweightedDensity p J Z t y • u t y + reweightedDensity p J Z t y • c t y :=
    funext fun y ↦ smul_add _ _ _
  rw [hdt, hsplit, hadd, divField_reweightedDensity_smul hJ_x hp_x hu_x,
    eq_neg_of_add_eq_zero_left hbase]
  ring

/-- **Weighted divergence equivalence**: for smooth densities `p` and positive `Z` (`0 < Z t`)
solving the base continuity equation `∂_t p + div(p u) = 0`, the reweighted density
`p' = reweightedDensity p J Z` solves `∂_t p' + div(p' (u + c)) = 0` if and only if `c` solves the
weighted divergence PDE `div(p' c) = p' (⟪∇ J, u⟫ + Z' / Z)`. -/
theorem weighted_divergence_iff {d : ℕ}
    {p : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {J : EuclideanSpace ℝ (Fin d) → ℝ}
    {Z : ℝ → ℝ} {u c : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {t : ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hZ_pos : 0 < Z t) (hZ_diff : DifferentiableAt ℝ Z t)
    (hp_t : DifferentiableAt ℝ (fun s ↦ p s x) t)
    (hJ_x : DifferentiableAt ℝ J x) (hp_x : DifferentiableAt ℝ (p t) x)
    (hu_x : DifferentiableAt ℝ (u t) x) (hc_x : DifferentiableAt ℝ (c t) x)
    (hbase : deriv (fun s ↦ p s x) t + divField (fun y ↦ p t y • u t y) x = 0) :
    deriv (fun s ↦ reweightedDensity p J Z s x) t +
        divField (fun y ↦ reweightedDensity p J Z t y • (u t y + c t y)) x = 0 ↔
      divField (fun y ↦ reweightedDensity p J Z t y • c t y) x =
        reweightedDensity p J Z t x * (⟪∇ J x, u t x⟫_ℝ + deriv Z t / Z t) := by
  rw [reweighted_continuity_sub_weighted_divergence hZ_pos hZ_diff hp_t hJ_x hp_x hu_x hc_x hbase,
    sub_eq_zero]

private lemma integrable_reweighted_ip {d : ℕ}
    {p : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {J : EuclideanSpace ℝ (Fin d) → ℝ}
    {Z : ℝ → ℝ} {u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (t : ℝ) (hJ : Differentiable ℝ J) (hp : Differentiable ℝ (p t)) (hu : Differentiable ℝ (u t))
    (hF_c1 : ContDiff ℝ 1 (fun y ↦ (Real.exp (-J y) * p t y) • u t y))
    (hF_supp : HasCompactSupport (fun y ↦ (Real.exp (-J y) * p t y) • u t y))
    (hint_div : Integrable (fun x ↦ Real.exp (-J x) * divField (fun y ↦ p t y • u t y) x)) :
    Integrable (fun x ↦ reweightedDensity p J Z t x * ⟪∇ J x, u t x⟫_ℝ) ∧
      (∀ x, Real.exp (-J x) * p t x * ⟪∇ J x, u t x⟫_ℝ =
        Real.exp (-J x) * divField (fun y ↦ p t y • u t y) x -
          divField (fun y ↦ (Real.exp (-J y) * p t y) • u t y) x) := by
  obtain ⟨hF_int, _⟩ := integral_divField_eq_zero hF_c1 hF_supp
  have h_prod : ∀ x, Real.exp (-J x) * p t x * ⟪∇ J x, u t x⟫_ℝ =
      Real.exp (-J x) * divField (fun y ↦ p t y • u t y) x -
        divField (fun y ↦ (Real.exp (-J y) * p t y) • u t y) x := fun x ↦ by
    have hexp_grad : HasGradientAt (fun y ↦ Real.exp (-J y)) (-Real.exp (-J x) • ∇ J x) x := by
      have h1 : HasDerivAt (fun r : ℝ ↦ Real.exp (-r)) (-Real.exp (-J x)) (J x) := by
        simpa using (hasDerivAt_id (J x)).neg.exp
      exact h1.comp_hasGradientAt (hJ x).hasGradientAt
    have hsm := divField_smul (f := fun y ↦ Real.exp (-J y)) (v := fun z ↦ p t z • u t z)
      (hJ x).neg.exp ((hp x).smul (hu x))
    have hF_eq : (fun y ↦ (Real.exp (-J y) * p t y) • u t y) =
        fun y ↦ Real.exp (-J y) • (fun z ↦ p t z • u t z) y :=
      funext fun y ↦ mul_smul _ _ _
    rw [hF_eq, hsm, hexp_grad.gradient]
    simp only [real_inner_smul_left, real_inner_smul_right]; ring
  refine ⟨?_, h_prod⟩
  have heq : (fun x ↦ reweightedDensity p J Z t x * ⟪∇ J x, u t x⟫_ℝ) =
      fun x ↦ (Z t)⁻¹ * (Real.exp (-J x) * divField (fun y ↦ p t y • u t y) x -
        divField (fun y ↦ (Real.exp (-J y) * p t y) • u t y) x) := by
    ext x; rw [← h_prod x]; simp [reweightedDensity_apply, mul_assoc]
  rw [heq]; exact (hint_div.sub hF_int).const_mul (Z t)⁻¹

/-- **Global zero-integral compatibility condition**: via
`MeasureTheory.integral_divergence_eq_zero`, when `Z t = ∫ x, Real.exp (-J x) * p t x > 0`,
`Z_t t = -∫ x, Real.exp (-J x) * divField (fun y ↦ p t y • u t y) x`, and
`y ↦ (Real.exp (-J y) * p t y) • u t y` is `C¹` and compactly supported, we have
`Z_t t / Z t = -∫ x, reweightedDensity p J Z t x * ⟪∇ J x, u t x⟫_ℝ` and
`∫ x, reweightedDensity p J Z t x * (⟪∇ J x, u t x⟫_ℝ + Z_t t / Z t) = 0`. -/
theorem zero_integral_compatibility {d : ℕ}
    {p : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {J : EuclideanSpace ℝ (Fin d) → ℝ}
    {Z Z_t : ℝ → ℝ} {u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {t : ℝ}
    (hJ : Differentiable ℝ J) (hp : Differentiable ℝ (p t)) (hu : Differentiable ℝ (u t))
    (hF_c1 : ContDiff ℝ 1 (fun y ↦ (Real.exp (-J y) * p t y) • u t y))
    (hF_supp : HasCompactSupport (fun y ↦ (Real.exp (-J y) * p t y) • u t y))
    (hint_Z : Integrable (fun x ↦ Real.exp (-J x) * p t x))
    (hint_div : Integrable (fun x ↦ Real.exp (-J x) * divField (fun y ↦ p t y • u t y) x))
    (hZ_eq : Z t = ∫ x, Real.exp (-J x) * p t x) (hZ_pos : 0 < Z t)
    (hZt_eq : Z_t t = -∫ x, Real.exp (-J x) * divField (fun y ↦ p t y • u t y) x) :
    Z_t t / Z t = -∫ x, reweightedDensity p J Z t x * ⟪∇ J x, u t x⟫_ℝ ∧
      ∫ x, reweightedDensity p J Z t x * (⟪∇ J x, u t x⟫_ℝ + Z_t t / Z t) = 0 := by
  obtain ⟨hF_int, hF_zero⟩ := integral_divField_eq_zero hF_c1 hF_supp
  obtain ⟨hint_ip, h_prod⟩ := integrable_reweighted_ip (Z := Z) t hJ hp hu hF_c1 hF_supp hint_div
  have h_int_unnorm : ∫ x, Real.exp (-J x) * p t x * ⟪∇ J x, u t x⟫_ℝ = -Z_t t := by
    rw [funext h_prod, integral_sub hint_div hF_int, hF_zero, sub_zero, hZt_eq, neg_neg]
  have h_first : Z_t t / Z t = -∫ x, reweightedDensity p J Z t x * ⟪∇ J x, u t x⟫_ℝ := by
    have heq : (fun x ↦ reweightedDensity p J Z t x * ⟪∇ J x, u t x⟫_ℝ) =
        fun x ↦ (Z t)⁻¹ * (Real.exp (-J x) * p t x * ⟪∇ J x, u t x⟫_ℝ) := by
      ext x; simp [reweightedDensity_apply, mul_assoc]
    rw [heq, integral_const_mul, h_int_unnorm]; ring
  refine ⟨h_first, ?_⟩
  have hint_p' : Integrable (reweightedDensity p J Z t) := by
    have heq : reweightedDensity p J Z t = fun x ↦ (Z t)⁻¹ * (Real.exp (-J x) * p t x) := by
      ext x; simp [reweightedDensity_apply, mul_assoc]
    rw [heq]; exact hint_Z.const_mul (Z t)⁻¹
  have heq_sum : (fun x ↦ reweightedDensity p J Z t x * (⟪∇ J x, u t x⟫_ℝ + Z_t t / Z t)) =
      fun x ↦ reweightedDensity p J Z t x * ⟪∇ J x, u t x⟫_ℝ +
        reweightedDensity p J Z t x * (Z_t t / Z t) := by ext x; ring
  have h_int_p' : ∫ x, reweightedDensity p J Z t x = 1 := by
    have heq : reweightedDensity p J Z t = fun x ↦ (Z t)⁻¹ * (Real.exp (-J x) * p t x) := by
      ext x; simp [reweightedDensity_apply, mul_assoc]
    rw [heq, integral_const_mul, ← hZ_eq, inv_mul_cancel₀ hZ_pos.ne']
  rw [heq_sum, integral_add hint_ip (hint_p'.mul_const _), integral_mul_const, h_int_p', one_mul,
    h_first]
  exact add_neg_cancel _

/-- **Orthogonal decomposition: pointwise Lyapunov identity and global residual compatibility**:
for `c = normalControl u V δ + c_top` with `⟪∇ V x, c_top t x⟫_ℝ = 0`, we have
`⟪∇ V x, u t x + c t x⟫_ℝ = -δ t x * V x` wherever `∇ V x ≠ 0`; moreover, when
`y ↦ reweightedDensity p J Z t y • normalControl u V δ t y` is `C¹` and compactly supported, the
residual divergence `p' (⟪∇ J, u⟫ + Z_t / Z) - div(p' normalControl)` has global integral `0`. -/
theorem orthogonal_decomposition_lyapunov_and_residual {d : ℕ}
    {p : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {J V : EuclideanSpace ℝ (Fin d) → ℝ}
    {Z Z_t : ℝ → ℝ} {u c_top : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {δ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {t : ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (h_orth : ⟪∇ V x, c_top t x⟫_ℝ = 0) (hgrad : ∇ V x ≠ 0)
    (hJ : Differentiable ℝ J) (hp : Differentiable ℝ (p t)) (hu : Differentiable ℝ (u t))
    (hF_c1 : ContDiff ℝ 1 (fun y ↦ (Real.exp (-J y) * p t y) • u t y))
    (hF_supp : HasCompactSupport (fun y ↦ (Real.exp (-J y) * p t y) • u t y))
    (hN_c1 : ContDiff ℝ 1 (fun y ↦ reweightedDensity p J Z t y • normalControl u V δ t y))
    (hN_supp : HasCompactSupport (fun y ↦ reweightedDensity p J Z t y • normalControl u V δ t y))
    (hint_Z : Integrable (fun y ↦ Real.exp (-J y) * p t y))
    (hint_div : Integrable (fun y ↦ Real.exp (-J y) * divField (fun z ↦ p t z • u t z) y))
    (hZ_eq : Z t = ∫ y, Real.exp (-J y) * p t y) (hZ_pos : 0 < Z t)
    (hZt_eq : Z_t t = -∫ y, Real.exp (-J y) * divField (fun z ↦ p t z • u t z) y) :
    ⟪∇ V x, u t x + (normalControl u V δ t x + c_top t x)⟫_ℝ = -δ t x * V x ∧
      ∫ y, (reweightedDensity p J Z t y * (⟪∇ J y, u t y⟫_ℝ + Z_t t / Z t) -
        divField (fun z ↦ reweightedDensity p J Z t z • normalControl u V δ t z) y) = 0 := by
  refine ⟨?_, ?_⟩
  · rw [inner_add_right, inner_add_right, inner_gradient_normalControl hgrad, h_orth]; ring
  · have hcompat := zero_integral_compatibility hJ hp hu hF_c1 hF_supp hint_Z hint_div
      hZ_eq hZ_pos hZt_eq
    obtain ⟨hN_int, hN_zero⟩ := integral_divField_eq_zero hN_c1 hN_supp
    obtain ⟨hint_ip, _⟩ := integrable_reweighted_ip (Z := Z) t hJ hp hu hF_c1 hF_supp hint_div
    have hint_p' : Integrable (reweightedDensity p J Z t) := by
      have heq : reweightedDensity p J Z t = fun y ↦ (Z t)⁻¹ * (Real.exp (-J y) * p t y) := by
        ext y; simp [reweightedDensity_apply, mul_assoc]
      rw [heq]; exact hint_Z.const_mul (Z t)⁻¹
    have hint_lhs : Integrable
        (fun y ↦ reweightedDensity p J Z t y * (⟪∇ J y, u t y⟫_ℝ + Z_t t / Z t)) := by
      have heq : (fun y ↦ reweightedDensity p J Z t y * (⟪∇ J y, u t y⟫_ℝ + Z_t t / Z t)) =
          fun y ↦ reweightedDensity p J Z t y * ⟪∇ J y, u t y⟫_ℝ +
            reweightedDensity p J Z t y * (Z_t t / Z t) := by ext y; ring
      rw [heq]; exact hint_ip.add (hint_p'.mul_const _)
    rw [integral_sub hint_lhs hN_int, hcompat.2, hN_zero, sub_zero]

/-- **Equivalence between guided flow generation + Lyapunov stability and weighted divergence PDE +
Lyapunov stability**: for smooth densities `p` and positive `Z` solving `∂_t p + div(p u) = 0`, a
smooth control `c` generates the reweighted path `p' = reweightedDensity p J Z` and satisfies
`IsLocalLyapunovOn u c V xStar U δ` if and only if `c` solves the weighted divergence PDE
`div(p' c) = p' (⟪∇ J, u⟫ + Z' / Z)` and satisfies `IsLocalLyapunovOn u c V xStar U δ`. -/
theorem guided_flow_equiv_weighted_div_and_lyapunov {d : ℕ}
    {p : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {J V : EuclideanSpace ℝ (Fin d) → ℝ}
    {Z : ℝ → ℝ} {u c : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {xStar : EuclideanSpace ℝ (Fin d)} {U : Set (EuclideanSpace ℝ (Fin d))} {δ : ℝ}
    (hZ_pos : ∀ t, 0 < Z t) (hZ_diff : ∀ t, DifferentiableAt ℝ Z t)
    (hp_t : ∀ t x, DifferentiableAt ℝ (fun s ↦ p s x) t)
    (hJ_x : ∀ x, DifferentiableAt ℝ J x) (hp_x : ∀ t x, DifferentiableAt ℝ (p t) x)
    (hu_x : ∀ t x, DifferentiableAt ℝ (u t) x) (hc_x : ∀ t x, DifferentiableAt ℝ (c t) x)
    (hbase : ∀ t x, deriv (fun s ↦ p s x) t + divField (fun y ↦ p t y • u t y) x = 0) :
    ((∀ t x, deriv (fun s ↦ reweightedDensity p J Z s x) t +
        divField (fun y ↦ reweightedDensity p J Z t y • (u t y + c t y)) x = 0) ∧
      IsLocalLyapunovOn u c V xStar U δ) ↔
    ((∀ t x, divField (fun y ↦ reweightedDensity p J Z t y • c t y) x =
        reweightedDensity p J Z t x * (⟪∇ J x, u t x⟫_ℝ + deriv Z t / Z t)) ∧
      IsLocalLyapunovOn u c V xStar U δ) :=
  and_congr_left' (forall₂_congr fun t x ↦ weighted_divergence_iff (hZ_pos t) (hZ_diff t)
    (hp_t t x) (hJ_x x) (hp_x t x) (hu_x t x) (hc_x t x) (hbase t x))

/-- Specialization of `guided_flow_equiv_weighted_div_and_lyapunov` to affine Lyapunov potentials
`V x = k * (J x + c₀)` (`0 < k`), reducing the Lyapunov condition directly to `J`. -/
theorem guided_flow_equiv_weighted_div_and_lyapunov_affine {d : ℕ}
    {p : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {J : EuclideanSpace ℝ (Fin d) → ℝ}
    {Z : ℝ → ℝ} {u c : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {xStar : EuclideanSpace ℝ (Fin d)} {U : Set (EuclideanSpace ℝ (Fin d))} {δ k c₀ : ℝ}
    (hk : 0 < k) (hZ_pos : ∀ t, 0 < Z t) (hZ_diff : ∀ t, DifferentiableAt ℝ Z t)
    (hp_t : ∀ t x, DifferentiableAt ℝ (fun s ↦ p s x) t)
    (hJ_x : ∀ x, DifferentiableAt ℝ J x) (hp_x : ∀ t x, DifferentiableAt ℝ (p t) x)
    (hu_x : ∀ t x, DifferentiableAt ℝ (u t) x) (hc_x : ∀ t x, DifferentiableAt ℝ (c t) x)
    (hbase : ∀ t x, deriv (fun s ↦ p s x) t + divField (fun y ↦ p t y • u t y) x = 0) :
    ((∀ t x, deriv (fun s ↦ reweightedDensity p J Z s x) t +
        divField (fun y ↦ reweightedDensity p J Z t y • (u t y + c t y)) x = 0) ∧
      IsLocalLyapunovOn u c (fun x ↦ k * (J x + c₀)) xStar U δ) ↔
    ((∀ t x, divField (fun y ↦ reweightedDensity p J Z t y • c t y) x =
        reweightedDensity p J Z t x * (⟪∇ J x, u t x⟫_ℝ + deriv Z t / Z t)) ∧
      IsLocalLyapunovOn u c J xStar U δ) := by
  rw [guided_flow_equiv_weighted_div_and_lyapunov hZ_pos hZ_diff hp_t hJ_x hp_x hu_x hc_x hbase,
    isLocalLyapunovOn_const_mul_add_iff hk]

/-- **Orthogonal decomposition equivalence**: when `V xStar = 0`, `∇ V xStar = 0`, and
`∇ V x ≠ 0` on `U \ {xStar}`, a smooth control `c` satisfies the weighted divergence PDE and exact
Lyapunov decay `⟪∇ V x, u t x + c t x⟫_ℝ = -δ * V x` on `U` if and only if
`c = normalControl u V (fun _ _ ↦ δ) + c_top` for a tangential control `c_top`
(`⟪∇ V x, c_top t x⟫_ℝ = 0` on `U`) solving the residual weighted divergence PDE. -/
theorem orthogonal_decomposition_equiv_weighted_div_and_lyapunov {d : ℕ}
    {p : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {J V : EuclideanSpace ℝ (Fin d) → ℝ}
    {Z : ℝ → ℝ} {u c : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {xStar : EuclideanSpace ℝ (Fin d)} {U : Set (EuclideanSpace ℝ (Fin d))} {δ : ℝ}
    (hVxStar : V xStar = 0) (hgradStar : ∇ V xStar = 0)
    (hgrad_ne : ∀ x ∈ U, x ≠ xStar → ∇ V x ≠ 0)
    (hp_x : ∀ t x, DifferentiableAt ℝ (p t) x) (hJ_x : ∀ x, DifferentiableAt ℝ J x)
    (hc_x : ∀ t x, DifferentiableAt ℝ (c t) x)
    (hN_x : ∀ t x, DifferentiableAt ℝ (normalControl u V (fun _ _ ↦ δ) t) x) :
    ((∀ t x, divField (fun y ↦ reweightedDensity p J Z t y • c t y) x =
        reweightedDensity p J Z t x * (⟪∇ J x, u t x⟫_ℝ + deriv Z t / Z t)) ∧
      (∀ t, ∀ x ∈ U, ⟪∇ V x, u t x + c t x⟫_ℝ = -δ * V x)) ↔
    ∃ c_top : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
      (∀ t x, DifferentiableAt ℝ (c_top t) x) ∧
      (∀ t x, c t x = normalControl u V (fun _ _ ↦ δ) t x + c_top t x) ∧
      (∀ t, ∀ x ∈ U, ⟪∇ V x, c_top t x⟫_ℝ = 0) ∧
      (∀ t x, divField (fun y ↦ reweightedDensity p J Z t y • c_top t y) x =
        reweightedDensity p J Z t x * (⟪∇ J x, u t x⟫_ℝ + deriv Z t / Z t) -
          divField (fun y ↦ reweightedDensity p J Z t y •
            normalControl u V (fun _ _ ↦ δ) t y) x) := by
  let cN := normalControl u V (fun _ _ ↦ δ)
  constructor
  · rintro ⟨hpde, hlyap⟩
    refine ⟨fun t x ↦ c t x - cN t x, fun t x ↦ (hc_x t x).sub (hN_x t x),
      fun t x ↦ by simp [cN], fun t x hx ↦ ?_, fun t x ↦ ?_⟩
    · rw [inner_sub_right]
      rcases eq_or_ne x xStar with rfl | hne
      · simp [hgradStar]
      · have hg := hgrad_ne x hx hne
        have h1 : ⟪∇ V x, c t x⟫_ℝ = -δ * V x - ⟪∇ V x, u t x⟫_ℝ := by
          have := hlyap t x hx; rw [inner_add_right] at this; linarith
        rw [h1, inner_gradient_normalControl hg]; ring
    · have hsub := divField_sub (v := fun y ↦ reweightedDensity p J Z t y • c t y)
        (w := fun y ↦ reweightedDensity p J Z t y • cN t y)
        (differentiableAt_reweighted_smul (hJ_x x) (hp_x t x) (hc_x t x))
        (differentiableAt_reweighted_smul (hJ_x x) (hp_x t x) (hN_x t x))
      have heq : (fun y ↦ reweightedDensity p J Z t y • (c t y - cN t y)) =
          fun y ↦ reweightedDensity p J Z t y • c t y - reweightedDensity p J Z t y • cN t y :=
        funext fun y ↦ smul_sub _ _ _
      rw [heq, hsub, hpde t x]
  · rintro ⟨c_top, hc_top_x, hdecomp, horth, hres⟩
    refine ⟨fun t x ↦ ?_, fun t x hx ↦ ?_⟩
    · have hadd := divField_add (v := fun y ↦ reweightedDensity p J Z t y • cN t y)
        (w := fun y ↦ reweightedDensity p J Z t y • c_top t y)
        (differentiableAt_reweighted_smul (hJ_x x) (hp_x t x) (hN_x t x))
        (differentiableAt_reweighted_smul (hJ_x x) (hp_x t x) (hc_top_x t x))
      have heq : (fun y ↦ reweightedDensity p J Z t y • c t y) =
          fun y ↦ reweightedDensity p J Z t y • cN t y +
            reweightedDensity p J Z t y • c_top t y :=
        funext fun y ↦ by rw [hdecomp t y, smul_add]
      rw [heq, hadd, hres t x]; ring
    · rw [hdecomp t x]
      rcases eq_or_ne x xStar with rfl | hne
      · simp [hgradStar, hVxStar]
      · have hg := hgrad_ne x hx hne
        rw [inner_add_right, inner_add_right, inner_gradient_normalControl hg, horth t x hx]; ring

/-- **Nullspace perturbation and tangential correction characterization**:
1. Adding any tangential element `η` (`⟪∇ V x, η t x⟫_ℝ = 0` on `U`) in the nullspace of the
   weighted divergence operator `w ↦ div(p'_t w)` (`divField (fun y ↦ p' t y • η t y) x = 0`)
   preserves both the weighted divergence PDE and `IsLocalLyapunovOn u c V xStar U δ`.
2. Adding a tangential correction `w` (`⟪∇ V x, w t x⟫_ℝ = 0` on `U`) solving
   `div(p'_t w_t) = p'_t (⟪∇ J, u_t⟫ + Z' / Z) - div(p'_t c_t)` upgrades any Lyapunov-stable
   controller `c` into a joint Lyapunov and guided-flow controller `c + w`. -/
theorem nullspace_weighted_div_preserves_guidance_and_lyapunov {d : ℕ}
    {p : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {J V : EuclideanSpace ℝ (Fin d) → ℝ}
    {Z : ℝ → ℝ} {u c η w : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {xStar : EuclideanSpace ℝ (Fin d)} {U : Set (EuclideanSpace ℝ (Fin d))} {δ : ℝ}
    (hp_x : ∀ t x, DifferentiableAt ℝ (p t) x) (hJ_x : ∀ x, DifferentiableAt ℝ J x)
    (hc_x : ∀ t x, DifferentiableAt ℝ (c t) x)
    (hη_x : ∀ t x, DifferentiableAt ℝ (η t) x)
    (hw_x : ∀ t x, DifferentiableAt ℝ (w t) x)
    (hη_null : ∀ t x, divField (fun y ↦ reweightedDensity p J Z t y • η t y) x = 0)
    (hη_orth : ∀ t, ∀ x ∈ U, ⟪∇ V x, η t x⟫_ℝ = 0)
    (hw_orth : ∀ t, ∀ x ∈ U, ⟪∇ V x, w t x⟫_ℝ = 0)
    (hw_pde : ∀ t x, divField (fun y ↦ reweightedDensity p J Z t y • w t y) x =
      reweightedDensity p J Z t x * (⟪∇ J x, u t x⟫_ℝ + deriv Z t / Z t) -
        divField (fun y ↦ reweightedDensity p J Z t y • c t y) x) :
    (((∀ t x, divField (fun y ↦ reweightedDensity p J Z t y • (c t y + η t y)) x =
        reweightedDensity p J Z t x * (⟪∇ J x, u t x⟫_ℝ + deriv Z t / Z t)) ∧
      IsLocalLyapunovOn u (fun t x ↦ c t x + η t x) V xStar U δ) ↔
     ((∀ t x, divField (fun y ↦ reweightedDensity p J Z t y • c t y) x =
        reweightedDensity p J Z t x * (⟪∇ J x, u t x⟫_ℝ + deriv Z t / Z t)) ∧
      IsLocalLyapunovOn u c V xStar U δ)) ∧
    (IsLocalLyapunovOn u c V xStar U δ →
      (∀ t x, divField (fun y ↦ reweightedDensity p J Z t y • (c t y + w t y)) x =
        reweightedDensity p J Z t x * (⟪∇ J x, u t x⟫_ℝ + deriv Z t / Z t)) ∧
      IsLocalLyapunovOn u (fun t x ↦ c t x + w t x) V xStar U δ) := by
  constructor
  · have hdiv_eq : ∀ t x,
        divField (fun y ↦ reweightedDensity p J Z t y • (c t y + η t y)) x =
          divField (fun y ↦ reweightedDensity p J Z t y • c t y) x := fun t x ↦ by
      have hadd := divField_add (v := fun y ↦ reweightedDensity p J Z t y • c t y)
        (w := fun y ↦ reweightedDensity p J Z t y • η t y)
        (differentiableAt_reweighted_smul (hJ_x x) (hp_x t x) (hc_x t x))
        (differentiableAt_reweighted_smul (hJ_x x) (hp_x t x) (hη_x t x))
      have heq : (fun y ↦ reweightedDensity p J Z t y • (c t y + η t y)) =
          fun y ↦ reweightedDensity p J Z t y • c t y + reweightedDensity p J Z t y • η t y :=
        funext fun y ↦ smul_add _ _ _
      rw [heq, hadd, hη_null t x, add_zero]
    have hlyap_iff : IsLocalLyapunovOn u (fun t x ↦ c t x + η t x) V xStar U δ ↔
        IsLocalLyapunovOn u c V xStar U δ :=
      forall₂_congr fun t x ↦ imp_congr_right fun hx ↦ by
        have heq : u t x + (c t x + η t x) = (u t x + c t x) + η t x := by abel
        rw [heq, inner_add_right, hη_orth t x hx, add_zero]
    simp_rw [hdiv_eq]
    exact and_congr_right fun _ ↦ hlyap_iff
  · intro hlyap
    refine ⟨fun t x ↦ ?_, fun t x hx ↦ ?_⟩
    · have hadd := divField_add (v := fun y ↦ reweightedDensity p J Z t y • c t y)
        (w := fun y ↦ reweightedDensity p J Z t y • w t y)
        (differentiableAt_reweighted_smul (hJ_x x) (hp_x t x) (hc_x t x))
        (differentiableAt_reweighted_smul (hJ_x x) (hp_x t x) (hw_x t x))
      have heq : (fun y ↦ reweightedDensity p J Z t y • (c t y + w t y)) =
          fun y ↦ reweightedDensity p J Z t y • c t y + reweightedDensity p J Z t y • w t y :=
        funext fun y ↦ smul_add _ _ _
      rw [heq, hadd, hw_pde t x]; ring
    · have heq : u t x + (c t x + w t x) = (u t x + c t x) + w t x := by abel
      rw [heq, inner_add_right, hw_orth t x hx, add_zero]
      exact hlyap t x hx

end Equivalence

end Papers.arxiv_2607_14272

end
