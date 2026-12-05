module

public import Papers.arxiv_2603_15210.AffineTransform
public import Papers.arxiv_2603_15210.TEzReciprocity

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Eulerian Shape Gradients and Electromagnetic Boundary Interface Formulas

This module formalizes Section 3.2 (`\label{sec_grad_comp}`, lines 263–407) of
`Main_ArXiv.tex` (`arXiv:2603.15210v1`) under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Symmetric-difference integral and change of variables**:
   `sdiffIntegral`, its set-integral decomposition `sdiffIntegral_eq_sub_integral`, and the
   Jacobian pullback formula `sdiffIntegral_image_eq_integral_det_fderiv`.
2. **Reynolds transport / Eulerian shape derivative**:
   `hasDerivAt_sdiffIntegral_reynolds`, differentiating $\alpha \mapsto \int_{\Omega' \setminus
   \Omega} f_\alpha - \int_{\Omega \setminus \Omega'} f_\alpha$ at $\alpha = 0$ via dominated
   convergence and the planar outward Gauss–Green divergence theorem
   (`TauCeti.PDE.gaussGreen_outward`).
3. **Boundary electromagnetic interface formula**:
   orthonormal normal–tangential decomposition `planarBilinDot_orthonormal_frame` and the
   dielectric boundary integrand identity `planarBilinDot_interface_formula`.
4. **Similarity functional shape gradients**:
   `similarityBoundaryGrad` and exact Fréchet/directional derivatives of the observation
   similarity functional `similarityFn` under rotation (`hasDerivAt_similarityFn_rot`,
   `hasDerivAt_similarityFn_rot_about`), anisotropic directional expansion
   (`hasDerivAt_similarityFn_expansion`), rigid directional translation
   (`hasDerivAt_similarityFn_translation`), and general 5-parameter affine perturbations
   (`hasDerivAt_similarityFn_affineParam`).

## Main declarations

* `Papers.arxiv_2603_15210.sdiffIntegral`,
  `Papers.arxiv_2603_15210.sdiffIntegral_eq_sub_integral`,
  `Papers.arxiv_2603_15210.sdiffIntegral_image_eq_integral_det_fderiv`.
* `Papers.arxiv_2603_15210.hasDerivAt_sdiffIntegral_reynolds`.
* `Papers.arxiv_2603_15210.planarBilinDot_orthonormal_frame`,
  `Papers.arxiv_2603_15210.planarBilinDot_interface_formula`.
* `Papers.arxiv_2603_15210.similarityBoundaryGrad`,
  `Papers.arxiv_2603_15210.hasDerivAt_similarityFn_rot`,
  `Papers.arxiv_2603_15210.hasDerivAt_similarityFn_rot_about`,
  `Papers.arxiv_2603_15210.hasDerivAt_similarityFn_expansion`,
  `Papers.arxiv_2603_15210.hasDerivAt_similarityFn_translation`,
  `Papers.arxiv_2603_15210.hasDerivAt_similarityFn_affineParam`.

## Source correspondence

* `Main_ArXiv.tex` (`arXiv:2603.15210v1`, Section 3.2):
  - `\label{eqn_der_num}` (lines 277–280): `sdiffIntegral`, `sdiffIntegral_eq_sub_integral`,
    `sdiffIntegral_image_eq_integral_det_fderiv`.
  - `\label{eqn_der}`, `\label{eqn_der_1}` (lines 266, 284) and Section 3.2.4 (lines 388–400):
    `hasDerivAt_sdiffIntegral_reynolds`.
  - `\label{eqn_f_fin}` (lines 402–406): `planarBilinDot_orthonormal_frame`,
    `planarBilinDot_interface_formula`.
  - `\label{eqn_der_rot_fin}` (line 323): `hasDerivAt_similarityFn_rot`,
    `hasDerivAt_similarityFn_rot_about`.
  - `\label{eqn_der_exp_fin}` (line 347): `hasDerivAt_similarityFn_expansion`.
  - `\label{eqn_der_tr_fin}` (line 367): `hasDerivAt_similarityFn_translation`.
  - Section 2 & Section 3.2 general 5-parameter affine gradient:
    `hasDerivAt_similarityFn_affineParam`.

## Formalization Notes

* **Cross-product sign in `\label{eqn_rot_1}` (line 311)**: as proved in
  `Papers.arxiv_2603_15210.embedPlanarVec3R_add_smul_rotVelocityVec_eq_add_crossProduct` and
  `Papers.arxiv_2603_15210.embedPlanarVec3R_add_smul_rotVelocityVec_ne_sub_crossProduct`
  (`AffineTransform.lean`), for $\mathbf{r} = [x, y]^{\mathsf{T}}$ and $\hat{\mathbf{i}}_z =
  [0, 0, 1]^{\mathsf{T}}$, $\mathbf{r} \times \hat{\mathbf{i}}_z = [y, -x, 0]^{\mathsf{T}}$, so
  the first-order clockwise rotation displacement $\mathbf{x} + \phi [y, -x]^{\mathsf{T}}$ equals
  $\mathbf{x} + \phi (\mathbf{r} \times \hat{\mathbf{i}}_z)$ rather than $\mathbf{x} - \phi
  (\mathbf{r} \times \hat{\mathbf{i}}_z)$. Using the exact velocity $\mathbf{v}_{\mathrm{rot}}(
  \mathbf{r}) = (y, -x)$ yields `hasDerivAt_similarityFn_rot` with boundary weight
  `rotBoundaryWeight Ω`.
-/

@[expose] public section

noncomputable section

open Filter Metric MeasureTheory Set Topology
open scoped InnerProductSpace Matrix Pointwise RealInnerProductSpace

namespace Papers.arxiv_2603_15210

open Electromagnetism

/-! ### 1. Symmetric-Difference Integral and Change of Variables -/

section SymmetricDifferenceIntegral

/-- Signed symmetric-difference integral $\int_{\Omega' \setminus \Omega} f\,dS -
\int_{\Omega \setminus \Omega'} f\,dS$ appearing in the adjoint variation formula. -/
def sdiffIntegral (Ω Ω' : Set (EuclideanSpace ℝ (Fin 2)))
    (f : EuclideanSpace ℝ (Fin 2) → ℂ) : ℂ :=
  (∫ x in Ω' \ Ω, f x) - ∫ x in Ω \ Ω', f x

/-- Definitional unfolding of `sdiffIntegral`. -/
lemma sdiffIntegral_def (Ω Ω' : Set (EuclideanSpace ℝ (Fin 2)))
    (f : EuclideanSpace ℝ (Fin 2) → ℂ) :
    sdiffIntegral Ω Ω' f = (∫ x in Ω' \ Ω, f x) - ∫ x in Ω \ Ω', f x := rfl

@[simp, grind =] theorem sdiffIntegral_self (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (f : EuclideanSpace ℝ (Fin 2) → ℂ) :
    sdiffIntegral Ω Ω f = 0 := by
  simp [sdiffIntegral_def]

@[simp, grind =] theorem sdiffIntegral_zero (Ω Ω' : Set (EuclideanSpace ℝ (Fin 2))) :
    sdiffIntegral Ω Ω' (fun _ ↦ 0) = 0 := by
  simp [sdiffIntegral_def]

/-- Antisymmetry of `sdiffIntegral` under swapping `Ω` and `Ω'`. -/
theorem sdiffIntegral_symm (Ω Ω' : Set (EuclideanSpace ℝ (Fin 2)))
    (f : EuclideanSpace ℝ (Fin 2) → ℂ) :
    sdiffIntegral Ω' Ω f = -sdiffIntegral Ω Ω' f := by
  simp only [sdiffIntegral_def]; ring

/-- Complex scalar linearity of `sdiffIntegral`. -/
theorem sdiffIntegral_const_mul (c : ℂ) (Ω Ω' : Set (EuclideanSpace ℝ (Fin 2)))
    (f : EuclideanSpace ℝ (Fin 2) → ℂ) :
    sdiffIntegral Ω Ω' (fun x ↦ c * f x) = c * sdiffIntegral Ω Ω' f := by
  simp only [sdiffIntegral_def, integral_const_mul]; ring

/-- **Set-Difference Decomposition (`\label{eqn_der_num}`, first equality)**: for measurable
planar sets `Ω, Ω'` and `f` integrable on `Ω ∪ Ω'`,
`sdiffIntegral Ω Ω' f = (∫ x in Ω', f x) - ∫ x in Ω, f x`. -/
theorem sdiffIntegral_eq_sub_integral {Ω Ω' : Set (EuclideanSpace ℝ (Fin 2))}
    (hΩ : MeasurableSet Ω) (hΩ' : MeasurableSet Ω')
    {f : EuclideanSpace ℝ (Fin 2) → ℂ} (hf : IntegrableOn f (Ω ∪ Ω')) :
    sdiffIntegral Ω Ω' f = (∫ x in Ω', f x) - ∫ x in Ω, f x := by
  have hm_inter : MeasurableSet (Ω' ∩ Ω) := hΩ'.inter hΩ
  have hi1 : IntegrableOn f (Ω' \ Ω) := hf.mono_set (sdiff_subset.trans subset_union_right)
  have hi2 : IntegrableOn f (Ω \ Ω') := hf.mono_set (sdiff_subset.trans subset_union_left)
  have hi_inter : IntegrableOn f (Ω' ∩ Ω) :=
    hf.mono_set (inter_subset_right.trans subset_union_left)
  have hint' : ∫ x in Ω', f x = (∫ x in Ω' \ Ω, f x) + ∫ x in Ω' ∩ Ω, f x := by
    conv_lhs => rw [← sdiff_union_inter Ω' Ω]
    exact setIntegral_union disjoint_sdiff_inter hm_inter hi1 hi_inter
  have hint : ∫ x in Ω, f x = (∫ x in Ω \ Ω', f x) + ∫ x in Ω' ∩ Ω, f x := by
    conv_lhs => rw [← sdiff_union_inter Ω Ω', inter_comm]
    exact setIntegral_union (by rw [inter_comm]; exact disjoint_sdiff_inter) hm_inter hi2 hi_inter
  rw [sdiffIntegral_def, hint', hint]; ring

/-- **Jacobian Pullback Formula (`\label{eqn_der_num}`, second equality)**: for a measurable set
`Ω`, an injective map `T` differentiable within `Ω` with nonnegative Jacobian determinant
`0 ≤ (T' x).det`, `sdiffIntegral Ω (T '' Ω) f = ∫ x in Ω, ((T' x).det • f (T x) - f x)`. -/
theorem sdiffIntegral_image_eq_integral_det_fderiv {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    (hΩ : MeasurableSet Ω)
    {T : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {T' : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)}
    (hT_inj : InjOn T Ω) (hT' : ∀ x ∈ Ω, HasFDerivWithinAt T (T' x) Ω x)
    (hdet : ∀ x ∈ Ω, 0 ≤ (T' x).det)
    {f : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hf : IntegrableOn f (Ω ∪ T '' Ω))
    (hint_det : IntegrableOn (fun x ↦ (T' x).det • f (T x)) Ω) :
    sdiffIntegral Ω (T '' Ω) f = ∫ x in Ω, ((T' x).det • f (T x) - f x) := by
  have hΩ'_meas : MeasurableSet (T '' Ω) := measurable_image_of_fderivWithin hΩ hT' hT_inj
  rw [sdiffIntegral_eq_sub_integral hΩ hΩ'_meas hf,
    integral_image_eq_integral_abs_det_fderiv_smul volume hΩ hT' hT_inj f]
  have habs : ∫ x in Ω, |(T' x).det| • f (T x) = ∫ x in Ω, (T' x).det • f (T x) :=
    setIntegral_congr_fun hΩ fun x hx ↦ by rw [abs_of_nonneg (hdet x hx)]
  rw [habs, ← integral_sub hint_det (hf.mono_set subset_union_left)]

end SymmetricDifferenceIntegral

/-! ### 2. Reynolds Transport and Eulerian Shape Derivative -/

section ReynoldsTransport

private def coordCLM (j : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Fin 2 ↦ ℝ) j

private lemma det_clm_fin_two
    (L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) :
    L.det =
      coordCLM 0 (L (EuclideanSpace.single 0 1)) * coordCLM 1 (L (EuclideanSpace.single 1 1)) -
      coordCLM 0 (L (EuclideanSpace.single 1 1)) * coordCLM 1 (L (EuclideanSpace.single 0 1)) := by
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  have hb0 : b 0 = EuclideanSpace.single 0 1 := by simp [b, EuclideanSpace.basisFun_apply]
  have hb1 : b 1 = EuclideanSpace.single 1 1 := by simp [b, EuclideanSpace.basisFun_apply]
  have hdet : L.det =
      LinearMap.det (L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) := rfl
  rw [hdet, ← LinearMap.det_toMatrix b, Matrix.det_fin_two]
  simp only [LinearMap.toMatrix_apply, ContinuousLinearMap.coe_coe, b,
    OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply,
    EuclideanSpace.basisFun_apply]
  simp [coordCLM, EuclideanSpace.inner_single_left]

private lemma contDiff_det_clm_fin_two : ContDiff ℝ (1 : WithTop ℕ∞)
    (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) ↦ L.det) := by
  have hc : ∀ i j : Fin 2, ContDiff ℝ (1 : WithTop ℕ∞)
      (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) ↦
        coordCLM j (L (EuclideanSpace.single i 1))) := fun i j ↦
    ((coordCLM j).comp (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin 2))
      (EuclideanSpace.single i (1 : ℝ)))).contDiff
  rw [funext det_clm_fin_two]
  exact ((hc 0 0).mul (hc 1 1)).sub ((hc 1 0).mul (hc 0 1))

private lemma fderiv_slice_eq {W : Set (EuclideanSpace ℝ (Fin 2))} (hW : IsOpen W)
    {T : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hT_cd : ContDiffOn ℝ 2 (Function.uncurry T) (univ ×ˢ W))
    (α : ℝ) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ W) :
    fderiv ℝ (T α) x = (fderiv ℝ (Function.uncurry T) (α, x)).comp
      (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin 2))) := by
  have hfd : HasFDerivAt (Function.uncurry T) (fderiv ℝ (Function.uncurry T) (α, x)) (α, x) :=
    ((hT_cd.differentiableOn (by norm_num)).differentiableAt
      ((isOpen_univ.prod hW).mem_nhds ⟨trivial, hx⟩)).hasFDerivAt
  exact (hfd.comp x ((hasFDerivAt_const α x).prodMk (hasFDerivAt_id x))).fderiv

private lemma fderiv_uncurry_fst_eq {W : Set (EuclideanSpace ℝ (Fin 2))} (hW : IsOpen W)
    {T : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {V : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hT_cd : ContDiffOn ℝ 2 (Function.uncurry T) (univ ×ˢ W))
    (hT_deriv : ∀ x ∈ W, HasDerivAt (fun α ↦ T α x) (V x) 0)
    {y : EuclideanSpace ℝ (Fin 2)} (hy : y ∈ W) :
    fderiv ℝ (Function.uncurry T) (0, y) (1, 0) = V y := by
  have hfd_y : HasFDerivAt (Function.uncurry T) (fderiv ℝ (Function.uncurry T) (0, y)) (0, y) :=
    ((hT_cd.differentiableOn (by norm_num)).differentiableAt
      ((isOpen_univ.prod hW).mem_nhds ⟨trivial, hy⟩)).hasFDerivAt
  have hcomp : HasDerivAt (Function.uncurry T ∘ fun α : ℝ ↦ (α, y))
      (fderiv ℝ (Function.uncurry T) (0, y) (1, 0)) 0 :=
    hfd_y.comp_hasDerivAt 0 ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) y))
  exact (hcomp : HasDerivAt (fun α ↦ T α y) _ 0).unique (hT_deriv y hy)

private lemma hasDerivAt_fderiv_slice_apply {W : Set (EuclideanSpace ℝ (Fin 2))} (hW : IsOpen W)
    {T : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {V : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hT_cd : ContDiffOn ℝ 2 (Function.uncurry T) (univ ×ˢ W))
    (hT_deriv : ∀ x ∈ W, HasDerivAt (fun α ↦ T α x) (V x) 0)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ W) (v : EuclideanSpace ℝ (Fin 2)) :
    HasDerivAt (fun α ↦ fderiv ℝ (T α) x v) (fderiv ℝ V x v) 0 := by
  have hopen : IsOpen ((univ : Set ℝ) ×ˢ W) := isOpen_univ.prod hW
  have hfd_cd : ContDiffAt ℝ 1 (fderiv ℝ (Function.uncurry T)) (0, x) :=
    (hT_cd.contDiffAt (hopen.mem_nhds ⟨trivial, hx⟩)).fderiv_right (by norm_num)
  have hfd2 : HasFDerivAt (fderiv ℝ (Function.uncurry T))
      (fderiv ℝ (fderiv ℝ (Function.uncurry T)) (0, x)) (0, x) :=
    (hfd_cd.differentiableAt one_ne_zero).hasFDerivAt
  have hev_fd : ∀ᶠ p in 𝓝 (0, x), HasFDerivAt (Function.uncurry T)
      (fderiv ℝ (Function.uncurry T) p) p := by
    filter_upwards [hopen.mem_nhds ⟨trivial, hx⟩] with p hp
    exact ((hT_cd.differentiableOn (by norm_num)).differentiableAt (hopen.mem_nhds hp)).hasFDerivAt
  have hsymm : fderiv ℝ (fderiv ℝ (Function.uncurry T)) (0, x) (1, 0) (0, v) =
      fderiv ℝ (fderiv ℝ (Function.uncurry T)) (0, x) (0, v) (1, 0) :=
    second_derivative_symmetric_of_eventually_of_real hev_fd hfd2 (1, 0) (0, v)
  have hd_α : HasDerivAt (fun α ↦ fderiv ℝ (Function.uncurry T) (α, x) (0, v))
      (fderiv ℝ (fderiv ℝ (Function.uncurry T)) (0, x) (1, 0) (0, v)) 0 := by
    have hline : HasDerivAt (fun α : ℝ ↦ (α, x)) ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin 2))) 0 :=
      (hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) x)
    exact ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin 2)) (0, v)).hasFDerivAt.comp
      (0, x) hfd2).comp_hasDerivAt 0 hline
  have hline_x : HasDerivAt (fun t : ℝ ↦ x + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have hd_y : HasDerivAt (fun t : ℝ ↦ V (x + t • v)) (fderiv ℝ V x v) 0 := by
    have hV_cd : ContDiffAt ℝ 1 V x :=
      ((hfd_cd.comp x (contDiffAt_const.prodMk contDiffAt_id)).clm_apply
        contDiffAt_const).congr_of_eventuallyEq <| by
          filter_upwards [hW.mem_nhds hx] with y hy using
            (fderiv_uncurry_fst_eq hW hT_cd hT_deriv hy).symm
    have hV_at : HasFDerivAt V (fderiv ℝ V x) (x + (0 : ℝ) • v) := by
      simpa using (hV_cd.differentiableAt one_ne_zero).hasFDerivAt
    exact hV_at.comp_hasDerivAt 0 hline_x
  have hd_y' : HasDerivAt (fun t : ℝ ↦ fderiv ℝ (Function.uncurry T) (0, x + t • v) (1, 0))
      (fderiv ℝ (fderiv ℝ (Function.uncurry T)) (0, x) (0, v) (1, 0)) 0 := by
    have hline_x0 : HasDerivAt (fun t : ℝ ↦ (0, x + t • v)) ((0 : ℝ), v) 0 :=
      (hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk hline_x
    have happ : HasFDerivAt ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin 2)) (1, 0)) ∘
        fderiv ℝ (Function.uncurry T))
        ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin 2)) (1, 0)).comp
          (fderiv ℝ (fderiv ℝ (Function.uncurry T)) (0, x))) (0, x + (0 : ℝ) • v) := by
      simpa using (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin 2)) (1, 0)).hasFDerivAt.comp
        (0, x) hfd2
    exact happ.comp_hasDerivAt 0 hline_x0
  have hev_line : (fun t : ℝ ↦ V (x + t • v)) =ᶠ[𝓝 0]
      (fun t : ℝ ↦ fderiv ℝ (Function.uncurry T) (0, x + t • v) (1, 0)) := by
    have hcont : Continuous (fun t : ℝ ↦ x + t • v) := by fun_prop
    filter_upwards [hcont.continuousAt.preimage_mem_nhds (by simpa using hW.mem_nhds hx)] with t ht
    exact (fderiv_uncurry_fst_eq hW hT_cd hT_deriv ht).symm
  have hcongr_α : (fun α ↦ fderiv ℝ (T α) x v) =
      (fun α ↦ fderiv ℝ (Function.uncurry T) (α, x) (0, v)) :=
    funext fun α ↦ by rw [fderiv_slice_eq hW hT_cd α hx]; rfl
  rw [hcongr_α, ← (hd_y'.congr_of_eventuallyEq hev_line).unique hd_y, ← hsymm]
  exact hd_α

private lemma hasDerivAt_det_fderiv_zero {W : Set (EuclideanSpace ℝ (Fin 2))} (hW : IsOpen W)
    {T : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {V : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hT_zero : ∀ x, T 0 x = x) (hT_cd : ContDiffOn ℝ 2 (Function.uncurry T) (univ ×ˢ W))
    (hT_deriv : ∀ x ∈ W, HasDerivAt (fun α ↦ T α x) (V x) 0) (hV_cd : ContDiffOn ℝ 1 V W)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ W) :
    HasDerivAt (fun α ↦ (fderiv ℝ (T α) x).det) (TauCeti.PDE.divVec V x) 0 := by
  have hfd0 : fderiv ℝ (T 0) x = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) := by
    rw [funext hT_zero]; simp
  have hc : ∀ i j : Fin 2,
      HasDerivAt (fun α ↦ coordCLM j (fderiv ℝ (T α) x (EuclideanSpace.single i 1)))
        (coordCLM j (fderiv ℝ V x (EuclideanSpace.single i 1))) 0 := fun i j ↦
    (coordCLM j).hasFDerivAt.comp_hasDerivAt 0
      (hasDerivAt_fderiv_slice_apply hW hT_cd hT_deriv hx (EuclideanSpace.single i 1))
  rw [funext fun α ↦ det_clm_fin_two (fderiv ℝ (T α) x)]
  have hprod := ((hc 0 0).mul (hc 1 1)).sub ((hc 1 0).mul (hc 0 1))
  have hV_at : DifferentiableAt ℝ V x :=
    (hV_cd.differentiableOn one_ne_zero).differentiableAt (hW.mem_nhds hx)
  have hdiv : TauCeti.PDE.divVec V x = coordCLM 0 (fderiv ℝ V x (EuclideanSpace.single 0 1)) +
      coordCLM 1 (fderiv ℝ V x (EuclideanSpace.single 1 1)) := by
    rw [TauCeti.PDE.divVec_eq_sum_single hV_at, Fin.sum_univ_two]
    change (fderiv ℝ ((coordCLM 0) ∘ V) x) (EuclideanSpace.single 0 1) +
        (fderiv ℝ ((coordCLM 1) ∘ V) x) (EuclideanSpace.single 1 1) = _
    rw [((coordCLM 0).hasFDerivAt.comp x hV_at.hasFDerivAt).fderiv,
      ((coordCLM 1).hasFDerivAt.comp x hV_at.hasFDerivAt).fderiv]; rfl
  refine hprod.congr_deriv ?_
  simp only [hfd0, ContinuousLinearMap.id_apply, coordCLM, PiLp.proj_apply, PiLp.single_apply]
  norm_num; rw [hdiv]; rfl

private lemma divVec_complex_smul_eq {W : Set (EuclideanSpace ℝ (Fin 2))} (hW : IsOpen W)
    {f₀ : EuclideanSpace ℝ (Fin 2) → ℂ} {V : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hf₀ : ContDiffOn ℝ 1 f₀ W) (hV : ContDiffOn ℝ 1 V W)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ W) :
    TauCeti.PDE.divVec V x • f₀ x + fderiv ℝ f₀ x (V x) =
      (TauCeti.PDE.divVec (fun y ↦ (f₀ y).re • V y) x : ℂ) +
      Complex.I * (TauCeti.PDE.divVec (fun y ↦ (f₀ y).im • V y) x : ℂ) := by
  have hf₀_at : DifferentiableAt ℝ f₀ x :=
    (hf₀.differentiableOn one_ne_zero).differentiableAt (hW.mem_nhds hx)
  have hV_at : DifferentiableAt ℝ V x :=
    (hV.differentiableOn one_ne_zero).differentiableAt (hW.mem_nhds hx)
  have hre_at : DifferentiableAt ℝ (fun y ↦ (f₀ y).re) x :=
    Complex.reCLM.differentiableAt.comp x hf₀_at
  have him_at : DifferentiableAt ℝ (fun y ↦ (f₀ y).im) x :=
    Complex.imCLM.differentiableAt.comp x hf₀_at
  have hre_fd : fderiv ℝ (fun y ↦ (f₀ y).re) x (V x) = (fderiv ℝ f₀ x (V x)).re := by
    change (fderiv ℝ (Complex.reCLM ∘ f₀) x) (V x) = _
    rw [(Complex.reCLM.hasFDerivAt.comp x hf₀_at.hasFDerivAt).fderiv]; rfl
  have him_fd : fderiv ℝ (fun y ↦ (f₀ y).im) x (V x) = (fderiv ℝ f₀ x (V x)).im := by
    change (fderiv ℝ (Complex.imCLM ∘ f₀) x) (V x) = _
    rw [(Complex.imCLM.hasFDerivAt.comp x hf₀_at.hasFDerivAt).fderiv]; rfl
  have hgrad_re : ⟪gradient (fun y ↦ (f₀ y).re) x, V x⟫_ℝ = (fderiv ℝ f₀ x (V x)).re := by
    rw [← hre_fd, ← InnerProductSpace.toDual_apply_apply (𝕜 := ℝ),
      ← (hasGradientAt_iff_hasFDerivAt.mp hre_at.hasGradientAt).fderiv]
  have hgrad_im : ⟪gradient (fun y ↦ (f₀ y).im) x, V x⟫_ℝ = (fderiv ℝ f₀ x (V x)).im := by
    rw [← him_fd, ← InnerProductSpace.toDual_apply_apply (𝕜 := ℝ),
      ← (hasGradientAt_iff_hasFDerivAt.mp him_at.hasGradientAt).fderiv]
  rw [TauCeti.PDE.divVec_smul_fun hre_at hV_at, TauCeti.PDE.divVec_smul_fun him_at hV_at,
    hgrad_re, hgrad_im]
  apply Complex.ext <;> simp [Complex.real_smul] <;> ring

private lemma continuousOn_divVec_of_contDiffOn {W : Set (EuclideanSpace ℝ (Fin 2))} (hW : IsOpen W)
    {F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} (hF : ContDiffOn ℝ 1 F W) :
    ContinuousOn (TauCeti.PDE.divVec F) W := by
  have hfd : ContinuousOn (fderiv ℝ F) W :=
    (hF.continuousOn_fderivWithin hW.uniqueDiffOn le_rfl).congr fun x hx ↦
      (fderivWithin_of_isOpen hW hx).symm
  have hsum : ContinuousOn (fun x ↦ coordCLM 0 (fderiv ℝ F x (EuclideanSpace.single 0 1)) +
      coordCLM 1 (fderiv ℝ F x (EuclideanSpace.single 1 1))) W :=
    ((coordCLM 0).continuous.comp_continuousOn (hfd.clm_apply continuousOn_const)).add
      ((coordCLM 1).continuous.comp_continuousOn (hfd.clm_apply continuousOn_const))
  refine hsum.congr fun x hx ↦ ?_
  have hFx : DifferentiableAt ℝ F x :=
    (hF.differentiableOn one_ne_zero).differentiableAt (hW.mem_nhds hx)
  rw [TauCeti.PDE.divVec_eq_sum_single hFx, Fin.sum_univ_two]
  change (fderiv ℝ ((coordCLM 0) ∘ F) x) (EuclideanSpace.single 0 1) +
      (fderiv ℝ ((coordCLM 1) ∘ F) x) (EuclideanSpace.single 1 1) = _
  rw [((coordCLM 0).hasFDerivAt.comp x hFx.hasFDerivAt).fderiv,
    ((coordCLM 1).hasFDerivAt.comp x hFx.hasFDerivAt).fderiv]; rfl

private lemma integral_divVec_complex_smul_eq_surface {Ω W : Set (EuclideanSpace ℝ (Fin 2))}
    (hΩ : TauCeti.PDE.IsCompactSmoothDomain Ω) (hW : IsOpen W) (hsub : Ω ⊆ W)
    {f₀ : EuclideanSpace ℝ (Fin 2) → ℂ} {V : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hf₀ : ContDiffOn ℝ 1 f₀ W) (hV : ContDiffOn ℝ 1 V W) :
    ∫ x in Ω, (TauCeti.PDE.divVec V x • f₀ x + fderiv ℝ f₀ x (V x)) =
      ∫ x, f₀ x * (⟪V x, TauCeti.PDE.boundaryOutwardUnitNormal Ω x⟫_ℝ : ℂ)
        ∂TauCeti.PDE.surfaceMeasure Ω := by
  have hre_cd : ContDiffOn ℝ 1 (fun y ↦ (f₀ y).re • V y) W :=
    (Complex.reCLM.contDiff.comp_contDiffOn hf₀).smul hV
  have him_cd : ContDiffOn ℝ 1 (fun y ↦ (f₀ y).im • V y) W :=
    (Complex.imCLM.contDiff.comp_contDiffOn hf₀).smul hV
  have hgg_re := TauCeti.PDE.gaussGreen_outward (n := 2) le_rfl hΩ hW hsub hre_cd
  have hgg_im := TauCeti.PDE.gaussGreen_outward (n := 2) le_rfl hΩ hW hsub him_cd
  have hint_re : IntegrableOn (TauCeti.PDE.divVec (fun y ↦ (f₀ y).re • V y)) Ω :=
    ((continuousOn_divVec_of_contDiffOn hW hre_cd).mono hsub).integrableOn_compact hΩ.isCompact
  have hint_im : IntegrableOn (TauCeti.PDE.divVec (fun y ↦ (f₀ y).im • V y)) Ω :=
    ((continuousOn_divVec_of_contDiffOn hW him_cd).mono hsub).integrableOn_compact hΩ.isCompact
  have hint_vol : IntegrableOn (fun x ↦
      (TauCeti.PDE.divVec (fun y ↦ (f₀ y).re • V y) x : ℂ) +
      Complex.I * (TauCeti.PDE.divVec (fun y ↦ (f₀ y).im • V y) x : ℂ)) Ω :=
    (Complex.ofRealCLM.integrable_comp hint_re).add
      ((Complex.ofRealCLM.integrable_comp hint_im).const_mul Complex.I)
  have hfin : IsFiniteMeasure (TauCeti.PDE.surfaceMeasure Ω) := by
    rw [← hΩ.surfaceMeasure_interior]
    exact TauCeti.PDE.isFiniteMeasure_surfaceMeasure (n := 2) le_rfl
      hΩ.isSmoothBoundedDomain_interior
  obtain ⟨N, hN_cd, -, -, hN_eq⟩ := TauCeti.PDE.exists_smoothOutwardNormalExtension
    (n := 2) le_rfl hΩ.isSmoothBoundedDomain_interior
  have hcont_surf_N : ContinuousOn (fun x ↦ f₀ x * (⟪V x, N x⟫_ℝ : ℂ)) (frontier Ω) :=
    (hf₀.continuousOn.mono (hΩ.frontier_subset.trans hsub)).mul
      (Complex.continuous_ofReal.comp_continuousOn
        ((hV.continuousOn.mono (hΩ.frontier_subset.trans hsub)).inner
          hN_cd.continuous.continuousOn))
  have hae_surf : (fun x ↦ f₀ x * (⟪V x, TauCeti.PDE.boundaryOutwardUnitNormal Ω x⟫_ℝ : ℂ)) =ᵐ[
      TauCeti.PDE.surfaceMeasure Ω] fun x ↦ f₀ x * (⟪V x, N x⟫_ℝ : ℂ) := by
    filter_upwards [TauCeti.PDE.ae_surfaceMeasure_frontier Ω] with x hx
    rw [hN_eq x (hΩ.frontier_interior.symm ▸ hx)]
  have hint_surf : Integrable
      (fun x ↦ f₀ x * (⟪V x, TauCeti.PDE.boundaryOutwardUnitNormal Ω x⟫_ℝ : ℂ))
      (TauCeti.PDE.surfaceMeasure Ω) := by
    obtain ⟨C, hC⟩ := (hΩ.isCompact.of_isClosed_subset isClosed_frontier
      hΩ.frontier_subset).exists_bound_of_continuousOn hcont_surf_N
    have haesm : AEStronglyMeasurable (fun x ↦ f₀ x * (⟪V x, N x⟫_ℝ : ℂ))
        (TauCeti.PDE.surfaceMeasure Ω) := by
      rw [TauCeti.PDE.surfaceMeasure_def]
      exact hcont_surf_N.aestronglyMeasurable isClosed_frontier.measurableSet
    refine (Integrable.of_bound haesm C ?_).congr hae_surf.symm
    filter_upwards [TauCeti.PDE.ae_surfaceMeasure_frontier Ω] with x hx using hC x hx
  rw [setIntegral_congr_fun hΩ.isClosed.measurableSet
    fun x hx ↦ divVec_complex_smul_eq hW hf₀ hV (hsub hx)]
  apply Complex.ext
  · rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint_vol,
      ← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint_surf]
    have hre1 : (fun x ↦ Complex.reCLM ((TauCeti.PDE.divVec (fun y ↦ (f₀ y).re • V y) x : ℂ) +
        Complex.I * (TauCeti.PDE.divVec (fun y ↦ (f₀ y).im • V y) x : ℂ))) =
        TauCeti.PDE.divVec (fun y ↦ (f₀ y).re • V y) := by ext x; simp
    rw [hre1, hgg_re]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by simp [real_inner_smul_left])
  · rw [← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm hint_vol,
      ← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm hint_surf]
    have him1 : (fun x ↦ Complex.imCLM ((TauCeti.PDE.divVec (fun y ↦ (f₀ y).re • V y) x : ℂ) +
        Complex.I * (TauCeti.PDE.divVec (fun y ↦ (f₀ y).im • V y) x : ℂ))) =
        TauCeti.PDE.divVec (fun y ↦ (f₀ y).im • V y) := by ext x; simp
    rw [him1, hgg_im]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by simp [real_inner_smul_left])

private lemma exists_ball_forall_mem_of_continuousOn
    {Ω W : Set (EuclideanSpace ℝ (Fin 2))} (hΩ : IsCompact Ω) (hW : IsOpen W) (hsub : Ω ⊆ W)
    {φ : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ}
    (hφ : ContinuousOn φ (univ ×ˢ W)) {B : ℝ} (hB : ∀ x ∈ Ω, φ (0, x) < B) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ α ∈ ball (0 : ℝ) δ, ∀ x ∈ Ω, φ (α, x) < B := by
  have hopen_prod : IsOpen ((univ : Set ℝ) ×ˢ W) := isOpen_univ.prod hW
  have hloc : ∀ x ∈ Ω, ∃ δx > 0, ∃ rx > 0,
      ∀ α ∈ ball (0 : ℝ) δx, ∀ y ∈ ball x rx, φ (α, y) < B := by
    intro x hx
    have hcont_at : ContinuousAt φ (0, x) :=
      hφ.continuousAt (hopen_prod.mem_nhds ⟨trivial, hsub hx⟩)
    have hev : ∀ᶠ p in 𝓝 (0, x), φ p < B := hcont_at.eventually (Iio_mem_nhds (hB x hx))
    rw [nhds_prod_eq, ((Metric.nhds_basis_ball (x := (0 : ℝ))).prod
      (Metric.nhds_basis_ball (x := x))).eventually_iff] at hev
    obtain ⟨⟨δx, rx⟩, ⟨hδx, hrx⟩, hsub_ball⟩ := hev
    exact ⟨δx, hδx, rx, hrx, fun α hα y hy ↦ hsub_ball ⟨hα, hy⟩⟩
  choose δx hδx rx hrx hball_prop using fun x (hx : x ∈ Ω) ↦ hloc x hx
  have hcov : Ω ⊆ ⋃ x : Ω, ball x.1 (rx x.1 x.2) := fun x hx ↦
    mem_iUnion.mpr ⟨⟨x, hx⟩, mem_ball_self (hrx x hx)⟩
  obtain ⟨s, hs_cov⟩ := hΩ.elim_finite_subcover (fun x : Ω ↦ ball x.1 (rx x.1 x.2))
    (fun _ ↦ isOpen_ball) hcov
  let δ : ℝ := Finset.inf' (insert 1 (s.image fun x : Ω ↦ δx x.1 x.2))
    (Finset.insert_nonempty _ _) id
  have hδ_pos : 0 < δ := by
    rw [Finset.lt_inf'_iff]; intro r hr
    rcases Finset.mem_insert.mp hr with rfl | hr_img
    · exact zero_lt_one
    · obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hr_img; exact hδx x.1 x.2
  refine ⟨δ, hδ_pos, fun α hα x hx ↦ ?_⟩
  obtain ⟨y, hy_mem, hx_ball⟩ := mem_iUnion₂.mp (hs_cov hx)
  exact hball_prop y.1 y.2 α (Metric.ball_subset_ball
    (Finset.inf'_le id (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hy_mem))) hα) x hx_ball

private lemma exists_unif_lip_param {Ω W : Set (EuclideanSpace ℝ (Fin 2))}
    (hΩ : IsCompact Ω) (hW : IsOpen W) (hsub : Ω ⊆ W)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ → EuclideanSpace ℝ (Fin 2) → E}
    (hF_cd : ContDiffOn ℝ 1 (Function.uncurry F) (univ ×ˢ W)) :
    ∃ (δ M : ℝ), 0 < δ ∧ 0 ≤ M ∧ ∀ α ∈ ball (0 : ℝ) δ, ∀ x ∈ Ω, ‖F α x - F 0 x‖ ≤ M * |α| := by
  have hopen_prod : IsOpen ((univ : Set ℝ) ×ˢ W) := isOpen_univ.prod hW
  have hdF_cont : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦
      ‖fderiv ℝ (Function.uncurry F) p (1, 0)‖) (univ ×ˢ W) :=
    (((hF_cd.continuousOn_fderivWithin hopen_prod.uniqueDiffOn le_rfl).congr
      (fun p hp ↦ (fderivWithin_of_isOpen hopen_prod hp).symm)).clm_apply continuousOn_const).norm
  obtain ⟨M₀, hM₀⟩ := (isCompact_singleton.prod hΩ).exists_bound_of_continuousOn
    (hdF_cont.mono (Set.prod_mono (subset_univ _) hsub))
  let M : ℝ := max M₀ 0 + 1
  have hM_pos : 0 < M := by positivity
  obtain ⟨δ, hδ_pos, hδ_bd⟩ := exists_ball_forall_mem_of_continuousOn (B := M) hΩ hW hsub hdF_cont
    fun x hx ↦ by
      have hb := hM₀ (0, x) ⟨rfl, hx⟩; rw [Real.norm_of_nonneg (norm_nonneg _)] at hb
      dsimp only [M]; linarith [le_max_left M₀ 0]
  refine ⟨δ, M, hδ_pos, hM_pos.le, fun α hα x hx ↦ ?_⟩
  have hdiff : ∀ t ∈ ball (0 : ℝ) δ,
      HasDerivAt (fun s : ℝ ↦ F s x) (fderiv ℝ (Function.uncurry F) (t, x) (1, 0)) t := fun t _ ↦ by
    have hfd_t : HasFDerivAt (Function.uncurry F) (fderiv ℝ (Function.uncurry F) (t, x)) (t, x) :=
      ((hF_cd.differentiableOn one_ne_zero).differentiableAt
        (hopen_prod.mem_nhds ⟨trivial, hsub hx⟩)).hasFDerivAt
    have hline : HasDerivAt (fun s : ℝ ↦ (s, x)) ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin 2))) t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
    exact hfd_t.comp_hasDerivAt t hline
  have hmvt := (convex_ball (0 : ℝ) δ).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun t ht ↦ (hdiff t ht).hasFDerivAt.hasFDerivWithinAt)
    (fun t ht ↦ by rw [ContinuousLinearMap.norm_toSpanSingleton]; exact (hδ_bd t ht x hx).le)
    (mem_ball_self hδ_pos) hα
  simpa [Real.norm_eq_abs] using hmvt

private lemma contDiffOn_det_fderiv_slice {W : Set (EuclideanSpace ℝ (Fin 2))} (hW : IsOpen W)
    {T : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hT_cd : ContDiffOn ℝ 2 (Function.uncurry T) (univ ×ˢ W)) :
    ContDiffOn ℝ 1
      (Function.uncurry fun α x ↦ (fderiv ℝ (T α) x).det) (univ ×ˢ W) := by
  have hopen_prod : IsOpen ((univ : Set ℝ) ×ˢ W) := isOpen_univ.prod hW
  have hfd_cd : ContDiffOn ℝ 1 (fderiv ℝ (Function.uncurry T)) (univ ×ˢ W) :=
    (hT_cd.fderivWithin hopen_prod.uniqueDiffOn (by norm_num)).congr
      fun p hp ↦ (fderivWithin_of_isOpen hopen_prod hp).symm
  have hcomp_cd : ContDiffOn ℝ 1
      (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦
        (fderiv ℝ (Function.uncurry T) p).comp
          (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin 2)))) (univ ×ˢ W) :=
    ((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin 2))
      (ℝ × EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))).flip
        (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin 2)))).contDiff.comp_contDiffOn
      hfd_cd
  have hDT_cd : ContDiffOn ℝ 1
      (Function.uncurry fun α x ↦ fderiv ℝ (T α) x) (univ ×ˢ W) :=
    hcomp_cd.congr fun p hp ↦ fderiv_slice_eq hW hT_cd p.1 hp.2
  exact contDiff_det_clm_fin_two.comp_contDiffOn hDT_cd

private lemma reynolds_pointwise_slope_tendsto
    {Ω W : Set (EuclideanSpace ℝ (Fin 2))} (hW : IsOpen W) (hsub : Ω ⊆ W)
    {r : ℝ} (hr_pos : 0 < r) (hr_sub : cthickening r Ω ⊆ W)
    {T : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {V : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hT_zero : ∀ x, T 0 x = x)
    (hT_cd : ContDiffOn ℝ 2 (Function.uncurry T) (univ ×ˢ W))
    (hT_deriv : ∀ x ∈ W, HasDerivAt (fun α ↦ T α x) (V x) 0)
    (hV_cd : ContDiffOn ℝ 1 V W)
    {f : ℝ → EuclideanSpace ℝ (Fin 2) → ℂ}
    (hf_cd : ∀ᶠ α in 𝓝 (0 : ℝ), ContDiffOn ℝ 1 (f α) W)
    (hf_unif : TendstoUniformlyOn f (f 0) (𝓝 (0 : ℝ)) W)
    (hDf_unif : TendstoUniformlyOn (fun α x ↦ fderiv ℝ (f α) x) (fderiv ℝ (f 0)) (𝓝 (0 : ℝ)) W)
    (hT_near_ball : ∀ᶠ α in 𝓝 (0 : ℝ), ∀ x ∈ Ω, T α x ∈ closedBall x (r / 2))
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ Ω) :
    Tendsto
      (fun α : ℝ ↦ α⁻¹ • ((fderiv ℝ (T α) x).det • f α (T α x) - f α x))
      (𝓝[≠] (0 : ℝ))
      (𝓝 (TauCeti.PDE.divVec V x • f 0 x + fderiv ℝ (f 0) x (V x))) := by
  have hxW : x ∈ W := hsub hx
  have hf₀_cd : ContDiffOn ℝ 1 (f 0) W := hf_cd.self_of_nhds
  have hDf₀_cont : ContinuousOn (fderiv ℝ (f 0)) W :=
    (hf₀_cd.continuousOn_fderivWithin hW.uniqueDiffOn le_rfl).congr
      fun y hy ↦ (fderivWithin_of_isOpen hW hy).symm
  have hball_sub : closedBall x (r / 2) ⊆ cthickening r Ω := fun y hy ↦
    Metric.thickening_subset_cthickening r Ω
      (Metric.mem_thickening_iff.mpr ⟨x, hx, lt_of_le_of_lt (mem_closedBall.mp hy) (by linarith)⟩)
  have hT_lim : Tendsto (fun α ↦ T α x) (𝓝[≠] (0 : ℝ)) (𝓝 x) := by
    have h0 : Tendsto (fun α ↦ T α x) (𝓝[≠] (0 : ℝ)) (𝓝 (T 0 x)) :=
      (hT_deriv x hxW).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    rwa [hT_zero x] at h0
  have hdJ0 := hasDerivAt_det_fderiv_zero hW hT_zero hT_cd hT_deriv hV_cd hxW
  have hJ0 : (fderiv ℝ (T 0) x).det = 1 := by
    have heq : T 0 = id := funext hT_zero
    simp only [heq, fderiv_id, det_clm_fin_two, ContinuousLinearMap.id_apply, coordCLM,
      PiLp.proj_apply, PiLp.single_apply]; norm_num
  have hJ_slope : Tendsto (fun α : ℝ ↦ α⁻¹ * ((fderiv ℝ (T α) x).det - 1)) (𝓝[≠] (0 : ℝ))
      (𝓝 (TauCeti.PDE.divVec V x)) :=
    (hasDerivAt_iff_tendsto_slope.mp hdJ0).congr fun α ↦ by
      rw [slope_def_field, sub_zero, hJ0]; ring
  have hf_lim : Tendsto (fun α ↦ f α (T α x)) (𝓝[≠] (0 : ℝ)) (𝓝 (f 0 x)) := by
    have h1 : Tendsto (fun α ↦ f α (T α x) - f 0 (T α x)) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero, Metric.tendsto_nhds]
      intro ε hε
      filter_upwards [(Metric.tendstoUniformlyOn_iff.mp hf_unif ε hε).filter_mono
        nhdsWithin_le_nhds, hT_near_ball.filter_mono nhdsWithin_le_nhds] with α hα hTb
      simpa [dist_eq_norm, norm_sub_rev] using hα (T α x) (hr_sub (hball_sub (hTb x hx)))
    have h2 := ((hf₀_cd.continuousOn.continuousAt (hW.mem_nhds hxW)).tendsto).comp hT_lim
    simpa using h1.add h2
  have hterm1 : Tendsto (fun α : ℝ ↦ α⁻¹ • (((fderiv ℝ (T α) x).det - 1) • f α (T α x)))
      (𝓝[≠] (0 : ℝ)) (𝓝 (TauCeti.PDE.divVec V x • f 0 x)) :=
    (hJ_slope.smul hf_lim).congr fun α ↦ by rw [smul_smul]
  have hT_slope : Tendsto (fun α : ℝ ↦ α⁻¹ • (T α x - x)) (𝓝[≠] (0 : ℝ)) (𝓝 (V x)) :=
    (hasDerivAt_iff_tendsto_slope.mp (hT_deriv x hxW)).congr fun α ↦ by
      rw [slope_def_module, sub_zero, hT_zero x]
  have hlin_lim : Tendsto (fun α : ℝ ↦ α⁻¹ • (fderiv ℝ (f 0) x (T α x - x))) (𝓝[≠] (0 : ℝ))
      (𝓝 (fderiv ℝ (f 0) x (V x))) :=
    (((fderiv ℝ (f 0) x).continuous.tendsto (V x)).comp hT_slope).congr fun α ↦ by simp [map_smul]
  have hrem_lim : Tendsto
      (fun α : ℝ ↦ α⁻¹ • (f α (T α x) - f α x - fderiv ℝ (f 0) x (T α x - x)))
      (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero, Metric.tendsto_nhds]
    intro ε hε
    let δ₁ : ℝ := ε / (2 * (‖V x‖ + 1))
    have hδ₁_pos : 0 < δ₁ := by positivity
    obtain ⟨ρ, hρ_pos, hρ_bd⟩ := Metric.continuousAt_iff.mp
      (hDf₀_cont.continuousAt (hW.mem_nhds hxW)) (δ₁ / 2) (half_pos hδ₁_pos)
    let ρ' : ℝ := min (ρ / 2) (r / 2)
    have hρ'_pos : 0 < ρ' := lt_min (half_pos hρ_pos) (half_pos hr_pos)
    have hT_in_ρ' : ∀ᶠ α in 𝓝[≠] (0 : ℝ), ‖T α x - x‖ < ρ' := by
      filter_upwards [Metric.tendsto_nhds.mp hT_lim ρ' hρ'_pos] with α hα
      simpa [dist_eq_norm] using hα
    have hslope_bd : ∀ᶠ α in 𝓝[≠] (0 : ℝ), ‖α⁻¹ • (T α x - x)‖ ≤ ‖V x‖ + 1 := by
      filter_upwards [Metric.tendsto_nhds.mp hT_slope 1 zero_lt_one] with α hα
      rw [dist_eq_norm] at hα; linarith [norm_le_insert' (α⁻¹ • (T α x - x)) (V x)]
    filter_upwards [(Metric.tendstoUniformlyOn_iff.mp hDf_unif (δ₁ / 2)
      (half_pos hδ₁_pos)).filter_mono nhdsWithin_le_nhds,
      hf_cd.filter_mono nhdsWithin_le_nhds, hT_in_ρ', hslope_bd] with α hDf_α hfa hTρ' hsl
    have hball_ρ' : closedBall x ρ' ⊆ closedBall x (r / 2) :=
      Metric.closedBall_subset_closedBall (min_le_right _ _)
    have hmvt_rem : ‖f α (T α x) - f α x - fderiv ℝ (f 0) x (T α x - x)‖ ≤
        δ₁ * ‖T α x - x‖ :=
      (convex_closedBall x ρ').norm_image_sub_le_of_norm_fderiv_le'
        (fun y hy ↦ (hfa.differentiableOn one_ne_zero).differentiableAt
          (hW.mem_nhds (hr_sub (hball_sub (hball_ρ' hy)))))
        (fun y hy ↦ by
          have h1 := hDf_α y (hr_sub (hball_sub (hball_ρ' hy)))
          rw [dist_eq_norm, norm_sub_rev] at h1
          have h2 := hρ_bd (lt_of_le_of_lt ((mem_closedBall.mp hy).trans (min_le_left _ _))
            (half_lt_self hρ_pos))
          rw [dist_eq_norm] at h2
          calc ‖fderiv ℝ (f α) y - fderiv ℝ (f 0) x‖
              ≤ ‖fderiv ℝ (f α) y - fderiv ℝ (f 0) y‖ + ‖fderiv ℝ (f 0) y - fderiv ℝ (f 0) x‖ :=
                norm_sub_le_norm_sub_add_norm_sub _ _ _
            _ ≤ δ₁ / 2 + δ₁ / 2 := add_le_add h1.le h2.le
            _ = δ₁ := add_halves δ₁)
        (mem_closedBall_self hρ'_pos.le) (mem_closedBall.mpr (by rw [dist_eq_norm]; exact hTρ'.le))
    have hnorm_rem : ‖α⁻¹ • (f α (T α x) - f α x - fderiv ℝ (f 0) x (T α x - x))‖ < ε := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv]
      calc |α|⁻¹ * ‖f α (T α x) - f α x - fderiv ℝ (f 0) x (T α x - x)‖
          ≤ |α|⁻¹ * (δ₁ * ‖T α x - x‖) :=
            mul_le_mul_of_nonneg_left hmvt_rem (inv_nonneg.mpr (abs_nonneg _))
        _ = δ₁ * ‖α⁻¹ • (T α x - x)‖ := by rw [norm_smul, Real.norm_eq_abs, abs_inv]; ring
        _ ≤ δ₁ * (‖V x‖ + 1) := mul_le_mul_of_nonneg_left hsl hδ₁_pos.le
        _ = ε / 2 := by
            dsimp only [δ₁]
            have hden : 2 * (‖V x‖ + 1) ≠ 0 := by positivity
            field_simp [hden]
        _ < ε := half_lt_self hε
    simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using hnorm_rem
  have hterm2 : Tendsto (fun α : ℝ ↦ α⁻¹ • (f α (T α x) - f α x)) (𝓝[≠] (0 : ℝ))
      (𝓝 (fderiv ℝ (f 0) x (V x))) := by
    have hsum := hrem_lim.add hlin_lim; rw [zero_add] at hsum
    exact hsum.congr fun α ↦ by rw [← smul_add, sub_add_cancel]
  refine (hterm1.add hterm2).congr fun α ↦ ?_
  rw [← smul_add, sub_smul, one_smul]; congr 1; abel

private lemma reynolds_dominated_bound {Ω W : Set (EuclideanSpace ℝ (Fin 2))} (hW : IsOpen W)
    {r MJ MT Mf MDf : ℝ} (hr_pos : 0 < r) (hr_sub : cthickening r Ω ⊆ W)
    (hMJ_nn : 0 ≤ MJ) (hMDf_nn : 0 ≤ MDf)
    {T : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {f : ℝ → EuclideanSpace ℝ (Fin 2) → ℂ} {α : ℝ} (hα_ne : α ≠ 0)
    (hfa : ContDiffOn ℝ 1 (f α) W) (hTb : ∀ x ∈ Ω, T α x ∈ closedBall x (r / 2))
    (hT_lip : ∀ x ∈ Ω, ‖T α x - x‖ ≤ MT * |α|)
    (hJ_lip : ∀ x ∈ Ω, |(fderiv ℝ (T α) x).det - 1| ≤ MJ * |α|)
    (hf_bd : ∀ y ∈ cthickening r Ω, ‖f α y‖ ≤ Mf)
    (hDf_bd : ∀ y ∈ cthickening r Ω, ‖fderiv ℝ (f α) y‖ ≤ MDf)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ Ω) :
    ‖α⁻¹ • ((fderiv ℝ (T α) x).det • f α (T α x) - f α x)‖ ≤ MJ * Mf + MDf * MT := by
  have hball_sub : closedBall x (r / 2) ⊆ cthickening r Ω := fun y hy ↦
    Metric.thickening_subset_cthickening r Ω
      (Metric.mem_thickening_iff.mpr ⟨x, hx, lt_of_le_of_lt (mem_closedBall.mp hy) (by linarith)⟩)
  have hmvt_f : ‖f α (T α x) - f α x‖ ≤ MDf * ‖T α x - x‖ :=
    (convex_closedBall x (r / 2)).norm_image_sub_le_of_norm_fderiv_le
      (fun y hy ↦ (hfa.differentiableOn one_ne_zero).differentiableAt
        (hW.mem_nhds (hr_sub (hball_sub hy))))
      (fun y hy ↦ hDf_bd y (hball_sub hy)) (mem_closedBall_self (half_pos hr_pos).le) (hTb x hx)
  have hsplit : (fderiv ℝ (T α) x).det • f α (T α x) - f α x =
      ((fderiv ℝ (T α) x).det - 1) • f α (T α x) + (f α (T α x) - f α x) := by
    rw [sub_smul, one_smul]; abel
  have hnorm_g : ‖(fderiv ℝ (T α) x).det • f α (T α x) - f α x‖ ≤
      (MJ * Mf + MDf * MT) * |α| := by
    calc ‖(fderiv ℝ (T α) x).det • f α (T α x) - f α x‖
        ≤ ‖((fderiv ℝ (T α) x).det - 1) • f α (T α x)‖ + ‖f α (T α x) - f α x‖ := by
          rw [hsplit]; exact norm_add_le _ _
      _ = |(fderiv ℝ (T α) x).det - 1| * ‖f α (T α x)‖ + ‖f α (T α x) - f α x‖ := by
          rw [norm_smul, Real.norm_eq_abs]
      _ ≤ (MJ * |α|) * Mf + MDf * (MT * |α|) :=
          add_le_add (mul_le_mul (hJ_lip x hx) (hf_bd (T α x) (hball_sub (hTb x hx)))
              (norm_nonneg _) (mul_nonneg hMJ_nn (abs_nonneg _)))
            (hmvt_f.trans (mul_le_mul_of_nonneg_left (hT_lip x hx) hMDf_nn))
      _ = (MJ * Mf + MDf * MT) * |α| := by ring
  rw [norm_smul, Real.norm_eq_abs, abs_inv]
  calc |α|⁻¹ * ‖(fderiv ℝ (T α) x).det • f α (T α x) - f α x‖
      ≤ |α|⁻¹ * ((MJ * Mf + MDf * MT) * |α|) :=
        mul_le_mul_of_nonneg_left hnorm_g (inv_nonneg.mpr (abs_nonneg _))
    _ = MJ * Mf + MDf * MT := by field_simp [abs_ne_zero.mpr hα_ne]

/-- **Reynolds Transport / Eulerian Shape Derivative**:
for a compact smooth-boundary planar domain `Ω ⊆ W` (`W` open), an ambient `C²` deformation family
`T` with `T 0 = id`, `InjOn (T α) Ω` near `α = 0`, and velocity `V = ∂_α|_{α=0} T`, and a family of
`C¹` integrands `f α` on `W` converging uniformly with their first derivatives to `f 0` as `α → 0`,
$$\left.\frac{\mathrm{d}}{\mathrm{d}\alpha}\right|_{\alpha=0}
\left(\int_{T_\alpha(\Omega) \setminus \Omega} f_\alpha -
\int_{\Omega \setminus T_\alpha(\Omega)} f_\alpha\right) =
\int_{\partial\Omega} f_0(\mathbf{x}) \langle \mathbf{V}(\mathbf{x}), \hat{\mathbf{i}}_n(\mathbf{x})
\rangle\,d\sigma(\mathbf{x}).$$ -/
theorem hasDerivAt_sdiffIntegral_reynolds {Ω W : Set (EuclideanSpace ℝ (Fin 2))}
    (hΩ : TauCeti.PDE.IsCompactSmoothDomain Ω) (hW : IsOpen W) (hsub : Ω ⊆ W)
    {T : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {V : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hT_zero : ∀ x, T 0 x = x) (hT_inj : ∀ᶠ α in 𝓝 (0 : ℝ), InjOn (T α) Ω)
    (hT_cd : ContDiffOn ℝ 2 (Function.uncurry T) (univ ×ˢ W))
    (hT_deriv : ∀ x ∈ W, HasDerivAt (fun α ↦ T α x) (V x) 0) (hV_cd : ContDiffOn ℝ 1 V W)
    {f : ℝ → EuclideanSpace ℝ (Fin 2) → ℂ}
    (hf_cd : ∀ᶠ α in 𝓝 (0 : ℝ), ContDiffOn ℝ 1 (f α) W)
    (hf_unif : TendstoUniformlyOn f (f 0) (𝓝 (0 : ℝ)) W)
    (hDf_unif : TendstoUniformlyOn (fun α x ↦ fderiv ℝ (f α) x) (fderiv ℝ (f 0)) (𝓝 (0 : ℝ)) W) :
    HasDerivAt (fun α ↦ sdiffIntegral Ω (T α '' Ω) (f α))
      (∫ x, f 0 x * (⟪V x, TauCeti.PDE.boundaryOutwardUnitNormal Ω x⟫_ℝ : ℂ)
        ∂TauCeti.PDE.surfaceMeasure Ω) 0 := by
  have hopen_prod : IsOpen ((univ : Set ℝ) ×ˢ W) := isOpen_univ.prod hW
  have hf₀_cd : ContDiffOn ℝ 1 (f 0) W := hf_cd.self_of_nhds
  obtain ⟨r, hr_pos, hr_sub⟩ := hΩ.isCompact.exists_cthickening_subset_open hW hsub
  have hK_cpt : IsCompact (cthickening r Ω) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_cthickening hΩ.isBounded.cthickening
  have hball_sub : ∀ x ∈ Ω, closedBall x (r / 2) ⊆ cthickening r Ω := fun x hx y hy ↦
    Metric.thickening_subset_cthickening r Ω
      (Metric.mem_thickening_iff.mpr ⟨x, hx, lt_of_le_of_lt (mem_closedBall.mp hy) (by linarith)⟩)
  have hJ_cd := contDiffOn_det_fderiv_slice hW hT_cd
  have hJ_zero : ∀ x, (fderiv ℝ (T 0) x).det = 1 := fun x ↦ by
    have heq : T 0 = id := funext hT_zero
    simp only [heq, fderiv_id, det_clm_fin_two, ContinuousLinearMap.id_apply, coordCLM,
      PiLp.proj_apply, PiLp.single_apply]; norm_num
  have hT_cont := hT_cd.continuousOn
  have hJ_cont := hJ_cd.continuousOn
  obtain ⟨δ_ball, hδ_ball_pos, hδ_ball_bd⟩ := exists_ball_forall_mem_of_continuousOn
    (B := r / 2) hΩ.isCompact hW hsub (hT_cont.sub continuousOn_snd).norm
    fun x _ ↦ by change ‖T 0 x - x‖ < r / 2; simp [hT_zero x, half_pos hr_pos]
  have hT_near_ball : ∀ᶠ α in 𝓝 (0 : ℝ), ∀ x ∈ Ω, T α x ∈ closedBall x (r / 2) := by
    filter_upwards [ball_mem_nhds 0 hδ_ball_pos] with α hα x hx
    rw [mem_closedBall, dist_eq_norm]; exact (hδ_ball_bd α hα x hx).le
  obtain ⟨δ_posJ, hδ_posJ_pos, hδ_posJ_bd⟩ := exists_ball_forall_mem_of_continuousOn
    (B := (-1 / 2 : ℝ)) hΩ.isCompact hW hsub hJ_cont.neg
    fun x _ ↦ by change -(fderiv ℝ (T 0) x).det < -1 / 2; rw [hJ_zero x]; norm_num
  have hJ_near_pos : ∀ᶠ α in 𝓝 (0 : ℝ), ∀ x ∈ Ω, 0 ≤ (fderiv ℝ (T α) x).det := by
    filter_upwards [ball_mem_nhds 0 hδ_posJ_pos] with α hα x hx
    have h : -(fderiv ℝ (T α) x).det < -1 / 2 := hδ_posJ_bd α hα x hx; linarith
  obtain ⟨δT, MT, hδT_pos, hMT_nn, hT_lip_bd⟩ :=
    exists_unif_lip_param hΩ.isCompact hW hsub (hT_cd.of_le (by norm_num))
  obtain ⟨δJ, MJ, hδJ_pos, hMJ_nn, hJ_lip_bd⟩ := exists_unif_lip_param hΩ.isCompact hW hsub hJ_cd
  obtain ⟨Mf₀, hMf₀⟩ := hK_cpt.exists_bound_of_continuousOn (hf₀_cd.continuousOn.mono hr_sub)
  have hDf₀_cont : ContinuousOn (fderiv ℝ (f 0)) W :=
    (hf₀_cd.continuousOn_fderivWithin hW.uniqueDiffOn le_rfl).congr
      fun x hx ↦ (fderivWithin_of_isOpen hW hx).symm
  obtain ⟨MDf₀, hMDf₀⟩ := hK_cpt.exists_bound_of_continuousOn (hDf₀_cont.mono hr_sub)
  have hf_bdd_near : ∀ᶠ α in 𝓝 (0 : ℝ), ∀ y ∈ cthickening r Ω, ‖f α y‖ ≤ max Mf₀ 0 + 1 := by
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hf_unif 1 zero_lt_one] with α hα y hy
    have h1 := hα y (hr_sub hy); rw [dist_eq_norm, norm_sub_rev] at h1
    linarith [hMf₀ y hy, le_max_left Mf₀ 0, norm_le_insert' (f α y) (f 0 y)]
  have hDf_bdd_near :
      ∀ᶠ α in 𝓝 (0 : ℝ), ∀ y ∈ cthickening r Ω, ‖fderiv ℝ (f α) y‖ ≤ max MDf₀ 0 + 1 := by
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hDf_unif 1 zero_lt_one] with α hα y hy
    have h1 := hα y (hr_sub hy); rw [dist_eq_norm, norm_sub_rev] at h1
    linarith [hMDf₀ y hy, le_max_left MDf₀ 0, norm_le_insert' (fderiv ℝ (f α) y) (fderiv ℝ (f 0) y)]
  have hg_int_near : ∀ᶠ α in 𝓝 (0 : ℝ),
      IntegrableOn (fun x ↦ (fderiv ℝ (T α) x).det • f α (T α x) - f α x) Ω := by
    filter_upwards [hf_cd, hT_near_ball] with α hfa hTb
    have hT_on_Ω : ContinuousOn (T α) Ω :=
      hT_cont.comp (continuousOn_const.prodMk continuousOn_id) fun x hx ↦ ⟨trivial, hsub hx⟩
    have hJ_on_Ω : ContinuousOn (fun x ↦ (fderiv ℝ (T α) x).det) Ω :=
      hJ_cont.comp (continuousOn_const.prodMk continuousOn_id) fun x hx ↦ ⟨trivial, hsub hx⟩
    have hfa_T : ContinuousOn (fun x ↦ f α (T α x)) Ω :=
      hfa.continuousOn.comp hT_on_Ω fun x hx ↦ hr_sub (hball_sub x hx (hTb x hx))
    exact ((hJ_on_Ω.smul hfa_T).sub (hfa.continuousOn.mono hsub)).integrableOn_compact hΩ.isCompact
  have hsdiff_eq_near : ∀ᶠ α in 𝓝 (0 : ℝ),
      sdiffIntegral Ω (T α '' Ω) (f α) =
        ∫ x in Ω, ((fderiv ℝ (T α) x).det • f α (T α x) - f α x) := by
    filter_upwards [hT_inj, hT_near_ball, hJ_near_pos, hf_cd] with α hinj hTb hJp hfa
    have hT_fderiv : ∀ x ∈ Ω, HasFDerivWithinAt (T α) (fderiv ℝ (T α) x) Ω x := fun x hx ↦
      (((hT_cd.differentiableOn (by norm_num)).differentiableAt
        (hopen_prod.mem_nhds ⟨trivial, hsub hx⟩)).comp x
        ((differentiableAt_const α).prodMk differentiableAt_id)).hasFDerivAt.hasFDerivWithinAt
    have hT_on_Ω : ContinuousOn (T α) Ω :=
      hT_cont.comp (continuousOn_const.prodMk continuousOn_id) fun x hx ↦ ⟨trivial, hsub hx⟩
    have hJ_on_Ω : ContinuousOn (fun x ↦ (fderiv ℝ (T α) x).det) Ω :=
      hJ_cont.comp (continuousOn_const.prodMk continuousOn_id) fun x hx ↦ ⟨trivial, hsub hx⟩
    have hf_union : IntegrableOn (f α) (Ω ∪ T α '' Ω) := by
      have hsub_K : Ω ∪ T α '' Ω ⊆ cthickening r Ω :=
        union_subset (self_subset_cthickening (E := Ω))
          (image_subset_iff.mpr fun x hx ↦ hball_sub x hx (hTb x hx))
      exact (hfa.continuousOn.mono (hsub_K.trans hr_sub)).integrableOn_compact
        (hΩ.isCompact.union (hΩ.isCompact.image_of_continuousOn hT_on_Ω))
    have hint_det : IntegrableOn (fun x ↦ (fderiv ℝ (T α) x).det • f α (T α x)) Ω :=
      (hJ_on_Ω.smul (hfa.continuousOn.comp hT_on_Ω
        fun x hx ↦ hr_sub (hball_sub x hx (hTb x hx)))).integrableOn_compact hΩ.isCompact
    exact sdiffIntegral_image_eq_integral_det_fderiv hΩ.isClosed.measurableSet
      hinj hT_fderiv hJp hf_union hint_det
  rw [← integral_divVec_complex_smul_eq_surface hΩ hW hsub hf₀_cd hV_cd,
    hasDerivAt_iff_tendsto_slope]
  have hslope_eq : (fun α : ℝ ↦ (α - 0)⁻¹ • (sdiffIntegral Ω (T α '' Ω) (f α) -
      sdiffIntegral Ω (T 0 '' Ω) (f 0))) =ᶠ[𝓝[≠] (0 : ℝ)]
      (fun α : ℝ ↦ ∫ x in Ω, α⁻¹ • ((fderiv ℝ (T α) x).det • f α (T α x) - f α x)) := by
    have h0_eq : sdiffIntegral Ω (T 0 '' Ω) (f 0) = 0 := by
      have h0 := hsdiff_eq_near.self_of_nhds
      have hz : ∫ x in Ω, ((fderiv ℝ (T 0) x).det • f 0 (T 0 x) - f 0 x) = 0 := by
        simp [hJ_zero, hT_zero]
      rwa [hz] at h0
    filter_upwards [hsdiff_eq_near.filter_mono nhdsWithin_le_nhds] with α h1
    rw [sub_zero, h1, h0_eq, sub_zero, ← integral_smul]
  refine Tendsto.congr' hslope_eq.symm ?_
  have hδT_nhds : ∀ᶠ α in 𝓝 (0 : ℝ), α ∈ ball (0 : ℝ) δT := ball_mem_nhds 0 hδT_pos
  have hδJ_nhds : ∀ᶠ α in 𝓝 (0 : ℝ), α ∈ ball (0 : ℝ) δJ := ball_mem_nhds 0 hδJ_pos
  have hdom : ∀ᶠ α in 𝓝[≠] (0 : ℝ), ∀ᵐ x ∂(volume.restrict Ω),
      ‖α⁻¹ • ((fderiv ℝ (T α) x).det • f α (T α x) - f α x)‖ ≤
        MJ * (max Mf₀ 0 + 1) + (max MDf₀ 0 + 1) * MT := by
    have hMDf_nn : 0 ≤ max MDf₀ 0 + 1 := by linarith [le_max_right MDf₀ 0]
    have hcomb := hδT_nhds.and (hδJ_nhds.and
      (hT_near_ball.and (hf_bdd_near.and (hDf_bdd_near.and hf_cd))))
    filter_upwards [hcomb.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with
      α ⟨hαT, hαJ, hTb, hf_bd, hDf_bd, hfa⟩ hα_ne
    filter_upwards [ae_restrict_mem hΩ.isClosed.measurableSet] with x hx
    exact reynolds_dominated_bound hW hr_pos hr_sub hMJ_nn hMDf_nn hα_ne hfa hTb
      (fun y hy ↦ by simpa [hT_zero y] using hT_lip_bd α hαT y hy)
      (fun y hy ↦ by simpa [hJ_zero y] using hJ_lip_bd α hαJ y hy) hf_bd hDf_bd hx
  have haesm : ∀ᶠ α in 𝓝[≠] (0 : ℝ), AEStronglyMeasurable
      (fun x ↦ α⁻¹ • ((fderiv ℝ (T α) x).det • f α (T α x) - f α x)) (volume.restrict Ω) := by
    filter_upwards [hg_int_near.filter_mono nhdsWithin_le_nhds] with α h using
      h.aestronglyMeasurable.const_smul α⁻¹
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    (fun _ ↦ MJ * (max Mf₀ 0 + 1) + (max MDf₀ 0 + 1) * MT)
    haesm hdom (integrableOn_const hΩ.isCompact.measure_lt_top.ne) ?_
  filter_upwards [ae_restrict_mem hΩ.isClosed.measurableSet] with x hx using
    reynolds_pointwise_slope_tendsto hW hsub hr_pos hr_sub hT_zero hT_cd hT_deriv hV_cd
      hf_cd hf_unif hDf_unif hT_near_ball hx

end ReynoldsTransport

/-! ### 3. Boundary Electromagnetic Interface Formula -/

section BoundaryInterfaceFormula

/-- **Planar Orthonormal Normal–Tangential Frame Decomposition**: at any smooth boundary point
`x ∈ frontier (interior Ω)` with outward unit normal `n` and counterclockwise unit tangent `t`,
every bilinear dot product `u · v` on `ℂ²` decomposes as `(u · n)(v · n) + (u · t)(v · t)`. -/
theorem planarBilinDot_orthonormal_frame {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    (hU : TauCeti.PDE.IsSmoothBoundedDomain (interior Ω))
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ frontier (interior Ω))
    (u v : EuclideanSpace ℂ (Fin 2)) :
    Elasticity.planarBilinDot u v =
      Elasticity.planarBilinDot u (realVecToComplex2 (TauCeti.PDE.boundaryOutwardUnitNormal Ω x)) *
        Elasticity.planarBilinDot v
          (realVecToComplex2 (TauCeti.PDE.boundaryOutwardUnitNormal Ω x)) +
      Elasticity.planarBilinDot u (realVecToComplex2 (boundaryCCWUnitTangent Ω x)) *
        Elasticity.planarBilinDot v (realVecToComplex2 (boundaryCCWUnitTangent Ω x)) := by
  set n := TauCeti.PDE.boundaryOutwardUnitNormal Ω x
  have hn_norm : ‖n‖ = 1 := TauCeti.PDE.norm_boundaryOutwardUnitNormal (by decide) hU hx
  have hn_sq : (n 0 : ℂ) ^ 2 + (n 1 : ℂ) ^ 2 = 1 := by
    have hreal : n 0 ^ 2 + n 1 ^ 2 = 1 := by
      have h1 : ‖n‖ ^ 2 = 1 := by rw [hn_norm, one_pow]
      rwa [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] at h1
    exact_mod_cast hreal
  simp only [Elasticity.planarBilinDot_def, realVecToComplex2_apply,
    boundaryCCWUnitTangent_zero_coord, boundaryCCWUnitTangent_one_coord, Complex.ofReal_neg]
  calc u 0 * v 0 + u 1 * v 1
      = (u 0 * v 0 + u 1 * v 1) * ((n 0 : ℂ) ^ 2 + (n 1 : ℂ) ^ 2) := by rw [hn_sq, mul_one]
    _ = (u 0 * (n 0 : ℂ) + u 1 * (n 1 : ℂ)) * (v 0 * (n 0 : ℂ) + v 1 * (n 1 : ℂ)) +
          (u 0 * -(n 1 : ℂ) + u 1 * (n 0 : ℂ)) * (v 0 * -(n 1 : ℂ) + v 1 * (n 0 : ℂ)) := by ring

/-- **Boundary Electromagnetic Interface Formula (`\label{eqn_f_fin}`, lines 402–406)**:
along a smooth dielectric interface `x ∈ frontier Ω` separating background permittivity `ε₀` from
dielectric permittivity `ε_d = ε₀ * ε_r` (`ω ≠ 0`, `ε₀ ≠ 0`, `ε_r ≠ 0`), normal electric
displacement continuity `ε₀ (E_f_air · n) = ε₀ ε_r (E_f_die · n)` yields
$$\mathbf{E}_a^{\mathrm{air}}(\mathbf{x}) \cdot \mathbf{E}_f^{\mathrm{die}}(\mathbf{x}) =
\frac{1}{\varepsilon_r}(\mathbf{E}_a^{\mathrm{air}}(\mathbf{x}) \cdot \hat{\mathbf{i}}_n)
(\mathbf{E}_f^{\mathrm{air}}(\mathbf{x}) \cdot \hat{\mathbf{i}}_n) +
(\mathbf{E}_a^{\mathrm{air}}(\mathbf{x}) \cdot \hat{\mathbf{i}}_t)
(\mathbf{E}_f^{\mathrm{die}}(\mathbf{x}) \cdot \hat{\mathbf{i}}_t).$$ -/
theorem planarBilinDot_interface_formula {Ω U_air U_die : Set (EuclideanSpace ℝ (Fin 2))}
    (hΩ : TauCeti.PDE.IsCompactSmoothDomain Ω) {ε₀ ε_r : ℂ} {μ₀ ω : ℝ}
    {E_a_air E_f_air E_f_die : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)}
    {H_f_air H_f_die : EuclideanSpace ℝ (Fin 2) → ℂ}
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ frontier Ω)
    (hx_air : x ∈ U_air) (hx_die : x ∈ U_die)
    (hH_air : DifferentiableAt ℝ H_f_air x) (hH_die : DifferentiableAt ℝ H_f_die x)
    (hmax_air : SatisfiesTEzMaxwell U_air (fun _ ↦ ε₀) μ₀ 0 ω E_f_air H_f_air)
    (hmax_die : SatisfiesTEzMaxwell U_die (fun _ ↦ ε₀ * ε_r) μ₀ 0 ω E_f_die H_f_die)
    (htrace : ∀ y ∈ frontier Ω, H_f_air y = H_f_die y)
    (hω : ω ≠ 0) (hε₀ : ε₀ ≠ 0) (hε_r : ε_r ≠ 0) :
    Elasticity.planarBilinDot (E_a_air x) (E_f_die x) =
      ε_r⁻¹ * (Elasticity.planarBilinDot (E_a_air x)
          (realVecToComplex2 (TauCeti.PDE.boundaryOutwardUnitNormal Ω x)) *
        Elasticity.planarBilinDot (E_f_air x)
          (realVecToComplex2 (TauCeti.PDE.boundaryOutwardUnitNormal Ω x))) +
      Elasticity.planarBilinDot (E_a_air x) (realVecToComplex2 (boundaryCCWUnitTangent Ω x)) *
        Elasticity.planarBilinDot (E_f_die x) (realVecToComplex2 (boundaryCCWUnitTangent Ω x)) := by
  have hdisp := normal_displacement_continuity_of_magnetic_trace
    hΩ hx hx_air hx_die hH_air hH_die hmax_air hmax_die htrace hω hε₀ (mul_ne_zero hε₀ hε_r)
  have hnorm_rel : Elasticity.planarBilinDot (E_f_die x)
        (realVecToComplex2 (TauCeti.PDE.boundaryOutwardUnitNormal Ω x)) =
      ε_r⁻¹ * Elasticity.planarBilinDot (E_f_air x)
        (realVecToComplex2 (TauCeti.PDE.boundaryOutwardUnitNormal Ω x)) := by
    have h2 : Elasticity.planarBilinDot (E_f_air x)
          (realVecToComplex2 (TauCeti.PDE.boundaryOutwardUnitNormal Ω x)) =
        ε_r * Elasticity.planarBilinDot (E_f_die x)
          (realVecToComplex2 (TauCeti.PDE.boundaryOutwardUnitNormal Ω x)) :=
      mul_left_cancel₀ hε₀ (by simpa [mul_assoc] using hdisp)
    rw [h2, inv_mul_cancel_left₀ hε_r]
  have hx_int : x ∈ frontier (interior Ω) := by rwa [hΩ.frontier_interior]
  rw [planarBilinDot_orthonormal_frame hΩ.isSmoothBoundedDomain_interior hx_int
    (E_a_air x) (E_f_die x), hnorm_rel]
  ring

end BoundaryInterfaceFormula

/-! ### 4. Similarity Functional Gradients for Rotation, Expansion, Translation, and Affine Maps -/

section SimilarityBoundaryGradients

/-- Boundary shape-gradient integral
$$j \omega (\varepsilon_i - \varepsilon_0)
\int_{\partial\Omega} (\mathbf{E}_a(\mathbf{x}) \cdot \mathbf{E}_f(\mathbf{x}))\,
w(\mathbf{x})\,d\sigma(\mathbf{x})$$
with geometric boundary weight function `w : ℝ² → ℝ`. -/
def similarityBoundaryGrad (ω : ℝ) (ε₀ ε_i : ℂ) (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (w : EuclideanSpace ℝ (Fin 2) → ℝ)
    (E_a E_f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)) : ℂ :=
  Complex.I * (ω : ℂ) * (ε_i - ε₀) *
    ∫ x, Elasticity.planarBilinDot (E_a x) (E_f x) * (w x : ℂ) ∂TauCeti.PDE.surfaceMeasure Ω

/-- Definitional unfolding of `similarityBoundaryGrad`. -/
lemma similarityBoundaryGrad_def (ω : ℝ) (ε₀ ε_i : ℂ) (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (w : EuclideanSpace ℝ (Fin 2) → ℝ)
    (E_a E_f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)) :
    similarityBoundaryGrad ω ε₀ ε_i Ω w E_a E_f =
      Complex.I * (ω : ℂ) * (ε_i - ε₀) *
        ∫ x, Elasticity.planarBilinDot (E_a x) (E_f x) * (w x : ℂ)
          ∂TauCeti.PDE.surfaceMeasure Ω := rfl

private def complexCoordCLM (i : Fin 2) : EuclideanSpace ℂ (Fin 2) →L[ℝ] ℂ :=
  PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Fin 2 ↦ ℂ) i

private lemma contDiffOn_complex_coord {W : Set (EuclideanSpace ℝ (Fin 2))}
    {E : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)}
    (hE : ContDiffOn ℝ 1 E W) (i : Fin 2) : ContDiffOn ℝ 1 (fun x ↦ complexCoordCLM i (E x)) W :=
  (complexCoordCLM i).contDiff.comp_contDiffOn hE

private lemma fderiv_bilinDot_mul_const {W : Set (EuclideanSpace ℝ (Fin 2))} (hW : IsOpen W)
    (c₀ : ℂ) {E_a E_b : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)}
    (hEa : ContDiffOn ℝ 1 E_a W) (hEb : ContDiffOn ℝ 1 E_b W)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ W) :
    fderiv ℝ (fun y ↦ c₀ * Elasticity.planarBilinDot (E_a y) (E_b y)) x =
      c₀ • ((complexCoordCLM 0 (E_a x) • (complexCoordCLM 0).comp (fderiv ℝ E_b x) +
          complexCoordCLM 0 (E_b x) • (complexCoordCLM 0).comp (fderiv ℝ E_a x)) +
         (complexCoordCLM 1 (E_a x) • (complexCoordCLM 1).comp (fderiv ℝ E_b x) +
          complexCoordCLM 1 (E_b x) • (complexCoordCLM 1).comp (fderiv ℝ E_a x))) := by
  have hEa_at : DifferentiableAt ℝ E_a x :=
    (hEa.differentiableOn one_ne_zero).differentiableAt (hW.mem_nhds hx)
  have hEb_at : DifferentiableAt ℝ E_b x :=
    (hEb.differentiableOn one_ne_zero).differentiableAt (hW.mem_nhds hx)
  have hc_a : ∀ i : Fin 2, HasFDerivAt (fun y ↦ complexCoordCLM i (E_a y))
      ((complexCoordCLM i).comp (fderiv ℝ E_a x)) x := fun i ↦
    (complexCoordCLM i).hasFDerivAt.comp x hEa_at.hasFDerivAt
  have hc_b : ∀ i : Fin 2, HasFDerivAt (fun y ↦ complexCoordCLM i (E_b y))
      ((complexCoordCLM i).comp (fderiv ℝ E_b x)) x := fun i ↦
    (complexCoordCLM i).hasFDerivAt.comp x hEb_at.hasFDerivAt
  have htot : HasFDerivAt
      (fun y ↦ c₀ • (complexCoordCLM 0 (E_a y) * complexCoordCLM 0 (E_b y) +
        complexCoordCLM 1 (E_a y) * complexCoordCLM 1 (E_b y)))
      (c₀ • ((complexCoordCLM 0 (E_a x) • (complexCoordCLM 0).comp (fderiv ℝ E_b x) +
          complexCoordCLM 0 (E_b x) • (complexCoordCLM 0).comp (fderiv ℝ E_a x)) +
         (complexCoordCLM 1 (E_a x) • (complexCoordCLM 1).comp (fderiv ℝ E_b x) +
          complexCoordCLM 1 (E_b x) • (complexCoordCLM 1).comp (fderiv ℝ E_a x)))) x :=
    (((hc_a 0).mul (hc_b 0)).add ((hc_a 1).mul (hc_b 1))).const_smul c₀
  have heq : (fun y ↦ c₀ * Elasticity.planarBilinDot (E_a y) (E_b y)) =
      fun y ↦ c₀ • (complexCoordCLM 0 (E_a y) * complexCoordCLM 0 (E_b y) +
        complexCoordCLM 1 (E_a y) * complexCoordCLM 1 (E_b y)) := by
    ext y; simp [Elasticity.planarBilinDot_def, complexCoordCLM, smul_eq_mul]
  rw [heq, htot.fderiv]

private lemma tendstoUniformlyOn_fderiv_bilinDot
    {K W₀ W : Set (EuclideanSpace ℝ (Fin 2))} (hK_cpt : IsCompact K)
    (hW₀_sub_K : W₀ ⊆ K) (hK_sub_W : K ⊆ W) (hW_open : IsOpen W)
    (c₀ : ℂ) {E_a : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)}
    {E_f : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)}
    (hEa_cd : ContDiffOn ℝ 1 E_a W) (hEf_cd : ∀ᶠ α in 𝓝 (0 : ℝ), ContDiffOn ℝ 1 (E_f α) W)
    (hEf_unif : TendstoUniformlyOn E_f (E_f 0) (𝓝 (0 : ℝ)) W)
    (hDEf_unif : TendstoUniformlyOn (fun α x ↦ fderiv ℝ (E_f α) x) (fderiv ℝ (E_f 0))
      (𝓝 (0 : ℝ)) W) :
    TendstoUniformlyOn
      (fun α x ↦ fderiv ℝ (fun y ↦ c₀ * Elasticity.planarBilinDot (E_a y) (E_f α y)) x)
      (fderiv ℝ (fun y ↦ c₀ * Elasticity.planarBilinDot (E_a y) (E_f 0 y))) (𝓝 (0 : ℝ)) W₀ := by
  have hW₀_sub_W : W₀ ⊆ W := hW₀_sub_K.trans hK_sub_W
  obtain ⟨MEa, hMEa⟩ := hK_cpt.exists_bound_of_continuousOn (hEa_cd.continuousOn.mono hK_sub_W)
  have hDEa_cont : ContinuousOn (fderiv ℝ E_a) W :=
    (hEa_cd.continuousOn_fderivWithin hW_open.uniqueDiffOn le_rfl).congr
      fun x hx ↦ (fderivWithin_of_isOpen hW_open hx).symm
  obtain ⟨MDEa, hMDEa⟩ := hK_cpt.exists_bound_of_continuousOn (hDEa_cont.mono hK_sub_W)
  have hEf₀_cd : ContDiffOn ℝ 1 (E_f 0) W := hEf_cd.self_of_nhds
  rw [Metric.tendstoUniformlyOn_iff] at hEf_unif hDEf_unif ⊢
  intro ε hε
  let M : ℝ := max (max MEa MDEa) 0 + 1
  let B : ℝ := 3 * (‖c₀‖ + 1) * M
  have hM_pos : 0 < M := by positivity
  have hB_pos : 0 < B := by positivity
  have hp_le : ∀ i : Fin 2, ‖complexCoordCLM i‖ ≤ 1 := fun i ↦
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      fun v ↦ by rw [one_mul]; change ‖v.ofLp i‖ ≤ ‖v‖; exact PiLp.norm_apply_le v i
  filter_upwards [hEf_cd, hEf_unif (ε / (2 * B)) (div_pos hε (by positivity)),
    hDEf_unif (ε / (2 * B)) (div_pos hε (by positivity))] with α hEfα hEf_d hDEf_d x hx
  have hxK : x ∈ K := hW₀_sub_K hx
  have hxW : x ∈ W := hW₀_sub_W hx
  rw [dist_eq_norm, norm_sub_rev,
    fderiv_bilinDot_mul_const hW_open c₀ hEa_cd hEfα hxW,
    fderiv_bilinDot_mul_const hW_open c₀ hEa_cd hEf₀_cd hxW]
  have ha_le : ∀ i : Fin 2, ‖complexCoordCLM i (E_a x)‖ ≤ M := fun i ↦
    (PiLp.norm_apply_le (E_a x) i).trans ((hMEa x hxK).trans
      (by dsimp only [M]; linarith [le_max_left MEa MDEa, le_max_left (max MEa MDEa) 0]))
  have hDa_le : ∀ i : Fin 2, ‖(complexCoordCLM i).comp (fderiv ℝ E_a x)‖ ≤ M := fun i ↦
    ((complexCoordCLM i).opNorm_comp_le _).trans <|
      (mul_le_mul (hp_le i) (hMDEa x hxK) (norm_nonneg _) zero_le_one).trans
        (by dsimp only [M]; linarith [le_max_right MEa MDEa, le_max_left (max MEa MDEa) 0])
  have hd_val : ∀ i : Fin 2,
      ‖complexCoordCLM i (E_f α x) - complexCoordCLM i (E_f 0 x)‖ ≤ ε / (2 * B) := fun i ↦ by
    have h2 := hEf_d x hxW; rw [dist_eq_norm, norm_sub_rev] at h2
    exact (PiLp.norm_apply_le (E_f α x - E_f 0 x) i).trans h2.le
  have hd_der : ∀ i : Fin 2, ‖(complexCoordCLM i).comp (fderiv ℝ (E_f α) x) -
      (complexCoordCLM i).comp (fderiv ℝ (E_f 0) x)‖ ≤ ε / (2 * B) := fun i ↦ by
    have hcomp : (complexCoordCLM i).comp (fderiv ℝ (E_f α) x) -
        (complexCoordCLM i).comp (fderiv ℝ (E_f 0) x) =
        (complexCoordCLM i).comp (fderiv ℝ (E_f α) x - fderiv ℝ (E_f 0) x) := by ext v; simp
    have h2 := hDEf_d x hxW; rw [dist_eq_norm, norm_sub_rev] at h2
    rw [hcomp]
    exact ((complexCoordCLM i).opNorm_comp_le _).trans
      ((mul_le_mul (hp_le i) h2.le (norm_nonneg _) zero_le_one).trans (by rw [one_mul]))
  have hterm : ∀ i : Fin 2,
      ‖(complexCoordCLM i (E_a x) • (complexCoordCLM i).comp (fderiv ℝ (E_f α) x) +
          complexCoordCLM i (E_f α x) • (complexCoordCLM i).comp (fderiv ℝ E_a x)) -
        (complexCoordCLM i (E_a x) • (complexCoordCLM i).comp (fderiv ℝ (E_f 0) x) +
          complexCoordCLM i (E_f 0 x) • (complexCoordCLM i).comp (fderiv ℝ E_a x))‖ ≤
      2 * M * (ε / (2 * B)) := fun i ↦ by
    have hrew : (complexCoordCLM i (E_a x) • (complexCoordCLM i).comp (fderiv ℝ (E_f α) x) +
          complexCoordCLM i (E_f α x) • (complexCoordCLM i).comp (fderiv ℝ E_a x)) -
        (complexCoordCLM i (E_a x) • (complexCoordCLM i).comp (fderiv ℝ (E_f 0) x) +
          complexCoordCLM i (E_f 0 x) • (complexCoordCLM i).comp (fderiv ℝ E_a x)) =
        complexCoordCLM i (E_a x) • ((complexCoordCLM i).comp (fderiv ℝ (E_f α) x) -
          (complexCoordCLM i).comp (fderiv ℝ (E_f 0) x)) +
        (complexCoordCLM i (E_f α x) - complexCoordCLM i (E_f 0 x)) •
          (complexCoordCLM i).comp (fderiv ℝ E_a x) := by rw [smul_sub, sub_smul]; abel
    rw [hrew]
    calc ‖_ + _‖ ≤ ‖complexCoordCLM i (E_a x)‖ *
            ‖(complexCoordCLM i).comp (fderiv ℝ (E_f α) x) -
              (complexCoordCLM i).comp (fderiv ℝ (E_f 0) x)‖ +
          ‖complexCoordCLM i (E_f α x) - complexCoordCLM i (E_f 0 x)‖ *
            ‖(complexCoordCLM i).comp (fderiv ℝ E_a x)‖ :=
          (norm_add_le _ _).trans (by rw [norm_smul, norm_smul])
      _ ≤ M * (ε / (2 * B)) + (ε / (2 * B)) * M := add_le_add
          (mul_le_mul (ha_le i) (hd_der i) (norm_nonneg _) hM_pos.le)
          (mul_le_mul (hd_val i) (hDa_le i) (norm_nonneg _) (by positivity))
      _ = 2 * M * (ε / (2 * B)) := by ring
  rw [← smul_sub, norm_smul]
  calc ‖c₀‖ * ‖(_ + _) - (_ + _)‖
      ≤ (‖c₀‖ + 1) * (2 * M * (ε / (2 * B)) + 2 * M * (ε / (2 * B))) := by
        refine mul_le_mul (by linarith) ?_ (norm_nonneg _) (by positivity)
        have hsplit : ∀ a₁ a₂ b₁ b₂ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ,
            (a₁ + a₂) - (b₁ + b₂) = (a₁ - b₁) + (a₂ - b₂) := fun _ _ _ _ ↦ by abel
        rw [hsplit]
        exact (norm_add_le _ _).trans (add_le_add (hterm 0) (hterm 1))
    _ = 2 / 3 * ε := by
        dsimp only [B]; have hden : 2 * (3 * (‖c₀‖ + 1) * M) ≠ 0 := by positivity
        field_simp [hden]; ring
    _ < ε := by linarith

private lemma injOn_rotAtomMap (φ : ℝ) (s : Set (EuclideanSpace ℝ (Fin 2))) :
    InjOn (rotAtomMap φ) s := by
  intro x _ y _ hxy
  have h1 := congrArg (fun z ↦ (rotClockMatrix (-φ)).toEuclideanLin z) hxy
  change ((rotClockMatrix (-φ)).toEuclideanLin ∘ₗ (rotClockMatrix φ).toEuclideanLin) x =
    ((rotClockMatrix (-φ)).toEuclideanLin ∘ₗ (rotClockMatrix φ).toEuclideanLin) y at h1
  rwa [← Matrix.toLpLin_mul_same, rotClockMatrix_neg_mul, Matrix.toLpLin_one,
    LinearMap.id_apply, LinearMap.id_apply] at h1

private lemma hasDerivAt_similarityFn_eulerian
    {Ω W : Set (EuclideanSpace ℝ (Fin 2))}
    (hΩ : TauCeti.PDE.IsCompactSmoothDomain Ω) (hW : IsOpen W) (hsub : Ω ⊆ W)
    {G : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℂ}
    (hG : IsReciprocalGreenKernel G) {μ_S : Measure (EuclideanSpace ℝ (Fin 2))} [SFinite μ_S]
    {ω : ℝ} {ε₀ ε_i : ℂ} {w : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)}
    {T : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {V : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hT_zero : ∀ x, T 0 x = x) (hT_inj : ∀ᶠ α in 𝓝 (0 : ℝ), InjOn (T α) Ω)
    (hT_cd : ContDiffOn ℝ 2 (Function.uncurry T) (univ ×ˢ W))
    (hT_deriv : ∀ x ∈ W, HasDerivAt (fun α ↦ T α x) (V x) 0) (hV_cd : ContDiffOn ℝ 1 V W)
    {E_f : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)}
    (hEa_cd : ContDiffOn ℝ 1 (greenRadiatedField G μ_S (fun x ↦ Elasticity.conjPlanarVec (w x))) W)
    (hEf_cd : ∀ᶠ α in 𝓝 (0 : ℝ), ContDiffOn ℝ 1 (E_f α) W)
    (hEf_unif : TendstoUniformlyOn E_f (E_f 0) (𝓝 (0 : ℝ)) W)
    (hDEf_unif : TendstoUniformlyOn (fun α x ↦ fderiv ℝ (E_f α) x) (fderiv ℝ (E_f 0)) (𝓝 (0 : ℝ)) W)
    (hInt₀ : Integrable (fun x ↦
      Elasticity.planarBilinDot (Elasticity.conjPlanarVec (w x)) (E_f 0 x)) μ_S)
    (hInt_near : ∀ᶠ α in 𝓝 (0 : ℝ), Integrable (fun x ↦
      Elasticity.planarBilinDot (Elasticity.conjPlanarVec (w x)) (E_f α x)) μ_S)
    (hrep_near : ∀ᶠ α in 𝓝 (0 : ℝ), ∀ᵐ x ∂μ_S, E_f α x - E_f 0 x =
      greenRadiatedField G volume (equivCurrentSource ω ε₀ ε_i Ω (T α '' Ω) (E_f α)) x)
    (hprod_near : ∀ᶠ α in 𝓝 (0 : ℝ), Integrable
      (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
        Elasticity.planarBilinDot (Elasticity.conjPlanarVec (w p.1)) (planarMatMulVec (G p.1 p.2)
          (equivCurrentSource ω ε₀ ε_i Ω (T α '' Ω) (E_f α) p.2))) (μ_S.prod volume))
    (hfiber_eq_near : ∀ᶠ α in 𝓝 (0 : ℝ), ∀ᵐ x ∂μ_S, Integrable (fun y ↦ planarMatMulVec (G x y)
      (equivCurrentSource ω ε₀ ε_i Ω (T α '' Ω) (E_f α) y)) volume)
    (hfiber_adj : ∀ᵐ y ∂volume,
      Integrable (fun x ↦ planarMatMulVec (G y x) (Elasticity.conjPlanarVec (w x))) μ_S)
    (hIntA_near : ∀ᶠ α in 𝓝 (0 : ℝ), IntegrableOn (fun y ↦ Elasticity.planarBilinDot
      (greenRadiatedField G μ_S (fun x ↦ Elasticity.conjPlanarVec (w x)) y) (E_f α y))
      (T α '' Ω \ Ω))
    (hIntB_near : ∀ᶠ α in 𝓝 (0 : ℝ), IntegrableOn (fun y ↦ Elasticity.planarBilinDot
      (greenRadiatedField G μ_S (fun x ↦ Elasticity.conjPlanarVec (w x)) y) (E_f α y))
      (Ω \ T α '' Ω)) :
    HasDerivAt (fun α ↦ similarityFn μ_S w (E_f α))
      (similarityBoundaryGrad ω ε₀ ε_i Ω
        (fun x ↦ ⟪V x, TauCeti.PDE.boundaryOutwardUnitNormal Ω x⟫_ℝ)
        (greenRadiatedField G μ_S (fun x ↦ Elasticity.conjPlanarVec (w x))) (E_f 0)) 0 := by
  obtain ⟨r, hr_pos, hr_sub⟩ := hΩ.isCompact.exists_cthickening_subset_open hW hsub
  let W₀ : Set (EuclideanSpace ℝ (Fin 2)) := thickening r Ω
  have hW₀_open : IsOpen W₀ := isOpen_thickening
  have hsub₀ : Ω ⊆ W₀ := self_subset_thickening hr_pos (E := Ω)
  have hW₀_sub : W₀ ⊆ W := (thickening_subset_cthickening r Ω).trans hr_sub
  let K : Set (EuclideanSpace ℝ (Fin 2)) := cthickening r Ω
  have hK_cpt : IsCompact K :=
    Metric.isCompact_of_isClosed_isBounded isClosed_cthickening hΩ.isBounded.cthickening
  let E_a : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2) :=
    greenRadiatedField G μ_S (fun x ↦ Elasticity.conjPlanarVec (w x))
  let c₀ : ℂ := Complex.I * (ω : ℂ) * (ε_i - ε₀)
  let f : ℝ → EuclideanSpace ℝ (Fin 2) → ℂ := fun α x ↦
    c₀ * Elasticity.planarBilinDot (E_a x) (E_f α x)
  have hf_cd₀ : ∀ᶠ α in 𝓝 (0 : ℝ), ContDiffOn ℝ 1 (f α) W₀ := by
    filter_upwards [hEf_cd] with α hEfα
    have hdot : ContDiffOn ℝ 1 (fun x ↦ complexCoordCLM 0 (E_a x) * complexCoordCLM 0 (E_f α x) +
        complexCoordCLM 1 (E_a x) * complexCoordCLM 1 (E_f α x)) W :=
      ((contDiffOn_complex_coord hEa_cd 0).mul (contDiffOn_complex_coord hEfα 0)).add
        ((contDiffOn_complex_coord hEa_cd 1).mul (contDiffOn_complex_coord hEfα 1))
    have heq : f α = fun x ↦ c₀ * (complexCoordCLM 0 (E_a x) * complexCoordCLM 0 (E_f α x) +
        complexCoordCLM 1 (E_a x) * complexCoordCLM 1 (E_f α x)) := by
      ext x; simp [f, Elasticity.planarBilinDot_def, complexCoordCLM]
    rw [heq]; exact (contDiffOn_const.mul hdot).mono hW₀_sub
  obtain ⟨MEa, hMEa⟩ := hK_cpt.exists_bound_of_continuousOn (hEa_cd.continuousOn.mono hr_sub)
  have hf_unif₀ : TendstoUniformlyOn f (f 0) (𝓝 (0 : ℝ)) W₀ := by
    rw [Metric.tendstoUniformlyOn_iff] at hEf_unif ⊢
    intro ε hε
    let B : ℝ := (‖c₀‖ + 1) * (max MEa 0 + 1) * 3
    have hB_pos : 0 < B := by positivity
    filter_upwards [hEf_unif (ε / B) (div_pos hε hB_pos)] with α hα x hx
    have hxK : x ∈ K := thickening_subset_cthickening r Ω hx
    have hdiff : f α x - f 0 x =
        c₀ * (E_a x 0 * (E_f α x 0 - E_f 0 x 0) + E_a x 1 * (E_f α x 1 - E_f 0 x 1)) := by
      dsimp only [f]; simp only [Elasticity.planarBilinDot_def]; ring
    have ha_le : ∀ i : Fin 2, ‖E_a x i‖ ≤ max MEa 0 + 1 := fun i ↦
      (PiLp.norm_apply_le (E_a x) i).trans ((hMEa x hxK).trans (by linarith [le_max_left MEa 0]))
    have hEf_d : ‖E_f α x - E_f 0 x‖ < ε / B := by
      simpa [dist_eq_norm, norm_sub_rev] using hα x (hW₀_sub hx)
    rw [dist_eq_norm, norm_sub_rev, hdiff, norm_mul]
    calc ‖c₀‖ * ‖E_a x 0 * (E_f α x 0 - E_f 0 x 0) + E_a x 1 * (E_f α x 1 - E_f 0 x 1)‖
        ≤ (‖c₀‖ + 1) * (‖E_a x 0‖ * ‖E_f α x 0 - E_f 0 x 0‖ +
            ‖E_a x 1‖ * ‖E_f α x 1 - E_f 0 x 1‖) :=
          mul_le_mul (by linarith) ((norm_add_le _ _).trans (by rw [norm_mul, norm_mul]))
            (norm_nonneg _) (by positivity)
      _ ≤ (‖c₀‖ + 1) * ((max MEa 0 + 1) * (ε / B) + (max MEa 0 + 1) * (ε / B)) :=
          mul_le_mul_of_nonneg_left (add_le_add
            (mul_le_mul (ha_le 0) ((PiLp.norm_apply_le (E_f α x - E_f 0 x) 0).trans hEf_d.le)
              (norm_nonneg _) (by positivity))
            (mul_le_mul (ha_le 1) ((PiLp.norm_apply_le (E_f α x - E_f 0 x) 1).trans hEf_d.le)
              (norm_nonneg _) (by positivity))) (by positivity)
      _ = 2 / 3 * ε := by dsimp only [B]; field_simp [hB_pos.ne']; ring
      _ < ε := by linarith
  have hDf_unif₀ : TendstoUniformlyOn (fun α x ↦ fderiv ℝ (f α) x) (fderiv ℝ (f 0))
      (𝓝 (0 : ℝ)) W₀ :=
    tendstoUniformlyOn_fderiv_bilinDot hK_cpt (thickening_subset_cthickening r Ω)
      hr_sub hW c₀ hEa_cd hEf_cd hEf_unif hDEf_unif
  have hrey := hasDerivAt_sdiffIntegral_reynolds hΩ hW₀_open hsub₀
    hT_zero hT_inj (hT_cd.mono (Set.prod_mono Subset.rfl hW₀_sub))
    (fun x hx ↦ hT_deriv x (hW₀_sub hx)) (hV_cd.mono hW₀_sub) hf_cd₀ hf_unif₀ hDf_unif₀
  have hgrad_eq : (∫ x, f 0 x * (⟪V x, TauCeti.PDE.boundaryOutwardUnitNormal Ω x⟫_ℝ : ℂ)
      ∂TauCeti.PDE.surfaceMeasure Ω) =
      similarityBoundaryGrad ω ε₀ ε_i Ω
        (fun x ↦ ⟪V x, TauCeti.PDE.boundaryOutwardUnitNormal Ω x⟫_ℝ) E_a (E_f 0) := by
    rw [similarityBoundaryGrad_def, ← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by dsimp only [f, c₀]; ring)
  rw [hgrad_eq] at hrey
  have hev_sim : (fun α ↦ similarityFn μ_S w (E_f α) - similarityFn μ_S w (E_f 0)) =ᶠ[𝓝 (0 : ℝ)]
      (fun α ↦ sdiffIntegral Ω (T α '' Ω) (f α)) := by
    filter_upwards [hT_inj, hInt_near, hrep_near, hprod_near, hfiber_eq_near,
      hIntA_near, hIntB_near] with α hinj hIntα hrep hprod hfib hIntA hIntB
    have hT_fderiv : ∀ x ∈ Ω, HasFDerivWithinAt (T α) (fderiv ℝ (T α) x) Ω x := fun x hx ↦
      (((hT_cd.differentiableOn (by norm_num)).differentiableAt
        ((isOpen_univ.prod hW).mem_nhds ⟨trivial, hsub hx⟩)).comp x
        ((differentiableAt_const α).prodMk differentiableAt_id)).hasFDerivAt.hasFDerivWithinAt
    have hΩ'_meas : MeasurableSet (T α '' Ω) :=
      measurable_image_of_fderivWithin hΩ.isClosed.measurableSet hT_fderiv hinj
    rw [similarityFn_sub_eq_sdiff_integral_greenKernel hG hΩ.isClosed.measurableSet hΩ'_meas
      hIntα hInt₀ hrep hprod hfib hfiber_adj hIntA hIntB,
      sdiffIntegral_const_mul, sdiffIntegral_def]
  exact ((hrey.congr_of_eventuallyEq hev_sim).add_const
    (similarityFn μ_S w (E_f 0))).congr_of_eventuallyEq
    (Eventually.of_forall fun α ↦ (sub_add_cancel (similarityFn μ_S w (E_f α)) _).symm)

/-- **Similarity Functional Gradient under Rotation about the Origin (`\label{eqn_der_rot_fin}`,
line 323)**: for a clockwise rotation perturbation $\mathbf{x} \mapsto R(\phi)\mathbf{x}$, the
derivative of $M_{\mathbf{w}}$ at $\phi = 0$ is
$$j \omega (\varepsilon_i - \varepsilon_0) \int_{\partial\Omega} (\mathbf{E}_a(\mathbf{x}) \cdot
\mathbf{E}_f(\mathbf{x})) (\mathbf{x} \cdot \hat{\mathbf{i}}_t(\mathbf{x}))\,
d\sigma(\mathbf{x}).$$ -/
theorem hasDerivAt_similarityFn_rot
    {Ω W : Set (EuclideanSpace ℝ (Fin 2))}
    (hΩ : TauCeti.PDE.IsCompactSmoothDomain Ω) (hW : IsOpen W) (hsub : Ω ⊆ W)
    {G : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℂ}
    (hG : IsReciprocalGreenKernel G) {μ_S : Measure (EuclideanSpace ℝ (Fin 2))} [SFinite μ_S]
    {ω : ℝ} {ε₀ ε_i : ℂ} {w : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)}
    {E_f : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)}
    (hEa_cd : ContDiffOn ℝ 1 (greenRadiatedField G μ_S (fun x ↦ Elasticity.conjPlanarVec (w x))) W)
    (hEf_cd : ∀ᶠ φ in 𝓝 (0 : ℝ), ContDiffOn ℝ 1 (E_f φ) W)
    (hEf_unif : TendstoUniformlyOn E_f (E_f 0) (𝓝 (0 : ℝ)) W)
    (hDEf_unif : TendstoUniformlyOn (fun φ x ↦ fderiv ℝ (E_f φ) x) (fderiv ℝ (E_f 0)) (𝓝 (0 : ℝ)) W)
    (hInt₀ : Integrable (fun x ↦
      Elasticity.planarBilinDot (Elasticity.conjPlanarVec (w x)) (E_f 0 x)) μ_S)
    (hInt_near : ∀ᶠ φ in 𝓝 (0 : ℝ), Integrable (fun x ↦
      Elasticity.planarBilinDot (Elasticity.conjPlanarVec (w x)) (E_f φ x)) μ_S)
    (hrep_near : ∀ᶠ φ in 𝓝 (0 : ℝ), ∀ᵐ x ∂μ_S, E_f φ x - E_f 0 x =
      greenRadiatedField G volume (equivCurrentSource ω ε₀ ε_i Ω (rotAtomMap φ '' Ω) (E_f φ)) x)
    (hprod_near : ∀ᶠ φ in 𝓝 (0 : ℝ), Integrable
      (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
        Elasticity.planarBilinDot (Elasticity.conjPlanarVec (w p.1)) (planarMatMulVec (G p.1 p.2)
          (equivCurrentSource ω ε₀ ε_i Ω (rotAtomMap φ '' Ω) (E_f φ) p.2))) (μ_S.prod volume))
    (hfiber_eq_near : ∀ᶠ φ in 𝓝 (0 : ℝ), ∀ᵐ x ∂μ_S, Integrable (fun y ↦ planarMatMulVec (G x y)
      (equivCurrentSource ω ε₀ ε_i Ω (rotAtomMap φ '' Ω) (E_f φ) y)) volume)
    (hfiber_adj : ∀ᵐ y ∂volume,
      Integrable (fun x ↦ planarMatMulVec (G y x) (Elasticity.conjPlanarVec (w x))) μ_S)
    (hIntA_near : ∀ᶠ φ in 𝓝 (0 : ℝ), IntegrableOn (fun y ↦ Elasticity.planarBilinDot
      (greenRadiatedField G μ_S (fun x ↦ Elasticity.conjPlanarVec (w x)) y) (E_f φ y))
      (rotAtomMap φ '' Ω \ Ω))
    (hIntB_near : ∀ᶠ φ in 𝓝 (0 : ℝ), IntegrableOn (fun y ↦ Elasticity.planarBilinDot
      (greenRadiatedField G μ_S (fun x ↦ Elasticity.conjPlanarVec (w x)) y) (E_f φ y))
      (Ω \ rotAtomMap φ '' Ω)) :
    HasDerivAt (fun φ ↦ similarityFn μ_S w (E_f φ))
      (similarityBoundaryGrad ω ε₀ ε_i Ω (rotBoundaryWeight Ω)
        (greenRadiatedField G μ_S (fun x ↦ Elasticity.conjPlanarVec (w x))) (E_f 0)) 0 := by
  have hV_cd : ContDiffOn ℝ 1 rotVelocityVec W :=
    ((EuclideanSpace.curl2Dₗᵢ : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ]
      EuclideanSpace ℝ (Fin 2)).toContinuousLinearEquiv.toContinuousLinearMap.contDiff).contDiffOn
  rw [← show (fun x ↦ ⟪rotVelocityVec x, TauCeti.PDE.boundaryOutwardUnitNormal Ω x⟫_ℝ) =
      rotBoundaryWeight Ω from funext fun x ↦ inner_rotVelocityVec_boundaryOutwardUnitNormal Ω x]
  exact hasDerivAt_similarityFn_eulerian hΩ hW hsub hG rotAtomMap_zero
    (Eventually.of_forall fun φ ↦ injOn_rotAtomMap φ Ω)
    ((contDiff_uncurry_rotAtomMap.of_le (by simp)).contDiffOn) (fun x _ ↦ hasDerivAt_rotAtomMap x)
    hV_cd hEa_cd hEf_cd hEf_unif hDEf_unif hInt₀ hInt_near hrep_near hprod_near
    hfiber_eq_near hfiber_adj hIntA_near hIntB_near

/-- **Similarity Functional Gradient under Rotation about an Arbitrary Centroid `c`**:
for a clockwise rotation perturbation $\mathbf{x} \mapsto \mathbf{c} + R(\phi)(\mathbf{x} -
\mathbf{c})$ around centroid $\mathbf{c}$, the derivative of $M_{\mathbf{w}}$ at $\phi = 0$ is
$$j \omega (\varepsilon_i - \varepsilon_0) \int_{\partial\Omega} (\mathbf{E}_a(\mathbf{x}) \cdot
\mathbf{E}_f(\mathbf{x})) \langle \mathbf{x} - \mathbf{c}, \hat{\mathbf{i}}_t(\mathbf{x})
\rangle\,d\sigma(\mathbf{x}).$$ -/
theorem hasDerivAt_similarityFn_rot_about
    {Ω W : Set (EuclideanSpace ℝ (Fin 2))}
    (hΩ : TauCeti.PDE.IsCompactSmoothDomain Ω) (hW : IsOpen W) (hsub : Ω ⊆ W)
    (c : EuclideanSpace ℝ (Fin 2))
    {G : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℂ}
    (hG : IsReciprocalGreenKernel G) {μ_S : Measure (EuclideanSpace ℝ (Fin 2))} [SFinite μ_S]
    {ω : ℝ} {ε₀ ε_i : ℂ} {w : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)}
    {E_f : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)}
    (hEa_cd : ContDiffOn ℝ 1 (greenRadiatedField G μ_S (fun x ↦ Elasticity.conjPlanarVec (w x))) W)
    (hEf_cd : ∀ᶠ φ in 𝓝 (0 : ℝ), ContDiffOn ℝ 1 (E_f φ) W)
    (hEf_unif : TendstoUniformlyOn E_f (E_f 0) (𝓝 (0 : ℝ)) W)
    (hDEf_unif : TendstoUniformlyOn (fun φ x ↦ fderiv ℝ (E_f φ) x) (fderiv ℝ (E_f 0)) (𝓝 (0 : ℝ)) W)
    (hInt₀ : Integrable (fun x ↦
      Elasticity.planarBilinDot (Elasticity.conjPlanarVec (w x)) (E_f 0 x)) μ_S)
    (hInt_near : ∀ᶠ φ in 𝓝 (0 : ℝ), Integrable (fun x ↦
      Elasticity.planarBilinDot (Elasticity.conjPlanarVec (w x)) (E_f φ x)) μ_S)
    (hrep_near : ∀ᶠ φ in 𝓝 (0 : ℝ), ∀ᵐ x ∂μ_S, E_f φ x - E_f 0 x = greenRadiatedField G volume
      (equivCurrentSource ω ε₀ ε_i Ω ((fun x ↦ c + rotAtomMap φ (x - c)) '' Ω) (E_f φ)) x)
    (hprod_near : ∀ᶠ φ in 𝓝 (0 : ℝ), Integrable
      (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
        Elasticity.planarBilinDot (Elasticity.conjPlanarVec (w p.1)) (planarMatMulVec (G p.1 p.2)
          (equivCurrentSource ω ε₀ ε_i Ω ((fun x ↦ c + rotAtomMap φ (x - c)) '' Ω) (E_f φ) p.2)))
      (μ_S.prod volume))
    (hfiber_eq_near : ∀ᶠ φ in 𝓝 (0 : ℝ), ∀ᵐ x ∂μ_S, Integrable (fun y ↦ planarMatMulVec (G x y)
      (equivCurrentSource ω ε₀ ε_i Ω ((fun x ↦ c + rotAtomMap φ (x - c)) '' Ω) (E_f φ) y)) volume)
    (hfiber_adj : ∀ᵐ y ∂volume,
      Integrable (fun x ↦ planarMatMulVec (G y x) (Elasticity.conjPlanarVec (w x))) μ_S)
    (hIntA_near : ∀ᶠ φ in 𝓝 (0 : ℝ), IntegrableOn (fun y ↦ Elasticity.planarBilinDot
      (greenRadiatedField G μ_S (fun x ↦ Elasticity.conjPlanarVec (w x)) y) (E_f φ y))
      ((fun x ↦ c + rotAtomMap φ (x - c)) '' Ω \ Ω))
    (hIntB_near : ∀ᶠ φ in 𝓝 (0 : ℝ), IntegrableOn (fun y ↦ Elasticity.planarBilinDot
      (greenRadiatedField G μ_S (fun x ↦ Elasticity.conjPlanarVec (w x)) y) (E_f φ y))
      (Ω \ (fun x ↦ c + rotAtomMap φ (x - c)) '' Ω)) :
    HasDerivAt (fun φ ↦ similarityFn μ_S w (E_f φ))
      (similarityBoundaryGrad ω ε₀ ε_i Ω (fun x ↦ ⟪x - c, boundaryCCWUnitTangent Ω x⟫_ℝ)
        (greenRadiatedField G μ_S (fun x ↦ Elasticity.conjPlanarVec (w x))) (E_f 0)) 0 := by
  let T : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun φ x ↦ c + rotAtomMap φ (x - c)
  let V : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦ rotVelocityVec (x - c)
  have hT_inj : ∀ᶠ φ in 𝓝 (0 : ℝ), InjOn (T φ) Ω :=
    Eventually.of_forall fun φ _ _ _ _ hxy ↦
      sub_left_inj.mp (injOn_rotAtomMap φ univ trivial trivial (add_left_cancel hxy))
  have hT_cd : ContDiffOn ℝ 2 (Function.uncurry T) (univ ×ˢ W) :=
    (contDiff_const.add ((contDiff_uncurry_rotAtomMap.of_le (by simp)).comp
      (contDiff_fst.prodMk (contDiff_snd.sub contDiff_const)))).contDiffOn
  have hV_cd : ContDiffOn ℝ 1 V W :=
    (((EuclideanSpace.curl2Dₗᵢ : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ]
      EuclideanSpace ℝ (Fin 2)).toContinuousLinearEquiv.toContinuousLinearMap.contDiff).comp
      (contDiff_id.sub contDiff_const)).contDiffOn
  have hw_eq : (fun x ↦ ⟪V x, TauCeti.PDE.boundaryOutwardUnitNormal Ω x⟫_ℝ) =
      fun x ↦ ⟪x - c, boundaryCCWUnitTangent Ω x⟫_ℝ := by
    ext x; dsimp only [V]
    rw [rotVelocityVec_eq_curl2Dₗᵢ, EuclideanSpace.inner_curl2Dₗᵢ_eq_inner_rotQuarterFinTwoₗᵢ,
      ← boundaryCCWUnitTangent_def]
  rw [← hw_eq]
  exact hasDerivAt_similarityFn_eulerian hΩ hW hsub hG (fun x ↦ by simp [T]) hT_inj hT_cd
    (fun x _ ↦ (hasDerivAt_rotAtomMap (x - c)).const_add c) hV_cd hEa_cd hEf_cd hEf_unif
    hDEf_unif hInt₀ hInt_near hrep_near hprod_near hfiber_eq_near hfiber_adj hIntA_near hIntB_near

/-- **Similarity Functional Gradient under Anisotropic Expansion (`\label{eqn_der_exp_fin}`,
line 347)**: for a directional expansion $\mathbf{x} \mapsto \mathbf{x} + \alpha \langle
\mathbf{x}, \hat{\mathbf{d}} \rangle \hat{\mathbf{d}}$ along a unit vector $\|\hat{\mathbf{d}}\|
= 1$, the derivative of $M_{\mathbf{w}}$ at $\alpha = 0$ is
$$j \omega (\varepsilon_i - \varepsilon_0) \int_{\partial\Omega} (\mathbf{E}_a(\mathbf{x}) \cdot
\mathbf{E}_f(\mathbf{x})) (\mathbf{x} \cdot \hat{\mathbf{d}})
(\hat{\mathbf{d}} \cdot \hat{\mathbf{i}}_n(\mathbf{x}))\,d\sigma(\mathbf{x}).$$ -/
theorem hasDerivAt_similarityFn_expansion
    {Ω W : Set (EuclideanSpace ℝ (Fin 2))}
    (hΩ : TauCeti.PDE.IsCompactSmoothDomain Ω) (hW : IsOpen W) (hsub : Ω ⊆ W)
    {d : EuclideanSpace ℝ (Fin 2)} (hd : ‖d‖ = 1)
    {G : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℂ}
    (hG : IsReciprocalGreenKernel G) {μ_S : Measure (EuclideanSpace ℝ (Fin 2))} [SFinite μ_S]
    {ω : ℝ} {ε₀ ε_i : ℂ} {w : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)}
    {E_f : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)}
    (hEa_cd : ContDiffOn ℝ 1 (greenRadiatedField G μ_S (fun x ↦ Elasticity.conjPlanarVec (w x))) W)
    (hEf_cd : ∀ᶠ α in 𝓝 (0 : ℝ), ContDiffOn ℝ 1 (E_f α) W)
    (hEf_unif : TendstoUniformlyOn E_f (E_f 0) (𝓝 (0 : ℝ)) W)
    (hDEf_unif : TendstoUniformlyOn (fun α x ↦ fderiv ℝ (E_f α) x) (fderiv ℝ (E_f 0)) (𝓝 (0 : ℝ)) W)
    (hInt₀ : Integrable (fun x ↦
      Elasticity.planarBilinDot (Elasticity.conjPlanarVec (w x)) (E_f 0 x)) μ_S)
    (hInt_near : ∀ᶠ α in 𝓝 (0 : ℝ), Integrable (fun x ↦
      Elasticity.planarBilinDot (Elasticity.conjPlanarVec (w x)) (E_f α x)) μ_S)
    (hrep_near : ∀ᶠ α in 𝓝 (0 : ℝ), ∀ᵐ x ∂μ_S, E_f α x - E_f 0 x = greenRadiatedField G volume
      (equivCurrentSource ω ε₀ ε_i Ω (dirExpansionMap d α '' Ω) (E_f α)) x)
    (hprod_near : ∀ᶠ α in 𝓝 (0 : ℝ), Integrable
      (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
        Elasticity.planarBilinDot (Elasticity.conjPlanarVec (w p.1)) (planarMatMulVec (G p.1 p.2)
          (equivCurrentSource ω ε₀ ε_i Ω (dirExpansionMap d α '' Ω) (E_f α) p.2)))
      (μ_S.prod volume))
    (hfiber_eq_near : ∀ᶠ α in 𝓝 (0 : ℝ), ∀ᵐ x ∂μ_S, Integrable (fun y ↦ planarMatMulVec (G x y)
      (equivCurrentSource ω ε₀ ε_i Ω (dirExpansionMap d α '' Ω) (E_f α) y)) volume)
    (hfiber_adj : ∀ᵐ y ∂volume,
      Integrable (fun x ↦ planarMatMulVec (G y x) (Elasticity.conjPlanarVec (w x))) μ_S)
    (hIntA_near : ∀ᶠ α in 𝓝 (0 : ℝ), IntegrableOn (fun y ↦ Elasticity.planarBilinDot
      (greenRadiatedField G μ_S (fun x ↦ Elasticity.conjPlanarVec (w x)) y) (E_f α y))
      (dirExpansionMap d α '' Ω \ Ω))
    (hIntB_near : ∀ᶠ α in 𝓝 (0 : ℝ), IntegrableOn (fun y ↦ Elasticity.planarBilinDot
      (greenRadiatedField G μ_S (fun x ↦ Elasticity.conjPlanarVec (w x)) y) (E_f α y))
      (Ω \ dirExpansionMap d α '' Ω)) :
    HasDerivAt (fun α ↦ similarityFn μ_S w (E_f α))
      (similarityBoundaryGrad ω ε₀ ε_i Ω (expansionBoundaryWeight Ω d)
        (greenRadiatedField G μ_S (fun x ↦ Elasticity.conjPlanarVec (w x))) (E_f 0)) 0 := by
  have hT_inj : ∀ᶠ α in 𝓝 (0 : ℝ), InjOn (dirExpansionMap d α) Ω := by
    filter_upwards [ball_mem_nhds (0 : ℝ) zero_lt_one] with α hα x _ y _ hxy
    have hne : 1 + α ≠ 0 := by rw [mem_ball, Real.dist_eq, sub_zero, abs_lt] at hα; linarith
    have hd_inner : ⟪d, d⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hd, one_pow]
    have hproj : ⟪dirExpansionMap d α x, d⟫_ℝ = ⟪dirExpansionMap d α y, d⟫_ℝ :=
      congrArg (fun z ↦ ⟪z, d⟫_ℝ) hxy
    simp only [dirExpansionMap_def, inner_add_left, real_inner_smul_left,
      hd_inner, mul_one] at hproj
    have hinner_eq : ⟪x, d⟫_ℝ = ⟪y, d⟫_ℝ := mul_left_cancel₀ hne (by linear_combination hproj)
    simp only [dirExpansionMap_def, hinner_eq] at hxy; exact add_right_cancel hxy
  rw [← show (fun x ↦ ⟪dirExpansionVelocityVec d x, TauCeti.PDE.boundaryOutwardUnitNormal Ω x⟫_ℝ) =
      expansionBoundaryWeight Ω d from
      funext fun x ↦ inner_dirExpansionVelocityVec_boundaryOutwardUnitNormal Ω d x]
  exact hasDerivAt_similarityFn_eulerian hΩ hW hsub hG (dirExpansionMap_zero d) hT_inj
    ((contDiff_uncurry_dirExpansionMap d).of_le (by simp)).contDiffOn
    (fun x _ ↦ hasDerivAt_dirExpansionMap d x 0)
    ((contDiff_id.inner ℝ contDiff_const).smul contDiff_const).contDiffOn
    hEa_cd hEf_cd hEf_unif hDEf_unif hInt₀ hInt_near hrep_near hprod_near
    hfiber_eq_near hfiber_adj hIntA_near hIntB_near

/-- **Similarity Functional Gradient under Rigid Translation (`\label{eqn_der_tr_fin}`,
line 367)**: for a rigid directional translation $\mathbf{x} \mapsto \mathbf{x} + \alpha
\hat{\mathbf{i}}_d$, the derivative of $M_{\mathbf{w}}$ at $\alpha = 0$ is
$$j \omega (\varepsilon_i - \varepsilon_0) \int_{\partial\Omega} (\mathbf{E}_a(\mathbf{x}) \cdot
\mathbf{E}_f(\mathbf{x})) (\hat{\mathbf{i}}_d \cdot \hat{\mathbf{i}}_n(\mathbf{x}))\,
d\sigma(\mathbf{x}).$$ -/
theorem hasDerivAt_similarityFn_translation
    {Ω W : Set (EuclideanSpace ℝ (Fin 2))}
    (hΩ : TauCeti.PDE.IsCompactSmoothDomain Ω) (hW : IsOpen W) (hsub : Ω ⊆ W)
    (d : EuclideanSpace ℝ (Fin 2))
    {G : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℂ}
    (hG : IsReciprocalGreenKernel G) {μ_S : Measure (EuclideanSpace ℝ (Fin 2))} [SFinite μ_S]
    {ω : ℝ} {ε₀ ε_i : ℂ} {w : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)}
    {E_f : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)}
    (hEa_cd : ContDiffOn ℝ 1 (greenRadiatedField G μ_S (fun x ↦ Elasticity.conjPlanarVec (w x))) W)
    (hEf_cd : ∀ᶠ α in 𝓝 (0 : ℝ), ContDiffOn ℝ 1 (E_f α) W)
    (hEf_unif : TendstoUniformlyOn E_f (E_f 0) (𝓝 (0 : ℝ)) W)
    (hDEf_unif : TendstoUniformlyOn (fun α x ↦ fderiv ℝ (E_f α) x) (fderiv ℝ (E_f 0)) (𝓝 (0 : ℝ)) W)
    (hInt₀ : Integrable (fun x ↦
      Elasticity.planarBilinDot (Elasticity.conjPlanarVec (w x)) (E_f 0 x)) μ_S)
    (hInt_near : ∀ᶠ α in 𝓝 (0 : ℝ), Integrable (fun x ↦
      Elasticity.planarBilinDot (Elasticity.conjPlanarVec (w x)) (E_f α x)) μ_S)
    (hrep_near : ∀ᶠ α in 𝓝 (0 : ℝ), ∀ᵐ x ∂μ_S, E_f α x - E_f 0 x = greenRadiatedField G volume
      (equivCurrentSource ω ε₀ ε_i Ω (dirTranslationMap d α '' Ω) (E_f α)) x)
    (hprod_near : ∀ᶠ α in 𝓝 (0 : ℝ), Integrable
      (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
        Elasticity.planarBilinDot (Elasticity.conjPlanarVec (w p.1)) (planarMatMulVec (G p.1 p.2)
          (equivCurrentSource ω ε₀ ε_i Ω (dirTranslationMap d α '' Ω) (E_f α) p.2)))
      (μ_S.prod volume))
    (hfiber_eq_near : ∀ᶠ α in 𝓝 (0 : ℝ), ∀ᵐ x ∂μ_S, Integrable (fun y ↦ planarMatMulVec (G x y)
      (equivCurrentSource ω ε₀ ε_i Ω (dirTranslationMap d α '' Ω) (E_f α) y)) volume)
    (hfiber_adj : ∀ᵐ y ∂volume,
      Integrable (fun x ↦ planarMatMulVec (G y x) (Elasticity.conjPlanarVec (w x))) μ_S)
    (hIntA_near : ∀ᶠ α in 𝓝 (0 : ℝ), IntegrableOn (fun y ↦ Elasticity.planarBilinDot
      (greenRadiatedField G μ_S (fun x ↦ Elasticity.conjPlanarVec (w x)) y) (E_f α y))
      (dirTranslationMap d α '' Ω \ Ω))
    (hIntB_near : ∀ᶠ α in 𝓝 (0 : ℝ), IntegrableOn (fun y ↦ Elasticity.planarBilinDot
      (greenRadiatedField G μ_S (fun x ↦ Elasticity.conjPlanarVec (w x)) y) (E_f α y))
      (Ω \ dirTranslationMap d α '' Ω)) :
    HasDerivAt (fun α ↦ similarityFn μ_S w (E_f α))
      (similarityBoundaryGrad ω ε₀ ε_i Ω (translationBoundaryWeight Ω d)
        (greenRadiatedField G μ_S (fun x ↦ Elasticity.conjPlanarVec (w x))) (E_f 0)) 0 := by
  rw [← show (fun x ↦ ⟪dirTranslationVelocityVec d x,
      TauCeti.PDE.boundaryOutwardUnitNormal Ω x⟫_ℝ) = translationBoundaryWeight Ω d from
      funext fun x ↦ inner_dirTranslationVelocityVec_boundaryOutwardUnitNormal Ω d x]
  exact hasDerivAt_similarityFn_eulerian hΩ hW hsub hG (dirTranslationMap_zero d)
    (Eventually.of_forall fun α _ _ _ _ hxy ↦ add_right_cancel hxy)
    ((contDiff_uncurry_dirTranslationMap d).of_le (by simp)).contDiffOn
    (fun x _ ↦ hasDerivAt_dirTranslationMap d x 0) contDiffOn_const
    hEa_cd hEf_cd hEf_unif hDEf_unif hInt₀ hInt_near hrep_near hprod_near
    hfiber_eq_near hfiber_adj hIntA_near hIntB_near

/-- **General 5-Parameter Affine Meta-Atom Similarity Gradient**: for a perturbation
$\mathbf{p}_0 \mapsto \mathbf{p}_0 + \alpha \mathbf{e}_j$ ($j \in \mathrm{Fin}\,5$) of a
non-degenerate affine parameter configuration (`p₀.scaleX ≠ 0`, `p₀.scaleY ≠ 0`) inducing the
Eulerian deformation `affineParamDeformation p₀ hsx hsy j α`, the derivative of $M_{\mathbf{w}}$ at
$\alpha = 0$ is
$$j \omega (\varepsilon_i - \varepsilon_0) \int_{\partial\Omega} (\mathbf{E}_a(\mathbf{x}) \cdot
\mathbf{E}_f(\mathbf{x})) \langle \mathbf{V}_{p_0, j}(\mathbf{x}),
\hat{\mathbf{i}}_n(\mathbf{x}) \rangle\,d\sigma(\mathbf{x}).$$ -/
theorem hasDerivAt_similarityFn_affineParam
    {Ω W : Set (EuclideanSpace ℝ (Fin 2))}
    (hΩ : TauCeti.PDE.IsCompactSmoothDomain Ω) (hW : IsOpen W) (hsub : Ω ⊆ W)
    (p₀ : AffineAtomParams) (hsx : p₀.scaleX ≠ 0) (hsy : p₀.scaleY ≠ 0) (j : Fin 5)
    {G : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℂ}
    (hG : IsReciprocalGreenKernel G) {μ_S : Measure (EuclideanSpace ℝ (Fin 2))} [SFinite μ_S]
    {ω : ℝ} {ε₀ ε_i : ℂ} {w : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)}
    {E_f : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)}
    (hEa_cd : ContDiffOn ℝ 1 (greenRadiatedField G μ_S (fun x ↦ Elasticity.conjPlanarVec (w x))) W)
    (hEf_cd : ∀ᶠ α in 𝓝 (0 : ℝ), ContDiffOn ℝ 1 (E_f α) W)
    (hEf_unif : TendstoUniformlyOn E_f (E_f 0) (𝓝 (0 : ℝ)) W)
    (hDEf_unif : TendstoUniformlyOn (fun α x ↦ fderiv ℝ (E_f α) x) (fderiv ℝ (E_f 0)) (𝓝 (0 : ℝ)) W)
    (hInt₀ : Integrable (fun x ↦
      Elasticity.planarBilinDot (Elasticity.conjPlanarVec (w x)) (E_f 0 x)) μ_S)
    (hInt_near : ∀ᶠ α in 𝓝 (0 : ℝ), Integrable (fun x ↦
      Elasticity.planarBilinDot (Elasticity.conjPlanarVec (w x)) (E_f α x)) μ_S)
    (hrep_near : ∀ᶠ α in 𝓝 (0 : ℝ), ∀ᵐ x ∂μ_S, E_f α x - E_f 0 x = greenRadiatedField G volume
      (equivCurrentSource ω ε₀ ε_i Ω (affineParamDeformation p₀ hsx hsy j α '' Ω) (E_f α)) x)
    (hprod_near : ∀ᶠ α in 𝓝 (0 : ℝ), Integrable
      (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
        Elasticity.planarBilinDot (Elasticity.conjPlanarVec (w p.1)) (planarMatMulVec (G p.1 p.2)
          (equivCurrentSource ω ε₀ ε_i Ω
            (affineParamDeformation p₀ hsx hsy j α '' Ω) (E_f α) p.2))) (μ_S.prod volume))
    (hfiber_eq_near : ∀ᶠ α in 𝓝 (0 : ℝ), ∀ᵐ x ∂μ_S, Integrable (fun y ↦ planarMatMulVec (G x y)
      (equivCurrentSource ω ε₀ ε_i Ω
        (affineParamDeformation p₀ hsx hsy j α '' Ω) (E_f α) y)) volume)
    (hfiber_adj : ∀ᵐ y ∂volume,
      Integrable (fun x ↦ planarMatMulVec (G y x) (Elasticity.conjPlanarVec (w x))) μ_S)
    (hIntA_near : ∀ᶠ α in 𝓝 (0 : ℝ), IntegrableOn (fun y ↦ Elasticity.planarBilinDot
      (greenRadiatedField G μ_S (fun x ↦ Elasticity.conjPlanarVec (w x)) y) (E_f α y))
      (affineParamDeformation p₀ hsx hsy j α '' Ω \ Ω))
    (hIntB_near : ∀ᶠ α in 𝓝 (0 : ℝ), IntegrableOn (fun y ↦ Elasticity.planarBilinDot
      (greenRadiatedField G μ_S (fun x ↦ Elasticity.conjPlanarVec (w x)) y) (E_f α y))
      (Ω \ affineParamDeformation p₀ hsx hsy j α '' Ω)) :
    HasDerivAt (fun α ↦ similarityFn μ_S w (E_f α))
      (similarityBoundaryGrad ω ε₀ ε_i Ω
        (fun x ↦ ⟪affineParamVelocity p₀ hsx hsy j x, TauCeti.PDE.boundaryOutwardUnitNormal Ω x⟫_ℝ)
        (greenRadiatedField G μ_S (fun x ↦ Elasticity.conjPlanarVec (w x))) (E_f 0)) 0 := by
  have hscale_near : ∀ᶠ α in 𝓝 (0 : ℝ),
      (p₀.updateParam j α).scaleX ≠ 0 ∧ (p₀.updateParam j α).scaleY ≠ 0 := by
    have hcontX : Continuous (fun α : ℝ ↦ (p₀.updateParam j α).scaleX) := by
      fin_cases j <;> simp <;> continuity
    have hcontY : Continuous (fun α : ℝ ↦ (p₀.updateParam j α).scaleY) := by
      fin_cases j <;> simp <;> continuity
    exact (hcontX.continuousAt (x := 0)).eventually_ne (by simpa using hsx) |>.and
      ((hcontY.continuousAt (x := 0)).eventually_ne (by simpa using hsy))
  have hT_inj : ∀ᶠ α in 𝓝 (0 : ℝ), InjOn (affineParamDeformation p₀ hsx hsy j α) Ω := by
    filter_upwards [hscale_near] with α ⟨hsx', hsy'⟩
    exact ((affineAtomEquiv (p₀.updateParam j α) hsx' hsy').injective.comp
      (affineAtomEquiv p₀ hsx hsy).symm.injective).injOn
  exact hasDerivAt_similarityFn_eulerian hΩ hW hsub hG
    (affineParamDeformation_zero p₀ hsx hsy j) hT_inj
    ((contDiff_uncurry_affineParamDeformation p₀ hsx hsy j).of_le (by simp)).contDiffOn
    (fun x _ ↦ hasDerivAt_affineParamDeformation p₀ hsx hsy j x)
    ((contDiff_affineParamVelocity p₀ hsx hsy j).of_le (by simp)).contDiffOn
    hEa_cd hEf_cd hEf_unif hDEf_unif hInt₀ hInt_near hrep_near hprod_near
    hfiber_eq_near hfiber_adj hIntA_near hIntB_near

end SimilarityBoundaryGradients

end Papers.arxiv_2603_15210

end

end
