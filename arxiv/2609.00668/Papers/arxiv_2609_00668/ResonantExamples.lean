module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jongha Lee, Suhwan Lee, Jae Won Lee,
   "Rigidity of Euclidean Minimal Hypersurfaces under Nonuniform Diagonal Dilations",
   arXiv:2609.00668, https://arxiv.org/abs/2609.00668. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Papers.arxiv_2609_00668.DiagonalDilation

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Resonant Weight Systems and Nonflat Minimal Examples

This module formalizes the resonance dichotomy and explicit nonflat Euclidean minimal hypersurface
examples remaining minimal along genuinely nonuniform positive diagonal dilation families, under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2609_00668.resonance_pair_classification`, `not_isPairSumNonresonant_iff`:
  dichotomy separating pair-sum resonances into shared-index (repeated-weight) resonances and
  four-index resonances between disjoint pairs.
- `Papers.arxiv_2609_00668.helicoidWeights`, `helicoidDefiningFun`, `helicoidPatch`,
  `prop_resonance_helicoid`: the three-dimensional helicoid patch `{x_3 = c \arctan(x_2 / x_1)}`
  on `{x_1, x_2 > 0}` under `(1, 1, \gamma)` (`\gamma > 0`, `\gamma \ne 1`).
- `Papers.arxiv_2609_00668.coneWeights`, `coneDefiningFun`, `regularQuadraticCone`,
  `prop_resonance_cone`: the regular quadratic cone `{x_1 x_4 + x_2 x_3 = 0} \setminus \{0\}`
  in `ℝ^4` invariant under `(1, 2, 3, 4)`.

## Source correspondence

- `\label{rem:resonance-open}`: `resonance_pair_classification`, `not_isPairSumNonresonant_iff`.
- `\label{prop:resonance}` (part 1), `\label{eq:helicoid}`: `helicoidWeights`,
  `helicoidDefiningFun`, `helicoidPatch`, `pairCoeff_helicoidDefiningFun_*`,
  `prop_resonance_helicoid`.
- `\label{prop:resonance}` (part 2), `\label{eq:cone-hess}`: `coneWeights`,
  `coneDefiningFun`, `regularQuadraticCone`, `laplacian_coneDefiningFun`,
  `hessianBilin_coneDefiningFun_gradient`, `pairCoeff_coneDefiningFun_*`, `prop_resonance_cone`.

## Formalization Notes

None.
-/

public section

open Filter Function Manifold Module Set Topology
open scoped ContDiff Manifold RealInnerProductSpace Topology

noncomputable section

namespace Papers.arxiv_2609_00668

/-! ### 1. Analytic submanifolds, coordinate derivatives, and orthogonal transport -/

section AnalyticAndCalculusHelpers

/-- A subset `S ⊆ U` (`1 ≤ n`) cut out by a global regular defining function `F` that is
real-analytic (`C^ω`) on `U` is an embedded real-analytic hypersurface. -/
theorem isEmbeddedAnalyticHypersurface_of_global_regularDefiningFunction {n : ℕ} (hn : 1 ≤ n)
    {S U : Set (EuclideanSpace ℝ (Fin n))} {F : EuclideanSpace ℝ (Fin n) → ℝ}
    (hSU : S ⊆ U) (hF : IsRegularDefiningFunction S U F) (hFω : ContDiffOn ℝ ω F U) :
    IsEmbeddedAnalyticHypersurface S := by
  rw [isEmbeddedAnalyticHypersurface_iff]
  refine ⟨hn, Manifold.isEmbeddedSubmanifold_of_local_submersion (by norm_num : (1 : ℕ∞ω) ≤ ω)
    (by rw [finrank_euclideanSpace_fin]; omega) fun x hxS ↦ ?_⟩
  have hxU : x ∈ U := hSU hxS
  let i₀ : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) - (n - 1)) := ⟨0, by
    rw [finrank_euclideanSpace_fin]; omega⟩
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) - (n - 1) = 1 := by
    rw [finrank_euclideanSpace_fin]; omega
  have hsub_fin : ∀ j : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) - (n - 1)), j = i₀ :=
    fun j ↦ Fin.ext (by have := j.2; dsimp [i₀]; omega)
  let g : EuclideanSpace ℝ (Fin n) →
      (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) - (n - 1)) → ℝ) := fun z _ ↦ F z
  refine ⟨U, g, hF.isOpen, hxU, contMDiffOn_iff_contDiffOn.2 (contDiffOn_pi.2 fun _ ↦ hFω), ?_, ?_⟩
  · ext z
    have hz := Set.ext_iff.1 hF.inter_eq z
    simp only [mem_inter_iff, mem_ofPred_eq, g, funext_iff, Pi.zero_apply] at hz ⊢
    exact ⟨fun h ↦ ⟨(hz.1 h).1, fun _ ↦ (hz.1 h).2⟩, fun ⟨hzU, hgz⟩ ↦ hz.2 ⟨hzU, hgz i₀⟩⟩
  · intro w
    let w' : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) - (n - 1)) → ℝ := w
    obtain ⟨v, hv⟩ := hF.surjective_fderiv ⟨hxS, hxU⟩ (w' i₀)
    have hg_has : HasFDerivAt g (ContinuousLinearMap.pi fun _ ↦ fderiv ℝ F x) x :=
      hasFDerivAt_pi.2 fun _ ↦ (hF.differentiableAt hxU).hasFDerivAt
    refine ⟨v, ?_⟩
    rw [hg_has.hasMFDerivAt.mfderiv]
    change (ContinuousLinearMap.pi fun _ ↦ fderiv ℝ F x) v = w'
    ext j; rw [hsub_fin j, ContinuousLinearMap.pi_apply, hv]

/-- Nonvanishing of any pair coefficient `C_{ij}[F](x)` on a regular level locus implies that the
intrinsic second fundamental form `II_x` is nonzero. -/
theorem secondFundamentalFormVec_ne_zero_of_pairCoeff_ne_zero {n : ℕ}
    {S U : Set (EuclideanSpace ℝ (Fin n))} {F : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : IsRegularDefiningFunction S U F) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ S ∩ U)
    {i j : Fin n} (hC : pairCoeff F i j x ≠ 0) :
    secondFundamentalFormVec S x ≠ 0 := by
  intro h0
  let v : hypersurfaceTangentSpace S x :=
    ⟨pairVec F i j x, pairVec_mem_hypersurfaceTangentSpace hF hx i j⟩
  have hscal : secondFundamentalFormScalar S x (-(‖gradient F x‖⁻¹ • gradient F x)) v v = 0 := by
    rw [secondFundamentalFormScalar_def, h0]; simp
  rw [pairCoeff_eq_norm_gradient_mul_secondFundamentalFormScalar hF hx i j, hscal, mul_zero] at hC
  exact hC rfl

/-- Coordinate projection `x ↦ x k` as a continuous linear functional. -/
def coordProjCLM {n : ℕ} (k : Fin n) : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z ↦ z k, map_add' := fun _ _ ↦ by simp, map_smul' := fun _ _ ↦ by simp }

/-- Smoothness (`C^r`) of coordinate projection `z ↦ z k`. -/
theorem contDiff_coord {n : ℕ} {r : WithTop ℕ∞} (k : Fin n) :
    ContDiff ℝ r (fun z : EuclideanSpace ℝ (Fin n) ↦ z k) := (coordProjCLM k).contDiff

/-- Differentiability of coordinate projection `z ↦ z k`. -/
theorem differentiableAt_coord {n : ℕ} (k : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    DifferentiableAt ℝ (fun z : EuclideanSpace ℝ (Fin n) ↦ z k) x :=
  (coordProjCLM k).differentiableAt

/-- Differentiability of a quotient `z ↦ f z / g z` when `g x ≠ 0`. -/
theorem differentiableAt_div_fun {n : ℕ} {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (hg0 : g x ≠ 0) :
    DifferentiableAt ℝ (fun z ↦ f z / g z) x := by
  have heq : (fun z ↦ f z / g z) = fun z ↦ f z * (g z)⁻¹ := funext fun _ ↦ div_eq_mul_inv _ _
  rw [heq]; exact hf.fun_mul (hg.fun_inv hg0)

/-- Coordinate partial derivative of coordinate projection `z ↦ z k`. -/
theorem coordPartial_coord {n : ℕ} (k i : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    coordPartial (fun z : EuclideanSpace ℝ (Fin n) ↦ z k) i x = if i = k then 1 else 0 := by
  rw [coordPartial_def]
  change fderiv ℝ (coordProjCLM k) x (EuclideanSpace.single i 1) = _
  rw [(coordProjCLM k).fderiv]
  change (EuclideanSpace.single i (1 : ℝ)) k = _
  simp [EuclideanSpace.single, PiLp.single_apply, eq_comm]

/-- Quotient rule for `coordPartial`. -/
theorem coordPartial_div {n : ℕ} {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (hg0 : g x ≠ 0) (i : Fin n) :
    coordPartial (fun z ↦ f z / g z) i x =
      (coordPartial f i x * g x - f x * coordPartial g i x) / g x ^ 2 := by
  have heq : (fun z ↦ f z / g z) = fun z ↦ f z * (g z)⁻¹ := funext fun _ ↦ div_eq_mul_inv _ _
  have h1 : (fun z ↦ g z * (g z)⁻¹) =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) :=
    Filter.eventuallyEq_of_mem (hg.continuousAt.preimage_mem_nhds (isOpen_ne.mem_nhds hg0))
      fun _ hz ↦ mul_inv_cancel₀ hz
  have hprod := coordPartial_congr_nhds h1 i
  rw [coordPartial_mul hg (hg.fun_inv hg0) i, coordPartial_const] at hprod
  have hinv : coordPartial (fun z ↦ (g z)⁻¹) i x = -coordPartial g i x / g x ^ 2 := by
    have hmul : g x * coordPartial (fun z ↦ (g z)⁻¹) i x = -coordPartial g i x * (g x)⁻¹ := by
      linarith
    calc
      coordPartial (fun z ↦ (g z)⁻¹) i x =
          (g x)⁻¹ * (g x * coordPartial (fun z ↦ (g z)⁻¹) i x) := by
        field_simp [hg0]
      _ = (g x)⁻¹ * (-coordPartial g i x * (g x)⁻¹) := by rw [hmul]
      _ = -coordPartial g i x / g x ^ 2 := by field_simp [hg0]
  rw [heq, @coordPartial_mul n f (fun z ↦ (g z)⁻¹) x hf (hg.fun_inv hg0) i, hinv]
  field_simp [hg0]; ring

/-- Chain rule for `coordPartial` applied to `Real.arctan ∘ f`. -/
theorem coordPartial_arctan {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hf : DifferentiableAt ℝ f x) (i : Fin n) :
    coordPartial (fun z ↦ Real.arctan (f z)) i x = (1 / (1 + f x ^ 2)) * coordPartial f i x := by
  rw [coordPartial_def, fderiv_arctan hf, smul_apply, smul_eq_mul, ← coordPartial_def]

/-- Differentiability of `z ↦ z_0^2 + z_1^2`. -/
theorem diffAt_r2_finN {n : ℕ} (hn : 2 ≤ n) (x : EuclideanSpace ℝ (Fin n)) :
    DifferentiableAt ℝ
      (fun z : EuclideanSpace ℝ (Fin n) ↦ z ⟨0, by omega⟩ ^ 2 + z ⟨1, by omega⟩ ^ 2) x := by
  have hsq : (fun z : EuclideanSpace ℝ (Fin n) ↦ z ⟨0, by omega⟩ ^ 2 + z ⟨1, by omega⟩ ^ 2) =
      fun z ↦ z ⟨0, by omega⟩ * z ⟨0, by omega⟩ + z ⟨1, by omega⟩ * z ⟨1, by omega⟩ := by
    ext z; ring
  rw [hsq]
  exact ((differentiableAt_coord ⟨0, by omega⟩ x).fun_mul
    (differentiableAt_coord ⟨0, by omega⟩ x)).fun_add
    ((differentiableAt_coord ⟨1, by omega⟩ x).fun_mul (differentiableAt_coord ⟨1, by omega⟩ x))

/-- Coordinate partial derivative of `z ↦ z_0^2 + z_1^2`. -/
theorem coordPartial_r2_finN {n : ℕ} (hn : 2 ≤ n) (i : Fin n)
    (x : EuclideanSpace ℝ (Fin n)) :
    coordPartial
      (fun z : EuclideanSpace ℝ (Fin n) ↦ z ⟨0, by omega⟩ ^ 2 + z ⟨1, by omega⟩ ^ 2) i x =
      (if i = ⟨0, by omega⟩ then 2 * x ⟨0, by omega⟩ else 0) +
        (if i = ⟨1, by omega⟩ then 2 * x ⟨1, by omega⟩ else 0) := by
  let i₀ : Fin n := ⟨0, by omega⟩; let i₁ : Fin n := ⟨1, by omega⟩
  have hsq : (fun z : EuclideanSpace ℝ (Fin n) ↦ z i₀ ^ 2 + z i₁ ^ 2) =
      fun z ↦ z i₀ * z i₀ + z i₁ * z i₁ := by ext z; ring
  rw [hsq,
    @coordPartial_add n (fun z ↦ z i₀ * z i₀) (fun z ↦ z i₁ * z i₁) x
      ((differentiableAt_coord i₀ x).fun_mul (differentiableAt_coord i₀ x))
      ((differentiableAt_coord i₁ x).fun_mul (differentiableAt_coord i₁ x)) i,
    coordPartial_mul (differentiableAt_coord i₀ x) (differentiableAt_coord i₀ x) i,
    coordPartial_mul (differentiableAt_coord i₁ x) (differentiableAt_coord i₁ x) i,
    coordPartial_coord, coordPartial_coord]; split_ifs <;> ring

/-- Second coordinate partial derivative when `∂_i F` agrees near `x` with
`s z_k / (z_0^2 + z_1^2)`. -/
theorem coordHessian_coord_div {n : ℕ} (hn : 2 ≤ n)
    {F : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)} (hF : ContDiffAt ℝ 2 F x)
    (hr2 : x ⟨0, by omega⟩ ^ 2 + x ⟨1, by omega⟩ ^ 2 ≠ 0) (i j k : Fin n) (s : ℝ)
    (hev : coordPartial F i =ᶠ[𝓝 x]
      fun z ↦ s * z k / (z ⟨0, by omega⟩ ^ 2 + z ⟨1, by omega⟩ ^ 2)) :
    coordHessian F i j x =
      (s * (if j = k then 1 else 0) * (x ⟨0, by omega⟩ ^ 2 + x ⟨1, by omega⟩ ^ 2) -
        s * x k * ((if j = ⟨0, by omega⟩ then 2 * x ⟨0, by omega⟩ else 0) +
          (if j = ⟨1, by omega⟩ then 2 * x ⟨1, by omega⟩ else 0))) /
        (x ⟨0, by omega⟩ ^ 2 + x ⟨1, by omega⟩ ^ 2) ^ 2 := by
  rw [coordHessian_eq_coordPartial_coordPartial hF i j, coordPartial_congr_nhds hev j,
    coordPartial_div ((differentiableAt_coord k x).const_mul s) (diffAt_r2_finN hn x) hr2 j,
    coordPartial_const_mul, coordPartial_coord, coordPartial_r2_finN hn]

/-- Orthogonal coordinate permutation on `EuclideanSpace ℝ (Fin n)` induced by
`σ : Equiv.Perm (Fin n)`, sending the `i`-th coordinate to the `σ i`-th coordinate. -/
def permLinearIsometryEquiv {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun x := WithLp.toLp 2 fun i ↦ x (σ.symm i)
  invFun y := WithLp.toLp 2 fun i ↦ y (σ i)
  left_inv x := by ext i; simp
  right_inv y := by ext i; simp
  map_add' x y := by ext i; simp
  map_smul' c x := by ext i; simp
  norm_map' x := by
    let y : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun i ↦ x (σ.symm i)
    have hsq : ‖y‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
      exact Equiv.sum_comp σ.symm (fun i ↦ x i ^ 2)
    change ‖y‖ = ‖x‖
    nlinarith [norm_nonneg y, norm_nonneg x]

@[simp, grind =]
theorem permLinearIsometryEquiv_apply {n : ℕ} (σ : Equiv.Perm (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    permLinearIsometryEquiv σ x i = x (σ.symm i) := by rfl

@[simp, grind =]
theorem permLinearIsometryEquiv_symm_apply {n : ℕ} (σ : Equiv.Perm (Fin n))
    (y : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    (permLinearIsometryEquiv σ).symm y i = y (σ i) := by rfl

/-- Intertwining of `diagDilation` with coordinate permutation:
`D_g(t) ∘ L_σ = L_σ ∘ D_{g ∘ σ}(t)`. -/
theorem diagDilation_permLinearIsometryEquiv {n : ℕ} (g : Fin n → ℝ) (t : ℝ)
    (σ : Equiv.Perm (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    diagDilation g t (permLinearIsometryEquiv σ x) =
      permLinearIsometryEquiv σ (diagDilation (g ∘ σ) t x) := by
  ext i; simp [permLinearIsometryEquiv_apply, diagDilation_apply]

/-- Image of `diagDilation` under coordinate permutation. -/
theorem image_diagDilation_permLinearIsometryEquiv {n : ℕ} (g : Fin n → ℝ) (t : ℝ)
    (σ : Equiv.Perm (Fin n)) (S : Set (EuclideanSpace ℝ (Fin n))) :
    diagDilation g t '' (permLinearIsometryEquiv σ '' S) =
      permLinearIsometryEquiv σ '' (diagDilation (g ∘ σ) t '' S) := by
  ext y
  simp only [mem_image, exists_exists_and_eq_and]
  exact ⟨fun ⟨x, hxS, h⟩ ↦ ⟨x, hxS, by rw [← h, diagDilation_permLinearIsometryEquiv]⟩,
    fun ⟨x, hxS, h⟩ ↦ ⟨x, hxS, by rw [← h, diagDilation_permLinearIsometryEquiv]⟩⟩

private theorem gradient_linearIsometryEquiv_comp {n : ℕ}
    (L : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    {F : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hF : DifferentiableAt ℝ F x) :
    gradient (fun y ↦ F (L.symm y)) (L x) = L (gradient F x) := by
  let Le := L.toContinuousLinearEquiv
  refine ext_inner_right ℝ fun v ↦ ?_
  rw [inner_gradient_left]
  have hcomp : fderiv ℝ (fun y ↦ F (L.symm y)) (L x) =
      (fderiv ℝ F x).comp (Le.symm : _ →L[ℝ] _) := by
    have hx' : Le.symm (L x) = x := L.symm_apply_apply x
    have h1 := fderiv_comp (L x) (by rw [hx']; exact hF) Le.symm.differentiableAt
    rw [hx', Le.symm.fderiv] at h1; exact h1
  rw [hcomp, ContinuousLinearMap.comp_apply]
  change fderiv ℝ F x (L.symm v) = ⟪L (gradient F x), v⟫
  rw [← inner_gradient_left, ← L.inner_map_map (gradient F x) (L.symm v), L.apply_symm_apply]

private theorem hessianBilin_linearIsometryEquiv_comp {n : ℕ}
    (L : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    {F : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hF : ContDiffAt ℝ 2 F x) (u v : EuclideanSpace ℝ (Fin n)) :
    hessianBilin (fun y ↦ F (L.symm y)) (L x) u v =
      hessianBilin F x (L.symm u) (L.symm v) := by
  let Le := L.toContinuousLinearEquiv
  let compR := (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin n))
    (EuclideanSpace ℝ (Fin n)) ℝ).flip (Le.symm : _ →L[ℝ] _)
  have hx0 : Le.symm (L x) = x := L.symm_apply_apply x
  have hf_eq : fderiv ℝ (fun y ↦ F (L.symm y)) = fun z ↦ compR (fderiv ℝ F (Le.symm z)) := by
    ext z w
    change fderiv ℝ (F ∘ Le.symm) z w = (fderiv ℝ F (Le.symm z)).comp (Le.symm : _ →L[ℝ] _) w
    by_cases hFz : DifferentiableAt ℝ F (Le.symm z)
    · rw [fderiv_comp z hFz Le.symm.differentiableAt, Le.symm.fderiv]
    · have hnot : ¬ DifferentiableAt ℝ (F ∘ Le.symm) z := by
        intro hd
        have heq : (F ∘ Le.symm) ∘ Le = F := by ext y; simp [Le]
        have hd' : DifferentiableAt ℝ (F ∘ Le.symm) (Le (Le.symm z)) := by rwa [Le.apply_symm_apply]
        have hcomp2 := hd'.comp (Le.symm z) Le.differentiableAt
        rw [heq] at hcomp2; exact hFz hcomp2
      rw [fderiv_zero_of_not_differentiableAt hnot, fderiv_zero_of_not_differentiableAt hFz,
        ContinuousLinearMap.zero_comp]
  have hdF : DifferentiableAt ℝ (fderiv ℝ F) (Le.symm (L x)) := by
    rw [hx0]; exact (hF.fderiv_right (m := 1) le_rfl).differentiableAt (by norm_num)
  have hcomp2 : fderiv ℝ (fun z ↦ compR (fderiv ℝ F (Le.symm z))) (L x) =
      compR.comp ((fderiv ℝ (fderiv ℝ F) (Le.symm (L x))).comp (Le.symm : _ →L[ℝ] _)) := by
    have h2 := fderiv_comp (L x) (compR.differentiableAt.comp _ hdF) Le.symm.differentiableAt
    rw [fderiv_comp (Le.symm (L x)) compR.differentiableAt hdF, compR.fderiv, Le.symm.fderiv] at h2
    exact h2
  rw [hessianBilin_def, hf_eq, hcomp2, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, hx0]
  simp only [compR, ContinuousLinearMap.flip_apply, ContinuousLinearMap.compL_apply,
    ContinuousLinearMap.comp_apply, hessianBilin_def]; rfl

private theorem isRegularDefiningFunction_image_linearIsometryEquiv {n : ℕ}
    (L : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    {S U : Set (EuclideanSpace ℝ (Fin n))} {F : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : IsRegularDefiningFunction S U F) :
    IsRegularDefiningFunction (L '' S) (L '' U) (fun y ↦ F (L.symm y)) := by
  let Le := L.toContinuousLinearEquiv
  rw [isRegularDefiningFunction_iff]
  refine ⟨Le.toHomeomorph.isOpenMap U hF.isOpen,
    hF.contDiffOn.comp Le.symm.contDiff.contDiffOn fun y ⟨x, hxU, hy⟩ ↦ by
      rw [← hy]; simpa using hxU,
    ?_, ?_⟩
  · ext y; simp only [mem_inter_iff, mem_image, mem_ofPred_eq]
    constructor
    · rintro ⟨⟨x, hxS, rfl⟩, ⟨x', hx'U, hx'⟩⟩
      have hxx' : x = x' := (L.injective hx').symm; subst hxx'
      exact ⟨⟨x, hx'U, rfl⟩, by simpa using hF.eq_zero_of_mem ⟨hxS, hx'U⟩⟩
    · rintro ⟨⟨x, hxU, rfl⟩, hF0⟩
      simp only [LinearIsometryEquiv.symm_apply_apply] at hF0
      exact ⟨⟨x, (hF.mem_iff_eq_zero hxU).2 hF0, rfl⟩, ⟨x, hxU, rfl⟩⟩
  · rintro _ ⟨⟨x, hxS, rfl⟩, ⟨x', hx'U, hx'⟩⟩
    have hxx' : x = x' := (L.injective hx').symm; subst hxx'
    rw [gradient_linearIsometryEquiv_comp L (hF.differentiableAt hx'U)]
    exact L.injective.ne_iff' (map_zero L) |>.2 (hF.gradient_ne_zero ⟨hxS, hx'U⟩)

private theorem levelSetMinOp_linearIsometryEquiv_comp {n : ℕ}
    (L : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    {F : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hF : ContDiffAt ℝ 2 F x) :
    levelSetMinOp (fun y ↦ F (L.symm y)) (L x) = levelSetMinOp F x := by
  have hgrad := gradient_linearIsometryEquiv_comp L (hF.differentiableAt (by norm_num))
  have hhess := hessianBilin_linearIsometryEquiv_comp L hF
  have hlap : laplacian (fun y ↦ F (L.symm y)) (L x) = laplacian F x := by
    let b := EuclideanSpace.basisFun (Fin n) ℝ
    let B : LinearMap.BilinForm ℝ (EuclideanSpace ℝ (Fin n)) :=
      LinearMap.mk₂ ℝ (fun u v ↦ hessianBilin F x u v)
        (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
        (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
    have hb_apply : ∀ i : Fin n, (b i : EuclideanSpace ℝ (Fin n)) = EuclideanSpace.single i 1 := by
      intro i; ext j
      simp [b, EuclideanSpace.basisFun_apply, EuclideanSpace.single, PiLp.single_apply]
    have h1 : laplacian (fun y ↦ F (L.symm y)) (L x) =
        ∑ i : Fin n, B ((b.map L.symm) i) ((b.map L.symm) i) := by
      rw [laplacian_def]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [coordHessian_def, hhess, OrthonormalBasis.map_apply, hb_apply]; rfl
    have h2 : laplacian F x = ∑ i : Fin n, B (b i) (b i) := by
      rw [laplacian_def]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [coordHessian_def, hb_apply]; rfl
    rw [h1, h2]
    exact (TauCeti.bilinFormTrace_eq_sum B (b.map L.symm)).symm.trans
      (TauCeti.bilinFormTrace_eq_sum B b)
  rw [levelSetMinOp_def, levelSetMinOp_def, hgrad, L.norm_map, hlap, hhess]
  simp only [L.symm_apply_apply]

/-- Linear isometries of `EuclideanSpace ℝ (Fin n)` preserve Euclidean minimality. -/
theorem IsEuclideanMinimal.image_linearIsometryEquiv {n : ℕ}
    (L : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS : IsEuclideanMinimal S) :
    IsEuclideanMinimal (L '' S) := by
  obtain ⟨hn, hS_emb, hS_min⟩ := isEuclideanMinimal_iff.1 hS
  rw [isEuclideanMinimal_iff]
  refine ⟨hn, hS_emb.image_continuousLinearEquiv L.toContinuousLinearEquiv, ?_⟩
  rintro _ ⟨x, hxS, rfl⟩
  obtain ⟨U, F, hxU, hF⟩ :=
    (isEmbeddedC2Hypersurface_iff_exists_regularDefiningFunction (by omega)).1 hS_emb x hxS
  have hF' := isRegularDefiningFunction_image_linearIsometryEquiv L hF
  have hx' : L x ∈ (L '' S) ∩ (L '' U) := ⟨⟨x, hxS, rfl⟩, ⟨x, hxU, rfl⟩⟩
  rw [meanCurvatureVec_eq_zero_iff_levelSetMinOp_eq_zero hn hF' hx',
    levelSetMinOp_linearIsometryEquiv_comp L (hF.contDiffAt hxU)]
  exact (meanCurvatureVec_eq_zero_iff_levelSetMinOp_eq_zero hn hF ⟨hxS, hxU⟩).1 (hS_min x hxS)

/-- Linear isometries preserve nonvanishing of the vector second fundamental form. -/
theorem secondFundamentalFormVec_ne_zero_image_linearIsometryEquiv {n : ℕ}
    (L : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    {S U : Set (EuclideanSpace ℝ (Fin n))} {F : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : IsRegularDefiningFunction S U F) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ S ∩ U)
    (hII : secondFundamentalFormVec S x ≠ 0) :
    secondFundamentalFormVec (L '' S) (L x) ≠ 0 := by
  let Le := L.toContinuousLinearEquiv
  have hF' := isRegularDefiningFunction_image_linearIsometryEquiv L hF
  have hx' : L x ∈ (L '' S) ∩ (L '' U) := ⟨⟨x, hx.1, rfl⟩, ⟨x, hx.2, rfl⟩⟩
  have hnot_all : ¬ ∀ u v : hypersurfaceTangentSpace S x,
      hessianBilin F x (u : EuclideanSpace ℝ (Fin n)) (v : EuclideanSpace ℝ (Fin n)) = 0 := by
    rwa [← secondFundamentalFormVec_eq_zero_iff_hessianBilin_eq_zero hF hx]
  push Not at hnot_all
  obtain ⟨u, v, huv⟩ := hnot_all
  have hu' : L (u : EuclideanSpace ℝ (Fin n)) ∈ hypersurfaceTangentSpace (L '' S) (L x) := by
    change Le (u : EuclideanSpace ℝ (Fin n)) ∈ hypersurfaceTangentSpace (Le '' S) (Le x)
    rw [hypersurfaceTangentSpace_image_continuousLinearEquiv]; exact Submodule.mem_map_of_mem u.2
  have hv' : L (v : EuclideanSpace ℝ (Fin n)) ∈ hypersurfaceTangentSpace (L '' S) (L x) := by
    change Le (v : EuclideanSpace ℝ (Fin n)) ∈ hypersurfaceTangentSpace (Le '' S) (Le x)
    rw [hypersurfaceTangentSpace_image_continuousLinearEquiv]; exact Submodule.mem_map_of_mem v.2
  intro hII'
  have hzero := (secondFundamentalFormVec_eq_zero_iff_hessianBilin_eq_zero hF' hx').1 hII'
    ⟨L (u : EuclideanSpace ℝ (Fin n)), hu'⟩ ⟨L (v : EuclideanSpace ℝ (Fin n)), hv'⟩
  rw [hessianBilin_linearIsometryEquiv_comp L (hF.contDiffAt hx.2),
    L.symm_apply_apply, L.symm_apply_apply] at hzero
  exact huv hzero

end AnalyticAndCalculusHelpers

/-! ### 2. Resonance dichotomy -/

section ResonanceClassification

/-- **Resonance dichotomy**: any coincidence `g_{i_1} + g_{j_1} = g_{i_2} + g_{j_2}` between
distinct ordered pairs `i_1 < j_1` and `i_2 < j_2` is either a shared-index resonance (forcing two
weights to coincide) or a four-index resonance between disjoint pairs. -/
theorem resonance_pair_classification {n : ℕ} (g : Fin n → ℝ) {i₁ j₁ i₂ j₂ : Fin n}
    (h1 : i₁ < j₁) (h2 : i₂ < j₂) (hsum : g i₁ + g j₁ = g i₂ + g j₂)
    (hne : (i₁, j₁) ≠ (i₂, j₂)) :
    (({i₁, j₁} ∩ {i₂, j₂} : Finset (Fin n)).Nonempty ∧ ¬ Function.Injective g) ∨
      Disjoint ({i₁, j₁} : Finset (Fin n)) {i₂, j₂} := by
  by_cases hdisj : Disjoint ({i₁, j₁} : Finset (Fin n)) {i₂, j₂}
  · exact Or.inr hdisj
  · rw [Finset.not_disjoint_iff] at hdisj
    obtain ⟨k, hk1, hk2⟩ := hdisj
    refine Or.inl ⟨⟨k, Finset.mem_inter.2 ⟨hk1, hk2⟩⟩, fun hinj ↦ ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk1 hk2
    rcases hk1 with rfl | rfl <;> rcases hk2 with hk2 | hk2
    · subst hk2; exact hne (Prod.ext rfl (hinj (by linarith)))
    · subst hk2; have := hinj (by linarith : g j₁ = g i₂); omega
    · subst hk2; have := hinj (by linarith : g i₁ = g j₂); omega
    · subst hk2; exact hne (Prod.ext (hinj (by linarith)) rfl)

/-- Failure of pair-sum nonresonance is equivalent to the existence of either repeated weights or a
four-index resonance between disjoint pairs. -/
theorem not_isPairSumNonresonant_iff {n : ℕ} (g : Fin n → ℝ) :
    ¬ IsPairSumNonresonant g ↔
      ∃ i₁ j₁ i₂ j₂ : Fin n, i₁ < j₁ ∧ i₂ < j₂ ∧
        g i₁ + g j₁ = g i₂ + g j₂ ∧ (i₁, j₁) ≠ (i₂, j₂) := by
  rw [isPairSumNonresonant_def]; push Not
  exact ⟨fun ⟨i₁, j₁, i₂, j₂, h1, h2, hsum, hne⟩ ↦
      ⟨i₁, j₁, i₂, j₂, h1, h2, hsum, fun hp ↦ hne (congrArg Prod.fst hp) (congrArg Prod.snd hp)⟩,
    fun ⟨i₁, j₁, i₂, j₂, h1, h2, hsum, hne⟩ ↦
      ⟨i₁, j₁, i₂, j₂, h1, h2, hsum, fun hi hj ↦ hne (Prod.ext hi hj)⟩⟩

end ResonanceClassification

/-! ### 3. Nonuniform three-weight helicoid patch -/

section HelicoidExample

/-- The three-dimensional helicoid weight tuple `(1, 1, \gamma)`. -/
def helicoidWeights (γ : ℝ) : Fin 3 → ℝ := ![1, 1, γ]

/-- The open quadrant `{x \in ℝ^3 : x_0 > 0, x_1 > 0}` on which the helicoid patch is defined. -/
def helicoidDomain : Set (EuclideanSpace ℝ (Fin 3)) := {x | 0 < x 0 ∧ 0 < x 1}

theorem isOpen_helicoidDomain : IsOpen helicoidDomain :=
  (isOpen_lt continuous_const (contDiff_coord (n := 3) (r := 1) 0).continuous).inter
    (isOpen_lt continuous_const (contDiff_coord (n := 3) (r := 1) 1).continuous)

/-- Defining function `F(x) = x_2 - c \arctan(x_1 / x_0)` for the helicoid patch in `ℝ^3`. -/
def helicoidDefiningFun (c : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  x 2 - c * Real.arctan (x 1 / x 0)

theorem helicoidDefiningFun_def (c : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    helicoidDefiningFun c x = x 2 - c * Real.arctan (x 1 / x 0) := by rfl

/-- The helicoid patch `\Sigma_c = \{x \in ℝ^3 : x_0 > 0, x_1 > 0, x_2 = c \arctan(x_1 / x_0)\}`. -/
def helicoidPatch (c : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | 0 < x 0 ∧ 0 < x 1 ∧ x 2 = c * Real.arctan (x 1 / x 0)}

theorem helicoidPatch_def (c : ℝ) :
    helicoidPatch c = {x | 0 < x 0 ∧ 0 < x 1 ∧ x 2 = c * Real.arctan (x 1 / x 0)} := by rfl

@[simp, grind =]
theorem mem_helicoidPatch_iff {c : ℝ} {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ helicoidPatch c ↔ 0 < x 0 ∧ 0 < x 1 ∧ x 2 = c * Real.arctan (x 1 / x 0) := by rfl

theorem helicoidPatch_subset_helicoidDomain (c : ℝ) :
    helicoidPatch c ⊆ helicoidDomain := fun _ hx ↦ ⟨hx.1, hx.2.1⟩

/-- Real-analytic (`C^ω`) regularity of `helicoidDefiningFun c` on `helicoidDomain`. -/
theorem contDiffOn_omega_helicoidDefiningFun (c : ℝ) :
    ContDiffOn ℝ ω (helicoidDefiningFun c) helicoidDomain := by
  have hdiv : ContDiffOn ℝ ω (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 1 / x 0) helicoidDomain :=
    (contDiff_coord 1).contDiffOn.fun_div (contDiff_coord 0).contDiffOn fun x hx ↦ hx.1.ne'
  exact (contDiff_coord 2).contDiffOn.sub
    (contDiffOn_const.mul ((Real.contDiff_arctan (n := ω)).comp_contDiffOn hdiv))

private theorem coordPartial_helicoidDefiningFun_apply (c : ℝ) (i : Fin 3)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ helicoidDomain) :
    coordPartial (helicoidDefiningFun c) i x =
      (if i = 2 then 1 else 0) -
        c * ((x 0 ^ 2 / (x 0 ^ 2 + x 1 ^ 2)) *
          (((if i = 1 then 1 else 0) * x 0 - x 1 * (if i = 0 then 1 else 0)) / x 0 ^ 2)) := by
  have hx0 : x 0 ≠ 0 := hx.1.ne'
  have hr2 : x 0 ^ 2 + x 1 ^ 2 ≠ 0 := by positivity
  have hdiv_diff := differentiableAt_div_fun (differentiableAt_coord 1 x)
    (differentiableAt_coord 0 x) hx0
  have hdef : helicoidDefiningFun c =
      fun z : EuclideanSpace ℝ (Fin 3) ↦ z 2 - c * Real.arctan (z 1 / z 0) := rfl
  rw [hdef,
    @coordPartial_sub 3 (fun z ↦ z 2) (fun z ↦ c * Real.arctan (z 1 / z 0)) x
      (differentiableAt_coord 2 x) (hdiv_diff.arctan.const_mul c) i,
    coordPartial_coord, coordPartial_const_mul, coordPartial_arctan hdiv_diff,
    coordPartial_div (differentiableAt_coord 1 x) (differentiableAt_coord 0 x) hx0,
    coordPartial_coord, coordPartial_coord,
    show 1 / (1 + (x 1 / x 0) ^ 2) = x 0 ^ 2 / (x 0 ^ 2 + x 1 ^ 2) by field_simp [hx0, hr2]]

/-- First coordinate partial derivatives of `helicoidDefiningFun c` on `helicoidDomain`. -/
theorem coordPartial_helicoidDefiningFun_zero (c : ℝ) {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ helicoidDomain) :
    coordPartial (helicoidDefiningFun c) 0 x = c * x 1 / (x 0 ^ 2 + x 1 ^ 2) := by
  have hx0 : x 0 ≠ 0 := hx.1.ne'
  have hr2 : x 0 ^ 2 + x 1 ^ 2 ≠ 0 := by positivity
  rw [coordPartial_helicoidDefiningFun_apply c 0 hx]; simp only [Fin.reduceEq, ↓reduceIte]
  field_simp [hx0, hr2]; ring

theorem coordPartial_helicoidDefiningFun_one (c : ℝ) {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ helicoidDomain) :
    coordPartial (helicoidDefiningFun c) 1 x = -c * x 0 / (x 0 ^ 2 + x 1 ^ 2) := by
  have hx0 : x 0 ≠ 0 := hx.1.ne'
  have hr2 : x 0 ^ 2 + x 1 ^ 2 ≠ 0 := by positivity
  rw [coordPartial_helicoidDefiningFun_apply c 1 hx]; simp only [Fin.reduceEq, ↓reduceIte]
  field_simp [hx0, hr2]; ring

theorem coordPartial_helicoidDefiningFun_two (c : ℝ) {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ helicoidDomain) :
    coordPartial (helicoidDefiningFun c) 2 x = 1 := by
  rw [coordPartial_helicoidDefiningFun_apply c 2 hx]; simp

/-- `helicoidDefiningFun c` is a global regular defining function for `helicoidPatch c` on
`helicoidDomain`. -/
theorem isRegularDefiningFunction_helicoidDefiningFun (c : ℝ) :
    IsRegularDefiningFunction (helicoidPatch c) helicoidDomain (helicoidDefiningFun c) := by
  rw [isRegularDefiningFunction_iff]
  refine ⟨isOpen_helicoidDomain, (contDiffOn_omega_helicoidDefiningFun c).of_le (by simp), ?_, ?_⟩
  · ext x
    simp only [mem_inter_iff, mem_helicoidPatch_iff, helicoidDomain, mem_ofPred_eq,
      helicoidDefiningFun_def, sub_eq_zero]; tauto
  · intro x hx hgrad0
    have h2 := coordPartial_helicoidDefiningFun_two c hx.2
    rw [coordPartial_eq_gradient_apply, hgrad0] at h2; simp at h2

/-- Second coordinate partial derivatives of `helicoidDefiningFun c` on `helicoidDomain`. -/
theorem coordHessian_helicoidDefiningFun_zero_zero (c : ℝ) {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ helicoidDomain) :
    coordHessian (helicoidDefiningFun c) 0 0 x =
      -2 * c * x 0 * x 1 / (x 0 ^ 2 + x 1 ^ 2) ^ 2 := by
  have hr2 : x 0 ^ 2 + x 1 ^ 2 ≠ 0 := by have := hx.1; have := hx.2; positivity
  rw [coordHessian_coord_div (by norm_num)
    ((isRegularDefiningFunction_helicoidDefiningFun c).contDiffAt hx) hr2 0 0 1 c
    (Filter.eventuallyEq_of_mem (isOpen_helicoidDomain.mem_nhds hx) fun _ hz ↦
      coordPartial_helicoidDefiningFun_zero c hz)]
  simp; ring

theorem coordHessian_helicoidDefiningFun_zero_one (c : ℝ) {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ helicoidDomain) :
    coordHessian (helicoidDefiningFun c) 0 1 x =
      c * (x 0 ^ 2 - x 1 ^ 2) / (x 0 ^ 2 + x 1 ^ 2) ^ 2 := by
  have hr2 : x 0 ^ 2 + x 1 ^ 2 ≠ 0 := by have := hx.1; have := hx.2; positivity
  rw [coordHessian_coord_div (by norm_num)
    ((isRegularDefiningFunction_helicoidDefiningFun c).contDiffAt hx) hr2 0 1 1 c
    (Filter.eventuallyEq_of_mem (isOpen_helicoidDomain.mem_nhds hx) fun _ hz ↦
      coordPartial_helicoidDefiningFun_zero c hz)]
  simp; ring

theorem coordHessian_helicoidDefiningFun_one_one (c : ℝ) {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ helicoidDomain) :
    coordHessian (helicoidDefiningFun c) 1 1 x =
      2 * c * x 0 * x 1 / (x 0 ^ 2 + x 1 ^ 2) ^ 2 := by
  have hr2 : x 0 ^ 2 + x 1 ^ 2 ≠ 0 := by have := hx.1; have := hx.2; positivity
  rw [coordHessian_coord_div (by norm_num)
    ((isRegularDefiningFunction_helicoidDefiningFun c).contDiffAt hx) hr2 1 1 0 (-c)
    (Filter.eventuallyEq_of_mem (isOpen_helicoidDomain.mem_nhds hx) fun _ hz ↦
      coordPartial_helicoidDefiningFun_one c hz)]
  simp; ring

theorem coordHessian_helicoidDefiningFun_two (c : ℝ) {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ helicoidDomain) (j : Fin 3) :
    coordHessian (helicoidDefiningFun c) 2 j x = 0 := by
  have hev : coordPartial (helicoidDefiningFun c) 2 =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) :=
    Filter.eventuallyEq_of_mem (isOpen_helicoidDomain.mem_nhds hx) fun _ hz ↦
      coordPartial_helicoidDefiningFun_two c hz
  rw [coordHessian_eq_coordPartial_coordPartial
      ((isRegularDefiningFunction_helicoidDefiningFun c).contDiffAt hx) 2 j,
    coordPartial_congr_nhds hev j, coordPartial_const]

/-- Pair coefficients `C_{01}`, `C_{02}`, `C_{12}` of `helicoidDefiningFun c` on
`helicoidDomain`. -/
theorem pairCoeff_helicoidDefiningFun_zero_one (c : ℝ) {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ helicoidDomain) :
    pairCoeff (helicoidDefiningFun c) 0 1 x = 0 := by
  have hr2 : x 0 ^ 2 + x 1 ^ 2 ≠ 0 := by have := hx.1; have := hx.2; positivity
  rw [pairCoeff_def, coordPartial_helicoidDefiningFun_zero c hx,
    coordPartial_helicoidDefiningFun_one c hx, coordHessian_helicoidDefiningFun_zero_zero c hx,
    coordHessian_helicoidDefiningFun_one_one c hx, coordHessian_helicoidDefiningFun_zero_one c hx]
  field_simp [hr2]; ring

theorem pairCoeff_helicoidDefiningFun_zero_two (c : ℝ) {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ helicoidDomain) :
    pairCoeff (helicoidDefiningFun c) 0 2 x =
      -2 * c * x 0 * x 1 / (x 0 ^ 2 + x 1 ^ 2) ^ 2 := by
  have h02 : coordHessian (helicoidDefiningFun c) 0 2 x = 0 := by
    rw [coordHessian_comm ((isRegularDefiningFunction_helicoidDefiningFun c).contDiffAt hx) 0 2,
      coordHessian_helicoidDefiningFun_two c hx 0]
  rw [pairCoeff_def, coordPartial_helicoidDefiningFun_two c hx,
    coordHessian_helicoidDefiningFun_zero_zero c hx, coordHessian_helicoidDefiningFun_two c hx 2,
    h02]
  ring

theorem pairCoeff_helicoidDefiningFun_one_two (c : ℝ) {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ helicoidDomain) :
    pairCoeff (helicoidDefiningFun c) 1 2 x =
      2 * c * x 0 * x 1 / (x 0 ^ 2 + x 1 ^ 2) ^ 2 := by
  have h12 : coordHessian (helicoidDefiningFun c) 1 2 x = 0 := by
    rw [coordHessian_comm ((isRegularDefiningFunction_helicoidDefiningFun c).contDiffAt hx) 1 2,
      coordHessian_helicoidDefiningFun_two c hx 1]
  rw [pairCoeff_def, coordPartial_helicoidDefiningFun_two c hx,
    coordHessian_helicoidDefiningFun_one_one c hx, coordHessian_helicoidDefiningFun_two c hx 2,
    h12]
  ring

theorem pairCoeff_helicoidDefiningFun_zero_two_add_one_two (c : ℝ) {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ helicoidDomain) :
    pairCoeff (helicoidDefiningFun c) 0 2 x + pairCoeff (helicoidDefiningFun c) 1 2 x = 0 := by
  rw [pairCoeff_helicoidDefiningFun_zero_two c hx, pairCoeff_helicoidDefiningFun_one_two c hx]; ring

/-- `helicoidPatch c` is connected in `EuclideanSpace ℝ (Fin 3)`. -/
theorem isConnected_helicoidPatch (c : ℝ) : IsConnected (helicoidPatch c) := by
  let Q : Set (ℝ × ℝ) := Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)
  let φ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) :=
    fun p ↦ WithLp.toLp 2 ![p.1, p.2, c * Real.arctan (p.2 / p.1)]
  have hcont : ContinuousOn φ Q := by
    refine (PiLp.continuous_toLp 2 _).continuousOn.comp (continuousOn_pi.2 fun i ↦ ?_)
      (Set.mapsTo_univ _ _)
    fin_cases i
    · exact continuous_fst.continuousOn
    · exact continuous_snd.continuousOn
    · exact continuousOn_const.mul (Real.continuous_arctan.comp_continuousOn
        (continuous_snd.continuousOn.div continuous_fst.continuousOn fun p hp ↦ hp.1.ne'))
  have himg : φ '' Q = helicoidPatch c := by
    ext x; simp only [mem_image, Q, mem_prod, mem_Ioi, mem_helicoidPatch_iff, φ]
    exact ⟨fun ⟨⟨u, v⟩, ⟨hu, hv⟩, h⟩ ↦ h ▸ ⟨hu, hv, rfl⟩,
      fun ⟨hx0, hx1, hx2⟩ ↦ ⟨(x 0, x 1), ⟨hx0, hx1⟩, by ext i; fin_cases i <;> simp [hx2]⟩⟩
  rw [← himg]; exact (isConnected_Ioi.prod isConnected_Ioi).image φ hcont

/-- `helicoidPatch c` is an embedded real-analytic hypersurface in `ℝ^3`. -/
theorem isEmbeddedAnalyticHypersurface_helicoidPatch (c : ℝ) :
    IsEmbeddedAnalyticHypersurface (helicoidPatch c) :=
  isEmbeddedAnalyticHypersurface_of_global_regularDefiningFunction (by norm_num)
    (helicoidPatch_subset_helicoidDomain c) (isRegularDefiningFunction_helicoidDefiningFun c)
    (contDiffOn_omega_helicoidDefiningFun c)

/-- **Nonuniform three-weight helicoid example**: for `\gamma > 0`, `\gamma \ne 1`, and `c \ne 0`,
`helicoidWeights \gamma = (1, 1, \gamma)` is positive and nonuniform, and `helicoidPatch c` is a
connected, embedded real-analytic, nonflat minimal surface patch whose image under every
`diagDilation (helicoidWeights \gamma) t` (`t > 0`) is Euclidean minimal. -/
theorem prop_resonance_helicoid {γ c : ℝ} (hγ_pos : 0 < γ) (hγ_ne : γ ≠ 1) (hc : c ≠ 0) :
    IsPosWeights (helicoidWeights γ) ∧ IsNonuniformWeights (helicoidWeights γ) ∧
    IsConnected (helicoidPatch c) ∧ IsEmbeddedAnalyticHypersurface (helicoidPatch c) ∧
    IsEuclideanMinimal (helicoidPatch c) ∧
    (∃ x ∈ helicoidPatch c, secondFundamentalFormVec (helicoidPatch c) x ≠ 0) ∧
    ∀ t > 0, IsEuclideanMinimal (diagDilation (helicoidWeights γ) t '' helicoidPatch c) := by
  have hpos : IsPosWeights (helicoidWeights γ) := by
    rw [isPosWeights_iff]; intro i; fin_cases i <;> simp [helicoidWeights, hγ_pos]
  have hnonunif : IsNonuniformWeights (helicoidWeights γ) := by
    rw [isNonuniformWeights_iff_exists_ne]; exact ⟨0, 2, by simp [helicoidWeights, hγ_ne.symm]⟩
  have hF := isRegularDefiningFunction_helicoidDefiningFun c
  have hmin_orb : ∀ t > 0,
      IsEuclideanMinimal (diagDilation (helicoidWeights γ) t '' helicoidPatch c) := by
    intro t ht
    rw [prop_minop (by norm_num : 2 ≤ 3) (Set.image_mono (helicoidPatch_subset_helicoidDomain c))
      (hF.transported (helicoidWeights γ) ht)]
    rintro _ ⟨x, hxS, rfl⟩
    have hxD : x ∈ helicoidDomain := helicoidPatch_subset_helicoidDomain c hxS
    rw [prop_dilationidentity (helicoidWeights γ) ht (hF.contDiffAt hxD)]
    simp only [Fin.sum_univ_three, Fin.isValue]
    have h0 : Finset.Ioi (0 : Fin 3) = {1, 2} := by decide
    have h1 : Finset.Ioi (1 : Fin 3) = {2} := by decide
    have h2 : Finset.Ioi (2 : Fin 3) = ∅ := by decide
    rw [h0, h1, h2, Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2), Finset.sum_singleton,
      Finset.sum_empty, pairCoeff_helicoidDefiningFun_zero_one c hxD, mul_zero, zero_add, add_zero]
    have hw0 : helicoidWeights γ 0 + helicoidWeights γ 2 = 1 + γ := by simp [helicoidWeights]
    have hw1 : helicoidWeights γ 1 + helicoidWeights γ 2 = 1 + γ := by simp [helicoidWeights]
    rw [hw0, hw1, ← mul_add, pairCoeff_helicoidDefiningFun_zero_two_add_one_two c hxD, mul_zero]
  have hnonflat : ∃ x ∈ helicoidPatch c, secondFundamentalFormVec (helicoidPatch c) x ≠ 0 := by
    let x₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 1, c * (Real.pi / 4)]
    have hx₀S : x₀ ∈ helicoidPatch c := by simp [x₀, mem_helicoidPatch_iff, Real.arctan_one]
    have hx₀D : x₀ ∈ helicoidDomain := helicoidPatch_subset_helicoidDomain c hx₀S
    have hC02 : pairCoeff (helicoidDefiningFun c) 0 2 x₀ ≠ 0 := by
      rw [pairCoeff_helicoidDefiningFun_zero_two c hx₀D]
      have hx0 : x₀ 0 = 1 := rfl; have hx1 : x₀ 1 = 1 := rfl
      rw [hx0, hx1, show -2 * c * 1 * 1 / (1 ^ 2 + 1 ^ 2) ^ 2 = -c / 2 by ring]
      exact div_ne_zero (neg_ne_zero.2 hc) (by norm_num)
    exact ⟨x₀, hx₀S, secondFundamentalFormVec_ne_zero_of_pairCoeff_ne_zero hF ⟨hx₀S, hx₀D⟩ hC02⟩
  exact ⟨hpos, hnonunif, isConnected_helicoidPatch c,
    isEmbeddedAnalyticHypersurface_helicoidPatch c,
    by simpa [diagDilation_one] using hmin_orb 1 zero_lt_one, hnonflat, hmin_orb⟩

end HelicoidExample

/-! ### 4. Four-index resonant quadratic cone in `ℝ^4` -/

section QuadraticConeExample

/-- The four-index resonant weight tuple `(1, 2, 3, 4)` (`1 + 4 = 2 + 3`). -/
def coneWeights : Fin 4 → ℝ := ![1, 2, 3, 4]

/-- Quadratic cone defining function `F(x) = x_0 x_3 + x_1 x_2` on `EuclideanSpace ℝ (Fin 4)`. -/
def coneDefiningFun (x : EuclideanSpace ℝ (Fin 4)) : ℝ := x 0 * x 3 + x 1 * x 2

theorem coneDefiningFun_def (x : EuclideanSpace ℝ (Fin 4)) :
    coneDefiningFun x = x 0 * x 3 + x 1 * x 2 := by rfl

/-- Regular part `\Sigma \setminus \{0\} = \{x \in ℝ^4 \setminus \{0\} : x_0 x_3 + x_1 x_2 = 0\}`
of the quadratic cone. -/
def regularQuadraticCone : Set (EuclideanSpace ℝ (Fin 4)) := {x | x ≠ 0 ∧ coneDefiningFun x = 0}

theorem regularQuadraticCone_def :
    regularQuadraticCone = {x | x ≠ 0 ∧ coneDefiningFun x = 0} := by rfl

@[simp, grind =]
theorem mem_regularQuadraticCone_iff {x : EuclideanSpace ℝ (Fin 4)} :
    x ∈ regularQuadraticCone ↔ x ≠ 0 ∧ coneDefiningFun x = 0 := by rfl

/-- Real-analytic (`C^ω`) regularity of `coneDefiningFun` on all of `ℝ^4`. -/
theorem contDiff_omega_coneDefiningFun : ContDiff ℝ ω coneDefiningFun :=
  ((contDiff_coord 0).mul (contDiff_coord 3)).add ((contDiff_coord 1).mul (contDiff_coord 2))

private theorem coordPartial_coneDefiningFun_apply (i : Fin 4) (x : EuclideanSpace ℝ (Fin 4)) :
    coordPartial coneDefiningFun i x =
      (if i = 0 then x 3 else 0) + (if i = 3 then x 0 else 0) +
        ((if i = 1 then x 2 else 0) + (if i = 2 then x 1 else 0)) := by
  have hdef : coneDefiningFun = fun z : EuclideanSpace ℝ (Fin 4) ↦ z 0 * z 3 + z 1 * z 2 := rfl
  rw [hdef,
    @coordPartial_add 4 (fun z ↦ z 0 * z 3) (fun z ↦ z 1 * z 2) x
      ((differentiableAt_coord 0 x).fun_mul (differentiableAt_coord 3 x))
      ((differentiableAt_coord 1 x).fun_mul (differentiableAt_coord 2 x)) i,
    coordPartial_mul (differentiableAt_coord 0 x) (differentiableAt_coord 3 x) i,
    coordPartial_mul (differentiableAt_coord 1 x) (differentiableAt_coord 2 x) i,
    coordPartial_coord, coordPartial_coord, coordPartial_coord, coordPartial_coord]
  split_ifs <;> ring

/-- First coordinate partial derivatives of `coneDefiningFun`. -/
theorem coordPartial_coneDefiningFun_zero (x : EuclideanSpace ℝ (Fin 4)) :
    coordPartial coneDefiningFun 0 x = x 3 := by simp [coordPartial_coneDefiningFun_apply]

theorem coordPartial_coneDefiningFun_one (x : EuclideanSpace ℝ (Fin 4)) :
    coordPartial coneDefiningFun 1 x = x 2 := by simp [coordPartial_coneDefiningFun_apply]

theorem coordPartial_coneDefiningFun_two (x : EuclideanSpace ℝ (Fin 4)) :
    coordPartial coneDefiningFun 2 x = x 1 := by simp [coordPartial_coneDefiningFun_apply]

theorem coordPartial_coneDefiningFun_three (x : EuclideanSpace ℝ (Fin 4)) :
    coordPartial coneDefiningFun 3 x = x 0 := by simp [coordPartial_coneDefiningFun_apply]

/-- `coneDefiningFun` is a global regular defining function for `regularQuadraticCone` on
`ℝ^4 \setminus \{0\}`. -/
theorem isRegularDefiningFunction_coneDefiningFun :
    IsRegularDefiningFunction regularQuadraticCone ({0}ᶜ) coneDefiningFun := by
  rw [isRegularDefiningFunction_iff]
  refine ⟨isOpen_compl_singleton, contDiff_omega_coneDefiningFun.contDiffOn.of_le (by simp), ?_, ?_⟩
  · ext x; simp only [mem_inter_iff, mem_regularQuadraticCone_iff, mem_compl_iff,
      mem_singleton_iff, mem_ofPred_eq]; tauto
  · intro x hx hgrad0
    have h0 := coordPartial_coneDefiningFun_zero x; have h1 := coordPartial_coneDefiningFun_one x
    have h2 := coordPartial_coneDefiningFun_two x; have h3 := coordPartial_coneDefiningFun_three x
    rw [coordPartial_eq_gradient_apply, hgrad0] at h0 h1 h2 h3
    simp only [PiLp.zero_apply] at h0 h1 h2 h3
    apply hx.1.1; ext i; fin_cases i <;> simp [h0.symm, h1.symm, h2.symm, h3.symm]

/-- Second coordinate partial derivatives of `coneDefiningFun`. -/
theorem coordHessian_coneDefiningFun (i j : Fin 4) (x : EuclideanSpace ℝ (Fin 4)) :
    coordHessian coneDefiningFun i j x =
      if (i = 0 ∧ j = 3) ∨ (i = 3 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1)
      then 1 else 0 := by
  rw [coordHessian_eq_coordPartial_coordPartial
    (contDiff_omega_coneDefiningFun.of_le (by simp)).contDiffAt i j]
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  · rw [funext coordPartial_coneDefiningFun_zero, coordPartial_coord]; simp
  · rw [funext coordPartial_coneDefiningFun_one, coordPartial_coord]; simp
  · rw [funext coordPartial_coneDefiningFun_two, coordPartial_coord]; simp
  · rw [funext coordPartial_coneDefiningFun_three, coordPartial_coord]; simp

/-- `coneDefiningFun` is harmonic: `\Delta F(x) = 0`. -/
theorem laplacian_coneDefiningFun (x : EuclideanSpace ℝ (Fin 4)) :
    laplacian coneDefiningFun x = 0 := by
  rw [laplacian_def, Fin.sum_univ_four]; simp [coordHessian_coneDefiningFun]

/-- Hessian identity `\mathrm{Hess}\,F(x)(\nabla F(x), \nabla F(x)) = 2 F(x)` for the quadratic
cone. -/
theorem hessianBilin_coneDefiningFun_gradient (x : EuclideanSpace ℝ (Fin 4)) :
    hessianBilin coneDefiningFun x (gradient coneDefiningFun x) (gradient coneDefiningFun x) =
      2 * coneDefiningFun x := by
  rw [hessianBilin_apply_eq_sum_coordHessian]
  simp only [← coordPartial_eq_gradient_apply, Fin.sum_univ_four, Fin.isValue,
    coordPartial_coneDefiningFun_zero, coordPartial_coneDefiningFun_one,
    coordPartial_coneDefiningFun_two, coordPartial_coneDefiningFun_three,
    coordHessian_coneDefiningFun, Fin.reduceEq, and_self, and_false, false_and, or_self, or_true,
    or_false, ↓reduceIte, coneDefiningFun_def]; ring

/-- Level-set minimality operator `\mathcal{M}[F](x) = -2 F(x)` on `ℝ^4`. -/
theorem levelSetMinOp_coneDefiningFun (x : EuclideanSpace ℝ (Fin 4)) :
    levelSetMinOp coneDefiningFun x = -2 * coneDefiningFun x := by
  rw [levelSetMinOp_def, laplacian_coneDefiningFun, hessianBilin_coneDefiningFun_gradient]; ring

/-- Pair coefficients of `coneDefiningFun`: `C_{03} = -2 x_0 x_3`, `C_{12} = -2 x_1 x_2`, and all
other pair coefficients vanish identically. -/
theorem pairCoeff_coneDefiningFun_zero_three (x : EuclideanSpace ℝ (Fin 4)) :
    pairCoeff coneDefiningFun 0 3 x = -2 * x 0 * x 3 := by
  rw [pairCoeff_def, coordPartial_coneDefiningFun_zero, coordPartial_coneDefiningFun_three,
    coordHessian_coneDefiningFun, coordHessian_coneDefiningFun, coordHessian_coneDefiningFun]
  simp; ring

theorem pairCoeff_coneDefiningFun_one_two (x : EuclideanSpace ℝ (Fin 4)) :
    pairCoeff coneDefiningFun 1 2 x = -2 * x 1 * x 2 := by
  rw [pairCoeff_def, coordPartial_coneDefiningFun_one, coordPartial_coneDefiningFun_two,
    coordHessian_coneDefiningFun, coordHessian_coneDefiningFun, coordHessian_coneDefiningFun]
  simp; ring

theorem pairCoeff_coneDefiningFun_eq_zero_of_ne {i j : Fin 4} (hij : i < j)
    (h03 : ¬ (i = 0 ∧ j = 3)) (h12 : ¬ (i = 1 ∧ j = 2)) (x : EuclideanSpace ℝ (Fin 4)) :
    pairCoeff coneDefiningFun i j x = 0 := by
  rw [pairCoeff_def, coordHessian_coneDefiningFun, coordHessian_coneDefiningFun,
    coordHessian_coneDefiningFun]
  fin_cases i <;> fin_cases j <;> simp at hij h03 h12 ⊢

/-- Weighted homogeneity `F(D_t x) = t^5 F(x)` of `coneDefiningFun` under `coneWeights`. -/
theorem coneDefiningFun_diagDilation {t : ℝ} (ht : 0 < t) (x : EuclideanSpace ℝ (Fin 4)) :
    coneDefiningFun (diagDilation coneWeights t x) = t ^ (5 : ℝ) * coneDefiningFun x := by
  simp only [coneDefiningFun_def, diagDilation_apply, coneWeights, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three]
  have hp1 : t ^ (1 : ℝ) * t ^ (4 : ℝ) = t ^ (5 : ℝ) := by rw [← Real.rpow_add ht]; norm_num
  have hp2 : t ^ (2 : ℝ) * t ^ (3 : ℝ) = t ^ (5 : ℝ) := by rw [← Real.rpow_add ht]; norm_num
  calc t ^ (1 : ℝ) * x 0 * (t ^ (4 : ℝ) * x 3) + t ^ (2 : ℝ) * x 1 * (t ^ (3 : ℝ) * x 2)
      = (t ^ (1 : ℝ) * t ^ (4 : ℝ)) * (x 0 * x 3) +
          (t ^ (2 : ℝ) * t ^ (3 : ℝ)) * (x 1 * x 2) := by ring
    _ = t ^ (5 : ℝ) * (x 0 * x 3 + x 1 * x 2) := by rw [hp1, hp2]; ring

/-- Invariance `D_t(\Sigma \setminus \{0\}) = \Sigma \setminus \{0\}` for every `t > 0`. -/
theorem image_diagDilation_regularQuadraticCone {t : ℝ} (ht : 0 < t) :
    diagDilation coneWeights t '' regularQuadraticCone = regularQuadraticCone := by
  let L := diagDilationEquiv coneWeights ht
  have hmem : ∀ x, diagDilation coneWeights t x ∈ regularQuadraticCone ↔
      x ∈ regularQuadraticCone := by
    intro x
    simp only [mem_regularQuadraticCone_iff, coneDefiningFun_diagDilation ht]
    have ht5 : t ^ (5 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos ht 5).ne'
    have hL0 : diagDilation coneWeights t x = 0 ↔ x = 0 := by
      rw [← diagDilationEquiv_apply coneWeights ht, map_eq_zero_iff L L.injective]
    rw [ne_eq, ne_eq, hL0, mul_eq_zero, or_iff_right ht5]
  ext y
  constructor
  · rintro ⟨x, hx, h⟩; rw [← h]; exact (hmem x).2 hx
  · intro hy
    refine ⟨diagDilation coneWeights t⁻¹ y, (hmem _).1 ?_, diagDilation_apply_inv coneWeights ht y⟩
    rw [diagDilation_apply_inv coneWeights ht y]; exact hy

/-- `regularQuadraticCone` is connected in `EuclideanSpace ℝ (Fin 4)` (homeomorphic to
`(S^1 × S^1) × (0, ∞)`). -/
theorem isConnected_regularQuadraticCone : IsConnected regularQuadraticCone := by
  let P : Set (ℝ × ℝ × ℝ) := Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set ℝ) ×ˢ (Set.univ : Set ℝ)
  let ψ : ℝ × ℝ × ℝ → EuclideanSpace ℝ (Fin 4) := fun p ↦
    WithLp.toLp 2 fun i : Fin 4 ↦
      if i = 0 then p.1 * (Real.cos p.2.1 + Real.cos p.2.2)
      else if i = 1 then p.1 * (Real.sin p.2.1 + Real.sin p.2.2)
      else if i = 2 then p.1 * (Real.sin p.2.1 - Real.sin p.2.2)
      else p.1 * (Real.cos p.2.1 - Real.cos p.2.2)
  have hcont : Continuous ψ := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
    fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq,
        one_ne_zero, ↓reduceIte] <;>
      fun_prop
  have himg : ψ '' P = regularQuadraticCone := by
    ext x
    simp only [mem_image, P, mem_prod, mem_Ioi, mem_univ, and_true, mem_regularQuadraticCone_iff]
    constructor
    · rintro ⟨⟨r, θ, φ⟩, hr, rfl⟩
      refine ⟨?_, ?_⟩
      · intro h0
        have hc0 : (ψ (r, θ, φ)) 0 = 0 := by rw [h0]; rfl
        have hc1 : (ψ (r, θ, φ)) 1 = 0 := by rw [h0]; rfl
        have hc2 : (ψ (r, θ, φ)) 2 = 0 := by rw [h0]; rfl
        have hc3 : (ψ (r, θ, φ)) 3 = 0 := by rw [h0]; rfl
        simp [ψ] at hc0 hc1 hc2 hc3
        have hc0' := hc0.resolve_left hr.ne'
        have hc1' := hc1.resolve_left hr.ne'
        have hc2' := hc2.resolve_left hr.ne'
        have hc3' := hc3.resolve_left hr.ne'
        have hcos : Real.cos θ = 0 := by linarith
        have hsin : Real.sin θ = 0 := by linarith
        have h1 := Real.cos_sq_add_sin_sq θ
        rw [hcos, hsin] at h1; norm_num at h1
      · simp only [coneDefiningFun_def, ψ, ↓reduceIte, one_ne_zero]
        have h1 := Real.cos_sq_add_sin_sq θ
        have h2 := Real.cos_sq_add_sin_sq φ
        calc
          r * (Real.cos θ + Real.cos φ) * (r * (Real.cos θ - Real.cos φ)) +
              r * (Real.sin θ + Real.sin φ) * (r * (Real.sin θ - Real.sin φ))
            = r ^ 2 * ((Real.cos θ ^ 2 + Real.sin θ ^ 2) -
                (Real.cos φ ^ 2 + Real.sin φ ^ 2)) := by ring
          _ = 0 := by rw [h1, h2]; ring
    · rintro ⟨hx0, hxcone⟩
      rw [coneDefiningFun_def] at hxcone
      let S2 : ℝ := x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2
      have hS2_pos : 0 < S2 := by
        by_contra hle; push Not at hle
        have hsq := sq_nonneg (x 0)
        have h0 : x 0 = 0 := by nlinarith [sq_nonneg (x 1), sq_nonneg (x 2), sq_nonneg (x 3)]
        have h1 : x 1 = 0 := by nlinarith [sq_nonneg (x 1), sq_nonneg (x 2), sq_nonneg (x 3)]
        have h2 : x 2 = 0 := by nlinarith [sq_nonneg (x 1), sq_nonneg (x 2), sq_nonneg (x 3)]
        have h3 : x 3 = 0 := by nlinarith [sq_nonneg (x 1), sq_nonneg (x 2), sq_nonneg (x 3)]
        apply hx0; ext i; fin_cases i <;> simp [h0, h1, h2, h3]
      let R : ℝ := Real.sqrt S2
      have hR_pos : 0 < R := Real.sqrt_pos.2 hS2_pos
      have hR_sq : R ^ 2 = S2 := Real.sq_sqrt hS2_pos.le
      let z₁ : ℂ := ⟨x 0 + x 3, x 1 + x 2⟩
      let z₂ : ℂ := ⟨x 0 - x 3, x 1 - x 2⟩
      have hz₁_norm : ‖z₁‖ = R := by
        rw [Complex.norm_def, Complex.normSq_apply, show z₁.re * z₁.re + z₁.im * z₁.im = R ^ 2 by
          rw [hR_sq]; dsimp [z₁, S2]; linarith, Real.sqrt_sq hR_pos.le]
      have hz₂_norm : ‖z₂‖ = R := by
        rw [Complex.norm_def, Complex.normSq_apply, show z₂.re * z₂.re + z₂.im * z₂.im = R ^ 2 by
          rw [hR_sq]; dsimp [z₂, S2]; linarith, Real.sqrt_sq hR_pos.le]
      refine ⟨(R / 2, Complex.arg z₁, Complex.arg z₂), half_pos hR_pos, ?_⟩
      have hc1 : R * Real.cos (Complex.arg z₁) = x 0 + x 3 := by
        rw [← hz₁_norm, Complex.norm_mul_cos_arg]
      have hs1 : R * Real.sin (Complex.arg z₁) = x 1 + x 2 := by
        rw [← hz₁_norm, Complex.norm_mul_sin_arg]
      have hc2 : R * Real.cos (Complex.arg z₂) = x 0 - x 3 := by
        rw [← hz₂_norm, Complex.norm_mul_cos_arg]
      have hs2 : R * Real.sin (Complex.arg z₂) = x 1 - x 2 := by
        rw [← hz₂_norm, Complex.norm_mul_sin_arg]
      ext i; fin_cases i <;> simp [ψ] <;> linarith
  rw [← himg]
  exact (isConnected_Ioi.prod (isConnected_univ.prod isConnected_univ)).image ψ hcont.continuousOn

/-- `regularQuadraticCone` is an embedded real-analytic hypersurface in `ℝ^4`. -/
theorem isEmbeddedAnalyticHypersurface_regularQuadraticCone :
    IsEmbeddedAnalyticHypersurface regularQuadraticCone :=
  isEmbeddedAnalyticHypersurface_of_global_regularDefiningFunction (by norm_num)
    (fun _ hx ↦ hx.1) isRegularDefiningFunction_coneDefiningFun
    contDiff_omega_coneDefiningFun.contDiffOn

/-- **Four-index resonant quadratic cone example**: `coneWeights = (1, 2, 3, 4)` has positive,
pairwise distinct weights that fail pair-sum nonresonance, and `regularQuadraticCone` is a
connected, embedded real-analytic, nonflat minimal hypersurface invariant under every
`diagDilation coneWeights t` (`t > 0`). -/
theorem prop_resonance_cone :
    IsPosWeights coneWeights ∧
    Function.Injective coneWeights ∧
    ¬ IsPairSumNonresonant coneWeights ∧
    IsConnected regularQuadraticCone ∧
    IsEmbeddedAnalyticHypersurface regularQuadraticCone ∧
    IsEuclideanMinimal regularQuadraticCone ∧
    (∃ x ∈ regularQuadraticCone, secondFundamentalFormVec regularQuadraticCone x ≠ 0) ∧
    (∀ t > 0, diagDilation coneWeights t '' regularQuadraticCone = regularQuadraticCone) ∧
    (∀ t > 0, IsEuclideanMinimal (diagDilation coneWeights t '' regularQuadraticCone)) := by
  have hpos : IsPosWeights coneWeights := by
    rw [isPosWeights_iff]; intro i; fin_cases i <;> simp [coneWeights]
  have hinj : Function.Injective coneWeights := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp [coneWeights] at hij ⊢
  have hnotnr : ¬ IsPairSumNonresonant coneWeights := by
    rw [isPairSumNonresonant_iff]; intro hnr
    have h := hnr (by decide : (0 : Fin 4) < 3) (by decide : (1 : Fin 4) < 2)
      (by simp [coneWeights]; norm_num)
    exact absurd h.1 (by decide)
  have hF := isRegularDefiningFunction_coneDefiningFun
  have hmin : IsEuclideanMinimal regularQuadraticCone := by
    rw [prop_minop (by norm_num : 2 ≤ 4)
      (fun (_ : EuclideanSpace ℝ (Fin 4)) (hx : _ ∈ regularQuadraticCone) ↦ hx.1) hF]
    intro x hx; rw [levelSetMinOp_coneDefiningFun, (mem_regularQuadraticCone_iff.1 hx).2, mul_zero]
  have hnonflat : ∃ x ∈ regularQuadraticCone,
      secondFundamentalFormVec regularQuadraticCone x ≠ 0 := by
    let x₀ : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![1, 1, -1, 1]
    have hx₀S : x₀ ∈ regularQuadraticCone := by
      refine ⟨fun h0 ↦ ?_, by simp [x₀, coneDefiningFun_def]⟩
      have hc : x₀ 0 = 0 := by rw [h0]; rfl
      simp [x₀] at hc
    have hC03 : pairCoeff coneDefiningFun 0 3 x₀ ≠ 0 := by
      rw [pairCoeff_coneDefiningFun_zero_three]; simp [x₀]
    exact ⟨x₀, hx₀S, secondFundamentalFormVec_ne_zero_of_pairCoeff_ne_zero hF ⟨hx₀S, hx₀S.1⟩ hC03⟩
  have hinv : ∀ t > 0, diagDilation coneWeights t '' regularQuadraticCone = regularQuadraticCone :=
    fun _ ht ↦ image_diagDilation_regularQuadraticCone ht
  exact ⟨hpos, hinj, hnotnr, isConnected_regularQuadraticCone,
    isEmbeddedAnalyticHypersurface_regularQuadraticCone, hmin, hnonflat, hinv,
    fun t ht ↦ by rw [hinv t ht]; exact hmin⟩

end QuadraticConeExample

end Papers.arxiv_2609_00668
end
