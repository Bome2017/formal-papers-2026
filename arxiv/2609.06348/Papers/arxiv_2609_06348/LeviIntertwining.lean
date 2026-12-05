module

public import PaperLib.Geometry.BoundedSymmetricDomain.ShilovBoundary
public import Papers.arxiv_2609_06348.ShilovLevi

import Mathlib.Analysis.Complex.CauchyIntegral
import Papers.arxiv_2609_06348.BoundaryCalculus

/-!
# Complex Tangent Differential and Levi Form Intertwining

First-derivative Levi form intertwining at normalized Shilov basepoints underlying Section 2 of
Yun Gao, *A High-Rank Gap Theorem for Type-I Bounded Symmetric Domains* (`arXiv:2609.06348`):

Under the unitary normalizations `Z₀ = (I_r, 0)` and `F(Z₀) = (I_{r'}, 0)`, the differential of a
holomorphic boundary-preserving map `F` maps the complex tangent space
`T_{Z₀}^{1,0} S_{r, s} ≃ Matrix (Fin r) (Fin (s - r)) ℂ` into
`T_{F(Z₀)}^{1,0} S_{r', s'} ≃ Matrix (Fin r') (Fin (s' - r')) ℂ` via a `ℂ`-linear map
`L_{Z₀}`, and intertwines the source and target matrix-valued Levi forms with the boundary
multiplier `ℳ_{Z₀}`:
`L_{Z₀}(X) * (L_{Z₀}(Y))ᴴ = ℳ_{Z₀}(X * Yᴴ)`.

## Main declarations

* `Papers.arxiv_2609_06348.exists_complexTangentDiff`: existence of the `ℂ`-linear complex
  tangent differential `L_{Z₀}` at normalized basepoints `Z₀ = (I_r, 0)` and `F(Z₀) = (I_{r'}, 0)`.
* `Papers.arxiv_2609_06348.levi_intertwining`: Levi form intertwining identity
  `L_{Z₀}(X) * (L_{Z₀}(Y))ᴴ = ℳ_{Z₀}(X * Yᴴ)`.

## Source correspondence

* Section 2, complex tangent differential `L_{Z₀}` and Lemma (`\label{lem:Levi}`,
  `\eqref{eq:Levi-natural}`): `exists_complexTangentDiff`, `levi_intertwining`.

## Formalization Notes

None.
-/

public section

open Filter Function Metric Set Matrix
open scoped ComplexConjugate ComplexOrder ContDiff Matrix Matrix.Norms.Frobenius Topology

namespace Papers.arxiv_2609_06348

section LeviIntertwining

private noncomputable def evalEntryCLM (m n : ℕ) (i : Fin m) (j : Fin n) :
    Matrix (Fin m) (Fin n) ℂ →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun M ↦ M i j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1 (fun M ↦ by
      change ‖M i j‖ ≤ 1 * ‖M‖
      rw [one_mul]
      exact Matrix.norm_apply_le_frobenius_norm M i j)

private lemma fderiv_comp_shilovBoundary_curve_eq_zero {r s r' s' : ℕ}
    {U : Set (Matrix (Fin r) (Fin s) ℂ)} (hU_open : IsOpen U)
    {F : Matrix (Fin r) (Fin s) ℂ → Matrix (Fin r') (Fin s') ℂ}
    (hF : DifferentiableOn ℂ F U)
    (hS : ∀ Z ∈ shilovBoundary r s, Z ∈ U → F Z ∈ shilovBoundary r' s')
    {Z₀ V : Matrix (Fin r) (Fin s) ℂ} (hZ₀ : Z₀ ∈ shilovBoundary r s) (hZ₀U : Z₀ ∈ U)
    (hV : fderiv ℝ (shilovDefiningHermitian r s) Z₀ V = 0) :
    fderiv ℝ (shilovDefiningHermitian r' s') (F Z₀) (fderiv ℝ F Z₀ V) = 0 := by
  have hV_ker : V ∈ LinearMap.ker
      (fderiv ℝ (shilovDefiningHermitian r s) Z₀ :
        Matrix (Fin r) (Fin s) ℂ →ₗ[ℝ] hermitianSubmodule r) :=
    LinearMap.mem_ker.mpr hV
  obtain ⟨γ, hγ_cd, hγ0, hγ_shilov, hγ_deriv⟩ :=
    (mem_ker_fderiv_shilovDefiningHermitian_iff_exists_curve hZ₀).mp hV_ker
  have hγ_diff : HasDerivAt γ V 0 :=
    hγ_deriv ▸ (hγ_cd.differentiableAt (by simp : (⊤ : WithTop ℕ∞) ≠ 0)).hasDerivAt
  have hF_diff : HasFDerivAt F (fderiv ℝ F Z₀) (γ 0) := by
    rw [hγ0]
    exact ((hF.differentiableAt (hU_open.mem_nhds hZ₀U)).restrictScalars ℝ).hasFDerivAt
  have hρ_diff : HasFDerivAt (shilovDefiningHermitian r' s')
      (fderiv ℝ (shilovDefiningHermitian r' s') (F Z₀)) (F (γ 0)) := by
    rw [hγ0]
    exact ((contDiff_shilovDefiningHermitian r' s').differentiable
      (by simp : (⊤ : WithTop ℕ∞) ≠ 0) (F Z₀)).hasFDerivAt
  have hcomp : HasDerivAt (shilovDefiningHermitian r' s' ∘ F ∘ γ)
      (fderiv ℝ (shilovDefiningHermitian r' s') (F Z₀) (fderiv ℝ F Z₀ V)) 0 :=
    hρ_diff.comp_hasDerivAt 0 (hF_diff.comp_hasDerivAt 0 hγ_diff)
  have hγ_U : ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ U := by
    have h0 : γ 0 ∈ U := by rwa [hγ0]
    exact hγ_diff.continuousAt.preimage_mem_nhds (hU_open.mem_nhds h0)
  have hev_zero : (shilovDefiningHermitian r' s' ∘ F ∘ γ) =ᶠ[𝓝 (0 : ℝ)] 0 := by
    filter_upwards [hγ_shilov, hγ_U] with t htS htU
    exact shilovDefiningHermitian_eq_zero_iff.mpr (hS (γ t) htS htU)
  exact hcomp.unique
    ((hasDerivAt_const 0 (0 : hermitianSubmodule r')).congr_of_eventuallyEq hev_zero)

/-- **Complex tangent differential `L_{Z₀}` at normalized Shilov basepoints.** Under the unitary
normalizations `Z₀ = shilovBasepoint r s hrs` (`(I_r, 0)`) and
`F Z₀ = shilovBasepoint r' s' hr's'` (`(I_{r'}, 0)`), the differential of `F` at `Z₀` maps
complex tangent vectors `(0, X)` (`X : Matrix (Fin r) (Fin (s - r)) ℂ`) to `(0, L_{Z₀} X)` for a
unique `ℂ`-linear map
`L_{Z₀} : Matrix (Fin r) (Fin (s - r)) ℂ →ₗ[ℂ] Matrix (Fin r') (Fin (s' - r')) ℂ`. -/
theorem exists_complexTangentDiff {r s r' s' : ℕ} (hrs : r ≤ s) (hr's' : r' ≤ s')
    {U : Set (Matrix (Fin r) (Fin s) ℂ)} (hU_open : IsOpen U)
    (hZ₀U : shilovBasepoint r s hrs ∈ U)
    {F : Matrix (Fin r) (Fin s) ℂ → Matrix (Fin r') (Fin s') ℂ}
    (hF : DifferentiableOn ℂ F U)
    (hFZ₀ : F (shilovBasepoint r s hrs) = shilovBasepoint r' s' hr's')
    (hS : ∀ Z ∈ shilovBoundary r s, Z ∈ U → F Z ∈ shilovBoundary r' s') :
    ∃ L : Matrix (Fin r) (Fin (s - r)) ℂ →ₗ[ℂ] Matrix (Fin r') (Fin (s' - r')) ℂ,
      ∀ X : Matrix (Fin r) (Fin (s - r)) ℂ,
        fderiv ℝ F (shilovBasepoint r s hrs) ((splitColsEquiv hrs).symm (0, X)) =
          (splitColsEquiv hr's').symm (0, L X) := by
  let Z₀ := shilovBasepoint r s hrs
  have hZ₀_mem : Z₀ ∈ shilovBoundary r s := shilovBasepoint_mem_shilovBoundary hrs
  have hF_diffC : DifferentiableAt ℂ F Z₀ := hF.differentiableAt (hU_open.mem_nhds hZ₀U)
  let L : Matrix (Fin r) (Fin (s - r)) ℂ →ₗ[ℂ] Matrix (Fin r') (Fin (s' - r')) ℂ :=
    { toFun := fun X ↦ (splitColsEquiv hr's' (fderiv ℂ F Z₀ ((splitColsEquiv hrs).symm (0, X)))).2
      map_add' := fun X₁ X₂ ↦ by
        have hpair : ((0 : Matrix (Fin r) (Fin r) ℂ), X₁ + X₂) =
            ((0 : Matrix (Fin r) (Fin r) ℂ), X₁) + ((0 : Matrix (Fin r) (Fin r) ℂ), X₂) := by
          ext <;> simp
        change (splitColsEquiv hr's' (fderiv ℂ F Z₀ ((splitColsEquiv hrs).symm (0, X₁ + X₂)))).2 =
          (splitColsEquiv hr's' (fderiv ℂ F Z₀ ((splitColsEquiv hrs).symm (0, X₁)))).2 +
          (splitColsEquiv hr's' (fderiv ℂ F Z₀ ((splitColsEquiv hrs).symm (0, X₂)))).2
        rw [hpair, map_add, map_add, map_add, Prod.snd_add]
      map_smul' := fun c X ↦ by
        have hpair : ((0 : Matrix (Fin r) (Fin r) ℂ), c • X) =
            c • ((0 : Matrix (Fin r) (Fin r) ℂ), X) := by
          ext <;> simp
        change (splitColsEquiv hr's' (fderiv ℂ F Z₀ ((splitColsEquiv hrs).symm (0, c • X)))).2 =
          c • (splitColsEquiv hr's' (fderiv ℂ F Z₀ ((splitColsEquiv hrs).symm (0, X)))).2
        rw [hpair, map_smul, map_smul, map_smul]
        rfl }
  refine ⟨L, fun X ↦ ?_⟩
  let V := (splitColsEquiv hrs).symm (0, X)
  have hV_tan_fn : fderiv ℝ (shilovDefiningFn r s) Z₀ V = 0 ∧
      fderiv ℝ (shilovDefiningFn r s) Z₀ (Complex.I • V) = 0 :=
    (mem_complexTangent_shilovBasepoint_iff hrs 0 X).mpr rfl
  have hV_tan : fderiv ℝ (shilovDefiningHermitian r s) Z₀ V = 0 ∧
      fderiv ℝ (shilovDefiningHermitian r s) Z₀ (Complex.I • V) = 0 := by
    rw [fderiv_shilovDefiningHermitian_eq_zero_iff, fderiv_shilovDefiningHermitian_eq_zero_iff]
    have h1 : -(V * Z₀ᴴ + Z₀ * Vᴴ) = 0 := by
      rw [← fderiv_shilovDefiningFn_apply]; exact hV_tan_fn.1
    have h2 : -((Complex.I • V) * Z₀ᴴ + Z₀ * (Complex.I • V)ᴴ) = 0 := by
      rw [← fderiv_shilovDefiningFn_apply]; exact hV_tan_fn.2
    exact ⟨neg_eq_zero.mp h1, neg_eq_zero.mp h2⟩
  have hFV_real : fderiv ℝ (shilovDefiningHermitian r' s') (F Z₀) (fderiv ℝ F Z₀ V) = 0 :=
    fderiv_comp_shilovBoundary_curve_eq_zero hU_open hF hS hZ₀_mem hZ₀U hV_tan.1
  have hFIV_real :
      fderiv ℝ (shilovDefiningHermitian r' s') (F Z₀) (fderiv ℝ F Z₀ (Complex.I • V)) = 0 :=
    fderiv_comp_shilovBoundary_curve_eq_zero hU_open hF hS hZ₀_mem hZ₀U hV_tan.2
  have hF_lin : ∀ U_vec : Matrix (Fin r) (Fin s) ℂ,
      fderiv ℝ F Z₀ U_vec = fderiv ℂ F Z₀ U_vec := fun U_vec ↦
    DFunLike.congr_fun ((hF_diffC.hasFDerivAt.restrictScalars ℝ).fderiv) U_vec
  have hFIV_eq : fderiv ℝ F Z₀ (Complex.I • V) = Complex.I • fderiv ℝ F Z₀ V := by
    rw [hF_lin, hF_lin, map_smul]
  have hsplit_eq : (splitColsEquiv hr's').symm (splitColsEquiv hr's' (fderiv ℝ F Z₀ V)) =
      fderiv ℝ F Z₀ V :=
    (splitColsEquiv hr's').symm_apply_apply _
  have hP0 : (splitColsEquiv hr's' (fderiv ℝ F Z₀ V)).1 = 0 := by
    refine (mem_complexTangent_shilovBasepoint_iff hr's'
      (splitColsEquiv hr's' (fderiv ℝ F Z₀ V)).1
      (splitColsEquiv hr's' (fderiv ℝ F Z₀ V)).2).mp ⟨?_, ?_⟩
    · rw [hsplit_eq, fderiv_shilovDefiningFn_apply, neg_eq_zero,
        ← fderiv_shilovDefiningHermitian_eq_zero_iff, ← hFZ₀]
      exact hFV_real
    · rw [hsplit_eq, ← hFIV_eq, fderiv_shilovDefiningFn_apply, neg_eq_zero,
        ← fderiv_shilovDefiningHermitian_eq_zero_iff, ← hFZ₀]
      exact hFIV_real
  have hL_eq : L X = (splitColsEquiv hr's' (fderiv ℝ F Z₀ V)).2 := by
    change (splitColsEquiv hr's' (fderiv ℂ F Z₀ V)).2 = _
    rw [← hF_lin]
  rw [hL_eq, ← hP0, Prod.mk.eta, hsplit_eq]

private lemma norm_mul_conjTranspose_error_le {r' s' : ℕ}
    {P R : Matrix (Fin r') (Fin s') ℂ} {MP CR t : ℝ}
    (hP : ‖P‖ ≤ MP) (hMP : 0 ≤ MP) (hR : ‖R‖ ≤ CR * |t| ^ 3) (hCR : 0 ≤ CR)
    (ht : |t| ≤ 1) :
    ‖P * Rᴴ + R * Pᴴ + R * Rᴴ‖ ≤ (2 * MP * CR + CR ^ 2) * |t| ^ 3 := by
  have h_mul1 : ‖P * Rᴴ‖ ≤ MP * (CR * |t| ^ 3) := by
    calc ‖P * Rᴴ‖ ≤ ‖P‖ * ‖Rᴴ‖ := frobenius_norm_mul P Rᴴ
      _ = ‖P‖ * ‖R‖ := by rw [frobenius_norm_conjTranspose]
      _ ≤ MP * (CR * |t| ^ 3) := mul_le_mul hP hR (norm_nonneg _) hMP
  have h_mul2 : ‖R * Pᴴ‖ ≤ (CR * |t| ^ 3) * MP := by
    calc ‖R * Pᴴ‖ ≤ ‖R‖ * ‖Pᴴ‖ := frobenius_norm_mul R Pᴴ
      _ = ‖R‖ * ‖P‖ := by rw [frobenius_norm_conjTranspose]
      _ ≤ (CR * |t| ^ 3) * MP := mul_le_mul hR hP (norm_nonneg _) (by positivity)
  have h_mul3 : ‖R * Rᴴ‖ ≤ CR ^ 2 * |t| ^ 3 := by
    have ht6 : |t| ^ 6 ≤ |t| ^ 3 := by
      rw [show |t| ^ 6 = |t| ^ 3 * |t| ^ 3 by ring]
      exact mul_le_of_le_one_right (pow_nonneg (abs_nonneg t) 3) (pow_le_one₀ (abs_nonneg t) ht)
    calc ‖R * Rᴴ‖ ≤ ‖R‖ * ‖Rᴴ‖ := frobenius_norm_mul R Rᴴ
      _ = ‖R‖ * ‖R‖ := by rw [frobenius_norm_conjTranspose]
      _ ≤ (CR * |t| ^ 3) * (CR * |t| ^ 3) :=
          mul_le_mul hR hR (norm_nonneg _) (by positivity)
      _ = CR ^ 2 * |t| ^ 6 := by ring
      _ ≤ CR ^ 2 * |t| ^ 3 := mul_le_mul_of_nonneg_left ht6 (sq_nonneg _)
  linarith [norm_add_le (P * Rᴴ + R * Pᴴ) (R * Rᴴ), norm_add_le (P * Rᴴ) (R * Pᴴ)]

private lemma levi_intertwining_self {r s r' s' : ℕ} (hrs : r ≤ s) (hr's' : r' ≤ s')
    {U U₀ : Set (Matrix (Fin r) (Fin s) ℂ)} (hU_open : IsOpen U) (hU₀_open : IsOpen U₀)
    (hZ₀U₀ : shilovBasepoint r s hrs ∈ U₀) (hU₀U : U₀ ⊆ U)
    {F : Matrix (Fin r) (Fin s) ℂ → Matrix (Fin r') (Fin s') ℂ}
    (hF : DifferentiableOn ℂ F U)
    (hFZ₀ : F (shilovBasepoint r s hrs) = shilovBasepoint r' s' hr's')
    {ℳ_diag : Matrix (Fin r) (Fin s) ℂ →
      (Matrix (Fin r) (Fin r) ℂ →ₗ[ℂ] Matrix (Fin r') (Fin r') ℂ)}
    (hℳ_eq : ∀ Z ∈ U₀, ℳ_diag Z (1 - Z * Zᴴ) = 1 - F Z * (F Z)ᴴ)
    (hℳ_cont : ∀ K : Matrix (Fin r) (Fin r) ℂ, ContinuousOn (fun Z ↦ ℳ_diag Z K) U₀)
    {L : Matrix (Fin r) (Fin (s - r)) ℂ →ₗ[ℂ] Matrix (Fin r') (Fin (s' - r')) ℂ}
    (hL : ∀ X : Matrix (Fin r) (Fin (s - r)) ℂ,
      fderiv ℝ F (shilovBasepoint r s hrs) ((splitColsEquiv hrs).symm (0, X)) =
        (splitColsEquiv hr's').symm (0, L X))
    (X : Matrix (Fin r) (Fin (s - r)) ℂ) :
    L X * (L X)ᴴ = ℳ_diag (shilovBasepoint r s hrs) (X * Xᴴ) := by
  classical
  let Z₀ := shilovBasepoint r s hrs
  let W₀ := shilovBasepoint r' s' hr's'
  let V := (splitColsEquiv hrs).symm (0, X)
  let W := (splitColsEquiv hr's').symm (0, L X)
  have hF_diffC : DifferentiableAt ℂ F Z₀ := hF.differentiableAt (hU_open.mem_nhds (hU₀U hZ₀U₀))
  have hfderivC_V : fderiv ℂ F Z₀ V = W := by
    have hlin : fderiv ℝ F Z₀ V = fderiv ℂ F Z₀ V :=
      DFunLike.congr_fun ((hF_diffC.hasFDerivAt.restrictScalars ℝ).fderiv) V
    rw [← hlin]
    exact hL X
  let g : ℂ → Matrix (Fin r') (Fin s') ℂ := fun ζ ↦ F (Z₀ + ζ • V)
  have hline_deriv : HasDerivAt (fun ζ : ℂ ↦ Z₀ + ζ • V) V 0 := by
    have h1 : HasDerivAt (fun ζ : ℂ ↦ ζ • V) ((1 : ℂ) • V) 0 :=
      (hasDerivAt_id (0 : ℂ)).smul_const V
    rw [one_smul] at h1
    exact h1.const_add Z₀
  have hF_at0 : HasFDerivAt F (fderiv ℂ F Z₀) (Z₀ + (0 : ℂ) • V) := by
    rw [zero_smul, add_zero]
    exact hF_diffC.hasFDerivAt
  have hg_deriv0 : HasDerivAt g W 0 := hfderivC_V ▸ (hF_at0.comp_hasDerivAt 0 hline_deriv)
  have hg_an : ∀ i j, AnalyticAt ℂ (fun ζ : ℂ ↦ g ζ i j) 0 := fun i j ↦ by
    have hline : Differentiable ℂ (fun ζ : ℂ ↦ Z₀ + ζ • V) :=
      (differentiable_const Z₀).add (differentiable_id.smul_const V)
    have hopen_pre : IsOpen ((fun ζ : ℂ ↦ Z₀ + ζ • V) ⁻¹' U) :=
      hU_open.preimage hline.continuous
    have h0_mem : (0 : ℂ) ∈ (fun ζ : ℂ ↦ Z₀ + ζ • V) ⁻¹' U := by
      simpa using hU₀U hZ₀U₀
    have hg_diff : DifferentiableOn ℂ (fun ζ : ℂ ↦ g ζ i j)
        ((fun ζ : ℂ ↦ Z₀ + ζ • V) ⁻¹' U) :=
      (evalEntryCLM r' s' i j).differentiable.comp_differentiableOn
        (hF.comp hline.differentiableOn (mapsTo_preimage _ U))
    exact hg_diff.analyticOnNhd hopen_pre 0 h0_mem
  let p_ij : Fin r' → Fin s' → FormalMultilinearSeries ℂ ℂ ℂ :=
    fun i j ↦ (hg_an i j).choose
  have hp_ij : ∀ i j, HasFPowerSeriesAt (fun ζ : ℂ ↦ g ζ i j) (p_ij i j) 0 :=
    fun i j ↦ (hg_an i j).choose_spec
  have hp0 : ∀ i j, p_ij i j 0 (fun _ ↦ 1) = W₀ i j := fun i j ↦ by
    have h0 := (hp_ij i j).coeff_zero (fun _ ↦ 1)
    have hFZ₀_ij : F Z₀ i j = W₀ i j := congrFun (congrFun hFZ₀ i) j
    simpa [g, hFZ₀_ij] using h0
  have hp1 : ∀ i j, p_ij i j 1 (fun _ ↦ 1) = W i j := fun i j ↦ by
    have hd1 : HasDerivAt (fun ζ : ℂ ↦ g ζ i j) (p_ij i j 1 (fun _ ↦ 1)) 0 := by
      simpa using (hp_ij i j).hasFDerivAt.hasDerivAt
    have hd2 : HasDerivAt (fun ζ : ℂ ↦ g ζ i j) (W i j) 0 :=
      (evalEntryCLM r' s' i j).hasFDerivAt.comp_hasDerivAt 0 hg_deriv0
    exact hd1.unique hd2
  let C₂ : Matrix (Fin r') (Fin s') ℂ := fun i j ↦ p_ij i j 2 (fun _ ↦ 1)
  have hR_bound : ∃ C > 0, ∀ᶠ ζ in 𝓝 (0 : ℂ),
      ‖g ζ - (W₀ + ζ • W + (ζ ^ 2) • C₂)‖ ≤ C * ‖ζ‖ ^ 3 := by
    have hij : ∀ i j, ∃ C > 0, ∀ᶠ ζ in 𝓝 (0 : ℂ),
        ‖g ζ i j - (W₀ + ζ • W + (ζ ^ 2) • C₂) i j‖ ≤ C * ‖ζ‖ ^ 3 := by
      intro i j
      have h3 := (hp_ij i j).isBigO_sub_partialSum_pow 3
      obtain ⟨C, hC_pos, hC⟩ := h3.exists_pos
      refine ⟨C, hC_pos, ?_⟩
      filter_upwards [hC.bound] with ζ hζ
      have hsum3 : (p_ij i j).partialSum 3 ζ = (W₀ + ζ • W + (ζ ^ 2) • C₂) i j := by
        rw [FormalMultilinearSeries.partialSum]
        have hterm (k : ℕ) : p_ij i j k (fun _ : Fin k ↦ ζ) =
            ζ ^ k * p_ij i j k (fun _ ↦ 1) := by
          simpa only [smul_eq_mul, mul_one, Finset.prod_const, Finset.card_fin] using
            (p_ij i j k).map_smul_univ (fun _ : Fin k ↦ ζ) (fun _ : Fin k ↦ (1 : ℂ))
        simp_rw [hterm]
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
          one_mul, pow_one, hp0 i j, hp1 i j, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
          add_assoc]
        rfl
      rw [← hsum3]
      simpa [Real.norm_of_nonneg (pow_nonneg (norm_nonneg ζ) 3)] using hζ
    let C_ij : Fin r' → Fin s' → ℝ := fun i j ↦ (hij i j).choose
    have hC_ij_pos : ∀ i j, 0 < C_ij i j := fun i j ↦ (hij i j).choose_spec.1
    have hC_ij_ev : ∀ i j, ∀ᶠ ζ in 𝓝 (0 : ℂ),
        ‖g ζ i j - (W₀ + ζ • W + (ζ ^ 2) • C₂) i j‖ ≤ C_ij i j * ‖ζ‖ ^ 3 :=
      fun i j ↦ (hij i j).choose_spec.2
    refine ⟨1 + ∑ i : Fin r', ∑ j : Fin s', C_ij i j, by
      have : 0 ≤ ∑ i : Fin r', ∑ j : Fin s', C_ij i j :=
        Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ (hC_ij_pos i j).le
      linarith, ?_⟩
    have hall : ∀ᶠ ζ in 𝓝 (0 : ℂ), ∀ i j,
        ‖g ζ i j - (W₀ + ζ • W + (ζ ^ 2) • C₂) i j‖ ≤ C_ij i j * ‖ζ‖ ^ 3 :=
      eventually_all.mpr fun i ↦ eventually_all.mpr fun j ↦ hC_ij_ev i j
    filter_upwards [hall] with ζ hζ
    set R := g ζ - (W₀ + ζ • W + (ζ ^ 2) • C₂)
    have hR_sum : R = ∑ idx : Fin r' × Fin s',
        (R idx.1 idx.2) • Matrix.single idx.1 idx.2 (1 : ℂ) := by
      ext i j
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single (i, j)]
      · simp [Matrix.single]
      · rintro ⟨a, b⟩ _ hab
        have hne : ¬(a = i ∧ b = j) := fun h ↦ hab (Prod.ext h.1 h.2)
        simp [Matrix.single, hne]
      · simp
    have hsingle_le : ∀ idx : Fin r' × Fin s',
        ‖Matrix.single idx.1 idx.2 (1 : ℂ)‖ ≤ 1 := by
      intro idx
      rw [← sq_le_one_iff₀ (norm_nonneg _), Matrix.frobenius_norm_sq_eq_sum_normSq]
      rw [Finset.sum_eq_single idx.1]
      · rw [Finset.sum_eq_single idx.2]
        · simp [Matrix.single]
        · intro b _ hb; simp [Matrix.single, hb.symm]
        · simp
      · intro a _ ha
        refine Finset.sum_eq_zero fun b _ ↦ ?_
        simp [Matrix.single, ha.symm]
      · simp
    calc ‖R‖ = ‖∑ idx : Fin r' × Fin s',
            (R idx.1 idx.2) • Matrix.single idx.1 idx.2 (1 : ℂ)‖ := by rw [← hR_sum]
      _ ≤ ∑ idx : Fin r' × Fin s',
            ‖(R idx.1 idx.2) • Matrix.single idx.1 idx.2 (1 : ℂ)‖ := norm_sum_le _ _
      _ ≤ ∑ idx : Fin r' × Fin s', ‖R idx.1 idx.2‖ := by
            refine Finset.sum_le_sum fun idx _ ↦ ?_
            rw [norm_smul]
            exact mul_le_of_le_one_right (norm_nonneg _) (hsingle_le idx)
      _ = ∑ i : Fin r', ∑ j : Fin s', ‖R i j‖ := Fintype.sum_prod_type _
      _ ≤ ∑ i : Fin r', ∑ j : Fin s', C_ij i j * ‖ζ‖ ^ 3 :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hζ i j
      _ = (∑ i : Fin r', ∑ j : Fin s', C_ij i j) * ‖ζ‖ ^ 3 := by
            simp only [← Finset.sum_mul]
      _ ≤ (1 + ∑ i : Fin r', ∑ j : Fin s', C_ij i j) * ‖ζ‖ ^ 3 :=
            mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg (norm_nonneg ζ) 3)
  obtain ⟨C_rem, hC_rem_pos, hRem_ev⟩ := hR_bound
  have hcurve_nhds : ∀ᶠ t : ℝ in 𝓝 0,
      Z₀ + (t : ℂ) • V ∈ U₀ ∧ Z₀ + (Complex.I * (t : ℂ)) • V ∈ U₀ := by
    have h1 : Continuous (fun t : ℝ ↦ Z₀ + (t : ℂ) • V) :=
      continuous_const.add (Complex.continuous_ofReal.smul continuous_const)
    have h2 : Continuous (fun t : ℝ ↦ Z₀ + (Complex.I * (t : ℂ)) • V) :=
      continuous_const.add ((continuous_const.mul Complex.continuous_ofReal).smul continuous_const)
    exact Filter.Eventually.and
      (h1.continuousAt.preimage_mem_nhds (by simpa using hU₀_open.mem_nhds hZ₀U₀))
      (h2.continuousAt.preimage_mem_nhds (by simpa using hU₀_open.mem_nhds hZ₀U₀))
  have hRem_real : ∀ᶠ t : ℝ in 𝓝 0,
      ‖g (t : ℂ) - (W₀ + (t : ℂ) • W + ((t : ℂ) ^ 2) • C₂)‖ ≤ C_rem * ‖(t : ℂ)‖ ^ 3 ∧
      ‖g (Complex.I * (t : ℂ)) -
        (W₀ + (Complex.I * (t : ℂ)) • W + ((Complex.I * (t : ℂ)) ^ 2) • C₂)‖ ≤
          C_rem * ‖Complex.I * (t : ℂ)‖ ^ 3 := by
    have ht1 : Tendsto (fun t : ℝ ↦ (t : ℂ)) (𝓝 (0 : ℝ)) (𝓝 (0 : ℂ)) :=
      Complex.continuous_ofReal.continuousAt.tendsto
    have ht2 : Tendsto (fun t : ℝ ↦ Complex.I * (t : ℂ)) (𝓝 (0 : ℝ)) (𝓝 (0 : ℂ)) := by
      simpa using (tendsto_const_nhds (x := Complex.I)).mul ht1
    exact Filter.Eventually.and (ht1.eventually hRem_ev) (ht2.eventually hRem_ev)
  let lhs_fun : ℝ → Matrix (Fin r') (Fin r') ℂ := fun t ↦
    (1 / 2 : ℝ) • (ℳ_diag (Z₀ + (t : ℂ) • V) (X * Xᴴ) +
      ℳ_diag (Z₀ + (Complex.I * (t : ℂ)) • V) (X * Xᴴ))
  have habs0 : Tendsto (fun t : ℝ ↦ |t|) (𝓝 (0 : ℝ)) (𝓝 0) := by
    simpa using (continuous_abs.continuousAt (x := (0 : ℝ))).tendsto
  have hlhs_lim : Tendsto lhs_fun (𝓝[≠] (0 : ℝ)) (𝓝 (ℳ_diag Z₀ (X * Xᴴ))) := by
    have hcont_at : ContinuousAt (fun Z ↦ ℳ_diag Z (X * Xᴴ)) Z₀ :=
      (hℳ_cont (X * Xᴴ)).continuousAt (hU₀_open.mem_nhds hZ₀U₀)
    have ht1_0 : Tendsto (fun t : ℝ ↦ Z₀ + (t : ℂ) • V) (𝓝 (0 : ℝ)) (𝓝 Z₀) := by
      refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
      have heq : (fun t : ℝ ↦ ‖(Z₀ + (t : ℂ) • V) - Z₀‖) = fun t : ℝ ↦ |t| * ‖V‖ := by
        ext t
        rw [add_sub_cancel_left, norm_smul, Complex.norm_real, Real.norm_eq_abs]
      rw [heq]
      simpa using habs0.mul (tendsto_const_nhds (x := ‖V‖))
    have ht2_0 : Tendsto (fun t : ℝ ↦ Z₀ + (Complex.I * (t : ℂ)) • V) (𝓝 (0 : ℝ)) (𝓝 Z₀) := by
      refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
      have heq : (fun t : ℝ ↦ ‖(Z₀ + (Complex.I * (t : ℂ)) • V) - Z₀‖) =
          fun t : ℝ ↦ |t| * ‖V‖ := by
        ext t
        rw [add_sub_cancel_left, norm_smul, norm_mul, Complex.norm_I, one_mul,
          Complex.norm_real, Real.norm_eq_abs]
      rw [heq]
      simpa using habs0.mul (tendsto_const_nhds (x := ‖V‖))
    have ht1 : Tendsto (fun t : ℝ ↦ ℳ_diag (Z₀ + (t : ℂ) • V) (X * Xᴴ))
        (𝓝[≠] (0 : ℝ)) (𝓝 (ℳ_diag Z₀ (X * Xᴴ))) :=
      (hcont_at.tendsto.comp ht1_0).mono_left nhdsWithin_le_nhds
    have ht2 : Tendsto (fun t : ℝ ↦ ℳ_diag (Z₀ + (Complex.I * (t : ℂ)) • V) (X * Xᴴ))
        (𝓝[≠] (0 : ℝ)) (𝓝 (ℳ_diag Z₀ (X * Xᴴ))) :=
      (hcont_at.tendsto.comp ht2_0).mono_left nhdsWithin_le_nhds
    have hsmul := (tendsto_const_nhds (x := (1 / 2 : ℝ))).smul (ht1.add ht2)
    have htarget : (1 / 2 : ℝ) • (ℳ_diag Z₀ (X * Xᴴ) + ℳ_diag Z₀ (X * Xᴴ)) =
        ℳ_diag Z₀ (X * Xᴴ) := by
      rw [← two_smul ℝ (ℳ_diag Z₀ (X * Xᴴ)), smul_smul]; norm_num
    rwa [htarget] at hsmul
  have hrhs_lim : Tendsto lhs_fun (𝓝[≠] (0 : ℝ)) (𝓝 (L X * (L X)ᴴ)) := by
    refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
    have hdef_eval : ∀ ζ : ℂ,
        1 - (Z₀ + ζ • V) * (Z₀ + ζ • V)ᴴ = -((‖ζ‖ ^ 2 : ℝ) • (X * Xᴴ)) := fun ζ ↦ by
      have hZV : Z₀ + ζ • V = (splitColsEquiv hrs).symm (1, ζ • X) := by
        dsimp only [Z₀, V]
        rw [← splitColsEquiv_symm_one_zero hrs, ← map_smul, ← map_add]
        congr 1; ext <;> simp
      rw [hZV, splitColsEquiv_symm_mul_conjTranspose, conjTranspose_one, Matrix.one_mul,
        conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.star_def,
        Complex.mul_conj, Complex.normSq_eq_norm_sq]
      ext i j
      simp [Complex.real_smul]
    have hW₀_mul : W₀ * W₀ᴴ = 1 :=
      mem_shilovBoundary_iff.mp (shilovBasepoint_mem_shilovBoundary hr's')
    have hW₀_W : W₀ * Wᴴ = 0 ∧ W * W₀ᴴ = 0 := by
      dsimp only [W₀, W]
      rw [← splitColsEquiv_symm_one_zero hr's']
      constructor
      · rw [splitColsEquiv_symm_mul_conjTranspose]; simp
      · rw [splitColsEquiv_symm_mul_conjTranspose]; simp
    have h_zero : Tendsto (fun t : ℝ ↦ |t|) (𝓝[≠] (0 : ℝ)) (𝓝 0) :=
      habs0.mono_left nhdsWithin_le_nhds
    let B_const : ℝ :=
      ‖W‖ * ‖C₂‖ + ‖C₂‖ * ‖W‖ + ‖C₂‖ ^ 2 +
      (2 * (‖W₀‖ + ‖W‖ + ‖C₂‖) * C_rem + C_rem ^ 2)
    have h_const_lim : Tendsto (fun t : ℝ ↦ B_const * |t|) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
      simpa using tendsto_const_nhds.mul h_zero
    refine squeeze_zero_norm' ?_ h_const_lim
    have hball_t : ∀ᶠ t : ℝ in 𝓝[≠] 0, |t| ≤ 1 := by
      filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one)] with t ht
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at ht
      exact ht.le
    filter_upwards [nhdsWithin_le_nhds hcurve_nhds, nhdsWithin_le_nhds hRem_real,
      self_mem_nhdsWithin, hball_t] with t htU₀ htRem (ht_ne : t ≠ 0) ht_le1
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    have ht_sq_ne : (t ^ 2 : ℝ) ≠ 0 := pow_ne_zero 2 ht_ne
    have hnorm1 : ‖(t : ℂ)‖ = |t| := by rw [Complex.norm_real, Real.norm_eq_abs]
    have hnorm2 : ‖Complex.I * (t : ℂ)‖ = |t| := by
      rw [norm_mul, Complex.norm_I, one_mul, hnorm1]
    have hre_smul : ∀ (c : ℝ) (M : Matrix (Fin r) (Fin r) ℂ),
        (c : ℝ) • M = (c : ℂ) • M := fun c M ↦ by
      ext i j; simp [Complex.real_smul]
    have hℳ1 : ℳ_diag (Z₀ + (t : ℂ) • V) (X * Xᴴ) =
        (-(1 / (t ^ 2) : ℝ)) • (1 - g (t : ℂ) * (g (t : ℂ))ᴴ) := by
      have h1 := hℳ_eq (Z₀ + (t : ℂ) • V) htU₀.1
      rw [hdef_eval (t : ℂ), hnorm1, sq_abs] at h1
      have hlin : ℳ_diag (Z₀ + (t : ℂ) • V) (-((t ^ 2 : ℝ) • (X * Xᴴ))) =
          (-(t ^ 2 : ℝ)) • ℳ_diag (Z₀ + (t : ℂ) • V) (X * Xᴴ) := by
        rw [hre_smul, map_neg, map_smul, neg_smul]
        ext i j; simp [Complex.real_smul]
      rw [hlin] at h1
      calc ℳ_diag (Z₀ + (t : ℂ) • V) (X * Xᴴ)
          = (-(1 / (t ^ 2) : ℝ)) • ((-(t ^ 2 : ℝ)) • ℳ_diag (Z₀ + (t : ℂ) • V) (X * Xᴴ)) := by
            rw [smul_smul]; field_simp [ht_sq_ne]; simp
        _ = (-(1 / (t ^ 2) : ℝ)) • (1 - g (t : ℂ) * (g (t : ℂ))ᴴ) := by rw [h1]
    have hℳ2 : ℳ_diag (Z₀ + (Complex.I * (t : ℂ)) • V) (X * Xᴴ) =
        (-(1 / (t ^ 2) : ℝ)) • (1 - g (Complex.I * (t : ℂ)) * (g (Complex.I * (t : ℂ)))ᴴ) := by
      have h2 := hℳ_eq (Z₀ + (Complex.I * (t : ℂ)) • V) htU₀.2
      rw [hdef_eval (Complex.I * (t : ℂ)), hnorm2, sq_abs] at h2
      have hlin : ℳ_diag (Z₀ + (Complex.I * (t : ℂ)) • V) (-((t ^ 2 : ℝ) • (X * Xᴴ))) =
          (-(t ^ 2 : ℝ)) • ℳ_diag (Z₀ + (Complex.I * (t : ℂ)) • V) (X * Xᴴ) := by
        rw [hre_smul, map_neg, map_smul, neg_smul]
        ext i j; simp [Complex.real_smul]
      rw [hlin] at h2
      calc ℳ_diag (Z₀ + (Complex.I * (t : ℂ)) • V) (X * Xᴴ)
          = (-(1 / (t ^ 2) : ℝ)) •
              ((-(t ^ 2 : ℝ)) • ℳ_diag (Z₀ + (Complex.I * (t : ℂ)) • V) (X * Xᴴ)) := by
            rw [smul_smul]; field_simp [ht_sq_ne]; simp
        _ = (-(1 / (t ^ 2) : ℝ)) •
              (1 - g (Complex.I * (t : ℂ)) * (g (Complex.I * (t : ℂ)))ᴴ) := by rw [h2]
    let R₁ := g (t : ℂ) - (W₀ + (t : ℂ) • W + ((t : ℂ) ^ 2) • C₂)
    let R₂ := g (Complex.I * (t : ℂ)) -
      (W₀ + (Complex.I * (t : ℂ)) • W + ((Complex.I * (t : ℂ)) ^ 2) • C₂)
    let P₁ := W₀ + (t : ℂ) • W + ((t : ℂ) ^ 2) • C₂
    let P₂ := W₀ + (Complex.I * (t : ℂ)) • W + ((Complex.I * (t : ℂ)) ^ 2) • C₂
    have hg1_eq : g (t : ℂ) = P₁ + R₁ := by simp [P₁, R₁]
    have hg2_eq : g (Complex.I * (t : ℂ)) = P₂ + R₂ := by simp [P₂, R₂]
    have hpoly_sum : (1 - P₁ * P₁ᴴ) + (1 - P₂ * P₂ᴴ) =
        -((2 * t ^ 2 : ℝ) • (W * Wᴴ)) -
          ((t : ℂ) ^ 3) • (W * C₂ᴴ + C₂ * Wᴴ - Complex.I • (W * C₂ᴴ) + Complex.I • (C₂ * Wᴴ)) -
          ((2 * t ^ 4 : ℝ) • (C₂ * C₂ᴴ)) := by
      have hP1 : 1 - P₁ * P₁ᴴ =
          -((t : ℂ) ^ 2 • (W * Wᴴ) + ((t : ℂ) ^ 2) • (W₀ * C₂ᴴ + C₂ * W₀ᴴ) +
            ((t : ℂ) ^ 3) • (W * C₂ᴴ + C₂ * Wᴴ) + ((t : ℂ) ^ 4) • (C₂ * C₂ᴴ)) := by
        simp only [P₁, conjTranspose_add, conjTranspose_smul, star_pow, Complex.star_def,
          Complex.conj_ofReal, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
          hW₀_mul, hW₀_W.1, hW₀_W.2]
        ext i j
        simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.neg_apply, Matrix.zero_apply,
          Matrix.smul_apply, smul_eq_mul]
        ring
      have hI2 : (Complex.I * (t : ℂ)) ^ 2 = -((t : ℂ) ^ 2) := by
        rw [mul_pow, Complex.I_sq]; ring
      have hstarIt : star (Complex.I * (t : ℂ)) = -Complex.I * (t : ℂ) := by
        rw [star_mul', Complex.star_def, Complex.conj_I, Complex.conj_ofReal]
      have hP2 : 1 - P₂ * P₂ᴴ =
          -((t : ℂ) ^ 2 • (W * Wᴴ) - ((t : ℂ) ^ 2) • (W₀ * C₂ᴴ + C₂ * W₀ᴴ) +
            ((t : ℂ) ^ 3) • (-Complex.I • (W * C₂ᴴ) + Complex.I • (C₂ * Wᴴ)) +
            ((t : ℂ) ^ 4) • (C₂ * C₂ᴴ)) := by
        simp only [P₂, hI2, conjTranspose_add, conjTranspose_smul, conjTranspose_neg, hstarIt,
          star_pow, Complex.star_def, Complex.conj_ofReal, Matrix.add_mul, Matrix.mul_add,
          Matrix.smul_mul, Matrix.mul_smul, Matrix.neg_mul, Matrix.mul_neg,
          hW₀_mul, hW₀_W.1, hW₀_W.2, neg_smul]
        ext i j
        simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.neg_apply, Matrix.zero_apply,
          Matrix.smul_apply, smul_eq_mul]
        ring_nf
        simp only [Complex.I_sq]
        ring
      rw [hP1, hP2]
      ext i j
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply,
        smul_eq_mul, Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_ofNat,
        Complex.ofReal_pow]
      ring
    have hW_mul : W * Wᴴ = L X * (L X)ᴴ := by
      change (splitColsEquiv hr's').symm (0, L X) * ((splitColsEquiv hr's').symm (0, L X))ᴴ = _
      rw [splitColsEquiv_symm_mul_conjTranspose]
      simp
    let E₁ := P₁ * R₁ᴴ + R₁ * P₁ᴴ + R₁ * R₁ᴴ
    let E₂ := P₂ * R₂ᴴ + R₂ * P₂ᴴ + R₂ * R₂ᴴ
    have hlhs_eq : lhs_fun t - L X * (L X)ᴴ =
        (1 / (2 * t ^ 2) : ℝ) •
          (((t : ℂ) ^ 3) • (W * C₂ᴴ + C₂ * Wᴴ - Complex.I • (W * C₂ᴴ) + Complex.I • (C₂ * Wᴴ)) +
            ((2 * t ^ 4 : ℝ) • (C₂ * C₂ᴴ)) + E₁ + E₂) := by
      have h1 : 1 - g (t : ℂ) * (g (t : ℂ))ᴴ = (1 - P₁ * P₁ᴴ) - E₁ := by
        rw [hg1_eq]; simp only [E₁, conjTranspose_add, Matrix.add_mul, Matrix.mul_add]; abel
      have h2 : 1 - g (Complex.I * (t : ℂ)) * (g (Complex.I * (t : ℂ)))ᴴ =
          (1 - P₂ * P₂ᴴ) - E₂ := by
        rw [hg2_eq]; simp only [E₂, conjTranspose_add, Matrix.add_mul, Matrix.mul_add]; abel
      change (1 / 2 : ℝ) • (ℳ_diag (Z₀ + (t : ℂ) • V) (X * Xᴴ) +
        ℳ_diag (Z₀ + (Complex.I * (t : ℂ)) • V) (X * Xᴴ)) - L X * (L X)ᴴ = _
      rw [hℳ1, hℳ2, h1, h2, ← smul_add, smul_smul, ← hW_mul]
      have hsub_add : ((1 - P₁ * P₁ᴴ) - E₁) + ((1 - P₂ * P₂ᴴ) - E₂) =
          ((1 - P₁ * P₁ᴴ) + (1 - P₂ * P₂ᴴ)) - (E₁ + E₂) := by abel
      rw [hsub_add, hpoly_sum]
      ext i j
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply,
        smul_eq_mul, Complex.real_smul, Complex.ofReal_div, Complex.ofReal_one,
        Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_pow, Complex.ofReal_neg]
      field_simp [ht_sq_ne]
      ring
    have hR1_le : ‖R₁‖ ≤ C_rem * |t| ^ 3 := by simpa [R₁, hnorm1] using htRem.1
    have hR2_le : ‖R₂‖ ≤ C_rem * |t| ^ 3 := by simpa [R₂, hnorm2] using htRem.2
    have hP1_le : ‖P₁‖ ≤ ‖W₀‖ + ‖W‖ + ‖C₂‖ := by
      have h1 : ‖(t : ℂ) • W‖ ≤ ‖W‖ := by
        rw [norm_smul, hnorm1]; exact mul_le_of_le_one_left (norm_nonneg _) ht_le1
      have h2 : ‖((t : ℂ) ^ 2) • C₂‖ ≤ ‖C₂‖ := by
        rw [norm_smul, norm_pow, hnorm1]
        exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (abs_nonneg t) ht_le1)
      linarith [norm_add_le (W₀ + (t : ℂ) • W) (((t : ℂ) ^ 2) • C₂),
        norm_add_le W₀ ((t : ℂ) • W)]
    have hP2_le : ‖P₂‖ ≤ ‖W₀‖ + ‖W‖ + ‖C₂‖ := by
      have h1 : ‖(Complex.I * (t : ℂ)) • W‖ ≤ ‖W‖ := by
        rw [norm_smul, hnorm2]; exact mul_le_of_le_one_left (norm_nonneg _) ht_le1
      have h2 : ‖((Complex.I * (t : ℂ)) ^ 2) • C₂‖ ≤ ‖C₂‖ := by
        rw [norm_smul, norm_pow, hnorm2]
        exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (abs_nonneg t) ht_le1)
      linarith [norm_add_le (W₀ + (Complex.I * (t : ℂ)) • W) (((Complex.I * (t : ℂ)) ^ 2) • C₂),
        norm_add_le W₀ ((Complex.I * (t : ℂ)) • W)]
    have hMP_nn : 0 ≤ ‖W₀‖ + ‖W‖ + ‖C₂‖ := by positivity
    have hE1_le := norm_mul_conjTranspose_error_le hP1_le hMP_nn hR1_le hC_rem_pos.le ht_le1
    have hE2_le := norm_mul_conjTranspose_error_le hP2_le hMP_nn hR2_le hC_rem_pos.le ht_le1
    have hterm1_le : ‖((t : ℂ) ^ 3) •
        (W * C₂ᴴ + C₂ * Wᴴ - Complex.I • (W * C₂ᴴ) + Complex.I • (C₂ * Wᴴ))‖ ≤
        (2 * (‖W‖ * ‖C₂‖ + ‖C₂‖ * ‖W‖)) * |t| ^ 3 := by
      rw [norm_smul, norm_pow, hnorm1]
      have hM : ‖W * C₂ᴴ + C₂ * Wᴴ - Complex.I • (W * C₂ᴴ) + Complex.I • (C₂ * Wᴴ)‖ ≤
          2 * (‖W‖ * ‖C₂‖ + ‖C₂‖ * ‖W‖) := by
        have hWC : ‖W * C₂ᴴ‖ ≤ ‖W‖ * ‖C₂‖ := by
          simpa [frobenius_norm_conjTranspose] using frobenius_norm_mul W C₂ᴴ
        have hCW : ‖C₂ * Wᴴ‖ ≤ ‖C₂‖ * ‖W‖ := by
          simpa [frobenius_norm_conjTranspose] using frobenius_norm_mul C₂ Wᴴ
        have hI1 : ‖Complex.I • (W * C₂ᴴ)‖ = ‖W * C₂ᴴ‖ := by rw [norm_smul, Complex.norm_I, one_mul]
        have hI2 : ‖Complex.I • (C₂ * Wᴴ)‖ = ‖C₂ * Wᴴ‖ := by rw [norm_smul, Complex.norm_I, one_mul]
        linarith [norm_add_le (W * C₂ᴴ + C₂ * Wᴴ - Complex.I • (W * C₂ᴴ)) (Complex.I • (C₂ * Wᴴ)),
          norm_sub_le (W * C₂ᴴ + C₂ * Wᴴ) (Complex.I • (W * C₂ᴴ)),
          norm_add_le (W * C₂ᴴ) (C₂ * Wᴴ)]
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right hM (pow_nonneg (abs_nonneg t) 3)
    have hterm2_le : ‖(2 * t ^ 4 : ℝ) • (C₂ * C₂ᴴ)‖ ≤ (2 * ‖C₂‖ ^ 2) * |t| ^ 3 := by
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos two_pos, abs_pow]
      have hCC : ‖C₂ * C₂ᴴ‖ ≤ ‖C₂‖ ^ 2 := by
        simpa [sq, frobenius_norm_conjTranspose] using frobenius_norm_mul C₂ C₂ᴴ
      have ht4 : |t| ^ 4 ≤ |t| ^ 3 := by
        rw [show |t| ^ 4 = |t| ^ 3 * |t| by ring]
        exact mul_le_of_le_one_right (pow_nonneg (abs_nonneg t) 3) ht_le1
      calc 2 * |t| ^ 4 * ‖C₂ * C₂ᴴ‖
          ≤ 2 * |t| ^ 4 * ‖C₂‖ ^ 2 := mul_le_mul_of_nonneg_left hCC (by positivity)
        _ ≤ 2 * |t| ^ 3 * ‖C₂‖ ^ 2 := by nlinarith [sq_nonneg ‖C₂‖]
        _ = (2 * ‖C₂‖ ^ 2) * |t| ^ 3 := by ring
    rw [hlhs_eq, norm_smul, Real.norm_eq_abs, abs_div, abs_one, abs_mul, abs_of_pos two_pos,
      abs_pow]
    have hnum_le : ‖((t : ℂ) ^ 3) •
        (W * C₂ᴴ + C₂ * Wᴴ - Complex.I • (W * C₂ᴴ) + Complex.I • (C₂ * Wᴴ)) +
        ((2 * t ^ 4 : ℝ) • (C₂ * C₂ᴴ)) + E₁ + E₂‖ ≤ (2 * B_const) * |t| ^ 3 := by
      have htri : ‖((t : ℂ) ^ 3) •
          (W * C₂ᴴ + C₂ * Wᴴ - Complex.I • (W * C₂ᴴ) + Complex.I • (C₂ * Wᴴ)) +
          ((2 * t ^ 4 : ℝ) • (C₂ * C₂ᴴ)) + E₁ + E₂‖ ≤
          ‖((t : ℂ) ^ 3) •
            (W * C₂ᴴ + C₂ * Wᴴ - Complex.I • (W * C₂ᴴ) + Complex.I • (C₂ * Wᴴ))‖ +
          ‖(2 * t ^ 4 : ℝ) • (C₂ * C₂ᴴ)‖ + ‖E₁‖ + ‖E₂‖ := by
        linarith [norm_add_le (((t : ℂ) ^ 3) •
            (W * C₂ᴴ + C₂ * Wᴴ - Complex.I • (W * C₂ᴴ) + Complex.I • (C₂ * Wᴴ)) +
            ((2 * t ^ 4 : ℝ) • (C₂ * C₂ᴴ)) + E₁) E₂,
          norm_add_le (((t : ℂ) ^ 3) •
            (W * C₂ᴴ + C₂ * Wᴴ - Complex.I • (W * C₂ᴴ) + Complex.I • (C₂ * Wᴴ)) +
            ((2 * t ^ 4 : ℝ) • (C₂ * C₂ᴴ))) E₁,
          norm_add_le (((t : ℂ) ^ 3) •
            (W * C₂ᴴ + C₂ * Wᴴ - Complex.I • (W * C₂ᴴ) + Complex.I • (C₂ * Wᴴ)))
            ((2 * t ^ 4 : ℝ) • (C₂ * C₂ᴴ))]
      have hB_eq : 2 * B_const = 2 * (‖W‖ * ‖C₂‖ + ‖C₂‖ * ‖W‖) + 2 * ‖C₂‖ ^ 2 +
          2 * (2 * (‖W₀‖ + ‖W‖ + ‖C₂‖) * C_rem + C_rem ^ 2) := by
        simp only [B_const]; ring
      rw [hB_eq]
      linarith
    have h2t2_pos : 0 < 2 * |t| ^ 2 := by positivity
    calc (1 / (2 * |t| ^ 2)) *
          ‖((t : ℂ) ^ 3) •
            (W * C₂ᴴ + C₂ * Wᴴ - Complex.I • (W * C₂ᴴ) + Complex.I • (C₂ * Wᴴ)) +
            ((2 * t ^ 4 : ℝ) • (C₂ * C₂ᴴ)) + E₁ + E₂‖
        ≤ (1 / (2 * |t| ^ 2)) * ((2 * B_const) * |t| ^ 3) :=
          mul_le_mul_of_nonneg_left hnum_le (by positivity)
      _ = B_const * |t| := by
          have ht_abs_ne : |t| ≠ 0 := abs_ne_zero.mpr ht_ne
          field_simp [ht_abs_ne]
  exact tendsto_nhds_unique hrhs_lim hlhs_lim

/-- **Levi form intertwining identity.** Under the unitary normalizations
`Z₀ = shilovBasepoint r s hrs` and `F Z₀ = shilovBasepoint r' s' hr's'`, for all complex tangent
vectors `X, Y : Matrix (Fin r) (Fin (s - r)) ℂ`,
`L_{Z₀}(X) * (L_{Z₀}(Y))ᴴ = ℳ_{Z₀}(X * Yᴴ)`. -/
theorem levi_intertwining {r s r' s' : ℕ} (hrs : r ≤ s) (hr's' : r' ≤ s')
    {U U₀ : Set (Matrix (Fin r) (Fin s) ℂ)} (hU_open : IsOpen U) (hU₀_open : IsOpen U₀)
    (hZ₀U₀ : shilovBasepoint r s hrs ∈ U₀) (hU₀U : U₀ ⊆ U)
    {F : Matrix (Fin r) (Fin s) ℂ → Matrix (Fin r') (Fin s') ℂ}
    (hF : DifferentiableOn ℂ F U)
    (hFZ₀ : F (shilovBasepoint r s hrs) = shilovBasepoint r' s' hr's')
    {ℳ_diag : Matrix (Fin r) (Fin s) ℂ →
      (Matrix (Fin r) (Fin r) ℂ →ₗ[ℂ] Matrix (Fin r') (Fin r') ℂ)}
    (hℳ_eq : ∀ Z ∈ U₀, ℳ_diag Z (1 - Z * Zᴴ) = 1 - F Z * (F Z)ᴴ)
    (hℳ_cont : ∀ K : Matrix (Fin r) (Fin r) ℂ, ContinuousOn (fun Z ↦ ℳ_diag Z K) U₀)
    {L : Matrix (Fin r) (Fin (s - r)) ℂ →ₗ[ℂ] Matrix (Fin r') (Fin (s' - r')) ℂ}
    (hL : ∀ X : Matrix (Fin r) (Fin (s - r)) ℂ,
      fderiv ℝ F (shilovBasepoint r s hrs) ((splitColsEquiv hrs).symm (0, X)) =
        (splitColsEquiv hr's').symm (0, L X))
    (X Y : Matrix (Fin r) (Fin (s - r)) ℂ) :
    L X * (L Y)ᴴ = ℳ_diag (shilovBasepoint r s hrs) (X * Yᴴ) := by
  let M₀ := ℳ_diag (shilovBasepoint r s hrs)
  have hdiag : ∀ W : Matrix (Fin r) (Fin (s - r)) ℂ, L W * (L W)ᴴ = M₀ (W * Wᴴ) :=
    levi_intertwining_self hrs hr's' hU_open hU₀_open hZ₀U₀ hU₀U hF hFZ₀ hℳ_eq hℳ_cont hL
  have h1 := hdiag (X + Y)
  have h2 := hdiag (X - Y)
  have h3 := hdiag (X + Complex.I • Y)
  have h4 := hdiag (X - Complex.I • Y)
  have hL_pol : (4 : ℂ) • (L X * (L Y)ᴴ) =
      (L (X + Y) * (L (X + Y))ᴴ - L (X - Y) * (L (X - Y))ᴴ) +
        Complex.I • (L (X + Complex.I • Y) * (L (X + Complex.I • Y))ᴴ -
          L (X - Complex.I • Y) * (L (X - Complex.I • Y))ᴴ) := by
    simp only [map_add, map_sub, map_smul, conjTranspose_add, conjTranspose_sub, conjTranspose_smul,
      Complex.star_def, Complex.conj_I, Matrix.add_mul, Matrix.sub_mul, Matrix.mul_add,
      Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_neg, neg_smul]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
    ring_nf
    simp only [Complex.I_sq]
    ring
  have hX_pol : (4 : ℂ) • (X * Yᴴ) =
      ((X + Y) * (X + Y)ᴴ - (X - Y) * (X - Y)ᴴ) +
        Complex.I • ((X + Complex.I • Y) * (X + Complex.I • Y)ᴴ -
          (X - Complex.I • Y) * (X - Complex.I • Y)ᴴ) := by
    simp only [conjTranspose_add, conjTranspose_sub, conjTranspose_smul,
      Complex.star_def, Complex.conj_I, Matrix.add_mul, Matrix.sub_mul, Matrix.mul_add,
      Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_neg, neg_smul]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
    ring_nf
    simp only [Complex.I_sq]
    ring
  have hM_pol : (4 : ℂ) • M₀ (X * Yᴴ) =
      (M₀ ((X + Y) * (X + Y)ᴴ) - M₀ ((X - Y) * (X - Y)ᴴ)) +
        Complex.I • (M₀ ((X + Complex.I • Y) * (X + Complex.I • Y)ᴴ) -
          M₀ ((X - Complex.I • Y) * (X - Complex.I • Y)ᴴ)) := by
    rw [← map_smul M₀ (4 : ℂ), hX_pol, map_add, map_sub, map_smul, map_sub]
  rw [h1, h2, h3, h4, ← hM_pol] at hL_pol
  have h4ne : (4 : ℂ) ≠ 0 := by norm_num
  calc L X * (L Y)ᴴ = ((4 : ℂ)⁻¹ * (4 : ℂ)) • (L X * (L Y)ᴴ) := by
        rw [inv_mul_cancel₀ h4ne, one_smul]
    _ = (4 : ℂ)⁻¹ • ((4 : ℂ) • (L X * (L Y)ᴴ)) := by rw [smul_smul]
    _ = (4 : ℂ)⁻¹ • ((4 : ℂ) • M₀ (X * Yᴴ)) := by rw [hL_pol]
    _ = M₀ (X * Yᴴ) := by rw [smul_smul, inv_mul_cancel₀ h4ne, one_smul]

end LeviIntertwining

end Papers.arxiv_2609_06348
