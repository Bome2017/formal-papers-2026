module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafael López,
   "Circles-foliated stationary surfaces of the Dirichlet energy", arXiv:2605.11646,
   https://arxiv.org/abs/2605.11646. Original paper copyright © 2026 Rafael López, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original author is implied. See README.md.
-/

public import Papers.arxiv_2605_11646.AnisotropicCharts
public import Papers.arxiv_2605_11646.TrigPoly

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import TauCeti.Geometry.Euclidean.Angle.Unoriented.CrossProduct

/-!
# Horizontal Planes for Parallel-Plane Stationary Cyclic Foliations (`arXiv:2605.11646`, §4.2)

Formalization of Section 4.2 (`\label{32}`) and the Remark on vertical parallel planes for `Λ ≠ 0`
of `arXiv:2605.11646`, under standard Lean axioms:

1. **Local reduction (`parallel_distinct_reparam_to_horizCircleParam`)**: any `CyclicFoliation`
   with parallel distinct planes and constant Dirichlet anisotropic mean curvature `Λ`, whose
   constant plane normal `v₃` is not vertical (`|⟪e₂, v₃⟫| < 1`), reduces locally by an
   orientation-preserving linear isometry and an inverse-function-theorem reparametrization to
   `horizCircleParam a b r` on an open interval `J` with anisotropy direction `e = (e₁₁, 0, e₃₃)`.
2. **Section 4.2 Claim (`CyclicFoliation.hasHorizontalPlanes_of_hasParallelPlanes_of_camc_zero`)**:
   if `F : CyclicFoliation` satisfies `F.HasParallelPlanes`, `F.HasDistinctPlanes`, and
   `F.IsDirichletCAMC 0`, then `F.HasHorizontalPlanes`.
3. **Remark on vertical parallel planes
   (`CyclicFoliation.planeNormal_two_ne_zero_of_hasParallelPlanes_of_camc_ne_zero`)**: if
   `F : CyclicFoliation` satisfies `F.HasParallelPlanes`, `F.IsDirichletCAMC Λ`, and `Λ ≠ 0`, then
   the foliation planes are not vertical (`⟪F.planeNormal s, e₂⟫ ≠ 0` for all `s ∈ F.domain`).

## Main declarations

- `parallel_distinct_reparam_to_horizCircleParam`
- `CyclicFoliation.hasHorizontalPlanes_of_hasParallelPlanes_of_camc_zero`
- `CyclicFoliation.planeNormal_two_ne_zero_of_hasParallelPlanes_of_camc_ne_zero`

## Source correspondence

Corresponds to `arXiv:2605.11646`, Section 4.2 and the Remark at the end of Section 4.2.
-/

public section

namespace Papers.arxiv_2605_11646

open Function Matrix ParametricSurface Polynomial Set WithLp
open scoped ContDiff Matrix RealInnerProductSpace Topology

noncomputable section

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### 1. Adapted Orthonormal Frame and Orientation-Preserving Linear Isometry -/

private lemma exists_angle_cos_sin {u v : ℝ} (h : u ^ 2 + v ^ 2 = 1) :
    ∃ φ : ℝ, Real.cos φ = u ∧ Real.sin φ = v := by
  let φ := Real.arccos u
  have hcos : Real.cos φ = u := Real.cos_arccos (by nlinarith) (by nlinarith)
  have hsin : Real.sin φ = |v| := by
    rw [Real.sin_arccos, show 1 - u ^ 2 = v ^ 2 by linarith, Real.sqrt_sq_eq_abs]
  by_cases hv : 0 ≤ v
  · exact ⟨φ, hcos, by rwa [abs_of_nonneg hv] at hsin⟩
  · exact ⟨-φ, by rw [Real.cos_neg, hcos],
      by rw [Real.sin_neg, hsin, abs_of_neg (lt_of_not_ge hv), neg_neg]⟩

private lemma exists_frame_isometry {v₃ : ℝ³} (hv₃ : ‖v₃‖ = 1)
    (hne : |inner ℝ (EuclideanSpace.single 2 1) v₃| < 1) :
    let e₃₃ := inner ℝ (EuclideanSpace.single 2 1) v₃
    let e₁₁ := Real.sqrt (1 - e₃₃ ^ 2)
    0 < e₁₁ ∧ e₁₁ ^ 2 + e₃₃ ^ 2 = 1 ∧
    ∃ (Q : ℝ³ ≃ₗᵢ[ℝ] ℝ³),
      (∀ u w : ℝ³, toLp 2 (ofLp (Q u) ⨯₃ ofLp (Q w)) = Q (toLp 2 (ofLp u ⨯₃ ofLp w))) ∧
      Q v₃ = EuclideanSpace.single 2 1 ∧
      Q (EuclideanSpace.single 2 1) = toLp 2 ![e₁₁, 0, e₃₃] ∧
      ∀ x : ℝ³, Q x 2 = inner ℝ x v₃ := by
  intro e₃₃ e₁₁
  have h1sub : 0 < 1 - e₃₃ ^ 2 := by
    rcases abs_lt.mp hne with ⟨h1, h2⟩
    nlinarith
  have he₁₁_pos : 0 < e₁₁ := Real.sqrt_pos.mpr h1sub
  have he_sq : e₁₁ ^ 2 + e₃₃ ^ 2 = 1 := by
    rw [Real.sq_sqrt h1sub.le]; ring
  let e₂ : ℝ³ := EuclideanSpace.single (2 : Fin 3) (1 : ℝ)
  have he₂_norm : ‖e₂‖ = 1 := by simp [e₂, PiLp.norm_single]
  have hv₃_self : inner ℝ v₃ v₃ = 1 := by rw [real_inner_self_eq_norm_sq, hv₃, one_pow]
  have he₂_self : inner ℝ e₂ e₂ = 1 := by rw [real_inner_self_eq_norm_sq, he₂_norm, one_pow]
  have he2v3 : inner ℝ e₂ v₃ = e₃₃ := rfl
  have hv3e2 : inner ℝ v₃ e₂ = e₃₃ := real_inner_comm e₂ v₃
  let v₁ : ℝ³ := e₁₁⁻¹ • (e₂ - e₃₃ • v₃)
  let v₂ : ℝ³ := toLp 2 (ofLp v₃ ⨯₃ ofLp v₁)
  have h13 : inner ℝ v₁ v₃ = 0 := by
    dsimp [v₁]
    rw [real_inner_smul_left, inner_sub_left, real_inner_smul_left, hv₃_self, he2v3]
    ring
  have h31 : inner ℝ v₃ v₁ = 0 := by rw [real_inner_comm, h13]
  have hv₁ : ‖v₁‖ = 1 := by
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    rw [← real_inner_self_eq_norm_sq, one_pow]
    dsimp [v₁]
    rw [real_inner_smul_left, real_inner_smul_right, inner_sub_left, inner_sub_right,
      inner_sub_right, real_inner_smul_left, real_inner_smul_right, real_inner_smul_right,
      real_inner_smul_left, he₂_self, hv₃_self, he2v3, hv3e2]
    have hne0 : e₁₁ ≠ 0 := he₁₁_pos.ne'
    field_simp [hne0]; linarith [he_sq]
  have hcr := TauCeti.cross_orthonormal hv₃ hv₁ h31
  have hv₂ : ‖v₂‖ = 1 := hcr.1
  have h32 : inner ℝ v₃ v₂ = 0 := hcr.2.1
  have h12 : inner ℝ v₁ v₂ = 0 := hcr.2.2.1
  have h23 : inner ℝ v₂ v₃ = 0 := by rw [real_inner_comm, h32]
  have h21 : inner ℝ v₂ v₁ = 0 := by rw [real_inner_comm, h12]
  have hv₁_self : inner ℝ v₁ v₁ = 1 := by rw [real_inner_self_eq_norm_sq, hv₁, one_pow]
  have hv₂_self : inner ℝ v₂ v₂ = 1 := by rw [real_inner_self_eq_norm_sq, hv₂, one_pow]
  have hdecomp : ∀ x : ℝ³,
      x = inner ℝ x v₁ • v₁ + inner ℝ x v₂ • v₂ + inner ℝ x v₃ • v₃ := fun x ↦ by
    let w : ℝ³ := x - inner ℝ x v₃ • v₃
    have hw3 : inner ℝ v₃ w = 0 := by
      dsimp [w]; rw [inner_sub_right, real_inner_smul_right, hv₃_self, real_inner_comm v₃ x]; ring
    have hwd : w = inner ℝ v₁ w • v₁ + inner ℝ v₂ w • v₂ := (hcr.2.2.2 w).mp hw3
    have hw1 : inner ℝ v₁ w = inner ℝ x v₁ := by
      dsimp [w]; rw [inner_sub_right, real_inner_smul_right, h13, real_inner_comm v₁ x]; ring
    have hw2 : inner ℝ v₂ w = inner ℝ x v₂ := by
      dsimp [w]; rw [inner_sub_right, real_inner_smul_right, h23, real_inner_comm v₂ x]; ring
    rw [hw1, hw2] at hwd
    have hx : x = w + inner ℝ x v₃ • v₃ := by dsimp [w]; abel
    conv_lhs => rw [hx, hwd]
  let f : ℝ³ →ₗ[ℝ] ℝ³ :=
    { toFun := fun x ↦ toLp 2 ![inner ℝ x v₁, inner ℝ x v₂, inner ℝ x v₃]
      map_add' := fun x y ↦ by ext k; fin_cases k <;> simp [inner_add_left]
      map_smul' := fun c x ↦ by ext k; fin_cases k <;> simp [real_inner_smul_left] }
  let g : ℝ³ →ₗ[ℝ] ℝ³ :=
    { toFun := fun y ↦ y 0 • v₁ + y 1 • v₂ + y 2 • v₃
      map_add' := fun x y ↦ by simp only [PiLp.add_apply, add_smul]; abel
      map_smul' := fun c x ↦ by
        simp only [PiLp.smul_apply, smul_eq_mul, mul_smul, smul_add, RingHom.id_apply] }
  have hfg : ∀ y : ℝ³, f (g y) = y := fun y ↦ by
    ext k; fin_cases k <;>
      simp [f, g, inner_add_left, real_inner_smul_left, hv₁, hv₂, hv₃,
        h12, h21, h13, h31, h23, h32]
  have hgf : ∀ x : ℝ³, g (f x) = x := fun x ↦ by
    change inner ℝ x v₁ • v₁ + inner ℝ x v₂ • v₂ + inner ℝ x v₃ • v₃ = x
    exact (hdecomp x).symm
  have hnorm : ∀ x : ℝ³, ‖f x‖ = ‖x‖ := fun x ↦ by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [EuclideanSpace.real_norm_sq_eq (f x), Fin.sum_univ_three]
    conv_rhs => rw [hdecomp x, ← real_inner_self_eq_norm_sq]
    simp only [f, LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
      Matrix.cons_val_succ, inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, hv₁_self, hv₂_self, hv₃_self, h12, h21, h13, h31, h23, h32]
    ring
  let Q : ℝ³ ≃ₗᵢ[ℝ] ℝ³ :=
    { toLinearEquiv := LinearEquiv.ofLinearMap f g (LinearMap.ext hfg) (LinearMap.ext hgf)
      norm_map' := hnorm }
  have hQ_apply : ∀ x : ℝ³, Q x = toLp 2 ![inner ℝ x v₁, inner ℝ x v₂, inner ℝ x v₃] :=
    fun _ ↦ rfl
  have hQ_lin : ∀ a b c : ℝ, Q (a • v₁ + b • v₂ + c • v₃) = toLp 2 ![a, b, c] := fun a b c ↦ by
    change f (g (toLp 2 ![a, b, c])) = toLp 2 ![a, b, c]
    exact hfg (toLp 2 ![a, b, c])
  have hQ_v3 : Q v₃ = EuclideanSpace.single 2 1 := by
    ext k; fin_cases k <;> simp [hQ_apply, hv₃, h31, h32]
  have hcr31 : ofLp v₃ ⨯₃ ofLp v₁ = ofLp v₂ := rfl
  have hcr23 : ofLp v₂ ⨯₃ ofLp v₃ = ofLp v₁ := (cross_orthonormal_ofLp hv₃ hv₁ h31).1
  have hcr21 : ofLp v₂ ⨯₃ ofLp v₁ = -ofLp v₃ := (cross_orthonormal_ofLp hv₃ hv₁ h31).2
  have hcr12 : ofLp v₁ ⨯₃ ofLp v₂ = ofLp v₃ := by
    rw [← cross_anticomm, hcr21, neg_neg]
  have hcr32 : ofLp v₃ ⨯₃ ofLp v₂ = -ofLp v₁ := by rw [← cross_anticomm, hcr23]
  have hcr13 : ofLp v₁ ⨯₃ ofLp v₃ = -ofLp v₂ := by rw [← cross_anticomm, hcr31]
  have hQ_cross : ∀ u w : ℝ³,
      toLp 2 (ofLp (Q u) ⨯₃ ofLp (Q w)) = Q (toLp 2 (ofLp u ⨯₃ ofLp w)) := fun u w ↦ by
    have hcu : ofLp u ⨯₃ ofLp w =
        (inner ℝ u v₂ * inner ℝ w v₃ - inner ℝ u v₃ * inner ℝ w v₂) • ofLp v₁ +
        (inner ℝ u v₃ * inner ℝ w v₁ - inner ℝ u v₁ * inner ℝ w v₃) • ofLp v₂ +
        (inner ℝ u v₁ * inner ℝ w v₂ - inner ℝ u v₂ * inner ℝ w v₁) • ofLp v₃ := by
      conv_lhs => rw [hdecomp u, hdecomp w]
      simp only [ofLp_add, ofLp_smul, map_add, map_smul, LinearMap.add_apply,
        LinearMap.smul_apply, cross_self, hcr12, hcr13, hcr21, hcr23, hcr31, hcr32,
        smul_zero, add_zero, zero_add, smul_neg]
      ext k; simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]; ring
    have hto : toLp 2 (ofLp u ⨯₃ ofLp w) =
        (inner ℝ u v₂ * inner ℝ w v₃ - inner ℝ u v₃ * inner ℝ w v₂) • v₁ +
        (inner ℝ u v₃ * inner ℝ w v₁ - inner ℝ u v₁ * inner ℝ w v₃) • v₂ +
        (inner ℝ u v₁ * inner ℝ w v₂ - inner ℝ u v₂ * inner ℝ w v₁) • v₃ := by
      ext k; simpa using congrFun hcu k
    rw [hto, hQ_lin]
    ext k; fin_cases k <;> simp [hQ_apply, cross_apply]
  have hQ_e2 : Q e₂ = toLp 2 ![e₁₁, 0, e₃₃] := by
    have he₂_eq : e₂ = e₁₁ • v₁ + (0 : ℝ) • v₂ + e₃₃ • v₃ := by
      dsimp [v₁]
      rw [smul_smul, mul_inv_cancel₀ he₁₁_pos.ne', one_smul, zero_smul, add_zero, sub_add_cancel]
    rw [he₂_eq, hQ_lin]
  exact ⟨he₁₁_pos, he_sq, Q, hQ_cross, hQ_v3, hQ_e2, fun _ ↦ rfl⟩

/-! ### 2. Local Reparametrization of Parallel Distinct Planes to `horizCircleParam` -/

private lemma unitNormal_and_camcDir_congr_of_eventuallyEq {e : ℝ³} {σ₁ σ₂ : ℝ² → ℝ³} {p₀ : ℝ²}
    (hev : σ₁ =ᶠ[𝓝 p₀] σ₂) :
    unitNormal σ₁ p₀ = unitNormal σ₂ p₀ ∧
      dirichletAnisotropicMeanCurvatureDir e σ₁ p₀ =
        dirichletAnisotropicMeanCurvatureDir e σ₂ p₀ := by
  have htan : ∀ i, paramTangent σ₁ p₀ i = paramTangent σ₂ p₀ i := fun i ↦ by
    rw [paramTangent_def, paramTangent_def, hev.fderiv_eq]
  have hν : unitNormal σ₁ p₀ = unitNormal σ₂ p₀ := by
    rw [unitNormal_def, unitNormal_def, normalCross_def, normalCross_def, htan 0, htan 1]
  have hsec : ∀ i j, paramSecondDeriv σ₁ p₀ i j = paramSecondDeriv σ₂ p₀ i j := fun i j ↦ by
    have htev : (fun q ↦ paramTangent σ₁ q j) =ᶠ[𝓝 p₀] fun q ↦ paramTangent σ₂ q j := by
      filter_upwards [hev.eventuallyEq_nhds] with q hq
      rw [paramTangent_def, paramTangent_def, hq.fderiv_eq]
    rw [paramSecondDeriv_def, paramSecondDeriv_def, htev.fderiv_eq]
  have hG : firstFundForm σ₁ p₀ = firstFundForm σ₂ p₀ := by
    ext i j; simp [firstFundForm_apply, htan]
  have hII : secondFundFormMat σ₁ p₀ = secondFundFormMat σ₂ p₀ := by
    ext i j; simp [secondFundFormMat_apply, hsec, hν]
  have hH : meanCurvature σ₁ p₀ = meanCurvature σ₂ p₀ := by
    simp [meanCurvature_def, weingartenMatrix_def, hG, hII]
  exact ⟨hν, by simp only [dirichletAnisotropicMeanCurvatureDir_def, hν, hG, hII, htan, hH]⟩

private lemma smooth_rotated_reparam_local {F : CyclicFoliation} {Q : ℝ³ ≃ₗᵢ[ℝ] ℝ³}
    (hQ : ∀ u w : ℝ³, toLp 2 (ofLp (Q u) ⨯₃ ofLp (Q w)) = Q (toLp 2 (ofLp u ⨯₃ ofLp w)))
    (hQ_pn : ∀ s ∈ F.domain, Q (F.planeNormal s) = EuclideanSpace.single 2 1)
    {J : Set ℝ} {g : ℝ → ℝ} (hJ_open : IsOpen J)
    (hg_maps : Set.MapsTo g J F.domain) (hg_smooth : ContDiffOn ℝ 2 g J)
    (hg_z : ∀ u ∈ J, Q (F.center (g u)) 2 = u) (hg_deriv : ∀ u ∈ J, deriv g u ≠ 0)
    {u₀ : ℝ} (hu₀ : u₀ ∈ J) :
    ∃ α₀ : ℝ, ∀ θ₀ : ℝ, ∃ φ : ℝ² → ℝ²,
      φ (toLp 2 ![u₀, θ₀]) = toLp 2 ![g u₀, θ₀ - α₀] ∧
      ContDiffAt ℝ 2 φ (toLp 2 ![u₀, θ₀]) ∧
      (LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
        (fderiv ℝ φ (toLp 2 ![u₀, θ₀]))).det ≠ 0 ∧
      ((Q ∘ F.param) ∘ φ) =ᶠ[𝓝 (toLp 2 ![u₀, θ₀])]
        horizCircleParam (fun u ↦ Q (F.center (g u)) 0) (fun u ↦ Q (F.center (g u)) 1)
          (fun u ↦ F.radius (g u)) := by
  let u₁ : ℝ → ℝ³ := fun s ↦ Q (F.frame1 s)
  let u₂ : ℝ → ℝ³ := fun s ↦ Q (F.frame2 s)
  have hu₁_norm : ∀ s ∈ F.domain, ‖u₁ s‖ = 1 := fun s hs ↦ by
    dsimp [u₁]; rw [Q.norm_map, F.norm_frame1 s hs]
  have hu₂_norm : ∀ s ∈ F.domain, ‖u₂ s‖ = 1 := fun s hs ↦ by
    dsimp [u₂]; rw [Q.norm_map, F.norm_frame2 s hs]
  have hu₁₂ : ∀ s ∈ F.domain, inner ℝ (u₁ s) (u₂ s) = 0 := fun s hs ↦ by
    dsimp [u₁, u₂]; rw [Q.inner_map_map, F.inner_frame1_frame2 s hs]
  have hu₁_z : ∀ s ∈ F.domain, u₁ s 2 = 0 := fun s hs ↦ by
    have h0 : inner ℝ (u₁ s) (EuclideanSpace.single 2 1) = 0 := by
      rw [← hQ_pn s hs]; dsimp [u₁]; rw [Q.inner_map_map, F.inner_frame1_planeNormal]
    simpa [EuclideanSpace.inner_single_right] using h0
  have hu₁_sq : ∀ s ∈ F.domain, u₁ s 0 ^ 2 + u₁ s 1 ^ 2 = 1 := fun s hs ↦ by
    have hsq : ‖u₁ s‖ ^ 2 = 1 := by rw [hu₁_norm s hs, one_pow]
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, hu₁_z s hs] at hsq; linarith
  have hu₂_eq : ∀ s ∈ F.domain, u₂ s = toLp 2 ![-u₁ s 1, u₁ s 0, 0] := fun s hs ↦ by
    have hcr := (cross_orthonormal_ofLp (hu₁_norm s hs) (hu₂_norm s hs) (hu₁₂ s hs)).1
    have hpn : toLp 2 (ofLp (u₁ s) ⨯₃ ofLp (u₂ s)) = EuclideanSpace.single 2 1 := by
      dsimp [u₁, u₂]; rw [hQ, ← CyclicFoliation.planeNormal_def, hQ_pn s hs]
    have h2 : u₂ s = toLp 2 (ofLp (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) ⨯₃ ofLp (u₁ s)) := by
      rw [← hpn, ofLp_toLp, hcr, toLp_ofLp]
    rw [h2]; ext k; fin_cases k <;> simp [cross_apply]
  let c₀ := u₁ (g u₀) 0; let sn₀ := u₁ (g u₀) 1
  have hc0s0 : c₀ ^ 2 + sn₀ ^ 2 = 1 := hu₁_sq (g u₀) (hg_maps hu₀)
  rcases exists_angle_cos_sin hc0s0 with ⟨α₀, hcosα₀, hsinα₀⟩
  let v : ℝ → ℝ := fun u ↦ c₀ * u₁ (g u) 0 + sn₀ * u₁ (g u) 1
  let w : ℝ → ℝ := fun u ↦ c₀ * u₁ (g u) 1 - sn₀ * u₁ (g u) 0
  let δ : ℝ → ℝ := fun u ↦ Real.arctan (w u / v u)
  have hu₁_sm : ContDiffOn ℝ 2 u₁ F.domain :=
    (Q.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.comp_contDiffOn
      F.smooth_frame1).of_le (by simp)
  have hfg : ∀ j : Fin 3, ContDiffAt ℝ 2 (fun u ↦ u₁ (g u) j) u₀ := fun j ↦
    (((EuclideanSpace.proj j : ℝ³ →L[ℝ] ℝ).contDiff.comp_contDiffOn hu₁_sm).comp
      hg_smooth hg_maps).contDiffAt (hJ_open.mem_nhds hu₀)
  have hv_smooth : ContDiffAt ℝ 2 v u₀ :=
    (contDiffAt_const.mul (hfg 0)).add (contDiffAt_const.mul (hfg 1))
  have hw_smooth : ContDiffAt ℝ 2 w u₀ :=
    (contDiffAt_const.mul (hfg 1)).sub (contDiffAt_const.mul (hfg 0))
  have hv_u0 : v u₀ = 1 := by dsimp only [v, c₀, sn₀]; linear_combination hc0s0
  have hδ_u0 : δ u₀ = 0 := by
    have hw_u0 : w u₀ = 0 := by dsimp only [w, c₀, sn₀]; ring
    simp [δ, hw_u0, hv_u0]
  have hδ_smooth : ContDiffAt ℝ 2 δ u₀ :=
    Real.contDiff_arctan.contDiffAt.comp u₀ (hw_smooth.div hv_smooth (by rw [hv_u0]; norm_num))
  let P₀ : ℝ² →L[ℝ] ℝ := EuclideanSpace.proj 0
  let P₁ : ℝ² →L[ℝ] ℝ := EuclideanSpace.proj 1
  let φ : ℝ² → ℝ² := fun q ↦ toLp 2 ![g (P₀ q), P₁ q - α₀ - δ (P₀ q)]
  have hφ_eq : φ = fun q ↦ g (P₀ q) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
      (P₁ q - α₀ - δ (P₀ q)) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
    funext q; ext i; fin_cases i <;> simp [φ]
  have hg_at : ContDiffAt ℝ 2 g u₀ := hg_smooth.contDiffAt (hJ_open.mem_nhds hu₀)
  have hv_pos_ev : ∀ᶠ u in 𝓝 u₀, 0 < v u :=
    hv_smooth.continuousAt.eventually (isOpen_Ioi.mem_nhds (by rw [hv_u0]; exact zero_lt_one))
  refine ⟨α₀, fun θ₀ ↦ ⟨φ, ?_, ?_, ?_, ?_⟩⟩
  · ext i; fin_cases i <;> simp [φ, P₀, P₁, hδ_u0]
  · let p₀ : ℝ² := toLp 2 ![u₀, θ₀]; have hp0 : P₀ p₀ = u₀ := rfl
    rw [hφ_eq]
    have hgP : ContDiffAt ℝ 2 (fun q ↦ g (P₀ q)) p₀ := (hp0 ▸ hg_at).comp p₀ P₀.contDiff.contDiffAt
    have hδP : ContDiffAt ℝ 2 (fun q ↦ δ (P₀ q)) p₀ :=
      (hp0 ▸ hδ_smooth).comp p₀ P₀.contDiff.contDiffAt
    exact (hgP.smul contDiffAt_const).add
      (((P₁.contDiff.contDiffAt.sub contDiffAt_const).sub hδP).smul contDiffAt_const)
  · let p₀ : ℝ² := toLp 2 ![u₀, θ₀]; have hp0 : P₀ p₀ = u₀ := rfl
    let L : ℝ² →L[ℝ] ℝ² :=
      (deriv g u₀ • P₀).smulRight (EuclideanSpace.single 0 1) +
        (P₁ - deriv δ u₀ • P₀).smulRight (EuclideanSpace.single 1 1)
    have hdg : HasFDerivAt (fun q ↦ g (P₀ q)) (deriv g u₀ • P₀) p₀ :=
      ((hp0 ▸ (hg_at.differentiableAt (by norm_num)).hasDerivAt).hasFDerivAt.comp p₀
        P₀.hasFDerivAt).congr_fderiv (by ext x; simp [hp0, mul_comm])
    have hdδ : HasFDerivAt (fun q ↦ δ (P₀ q)) (deriv δ u₀ • P₀) p₀ :=
      ((hp0 ▸ (hδ_smooth.differentiableAt (by norm_num)).hasDerivAt).hasFDerivAt.comp p₀
        P₀.hasFDerivAt).congr_fderiv (by ext x; simp [hp0, mul_comm])
    have h2 : HasFDerivAt (fun q ↦ P₁ q - α₀ - δ (P₀ q)) (P₁ - deriv δ u₀ • P₀) p₀ :=
      ((P₁.hasFDerivAt.sub (hasFDerivAt_const α₀ p₀)).sub hdδ).congr_fderiv (by ext x; simp)
    have hφ_fd : HasFDerivAt φ L p₀ := by rw [hφ_eq]; exact (hdg.smul_const _).add (h2.smul_const _)
    rw [hφ_fd.fderiv, Matrix.det_fin_two]
    have hM : ∀ i j : Fin 2, LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis (L : ℝ² →ₗ[ℝ] ℝ²) i j =
        (L (EuclideanSpace.single j 1)) i := fun i j ↦ by
      simp [LinearMap.toMatrix_apply, EuclideanSpace.basisFun_apply]
    rw [hM 0 0, hM 1 1, hM 0 1, hM 1 0]
    have h00 : L (EuclideanSpace.single 0 1) 0 = deriv g u₀ := by simp [L, P₀, P₁]
    have h01 : L (EuclideanSpace.single 1 1) 0 = 0 := by simp [L, P₀, P₁]
    have h11 : L (EuclideanSpace.single 1 1) 1 = 1 := by simp [L, P₀, P₁]
    rw [h00, h01, h11, mul_one, zero_mul, sub_zero]; exact hg_deriv u₀ hu₀
  · let p₀ : ℝ² := toLp 2 ![u₀, θ₀]; have hp0 : P₀ p₀ = u₀ := rfl
    filter_upwards [P₀.continuous.continuousAt.eventually (hp0 ▸ hJ_open.mem_nhds hu₀),
      P₀.continuous.continuousAt.eventually (hp0 ▸ hv_pos_ev)] with q hqJ hqv
    have hq0J : q 0 ∈ J := hqJ; have hqv' : 0 < v (q 0) := hqv
    have hu_dom : g (q 0) ∈ F.domain := hg_maps hq0J
    have hvw_sq : v (q 0) ^ 2 + w (q 0) ^ 2 = 1 := by
      dsimp only [v, w]
      linear_combination (u₁ (g (q 0)) 0 ^ 2 + u₁ (g (q 0)) 1 ^ 2) * hc0s0 +
        hu₁_sq (g (q 0)) hu_dom
    have hsqrt : Real.sqrt (1 + (w (q 0) / v (q 0)) ^ 2) = (v (q 0))⁻¹ := by
      rw [show 1 + (w (q 0) / v (q 0)) ^ 2 = (v (q 0))⁻¹ ^ 2 by
          rw [div_pow, inv_pow]; field_simp [hqv'.ne']; linarith [hvw_sq],
        Real.sqrt_sq (inv_nonneg.mpr hqv'.le)]
    have hcosδ : Real.cos (δ (q 0)) = v (q 0) := by rw [Real.cos_arctan, hsqrt, one_div, inv_inv]
    have hsinδ : Real.sin (δ (q 0)) = w (q 0) := by
      rw [Real.sin_arctan, hsqrt, div_inv_eq_mul, div_mul_cancel₀ _ hqv'.ne']
    have hcos_sum : Real.cos (α₀ + δ (q 0)) = u₁ (g (q 0)) 0 := by
      rw [Real.cos_add, hcosα₀, hsinα₀, hcosδ, hsinδ]
      dsimp only [v, w]; linear_combination u₁ (g (q 0)) 0 * hc0s0
    have hsin_sum : Real.sin (α₀ + δ (q 0)) = u₁ (g (q 0)) 1 := by
      rw [Real.sin_add, hcosα₀, hsinα₀, hcosδ, hsinδ]
      dsimp only [v, w]; linear_combination u₁ (g (q 0)) 1 * hc0s0
    have hφ0 : φ q 0 = g (q 0) := rfl; have hφ1 : φ q 1 = q 1 - α₀ - δ (q 0) := rfl
    have hQparam : Q (F.param (φ q)) =
        Q (F.center (g (q 0))) + F.radius (g (q 0)) •
          (Real.cos (q 1 - (α₀ + δ (q 0))) • u₁ (g (q 0)) +
            Real.sin (q 1 - (α₀ + δ (q 0))) • u₂ (g (q 0))) := by
      rw [CyclicFoliation.param_apply, map_add, map_smul, map_add, map_smul, map_smul, hφ0, hφ1,
        sub_sub]
    let Hq := horizCircleParam (fun u ↦ Q (F.center (g u)) 0) (fun u ↦ Q (F.center (g u)) 1)
      (fun u ↦ F.radius (g u)) q
    ext k; fin_cases k
    · change Q (F.param (φ q)) 0 = Hq 0
      rw [hQparam, show Hq 0 = _ from horizCircleParam_apply_zero _ _ _ _,
        PiLp.add_apply, PiLp.smul_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply,
        smul_eq_mul, smul_eq_mul, smul_eq_mul, hu₂_eq (g (q 0)) hu_dom]
      simp only [Matrix.cons_val_zero]; rw [← hcos_sum, ← hsin_sum]
      have hadd := Real.cos_add (q 1 - (α₀ + δ (q 0))) (α₀ + δ (q 0)); rw [sub_add_cancel] at hadd
      rw [hadd]; ring
    · change Q (F.param (φ q)) 1 = Hq 1
      rw [hQparam, show Hq 1 = _ from horizCircleParam_apply_one _ _ _ _,
        PiLp.add_apply, PiLp.smul_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply,
        smul_eq_mul, smul_eq_mul, smul_eq_mul, hu₂_eq (g (q 0)) hu_dom]
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero]; rw [← hcos_sum, ← hsin_sum]
      have hadd := Real.sin_add (q 1 - (α₀ + δ (q 0))) (α₀ + δ (q 0)); rw [sub_add_cancel] at hadd
      rw [hadd]; ring
    · change Q (F.param (φ q)) 2 = Hq 2
      rw [hQparam, show Hq 2 = _ from horizCircleParam_apply_two _ _ _ _,
        PiLp.add_apply, PiLp.smul_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply,
        smul_eq_mul, smul_eq_mul, smul_eq_mul, hu₁_z (g (q 0)) hu_dom, hu₂_eq (g (q 0)) hu_dom]
      simp [hg_z (q 0) hq0J]

/-- **Local reduction of parallel distinct-plane foliations to `horizCircleParam`.**
Given a `CyclicFoliation` with parallel distinct planes, constant Dirichlet anisotropic mean
curvature `Λ`, and non-vertical constant plane normal `v₃` (`|⟪e₂, v₃⟫| < 1`), there exist an
open nonempty preconnected interval `J ⊆ ℝ` and `C²` functions `a, b, r : ℝ → ℝ` with `r > 0` on
`J` such that `horizCircleParam a b r` has directional Dirichlet anisotropic mean curvature `Λ`
along `e = (√(1 - e₃₃²), 0, e₃₃)` (where `e₃₃ = ⟪e₂, v₃⟫`) on the nonempty open non-vertical locus
of every slice `t ∈ J`. -/
theorem parallel_distinct_reparam_to_horizCircleParam {F : CyclicFoliation} {Λ : ℝ}
    (hpar : F.HasParallelPlanes) (hdist : F.HasDistinctPlanes) (hcamc : F.IsDirichletCAMC Λ)
    {s₀ : ℝ} (hs₀ : s₀ ∈ F.domain)
    (hne : |inner ℝ (EuclideanSpace.single 2 1) (F.planeNormal s₀)| < 1) :
    let e₃₃ := inner ℝ (EuclideanSpace.single 2 1) (F.planeNormal s₀)
    let e₁₁ := Real.sqrt (1 - e₃₃ ^ 2)
    let e : ℝ³ := toLp 2 ![e₁₁, 0, e₃₃]
    0 < e₁₁ ∧ e₁₁ ^ 2 + e₃₃ ^ 2 = 1 ∧
    ∃ (J : Set ℝ) (a b r : ℝ → ℝ),
      IsOpen J ∧ J.Nonempty ∧ IsPreconnected J ∧
      ContDiffOn ℝ 2 a J ∧ ContDiffOn ℝ 2 b J ∧ ContDiffOn ℝ 2 r J ∧
      (∀ t ∈ J, 0 < r t) ∧
      (∀ t ∈ J, ∃ θ : ℝ,
        inner ℝ (unitNormal (horizCircleParam a b r) (toLp 2 ![t, θ])) e ≠ 0) ∧
      (∀ t ∈ J, ∀ θ : ℝ,
        inner ℝ (unitNormal (horizCircleParam a b r) (toLp 2 ![t, θ])) e ≠ 0 →
          dirichletAnisotropicMeanCurvatureDir e (horizCircleParam a b r) (toLp 2 ![t, θ]) =
            Λ) := by
  intro e₃₃ e₁₁ e
  rcases exists_frame_isometry (F.norm_planeNormal hs₀) hne with
    ⟨he₁₁_pos, he_sq, Q, hQ_cross, hQ_v3, hQ_e2, hQ_two⟩
  have hQ_pn : ∀ s ∈ F.domain, Q (F.planeNormal s) = EuclideanSpace.single 2 1 := fun s hs ↦ by
    rw [F.hasParallelPlanes_iff_planeNormal_eq.mp hpar s hs s₀ hs₀, hQ_v3]
  rcases F.exists_deriv_inner_center_ne_zero hpar hdist hs₀ with ⟨s₁, hs₁, hz_deriv⟩
  let z : ℝ → ℝ := fun t ↦ inner ℝ (F.planeNormal s₀) (F.center t)
  have hz_eq : ∀ t : ℝ, Q (F.center t) 2 = z t := fun t ↦ by
    rw [hQ_two, real_inner_comm]
  have hz_smooth : ContDiffOn ℝ ⊤ z F.domain :=
    (innerSL ℝ (F.planeNormal s₀)).contDiff.comp_contDiffOn F.smooth_center
  have hz_at : ContDiffAt ℝ ⊤ z s₁ := hz_smooth.contDiffAt (F.isOpen_domain.mem_nhds hs₁)
  have hzd : HasStrictDerivAt z (deriv z s₁) s₁ :=
    hz_at.hasStrictDerivAt (hz_at.differentiableAt (by simp)).hasDerivAt (by simp)
  have hfd := hzd.hasStrictFDerivAt_equiv hz_deriv
  let loc := hfd.toOpenPartialHomeomorph z
  have hsrc : s₁ ∈ loc.source := hfd.mem_toOpenPartialHomeomorph_source
  have hloc_symm_zs : loc.symm (z s₁) = s₁ := loc.left_inv hsrc
  have hloc_smooth : ContDiffAt ℝ ⊤ loc.symm (z s₁) :=
    loc.contDiffAt_symm_deriv hz_deriv (loc.mapsTo hsrc)
      (by rw [hloc_symm_zs]; exact hzd.hasDerivAt) (by rw [hloc_symm_zs]; exact hz_at)
  have hloc_ev_c2 : ∀ᶠ u in 𝓝 (z s₁), ContDiffAt ℝ 2 loc.symm u :=
    (hloc_smooth.of_le (by simp : (2 : ℕ∞ω) ≤ ⊤)).eventually (by simp)
  have hloc_ev_tgt : ∀ᶠ u in 𝓝 (z s₁), u ∈ loc.target :=
    loc.open_target.mem_nhds (loc.mapsTo hsrc)
  have hloc_ev_dom : ∀ᶠ u in 𝓝 (z s₁), loc.symm u ∈ F.domain :=
    hloc_smooth.continuousAt.eventually
      (by rw [hloc_symm_zs]; exact F.isOpen_domain.mem_nhds hs₁)
  have hloc_deriv_ne : deriv loc.symm (z s₁) ≠ 0 := fun h0 ↦ by
    have hcomp : (z ∘ loc.symm) =ᶠ[𝓝 (z s₁)] id :=
      hloc_ev_tgt.mono fun u hu ↦ loc.right_inv hu
    have hd1 : deriv (z ∘ loc.symm) (z s₁) = 1 := by rw [hcomp.deriv_eq, deriv_id]
    rw [deriv_comp (z s₁) (by rw [hloc_symm_zs]; exact hz_at.differentiableAt (by simp))
      (hloc_smooth.differentiableAt (by simp)), h0, mul_zero] at hd1
    norm_num at hd1
  have hloc_ev_deriv : ∀ᶠ u in 𝓝 (z s₁), deriv loc.symm u ≠ 0 := by
    have hcont : ContinuousAt (deriv loc.symm) (z s₁) :=
      ((hloc_smooth.of_le (by simp : (2 : ℕ∞ω) ≤ ⊤)).derivWithin (m := 1) (by norm_num)
        ).continuousAt
    exact hcont.eventually (isOpen_ne.mem_nhds hloc_deriv_ne)
  have hall_ev : ∀ᶠ u in 𝓝 (z s₁),
      u ∈ loc.target ∧ loc.symm u ∈ F.domain ∧ ContDiffAt ℝ 2 loc.symm u ∧ deriv loc.symm u ≠ 0 :=
    hloc_ev_tgt.and (hloc_ev_dom.and (hloc_ev_c2.and hloc_ev_deriv))
  rcases Metric.eventually_nhds_iff.mp hall_ev with ⟨δ, hδ_pos, hball⟩
  let J : Set ℝ := Metric.ball (z s₁) δ
  have hJ_open : IsOpen J := Metric.isOpen_ball
  have hJ_ne : J.Nonempty := ⟨z s₁, Metric.mem_ball_self hδ_pos⟩
  have hJ_conn : IsPreconnected J := (convex_ball (z s₁) δ).isPreconnected
  have hg_maps : Set.MapsTo loc.symm J F.domain := fun u hu ↦ (hball hu).2.1
  have hg_smooth : ContDiffOn ℝ 2 loc.symm J := fun u hu ↦ (hball hu).2.2.1.contDiffWithinAt
  have hg_z : ∀ u ∈ J, Q (F.center (loc.symm u)) 2 = u := fun u hu ↦ by
    rw [hz_eq]; exact loc.right_inv (hball hu).1
  have hg_deriv : ∀ u ∈ J, deriv loc.symm u ≠ 0 := fun u hu ↦ (hball hu).2.2.2
  let a : ℝ → ℝ := fun u ↦ Q (F.center (loc.symm u)) 0
  let b : ℝ → ℝ := fun u ↦ Q (F.center (loc.symm u)) 1
  let r : ℝ → ℝ := fun u ↦ F.radius (loc.symm u)
  have hQc : ContDiffOn ℝ 2 (fun s ↦ Q (F.center s)) F.domain :=
    (Q.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.comp_contDiffOn
      F.smooth_center).of_le (by simp)
  have ha : ContDiffOn ℝ 2 a J :=
    ((EuclideanSpace.proj (0 : Fin 3) : ℝ³ →L[ℝ] ℝ).contDiff.comp_contDiffOn hQc).comp
      hg_smooth hg_maps
  have hb : ContDiffOn ℝ 2 b J :=
    ((EuclideanSpace.proj (1 : Fin 3) : ℝ³ →L[ℝ] ℝ).contDiff.comp_contDiffOn hQc).comp
      hg_smooth hg_maps
  have hr : ContDiffOn ℝ 2 r J := (F.smooth_radius.of_le (by simp)).comp hg_smooth hg_maps
  have hr_pos : ∀ u ∈ J, 0 < r u := fun u hu ↦ F.radius_pos (loc.symm u) (hg_maps hu)
  have htransfer : ∀ u ∈ J, ∃ α₀ : ℝ, ∀ θ : ℝ,
      (inner ℝ (unitNormal (horizCircleParam a b r) (toLp 2 ![u, θ])) e ≠ 0 ↔
        unitNormal F.param (toLp 2 ![loc.symm u, θ - α₀]) 2 ≠ 0) ∧
      dirichletAnisotropicMeanCurvatureDir e (horizCircleParam a b r) (toLp 2 ![u, θ]) =
        dirichletAnisotropicMeanCurvature F.param (toLp 2 ![loc.symm u, θ - α₀]) := by
    intro u hu
    rcases smooth_rotated_reparam_local hQ_cross hQ_pn hJ_open hg_maps hg_smooth hg_z hg_deriv hu
      with ⟨α₀, hloc⟩
    refine ⟨α₀, fun θ ↦ ?_⟩
    rcases hloc θ with ⟨φ, hφ_val, hφ_sm, hdet, hev⟩
    have hF_sm : ContDiffAt ℝ 2 F.param (φ (toLp 2 ![u, θ])) := by
      rw [hφ_val]; exact (F.contDiffAt_param (hg_maps hu) _).of_le (by simp)
    have hQF_sm : ContDiffAt ℝ 2 (Q ∘ F.param) (φ (toLp 2 ![u, θ])) :=
      Q.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.contDiffAt.comp _ hF_sm
    rcases unitNormal_and_camcDir_congr_of_eventuallyEq (e := e) hev.symm with ⟨hν_eq, hΛ_eq⟩
    have hQ_e2' : Q (EuclideanSpace.single 2 1) = e := hQ_e2
    refine ⟨?_, ?_⟩
    · rw [hν_eq]
      have hcomp_inner :
          inner ℝ (unitNormal ((Q ∘ F.param) ∘ φ) (toLp 2 ![u, θ])) e ≠ 0 ↔
            inner ℝ (unitNormal (Q ∘ F.param) (φ (toLp 2 ![u, θ]))) e ≠ 0 := by
        rcases lt_or_gt_of_ne hdet with hneg | hpos
        · rw [unitNormal_comp_of_det_neg (hQF_sm.differentiableAt (by norm_num))
            (hφ_sm.differentiableAt (by norm_num)) hneg, inner_neg_left, neg_ne_zero]
        · rw [unitNormal_comp_of_det_pos (hQF_sm.differentiableAt (by norm_num))
            (hφ_sm.differentiableAt (by norm_num)) hpos]
      rw [hcomp_inner, unitNormal_comp_isometry Q hQ_cross, ← hQ_e2', Q.inner_map_map, hφ_val,
        EuclideanSpace.inner_single_right]
      simp
    · rw [hΛ_eq, dirichletAnisotropicMeanCurvatureDir_comp_reparam hQF_sm hφ_sm hdet, hφ_val,
        ← hQ_e2', dirichletAnisotropicMeanCurvatureDir_comp_isometry Q hQ_cross,
        dirichletAnisotropicMeanCurvature_def]
  rw [CyclicFoliation.isDirichletCAMC_iff] at hcamc
  refine ⟨he₁₁_pos, he_sq, J, a, b, r, hJ_open, hJ_ne, hJ_conn, ha, hb, hr, hr_pos, ?_, ?_⟩
  · intro u hu
    rcases htransfer u hu with ⟨α₀, htr⟩
    rcases hcamc.1 (loc.symm u) (hg_maps hu) with ⟨θ₁, hν₁⟩
    refine ⟨θ₁ + α₀, (htr (θ₁ + α₀)).1.mpr ?_⟩
    simpa [add_sub_cancel_right] using hν₁
  · intro u hu θ hν
    rcases htransfer u hu with ⟨α₀, htr⟩
    rw [(htr θ).2]
    exact hcamc.2 (loc.symm u) (hg_maps hu) (θ - α₀) ((htr θ).1.mp hν)

/-! ### 3. Universal Complex Polynomial Lift of `horizCircleParam_camc_h2_poly` -/

private noncomputable def h2Expr (r rp rpp ap app bp bpp e₁₁ e₃₃ Λ θ : ℝ) : ℝ :=
  let c := Real.cos θ
  let sn := Real.sin θ
  let q := rp + ap * c + bp * sn
  let W := 1 + q ^ 2
  let νe₁ := -e₁₁ * c + e₃₃ * q
  let G00 := (ap + rp * c) ^ 2 + (bp + rp * sn) ^ 2 + 1
  let G01₁ := -ap * sn + bp * c
  let z0 := e₁₁ * (ap + rp * c) + e₃₃
  let z1₁ := -e₁₁ * sn
  let W0 := z0 - G01₁ * z1₁
  let W1 := -G01₁ * z0 + G00 * z1₁
  let H00 := rpp + app * c + bpp * sn
  Λ * r * νe₁ ^ 3 * (W - νe₁ ^ 2) - 2 * (-r * W0 ^ 2 * H00 + W1 ^ 2) -
    2 * νe₁ ^ 2 * (-r * z1₁ ^ 2 * H00 + z0 ^ 2)

private noncomputable def h2LiftPoly (r rp rpp ap app bp bpp e₁₁ e₃₃ Λ : ℝ) : Polynomial ℂ :=
  let qP := C (rp : ℂ) * X + C (ap : ℂ) * cosPoly + C (bp : ℂ) * sinPoly
  let WP := X ^ 2 + qP ^ 2
  let νP := C (-e₁₁ : ℂ) * cosPoly + C (e₃₃ : ℂ) * qP
  let G00P := C ((ap ^ 2 + bp ^ 2 + rp ^ 2 + 1 : ℝ) : ℂ) * X +
    C ((2 * rp * ap : ℝ) : ℂ) * cosPoly + C ((2 * rp * bp : ℝ) : ℂ) * sinPoly
  let G01P := C (-ap : ℂ) * sinPoly + C (bp : ℂ) * cosPoly
  let z0P := C ((e₁₁ * ap + e₃₃ : ℝ) : ℂ) * X + C ((e₁₁ * rp : ℝ) : ℂ) * cosPoly
  let z1P := C (-e₁₁ : ℂ) * sinPoly
  let W0P := X * z0P - G01P * z1P
  let W1P := -G01P * z0P + G00P * z1P
  let H00P := C (rpp : ℂ) * X + C (app : ℂ) * cosPoly + C (bpp : ℂ) * sinPoly
  C ((Λ * r : ℝ) : ℂ) * νP ^ 3 * (WP - νP ^ 2) -
    C (2 : ℂ) * (C ((-r : ℝ) : ℂ) * W0P ^ 2 * H00P + X * W1P ^ 2) -
    C (2 : ℂ) * νP ^ 2 * (C ((-r : ℝ) : ℂ) * z1P ^ 2 * H00P + X * z0P ^ 2)

private lemma eval_exp_h2LiftPoly_aux {z Λ r W νe₁ W0 W1 H00 z0 z1₁ : ℂ} :
    Λ * r * (z * νe₁) ^ 3 * (z ^ 2 * W - (z * νe₁) ^ 2) -
      2 * (-r * (z ^ 2 * W0) ^ 2 * (z * H00) + z * (z ^ 2 * W1) ^ 2) -
      2 * (z * νe₁) ^ 2 * (-r * (z * z1₁) ^ 2 * (z * H00) + z * (z * z0) ^ 2) =
      z ^ 5 * (Λ * r * νe₁ ^ 3 * (W - νe₁ ^ 2) - 2 * (-r * W0 ^ 2 * H00 + W1 ^ 2) -
        2 * νe₁ ^ 2 * (-r * z1₁ ^ 2 * H00 + z0 ^ 2)) := by ring

private lemma eval_h2LiftPoly_struct (z cΛr c2 cmr : ℂ)
    (νP WP W0P W1P H00P z0P z1P : Polynomial ℂ) :
    (C cΛr * νP ^ 3 * (WP - νP ^ 2) - C c2 * (C cmr * W0P ^ 2 * H00P + X * W1P ^ 2) -
      C c2 * νP ^ 2 * (C cmr * z1P ^ 2 * H00P + X * z0P ^ 2)).eval z =
      cΛr * (νP.eval z) ^ 3 * (WP.eval z - (νP.eval z) ^ 2) -
        c2 * (cmr * (W0P.eval z) ^ 2 * H00P.eval z + z * (W1P.eval z) ^ 2) -
        c2 * (νP.eval z) ^ 2 *
          (cmr * (z1P.eval z) ^ 2 * H00P.eval z + z * (z0P.eval z) ^ 2) := by
  simp only [eval_sub, eval_add, eval_mul, eval_pow, eval_C, eval_X]

private lemma eval_exp_h2LiftPoly (r rp rpp ap app bp bpp e₁₁ e₃₃ Λ θ : ℝ) :
    (h2LiftPoly r rp rpp ap app bp bpp e₁₁ e₃₃ Λ).eval (Complex.exp (θ * Complex.I)) =
      Complex.exp (θ * Complex.I) ^ 5 * (h2Expr r rp rpp ap app bp bpp e₁₁ e₃₃ Λ θ : ℂ) := by
  set z : ℂ := Complex.exp (θ * Complex.I)
  have hcos : cosPoly.eval z = z * (Real.cos θ : ℂ) := eval_exp_cosPoly θ
  have hsin : sinPoly.eval z = z * (Real.sin θ : ℂ) := eval_exp_sinPoly θ
  have hcs : (Real.cos θ : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq θ
  set c : ℂ := (Real.cos θ : ℂ)
  set sn : ℂ := (Real.sin θ : ℂ)
  have hq : (C (rp : ℂ) * X + C (ap : ℂ) * cosPoly + C (bp : ℂ) * sinPoly).eval z =
      z * ((rp : ℂ) + (ap : ℂ) * c + (bp : ℂ) * sn) := by
    simp only [eval_add, eval_mul, eval_C, eval_X, hcos, hsin]; ring
  have hW : (X ^ 2 + (C (rp : ℂ) * X + C (ap : ℂ) * cosPoly + C (bp : ℂ) * sinPoly) ^ 2).eval z =
      z ^ 2 * (1 + ((rp : ℂ) + (ap : ℂ) * c + (bp : ℂ) * sn) ^ 2) := by
    simp only [eval_add, eval_pow, eval_X, hq]; ring
  have hν : (C (-e₁₁ : ℂ) * cosPoly + C (e₃₃ : ℂ) *
      (C (rp : ℂ) * X + C (ap : ℂ) * cosPoly + C (bp : ℂ) * sinPoly)).eval z =
      z * (-(e₁₁ : ℂ) * c + (e₃₃ : ℂ) * ((rp : ℂ) + (ap : ℂ) * c + (bp : ℂ) * sn)) := by
    simp only [eval_add, eval_mul, eval_C, hcos, hq]; ring
  have hG00 : (C ((ap ^ 2 + bp ^ 2 + rp ^ 2 + 1 : ℝ) : ℂ) * X +
      C ((2 * rp * ap : ℝ) : ℂ) * cosPoly + C ((2 * rp * bp : ℝ) : ℂ) * sinPoly).eval z =
      z * (((ap : ℂ) + (rp : ℂ) * c) ^ 2 + ((bp : ℂ) + (rp : ℂ) * sn) ^ 2 + 1) := by
    simp only [eval_add, eval_mul, eval_C, eval_X, hcos, hsin, Complex.ofReal_add,
      Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_ofNat, Complex.ofReal_one]
    linear_combination -z * (rp : ℂ) ^ 2 * hcs
  have hG01 : (C (-ap : ℂ) * sinPoly + C (bp : ℂ) * cosPoly).eval z =
      z * (-(ap : ℂ) * sn + (bp : ℂ) * c) := by
    simp only [eval_add, eval_mul, eval_C, hcos, hsin]; ring
  have hz0 : (C ((e₁₁ * ap + e₃₃ : ℝ) : ℂ) * X + C ((e₁₁ * rp : ℝ) : ℂ) * cosPoly).eval z =
      z * ((e₁₁ : ℂ) * ((ap : ℂ) + (rp : ℂ) * c) + (e₃₃ : ℂ)) := by
    simp only [eval_add, eval_mul, eval_C, eval_X, hcos, Complex.ofReal_add,
      Complex.ofReal_mul]; ring
  have hz1 : (C (-e₁₁ : ℂ) * sinPoly).eval z = z * (-(e₁₁ : ℂ) * sn) := by
    simp only [eval_mul, eval_C, hsin]; ring
  have hH00 : (C (rpp : ℂ) * X + C (app : ℂ) * cosPoly + C (bpp : ℂ) * sinPoly).eval z =
      z * ((rpp : ℂ) + (app : ℂ) * c + (bpp : ℂ) * sn) := by
    simp only [eval_add, eval_mul, eval_C, eval_X, hcos, hsin]; ring
  have hW0 : (X * (C ((e₁₁ * ap + e₃₃ : ℝ) : ℂ) * X + C ((e₁₁ * rp : ℝ) : ℂ) * cosPoly) -
      (C (-ap : ℂ) * sinPoly + C (bp : ℂ) * cosPoly) * (C (-e₁₁ : ℂ) * sinPoly)).eval z =
      z ^ 2 * ((e₁₁ : ℂ) * ((ap : ℂ) + (rp : ℂ) * c) + (e₃₃ : ℂ) -
        (-(ap : ℂ) * sn + (bp : ℂ) * c) * (-(e₁₁ : ℂ) * sn)) := by
    simp only [eval_sub, eval_mul, eval_X, hz0, hG01, hz1]; ring
  have hW1 : (-(C (-ap : ℂ) * sinPoly + C (bp : ℂ) * cosPoly) *
        (C ((e₁₁ * ap + e₃₃ : ℝ) : ℂ) * X + C ((e₁₁ * rp : ℝ) : ℂ) * cosPoly) +
      (C ((ap ^ 2 + bp ^ 2 + rp ^ 2 + 1 : ℝ) : ℂ) * X +
        C ((2 * rp * ap : ℝ) : ℂ) * cosPoly + C ((2 * rp * bp : ℝ) : ℂ) * sinPoly) *
        (C (-e₁₁ : ℂ) * sinPoly)).eval z =
      z ^ 2 * (-(-(ap : ℂ) * sn + (bp : ℂ) * c) *
          ((e₁₁ : ℂ) * ((ap : ℂ) + (rp : ℂ) * c) + (e₃₃ : ℂ)) +
        (((ap : ℂ) + (rp : ℂ) * c) ^ 2 + ((bp : ℂ) + (rp : ℂ) * sn) ^ 2 + 1) *
          (-(e₁₁ : ℂ) * sn)) := by
    simp only [eval_add, eval_mul, eval_neg, hG01, hz0, hG00, hz1]; ring
  dsimp only [h2LiftPoly, h2Expr]
  rw [eval_h2LiftPoly_struct, hW, hν, hW0, hW1, hH00, hz1, hz0]
  simp only [Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_pow,
    Complex.ofReal_neg, Complex.ofReal_ofNat, Complex.ofReal_one]
  exact eval_exp_h2LiftPoly_aux

private lemma unitNormal_horizCircleParam_inner_ne_zero_iff {a b r : ℝ → ℝ} {s e₁₁ e₃₃ : ℝ}
    (ha : DifferentiableAt ℝ a s) (hb : DifferentiableAt ℝ b s) (hr : DifferentiableAt ℝ r s)
    (hr_pos : 0 < r s) (θ : ℝ) :
    inner ℝ (unitNormal (horizCircleParam a b r) (toLp 2 ![s, θ])) (toLp 2 ![e₁₁, 0, e₃₃]) ≠ 0 ↔
      -e₁₁ * Real.cos θ + e₃₃ * (deriv r s + deriv a s * Real.cos θ + deriv b s * Real.sin θ) ≠
        0 := by
  have hnc := normalCross_horizCircleParam_ne_zero ha hb hr hr_pos.ne' θ
  have hnorm_inv : ‖normalCross (horizCircleParam a b r) (toLp 2 ![s, θ])‖⁻¹ ≠ 0 :=
    inv_ne_zero (norm_ne_zero_iff.mpr hnc)
  have hNe : inner ℝ (normalCross (horizCircleParam a b r) (toLp 2 ![s, θ]))
      (toLp 2 ![e₁₁, 0, e₃₃]) =
      r s * (-e₁₁ * Real.cos θ +
        e₃₃ * (deriv r s + deriv a s * Real.cos θ + deriv b s * Real.sin θ)) := by
    rw [normalCross_horizCircleParam ha hb hr θ, PiLp.inner_apply, Fin.sum_univ_three]
    simp only [RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
      Matrix.cons_val_succ]
    ring
  rw [unitNormal_def, real_inner_smul_left, hNe, mul_ne_zero_iff, and_iff_right hnorm_inv,
    mul_ne_zero_iff, and_iff_right hr_pos.ne']

private lemma h2LiftPoly_eq_zero_at {a b r : ℝ → ℝ} {s e₁₁ e₃₃ Λ : ℝ}
    (ha : ContDiffAt ℝ 2 a s) (hb : ContDiffAt ℝ 2 b s) (hr : ContDiffAt ℝ 2 r s)
    (hr_pos : 0 < r s) (he : e₁₁ ^ 2 + e₃₃ ^ 2 = 1)
    (hnonvert : ∃ θ : ℝ,
      inner ℝ (unitNormal (horizCircleParam a b r) (toLp 2 ![s, θ]))
        (toLp 2 ![e₁₁, 0, e₃₃]) ≠ 0)
    (hcamc : ∀ θ : ℝ,
      inner ℝ (unitNormal (horizCircleParam a b r) (toLp 2 ![s, θ]))
        (toLp 2 ![e₁₁, 0, e₃₃]) ≠ 0 →
        dirichletAnisotropicMeanCurvatureDir (toLp 2 ![e₁₁, 0, e₃₃])
          (horizCircleParam a b r) (toLp 2 ![s, θ]) = Λ) :
    h2LiftPoly (r s) (deriv r s) (deriv (deriv r) s) (deriv a s) (deriv (deriv a) s)
      (deriv b s) (deriv (deriv b) s) e₁₁ e₃₃ Λ = 0 := by
  have had := ha.differentiableAt (by norm_num)
  have hbd := hb.differentiableAt (by norm_num)
  have hrd := hr.differentiableAt (by norm_num)
  let g : ℝ → ℝ := fun θ ↦
    -e₁₁ * Real.cos θ + e₃₃ * (deriv r s + deriv a s * Real.cos θ + deriv b s * Real.sin θ)
  have hg_cont : Continuous g :=
    (continuous_const.mul Real.continuous_cos).add
      (continuous_const.mul ((continuous_const.add (continuous_const.mul Real.continuous_cos)).add
        (continuous_const.mul Real.continuous_sin)))
  have hne : ∃ θ : ℝ, g θ ≠ 0 := by
    rcases hnonvert with ⟨θ, hθ⟩
    exact ⟨θ, (unitNormal_horizCircleParam_inner_ne_zero_iff had hbd hrd hr_pos θ).mp hθ⟩
  refine eq_zero_of_eval_exp_eq_zero_of_continuous_ne_zero hg_cont hne fun θ hgθ ↦ ?_
  have hν := (unitNormal_horizCircleParam_inner_ne_zero_iff had hbd hrd hr_pos θ).mpr hgθ
  have hzero := horizCircleParam_camc_h2_poly ha hb hr hr_pos he hν (hcamc θ hν)
  rw [eval_exp_h2LiftPoly]
  change Complex.exp (θ * Complex.I) ^ 5 *
    (h2Expr (r s) (deriv r s) (deriv (deriv r) s) (deriv a s) (deriv (deriv a) s)
      (deriv b s) (deriv (deriv b) s) e₁₁ e₃₃ Λ θ : ℂ) = 0
  rw [show h2Expr (r s) (deriv r s) (deriv (deriv r) s) (deriv a s) (deriv (deriv a) s)
    (deriv b s) (deriv (deriv b) s) e₁₁ e₃₃ Λ θ = 0 from hzero, Complex.ofReal_zero, mul_zero]

private lemma h2Expr_eq_zero_of_h2LiftPoly_eq_zero {r rp rpp ap app bp bpp e₁₁ e₃₃ Λ : ℝ}
    (hP : h2LiftPoly r rp rpp ap app bp bpp e₁₁ e₃₃ Λ = 0) (θ : ℝ) :
    h2Expr r rp rpp ap app bp bpp e₁₁ e₃₃ Λ θ = 0 := by
  have hev := eval_exp_h2LiftPoly r rp rpp ap app bp bpp e₁₁ e₃₃ Λ θ
  rw [hP, eval_zero] at hev
  have h0 : (h2Expr r rp rpp ap app bp bpp e₁₁ e₃₃ Λ θ : ℂ) = 0 :=
    (mul_eq_zero.mp hev.symm).resolve_left (pow_ne_zero 5 (exp_theta_I_ne_zero θ))
  exact Complex.ofReal_eq_zero.mp h0

/-! ### 4. Section 4.2 Algebraic Contradiction (`Λ = 0`, `e₁₁ ≠ 0`) -/

private lemma complex_quad_factor_eq_zero {ap bp e₁₁ e₃₃ : ℝ} (he₁₁ : e₁₁ ≠ 0)
    (he : e₁₁ ^ 2 + e₃₃ ^ 2 = 1)
    (hF : ((ap : ℂ) + Complex.I * (bp : ℂ)) ^ 2 -
      (((-e₁₁ + e₃₃ * ap : ℝ) : ℂ) + Complex.I * ((e₃₃ * bp : ℝ) : ℂ)) ^ 2 = 0) :
    bp = 0 ∧ ap ≠ 0 ∧ (e₁₁ * ap + e₃₃) ^ 2 = 1 ∧
      (((1 + ap ^ 2) * e₁₁ = 2 * ap ∧ (1 + ap ^ 2) * e₃₃ = 1 - ap ^ 2) ∨
        ((1 + ap ^ 2) * e₁₁ = -(2 * ap) ∧ (1 + ap ^ 2) * e₃₃ = -(1 - ap ^ 2))) := by
  have h1m : 1 - e₃₃ ≠ 0 := fun h ↦ he₁₁ (by nlinarith [show e₃₃ = 1 by linarith])
  have h1p : 1 + e₃₃ ≠ 0 := fun h ↦ he₁₁ (by nlinarith [show e₃₃ = -1 by linarith])
  have hsq : ((ap : ℂ) + Complex.I * (bp : ℂ)) ^ 2 =
      (((-e₁₁ + e₃₃ * ap : ℝ) : ℂ) + Complex.I * ((e₃₃ * bp : ℝ) : ℂ)) ^ 2 :=
    sub_eq_zero.mp hF
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hpos | hneg
  · have hre : ap = -e₁₁ + e₃₃ * ap := by
      have h := congrArg Complex.re hpos
      simpa [Complex.add_re, Complex.mul_re] using h
    have him : bp = e₃₃ * bp := by
      have h := congrArg Complex.im hpos
      simpa [Complex.add_im, Complex.mul_im] using h
    have hbp : bp = 0 := (mul_eq_zero.mp (show (1 - e₃₃) * bp = 0 by linarith)).resolve_left h1m
    have hap : ap ≠ 0 := fun h0 ↦ he₁₁ (by rw [h0] at hre; linarith)
    have hlin : (1 - e₃₃) * ap = -e₁₁ := by linarith
    have he_ap : e₁₁ * ap + e₃₃ = -1 := by
      have hmul : (1 - e₃₃) * (e₁₁ * ap + e₃₃ + 1) = 0 := by
        linear_combination e₁₁ * hlin - he
      linarith [(mul_eq_zero.mp hmul).resolve_left h1m]
    have hD1 : (1 - e₃₃) * ((1 + ap ^ 2) * e₁₁ + 2 * ap) = 0 := by
      linear_combination (ap * e₁₁ + 1 - e₃₃) * hlin - ap * he
    have hD3 : (1 - e₃₃) * ((1 + ap ^ 2) * e₃₃ + (1 - ap ^ 2)) = 0 := by
      linear_combination -((1 - e₃₃) * ap - e₁₁) * hlin - he
    refine ⟨hbp, hap, by rw [he_ap]; norm_num, Or.inr ⟨?_, ?_⟩⟩
    · linarith [(mul_eq_zero.mp hD1).resolve_left h1m]
    · linarith [(mul_eq_zero.mp hD3).resolve_left h1m]
  · have hre : ap = -(-e₁₁ + e₃₃ * ap) := by
      have h := congrArg Complex.re hneg
      simpa [Complex.add_re, Complex.mul_re, Complex.neg_re] using h
    have him : bp = -(e₃₃ * bp) := by
      have h := congrArg Complex.im hneg
      simpa [Complex.add_im, Complex.mul_im, Complex.neg_im] using h
    have hbp : bp = 0 := (mul_eq_zero.mp (show (1 + e₃₃) * bp = 0 by linarith)).resolve_left h1p
    have hap : ap ≠ 0 := fun h0 ↦ he₁₁ (by rw [h0] at hre; linarith)
    have hlin : (1 + e₃₃) * ap = e₁₁ := by linarith
    have he_ap : e₁₁ * ap + e₃₃ = 1 := by
      have hmul : (1 + e₃₃) * (e₁₁ * ap + e₃₃ - 1) = 0 := by
        linear_combination e₁₁ * hlin + he
      linarith [(mul_eq_zero.mp hmul).resolve_left h1p]
    have hD1 : (1 + e₃₃) * ((1 + ap ^ 2) * e₁₁ - 2 * ap) = 0 := by
      linear_combination (ap * e₁₁ - 1 - e₃₃) * hlin + ap * he
    have hD3 : (1 + e₃₃) * ((1 + ap ^ 2) * e₃₃ - (1 - ap ^ 2)) = 0 := by
      linear_combination ((1 + e₃₃) * ap + e₁₁) * hlin + he
    refine ⟨hbp, hap, by rw [he_ap]; norm_num, Or.inl ⟨?_, ?_⟩⟩
    · linarith [(mul_eq_zero.mp hD1).resolve_left h1p]
    · linarith [(mul_eq_zero.mp hD3).resolve_left h1p]

private lemma h2LiftPoly_zero_eval_zero (r rp rpp ap app bp bpp e₁₁ e₃₃ : ℝ) :
    (h2LiftPoly r rp rpp ap app bp bpp e₁₁ e₃₃ 0).eval 0 =
      ((e₁₁ ^ 2 * r / 16 : ℝ) : ℂ) * ((app : ℂ) + Complex.I * (bpp : ℂ)) *
        (((ap : ℂ) + Complex.I * (bp : ℂ)) ^ 2 -
          (((-e₁₁ + e₃₃ * ap : ℝ) : ℂ) + Complex.I * ((e₃₃ * bp : ℝ) : ℂ)) ^ 2) := by
  dsimp only [h2LiftPoly]
  simp only [eval_sub, eval_add, eval_mul, eval_pow, eval_neg, eval_C, eval_X,
    eval_zero_cosPoly, eval_zero_sinPoly, zero_mul, mul_zero, zero_add, add_zero, zero_sub,
    Complex.ofReal_zero, Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_pow,
    Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_ofNat]
  have hH : (app : ℂ) * (1 / 2) + (bpp : ℂ) * (Complex.I / 2) =
      (1 / 2 : ℂ) * ((app : ℂ) + Complex.I * (bpp : ℂ)) := by ring
  have hW0' : -((-(ap : ℂ) * (Complex.I / 2) + (bp : ℂ) * (1 / 2)) *
      (-(e₁₁ : ℂ) * (Complex.I / 2))) =
      ((e₁₁ : ℂ) / 4) * ((ap : ℂ) + Complex.I * (bp : ℂ)) := by
    linear_combination -(1 / 4 : ℂ) * (ap : ℂ) * (e₁₁ : ℂ) * Complex.I_sq
  have hz1' : (-(e₁₁ : ℂ) * (Complex.I / 2)) ^ 2 = -((e₁₁ : ℂ) ^ 2 / 4) := by
    linear_combination (1 / 4 : ℂ) * (e₁₁ : ℂ) ^ 2 * Complex.I_sq
  have hν' : -(e₁₁ : ℂ) * (1 / 2) + (e₃₃ : ℂ) * ((ap : ℂ) * (1 / 2) + (bp : ℂ) * (Complex.I / 2)) =
      (1 / 2 : ℂ) * ((-(e₁₁ : ℂ) + (e₃₃ : ℂ) * (ap : ℂ)) + Complex.I * ((e₃₃ : ℂ) * (bp : ℂ))) := by
    ring
  rw [hW0', hz1', hν', hH]
  ring

private lemma h2LiftPoly_zero_leading {r rp rpp ap app bp bpp e₁₁ e₃₃ : ℝ}
    (hr_pos : 0 < r) (he₁₁ : e₁₁ ≠ 0) (he : e₁₁ ^ 2 + e₃₃ ^ 2 = 1)
    (hP : h2LiftPoly r rp rpp ap app bp bpp e₁₁ e₃₃ 0 = 0) :
    (app = 0 ∧ bpp = 0) ∨ (bp = 0 ∧ (e₁₁ * ap + e₃₃) ^ 2 = 1) := by
  have h0 : (h2LiftPoly r rp rpp ap app bp bpp e₁₁ e₃₃ 0).eval 0 = 0 := by rw [hP, eval_zero]
  rw [h2LiftPoly_zero_eval_zero] at h0
  have hfac : ((e₁₁ ^ 2 * r / 16 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast
      div_ne_zero (mul_ne_zero (pow_ne_zero 2 he₁₁) hr_pos.ne') (by norm_num : (16 : ℝ) ≠ 0)
  rcases mul_eq_zero.mp h0 with hleft | hF
  · left
    have hab : ((app : ℂ) + Complex.I * (bpp : ℂ)) ^ 1 = 0 := by
      rw [pow_one]; exact (mul_eq_zero.mp hleft).resolve_left hfac
    exact eq_zero_of_pow_eq_zero_re_im one_ne_zero hab
  · right
    rcases complex_quad_factor_eq_zero he₁₁ he hF with ⟨hbp, _, hsq, _⟩
    exact ⟨hbp, hsq⟩

private lemma h2_stepA_second_derivs_zero {J : Set ℝ} {a b r : ℝ → ℝ} {e₁₁ e₃₃ : ℝ}
    (hJ_open : IsOpen J) (ha : ContDiffOn ℝ 2 a J) (hb : ContDiffOn ℝ 2 b J)
    (hr_pos : ∀ t ∈ J, 0 < r t) (he₁₁ : e₁₁ ≠ 0) (he : e₁₁ ^ 2 + e₃₃ ^ 2 = 1)
    (hP : ∀ t ∈ J, h2LiftPoly (r t) (deriv r t) (deriv (deriv r) t) (deriv a t) (deriv (deriv a) t)
      (deriv b t) (deriv (deriv b) t) e₁₁ e₃₃ 0 = 0) :
    ∀ t ∈ J, deriv (deriv a) t = 0 ∧ deriv (deriv b) t = 0 := by
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨t₀, ht₀, hne_ab⟩
  have hne : deriv (deriv a) t₀ ≠ 0 ∨ deriv (deriv b) t₀ ≠ 0 := by
    by_cases ha0 : deriv (deriv a) t₀ = 0
    · exact Or.inr (hne_ab ha0)
    · exact Or.inl ha0
  have ha''_cont : ContinuousAt (deriv (deriv a)) t₀ := by
    have h1 := (ha.contDiffAt (hJ_open.mem_nhds ht₀)).derivWithin (m := 1) (by norm_num)
    exact (h1.derivWithin (m := 0) (by norm_num)).continuousAt
  have hb''_cont : ContinuousAt (deriv (deriv b)) t₀ := by
    have h1 := (hb.contDiffAt (hJ_open.mem_nhds ht₀)).derivWithin (m := 1) (by norm_num)
    exact (h1.derivWithin (m := 0) (by norm_num)).continuousAt
  have hev_ne : ∀ᶠ t in 𝓝 t₀, deriv (deriv a) t ≠ 0 ∨ deriv (deriv b) t ≠ 0 := by
    rcases hne with ha_ne | hb_ne
    · exact (ha''_cont.eventually (isOpen_ne.mem_nhds ha_ne)).mono fun _ h ↦ Or.inl h
    · exact (hb''_cont.eventually (isOpen_ne.mem_nhds hb_ne)).mono fun _ h ↦ Or.inr h
  have hev_both : ∀ᶠ t in 𝓝 t₀, t ∈ J ∧ (deriv (deriv a) t ≠ 0 ∨ deriv (deriv b) t ≠ 0) :=
    Filter.Eventually.and (hJ_open.mem_nhds ht₀) hev_ne
  rcases Metric.eventually_nhds_iff.mp hev_both with ⟨δ, hδ_pos, hball⟩
  let B : Set ℝ := Metric.ball t₀ δ
  have hB_open : IsOpen B := Metric.isOpen_ball
  have hB_conn : IsPreconnected B := (convex_ball t₀ δ).isPreconnected
  have ht₀B : t₀ ∈ B := Metric.mem_ball_self hδ_pos
  have hB_sub : ∀ t ∈ B, t ∈ J ∧ (deriv (deriv a) t ≠ 0 ∨ deriv (deriv b) t ≠ 0) :=
    fun _ ht ↦ hball ht
  have hB_prop : ∀ t ∈ B, deriv b t = 0 ∧ (e₁₁ * deriv a t + e₃₃) ^ 2 = 1 := fun t ht ↦ by
    rcases h2LiftPoly_zero_leading (hr_pos t (hB_sub t ht).1) he₁₁ he (hP t (hB_sub t ht).1) with
      ⟨ha0, hb0⟩ | hres
    · exfalso; rcases (hB_sub t ht).2 with h | h <;> exact h (by assumption)
    · exact hres
  let φ : ℝ → ℝ := fun t ↦ e₁₁ * deriv a t + e₃₃
  have hφ_cont : ContinuousOn φ B := fun t ht ↦ by
    have h1 := ((ha.contDiffAt (hJ_open.mem_nhds (hB_sub t ht).1)).derivWithin (m := 1)
      (by norm_num)).continuousAt
    exact ((continuousAt_const.mul h1).add continuousAt_const).continuousWithinAt
  have hφ_const : ∀ t ∈ B, φ t = φ t₀ := by
    have hpm : ∀ t ∈ B, φ t = 1 ∨ φ t = -1 := fun t ht ↦ sq_eq_one_iff.mp (hB_prop t ht).2
    have hsub : φ '' B ⊆ Set.Ioi 0 ∪ Set.Iio 0 := by
      rintro _ ⟨t, ht, rfl⟩
      rcases hpm t ht with h1 | hm1
      · exact Or.inl (by rw [h1]; norm_num)
      · exact Or.inr (by rw [hm1]; norm_num)
    intro t ht
    by_contra hneq
    rcases hpm t ht with h1 | hm1 <;> rcases hpm t₀ ht₀B with h1' | hm1'
    · exact hneq (h1.trans h1'.symm)
    · rcases (hB_conn.image φ hφ_cont) (Set.Ioi 0) (Set.Iio 0) isOpen_Ioi isOpen_Iio hsub
        ⟨1, ⟨t, ht, h1⟩, by norm_num⟩ ⟨-1, ⟨t₀, ht₀B, hm1'⟩, by norm_num⟩ with ⟨_, _, hy1, hy2⟩
      exact lt_asymm hy1 hy2
    · rcases (hB_conn.image φ hφ_cont) (Set.Ioi 0) (Set.Iio 0) isOpen_Ioi isOpen_Iio hsub
        ⟨1, ⟨t₀, ht₀B, h1'⟩, by norm_num⟩ ⟨-1, ⟨t, ht, hm1⟩, by norm_num⟩ with ⟨_, _, hy1, hy2⟩
      exact lt_asymm hy1 hy2
    · exact hneq (hm1.trans hm1'.symm)
  have ha'_ev : deriv a =ᶠ[𝓝 t₀] fun _ ↦ deriv a t₀ :=
    Filter.eventuallyEq_of_mem (hB_open.mem_nhds ht₀B) fun t ht ↦ by
      have h := hφ_const t ht
      dsimp only [φ] at h
      exact mul_left_cancel₀ he₁₁ (by linarith)
  have hb'_ev : deriv b =ᶠ[𝓝 t₀] fun _ ↦ (0 : ℝ) :=
    Filter.eventuallyEq_of_mem (hB_open.mem_nhds ht₀B) fun t ht ↦ (hB_prop t ht).1
  have ha''0 : deriv (deriv a) t₀ = 0 := ha'_ev.deriv_eq.trans (deriv_const t₀ _)
  have hb''0 : deriv (deriv b) t₀ = 0 := hb'_ev.deriv_eq.trans (deriv_const t₀ _)
  rcases hne with h | h <;> exact h (by assumption)

private lemma sum_sq_of_h2_zero {r rp rpp W0 W1 νe z0 z1 : ℝ} (hrr : r * rpp + rp ^ 2 = 0)
    (hp : -2 * (-r * W0 ^ 2 * rpp + W1 ^ 2) - 2 * νe ^ 2 * (-r * z1 ^ 2 * rpp + z0 ^ 2) = 0) :
    W1 = 0 ∧ νe * z0 = 0 := by
  have hsum : (rp * W0) ^ 2 + W1 ^ 2 + (νe * rp * z1) ^ 2 + (νe * z0) ^ 2 = 0 := by
    linear_combination -(1 / 2 : ℝ) * hp + (W0 ^ 2 + νe ^ 2 * z1 ^ 2) * hrr
  exact ⟨by nlinarith [sq_nonneg (rp * W0), sq_nonneg W1, sq_nonneg (νe * rp * z1),
      sq_nonneg (νe * z0)],
    by nlinarith [sq_nonneg (rp * W0), sq_nonneg W1, sq_nonneg (νe * rp * z1),
      sq_nonneg (νe * z0)]⟩

private lemma h2_stepB1_contradiction {r rp rpp ap bp e₁₁ e₃₃ : ℝ}
    (he₁₁ : e₁₁ ≠ 0) (hrr : r * rpp + rp ^ 2 = 0)
    (hnonvert : ∃ θ : ℝ, -e₁₁ * Real.cos θ + e₃₃ * (rp + ap * Real.cos θ + bp * Real.sin θ) ≠ 0)
    (hpoly : ∀ θ : ℝ, h2Expr r rp rpp ap 0 bp 0 e₁₁ e₃₃ 0 θ = 0) : False := by
  let g : ℝ → ℝ := fun θ ↦ -e₁₁ * Real.cos θ + e₃₃ * (rp + ap * Real.cos θ + bp * Real.sin θ)
  have hg_cont : Continuous g :=
    (continuous_const.mul Real.continuous_cos).add
      (continuous_const.mul ((continuous_const.add (continuous_const.mul Real.continuous_cos)).add
        (continuous_const.mul Real.continuous_sin)))
  let U : Set ℝ := {θ : ℝ | g θ ≠ 0}
  have hU_open : IsOpen U := isOpen_ne_fun hg_cont continuous_const
  rcases hnonvert with ⟨θ₀, hθ₀⟩
  have hsin_zero : ∀ θ ∈ U, Real.sin θ = 0 := fun θ hθ ↦ by
    have hp := hpoly θ
    dsimp only [h2Expr] at hp
    simp only [zero_mul, zero_sub, add_zero] at hp
    rcases sum_sq_of_h2_zero hrr (by linarith :
        -2 * (-r * ((e₁₁ * (ap + rp * Real.cos θ) + e₃₃) -
            (-ap * Real.sin θ + bp * Real.cos θ) * (-e₁₁ * Real.sin θ)) ^ 2 * rpp +
          (-(-ap * Real.sin θ + bp * Real.cos θ) * (e₁₁ * (ap + rp * Real.cos θ) + e₃₃) +
            ((ap + rp * Real.cos θ) ^ 2 + (bp + rp * Real.sin θ) ^ 2 + 1) *
              (-e₁₁ * Real.sin θ)) ^ 2) -
        2 * (-e₁₁ * Real.cos θ + e₃₃ * (rp + ap * Real.cos θ + bp * Real.sin θ)) ^ 2 *
          (-r * (-e₁₁ * Real.sin θ) ^ 2 * rpp +
            (e₁₁ * (ap + rp * Real.cos θ) + e₃₃) ^ 2) = 0) with ⟨hW1, hνz0⟩
    have hz0 : e₁₁ * (ap + rp * Real.cos θ) + e₃₃ = 0 := (mul_eq_zero.mp hνz0).resolve_left hθ
    have hG00_pos : 0 < (ap + rp * Real.cos θ) ^ 2 + (bp + rp * Real.sin θ) ^ 2 + 1 := by
      positivity
    rw [hz0, mul_zero, zero_add] at hW1
    have hesn : -e₁₁ * Real.sin θ = 0 := (mul_eq_zero.mp hW1).resolve_left hG00_pos.ne'
    exact (mul_eq_zero.mp hesn).resolve_left (neg_ne_zero.mpr he₁₁)
  have hcos0 : Real.cos θ₀ = 0 := by
    have hev : Real.sin =ᶠ[𝓝 θ₀] fun _ ↦ (0 : ℝ) :=
      Filter.eventuallyEq_of_mem (hU_open.mem_nhds hθ₀) hsin_zero
    have hd := hev.deriv_eq
    rw [Real.deriv_sin, deriv_const] at hd
    exact hd
  nlinarith [Real.cos_sq_add_sin_sq θ₀, hsin_zero θ₀ hθ₀, hcos0]

private noncomputable def h2EvenScaled (r rp rpp ap e1 e3 D c s2 : ℝ) : ℝ :=
  let q := rp + ap * c
  let νe := -e1 * c + e3 * q
  let G00 := (ap + rp * c) ^ 2 + rp ^ 2 * s2 + 1
  let z0 := e1 * (ap + rp * c) + e3
  let W0 := z0 - ap * e1 * s2
  let W1s := ap * z0 - G00 * e1
  (-2 * D ^ 2 * (-r * W0 ^ 2 * rpp + s2 * W1s ^ 2)) -
    2 * νe ^ 2 * (-r * e1 ^ 2 * s2 * rpp + z0 ^ 2)

private lemma h2EvenScaled_aux {D r rpp νe W0 W1 z0 z1 : ℝ} :
    D ^ 4 * (0 - 2 * (-r * W0 ^ 2 * rpp + W1 ^ 2) -
        2 * νe ^ 2 * (-r * z1 ^ 2 * rpp + z0 ^ 2)) =
      (-2 * D ^ 2 * (-r * (D * W0) ^ 2 * rpp + (D * W1) ^ 2)) -
        2 * (D * νe) ^ 2 * (-r * (D * z1) ^ 2 * rpp + (D * z0) ^ 2) := by ring

private lemma h2EvenScaled_eq_zero_of_h2Expr {r rp rpp ap e₁₁ e₃₃ e1 e3 D θ : ℝ}
    (he1 : D * e₁₁ = e1) (he3 : D * e₃₃ = e3)
    (h : h2Expr r rp rpp ap 0 0 0 e₁₁ e₃₃ 0 θ = 0) :
    h2EvenScaled r rp rpp ap e1 e3 D (Real.cos θ) (Real.sin θ ^ 2) = 0 := by
  dsimp only [h2EvenScaled]
  have hmul : D ^ 4 * h2Expr r rp rpp ap 0 0 0 e₁₁ e₃₃ 0 θ = 0 := by rw [h, mul_zero]
  dsimp only [h2Expr] at hmul
  simp only [zero_mul, add_zero, zero_add] at hmul
  rw [h2EvenScaled_aux] at hmul
  set c := Real.cos θ
  set sn := Real.sin θ
  set q := rp + ap * c
  set G00 := (ap + rp * c) ^ 2 + rp ^ 2 * sn ^ 2 + 1
  have hz0 : D * (e₁₁ * (ap + rp * c) + e₃₃) = e1 * (ap + rp * c) + e3 := by
    linear_combination (ap + rp * c) * he1 + he3
  have hνe : D * (-e₁₁ * c + e₃₃ * q) = -e1 * c + e3 * q := by
    linear_combination -c * he1 + q * he3
  have hW0 : D * (e₁₁ * (ap + rp * c) + e₃₃ - -ap * sn * (-e₁₁ * sn)) =
      e1 * (ap + rp * c) + e3 - ap * e1 * sn ^ 2 := by
    linear_combination hz0 - ap * sn ^ 2 * he1
  have hW1 : D * (-(-ap * sn) * (e₁₁ * (ap + rp * c) + e₃₃) +
      ((ap + rp * c) ^ 2 + (rp * sn) ^ 2 + 1) * (-e₁₁ * sn)) =
      sn * (ap * (e1 * (ap + rp * c) + e3) - G00 * e1) := by
    dsimp only [G00]
    linear_combination ap * sn * hz0 - sn * ((ap + rp * c) ^ 2 + rp ^ 2 * sn ^ 2 + 1) * he1
  have hz1 : D * (-e₁₁ * sn) = -e1 * sn := by linear_combination -sn * he1
  rw [hW0, hW1, hνe, hz1, hz0] at hmul
  rw [← hmul]
  have hsq1 : (sn * (ap * (e1 * (ap + rp * c) + e3) - G00 * e1)) ^ 2 =
      sn ^ 2 * (ap * (e1 * (ap + rp * c) + e3) - G00 * e1) ^ 2 := by ring
  have hsq2 : -r * (-e1 * sn) ^ 2 * rpp = -r * e1 ^ 2 * sn ^ 2 * rpp := by ring
  rw [hsq1, hsq2]

private lemma h2_stepB2_elim {r rp rpp ap e₁₁ e₃₃ : ℝ} (hr_pos : 0 < r) (hap : ap ≠ 0)
    (hrr : r * rpp + rp ^ 2 ≠ 0)
    (he1 : (1 + ap ^ 2) * e₁₁ = 2 * ap) (he3 : (1 + ap ^ 2) * e₃₃ = 1 - ap ^ 2)
    (hzero : ∀ θ : ℝ, h2Expr r rp rpp ap 0 0 0 e₁₁ e₃₃ 0 θ = 0) : False := by
  have hD : 1 + ap ^ 2 ≠ 0 := by positivity
  have h0 : h2EvenScaled r rp rpp ap (2 * ap) (1 - ap ^ 2) (1 + ap ^ 2) 0 1 = 0 := by
    have h := h2EvenScaled_eq_zero_of_h2Expr he1 he3 (hzero (Real.pi / 2))
    simpa [Real.cos_pi_div_two, Real.sin_pi_div_two] using h
  have h1 : h2EvenScaled r rp rpp ap (2 * ap) (1 - ap ^ 2) (1 + ap ^ 2) 1 0 = 0 := by
    have h := h2EvenScaled_eq_zero_of_h2Expr he1 he3 (hzero 0)
    simpa [Real.cos_zero, Real.sin_zero] using h
  have hm1 : h2EvenScaled r rp rpp ap (2 * ap) (1 - ap ^ 2) (1 + ap ^ 2) (-1) 0 = 0 := by
    have h := h2EvenScaled_eq_zero_of_h2Expr he1 he3 (hzero Real.pi)
    simpa [Real.cos_pi, Real.sin_pi] using h
  have hhalf :
      h2EvenScaled r rp rpp ap (2 * ap) (1 - ap ^ 2) (1 + ap ^ 2) (1 / 2) (3 / 4) = 0 := by
    have h := h2EvenScaled_eq_zero_of_h2Expr he1 he3 (hzero (Real.pi / 3))
    have hsin2 : Real.sin (Real.pi / 3) ^ 2 = 3 / 4 := by
      have hcs := Real.cos_sq_add_sin_sq (Real.pi / 3)
      rw [Real.cos_pi_div_three] at hcs; linarith
    rw [Real.cos_pi_div_three, hsin2] at h; exact h
  have hrp_eq : 96 * ap ^ 3 * rp * (1 + ap ^ 2) * (r * rpp + rp ^ 2) = 0 := by
    dsimp only [h2EvenScaled] at h0 h1 hm1 hhalf
    linear_combination 3 * h1 - hm1 + 6 * h0 - 8 * hhalf
  have hrp : rp = 0 := by
    have h1' : 96 * ap ^ 3 * rp * (1 + ap ^ 2) = 0 := (mul_eq_zero.mp hrp_eq).resolve_right hrr
    have h2' : 96 * ap ^ 3 * rp = 0 := (mul_eq_zero.mp h1').resolve_right hD
    exact (mul_eq_zero.mp h2').resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero 3 hap))
  rw [hrp] at h0 h1 hm1
  have hrpp_eq : 16 * ap ^ 2 * (1 + ap ^ 2) ^ 2 * r * rpp = 0 := by
    dsimp only [h2EvenScaled] at h0 h1 hm1
    linear_combination h1 + hm1 - 2 * h0
  have hrpp : rpp = 0 :=
    (mul_eq_zero.mp hrpp_eq).resolve_left
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hap))
        (pow_ne_zero 2 hD)) hr_pos.ne')
  exact hrr (by rw [hrp, hrpp]; ring)

private lemma h2LiftPoly_factor_X_aux {x c2 cr crpp W0 W1 ν z0 z1 : Polynomial ℂ} :
    0 - c2 * (cr * W0 ^ 2 * (crpp * x) + x * W1 ^ 2) -
      c2 * ν ^ 2 * (cr * z1 ^ 2 * (crpp * x) + x * z0 ^ 2) =
      x * (-c2 * (cr * crpp * W0 ^ 2 + W1 ^ 2) - c2 * ν ^ 2 * (cr * crpp * z1 ^ 2 + z0 ^ 2)) := by
  ring

private lemma h2_stepB2_contradiction {r rp rpp ap bp e₁₁ e₃₃ : ℝ}
    (hr_pos : 0 < r) (he₁₁ : e₁₁ ≠ 0) (he : e₁₁ ^ 2 + e₃₃ ^ 2 = 1) (hrr : r * rpp + rp ^ 2 ≠ 0)
    (hP : h2LiftPoly r rp rpp ap 0 bp 0 e₁₁ e₃₃ 0 = 0) : False := by
  let qP := C (rp : ℂ) * X + C (ap : ℂ) * cosPoly + C (bp : ℂ) * sinPoly
  let νP := C (-e₁₁ : ℂ) * cosPoly + C (e₃₃ : ℂ) * qP
  let G00P := C ((ap ^ 2 + bp ^ 2 + rp ^ 2 + 1 : ℝ) : ℂ) * X +
    C ((2 * rp * ap : ℝ) : ℂ) * cosPoly + C ((2 * rp * bp : ℝ) : ℂ) * sinPoly
  let G01P := C (-ap : ℂ) * sinPoly + C (bp : ℂ) * cosPoly
  let z0P := C ((e₁₁ * ap + e₃₃ : ℝ) : ℂ) * X + C ((e₁₁ * rp : ℝ) : ℂ) * cosPoly
  let z1P := C (-e₁₁ : ℂ) * sinPoly
  let W0P := X * z0P - G01P * z1P
  let W1P := -G01P * z0P + G00P * z1P
  let Q : Polynomial ℂ :=
    -C (2 : ℂ) * (C ((-r : ℝ) : ℂ) * C (rpp : ℂ) * W0P ^ 2 + W1P ^ 2) -
      C (2 : ℂ) * νP ^ 2 * (C ((-r : ℝ) : ℂ) * C (rpp : ℂ) * z1P ^ 2 + z0P ^ 2)
  have hXQ : X * Q = 0 := by
    have heq : h2LiftPoly r rp rpp ap 0 bp 0 e₁₁ e₃₃ 0 = X * Q := by
      change C ((0 * r : ℝ) : ℂ) * νP ^ 3 * ((X ^ 2 + qP ^ 2) - νP ^ 2) -
          C (2 : ℂ) * (C ((-r : ℝ) : ℂ) * W0P ^ 2 *
            (C (rpp : ℂ) * X + C ((0 : ℝ) : ℂ) * cosPoly + C ((0 : ℝ) : ℂ) * sinPoly) +
            X * W1P ^ 2) -
          C (2 : ℂ) * νP ^ 2 * (C ((-r : ℝ) : ℂ) * z1P ^ 2 *
            (C (rpp : ℂ) * X + C ((0 : ℝ) : ℂ) * cosPoly + C ((0 : ℝ) : ℂ) * sinPoly) +
            X * z0P ^ 2) = X * Q
      simp only [zero_mul, Complex.ofReal_zero, C_0, add_zero]
      exact h2LiftPoly_factor_X_aux
    rw [← heq, hP]
  have hQ : Q = 0 := (mul_eq_zero.mp hXQ).resolve_left Polynomial.X_ne_zero
  have hQ0 : Q.eval 0 = 0 := by rw [hQ, eval_zero]
  simp only [Q, qP, νP, G00P, G01P, z0P, z1P, W0P, W1P, eval_sub, eval_add, eval_mul, eval_pow,
    eval_neg, eval_C, eval_X, eval_zero_cosPoly, eval_zero_sinPoly, zero_mul, mul_zero, zero_add,
    zero_sub, Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_ofNat] at hQ0
  have hW0 : -((-(ap : ℂ) * (Complex.I / 2) + (bp : ℂ) * (1 / 2)) *
      (-(e₁₁ : ℂ) * (Complex.I / 2))) =
      ((e₁₁ : ℂ) / 4) * ((ap : ℂ) + Complex.I * (bp : ℂ)) := by
    linear_combination -(1 / 4 : ℂ) * (ap : ℂ) * (e₁₁ : ℂ) * Complex.I_sq
  have hW1 : -(-(ap : ℂ) * (Complex.I / 2) + (bp : ℂ) * (1 / 2)) *
      ((e₁₁ : ℂ) * (rp : ℂ) * (1 / 2)) +
      (2 * (rp : ℂ) * (ap : ℂ) * (1 / 2) + 2 * (rp : ℂ) * (bp : ℂ) * (Complex.I / 2)) *
        (-(e₁₁ : ℂ) * (Complex.I / 2)) =
      -Complex.I * ((e₁₁ : ℂ) * (rp : ℂ) / 4) * ((ap : ℂ) + Complex.I * (bp : ℂ)) := by
    linear_combination -(1 / 4 : ℂ) * (bp : ℂ) * (e₁₁ : ℂ) * (rp : ℂ) * Complex.I_sq
  have hW1_sq : (-Complex.I * ((e₁₁ : ℂ) * (rp : ℂ) / 4) *
      ((ap : ℂ) + Complex.I * (bp : ℂ))) ^ 2 =
      -(((e₁₁ : ℂ) * (rp : ℂ) / 4) ^ 2 * ((ap : ℂ) + Complex.I * (bp : ℂ)) ^ 2) := by
    linear_combination (((e₁₁ : ℂ) * (rp : ℂ) / 4) ^ 2 *
      ((ap : ℂ) + Complex.I * (bp : ℂ)) ^ 2) * Complex.I_sq
  have hz1 : (-(e₁₁ : ℂ) * (Complex.I / 2)) ^ 2 = -((e₁₁ : ℂ) ^ 2 / 4) := by
    linear_combination (1 / 4 : ℂ) * (e₁₁ : ℂ) ^ 2 * Complex.I_sq
  have hν : -(e₁₁ : ℂ) * (1 / 2) + (e₃₃ : ℂ) * ((ap : ℂ) * (1 / 2) + (bp : ℂ) * (Complex.I / 2)) =
      (1 / 2 : ℂ) * ((-(e₁₁ : ℂ) + (e₃₃ : ℂ) * (ap : ℂ)) + Complex.I * ((e₃₃ : ℂ) * (bp : ℂ))) := by
    ring
  rw [hW0, hW1, hW1_sq, hz1, hν] at hQ0
  have hfact : ((e₁₁ ^ 2 * (r * rpp + rp ^ 2) / 8 : ℝ) : ℂ) *
      (((ap : ℂ) + Complex.I * (bp : ℂ)) ^ 2 -
        (((-e₁₁ + e₃₃ * ap : ℝ) : ℂ) + Complex.I * ((e₃₃ * bp : ℝ) : ℂ)) ^ 2) = 0 := by
    push_cast; linear_combination hQ0
  have hfac_ne : ((e₁₁ ^ 2 * (r * rpp + rp ^ 2) / 8 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast div_ne_zero (mul_ne_zero (pow_ne_zero 2 he₁₁) hrr) (by norm_num : (8 : ℝ) ≠ 0)
  have hF := (mul_eq_zero.mp hfact).resolve_left hfac_ne
  rcases complex_quad_factor_eq_zero he₁₁ he hF with ⟨hbp, hap, _, ⟨he1, he3⟩ | ⟨he1, he3⟩⟩
  · exact h2_stepB2_elim hr_pos hap hrr he1 he3 fun θ ↦ by
      have h := h2Expr_eq_zero_of_h2LiftPoly_eq_zero hP θ; rwa [hbp] at h
  · refine h2_stepB2_elim hr_pos hap hrr (e₁₁ := -e₁₁) (e₃₃ := -e₃₃)
      (by linarith) (by linarith) fun θ ↦ ?_
    have hneg : h2Expr r rp rpp ap 0 0 0 (-e₁₁) (-e₃₃) 0 θ =
        h2Expr r rp rpp ap 0 0 0 e₁₁ e₃₃ 0 θ := by dsimp only [h2Expr]; ring
    rw [hneg]
    have h := h2Expr_eq_zero_of_h2LiftPoly_eq_zero hP θ; rwa [hbp] at h

/-! ### 5. Main Theorems: Section 4.2 Claim and Vertical Parallel Planes Remark -/

/-- If a smooth regular `CyclicFoliation` has parallel distinct planes and vanishing Dirichlet
anisotropic mean curvature (`Λ = 0`), then its foliation planes are horizontal (parallel to the
`xy`-plane). -/
theorem CyclicFoliation.hasHorizontalPlanes_of_hasParallelPlanes_of_camc_zero {F : CyclicFoliation}
    (hpar : F.HasParallelPlanes) (hdist : F.HasDistinctPlanes)
    (hcamc : F.IsDirichletCAMC 0) : F.HasHorizontalPlanes := by
  rcases F.nonempty_domain with ⟨s₀, hs₀⟩
  let v₃ := F.planeNormal s₀
  have hv₃ : ‖v₃‖ = 1 := F.norm_planeNormal hs₀
  have he₂ : ‖(EuclideanSpace.single (2 : Fin 3) (1 : ℝ) : ℝ³)‖ = 1 := by simp [PiLp.norm_single]
  have hle : |inner ℝ (EuclideanSpace.single 2 1) v₃| ≤ 1 := by
    have hcs := abs_real_inner_le_norm (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) v₃
    rwa [he₂, hv₃, mul_one] at hcs
  by_cases heq : |inner ℝ (EuclideanSpace.single 2 1) v₃| = 1
  · have hcoord2 : v₃ 2 = 1 ∨ v₃ 2 = -1 := by
      have h := heq
      rw [EuclideanSpace.inner_single_left] at h
      simpa using eq_or_eq_neg_of_abs_eq h
    have hsq : v₃ 0 ^ 2 + v₃ 1 ^ 2 + v₃ 2 ^ 2 = 1 := by
      have h := EuclideanSpace.real_norm_sq_eq v₃
      rw [hv₃, one_pow, Fin.sum_univ_three] at h; exact h.symm
    have h0 : v₃ 0 = 0 := by
      rcases hcoord2 with h2 | h2 <;> nlinarith [sq_nonneg (v₃ 0), sq_nonneg (v₃ 1)]
    have h1 : v₃ 1 = 0 := by
      rcases hcoord2 with h2 | h2 <;> nlinarith [sq_nonneg (v₃ 0), sq_nonneg (v₃ 1)]
    have hpn_eq := F.hasParallelPlanes_iff_planeNormal_eq.mp hpar
    rw [F.hasHorizontalPlanes_iff]
    rcases hcoord2 with h2 | h2
    · left; intro s hs
      rw [hpn_eq s hs s₀ hs₀]
      ext k; fin_cases k <;> simp [v₃, h0, h1, h2]
    · right; intro s hs
      rw [hpn_eq s hs s₀ hs₀]
      ext k; fin_cases k <;> simp [v₃, h0, h1, h2]
  · exfalso
    have hlt : |inner ℝ (EuclideanSpace.single 2 1) v₃| < 1 := lt_of_le_of_ne hle heq
    rcases parallel_distinct_reparam_to_horizCircleParam hpar hdist hcamc hs₀ hlt with
      ⟨he₁₁_pos, he_sq, J, a, b, r, hJ_open, hJ_ne, _, ha, hb, hr, hr_pos, hnonvert, hcamcJ⟩
    have hP : ∀ t ∈ J,
        h2LiftPoly (r t) (deriv r t) (deriv (deriv r) t) (deriv a t) (deriv (deriv a) t)
          (deriv b t) (deriv (deriv b) t)
          (Real.sqrt (1 - inner ℝ (EuclideanSpace.single 2 1) v₃ ^ 2))
          (inner ℝ (EuclideanSpace.single 2 1) v₃) 0 = 0 := fun t ht ↦
      h2LiftPoly_eq_zero_at (ha.contDiffAt (hJ_open.mem_nhds ht))
        (hb.contDiffAt (hJ_open.mem_nhds ht)) (hr.contDiffAt (hJ_open.mem_nhds ht))
        (hr_pos t ht) he_sq (hnonvert t ht) (hcamcJ t ht)
    have hdd := h2_stepA_second_derivs_zero hJ_open ha hb hr_pos he₁₁_pos.ne' he_sq hP
    rcases hJ_ne with ⟨t, ht⟩
    have ha'' : deriv (deriv a) t = 0 := (hdd t ht).1
    have hb'' : deriv (deriv b) t = 0 := (hdd t ht).2
    have hPt := hP t ht
    rw [ha'', hb''] at hPt
    by_cases hrr : r t * deriv (deriv r) t + deriv r t ^ 2 = 0
    · have had := (ha.contDiffAt (hJ_open.mem_nhds ht)).differentiableAt (by norm_num)
      have hbd := (hb.contDiffAt (hJ_open.mem_nhds ht)).differentiableAt (by norm_num)
      have hrd := (hr.contDiffAt (hJ_open.mem_nhds ht)).differentiableAt (by norm_num)
      have hnv : ∃ θ : ℝ,
          -(Real.sqrt (1 - inner ℝ (EuclideanSpace.single 2 1) v₃ ^ 2)) * Real.cos θ +
            inner ℝ (EuclideanSpace.single 2 1) v₃ *
              (deriv r t + deriv a t * Real.cos θ + deriv b t * Real.sin θ) ≠ 0 := by
        rcases hnonvert t ht with ⟨θ, hθ⟩
        exact ⟨θ, (unitNormal_horizCircleParam_inner_ne_zero_iff had hbd hrd (hr_pos t ht) θ).mp hθ⟩
      exact h2_stepB1_contradiction he₁₁_pos.ne' hrr hnv
        (h2Expr_eq_zero_of_h2LiftPoly_eq_zero hPt)
    · exact h2_stepB2_contradiction (hr_pos t ht) he₁₁_pos.ne' he_sq hrr hPt

/-- No smooth regular `CyclicFoliation` with parallel planes and nonzero constant Dirichlet
anisotropic mean curvature `Λ ≠ 0` can have vertical foliation planes. -/
theorem CyclicFoliation.planeNormal_two_ne_zero_of_hasParallelPlanes_of_camc_ne_zero
    {F : CyclicFoliation} {Λ : ℝ} (hpar : F.HasParallelPlanes)
    (hcamc : F.IsDirichletCAMC Λ) (hΛ : Λ ≠ 0) :
    ∀ s ∈ F.domain, inner ℝ (F.planeNormal s) (EuclideanSpace.single 2 1) ≠ 0 := by
  intro s hs hzero
  have hdist : F.HasDistinctPlanes :=
    F.hasDistinctPlanes_of_isDirichletCAMC_ne_zero hpar hcamc hΛ
  have he₃₃ : inner ℝ (EuclideanSpace.single 2 1) (F.planeNormal s) = 0 := by
    rw [real_inner_comm, hzero]
  have hlt : |inner ℝ (EuclideanSpace.single 2 1) (F.planeNormal s)| < 1 := by
    rw [he₃₃, abs_zero]; exact zero_lt_one
  rcases parallel_distinct_reparam_to_horizCircleParam hpar hdist hcamc hs hlt with
    ⟨_, he_sq, J, a, b, r, hJ_open, hJ_ne, _, ha, hb, hr, hr_pos, hnonvert, hcamcJ⟩
  rcases hJ_ne with ⟨t, ht⟩
  have hP := h2LiftPoly_eq_zero_at (ha.contDiffAt (hJ_open.mem_nhds ht))
    (hb.contDiffAt (hJ_open.mem_nhds ht)) (hr.contDiffAt (hJ_open.mem_nhds ht))
    (hr_pos t ht) he_sq (hnonvert t ht) (hcamcJ t ht)
  have hpi2 := h2Expr_eq_zero_of_h2LiftPoly_eq_zero hP (Real.pi / 2)
  have he₁₁_eq : Real.sqrt (1 - inner ℝ (EuclideanSpace.single 2 1) (F.planeNormal s) ^ 2) = 1 := by
    rw [he₃₃]; norm_num
  rw [he₁₁_eq, he₃₃] at hpi2
  simp only [h2Expr, Real.cos_pi_div_two, Real.sin_pi_div_two] at hpi2
  have hpos : 0 < ((deriv b t + deriv r t) ^ 2 + 1) ^ 2 := by positivity
  have hneg : -2 * ((deriv b t + deriv r t) ^ 2 + 1) ^ 2 = 0 := by
    linear_combination hpi2
  nlinarith

end

end Papers.arxiv_2605_11646

end
