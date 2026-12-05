module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bang-Yen Chen, Sharief Deshmukh, Nasser Bin
   Turki, Alina-Daniela Vîlcu, Gabriel-Eduard Vîlcu, "A Rigidity Theorem for Flat Graph
   Hypersurfaces of Variable-Returns-to-Scale Cobb--Douglas Production Functions",
   arXiv:2609.27646, https://arxiv.org/abs/2609.27646. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_27646.HomogeneousClassification
public import Papers.arxiv_2609_27646.VrsWitnesses

import Mathlib.Analysis.Calculus.FDeriv.Norm
import Papers.arxiv_2609_27646.HomogeneousEuler
import Papers.arxiv_2609_27646.HomogeneousPowerClass
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Two-Input Degree-One Flatness and Higher-Dimensional Sharpness Witnesses

Formalization of the two-input specialization and
higher-dimensional sharpness examples (`F₂` and `Fₙ`) from Section 6 (`\label{sec:classification}`,
lines 1558–1601) of Bang-Yen Chen, Sharief Deshmukh, Nasser Bin Turki, Alina-Daniela Vîlcu, and
Gabriel-Eduard Vîlcu, *A Rigidity Theorem for Flat Graph Hypersurfaces of
Variable-Returns-to-Scale Cobb--Douglas Production Functions* (`arXiv:2609.27646`), together with
three-input non-vacuity checks including rank-one locus inhabitation.

## Main declarations

- `Papers.arxiv_2609_27646.isFlatGraphOn_degOne_fin_two`: every `C²` degree-one homogeneous
  function on an open subset of `ℝ²` has a flat graph surface.
- `Papers.arxiv_2609_27646.isFlatGraphOn_sqrt_two_coords`: effective two-input flat degree-one
  example `F₂(x) = √(x₀² + x₁²)` for `2 ≤ n`.
- `Papers.arxiv_2609_27646.not_isFlatGraphOn_euclidNorm`: higher-dimensional sharpness
  counterexample showing `Fₙ(x) = ‖x‖` is positive, `C²`, and degree-one homogeneous on
  `posOrthant n`, yet not flat for `2 < n`.
- `Papers.arxiv_2609_27646.witnessPowerLinear3_flat_and_form`: joint `n = 3` non-vacuous VRS
  power-linear witness.
- `Papers.arxiv_2609_27646.mem_rankOneSet_witnessDegOne3`: explicit `n = 3` point in
  `rankOneSet` for `√(x₀² + x₁²)` on `witnessDomain3`.

## Source correspondence

From `A_Rigidity_Theorem_for_Flat_Graph_Hypersurfaces.tex`
(Section 6, lines 1558–1601):
- `\label{rem:two-input-classification}`:
  `Papers.arxiv_2609_27646.isFlatGraphOn_degOne_fin_two`.
- Sharpness examples `F₂` and `Fₙ` (lines 1568–1587):
  `Papers.arxiv_2609_27646.isFlatGraphOn_sqrt_two_coords`,
  `Papers.arxiv_2609_27646.not_isFlatGraphOn_euclidNorm`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_27646

noncomputable section

open Filter Matrix Set Topology
open TauCeti.PDE (hessianMatrix hessianMatrix_apply)
open scoped ContDiff Gradient InnerProductSpace RealInnerProductSpace

/-- **Two-input degree-one automatic flatness**: for `n = 2`, any `C²` degree-one homogeneous
function `F` on an open set `V ⊆ ℝ²` automatically has a flat graph hypersurface on `V`. -/
theorem isFlatGraphOn_degOne_fin_two
    {V : Set (EuclideanSpace ℝ (Fin 2))} (hV : IsOpen V)
    {F : EuclideanSpace ℝ (Fin 2) → ℝ} (hF : ContDiffOn ℝ 2 F V)
    (hHom : IsHomogeneousOn V 1 F) :
    IsFlatGraphOn V F := by
  have hFlat := isFlatGraphOn_comp_linear_fin_two hV hV (ContinuousLinearMap.id ℝ _) hF
    (Set.mapsTo_id V) hHom
  simpa using hFlat

/-- **Sharpness witness 1 (`n ≥ 2` effective two-input flat example)**: on `posOrthant n`
(for `2 ≤ n`), `F₂(x) = √(x₀² + x₁²)` is strictly positive, `C²`, homogeneous of degree `1`,
depends only on two linear coordinates, and has a flat graph hypersurface. -/
theorem isFlatGraphOn_sqrt_two_coords {n : ℕ} (hn : 2 ≤ n) :
    let F₂ : EuclideanSpace ℝ (Fin n) → ℝ :=
      fun x ↦ √(x ⟨0, by omega⟩ ^ 2 + x ⟨1, by omega⟩ ^ 2)
    (∀ x ∈ posOrthant n, 0 < F₂ x) ∧
    ContDiffOn ℝ 2 F₂ (posOrthant n) ∧
    IsHomogeneousOn (posOrthant n) 1 F₂ ∧
    IsFlatGraphOn (posOrthant n) F₂ := by
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  let A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (EuclideanSpace.proj i₀).smulRight (EuclideanSpace.single 0 (1 : ℝ)) +
      (EuclideanSpace.proj i₁).smulRight (EuclideanSpace.single 1 (1 : ℝ))
  let G : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ √(z 0 ^ 2 + z 1 ^ 2)
  have hA0 (x : EuclideanSpace ℝ (Fin n)) : A x 0 = x i₀ := by
    simp [A]
  have hA1 (x : EuclideanSpace ℝ (Fin n)) : A x 1 = x i₁ := by
    simp [A]
  have hFG (x : EuclideanSpace ℝ (Fin n)) : √(x i₀ ^ 2 + x i₁ ^ 2) = G (A x) := by
    simp [G, hA0, hA1]
  have hAV : Set.MapsTo A (posOrthant n) (posOrthant 2) := by
    intro x hx k
    fin_cases k
    · simpa [hA0] using hx i₀
    · simpa [hA1] using hx i₁
  have hG_pos : ∀ z ∈ posOrthant 2, 0 < G z := by
    intro z hz
    have hSum : 0 < z 0 ^ 2 + z 1 ^ 2 := by positivity [hz 0, hz 1]
    exact Real.sqrt_pos.mpr hSum
  have hG_cd : ContDiffOn ℝ 2 G (posOrthant 2) := by
    refine ContDiffOn.sqrt ?_ fun z hz ↦ ?_
    · exact ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).contDiff.pow 2).contDiffOn.add
        ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).contDiff.pow 2).contDiffOn
    · positivity [hz 0, hz 1]
  have hG_hom : IsHomogeneousOn (posOrthant 2) 1 G := by
    intro z hz t ht _
    simp only [G, PiLp.smul_apply, smul_eq_mul, Real.rpow_one]
    have hFactor : (t * z 0) ^ 2 + (t * z 1) ^ 2 = t ^ 2 * (z 0 ^ 2 + z 1 ^ 2) := by ring
    rw [hFactor, Real.sqrt_mul (pow_nonneg ht.le 2), Real.sqrt_sq ht.le]
  refine ⟨fun x hx ↦ ?_, ?_, ?_, ?_⟩
  · change 0 < √(x i₀ ^ 2 + x i₁ ^ 2)
    rw [hFG]
    exact hG_pos (A x) (hAV hx)
  · exact (hG_cd.comp A.contDiff.contDiffOn hAV).congr fun x _ ↦ hFG x
  · intro x hx t ht htx
    change √((t • x) i₀ ^ 2 + (t • x) i₁ ^ 2) = t ^ (1 : ℝ) * √(x i₀ ^ 2 + x i₁ ^ 2)
    rw [hFG, hFG, map_smul]
    exact hG_hom (A x) (hAV hx) t ht (by rw [← map_smul]; exact hAV htx)
  · have hFlat := isFlatGraphOn_comp_linear_fin_two (isOpen_posOrthant n) (isOpen_posOrthant 2)
      A hG_cd hAV hG_hom
    change IsFlatGraphOn (posOrthant n) (fun x ↦ √(x i₀ ^ 2 + x i₁ ^ 2))
    simpa only [hFG] using hFlat

/-- **Sharpness counterexample (`n > 2` degree-one non-flatness)**: on `posOrthant n` for `2 < n`,
the Euclidean norm `Fₙ(x) = ‖x‖` is strictly positive, `C²`, and homogeneous of degree `1`, yet its
graph hypersurface is NOT flat (`rank D²Fₙ = n - 1 > 1`). -/
theorem not_isFlatGraphOn_euclidNorm {n : ℕ} (hn : 2 < n) :
    let F_n : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ ‖x‖
    (∀ x ∈ posOrthant n, 0 < F_n x) ∧
    ContDiffOn ℝ 2 F_n (posOrthant n) ∧
    IsHomogeneousOn (posOrthant n) 1 F_n ∧
    ¬ IsFlatGraphOn (posOrthant n) F_n := by
  let x₀ : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun _ : Fin n ↦ (1 : ℝ))
  have hx₀ : x₀ ∈ posOrthant n := fun α ↦ by simp [x₀]
  have hF_pos : ∀ x ∈ posOrthant n, 0 < ‖x‖ := by
    intro x hx
    refine norm_pos_iff.mpr fun h0 ↦ ?_
    have hEntry := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v ⟨0, by omega⟩) h0
    have hpos := hx ⟨0, by omega⟩
    simp at hEntry
    linarith
  have hF_cd : ContDiffOn ℝ 2 (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖) (posOrthant n) :=
    contDiffOn_id.norm ℝ fun x hx ↦ norm_pos_iff.mp (hF_pos x hx)
  have hF_hom : IsHomogeneousOn (posOrthant n) 1 (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖) := by
    intro x _ t ht _
    change ‖t • x‖ = t ^ (1 : ℝ) * ‖x‖
    rw [norm_smul, Real.norm_of_nonneg ht.le, Real.rpow_one]
  have hNotFlat : ¬ IsFlatGraphOn (posOrthant n) (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖) := by
    intro hFlat
    rw [isFlatGraphOn_iff] at hFlat
    have hEv : fderiv ℝ (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖) =ᶠ[𝓝 x₀]
        fun x ↦ (‖x‖)⁻¹ • innerSL ℝ x := by
      filter_upwards [(isOpen_posOrthant n).mem_nhds hx₀] with y hy
      have hyPos : 0 < ‖y‖ := hF_pos y hy
      have hSq : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖ ^ 2)
          (2 • innerSL ℝ y) y := by
        simpa [ContinuousLinearMap.comp_id] using (hasFDerivAt_id y).norm_sq
      have hSqrt : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) ↦ √(‖z‖ ^ 2))
          ((1 / (2 * √(‖y‖ ^ 2))) • (2 • innerSL ℝ y)) y :=
        hSq.sqrt (pow_ne_zero 2 hyPos.ne')
      have hNorm : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖)
          ((‖y‖)⁻¹ • innerSL ℝ y) y := by
        have hEq1 : (1 / (2 * √(‖y‖ ^ 2))) • (2 • innerSL ℝ y) = (‖y‖)⁻¹ • innerSL ℝ y := by
          rw [Real.sqrt_sq hyPos.le]
          ext v
          simp only [smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
          field_simp [hyPos.ne']
        rw [hEq1] at hSqrt
        exact hSqrt.congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun z ↦ (Real.sqrt_sq (norm_nonneg z)).symm)
      exact hNorm.fderiv
    have hNormPos0 : 0 < ‖x₀‖ := hF_pos x₀ hx₀
    have hSq0 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖ ^ 2)
        (2 • innerSL ℝ x₀) x₀ := by
      simpa [ContinuousLinearMap.comp_id] using (hasFDerivAt_id x₀).norm_sq
    have hNorm0 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖)
        ((‖x₀‖)⁻¹ • innerSL ℝ x₀) x₀ := by
      have hSqrt : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) ↦ √(‖z‖ ^ 2))
          ((1 / (2 * √(‖x₀‖ ^ 2))) • (2 • innerSL ℝ x₀)) x₀ :=
        hSq0.sqrt (pow_ne_zero 2 hNormPos0.ne')
      have hEq1 : (1 / (2 * √(‖x₀‖ ^ 2))) • (2 • innerSL ℝ x₀) = (‖x₀‖)⁻¹ • innerSL ℝ x₀ := by
        rw [Real.sqrt_sq hNormPos0.le]
        ext v
        simp only [smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
        field_simp [hNormPos0.ne']
      rw [hEq1] at hSqrt
      exact hSqrt.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun z ↦ (Real.sqrt_sq (norm_nonneg z)).symm)
    have hInv0 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) ↦ (‖z‖)⁻¹)
        (-(‖x₀‖ ^ 2)⁻¹ • ((‖x₀‖)⁻¹ • innerSL ℝ x₀)) x₀ :=
      (hasDerivAt_inv hNormPos0.ne').comp_hasFDerivAt x₀ hNorm0
    let innerCLM : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := innerSL ℝ
    have hInnerCLM : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) ↦ innerCLM z) innerCLM x₀ :=
      innerCLM.hasFDerivAt
    have hSndAt : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) ↦ (‖z‖)⁻¹ • innerSL ℝ z)
        ((‖x₀‖)⁻¹ • innerCLM +
          (-(‖x₀‖ ^ 2)⁻¹ • ((‖x₀‖)⁻¹ • innerSL ℝ x₀)).smulRight (innerSL ℝ x₀)) x₀ :=
      hInv0.fun_smul hInnerCLM
    have hSndEq : fderiv ℝ (fderiv ℝ (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖)) x₀ =
        (‖x₀‖)⁻¹ • innerCLM +
          (-(‖x₀‖ ^ 2)⁻¹ • ((‖x₀‖)⁻¹ • innerSL ℝ x₀)).smulRight (innerSL ℝ x₀) :=
      (hSndAt.congr_of_eventuallyEq hEv).fderiv
    let v₁ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, by omega⟩ 1 -
      EuclideanSpace.single ⟨1, by omega⟩ 1
    let v₂ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, by omega⟩ 1 +
      EuclideanSpace.single ⟨1, by omega⟩ 1 - (2 : ℝ) • EuclideanSpace.single ⟨2, by omega⟩ 1
    have h10 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp
    have h02 : (⟨0, by omega⟩ : Fin n) ≠ ⟨2, by omega⟩ := by simp
    have h12 : (⟨1, by omega⟩ : Fin n) ≠ ⟨2, by omega⟩ := by simp
    have hv₁_dot : ⟪x₀, v₁⟫_ℝ = 0 := by
      simp [v₁, x₀, inner_sub_right, EuclideanSpace.inner_single_right]
    have hv₂_dot : ⟪x₀, v₂⟫_ℝ = 0 := by
      simp [v₂, x₀, inner_sub_right, inner_add_right, real_inner_smul_right,
        EuclideanSpace.inner_single_right]
      ring
    have hv₁₂_dot : ⟪v₁, v₂⟫_ℝ = 0 := by
      simp [v₁, v₂, inner_sub_left, inner_sub_right, inner_add_right,
        EuclideanSpace.inner_single_left, h10, h10.symm, h02, h12]
    have hv₁_norm : ⟪v₁, v₁⟫_ℝ = 2 := by
      simp only [v₁, inner_sub_left, inner_sub_right, EuclideanSpace.inner_single_left,
        EuclideanSpace.single, PiLp.single_apply, h10, h10.symm, ↓reduceIte]
      norm_num
    have hv₂_norm : ⟪v₂, v₂⟫_ℝ = 6 := by
      simp only [v₂, inner_sub_left, inner_sub_right, inner_add_left, inner_add_right,
        real_inner_smul_left, real_inner_smul_right, EuclideanSpace.inner_single_left,
        PiLp.smul_apply, smul_eq_mul, EuclideanSpace.single, PiLp.single_apply,
        h10, h10.symm, h02, h02.symm, h12, h12.symm, ↓reduceIte]
      norm_num
    have hCurv := hFlat x₀ hx₀ v₁ v₂ v₂ v₁
    rw [graphRiemannCurvature_eq_hessian (hF_cd.contDiffAt ((isOpen_posOrthant n).mem_nhds hx₀))]
      at hCurv
    have hBil : ∀ a b : EuclideanSpace ℝ (Fin n), ⟪x₀, a⟫_ℝ = 0 →
        fderiv ℝ (fderiv ℝ (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖)) x₀ a b =
          (‖x₀‖)⁻¹ * ⟪a, b⟫_ℝ := by
      intro a b ha
      rw [hSndEq]
      simp only [innerCLM, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
        smul_eq_mul]
      change (‖x₀‖)⁻¹ * ⟪a, b⟫_ℝ +
          -(‖x₀‖ ^ 2)⁻¹ * ((‖x₀‖)⁻¹ * ⟪x₀, a⟫_ℝ) * ⟪x₀, b⟫_ℝ =
        (‖x₀‖)⁻¹ * ⟪a, b⟫_ℝ
      rw [ha]
      ring
    have hv₂₁_dot : ⟪v₂, v₁⟫_ℝ = 0 := by
      rw [real_inner_comm]
      exact hv₁₂_dot
    rw [hBil v₁ v₁ hv₁_dot, hBil v₂ v₂ hv₂_dot, hBil v₁ v₂ hv₁_dot, hBil v₂ v₁ hv₂_dot,
      hv₁_norm, hv₂_norm, hv₁₂_dot, hv₂₁_dot] at hCurv
    have hDen : (1 + ‖∇ (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖) x₀‖ ^ 2) ≠ 0 := by positivity
    have hNum : (‖x₀‖)⁻¹ * 2 * ((‖x₀‖)⁻¹ * 6) - ((‖x₀‖)⁻¹ * 0) * ((‖x₀‖)⁻¹ * 0) = 0 :=
      (div_eq_zero_iff.mp hCurv).resolve_right hDen
    have hPos : 0 < (‖x₀‖)⁻¹ * 2 * ((‖x₀‖)⁻¹ * 6) - ((‖x₀‖)⁻¹ * 0) * ((‖x₀‖)⁻¹ * 0) := by
      have hinv : 0 < (‖x₀‖)⁻¹ := inv_pos.mpr hNormPos0
      linarith [mul_pos (mul_pos hinv two_pos) (mul_pos hinv (by norm_num : (0 : ℝ) < 6))]
    linarith
  exact ⟨hF_pos, hF_cd, hF_hom, hNotFlat⟩

/-- **Joint `n = 3` VRS power-linear witness**: `(x₀ + x₁ + x₂)²` on `witnessDomain3` satisfies
`IsVrsCobbDouglas`, is homogeneous of degree `2 ≠ 0, 1`, has a flat graph hypersurface, and takes
the explicit power-of-linear-form representation `1 * ⟪!₂[1, 1, 1], x⟫_ℝ ^ 2`. -/
theorem witnessPowerLinear3_flat_and_form :
    let c : EuclideanSpace ℝ (Fin 3) := !₂[1, 1, 1]
    IsVrsCobbDouglas witnessDomain3 1 witnessExpSq3 (fun x ↦ (x 0 + x 1 + x 2) ^ 2) ∧
    IsFlatGraphOn witnessDomain3 (fun x ↦ (x 0 + x 1 + x 2) ^ 2) ∧
    (∀ x ∈ witnessDomain3, 0 < ⟪c, x⟫_ℝ) ∧
    (∀ x ∈ witnessDomain3, (x 0 + x 1 + x 2) ^ 2 = 1 * ⟪c, x⟫_ℝ ^ (2 : ℝ)) := by
  let c : EuclideanSpace ℝ (Fin 3) := !₂[1, 1, 1]
  have hcDot : ∀ x ∈ witnessDomain3, ⟪c, x⟫_ℝ = x 0 + x 1 + x 2 := by
    intro x _
    simp [c, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
  have hcPos : ∀ x ∈ witnessDomain3, 0 < ⟪c, x⟫_ℝ := by
    intro x hx
    rw [hcDot x hx]
    linarith [hx.1 0, hx.1 1, hx.1 2]
  have hForm : ∀ x ∈ witnessDomain3, (x 0 + x 1 + x 2) ^ 2 = 1 * ⟪c, x⟫_ℝ ^ (2 : ℝ) := by
    intro x hx
    rw [hcDot x hx, one_mul]
    norm_cast
  have hFlatPow := isFlatGraphOn_iff.mp
    (isFlatGraphOn_power_linear isOpen_witnessDomain3 (C := 1) (β := 2) hcPos)
  have hFlat : IsFlatGraphOn witnessDomain3 (fun x ↦ (x 0 + x 1 + x 2) ^ 2) := by
    rw [isFlatGraphOn_iff]
    intro x hx u v w z
    have hEv : (fun y : EuclideanSpace ℝ (Fin 3) ↦ (y 0 + y 1 + y 2) ^ 2) =ᶠ[𝓝 x]
        fun y ↦ 1 * ⟪c, y⟫_ℝ ^ (2 : ℝ) :=
      Filter.eventually_of_mem (isOpen_witnessDomain3.mem_nhds hx) hForm
    have hGradEq : ∇ (fun y : EuclideanSpace ℝ (Fin 3) ↦ (y 0 + y 1 + y 2) ^ 2) x =
        ∇ (fun y : EuclideanSpace ℝ (Fin 3) ↦ 1 * ⟪c, y⟫_ℝ ^ (2 : ℝ)) x := by
      rw [gradient, gradient, hEv.fderiv_eq]
    have hSndEq : fderiv ℝ (fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 3) ↦ (y 0 + y 1 + y 2) ^ 2)) x =
        fderiv ℝ (fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 3) ↦ 1 * ⟪c, y⟫_ℝ ^ (2 : ℝ))) x := by
      have h1 : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 3) ↦ (y 0 + y 1 + y 2) ^ 2) =ᶠ[𝓝 x]
          fderiv ℝ (fun y ↦ 1 * ⟪c, y⟫_ℝ ^ (2 : ℝ)) := by
        filter_upwards [eventually_eventuallyEq_nhds.mpr hEv] with y hy
        exact hy.fderiv_eq
      exact h1.fderiv_eq
    have hF1 : ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin 3) ↦ (y 0 + y 1 + y 2) ^ 2) x :=
      (isVrsCobbDouglas_witnessPowerLinear3.contDiffOn).contDiffAt
        (isOpen_witnessDomain3.mem_nhds hx)
    have hF2 : ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin 3) ↦ 1 * ⟪c, y⟫_ℝ ^ (2 : ℝ)) x := by
      let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := innerSL ℝ c
      have hCD : ContDiffOn ℝ 2 (fun y ↦ 1 * (L y) ^ (2 : ℝ)) witnessDomain3 :=
        contDiffOn_const.mul fun y hy ↦
          ((Real.contDiffAt_rpow_const_of_ne (hcPos y hy).ne').comp y
            L.contDiff.contDiffAt).contDiffWithinAt
      exact hCD.contDiffAt (isOpen_witnessDomain3.mem_nhds hx)
    have hCurv := hFlatPow x hx u v w z
    rw [graphRiemannCurvature_eq_hessian hF2] at hCurv
    rw [graphRiemannCurvature_eq_hessian hF1, hSndEq, hGradEq]
    exact hCurv
  exact ⟨isVrsCobbDouglas_witnessPowerLinear3, hFlat, hcPos, hForm⟩

/-- Explicit rank-one locus inhabitation: `!₂[2, 1, 1]` lies in `rankOneSet witnessDomain3 Y`
for the non-linear flat degree-one model `Y(x) = √(x₀² + x₁²)`. -/
theorem mem_rankOneSet_witnessDegOne3 :
    (!₂[2, 1, 1] : EuclideanSpace ℝ (Fin 3)) ∈
      rankOneSet witnessDomain3 (fun x ↦ √(x 0 ^ 2 + x 1 ^ 2)) := by
  let Y : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ √(x 0 ^ 2 + x 1 ^ 2)
  let x₀ : EuclideanSpace ℝ (Fin 3) := !₂[2, 1, 1]
  have hx₀ : x₀ ∈ witnessDomain3 := by
    refine ⟨fun α ↦ ?_, ?_⟩
    · fin_cases α <;> simp [x₀]
    · simp [x₀]
  have hDeg := isFlatGraphOn_sqrt_two_coords (n := 3) (by decide : 2 ≤ 3)
  have hCD : ContDiffOn ℝ 2 Y (posOrthant 3) := hDeg.2.1
  have hFlat : IsFlatGraphOn witnessDomain3 Y :=
    hDeg.2.2.2.mono_set witnessDomain3_subset_posOrthant
  have hRankLe : (hessianMatrix Y x₀).rank ≤ 1 :=
    (isFlatGraphOn_iff_rank_hessianMatrix_le_one isOpen_witnessDomain3
      (hCD.mono witnessDomain3_subset_posOrthant)).mp hFlat x₀ hx₀
  let P0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0
  let P1 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 1
  have hSqPos : ∀ y ∈ posOrthant 3, 0 < P0 y ^ 2 + P1 y ^ 2 := fun y hy ↦ by
    change 0 < y 0 ^ 2 + y 1 ^ 2
    positivity [hy 0, hy 1]
  have hHasFd : ∀ y ∈ posOrthant 3,
      HasFDerivAt Y ((Y y)⁻¹ • (P0 y • P0 + P1 y • P1)) y := by
    intro y hy
    have hP01 : HasFDerivAt (fun z ↦ P0 z ^ 2 + P1 z ^ 2)
        ((2 * P0 y) • P0 + (2 * P1 y) • P1) y := by
      simpa [nsmul_eq_mul] using
        ((P0.hasFDerivAt (x := y)).pow 2).fun_add ((P1.hasFDerivAt (x := y)).pow 2)
    have hSqrt := hP01.sqrt (hSqPos y hy).ne'
    refine hSqrt.congr_fderiv ?_
    ext v
    simp only [smul_apply, add_apply, smul_eq_mul]
    have hYpos : Y y ≠ 0 := (Real.sqrt_pos.mpr (hSqPos y hy)).ne'
    change (1 / (2 * Y y)) * ((2 * P0 y) * P0 v + (2 * P1 y) * P1 v) =
      (Y y)⁻¹ * (P0 y * P0 v + P1 y * P1 v)
    field_simp [hYpos]
  have hEv : fderiv ℝ Y =ᶠ[𝓝 x₀] fun y ↦ (Y y)⁻¹ • (P0 y • P0 + P1 y • P1) := by
    filter_upwards [(isOpen_posOrthant 3).mem_nhds (witnessDomain3_subset_posOrthant hx₀)] with y hy
    exact (hHasFd y hy).fderiv
  have hx₀Pos : x₀ ∈ posOrthant 3 := witnessDomain3_subset_posOrthant hx₀
  have hY₀_pos : 0 < Y x₀ := Real.sqrt_pos.mpr (hSqPos x₀ hx₀Pos)
  have hInvAt : HasFDerivAt (fun y ↦ (Y y)⁻¹)
      (-(Y x₀ ^ 2)⁻¹ • ((Y x₀)⁻¹ • (P0 x₀ • P0 + P1 x₀ • P1))) x₀ :=
    (hasDerivAt_inv hY₀_pos.ne').comp_hasFDerivAt x₀ (hHasFd x₀ hx₀Pos)
  have hVecAt : HasFDerivAt (fun y ↦ P0 y • P0 + P1 y • P1)
      (P0.smulRight P0 + P1.smulRight P1) x₀ :=
    (P0.hasFDerivAt.smul_const P0).fun_add (P1.hasFDerivAt.smul_const P1)
  have hSndAt : fderiv ℝ (fderiv ℝ Y) x₀ =
      (Y x₀)⁻¹ • (P0.smulRight P0 + P1.smulRight P1) +
        (-(Y x₀ ^ 2)⁻¹ • ((Y x₀)⁻¹ • (P0 x₀ • P0 + P1 x₀ • P1))).smulRight
          (P0 x₀ • P0 + P1 x₀ • P1) :=
    ((hInvAt.fun_smul hVecAt).congr_of_eventuallyEq hEv).fderiv
  have hP00 : P0 (EuclideanSpace.single 0 (1 : ℝ)) = 1 := by
    change (EuclideanSpace.single (0 : Fin 3) (1 : ℝ) : EuclideanSpace ℝ (Fin 3)) 0 = 1
    simp
  have hP10 : P1 (EuclideanSpace.single 0 (1 : ℝ)) = 0 := by
    change (EuclideanSpace.single (0 : Fin 3) (1 : ℝ) : EuclideanSpace ℝ (Fin 3)) 1 = 0
    simp
  have hY₀_sq : Y x₀ ^ 2 = 5 := by
    have hsum : x₀ 0 ^ 2 + x₀ 1 ^ 2 = 5 := by
      simp [x₀]
      norm_num
    change (√(x₀ 0 ^ 2 + x₀ 1 ^ 2)) ^ 2 = 5
    rw [Real.sq_sqrt (by linarith), hsum]
  have hPx0 : P0 x₀ = 2 := by simp [P0, x₀]
  have hPx1 : P1 x₀ = 1 := by simp [P1, x₀]
  have h00_pos : 0 < hessianMatrix Y x₀ 0 0 := by
    rw [hessianMatrix_apply, hSndAt]
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul,
      hP00, hP10, hPx0, hPx1, mul_one, mul_zero, add_zero]
    rw [hY₀_sq]
    have hinv : 0 < (Y x₀)⁻¹ := inv_pos.mpr hY₀_pos
    linarith
  have hRankGe : 1 ≤ (hessianMatrix Y x₀).rank := by
    rw [Matrix.le_rank_iff_exists_det_submatrix_ne_zero]
    let r0 : Fin 1 ↪ Fin 3 := ⟨fun _ ↦ 0, fun a b _ ↦ Subsingleton.elim a b⟩
    refine ⟨r0, r0, ?_⟩
    have hr0 : r0 default = 0 := rfl
    rw [Matrix.det_unique, Matrix.submatrix_apply, hr0]
    exact h00_pos.ne'
  exact mem_rankOneSet_iff.mpr ⟨hx₀, le_antisymm hRankLe hRankGe⟩

end

end Papers.arxiv_2609_27646
