module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Terence L. J. Harris, Pertti Mattila, "On
   the parabolic Hausdorff dimension of orthogonal projections", arXiv:2606.27191,
   https://arxiv.org/abs/2606.27191. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_27191.GeneralLineAndBundle

import Mathlib.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Analysis.Normed.Module.Normalize.Measurable

/-!
# Sphere-Bundle Grassmannian Measure $\lambda_{n+1, m}$ and Collar Exhaustion

Constructs the canonical sphere-bundle probability measure $\lambda_{n+1, m}$ on $G(n + 1, m)$
for $2 \le m \le n$, verifies its disintegration formula against $\gamma_{n, m - 1}$ and the
uniform sphere measures on $(W \times \{0\})^\perp \cap S^n$, defines the open collar exhaustion
$G_c$, and proves $\gamma_{n+1, m}$-almost-everywhere collar exhaustion `\eqref{G-H}` under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2606_27191.liftOrth`,
  `Papers.arxiv_2606_27191.bundleGrassmannianMeasure`,
  `Papers.arxiv_2606_27191.lintegral_bundleGrassmannianMeasure`,
  `Papers.arxiv_2606_27191.bundleGrassmannianMeasure_apply`: lifted $O(n)$ action, bundle
  probability measure $\lambda_{n+1, m}$, and disintegration formula.
- `Papers.arxiv_2606_27191.bundleCollar`,
  `Papers.arxiv_2606_27191.grassmannianMeasure_compl_iUnion_bundleCollar_eq_zero`: open collar
  sets $G_c$ and exhaustion of $G(n + 1, m)$ modulo $\gamma_{n+1, m}$-null sets.

## Source correspondence

- `main.tex` (`arXiv:2606.27191`):
  - Section 5 (`\label{Projections onto general subspaces}`, `lines 456–468`): measure
    $\lambda_{n+1, m}$ (`\eqref{lambda}`, `line 460`) and collar sets $G_c$ and exhaustion
    (`\eqref{G-H}`, `lines 463–468`).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2606_27191

open Filter MeasureTheory Metric Module ProbabilityTheory Set Topology
open scoped ENNReal NNReal InnerProductSpace Matrix

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)
private abbrev Grass (n m : ℕ) := projectionGrassmannian (EuclideanSpace ℝ (Fin n)) m

/-! ### 1. Lifted $O(n)$ Action and Bundle Measure $\lambda_{n+1, m}$ -/

section BundleMeasure

private def liftOrthMatrix {n : ℕ} (Q : Matrix.orthogonalGroup (Fin n) ℝ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun i j ↦ Fin.lastCases (if j = Fin.last n then 1 else 0)
    (fun i' ↦ Fin.lastCases 0 (fun j' ↦ (Q : Matrix (Fin n) (Fin n) ℝ) i' j') j) i

private lemma liftOrthMatrix_mul_transpose {n : ℕ}
    (Q : Matrix.orthogonalGroup (Fin n) ℝ) :
    liftOrthMatrix Q * (liftOrthMatrix Q)ᵀ = 1 := by
  have hQQ : (Q : Matrix (Fin n) (Fin n) ℝ) * (Q : Matrix (Fin n) (Fin n) ℝ)ᵀ = 1 :=
    (Matrix.mem_orthogonalGroup_iff _ _).1 Q.2
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
  refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j
  · simp [liftOrthMatrix]
  · simp [liftOrthMatrix, (Fin.castSucc_lt_last j').ne.symm]
  · simp [liftOrthMatrix, (Fin.castSucc_lt_last i').ne]
  · have hij := congrFun (congrFun hQQ i') j'
    simpa [liftOrthMatrix, Matrix.mul_apply, Matrix.one_apply, Fin.castSucc_inj] using hij

private lemma liftOrthMatrix_one {n : ℕ} :
    liftOrthMatrix (1 : Matrix.orthogonalGroup (Fin n) ℝ) = 1 := by
  ext i j
  refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j
  · simp [liftOrthMatrix]
  · simp [liftOrthMatrix, (Fin.castSucc_lt_last j').ne, (Fin.castSucc_lt_last j').ne.symm]
  · simp [liftOrthMatrix, (Fin.castSucc_lt_last i').ne]
  · simp [liftOrthMatrix, Matrix.one_apply, Fin.castSucc_inj]

private lemma liftOrthMatrix_mul {n : ℕ}
    (Q₁ Q₂ : Matrix.orthogonalGroup (Fin n) ℝ) :
    liftOrthMatrix (Q₁ * Q₂) = liftOrthMatrix Q₁ * liftOrthMatrix Q₂ := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
  refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j
  · simp [liftOrthMatrix]
  · simp [liftOrthMatrix, (Fin.castSucc_lt_last j').ne]
  · simp [liftOrthMatrix]
  · simp [liftOrthMatrix, Matrix.mul_apply]

/-- Canonical block embedding $O(n) \hookrightarrow O(n + 1)$ acting as $Q$ on horizontal spatial
coordinates and fixing the vertical coordinate. -/
def liftOrth {n : ℕ} :
    Matrix.orthogonalGroup (Fin n) ℝ →* Matrix.orthogonalGroup (Fin (n + 1)) ℝ where
  toFun Q :=
    ⟨liftOrthMatrix Q, (Matrix.mem_orthogonalGroup_iff _ _).2 (liftOrthMatrix_mul_transpose Q)⟩
  map_one' := Subtype.ext liftOrthMatrix_one
  map_mul' Q₁ Q₂ := Subtype.ext (liftOrthMatrix_mul Q₁ Q₂)

/-- Continuity of `liftOrth : O(n) → O(n + 1)`. -/
@[continuity, fun_prop]
theorem continuous_liftOrth (n : ℕ) : Continuous (liftOrth (n := n)) := by
  refine continuous_induced_rng.2 (continuous_pi fun i ↦ continuous_pi fun j ↦ ?_)
  refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j
  · simpa [liftOrth, liftOrthMatrix] using continuous_const
  · simpa [liftOrth, liftOrthMatrix, (Fin.castSucc_lt_last j').ne] using continuous_const
  · simpa [liftOrth, liftOrthMatrix] using continuous_const
  · have h1 : Continuous fun Q : Matrix.orthogonalGroup (Fin n) ℝ ↦
        (Q : Matrix (Fin n) (Fin n) ℝ) i' :=
      (continuous_apply i').comp continuous_subtype_val
    have h2 : Continuous fun Q : Matrix.orthogonalGroup (Fin n) ℝ ↦
        (Q : Matrix (Fin n) (Fin n) ℝ) i' j' :=
      (continuous_apply j').comp h1
    simpa [liftOrth, liftOrthMatrix] using h2

/-- Action of `orthToLinearIsometryEquiv (liftOrth Q)` on `EuclideanSpace ℝ (Fin (n + 1))`. -/
theorem orthToLinearIsometryEquiv_liftOrth_apply {n : ℕ}
    (Q : Matrix.orthogonalGroup (Fin n) ℝ) (p : EuclideanSpace ℝ (Fin (n + 1))) :
    orthToLinearIsometryEquiv (liftOrth Q) p =
      mkSpaceTime (orthToLinearIsometryEquiv Q (spatialPart p)) (timePart p) := by
  ext i
  rw [orthToLinearIsometryEquiv_apply]
  refine Fin.lastCases ?_ (fun i' ↦ ?_) i
  · change ((liftOrthMatrix Q) *ᵥ p.ofLp) (Fin.last n) = _
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc]
    simp [liftOrthMatrix, timePart_apply, mkSpaceTime_def]
  · change ((liftOrthMatrix Q) *ᵥ p.ofLp) (Fin.castSucc i') = _
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc]
    simp [liftOrthMatrix, orthToLinearIsometryEquiv_apply, Matrix.mulVec, dotProduct,
      mkSpaceTime_def]

/-- Action of `(orthToLinearIsometryEquiv (liftOrth Q)).symm` on
`EuclideanSpace ℝ (Fin (n + 1))`. -/
@[simp]
theorem orthToLinearIsometryEquiv_liftOrth_symm_apply {n : ℕ}
    (Q : Matrix.orthogonalGroup (Fin n) ℝ) (p : EuclideanSpace ℝ (Fin (n + 1))) :
    (orthToLinearIsometryEquiv (liftOrth Q)).symm p =
      mkSpaceTime ((orthToLinearIsometryEquiv Q).symm (spatialPart p)) (timePart p) := by
  rw [← LinearIsometryEquiv.coe_inv, ← map_inv, ← map_inv,
    orthToLinearIsometryEquiv_liftOrth_apply]
  simp only [← LinearIsometryEquiv.coe_inv, ← map_inv]

/-- `orthToLinearIsometryEquiv (liftOrth Q)` fixes `verticalUnit n`. -/
theorem orthToLinearIsometryEquiv_liftOrth_verticalUnit {n : ℕ}
    (Q : Matrix.orthogonalGroup (Fin n) ℝ) :
    orthToLinearIsometryEquiv (liftOrth Q) (verticalUnit n) = verticalUnit n := by
  rw [orthToLinearIsometryEquiv_liftOrth_apply, spatialPart_verticalUnit, map_zero,
    timePart_verticalUnit, mkSpaceTime_def, map_zero, zero_add, one_smul]

private lemma liftHorizontalProj_orthConjProj {n k : ℕ}
    (Q : Matrix.orthogonalGroup (Fin n) ℝ) (W : Grass n k) :
    liftHorizontalProj (orthConjProj Q W) =
      orthConjProj (liftOrth Q) (liftHorizontalProj W) := by
  apply Subtype.ext; refine ContinuousLinearMap.ext fun p ↦ ?_
  simp only [liftHorizontalProj_apply, orthConjProj_apply,
    orthToLinearIsometryEquiv_liftOrth_symm_apply, spatialPart_mkSpaceTime,
    orthToLinearIsometryEquiv_liftOrth_apply, timePart_mkSpaceTime]

private def orthSubspaceAct {n k : ℕ} (Q : Matrix.orthogonalGroup (Fin n) ℝ) (W : Grass n k) :
    ↥(orthSubspace W) ≃ₗᵢ[ℝ] ↥(orthSubspace (orthConjProj Q W)) where
  toFun p := ⟨orthToLinearIsometryEquiv (liftOrth Q) p.1, by
    have hmem := mem_orthSubspace_iff.mp p.2
    rw [mem_orthSubspace_iff, orthToLinearIsometryEquiv_liftOrth_apply, spatialPart_mkSpaceTime,
      orthConjProj_apply, LinearIsometryEquiv.symm_apply_apply, hmem, map_zero]⟩
  invFun q := ⟨(orthToLinearIsometryEquiv (liftOrth Q)).symm q.1, by
    have hmem := mem_orthSubspace_iff.mp q.2
    rw [mem_orthSubspace_iff, orthToLinearIsometryEquiv_liftOrth_symm_apply,
      spatialPart_mkSpaceTime]
    have h := congrArg (orthToLinearIsometryEquiv Q).symm hmem
    rw [map_zero] at h
    rw [orthConjProj_apply, LinearIsometryEquiv.symm_apply_apply] at h
    exact h⟩
  left_inv p := by ext1; exact (orthToLinearIsometryEquiv (liftOrth Q)).symm_apply_apply p.1
  right_inv q := by ext1; exact (orthToLinearIsometryEquiv (liftOrth Q)).apply_symm_apply q.1
  map_add' p q := by ext1; exact map_add _ p.1 q.1
  map_smul' c p := by ext1; exact map_smul _ c p.1
  norm_map' p := (orthToLinearIsometryEquiv (liftOrth Q)).norm_map p.1

private def orthSpherePairAct {n k : ℕ} (Q : Matrix.orthogonalGroup (Fin n) ℝ) (W : Grass n k) :
    sphere (0 : orthSubspace W) 1 → sphere (0 : orthSubspace (orthConjProj Q W)) 1 :=
  Subtype.map (orthSubspaceAct Q W) fun _ he ↦ by
    simpa [mem_sphere_zero_iff_norm] using he

private lemma orthConjProj_liftOrth_planeFromPair {n m : ℕ} (hm : 1 ≤ m)
    (Q : Matrix.orthogonalGroup (Fin n) ℝ) (W : Grass n (m - 1))
    (e : sphere (0 : orthSubspace W) 1) :
    orthConjProj (liftOrth Q) (planeFromPair hm W e) =
      planeFromPair hm (orthConjProj Q W) (orthSpherePairAct Q W e) := by
  apply Subtype.ext; refine ContinuousLinearMap.ext fun p ↦ ?_
  let U := orthToLinearIsometryEquiv (liftOrth Q)
  have h1 : (orthConjProj (liftOrth Q) (liftHorizontalProj W)).1 p =
      (liftHorizontalProj (orthConjProj Q W)).1 p := by
    rw [← liftHorizontalProj_orthConjProj]
  have he_val : ((orthSpherePairAct Q W e : sphere (0 : orthSubspace (orthConjProj Q W)) 1) :
      Euc (n + 1)) = U e.1.1 := rfl
  simp only [orthConjProj_apply, planeFromPair_apply, map_add, map_smul, he_val]
  rw [← orthConjProj_apply (liftOrth Q) (liftHorizontalProj W) p, h1, ← U.inner_map_eq_flip e.1.1 p]

private lemma map_orthogonalProjection_stdGaussian {n k : ℕ} (W : Grass n k) :
    (ProbabilityTheory.stdGaussian (Euc (n + 1))).map
        (orthSubspace W).orthogonalProjectionOnto =
      ProbabilityTheory.stdGaussian (orthSubspace W) := by
  let S := orthSubspace W
  let d₁ := Module.finrank ℝ S
  let d₂ := Module.finrank ℝ Sᗮ
  let b₁ : OrthonormalBasis (Fin d₁) ℝ S := stdOrthonormalBasis ℝ S
  let b₂ : OrthonormalBasis (Fin d₂) ℝ Sᗮ := stdOrthonormalBasis ℝ Sᗮ
  let v : Fin d₁ ⊕ Fin d₂ → Euc (n + 1) := Sum.elim (fun i ↦ (b₁ i).1) (fun j ↦ (b₂ j).1)
  have hv : Orthonormal ℝ v := by
    refine ⟨fun x ↦ ?_, fun x y hne ↦ ?_⟩
    · rcases x with i | j; exacts [b₁.orthonormal.1 i, b₂.orthonormal.1 j]
    · rcases x with i₁ | j₁ <;> rcases y with i₂ | j₂
      · exact b₁.orthonormal.2 fun h ↦ hne (congrArg Sum.inl h)
      · exact (Submodule.mem_orthogonal S _).mp (b₂ j₂).2 (b₁ i₁) (b₁ i₁).2
      · rw [real_inner_comm]
        exact (Submodule.mem_orthogonal S _).mp (b₂ j₁).2 (b₁ i₂) (b₁ i₂).2
      · exact b₂.orthonormal.2 fun h ↦ hne (congrArg Sum.inr h)
  have hspan : ⊤ ≤ Submodule.span ℝ (Set.range v) := by
    refine (Submodule.eq_top_of_finrank_eq ?_).ge
    rw [finrank_span_eq_card hv.linearIndependent, Fintype.card_sum, Fintype.card_fin,
      Fintype.card_fin]
    exact Submodule.finrank_add_finrank_orthogonal S
  let b : OrthonormalBasis (Fin d₁ ⊕ Fin d₂) ℝ (Euc (n + 1)) := OrthonormalBasis.mk hv hspan
  have hb_inl : ∀ i : Fin d₁, S.orthogonalProjectionOnto (b (Sum.inl i)) = b₁ i := fun i ↦ by
    rw [OrthonormalBasis.coe_mk]
    exact S.orthogonalProjectionOnto_mem_subspace_eq_self (b₁ i)
  have hb_inr : ∀ j : Fin d₂, S.orthogonalProjectionOnto (b (Sum.inr j)) = 0 := fun j ↦ by
    rw [OrthonormalBasis.coe_mk]
    exact S.orthogonalProjectionOnto_apply_of_mem_orthogonal (b₂ j).2
  let μsum : Measure (Fin d₁ ⊕ Fin d₂ → ℝ) := Measure.pi fun _ ↦ gaussianReal 0 1
  let μ₁ : Measure (Fin d₁ → ℝ) := Measure.pi fun _ ↦ gaussianReal 0 1
  let proj : (Fin d₁ ⊕ Fin d₂ → ℝ) → (Fin d₁ → ℝ) := fun x i ↦ x (Sum.inl i)
  have hproj_meas : Measurable proj := Measurable.of_eval fun i ↦ measurable_pi_apply (Sum.inl i)
  have hpi : μsum.map proj = μ₁ := by
    symm
    refine Measure.pi_eq fun s hs ↦ ?_
    rw [Measure.map_apply hproj_meas (MeasurableSet.univ_pi hs)]
    have hpre : proj ⁻¹' Set.pi Set.univ s = Set.pi Set.univ (Sum.elim s fun _ ↦ Set.univ) := by
      ext x; simp [proj, Sum.forall]
    rw [hpre, Measure.pi_pi, Fintype.prod_sum_type]
    simp
  have hmap_op : (fun x : Fin d₁ ⊕ Fin d₂ → ℝ ↦
        S.orthogonalProjectionOnto (∑ i, x i • b i)) =
      (fun y : Fin d₁ → ℝ ↦ ∑ i, y i • b₁ i) ∘ proj := by
    funext x
    simp only [Function.comp_apply, Fintype.sum_sum_type, proj]
    rw [map_add, map_sum, map_sum]
    simp [hb_inl, hb_inr]
  have hm_sum : Measurable (fun x : Fin d₁ ⊕ Fin d₂ → ℝ ↦ ∑ i, x i • b i) := by fun_prop
  have hm_sub : Measurable (fun y : Fin d₁ → ℝ ↦ ∑ i, y i • b₁ i) := by fun_prop
  rw [ProbabilityTheory.stdGaussian_eq_map_pi_orthonormalBasis b,
    ProbabilityTheory.stdGaussian_eq_map_pi_orthonormalBasis b₁,
    Measure.map_map S.orthogonalProjectionOnto.continuous.measurable hm_sum,
    show S.orthogonalProjectionOnto ∘ (fun x : Fin d₁ ⊕ Fin d₂ → ℝ ↦ ∑ i, x i • b i) =
      (fun y : Fin d₁ → ℝ ↦ ∑ i, y i • b₁ i) ∘ proj from hmap_op,
    ← Measure.map_map hm_sub hproj_meas, hpi]

private lemma lintegral_sphere_eq_lintegral_stdGaussian {n m : ℕ} (hm : 1 ≤ m)
    (W : Grass n (m - 1)) {f : Grass (n + 1) m → ℝ≥0∞} (hf : Measurable f) :
    let e₀ : sphere (0 : Euc (n + 1)) 1 := ⟨verticalUnit n, by simp⟩
    let fext : (Euc (n + 1) →L[ℝ] Euc (n + 1)) → ℝ≥0∞ := by
      classical exact fun A ↦ if h : A ∈ projectionGrassmannian (Euc (n + 1)) m then f ⟨A, h⟩ else 0
    ∫⁻ e, f (planeFromPair hm W e) ∂(TauCeti.Probability.uniformSphereMeasure (orthSubspace W)) =
      ∫⁻ v : Euc (n + 1), fext ((liftHorizontalProj W).1 + ContinuousLinearMap.smulRight
        (innerSL ℝ (TauCeti.sphereDirection e₀ ((liftHorizontalProj W).1.orthCompl v)).1)
        (TauCeti.sphereDirection e₀ ((liftHorizontalProj W).1.orthCompl v)).1)
        ∂(ProbabilityTheory.stdGaussian (Euc (n + 1))) := by
  classical
  dsimp only
  let e₀ : sphere (0 : Euc (n + 1)) 1 := ⟨verticalUnit n, by simp⟩
  let eW : sphere (0 : orthSubspace W) 1 :=
    ⟨⟨verticalUnit n, verticalUnit_mem_orthSubspace W⟩, by simp⟩
  rw [← TauCeti.Probability.stdGaussian_map_sphereDirection eW,
    ← map_orthogonalProjection_stdGaussian W,
    Measure.map_map (TauCeti.measurable_sphereDirection eW)
      (orthSubspace W).orthogonalProjectionOnto.continuous.measurable,
    lintegral_map (f := fun e ↦ f (planeFromPair hm W e))
      (hf.comp (continuous_planeFromPair hm W).measurable)
      ((TauCeti.measurable_sphereDirection eW).comp
        (orthSubspace W).orthogonalProjectionOnto.continuous.measurable)]
  refine lintegral_congr fun v ↦ ?_
  have hproj_coe : ((orthSubspace W).orthogonalProjectionOnto v : Euc (n + 1)) =
      (liftHorizontalProj W).1.orthCompl v := by
    rw [← starProjection_orthSubspace]; rfl
  have hdir_coe : ((TauCeti.sphereDirection eW ((orthSubspace W).orthogonalProjectionOnto v) :
      sphere (0 : orthSubspace W) 1) : Euc (n + 1)) =
      (TauCeti.sphereDirection e₀ ((liftHorizontalProj W).1.orthCompl v)).1 := by
    by_cases hv : (orthSubspace W).orthogonalProjectionOnto v = 0
    · have hv' : (liftHorizontalProj W).1.orthCompl v = 0 := by rw [← hproj_coe, hv]; rfl
      rw [hv, hv', TauCeti.sphereDirection_zero, TauCeti.sphereDirection_zero]
    · have hv' : (liftHorizontalProj W).1.orthCompl v ≠ 0 := by
        intro h0; exact hv (Subtype.ext (by rw [hproj_coe, h0]; rfl))
      rw [TauCeti.coe_sphereDirection_of_ne_zero (e := e₀) hv']
      have h1 := TauCeti.coe_sphereDirection_of_ne_zero (e := eW) hv
      have h2 := congrArg Subtype.val h1
      change (TauCeti.sphereDirection eW ((orthSubspace W).orthogonalProjectionOnto v) :
          Euc (n + 1)) = ‖(orthSubspace W).orthogonalProjectionOnto v‖⁻¹ •
            ((orthSubspace W).orthogonalProjectionOnto v : Euc (n + 1)) at h2
      rw [h2, ← Submodule.norm_coe, hproj_coe]
      rfl
  have hop : (planeFromPair hm W
      (TauCeti.sphereDirection eW ((orthSubspace W).orthogonalProjectionOnto v))).1 =
      (liftHorizontalProj W).1 + ContinuousLinearMap.smulRight
        (innerSL ℝ (TauCeti.sphereDirection e₀ ((liftHorizontalProj W).1.orthCompl v)).1)
        (TauCeti.sphereDirection e₀ ((liftHorizontalProj W).1.orthCompl v)).1 := by
    rw [planeFromPair_def, hdir_coe]
  have hmem : (liftHorizontalProj W).1 + ContinuousLinearMap.smulRight
      (innerSL ℝ (TauCeti.sphereDirection e₀ ((liftHorizontalProj W).1.orthCompl v)).1)
      (TauCeti.sphereDirection e₀ ((liftHorizontalProj W).1.orthCompl v)).1 ∈
      projectionGrassmannian (Euc (n + 1)) m := by
    rw [← hop]; exact (planeFromPair hm W _).2
  rw [dite_eq_left hmem]
  congr 1; exact Subtype.ext hop

private lemma measurable_lintegral_planeFromPair {n m : ℕ} (hm : 1 ≤ m)
    {f : Grass (n + 1) m → ℝ≥0∞} (hf : Measurable f) :
    Measurable fun W : Grass n (m - 1) ↦ ∫⁻ e, f (planeFromPair hm W e)
      ∂(TauCeti.Probability.uniformSphereMeasure (orthSubspace W)) := by
  classical
  let e₀ : sphere (0 : Euc (n + 1)) 1 := ⟨verticalUnit n, by simp⟩
  let fext : (Euc (n + 1) →L[ℝ] Euc (n + 1)) → ℝ≥0∞ :=
    fun A ↦ if h : A ∈ projectionGrassmannian (Euc (n + 1)) m then f ⟨A, h⟩ else 0
  have hfext : Measurable fext :=
    Measurable.dite hf measurable_const measurableSet_projectionGrassmannian
  have hdir_meas : Measurable fun p : Grass n (m - 1) × Euc (n + 1) ↦
      (TauCeti.sphereDirection e₀ ((liftHorizontalProj p.1).1.orthCompl p.2)).1 := by
    have hcont_lift : Continuous fun W : Grass n (m - 1) ↦ (liftHorizontalProj W).1.orthCompl :=
      continuous_const.sub (continuous_liftHorizontalProj_val n (m - 1))
    have hcont_ev : Continuous fun p : Grass n (m - 1) × Euc (n + 1) ↦
        (liftHorizontalProj p.1).1.orthCompl p.2 :=
      isBoundedBilinearMap_apply.continuous.comp
        ((hcont_lift.comp continuous_fst).prodMk continuous_snd)
    exact continuous_subtype_val.measurable.comp
      ((TauCeti.measurable_sphereDirection e₀).comp hcont_ev.measurable)
  have hop_meas : Measurable fun p : Grass n (m - 1) × Euc (n + 1) ↦
      (liftHorizontalProj p.1).1 + ContinuousLinearMap.smulRight
        (innerSL ℝ (TauCeti.sphereDirection e₀ ((liftHorizontalProj p.1).1.orthCompl p.2)).1)
        (TauCeti.sphereDirection e₀ ((liftHorizontalProj p.1).1.orthCompl p.2)).1 := by
    have hcont_lift : Continuous fun p : Grass n (m - 1) × Euc (n + 1) ↦
        (liftHorizontalProj p.1).1 :=
      (continuous_liftHorizontalProj_val n (m - 1)).comp continuous_fst
    have hlin : Measurable fun p : Grass n (m - 1) × Euc (n + 1) ↦
        innerSL ℝ (TauCeti.sphereDirection e₀ ((liftHorizontalProj p.1).1.orthCompl p.2)).1 :=
      (innerSL ℝ : Euc (n + 1) →L[ℝ] Euc (n + 1) →L[ℝ] ℝ).continuous.measurable.comp hdir_meas
    exact hcont_lift.measurable.add
      ((ContinuousLinearMap.smulRightL ℝ (Euc (n + 1)) (Euc (n + 1))).continuous₂.measurable.comp
        (hlin.prodMk hdir_meas))
  have heq : (fun W : Grass n (m - 1) ↦ ∫⁻ e, f (planeFromPair hm W e)
        ∂(TauCeti.Probability.uniformSphereMeasure (orthSubspace W))) =
      fun W ↦ ∫⁻ v, fext ((liftHorizontalProj W).1 + ContinuousLinearMap.smulRight
        (innerSL ℝ (TauCeti.sphereDirection e₀ ((liftHorizontalProj W).1.orthCompl v)).1)
        (TauCeti.sphereDirection e₀ ((liftHorizontalProj W).1.orthCompl v)).1)
        ∂(ProbabilityTheory.stdGaussian (Euc (n + 1))) :=
    funext fun W ↦ lintegral_sphere_eq_lintegral_stdGaussian hm W hf
  rw [heq]
  exact (hfext.comp hop_meas).lintegral_prod_right'

/-- The canonical sphere-bundle probability measure $\lambda_{n+1, m}$ on $G(n + 1, m)$ for
$2 \le m \le n$. -/
def bundleGrassmannianMeasure (n m : ℕ) (hm2 : 2 ≤ m) (hmn : m ≤ n) :
    Measure (projectionGrassmannian (EuclideanSpace ℝ (Fin (n + 1))) m) :=
  let W₀ := stdCoordProj n (m - 1) (by omega)
  ((orthogonalHaarProbMeasure n).prod
    (TauCeti.Probability.uniformSphereMeasure (orthSubspace W₀))).map
    fun p ↦ orthConjProj (liftOrth p.1) (planeFromPair (by omega) W₀ p.2)

private lemma continuous_bundleParamMap {n m : ℕ} (hm2 : 2 ≤ m) (hmn : m ≤ n) :
    Continuous fun p : Matrix.orthogonalGroup (Fin n) ℝ ×
        sphere (0 : orthSubspace (stdCoordProj n (m - 1) (by omega))) 1 ↦
      orthConjProj (liftOrth p.1)
        (planeFromPair (by omega) (stdCoordProj n (m - 1) (by omega)) p.2) :=
  (continuous_orthConjProj (n + 1) m).comp
    ((continuous_liftOrth n).prodMap (continuous_planeFromPair (by omega) _))

/-- `bundleGrassmannianMeasure n m hm2 hmn` is a probability measure. -/
instance instIsProbabilityMeasureBundleGrassmannianMeasure (n m : ℕ) (hm2 : 2 ≤ m)
    (hmn : m ≤ n) :
    IsProbabilityMeasure (bundleGrassmannianMeasure n m hm2 hmn) := by
  let W₀ := stdCoordProj n (m - 1) (by omega)
  have hfin_val : Module.finrank ℝ (orthSubspace W₀) = n + 1 - (m - 1) :=
    finrank_orthSubspace (by omega) W₀
  have : Nontrivial (orthSubspace W₀) :=
    Module.nontrivial_of_finrank_pos (by rw [hfin_val]; omega)
  exact (Measure.isProbabilityMeasure_map_iff
    (continuous_bundleParamMap hm2 hmn).measurable.aemeasurable).2 inferInstance

/-- Disintegration formula for Lebesgue integrals against $\lambda_{n+1, m}$. -/
theorem lintegral_bundleGrassmannianMeasure {n m : ℕ} (hm2 : 2 ≤ m) (hmn : m ≤ n)
    {f : projectionGrassmannian (EuclideanSpace ℝ (Fin (n + 1))) m → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ P, f P ∂(bundleGrassmannianMeasure n m hm2 hmn) =
      ∫⁻ W, ∫⁻ e, f (planeFromPair (by omega) W e)
        ∂(TauCeti.Probability.uniformSphereMeasure (orthSubspace W))
        ∂(grassmannianMeasure n (m - 1) (by omega)) := by
  let W₀ := stdCoordProj n (m - 1) (by omega)
  have hfin_val : Module.finrank ℝ (orthSubspace W₀) = n + 1 - (m - 1) :=
    finrank_orthSubspace (by omega) W₀
  have : Nontrivial (orthSubspace W₀) :=
    Module.nontrivial_of_finrank_pos (by rw [hfin_val]; omega)
  let Φ : Matrix.orthogonalGroup (Fin n) ℝ × sphere (0 : orthSubspace W₀) 1 → Grass (n + 1) m :=
    fun p ↦ orthConjProj (liftOrth p.1) (planeFromPair (by omega) W₀ p.2)
  have hΦ_meas : Measurable Φ := (continuous_bundleParamMap hm2 hmn).measurable
  change ∫⁻ P, f P ∂(((orthogonalHaarProbMeasure n).prod
    (TauCeti.Probability.uniformSphereMeasure (orthSubspace W₀))).map Φ) = _
  rw [lintegral_map hf hΦ_meas,
    lintegral_prod (fun p ↦ f (Φ p)) (hf.comp hΦ_meas).aemeasurable]
  have hinner : ∀ Q : Matrix.orthogonalGroup (Fin n) ℝ,
      (∫⁻ e₀, f (Φ (Q, e₀)) ∂(TauCeti.Probability.uniformSphereMeasure (orthSubspace W₀))) =
        ∫⁻ e, f (planeFromPair (by omega) (orthConjProj Q W₀) e)
          ∂(TauCeti.Probability.uniformSphereMeasure (orthSubspace (orthConjProj Q W₀))) :=
    fun Q ↦ by
      have hact : ∀ e₀, f (Φ (Q, e₀)) =
          f (planeFromPair (by omega) (orthConjProj Q W₀) (orthSpherePairAct Q W₀ e₀)) :=
        fun e₀ ↦ congrArg f (orthConjProj_liftOrth_planeFromPair (by omega) Q W₀ e₀)
      have hmeas_act : Measurable (orthSpherePairAct Q W₀) :=
        (Continuous.subtype_mk ((orthSubspaceAct Q W₀).continuous.comp continuous_subtype_val)
          _).measurable
      have hfinQ_val : Module.finrank ℝ (orthSubspace (orthConjProj Q W₀)) = n + 1 - (m - 1) :=
        finrank_orthSubspace (by omega) (orthConjProj Q W₀)
      have : Nontrivial (orthSubspace (orthConjProj Q W₀)) :=
        Module.nontrivial_of_finrank_pos (by rw [hfinQ_val]; omega)
      simp_rw [hact]
      rw [← lintegral_map (f := fun e ↦ f (planeFromPair (by omega) (orthConjProj Q W₀) e))
        (hf.comp (continuous_planeFromPair (by omega) _).measurable) hmeas_act]
      dsimp only [orthSpherePairAct]
      rw [(orthSubspaceAct Q W₀).map_uniformSphereMeasure]
  simp_rw [hinner]
  rw [grassmannianMeasure_def, lintegral_map (measurable_lintegral_planeFromPair (by omega) hf)
    (measurable_orthConjProj_left W₀)]

/-- Measure of a Borel set under $\lambda_{n+1, m}$ (`\eqref{lambda}`). -/
theorem bundleGrassmannianMeasure_apply {n m : ℕ} (hm2 : 2 ≤ m) (hmn : m ≤ n)
    {E : Set (projectionGrassmannian (EuclideanSpace ℝ (Fin (n + 1))) m)} (hE : MeasurableSet E) :
    bundleGrassmannianMeasure n m hm2 hmn E =
      ∫⁻ W, TauCeti.Probability.uniformSphereMeasure (orthSubspace W)
          {e | planeFromPair (by omega) W e ∈ E}
        ∂(grassmannianMeasure n (m - 1) (by omega)) := by
  rw [← lintegral_indicator_one hE]
  change ∫⁻ P, (E.indicator (1 : Grass (n + 1) m → ℝ≥0∞)) P
      ∂(bundleGrassmannianMeasure n m hm2 hmn) = _
  rw [lintegral_bundleGrassmannianMeasure hm2 hmn
    (f := E.indicator (1 : Grass (n + 1) m → ℝ≥0∞)) (measurable_const.indicator hE)]
  refine lintegral_congr fun W ↦ ?_
  have hpre : MeasurableSet {e : sphere (0 : orthSubspace W) 1 |
      planeFromPair (by omega) W e ∈ E} :=
    (continuous_planeFromPair (by omega) W).measurable hE
  rw [← lintegral_indicator_one hpre]
  exact lintegral_congr fun e ↦ by by_cases he : planeFromPair (by omega) W e ∈ E <;> simp [he]

/-- Open collar subset $G_c = \{(W, e) \in G : |e_1| > c,\ |e_2| > c\}$ inside $G(n + 1, m)$. -/
def bundleCollar (n m : ℕ) (c : ℝ) :
    Set (projectionGrassmannian (EuclideanSpace ℝ (Fin (n + 1))) m) :=
  {P | ∃ (hm : 1 ≤ m) (W : projectionGrassmannian (EuclideanSpace ℝ (Fin n)) (m - 1))
    (e : Metric.sphere (0 : orthSubspace W) 1),
    c < ‖spatialPart e.1.1‖ ∧ c < |timePart e.1.1| ∧ P = planeFromPair hm W e}

/-- Unfolding identity for `bundleCollar`. -/
theorem bundleCollar_def (n m : ℕ) (c : ℝ) :
    bundleCollar n m c =
      {P | ∃ (hm : 1 ≤ m) (W : projectionGrassmannian (EuclideanSpace ℝ (Fin n)) (m - 1))
        (e : Metric.sphere (0 : orthSubspace W) 1),
        c < ‖spatialPart e.1.1‖ ∧ c < |timePart e.1.1| ∧ P = planeFromPair hm W e} := by rfl

/-- Membership characterization for `bundleCollar` when `1 ≤ m`. -/
theorem mem_bundleCollar_iff {n m : ℕ} (hm : 1 ≤ m) {c : ℝ}
    {P : projectionGrassmannian (EuclideanSpace ℝ (Fin (n + 1))) m} :
    P ∈ bundleCollar n m c ↔
      ∃ (W : projectionGrassmannian (EuclideanSpace ℝ (Fin n)) (m - 1))
        (e : Metric.sphere (0 : orthSubspace W) 1),
        c < ‖spatialPart e.1.1‖ ∧ c < |timePart e.1.1| ∧ P = planeFromPair hm W e := by
  simp only [bundleCollar_def, mem_ofPred_eq]
  exact ⟨fun ⟨_, W, e, h⟩ ↦ ⟨W, e, h⟩, fun ⟨W, e, h⟩ ↦ ⟨hm, W, e, h⟩⟩

/-- Intrinsic characterization of `bundleCollar n m c` in terms of `‖P.1 (verticalUnit n)‖`. -/
theorem bundleCollar_eq {n m : ℕ} (hm : 1 ≤ m) {c : ℝ} (hc : 0 ≤ c) :
    bundleCollar n m c =
      {P : projectionGrassmannian (EuclideanSpace ℝ (Fin (n + 1))) m |
        c < ‖P.1 (verticalUnit n)‖ ∧ c ^ 2 < 1 - ‖P.1 (verticalUnit n)‖ ^ 2} := by
  ext P
  rw [mem_bundleCollar_iff hm, mem_ofPred_eq]
  constructor
  · rintro ⟨W, e, hsp, htm, rfl⟩
    refine ⟨?_, ?_⟩
    · rwa [norm_planeFromPair_verticalUnit]
    · rw [one_sub_norm_planeFromPair_verticalUnit_sq]
      exact pow_lt_pow_left₀ hsp hc two_ne_zero
  · rintro ⟨h0, h1⟩
    have hlt0 : 0 < ‖P.1 (verticalUnit n)‖ := hc.trans_lt h0
    have hlt1 : ‖P.1 (verticalUnit n)‖ < 1 := by
      have hsq : ‖P.1 (verticalUnit n)‖ ^ 2 < 1 ^ 2 := by linarith [sq_nonneg c]
      exact lt_of_pow_lt_pow_left₀ 2 zero_le_one hsq
    obtain ⟨W, e, rfl, _, hsp_pos, _⟩ :=
      exists_planeFromPair_eq_of_norm_proj_verticalUnit_lt hm hlt0 hlt1
    refine ⟨W, e, ?_, ?_, rfl⟩
    · have hsq : c ^ 2 < ‖spatialPart e.1.1‖ ^ 2 := by
        rw [one_sub_norm_planeFromPair_verticalUnit_sq] at h1
        simpa [norm_planeFromPair_verticalUnit] using h1
      exact lt_of_pow_lt_pow_left₀ 2 hsp_pos.le hsq
    · rwa [← norm_planeFromPair_verticalUnit hm W e]

/-- `bundleCollar n m c` is open in `projectionGrassmannian (EuclideanSpace ℝ (Fin (n + 1))) m` for
`0 ≤ c`. -/
theorem isOpen_bundleCollar {n m : ℕ} {c : ℝ} (hc : 0 ≤ c) :
    IsOpen (bundleCollar n m c) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have hemp : bundleCollar n 0 c = ∅ := by
      ext P
      simp only [bundleCollar_def, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_exists]
      intro h0; exact False.elim (Nat.not_succ_le_zero 0 h0)
    rw [hemp]; exact isOpen_empty
  · rw [bundleCollar_eq hm hc]
    have hcont : Continuous fun P : Grass (n + 1) m ↦ ‖P.1 (verticalUnit n)‖ :=
      (isBoundedBilinearMap_apply.continuous.comp
        (continuous_subtype_val.prodMk continuous_const)).norm
    exact (isOpen_lt continuous_const hcont).inter
      (isOpen_lt continuous_const (continuous_const.sub (hcont.pow 2)))

/-- `bundleCollar n m c` is Borel measurable for `0 ≤ c`. -/
theorem measurableSet_bundleCollar {n m : ℕ} {c : ℝ} (hc : 0 ≤ c) :
    MeasurableSet (bundleCollar n m c) :=
  (isOpen_bundleCollar hc).measurableSet

private lemma norm_sq_add_orthCompl_verticalUnit {n m : ℕ} (P : Grass (n + 1) m) :
    ‖P.1 (verticalUnit n)‖ ^ 2 + ‖P.1.orthCompl (verticalUnit n)‖ ^ 2 = 1 := by
  have horth : ⟪P.1 (verticalUnit n), P.1.orthCompl (verticalUnit n)⟫_ℝ = 0 := by
    have hcomp : P.1 (P.1.orthCompl (verticalUnit n)) = 0 := by
      have h := congr($(ContinuousLinearMap.comp_orthCompl_of_isIdempotentElem P.2.2.1)
        (verticalUnit n))
      simpa using h
    rw [← ContinuousLinearMap.adjoint_inner_right, P.2.1.adjoint_eq, hcomp, inner_zero_right]
  have hsum : P.1 (verticalUnit n) + P.1.orthCompl (verticalUnit n) = verticalUnit n :=
    congr($(ContinuousLinearMap.add_orthCompl P.1) (verticalUnit n))
  have hnorm_sq := norm_add_sq_real (P.1 (verticalUnit n)) (P.1.orthCompl (verticalUnit n))
  rw [hsum, norm_verticalUnit, one_pow, horth, mul_zero, add_zero] at hnorm_sq
  exact hnorm_sq.symm

/-- Collar exhaustion `\eqref{G-H}`: $\gamma_{n+1, m}(G(n + 1, m) \setminus \bigcup_{i=1}^\infty
G_{1/i}) = 0$ for $1 \le m \le n$. -/
theorem grassmannianMeasure_compl_iUnion_bundleCollar_eq_zero {n m : ℕ}
    (hm1 : 1 ≤ m) (hmn : m ≤ n) :
    grassmannianMeasure (n + 1) m (by omega)
      (Set.univ \ ⋃ i : ℕ, bundleCollar n m (1 / ((i : ℝ) + 1))) = 0 := by
  have hsub : Set.univ \ ⋃ i : ℕ, bundleCollar n m (1 / ((i : ℝ) + 1)) ⊆
      {P : Grass (n + 1) m | P.1 (verticalUnit n) = 0} ∪
        {P : Grass (n + 1) m | P.1.orthCompl (verticalUnit n) = 0} := by
    intro P ⟨_, hP⟩
    by_contra hneither
    rw [mem_union, mem_ofPred_eq, mem_ofPred_eq, not_or] at hneither
    have hpos1 : 0 < ‖P.1 (verticalUnit n)‖ := norm_pos_iff.mpr hneither.1
    have hpos2 : 0 < ‖P.1.orthCompl (verticalUnit n)‖ := norm_pos_iff.mpr hneither.2
    obtain ⟨i, hi⟩ := exists_nat_one_div_lt (lt_min hpos1 hpos2)
    apply hP
    refine mem_iUnion.mpr ⟨i, ?_⟩
    rw [bundleCollar_eq hm1 (by positivity)]
    refine ⟨hi.trans_le (min_le_left _ _), ?_⟩
    have h1m : 1 - ‖P.1 (verticalUnit n)‖ ^ 2 = ‖P.1.orthCompl (verticalUnit n)‖ ^ 2 := by
      linarith [norm_sq_add_orthCompl_verticalUnit P]
    rw [h1m]
    exact pow_lt_pow_left₀ (hi.trans_le (min_le_right _ _)) (by positivity) two_ne_zero
  refine measure_mono_null hsub (measure_union_null
    (grassmannianMeasure_apply_verticalUnit_eq_zero hm1 (by omega)) ?_)
  rw [grassmannianMeasure_orthCompl_preimage (by omega)]
  have heq : {Q : Grass (n + 1) (n + 1 - m) |
      ((orthComplProjEquiv (n + 1) m (by omega)).symm Q) ∈
        {P : Grass (n + 1) m | P.1.orthCompl (verticalUnit n) = 0}} =
      {Q : Grass (n + 1) (n + 1 - m) | Q.1 (verticalUnit n) = 0} := by
    ext Q
    simp [coe_orthComplProjEquiv_symm]
  rw [heq]
  exact grassmannianMeasure_apply_verticalUnit_eq_zero (by omega) (Nat.sub_le _ _)

/-- Unfolding identity for `bundleGrassmannianMeasure`. -/
theorem bundleGrassmannianMeasure_def (n m : ℕ) (hm2 : 2 ≤ m) (hmn : m ≤ n) :
    bundleGrassmannianMeasure n m hm2 hmn =
      ((orthogonalHaarProbMeasure n).prod
        (TauCeti.Probability.uniformSphereMeasure
          (orthSubspace (stdCoordProj n (m - 1) (by omega))))).map
        fun p ↦ orthConjProj (liftOrth p.1)
          (planeFromPair (by omega) (stdCoordProj n (m - 1) (by omega)) p.2) := by rfl

/-- Measurability of the bundle parameterization `(Q, e₀) ↦ liftOrth Q ⋆ P_{W₀, e₀}`. -/
theorem measurable_bundleParamMap (n m : ℕ) (hm2 : 2 ≤ m) (hmn : m ≤ n) :
    Measurable fun p : Matrix.orthogonalGroup (Fin n) ℝ ×
        sphere (0 : orthSubspace (stdCoordProj n (m - 1) (by omega))) 1 ↦
      orthConjProj (liftOrth p.1)
        (planeFromPair (by omega) (stdCoordProj n (m - 1) (by omega)) p.2) :=
  (continuous_bundleParamMap hm2 hmn).measurable

/-- Invariance of $\lambda_{n+1, m}$ under the horizontal $O(n)$ action `liftOrth Q`. -/
theorem map_orthConjProj_liftOrth_bundleGrassmannianMeasure {n m : ℕ} (hm2 : 2 ≤ m) (hmn : m ≤ n)
    (Q : Matrix.orthogonalGroup (Fin n) ℝ) :
    (bundleGrassmannianMeasure n m hm2 hmn).map (orthConjProj (liftOrth Q)) =
      bundleGrassmannianMeasure n m hm2 hmn := by
  let W₀ := stdCoordProj n (m - 1) (by omega)
  have hfin_val : Module.finrank ℝ (orthSubspace W₀) = n + 1 - (m - 1) :=
    finrank_orthSubspace (by omega) W₀
  have : Nontrivial (orthSubspace W₀) :=
    Module.nontrivial_of_finrank_pos (by rw [hfin_val]; omega)
  dsimp only [bundleGrassmannianMeasure]
  rw [Measure.map_map (measurable_orthConjProj_right (liftOrth Q))
    (continuous_bundleParamMap hm2 hmn).measurable]
  have hcomp : orthConjProj (liftOrth Q) ∘
      (fun p : Matrix.orthogonalGroup (Fin n) ℝ × sphere (0 : orthSubspace W₀) 1 ↦
        orthConjProj (liftOrth p.1) (planeFromPair (by omega) W₀ p.2)) =
      (fun p : Matrix.orthogonalGroup (Fin n) ℝ × sphere (0 : orthSubspace W₀) 1 ↦
        orthConjProj (liftOrth p.1) (planeFromPair (by omega) W₀ p.2)) ∘
        Prod.map (fun x ↦ Q * x) id := by
    funext ⟨R, e₀⟩; simp [map_mul, orthConjProj_mul]
  have hmp : Measure.map (Prod.map (fun x ↦ Q * x) id)
      ((orthogonalHaarProbMeasure n).prod
        (TauCeti.Probability.uniformSphereMeasure (orthSubspace W₀))) =
      (orthogonalHaarProbMeasure n).prod
        (TauCeti.Probability.uniformSphereMeasure (orthSubspace W₀)) :=
    ((MeasureTheory.measurePreserving_mul_left (orthogonalHaarProbMeasure n) Q).prod
      (MeasurePreserving.id _)).map_eq
  rw [hcomp, ← Measure.map_map (continuous_bundleParamMap hm2 hmn).measurable
    ((measurable_const_mul Q).prodMap measurable_id), hmp]

/-- Conjugating $P_{W, e}$ by `liftOrth Q` yields $P_{W', e'}$ when $W' = Q \star W$ and
$e' = \mathrm{liftOrth}(Q)\,e$. -/
theorem orthConjProj_liftOrth_planeFromPair_eq {n m : ℕ} (hm : 1 ≤ m)
    (Q : Matrix.orthogonalGroup (Fin n) ℝ)
    (W : projectionGrassmannian (EuclideanSpace ℝ (Fin n)) (m - 1))
    (e : Metric.sphere (0 : orthSubspace W) 1)
    {W' : projectionGrassmannian (EuclideanSpace ℝ (Fin n)) (m - 1)}
    (hW : orthConjProj Q W = W')
    (e' : Metric.sphere (0 : orthSubspace W') 1)
    (he : (e' : EuclideanSpace ℝ (Fin (n + 1))) = orthToLinearIsometryEquiv (liftOrth Q) e.1.1) :
    orthConjProj (liftOrth Q) (planeFromPair hm W e) = planeFromPair hm W' e' := by
  subst hW
  rw [orthConjProj_liftOrth_planeFromPair]
  congr 1; exact Subtype.ext (Subtype.ext he.symm)

end BundleMeasure

end Papers.arxiv_2606_27191
