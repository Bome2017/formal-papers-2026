module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Puthawala, "Maximal Equidistant
   Spacings", arXiv:2602.18440v1, https://arxiv.org/abs/2602.18440v1. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_18440.CanonicalCenters
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Papers.arxiv_2602_18440.NormalForm
import Papers.arxiv_2602_18440.CanonicalRealization

/-!
# Characterization of Equilateral Normal Forms and Signature Rigidity

Formalizes Proposition 2.6.9 and Lemma 2.7.4 from Subsections 2.6 and 2.7 of Michael
Puthawala, *Maximal Equidistant Spacings* (`arXiv:2602.18440v1`), together with Gram-matrix and
orthogonal-complement proper-rotation alignment lemmas and signature invariance, under standard
Lean axioms.

## Main declarations

* `exists_linearIsometryEquiv_of_inner_eq`, `exists_linearIsometryEquiv_det_one_of_inner_eq`,
  `exists_linearIsometryEquiv_subspaces_and_points`, `exists_affineIsometryEquiv_of_norm_sub_eq`,
  `exists_affineIsometryEquiv_det_one_of_norm_sub_eq`,
  `exists_affineIsometryEquiv_det_one_subspaces_and_centers`: rotation and rigid-motion alignment.
* `EquidistantSpacing.IsMaximalNonCoinciding.sum_inv_half_sub_radius_sq_eq_zero`,
  `AreInnerSpacingIsometric.signature_eq_of_isMaximal`: Egerváry identity and signature invariance.
* `EquidistantSpacing.CentersCoincide.isEquilateralNormalForm_iff_of_three_le`,
  `exampleStretchedRhombus_isEquilateralNormalForm_radius_ne`,
  `EquidistantSpacing.IsMaximalNonCoinciding.isEquilateralNormalForm_iff_canonical`,
  `EquidistantSpacing.IsMaximal.isEquilateralNormalForm_iff_of_three_le`: Proposition 2.6.9.
* `EquidistantSpacing.IsMaximal.centersCoincide_iff_of_signature_eq`,
  `exists_properRigid_permute_of_coinciding_three_le_signature_eq`,
  `exists_properRigid_permute_of_nonCoinciding_same_outerRadius_signature_eq`,
  `exists_properRigid_permute_of_nonCoinciding_signature_eq_of_posCount_eq_one`,
  `areInnerSpacingIsometric_of_nonCoinciding_signature_eq`,
  `areInnerSpacingIsometric_of_coinciding_le_two_signature_eq`,
  `exists_equilateralNormalForm_same_signature_not_rigid_permute`: Lemma 2.7.4.

## Source correspondence & errata

* `\label{prop:characterization-of-equilateral-normal-form}`: Prop 2.6.9; part 2(a) requires
  `I ≥ 3` (`exampleStretchedRhombus_isEquilateralNormalForm_radius_ne`), and part 2(b) uses
  `(k', k - 1)` simplex counts rather than `(k' + 1, k)` (`CanonicalCenters`).
* `\label{lem:signatures-coincide-means-isometric-by-rotation}`: two non-coinciding maximal
  spacings in equilateral normal form with equal signatures and `2 ≤ k` need not be rigid-permute
  isometric when their outer radii `r ≠ r'` differ
  (`exists_equilateralNormalForm_same_signature_not_rigid_permute`).
-/

public section

noncomputable section

open Affine AffineSubspace EuclideanGeometry Finset Function Module Submodule
open scoped Pointwise InnerProductSpace RealInnerProductSpace EuclideanSpace

namespace Papers.arxiv_2602_18440

local notation:max "Euc " n:arg => EuclideanSpace ℝ (Fin n)

/-! ### Section 1: Gram-Matrix and Orthogonal-Complement Rotation Alignment -/

private lemma exists_linearIsometryEquiv_span_of_inner_eq {m n : ℕ} {v₁ v₂ : Fin m → Euc n}
    (hv : ∀ i j : Fin m, ⟪v₁ i, v₁ j⟫_ℝ = ⟪v₂ i, v₂ j⟫_ℝ) :
    ∃ Q : Submodule.span ℝ (Set.range v₁) ≃ₗᵢ[ℝ] Submodule.span ℝ (Set.range v₂),
      ∀ i : Fin m,
        (Q ⟨v₁ i, Submodule.subset_span (Set.mem_range_self i)⟩ : Euc n) = v₂ i := by
  classical
  let W₁ := Submodule.span ℝ (Set.range v₁)
  let W₂ := Submodule.span ℝ (Set.range v₂)
  have hnorm_eq : ∀ c : Fin m → ℝ,
      ‖∑ i : Fin m, c i • v₁ i‖ ^ 2 = ‖∑ i : Fin m, c i • v₂ i‖ ^ 2 := fun c ↦ by
    simp_rw [← real_inner_self_eq_norm_sq, sum_inner (𝕜 := ℝ), inner_sum (𝕜 := ℝ),
      inner_smul_left, inner_smul_right, RCLike.conj_to_real, hv]
  have hzero_imp : ∀ c : Fin m → ℝ,
      ∑ i : Fin m, c i • v₁ i = 0 → ∑ i : Fin m, c i • v₂ i = 0 := fun c hc ↦ by
    have hsq : ‖∑ i : Fin m, c i • v₂ i‖ ^ 2 = 0 := by rw [← hnorm_eq c, hc, norm_zero]; norm_num
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  have hmem_W₂ : ∀ c : Fin m → ℝ, ∑ i : Fin m, c i • v₂ i ∈ W₂ := fun c ↦
    Submodule.sum_mem W₂ fun i _ ↦ Submodule.smul_mem W₂ (c i)
      (Submodule.subset_span (Set.mem_range_self i))
  have hrep₁ : ∀ x : W₁, ∃ c : Fin m → ℝ, ∑ i : Fin m, c i • v₁ i = (x : Euc n) := fun x ↦ by
    have hx := x.2; rwa [Submodule.mem_span_range_iff_exists_fun] at hx
  let coeff (x : W₁) : Fin m → ℝ := (hrep₁ x).choose
  have hcoeff (x : W₁) : ∑ i : Fin m, coeff x i • v₁ i = (x : Euc n) := (hrep₁ x).choose_spec
  let fFun (x : W₁) : W₂ := ⟨∑ i : Fin m, coeff x i • v₂ i, hmem_W₂ (coeff x)⟩
  have hwell : ∀ (x : W₁) (c : Fin m → ℝ),
      ∑ i : Fin m, c i • v₁ i = (x : Euc n) → (fFun x : Euc n) = ∑ i : Fin m, c i • v₂ i := by
    intro x c hc
    have hdiff1 : ∑ i : Fin m, (coeff x i - c i) • v₁ i = 0 := by
      simp_rw [sub_smul, Finset.sum_sub_distrib, hcoeff x, hc, sub_self]
    have hdiff2 := hzero_imp (fun i ↦ coeff x i - c i) hdiff1
    simp_rw [sub_smul, Finset.sum_sub_distrib] at hdiff2
    exact sub_eq_zero.mp hdiff2
  let f : W₁ →ₗᵢ[ℝ] W₂ :=
    { toFun := fFun
      map_add' := fun x y ↦ Subtype.ext <| by
        have hsum : ∑ i : Fin m, (coeff x i + coeff y i) • v₁ i = ((x + y : W₁) : Euc n) := by
          simp_rw [add_smul, Finset.sum_add_distrib, hcoeff x, hcoeff y]; rfl
        rw [hwell (x + y) (fun i ↦ coeff x i + coeff y i) hsum]
        simp_rw [add_smul, Finset.sum_add_distrib]; rfl
      map_smul' := fun a x ↦ Subtype.ext <| by
        have hsmul : ∑ i : Fin m, (a * coeff x i) • v₁ i = ((a • x : W₁) : Euc n) := by
          simp_rw [mul_smul, ← Finset.smul_sum, hcoeff x]; rfl
        rw [hwell (a • x) (fun i ↦ a * coeff x i) hsmul]
        simp_rw [mul_smul, ← Finset.smul_sum]; rfl
      norm_map' := fun x ↦ by
        change ‖(fFun x : Euc n)‖ = ‖(x : Euc n)‖
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← hcoeff x]
        exact (hnorm_eq (coeff x)).symm }
  have hf_surj : Function.Surjective f := fun y ↦ by
    have hy := y.2; rw [Submodule.mem_span_range_iff_exists_fun] at hy
    obtain ⟨d, hd⟩ := hy
    let x : W₁ := ⟨∑ i : Fin m, d i • v₁ i, Submodule.sum_mem W₁ fun i _ ↦
      Submodule.smul_mem W₁ (d i) (Submodule.subset_span (Set.mem_range_self i))⟩
    exact ⟨x, Subtype.ext ((hwell x d rfl).trans hd)⟩
  refine ⟨LinearIsometryEquiv.ofSurjective f hf_surj, fun i ↦ ?_⟩
  rw [LinearIsometryEquiv.coe_ofSurjective f hf_surj]
  have hs₁ : ∑ j : Fin m, (if j = i then (1 : ℝ) else 0) • v₁ j = v₁ i := by simp
  have hs₂ : ∑ j : Fin m, (if j = i then (1 : ℝ) else 0) • v₂ j = v₂ i := by simp
  exact (hwell ⟨v₁ i, Submodule.subset_span (Set.mem_range_self i)⟩
    (fun j ↦ if j = i then (1 : ℝ) else 0) hs₁).trans hs₂

private def extOrthWithBase {I n : ℕ} (W : Submodule ℝ (Euc n))
    (V : Fin I → Submodule ℝ (Euc n)) : Option (Option (Fin I)) → Submodule ℝ (Euc n)
  | some none => W
  | some (some i) => V i
  | none => (W ⊔ ⨆ i, V i)ᗮ

private lemma extOrthWithBase_orth_and_internal {I n : ℕ} {W : Submodule ℝ (Euc n)}
    {V : Fin I → Submodule ℝ (Euc n)} (hV : Pairwise (fun i j ↦ V i ⟂ V j))
    (hWV : ∀ i : Fin I, V i ⟂ W) :
    OrthogonalFamily ℝ (fun o ↦ extOrthWithBase W V o)
        (fun o ↦ (extOrthWithBase W V o).subtypeₗᵢ) ∧
      DirectSum.IsInternal (extOrthWithBase W V) := by
  have horth : OrthogonalFamily ℝ (fun o ↦ extOrthWithBase W V o)
      (fun o ↦ (extOrthWithBase W V o).subtypeₗᵢ) :=
    OrthogonalFamily.of_pairwise fun o₁ o₂ hne ↦ by
      rcases o₁ with _ | (_ | i) <;> rcases o₂ with _ | (_ | j)
      · exact absurd rfl hne
      · exact (Submodule.isOrtho_orthogonal_left _).mono_right le_sup_left
      · exact (Submodule.isOrtho_orthogonal_left _).mono_right
          (le_sup_of_le_right (le_iSup V j))
      · exact (Submodule.isOrtho_orthogonal_right _).mono_left le_sup_left
      · exact absurd rfl hne
      · exact (hWV j).symm
      · exact (Submodule.isOrtho_orthogonal_right _).mono_left
          (le_sup_of_le_right (le_iSup V i))
      · exact hWV i
      · exact hV fun hij ↦ hne (congrArg (some ∘ some) hij)
  refine ⟨horth, horth.isInternal_iff.mpr ?_⟩
  rw [Submodule.eq_bot_iff]
  intro z hz
  have hzW : z ∈ Wᗮ := Submodule.orthogonal_le (le_iSup (extOrthWithBase W V) (some none)) hz
  have hzV : z ∈ (⨆ i, V i)ᗮ := by
    rw [← Submodule.iInf_orthogonal, Submodule.mem_iInf]
    exact fun i ↦ Submodule.orthogonal_le (le_iSup (extOrthWithBase W V) (some (some i))) hz
  rw [Submodule.mem_orthogonal'] at hzW hzV
  have hz_none : z ∈ extOrthWithBase W V none := by
    rw [extOrthWithBase, Submodule.mem_orthogonal']
    intro u hu
    obtain ⟨w, hw, v, hv, rfl⟩ := Submodule.mem_sup.mp hu
    rw [inner_add_right, hzW w hw, hzV v hv, add_zero]
  exact inner_self_eq_zero.mp (hz z (le_iSup (extOrthWithBase W V) none hz_none))

private lemma collectedOrthonormalBasis_apply {ι E 𝕜 : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [Fintype ι] [DecidableEq ι] {A : ι → Submodule 𝕜 E}
    (hV : OrthogonalFamily 𝕜 (fun i ↦ A i) fun i ↦ (A i).subtypeₗᵢ)
    (h : DirectSum.IsInternal A) {α : ι → Type*} [∀ i, Fintype (α i)]
    (v : ∀ i, OrthonormalBasis (α i) 𝕜 (A i)) (a : Σ i, α i) :
    h.collectedOrthonormalBasis hV v a = (v a.1 a.2 : E) := by
  dsimp only [DirectSum.IsInternal.collectedOrthonormalBasis]
  rw [Module.Basis.coe_toOrthonormalBasis, DirectSum.IsInternal.collectedBasis_coe]; rfl

private lemma exists_linearIsometryEquiv_of_iso_and_subspaces {I n : ℕ}
    {W₁ W₂ : Submodule ℝ (Euc n)} (Q_W : W₁ ≃ₗᵢ[ℝ] W₂)
    {V₁ V₂ : Fin I → Submodule ℝ (Euc n)}
    (hV₁ : Pairwise (fun i j ↦ V₁ i ⟂ V₁ j)) (hV₂ : Pairwise (fun i j ↦ V₂ i ⟂ V₂ j))
    (hWV₁ : ∀ i : Fin I, V₁ i ⟂ W₁) (hWV₂ : ∀ i : Fin I, V₂ i ⟂ W₂)
    (hdim : ∀ i : Fin I, Module.finrank ℝ (V₁ i) = Module.finrank ℝ (V₂ i)) :
    ∃ Q : Euc n ≃ₗᵢ[ℝ] Euc n,
      (∀ w : W₁, Q (w : Euc n) = (Q_W w : Euc n)) ∧
      (∀ i : Fin I, (V₁ i).map Q.toLinearMap = V₂ i) ∧
      (Module.finrank ℝ W₁ < n → LinearMap.det Q.toLinearMap = 1) := by
  obtain ⟨hOrth₁, hInt₁⟩ := extOrthWithBase_orth_and_internal hV₁ hWV₁
  obtain ⟨hOrth₂, hInt₂⟩ := extOrthWithBase_orth_and_internal hV₂ hWV₂
  have hsum_eq : (∑ o : Option (Option (Fin I)), Module.finrank ℝ (extOrthWithBase W₁ V₁ o)) =
      ∑ o : Option (Option (Fin I)), Module.finrank ℝ (extOrthWithBase W₂ V₂ o) := by
    let B0₁ := hInt₁.collectedOrthonormalBasis hOrth₁ fun o ↦ stdOrthonormalBasis ℝ _
    let B0₂ := hInt₂.collectedOrthonormalBasis hOrth₂ fun o ↦ stdOrthonormalBasis ℝ _
    have hc1 := (Module.finrank_eq_card_basis B0₁.toBasis).symm
    have hc2 := Module.finrank_eq_card_basis B0₂.toBasis
    simp only [Fintype.card_sigma, Fintype.card_fin] at hc1 hc2; exact hc1.trans hc2
  have hW_dim : Module.finrank ℝ W₁ = Module.finrank ℝ W₂ := Q_W.toLinearEquiv.finrank_eq
  have hnone_dim : Module.finrank ℝ (extOrthWithBase W₁ V₁ none) =
      Module.finrank ℝ (extOrthWithBase W₂ V₂ none) := by
    rw [Fintype.sum_option, Fintype.sum_option, Fintype.sum_option, Fintype.sum_option] at hsum_eq
    have hs : (∑ i : Fin I, Module.finrank ℝ (extOrthWithBase W₁ V₁ (some (some i)))) =
        ∑ i : Fin I, Module.finrank ℝ (extOrthWithBase W₂ V₂ (some (some i))) :=
      Finset.sum_congr rfl fun i _ ↦ hdim i
    change Module.finrank ℝ (extOrthWithBase W₁ V₁ none) + (Module.finrank ℝ W₁ +
      ∑ i : Fin I, Module.finrank ℝ (extOrthWithBase W₁ V₁ (some (some i)))) =
      Module.finrank ℝ (extOrthWithBase W₂ V₂ none) + (Module.finrank ℝ W₂ +
      ∑ i : Fin I, Module.finrank ℝ (extOrthWithBase W₂ V₂ (some (some i)))) at hsum_eq
    omega
  let d₁ : Option (Option (Fin I)) → ℕ
    | some none => Module.finrank ℝ W₁
    | some (some i) => Module.finrank ℝ (V₁ i)
    | none => Module.finrank ℝ (extOrthWithBase W₁ V₁ none)
  let bW₁ := stdOrthonormalBasis ℝ W₁
  let b₁ : ∀ o : Option (Option (Fin I)), OrthonormalBasis (Fin (d₁ o)) ℝ (extOrthWithBase W₁ V₁ o)
    | some none => bW₁
    | some (some i) => stdOrthonormalBasis ℝ (V₁ i)
    | none => stdOrthonormalBasis ℝ (extOrthWithBase W₁ V₁ none)
  let b₂ : ∀ o : Option (Option (Fin I)), OrthonormalBasis (Fin (d₁ o)) ℝ (extOrthWithBase W₂ V₂ o)
    | some none => bW₁.map Q_W
    | some (some i) => (stdOrthonormalBasis ℝ (V₂ i)).reindex (finCongr (hdim i).symm)
    | none => (stdOrthonormalBasis ℝ (extOrthWithBase W₂ V₂ none)).reindex (finCongr hnone_dim.symm)
  let ι := Σ o : Option (Option (Fin I)), Fin (d₁ o)
  let B₁ : OrthonormalBasis ι ℝ (Euc n) := hInt₁.collectedOrthonormalBasis hOrth₁ b₁
  let B₂ : OrthonormalBasis ι ℝ (Euc n) := hInt₂.collectedOrthonormalBasis hOrth₂ b₂
  let U₀ : Euc n ≃ₗᵢ[ℝ] Euc n := B₁.equiv B₂ (Equiv.refl ι)
  have hB₁_mem : ∀ p : ι, B₁ p ∈ extOrthWithBase W₁ V₁ p.1 :=
    hInt₁.collectedOrthonormalBasis_mem hOrth₁ b₁
  have hB₂_mem : ∀ p : ι, B₂ p ∈ extOrthWithBase W₂ V₂ p.1 :=
    hInt₂.collectedOrthonormalBasis_mem hOrth₂ b₂
  have hU₀_W : ∀ w : W₁, U₀ (w : Euc n) = (Q_W w : Euc n) := fun w ↦ by
    have hbasis : ∀ k : Fin (Module.finrank ℝ W₁),
        U₀ ((bW₁ k : W₁) : Euc n) = ((Q_W (bW₁ k) : W₂) : Euc n) := fun k ↦ by
      have h1 : B₁ ⟨some none, k⟩ = ((bW₁ k : W₁) : Euc n) :=
        collectedOrthonormalBasis_apply hOrth₁ hInt₁ b₁ ⟨some none, k⟩
      have h2 : B₂ ⟨some none, k⟩ = ((Q_W (bW₁ k) : W₂) : Euc n) := by
        refine (collectedOrthonormalBasis_apply hOrth₂ hInt₂ b₂ ⟨some none, k⟩).trans ?_
        change (((bW₁.map Q_W) k : W₂) : Euc n) = _
        rw [OrthonormalBasis.map_apply]
      rw [← h1, ← h2]; exact B₁.equiv_apply_basis B₂ (Equiv.refl ι) ⟨some none, k⟩
    have hw_exp : (w : Euc n) =
        ∑ k : Fin (Module.finrank ℝ W₁), bW₁.repr w k • ((bW₁ k : W₁) : Euc n) := by
      have hr := congrArg W₁.subtype (bW₁.sum_repr w).symm
      rw [map_sum] at hr; simp_rw [map_smul] at hr; exact hr
    have hQw_exp : (Q_W w : Euc n) =
        ∑ k : Fin (Module.finrank ℝ W₁), bW₁.repr w k • ((Q_W (bW₁ k) : W₂) : Euc n) := by
      have hr := congrArg (W₂.subtype.comp Q_W.toLinearMap) (bW₁.sum_repr w).symm
      rw [map_sum] at hr; simp_rw [map_smul] at hr; exact hr
    rw [hw_exp, map_sum, hQw_exp]
    simp_rw [map_smul]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [hbasis k]
  have hU₀_V : ∀ i : Fin I, (V₁ i).map U₀.toLinearMap = V₂ i := fun i ↦ by
    refine Submodule.eq_of_le_of_finrank_eq (fun y hy ↦ ?_)
      (by rw [← hdim i]; exact U₀.toLinearEquiv.finrank_map_eq (V₁ i))
    rcases Submodule.mem_map.mp hy with ⟨x, hx, rfl⟩
    change U₀ x ∈ V₂ i; rw [← B₁.sum_repr x, map_sum]
    refine Submodule.sum_mem _ fun p _ ↦ ?_
    by_cases hp : p.1 = some (some i)
    · rw [map_smul, B₁.equiv_apply_basis B₂ (Equiv.refl ι) p]
      have hmem := hB₂_mem p; rw [hp] at hmem; exact Submodule.smul_mem (V₂ i) _ hmem
    · have horth : ⟪B₁ p, x⟫_ℝ = 0 := (hOrth₁.isOrtho hp).inner_eq (hB₁_mem p) hx
      rw [show B₁.repr x p = 0 by rw [B₁.repr_apply_apply, horth], zero_smul, map_zero]
      exact zero_mem _
  let stdB := EuclideanSpace.basisFun (Fin n) ℝ
  have hdet_sq : (LinearMap.det U₀.toLinearMap) ^ 2 = 1 := by
    rw [← LinearMap.det_toMatrix stdB.toBasis]
    simpa [sq] using (Matrix.det_of_mem_unitary (U₀.toMatrix_mem_unitaryGroup stdB stdB)).2
  rcases sq_eq_one_iff.mp hdet_sq with hdet1 | hdet_neg1
  · exact ⟨U₀, hU₀_W, hU₀_V, fun _ ↦ hdet1⟩
  · by_cases hlt : Module.finrank ℝ W₁ < n
    · have hcard_ι : Fintype.card ι = n := by
        rw [← Module.finrank_eq_card_basis B₂.toBasis, finrank_euclideanSpace_fin]
      simp only [ι, Fintype.card_sigma, Fintype.card_fin] at hcard_ι
      have hex_o : ∃ o : Option (Option (Fin I)), o ≠ some none ∧ 0 < d₁ o := by
        by_contra! hall
        have hsum_single : (∑ o : Option (Option (Fin I)), d₁ o) = d₁ (some none) :=
          Finset.sum_eq_single (some none) (fun o _ ho ↦ Nat.eq_zero_of_le_zero (hall o ho))
            (fun h ↦ absurd (Finset.mem_univ _) h)
        have hW_eq : d₁ (some none) = Module.finrank ℝ W₁ := rfl; omega
      obtain ⟨o₀, ho₀_ne, ho₀_pos⟩ := hex_o
      let p₀ : ι := ⟨o₀, ⟨0, ho₀_pos⟩⟩
      let u₀ : Euc n := B₂ p₀
      let R := (Submodule.span ℝ {u₀})ᗮ.reflection
      have hdet_R : LinearMap.det R.toLinearMap = -1 := by
        dsimp only [R]; rw [Submodule.det_reflection, Submodule.orthogonal_orthogonal,
          finrank_span_singleton (B₂.orthonormal.ne_zero p₀), pow_one]
      let U := U₀.trans R
      refine ⟨U, fun w ↦ ?_, fun i ↦ ?_, fun _ ↦ ?_⟩
      · change R (U₀ (w : Euc n)) = (Q_W w : Euc n); rw [hU₀_W w]
        have horth_w : (Q_W w : Euc n) ∈ (Submodule.span ℝ {u₀})ᗮ := by
          rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
          exact (hOrth₂.isOrtho ho₀_ne).inner_eq (hB₂_mem p₀)
            (show (Q_W w : Euc n) ∈ extOrthWithBase W₂ V₂ (some none) from (Q_W w).2)
        exact Submodule.reflection_mem_subspace_eq_self horth_w
      · have hcomp : U.toLinearMap = R.toLinearMap.comp U₀.toLinearMap := rfl
        rw [hcomp, Submodule.map_comp, hU₀_V i]
        refine Submodule.eq_of_le_of_finrank_eq ?_ (R.toLinearEquiv.finrank_map_eq (V₂ i))
        rintro y ⟨x, hx, rfl⟩
        change R x ∈ V₂ i
        by_cases ho : o₀ = some (some i)
        · have hu₀_mem : u₀ ∈ V₂ i := by
            have hm : B₂ p₀ ∈ extOrthWithBase W₂ V₂ o₀ := hB₂_mem p₀
            rwa [ho] at hm
          change (ℝ ∙ u₀)ᗮ.reflection x ∈ V₂ i
          rw [Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply]
          exact Submodule.neg_mem _ (Submodule.sub_mem _
            (nsmul_mem (Submodule.smul_mem _ _ hu₀_mem) 2) hx)
        · have horth_x : x ∈ (Submodule.span ℝ {u₀})ᗮ := by
            rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
            exact (hOrth₂.isOrtho ho).inner_eq (hB₂_mem p₀) hx
          rw [Submodule.reflection_mem_subspace_eq_self horth_x]; exact hx
      · have hcomp : U.toLinearMap = R.toLinearMap.comp U₀.toLinearMap := rfl
        rw [hcomp, LinearMap.det_comp, hdet_R, hdet_neg1]; ring
    · exact ⟨U₀, hU₀_W, hU₀_V, fun h ↦ absurd h hlt⟩

/-- Simultaneous alignment of point families with equal Gram matrices and pairwise orthogonal
subspace families orthogonal to the spans of matching dimensions. -/
theorem exists_linearIsometryEquiv_subspaces_and_points {I m n : ℕ}
    {v₁ v₂ : Fin m → Euc n} {V₁ V₂ : Fin I → Submodule ℝ (Euc n)}
    (hv : ∀ a b : Fin m, ⟪v₁ a, v₁ b⟫_ℝ = ⟪v₂ a, v₂ b⟫_ℝ)
    (hV₁ : Pairwise (fun i j ↦ V₁ i ⟂ V₁ j)) (hV₂ : Pairwise (fun i j ↦ V₂ i ⟂ V₂ j))
    (hVv₁ : ∀ i : Fin I, V₁ i ⟂ Submodule.span ℝ (Set.range v₁))
    (hVv₂ : ∀ i : Fin I, V₂ i ⟂ Submodule.span ℝ (Set.range v₂))
    (hdim : ∀ i : Fin I, Module.finrank ℝ (V₁ i) = Module.finrank ℝ (V₂ i)) :
    ∃ Q : Euc n ≃ₗᵢ[ℝ] Euc n,
      (∀ a : Fin m, Q (v₁ a) = v₂ a) ∧
      (∀ i : Fin I, (V₁ i).map Q.toLinearMap = V₂ i) ∧
      (Module.finrank ℝ (Submodule.span ℝ (Set.range v₁)) < n →
        LinearMap.det Q.toLinearMap = 1) := by
  obtain ⟨Q_W, hQW⟩ := exists_linearIsometryEquiv_span_of_inner_eq hv
  obtain ⟨Q, hQ, hQV, hdet⟩ :=
    exists_linearIsometryEquiv_of_iso_and_subspaces Q_W hV₁ hV₂ hVv₁ hVv₂ hdim
  exact ⟨Q, fun a ↦
    (hQ ⟨v₁ a, Submodule.subset_span (Set.mem_range_self a)⟩).trans (hQW a), hQV, hdet⟩

/-- Two families of vectors in `ℝ^n` with identical Gram matrices are related by a linear
isometry equivalence `Q : ℝ^n ≃ₗᵢ[ℝ] ℝ^n`. -/
theorem exists_linearIsometryEquiv_of_inner_eq {k n : ℕ} {v₁ v₂ : Fin k → Euc n}
    (hv : ∀ i j : Fin k, ⟪v₁ i, v₁ j⟫_ℝ = ⟪v₂ i, v₂ j⟫_ℝ) :
    ∃ Q : Euc n ≃ₗᵢ[ℝ] Euc n, ∀ i : Fin k, Q (v₁ i) = v₂ i :=
  let ⟨Q, hQ, _, _⟩ := exists_linearIsometryEquiv_subspaces_and_points hv
    (V₁ := Fin.elim0) (V₂ := Fin.elim0) (fun i ↦ i.elim0) (fun i ↦ i.elim0)
    (fun i ↦ i.elim0) (fun i ↦ i.elim0) (fun i ↦ i.elim0)
  ⟨Q, hQ⟩

/-- Whenever the span of `v₁` has dimension strictly less than `n`, two families in `ℝ^n` with
identical Gram matrices are related by a proper rotation (`LinearMap.det Q.toLinearMap = 1`). -/
theorem exists_linearIsometryEquiv_det_one_of_inner_eq {k n : ℕ} {v₁ v₂ : Fin k → Euc n}
    (hv : ∀ i j : Fin k, ⟪v₁ i, v₁ j⟫_ℝ = ⟪v₂ i, v₂ j⟫_ℝ)
    (hdim : Module.finrank ℝ (Submodule.span ℝ (Set.range v₁)) < n) :
    ∃ Q : Euc n ≃ₗᵢ[ℝ] Euc n,
      LinearMap.det Q.toLinearMap = 1 ∧ ∀ i : Fin k, Q (v₁ i) = v₂ i :=
  let ⟨Q, hQ, _, hdet⟩ := exists_linearIsometryEquiv_subspaces_and_points hv
    (V₁ := Fin.elim0) (V₂ := Fin.elim0) (fun i ↦ i.elim0) (fun i ↦ i.elim0)
    (fun i ↦ i.elim0) (fun i ↦ i.elim0) (fun i ↦ i.elim0)
  ⟨Q, hdet hdim, hQ⟩

private lemma inner_sub_eq_of_norm_sub_eq {m n : ℕ} {c₁ c₂ : Fin m → Euc n}
    (hc : ∀ i j : Fin m, ‖c₁ i - c₁ j‖ = ‖c₂ i - c₂ j‖) (i₀ a b : Fin m) :
    ⟪c₁ i₀ - c₁ a, c₁ i₀ - c₁ b⟫_ℝ = ⟪c₂ i₀ - c₂ a, c₂ i₀ - c₂ b⟫_ℝ := by
  have hpol₁ := norm_sub_sq_real (c₁ i₀ - c₁ a) (c₁ i₀ - c₁ b)
  have hpol₂ := norm_sub_sq_real (c₂ i₀ - c₂ a) (c₂ i₀ - c₂ b)
  have hs₁ : (c₁ i₀ - c₁ a) - (c₁ i₀ - c₁ b) = c₁ b - c₁ a := by abel
  have hs₂ : (c₂ i₀ - c₂ a) - (c₂ i₀ - c₂ b) = c₂ b - c₂ a := by abel
  rw [hs₁, hc b a, hc i₀ a, hc i₀ b] at hpol₁; rw [hs₂] at hpol₂; linarith

private lemma conjugate_translate_linear {n : ℕ} (Q : Euc n ≃ₗᵢ[ℝ] Euc n) (p₀ q₀ : Euc n) :
    let U : Euc n ≃ᵃⁱ[ℝ] Euc n :=
      (AffineIsometryEquiv.vaddConst ℝ (-p₀)).trans
        (Q.toAffineIsometryEquiv.trans (AffineIsometryEquiv.vaddConst ℝ q₀))
    (∀ x, U x = Q (x - p₀) + q₀) ∧ U.linear.toLinearMap = Q.toLinearMap := by
  intro U
  have happly : ∀ x : Euc n, U x = Q (x - p₀) + q₀ := fun x ↦ by
    simp [U, vadd_eq_add, sub_eq_add_neg, add_comm]
  refine ⟨happly, LinearMap.ext fun x ↦ ?_⟩
  have hm := U.map_vadd p₀ x
  rw [vadd_eq_add, vadd_eq_add, happly, happly, add_sub_cancel_right, sub_self, map_zero,
    zero_add] at hm
  change U.linearIsometryEquiv x = Q x; exact add_right_cancel hm.symm

/-- Two nonempty finite point families in `ℝ^n` with identical pairwise Euclidean distances are
related by a rigid motion `U : ℝ^n ≃ᵃⁱ[ℝ] ℝ^n`. -/
theorem exists_affineIsometryEquiv_of_norm_sub_eq {m n : ℕ} (hm : 1 ≤ m)
    {c₁ c₂ : Fin m → Euc n} (hc : ∀ i j : Fin m, ‖c₁ i - c₁ j‖ = ‖c₂ i - c₂ j‖) :
    ∃ U : Euc n ≃ᵃⁱ[ℝ] Euc n, ∀ i : Fin m, U (c₁ i) = c₂ i := by
  let i₀ : Fin m := ⟨0, hm⟩; let v₁ : Fin m → Euc n := fun i ↦ c₁ i₀ - c₁ i
  obtain ⟨Q, hQ⟩ :=
    exists_linearIsometryEquiv_of_inner_eq (fun a b ↦ inner_sub_eq_of_norm_sub_eq hc i₀ a b)
  let U : Euc n ≃ᵃⁱ[ℝ] Euc n :=
    (AffineIsometryEquiv.vaddConst ℝ (-c₁ i₀)).trans
      (Q.toAffineIsometryEquiv.trans (AffineIsometryEquiv.vaddConst ℝ (c₂ i₀)))
  have happly := (conjugate_translate_linear Q (c₁ i₀) (c₂ i₀)).1
  refine ⟨U, fun i ↦ ?_⟩
  rw [happly, show c₁ i - c₁ i₀ = -(v₁ i) by dsimp [v₁]; abel, map_neg, hQ i]; abel

/-- Simultaneous proper-rigid alignment (`det U.linear = 1`) of centers with matching pairwise
distances and pairwise orthogonal subspace families orthogonal to the center spans. -/
theorem exists_affineIsometryEquiv_det_one_subspaces_and_centers {I m n : ℕ} (hm : 1 ≤ m)
    {c₁ c₂ : Fin m → Euc n} {V₁ V₂ : Fin I → Submodule ℝ (Euc n)}
    (hc : ∀ a b : Fin m, ‖c₁ a - c₁ b‖ = ‖c₂ a - c₂ b‖)
    (hV₁ : Pairwise (fun i j ↦ V₁ i ⟂ V₁ j)) (hV₂ : Pairwise (fun i j ↦ V₂ i ⟂ V₂ j))
    (hVc₁ : ∀ i : Fin I, V₁ i ⟂ vectorSpan ℝ (Set.range c₁))
    (hVc₂ : ∀ i : Fin I, V₂ i ⟂ vectorSpan ℝ (Set.range c₂))
    (hdim : ∀ i : Fin I, Module.finrank ℝ (V₁ i) = Module.finrank ℝ (V₂ i))
    (hlt : Module.finrank ℝ (vectorSpan ℝ (Set.range c₁)) < n) :
    ∃ U : Euc n ≃ᵃⁱ[ℝ] Euc n,
      LinearMap.det U.linear.toLinearMap = 1 ∧
      (∀ a : Fin m, U (c₁ a) = c₂ a) ∧
      (∀ i : Fin I, (V₁ i).map U.linear.toLinearMap = V₂ i) := by
  let i₀ : Fin m := ⟨0, hm⟩
  let v₁ : Fin m → Euc n := fun i ↦ c₁ i₀ - c₁ i
  let v₂ : Fin m → Euc n := fun i ↦ c₂ i₀ - c₂ i
  have hspan₁ := span_range_sub_left_eq_vectorSpan c₁ i₀
  have hspan₂ := span_range_sub_left_eq_vectorSpan c₂ i₀
  obtain ⟨Q, hQ, hQV, hdet⟩ := exists_linearIsometryEquiv_subspaces_and_points
    (fun a b ↦ inner_sub_eq_of_norm_sub_eq hc i₀ a b) hV₁ hV₂
    (fun i ↦ hspan₁ ▸ hVc₁ i) (fun i ↦ hspan₂ ▸ hVc₂ i) hdim
  let U : Euc n ≃ᵃⁱ[ℝ] Euc n :=
    (AffineIsometryEquiv.vaddConst ℝ (-c₁ i₀)).trans
      (Q.toAffineIsometryEquiv.trans (AffineIsometryEquiv.vaddConst ℝ (c₂ i₀)))
  obtain ⟨happly, hlin⟩ := conjugate_translate_linear Q (c₁ i₀) (c₂ i₀)
  refine ⟨U, by rw [hlin]; exact hdet (hspan₁ ▸ hlt), fun a ↦ ?_, fun i ↦ by rw [hlin, hQV i]⟩
  rw [happly, show c₁ a - c₁ i₀ = -(v₁ a) by dsimp [v₁]; abel, map_neg, hQ a]; abel

/-- Whenever `finrank (vectorSpan ℝ (Set.range c₁)) < n`, two nonempty finite point families in
`ℝ^n` with identical pairwise distances are related by a proper rigid motion
(`det U.linear = 1`). -/
theorem exists_affineIsometryEquiv_det_one_of_norm_sub_eq {m n : ℕ} (hm : 1 ≤ m)
    {c₁ c₂ : Fin m → Euc n} (hc : ∀ i j : Fin m, ‖c₁ i - c₁ j‖ = ‖c₂ i - c₂ j‖)
    (hdim : Module.finrank ℝ (vectorSpan ℝ (Set.range c₁)) < n) :
    ∃ U : Euc n ≃ᵃⁱ[ℝ] Euc n,
      LinearMap.det U.linear.toLinearMap = 1 ∧ ∀ i : Fin m, U (c₁ i) = c₂ i :=
  let ⟨U, hdet, hU, _⟩ := exists_affineIsometryEquiv_det_one_subspaces_and_centers hm hc
    (V₁ := Fin.elim0) (V₂ := Fin.elim0) (fun i ↦ i.elim0) (fun i ↦ i.elim0)
    (fun i ↦ i.elim0) (fun i ↦ i.elim0) (fun i ↦ i.elim0) hdim
  ⟨U, hdet, hU⟩

/-! ### Section 2: Egerváry Identity, Class Counts, and Signature Invariance -/

private lemma eq_of_pairwise_add_eq_nfc {m : ℕ} (hm : 1 ≤ m) {f g : Fin (m + 2) → ℝ}
    (h : ∀ p q : Fin (m + 2), p ≠ q → f p + f q = g p + g q) (p : Fin (m + 2)) : f p = g p := by
  let q := p.succAbove 0; let r := p.succAbove ⟨1, by omega⟩
  have hpq : p ≠ q := (p.succAbove_ne 0).symm
  have hpr : p ≠ r := (p.succAbove_ne ⟨1, by omega⟩).symm
  have hqr : q ≠ r := fun heq ↦ by
    have h01 : (0 : Fin (m + 1)) = ⟨1, by omega⟩ := p.succAbove_right_injective heq
    simp [Fin.ext_iff] at h01
  linarith [h p q hpq, h p r hpr, h q r hqr]

namespace EquidistantSpacing

variable {I n : ℕ}

/-- Egerváry inverse-sum identity on the radii of any non-coinciding maximal spacing:
`∑ i : Fin I, (1 / 2 - Y.radius i ^ 2)⁻¹ = 0`. -/
theorem IsMaximalNonCoinciding.sum_inv_half_sub_radius_sq_eq_zero {Y : EquidistantSpacing I n}
    (hY : Y.IsMaximalNonCoinciding) :
    (∑ i : Fin I, (1 / 2 - Y.radius i ^ 2)⁻¹) = 0 := by
  have hI3 := hY.three_le
  rcases I with _ | _ | d
  · omega
  · omega
  · obtain ⟨lam, _, hdist, hsum, _⟩ :=
      ((isOrthocentricSystem_tfae (by omega) Y.center).out 1 2).mp hY.isOrthocentricSystem_center
    have hlam_eq : ∀ p : Fin (d + 2), lam p = 1 / 2 - Y.radius p ^ 2 :=
      eq_of_pairwise_add_eq_nfc (by omega) fun p q hpq ↦ by
        linarith [hdist p q hpq, Y.norm_center_sub_center_sq hpq]
    simp_rw [← hlam_eq]
    exact hsum

/-- Partition of class indices into zero-dimension and positive-radius classes. -/
theorem zeroDimCount_add_card_radius_pos (Y : EquidistantSpacing I n) :
    Y.zeroDimCount + #{i : Fin I | 0 < Y.radius i} = I := by
  classical
  rw [Y.zeroDimCount_eq_card_radius_eq_zero]
  have hfilt : (Finset.univ.filter fun i : Fin I ↦ Y.radius i = 0) =
      Finset.univ.filter fun i : Fin I ↦ ¬ 0 < Y.radius i := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
    exact ⟨fun h ↦ h.le, fun h ↦ le_antisymm h (Y.radius_nonneg i)⟩
  rw [hfilt, add_comm, Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]

/-- Every non-coinciding maximal spacing has at least one positive-radius class. -/
theorem IsMaximalNonCoinciding.one_le_card_radius_pos {Y : EquidistantSpacing I n}
    (hY : Y.IsMaximalNonCoinciding) : 1 ≤ #{i : Fin I | 0 < Y.radius i} := by
  classical
  obtain ⟨i_in, hi_in, _⟩ := hY.existsUnique_isInnerClass
  have hpos : 0 < Y.radius i_in :=
    lt_trans (by positivity) (hY.sqrt_two_div_two_lt_radius_of_isInnerClass hi_in)
  exact Finset.card_pos.mpr ⟨i_in, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos⟩⟩

/-- In any non-coinciding maximal spacing, `3 ≤ Y.zeroDimCount + #{i | 0 < Y.radius i}`. -/
theorem IsMaximalNonCoinciding.three_le_zeroDimCount_add_card_radius_pos
    {Y : EquidistantSpacing I n} (hY : Y.IsMaximalNonCoinciding) :
    3 ≤ Y.zeroDimCount + #{i : Fin I | 0 < Y.radius i} := by
  rw [Y.zeroDimCount_add_card_radius_pos]; exact hY.three_le

/-- In any non-coinciding maximal spacing, `finrank ℝ Y.centersDirection < n`. -/
theorem IsMaximalNonCoinciding.finrank_centersDirection_lt {Y : EquidistantSpacing I n}
    (hY : Y.IsMaximalNonCoinciding) : Module.finrank ℝ Y.centersDirection < n := by
  obtain ⟨i_in, hi_in, _⟩ := hY.existsUnique_isInnerClass
  have hpos_rad : 0 < Y.radius i_in :=
    lt_trans (by positivity) (hY.sqrt_two_div_two_lt_radius_of_isInnerClass hi_in)
  have hpos_dim : 0 < Module.finrank ℝ (Y.classDirection i_in) :=
    (Y.radius_pos_iff_finrank_classDirection_pos i_in).mp hpos_rad
  have hle_sum : Module.finrank ℝ (Y.classDirection i_in) ≤
      ∑ i : Fin I, Module.finrank ℝ (Y.classDirection i) :=
    Finset.single_le_sum (f := fun i ↦ Module.finrank ℝ (Y.classDirection i))
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i_in)
  have htot := hY.1.finrank_centersDirection_add_sum_finrank_classDirection
  omega

/-- Dimension bound `Y.zeroDimCount + #{i | 0 < Y.radius i} - 2 ≤ n` for non-coinciding maximal
spacings. -/
theorem IsMaximalNonCoinciding.zeroDimCount_add_card_radius_pos_sub_two_le
    {Y : EquidistantSpacing I n} (hY : Y.IsMaximalNonCoinciding) :
    Y.zeroDimCount + #{i : Fin I | 0 < Y.radius i} - 2 ≤ n := by
  rw [Y.zeroDimCount_add_card_radius_pos, ← hY.finrank_centersDirection]
  have htot := hY.1.finrank_centersDirection_add_sum_finrank_classDirection
  omega

/-- When a non-coinciding maximal spacing has at least two positive-radius classes, its outer
equilateral normal form radius `r` is uniquely determined. -/
theorem IsEquilateralNormalForm.outerRadius_eq_unique {Y : EquidistantSpacing I n}
    (hY : Y.IsMaximalNonCoinciding) (hpos2 : 2 ≤ #{i : Fin I | 0 < Y.radius i}) {r r' : ℝ}
    (hrout : ∀ i : Fin I, Y.IsNonInnerClass i → 0 < Y.radius i → Y.radius i = r)
    (hrout' : ∀ i : Fin I, Y.IsNonInnerClass i → 0 < Y.radius i → Y.radius i = r') :
    r = r' := by
  classical
  obtain ⟨i_in, hi_in, hi_uniq⟩ := hY.existsUnique_isInnerClass
  have hpos_i : i_in ∈ Finset.univ.filter (fun i : Fin I ↦ 0 < Y.radius i) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      lt_trans (by positivity) (hY.sqrt_two_div_two_lt_radius_of_isInnerClass hi_in)⟩
  obtain ⟨j, hj_mem, hj_ne⟩ := Finset.exists_mem_ne
    (by omega : 1 < #(Finset.univ.filter fun i : Fin I ↦ 0 < Y.radius i)) i_in
  have hj_pos : 0 < Y.radius j := (Finset.mem_filter.mp hj_mem).2
  have hj_non : Y.IsNonInnerClass j := fun hj_in ↦
    hj_ne ((hi_uniq j hj_in).trans (hi_uniq i_in hi_in).symm)
  exact (hrout j hj_non hj_pos).symm.trans (hrout' j hj_non hj_pos)

end EquidistantSpacing

private lemma signature_eq_of_equiv_isMaximal {I n₁ n₂ : ℕ}
    {Y₁ : EquidistantSpacing I n₁} {Y₂ : EquidistantSpacing I n₂}
    (hY₁ : Y₁.IsMaximal) (hY₂ : Y₂.IsMaximal) (σ : Fin I ≃ Fin I)
    (hcc : Y₁.CentersCoincide ↔ Y₂.CentersCoincide)
    (hinn : ∀ i : Fin I, Y₁.IsInnerClass (σ i) ↔ Y₂.IsInnerClass i)
    (hfr : ∀ i : Fin I, Module.finrank ℝ (Y₁.classDirection (σ i)) =
      Module.finrank ℝ (Y₂.classDirection i)) :
    Y₁.signature = Y₂.signature := by
  classical
  have hz_eq : Y₁.zeroDimCount = Y₂.zeroDimCount := by
    rw [EquidistantSpacing.zeroDimCount_def, EquidistantSpacing.zeroDimCount_def]
    exact Finset.card_bij (fun i _ ↦ σ.symm i)
      (fun i hi ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        rw [← hfr (σ.symm i), σ.apply_symm_apply]; exact hi)
      (fun _ _ _ _ h ↦ σ.symm.injective h)
      (fun j hj ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        exact ⟨σ j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hfr j).trans hj⟩,
          σ.symm_apply_apply j⟩)
  by_cases hc : Y₁.CentersCoincide
  · have hc₂ : Y₂.CentersCoincide := hcc.mp hc
    rw [hc.signature_eq_sortedSignature, hc₂.signature_eq_sortedSignature]
    apply SpacingSignature.ext
    · rw [EquidistantSpacing.sortedSignature_zeroCount,
        EquidistantSpacing.sortedSignature_zeroCount, hz_eq]
    · rw [EquidistantSpacing.sortedSignature_posDims, EquidistantSpacing.sortedSignature_posDims,
        EquidistantSpacing.posDimMultiset_def, EquidistantSpacing.posDimMultiset_def]
      have hfilt : (Finset.univ.filter fun i : Fin I ↦
          0 < Module.finrank ℝ (Y₁.classDirection i)) =
          (Finset.univ.filter fun i : Fin I ↦
            0 < Module.finrank ℝ (Y₂.classDirection i)).map σ.toEmbedding := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
          Equiv.coe_toEmbedding]
        exact ⟨fun hi ↦ ⟨σ.symm i, by rw [← hfr (σ.symm i), σ.apply_symm_apply]; exact hi,
          σ.apply_symm_apply i⟩, fun ⟨j, hj, hji⟩ ↦ hji ▸ (hfr j).symm ▸ hj⟩
      rw [hfilt, Finset.map_val, Multiset.map_map]
      congr 1; exact Multiset.map_congr rfl fun j _ ↦ hfr j
  · have hY₁nc : Y₁.IsMaximalNonCoinciding := ⟨hY₁, hc⟩
    have hY₂nc : Y₂.IsMaximalNonCoinciding := ⟨hY₂, fun h ↦ hc (hcc.mpr h)⟩
    obtain ⟨i₂, hi₂, _⟩ := hY₂nc.existsUnique_isInnerClass
    have hi₁ : Y₁.IsInnerClass (σ i₂) := (hinn i₂).mpr hi₂
    apply SpacingSignature.ext
    · rw [EquidistantSpacing.signature_zeroCount, EquidistantSpacing.signature_zeroCount, hz_eq]
    · rw [hY₁nc.signature_posDims_of_isInnerClass hi₁,
        hY₂nc.signature_posDims_of_isInnerClass hi₂, hfr i₂]
      congr 2
      have hfilt : (Finset.univ.filter fun j : Fin I ↦
          j ≠ σ i₂ ∧ 0 < Module.finrank ℝ (Y₁.classDirection j)) =
          (Finset.univ.filter fun j : Fin I ↦
            j ≠ i₂ ∧ 0 < Module.finrank ℝ (Y₂.classDirection j)).map σ.toEmbedding := by
        ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
          Equiv.coe_toEmbedding]
        refine ⟨fun ⟨hx_ne, hx_pos⟩ ↦ ⟨σ.symm x, ⟨fun h ↦ hx_ne (by rw [← h, σ.apply_symm_apply]),
          by rw [← hfr (σ.symm x), σ.apply_symm_apply]; exact hx_pos⟩, σ.apply_symm_apply x⟩,
          fun ⟨j, ⟨hj_ne, hj_pos⟩, hjx⟩ ↦ ⟨hjx ▸ σ.injective.ne hj_ne, hjx ▸ (hfr j).symm ▸ hj_pos⟩⟩
      rw [hfilt, Finset.map_val, Multiset.map_map]
      exact Multiset.map_congr rfl fun j _ ↦ hfr j

/-- Rigid motions preserve `signature` on maximal spacings. -/
theorem EquidistantSpacing.IsMaximal.mapAffineIsometryEquiv_signature {I n : ℕ}
    {Y : EquidistantSpacing I n} (hY : Y.IsMaximal) (U : Euc n ≃ᵃⁱ[ℝ] Euc n) :
    (Y.mapAffineIsometryEquiv U).signature = Y.signature :=
  signature_eq_of_equiv_isMaximal ((Y.mapAffineIsometryEquiv_isMaximal_iff U).mpr hY) hY
    (Equiv.refl (Fin I)) (Y.mapAffineIsometryEquiv_centersCoincide_iff U)
    (fun i ↦ Y.mapAffineIsometryEquiv_isInnerClass_iff U i)
    (fun i ↦ Y.finrank_classDirection_mapAffineIsometryEquiv U i)

/-- Class permutations preserve `signature` on maximal spacings. -/
theorem EquidistantSpacing.IsMaximal.permuteClasses_signature {I n : ℕ}
    {Y : EquidistantSpacing I n} (hY : Y.IsMaximal) (σ : Fin I ≃ Fin I) :
    (Y.permuteClasses σ).signature = Y.signature :=
  signature_eq_of_equiv_isMaximal ((Y.permuteClasses_isMaximal_iff σ).mpr hY) hY σ.symm
    (Y.permuteClasses_centersCoincide_iff σ)
    (fun i ↦ by rw [Y.permuteClasses_isInnerClass_iff σ (σ.symm i), σ.apply_symm_apply])
    (fun i ↦ by rw [Y.permuteClasses_classDirection σ (σ.symm i), σ.apply_symm_apply])

/-- Inner-preserving squash-and-stretch isomorphisms preserve `signature` on maximal spacings. -/
theorem IsInnerSquashStretchIsoBy.signature_eq_of_isMaximal {I n : ℕ}
    {Y Y' : EquidistantSpacing I n} {f : Euc n → Euc n}
    (hY : Y.IsMaximal) (hiso : IsInnerSquashStretchIsoBy Y Y' f) :
    Y.signature = Y'.signature :=
  signature_eq_of_equiv_isMaximal hY (hiso.1.isMaximal_iff.mpr hY) (Equiv.refl (Fin I))
    hiso.1.centersCoincide_iff.symm hiso.2
    (fun i ↦ congrArg (fun V : Submodule ℝ (Euc n) ↦ Module.finrank ℝ V)
      (hiso.1.classDirection_eq i).symm)

/-- Inner-preserving spacing isometries preserve `signature` on maximal spacings. -/
theorem AreInnerSpacingIsometric.signature_eq_of_isMaximal {I n : ℕ}
    {Y Y' : EquidistantSpacing I n} (hY : Y.IsMaximal) (h : AreInnerSpacingIsometric Y Y') :
    Y.signature = Y'.signature := by
  have haux : ∀ A B : EquidistantSpacing I n, AreInnerSpacingIsometric A B →
      A.IsMaximal → A.signature = B.signature := by
    intro A B hAB
    induction hAB with
    | rel X Z hstep =>
      intro hX
      rcases hstep with ⟨U, hU⟩ | ⟨σ, rfl⟩ | ⟨f, hf⟩
      · obtain rfl := isTriviallyIsomorphicBy_iff_eq_mapAffineIsometryEquiv.mp hU
        exact ((Z.mapAffineIsometryEquiv_isMaximal_iff U).mp hX).mapAffineIsometryEquiv_signature U
      · exact (hX.permuteClasses_signature σ).symm
      · exact hf.signature_eq_of_isMaximal hX
    | refl => exact fun _ ↦ rfl
    | symm X Z hXZ ih =>
      intro hZ
      exact (ih ((AreInnerSpacingIsometric.to_areSpacingIsometric hXZ).isMaximal_iff.mpr hZ)).symm
    | trans X W Z hXW _ ih₁ ih₂ =>
      intro hX
      exact (ih₁ hX).trans
        (ih₂ ((AreInnerSpacingIsometric.to_areSpacingIsometric hXW).isMaximal_iff.mp hX))
  exact haux Y Y' h hY

/-! ### Section 3: Characterization of Equilateral Normal Form (Proposition 2.6.9) -/

/-- Backward half of Proposition 2.6.9(2a) for all `2 ≤ I`: any maximal spacing whose translated
centers lie at `0` with radii `√2 / 2` is in equilateral normal form. -/
theorem EquidistantSpacing.IsMaximal.isEquilateralNormalForm_of_exists_center_zero_radius_eq
    {I n : ℕ} {Y : EquidistantSpacing I n} (hY : Y.IsMaximal) (hI : 2 ≤ I)
    (h : ∃ U : Euc n ≃ᵃⁱ[ℝ] Euc n, ∀ i : Fin I,
      (Y.mapAffineIsometryEquiv U).center i = 0 ∧
      (Y.mapAffineIsometryEquiv U).radius i = Real.sqrt 2 / 2) :
    Y.IsEquilateralNormalForm := by
  obtain ⟨U, hU⟩ := h
  have hcU : (Y.mapAffineIsometryEquiv U).CentersCoincide := fun i j ↦ by
    rw [(hU i).1, (hU j).1]
  have hc : Y.CentersCoincide := (Y.mapAffineIsometryEquiv_centersCoincide_iff U).mp hcU
  exact IsMaximalCoinciding.isEquilateralNormalForm_of_two_le ⟨hY, hc⟩ hI

/-- Proposition 2.6.9(2a) (`3 ≤ I`): a coinciding-center maximal spacing with `3 ≤ I` is in
equilateral normal form if and only if some proper rigid motion puts all centers at `0` and all
radii equal to `√2 / 2`. -/
theorem EquidistantSpacing.CentersCoincide.isEquilateralNormalForm_iff_of_three_le
    {I n : ℕ} {Y : EquidistantSpacing I n} (hY : Y.IsMaximalCoinciding) (hI : 3 ≤ I) :
    Y.IsEquilateralNormalForm ↔
      ∃ U : Euc n ≃ᵃⁱ[ℝ] Euc n,
        LinearMap.det U.linear.toLinearMap = 1 ∧
        ∀ i : Fin I,
          (Y.mapAffineIsometryEquiv U).center i = 0 ∧
          (Y.mapAffineIsometryEquiv U).radius i = Real.sqrt 2 / 2 := by
  refine ⟨fun _ ↦ ?_, fun ⟨U, _, hU⟩ ↦
    hY.1.isEquilateralNormalForm_of_exists_center_zero_radius_eq (by omega) ⟨U, hU⟩⟩
  let i₀ : Fin I := ⟨0, Y.one_le⟩
  let U : Euc n ≃ᵃⁱ[ℝ] Euc n := AffineIsometryEquiv.vaddConst ℝ (-Y.center i₀)
  have hdet : LinearMap.det U.linear.toLinearMap = 1 := by
    change LinearMap.det (LinearMap.id : Euc n →ₗ[ℝ] Euc n) = 1
    exact LinearMap.det_id
  refine ⟨U, hdet, fun i ↦ ⟨?_, ?_⟩⟩
  · rw [Y.mapAffineIsometryEquiv_center U i]
    change Y.center i + (-Y.center i₀) = 0
    rw [hY.2 i i₀, add_neg_cancel]
  · rw [Y.mapAffineIsometryEquiv_radius U i]
    exact hY.2.radius_eq_sqrt_two_div_two hI i

/-- Sharpness witness for `3 ≤ I` in Proposition 2.6.9(2a): `exampleStretchedRhombus` (`I = 2`)
is coinciding-center maximal and in equilateral normal form, yet no rigid motion makes its radii
equal `√2 / 2`. -/
theorem exampleStretchedRhombus_isEquilateralNormalForm_radius_ne :
    exampleStretchedRhombus.IsMaximalCoinciding ∧
    exampleStretchedRhombus.IsEquilateralNormalForm ∧
    ∀ U : Euc 2 ≃ᵃⁱ[ℝ] Euc 2,
      (exampleStretchedRhombus.mapAffineIsometryEquiv U).radius 0 ≠ Real.sqrt 2 / 2 := by
  have hmaxc := isMaximalCoinciding_exampleStretchedRhombus
  refine ⟨hmaxc, hmaxc.isEquilateralNormalForm_of_two_le (by decide), fun U hEq ↦ ?_⟩
  rw [EquidistantSpacing.mapAffineIsometryEquiv_radius, exampleStretchedRhombus_radius] at hEq
  have hsq : ((3 / 5 : ℝ)) ^ 2 = (Real.sqrt 2 / 2) ^ 2 :=
    congrArg (· ^ 2) (by simpa using hEq)
  rw [div_pow, div_pow, Real.sq_sqrt zero_le_two] at hsq
  norm_num at hsq

/-- Proposition 2.6.9(2b): a non-coinciding maximal spacing `Y` is in equilateral normal form if
and only if up to class reindexing `σ` and proper rigid motion `U` (`det U.linear = 1`), its centers
and radii equal `canonicalNonCoincidingCenters` and `canonicalNonCoincidingRadii`. -/
theorem EquidistantSpacing.IsMaximalNonCoinciding.isEquilateralNormalForm_iff_canonical
    {I n : ℕ} {Y : EquidistantSpacing I n} (hY : Y.IsMaximalNonCoinciding) :
    Y.IsEquilateralNormalForm ↔
      ∃ (r : ℝ) (_ : r ∈ Set.Ioo (0 : ℝ) (Real.sqrt 2 / 2))
        (σ : Fin (Y.zeroDimCount + #{i : Fin I | 0 < Y.radius i}) ≃ Fin I)
        (U : Euc n ≃ᵃⁱ[ℝ] Euc n),
        LinearMap.det U.linear.toLinearMap = 1 ∧
        (∀ p : Fin (Y.zeroDimCount + #{i : Fin I | 0 < Y.radius i}),
          U (Y.center (σ p)) =
            canonicalNonCoincidingCenters Y.zeroDimCount #{i : Fin I | 0 < Y.radius i} n r
              hY.zeroDimCount_add_card_radius_pos_sub_two_le p) ∧
        (∀ p : Fin (Y.zeroDimCount + #{i : Fin I | 0 < Y.radius i}),
          Y.radius (σ p) =
            canonicalNonCoincidingRadii Y.zeroDimCount #{i : Fin I | 0 < Y.radius i} r p) := by
  classical
  set k' := Y.zeroDimCount
  set k := #{i : Fin I | 0 < Y.radius i}
  have hk_pos : 1 ≤ k := hY.one_le_card_radius_pos
  have hsum_eq : k' + k = I := Y.zeroDimCount_add_card_radius_pos
  have hsum3 : 3 ≤ k' + k := hY.three_le_zeroDimCount_add_card_radius_pos
  have hdim_le : k' + k - 2 ≤ n := hY.zeroDimCount_add_card_radius_pos_sub_two_le
  constructor
  · rintro ⟨_, r, hr, houter⟩
    obtain ⟨i_in, hi_in, hi_uniq⟩ := hY.existsUnique_isInnerClass
    have hri_in_gt : Real.sqrt 2 / 2 < Y.radius i_in :=
      hY.sqrt_two_div_two_lt_radius_of_isInnerClass hi_in
    have hri_in_pos : 0 < Y.radius i_in := lt_trans (by positivity) hri_in_gt
    let S_pos : Finset (Fin I) := Finset.univ.filter fun j : Fin I ↦ 0 < Y.radius j
    let S_posOut : Finset (Fin I) := Finset.univ.filter fun j : Fin I ↦ j ≠ i_in ∧ 0 < Y.radius j
    let S_zero : Finset (Fin I) := Finset.univ.filter fun j : Fin I ↦ Y.radius j = 0
    have hS_pos_eq : S_pos = insert i_in S_posOut := by
      ext j
      simp only [S_pos, S_posOut, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      exact ⟨fun hj ↦ if h : j = i_in then Or.inl h else Or.inr ⟨h, hj⟩,
        fun h ↦ h.elim (fun hj ↦ hj ▸ hri_in_pos) And.right⟩
    have hi_notMem : i_in ∉ S_posOut := by simp [S_posOut]
    have hcard_posOut : Fintype.card S_posOut = k - 1 := by
      have hk_def : k = #S_pos := rfl
      rw [Fintype.card_coe, hk_def, hS_pos_eq, Finset.card_insert_of_notMem hi_notMem]; omega
    have hcard_zero : Fintype.card S_zero = k' := by
      rw [Fintype.card_coe]; exact Y.zeroDimCount_eq_card_radius_eq_zero.symm
    let ePos : Fin (k - 1) ≃ S_posOut := (Fintype.equivFinOfCardEq hcard_posOut).symm
    let eZero : Fin k' ≃ S_zero := (Fintype.equivFinOfCardEq hcard_zero).symm
    let toFun (p : Fin (k' + k)) : Fin I :=
      if h0 : p.1 = 0 then i_in
      else if hp : p.1 < k then (ePos ⟨p.1 - 1, by omega⟩).1
      else (eZero ⟨p.1 - k, by omega⟩).1
    have htoFun_zero : ∀ (p : Fin (k' + k)), p.1 = 0 → toFun p = i_in := fun p h ↦ by
      simp [toFun, h]
    have htoFun_pos : ∀ (p : Fin (k' + k)) (_ : p.1 ≠ 0) (_ : p.1 < k),
        toFun p = (ePos ⟨p.1 - 1, by omega⟩).1 := fun p h0 hk ↦ by
      simp [toFun, h0, hk]
    have htoFun_ge : ∀ (p : Fin (k' + k)) (_ : k ≤ p.1),
        toFun p = (eZero ⟨p.1 - k, by omega⟩).1 := fun p hk ↦ by
      simp [toFun, show p.1 ≠ 0 by omega, show ¬ p.1 < k by omega]
    have hpos_mem : ∀ (p : Fin (k' + k)) (h0 : p.1 ≠ 0) (hk : p.1 < k),
        toFun p ≠ i_in ∧ 0 < Y.radius (toFun p) := fun p h0 hk ↦ by
      rw [htoFun_pos p h0 hk]
      have hm := (ePos ⟨p.1 - 1, by omega⟩).2
      simpa only [S_posOut, Finset.mem_filter, Finset.mem_univ, true_and] using hm
    have hzero_mem : ∀ (p : Fin (k' + k)) (_ : k ≤ p.1), Y.radius (toFun p) = 0 := fun p hk ↦ by
      rw [htoFun_ge p hk]
      have hm := (eZero ⟨p.1 - k, by omega⟩).2
      simpa only [S_zero, Finset.mem_filter, Finset.mem_univ, true_and] using hm
    have htoFun_inj : Function.Injective toFun := fun a b hab ↦ by
      by_cases ha0 : a.1 = 0 <;> by_cases hb0 : b.1 = 0
      · exact Fin.ext (ha0.trans hb0.symm)
      · rw [htoFun_zero a ha0] at hab
        by_cases hbk : b.1 < k
        · exact absurd hab.symm (hpos_mem b hb0 hbk).1
        · exact absurd (hab ▸ hri_in_pos) (by simp [hzero_mem b (not_lt.mp hbk)])
      · rw [htoFun_zero b hb0] at hab
        by_cases hak : a.1 < k
        · exact absurd hab (hpos_mem a ha0 hak).1
        · exact absurd (hab ▸ hzero_mem a (not_lt.mp hak)) hri_in_pos.ne'
      · by_cases hak : a.1 < k <;> by_cases hbk : b.1 < k
        · have heq := (htoFun_pos a ha0 hak).symm.trans (hab.trans (htoFun_pos b hb0 hbk))
          have hidx := congrArg Fin.val (ePos.injective (Subtype.ext heq))
          change a.1 - 1 = b.1 - 1 at hidx; exact Fin.ext (by omega)
        · have hp := (hpos_mem a ha0 hak).2
          rw [hab, hzero_mem b (not_lt.mp hbk)] at hp; exact absurd hp (lt_irrefl 0)
        · have hp := (hpos_mem b hb0 hbk).2
          rw [← hab, hzero_mem a (not_lt.mp hak)] at hp; exact absurd hp (lt_irrefl 0)
        · have heq := (htoFun_ge a (not_lt.mp hak)).symm.trans
            (hab.trans (htoFun_ge b (not_lt.mp hbk)))
          have hidx := congrArg Fin.val (eZero.injective (Subtype.ext heq))
          change a.1 - k = b.1 - k at hidx; exact Fin.ext (by omega)
    let σ : Fin (k' + k) ≃ Fin I :=
      Equiv.ofBijective toFun ((Fintype.bijective_iff_injective_and_card toFun).mpr
        ⟨htoFun_inj, by simp [hsum_eq]⟩)
    have hσ_zero : σ ⟨0, by omega⟩ = i_in := htoFun_zero ⟨0, by omega⟩ rfl
    have hσ_outer : ∀ p : Fin (k' + k), p.1 ≠ 0 →
        Y.radius (σ p) = canonicalNonCoincidingRadii k' k r p := fun p hp0 ↦ by
      rw [canonicalNonCoincidingRadii_def, ite_eq_right hp0]
      by_cases hpk : p.1 < k
      · rw [ite_eq_left hpk]
        obtain ⟨hne, hpos⟩ := hpos_mem p hp0 hpk
        exact houter (toFun p) (fun hin ↦ hne ((hi_uniq _ hin).trans (hi_uniq i_in hi_in).symm))
          hpos
      · rw [ite_eq_right hpk]; exact hzero_mem p (not_lt.mp hpk)
    let p₀ : Fin (k' + k) := ⟨0, by omega⟩
    have hsum_Y : (∑ p : Fin (k' + k), (1 / 2 - Y.radius (σ p) ^ 2)⁻¹) = 0 := by
      rw [σ.sum_comp (fun i ↦ (1 / 2 - Y.radius i ^ 2)⁻¹)]
      exact hY.sum_inv_half_sub_radius_sq_eq_zero
    have hsum_can := sum_inv_half_sub_canonicalNonCoincidingRadii_sq hk_pos hsum3 hr
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ p₀)] at hsum_Y hsum_can
    have herase : (∑ p ∈ Finset.univ.erase p₀, (1 / 2 - Y.radius (σ p) ^ 2)⁻¹) =
        ∑ p ∈ Finset.univ.erase p₀, (1 / 2 - canonicalNonCoincidingRadii k' k r p ^ 2)⁻¹ :=
      Finset.sum_congr rfl fun p hp ↦
        by rw [hσ_outer p fun h ↦ Finset.ne_of_mem_erase hp (Fin.ext h)]
    have hinv_eq : (1 / 2 - Y.radius (σ p₀) ^ 2)⁻¹ =
        (1 / 2 - canonicalNonCoincidingRadii k' k r p₀ ^ 2)⁻¹ := by linarith
    have hsq_eq : Y.radius (σ p₀) ^ 2 = canonicalNonCoincidingRadii k' k r p₀ ^ 2 := by
      have h1 := inv_inj.mp hinv_eq; linarith
    have hrad_all : ∀ p : Fin (k' + k),
        Y.radius (σ p) = canonicalNonCoincidingRadii k' k r p := fun p ↦ by
      by_cases hp0 : p.1 = 0
      · rw [show p = p₀ from Fin.ext hp0]
        exact (sq_eq_sq₀ (Y.radius_nonneg _)
          (canonicalNonCoincidingRadii_mem_Icc hk_pos hsum3 hr p₀).1).mp hsq_eq
      · exact hσ_outer p hp0
    have hdist_eq : ∀ p q : Fin (k' + k),
        ‖Y.center (σ p) - Y.center (σ q)‖ =
          ‖canonicalNonCoincidingCenters k' k n r hdim_le p -
            canonicalNonCoincidingCenters k' k n r hdim_le q‖ := fun p q ↦ by
      by_cases hpq : p = q
      · subst hpq; simp
      · apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
        rw [Y.norm_center_sub_center_sq (σ.injective.ne hpq),
          canonicalNonCoincidingCenters_norm_sub_sq hk_pos hsum3 hr hdim_le hpq,
          hrad_all p, hrad_all q]
    have hcen_lt : Module.finrank ℝ (vectorSpan ℝ (Set.range (Y.center ∘ σ))) < n := by
      rw [σ.surjective.range_comp Y.center, ← Y.centersDirection_eq_vectorSpan]
      exact hY.finrank_centersDirection_lt
    obtain ⟨U, hdet, hU⟩ :=
      exists_affineIsometryEquiv_det_one_of_norm_sub_eq (by omega) hdist_eq hcen_lt
    exact ⟨r, hr, σ, U, hdet, hU, hrad_all⟩
  · rintro ⟨r, hr, σ, U, _, _, hrad⟩
    refine ⟨hY.1, r, hr, fun i hni hpos ↦ ?_⟩
    let p := σ.symm i
    have hri : Y.radius i = canonicalNonCoincidingRadii k' k r p :=
      (σ.apply_symm_apply i) ▸ hrad p
    have hp0 : p.1 ≠ 0 := fun hp0 ↦ by
      have hgt : Real.sqrt 2 / 2 < Y.radius i := by
        rw [hri, canonicalNonCoincidingRadii_def, ite_eq_left hp0]
        exact sqrt_two_div_two_lt_normalFormInnerRadius hk_pos hsum3 hr
      exact hni ((hY.isInnerClass_iff_radius_gt i).mpr hgt)
    rw [hri, canonicalNonCoincidingRadii_def, ite_eq_right hp0] at hpos ⊢
    by_cases hpk : p.1 < k
    · exact ite_eq_left hpk
    · rw [ite_eq_right hpk] at hpos; exact absurd hpos (lt_irrefl 0)

/-- Combined Proposition 2.6.9 (`3 ≤ I`): characterization of equilateral normal forms across both
the coinciding-center and non-coinciding regimes. -/
theorem EquidistantSpacing.IsMaximal.isEquilateralNormalForm_iff_of_three_le {I n : ℕ}
    {Y : EquidistantSpacing I n} (hY : Y.IsMaximal) (hI : 3 ≤ I) :
    Y.IsEquilateralNormalForm ↔
      (Y.IsMaximalCoinciding ∧
        ∃ U : Euc n ≃ᵃⁱ[ℝ] Euc n,
          LinearMap.det U.linear.toLinearMap = 1 ∧
          ∀ i : Fin I,
            (Y.mapAffineIsometryEquiv U).center i = 0 ∧
            (Y.mapAffineIsometryEquiv U).radius i = Real.sqrt 2 / 2) ∨
      (Y.IsMaximalNonCoinciding ∧
        ∃ (r : ℝ) (_ : r ∈ Set.Ioo (0 : ℝ) (Real.sqrt 2 / 2))
          (hdim : Y.zeroDimCount + #{i : Fin I | 0 < Y.radius i} - 2 ≤ n)
          (σ : Fin (Y.zeroDimCount + #{i : Fin I | 0 < Y.radius i}) ≃ Fin I)
          (U : Euc n ≃ᵃⁱ[ℝ] Euc n),
          LinearMap.det U.linear.toLinearMap = 1 ∧
          (∀ p : Fin (Y.zeroDimCount + #{i : Fin I | 0 < Y.radius i}),
            U (Y.center (σ p)) =
              canonicalNonCoincidingCenters Y.zeroDimCount #{i : Fin I | 0 < Y.radius i} n r
                hdim p) ∧
          (∀ p : Fin (Y.zeroDimCount + #{i : Fin I | 0 < Y.radius i}),
            Y.radius (σ p) =
              canonicalNonCoincidingRadii Y.zeroDimCount #{i : Fin I | 0 < Y.radius i} r p)) := by
  constructor
  · intro hENF
    by_cases hc : Y.CentersCoincide
    · have hYc : Y.IsMaximalCoinciding := ⟨hY, hc⟩
      exact Or.inl ⟨hYc, (EquidistantSpacing.CentersCoincide.isEquilateralNormalForm_iff_of_three_le
        hYc hI).mp hENF⟩
    · have hYnc : Y.IsMaximalNonCoinciding := ⟨hY, hc⟩
      obtain ⟨r, hr, σ, U, hdet, hU, hrad⟩ := hYnc.isEquilateralNormalForm_iff_canonical.mp hENF
      exact Or.inr ⟨hYnc, r, hr, hYnc.zeroDimCount_add_card_radius_pos_sub_two_le,
        σ, U, hdet, hU, hrad⟩
  · rintro (⟨hYc, hU⟩ | ⟨hYnc, r, hr, _, σ, U, hdet, hU, hrad⟩)
    · exact (EquidistantSpacing.CentersCoincide.isEquilateralNormalForm_iff_of_three_le
        hYc hI).mpr hU
    · exact hYnc.isEquilateralNormalForm_iff_canonical.mpr ⟨r, hr, σ, U, hdet, hU, hrad⟩

/-! ### Section 4: Signature Rigidity and Classification Isometries (Lemma 2.7.4) -/

/-- Two maximal equidistant spacings with equal signatures either both have coinciding centers or
both have non-coinciding centers. -/
theorem EquidistantSpacing.IsMaximal.centersCoincide_iff_of_signature_eq {I₁ I₂ n : ℕ}
    {Y₁ : EquidistantSpacing I₁ n} {Y₂ : EquidistantSpacing I₂ n}
    (hY₁ : Y₁.IsMaximal) (hY₂ : Y₂.IsMaximal) (hsig : Y₁.signature = Y₂.signature) :
    Y₁.CentersCoincide ↔ Y₂.CentersCoincide := by
  have hc₁ : Y₁.CentersCoincide ↔ Y₁.signature.dimSum = n := by
    rw [Y₁.centersCoincide_iff_finrank_centersDirection_eq_zero, Y₁.signature_dimSum]
    have hdim := hY₁.finrank_centersDirection_add_sum_finrank_classDirection; omega
  have hc₂ : Y₂.CentersCoincide ↔ Y₂.signature.dimSum = n := by
    rw [Y₂.centersCoincide_iff_finrank_centersDirection_eq_zero, Y₂.signature_dimSum]
    have hdim := hY₂.finrank_centersDirection_add_sum_finrank_classDirection; omega
  rw [hc₁, hc₂, hsig]

private lemma card_filter_eq_count_posDimMultiset {I n : ℕ} (Y : EquidistantSpacing I n)
    {d : ℕ} (hd : 0 < d) :
    #{i : Fin I | Module.finrank ℝ (Y.classDirection i) = d} =
      Y.posDimMultiset.count d := by
  rw [EquidistantSpacing.posDimMultiset_def, Multiset.count_map, ← Finset.filter_val,
    ← Finset.card_def]
  congr 1; ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun hi ↦ ⟨hi ▸ hd, hi.symm⟩, fun ⟨_, hi⟩ ↦ hi.symm⟩

private lemma eq_permuteClasses_mapAffineIsometryEquiv_of_centers_radii_directions {I n : ℕ}
    {Y Y' : EquidistantSpacing I n} (hY : Y.IsMaximal) (hY' : Y'.IsMaximal)
    (σ : Fin I ≃ Fin I) (U : Euc n ≃ᵃⁱ[ℝ] Euc n)
    (hc : ∀ i : Fin I, U (Y.center (σ i)) = Y'.center i)
    (hr : ∀ i : Fin I, Y.radius (σ i) = Y'.radius i)
    (hV : ∀ i : Fin I, (Y.classDirection (σ i)).map U.linear.toLinearMap = Y'.classDirection i) :
    Y' = (Y.mapAffineIsometryEquiv U).permuteClasses σ := by
  ext i z
  rw [EquidistantSpacing.permuteClasses_classes, EquidistantSpacing.mapAffineIsometryEquiv_classes,
    Y.classes_eq_sphere_inter_of_isMaximal hY (σ i),
    Y'.classes_eq_sphere_inter_of_isMaximal hY' i, Set.image_inter U.injective]
  have hsphere : U '' Metric.sphere (Y.center (σ i)) (Y.radius (σ i)) =
      Metric.sphere (Y'.center i) (Y'.radius i) := by
    ext w; simp only [Set.mem_image, Metric.mem_sphere]
    refine ⟨?_, fun hw ↦ ⟨U.symm w, by rw [← U.dist_map, U.apply_symm_apply, hc i, hr i, hw],
      U.apply_symm_apply w⟩⟩
    rintro ⟨x, hx, rfl⟩; rw [← hc i, U.dist_map, hx, hr i]
  have hspan_map : U '' (Y.classAffineSpan (σ i) : Set (Euc n)) =
      (Y'.classAffineSpan i : Set (Euc n)) := by
    have hA1 : Y.classAffineSpan (σ i) =
        AffineSubspace.mk' (Y.center (σ i)) (Y.classDirection (σ i)) :=
      (AffineSubspace.mk'_eq (Y.center_mem_classAffineSpan (σ i))).symm
    have hA2 : Y'.classAffineSpan i = AffineSubspace.mk' (Y'.center i) (Y'.classDirection i) :=
      (AffineSubspace.mk'_eq (Y'.center_mem_classAffineSpan i)).symm
    change ((Y.classAffineSpan (σ i)).map U.toAffineIsometry.toAffineMap : Set (Euc n)) = _
    rw [hA1, hA2, AffineSubspace.map_mk']
    have hlin : (U.toAffineIsometry.toAffineMap).linear = U.linear.toLinearMap := rfl
    have hc' : U.toAffineIsometry.toAffineMap (Y.center (σ i)) = Y'.center i := hc i
    rw [hlin, hc', hV i]
  rw [hsphere, hspan_map]

private lemma exists_perm_finrank_eq_of_coinciding_signature_eq {I n : ℕ}
    {Y Y' : EquidistantSpacing I n} (hc : Y.CentersCoincide) (hc' : Y'.CentersCoincide)
    (hsig : Y.signature = Y'.signature) :
    ∃ σ : Fin I ≃ Fin I, ∀ i : Fin I,
      Module.finrank ℝ (Y.classDirection (σ i)) = Module.finrank ℝ (Y'.classDirection i) := by
  classical
  have hsort : Y.sortedSignature = Y'.sortedSignature := by
    rwa [← hc.signature_eq_sortedSignature, ← hc'.signature_eq_sortedSignature]
  have hz_eq : Y.zeroDimCount = Y'.zeroDimCount := by
    rw [← Y.sortedSignature_zeroCount, ← Y'.sortedSignature_zeroCount, hsort]
  have hms_eq : Y.posDimMultiset = Y'.posDimMultiset := by
    have hp := congrArg SpacingSignature.posDims hsort
    rw [Y.sortedSignature_posDims, Y'.sortedSignature_posDims] at hp
    have h1 := Multiset.sort_eq Y.posDimMultiset (· ≥ ·)
    have h2 := Multiset.sort_eq Y'.posDimMultiset (· ≥ ·)
    rw [hp] at h1; exact h1.symm.trans h2
  let f : Fin I → ℕ := fun i ↦ Module.finrank ℝ (Y.classDirection i)
  let g : Fin I → ℕ := fun i ↦ Module.finrank ℝ (Y'.classDirection i)
  have hfib : ∀ d : ℕ, Fintype.card {i : Fin I // g i = d} =
      Fintype.card {i : Fin I // f i = d} := fun d ↦ by
    rw [Fintype.card_subtype, Fintype.card_subtype]
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · dsimp only [f, g]; rw [← Y'.zeroDimCount_def, ← Y.zeroDimCount_def, hz_eq]
    · rw [card_filter_eq_count_posDimMultiset Y' hd, card_filter_eq_count_posDimMultiset Y hd,
        hms_eq]
  let eFib : ∀ d : ℕ, {i : Fin I // g i = d} ≃ {i : Fin I // f i = d} :=
    fun d ↦ Fintype.equivOfCardEq (hfib d)
  exact ⟨(Equiv.sigmaFiberEquiv g).symm.trans
    ((Equiv.sigmaCongrRight eFib).trans (Equiv.sigmaFiberEquiv f)),
    fun i ↦ (eFib (g i) ⟨i, rfl⟩).2⟩

private lemma exists_properRigid_permute_of_coinciding_signature_eq_of_finrank_imp_radius
    {I n : ℕ} {Y Y' : EquidistantSpacing I n}
    (hY : Y.IsMaximalCoinciding) (hY' : Y'.IsMaximalCoinciding)
    (hsig : Y.signature = Y'.signature)
    (hfr_rad : ∀ σ : Fin I ≃ Fin I,
      (∀ i : Fin I,
        Module.finrank ℝ (Y.classDirection (σ i)) = Module.finrank ℝ (Y'.classDirection i)) →
      ∀ i : Fin I, Y.radius (σ i) = Y'.radius i) :
    ∃ (U : Euc n ≃ᵃⁱ[ℝ] Euc n) (σ : Fin I ≃ Fin I),
      LinearMap.det U.linear.toLinearMap = 1 ∧
      Y' = (Y.mapAffineIsometryEquiv U).permuteClasses σ := by
  obtain ⟨σ, hfr⟩ := exists_perm_finrank_eq_of_coinciding_signature_eq hY.2 hY'.2 hsig
  obtain ⟨Q, hdet, hQV⟩ := exists_rotation_map_subspaces
    (fun _ _ hij ↦ Y.classDirection_ortho (σ.injective.ne hij))
    (fun _ _ hij ↦ Y'.classDirection_ortho hij) hfr
  let c₀ := Y.center ⟨0, Y.one_le⟩; let c₀' := Y'.center ⟨0, Y'.one_le⟩
  let U : Euc n ≃ᵃⁱ[ℝ] Euc n :=
    (AffineIsometryEquiv.vaddConst ℝ (-c₀)).trans
      (Q.toAffineIsometryEquiv.trans (AffineIsometryEquiv.vaddConst ℝ c₀'))
  obtain ⟨happly, hlin⟩ := conjugate_translate_linear Q c₀ c₀'
  refine ⟨U, σ, by rw [hlin, hdet],
    eq_permuteClasses_mapAffineIsometryEquiv_of_centers_radii_directions hY.1 hY'.1 σ U
      (fun i ↦ by rw [happly, hY.2 (σ i) ⟨0, Y.one_le⟩, sub_self, map_zero, zero_add,
        hY'.2 i ⟨0, Y'.one_le⟩])
      (hfr_rad σ hfr)
      (fun i ↦ by rw [hlin, hQV i])⟩

/-- Lemma 2.7.4(1)(i) (coinciding centers, `3 ≤ I`): any two coinciding-center maximal spacings
with `3 ≤ I` and equal signatures are related by a proper rigid motion (`det U.linear = 1`) and a
class permutation. -/
theorem exists_properRigid_permute_of_coinciding_three_le_signature_eq {I n : ℕ}
    {Y Y' : EquidistantSpacing I n}
    (hY : Y.IsMaximalCoinciding) (hY' : Y'.IsMaximalCoinciding) (hI : 3 ≤ I)
    (hsig : Y.signature = Y'.signature) :
    ∃ (U : Euc n ≃ᵃⁱ[ℝ] Euc n) (σ : Fin I ≃ Fin I),
      LinearMap.det U.linear.toLinearMap = 1 ∧
      Y' = (Y.mapAffineIsometryEquiv U).permuteClasses σ :=
  exists_properRigid_permute_of_coinciding_signature_eq_of_finrank_imp_radius hY hY' hsig
    fun σ _ i ↦ by
      rw [hY.2.radius_eq_sqrt_two_div_two hI (σ i), hY'.2.radius_eq_sqrt_two_div_two hI i]

/-- Lemma 2.7.4(1)(ii) (non-coinciding centers with matching outer radius `r`): any two
non-coinciding maximal spacings in equilateral normal form sharing the same outer radius `r` and the
same signature are related by a proper rigid motion (`det U.linear = 1`) and a class permutation. -/
theorem exists_properRigid_permute_of_nonCoinciding_same_outerRadius_signature_eq {I n : ℕ}
    {Y Y' : EquidistantSpacing I n}
    (hY : Y.IsMaximalNonCoinciding) (hY' : Y'.IsMaximalNonCoinciding) {r : ℝ}
    (hrout : ∀ j : Fin I, Y.IsNonInnerClass j → 0 < Y.radius j → Y.radius j = r)
    (hrout' : ∀ j : Fin I, Y'.IsNonInnerClass j → 0 < Y'.radius j → Y'.radius j = r)
    (hsig : Y.signature = Y'.signature) :
    ∃ (U : Euc n ≃ᵃⁱ[ℝ] Euc n) (σ : Fin I ≃ Fin I),
      LinearMap.det U.linear.toLinearMap = 1 ∧
      Y' = (Y.mapAffineIsometryEquiv U).permuteClasses σ := by
  classical
  obtain ⟨i_in, hi_in, hi_uniq⟩ := hY.existsUnique_isInnerClass
  obtain ⟨i_in', hi_in', hi_uniq'⟩ := hY'.existsUnique_isInnerClass
  have hdim_in_pos : 0 < Module.finrank ℝ (Y.classDirection i_in) :=
    (Y.radius_pos_iff_finrank_classDirection_pos i_in).mp
      (lt_trans (by positivity) (hY.sqrt_two_div_two_lt_radius_of_isInnerClass hi_in))
  have hdim_in'_pos : 0 < Module.finrank ℝ (Y'.classDirection i_in') :=
    (Y'.radius_pos_iff_finrank_classDirection_pos i_in').mp
      (lt_trans (by positivity) (hY'.sqrt_two_div_two_lt_radius_of_isInnerClass hi_in'))
  have hpd := congrArg SpacingSignature.posDims hsig
  rw [hY.signature_posDims_of_isInnerClass hi_in,
    hY'.signature_posDims_of_isInnerClass hi_in'] at hpd
  have hfr_in : Module.finrank ℝ (Y.classDirection i_in) =
      Module.finrank ℝ (Y'.classDirection i_in') := (List.cons.inj hpd).1
  let tailMs : EquidistantSpacing I n → Fin I → Multiset ℕ := fun Z i₀ ↦
    ((Finset.univ.filter fun j : Fin I ↦
        j ≠ i₀ ∧ 0 < Module.finrank ℝ (Z.classDirection j)).val).map
      fun j ↦ Module.finrank ℝ (Z.classDirection j)
  have htail_eq : tailMs Y i_in = tailMs Y' i_in' := by
    have hs := (List.cons.inj hpd).2
    have h1 := Multiset.sort_eq (tailMs Y i_in) (· ≥ ·)
    have h2 := Multiset.sort_eq (tailMs Y' i_in') (· ≥ ·)
    change ((tailMs Y i_in).sort (· ≥ ·)) = ((tailMs Y' i_in').sort (· ≥ ·)) at hs
    rw [hs] at h1; exact h1.symm.trans h2
  have hz_eq : Y.zeroDimCount = Y'.zeroDimCount := by
    have hz := congrArg SpacingSignature.zeroCount hsig
    rwa [Y.signature_zeroCount, Y'.signature_zeroCount] at hz
  let tag : EquidistantSpacing I n → Fin I → Fin I → Option ℕ := fun Z i₀ i ↦
    if i = i₀ then none else some (Module.finrank ℝ (Z.classDirection i))
  have htag_card : ∀ (Z : EquidistantSpacing I n) (i₀ : Fin I),
      0 < Module.finrank ℝ (Z.classDirection i₀) → ∀ o : Option ℕ,
      Fintype.card {i : Fin I // tag Z i₀ i = o} = match o with
        | none => 1
        | some 0 => Z.zeroDimCount
        | some (d + 1) => (tailMs Z i₀).count (d + 1) := by
    intro Z i₀ hpos₀ o
    rw [Fintype.card_subtype]
    rcases o with _ | (_ | d)
    · have hfilt : (Finset.univ.filter fun i : Fin I ↦ tag Z i₀ i = none) = {i₀} := by
        ext i; simp only [tag, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        split_ifs with hi <;> simp [hi]
      rw [hfilt, Finset.card_singleton]
    · rw [Z.zeroDimCount_def]
      congr 1; ext i; simp only [tag, Finset.mem_filter, Finset.mem_univ, true_and]
      split_ifs with hi
      · exact ⟨by rintro ⟨⟩, fun h ↦ by rw [hi] at h; omega⟩
      · exact ⟨fun h ↦ Option.some.inj h, fun h ↦ congrArg some h⟩
    · dsimp only [tailMs]
      rw [Multiset.count_map, ← Finset.filter_val, ← Finset.card_def]
      congr 1; ext i; simp only [tag, Finset.mem_filter, Finset.mem_univ, true_and]
      split_ifs with hi
      · simp [hi]
      · exact ⟨fun h ↦ let hd := Option.some.inj h; ⟨⟨hi, by omega⟩, hd.symm⟩,
          fun ⟨_, hd⟩ ↦ congrArg some hd.symm⟩
  have hfib : ∀ o : Option ℕ,
      Fintype.card {i : Fin I // tag Y' i_in' i = o} =
        Fintype.card {i : Fin I // tag Y i_in i = o} := fun o ↦ by
    rw [htag_card Y' i_in' hdim_in'_pos o, htag_card Y i_in hdim_in_pos o]
    rcases o with _ | (_ | d)
    · rfl
    · exact hz_eq.symm
    · rw [htail_eq]
  let eFib : ∀ o : Option ℕ,
      {i : Fin I // tag Y' i_in' i = o} ≃ {i : Fin I // tag Y i_in i = o} :=
    fun o ↦ Fintype.equivOfCardEq (hfib o)
  let σ : Fin I ≃ Fin I :=
    (Equiv.sigmaFiberEquiv (tag Y' i_in')).symm.trans
      ((Equiv.sigmaCongrRight eFib).trans (Equiv.sigmaFiberEquiv (tag Y i_in)))
  have htag_eq : ∀ i : Fin I, tag Y i_in (σ i) = tag Y' i_in' i :=
    fun i ↦ (eFib (tag Y' i_in' i) ⟨i, rfl⟩).2
  have hσ_in : σ i_in' = i_in := by
    by_contra hne
    have ht := htag_eq i_in'
    simp [tag, hne] at ht
  have hfr_eq : ∀ i : Fin I,
      Module.finrank ℝ (Y.classDirection (σ i)) = Module.finrank ℝ (Y'.classDirection i) := by
    intro i
    by_cases hi : i = i_in'
    · subst hi; rw [hσ_in]; exact hfr_in
    · have hσi : σ i ≠ i_in := fun h ↦ hi (σ.injective (h.trans hσ_in.symm))
      have ht := htag_eq i
      dsimp only [tag] at ht
      rw [ite_eq_right hσi, ite_eq_right hi] at ht
      exact Option.some.inj ht
  have hrad_outer : ∀ i : Fin I, i ≠ i_in' → Y.radius (σ i) = Y'.radius i := fun i hi ↦ by
    have hσi : σ i ≠ i_in := fun h ↦ hi (σ.injective (h.trans hσ_in.symm))
    have hpos_iff : 0 < Y.radius (σ i) ↔ 0 < Y'.radius i := by
      rw [Y.radius_pos_iff_finrank_classDirection_pos (σ i),
        Y'.radius_pos_iff_finrank_classDirection_pos i, hfr_eq i]
    by_cases hpos' : 0 < Y'.radius i
    · have hpos := hpos_iff.mpr hpos'
      have hnon : Y.IsNonInnerClass (σ i) :=
        fun h ↦ hσi ((hi_uniq _ h).trans (hi_uniq i_in hi_in).symm)
      have hnon' : Y'.IsNonInnerClass i :=
        fun h ↦ hi ((hi_uniq' _ h).trans (hi_uniq' i_in' hi_in').symm)
      exact (hrout (σ i) hnon hpos).trans (hrout' i hnon' hpos').symm
    · have h0 : Y.radius (σ i) = 0 :=
        le_antisymm (not_lt.mp (mt hpos_iff.mp hpos')) (Y.radius_nonneg _)
      have h0' : Y'.radius i = 0 := le_antisymm (not_lt.mp hpos') (Y'.radius_nonneg _)
      exact h0.trans h0'.symm
  have hsum1 : (∑ i : Fin I, (1 / 2 - Y.radius (σ i) ^ 2)⁻¹) = 0 := by
    rw [σ.sum_comp (fun j ↦ (1 / 2 - Y.radius j ^ 2)⁻¹)]
    exact hY.sum_inv_half_sub_radius_sq_eq_zero
  have hsum2 : (∑ i : Fin I, (1 / 2 - Y'.radius i ^ 2)⁻¹) = 0 :=
    hY'.sum_inv_half_sub_radius_sq_eq_zero
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i_in')] at hsum1 hsum2
  have herase : (∑ i ∈ Finset.univ.erase i_in', (1 / 2 - Y.radius (σ i) ^ 2)⁻¹) =
      ∑ i ∈ Finset.univ.erase i_in', (1 / 2 - Y'.radius i ^ 2)⁻¹ :=
    Finset.sum_congr rfl fun i hi ↦ by rw [hrad_outer i (Finset.ne_of_mem_erase hi)]
  have hinv_in : (1 / 2 - Y.radius (σ i_in') ^ 2)⁻¹ = (1 / 2 - Y'.radius i_in' ^ 2)⁻¹ := by
    linarith
  have hsq_in : Y.radius (σ i_in') ^ 2 = Y'.radius i_in' ^ 2 := by
    have h1 := inv_inj.mp hinv_in; linarith
  have hrad_all : ∀ i : Fin I, Y.radius (σ i) = Y'.radius i := fun i ↦
    if hi : i = i_in' then hi ▸ (sq_eq_sq₀ (Y.radius_nonneg _) (Y'.radius_nonneg _)).mp hsq_in
    else hrad_outer i hi
  have hdist_eq : ∀ i j : Fin I,
      ‖Y.center (σ i) - Y.center (σ j)‖ = ‖Y'.center i - Y'.center j‖ := fun i j ↦ by
    by_cases hij : i = j
    · subst hij; simp
    · apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      rw [Y.norm_center_sub_center_sq (σ.injective.ne hij), Y'.norm_center_sub_center_sq hij,
        hrad_all i, hrad_all j]
  have hrange_σ : Set.range (fun a ↦ Y.center (σ a)) = Set.range Y.center :=
    σ.surjective.range_comp Y.center
  obtain ⟨U, hdet, hUc, hUV⟩ := exists_affineIsometryEquiv_det_one_subspaces_and_centers Y.one_le
    hdist_eq (fun _ _ hij ↦ Y.classDirection_ortho (σ.injective.ne hij))
    (fun _ _ hij ↦ Y'.classDirection_ortho hij)
    (fun i ↦ by rw [hrange_σ, ← Y.centersDirection_eq_vectorSpan]
                exact Y.classDirection_ortho_centersDirection (σ i))
    (fun i ↦ by rw [← Y'.centersDirection_eq_vectorSpan]
                exact Y'.classDirection_ortho_centersDirection i)
    hfr_eq
    (by rw [hrange_σ, ← Y.centersDirection_eq_vectorSpan]
        exact hY.finrank_centersDirection_lt)
  exact ⟨U, σ, hdet, eq_permuteClasses_mapAffineIsometryEquiv_of_centers_radii_directions
    hY.1 hY'.1 σ U hUc hrad_all hUV⟩

/-- Lemma 2.7.4(1)(ii) (`posCount = 1`): when a non-coinciding maximal spacing has only one
positive-radius class, equal signatures unconditionally yield a proper rigid motion and class
permutation. -/
theorem exists_properRigid_permute_of_nonCoinciding_signature_eq_of_posCount_eq_one {I n : ℕ}
    {Y Y' : EquidistantSpacing I n}
    (hY : Y.IsMaximalNonCoinciding) (hY' : Y'.IsMaximalNonCoinciding)
    (hsig : Y.signature = Y'.signature) (hp1 : Y.signature.posCount = 1) :
    ∃ (U : Euc n ≃ᵃⁱ[ℝ] Euc n) (σ : Fin I ≃ Fin I),
      LinearMap.det U.linear.toLinearMap = 1 ∧
      Y' = (Y.mapAffineIsometryEquiv U).permuteClasses σ := by
  classical
  have hp1' : Y'.signature.posCount = 1 := hsig ▸ hp1
  rw [Y.signature_posCount] at hp1
  rw [Y'.signature_posCount] at hp1'
  have hv1 : ∀ (Z : EquidistantSpacing I n), Z.IsMaximalNonCoinciding →
      #{i : Fin I | 0 < Z.radius i} = 1 →
      ∀ j : Fin I, Z.IsNonInnerClass j → 0 < Z.radius j → Z.radius j = (1 / 2 : ℝ) := by
    intro Z hZ hcard j hj_non hj_pos
    obtain ⟨i₀, hi₀, _⟩ := hZ.existsUnique_isInnerClass
    have hi₀_pos : 0 < Z.radius i₀ :=
      lt_trans (by positivity) (hZ.sqrt_two_div_two_lt_radius_of_isInnerClass hi₀)
    have hji₀ : j ≠ i₀ := fun h ↦ hj_non (h ▸ hi₀)
    have hsub : ({j, i₀} : Finset (Fin I)) ⊆
        Finset.univ.filter (fun i : Fin I ↦ 0 < Z.radius i) := fun x hx ↦ by
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj_pos⟩
      · rw [Finset.mem_singleton.mp hx']; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀_pos⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_pair hji₀, hcard] at hle; omega
  exact exists_properRigid_permute_of_nonCoinciding_same_outerRadius_signature_eq hY hY'
    (hv1 Y hY hp1) (hv1 Y' hY' hp1') hsig

/-- Lemma 2.7.4(1)(ii) (general non-coinciding case): any two non-coinciding maximal spacings with
equal signatures are inner-preserving spacing-isometric (`AreInnerSpacingIsometric`), using at most
inner-preserving squash-and-stretch reduction to a common outer radius followed by a proper rigid
motion and class permutation. -/
theorem areInnerSpacingIsometric_of_nonCoinciding_signature_eq {I n : ℕ}
    {Y Y' : EquidistantSpacing I n}
    (hY : Y.IsMaximalNonCoinciding) (hY' : Y'.IsMaximalNonCoinciding)
    (hsig : Y.signature = Y'.signature) : AreInnerSpacingIsometric Y Y' := by
  have hhalf : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) (Real.sqrt 2 / 2) := by
    refine ⟨by norm_num, ?_⟩
    rw [← sq_lt_sq₀ (by norm_num) (by positivity), div_pow, div_pow, Real.sq_sqrt zero_le_two]
    norm_num
  obtain ⟨Z, ⟨f, hf, hfin⟩, hZnc, hZout, _, _⟩ :=
    hY.exists_innerSquashStretchIso_outer_radii_eq hhalf
  obtain ⟨Z', ⟨f', hf', hfin'⟩, hZ'nc, hZ'out, _, _⟩ :=
    hY'.exists_innerSquashStretchIso_outer_radii_eq hhalf
  have hsigZ : Z.signature = Z'.signature := by
    rw [← IsInnerSquashStretchIsoBy.signature_eq_of_isMaximal hY.1 ⟨hf, hfin⟩,
      ← IsInnerSquashStretchIsoBy.signature_eq_of_isMaximal hY'.1 ⟨hf', hfin'⟩, hsig]
  obtain ⟨U, σ, _, hZ'eq⟩ :=
    exists_properRigid_permute_of_nonCoinciding_same_outerRadius_signature_eq
      hZnc hZ'nc hZout hZ'out hsigZ
  have h1 : AreInnerSpacingIsometric Y Z :=
    AreInnerSpacingIsometric.of_innerSquashStretchIsomorphic ⟨f, hf, hfin⟩
  have h2 : AreInnerSpacingIsometric Z ((Z.mapAffineIsometryEquiv U).permuteClasses σ) :=
    (AreInnerSpacingIsometric.of_mapAffineIsometryEquiv Z U).trans
      (AreInnerSpacingIsometric.of_permuteClasses _ σ)
  have h3 : AreInnerSpacingIsometric Y' Z' :=
    AreInnerSpacingIsometric.of_innerSquashStretchIsomorphic ⟨f', hf', hfin'⟩
  exact h1.trans (h2.trans (hZ'eq ▸ h3.symm))

private lemma areInnerSpacingIsometric_of_coinciding_all_radii_eq {I n : ℕ}
    {Y Y' : EquidistantSpacing I n}
    (hY : Y.IsMaximalCoinciding) (hY' : Y'.IsMaximalCoinciding)
    {r : ℝ} (hr : ∀ i : Fin I, Y.radius i = r) (hr' : ∀ i : Fin I, Y'.radius i = r)
    (hsig : Y.signature = Y'.signature) : AreInnerSpacingIsometric Y Y' := by
  obtain ⟨U, σ, _, hY'eq⟩ :=
    exists_properRigid_permute_of_coinciding_signature_eq_of_finrank_imp_radius hY hY' hsig
      fun σ _ i ↦ (hr (σ i)).trans (hr' i).symm
  rw [hY'eq]
  exact (AreInnerSpacingIsometric.of_mapAffineIsometryEquiv Y U).trans
    (AreInnerSpacingIsometric.of_permuteClasses _ σ)

/-- Lemma 2.7.4(2) (coinciding centers, `I ≤ 2`): any two coinciding-center maximal spacings with
`I ≤ 2` and equal signatures are inner-preserving spacing-isometric. -/
theorem areInnerSpacingIsometric_of_coinciding_le_two_signature_eq {I n : ℕ}
    {Y Y' : EquidistantSpacing I n}
    (hY : Y.IsMaximalCoinciding) (hY' : Y'.IsMaximalCoinciding) (hI : I ≤ 2)
    (hsig : Y.signature = Y'.signature) : AreInnerSpacingIsometric Y Y' := by
  have hI1 : 1 ≤ I := Y.one_le
  rcases eq_or_lt_of_le hI1 with rfl | hI2
  · rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · have heq : Y = Y' := by
        ext i x
        have heq_i : i = 0 := Subsingleton.elim i 0; subst heq_i
        obtain ⟨y₀, hy₀⟩ := Y.nonempty_classes 0
        obtain ⟨y₀', hy₀'⟩ := Y'.nonempty_classes 0
        have h0 : x = (0 : Euc 0) := Subsingleton.elim x 0
        have hy : y₀ = (0 : Euc 0) := Subsingleton.elim y₀ 0
        have hy' : y₀' = (0 : Euc 0) := Subsingleton.elim y₀' 0
        subst h0; subst hy; subst hy'
        exact ⟨fun _ ↦ hy₀', fun _ ↦ hy₀⟩
      rw [heq]; exact AreInnerSpacingIsometric.refl Y'
    · obtain ⟨Z, ⟨f, hf, hfin⟩, hZc, hZr⟩ := hY.exists_innerSquashStretchIso_radius_eq_of_one
        hn_pos (r := 1 / 2) ⟨by norm_num, by norm_num⟩
      obtain ⟨Z', ⟨f', hf', hfin'⟩, hZ'c, hZ'r⟩ := hY'.exists_innerSquashStretchIso_radius_eq_of_one
        hn_pos (r := 1 / 2) ⟨by norm_num, by norm_num⟩
      have hsigZ : Z.signature = Z'.signature := by
        rw [← IsInnerSquashStretchIsoBy.signature_eq_of_isMaximal hY.1 ⟨hf, hfin⟩,
          ← IsInnerSquashStretchIsoBy.signature_eq_of_isMaximal hY'.1 ⟨hf', hfin'⟩, hsig]
      exact (AreInnerSpacingIsometric.of_innerSquashStretchIsomorphic ⟨f, hf, hfin⟩).trans
        ((areInnerSpacingIsometric_of_coinciding_all_radii_eq hZc hZ'c
          (fun i ↦ by rw [Subsingleton.elim i 0, hZr])
          (fun i ↦ by rw [Subsingleton.elim i 0, hZ'r]) hsigZ).trans
          (AreInnerSpacingIsometric.of_innerSquashStretchIsomorphic ⟨f', hf', hfin'⟩).symm)
  · have hIeq : I = 2 := by omega
    subst hIeq
    have hz_eq : Y.zeroDimCount = Y'.zeroDimCount := by
      have hz := congrArg SpacingSignature.zeroCount hsig
      rwa [Y.signature_zeroCount, Y'.signature_zeroCount] at hz
    have hsum_sq : ∀ Z : EquidistantSpacing 2 n, Z.CentersCoincide →
        Z.radius 0 ^ 2 + Z.radius 1 ^ 2 = 1 := fun Z hZc ↦ by
      have h := Z.norm_center_sub_center_sq (by decide : (0 : Fin 2) ≠ 1)
      rw [hZc 0 1, sub_self, norm_zero] at h; linarith
    have hz_le1 : Y.zeroDimCount ≤ 1 := by
      by_contra hgt
      have hle2 : Y.zeroDimCount ≤ 2 := by
        rw [Y.zeroDimCount_def]; exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin 2)
      have hz2 : #{i : Fin 2 | Y.radius i = 0} = Fintype.card (Fin 2) := by
        rw [← Y.zeroDimCount_eq_card_radius_eq_zero, Fintype.card_fin]; omega
      have hcard_all := Finset.eq_univ_of_card _ hz2
      have hmem0 : (0 : Fin 2) ∈ Finset.univ.filter (fun i : Fin 2 ↦ Y.radius i = 0) :=
        hcard_all.symm ▸ Finset.mem_univ (0 : Fin 2)
      have hmem1 : (1 : Fin 2) ∈ Finset.univ.filter (fun i : Fin 2 ↦ Y.radius i = 0) :=
        hcard_all.symm ▸ Finset.mem_univ (1 : Fin 2)
      have hr0 : Y.radius 0 = 0 := (Finset.mem_filter.mp hmem0).2
      have hr1 : Y.radius 1 = 0 := (Finset.mem_filter.mp hmem1).2
      have hsq := hsum_sq Y hY.2; rw [hr0, hr1] at hsq; norm_num at hsq
    rcases Nat.eq_zero_or_pos Y.zeroDimCount with hz0 | hz1
    · have hpos_of_z0 : ∀ Z : EquidistantSpacing 2 n, Z.zeroDimCount = 0 →
          ∀ i : Fin 2, 0 < Z.radius i := fun Z hZ0 i ↦ by
        by_contra! hle
        have hmem : i ∈ Finset.univ.filter (fun j : Fin 2 ↦ Z.radius j = 0) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_antisymm hle (Z.radius_nonneg i)⟩
        have hpos_card : 0 < Z.zeroDimCount := by
          rw [Z.zeroDimCount_eq_card_radius_eq_zero]; exact Finset.card_pos.mpr ⟨i, hmem⟩
        omega
      obtain ⟨Z, ⟨f, hf, hfin⟩, hZc, hZr⟩ :=
        hY.exists_innerSquashStretchIso_radii_eq_of_two (hpos_of_z0 Y hz0)
      obtain ⟨Z', ⟨f', hf', hfin'⟩, hZ'c, hZ'r⟩ :=
        hY'.exists_innerSquashStretchIso_radii_eq_of_two (hpos_of_z0 Y' (hz_eq.symm.trans hz0))
      have hsigZ : Z.signature = Z'.signature := by
        rw [← IsInnerSquashStretchIsoBy.signature_eq_of_isMaximal hY.1 ⟨hf, hfin⟩,
          ← IsInnerSquashStretchIsoBy.signature_eq_of_isMaximal hY'.1 ⟨hf', hfin'⟩, hsig]
      exact (AreInnerSpacingIsometric.of_innerSquashStretchIsomorphic ⟨f, hf, hfin⟩).trans
        ((areInnerSpacingIsometric_of_coinciding_all_radii_eq hZc hZ'c hZr hZ'r hsigZ).trans
          (AreInnerSpacingIsometric.of_innerSquashStretchIsomorphic ⟨f', hf', hfin'⟩).symm)
    · have h01 : ∀ Z : EquidistantSpacing 2 n,
          ∀ j : Fin 2, Module.finrank ℝ (Z.classDirection j) = 0 → Z.radius j = 0 :=
        fun Z j hj ↦ (Z.radius_eq_zero_iff_finrank_classDirection_eq_zero j).mpr hj
      have h1_pos : ∀ Z : EquidistantSpacing 2 n, Z.CentersCoincide → Z.zeroDimCount = 1 →
          ∀ j : Fin 2, 0 < Module.finrank ℝ (Z.classDirection j) → Z.radius j = 1 := by
        intro Z hZc hZc1 j hj_pos
        rw [Z.zeroDimCount_eq_card_radius_eq_zero] at hZc1
        obtain ⟨k, hk⟩ := Finset.card_pos.mp
          (by omega : 0 < #(Finset.univ.filter fun m ↦ Z.radius m = 0))
        have hk0 : Z.radius k = 0 := (Finset.mem_filter.mp hk).2
        have hjk : j ≠ k := fun h ↦ by
          subst h; have h0 := (Z.radius_eq_zero_iff_finrank_classDirection_eq_zero j).mp hk0; omega
        have hsq := hsum_sq Z hZc
        have hrj_sq : Z.radius j ^ 2 = 1 ^ 2 := by
          fin_cases j <;> fin_cases k
          · exact absurd rfl hjk
          · change Z.radius 1 = 0 at hk0; rw [hk0] at hsq
            change Z.radius 0 ^ 2 = 1 ^ 2; linarith
          · change Z.radius 0 = 0 at hk0; rw [hk0] at hsq
            change Z.radius 1 ^ 2 = 1 ^ 2; linarith
          · exact absurd rfl hjk
        exact (sq_eq_sq₀ (Z.radius_nonneg j) zero_le_one).mp hrj_sq
      obtain ⟨U, σ, _, hY'eq⟩ :=
        exists_properRigid_permute_of_coinciding_signature_eq_of_finrank_imp_radius hY hY' hsig
          fun σ hfr i ↦ by
            by_cases h0 : Module.finrank ℝ (Y'.classDirection i) = 0
            · rw [h01 Y (σ i) (hfr i ▸ h0), h01 Y' i h0]
            · have hpos' : 0 < Module.finrank ℝ (Y'.classDirection i) := Nat.pos_of_ne_zero h0
              rw [h1_pos Y hY.2 (by omega) (σ i) (hfr i ▸ hpos'),
                h1_pos Y' hY'.2 (by omega) i hpos']
      rw [hY'eq]
      exact (AreInnerSpacingIsometric.of_mapAffineIsometryEquiv Y U).trans
        (AreInnerSpacingIsometric.of_permuteClasses _ σ)

private lemma exists_equilateralNormalForm_same_signature_not_rigid_permute_aux {I n : ℕ}
    (s : SpacingSignature) (hs_pos : 1 ≤ s.posCount) (hs_cls : 3 ≤ s.classCount)
    (hI : I = s.classCount) (hn : n = s.classCount - 2 + s.dimSum)
    (hcls3 : s.classCount = 3) (hpos2 : s.posCount = 2) :
    ∃ Y₁ Y₂ : EquidistantSpacing I n,
      Y₁.IsMaximalNonCoinciding ∧ Y₂.IsMaximalNonCoinciding ∧
      Y₁.IsEquilateralNormalForm ∧ Y₂.IsEquilateralNormalForm ∧
      Y₁.signature = Y₂.signature ∧ AreInnerSpacingIsometric Y₁ Y₂ ∧
      ¬ ∃ (U : Euc n ≃ᵃⁱ[ℝ] Euc n) (σ : Fin I ≃ Fin I),
        Y₂ = (Y₁.mapAffineIsometryEquiv U).permuteClasses σ := by
  subst hI; subst hn
  have hr1 : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) (Real.sqrt 2 / 2) :=
    ⟨by norm_num, by rw [← sq_lt_sq₀ (by norm_num) (by positivity), div_pow, div_pow,
      Real.sq_sqrt zero_le_two]; norm_num⟩
  have hr2 : (1 / 3 : ℝ) ∈ Set.Ioo (0 : ℝ) (Real.sqrt 2 / 2) :=
    ⟨by norm_num, by rw [← sq_lt_sq₀ (by norm_num) (by positivity), div_pow, div_pow,
      Real.sq_sqrt zero_le_two]; norm_num⟩
  let Y₁₀ := realizeSignatureNeq s hs_pos hs_cls (1 / 2) hr1
  let Y₂₀ := realizeSignatureNeq s hs_pos hs_cls (1 / 3) hr2
  have hY₁₀_max := realizeSignatureNeq_isMaximalNonCoinciding s hs_pos hs_cls (1 / 2) hr1
  have hY₂₀_max := realizeSignatureNeq_isMaximalNonCoinciding s hs_pos hs_cls (1 / 3) hr2
  have hsig_eq : Y₁₀.signature = Y₂₀.signature :=
    (realizeSignatureNeq_signature s hs_pos hs_cls (1 / 2) hr1).trans
      (realizeSignatureNeq_signature s hs_pos hs_cls (1 / 3) hr2).symm
  refine ⟨Y₁₀, Y₂₀, hY₁₀_max, hY₂₀_max,
    realizeSignatureNeq_isEquilateralNormalForm s hs_pos hs_cls (1 / 2) hr1,
    realizeSignatureNeq_isEquilateralNormalForm s hs_pos hs_cls (1 / 3) hr2,
    hsig_eq, areInnerSpacingIsometric_of_nonCoinciding_signature_eq hY₁₀_max hY₂₀_max hsig_eq, ?_⟩
  rintro ⟨U, σ, heq⟩
  let i₁ : Fin s.classCount := ⟨1, by omega⟩
  have hrad := congrArg (fun Y : EquidistantSpacing s.classCount _ ↦ Y.radius i₁) heq
  rw [EquidistantSpacing.permuteClasses_radius,
    EquidistantSpacing.mapAffineIsometryEquiv_radius] at hrad
  have hY₂_rad1 : Y₂₀.radius i₁ = 1 / 3 := by
    dsimp only [Y₂₀]; rw [realizeSignatureNeq_radius, canonicalNonCoincidingRadii_def]
    have hv : (finCongr s.classCount_eq_zeroCount_add_posCount i₁).1 = 1 := rfl
    rw [ite_eq_right (by rw [hv]; decide), ite_eq_left (by rw [hv]; omega)]
  rw [hY₂_rad1] at hrad
  have h1_val : Y₁₀.radius ⟨1, by omega⟩ = 1 / 2 := by
    dsimp only [Y₁₀]; rw [realizeSignatureNeq_radius, canonicalNonCoincidingRadii_def]
    have hv : (finCongr s.classCount_eq_zeroCount_add_posCount ⟨1, by omega⟩).1 = 1 := rfl
    rw [ite_eq_right (by rw [hv]; decide), ite_eq_left (by rw [hv]; omega)]
  have h2_val : Y₁₀.radius ⟨2, by omega⟩ = 0 := by
    dsimp only [Y₁₀]; rw [realizeSignatureNeq_radius, canonicalNonCoincidingRadii_def]
    have hv : (finCongr s.classCount_eq_zeroCount_add_posCount ⟨2, by omega⟩).1 = 2 := rfl
    rw [ite_eq_right (by rw [hv]; decide), ite_eq_right (by rw [hv, hpos2]; decide)]
  have h0_gt : Real.sqrt 2 / 2 < Y₁₀.radius ⟨0, by omega⟩ := by
    dsimp only [Y₁₀]; rw [realizeSignatureNeq_radius, canonicalNonCoincidingRadii_def]
    have hv : (finCongr s.classCount_eq_zeroCount_add_posCount ⟨0, by omega⟩).1 = 0 := rfl
    rw [ite_eq_left hv]
    exact sqrt_two_div_two_lt_normalFormInnerRadius hs_pos
      (by rw [← s.classCount_eq_zeroCount_add_posCount]; exact hs_cls) hr1
  have hk_bound : (σ i₁).1 = 0 ∨ (σ i₁).1 = 1 ∨ (σ i₁).1 = 2 := by have := (σ i₁).2; omega
  rcases hk_bound with h0 | h1 | h2
  · have hσ0 : σ i₁ = ⟨0, by omega⟩ := Fin.ext h0
    rw [hσ0] at hrad; have hlt : (1 / 3 : ℝ) < Real.sqrt 2 / 2 := hr2.2; linarith
  · have hσ1 : σ i₁ = ⟨1, by omega⟩ := Fin.ext h1; rw [hσ1, h1_val] at hrad; norm_num at hrad
  · have hσ2 : σ i₁ = ⟨2, by omega⟩ := Fin.ext h2; rw [hσ2, h2_val] at hrad; norm_num at hrad

/-- Erratum witness for Lemma 2.7.4(1) (`arXiv:2602.18440v1`): two non-coinciding maximal spacings
in equilateral normal form in `ℝ^3` with signature `(1, [1, 1])` and distinct outer radii
`r = 1/2 ≠ 1/3 = r'` are inner-preserving spacing-isometric yet not related by any rigid motion and
class permutation alone. -/
theorem exists_equilateralNormalForm_same_signature_not_rigid_permute :
    ∃ Y₁ Y₂ : EquidistantSpacing 3 3,
      Y₁.IsMaximalNonCoinciding ∧
      Y₂.IsMaximalNonCoinciding ∧
      Y₁.IsEquilateralNormalForm ∧
      Y₂.IsEquilateralNormalForm ∧
      Y₁.signature = Y₂.signature ∧
      AreInnerSpacingIsometric Y₁ Y₂ ∧
      ¬ ∃ (U : Euc 3 ≃ᵃⁱ[ℝ] Euc 3) (σ : Fin 3 ≃ Fin 3),
        Y₂ = (Y₁.mapAffineIsometryEquiv U).permuteClasses σ := by
  let s : SpacingSignature :=
    { zeroCount := 1, posDims := [1, 1], pos_of_mem := by decide, tail_sorted := by decide }
  exact exists_equilateralNormalForm_same_signature_not_rigid_permute_aux s
    (by rw [SpacingSignature.posCount_def]; decide)
    (by rw [SpacingSignature.classCount_def]; decide)
    (by rw [SpacingSignature.classCount_def]; rfl)
    (by rw [SpacingSignature.classCount_def, SpacingSignature.dimSum_def]; rfl)
    (by rw [SpacingSignature.classCount_def]; rfl)
    (by rw [SpacingSignature.posCount_def]; decide)

end Papers.arxiv_2602_18440

end
