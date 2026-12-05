module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leonardo Del Grande, Christoph Brune,
   Marcello Carioni, "A Dual Certificate Approach to Sparsity in Infinite-Width Shallow Neural
   Networks", arXiv:2603.17785, https://arxiv.org/abs/2603.17785. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.Calculus.FDeriv.WithLp
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Papers.arxiv_2603_17785.ReLUDualRegions

import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Riemannian Sphere Calculus, Jacobian Factorization, and Implicit Function Engine

Formalizes the differential-geometric setup and Implicit Function Theorem machinery of Section 4.1
of *A Dual Certificate Approach to Sparsity in Infinite-Width Shallow Neural Networks*
(`arXiv:2603.17785`): tangent spaces `T_w 𝕊^{d-1}`, the Riemannian gradient `K_*'`
(`eq:der_predual`, `K'*mat`), the stacked operator `[K(w₀); K'(w₀)]` and its full-rank equivalence
(`eq:fullrank`), smooth gnomonic charts on `𝕊^{d-1}`, the Jacobian factorization (`eq:Diff_F_0`,
`eq:DR`, `eq:jac_factor`), and local uniqueness and Lipschitz bounds (`eq:g_lip_sub`, `eq:g_lip`)
for Theorem `thm:int_rec`.
-/

public section
noncomputable section

open Filter MeasureTheory Set Topology
open scoped ContDiff RealInnerProductSpace

namespace Papers.arxiv_2603_17785

/-- Shorthand for the unit sphere `𝕊^{d-1} ⊂ ℝᵈ`. -/
abbrev UnitSphere (d : ℕ) := Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1

private lemma hasFDerivAt_congr_clm {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {L₁ L₂ : E →L[ℝ] F} {x : E}
    (h : HasFDerivAt f L₁ x) (hL : ∀ v, L₁ v = L₂ v) : HasFDerivAt f L₂ x :=
  (ContinuousLinearMap.ext hL) ▸ h

section TangentAndGradient
variable {d n N : ℕ}

/-- Tangent space `T_w 𝕊^{d-1} = (ℝ ∙ w)ᗮ` at `w ∈ ℝᵈ`. -/
def tangentSubspace (w : EuclideanSpace ℝ (Fin d)) : Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
  (Submodule.span ℝ {w})ᗮ
theorem tangentSubspace_def (w : EuclideanSpace ℝ (Fin d)) :
    tangentSubspace w = (Submodule.span ℝ {w})ᗮ := by rw [tangentSubspace]
@[simp] theorem mem_tangentSubspace_iff {w v : EuclideanSpace ℝ (Fin d)} :
    v ∈ tangentSubspace w ↔ ⟪v, w⟫ = 0 := by
  rw [tangentSubspace_def, Submodule.mem_orthogonal_singleton_iff_inner_left]

/-- For every `w ∈ 𝕊^{d-1}`, `dim (T_w 𝕊^{d-1}) = d - 1`. -/
theorem finrank_tangentSubspace (w : UnitSphere d) :
    Module.finrank ℝ (tangentSubspace w.1) = d - 1 := by
  have hw : w.1 ≠ 0 := fun h0 ↦ by have h := w.2; simp [h0] at h
  have hsum := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ {w.1})
  rw [finrank_span_singleton hw, finrank_euclideanSpace_fin] at hsum
  rw [tangentSubspace_def]; omega

/-- On `𝕊^{d-1}`, orthogonal projection onto `T_w 𝕊^{d-1}` is `v ↦ v - ⟨v, w⟩ w`. -/
theorem starProjection_tangentSubspace_apply (w : UnitSphere d) (v : EuclideanSpace ℝ (Fin d)) :
    (tangentSubspace w.1).starProjection v = v - ⟪v, w.1⟫ • w.1 := by
  have hw : ‖w.1‖ = 1 := by simp
  refine Submodule.eq_starProjection_of_mem_orthogonal'
    (v := v - ⟪v, w.1⟫ • w.1) (z := ⟪v, w.1⟫ • w.1)
    (by simp [mem_tangentSubspace_iff, inner_sub_left, inner_smul_left, hw]) ?_ (by abel)
  rw [tangentSubspace_def]
  exact Submodule.le_orthogonal_orthogonal _ (Submodule.smul_mem _ _ (Submodule.subset_span rfl))
theorem orthogonalProjectionOnto_tangentSubspace_coe (w : UnitSphere d)
    (v : EuclideanSpace ℝ (Fin d)) :
    ((tangentSubspace w.1).orthogonalProjectionOnto v : EuclideanSpace ℝ (Fin d)) =
      v - ⟪v, w.1⟫ • w.1 := by
  rw [Submodule.coe_orthogonalProjectionOnto_apply, starProjection_tangentSubspace_apply]

/-- Riemannian gradient `∇_{𝕊^{d-1}} ReLU(⟨w, x⟩)`, extended by `0` on `{w | ⟨w, x⟩ ≤ 0}`. -/
def reluFeatureGrad (x : EuclideanSpace ℝ (Fin d)) (w : UnitSphere d) : tangentSubspace w.1 :=
  (tangentSubspace w.1).orthogonalProjectionOnto (if 0 < ⟪w.1, x⟫ then x else 0)
theorem reluFeatureGrad_def (x : EuclideanSpace ℝ (Fin d)) (w : UnitSphere d) :
    reluFeatureGrad x w =
      (tangentSubspace w.1).orthogonalProjectionOnto (if 0 < ⟪w.1, x⟫ then x else 0) := by
  rw [reluFeatureGrad]

/-- Linear operator `K_*'(·)(w) : ℝⁿ → T_w 𝕊^{d-1}` (`eq:der_predual`, `K'*mat`). -/
def reluNetPreAdjointDeriv (x : Fin n → EuclideanSpace ℝ (Fin d)) (w : UnitSphere d) :
    EuclideanSpace ℝ (Fin n) →ₗ[ℝ] tangentSubspace w.1 where
  toFun p := ∑ j : Fin n, p.ofLp j • reluFeatureGrad (x j) w
  map_add' _ _ := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' _ _ := by simp [Finset.smul_sum, smul_smul]
@[simp] theorem reluNetPreAdjointDeriv_apply (x : Fin n → EuclideanSpace ℝ (Fin d))
    (w : UnitSphere d) (p : EuclideanSpace ℝ (Fin n)) :
    reluNetPreAdjointDeriv x w p = ∑ j : Fin n, p.ofLp j • reluFeatureGrad (x j) w := by
  rw [reluNetPreAdjointDeriv]; rfl

/-- On an open dual region `R_π`, `K_*' p(w)` is the projection of `z(p; I, π)` onto
`T_w 𝕊^{d-1}`. -/
theorem reluNetPreAdjointDeriv_eq_orthogonalProjectionOnto_gatedVector
    {x : Fin n → EuclideanSpace ℝ (Fin d)} {π : Fin n → Bool} {w : UnitSphere d}
    (hw : w.1 ∈ dualRegion x π) (p : EuclideanSpace ℝ (Fin n)) :
    reluNetPreAdjointDeriv x w p =
      (tangentSubspace w.1).orthogonalProjectionOnto (gatedVector x p Finset.univ π) := by
  rw [reluNetPreAdjointDeriv_apply, gatedVector_def, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hwj := Set.mem_iInter.mp (dualRegion_def x π ▸ hw) j; rw [openHalfSpace_def] at hwj
  cases hπ : π j
  · simp only [hπ, Bool.false_eq_true, ↓reduceIte, Set.mem_ofPred_eq] at hwj
    simp [reluFeatureGrad_def, not_lt.mpr hwj.le]
  · simp only [hπ, ↓reduceIte, Set.mem_ofPred_eq] at hwj; simp [reluFeatureGrad_def, hwj, map_smul]
theorem reluNetPreAdjointDeriv_coe_eq_starProjection_gatedVector
    {x : Fin n → EuclideanSpace ℝ (Fin d)} {π : Fin n → Bool} {w : UnitSphere d}
    (hw : w.1 ∈ dualRegion x π) (p : EuclideanSpace ℝ (Fin n)) :
    (reluNetPreAdjointDeriv x w p : EuclideanSpace ℝ (Fin d)) =
      (tangentSubspace w.1).starProjection (gatedVector x p Finset.univ π) := by
  rw [reluNetPreAdjointDeriv_eq_orthogonalProjectionOnto_gatedVector hw p,
    Submodule.coe_orthogonalProjectionOnto_apply]

/-- First-order Riemannian optimality on the sphere: at any extreme point `w ∈ R_π ∩ 𝕊^{d-1}` of a
dual-feasible certificate `η = K_* p`, the spherical gradient `K_*' p(w)` vanishes. -/
theorem reluNetPreAdjointDeriv_eq_zero_of_extreme {x : Fin n → EuclideanSpace ℝ (Fin d)}
    {p : EuclideanSpace ℝ (Fin n)} (hp : p ∈ dualFeasibleSet (reluNetPreAdjoint x))
    {π : Fin n → Bool} {w : UnitSphere d} (hw : w.1 ∈ dualRegion x π)
    (hext : |reluNetPreAdjoint x p w| = 1) : reluNetPreAdjointDeriv x w p = 0 := by
  have huniq := unique_extreme_in_dualStratum hp ((dualStratum_univ x π).symm ▸ hw) hext
  have hz_norm : ‖gatedVector x p Finset.univ π‖ = 1 := by
    simpa [projGatedVector_univ] using huniq.2.1
  have hw_eq : w.1 = reluNetPreAdjoint x p w • gatedVector x p Finset.univ π := by
    have h := huniq.2.2.1
    have hsign : Real.sign (reluNetPreAdjoint x p w) = reluNetPreAdjoint x p w := by
      rcases eq_or_eq_neg_of_abs_eq hext with h1 | h1 <;> simp [h1, Real.sign_one, Real.sign_neg]
    rwa [projGatedVector_univ, hz_norm, inv_one, one_smul, hsign] at h
  have hz_eq : gatedVector x p Finset.univ π = reluNetPreAdjoint x p w • w.1 := by
    rw [hw_eq, smul_smul, show reluNetPreAdjoint x p w * reluNetPreAdjoint x p w = 1 by
      nlinarith [sq_abs (reluNetPreAdjoint x p w)], one_smul]
  apply Subtype.ext; have hw_norm : ‖w.1‖ = 1 := by simp
  rw [reluNetPreAdjointDeriv_coe_eq_starProjection_gatedVector hw p, hz_eq,
    starProjection_tangentSubspace_apply, inner_smul_left, real_inner_self_eq_norm_sq, hw_norm]
  simp

/-- Codomain `ℝ^N × ∏_{i=1}^N T_{w₀^i} 𝕊^{d-1}` of the stacked operator `[K(w₀); K'(w₀)]`. -/
abbrev StackedTangent (w₀ : Fin N → UnitSphere d) :=
  EuclideanSpace ℝ (Fin N) × ((i : Fin N) → tangentSubspace (w₀ i).1)

/-- Stacked evaluation-and-derivative operator `[K(w₀); K'(w₀)]` (`eq:fullrank`). -/
def stackedEvalMap (x : Fin n → EuclideanSpace ℝ (Fin d)) (w₀ : Fin N → UnitSphere d) :
    EuclideanSpace ℝ (Fin n) →ₗ[ℝ] StackedTangent w₀ where
  toFun p :=
    (WithLp.toLp 2 fun i ↦ reluNetPreAdjoint x p (w₀ i), fun i ↦ reluNetPreAdjointDeriv x (w₀ i) p)
  map_add' p q := Prod.ext (by ext i; simp) (funext fun i ↦ map_add _ p q)
  map_smul' c p := Prod.ext (by ext i; simp) (funext fun i ↦ map_smul _ c p)
@[simp] theorem stackedEvalMap_apply (x : Fin n → EuclideanSpace ℝ (Fin d))
    (w₀ : Fin N → UnitSphere d) (p : EuclideanSpace ℝ (Fin n)) :
    stackedEvalMap x w₀ p =
      (WithLp.toLp 2 fun i ↦ reluNetPreAdjoint x p (w₀ i),
        fun i ↦ reluNetPreAdjointDeriv x (w₀ i) p) := by rw [stackedEvalMap]; rfl

/-- Dimension of the codomain `ℝ^N × ∏_{i=1}^N T_{w₀^i} 𝕊^{d-1}` equals `N * d`. -/
theorem finrank_stackedCodomain (w₀ : Fin N → UnitSphere d) :
    Module.finrank ℝ (StackedTangent w₀) = N * d := by
  rw [Module.finrank_prod, finrank_euclideanSpace_fin, Module.finrank_pi_fintype]
  simp only [finrank_tangentSubspace, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul]
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · have hd : 1 ≤ d := by
      by_contra hd0; obtain rfl : d = 0 := by omega
      have h0 : (w₀ ⟨0, hN⟩).1 = 0 := Subsingleton.elim _ _
      have h := (w₀ ⟨0, hN⟩).2; simp [h0] at h
    have hmul : N * (d - 1) + N = N * d := by rw [← mul_add_one, Nat.sub_add_cancel hd]
    omega

/-- Full-rank condition (`eq:fullrank`): `[K(w₀); K'(w₀)]` is surjective iff its range has
dimension `N * d`. -/
theorem surjective_stackedEvalMap_iff_finrank_range (x : Fin n → EuclideanSpace ℝ (Fin d))
    (w₀ : Fin N → UnitSphere d) :
    Function.Surjective (stackedEvalMap x w₀) ↔
      Module.finrank ℝ (LinearMap.range (stackedEvalMap x w₀)) = N * d := by
  rw [← LinearMap.range_eq_top, ← finrank_stackedCodomain w₀]
  exact ⟨fun h ↦ by rw [h, finrank_top], fun h ↦ Submodule.eq_top_of_finrank_eq h⟩

private def stackedInner (w₀ : Fin N → UnitSphere d) (u v : StackedTangent w₀) : ℝ :=
  ⟪u.1, v.1⟫ + ∑ i : Fin N, ⟪(u.2 i).1, (v.2 i).1⟫
private lemma stackedInner_self_eq_zero_iff {w₀ : Fin N → UnitSphere d} {u : StackedTangent w₀} :
    stackedInner w₀ u u = 0 ↔ u = 0 := by
  refine ⟨fun h ↦ ?_, by rintro rfl; simp [stackedInner]⟩
  have h1 : ⟪u.1, u.1⟫ = 0 := by
    have := Finset.sum_nonneg (s := Finset.univ) fun (i : Fin N) _ ↦
      real_inner_self_nonneg (x := (u.2 i).1)
    dsimp [stackedInner] at h; linarith [real_inner_self_nonneg (x := u.1)]
  have h2 : ∑ i : Fin N, ⟪(u.2 i).1, (u.2 i).1⟫ = 0 := by dsimp [stackedInner] at h; linarith
  exact Prod.ext (inner_self_eq_zero.mp h1) (funext fun i ↦ Subtype.ext <| inner_self_eq_zero.mp <|
    (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ real_inner_self_nonneg).mp h2 i (Finset.mem_univ i))

/-- Adjoint linear map `[K(w₀); K'(w₀)]ᵀ : ℝ^N × ∏_i T_{w₀^i} 𝕊^{d-1} → ℝⁿ`. -/
def stackedEvalAdjoint (x : Fin n → EuclideanSpace ℝ (Fin d)) (w₀ : Fin N → UnitSphere d) :
    StackedTangent w₀ →ₗ[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun u := WithLp.toLp 2 fun j ↦ ∑ i : Fin N, (u.1.ofLp i * Real.relu ⟪(w₀ i).1, x j⟫ +
    ⟪(u.2 i).1, if 0 < ⟪(w₀ i).1, x j⟫ then x j else 0⟫)
  map_add' _ _ := by
    ext j; simp only [WithLp.ofLp_add, Pi.add_apply, Prod.fst_add, Prod.snd_add, Submodule.coe_add,
      add_mul, inner_add_left, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  map_smul' _ _ := by
    ext j; simp only [WithLp.ofLp_smul, Pi.smul_apply, Prod.smul_fst, Prod.smul_snd,
      SetLike.val_smul, smul_eq_mul, RingHom.id_apply, inner_smul_left, RCLike.conj_to_real,
      Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
@[simp] theorem stackedEvalAdjoint_apply (x : Fin n → EuclideanSpace ℝ (Fin d))
    (w₀ : Fin N → UnitSphere d) (u : StackedTangent w₀) (j : Fin n) :
    (stackedEvalAdjoint x w₀ u).ofLp j = ∑ i : Fin N, (u.1.ofLp i * Real.relu ⟪(w₀ i).1, x j⟫ +
      ⟪(u.2 i).1, if 0 < ⟪(w₀ i).1, x j⟫ then x j else 0⟫) := by rw [stackedEvalAdjoint]; rfl

private lemma stackedInner_stackedEvalMap_eq (x : Fin n → EuclideanSpace ℝ (Fin d))
    (w₀ : Fin N → UnitSphere d) (p : EuclideanSpace ℝ (Fin n)) (u : StackedTangent w₀) :
    stackedInner w₀ (stackedEvalMap x w₀ p) u = ⟪p, stackedEvalAdjoint x w₀ u⟫ := by
  have ht (i : Fin N) : ⟪(reluNetPreAdjointDeriv x (w₀ i) p).1, (u.2 i).1⟫ =
      ∑ j : Fin n, p.ofLp j * ⟪(u.2 i).1, if 0 < ⟪(w₀ i).1, x j⟫ then x j else 0⟫ := by
    rw [reluNetPreAdjointDeriv_apply, Submodule.coe_sum, sum_inner]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [SetLike.val_smul, inner_smul_left, RCLike.conj_to_real, reluFeatureGrad_def,
      Submodule.coe_orthogonalProjectionOnto_apply, Submodule.inner_starProjection_left_eq_right,
      Submodule.starProjection_eq_self_iff.mpr (u.2 i).2, real_inner_comm]
  dsimp only [stackedInner]; rw [stackedEvalMap_apply, PiLp.inner_apply, PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial, reluNetPreAdjoint_apply, stackedEvalAdjoint_apply,
    Finset.mul_sum, Finset.sum_mul, ht]
  simp_rw [← Finset.sum_add_distrib]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

end TangentAndGradient

section GnomonicCharts
variable {d : ℕ}

/-- Smooth gnomonic chart `φ_{w₀} : T_{w₀} 𝕊^{d-1} → ℝᵈ`, `u ↦ (w₀ + u) / √(1 + ‖u‖²)`. -/
def gnomonicVec (w₀ : UnitSphere d) (u : tangentSubspace w₀.1) : EuclideanSpace ℝ (Fin d) :=
  (Real.sqrt (1 + ‖u.1‖ ^ 2))⁻¹ • (w₀.1 + u.1)
theorem gnomonicVec_def (w₀ : UnitSphere d) (u : tangentSubspace w₀.1) :
    gnomonicVec w₀ u = (Real.sqrt (1 + ‖u.1‖ ^ 2))⁻¹ • (w₀.1 + u.1) := by rw [gnomonicVec]
@[simp] theorem gnomonicVec_zero (w₀ : UnitSphere d) : gnomonicVec w₀ 0 = w₀.1 := by
  simp [gnomonicVec_def]
theorem norm_add_tangent_sq (w₀ : UnitSphere d) (u : tangentSubspace w₀.1) :
    ‖w₀.1 + u.1‖ ^ 2 = 1 + ‖u.1‖ ^ 2 := by
  have hw : ‖w₀.1‖ = 1 := by simp
  rw [norm_add_sq_real, hw, real_inner_comm, mem_tangentSubspace_iff.mp u.2]; ring
theorem norm_gnomonicVec (w₀ : UnitSphere d) (u : tangentSubspace w₀.1) :
    ‖gnomonicVec w₀ u‖ = 1 := by
  have hsum : ‖w₀.1 + u.1‖ = Real.sqrt (1 + ‖u.1‖ ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg _), norm_add_tangent_sq]
  rw [gnomonicVec_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
    hsum, inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr (by positivity))]
theorem gnomonicVec_mem_sphere (w₀ : UnitSphere d) (u : tangentSubspace w₀.1) :
    gnomonicVec w₀ u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := by
  rw [Metric.mem_sphere, dist_zero_right]; exact norm_gnomonicVec w₀ u

/-- Gnomonic chart `φ_{w₀} : T_{w₀} 𝕊^{d-1} → 𝕊^{d-1}` onto the open hemisphere around `w₀`. -/
def gnomonicChart (w₀ : UnitSphere d) (u : tangentSubspace w₀.1) : UnitSphere d :=
  ⟨gnomonicVec w₀ u, gnomonicVec_mem_sphere w₀ u⟩
@[simp] theorem gnomonicChart_coe (w₀ : UnitSphere d) (u : tangentSubspace w₀.1) :
    (gnomonicChart w₀ u).1 = gnomonicVec w₀ u := by rw [gnomonicChart]
@[simp] theorem gnomonicChart_zero (w₀ : UnitSphere d) : gnomonicChart w₀ 0 = w₀ :=
  Subtype.ext (gnomonicVec_zero w₀)

theorem inner_gnomonicVec_self (w₀ : UnitSphere d) (u : tangentSubspace w₀.1) :
    ⟪gnomonicVec w₀ u, w₀.1⟫ = (Real.sqrt (1 + ‖u.1‖ ^ 2))⁻¹ := by
  have hw : ‖w₀.1‖ = 1 := by simp
  rw [gnomonicVec_def, inner_smul_left, RCLike.conj_to_real, inner_add_left,
    real_inner_self_eq_norm_sq, hw, mem_tangentSubspace_iff.mp u.2]; ring

/-- Global 1-Lipschitz bound `‖φ_{w₀}(u) - w₀‖ ≤ ‖u‖`. -/
theorem norm_gnomonicVec_sub_le (w₀ : UnitSphere d) (u : tangentSubspace w₀.1) :
    ‖gnomonicVec w₀ u - w₀.1‖ ≤ ‖u‖ := by
  set r := Real.sqrt (1 + ‖u.1‖ ^ 2)
  have hr_ge : 1 ≤ r :=
    Real.sqrt_one.symm.le.trans (Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ‖u.1‖]))
  have hr_sq : r ^ 2 = 1 + ‖u.1‖ ^ 2 := Real.sq_sqrt (by positivity)
  have hdiff : ‖gnomonicVec w₀ u - w₀.1‖ ^ 2 = 2 - 2 * r⁻¹ := by
    have hw : ‖w₀.1‖ = 1 := by simp
    rw [norm_sub_sq_real, norm_gnomonicVec, hw, inner_gnomonicVec_self]; ring
  have hkey : (2 - 2 * r⁻¹) * (r * (r + 1)) = 2 * ‖u.1‖ ^ 2 := by
    have hr0 : r ≠ 0 := (zero_lt_one.trans_le hr_ge).ne'; field_simp [hr0]; nlinarith [hr_sq]
  have hnn : 0 ≤ 2 - 2 * r⁻¹ := by linarith [inv_le_one_of_one_le₀ hr_ge]
  have hsq : ‖gnomonicVec w₀ u - w₀.1‖ ^ 2 ≤ ‖u.1‖ ^ 2 := by nlinarith [sq_nonneg ‖u.1‖]
  simpa using (by nlinarith [norm_nonneg (gnomonicVec w₀ u - w₀.1), norm_nonneg u.1] :
    ‖gnomonicVec w₀ u - w₀.1‖ ≤ ‖u.1‖)

/-- Smoothness (`C^∞`) of the gnomonic chart `φ_{w₀}` on the entire tangent space. -/
theorem contDiff_gnomonicVec (w₀ : UnitSphere d) : ContDiff ℝ (∞ : ℕ∞ω) (gnomonicVec w₀) := by
  let ι := (tangentSubspace w₀.1).subtypeL
  rw [show gnomonicVec w₀ = fun u ↦ (Real.sqrt (1 + ‖ι u‖ ^ 2))⁻¹ • (w₀.1 + ι u) from
    funext fun _ ↦ gnomonicVec_def ..]
  have hsqrt : ContDiff ℝ (∞ : ℕ∞ω) (fun u ↦ Real.sqrt (1 + ‖ι u‖ ^ 2)) :=
    (contDiff_const.add ((contDiff_norm_sq ℝ).comp ι.contDiff)).sqrt
      fun u ↦ (by positivity : (0 : ℝ) < 1 + ‖ι u‖ ^ 2).ne'
  exact (hsqrt.inv fun u ↦ Real.sqrt_ne_zero'.mpr (by positivity)).smul
    (contDiff_const.add ι.contDiff)

/-- Differential of the gnomonic chart at the origin: `D φ_{w₀}(0) = ι : T_{w₀} 𝕊^{d-1} ↪ ℝᵈ`. -/
theorem hasFDerivAt_gnomonicVec_zero (w₀ : UnitSphere d) :
    HasFDerivAt (gnomonicVec w₀) (tangentSubspace w₀.1).subtypeL 0 := by
  let ι := (tangentSubspace w₀.1).subtypeL; let z0 : tangentSubspace w₀.1 := 0
  rw [show gnomonicVec w₀ = fun u ↦ (Real.sqrt (1 + ‖ι u‖ ^ 2))⁻¹ • (w₀.1 + ι u) from
    funext fun _ ↦ gnomonicVec_def ..]
  have hsq : HasFDerivAt (fun u ↦ 1 + ‖ι u‖ ^ 2) (0 : tangentSubspace w₀.1 →L[ℝ] ℝ) z0 :=
    hasFDerivAt_congr_clm ((hasFDerivAt_const (1 : ℝ) z0).fun_add
      ((hasStrictFDerivAt_norm_sq (ι z0)).hasFDerivAt.comp z0 ι.hasFDerivAt)) fun _ ↦ by simp [z0]
  have hf : HasFDerivAt (fun u ↦ (Real.sqrt (1 + ‖ι u‖ ^ 2))⁻¹)
      (0 : tangentSubspace w₀.1 →L[ℝ] ℝ) z0 :=
    hasFDerivAt_congr_clm ((hasDerivAt_inv (by simp [z0])).comp_hasFDerivAt z0
      ((Real.hasDerivAt_sqrt (by simp [z0])).comp_hasFDerivAt z0 hsq)) fun _ ↦ by simp
  have hg : HasFDerivAt (fun u ↦ w₀.1 + ι u) ι z0 :=
    hasFDerivAt_congr_clm ((hasFDerivAt_const w₀.1 z0).fun_add ι.hasFDerivAt) fun _ ↦ by simp
  exact hasFDerivAt_congr_clm (hf.fun_smul hg) fun _ ↦ by simp [z0, ι]

/-- Explicit inverse `φ_{w₀}⁻¹` on the open hemisphere `{w | ⟨w, w₀⟩ > 0}`. -/
def gnomonicInv (w₀ w : UnitSphere d) : tangentSubspace w₀.1 :=
  (tangentSubspace w₀.1).orthogonalProjectionOnto (⟪w.1, w₀.1⟫⁻¹ • w.1)
theorem gnomonicInv_def (w₀ w : UnitSphere d) :
    gnomonicInv w₀ w = (tangentSubspace w₀.1).orthogonalProjectionOnto (⟪w.1, w₀.1⟫⁻¹ • w.1) := by
  rw [gnomonicInv]
@[simp] theorem gnomonicInv_self (w₀ : UnitSphere d) : gnomonicInv w₀ w₀ = 0 := by
  apply Subtype.ext; have hw : ‖w₀.1‖ = 1 := by simp
  rw [gnomonicInv_def, orthogonalProjectionOnto_tangentSubspace_coe, real_inner_self_eq_norm_sq, hw]
  simp
theorem gnomonicChart_gnomonicInv {w₀ w : UnitSphere d} (hpos : 0 < ⟪w.1, w₀.1⟫) :
    gnomonicChart w₀ (gnomonicInv w₀ w) = w := by
  apply Subtype.ext; have hne : ⟪w.1, w₀.1⟫ ≠ 0 := hpos.ne'; have hw : ‖w.1‖ = 1 := by simp
  have hsum : w₀.1 + (gnomonicInv w₀ w).1 = ⟪w.1, w₀.1⟫⁻¹ • w.1 := by
    rw [gnomonicInv_def, orthogonalProjectionOnto_tangentSubspace_coe, inner_smul_left,
      RCLike.conj_to_real, inv_mul_cancel₀ hne, one_smul]; abel
  have hsqrt : Real.sqrt (1 + ‖(gnomonicInv w₀ w).1‖ ^ 2) = ⟪w.1, w₀.1⟫⁻¹ := by
    rw [← norm_add_tangent_sq, hsum, Real.sqrt_sq (norm_nonneg _), norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), hw, mul_one]
  rw [gnomonicChart_coe, gnomonicVec_def, hsqrt, inv_inv, hsum, smul_smul,
    mul_inv_cancel₀ hne, one_smul]
theorem continuousAt_gnomonicInv_self (w₀ : UnitSphere d) : ContinuousAt (gnomonicInv w₀) w₀ := by
  have hne : ⟪w₀.1, w₀.1⟫ ≠ 0 := by
    have hw : ‖w₀.1‖ = 1 := by simp
    rw [real_inner_self_eq_norm_sq, hw]; norm_num
  exact (tangentSubspace w₀.1).orthogonalProjectionOnto.continuous.continuousAt.comp
    (((continuous_subtype_val.inner continuous_const).continuousAt.inv₀ hne).smul
      continuous_subtype_val.continuousAt)

theorem inner_pos_of_norm_sub_lt_one {w₀ w : UnitSphere d} (hlt : ‖w.1 - w₀.1‖ < 1) :
    0 < ⟪w.1, w₀.1⟫ := by
  have hw : ‖w.1‖ = 1 := by simp
  have hw₀ : ‖w₀.1‖ = 1 := by simp
  have hsq : ‖w.1 - w₀.1‖ ^ 2 < 1 := by nlinarith [norm_nonneg (w.1 - w₀.1)]
  rw [norm_sub_sq_real, hw, hw₀] at hsq; linarith

/-- Constant projection onto `T_{w₀} 𝕊^{d-1}` is injective on `T_w 𝕊^{d-1}` whenever
`⟨w, w₀⟩ > 0`. -/
theorem orthogonalProjectionOnto_eq_zero_of_mem_tangentSubspace_of_inner_pos
    {w₀ w : UnitSphere d} (hpos : 0 < ⟪w.1, w₀.1⟫) {v : EuclideanSpace ℝ (Fin d)}
    (hv : v ∈ tangentSubspace w.1)
    (hproj : (tangentSubspace w₀.1).orthogonalProjectionOnto v = 0) : v = 0 := by
  have hv_eq : v = ⟪v, w₀.1⟫ • w₀.1 := sub_eq_zero.mp <| by
    rw [← orthogonalProjectionOnto_tangentSubspace_coe w₀ v, hproj]; rfl
  have h0 : ⟪v, w.1⟫ = 0 := mem_tangentSubspace_iff.mp hv
  rw [hv_eq, inner_smul_left, RCLike.conj_to_real, real_inner_comm w.1 w₀.1] at h0
  rw [hv_eq, (mul_eq_zero.mp h0).resolve_right hpos.ne', zero_smul]

end GnomonicCharts

section ImplicitFunctionSystem
variable {d n N : ℕ}

private def gatedVectorCLM (x : Fin n → EuclideanSpace ℝ (Fin d)) (π : Fin n → Bool) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p ↦ gatedVector x p Finset.univ π
      map_add' := fun _ _ ↦ by
        simp only [gatedVector_def, WithLp.ofLp_add, Pi.add_apply, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by cases π i <;> simp [add_smul]
      map_smul' := fun _ _ ↦ by
        simp only [gatedVector_def, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
          RingHom.id_apply, Finset.smul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by cases π i <;> simp [smul_smul] }

/-- Smooth gated residual `R(c, u, ζ)` (`eq:R_def`). -/
def smoothResidual (x : Fin n → EuclideanSpace ℝ (Fin d)) (w₀ : Fin N → UnitSphere d)
    (π : Fin N → Fin n → Bool) (σ : Fin N → ℝ) (y₀ : EuclideanSpace ℝ (Fin n))
    (q : (ℝ × EuclideanSpace ℝ (Fin n)) × StackedTangent w₀) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun j ↦ (∑ i : Fin N, q.2.1.ofLp i * σ i *
    if π i j then ⟪gnomonicVec (w₀ i) (q.2.2 i), x j⟫ else 0) - y₀.ofLp j - q.1.2.ofLp j
theorem smoothResidual_def (x : Fin n → EuclideanSpace ℝ (Fin d)) (w₀ : Fin N → UnitSphere d)
    (π : Fin N → Fin n → Bool) (σ : Fin N → ℝ) (y₀ : EuclideanSpace ℝ (Fin n))
    (q : (ℝ × EuclideanSpace ℝ (Fin n)) × StackedTangent w₀) :
    smoothResidual x w₀ π σ y₀ q = WithLp.toLp 2 fun j ↦ (∑ i : Fin N, q.2.1.ofLp i * σ i *
      if π i j then ⟪gnomonicVec (w₀ i) (q.2.2 i), x j⟫ else 0) - y₀.ofLp j - q.1.2.ofLp j := by
  rw [smoothResidual]

/-- On `∏ R_{π^i}`, `smoothResidual` equals `K(∑ c_i σ_i δ_{φ_{w₀^i}(u_i)}) - (y₀ + ζ)`. -/
theorem smoothResidual_eq_reluNetOp_sub {x : Fin n → EuclideanSpace ℝ (Fin d)}
    {w₀ : Fin N → UnitSphere d} {π : Fin N → Fin n → Bool} {σ : Fin N → ℝ}
    {y₀ : EuclideanSpace ℝ (Fin n)} {lam : ℝ} {ζ : EuclideanSpace ℝ (Fin n)}
    {c : EuclideanSpace ℝ (Fin N)} {u : (i : Fin N) → tangentSubspace (w₀ i).1}
    (hu : ∀ i, gnomonicVec (w₀ i) (u i) ∈ dualRegion x (π i)) :
    smoothResidual x w₀ π σ y₀ ((lam, ζ), (c, u)) =
      reluNetOp x (∑ i : Fin N, (c.ofLp i * σ i) •
        RadonSignedMeasure.dirac (gnomonicChart (w₀ i) (u i))) - (y₀ + ζ) := by
  ext j; rw [smoothResidual_def]
  simp only [WithLp.ofLp_sub, Pi.sub_apply, map_sum, map_smul, WithLp.ofLp_sum, WithLp.ofLp_smul,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, reluNetOp_dirac_apply, gnomonicChart_coe,
    sub_add_eq_sub_sub]
  congr 2; refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hui := Set.mem_iInter.mp (dualRegion_def x (π i) ▸ hu i) j; rw [openHalfSpace_def] at hui
  cases hπ : π i j
  · simp only [hπ, Bool.false_eq_true, ↓reduceIte, Set.mem_ofPred_eq] at hui ⊢
    rw [Real.relu_of_nonpos hui.le]
  · simp only [hπ, ↓reduceIte, Set.mem_ofPred_eq] at hui ⊢; rw [Real.relu_of_nonneg hui.le]

/-- Smooth implicit system `F((λ, ζ), (c, u))` (`eq:implicit_function_coord`). -/
def interiorImplicitMap (x : Fin n → EuclideanSpace ℝ (Fin d)) (w₀ : Fin N → UnitSphere d)
    (π : Fin N → Fin n → Bool) (σ : Fin N → ℝ) (y₀ : EuclideanSpace ℝ (Fin n))
    (q : (ℝ × EuclideanSpace ℝ (Fin n)) × StackedTangent w₀) : StackedTangent w₀ :=
  let r := smoothResidual x w₀ π σ y₀ q
  (WithLp.toLp 2 fun i ↦ ⟪gatedVector x r Finset.univ (π i), gnomonicVec (w₀ i) (q.2.2 i)⟫ +
      q.1.1 * σ i,
    fun i ↦ let z := gatedVector x r Finset.univ (π i); let φ := gnomonicVec (w₀ i) (q.2.2 i)
      (tangentSubspace (w₀ i).1).orthogonalProjectionOnto (z - ⟪z, φ⟫ • φ))
theorem interiorImplicitMap_def (x : Fin n → EuclideanSpace ℝ (Fin d)) (w₀ : Fin N → UnitSphere d)
    (π : Fin N → Fin n → Bool) (σ : Fin N → ℝ) (y₀ : EuclideanSpace ℝ (Fin n))
    (q : (ℝ × EuclideanSpace ℝ (Fin n)) × StackedTangent w₀) :
    interiorImplicitMap x w₀ π σ y₀ q =
      let r := smoothResidual x w₀ π σ y₀ q
      (WithLp.toLp 2 fun i ↦ ⟪gatedVector x r Finset.univ (π i), gnomonicVec (w₀ i) (q.2.2 i)⟫ +
          q.1.1 * σ i,
        fun i ↦ let z := gatedVector x r Finset.univ (π i); let φ := gnomonicVec (w₀ i) (q.2.2 i)
          (tangentSubspace (w₀ i).1).orthogonalProjectionOnto (z - ⟪z, φ⟫ • φ)) := by
  rw [interiorImplicitMap]

/-- Block-diagonal scaling `diag(σ, c₀ σ)` in the Jacobian factorization (`eq:jac_factor`). -/
def scalingMap (w₀ : Fin N → UnitSphere d) (c₀ σ : Fin N → ℝ) :
    StackedTangent w₀ →ₗ[ℝ] StackedTangent w₀ where
  toFun v := (WithLp.toLp 2 fun i ↦ σ i * v.1.ofLp i, fun i ↦ (c₀ i * σ i) • v.2 i)
  map_add' _ _ := Prod.ext (by ext i; simp [mul_add]) (funext fun i ↦ by simp [smul_add])
  map_smul' _ _ :=
    Prod.ext (by ext i; simp [mul_left_comm]) (funext fun i ↦ by simp [smul_smul, mul_comm])
@[simp] theorem scalingMap_apply (w₀ : Fin N → UnitSphere d) (c₀ σ : Fin N → ℝ)
    (v : StackedTangent w₀) :
    scalingMap w₀ c₀ σ v =
      (WithLp.toLp 2 fun i ↦ σ i * v.1.ofLp i, fun i ↦ (c₀ i * σ i) • v.2 i) := by
  rw [scalingMap]; rfl

theorem contDiff_smoothResidual (x : Fin n → EuclideanSpace ℝ (Fin d)) (w₀ : Fin N → UnitSphere d)
    (π : Fin N → Fin n → Bool) (σ : Fin N → ℝ) (y₀ : EuclideanSpace ℝ (Fin n)) :
    ContDiff ℝ (∞ : ℕ∞ω) (smoothResidual x w₀ π σ y₀) := by
  rw [contDiff_piLp]; intro j; let Q := (ℝ × EuclideanSpace ℝ (Fin n)) × StackedTangent w₀
  have hsum : ContDiff ℝ (∞ : ℕ∞ω) (fun q : Q ↦ ∑ i : Fin N, q.2.1.ofLp i * σ i *
      if π i j then ⟪gnomonicVec (w₀ i) (q.2.2 i), x j⟫ else 0) :=
    ContDiff.sum fun i _ ↦ by
      cases hπ : π i j
      · simpa [hπ] using contDiff_const
      · simpa [hπ] using
          (((contDiff_piLp_apply (p := 2) (i := i)).comp (contDiff_fst.comp contDiff_snd)).mul
            contDiff_const).mul (((contDiff_gnomonicVec (w₀ i)).comp
              ((contDiff_apply ℝ _ i).comp (contDiff_snd.comp contDiff_snd))).inner ℝ
                contDiff_const)
  exact (hsum.sub contDiff_const).sub
    ((contDiff_piLp_apply (p := 2) (i := j)).comp (contDiff_snd.comp contDiff_fst))

theorem contDiff_interiorImplicitMap (x : Fin n → EuclideanSpace ℝ (Fin d))
    (w₀ : Fin N → UnitSphere d) (π : Fin N → Fin n → Bool) (σ : Fin N → ℝ)
    (y₀ : EuclideanSpace ℝ (Fin n)) :
    ContDiff ℝ (∞ : ℕ∞ω) (interiorImplicitMap x w₀ π σ y₀) := by
  let Q := (ℝ × EuclideanSpace ℝ (Fin n)) × StackedTangent w₀
  have hφ (i : Fin N) : ContDiff ℝ (∞ : ℕ∞ω) (fun q : Q ↦ gnomonicVec (w₀ i) (q.2.2 i)) :=
    (contDiff_gnomonicVec (w₀ i)).comp
      ((contDiff_apply ℝ _ i).comp (contDiff_snd.comp contDiff_snd))
  have hz (i : Fin N) : ContDiff ℝ (∞ : ℕ∞ω)
      (fun q : Q ↦ gatedVector x (smoothResidual x w₀ π σ y₀ q) Finset.univ (π i)) :=
    (gatedVectorCLM x (π i)).contDiff.comp (contDiff_smoothResidual x w₀ π σ y₀)
  exact ContDiff.prodMk ((contDiff_piLp (p := 2)).mpr fun i ↦
      ((hz i).inner ℝ (hφ i)).add ((contDiff_fst.comp contDiff_fst).mul contDiff_const))
    (contDiff_pi.mpr fun i ↦ (tangentSubspace (w₀ i).1).orthogonalProjectionOnto.contDiff.comp
      ((hz i).sub (((hz i).inner ℝ (hφ i)).smul (hφ i))))

private def prU (w₀ : Fin N → UnitSphere d) (i : Fin N) :
    StackedTangent w₀ →L[ℝ] tangentSubspace (w₀ i).1 :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun i ↦ tangentSubspace (w₀ i).1) i).comp
    (ContinuousLinearMap.snd ℝ _ _)
private lemma hasFDerivAt_gnomonicVec_prU (w₀ : Fin N → UnitSphere d) (c₀ : Fin N → ℝ) (i : Fin N) :
    HasFDerivAt (fun p : StackedTangent w₀ ↦ gnomonicVec (w₀ i) (p.2 i))
      ((tangentSubspace (w₀ i).1).subtypeL.comp (prU w₀ i)) (WithLp.toLp 2 c₀, 0) :=
  (show HasFDerivAt (gnomonicVec (w₀ i)) _ (prU w₀ i (WithLp.toLp 2 c₀, 0)) from
    hasFDerivAt_gnomonicVec_zero (w₀ i)).comp _ (prU w₀ i).hasFDerivAt

/-- Partial Fréchet derivative of `smoothResidual` in `(c, u)` at `((0, 0), (c₀, 0))` (`eq:DR`). -/
theorem hasFDerivAt_smoothResidual_snd {x : Fin n → EuclideanSpace ℝ (Fin d)}
    {w₀ : Fin N → UnitSphere d} {π : Fin N → Fin n → Bool}
    (hw₀ : ∀ i, (w₀ i).1 ∈ dualRegion x (π i)) (c₀ σ : Fin N → ℝ) (y₀ : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (fun p : StackedTangent w₀ ↦ smoothResidual x w₀ π σ y₀ ((0, 0), p))
      (((stackedEvalAdjoint x w₀).comp (scalingMap w₀ c₀ σ)).toContinuousLinearMap)
      (WithLp.toLp 2 c₀, 0) := by
  set p₀ : StackedTangent w₀ := (WithLp.toLp 2 c₀, 0)
  let prC (i : Fin N) : StackedTangent w₀ →L[ℝ] ℝ :=
    (PiLp.proj 2 (fun _ : Fin N ↦ ℝ) i).comp (ContinuousLinearMap.fst ℝ _ _)
  have hterm (j : Fin n) (i : Fin N) (_ : i ∈ Finset.univ) :
      HasFDerivAt (fun p : StackedTangent w₀ ↦ p.1.ofLp i * σ i *
          if π i j then ⟪gnomonicVec (w₀ i) (p.2 i), x j⟫ else 0)
        (if π i j then (c₀ i * σ i) • ((innerSL ℝ (x j)).comp
            ((tangentSubspace (w₀ i).1).subtypeL.comp (prU w₀ i))) +
          (σ i * ⟪(w₀ i).1, x j⟫) • prC i else 0) p₀ := by
    cases hπ : π i j
    · simpa using hasFDerivAt_const (0 : ℝ) p₀
    · simp only [↓reduceIte]
      have hc : HasFDerivAt (fun p : StackedTangent w₀ ↦ p.1.ofLp i * σ i) (σ i • prC i) p₀ :=
        hasFDerivAt_congr_clm ((prC i).hasFDerivAt.mul_const (σ i)) fun _ ↦ by simp
      have hi : HasFDerivAt (fun p : StackedTangent w₀ ↦ ⟪gnomonicVec (w₀ i) (p.2 i), x j⟫)
          ((innerSL ℝ (x j)).comp ((tangentSubspace (w₀ i).1).subtypeL.comp (prU w₀ i))) p₀ :=
        hasFDerivAt_congr_clm
          ((hasFDerivAt_gnomonicVec_prU w₀ c₀ i).inner ℝ (hasFDerivAt_const (x j) p₀))
          fun _ ↦ by simp [real_inner_comm]
      exact hasFDerivAt_congr_clm (hc.fun_mul hi) fun _ ↦ by simp [p₀]; ring
  have hcoord (j : Fin n) := ((HasFDerivAt.fun_sum (hterm j)).fun_sub
    (hasFDerivAt_const (y₀.ofLp j) p₀)).fun_sub (hasFDerivAt_const (0 : ℝ) p₀)
  refine hasFDerivAt_congr_clm
    ((PiLp.hasFDerivAt_toLp 2 (𝕜 := ℝ) _).comp p₀ (hasFDerivAt_pi.mpr hcoord)) fun δ ↦ ?_; ext j
  simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.comp_apply, stackedEvalAdjoint_apply,
    scalingMap_apply, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    PiLp.continuousLinearEquiv_symm_apply, ContinuousLinearMap.pi_apply, sub_zero,
    FunLike.coe_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hwi := Set.mem_iInter.mp (dualRegion_def x (π i) ▸ hw₀ i) j; rw [openHalfSpace_def] at hwi
  cases hπ : π i j
  · simp only [hπ, Bool.false_eq_true, ↓reduceIte, Set.mem_ofPred_eq] at hwi ⊢
    simp [Real.relu_of_nonpos hwi.le, not_lt.mpr hwi.le]
  · simp only [hπ, ↓reduceIte, Set.mem_ofPred_eq] at hwi ⊢
    simp only [hwi, ↓reduceIte, Real.relu_of_nonneg hwi.le, add_apply, smul_apply,
      ContinuousLinearMap.comp_apply, prU, prC, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', ContinuousLinearMap.proj_apply, PiLp.proj_apply,
      Submodule.subtypeL_apply, innerSL_apply_apply, smul_eq_mul, SetLike.val_smul,
      inner_smul_left, RCLike.conj_to_real, real_inner_comm (x j) (δ.2 i).1]; ring

/-- **Jacobian factorization** (`eq:Diff_F_0`, `eq:jac_factor`): at `((0, 0), (c₀, 0))`, the partial
derivative of `interiorImplicitMap` in `(c, u)` factors as
`[K(w₀); K'(w₀)] ∘ [K(w₀); K'(w₀)]ᵀ ∘ diag(σ, c₀ σ)`. -/
theorem hasFDerivAt_interiorImplicitMap_snd {x : Fin n → EuclideanSpace ℝ (Fin d)}
    {w₀ : Fin N → UnitSphere d} {π : Fin N → Fin n → Bool}
    (hw₀ : ∀ i, (w₀ i).1 ∈ dualRegion x (π i)) (c₀ σ : Fin N → ℝ) :
    let y₀ := reluNetOp x (∑ i : Fin N, (c₀ i * σ i) • RadonSignedMeasure.dirac (w₀ i))
    HasFDerivAt (fun p : StackedTangent w₀ ↦ interiorImplicitMap x w₀ π σ y₀ ((0, 0), p))
      (((stackedEvalMap x w₀).comp
        ((stackedEvalAdjoint x w₀).comp (scalingMap w₀ c₀ σ))).toContinuousLinearMap)
      (WithLp.toLp 2 c₀, 0) := by
  intro y₀; set p₀ : StackedTangent w₀ := (WithLp.toLp 2 c₀, 0)
  set R : StackedTangent w₀ → EuclideanSpace ℝ (Fin n) :=
    fun p ↦ smoothResidual x w₀ π σ y₀ ((0, 0), p)
  set DR := ((stackedEvalAdjoint x w₀).comp (scalingMap w₀ c₀ σ)).toContinuousLinearMap
  have hgz (i : Fin N) : gatedVector x (R p₀) Finset.univ (π i) = 0 := by
    have hR0 : R p₀ = 0 := by
      change smoothResidual x w₀ π σ y₀ ((0, 0), (WithLp.toLp 2 c₀, 0)) = 0
      rw [smoothResidual_eq_reluNetOp_sub fun i ↦ by simpa using hw₀ i]; simp [y₀]
    rw [hR0]; exact map_zero (gatedVectorCLM x (π i))
  have hz (i : Fin N) : HasFDerivAt (fun p ↦ gatedVector x (R p) Finset.univ (π i))
      ((gatedVectorCLM x (π i)).comp DR) p₀ :=
    (gatedVectorCLM x (π i)).hasFDerivAt.comp p₀ (hasFDerivAt_smoothResidual_snd hw₀ c₀ σ y₀)
  have hinner (i : Fin N) : HasFDerivAt
      (fun p ↦ ⟪gatedVector x (R p) Finset.univ (π i), gnomonicVec (w₀ i) (p.2 i)⟫)
      ((innerSL ℝ (w₀ i).1).comp ((gatedVectorCLM x (π i)).comp DR)) p₀ :=
    hasFDerivAt_congr_clm ((hz i).inner ℝ (hasFDerivAt_gnomonicVec_prU w₀ c₀ i)) fun _ ↦ by
      simp [hgz i, p₀, real_inner_comm]
  have h1 := (PiLp.hasFDerivAt_toLp 2 (𝕜 := ℝ) _).comp p₀ (hasFDerivAt_pi.mpr fun i ↦
    show HasFDerivAt (fun p ↦ ⟪gatedVector x (R p) Finset.univ (π i), gnomonicVec (w₀ i) (p.2 i)⟫ +
      0 * σ i) _ p₀ by simpa using hinner i)
  have h2 : HasFDerivAt (fun p ↦ fun i ↦ (tangentSubspace (w₀ i).1).orthogonalProjectionOnto
        (gatedVector x (R p) Finset.univ (π i) -
          ⟪gatedVector x (R p) Finset.univ (π i), gnomonicVec (w₀ i) (p.2 i)⟫ •
            gnomonicVec (w₀ i) (p.2 i)))
      (ContinuousLinearMap.pi fun i ↦ (tangentSubspace (w₀ i).1).orthogonalProjectionOnto.comp
        ((gatedVectorCLM x (π i)).comp DR)) p₀ := hasFDerivAt_pi.mpr fun i ↦ by
    have hsmul : HasFDerivAt (fun p ↦
          ⟪gatedVector x (R p) Finset.univ (π i), gnomonicVec (w₀ i) (p.2 i)⟫ •
            gnomonicVec (w₀ i) (p.2 i))
        (((innerSL ℝ (w₀ i).1).comp ((gatedVectorCLM x (π i)).comp DR)).smulRight (w₀ i).1) p₀ :=
      hasFDerivAt_congr_clm ((hinner i).fun_smul (hasFDerivAt_gnomonicVec_prU w₀ c₀ i))
        fun _ ↦ by simp [hgz i, p₀]
    refine hasFDerivAt_congr_clm
      ((tangentSubspace (w₀ i).1).orthogonalProjectionOnto.hasFDerivAt.comp p₀
        ((hz i).fun_sub hsmul)) fun δ ↦ Subtype.ext ?_
    have hw : ‖(w₀ i).1‖ = 1 := by simp
    simp only [ContinuousLinearMap.comp_apply, sub_apply, ContinuousLinearMap.smulRight_apply,
      innerSL_apply_apply, orthogonalProjectionOnto_tangentSubspace_coe]
    rw [inner_sub_left, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq, hw]
    simp [real_inner_comm]
  refine hasFDerivAt_congr_clm (h1.prodMk h2) fun δ ↦ Prod.ext ?_ ?_
  · ext i
    change ⟪(w₀ i).1, gatedVector x (DR δ) Finset.univ (π i)⟫ = reluNetPreAdjoint x (DR δ) (w₀ i)
    rw [reluNetPreAdjoint_eq_inner_gatedVector _
      (subset_closure ((dualStratum_univ x (π i)).symm ▸ hw₀ i)), real_inner_comm]
  · funext i; exact (reluNetPreAdjointDeriv_eq_orthogonalProjectionOnto_gatedVector (hw₀ i) _).symm

/-- Under the full-rank condition (`eq:fullrank`), `c₀^i > 0`, and `σ^i ∈ {-1, 1}`, the partial
Jacobian `D_{(c, u)} F((0, 0), (c₀, 0))` is invertible. -/
theorem isInvertible_fderiv_interiorImplicitMap_inr {x : Fin n → EuclideanSpace ℝ (Fin d)}
    {w₀ : Fin N → UnitSphere d} {π : Fin N → Fin n → Bool}
    (hw₀ : ∀ i, (w₀ i).1 ∈ dualRegion x (π i)) {c₀ : Fin N → ℝ} (hc₀ : ∀ i, 0 < c₀ i)
    {σ : Fin N → ℝ} (hσ : ∀ i, σ i = 1 ∨ σ i = -1)
    (hfull : Function.Surjective (stackedEvalMap x w₀)) :
    let y₀ := reluNetOp x (∑ i : Fin N, (c₀ i * σ i) • RadonSignedMeasure.dirac (w₀ i))
    let q₀ : (ℝ × EuclideanSpace ℝ (Fin n)) × StackedTangent w₀ := ((0, 0), (WithLp.toLp 2 c₀, 0))
    (fderiv ℝ (interiorImplicitMap x w₀ π σ y₀) q₀ ∘L
      ContinuousLinearMap.inr ℝ (ℝ × EuclideanSpace ℝ (Fin n))
        (StackedTangent w₀)).IsInvertible := by
  intro y₀ q₀; let E₁ := ℝ × EuclideanSpace ℝ (Fin n)
  set L : StackedTangent w₀ →L[ℝ] StackedTangent w₀ := ((stackedEvalMap x w₀).comp
    ((stackedEvalAdjoint x w₀).comp (scalingMap w₀ c₀ σ))).toContinuousLinearMap
  have hcomp : fderiv ℝ (interiorImplicitMap x w₀ π σ y₀) q₀ ∘L
      ContinuousLinearMap.inr ℝ E₁ (StackedTangent w₀) = L :=
    (((contDiff_interiorImplicitMap x w₀ π σ y₀).differentiable (by simp) q₀).hasFDerivAt.comp _
      ((hasFDerivAt_const (0 : E₁) _).prodMk (hasFDerivAt_id _))).unique
      (hasFDerivAt_interiorImplicitMap_snd hw₀ c₀ σ)
  rw [hcomp]
  have hinj : Function.Injective (L : StackedTangent w₀ →ₗ[ℝ] StackedTangent w₀) := by
    rw [injective_iff_map_eq_zero]; intro δ hδ; set v := scalingMap w₀ c₀ σ δ
    have hAv : stackedEvalMap x w₀ (stackedEvalAdjoint x w₀ v) = 0 := hδ
    have hadj : stackedEvalAdjoint x w₀ v = 0 := inner_self_eq_zero.mp <| by
      rw [← stackedInner_stackedEvalMap_eq, hAv]; simp [stackedInner]
    obtain ⟨p, hp⟩ := hfull v
    have hv0 : v = 0 := stackedInner_self_eq_zero_iff.mp <| by
      calc stackedInner w₀ v v = stackedInner w₀ (stackedEvalMap x w₀ p) v := by rw [hp]
        _ = ⟪p, stackedEvalAdjoint x w₀ v⟫ := stackedInner_stackedEvalMap_eq x w₀ p v
        _ = 0 := by rw [hadj, inner_zero_right]
    have hσ_ne : ∀ i, σ i ≠ 0 := fun i ↦ by rcases hσ i with h | h <;> simp [h]
    apply Prod.ext
    · ext i; have hi := congrArg (fun u ↦ u.1.ofLp i) hv0
      simp only [v, scalingMap_apply, Prod.fst_zero, WithLp.ofLp_zero, Pi.zero_apply] at hi
      exact (mul_eq_zero.mp hi).resolve_left (hσ_ne i)
    · funext i; have hi := congrArg (fun u ↦ u.2 i) hv0
      simp only [v, scalingMap_apply, Prod.snd_zero, Pi.zero_apply] at hi
      exact (smul_eq_zero.mp hi).resolve_left (mul_ne_zero (hc₀ i).ne' (hσ_ne i))
  exact ⟨(LinearEquiv.ofBijective (L : StackedTangent w₀ →ₗ[ℝ] StackedTangent w₀)
    ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩).toContinuousLinearEquiv,
    ContinuousLinearMap.ext fun _ ↦ rfl⟩

/-- **Local IFT uniqueness and Lipschitz rate engine** (`eq:g_lip_sub`, `eq:g_lip`, core of
Theorem `thm:int_rec`). -/
theorem interior_ift_uniqueness_and_lipschitz
    {x : Fin n → EuclideanSpace ℝ (Fin d)} {w₀ : Fin N → UnitSphere d}
    {π : Fin N → Fin n → Bool} (hw₀ : ∀ i, (w₀ i).1 ∈ dualRegion x (π i))
    {c₀ : Fin N → ℝ} (hc₀ : ∀ i, 0 < c₀ i)
    {σ : Fin N → ℝ} (hσ : ∀ i, σ i = 1 ∨ σ i = -1)
    (hfull : Function.Surjective (stackedEvalMap x w₀)) :
    ∃ (r s C : ℝ)
      (g : ℝ × EuclideanSpace ℝ (Fin n) → (Fin N → ℝ) × (Fin N → UnitSphere d)),
      0 < r ∧ 0 < s ∧ 0 < C ∧
      ∀ (lam : ℝ) (ζ : EuclideanSpace ℝ (Fin n)) (c : Fin N → ℝ) (w : Fin N → UnitSphere d)
        (p : EuclideanSpace ℝ (Fin n)),
        |lam| < s → ‖ζ‖ < s → (∀ i, |c i - c₀ i| < r) → (∀ i, ‖(w i).1 - (w₀ i).1‖ < r) →
        (∀ i, (w i).1 ∈ dualRegion x (π i)) → p ∈ dualFeasibleSet (reluNetPreAdjoint x) →
        (-lam) • p = reluNetOp x (∑ i : Fin N, (c i * σ i) • RadonSignedMeasure.dirac (w i)) -
          (reluNetOp x (∑ i : Fin N, (c₀ i * σ i) • RadonSignedMeasure.dirac (w₀ i)) + ζ) →
        (∀ i, reluNetPreAdjoint x p (w i) = σ i) →
        c = (g (lam, ζ)).1 ∧ w = (g (lam, ζ)).2 ∧
          ∀ i, |c i - c₀ i| + ‖(w i).1 - (w₀ i).1‖ ≤ C * (|lam| + ‖ζ‖) := by
  set y₀ := reluNetOp x (∑ i : Fin N, (c₀ i * σ i) • RadonSignedMeasure.dirac (w₀ i))
  set F := interiorImplicitMap x w₀ π σ y₀
  set c₀Vec : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 c₀
  set q₀ : (ℝ × EuclideanSpace ℝ (Fin n)) × StackedTangent w₀ := ((0, 0), (c₀Vec, 0))
  have hF_smooth : ContDiffAt ℝ (∞ : ℕ∞ω) F q₀ := (contDiff_interiorImplicitMap ..).contDiffAt
  have hF_inv := isInvertible_fderiv_interiorImplicitMap_inr hw₀ hc₀ hσ hfull
  have hInf : (∞ : ℕ∞ω) ≠ 0 := by simp
  set ψ := hF_smooth.implicitFunction hInf hF_inv
  have hψ_self : ψ (0, 0) = (c₀Vec, 0) := hF_smooth.implicitFunction_apply_self hInf hF_inv
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.eventually_nhds_iff.mp
    (hF_smooth.eventually_apply_eq_iff_implicitFunction hInf hF_inv)
  obtain ⟨K, hK⟩ := Asymptotics.isBigO_iff.mp
    (hF_smooth.hasStrictFDerivAt_implicitFunction hInf hF_inv).hasFDerivAt.isBigO_sub
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.eventually_nhds_iff.mp hK
  have hF_q₀ : F q₀ = 0 := by
    have hR0 : smoothResidual x w₀ π σ y₀ q₀ = 0 := by
      change smoothResidual x w₀ π σ y₀ ((0, 0), (c₀Vec, 0)) = 0
      rw [smoothResidual_eq_reluNetOp_sub fun i ↦ by simpa using hw₀ i]; simp [y₀, c₀Vec]
    exact Prod.ext (by ext i; simp [F, interiorImplicitMap_def, hR0, q₀, gatedVector_def])
      (funext fun i ↦ by simp [F, interiorImplicitMap_def, hR0, gatedVector_def])
  obtain ⟨ρ, hρ_pos, hρ⟩ := Metric.eventually_nhds_iff.mp <| by
    have hc : ContinuousAt (fun w : Fin N → UnitSphere d ↦ fun i ↦ gnomonicInv (w₀ i) (w i)) w₀ :=
      continuousAt_pi.mpr fun i ↦ ContinuousAt.comp (f := fun w : Fin N → UnitSphere d ↦ w i)
        (continuousAt_gnomonicInv_self (w₀ i)) (continuous_apply i).continuousAt
    simpa [show (fun i ↦ gnomonicInv (w₀ i) (w₀ i)) = 0 from funext fun i ↦ gnomonicInv_self _]
      using hc.eventually (Metric.ball_mem_nhds _ hδ₁_pos)
  set r := min (min (δ₁ / ((N : ℝ) + 1)) ρ) 1; set s := min δ₁ δ₂; set C₀ := max K 1
  have hr_pos : 0 < r := lt_min (lt_min (div_pos hδ₁_pos (by positivity)) hρ_pos) zero_lt_one
  have hC₀_pos : 0 < C₀ := zero_lt_one.trans_le (le_max_right K 1)
  refine ⟨r, s, 2 * C₀, fun z ↦ (fun i ↦ (ψ z).1.ofLp i, fun i ↦ gnomonicChart (w₀ i) ((ψ z).2 i)),
    hr_pos, lt_min hδ₁_pos hδ₂_pos, by positivity, ?_⟩
  intro lam ζ c w p hlam hζ hc hw_dist hw_reg hp hopt hη
  let cVec : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 c
  let u : (i : Fin N) → tangentSubspace (w₀ i).1 := fun i ↦ gnomonicInv (w₀ i) (w i)
  have hu_chart (i : Fin N) : gnomonicChart (w₀ i) (u i) = w i :=
    gnomonicChart_gnomonicInv (inner_pos_of_norm_sub_lt_one
      ((hw_dist i).trans_le (min_le_right _ _)))
  have hu_vec (i : Fin N) : gnomonicVec (w₀ i) (u i) = (w i).1 := by
    rw [← gnomonicChart_coe, hu_chart i]
  have hdist_z : dist (lam, ζ) (0, 0) < s := by
    rw [Prod.dist_eq, dist_zero_right, dist_zero_right, Real.norm_eq_abs]; exact max_lt hlam hζ
  have hc_norm : ‖cVec - c₀Vec‖ < δ₁ := by
    have h1 : ((N : ℝ) + 1) * r ≤ δ₁ :=
      (le_div_iff₀' (by positivity)).mp ((min_le_left _ _).trans (min_le_left _ _))
    have hsq : ‖cVec - c₀Vec‖ ^ 2 ≤ (N : ℝ) * r ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine (Finset.sum_le_sum (g := fun _ ↦ r ^ 2) fun i _ ↦ ?_).trans (by simp)
      simpa [cVec, c₀Vec, Real.norm_eq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hc i).le 2
    have h2 : ((N : ℝ) + 1) ^ 2 * r ^ 2 ≤ δ₁ ^ 2 := by
      linarith [pow_le_pow_left₀ (by positivity) h1 2, mul_pow ((N : ℝ) + 1) r 2]
    have h3 : (N : ℝ) * r ^ 2 < ((N : ℝ) + 1) ^ 2 * r ^ 2 :=
      mul_lt_mul_of_pos_right (by nlinarith [Nat.cast_nonneg (α := ℝ) N]) (pow_pos hr_pos 2)
    nlinarith [norm_nonneg (cVec - c₀Vec), hδ₁_pos]
  have hu_norm : ‖u‖ < δ₁ := by
    have hdu : dist u 0 < δ₁ := hρ <| (dist_pi_lt_iff hρ_pos).mpr fun i ↦ by
      simpa [Subtype.dist_eq, dist_eq_norm] using
        (hw_dist i).trans_le ((min_le_left _ _).trans (min_le_right _ _))
    rwa [dist_zero_right] at hdu
  have hdist_q : dist ((lam, ζ), (cVec, u)) q₀ < δ₁ := by
    rw [Prod.dist_eq, max_lt_iff]
    exact ⟨hdist_z.trans_le (min_le_left _ _), by
      rw [Prod.dist_eq, dist_eq_norm, dist_zero_right]; exact max_lt hc_norm hu_norm⟩
  have hF_zero : F ((lam, ζ), (cVec, u)) = 0 := by
    have hres : smoothResidual x w₀ π σ y₀ ((lam, ζ), (cVec, u)) = (-lam) • p := by
      rw [smoothResidual_eq_reluNetOp_sub (fun i ↦ by rw [hu_vec i]; exact hw_reg i)]
      simpa [cVec, y₀, hu_chart] using hopt.symm
    have hgate (i : Fin N) : gatedVector x ((-lam) • p) Finset.univ (π i) =
        (-lam) • gatedVector x p Finset.univ (π i) := (gatedVectorCLM x (π i)).map_smul (-lam) p
    dsimp only [F]; rw [interiorImplicitMap_def]; apply Prod.ext
    · ext i
      simp only [hres, hgate i, hu_vec i, inner_smul_left, RCLike.conj_to_real,
        Prod.fst_zero, WithLp.ofLp_zero, Pi.zero_apply]
      rw [← reluNetPreAdjoint_eq_inner_gatedVector p
        (subset_closure ((dualStratum_univ x (π i)).symm ▸ hw_reg i)), hη i]; ring
    · funext i
      simp only [hres, hgate i, hu_vec i, inner_smul_left, RCLike.conj_to_real,
        Prod.snd_zero, Pi.zero_apply]
      have habs : |reluNetPreAdjoint x p (w i)| = 1 := by
        rw [hη i]; rcases hσ i with h | h <;> simp [h]
      have hproj0 : gatedVector x p Finset.univ (π i) -
          ⟪gatedVector x p Finset.univ (π i), (w i).1⟫ • (w i).1 = 0 := by
        rw [← starProjection_tangentSubspace_apply (w i),
          ← reluNetPreAdjointDeriv_coe_eq_starProjection_gatedVector (hw_reg i) p,
          reluNetPreAdjointDeriv_eq_zero_of_extreme hp (hw_reg i) habs]; rfl
      rw [mul_smul, ← smul_sub, hproj0, smul_zero, map_zero]
  have hψ_eq : ψ (lam, ζ) = (cVec, u) := (hδ₁ hdist_q).mp (hF_zero.trans hF_q₀.symm)
  refine ⟨funext fun i ↦ by simpa [cVec] using (congrArg (fun q ↦ q.1.ofLp i) hψ_eq).symm,
    funext fun i ↦ by dsimp only; rw [hψ_eq, hu_chart i], fun i ↦ ?_⟩
  have hpair : ‖(cVec, u) - (c₀Vec, 0)‖ ≤ C₀ * (|lam| + ‖ζ‖) := by
    have h0 : ‖(cVec, u) - (c₀Vec, 0)‖ ≤ K * ‖(lam, ζ)‖ := by
      have h' : ‖ψ (lam, ζ) - ψ (0, 0)‖ ≤ K * ‖(lam, ζ) - (0, 0)‖ :=
        hδ₂ (hdist_z.trans_le (min_le_right _ _))
      rw [hψ_eq, hψ_self] at h'; simpa only [Prod.mk_sub_mk, sub_zero] using h'
    have hz : ‖(lam, ζ)‖ ≤ |lam| + ‖ζ‖ := by
      rw [Prod.norm_def, Real.norm_eq_abs]
      exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (abs_nonneg _))
    exact h0.trans ((mul_le_mul_of_nonneg_right (le_max_left K 1) (norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_left hz hC₀_pos.le))
  have hc_le : |c i - c₀ i| ≤ ‖(cVec, u) - (c₀Vec, 0)‖ :=
    (show |c i - c₀ i| = ‖(cVec - c₀Vec).ofLp i‖ by simp [cVec, c₀Vec, Real.norm_eq_abs]) ▸
      (PiLp.norm_apply_le (cVec - c₀Vec) i).trans (le_max_left _ _)
  have hw_le : ‖(w i).1 - (w₀ i).1‖ ≤ ‖(cVec, u) - (c₀Vec, 0)‖ :=
    (hu_vec i ▸ norm_gnomonicVec_sub_le (w₀ i) (u i)).trans
      ((by simpa using norm_le_pi_norm u i : ‖u i‖ ≤ ‖u - 0‖).trans (le_max_right _ _))
  linarith

end ImplicitFunctionSystem
end Papers.arxiv_2603_17785
