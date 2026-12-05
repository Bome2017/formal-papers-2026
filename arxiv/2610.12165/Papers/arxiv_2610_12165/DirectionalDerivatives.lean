module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xin Nie, "(In)finiteness of slopes for Monge-Ampère equations at flat boundary pieces",
arXiv:2610.12165, https://arxiv.org/abs/2610.12165. Original paper copyright (c) 2026 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import Mathlib.Topology.UniformSpace.UniformConvergence
public import Papers.arxiv_2610_12165.Defs
public import TauCeti.Analysis.Convex.MongeAmpere.Basic

import PaperLib.Analysis.Convex.DirectionalDerivative
import PaperLib.Analysis.Convex.RockafellarConvergence
import Mathlib.Analysis.Convex.Measure
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.MetricSpace.Thickening
import TauCeti.Analysis.Convex.Caratheodory
import TauCeti.Analysis.Convex.Function.Topology
import TauCeti.Analysis.Convex.MongeAmpere.Affine

/-!
# Directional Derivatives, Cone Enlargement, and Monge–Ampère Vanishing (Section 3)

Formalization of the geometric and convergence ingredients of Section 3 of
Xin Nie, *(In)finiteness of slopes for Monge-Ampère equations at flat boundary pieces*
(arXiv:2610.12165):

1. **Monge–Ampère vanishing for `1`-homogeneous convex potentials**:
   `mongeAmpereMeasure_eq_zero_of_posHomogeneous` on the interior of a proper convex cone in a
   finite-dimensional nontrivial real inner product space, and
   `mongeAmpereMeasure_prod_snd_eq_zero` for transverse `1`-homogeneous convex potentials
   `u∞(y, z) = h(z)` on `U × interior Γ₀`.
2. **Cone enlargement and two-distances estimates**:
   `exists_two_distances_of_properCone` for `0 ∈ frontier Ω` and its general-`d` transverse
   counterpart `exists_transverse_two_distances` near a flat boundary piece.
3. **Uniform convergence toward directional derivatives**:
`exists_posHomogeneous_tendstoUniformlyOn_d0` at a boundary point
   and `exists_posHomogeneous_tendstoUniformlyOn_general` along directions transverse to a flat
   boundary piece, showing independence from the tangential coordinate `y`.

## Main declarations

* `Papers.arxiv_2610_12165.mongeAmpereMeasure_eq_zero_of_posHomogeneous`,
  `Papers.arxiv_2610_12165.mongeAmpereMeasure_prod_snd_eq_zero`:
  vanishing of the Aleksandrov Monge–Ampère measure for `1`-homogeneous convex functions.
* `Papers.arxiv_2610_12165.exists_two_distances_of_properCone`,
  `Papers.arxiv_2610_12165.exists_transverse_two_distances`:
  equivalence of `dist(·, frontier Ω)` and norm / transverse norm on interior proper cones
  (`\label{lemma_twodistances}` and Section 3.2).
* `Papers.arxiv_2610_12165.exists_lam_subset_scaled_ball_and_mem`,
  `Papers.arxiv_2610_12165.exists_posHomogeneous_tendstoUniformlyOn_d0`:
  domain expansion and uniform convergence of `u_λ(x) = λ u(λ⁻¹ • x)` to a
  `1`-homogeneous continuous convex function on compact subsets of `Γ`.
* `Papers.arxiv_2610_12165.exists_lam_transverse_mem_of_isCompact`,
  `Papers.arxiv_2610_12165.exists_posHomogeneous_tendstoUniformlyOn_general`:
  transverse directional-derivative convergence `λ u(y, λ⁻¹ • z) → h(z)` uniformly on compact
  subsets of `U × Γ₀`.

## Source correspondence

* `Infiniteness_of_slopes.tex` (`arXiv:2610.12165`),
  Section 3 (`\label{sec_infinite}`: `\label{prop_d0}`,
  lines 733–928 and 964–967).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2610_12165

open MeasureTheory Measure Set Filter Metric Module Bornology TauCeti
open scoped Topology ENNReal InnerProductSpace

private abbrev ProdSpace (d m : ℕ) :=
  WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m))

private abbrev toProdSpace {d m : ℕ} :
    (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m)) ≃L[ℝ] ProdSpace d m :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin d))
    (EuclideanSpace ℝ (Fin m))).symm

/-! ### 1. Cone Interior Geometry, Cone Enlargement, and Remark 3.3 -/

section ConeAndHomogeneity

private lemma nontrivial_of_mem_frontier {E : Type*} [TopologicalSpace E]
    {Ω : Set E} (hΩo : IsOpen Ω) (hΩne : Ω.Nonempty) {x₀ : E} (hx₀ : x₀ ∈ frontier Ω) :
    Nontrivial E := by
  obtain ⟨w, hw⟩ := hΩne
  exact ⟨⟨w, x₀, fun h ↦ hx₀.2 (hΩo.interior_eq.symm ▸ (h ▸ hw))⟩⟩

/-- `EuclideanSpace ℝ (Fin m)` is nontrivial whenever `0 < m`. -/
theorem nontrivial_euclideanSpace_of_pos {m : ℕ} (hm : 0 < m) :
    Nontrivial (EuclideanSpace ℝ (Fin m)) :=
  ⟨⟨EuclideanSpace.single ⟨0, hm⟩ 1, 0, fun heq ↦ by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin m) ↦ v ⟨0, hm⟩) heq; simp at this⟩⟩

private lemma smul_mem_interior_cone {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Γ : Set E} (hΓ : IsConvexCone Γ) {x : E} (hx : x ∈ interior Γ) {t : ℝ} (ht : 0 < t) :
    t • x ∈ interior Γ := by
  have heq : (Homeomorph.smulOfNeZero t ht.ne') '' Γ = Γ := by
    ext w; exact ⟨fun ⟨v, hv, hvw⟩ ↦ hvw ▸ (isConvexCone_iff.1 hΓ).2.2.2 v hv t ht,
      fun hw ↦ ⟨t⁻¹ • w, (isConvexCone_iff.1 hΓ).2.2.2 w hw t⁻¹ (inv_pos.2 ht),
        smul_inv_smul₀ ht.ne' w⟩⟩
  have himg := (Homeomorph.smulOfNeZero t ht.ne').image_interior Γ
  rw [heq] at himg; rw [← himg]; exact ⟨x, hx, rfl⟩

/-- No interior point of a proper convex cone in a nontrivial space can be the origin. -/
theorem ne_zero_of_mem_interior_properCone {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [Nontrivial E] {Γ : Set E} (hΓ : IsProperConvexCone Γ)
    {x : E} (hx : x ∈ interior Γ) : x ≠ 0 := by
  intro h0; obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 (h0 ▸ hx))
  obtain ⟨v, hv0⟩ := exists_ne (0 : E); have hv_pos : 0 < ‖v‖ := norm_pos_iff.2 hv0
  have hu_norm : ‖(r / (2 * ‖v‖)) • v‖ < r := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    have : r / (2 * ‖v‖) * ‖v‖ = r / 2 := by field_simp
    linarith
  have hmem := mem_coneRidge_iff.2
    ⟨hb (by simpa [Metric.mem_ball, dist_zero_right] using hu_norm),
      hb (by simpa [Metric.mem_ball, dist_zero_right] using hu_norm)⟩
  rw [(isProperConvexCone_iff.1 hΓ).2, Set.mem_singleton_iff] at hmem
  exact smul_ne_zero (by positivity) hv0 hmem

/-- The origin lies on the frontier of every proper convex cone in a nontrivial space. -/
theorem zero_mem_frontier_of_properCone {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [Nontrivial E] {Γ : Set E} (hΓ : IsProperConvexCone Γ) :
    (0 : E) ∈ frontier Γ :=
  ⟨subset_closure (isProperConvexCone_iff.1 hΓ).1.zero_mem,
    fun h0 ↦ ne_zero_of_mem_interior_properCone hΓ h0 rfl⟩

/-- The open ball of radius `dist(x, frontier S)` around an interior point `x ∈ interior S` lies
inside `interior S`. -/
theorem ball_infDist_frontier_subset_interior {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {S : Set E} {x : E} (hx : x ∈ interior S) :
    Metric.ball x (Metric.infDist x (frontier S)) ⊆ interior S := by
  intro y hy; rw [Metric.mem_ball] at hy; by_contra hynot
  have hseg : ∃ z ∈ segment ℝ x y, z ∈ frontier S := by
    by_contra hno; push Not at hno
    rcases isPreconnected_iff_subset_of_disjoint.1
      ((convex_segment x y).isConnected ⟨x, left_mem_segment ℝ x y⟩).isPreconnected
      (interior S) (closure S)ᶜ isOpen_interior isClosed_closure.isOpen_compl
      (fun z hz ↦ by
        by_cases hzc : z ∈ closure S
        · exact Or.inl (by_contra fun hzi ↦ hno z hz ⟨hzc, hzi⟩)
        · exact Or.inr hzc)
      (Set.eq_empty_iff_forall_notMem.2 fun _ ⟨_, hzi, hzc⟩ ↦
        hzc (subset_closure (interior_subset hzi))) with hisub | hcsub
    · exact hynot (hisub (right_mem_segment ℝ x y))
    · exact hcsub (left_mem_segment ℝ x y) (subset_closure (interior_subset hx))
  obtain ⟨z, ⟨a, b, _, hb, hab, hzeq⟩, hzfr⟩ := hseg
  have hdist_le : dist x z ≤ dist y x := by
    rw [dist_comm y x, dist_eq_norm, dist_eq_norm, ← hzeq, show a = 1 - b by linarith,
      show x - ((1 - b) • x + b • y) = b • (x - y) by module, norm_smul, Real.norm_of_nonneg hb]
    exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)
  linarith [Metric.infDist_le_dist_of_mem (x := x) hzfr]

private def prodZeroLinearIsometryEquiv (m : ℕ) :
    ProdSpace 0 m ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m) where
  toFun p := p.snd
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun z := WithLp.toLp 2 (0, z)
  left_inv p := WithLp.ofLp_injective 2 (Prod.ext (Subsingleton.elim _ _) rfl)
  right_inv _ := rfl
  norm_map' p := by
    change ‖p.snd‖ = ‖p‖
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2,
      Subsingleton.eq_zero p.fst, norm_zero, zero_pow two_ne_zero, zero_add]

private lemma isProperConvexCone_preimage_linearIsometryEquiv {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (e : F ≃ₗᵢ[ℝ] E) {Γ : Set E} (hΓ : IsProperConvexCone Γ) : IsProperConvexCone (e ⁻¹' Γ) := by
  obtain ⟨hΓc, hridge⟩ := isProperConvexCone_iff.1 hΓ
  obtain ⟨hΓ_cl, hΓ_conv, ⟨x₀, hx₀⟩, hΓ_scale⟩ := isConvexCone_iff.1 hΓc
  have hpre_int : interior (e ⁻¹' Γ) = e ⁻¹' interior Γ := by
    change interior (e.toHomeomorph ⁻¹' Γ) = e.toHomeomorph ⁻¹' interior Γ
    exact (e.toHomeomorph.preimage_interior Γ).symm
  refine isProperConvexCone_iff.2 ⟨isConvexCone_iff.2 ⟨hΓ_cl.preimage e.continuous,
    hΓ_conv.linear_preimage e.toLinearMap,
    ⟨e.symm x₀, by rw [hpre_int, Set.mem_preimage, e.apply_symm_apply]; exact hx₀⟩,
    fun z hz t ht ↦ by rw [Set.mem_preimage, map_smul]; exact hΓ_scale _ hz t ht⟩, ?_⟩
  ext z; simp only [mem_coneRidge_iff, Set.mem_preimage, map_neg, Set.mem_singleton_iff]
  refine ⟨fun hz ↦ ?_, fun h ↦ by simp [h, hΓc.zero_mem]⟩
  have h0' : e z = 0 := by
    have hm' := mem_coneRidge_iff.2 hz; rwa [hridge, Set.mem_singleton_iff] at hm'
  exact e.injective (h0'.trans (map_zero e).symm)

/-- Transport of `IsBoundedConvexDomain` under an affine isometric equivalence. -/
theorem isBoundedConvexDomain_image_affineIsometryEquiv {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (Φ : E ≃ᵃⁱ[ℝ] F) {Ω : Set E} (hΩ : IsBoundedConvexDomain Ω) :
    IsBoundedConvexDomain (Φ '' Ω) := by
  obtain ⟨hΩdom, hΩbdd⟩ := isBoundedConvexDomain_iff.1 hΩ
  obtain ⟨hΩo, hΩc, hΩne⟩ := isConvexDomain_iff.1 hΩdom
  exact isBoundedConvexDomain_iff.2 ⟨isConvexDomain_iff.2
    ⟨Φ.toHomeomorph.isOpen_image.2 hΩo, hΩc.affine_image Φ.toAffineMap, hΩne.image Φ⟩,
    Φ.isometry.lipschitzWith.isBounded_image hΩbdd⟩

/-- Transport of `ConvexOn` under an affine isometric equivalence. -/
theorem convexOn_image_affineIsometryEquiv {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (Φ : E ≃ᵃⁱ[ℝ] F) {Ω : Set E} {u : E → ℝ} (hu : ConvexOn ℝ Ω u) :
    ConvexOn ℝ (Φ '' Ω) (u ∘ Φ.symm) :=
  (show Φ.symm ⁻¹' Ω = Φ '' Ω by
    ext y; exact ⟨fun hy ↦ ⟨Φ.symm y, hy, Φ.apply_symm_apply y⟩,
      fun ⟨x, hx, hxy⟩ ↦ hxy ▸ by simpa using hx⟩) ▸ hu.comp_affineMap Φ.symm.toAffineMap

/-- Transport of boundary continuity `ContinuousOn u (closure Ω)` under an affine isometric
equivalence. -/
theorem continuousOn_image_closure_affineIsometryEquiv {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (Φ : E ≃ᵃⁱ[ℝ] F) {Ω : Set E} {u : E → ℝ} (hu : ContinuousOn u (closure Ω)) :
    ContinuousOn (u ∘ Φ.symm) (closure (Φ '' Ω)) :=
  hu.comp Φ.symm.continuous.continuousOn fun y hy ↦ by
    have hcl : closure (Φ '' Ω) = Φ '' closure Ω := (Φ.toHomeomorph.image_closure Ω).symm
    rw [hcl] at hy; obtain ⟨x, hx, rfl⟩ := hy; simpa using hx

/-- Coordinate transfer identifying a finite-dimensional real inner product space `E` with
`ProdSpace 0 (finrank ℝ E)` while preserving `0 ∈ frontier Ω` and an interior proper cone. -/
theorem exists_prodZero_transfer {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {Ω Γ : Set E} (hΩ : IsBoundedConvexDomain Ω) (hΓ : IsProperConvexCone Γ)
    (h0 : (0 : E) ∈ frontier Ω) {ε₀ : ℝ} (hsub₀ : (Γ ∩ Metric.ball 0 ε₀) \ {0} ⊆ Ω) :
    ∃ (m : ℕ) (Φ : E ≃ᵃⁱ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin 0) × EuclideanSpace ℝ (Fin m)))
      (e' : EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] E),
      0 < m ∧ Φ 0 = 0 ∧ IsBoundedConvexDomain (Φ '' Ω) ∧ IsProperConvexCone (e' ⁻¹' Γ) ∧
      (∀ y : EuclideanSpace ℝ (Fin 0),
        WithLp.toLp 2 (y, (0 : EuclideanSpace ℝ (Fin m))) ∈ frontier (Φ '' Ω)) ∧
      (∀ y : EuclideanSpace ℝ (Fin 0), ∀ z ∈ e' ⁻¹' Γ, 0 < ‖z‖ → ‖z‖ < ε₀ →
        WithLp.toLp 2 (y, z) ∈ Φ '' Ω) ∧
      (∀ x : E, WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin 0)), e'.symm x) = Φ x) ∧
      (∀ {ε : ℝ} {x : E}, x ∈ (Γ ∩ Metric.ball 0 ε) \ {0} →
        e'.symm x ∈ ((e' ⁻¹' Γ) ∩ Metric.ball 0 ε) \ {0}) := by
  obtain ⟨hΩo, _, hΩne⟩ := isConvexDomain_iff.1 (isBoundedConvexDomain_iff.1 hΩ).1
  have _ : Nontrivial E := nontrivial_of_mem_frontier hΩo hΩne h0
  let m : ℕ := Module.finrank ℝ E
  let e : E ≃ₗᵢ[ℝ] ProdSpace 0 m :=
    (stdOrthonormalBasis ℝ E).repr.trans (prodZeroLinearIsometryEquiv m).symm
  let Φ := e.toAffineIsometryEquiv
  let e' : EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] E := (prodZeroLinearIsometryEquiv m).symm.trans e.symm
  have hfr_eq : frontier (Φ '' Ω) = Φ '' frontier Ω := (Φ.toHomeomorph.image_frontier Ω).symm
  refine ⟨m, Φ, e', Module.finrank_pos, map_zero e,
    isBoundedConvexDomain_image_affineIsometryEquiv Φ hΩ,
    isProperConvexCone_preimage_linearIsometryEquiv e' hΓ, ?_, ?_, ?_, ?_⟩
  · intro y; rw [hfr_eq]
    exact ⟨0, h0,
      (map_zero e).trans (WithLp.ofLp_injective 2 (Prod.ext (Subsingleton.elim _ _) rfl))⟩
  · intro y z hzΓ hz0 hzε
    refine ⟨e' z, hsub₀ ⟨⟨hzΓ, by rw [Metric.mem_ball, dist_zero_right, e'.norm_map]; exact hzε⟩,
      fun h0' ↦ hz0.ne' (norm_eq_zero.2 (e'.injective (h0'.trans (map_zero e').symm)))⟩,
      (e.apply_symm_apply (WithLp.toLp 2 (0, z))).trans
        (WithLp.ofLp_injective 2 (Prod.ext (Subsingleton.elim _ _) rfl))⟩
  · intro x; exact e.symm.injective ((e'.apply_symm_apply x).trans (Φ.symm_apply_apply x).symm)
  · rintro ε x ⟨⟨hxΓ, hxb⟩, hx0⟩
    exact ⟨⟨by rw [Set.mem_preimage, e'.apply_symm_apply]; exact hxΓ,
      by simpa [Metric.mem_ball, dist_zero_right, e'.symm.norm_map] using hxb⟩,
      fun h0' ↦ hx0 (e'.symm.injective (h0'.trans (map_zero e'.symm).symm))⟩

/-- **Remark 3.3.** For any `1`-homogeneous convex function `f` on a
proper convex cone `Γ` in a finite-dimensional nontrivial real inner product space `E`, the
Aleksandrov Monge–Ampère measure of `f` on `interior Γ` (extended by `⊤` outside `interior Γ`) is
the zero measure. -/
theorem mongeAmpereMeasure_eq_zero_of_posHomogeneous {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    [MeasurableSpace E] [BorelSpace E] {Γ : Set E}
    {f : E → ℝ} (hΓ : IsProperConvexCone Γ) [DecidablePred (· ∈ interior Γ)]
    (hf_conv : ConvexOn ℝ Γ f) (hf_hom : ∀ x ∈ Γ, ∀ t : ℝ, 0 ≤ t → f (t • x) = t * f x) :
    TauCeti.mongeAmpereMeasure volume
      (fun x ↦ if x ∈ interior Γ then (f x : EReal) else ⊤) = 0 := by
  have hΓc : IsConvexCone Γ := (isProperConvexCone_iff.1 hΓ).1
  ext s hs
  rw [FunLike.coe_zero, Pi.zero_apply,
    TauCeti.mongeAmpereMeasure_ite_apply volume isOpen_interior
      (hf_conv.subset interior_subset (isConvexCone_iff.1 hΓc).2.1.interior)
      Measure.AbsolutelyContinuous.rfl hs]
  have hP_conv : Convex ℝ {b : E | ∀ y ∈ interior Γ, ⟪y, b⟫_ℝ ≤ f y} :=
    fun b₁ hb₁ b₂ hb₂ u v hu hv hab y hy ↦ by
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
      calc u * ⟪y, b₁⟫_ℝ + v * ⟪y, b₂⟫_ℝ
          ≤ u * f y + v * f y := add_le_add (mul_le_mul_of_nonneg_left (hb₁ y hy) hu)
            (mul_le_mul_of_nonneg_left (hb₂ y hy) hv)
        _ = (u + v) * f y := (add_mul u v (f y)).symm
        _ = f y := by rw [hab, one_mul]
  refine measure_mono_null (fun a ha ↦ ?_) (hP_conv.addHaar_frontier volume)
  obtain ⟨x, ⟨_, hx⟩, hsub⟩ := Set.mem_iUnion₂.1 ha
  have h12 := hsub _ (smul_mem_interior_cone hΓc hx (by norm_num : (0 : ℝ) < 1 / 2))
  have h2 := hsub _ (smul_mem_interior_cone hΓc hx zero_lt_two)
  rw [hf_hom x (interior_subset hx) (1 / 2) (by norm_num),
    show (1 / 2 : ℝ) • x - x = (-(1 / 2 : ℝ)) • x by module, real_inner_smul_left] at h12
  rw [hf_hom x (interior_subset hx) 2 zero_le_two, show (2 : ℝ) • x - x = x by module] at h2
  have hfx_eq : f x = ⟪x, a⟫_ℝ := by linarith
  refine ⟨subset_closure fun y hy ↦ by
    have hy' := hsub y hy; rw [hfx_eq, inner_sub_left] at hy'; linarith, fun ha_int ↦ ?_⟩
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 ha_int)
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.2 (ne_zero_of_mem_interior_properCone hΓ hx)
  let ε : ℝ := r / (2 * ‖x‖); have hε : 0 < ε := by positivity
  have ha_ball : a + ε • x ∈ Metric.ball a r := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hε.le]
    have : ε * ‖x‖ = r / 2 := by dsimp only [ε]; field_simp
    linarith
  have htest := hball ha_ball x hx
  rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, ← hfx_eq] at htest
  nlinarith [sq_pos_of_pos hx_pos]

/-- **Transverse `1`-homogeneous Monge–Ampère vanishing (Remark 3.3 & Section 3.2).** For `0 < m`,
an open set `U ⊆ EuclideanSpace ℝ (Fin d)`, a proper convex cone `Γ₀ ⊆ EuclideanSpace ℝ (Fin m)`,
and a `1`-homogeneous convex function `h : EuclideanSpace ℝ (Fin m) → ℝ` on `Γ₀`, the function
`u∞(y, z) = h(z)` has zero Aleksandrov Monge–Ampère measure on `U × interior Γ₀`. -/
theorem mongeAmpereMeasure_prod_snd_eq_zero {d m : ℕ} (hm : 0 < m)
    {U : Set (EuclideanSpace ℝ (Fin d))} {Γ₀ : Set (EuclideanSpace ℝ (Fin m))}
    [hdec : DecidablePred (· ∈
      {p : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m)) |
        p.fst ∈ U ∧ p.snd ∈ interior Γ₀})]
    {h : EuclideanSpace ℝ (Fin m) → ℝ} (hUo : IsOpen U) (hΓ₀ : IsProperConvexCone Γ₀)
    (hh_conv : ConvexOn ℝ Γ₀ h)
    (hh_hom : ∀ z ∈ Γ₀, ∀ t : ℝ, 0 ≤ t → h (t • z) = t * h z) :
    TauCeti.mongeAmpereMeasure volume
      (fun p : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m)) ↦
        if p ∈ {q : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m)) |
          q.fst ∈ U ∧ q.snd ∈ interior Γ₀}
        then (h p.snd : EReal) else ⊤) = 0 := by
  have hVo : IsOpen {p : ProdSpace d m | p.fst ∈ U ∧ p.snd ∈ interior Γ₀} :=
    (hUo.preimage (WithLp.fstL 2 ℝ _ _).continuous).inter
      (isOpen_interior.preimage (WithLp.sndL 2 ℝ _ _).continuous)
  set f : ProdSpace d m → EReal := fun p ↦
    if p ∈ {q : ProdSpace d m | q.fst ∈ U ∧ q.snd ∈ interior Γ₀} then (h p.snd : EReal) else ⊤
  by_cases hf : Convex ℝ {q : ProdSpace d m × ℝ | f q.1 ≤ q.2}
  swap; · exact TauCeti.mongeAmpereMeasure_eq_zero_of_not_convex volume hf
  have hf_bot : ∀ p, f p ≠ ⊥ := fun p ↦ by dsimp only [f]; split_ifs <;> simp
  have hdom : interior {p | f p ≠ ⊤} = {q : ProdSpace d m | q.fst ∈ U ∧ q.snd ∈ interior Γ₀} := by
    rw [show {p | f p ≠ ⊤} = {q : ProdSpace d m | q.fst ∈ U ∧ q.snd ∈ interior Γ₀} by
          ext p; simp [f],
      hVo.interior_eq]
  rcases Nat.eq_zero_or_pos d with rfl | hd_pos
  · rcases U.eq_empty_or_nonempty with rfl | ⟨y₀, hy₀⟩
    · refine Measure.ext fun s hs ↦ ?_
      rw [FunLike.coe_zero, Pi.zero_apply,
        TauCeti.mongeAmpereMeasure_apply volume hf hf_bot Measure.AbsolutelyContinuous.rfl hs, hdom,
        show s ∩ {q : ProdSpace 0 m | q.fst ∈ (∅ : Set _) ∧ q.snd ∈ interior Γ₀} = ∅ by
          ext p; simp,
        TauCeti.subgradientImage_empty, measure_empty]
    · have _ : Nontrivial (EuclideanSpace ℝ (Fin m)) := nontrivial_euclideanSpace_of_pos hm
      let Φ := (prodZeroLinearIsometryEquiv m).symm.toAffineIsometryEquiv
      let _ : DecidablePred (· ∈ interior Γ₀) := Classical.decPred _
      let _ : DecidablePred (· ∈ Φ '' interior Γ₀) := Classical.decPred _
      have hmem : ∀ p : ProdSpace 0 m,
          p ∈ Φ '' interior Γ₀ ↔ p ∈ {q : ProdSpace 0 m | q.fst ∈ U ∧ q.snd ∈ interior Γ₀} :=
        fun p ↦ by
          simp only [Set.mem_ofPred_eq, Set.eq_univ_of_forall fun y ↦ Subsingleton.elim y₀ y ▸ hy₀,
            Set.mem_univ, true_and, Set.mem_image]
          exact ⟨fun ⟨z, hz, hzp⟩ ↦ hzp ▸ hz, fun hp ↦
            ⟨p.snd, hp, WithLp.ofLp_injective 2 (Prod.ext (Subsingleton.elim _ _) rfl)⟩⟩
      have hfun : f = (fun p : ProdSpace 0 m ↦
          if p ∈ Φ '' interior Γ₀ then (h (Φ.symm p) : EReal) else ⊤) := by
        funext p; dsimp only [f]; by_cases hp : p ∈ Φ '' interior Γ₀
        · rw [ite_eq_left ((hmem p).1 hp), ite_eq_left hp]; rfl
        · rw [ite_eq_right (mt (hmem p).2 hp), ite_eq_right hp]
      change TauCeti.mongeAmpereMeasure volume f = 0
      rw [hfun, mongeAmpereMeasure_comp_affineIsometryEquiv Φ (interior Γ₀) h,
        mongeAmpereMeasure_eq_zero_of_posHomogeneous hΓ₀ hh_conv hh_hom, Measure.map_zero]
  · let Ksub : Submodule ℝ (ProdSpace d m) := LinearMap.ker
      (WithLp.fstL 2 ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin m))).toLinearMap
    refine Measure.ext fun s hs ↦ ?_
    rw [FunLike.coe_zero, Pi.zero_apply,
      TauCeti.mongeAmpereMeasure_apply volume hf hf_bot Measure.AbsolutelyContinuous.rfl hs, hdom]
    refine measure_mono_null (fun q hq ↦ ?_) (Measure.addHaar_submodule volume Ksub fun htop ↦ by
      have hmem : (WithLp.toLp 2 (EuclideanSpace.single ⟨0, hd_pos⟩ 1, 0) : ProdSpace d m) ∈
          Ksub := by rw [htop]; trivial
      have h0 : (WithLp.toLp 2 (EuclideanSpace.single ⟨0, hd_pos⟩ 1, 0) : ProdSpace d m).fst = 0 :=
        hmem
      have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v ⟨0, hd_pos⟩) h0; simp at h1)
    obtain ⟨p, ⟨_, hpV⟩, hqp⟩ := (TauCeti.mem_subgradientImage_iff _).1 hq
    change q.fst = 0
    obtain ⟨r, hr, hballU⟩ := Metric.mem_nhds_iff.1 (hUo.mem_nhds hpV.1)
    let t : ℝ := r / (2 * (‖q.fst‖ + 1)); have ht : 0 < t := by positivity
    let p' : ProdSpace d m := WithLp.toLp 2 (p.fst + t • q.fst, p.snd)
    have hp'_mem : p' ∈ {w : ProdSpace d m | w.fst ∈ U ∧ w.snd ∈ interior Γ₀} :=
      ⟨hballU (by
        rw [Metric.mem_ball, dist_eq_norm]
        change ‖p.fst + t • q.fst - p.fst‖ < r
        rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le]
        calc t * ‖q.fst‖ = (r / 2) * (‖q.fst‖ / (‖q.fst‖ + 1)) := by dsimp only [t]; field_simp
          _ ≤ (r / 2) * 1 := mul_le_mul_of_nonneg_left
              ((div_le_one (by positivity)).2 (by linarith)) (by positivity)
          _ < r := by linarith), hpV.2⟩
    have hineq := (TauCeti.mem_subdifferential_iff _).1 hqp |>.2.2 p'
    dsimp only [f] at hineq
    rw [ite_eq_left hpV, ite_eq_left hp'_mem, innerₗ_apply_apply,
      ← EReal.coe_add, EReal.coe_le_coe_iff] at hineq
    have hinner : ⟪p' - p, q⟫_ℝ = t * ‖q.fst‖ ^ 2 := by
      rw [WithLp.prod_inner_apply]
      change ⟪p.fst + t • q.fst - p.fst, q.fst⟫_ℝ + ⟪p.snd - p.snd, q.snd⟫_ℝ = t * ‖q.fst‖ ^ 2
      rw [add_sub_cancel_left, sub_self, inner_zero_left, add_zero,
        real_inner_smul_left, real_inner_self_eq_norm_sq]
    rw [hinner] at hineq
    change h p.snd + t * ‖q.fst‖ ^ 2 ≤ h p.snd at hineq
    have hsq_nonpos : ‖q.fst‖ ^ 2 ≤ 0 :=
      nonpos_of_mul_nonpos_right (show t * ‖q.fst‖ ^ 2 ≤ 0 by linarith) ht
    exact norm_le_zero_iff.1 (by nlinarith [norm_nonneg q.fst])

/-- A scaled compact convex hyperplane cross-section `S ⊆ (Γ ∩ B_{ε₀}) \ {0}` of a proper convex
cone `Γ` with positive inner-product lower bound along a supporting unit vector `ξ`. -/
theorem exists_scaled_hyperplane_crossSection {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    {Γ : Set E} (hΓ : IsProperConvexCone Γ) {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    ∃ (ξ : E) (c₀ η : ℝ) (S : Set E),
      ‖ξ‖ = 1 ∧ 0 < c₀ ∧ c₀ < 1 ∧ 0 < η ∧ η < ε₀ ∧
      IsCompact S ∧ S.Nonempty ∧ Convex ℝ S ∧ S ⊆ (Γ ∩ Metric.ball 0 ε₀) \ {0} ∧
      (∀ u ∈ S, η ≤ ⟪ξ, u⟫_ℝ) ∧ (∀ z ∈ Γ, c₀ * ‖z‖ ≤ ⟪ξ, z⟫_ℝ ∧ ⟪ξ, z⟫_ℝ ≤ ‖z‖) ∧
      (∀ z ∈ Γ, z ≠ 0 → 0 < ⟪ξ, z⟫_ℝ) ∧ (∀ z ∈ Γ, ⟪ξ, z⟫_ℝ = 1 → η • z ∈ S) := by
  have hΓc : IsConvexCone Γ := (isProperConvexCone_iff.1 hΓ).1
  obtain ⟨ξ, hξ_norm, hξ_pos⟩ := hΓ.exists_unit_inner_pos
  obtain ⟨hS₁_comp, hS₁_ne⟩ := hΓ.isCompact_hyperplane_inter hξ_pos
  obtain ⟨c₀, ⟨hc₀_pos, hc₀_lt1⟩, hc₀_bound⟩ := hΓ.exists_mul_norm_le_inner hξ_norm hξ_pos
  let η : ℝ := c₀ * ε₀ / 2; have hη_pos : 0 < η := by positivity
  refine ⟨ξ, c₀, η, (fun z : E ↦ η • z) '' (Γ ∩ {z | ⟪ξ, z⟫_ℝ = 1}),
    hξ_norm, hc₀_pos, hc₀_lt1, hη_pos, by dsimp only [η]; nlinarith,
    hS₁_comp.image (continuous_id.const_smul η), hS₁_ne.image _,
    ((isConvexCone_iff.1 hΓc).2.1.inter (convex_iff_forall_pos.2 fun x hx y hy a b _ _ hab ↦ by
      have hx' : ⟪ξ, x⟫_ℝ = 1 := hx; have hy' : ⟪ξ, y⟫_ℝ = 1 := hy
      change ⟪ξ, a • x + b • y⟫_ℝ = 1
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, hx', hy']
      linarith)).smul η,
    ?_, ?_, hc₀_bound, hξ_pos, fun z hzΓ hz1 ↦ ⟨z, ⟨hzΓ, hz1⟩, rfl⟩⟩
  · rintro _ ⟨z, ⟨hzΓ, hz1⟩, rfl⟩
    have hz1' : ⟪ξ, z⟫_ℝ = 1 := hz1; have hznorm : c₀ * ‖z‖ ≤ 1 := hz1' ▸ (hc₀_bound z hzΓ).1
    refine ⟨⟨(isConvexCone_iff.1 hΓc).2.2.2 z hzΓ η hη_pos, ?_⟩, fun h0 ↦ by
      have := congrArg (fun v ↦ ⟪ξ, v⟫_ℝ) h0
      simp [real_inner_smul_right, hz1', hη_pos.ne'] at this⟩
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg hη_pos.le,
      show η * ‖z‖ = (ε₀ / 2) * (c₀ * ‖z‖) by dsimp only [η]; ring]; nlinarith
  · rintro _ ⟨z, ⟨_, hz1⟩, rfl⟩
    have hz1' : ⟪ξ, z⟫_ℝ = 1 := hz1; rw [real_inner_smul_right, hz1', mul_one]

/-- Enlarging a proper convex cone `Γ` inside an open `(0, 1]`-star-shaped set `W` containing
`(Γ ∩ B_{ε₀}) \ {0}`. -/
private lemma exists_enlarged_properCone {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    {Γ W : Set E} (hΓ : IsProperConvexCone Γ) (hWo : IsOpen W)
    {ε₀ : ℝ} (hε₀ : 0 < ε₀) (hsub : (Γ ∩ Metric.ball 0 ε₀) \ {0} ⊆ W)
    (hstar : ∀ z ∈ W, ∀ t : ℝ, 0 < t → t ≤ 1 → t • z ∈ W) :
    ∃ (Γ' : Set E) (ε₁ : ℝ), IsProperConvexCone Γ' ∧ Γ \ {0} ⊆ interior Γ' ∧
      0 < ε₁ ∧ ε₁ ≤ ε₀ ∧ (Γ' ∩ Metric.ball 0 ε₁) \ {0} ⊆ W := by
  have hΓc : IsConvexCone Γ := (isProperConvexCone_iff.1 hΓ).1
  obtain ⟨ξ, _, η, S, hξ_norm, _, _, hη_pos, hη_lt, hS_comp, hS_ne, hS_conv,
    hS_sub, hS_inner, _, hξ_pos, hS_mem⟩ := exists_scaled_hyperplane_crossSection hΓ hε₀
  obtain ⟨δ₀, hδ₀_pos, hcthick⟩ := hS_comp.exists_cthickening_subset_open hWo (hS_sub.trans hsub)
  let δ : ℝ := min δ₀ (η / 2); have hδ_pos : 0 < δ := lt_min hδ₀_pos (half_pos hη_pos)
  let D : Set E := (fun p : E × E ↦ p.1 + p.2) '' (S ×ˢ Metric.closedBall 0 δ)
  have hD_sub_W : D ⊆ W := by
    rintro _ ⟨⟨w, v⟩, ⟨hw, hv⟩, rfl⟩
    exact hcthick (Metric.cthickening_mono (min_le_left δ₀ (η / 2)) S
      (Metric.mem_cthickening_of_dist_le (w + v) w δ S hw
        (by simpa [dist_eq_norm, Metric.mem_closedBall] using hv)))
  have hD_inner : ∀ u ∈ D, η / 2 ≤ ⟪ξ, u⟫_ℝ := by
    rintro _ ⟨⟨w, v⟩, ⟨hw, hv⟩, rfl⟩
    have hv_norm : ‖v‖ ≤ δ := by simpa [Metric.mem_closedBall, dist_zero_right] using hv
    have habs : |⟪ξ, v⟫_ℝ| ≤ δ :=
      (abs_real_inner_le_norm ξ v).trans (by rw [hξ_norm, one_mul]; exact hv_norm)
    have hδ_le : δ ≤ η / 2 := min_le_right _ _
    dsimp only; rw [inner_add_right]; linarith [hS_inner w hw, (abs_le.1 habs).1]
  let Γ' : Set E := {x : E | ∃ t : ℝ, 0 ≤ t ∧ ∃ u ∈ D, x = t • u}
  have hΓ'_sub_int : Γ \ {0} ⊆ interior Γ' := by
    rintro x ⟨hxΓ, hx0⟩
    have hξx : 0 < ⟪ξ, x⟫_ℝ := hξ_pos x hxΓ hx0
    let s : ℝ := ⟪ξ, x⟫_ℝ / η; have hs_pos : 0 < s := div_pos hξx hη_pos
    have hz_mem : η • ((⟪ξ, x⟫_ℝ)⁻¹ • x) ∈ S :=
      hS_mem _ ((isConvexCone_iff.1 hΓc).2.2.2 x hxΓ _ (inv_pos.2 hξx))
        (by rw [real_inner_smul_right, inv_mul_cancel₀ hξx.ne'])
    have hs_eq : s • (η • ((⟪ξ, x⟫_ℝ)⁻¹ • x)) = x := by
      dsimp only [s]; rw [smul_smul, smul_smul,
        show ⟪ξ, x⟫_ℝ / η * η * (⟪ξ, x⟫_ℝ)⁻¹ = 1 by field_simp [hη_pos.ne', hξx.ne'], one_smul]
    refine mem_interior_iff_mem_nhds.2
      (Metric.mem_nhds_iff.2 ⟨s * δ, mul_pos hs_pos hδ_pos, fun y hy ↦ ?_⟩)
    rw [Metric.mem_ball, dist_eq_norm] at hy
    refine ⟨s, hs_pos.le, η • ((⟪ξ, x⟫_ℝ)⁻¹ • x) + s⁻¹ • (y - x),
      ⟨(_, _), ⟨hz_mem, by
        rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
          Real.norm_of_nonneg (inv_pos.2 hs_pos).le]
        exact (inv_mul_le_iff₀ hs_pos).2 hy.le⟩, rfl⟩,
      by rw [smul_add, hs_eq, smul_inv_smul₀ hs_pos.ne']; abel⟩
  have hΓ'_closed : IsClosed Γ' := by
    rw [← closure_subset_iff_isClosed]; intro x hxcl
    let R : ℝ := ‖x‖ + 1
    suffices hxKR :
        x ∈ closure ((fun p : ℝ × E ↦ p.1 • p.2) '' (Set.Icc (0 : ℝ) (2 * R / η) ×ˢ D)) by
      have hcomp : IsCompact ((fun p : ℝ × E ↦ p.1 • p.2) '' (Set.Icc (0 : ℝ) (2 * R / η) ×ˢ D)) :=
        (isCompact_Icc.prod ((hS_comp.prod (isCompact_closedBall 0 δ)).image
          (continuous_fst.add continuous_snd))).image (continuous_fst.smul continuous_snd)
      rw [hcomp.isClosed.closure_eq] at hxKR
      obtain ⟨⟨t, u⟩, ⟨ht, hu⟩, rfl⟩ := hxKR
      exact ⟨t, ht.1, u, hu, rfl⟩
    rw [Metric.mem_closure_iff]; intro r hr
    obtain ⟨y, ⟨t, ht0, u, huD, rfl⟩, hyx⟩ :=
      Metric.mem_closure_iff.1 hxcl (min r 1) (lt_min hr zero_lt_one)
    have h1 : ‖x - t • u‖ < 1 := by simpa [dist_eq_norm] using hyx.trans_le (min_le_right _ _)
    have htri : ‖t • u‖ ≤ ‖x‖ + ‖x - t • u‖ := by
      simpa [sub_sub_cancel] using norm_sub_le x (x - t • u)
    have hu_norm : η / 2 ≤ ‖u‖ :=
      (hD_inner u huD).trans ((le_abs_self _).trans
        ((abs_real_inner_le_norm ξ u).trans_eq (by rw [hξ_norm, one_mul])))
    refine ⟨t • u, ⟨(t, u), ⟨⟨ht0, ?_⟩, huD⟩, rfl⟩, hyx.trans_le (min_le_left _ _)⟩
    rw [norm_smul, Real.norm_of_nonneg ht0] at htri; rw [le_div_iff₀ hη_pos]; dsimp only [R]
    nlinarith
  have hΓ'_conv : Convex ℝ Γ' := by
    rintro _ ⟨t₁, ht₁, u₁, hu₁, rfl⟩ _ ⟨t₂, ht₂, u₂, hu₂, rfl⟩ a b ha hb hab
    let s : ℝ := a * t₁ + b * t₂
    rcases (add_nonneg (mul_nonneg ha ht₁) (mul_nonneg hb ht₂) : 0 ≤ s).eq_or_lt with hs0 | hs_pos
    · have hat₁ : a * t₁ = 0 := by linarith [mul_nonneg ha ht₁, mul_nonneg hb ht₂]
      have hbt₂ : b * t₂ = 0 := by linarith [mul_nonneg ha ht₁, mul_nonneg hb ht₂]
      obtain ⟨u₀, hu₀⟩ := hS_ne
      exact ⟨0, le_rfl, u₀, ⟨(u₀, 0), ⟨hu₀, Metric.mem_closedBall_self hδ_pos.le⟩, add_zero u₀⟩,
        by rw [smul_smul, smul_smul, hat₁, hbt₂, zero_smul, zero_smul, add_zero, zero_smul]⟩
    · rcases hu₁ with ⟨⟨w₁, v₁⟩, ⟨hw₁, hv₁⟩, rfl⟩; rcases hu₂ with ⟨⟨w₂, v₂⟩, ⟨hw₂, hv₂⟩, rfl⟩
      have hsum : a * t₁ / s + b * t₂ / s = 1 := by rw [← add_div, div_self hs_pos.ne']
      refine ⟨s, hs_pos.le, (a * t₁ / s) • (w₁ + v₁) + (b * t₂ / s) • (w₂ + v₂),
        ⟨((a * t₁ / s) • w₁ + (b * t₂ / s) • w₂, (a * t₁ / s) • v₁ + (b * t₂ / s) • v₂),
          ⟨hS_conv hw₁ hw₂ (div_nonneg (mul_nonneg ha ht₁) hs_pos.le)
              (div_nonneg (mul_nonneg hb ht₂) hs_pos.le) hsum,
            (convex_closedBall 0 δ) hv₁ hv₂ (div_nonneg (mul_nonneg ha ht₁) hs_pos.le)
              (div_nonneg (mul_nonneg hb ht₂) hs_pos.le) hsum⟩, by dsimp only; module⟩,
        ?_⟩
      change a • (t₁ • (w₁ + v₁)) + b • (t₂ • (w₂ + v₂)) = _
      conv_rhs =>
        rw [smul_add, smul_smul, smul_smul,
          mul_div_cancel₀ _ hs_pos.ne', mul_div_cancel₀ _ hs_pos.ne']
      rw [smul_smul, smul_smul]
  obtain ⟨w₀, hw₀S⟩ := hS_ne; obtain ⟨⟨hw₀Γ, _⟩, hw₀_ne⟩ := hS_sub hw₀S
  have hw₀D : w₀ ∈ D := ⟨(w₀, 0), ⟨hw₀S, Metric.mem_closedBall_self hδ_pos.le⟩, add_zero _⟩
  refine ⟨Γ', η / 2, isProperConvexCone_iff.2 ⟨isConvexCone_iff.2 ⟨hΓ'_closed, hΓ'_conv,
    ⟨w₀, hΓ'_sub_int ⟨hw₀Γ, hw₀_ne⟩⟩,
    fun _ ⟨t, ht, u, hu, hxu⟩ r hr ↦
      ⟨r * t, mul_nonneg hr.le ht, u, hu, hxu ▸ (mul_smul r t u).symm⟩⟩,
    by
      ext x; simp only [mem_coneRidge_iff, Set.mem_singleton_iff]
      refine ⟨fun ⟨⟨t₁, ht₁, u₁, hu₁, hx₁⟩, ⟨t₂, ht₂, u₂, hu₂, hx₂⟩⟩ ↦ ?_,
        fun hx ↦ hx ▸ ⟨⟨0, le_rfl, w₀, hw₀D, (zero_smul ℝ _).symm⟩,
          by rw [neg_zero]; exact ⟨0, le_rfl, w₀, hw₀D, (zero_smul ℝ _).symm⟩⟩⟩
      have h1 : 0 ≤ ⟪ξ, x⟫_ℝ := by
        rw [hx₁, real_inner_smul_right]; exact mul_nonneg ht₁ (by linarith [hD_inner u₁ hu₁])
      have h2 : 0 ≤ ⟪ξ, -x⟫_ℝ := by
        rw [hx₂, real_inner_smul_right]; exact mul_nonneg ht₂ (by linarith [hD_inner u₂ hu₂])
      rw [inner_neg_right, neg_nonneg] at h2
      have h0 : ⟪ξ, x⟫_ℝ = 0 := le_antisymm h2 h1
      rw [hx₁, real_inner_smul_right] at h0
      rw [hx₁, (by nlinarith [hD_inner u₁ hu₁] : t₁ = 0), zero_smul]⟩,
    hΓ'_sub_int, half_pos hη_pos, (half_lt_self hη_pos).le.trans hη_lt.le, ?_⟩
  rintro x ⟨⟨⟨t, ht0, u, huD, rfl⟩, hx_ball⟩, hx_ne⟩
  have ht_pos : 0 < t := ht0.lt_of_ne' fun h0 ↦ hx_ne (by simp [h0])
  rw [Metric.mem_ball, dist_zero_right] at hx_ball
  have hξ_tu : t * (η / 2) ≤ ‖t • u‖ :=
    (mul_le_mul_of_nonneg_left (hD_inner u huD) ht_pos.le).trans
      ((real_inner_smul_right ξ u t).symm ▸ (le_abs_self _).trans
        ((abs_real_inner_le_norm ξ (t • u)).trans_eq (by rw [hξ_norm, one_mul])))
  exact hstar u (hD_sub_W huD) t ht_pos (by nlinarith)

private lemma isOpen_forall_mem_compact_toLp {d m : ℕ}
    {Ω : Set (ProdSpace d m)} (hΩo : IsOpen Ω) {K : Set (EuclideanSpace ℝ (Fin d))}
    (hK : IsCompact K) :
    IsOpen {z : EuclideanSpace ℝ (Fin m) | ∀ y ∈ K, WithLp.toLp 2 (y, z) ∈ Ω} := by
  rw [isOpen_iff_mem_nhds]
  intro z₀ hz₀
  obtain ⟨_, v, _, hvo, hKu, hz₀v, huv⟩ := generalized_tube_lemma hK isCompact_singleton
    (hΩo.preimage toProdSpace.continuous)
    (by rintro ⟨y, z⟩ ⟨hy, rfl⟩; exact hz₀ y hy)
  exact Filter.mem_of_superset (hvo.mem_nhds (hz₀v rfl)) fun z hz y hy ↦ huv ⟨hKu hy, hz⟩

private lemma transverse_star_mem {d m : ℕ} {Ω : Set (ProdSpace d m)} (hΩo : IsOpen Ω)
    (hΩc : Convex ℝ Ω) {U : Set (EuclideanSpace ℝ (Fin d))}
    (hfr : ∀ y ∈ U, WithLp.toLp 2 (y, (0 : EuclideanSpace ℝ (Fin m))) ∈ frontier Ω)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hKU : K ⊆ U)
    {z : EuclideanSpace ℝ (Fin m)} (hz : ∀ y ∈ K, WithLp.toLp 2 (y, z) ∈ Ω)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) : ∀ y ∈ K, WithLp.toLp 2 (y, t • z) ∈ Ω := by
  intro y hy
  rcases ht1.eq_or_lt with rfl | ht1_lt
  · simpa using hz y hy
  · have hcomb : WithLp.toLp 2 (y, t • z) =
        (1 - t) • WithLp.toLp 2 (y, (0 : EuclideanSpace ℝ (Fin m))) +
          t • WithLp.toLp 2 (y, z) :=
      WithLp.ofLp_injective 2 (Prod.ext (by simp [← add_smul]) (by simp))
    rw [hcomb]
    exact interior_subset (hΩc.combo_closure_interior_mem_interior
      (frontier_subset_closure (hfr y (hKU hy))) (hΩo.interior_eq.symm ▸ hz y hy)
      (sub_nonneg.2 ht1_lt.le) ht0 (by ring))

/-- Projection onto the first factor of `ProdSpace d m` is `1`-Lipschitz. -/
theorem prod_fst_dist_le {d m : ℕ}
    (q p : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m))) :
    dist q.fst p.fst ≤ dist q p := by
  rw [WithLp.prod_dist_eq_of_L2]
  exact (Real.sqrt_sq dist_nonneg).symm.trans_le
    (Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _)))

/-- Projection onto the second factor of `ProdSpace d m` is `1`-Lipschitz. -/
theorem prod_snd_dist_le {d m : ℕ}
    (q p : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m))) :
    dist q.snd p.snd ≤ dist q p := by
  rw [WithLp.prod_dist_eq_of_L2]
  exact (Real.sqrt_sq dist_nonneg).symm.trans_le
    (Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _)))

end ConeAndHomogeneity

/-! ### 2. Lemma 3.4: Two-Distances Equivalence on Proper Cones -/

section TwoDistances

/-- **Transverse two-distances equivalence near a flat boundary piece (Section 3.2, line 966).** -/
theorem exists_transverse_two_distances {d m : ℕ} (hm : 0 < m)
    {Ω : Set (WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m)))}
    (hΩ : IsBoundedConvexDomain Ω)
    {U : Set (EuclideanSpace ℝ (Fin d))} {Γ₀ : Set (EuclideanSpace ℝ (Fin m))}
    (hUo : IsOpen U) (h0U : (0 : EuclideanSpace ℝ (Fin d)) ∈ U) (hΓ₀ : IsProperConvexCone Γ₀)
    (hfr : ∀ y ∈ U, WithLp.toLp 2 (y, (0 : EuclideanSpace ℝ (Fin m))) ∈ frontier Ω)
    {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (hsub : ∀ y ∈ U, ∀ z ∈ Γ₀, 0 < ‖z‖ → ‖z‖ < ε₀ → WithLp.toLp 2 (y, z) ∈ Ω) :
    ∃ (U₀ : Set (EuclideanSpace ℝ (Fin d))) (c ε : ℝ),
      IsOpen U₀ ∧ Convex ℝ U₀ ∧ (0 : EuclideanSpace ℝ (Fin d)) ∈ U₀ ∧ U₀ ⊆ U ∧
      0 < c ∧ 0 < ε ∧ ε ≤ ε₀ ∧
      ∀ y ∈ U₀, ∀ z ∈ (Γ₀ ∩ Metric.ball 0 ε) \ {0},
        WithLp.toLp 2 (y, z) ∈ Ω ∧
        c * ‖z‖ ≤ Metric.infDist (WithLp.toLp 2 (y, z)) (frontier Ω) ∧
        Metric.infDist (WithLp.toLp 2 (y, z)) (frontier Ω) ≤ ‖z‖ := by
  obtain ⟨hΩo, hΩc, _⟩ := isConvexDomain_iff.1 (isBoundedConvexDomain_iff.1 hΩ).1
  have _ : Nontrivial (EuclideanSpace ℝ (Fin m)) := nontrivial_euclideanSpace_of_pos hm
  obtain ⟨R, hR_pos, hR_sub⟩ := Metric.mem_nhds_iff.1 (hUo.mem_nhds h0U)
  let r_U : ℝ := R / 3; have hr_U : 0 < r_U := by positivity
  have hKU_sub_U : Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (2 * r_U) ⊆ U :=
    (Metric.closedBall_subset_ball (by dsimp only [r_U]; linarith)).trans hR_sub
  obtain ⟨Γ₀', ε₁, hΓ₀', hΓ₀_sub_int, hε₁, hε₁_le, hΓ₀'_sub⟩ :=
    exists_enlarged_properCone hΓ₀
      (isOpen_forall_mem_compact_toLp hΩo (isCompact_closedBall 0 (2 * r_U))) hε₀
      (fun z ⟨⟨hzΓ, hzb⟩, hz0⟩ y hy ↦
        hsub y (hKU_sub_U hy) z hzΓ (norm_pos_iff.2 hz0) (by simpa [dist_zero_right] using hzb))
      (fun _ hz _ ht0 ht1 ↦ transverse_star_mem hΩo hΩc hfr hKU_sub_U hz ht0 ht1)
  have h0_fr' : (0 : EuclideanSpace ℝ (Fin m)) ∈ frontier Γ₀' :=
    zero_mem_frontier_of_properCone hΓ₀'
  obtain ⟨c, hc, hc_bound⟩ := exists_mul_norm_le_infDist_frontier_of_properCone hΓ₀
    (isProperConvexCone_iff.1 hΓ₀').1 hΓ₀_sub_int (fun huniv ↦ h0_fr'.2 (by simp [huniv]))
  let ε : ℝ := min (ε₁ / 2) r_U
  have hε_le_ε₀ : ε ≤ ε₀ := (min_le_left _ _).trans ((half_lt_self hε₁).le.trans hε₁_le)
  refine ⟨Metric.ball 0 r_U, c, ε, Metric.isOpen_ball, convex_ball 0 r_U,
    Metric.mem_ball_self hr_U, (Metric.ball_subset_closedBall.trans
      (Metric.closedBall_subset_closedBall (by linarith))).trans hKU_sub_U,
    hc, lt_min (half_pos hε₁) hr_U, hε_le_ε₀, fun y hy z ⟨⟨hzΓ, hzb⟩, hz0⟩ ↦ ?_⟩
  have hyU : y ∈ U := hKU_sub_U (Metric.ball_subset_closedBall
    (Metric.ball_subset_ball (by linarith : r_U ≤ 2 * r_U) hy))
  have hz_norm : ‖z‖ < ε := by simpa [Metric.mem_ball, dist_zero_right] using hzb
  refine ⟨hsub y hyU z hzΓ (norm_pos_iff.2 hz0) (hz_norm.trans_le hε_le_ε₀), ?_, ?_⟩
  · have hz_int : z ∈ interior Γ₀' := hΓ₀_sub_int ⟨hzΓ, hz0⟩
    let ρ : ℝ := Metric.infDist z (frontier Γ₀')
    have hρ_le_z : ρ ≤ ‖z‖ := by
      simpa [ρ, dist_zero_right] using Metric.infDist_le_dist_of_mem h0_fr'
    let p : ProdSpace d m := WithLp.toLp 2 (y, z)
    have hball_sub_Ω : Metric.ball p ρ ⊆ Ω := fun q hq ↦ by
      rw [Metric.mem_ball] at hq
      have hq_fst_dist : ‖q.fst - y‖ < ρ := (prod_fst_dist_le q p).trans_lt hq
      have hq_snd_dist : dist q.snd z < ρ := (prod_snd_dist_le q p).trans_lt hq
      have hy_norm : ‖y‖ < r_U := by simpa [Metric.mem_ball, dist_zero_right] using hy
      have hε_le_rU : ε ≤ r_U := min_le_right _ _
      have hε_le_half : ε ≤ ε₁ / 2 := min_le_left _ _
      have hq_snd_int :=
        ball_infDist_frontier_subset_interior hz_int (Metric.mem_ball.2 hq_snd_dist)
      rw [← (WithLp.ofLp_injective 2 (Prod.ext rfl rfl) : WithLp.toLp 2 (q.fst, q.snd) = q)]
      refine hΓ₀'_sub ⟨⟨interior_subset hq_snd_int, ?_⟩,
        ne_zero_of_mem_interior_properCone hΓ₀' hq_snd_int⟩ q.fst ?_
      · rw [Metric.mem_ball, dist_zero_right]; rw [dist_eq_norm] at hq_snd_dist
        simpa [add_sub_cancel] using (norm_add_le z (q.snd - z)).trans_lt (by linarith)
      · rw [Metric.mem_closedBall, dist_zero_right]
        simpa [add_sub_cancel] using (norm_add_le y (q.fst - y)).trans (by linarith)
    refine (hc_bound z hzΓ).trans
      ((Metric.le_infDist ⟨WithLp.toLp 2 (0, 0), hfr 0 h0U⟩).2 fun w hwfr ↦ ?_)
    by_contra! hlt; rw [dist_comm] at hlt; exact hwfr.2 (hΩo.interior_eq.symm ▸ hball_sub_Ω hlt)
  · calc Metric.infDist (WithLp.toLp 2 (y, z)) (frontier Ω)
        ≤ dist (WithLp.toLp 2 (y, z)) (WithLp.toLp 2 (y, 0)) :=
          Metric.infDist_le_dist_of_mem (hfr y hyU)
      _ = ‖z‖ := by
          rw [WithLp.prod_dist_eq_of_L2]
          simp [dist_self, dist_zero_right, Real.sqrt_sq (norm_nonneg z)]

/-- **Lemma 3.4: equivalence of `dist(·, frontier Ω)` and norm on
proper interior cones.** -/
theorem exists_two_distances_of_properCone {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {Ω Γ : Set E} (hΩ : IsBoundedConvexDomain Ω) (hΓ : IsProperConvexCone Γ)
    (h0 : (0 : E) ∈ frontier Ω) (hsub : ∃ ε₀ > 0, (Γ ∩ Metric.ball 0 ε₀) \ {0} ⊆ Ω) :
    ∃ c > 0, ∃ ε > 0, ((Γ ∩ Metric.ball 0 ε) \ {0} ⊆ Ω) ∧
      ∀ x ∈ (Γ ∩ Metric.ball 0 ε) \ {0},
        c * ‖x‖ ≤ Metric.infDist x (frontier Ω) ∧ Metric.infDist x (frontier Ω) ≤ ‖x‖ := by
  obtain ⟨ε₀, hε₀, hsub₀⟩ := hsub
  obtain ⟨m, Φ, e', hm, _, hΩ', hΓ', hfr', hsub', hΦ_eq, hz_mem⟩ :=
    exists_prodZero_transfer hΩ hΓ h0 hsub₀
  obtain ⟨_, c, ε, _, _, h0U₀, _, hc, hε, _, hbound⟩ :=
    exists_transverse_two_distances hm hΩ' isOpen_univ (Set.mem_univ 0) hΓ'
      (fun y _ ↦ hfr' y) hε₀ (fun y _ z hzΓ hz0 hzε ↦ hsub' y z hzΓ hz0 hzε)
  have hfr_eq : frontier (Φ '' Ω) = Φ '' frontier Ω := (Φ.toHomeomorph.image_frontier Ω).symm
  refine ⟨c, hc, ε, hε, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · obtain ⟨⟨p, hpΩ, hpx⟩, _⟩ := hbound 0 h0U₀ (e'.symm x) (hz_mem hx)
    rw [hΦ_eq] at hpx; exact (Φ.injective hpx) ▸ hpΩ
  · obtain ⟨_, h1, h2⟩ := hbound 0 h0U₀ (e'.symm x) (hz_mem hx)
    rw [hΦ_eq, e'.symm.norm_map, hfr_eq, Metric.infDist_image Φ.isometry] at h1 h2
    exact ⟨h1, h2⟩

end TwoDistances

/-! ### 3. Directional Derivatives: Propositions 3.1 and 3.7 -/

section DirectionalDerivatives

private lemma rightDirDerivOn_le_mul_inv_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} {u : E → ℝ} {p₀ v : E} (hu0 : u p₀ = 0)
    (hlow : ∃ L : ℝ, ∀ t : ℝ, 0 < t → p₀ + t • v ∈ S → L ≤ u (p₀ + t • v) / t)
    {lam : ℝ} (hlam : 0 < lam) (hmem : p₀ + lam⁻¹ • v ∈ S) :
    TauCeti.rightDirDerivOn u S p₀ v ≤ lam * u (p₀ + lam⁻¹ • v) := by
  obtain ⟨L, hL⟩ := hlow
  rw [TauCeti.rightDirDerivOn_def]
  refine csInf_le ⟨L, ?_⟩ ⟨lam⁻¹, ⟨inv_pos.2 hlam, hmem⟩, ?_⟩
  · rintro _ ⟨t, ⟨ht, hmt⟩, rfl⟩
    dsimp only; rw [hu0, sub_zero]; exact hL t ht hmt
  · dsimp only; rw [hu0, sub_zero, div_inv_eq_mul, mul_comm]

private lemma tendsto_mul_inv_smul_rightDirDerivOn {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {S : Set E} {u : E → ℝ} (hu : ConvexOn ℝ S u) {p₀ v : E}
    (hp₀ : p₀ ∈ S) (hu0 : u p₀ = 0) (hfwd : ∃ δ : ℝ, 0 < δ ∧ p₀ + δ • v ∈ S)
    (hlow : ∃ L : ℝ, ∀ t : ℝ, 0 < t → p₀ + t • v ∈ S → L ≤ u (p₀ + t • v) / t) :
    Filter.Tendsto (fun lam : ℝ ↦ lam * u (p₀ + lam⁻¹ • v)) Filter.atTop
      (𝓝 (TauCeti.rightDirDerivOn u S p₀ v)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ, hpδ⟩ := hfwd
  set A : Set ℝ := (fun t : ℝ ↦ (u (p₀ + t • v) - u p₀) / t) '' {t : ℝ | 0 < t ∧ p₀ + t • v ∈ S}
  have hA_ne : A.Nonempty := ⟨_, ⟨δ, ⟨hδ, hpδ⟩, rfl⟩⟩
  have hlt : sInf A < TauCeti.rightDirDerivOn u S p₀ v + ε := by
    rw [← TauCeti.rightDirDerivOn_def]; linarith
  obtain ⟨_, ⟨t₀, ⟨ht₀_pos, hpt₀⟩, rfl⟩, ht₀_lt⟩ := exists_lt_of_csInf_lt hA_ne hlt
  refine ⟨max 1 t₀⁻¹, fun lam hlam ↦ ?_⟩
  have hlam_pos : 0 < lam := lt_of_lt_of_le zero_lt_one ((le_max_left 1 t₀⁻¹).trans hlam)
  have hinv_le : lam⁻¹ ≤ t₀ :=
    (inv_le_comm₀ hlam_pos ht₀_pos).2 ((le_max_right 1 t₀⁻¹).trans hlam)
  have hmem : p₀ + lam⁻¹ • v ∈ S :=
    TauCeti.add_smul_mem_of_le hu.1 hp₀ (inv_pos.2 hlam_pos).le hinv_le ht₀_pos hpt₀
  have hge := rightDirDerivOn_le_mul_inv_smul hu0 hlow hlam_pos hmem
  have hmono := TauCeti.secant_mono_forward hu hp₀ (inv_pos.2 hlam_pos) hinv_le hpt₀
  have hsec : (u (p₀ + lam⁻¹ • v) - u p₀) / lam⁻¹ = lam * u (p₀ + lam⁻¹ • v) := by
    rw [hu0, sub_zero, div_inv_eq_mul, mul_comm]
  rw [hsec] at hmono
  rw [Real.dist_eq, abs_of_nonneg (by linarith)]
  linarith

private lemma radial_error_bounds_rightDirDerivOn {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {S : Set E} {u : E → ℝ} (hu : ConvexOn ℝ S u) {p₀ v : E}
    (hp₀ : p₀ ∈ S) (hu0 : u p₀ = 0)
    (hlow : ∃ L : ℝ, ∀ t : ℝ, 0 < t → p₀ + t • v ∈ S → L ≤ u (p₀ + t • v) / t)
    {lam : ℝ} (hlam : 0 < lam) (hmem : p₀ + lam⁻¹ • v ∈ S)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ lam * u (p₀ + lam⁻¹ • (t • v)) - TauCeti.rightDirDerivOn u S p₀ (t • v) ∧
      lam * u (p₀ + lam⁻¹ • (t • v)) - TauCeti.rightDirDerivOn u S p₀ (t • v) ≤
        lam * u (p₀ + lam⁻¹ • v) - TauCeti.rightDirDerivOn u S p₀ v := by
  have hv_ge := rightDirDerivOn_le_mul_inv_smul hu0 hlow hlam hmem
  rcases ht.1.eq_or_lt with rfl | ht_pos
  · simp [hu0, TauCeti.rightDirDerivOn_zero_right u hp₀]
    linarith
  · let μ : ℝ := lam / t
    have hμ_pos : 0 < μ := div_pos hlam ht_pos
    have hμ_inv : μ⁻¹ = t * lam⁻¹ := by dsimp only [μ]; rw [inv_div, div_eq_mul_inv]
    have hμ_inv_le : μ⁻¹ ≤ lam⁻¹ := by
      rw [hμ_inv]; exact mul_le_of_le_one_left (inv_pos.2 hlam).le ht.2
    have hmem_μ : p₀ + μ⁻¹ • v ∈ S :=
      TauCeti.add_smul_mem_of_le hu.1 hp₀ (inv_pos.2 hμ_pos).le hμ_inv_le (inv_pos.2 hlam) hmem
    have hμ_ge := rightDirDerivOn_le_mul_inv_smul hu0 hlow hμ_pos hmem_μ
    have hmono := TauCeti.secant_mono_forward hu hp₀ (inv_pos.2 hμ_pos) hμ_inv_le hmem
    simp only [hu0, sub_zero, div_inv_eq_mul] at hmono
    rw [mul_comm _ μ, mul_comm _ lam] at hmono
    have hscale_u : lam * u (p₀ + lam⁻¹ • (t • v)) = t * (μ * u (p₀ + μ⁻¹ • v)) := by
      have heq_pt : p₀ + lam⁻¹ • (t • v) = p₀ + μ⁻¹ • v := by
        rw [smul_smul, mul_comm, ← hμ_inv]
      rw [heq_pt, ← mul_assoc]
      have htμ : t * μ = lam := mul_div_cancel₀ lam ht_pos.ne'
      rw [htμ]
    rw [hscale_u, TauCeti.rightDirDerivOn_smul_of_nonneg u hp₀ v ht.1]
    refine ⟨?_, ?_⟩
    · nlinarith
    · have h1 : t * (μ * u (p₀ + μ⁻¹ • v)) - t * TauCeti.rightDirDerivOn u S p₀ v ≤
          t * (lam * u (p₀ + lam⁻¹ • v) - TauCeti.rightDirDerivOn u S p₀ v) := by
        nlinarith
      have h2 : t * (lam * u (p₀ + lam⁻¹ • v) - TauCeti.rightDirDerivOn u S p₀ v) ≤
          1 * (lam * u (p₀ + lam⁻¹ • v) - TauCeti.rightDirDerivOn u S p₀ v) :=
        mul_le_mul_of_nonneg_right ht.2 (by linarith)
      linarith

private lemma exists_compact_crossSection_decomp {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    {Γ K : Set E} (hΓ : IsProperConvexCone Γ) (hK : IsCompact K) (hKΓ : K ⊆ Γ) :
    ∃ S : Set E, IsCompact S ∧ S.Nonempty ∧ S ⊆ Γ \ {0} ∧
      ∀ x ∈ K, ∃ w ∈ S, ∃ t ∈ Set.Icc (0 : ℝ) 1, x = t • w := by
  have hΓc : IsConvexCone Γ := (isProperConvexCone_iff.1 hΓ).1
  obtain ⟨ξ, _, η₁, S₁, _, _, _, hη₁_pos, _, hS₁_comp, hS₁_ne, _, hS₁_sub, _,
    hc₀_bound, hξ_pos, hS₁_mem⟩ := exists_scaled_hyperplane_crossSection hΓ zero_lt_one
  obtain ⟨B, hB⟩ := hK.isBounded.subset_closedBall (0 : E)
  let R : ℝ := max 1 B
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left 1 B)
  let c : ℝ := R / η₁
  have hc_pos : 0 < c := div_pos hR_pos hη₁_pos
  refine ⟨(fun z : E ↦ c • z) '' S₁, hS₁_comp.image (continuous_id.const_smul c),
    hS₁_ne.image _, ?_, fun x hxK ↦ ?_⟩
  · rintro _ ⟨w, hw, rfl⟩
    obtain ⟨⟨hwΓ, _⟩, hw0⟩ := hS₁_sub hw
    exact ⟨(isConvexCone_iff.1 hΓc).2.2.2 w hwΓ c hc_pos, smul_ne_zero hc_pos.ne' hw0⟩
  · by_cases hx0 : x = 0
    · obtain ⟨w₀, hw₀⟩ := hS₁_ne.image (fun z : E ↦ c • z)
      exact ⟨w₀, hw₀, 0, ⟨le_rfl, zero_le_one⟩, by simp [hx0]⟩
    · have hξx : 0 < ⟪ξ, x⟫_ℝ := hξ_pos x (hKΓ hxK) hx0
      have hx_norm : ‖x‖ ≤ B := by simpa [Metric.mem_closedBall, dist_zero_right] using hB hxK
      have hξx_le : ⟪ξ, x⟫_ℝ ≤ R :=
        (hc₀_bound x (hKΓ hxK)).2.trans (hx_norm.trans (le_max_right 1 B))
      have hwS₁ : η₁ • ((⟪ξ, x⟫_ℝ)⁻¹ • x) ∈ S₁ :=
        hS₁_mem _ ((isConvexCone_iff.1 hΓc).2.2.2 x (hKΓ hxK) _ (inv_pos.2 hξx))
          (by rw [real_inner_smul_right, inv_mul_cancel₀ hξx.ne'])
      refine ⟨c • (η₁ • ((⟪ξ, x⟫_ℝ)⁻¹ • x)), ⟨_, hwS₁, rfl⟩, ⟪ξ, x⟫_ℝ / R,
        ⟨(div_pos hξx hR_pos).le, (div_le_one hR_pos).2 hξx_le⟩, ?_⟩
      rw [smul_smul, smul_smul, smul_smul]
      have h1 : ⟪ξ, x⟫_ℝ / R * c * η₁ * (⟪ξ, x⟫_ℝ)⁻¹ = 1 := by
        dsimp only [c]; field_simp [hR_pos.ne', hη₁_pos.ne', hξx.ne']
      rw [h1, one_smul]

/-- **Remark 3.2: domain expansion for compact subsets of `Γ`.** -/
theorem exists_lam_subset_scaled_ball_and_mem {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {Ω Γ K : Set E} (hΓ : IsConvexCone Γ) {ε : ℝ} (hε : 0 < ε)
    (hsub : (Γ ∩ Metric.ball 0 ε) \ {0} ⊆ Ω) (hK : IsCompact K) (hKΓ : K ⊆ Γ) :
    ∃ lam₀ : ℝ, 1 ≤ lam₀ ∧ ∀ lam ≥ lam₀,
      K ⊆ Γ ∩ Metric.ball 0 (lam * ε) ∧ ∀ x ∈ K, x ≠ 0 → lam⁻¹ • x ∈ Ω := by
  obtain ⟨B, hB⟩ := hK.isBounded.subset_closedBall (0 : E)
  refine ⟨max 1 ((max B 0 + 1) / ε), le_max_left _ _, fun lam hlam ↦ ?_⟩
  have hlam_pos : 0 < lam := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hlam)
  have hB_lt : max B 0 < lam * ε := by
    have : (max B 0 + 1) / ε ≤ lam := (le_max_right _ _).trans hlam
    rw [div_le_iff₀ hε] at this; linarith
  have hK_ball : K ⊆ Γ ∩ Metric.ball 0 (lam * ε) := fun x hx ↦
    ⟨hKΓ hx, by
      rw [Metric.mem_ball, dist_zero_right]
      have hxB : ‖x‖ ≤ B := by simpa [Metric.mem_closedBall, dist_zero_right] using hB hx
      exact (hxB.trans (le_max_left B 0)).trans_lt hB_lt⟩
  refine ⟨hK_ball, fun x hx hx0 ↦ ?_⟩
  obtain ⟨hxΓ, hxb⟩ := hK_ball hx
  rw [Metric.mem_ball, dist_zero_right] at hxb
  exact hsub ⟨⟨(isConvexCone_iff.1 hΓ).2.2.2 x hxΓ lam⁻¹ (inv_pos.2 hlam_pos), by
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_pos.2 hlam_pos).le]
    exact (inv_mul_lt_iff₀ hlam_pos).2 hxb⟩, smul_ne_zero (inv_ne_zero hlam_pos.ne') hx0⟩

/-- A boundary subgradient at `(0, 0)` of a function vanishing on `U × {0}` has zero tangential
component and hence yields a purely transverse linear lower bound on `closure Ω`. -/
theorem fst_eq_zero_of_mem_relSubdiff_zero {d m : ℕ}
    {Ω : Set (WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m)))}
    {u : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m)) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin d))}
    (hu_cont : ContinuousOn u (closure Ω))
    (hUo : IsOpen U) (h0U : (0 : EuclideanSpace ℝ (Fin d)) ∈ U)
    (hfr : ∀ y ∈ U, WithLp.toLp 2 (y, (0 : EuclideanSpace ℝ (Fin m))) ∈ frontier Ω)
    (hu_zero : ∀ y ∈ U, u (WithLp.toLp 2 (y, (0 : EuclideanSpace ℝ (Fin m)))) = 0)
    (hslope : HasFiniteSlope Ω u 0) :
    ∃ a : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m)),
      a.fst = 0 ∧ ∀ p ∈ closure Ω, ⟪a.snd, p.snd⟫_ℝ ≤ u p := by
  have h0_prod : (0 : ProdSpace d m) = WithLp.toLp 2 (0, 0) :=
    WithLp.ofLp_injective 2 (Prod.ext rfl rfl)
  have h0_cl : (0 : ProdSpace d m) ∈ closure Ω := h0_prod ▸ frontier_subset_closure (hfr 0 h0U)
  obtain ⟨a, ha_mem⟩ := hasFiniteSlope_iff.1 hslope
  have ha_cl : ∀ p ∈ closure Ω, ⟪a, p⟫_ℝ ≤ u p := fun p hp ↦ by
    simpa [h0_prod ▸ hu_zero 0 h0U] using
      (TauCeti.mem_relSubdiff_iff_forall_mem_closure hu_cont h0_cl).1 ha_mem p hp
  have ha_fst : a.fst = 0 := by
    obtain ⟨r, hr, hballU⟩ := Metric.mem_nhds_iff.1 (hUo.mem_nhds h0U)
    let t : ℝ := r / (2 * (‖a.fst‖ + 1))
    have ht_pos : 0 < t := by positivity
    have hy_mem : t • a.fst ∈ U := hballU (by
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg ht_pos.le]
      calc t * ‖a.fst‖ = (r / 2) * (‖a.fst‖ / (‖a.fst‖ + 1)) := by dsimp only [t]; field_simp
        _ ≤ (r / 2) * 1 := mul_le_mul_of_nonneg_left
            ((div_le_one (by positivity)).2 (by linarith)) (by positivity)
        _ < r := by linarith)
    have htest := ha_cl (WithLp.toLp 2 (t • a.fst, 0)) (frontier_subset_closure (hfr _ hy_mem))
    rw [hu_zero _ hy_mem, WithLp.prod_inner_apply] at htest
    change ⟪a.fst, t • a.fst⟫_ℝ + ⟪a.snd, 0⟫_ℝ ≤ 0 at htest
    rw [inner_zero_right, add_zero, real_inner_smul_right, real_inner_self_eq_norm_sq] at htest
    exact norm_le_zero_iff.1
      (by nlinarith [nonpos_of_mul_nonpos_right htest ht_pos, norm_nonneg a.fst])
  refine ⟨a, ha_fst, fun p hp ↦ ?_⟩
  have h := ha_cl p hp
  rw [WithLp.prod_inner_apply] at h
  change ⟪a.fst, p.fst⟫_ℝ + ⟪a.snd, p.snd⟫_ℝ ≤ u p at h
  rwa [ha_fst, inner_zero_left, zero_add] at h

/-- **Transverse domain expansion (Remark 3.2 for Proposition 3.7).** -/
theorem exists_lam_transverse_mem_of_isCompact {d m : ℕ}
    {Ω : Set (WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m)))}
    {U : Set (EuclideanSpace ℝ (Fin d))} {Γ₀ : Set (EuclideanSpace ℝ (Fin m))}
    {K : Set (WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m)))}
    (hΓ₀ : IsConvexCone Γ₀) {ε : ℝ} (hε : 0 < ε)
    (hsub : ∀ y ∈ U, ∀ z ∈ Γ₀, 0 < ‖z‖ → ‖z‖ < ε → WithLp.toLp 2 (y, z) ∈ Ω)
    (hK : IsCompact K) (hKU : K ⊆ {p | p.fst ∈ U ∧ p.snd ∈ Γ₀}) :
    ∃ lam₀ : ℝ, 1 ≤ lam₀ ∧ ∀ lam ≥ lam₀, ∀ p ∈ K,
      ‖p.snd‖ < lam * ε ∧ (p.snd ≠ 0 → WithLp.toLp 2 (p.fst, lam⁻¹ • p.snd) ∈ Ω) := by
  obtain ⟨B, hB⟩ := (hK.image (WithLp.sndL 2 ℝ _ _).continuous).isBounded.subset_closedBall
    (0 : EuclideanSpace ℝ (Fin m))
  refine ⟨max 1 ((max B 0 + 1) / ε), le_max_left _ _, fun lam hlam p hpK ↦ ?_⟩
  have hlam_pos : 0 < lam := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hlam)
  have hB_lt : max B 0 < lam * ε := by
    have : (max B 0 + 1) / ε ≤ lam := (le_max_right _ _).trans hlam
    rw [div_le_iff₀ hε] at this; linarith
  have hzB : ‖p.snd‖ ≤ B := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hB ⟨p, hpK, rfl⟩
  have hz_lt : ‖p.snd‖ < lam * ε := (hzB.trans (le_max_left B 0)).trans_lt hB_lt
  refine ⟨hz_lt, fun hz0 ↦ hsub p.fst (hKU hpK).1 (lam⁻¹ • p.snd)
    ((isConvexCone_iff.1 hΓ₀).2.2.2 p.snd (hKU hpK).2 _ (inv_pos.2 hlam_pos))
    (norm_pos_iff.2 (smul_ne_zero (inv_ne_zero hlam_pos.ne') hz0)) ?_⟩
  rw [norm_smul, Real.norm_of_nonneg (inv_pos.2 hlam_pos).le]
  exact (inv_mul_lt_iff₀ hlam_pos).2 hz_lt

private lemma toLp_prod_combo {d m : ℕ}
    (p₁ p₂ : ProdSpace d m) (a b c : ℝ) :
    WithLp.toLp 2 ((a • p₁ + b • p₂).fst, c • (a • p₁ + b • p₂).snd) =
      a • WithLp.toLp 2 (p₁.fst, c • p₁.snd) + b • WithLp.toLp 2 (p₂.fst, c • p₂.snd) :=
  WithLp.ofLp_injective 2 (Prod.ext (by simp) (by simp [smul_add, smul_smul, mul_comm]))

/-- **Proposition 3.7: directional derivatives transverse to a flat
boundary piece.** -/
theorem exists_posHomogeneous_tendstoUniformlyOn_general {d m : ℕ} (hm : 0 < m)
    {Ω : Set (WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m)))}
    {u : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m)) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin d))} {Γ₀ : Set (EuclideanSpace ℝ (Fin m))}
    (hΩ : IsBoundedConvexDomain Ω)
    (hu_conv : ConvexOn ℝ Ω u) (hu_cont : ContinuousOn u (closure Ω))
    (hΓ₀ : IsProperConvexCone Γ₀)
    (hUo : IsOpen U) (hUc : Convex ℝ U) (h0U : (0 : EuclideanSpace ℝ (Fin d)) ∈ U)
    (hfr : ∀ y ∈ U, WithLp.toLp 2 (y, (0 : EuclideanSpace ℝ (Fin m))) ∈ frontier Ω)
    (hsub : ∃ ε > 0, ∀ y ∈ U, ∀ z ∈ Γ₀, 0 < ‖z‖ → ‖z‖ < ε → WithLp.toLp 2 (y, z) ∈ Ω)
    (hu_zero : ∀ y ∈ U, u (WithLp.toLp 2 (y, (0 : EuclideanSpace ℝ (Fin m)))) = 0)
    (hslope : HasFiniteSlope Ω u 0) :
    ∃ h : EuclideanSpace ℝ (Fin m) → ℝ, ConvexOn ℝ Γ₀ h ∧ ContinuousOn h Γ₀ ∧
      (∀ z ∈ Γ₀, ∀ t : ℝ, 0 ≤ t → h (t • z) = t * h z) ∧
      ∀ K : Set (WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m))),
        IsCompact K → K ⊆ {p | p.fst ∈ U ∧ p.snd ∈ Γ₀} →
        TendstoUniformlyOn
          (fun (lam : ℝ) (p : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m))) ↦
            lam * u (WithLp.toLp 2 (p.fst, lam⁻¹ • p.snd)))
          (fun p ↦ h p.snd) Filter.atTop K := by
  obtain ⟨hΩdom, _⟩ := isBoundedConvexDomain_iff.1 hΩ
  obtain ⟨hΩo, hΩc, _⟩ := isConvexDomain_iff.1 hΩdom
  have _ : Nontrivial (EuclideanSpace ℝ (Fin m)) := nontrivial_euclideanSpace_of_pos hm
  obtain ⟨ε₀, hε₀, hsub₀⟩ := hsub
  have hΓ₀c : IsConvexCone Γ₀ := (isProperConvexCone_iff.1 hΓ₀).1
  have hu_cl : ConvexOn ℝ (closure Ω) u := hu_conv.closure_of_continuousOn hu_cont
  obtain ⟨a, _, ha_snd_cl⟩ :=
    fst_eq_zero_of_mem_relSubdiff_zero hu_cont hUo h0U hfr hu_zero hslope
  let uInf : ProdSpace d m → ℝ := fun p ↦
    TauCeti.rightDirDerivOn u (closure Ω) (WithLp.toLp 2 (p.fst, 0)) (WithLp.toLp 2 (0, p.snd))
  have hp_add_smul : ∀ (y : EuclideanSpace ℝ (Fin d)) (z : EuclideanSpace ℝ (Fin m)) (t : ℝ),
      WithLp.toLp 2 (y, (0 : EuclideanSpace ℝ (Fin m))) +
        t • WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin d)), z) = WithLp.toLp 2 (y, t • z) :=
    fun _ _ _ ↦ WithLp.ofLp_injective 2 (Prod.ext (by simp) (by simp))
  have hlow_yz : ∀ (y : EuclideanSpace ℝ (Fin d)) (z : EuclideanSpace ℝ (Fin m)),
      ∃ L : ℝ, ∀ t : ℝ, 0 < t →
        WithLp.toLp 2 (y, 0) + t • WithLp.toLp 2 (0, z) ∈ closure Ω →
        L ≤ u (WithLp.toLp 2 (y, 0) + t • WithLp.toLp 2 (0, z)) / t := fun y z ↦
    ⟨⟪a.snd, z⟫_ℝ, fun t ht hmt ↦ by
      rw [hp_add_smul] at hmt ⊢
      have h : ⟪a.snd, t • z⟫_ℝ ≤ u (WithLp.toLp 2 (y, t • z)) := ha_snd_cl _ hmt
      rw [real_inner_smul_right] at h; exact (le_div_iff₀ ht).2 (by linarith)⟩
  have hpt_cone : ∀ {U₁ : Set (EuclideanSpace ℝ (Fin d))} {Γ₁ : Set (EuclideanSpace ℝ (Fin m))}
      {ε₁ : ℝ}, U₁ ⊆ U → IsConvexCone Γ₁ → 0 < ε₁ →
      (∀ y ∈ U₁, ∀ z ∈ (Γ₁ ∩ Metric.ball 0 ε₁) \ {0}, WithLp.toLp 2 (y, z) ∈ Ω) →
      ∀ p : ProdSpace d m, p.fst ∈ U₁ → p.snd ∈ Γ₁ →
      Filter.Tendsto (fun lam : ℝ ↦ lam * u (WithLp.toLp 2 (p.fst, lam⁻¹ • p.snd)))
        Filter.atTop (𝓝 (uInf p)) := by
    intro U₁ Γ₁ ε₁ hU₁U hΓ₁ hε₁ hsub₁ p hpy hpz
    have hp₀_cl := frontier_subset_closure (hfr p.fst (hU₁U hpy))
    have hfwd : ∃ δ : ℝ, 0 < δ ∧
        WithLp.toLp 2 (p.fst, 0) + δ • WithLp.toLp 2 (0, p.snd) ∈ closure Ω := by
      by_cases hz0 : p.snd = 0
      · exact ⟨(1 : ℝ), zero_lt_one, by rw [hp_add_smul, hz0, smul_zero]; exact hp₀_cl⟩
      · have hz_pos : 0 < ‖p.snd‖ := norm_pos_iff.2 hz0
        let δ : ℝ := ε₁ / (2 * ‖p.snd‖); have hδ : 0 < δ := by positivity
        refine ⟨δ, hδ, hp_add_smul _ _ _ ▸ subset_closure
          (hsub₁ p.fst hpy (δ • p.snd) ⟨⟨(isConvexCone_iff.1 hΓ₁).2.2.2 p.snd hpz δ hδ, ?_⟩,
            smul_ne_zero hδ.ne' hz0⟩)⟩
        rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg hδ.le]
        have : δ * ‖p.snd‖ = ε₁ / 2 := by dsimp only [δ]; field_simp
        linarith
    simpa only [hp_add_smul] using tendsto_mul_inv_smul_rightDirDerivOn hu_cl hp₀_cl
      (hu_zero p.fst (hU₁U hpy)) hfwd (hlow_yz p.fst p.snd)
  have huInf_hom_z : ∀ y ∈ U, ∀ z ∈ Γ₀, ∀ t : ℝ, 0 ≤ t →
      uInf (WithLp.toLp 2 (y, t • z)) = t * uInf (WithLp.toLp 2 (y, z)) := fun y hy z _ t ht ↦ by
    have hsmul : WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin d)), t • z) =
        t • WithLp.toLp 2 (0, z) := WithLp.ofLp_injective 2 (Prod.ext (by simp) rfl)
    simp only [uInf, WithLp.toLp_fst, WithLp.toLp_snd, hsmul]
    exact TauCeti.rightDirDerivOn_smul_of_nonneg u (frontier_subset_closure (hfr y hy)) _ ht
  have hDom_conv : Convex ℝ {p : ProdSpace d m | p.fst ∈ U ∧ p.snd ∈ Γ₀} :=
    fun p₁ hp₁ p₂ hp₂ a b ha hb hab ↦
      ⟨hUc hp₁.1 hp₂.1 ha hb hab, (isConvexCone_iff.1 hΓ₀c).2.1 hp₁.2 hp₂.2 ha hb hab⟩
  have hsub₀' : ∀ y ∈ U, ∀ z ∈ (Γ₀ ∩ Metric.ball 0 ε₀) \ {0}, WithLp.toLp 2 (y, z) ∈ Ω :=
    fun y hy z ⟨⟨hzΓ, hzb⟩, hz0⟩ ↦
      hsub₀ y hy z hzΓ (norm_pos_iff.2 hz0) (by simpa [dist_zero_right] using hzb)
  have huInf_conv : ConvexOn ℝ {p : ProdSpace d m | p.fst ∈ U ∧ p.snd ∈ Γ₀} uInf := by
    refine ⟨hDom_conv, fun p₁ hp₁ p₂ hp₂ a b ha hb hab ↦ ?_⟩
    obtain ⟨lam₀, _, hlam₀⟩ := exists_lam_transverse_mem_of_isCompact hΓ₀c hε₀ hsub₀
      ({p₁, p₂} : Set (ProdSpace d m)).toFinite.isCompact (by rintro q (rfl | rfl) <;> assumption)
    have hp₁₂ := hDom_conv hp₁ hp₂ ha hb hab
    refine le_of_tendsto_of_tendsto (hpt_cone subset_rfl hΓ₀c hε₀ hsub₀' _ hp₁₂.1 hp₁₂.2)
      (((hpt_cone subset_rfl hΓ₀c hε₀ hsub₀' p₁ hp₁.1 hp₁.2).const_mul a).add
        ((hpt_cone subset_rfl hΓ₀c hε₀ hsub₀' p₂ hp₂.1 hp₂.2).const_mul b)) ?_
    filter_upwards [Filter.eventually_ge_atTop lam₀] with lam hlam
    have hmem_cl (q : ProdSpace d m) (hq : q ∈ ({p₁, p₂} : Set _)) (hqU : q.fst ∈ U) :
        WithLp.toLp 2 (q.fst, lam⁻¹ • q.snd) ∈ closure Ω := by
      by_cases hqz : q.snd = 0
      · rw [hqz, smul_zero]; exact frontier_subset_closure (hfr q.fst hqU)
      · exact subset_closure ((hlam₀ lam hlam q hq).2 hqz)
    rw [toLp_prod_combo]
    have hcv := hu_cl.2 (hmem_cl p₁ (by simp) hp₁.1) (hmem_cl p₂ (by simp) hp₂.1) ha hb hab
    simp only [smul_eq_mul] at hcv; nlinarith
  have hunif : ∀ K : Set (ProdSpace d m), IsCompact K → K ⊆ {p | p.fst ∈ U ∧ p.snd ∈ Γ₀} →
      TendstoUniformlyOn
        (fun (lam : ℝ) (p : ProdSpace d m) ↦ lam * u (WithLp.toLp 2 (p.fst, lam⁻¹ • p.snd)))
        uInf Filter.atTop K := by
    intro K hK hKU
    rcases K.eq_empty_or_nonempty with rfl | _
    · rw [Metric.tendstoUniformlyOn_iff]; intro _ _
      exact Filter.Eventually.of_forall fun _ _ hp ↦ (Set.notMem_empty _ hp).elim
    let K₁ := (WithLp.fstL 2 ℝ _ _) '' K
    have hK₁_comp : IsCompact K₁ := hK.image (WithLp.fstL 2 ℝ _ _).continuous
    obtain ⟨δ_U, hδ_U, hcthick_U⟩ := hK₁_comp.convexHull.exists_cthickening_subset_open hUo
      (hUc.convexHull_subset_iff.2 (by rintro _ ⟨p, hp, rfl⟩; exact (hKU hp).1))
    obtain ⟨Γ₀', ε₁, hΓ₀', hΓ₀_sub_int, hε₁, _, hΓ₀'_sub⟩ :=
      exists_enlarged_properCone hΓ₀ (isOpen_forall_mem_compact_toLp hΩo
        (Metric.isCompact_of_isClosed_isBounded Metric.isClosed_cthickening
          hK₁_comp.convexHull.isBounded.cthickening)) hε₀
        (fun z ⟨⟨hzΓ, hzb⟩, hz0⟩ y hy ↦
          hsub₀ y (hcthick_U hy) z hzΓ (norm_pos_iff.2 hz0) (by simpa [dist_zero_right] using hzb))
        (fun _ hz _ ht0 ht1 ↦ transverse_star_mem hΩo hΩc hfr hcthick_U hz ht0 ht1)
    have hΓ₀'c : IsConvexCone Γ₀' := (isProperConvexCone_iff.1 hΓ₀').1
    obtain ⟨S, hS_comp, _, hS_sub, hS_decomp⟩ := exists_compact_crossSection_decomp hΓ₀
      (hK.image (WithLp.sndL 2 ℝ _ _).continuous) (by rintro _ ⟨p, hp, rfl⟩; exact (hKU hp).2)
    obtain ⟨B_S, hB_S⟩ := hS_comp.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin m))
    let B : ℝ := max 1 (B_S + 1)
    let V : Set (ProdSpace d m) :=
      {p | p.fst ∈ Metric.thickening δ_U (convexHull ℝ K₁) ∧ p.snd ∈ interior Γ₀' ∧ ‖p.snd‖ < B}
    let K_sec : Set (ProdSpace d m) := toProdSpace '' (K₁ ×ˢ S)
    have hKsec_V : K_sec ⊆ V := by
      rintro _ ⟨⟨y, w⟩, ⟨hy, hw⟩, rfl⟩
      have hwB : ‖w‖ ≤ B_S := by simpa [Metric.mem_closedBall, dist_zero_right] using hB_S hw
      exact ⟨(subset_convexHull ℝ K₁).trans (Metric.self_subset_thickening hδ_U _) hy,
        hΓ₀_sub_int (hS_sub hw), (hwB.trans_lt (by linarith)).trans_le (le_max_right 1 (B_S + 1))⟩
    have hV_mem_ev : ∀ᶠ lam : ℝ in Filter.atTop,
        0 < lam ∧ ∀ p ∈ V, WithLp.toLp 2 (p.fst, lam⁻¹ • p.snd) ∈ Ω := by
      filter_upwards [Filter.eventually_ge_atTop (max 1 ((B + 1) / ε₁))] with lam hlam
      have hlam_pos : 0 < lam := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hlam)
      refine ⟨hlam_pos, fun p ⟨hpy, hpz_int, hpz_B⟩ ↦ hΓ₀'_sub
        ⟨⟨(isConvexCone_iff.1 hΓ₀'c).2.2.2 p.snd (interior_subset hpz_int) _ (inv_pos.2 hlam_pos),
          by rw [Metric.mem_ball, dist_zero_right, norm_smul,
               Real.norm_of_nonneg (inv_pos.2 hlam_pos).le, inv_mul_lt_iff₀ hlam_pos]
             have : (B + 1) / ε₁ ≤ lam := (le_max_right _ _).trans hlam
             rw [div_le_iff₀ hε₁] at this; linarith⟩,
         smul_ne_zero (inv_ne_zero hlam_pos.ne') (ne_zero_of_mem_interior_properCone hΓ₀' hpz_int)⟩
        p.fst (Metric.thickening_subset_cthickening δ_U _ hpy)⟩
    have hunif_sec := Convex.tendstoUniformlyOn_of_tendsto
      ((Metric.isOpen_thickening.preimage (WithLp.fstL 2 ℝ _ _).continuous).inter
        ((isOpen_interior.preimage (WithLp.sndL 2 ℝ _ _).continuous).inter
          (isOpen_lt (WithLp.sndL 2 ℝ _ _).continuous.norm continuous_const)))
      ((hK₁_comp.prod hS_comp).image toProdSpace.continuous) hKsec_V
      (hV_mem_ev.mono fun lam ⟨_, hV_mem⟩ ↦
        ⟨fun p₁ hp₁ p₂ hp₂ a b ha hb hab ↦
          ⟨((convex_convexHull ℝ K₁).thickening δ_U) hp₁.1 hp₂.1 ha hb hab,
            (isConvexCone_iff.1 hΓ₀'c).2.1.interior hp₁.2.1 hp₂.2.1 ha hb hab, by
              simpa [dist_zero_right] using (convex_ball (0 : EuclideanSpace ℝ (Fin m)) B)
                (by simpa [dist_zero_right] using hp₁.2.2)
                (by simpa [dist_zero_right] using hp₂.2.2) ha hb hab⟩,
         fun p₁ hp₁ p₂ hp₂ a b ha hb hab ↦ by
           rw [toLp_prod_combo]
           have hcv := hu_conv.2 (hV_mem p₁ hp₁) (hV_mem p₂ hp₂) ha hb hab
           simp only [smul_eq_mul] at hcv ⊢; nlinarith⟩)
      fun p hp ↦ hpt_cone ((Metric.thickening_subset_cthickening δ_U _).trans hcthick_U)
        hΓ₀'c hε₁ (fun y hy z hz ↦ hΓ₀'_sub hz y (Metric.thickening_subset_cthickening δ_U _ hy))
        p hp.1 (interior_subset hp.2.1)
    rw [Metric.tendstoUniformlyOn_iff] at hunif_sec ⊢
    intro ε_u hε_u
    filter_upwards [hunif_sec ε_u hε_u, hV_mem_ev] with lam hsec_lt ⟨hlam_pos, hV_mem⟩ p hpK
    obtain ⟨w, hwS, t, ht, hpz_eq⟩ := hS_decomp p.snd ⟨p, hpK, rfl⟩
    let q : ProdSpace d m := WithLp.toLp 2 (p.fst, w)
    have hq_sec : q ∈ K_sec := ⟨(p.fst, w), ⟨⟨p, hpK, rfl⟩, hwS⟩, rfl⟩
    obtain ⟨h0_le, htw_le⟩ := radial_error_bounds_rightDirDerivOn hu_cl
      (frontier_subset_closure (hfr p.fst (hKU hpK).1)) (hu_zero p.fst (hKU hpK).1)
      (hlow_yz p.fst w) hlam_pos
      (hp_add_smul _ _ _ ▸ subset_closure (hV_mem q (hKsec_V hq_sec))) ht
    have htw_smul : t • WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin d)), w) =
        WithLp.toLp 2 (0, p.snd) := WithLp.ofLp_injective 2 (Prod.ext (by simp) hpz_eq.symm)
    rw [htw_smul, hp_add_smul] at h0_le htw_le
    rw [hp_add_smul] at htw_le
    have hq_dist := hsec_lt q hq_sec; rw [Real.dist_eq, abs_sub_comm] at hq_dist
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg h0_le]
    exact htw_le.trans_lt ((le_abs_self _).trans_lt hq_dist)
  have huInf_cont : ContinuousOn uInf {p : ProdSpace d m | p.fst ∈ U ∧ p.snd ∈ Γ₀} := by
    rintro p₀ ⟨hp₀y, hp₀z⟩
    obtain ⟨r_y, hr_y, hr_yU⟩ := Metric.mem_nhds_iff.1 (hUo.mem_nhds hp₀y)
    let K₀ : Set (ProdSpace d m) :=
      toProdSpace '' (Metric.closedBall p₀.fst (r_y / 2) ×ˢ (Γ₀ ∩ Metric.closedBall p₀.snd 1))
    have hK₀_comp : IsCompact K₀ :=
      ((isCompact_closedBall p₀.fst (r_y / 2)).prod
        (Metric.isCompact_of_isClosed_isBounded
          ((isConvexCone_iff.1 hΓ₀c).1.inter Metric.isClosed_closedBall)
          (Metric.isBounded_closedBall.subset Set.inter_subset_right))).image toProdSpace.continuous
    have hK₀_sub : K₀ ⊆ {p : ProdSpace d m | p.fst ∈ U ∧ p.snd ∈ Γ₀} := by
      rintro _ ⟨⟨y, z⟩, ⟨hy, hz, _⟩, rfl⟩
      exact ⟨hr_yU (Metric.closedBall_subset_ball (half_lt_self hr_y) hy), hz⟩
    obtain ⟨lam₀, _, hlam₀⟩ :=
      exists_lam_transverse_mem_of_isCompact hΓ₀c hε₀ hsub₀ hK₀_comp hK₀_sub
    exact ((hunif K₀ hK₀_comp hK₀_sub).continuousOn
      ((Filter.eventually_ge_atTop lam₀).mono fun lam hlam ↦ continuousOn_const.mul
        (hu_cont.comp (toProdSpace.continuous.comp ((WithLp.fstL 2 ℝ _ _).continuous.prodMk
          ((WithLp.sndL 2 ℝ _ _).continuous.const_smul lam⁻¹))).continuousOn fun p hp ↦ by
          change WithLp.toLp 2 (p.fst, lam⁻¹ • p.snd) ∈ closure Ω
          by_cases hpz0 : p.snd = 0
          · rw [hpz0, smul_zero]; exact frontier_subset_closure (hfr p.fst (hK₀_sub hp).1)
          · exact subset_closure ((hlam₀ lam hlam p hp).2 hpz0))).frequently p₀
      ⟨(p₀.fst, p₀.snd), ⟨Metric.mem_closedBall_self (half_pos hr_y).le,
        ⟨hp₀z, Metric.mem_closedBall_self zero_le_one⟩⟩,
        WithLp.ofLp_injective 2 (Prod.ext rfl rfl)⟩).mono_of_mem_nhdsWithin
      (Filter.mem_of_superset (Filter.inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds
        (Filter.inter_mem ((WithLp.fstL 2 ℝ _ _).continuous.continuousAt.preimage_mem_nhds
            (Metric.closedBall_mem_nhds p₀.fst (half_pos hr_y)))
          ((WithLp.sndL 2 ℝ _ _).continuous.continuousAt.preimage_mem_nhds
            (Metric.closedBall_mem_nhds p₀.snd zero_lt_one)))))
        fun q ⟨⟨_, hqz⟩, hqy_b, hqz_b⟩ ↦
          ⟨(q.fst, q.snd), ⟨hqy_b, ⟨hqz, hqz_b⟩⟩, WithLp.ofLp_injective 2 (Prod.ext rfl rfl)⟩)
  have hle_indep : ∀ y₁ ∈ U, ∀ y₂ ∈ U, ∀ z ∈ Γ₀,
      uInf (WithLp.toLp 2 (y₁, z)) ≤ uInf (WithLp.toLp 2 (y₂, z)) := by
    intro y₁ hy₁ y₂ hy₂ z hz
    let γ : ℝ → ProdSpace d m := fun t ↦ WithLp.toLp 2 ((1 - t) • y₁ + t • y₂, z)
    have hγ_cont : Continuous γ :=
      toProdSpace.continuous.comp ((((continuous_const.sub continuous_id).smul
        continuous_const).add (continuous_id.smul continuous_const)).prodMk continuous_const)
    have hγ0 : γ 0 = WithLp.toLp 2 (y₁, z) := by simp [γ]
    have hγ_tendsto : Tendsto γ (𝓝[>] 0) (𝓝[{p : ProdSpace d m | p.fst ∈ U ∧ p.snd ∈ Γ₀}]
        (WithLp.toLp 2 (y₁, z))) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within γ
        (hγ0 ▸ hγ_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
        (Filter.mem_of_superset (Ioo_mem_nhdsGT zero_lt_one) fun t ht ↦
          ⟨hUc hy₁ hy₂ (sub_nonneg.2 ht.2.le) ht.1.le (by ring), hz⟩)
    refine le_of_tendsto ((huInf_cont (WithLp.toLp 2 (y₁, z)) ⟨hy₁, hz⟩).tendsto.comp hγ_tendsto) ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    have hcomb : (1 - t) • WithLp.toLp 2 (y₁, (0 : EuclideanSpace ℝ (Fin m))) +
        t • WithLp.toLp 2 (y₂, z) = WithLp.toLp 2 ((1 - t) • y₁ + t • y₂, t • z) :=
      WithLp.ofLp_injective 2 (Prod.ext (by simp) (by simp))
    have hcv := huInf_conv.2 (x := WithLp.toLp 2 (y₁, 0)) ⟨hy₁, hΓ₀c.zero_mem⟩
      (y := WithLp.toLp 2 (y₂, z)) ⟨hy₂, hz⟩ (sub_nonneg.2 ht.2.le) ht.1.le (by ring)
    rw [hcomb, huInf_hom_z _ (hUc hy₁ hy₂ (sub_nonneg.2 ht.2.le) ht.1.le (by ring)) z hz t ht.1.le]
      at hcv
    have hu0_y₁ : uInf (WithLp.toLp 2 (y₁, 0)) = 0 := by
      simpa using huInf_hom_z y₁ hy₁ 0 hΓ₀c.zero_mem 0 le_rfl
    simp only [smul_eq_mul, hu0_y₁, mul_zero, zero_add] at hcv
    exact le_of_mul_le_mul_left hcv ht.1
  refine ⟨fun z ↦ uInf (WithLp.toLp 2 (0, z)),
    ⟨(isConvexCone_iff.1 hΓ₀c).2.1, fun z₁ hz₁ z₂ hz₂ a b ha hb hab ↦ ?_⟩,
    huInf_cont.comp
      (toProdSpace.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
      (fun z hz ↦ ⟨h0U, hz⟩),
    fun z hz t ht ↦ huInf_hom_z 0 h0U z hz t ht,
    fun K hK hKU ↦ (hunif K hK hKU).congr_right fun p hp ↦ ?_⟩
  · have hcomb : WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin d)), a • z₁ + b • z₂) =
        a • WithLp.toLp 2 (0, z₁) + b • WithLp.toLp 2 (0, z₂) :=
      WithLp.ofLp_injective 2 (Prod.ext (by simp) (by simp))
    dsimp only; rw [hcomb]
    exact huInf_conv.2 (x := WithLp.toLp 2 (0, z₁)) ⟨h0U, hz₁⟩
      (y := WithLp.toLp 2 (0, z₂)) ⟨h0U, hz₂⟩ ha hb hab
  · have hp_eq : p = WithLp.toLp 2 (p.fst, p.snd) := WithLp.ofLp_injective 2 (Prod.ext rfl rfl)
    conv_lhs => rw [hp_eq]
    exact le_antisymm (hle_indep p.fst (hKU hp).1 0 h0U p.snd (hKU hp).2)
      (hle_indep 0 h0U p.fst (hKU hp).1 p.snd (hKU hp).2)

/-- **Proposition 3.1: directional derivatives at a boundary point.** -/
theorem exists_posHomogeneous_tendstoUniformlyOn_d0 {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {Ω Γ : Set E} {u : E → ℝ} (hΩ : IsBoundedConvexDomain Ω)
    (hu_conv : ConvexOn ℝ Ω u) (hu_cont : ContinuousOn u (closure Ω))
    (hΓ : IsProperConvexCone Γ) (h0 : (0 : E) ∈ frontier Ω)
    (hsub : ∃ ε > 0, (Γ ∩ Metric.ball 0 ε) \ {0} ⊆ Ω)
    (hu0 : u 0 = 0) (hslope : HasFiniteSlope Ω u 0) :
    ∃ uInf : E → ℝ, ConvexOn ℝ Γ uInf ∧ ContinuousOn uInf Γ ∧
      (∀ x ∈ Γ, ∀ t : ℝ, 0 ≤ t → uInf (t • x) = t * uInf x) ∧
      ∀ K : Set E, IsCompact K → K ⊆ Γ →
        TendstoUniformlyOn (fun (lam : ℝ) (x : E) ↦ lam * u (lam⁻¹ • x))
          uInf Filter.atTop K := by
  obtain ⟨ε₀, hε₀, hsub₀⟩ := hsub
  obtain ⟨m, Φ, e', hm, hΦ0, hΩ', hΓ', hfr', hsub', hΦ_eq, _⟩ :=
    exists_prodZero_transfer hΩ hΓ h0 hsub₀
  have hΦsymm0 : Φ.symm 0 = 0 := Φ.symm_apply_eq.2 hΦ0.symm
  obtain ⟨h, hh_conv, hh_cont, hh_hom, hunif⟩ :=
    exists_posHomogeneous_tendstoUniformlyOn_general hm hΩ'
      (convexOn_image_affineIsometryEquiv Φ hu_conv)
      (continuousOn_image_closure_affineIsometryEquiv Φ hu_cont)
      hΓ' isOpen_univ convex_univ (Set.mem_univ 0)
      (fun y _ ↦ hfr' y) ⟨ε₀, hε₀, fun y _ z hzΓ hz0 hzε ↦ hsub' y z hzΓ hz0 hzε⟩
      (fun y _ ↦ by
        have h0_eq : WithLp.toLp 2 (y, (0 : EuclideanSpace ℝ (Fin m))) = 0 :=
          WithLp.ofLp_injective 2 (Prod.ext (Subsingleton.elim _ _) rfl)
        rw [Function.comp_apply, h0_eq, hΦsymm0, hu0])
      (by simpa [hΦ0] using (hasFiniteSlope_comp_affineIsometryEquiv Φ Ω u 0).2 hslope)
  have hpre_eq : e'.symm ⁻¹' (e' ⁻¹' Γ) = Γ := by
    ext x; simp only [Set.mem_preimage, e'.apply_symm_apply]
  refine ⟨h ∘ e'.symm, hpre_eq ▸ hh_conv.comp_linearMap e'.symm.toLinearMap,
    hh_cont.comp e'.symm.continuous.continuousOn (fun x hx ↦ by
      rw [Set.mem_preimage, e'.apply_symm_apply]; exact hx),
    fun x hx t ht ↦ by
      simp only [Function.comp_apply, map_smul]
      exact hh_hom (e'.symm x) (by rw [Set.mem_preimage, e'.apply_symm_apply]; exact hx) t ht,
    fun K hK hKΓ ↦ ?_⟩
  have hu := hunif (Φ '' K) (hK.image Φ.continuous) (by
    rintro _ ⟨x, hx, rfl⟩
    have hsnd : (Φ x).snd = e'.symm x := by rw [← hΦ_eq x]; rfl
    exact ⟨Set.mem_univ _, by rw [Set.mem_preimage, hsnd, e'.apply_symm_apply]; exact hKΓ hx⟩)
  rw [Metric.tendstoUniformlyOn_iff] at hu ⊢
  intro ε_u hε_u
  filter_upwards [hu ε_u hε_u] with lam hlam x hx
  have hsnd : (Φ x).snd = e'.symm x := by rw [← hΦ_eq x]; rfl
  have hpt_eq : WithLp.toLp 2 ((Φ x).fst, lam⁻¹ • (Φ x).snd) = Φ (lam⁻¹ • x) := by
    rw [Subsingleton.elim (Φ x).fst 0, hsnd, ← map_smul e'.symm, hΦ_eq]
  have hval_eq : (u ∘ Φ.symm) (WithLp.toLp 2 ((Φ x).fst, lam⁻¹ • (Φ x).snd)) = u (lam⁻¹ • x) := by
    rw [hpt_eq]; simp [Function.comp_apply]
  have h1 := hlam (Φ x) ⟨x, hx, rfl⟩
  rw [hval_eq, hsnd] at h1
  exact h1

end DirectionalDerivatives

end Papers.arxiv_2610_12165
end
