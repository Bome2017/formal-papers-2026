module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jie Shen, Zuodong Wang, "Two nodally
   bound-preserving and mass-conservative discontinuous Galerkin methods for reaction-diffusion
   problems", arXiv:2611.13588 (v1), https://arxiv.org/abs/2611.13588v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2611_13588.WeakSolutionCellIBP

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import TauCeti.Geometry.Euclidean.Volume.Measure
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Weak-Solution Interior Flux Continuity and Neumann Flux Consistency

Derives interior normal-flux continuity (`interior_flux_jump_ae_eq_zero_of_isWeakSolution`) and
Neumann boundary flux consistency (`neumann_flux_ae_eq_of_isWeakSolution`) for $H^2(\mathcal{T}_h)$
weak solutions on conforming face-to-face simplicial meshes, under standard Lean axioms.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2611_13588

open Bornology Filter Function MeasureTheory Metric Set TopologicalSpace
open FiniteElement
open scoped ContDiff ENNReal Gradient RealInnerProductSpace Topology

local notation "Euc[" d "]" => EuclideanSpace ℝ (Fin d)
local notation "MeshSimplex[" d "]" => Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d

section WeakSolutionConsistency

variable {d : ℕ} [NeZero d]

/-- Lift a smooth compactly supported `(d - 1)`-dimensional test function `ψ_H` on the facet
hyperplane `(ℝ ∙ ν)ᗮ` into a smooth compactly supported `d`-dimensional test function supported in
`Metric.ball x₀ δ` that agrees with `ψ_H` on `simplexFace T i`. -/
private lemma exists_hyperplane_testFun_lift (T : MeshSimplex[d]) (i : Fin (d + 1))
    {x₀ : Euc[d]} {δ : ℝ} (hδ : 0 < δ)
    (ψ_H : (ℝ ∙ simplexOutwardNormal T i)ᗮ → ℝ)
    (hψH_diff : ContDiff ℝ ∞ ψ_H)
    (y₀ : (ℝ ∙ simplexOutwardNormal T i)ᗮ)
    (hy₀ : simplexFacetThreshold T i • simplexOutwardNormal T i + (y₀ : Euc[d]) = x₀)
    (hψH_sub : tsupport ψ_H ⊆ Metric.ball y₀ (δ / 2)) :
    ∃ ψ : Euc[d] → ℝ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧
      tsupport ψ ⊆ Metric.ball x₀ δ ∧
      (∀ y : (ℝ ∙ simplexOutwardNormal T i)ᗮ,
        ψ (simplexFacetThreshold T i • simplexOutwardNormal T i + (y : Euc[d])) = ψ_H y) := by
  let ν := simplexOutwardNormal T i
  let c := simplexFacetThreshold T i
  let H := (ℝ ∙ ν)ᗮ
  have hν : ‖ν‖ = 1 := norm_simplexOutwardNormal T i
  let π : Euc[d] →L[ℝ] H :=
    { toFun := fun z ↦ ⟨z - ⟪z, ν⟫ • ν, by
        rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right,
          real_inner_smul_right, real_inner_self_eq_norm_sq, hν, one_pow, mul_one,
          real_inner_comm z ν, sub_self]⟩
      map_add' := fun z₁ z₂ ↦ by
        ext1; simp only [Submodule.coe_add, inner_add_left, add_smul]; abel
      map_smul' := fun r z ↦ by
        ext1; simp only [SetLike.val_smul, real_inner_smul_left, smul_sub, smul_smul]; rfl
      cont := LinearMap.continuous_of_finiteDimensional
        ({ toFun := fun z ↦ ⟨z - ⟪z, ν⟫ • ν, by
            rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right,
              real_inner_smul_right, real_inner_self_eq_norm_sq, hν, one_pow, mul_one,
              real_inner_comm z ν, sub_self]⟩
           map_add' := fun z₁ z₂ ↦ by
             ext1; simp only [Submodule.coe_add, inner_add_left, add_smul]; abel
           map_smul' := fun r z ↦ by
             ext1; simp only [SetLike.val_smul, real_inner_smul_left, smul_sub, smul_smul]; rfl } :
          Euc[d] →ₗ[ℝ] H) }
  obtain ⟨χ, hχ_sub, _, hχ_diff, _, hχ_0⟩ :=
    exists_contDiff_tsupport_subset (s := Metric.ball (0 : ℝ) (δ / 2)) (x := (0 : ℝ)) (n := ⊤)
      (Metric.ball_mem_nhds 0 (half_pos hδ))
  change ContDiff ℝ ∞ χ at hχ_diff
  let ψ : Euc[d] → ℝ := fun x ↦ ψ_H (π (x - c • ν)) * χ (⟪ν, x⟫ - c)
  have hx₀_ip : ⟪ν, x₀⟫ = c := by
    rw [← hy₀, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hν,
      real_inner_comm, Submodule.mem_orthogonal_singleton_iff_inner_left.mp y₀.2]
    ring
  have hψ_diff : ContDiff ℝ ∞ ψ :=
    (hψH_diff.comp (π.contDiff.comp (contDiff_id.sub contDiff_const))).mul
      (hχ_diff.comp ((innerSL ℝ ν).contDiff.sub contDiff_const))
  have hnorm_sq : ∀ x : Euc[d], ‖x - x₀‖ ^ 2 = ‖π (x - c • ν) - y₀‖ ^ 2 + (⟪ν, x⟫ - c) ^ 2 := by
    intro x
    have hdecomp : x - x₀ = ((π (x - c • ν) - y₀ : H) : Euc[d]) + (⟪ν, x⟫ - c) • ν := by
      have hx_ip : ⟪x - c • ν, ν⟫ = ⟪ν, x⟫ - c := by
        rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hν,
          real_inner_comm ν x]; ring
      change x - x₀ = (x - c • ν - ⟪x - c • ν, ν⟫ • ν - (y₀ : Euc[d])) + (⟪ν, x⟫ - c) • ν
      rw [hx_ip, ← hy₀]; abel
    have horth : ⟪((π (x - c • ν) - y₀ : H) : Euc[d]), (⟪ν, x⟫ - c) • ν⟫ = 0 := by
      rw [real_inner_smul_right, Submodule.mem_orthogonal_singleton_iff_inner_left.mp
        (π (x - c • ν) - y₀).2, mul_zero]
    calc ‖x - x₀‖ ^ 2 = ‖((π (x - c • ν) - y₀ : H) : Euc[d]) + (⟪ν, x⟫ - c) • ν‖ ^ 2 := by
          rw [hdecomp]
      _ = ‖((π (x - c • ν) - y₀ : H) : Euc[d])‖ ^ 2 +
            2 * ⟪((π (x - c • ν) - y₀ : H) : Euc[d]), (⟪ν, x⟫ - c) • ν⟫ +
            ‖(⟪ν, x⟫ - c) • ν‖ ^ 2 := norm_add_sq_real _ _
      _ = ‖π (x - c • ν) - y₀‖ ^ 2 + (⟪ν, x⟫ - c) ^ 2 := by
          rw [horth, mul_zero, add_zero, norm_smul, hν, mul_one, Real.norm_eq_abs, sq_abs]
          rfl
  have hsupp_sub : Function.support ψ ⊆ Metric.closedBall x₀ (δ * (Real.sqrt 2)⁻¹) := by
    intro x hx
    have h1 : π (x - c • ν) ∈ Function.support ψ_H := fun h ↦ hx (by simp only [ψ, h, zero_mul])
    have h2 : ⟪ν, x⟫ - c ∈ Function.support χ := fun h ↦ hx (by simp only [ψ, h, mul_zero])
    have hb1 : ‖π (x - c • ν) - y₀‖ < δ / 2 := by
      simpa only [dist_eq_norm] using Metric.mem_ball.mp (hψH_sub (subset_tsupport ψ_H h1))
    have hb2 : |⟪ν, x⟫ - c| < δ / 2 := by
      simpa only [Real.dist_eq, sub_zero] using Metric.mem_ball.mp (hχ_sub (subset_tsupport χ h2))
    have hsq1 : ‖π (x - c • ν) - y₀‖ ^ 2 < (δ / 2) ^ 2 :=
      sq_lt_sq' (by linarith [norm_nonneg (π (x - c • ν) - y₀)]) hb1
    have hsq2' : (⟪ν, x⟫ - c) ^ 2 < (δ / 2) ^ 2 := by nlinarith [abs_lt.mp hb2]
    have hsq : ‖x - x₀‖ ^ 2 < (δ / 2) ^ 2 + (δ / 2) ^ 2 := by
      rw [hnorm_sq x]; exact add_lt_add hsq1 hsq2'
    have hsq2 : ‖x - x₀‖ ^ 2 ≤ (δ * (Real.sqrt 2)⁻¹) ^ 2 := by
      have : (δ / 2) ^ 2 + (δ / 2) ^ 2 = (δ * (Real.sqrt 2)⁻¹) ^ 2 := by
        rw [mul_pow, inv_pow, Real.sq_sqrt (by norm_num)]; ring
      linarith
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq2
  have htsupp_cb : tsupport ψ ⊆ Metric.closedBall x₀ (δ * (Real.sqrt 2)⁻¹) :=
    closure_minimal hsupp_sub Metric.isClosed_closedBall
  have htsupp_ball : tsupport ψ ⊆ Metric.ball x₀ δ := htsupp_cb.trans <| by
    refine Metric.closedBall_subset_ball ?_
    have hlt : (Real.sqrt 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by
      rw [Real.lt_sqrt (by norm_num)]; norm_num)
    nlinarith
  refine ⟨ψ, hψ_diff, (isCompact_closedBall x₀ (δ * (Real.sqrt 2)⁻¹)).of_isClosed_subset
    isClosed_closure htsupp_cb, htsupp_ball, fun y ↦ ?_⟩
  have hpi : π (c • ν + (y : Euc[d]) - c • ν) = y := by
    ext1
    have hsub : c • ν + (y : Euc[d]) - c • ν = (y : Euc[d]) := by abel
    change (c • ν + (y : Euc[d]) - c • ν) - ⟪c • ν + (y : Euc[d]) - c • ν, ν⟫ • ν = (y : Euc[d])
    rw [hsub, Submodule.mem_orthogonal_singleton_iff_inner_left.mp y.2, zero_smul, sub_zero]
  have hip : ⟪ν, c • ν + (y : Euc[d])⟫ - c = 0 := by
    rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hν,
      real_inner_comm, Submodule.mem_orthogonal_singleton_iff_inner_left.mp y.2]
    ring
  dsimp only [ψ]
  rw [show simplexFacetThreshold T i • simplexOutwardNormal T i + (y : Euc[d]) =
      c • ν + (y : Euc[d]) from rfl, hpi, hip, hχ_0, mul_one]

/-- Local vanishing of integrals against smooth test functions on balls around every point of
`openSimplexFace T i` implies `g = 0` a.e. on `simplexFace T i`. -/
private lemma ae_eq_zero_simplexFace_of_local_integral_eq_zero (T : MeshSimplex[d])
    (i : Fin (d + 1)) {g : Euc[d] → ℝ}
    (hg : MemLp g 2 ((μHE[d - 1] : Measure Euc[d]).restrict (simplexFace T i)))
    (hloc : ∀ x₀ ∈ openSimplexFace T i, ∃ δ > 0, ∀ ψ : Euc[d] → ℝ,
      ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ Metric.ball x₀ δ →
      ∫ x in simplexFace T i, ψ x * g x ∂μHE[d - 1] = 0) :
    g =ᵐ[(μHE[d - 1] : Measure Euc[d]).restrict (simplexFace T i)] 0 := by
  let ν := simplexOutwardNormal T i
  let c := simplexFacetThreshold T i
  let H := (ℝ ∙ ν)ᗮ
  let φ_H : H →ᵃ[ℝ] Euc[d] :=
    { toFun := fun y ↦ c • ν + (y : Euc[d])
      linear := Submodule.subtype _
      map_vadd' := fun _ _ ↦ by
        simp only [vadd_eq_add, Submodule.coe_add, Submodule.coe_subtype]; abel }
  have hφ_iso : Isometry φ_H := TauCeti.isometry_smul_add_coe c
  have hme := hφ_iso.isClosedEmbedding.measurableEmbedding
  have hmeas : MeasurableSet (simplexFace T i) := (isClosed_simplexFace T i).measurableSet
  have hmap_face : Measure.map φ_H (volume.restrict (φ_H ⁻¹' simplexFace T i)) =
      (μHE[d - 1] : Measure Euc[d]).restrict (simplexFace T i) := by
    have h1 := TauCeti.euclideanHausdorffMeasure_restrict_setOf_inner_eq (F := Euc[d])
      (norm_simplexOutwardNormal T i) c
    rw [finrank_euclideanSpace_fin] at h1
    have h1' : (μHE[d - 1] : Measure Euc[d]).restrict {x | ⟪x, ν⟫ = c} =
        Measure.map φ_H volume := by
      simpa [φ_H] using h1
    have hsub : simplexFace T i ⊆ {x | ⟪x, ν⟫ = c} := fun x hx ↦
      (TauCeti.mem_polyhedronFacet_iff.mp (simplexFace_eq_polyhedronFacet T i ▸ hx)).2
    have hrestr : (μHE[d - 1] : Measure Euc[d]).restrict (simplexFace T i) =
        ((μHE[d - 1] : Measure Euc[d]).restrict {x | ⟪x, ν⟫ = c}).restrict (simplexFace T i) := by
      rw [Measure.restrict_restrict hmeas, Set.inter_eq_left.mpr hsub]
    rw [hrestr, h1', hme.restrict_map volume (simplexFace T i)]
  let V : Set H := φ_H ⁻¹' openSimplexFace T i
  have hV_open : IsOpen V := by
    have hpre : V = ⋂ j : {j : Fin (d + 1) // j ≠ i},
        {y : H | 0 < barycentricCoord T j.1 (φ_H y)} := by
      ext y; simp only [V, Set.mem_preimage, openSimplexFace_def, Set.mem_ofPred_eq,
        Set.mem_iInter, Subtype.forall]
      have hy_orth : ⟪(y : Euc[d]), ν⟫ = 0 :=
        Submodule.mem_orthogonal_singleton_iff_inner_left.mp y.2
      have hyeq : ⟪φ_H y, ν⟫ = c := by
        change ⟪c • ν + (y : Euc[d]), ν⟫ = c
        rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
          norm_simplexOutwardNormal T i, hy_orth]; ring
      have hbc : barycentricCoord T i (φ_H y) = 0 :=
        (barycentricCoord_eq_zero_iff_inner_eq T i (φ_H y)).mpr hyeq
      exact ⟨fun h j hj ↦ h.2 j hj, fun h ↦ ⟨hbc, h⟩⟩
    rw [hpre]
    exact isOpen_iInter_of_finite fun j ↦ isOpen_lt continuous_const
      ((barycentricCoord T j.1).continuous_of_finiteDimensional.comp hφ_iso.continuous)
  have hg_H_mem : MemLp (g ∘ φ_H) 2 (volume.restrict (φ_H ⁻¹' simplexFace T i)) := by
    rw [← hmap_face] at hg
    exact (memLp_map_measure_iff hg.aestronglyMeasurable hme.measurable.aemeasurable).mp hg
  have hg_H_loc : LocallyIntegrableOn (g ∘ φ_H) V volume := by
    have hsub : V ⊆ φ_H ⁻¹' simplexFace T i := Set.preimage_mono fun x hx ↦
      ⟨(mem_closedInterior_iff_barycentricCoord_nonneg T x).mpr fun j ↦
        if hj : j = i then hj ▸ hx.1.ge else (hx.2 j hj).le, hx.1⟩
    have : IsFiniteMeasure (volume.restrict (φ_H ⁻¹' simplexFace T i)) := by
      have h1 : volume (φ_H ⁻¹' simplexFace T i) =
          (μHE[d - 1] : Measure Euc[d]) (simplexFace T i) := by
        have hmap_apply := congrArg (fun m : Measure Euc[d] ↦ m (simplexFace T i)) hmap_face
        rw [Measure.restrict_apply hmeas, Set.inter_self,
          Measure.map_apply hme.measurable hmeas,
          Measure.restrict_apply (hmeas.preimage hme.measurable), Set.inter_self] at hmap_apply
        exact hmap_apply
      exact ⟨by
        rw [Measure.restrict_apply_univ, h1]
        exact euclideanHausdorffMeasure_simplexFace_lt_top T i⟩
    have hint_all : Integrable (g ∘ φ_H) (volume.restrict (φ_H ⁻¹' simplexFace T i)) :=
      hg_H_mem.integrable (by norm_num)
    exact locallyIntegrableOn_of_locallyIntegrable_restrict
      ((hint_all.mono_measure (Measure.restrict_mono hsub le_rfl)).locallyIntegrable)
  have hcover : ∀ y₀ : V, ∃ δ₀ > 0, Metric.ball y₀.1 (δ₀ / 2) ⊆ V ∧
      ∀ ψ_H : H → ℝ, ContDiff ℝ ∞ ψ_H → HasCompactSupport ψ_H →
        tsupport ψ_H ⊆ Metric.ball y₀.1 (δ₀ / 2) → ∫ y, ψ_H y • (g ∘ φ_H) y = 0 := by
    intro ⟨y₀, hy₀⟩
    obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.isOpen_iff.mp hV_open y₀ hy₀
    obtain ⟨δ₂, hδ₂, hloc₂⟩ := hloc (φ_H y₀) hy₀
    let δ₀ := min (2 * δ₁) δ₂
    have hδ₀ : 0 < δ₀ := lt_min (by positivity) hδ₂
    refine ⟨δ₀, hδ₀, (Metric.ball_subset_ball (by linarith [min_le_left (2 * δ₁) δ₂])).trans
      hball₁, fun ψ_H hψH_diff hψH_supp hψH_sub ↦ ?_⟩
    obtain ⟨ψ, hψ_diff, hψ_supp, hψ_sub, hψ_eq⟩ := exists_hyperplane_testFun_lift T i hδ₀
      ψ_H hψH_diff y₀ rfl hψH_sub
    have hzero := hloc₂ ψ hψ_diff hψ_supp
      (hψ_sub.trans (Metric.ball_subset_ball (min_le_right _ _)))
    have hpull : ∫ x in simplexFace T i, ψ x * g x ∂μHE[d - 1] =
        ∫ y in φ_H ⁻¹' simplexFace T i, ψ_H y * (g ∘ φ_H) y := by
      have hg_aesm : AEStronglyMeasurable (fun x ↦ ψ x * g x)
          (Measure.map φ_H (volume.restrict (φ_H ⁻¹' simplexFace T i))) :=
        hψ_diff.continuous.aestronglyMeasurable.mul
          (hmap_face.symm ▸ hg.aestronglyMeasurable)
      rw [← hmap_face, integral_map hme.measurable.aemeasurable hg_aesm]
      refine setIntegral_congr_fun (hmeas.preimage hme.measurable) fun y _ ↦ ?_
      have hφy : φ_H y = simplexFacetThreshold T i • simplexOutwardNormal T i + (y : Euc[d]) := rfl
      simp only [Function.comp_apply]; rw [hφy, hψ_eq y]
    rw [hpull] at hzero
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero]
    · rw [← hzero]
      refine setIntegral_congr_fun (hmeas.preimage hme.measurable) fun y _ ↦ ?_
      simp [smul_eq_mul]
    · intro y hy
      have hy0 : ψ_H y = 0 := by
        by_contra hne0
        have hy_V : y ∈ V := hball₁ (Metric.ball_subset_ball
          (by linarith [min_le_left (2 * δ₁) δ₂]) (hψH_sub (subset_tsupport ψ_H
            (Function.mem_support.mpr hne0))))
        exact hy (Set.preimage_mono (s := openSimplexFace T i) (t := simplexFace T i) (fun x hx ↦
          ⟨(mem_closedInterior_iff_barycentricCoord_nonneg T x).mpr fun j ↦
            if hj : j = i then hj ▸ hx.1.ge else (hx.2 j hj).le, hx.1⟩) hy_V)
      simp [hy0]
  choose δ₀ hδ₀ hsub_V hball_int using hcover
  obtain ⟨I, hI_count, hI_eq⟩ := TopologicalSpace.isOpen_iUnion_countable
    (fun y : V ↦ Metric.ball y.1 (δ₀ y / 2)) (fun _ ↦ isOpen_ball)
  have hV_eq : V = ⋃ y ∈ I, Metric.ball y.1 (δ₀ y / 2) := by
    rw [hI_eq]; ext z; constructor
    · intro hz; exact Set.mem_iUnion.mpr ⟨⟨z, hz⟩, Metric.mem_ball_self (half_pos (hδ₀ ⟨z, hz⟩))⟩
    · intro hz; obtain ⟨y, hy⟩ := Set.mem_iUnion.mp hz; exact hsub_V y hy
  have hae_H : ∀ᵐ y ∂volume, y ∈ V → (g ∘ φ_H) y = 0 := by
    have hall : ∀ y ∈ I, ∀ᵐ z ∂volume, z ∈ Metric.ball y.1 (δ₀ y / 2) → (g ∘ φ_H) z = 0 :=
      fun y _ ↦ Metric.isOpen_ball.ae_eq_zero_of_integral_contDiff_smul_eq_zero
        (hg_H_loc.mono_set (hsub_V y)) (hball_int y)
    have : Countable I := hI_count.to_subtype
    have hbi := ae_all_iff.mpr fun y : I ↦ hall y.1 y.2
    filter_upwards [hbi] with z hz hzV
    rw [hV_eq, Set.mem_iUnion₂] at hzV
    obtain ⟨y, hyI, hyz⟩ := hzV
    exact hz ⟨y, hyI⟩ hyz
  have hdiff_zero : (μHE[d - 1] : Measure Euc[d]) (simplexFace T i \ openSimplexFace T i) = 0 :=
    euclideanHausdorffMeasure_simplexFace_diff_openSimplexFace_eq_zero T i
  have hopen_meas : MeasurableSet (openSimplexFace T i) := by
    have heq : openSimplexFace T i =
        {x | barycentricCoord T i x = 0} ∩
          ⋂ j : {j : Fin (d + 1) // j ≠ i}, {x | 0 < barycentricCoord T j.1 x} := by
      ext x; simp [openSimplexFace_def]
    rw [heq]
    exact (measurableSet_eq_fun (barycentricCoord T i).continuous_of_finiteDimensional.measurable
      measurable_const).inter (MeasurableSet.iInter fun j ↦
        measurableSet_lt measurable_const
          (barycentricCoord T j.1).continuous_of_finiteDimensional.measurable)
  obtain ⟨g', hg'_meas, hg'_ae⟩ := hg.aestronglyMeasurable
  obtain ⟨S, hS_sub, hS_meas, hS_null⟩ := exists_measurable_superset_of_null (ae_iff.mp hg'_ae)
  have hpre_null : volume.restrict (φ_H ⁻¹' simplexFace T i) (φ_H ⁻¹' S) = 0 := by
    rw [← Measure.map_apply hme.measurable hS_meas, hmap_face]; exact hS_null
  have hg_eq_g' : g ∘ φ_H =ᵐ[volume.restrict (φ_H ⁻¹' simplexFace T i)] g' ∘ φ_H := by
    filter_upwards [compl_mem_ae_iff.mpr hpre_null] with y hy
    by_contra hne
    exact hy (hS_sub hne)
  have hzero_g' : ∀ᵐ x ∂((μHE[d - 1] : Measure Euc[d]).restrict (simplexFace T i)),
      x ∈ openSimplexFace T i → g' x = 0 := by
    have hset : MeasurableSet {x : Euc[d] | x ∈ openSimplexFace T i → g' x = 0} := by
      convert hopen_meas.compl.union ((measurableSet_singleton 0).preimage hg'_meas.measurable)
        using 1
      ext x; simp [imp_iff_not_or]
    rw [← hmap_face, ae_map_iff hme.measurable.aemeasurable hset]
    filter_upwards [ae_mono Measure.restrict_le_self hae_H, hg_eq_g'] with y hy hyeq
    intro hy_open
    exact hyeq.symm.trans (hy hy_open)
  have hae_map : ∀ᵐ x ∂((μHE[d - 1] : Measure Euc[d]).restrict (simplexFace T i)),
      x ∈ openSimplexFace T i → g x = 0 := by
    filter_upwards [hg'_ae, hzero_g'] with x hxe hxz hx_open
    exact hxe.trans (hxz hx_open)
  have hae_open : ∀ᵐ x ∂((μHE[d - 1] : Measure Euc[d]).restrict (simplexFace T i)),
      x ∈ openSimplexFace T i := by
    rw [ae_restrict_iff' (measurableSet_simplexFace T i)]
    have hcompl : ∀ᵐ x ∂(μHE[d - 1] : Measure Euc[d]),
        x ∉ simplexFace T i \ openSimplexFace T i := by
      have hsub_eq : {x : Euc[d] | ¬ x ∉ simplexFace T i \ openSimplexFace T i} =
          simplexFace T i \ openSimplexFace T i := by ext x; simp only [Set.mem_ofPred_eq, not_not]
      rw [ae_iff, hsub_eq]; exact hdiff_zero
    filter_upwards [hcompl] with x hnx hx_face
    by_contra hno
    exact hnx ⟨hx_face, hno⟩
  filter_upwards [hae_map, hae_open] with x hx1 hx2
  exact hx1 hx2

private lemma cell_integrable_bilinear {Ω : Set Euc[d]}
    {mesh : Finset MeshSimplex[d]} {σ Q : ℝ} {Γ_D Γ_N : Finset (MeshSimplex[d] × Fin (d + 1))}
    (data : ReactionDiffusionData Ω mesh Γ_D Γ_N) (hmesh : IsConformingMesh Ω mesh σ Q)
    (u φ : TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2) (T : {S // S ∈ mesh}) :
    Integrable (fun x ↦ data.μ * (TauCeti.W1p.value ((w1pToBrokenH1 hmesh u).cell T) x *
          TauCeti.W1p.value ((w1pToBrokenH1 hmesh φ).cell T) x) +
        ⟪data.cellK T.1 (TauCeti.W1p.gradient ((w1pToBrokenH1 hmesh u).cell T) x),
          TauCeti.W1p.gradient ((w1pToBrokenH1 hmesh φ).cell T) x⟫)
      (volume.restrict (simplexOpen T.1 : Set Euc[d])) := by
  have : IsFiniteMeasure (volume.restrict (simplexOpen T.1 : Set Euc[d])) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (isBounded_simplexOpen T.1).measure_lt_top⟩
  have hμ_int : Integrable (fun x ↦ data.μ * (TauCeti.W1p.value ((w1pToBrokenH1 hmesh u).cell T) x *
        TauCeti.W1p.value ((w1pToBrokenH1 hmesh φ).cell T) x))
      (volume.restrict (simplexOpen T.1 : Set Euc[d])) :=
    ((Lp.memLp _).integrable_mul (Lp.memLp _)).const_mul data.μ
  have hk_int : Integrable (fun x ↦ ⟪data.cellK T.1 (TauCeti.W1p.gradient
        ((w1pToBrokenH1 hmesh u).cell T) x),
        TauCeti.W1p.gradient ((w1pToBrokenH1 hmesh φ).cell T) x⟫)
      (volume.restrict (simplexOpen T.1 : Set Euc[d])) := by
    have hKgrad_coe := (data.cellK T.1).coeFn_compLp'
      (TauCeti.W1p.gradient ((w1pToBrokenH1 hmesh u).cell T))
    refine (L2.integrable_inner ((data.cellK T.1).compLp
      (TauCeti.W1p.gradient ((w1pToBrokenH1 hmesh u).cell T)))
      (TauCeti.W1p.gradient ((w1pToBrokenH1 hmesh φ).cell T))).congr ?_
    filter_upwards [hKgrad_coe] with x hx; rw [hx]
  exact hμ_int.add hk_int

private lemma cell_weakSolution_lhs_sub_eq {Ω : Set Euc[d]}
    {mesh : Finset MeshSimplex[d]} {σ Q : ℝ} {Γ_D Γ_N : Finset (MeshSimplex[d] × Fin (d + 1))}
    (data : ReactionDiffusionData Ω mesh Γ_D Γ_N) (hmesh : IsConformingMesh Ω mesh σ Q)
    (hpart : IsBoundaryFacetPartition Ω mesh Γ_D Γ_N)
    {u : TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2} (hu : IsWeakSolution data hmesh hpart u)
    (uCells : ∀ T : {S // S ∈ mesh}, TauCeti.Wkp volume (simplexOpen T.1) 2 2)
    (huCells : ∀ T : {S // S ∈ mesh},
      (TauCeti.Wkp.value 2 (uCells T) : Euc[d] → ℝ) =ᵐ[volume.restrict (simplexOpen T.1)]
        (TauCeti.W1p.value u : Euc[d] → ℝ))
    (φ : TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2) (T : {S // S ∈ mesh}) :
    (∫ x in interior T.1.closedInterior,
        (data.μ * (TauCeti.W1p.value ((w1pToBrokenH1 hmesh u).cell T) x *
            TauCeti.W1p.value ((w1pToBrokenH1 hmesh φ).cell T) x) +
          ⟪data.cellK T.1 (TauCeti.W1p.gradient ((w1pToBrokenH1 hmesh u).cell T) x),
            TauCeti.W1p.gradient ((w1pToBrokenH1 hmesh φ).cell T) x⟫)) -
      ∫ x in interior T.1.closedInterior,
        data.f x * TauCeti.W1p.value ((w1pToBrokenH1 hmesh φ).cell T) x =
    ∫ x in (simplexOpen T.1 : Set Euc[d]),
      (⟪data.cellK T.1 (TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 (uCells T) :
          TauCeti.W1p volume (simplexOpen T.1) 2) x),
        TauCeti.W1p.gradient ((w1pToBrokenH1 hmesh φ).cell T) x⟫ +
      TauCeti.W1p.value ((w1pToBrokenH1 hmesh φ).cell T) x *
        cellWeakDivKGrad (data.cellK T.1) T.1 (uCells T) x) := by
  have hgrad_eq : (TauCeti.W1p.gradient ((w1pToBrokenH1 hmesh u).cell T) : Euc[d] → Euc[d]) =
      (TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 (uCells T) :
        TauCeti.W1p volume (simplexOpen T.1) 2) : Euc[d] → Euc[d]) := by
    rw [lowerOrder_uCells_eq_cell hmesh u (uCells T) (huCells T)]
  have hpde := ae_eq_cellWeakDivKGrad_of_isWeakSolution data hmesh hpart hu uCells huCells T
  have : IsFiniteMeasure (volume.restrict (simplexOpen T.1 : Set Euc[d])) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (isBounded_simplexOpen T.1).measure_lt_top⟩
  have hμk := cell_integrable_bilinear data hmesh u φ T
  have hf_int : Integrable (fun x ↦ data.f x *
        TauCeti.W1p.value ((w1pToBrokenH1 hmesh φ).cell T) x)
      (volume.restrict (simplexOpen T.1 : Set Euc[d])) :=
    (data.hf.mono_measure (Measure.restrict_mono (by
      rw [coe_simplexOpen]; exact hmesh.interior_subset T.2) le_rfl)).integrable_mul (Lp.memLp _)
  have hsub_eq : ∫ x in (simplexOpen T.1 : Set Euc[d]),
        ((data.μ * (TauCeti.W1p.value ((w1pToBrokenH1 hmesh u).cell T) x *
          TauCeti.W1p.value ((w1pToBrokenH1 hmesh φ).cell T) x) +
          ⟪data.cellK T.1 (TauCeti.W1p.gradient ((w1pToBrokenH1 hmesh u).cell T) x),
            TauCeti.W1p.gradient ((w1pToBrokenH1 hmesh φ).cell T) x⟫) -
          data.f x * TauCeti.W1p.value ((w1pToBrokenH1 hmesh φ).cell T) x) =
      ∫ x in (simplexOpen T.1 : Set Euc[d]),
        (⟪data.cellK T.1 (TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 (uCells T) :
            TauCeti.W1p volume (simplexOpen T.1) 2) x),
          TauCeti.W1p.gradient ((w1pToBrokenH1 hmesh φ).cell T) x⟫ +
        TauCeti.W1p.value ((w1pToBrokenH1 hmesh φ).cell T) x *
          cellWeakDivKGrad (data.cellK T.1) T.1 (uCells T) x) := by
    have hu2 : (TauCeti.W1p.value ((w1pToBrokenH1 hmesh u).cell T) : Euc[d] → ℝ) =ᵐ[
        volume.restrict (simplexOpen T.1 : Set Euc[d])] (TauCeti.W1p.value u : Euc[d] → ℝ) := by
      rw [w1pToBrokenH1_cell]
      exact TauCeti.W1p.value_restrictL_ae (simplexOpen_le_domain hmesh T.2) u
    refine integral_congr_ae ?_
    filter_upwards [hpde, huCells T, hu2] with x hpx h1 h2
    rw [hgrad_eq, ← hpx, h2, ← h1]; ring
  rw [← coe_simplexOpen T.1, ← integral_sub hμk hf_int, hsub_eq]

private lemma cell_weakSolution_ibp_on_facet {Ω : Set Euc[d]}
    {mesh : Finset MeshSimplex[d]} {σ Q : ℝ} {Γ_D Γ_N : Finset (MeshSimplex[d] × Fin (d + 1))}
    (data : ReactionDiffusionData Ω mesh Γ_D Γ_N) (hmesh : IsConformingMesh Ω mesh σ Q)
    (hpart : IsBoundaryFacetPartition Ω mesh Γ_D Γ_N)
    {u : TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2} (hu : IsWeakSolution data hmesh hpart u)
    (uCells : ∀ T : {S // S ∈ mesh}, TauCeti.Wkp volume (simplexOpen T.1) 2 2)
    (huCells : ∀ T : {S // S ∈ mesh},
      (TauCeti.Wkp.value 2 (uCells T) : Euc[d] → ℝ) =ᵐ[volume.restrict (simplexOpen T.1)]
        (TauCeti.W1p.value u : Euc[d] → ℝ))
    {ψ : Euc[d] → ℝ} (hψ_diff : ContDiff ℝ ∞ ψ) (hψ_supp : HasCompactSupport ψ)
    (T : {S // S ∈ mesh}) (i : Fin (d + 1))
    (hface_other : ∀ j : Fin (d + 1), j ≠ i → ∀ x ∈ simplexFace T.1 j, ψ x = 0) :
    (∫ x in interior T.1.closedInterior,
        (data.μ * (TauCeti.W1p.value ((w1pToBrokenH1 hmesh u).cell T) x *
            TauCeti.W1p.value ((w1pToBrokenH1 hmesh
              (testFunToW1p hmesh ψ hψ_diff hψ_supp)).cell T) x) +
          ⟪data.cellK T.1 (TauCeti.W1p.gradient ((w1pToBrokenH1 hmesh u).cell T) x),
            TauCeti.W1p.gradient ((w1pToBrokenH1 hmesh
              (testFunToW1p hmesh ψ hψ_diff hψ_supp)).cell T) x⟫)) -
      ∫ x in interior T.1.closedInterior,
        data.f x * TauCeti.W1p.value ((w1pToBrokenH1 hmesh
          (testFunToW1p hmesh ψ hψ_diff hψ_supp)).cell T) x =
    ∫ x in simplexFace T.1 i,
      ψ x * cellNormalFluxTrace (data.cellK T.1) T.1 i (uCells T) x ∂μHE[d - 1] := by
  let φ := testFunToW1p hmesh ψ hψ_diff hψ_supp
  have hibp := setIntegral_cell_inner_K_grad_eq (data.cellK T.1) (data.kSymm T.1 T.2) T.1
    (uCells T) ((w1pToBrokenH1 hmesh φ).cell T)
  have hrhs_i : ∑ j : Fin (d + 1), ∫ x in simplexFace T.1 j,
        (TauCeti.W1p.polyhedronFacetTrace (p := 2) ENNReal.ofNat_ne_top
          (isBounded_simplexOpen T.1) j ((w1pToBrokenH1 hmesh φ).cell T) x) *
          cellNormalFluxTrace (data.cellK T.1) T.1 j (uCells T) x ∂μHE[d - 1] =
      ∫ x in simplexFace T.1 i,
        ψ x * cellNormalFluxTrace (data.cellK T.1) T.1 i (uCells T) x ∂μHE[d - 1] := by
    rw [Finset.sum_eq_single i]
    · have htr := testFunToW1p_facetTrace_ae hmesh ψ hψ_diff hψ_supp T i
      refine integral_congr_ae ?_
      filter_upwards [htr] with x hx
      exact congrArg (· * cellNormalFluxTrace (data.cellK T.1) T.1 i (uCells T) x) hx
    · intro j _ hj
      refine integral_eq_zero_of_ae ?_
      have htr := testFunToW1p_facetTrace_ae hmesh ψ hψ_diff hψ_supp T j
      filter_upwards [htr, ae_restrict_mem (measurableSet_simplexFace T.1 j)] with x hx hxmem
      have htr0 : (TauCeti.W1p.polyhedronFacetTrace (p := 2) ENNReal.ofNat_ne_top
          (isBounded_simplexOpen T.1) j ((w1pToBrokenH1 hmesh φ).cell T) : Euc[d] → ℝ) x = 0 :=
        hx.trans (hface_other j hj x hxmem)
      rw [htr0, zero_mul]; rfl
    · intro h; exact (h (Finset.mem_univ i)).elim
  rw [hrhs_i] at hibp
  exact (cell_weakSolution_lhs_sub_eq data hmesh hpart hu uCells huCells φ T).trans hibp

private lemma interior_flux_jump_diff_eq {Ω : Set Euc[d]}
    {mesh : Finset MeshSimplex[d]} {σ Q : ℝ} {Γ_D Γ_N : Finset (MeshSimplex[d] × Fin (d + 1))}
    (data : ReactionDiffusionData Ω mesh Γ_D Γ_N) (hmesh : IsConformingMesh Ω mesh σ Q)
    (hpart : IsBoundaryFacetPartition Ω mesh Γ_D Γ_N)
    {u : TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2}
    (uCells : ∀ T : {S // S ∈ mesh}, TauCeti.Wkp volume (simplexOpen T.1) 2 2)
    (T₁ T₂ : {S // S ∈ mesh}) (i₁ i₂ : Fin (d + 1)) (hTne : T₂ ≠ T₁)
    (hfeq : simplexFace T₁.1 i₁ = simplexFace T₂.1 i₂)
    (hmem1 : MemLp (cellNormalFluxTrace (data.cellK T₁.1) T₁.1 i₁ (uCells T₁)) 2
      ((μHE[d - 1]).restrict (simplexFace T₁.1 i₁)))
    (hmem2 : MemLp (cellNormalFluxTrace (data.cellK T₂.1) T₂.1 i₂ (uCells T₂)) 2
      ((μHE[d - 1]).restrict (simplexFace T₁.1 i₁)))
    {ψ : Euc[d] → ℝ} (hψ_diff : ContDiff ℝ ∞ ψ) (hψ_supp : HasCompactSupport ψ)
    (φ : TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2)
    (hφ_eq : φ = testFunToW1p hmesh ψ hψ_diff hψ_supp)
    (hcell_0 : ∀ T : {S // S ∈ mesh}, T ≠ T₁ → T ≠ T₂ →
      ∀ x ∈ interior T.1.closedInterior, ψ x = 0)
    (hneumann_pt : ∀ b ∈ Γ_N, ∀ x ∈ simplexFace b.1 b.2, ψ x = 0)
    (h_ibp₁ : (∫ x in interior T₁.1.closedInterior,
        (data.μ * (TauCeti.W1p.value ((w1pToBrokenH1 hmesh u).cell T₁) x *
            TauCeti.W1p.value ((w1pToBrokenH1 hmesh φ).cell T₁) x) +
          ⟪data.cellK T₁.1 (TauCeti.W1p.gradient ((w1pToBrokenH1 hmesh u).cell T₁) x),
            TauCeti.W1p.gradient ((w1pToBrokenH1 hmesh φ).cell T₁) x⟫)) -
      ∫ x in interior T₁.1.closedInterior,
        data.f x * TauCeti.W1p.value ((w1pToBrokenH1 hmesh φ).cell T₁) x =
      ∫ x in simplexFace T₁.1 i₁,
        ψ x * cellNormalFluxTrace (data.cellK T₁.1) T₁.1 i₁ (uCells T₁) x ∂μHE[d - 1])
    (h_ibp₂ : (∫ x in interior T₂.1.closedInterior,
        (data.μ * (TauCeti.W1p.value ((w1pToBrokenH1 hmesh u).cell T₂) x *
            TauCeti.W1p.value ((w1pToBrokenH1 hmesh φ).cell T₂) x) +
          ⟪data.cellK T₂.1 (TauCeti.W1p.gradient ((w1pToBrokenH1 hmesh u).cell T₂) x),
            TauCeti.W1p.gradient ((w1pToBrokenH1 hmesh φ).cell T₂) x⟫)) -
      ∫ x in interior T₂.1.closedInterior,
        data.f x * TauCeti.W1p.value ((w1pToBrokenH1 hmesh φ).cell T₂) x =
      ∫ x in simplexFace T₂.1 i₂,
        ψ x * cellNormalFluxTrace (data.cellK T₂.1) T₂.1 i₂ (uCells T₂) x ∂μHE[d - 1]) :
    contBilinear data hmesh u φ - contRhs data hmesh hpart (w1pToBrokenH1 hmesh φ) =
      ∫ x in simplexFace T₁.1 i₁,
        ψ x * (cellNormalFluxTrace (data.cellK T₁.1) T₁.1 i₁ (uCells T₁) x +
          cellNormalFluxTrace (data.cellK T₂.1) T₂.1 i₂ (uCells T₂) x) ∂μHE[d - 1] := by
  classical
  have hsum_zero : ∀ T : {S // S ∈ mesh}, T ≠ T₁ → T ≠ T₂ →
      ∫ x in interior T.1.closedInterior,
          (data.μ * (TauCeti.W1p.value ((w1pToBrokenH1 hmesh u).cell T) x *
              TauCeti.W1p.value ((w1pToBrokenH1 hmesh φ).cell T) x) +
            ⟪data.cellK T.1 (TauCeti.W1p.gradient ((w1pToBrokenH1 hmesh u).cell T) x),
              TauCeti.W1p.gradient ((w1pToBrokenH1 hmesh φ).cell T) x⟫) = 0 ∧
      ∫ x in interior T.1.closedInterior,
          data.f x * TauCeti.W1p.value ((w1pToBrokenH1 hmesh φ).cell T) x = 0 := by
    intro T h1 h2
    have hv : (TauCeti.W1p.value ((w1pToBrokenH1 hmesh φ).cell T) : Euc[d] → ℝ) =ᵐ[
        volume.restrict (interior T.1.closedInterior)] 0 := by
      have hv0 := hφ_eq ▸ testFunToW1p_cell_value_ae hmesh ψ hψ_diff hψ_supp T
      have hmem_int : ∀ᵐ x ∂(volume.restrict (simplexOpen T.1 : Set Euc[d])),
          x ∈ interior T.1.closedInterior := by
        rw [coe_simplexOpen T.1]; exact ae_restrict_mem isOpen_interior.measurableSet
      rw [← coe_simplexOpen T.1]
      filter_upwards [hv0, hmem_int] with x hx hxm
      rw [hx]; exact hcell_0 T h1 h2 x hxm
    have hg : (TauCeti.W1p.gradient ((w1pToBrokenH1 hmesh φ).cell T) : Euc[d] → Euc[d]) =ᵐ[
        volume.restrict (interior T.1.closedInterior)] 0 := by
      have hg0 := hφ_eq ▸ testFunToW1p_cell_grad_ae hmesh ψ hψ_diff hψ_supp T
      have hmem_int : ∀ᵐ x ∂(volume.restrict (simplexOpen T.1 : Set Euc[d])),
          x ∈ interior T.1.closedInterior := by
        rw [coe_simplexOpen T.1]; exact ae_restrict_mem isOpen_interior.measurableSet
      rw [← coe_simplexOpen T.1]
      filter_upwards [hg0, hmem_int] with x hx hxm
      rw [hx]
      have hzero : ψ =ᶠ[𝓝 x] 0 := Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨interior T.1.closedInterior, isOpen_interior.mem_nhds hxm,
          fun y hy ↦ hcell_0 T h1 h2 y hy⟩
      have hf0 : fderiv ℝ ψ x = 0 := by rw [hzero.fderiv_eq]; simp
      rw [gradient, hf0, LinearIsometryEquiv.map_zero]; rfl
    exact ⟨integral_eq_zero_of_ae (by filter_upwards [hv, hg] with x hvx hgx; simp [hvx, hgx]),
      integral_eq_zero_of_ae (by filter_upwards [hv] with x hvx; simp [hvx])⟩
  have hneumann_0 : ∑ b ∈ Γ_N.attach, ∫ x in simplexFace b.1.1 b.1.2,
        data.gN x * (w1pToBrokenH1 hmesh φ).facetTrace
          ⟨b.1.1, (mem_boundaryMeshFacets_iff.mp (hpart.subset_neumann b.2)).1⟩ b.1.2 x
          ∂μHE[d - 1] = 0 := by
    refine Finset.sum_eq_zero fun b _ ↦ integral_eq_zero_of_ae ?_
    have htr := hφ_eq ▸ testFunToW1p_facetTrace_ae hmesh ψ hψ_diff hψ_supp
      ⟨b.1.1, (mem_boundaryMeshFacets_iff.mp (hpart.subset_neumann b.2)).1⟩ b.1.2
    filter_upwards [htr, ae_restrict_mem (measurableSet_simplexFace b.1.1 b.1.2)] with x hx hxmem
    rw [hx, hneumann_pt b.1 b.2 x hxmem, mul_zero]; rfl
  have hsub_def : contBilinear data hmesh u φ - contRhs data hmesh hpart (w1pToBrokenH1 hmesh φ) =
      (∑ T ∈ mesh.attach, ∫ x in interior T.1.closedInterior,
        (data.μ * (TauCeti.W1p.value ((w1pToBrokenH1 hmesh u).cell T) x *
            TauCeti.W1p.value ((w1pToBrokenH1 hmesh φ).cell T) x) +
          ⟪data.cellK T.1 (TauCeti.W1p.gradient ((w1pToBrokenH1 hmesh u).cell T) x),
            TauCeti.W1p.gradient ((w1pToBrokenH1 hmesh φ).cell T) x⟫)) -
      ((∑ T ∈ mesh.attach, ∫ x in interior T.1.closedInterior,
          data.f x * TauCeti.W1p.value ((w1pToBrokenH1 hmesh φ).cell T) x) +
        ∑ b ∈ Γ_N.attach, ∫ x in simplexFace b.1.1 b.1.2,
          data.gN x * (w1pToBrokenH1 hmesh φ).facetTrace
            ⟨b.1.1, (mem_boundaryMeshFacets_iff.mp (hpart.subset_neumann b.2)).1⟩ b.1.2 x
            ∂μHE[d - 1]) := rfl
  rw [hsub_def, hneumann_0, add_zero, ← Finset.sum_sub_distrib]
  let term : {S // S ∈ mesh} → ℝ := fun T ↦
    (∫ x in interior T.1.closedInterior,
        (data.μ * (TauCeti.W1p.value ((w1pToBrokenH1 hmesh u).cell T) x *
            TauCeti.W1p.value ((w1pToBrokenH1 hmesh φ).cell T) x) +
          ⟪data.cellK T.1 (TauCeti.W1p.gradient ((w1pToBrokenH1 hmesh u).cell T) x),
            TauCeti.W1p.gradient ((w1pToBrokenH1 hmesh φ).cell T) x⟫)) -
      ∫ x in interior T.1.closedInterior,
        data.f x * TauCeti.W1p.value ((w1pToBrokenH1 hmesh φ).cell T) x
  have hpair : ∑ T ∈ mesh.attach, term T =
      (∫ x in simplexFace T₁.1 i₁,
        ψ x * cellNormalFluxTrace (data.cellK T₁.1) T₁.1 i₁ (uCells T₁) x ∂μHE[d - 1]) +
      (∫ x in simplexFace T₂.1 i₂,
        ψ x * cellNormalFluxTrace (data.cellK T₂.1) T₂.1 i₂ (uCells T₂) x ∂μHE[d - 1]) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_attach _ T₁)]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hTne, Finset.mem_attach _ T₂⟩)]
    have hrest0 : ∑ T ∈ (mesh.attach.erase T₁).erase T₂, term T = 0 := by
      refine Finset.sum_eq_zero fun T hT ↦ ?_
      have hT' := Finset.mem_erase.mp hT
      have hT'' := Finset.mem_erase.mp hT'.2
      have ⟨hz1, hz2⟩ := hsum_zero T hT''.1 hT'.1
      exact sub_eq_zero.mpr (hz1.trans hz2.symm)
    rw [hrest0, add_zero]
    exact congrArg₂ (· + ·) h_ibp₁ h_ibp₂
  change ∑ T ∈ mesh.attach, term T = _
  rw [hpair, ← hfeq]
  have : IsFiniteMeasure ((μHE[d - 1] : Measure Euc[d]).restrict (simplexFace T₁.1 i₁)) :=
    ⟨by
      rw [Measure.restrict_apply_univ]
      exact euclideanHausdorffMeasure_simplexFace_lt_top T₁.1 i₁⟩
  obtain ⟨M_ψ, hM_ψ⟩ := hψ_supp.exists_bound_of_continuous hψ_diff.continuous
  have hψ_mem : MemLp ψ 2 ((μHE[d - 1] : Measure Euc[d]).restrict (simplexFace T₁.1 i₁)) :=
    MemLp.of_bound hψ_diff.continuous.aestronglyMeasurable M_ψ (.of_forall hM_ψ)
  have hf1 : Integrable (fun x ↦ ψ x * cellNormalFluxTrace (data.cellK T₁.1) T₁.1 i₁ (uCells T₁) x)
      ((μHE[d - 1] : Measure Euc[d]).restrict (simplexFace T₁.1 i₁)) :=
    hψ_mem.integrable_mul hmem1
  have hf2 : Integrable (fun x ↦ ψ x * cellNormalFluxTrace (data.cellK T₂.1) T₂.1 i₂ (uCells T₂) x)
      ((μHE[d - 1] : Measure Euc[d]).restrict (simplexFace T₁.1 i₁)) :=
    hψ_mem.integrable_mul hmem2
  rw [← integral_add hf1 hf2]
  refine integral_congr_ae (.of_forall fun x ↦ by ring)

private lemma exists_ball_interior_facet_patch {Ω : Set Euc[d]}
    {mesh : Finset MeshSimplex[d]} {σ Q : ℝ} (hmesh : IsConformingMesh Ω mesh σ Q)
    (T₁ T₂ : {S // S ∈ mesh}) (i₁ i₂ : Fin (d + 1)) (hTne : T₂ ≠ T₁)
    (hfeq : simplexFace T₁.1 i₁ = simplexFace T₂.1 i₂)
    {x₀ : Euc[d]} (hx₀ : x₀ ∈ openSimplexFace T₁.1 i₁) :
    ∃ δ > 0, Metric.ball x₀ δ ⊆ Ω ∧
      (∀ z ∈ Metric.ball x₀ δ, ∀ T : {S // S ∈ mesh}, T ≠ T₁ → T ≠ T₂ →
        z ∉ interior T.1.closedInterior) ∧
      (∀ j : Fin (d + 1), j ≠ i₁ → Disjoint (Metric.ball x₀ δ) (simplexFace T₁.1 j)) ∧
      (∀ j : Fin (d + 1), j ≠ i₂ → Disjoint (Metric.ball x₀ δ) (simplexFace T₂.1 j)) := by
  have hx₀' : x₀ ∈ openSimplexFace T₂.1 i₂ := by
    have hx_face' : x₀ ∈ simplexFace T₂.1 i₂ := hfeq ▸
      ⟨(mem_closedInterior_iff_barycentricCoord_nonneg T₁.1 x₀).mpr fun j ↦
        if hj : j = i₁ then hj ▸ hx₀.1.ge else (hx₀.2 j hj).le, hx₀.1⟩
    have hfb : 0 < simplexFaceBubble T₁.1 i₁ x₀ := simplexFaceBubble_pos_of_mem_openSimplexFace hx₀
    rw [simplexFaceBubble_eq_of_simplexFace_eq hfeq (hfeq ▸ hx_face'),
      simplexFaceBubble_apply] at hfb
    refine ⟨hx_face'.2, fun j hj ↦ lt_of_le_of_ne
      ((mem_closedInterior_iff_barycentricCoord_nonneg T₂.1 x₀).mp hx_face'.1 j) fun h0 ↦
        hfb.ne' (Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩) h0.symm)⟩
  obtain ⟨δ₁, hδ₁, -, hc₁⟩ := exists_ball_halfSpace_openSimplexFace T₁.1 i₁ hx₀
  obtain ⟨δ₂, hδ₂, -, hc₂⟩ := exists_ball_halfSpace_openSimplexFace T₂.1 i₂ hx₀'
  have hneg := simplexOutwardNormal_eq_neg_of_simplexFace_eq
    (hmesh.disjoint_interior T₁.2 T₂.2 (Subtype.coe_ne_coe.mpr hTne.symm)) hfeq
  have hclosed_other : IsClosed ((⋃ j ∈ Finset.univ.erase i₁, simplexFace T₁.1 j) ∪
      (⋃ j ∈ Finset.univ.erase i₂, simplexFace T₂.1 j)) :=
    (isClosed_biUnion_finset fun j _ ↦ isClosed_simplexFace T₁.1 j).union
      (isClosed_biUnion_finset fun j _ ↦ isClosed_simplexFace T₂.1 j)
  have hx₀_not_union : x₀ ∉ ((⋃ j ∈ Finset.univ.erase i₁, simplexFace T₁.1 j) ∪
      (⋃ j ∈ Finset.univ.erase i₂, simplexFace T₂.1 j)) := by
    rintro (h | h) <;> simp only [Set.mem_iUnion, Finset.mem_erase, Finset.mem_univ, and_true] at h
    · obtain ⟨j, hj, hxj⟩ := h; exact (hx₀.2 j hj).ne' hxj.2
    · obtain ⟨j, hj, hxj⟩ := h; exact (hx₀'.2 j hj).ne' hxj.2
  obtain ⟨δ₃, hδ₃, hball₃⟩ := Metric.isOpen_iff.mp hclosed_other.isOpen_compl x₀ hx₀_not_union
  refine ⟨min (min δ₁ δ₂) δ₃, lt_min (lt_min hδ₁ hδ₂) hδ₃, ?_, ?_, ?_, ?_⟩
  · exact hmesh.interior_closure ▸ (Metric.isOpen_ball.subset_interior_iff.mpr fun z hz ↦ by
      rcases le_or_gt ⟪z, simplexOutwardNormal T₁.1 i₁⟫ ⟪x₀, simplexOutwardNormal T₁.1 i₁⟫ with
          hle | hgt
      · exact hmesh.closedInterior_subset_closure T₁.2
          (hc₁ z (Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) hz) hle)
      · exact hmesh.closedInterior_subset_closure T₂.2
          (hc₂ z (Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _)) hz) (by
            rw [show simplexOutwardNormal T₂.1 i₂ = -simplexOutwardNormal T₁.1 i₁ by
              rw [← neg_neg (simplexOutwardNormal T₂.1 i₂), ← hneg],
              inner_neg_right, inner_neg_right]; linarith)))
  · intro z hz T hne₁ hne₂ hmem
    rcases le_or_gt ⟪z, simplexOutwardNormal T₁.1 i₁⟫ ⟪x₀, simplexOutwardNormal T₁.1 i₁⟫ with
        hle | hgt
    · have hx1 := hc₁ z (Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) hz) hle
      have hdisj := (hmesh.disjoint_interior T.2 T₁.2
        (Subtype.coe_ne_coe.mpr hne₁)).closure_right isOpen_interior
      rw [closure_interior_closedInterior T₁.1] at hdisj
      exact Set.disjoint_left.mp hdisj hmem hx1
    · have hx2 :=
        hc₂ z (Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _)) hz) (by
          rw [show simplexOutwardNormal T₂.1 i₂ = -simplexOutwardNormal T₁.1 i₁ by
            rw [← neg_neg (simplexOutwardNormal T₂.1 i₂), ← hneg],
            inner_neg_right, inner_neg_right]; linarith)
      have hdisj := (hmesh.disjoint_interior T.2 T₂.2
        (Subtype.coe_ne_coe.mpr hne₂)).closure_right isOpen_interior
      rw [closure_interior_closedInterior T₂.1] at hdisj
      exact Set.disjoint_left.mp hdisj hmem hx2
  · intro j hj
    refine Set.disjoint_left.mpr fun z hz hzj ↦
      hball₃ (Metric.ball_subset_ball (min_le_right _ _) hz)
        (Or.inl (Set.mem_iUnion₂.mpr ⟨j, Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩, hzj⟩))
  · intro j hj
    refine Set.disjoint_left.mpr fun z hz hzj ↦
      hball₃ (Metric.ball_subset_ball (min_le_right _ _) hz)
        (Or.inr (Set.mem_iUnion₂.mpr ⟨j, Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩, hzj⟩))

private lemma interior_flux_jump_local_integral_eq_zero {Ω : Set Euc[d]}
    {mesh : Finset MeshSimplex[d]} {σ Q : ℝ} {Γ_D Γ_N : Finset (MeshSimplex[d] × Fin (d + 1))}
    (data : ReactionDiffusionData Ω mesh Γ_D Γ_N) (hmesh : IsConformingMesh Ω mesh σ Q)
    (hpart : IsBoundaryFacetPartition Ω mesh Γ_D Γ_N)
    {u : TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2} (hu : IsWeakSolution data hmesh hpart u)
    (uCells : ∀ T : {S // S ∈ mesh}, TauCeti.Wkp volume (simplexOpen T.1) 2 2)
    (huCells : ∀ T : {S // S ∈ mesh},
      (TauCeti.Wkp.value 2 (uCells T) : Euc[d] → ℝ) =ᵐ[volume.restrict (simplexOpen T.1)]
        (TauCeti.W1p.value u : Euc[d] → ℝ))
    (T₁ T₂ : {S // S ∈ mesh}) (i₁ i₂ : Fin (d + 1)) (hTne : T₂ ≠ T₁)
    (hfeq : simplexFace T₁.1 i₁ = simplexFace T₂.1 i₂)
    (hmem1 : MemLp (cellNormalFluxTrace (data.cellK T₁.1) T₁.1 i₁ (uCells T₁)) 2
      ((μHE[d - 1]).restrict (simplexFace T₁.1 i₁)))
    (hmem2 : MemLp (cellNormalFluxTrace (data.cellK T₂.1) T₂.1 i₂ (uCells T₂)) 2
      ((μHE[d - 1]).restrict (simplexFace T₁.1 i₁)))
    {x₀ : Euc[d]} (hx₀ : x₀ ∈ openSimplexFace T₁.1 i₁) :
    ∃ δ > 0, ∀ ψ : Euc[d] → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ Metric.ball x₀ δ →
      ∫ x in simplexFace T₁.1 i₁,
        ψ x * (cellNormalFluxTrace (data.cellK T₁.1) T₁.1 i₁ (uCells T₁) x +
          cellNormalFluxTrace (data.cellK T₂.1) T₂.1 i₂ (uCells T₂) x) ∂μHE[d - 1] = 0 := by
  obtain ⟨δ, hδ, hball_Ω, hball_other, hball_f1, hball_f2⟩ :=
    exists_ball_interior_facet_patch hmesh T₁ T₂ i₁ i₂ hTne hfeq hx₀
  refine ⟨δ, hδ, fun ψ hψ_diff hψ_supp hψ_sub ↦ ?_⟩
  have hψ_dir : ∀ b ∈ Γ_D, ∀ x ∈ simplexFace b.1 b.2, ψ x = 0 := fun b hb x hx ↦ by
    by_contra hne0
    have hx_sub := hball_Ω (hψ_sub (subset_tsupport ψ (Function.mem_support.mpr hne0)))
    exact (hmesh.isOpen.frontier_eq ▸
      (mem_boundaryMeshFacets_iff.mp (hpart.subset_dirichlet hb)).2 hx).2 hx_sub
  let φ := testFunToW1p hmesh ψ hψ_diff hψ_supp
  have hweak := hu.2 φ (testFunToW1p_mem_dirichletZero hmesh hpart ψ hψ_diff hψ_supp hψ_dir)
  have hcell_0 : ∀ T : {S // S ∈ mesh}, T ≠ T₁ → T ≠ T₂ →
      ∀ x ∈ interior T.1.closedInterior, ψ x = 0 := fun T hne₁ hne₂ x hx ↦ by
    by_contra hne0
    exact hball_other x (hψ_sub (subset_tsupport ψ (Function.mem_support.mpr hne0))) T hne₁ hne₂ hx
  have hface_other₁ : ∀ j : Fin (d + 1), j ≠ i₁ → ∀ x ∈ simplexFace T₁.1 j, ψ x = 0 :=
    fun j hj x hx ↦ by
      by_contra hne0
      exact Set.disjoint_left.mp (hball_f1 j hj)
        (hψ_sub (subset_tsupport ψ (Function.mem_support.mpr hne0))) hx
  have hface_other₂ : ∀ j : Fin (d + 1), j ≠ i₂ → ∀ x ∈ simplexFace T₂.1 j, ψ x = 0 :=
    fun j hj x hx ↦ by
      by_contra hne0
      exact Set.disjoint_left.mp (hball_f2 j hj)
        (hψ_sub (subset_tsupport ψ (Function.mem_support.mpr hne0))) hx
  have h_ibp₁ := cell_weakSolution_ibp_on_facet data hmesh hpart hu uCells huCells
    hψ_diff hψ_supp T₁ i₁ hface_other₁
  have h_ibp₂ := cell_weakSolution_ibp_on_facet data hmesh hpart hu uCells huCells
    hψ_diff hψ_supp T₂ i₂ hface_other₂
  have hneumann_pt : ∀ b ∈ Γ_N, ∀ x ∈ simplexFace b.1 b.2, ψ x = 0 := fun b hb x hx ↦ by
    by_contra hne0
    exact (hmesh.isOpen.frontier_eq ▸
      (mem_boundaryMeshFacets_iff.mp (hpart.subset_neumann hb)).2 hx).2
      (hball_Ω (hψ_sub (subset_tsupport ψ (Function.mem_support.mpr hne0))))
  have hdiff_eq := interior_flux_jump_diff_eq data hmesh hpart uCells
    T₁ T₂ i₁ i₂ hTne hfeq hmem1 hmem2 hψ_diff hψ_supp φ rfl hcell_0 hneumann_pt h_ibp₁ h_ibp₂
  rw [hweak, sub_self] at hdiff_eq
  exact hdiff_eq.symm

/-- **Interior normal-flux continuity** for `H^2(\mathcal{T}_h)` weak solutions: on every interior
facet `F = (T₁, i₁)` with partner `F' = (T₂, i₂)`, the sum of outward normal fluxes vanishes
$\mathcal{H}^{d-1}$-a.e. on `simplexFace T₁ i₁`. -/
theorem interior_flux_jump_ae_eq_zero_of_isWeakSolution {Ω : Set Euc[d]}
    {mesh : Finset MeshSimplex[d]} {σ Q : ℝ} {Γ_D Γ_N : Finset (MeshSimplex[d] × Fin (d + 1))}
    (data : ReactionDiffusionData Ω mesh Γ_D Γ_N) (hmesh : IsConformingMesh Ω mesh σ Q)
    (hpart : IsBoundaryFacetPartition Ω mesh Γ_D Γ_N)
    {u : TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2} (hu : IsWeakSolution data hmesh hpart u)
    (uCells : ∀ T : {S // S ∈ mesh}, TauCeti.Wkp volume (simplexOpen T.1) 2 2)
    (huCells : ∀ T : {S // S ∈ mesh},
      (TauCeti.Wkp.value 2 (uCells T) : Euc[d] → ℝ) =ᵐ[volume.restrict (simplexOpen T.1)]
        (TauCeti.W1p.value u : Euc[d] → ℝ))
    {F : MeshSimplex[d] × Fin (d + 1)} (hF : F ∈ interiorMeshFacets Ω mesh) :
    (fun x ↦ cellNormalFluxTrace (data.cellK F.1) F.1 F.2
        (uCells ⟨F.1, (mem_interiorMeshFacets_iff.mp hF).1⟩) x +
      cellNormalFluxTrace (data.cellK (hmesh.interiorPartner F).1) (hmesh.interiorPartner F).1
        (hmesh.interiorPartner F).2
        (uCells ⟨(hmesh.interiorPartner F).1,
          (mem_interiorMeshFacets_iff.mp (hmesh.interiorPartner_spec hF).1).1⟩) x) =ᵐ[
      (μHE[d - 1]).restrict (simplexFace F.1 F.2)] 0 := by
  let F' := hmesh.interiorPartner F
  let hF' := (hmesh.interiorPartner_spec hF).1
  let T₁ : {S // S ∈ mesh} := ⟨F.1, (mem_interiorMeshFacets_iff.mp hF).1⟩
  let T₂ : {S // S ∈ mesh} := ⟨F'.1, (mem_interiorMeshFacets_iff.mp hF').1⟩
  have hTne : T₂ ≠ T₁ := fun h ↦
    interiorPartner_fst_ne hmesh hF (congrArg Subtype.val h)
  have hfeq : simplexFace F.1 F.2 = simplexFace F'.1 F'.2 := (hmesh.interiorPartner_spec hF).2.1
  have hmem1 : MemLp (cellNormalFluxTrace (data.cellK F.1) F.1 F.2 (uCells T₁)) 2
      ((μHE[d - 1]).restrict (simplexFace F.1 F.2)) := cellNormalFluxTrace_memLp _ _ _ _
  have hmem2 : MemLp (cellNormalFluxTrace (data.cellK F'.1) F'.1 F'.2 (uCells T₂)) 2
      ((μHE[d - 1]).restrict (simplexFace F.1 F.2)) := by
    rw [hfeq]; exact cellNormalFluxTrace_memLp _ _ _ _
  refine ae_eq_zero_simplexFace_of_local_integral_eq_zero F.1 F.2 (hmem1.add hmem2) fun x₀ hx₀ ↦ ?_
  exact interior_flux_jump_local_integral_eq_zero data hmesh hpart hu uCells huCells
    T₁ T₂ F.2 F'.2 hTne hfeq hmem1 hmem2 hx₀

private lemma neumann_flux_other_cell_zero {Ω : Set Euc[d]}
    {mesh : Finset MeshSimplex[d]} {σ Q : ℝ} {Γ_D Γ_N : Finset (MeshSimplex[d] × Fin (d + 1))}
    (data : ReactionDiffusionData Ω mesh Γ_D Γ_N) (hmesh : IsConformingMesh Ω mesh σ Q)
    {u : TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2}
    {ψ : Euc[d] → ℝ} (hψ_diff : ContDiff ℝ ∞ ψ) (hψ_supp : HasCompactSupport ψ)
    (φ : TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2)
    (hφ_eq : φ = testFunToW1p hmesh ψ hψ_diff hψ_supp)
    (T : {S // S ∈ mesh}) (hcell_0_T : EqOn ψ 0 T.1.closedInterior) :
    (∫ x in interior T.1.closedInterior,
        (data.μ * (TauCeti.W1p.value ((w1pToBrokenH1 hmesh u).cell T) x *
            TauCeti.W1p.value ((w1pToBrokenH1 hmesh φ).cell T) x) +
          ⟪data.cellK T.1 (TauCeti.W1p.gradient ((w1pToBrokenH1 hmesh u).cell T) x),
            TauCeti.W1p.gradient ((w1pToBrokenH1 hmesh φ).cell T) x⟫)) -
      ∫ x in interior T.1.closedInterior,
        data.f x * TauCeti.W1p.value ((w1pToBrokenH1 hmesh φ).cell T) x = 0 := by
  have hcoe : (simplexOpen T.1 : Set Euc[d]) = interior T.1.closedInterior := coe_simplexOpen T.1
  have hmem_int : ∀ᵐ x ∂(volume.restrict (simplexOpen T.1 : Set Euc[d])),
      x ∈ interior T.1.closedInterior := by
    rw [hcoe]; exact ae_restrict_mem isOpen_interior.measurableSet
  have hv : (TauCeti.W1p.value ((w1pToBrokenH1 hmesh φ).cell T) : Euc[d] → ℝ) =ᵐ[
      volume.restrict (interior T.1.closedInterior)] 0 := by
    have hv0 := hφ_eq ▸ testFunToW1p_cell_value_ae hmesh ψ hψ_diff hψ_supp T
    rw [← hcoe]
    filter_upwards [hv0, hmem_int] with x hx hxm
    exact hx.trans (hcell_0_T (interior_subset hxm))
  have hg : (TauCeti.W1p.gradient ((w1pToBrokenH1 hmesh φ).cell T) : Euc[d] → Euc[d]) =ᵐ[
      volume.restrict (interior T.1.closedInterior)] 0 := by
    have hg0 := hφ_eq ▸ testFunToW1p_cell_grad_ae hmesh ψ hψ_diff hψ_supp T
    rw [← hcoe]
    filter_upwards [hg0, hmem_int] with x hx hxm
    have hzero : ψ =ᶠ[𝓝 x] 0 := Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨interior T.1.closedInterior, isOpen_interior.mem_nhds hxm,
        fun y hy ↦ hcell_0_T (interior_subset hy)⟩
    have hf0 : fderiv ℝ ψ x = 0 := by rw [hzero.fderiv_eq]; simp
    have hgrad0 : ∇ ψ x = 0 := by rw [gradient, hf0, LinearIsometryEquiv.map_zero]
    exact hx.trans hgrad0
  have hz1 : ∫ x in interior T.1.closedInterior,
      (data.μ * (TauCeti.W1p.value ((w1pToBrokenH1 hmesh u).cell T) x *
          TauCeti.W1p.value ((w1pToBrokenH1 hmesh φ).cell T) x) +
        ⟪data.cellK T.1 (TauCeti.W1p.gradient ((w1pToBrokenH1 hmesh u).cell T) x),
          TauCeti.W1p.gradient ((w1pToBrokenH1 hmesh φ).cell T) x⟫) = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hv, hg] with x hvx hgx
    have hvx' : TauCeti.W1p.value ((w1pToBrokenH1 hmesh φ).cell T) x = 0 := hvx
    have hgx' : TauCeti.W1p.gradient ((w1pToBrokenH1 hmesh φ).cell T) x = 0 := hgx
    rw [hvx', hgx', mul_zero, mul_zero, inner_zero_right, add_zero]; rfl
  have hz2 : ∫ x in interior T.1.closedInterior,
      data.f x * TauCeti.W1p.value ((w1pToBrokenH1 hmesh φ).cell T) x = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hv] with x hvx
    have hvx' : TauCeti.W1p.value ((w1pToBrokenH1 hmesh φ).cell T) x = 0 := hvx
    rw [hvx', mul_zero]; rfl
  rw [hz1, hz2, sub_zero]

private lemma neumann_flux_cont_cell_eq {Ω : Set Euc[d]}
    {mesh : Finset MeshSimplex[d]} {σ Q : ℝ} {Γ_D Γ_N : Finset (MeshSimplex[d] × Fin (d + 1))}
    (data : ReactionDiffusionData Ω mesh Γ_D Γ_N) (hmesh : IsConformingMesh Ω mesh σ Q)
    (hpart : IsBoundaryFacetPartition Ω mesh Γ_D Γ_N)
    {u : TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2} (hu : IsWeakSolution data hmesh hpart u)
    (uCells : ∀ T : {S // S ∈ mesh}, TauCeti.Wkp volume (simplexOpen T.1) 2 2)
    (huCells : ∀ T : {S // S ∈ mesh},
      (TauCeti.Wkp.value 2 (uCells T) : Euc[d] → ℝ) =ᵐ[volume.restrict (simplexOpen T.1)]
        (TauCeti.W1p.value u : Euc[d] → ℝ))
    {b₀ : MeshSimplex[d] × Fin (d + 1)} (hb₀ : b₀ ∈ Γ_N)
    {ψ : Euc[d] → ℝ} (hψ_diff : ContDiff ℝ ∞ ψ) (hψ_supp : HasCompactSupport ψ)
    (φ : TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2)
    (hφ_eq : φ = testFunToW1p hmesh ψ hψ_diff hψ_supp)
    (hcell_0 : ∀ T : {S // S ∈ mesh},
      T ≠ ⟨b₀.1, (mem_boundaryMeshFacets_iff.mp (hpart.subset_neumann hb₀)).1⟩ →
      EqOn ψ 0 T.1.closedInterior)
    (hface_0 : ∀ j : Fin (d + 1), j ≠ b₀.2 → EqOn ψ 0 (simplexFace b₀.1 j)) :
    contBilinear data hmesh u φ -
      ∑ T ∈ mesh.attach, ∫ x in interior T.1.closedInterior,
        data.f x * TauCeti.W1p.value ((w1pToBrokenH1 hmesh φ).cell T) x =
      ∫ x in simplexFace b₀.1 b₀.2,
        ψ x * cellNormalFluxTrace (data.cellK b₀.1) b₀.1 b₀.2
          (uCells ⟨b₀.1, (mem_boundaryMeshFacets_iff.mp (hpart.subset_neumann hb₀)).1⟩) x
          ∂μHE[d - 1] := by
  let T₀ : {S // S ∈ mesh} := ⟨b₀.1, (mem_boundaryMeshFacets_iff.mp (hpart.subset_neumann hb₀)).1⟩
  have hibp := setIntegral_cell_inner_K_grad_eq (data.cellK b₀.1) (data.kSymm b₀.1 T₀.2) b₀.1
    (uCells T₀) ((w1pToBrokenH1 hmesh φ).cell T₀)
  have hgrad_eq : (TauCeti.W1p.gradient ((w1pToBrokenH1 hmesh u).cell T₀) : Euc[d] → Euc[d]) =
      (TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 (uCells T₀) :
        TauCeti.W1p volume (simplexOpen b₀.1) 2) : Euc[d] → Euc[d]) := by
    rw [lowerOrder_uCells_eq_cell hmesh u (uCells T₀) (huCells T₀)]
  have hpde := ae_eq_cellWeakDivKGrad_of_isWeakSolution data hmesh hpart hu uCells huCells T₀
  have hrhs_ibp : ∑ j : Fin (d + 1), ∫ x in simplexFace b₀.1 j,
        (TauCeti.W1p.polyhedronFacetTrace (p := 2) ENNReal.ofNat_ne_top
          (isBounded_simplexOpen b₀.1) j ((w1pToBrokenH1 hmesh φ).cell T₀) x) *
          cellNormalFluxTrace (data.cellK b₀.1) b₀.1 j (uCells T₀) x ∂μHE[d - 1] =
      ∫ x in simplexFace b₀.1 b₀.2,
        ψ x * cellNormalFluxTrace (data.cellK b₀.1) b₀.1 b₀.2 (uCells T₀) x ∂μHE[d - 1] := by
    rw [Finset.sum_eq_single b₀.2]
    · have htr := hφ_eq ▸ testFunToW1p_facetTrace_ae hmesh ψ hψ_diff hψ_supp T₀ b₀.2
      refine integral_congr_ae ?_
      filter_upwards [htr] with x hx
      exact congrArg (· * cellNormalFluxTrace (data.cellK b₀.1) b₀.1 b₀.2 (uCells T₀) x) hx
    · intro j _ hj
      refine integral_eq_zero_of_ae ?_
      have htr := hφ_eq ▸ testFunToW1p_facetTrace_ae hmesh ψ hψ_diff hψ_supp T₀ j
      filter_upwards [htr, ae_restrict_mem (measurableSet_simplexFace b₀.1 j)] with x hx hxm
      have htr0 : (TauCeti.W1p.polyhedronFacetTrace (p := 2) ENNReal.ofNat_ne_top
          (isBounded_simplexOpen b₀.1) j ((w1pToBrokenH1 hmesh φ).cell T₀) : Euc[d] → ℝ) x = 0 :=
        hx.trans (hface_0 j hj hxm)
      rw [htr0, zero_mul]; rfl
    · intro h; exact (h (Finset.mem_univ b₀.2)).elim
  rw [hrhs_ibp] at hibp
  have hcb_eq : contBilinear data hmesh u φ =
      ∑ T ∈ mesh.attach, ∫ x in interior T.1.closedInterior,
        (data.μ * (TauCeti.W1p.value ((w1pToBrokenH1 hmesh u).cell T) x *
            TauCeti.W1p.value ((w1pToBrokenH1 hmesh φ).cell T) x) +
          ⟪data.cellK T.1 (TauCeti.W1p.gradient ((w1pToBrokenH1 hmesh u).cell T) x),
            TauCeti.W1p.gradient ((w1pToBrokenH1 hmesh φ).cell T) x⟫) := rfl
  rw [hcb_eq, ← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single T₀]
  · have : IsFiniteMeasure (volume.restrict (simplexOpen b₀.1 : Set Euc[d])) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact (isBounded_simplexOpen b₀.1).measure_lt_top⟩
    have hμ_int : Integrable (fun x ↦ data.μ * (TauCeti.W1p.value
          ((w1pToBrokenH1 hmesh u).cell T₀) x *
          TauCeti.W1p.value ((w1pToBrokenH1 hmesh φ).cell T₀) x))
        (volume.restrict (simplexOpen b₀.1 : Set Euc[d])) :=
      ((Lp.memLp _).integrable_mul (Lp.memLp _)).const_mul data.μ
    have hk_int : Integrable (fun x ↦ ⟪data.cellK b₀.1 (TauCeti.W1p.gradient
          ((w1pToBrokenH1 hmesh u).cell T₀) x),
          TauCeti.W1p.gradient ((w1pToBrokenH1 hmesh φ).cell T₀) x⟫)
        (volume.restrict (simplexOpen b₀.1 : Set Euc[d])) := by
      have hKgrad_coe := lpCompCLM_coeFn (data.cellK b₀.1)
        (TauCeti.W1p.gradient ((w1pToBrokenH1 hmesh u).cell T₀))
      refine (L2.integrable_inner (lpCompCLM (data.cellK b₀.1)
        (TauCeti.W1p.gradient ((w1pToBrokenH1 hmesh u).cell T₀)))
        (TauCeti.W1p.gradient ((w1pToBrokenH1 hmesh φ).cell T₀))).congr ?_
      filter_upwards [hKgrad_coe] with x hx; rw [hx]
    have hf_int : Integrable (fun x ↦ data.f x *
          TauCeti.W1p.value ((w1pToBrokenH1 hmesh φ).cell T₀) x)
        (volume.restrict (simplexOpen b₀.1 : Set Euc[d])) :=
      (data.hf.mono_measure (Measure.restrict_mono (by
        rw [coe_simplexOpen]; exact hmesh.interior_subset T₀.2) le_rfl)).integrable_mul
        (Lp.memLp _)
    have hsub_eq : ∫ x in simplexOpen b₀.1,
          ((data.μ * (TauCeti.W1p.value ((w1pToBrokenH1 hmesh u).cell T₀) x *
            TauCeti.W1p.value ((w1pToBrokenH1 hmesh φ).cell T₀) x) +
            ⟪data.cellK b₀.1 (TauCeti.W1p.gradient ((w1pToBrokenH1 hmesh u).cell T₀) x),
              TauCeti.W1p.gradient ((w1pToBrokenH1 hmesh φ).cell T₀) x⟫) -
            data.f x * TauCeti.W1p.value ((w1pToBrokenH1 hmesh φ).cell T₀) x) =
        ∫ x in simplexOpen b₀.1,
          (⟪data.cellK b₀.1 (TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 (uCells T₀) :
              TauCeti.W1p volume (simplexOpen b₀.1) 2) x),
            TauCeti.W1p.gradient ((w1pToBrokenH1 hmesh φ).cell T₀) x⟫ +
          TauCeti.W1p.value ((w1pToBrokenH1 hmesh φ).cell T₀) x *
            cellWeakDivKGrad (data.cellK b₀.1) b₀.1 (uCells T₀) x) := by
      have hu2 : (TauCeti.W1p.value ((w1pToBrokenH1 hmesh u).cell T₀) : Euc[d] → ℝ) =ᵐ[
          volume.restrict (simplexOpen b₀.1)] (TauCeti.W1p.value u : Euc[d] → ℝ) := by
        rw [w1pToBrokenH1_cell]
        exact TauCeti.W1p.value_restrictL_ae (simplexOpen_le_domain hmesh T₀.2) u
      refine integral_congr_ae ?_
      filter_upwards [hpde, huCells T₀, hu2] with x hpx h1 h2
      rw [hgrad_eq, ← hpx, h2, ← h1]; ring
    have hμk : Integrable (fun x ↦ data.μ * (TauCeti.W1p.value
            ((w1pToBrokenH1 hmesh u).cell T₀) x *
            TauCeti.W1p.value ((w1pToBrokenH1 hmesh φ).cell T₀) x) +
          ⟪data.cellK b₀.1 (TauCeti.W1p.gradient ((w1pToBrokenH1 hmesh u).cell T₀) x),
            TauCeti.W1p.gradient ((w1pToBrokenH1 hmesh φ).cell T₀) x⟫)
        (volume.restrict (simplexOpen b₀.1 : Set Euc[d])) := hμ_int.add hk_int
    rw [← coe_simplexOpen b₀.1, ← integral_sub hμk hf_int, hsub_eq]
    exact hibp
  · intro T _ hTne
    exact neumann_flux_other_cell_zero data hmesh hψ_diff hψ_supp φ hφ_eq T (hcell_0 T hTne)
  · intro h; exact (h (Finset.mem_attach _ T₀)).elim

private lemma neumann_flux_local_integral_eq_zero {Ω : Set Euc[d]}
    {mesh : Finset MeshSimplex[d]} {σ Q : ℝ} {Γ_D Γ_N : Finset (MeshSimplex[d] × Fin (d + 1))}
    (data : ReactionDiffusionData Ω mesh Γ_D Γ_N) (hmesh : IsConformingMesh Ω mesh σ Q)
    (hface : IsFaceToFaceMesh mesh) (hpart : IsBoundaryFacetPartition Ω mesh Γ_D Γ_N)
    {u : TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2} (hu : IsWeakSolution data hmesh hpart u)
    (uCells : ∀ T : {S // S ∈ mesh}, TauCeti.Wkp volume (simplexOpen T.1) 2 2)
    (huCells : ∀ T : {S // S ∈ mesh},
      (TauCeti.Wkp.value 2 (uCells T) : Euc[d] → ℝ) =ᵐ[volume.restrict (simplexOpen T.1)]
        (TauCeti.W1p.value u : Euc[d] → ℝ))
    {b₀ : MeshSimplex[d] × Fin (d + 1)} (hb₀ : b₀ ∈ Γ_N)
    (hmem_flux : MemLp (cellNormalFluxTrace (data.cellK b₀.1) b₀.1 b₀.2
        (uCells ⟨b₀.1, (mem_boundaryMeshFacets_iff.mp (hpart.subset_neumann hb₀)).1⟩)) 2
      ((μHE[d - 1]).restrict (simplexFace b₀.1 b₀.2)))
    (hmem_gN : MemLp data.gN 2 ((μHE[d - 1]).restrict (simplexFace b₀.1 b₀.2)))
    {x₀ : Euc[d]} (hx₀ : x₀ ∈ openSimplexFace b₀.1 b₀.2) :
    ∃ δ > 0, ∀ ψ : Euc[d] → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ Metric.ball x₀ δ →
      ∫ x in simplexFace b₀.1 b₀.2,
        ψ x * (cellNormalFluxTrace (data.cellK b₀.1) b₀.1 b₀.2
            (uCells ⟨b₀.1, (mem_boundaryMeshFacets_iff.mp (hpart.subset_neumann hb₀)).1⟩) x -
          data.gN x) ∂μHE[d - 1] = 0 := by
  classical
  let T₀ : {S // S ∈ mesh} := ⟨b₀.1, (mem_boundaryMeshFacets_iff.mp (hpart.subset_neumann hb₀)).1⟩
  have hdisj_other : ∀ T : {S // S ∈ mesh}, T ≠ T₀ → x₀ ∉ T.1.closedInterior := by
    intro T hne hxT
    exact Set.disjoint_left.mp (disjoint_closedInterior_openSimplexFace_of_mem_boundary
      hmesh hface T₀.2 T.2 (Subtype.coe_ne_coe.mpr hne) (hpart.subset_neumann hb₀)) hxT hx₀
  have hclosed_union : IsClosed ((⋃ T ∈ (mesh.attach.erase T₀), T.1.closedInterior) ∪
      (⋃ j ∈ Finset.univ.erase b₀.2, simplexFace b₀.1 j)) :=
    (isClosed_biUnion_finset fun T _ ↦ isClosed_closedInterior T.1).union
      (isClosed_biUnion_finset fun j _ ↦ isClosed_simplexFace b₀.1 j)
  have hx₀_not : x₀ ∉ ((⋃ T ∈ (mesh.attach.erase T₀), T.1.closedInterior) ∪
      (⋃ j ∈ Finset.univ.erase b₀.2, simplexFace b₀.1 j)) := by
    rintro (h | h) <;> simp only [Set.mem_iUnion, Finset.mem_erase, Finset.mem_attach,
      Finset.mem_univ, and_true] at h
    · obtain ⟨T, hTne, hxT⟩ := h; exact hdisj_other T hTne hxT
    · obtain ⟨j, hj, hxj⟩ := h; exact (hx₀.2 j hj).ne' hxj.2
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hclosed_union.isOpen_compl x₀ hx₀_not
  refine ⟨δ, hδ, fun ψ hψ_diff hψ_supp hψ_sub ↦ ?_⟩
  have hcell_0 : ∀ T : {S // S ∈ mesh}, T ≠ T₀ → EqOn ψ 0 T.1.closedInterior := by
    intro T hne x hx
    by_contra hne0
    exact hball (hψ_sub (subset_tsupport ψ (Function.mem_support.mpr hne0)))
      (Or.inl (Set.mem_iUnion₂.mpr ⟨T, Finset.mem_erase.mpr ⟨hne, Finset.mem_attach _ T⟩, hx⟩))
  have hface_0 : ∀ j : Fin (d + 1), j ≠ b₀.2 → EqOn ψ 0 (simplexFace b₀.1 j) := by
    intro j hj x hx
    by_contra hne0
    exact hball (hψ_sub (subset_tsupport ψ (Function.mem_support.mpr hne0)))
      (Or.inr (Set.mem_iUnion₂.mpr ⟨j, Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩, hx⟩))
  have hbnd_0 : ∀ b : MeshSimplex[d] × Fin (d + 1), b ∈ boundaryMeshFacets Ω mesh → b ≠ b₀ →
      EqOn ψ 0 (simplexFace b.1 b.2) := by
    intro b hb_mem hne x hx
    by_cases hTb : b.1 = b₀.1
    · have hj : b.2 ≠ b₀.2 := fun heq ↦ hne (Prod.ext hTb heq)
      exact hface_0 b.2 hj (hTb ▸ hx)
    · have hbT : b.1 ∈ mesh := (mem_boundaryMeshFacets_iff.mp hb_mem).1
      exact hcell_0 ⟨b.1, hbT⟩ (fun heq ↦ hTb (congrArg Subtype.val heq)) hx.1
  have hψ_dir : ∀ b ∈ Γ_D, ∀ x ∈ simplexFace b.1 b.2, ψ x = 0 := fun b hb x hx ↦
    hbnd_0 b (hpart.subset_dirichlet hb)
      (fun heq ↦ Finset.disjoint_left.mp hpart.disjoint hb (heq ▸ hb₀)) hx
  let φ := testFunToW1p hmesh ψ hψ_diff hψ_supp
  have hweak := hu.2 φ (testFunToW1p_mem_dirichletZero hmesh hpart ψ hψ_diff hψ_supp hψ_dir)
  have hcont_cell := neumann_flux_cont_cell_eq data hmesh hpart hu uCells huCells hb₀
    hψ_diff hψ_supp φ rfl hcell_0 hface_0
  have hneumann_sum : ∑ b ∈ Γ_N.attach, ∫ x in simplexFace b.1.1 b.1.2,
        data.gN x * (w1pToBrokenH1 hmesh φ).facetTrace
          ⟨b.1.1, (mem_boundaryMeshFacets_iff.mp (hpart.subset_neumann b.2)).1⟩ b.1.2 x
          ∂μHE[d - 1] =
      ∫ x in simplexFace b₀.1 b₀.2, ψ x * data.gN x ∂μHE[d - 1] := by
    rw [Finset.sum_eq_single ⟨b₀, hb₀⟩]
    · have htr := testFunToW1p_facetTrace_ae hmesh ψ hψ_diff hψ_supp T₀ b₀.2
      refine integral_congr_ae ?_
      filter_upwards [htr] with x hx
      have hfx : (w1pToBrokenH1 hmesh φ).facetTrace T₀ b₀.2 x = ψ x := hx
      rw [hfx, mul_comm]
    · intro b _ hbne
      refine integral_eq_zero_of_ae ?_
      have htr := testFunToW1p_facetTrace_ae hmesh ψ hψ_diff hψ_supp
        ⟨b.1.1, (mem_boundaryMeshFacets_iff.mp (hpart.subset_neumann b.2)).1⟩ b.1.2
      filter_upwards [htr, ae_restrict_mem (measurableSet_simplexFace b.1.1 b.1.2)] with x hx hxm
      have hfx : (w1pToBrokenH1 hmesh φ).facetTrace
          ⟨b.1.1, (mem_boundaryMeshFacets_iff.mp (hpart.subset_neumann b.2)).1⟩ b.1.2 x = 0 :=
        hx.trans (hbnd_0 b.1 (hpart.subset_neumann b.2) (fun heq ↦ hbne (Subtype.ext heq)) hxm)
      rw [hfx, mul_zero]; rfl
    · intro h; exact (h (Finset.mem_attach _ ⟨b₀, hb₀⟩)).elim
  have : IsFiniteMeasure ((μHE[d - 1] : Measure Euc[d]).restrict (simplexFace b₀.1 b₀.2)) :=
    ⟨by
      rw [Measure.restrict_apply_univ]
      exact euclideanHausdorffMeasure_simplexFace_lt_top b₀.1 b₀.2⟩
  obtain ⟨M_ψ, hM_ψ⟩ := hψ_supp.exists_bound_of_continuous hψ_diff.continuous
  have hψ_mem : MemLp ψ 2 ((μHE[d - 1] : Measure Euc[d]).restrict (simplexFace b₀.1 b₀.2)) :=
    MemLp.of_bound hψ_diff.continuous.aestronglyMeasurable M_ψ (.of_forall hM_ψ)
  have heq_fn : (fun x ↦ ψ x * (cellNormalFluxTrace (data.cellK b₀.1) b₀.1 b₀.2 (uCells T₀) x -
        data.gN x)) =
      fun x ↦ ψ x * cellNormalFluxTrace (data.cellK b₀.1) b₀.1 b₀.2 (uCells T₀) x -
        ψ x * data.gN x := by
    ext x; ring
  have hf1 : Integrable
      (fun x ↦ ψ x * cellNormalFluxTrace (data.cellK b₀.1) b₀.1 b₀.2 (uCells T₀) x)
      ((μHE[d - 1] : Measure Euc[d]).restrict (simplexFace b₀.1 b₀.2)) :=
    hψ_mem.integrable_mul hmem_flux
  have hf2 : Integrable (fun x ↦ ψ x * data.gN x)
      ((μHE[d - 1] : Measure Euc[d]).restrict (simplexFace b₀.1 b₀.2)) :=
    hψ_mem.integrable_mul hmem_gN
  rw [heq_fn, integral_sub hf1 hf2]
  rw [← hcont_cell, ← hneumann_sum]
  have hcr_eq : contRhs data hmesh hpart (w1pToBrokenH1 hmesh φ) =
      (∑ T ∈ mesh.attach, ∫ x in interior T.1.closedInterior,
          data.f x * TauCeti.W1p.value ((w1pToBrokenH1 hmesh φ).cell T) x) +
        ∑ b ∈ Γ_N.attach, ∫ x in simplexFace b.1.1 b.1.2,
          data.gN x * (w1pToBrokenH1 hmesh φ).facetTrace
            ⟨b.1.1, (mem_boundaryMeshFacets_iff.mp (hpart.subset_neumann b.2)).1⟩ b.1.2 x
            ∂μHE[d - 1] := rfl
  rw [sub_sub, ← hcr_eq, hweak, sub_self]

/-- **Neumann boundary flux consistency** for `H^2(\mathcal{T}_h)` weak solutions: on every
Neumann boundary facet `(T, i) ∈ Γ_N`, the cellwise normal flux trace equals `g_N`
$\mathcal{H}^{d-1}$-a.e. on `simplexFace T i`. -/
theorem neumann_flux_ae_eq_of_isWeakSolution {Ω : Set Euc[d]}
    {mesh : Finset MeshSimplex[d]} {σ Q : ℝ} {Γ_D Γ_N : Finset (MeshSimplex[d] × Fin (d + 1))}
    (data : ReactionDiffusionData Ω mesh Γ_D Γ_N) (hmesh : IsConformingMesh Ω mesh σ Q)
    (hface : IsFaceToFaceMesh mesh) (hpart : IsBoundaryFacetPartition Ω mesh Γ_D Γ_N)
    {u : TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2} (hu : IsWeakSolution data hmesh hpart u)
    (uCells : ∀ T : {S // S ∈ mesh}, TauCeti.Wkp volume (simplexOpen T.1) 2 2)
    (huCells : ∀ T : {S // S ∈ mesh},
      (TauCeti.Wkp.value 2 (uCells T) : Euc[d] → ℝ) =ᵐ[volume.restrict (simplexOpen T.1)]
        (TauCeti.W1p.value u : Euc[d] → ℝ))
    {b₀ : MeshSimplex[d] × Fin (d + 1)} (hb₀ : b₀ ∈ Γ_N) :
    cellNormalFluxTrace (data.cellK b₀.1) b₀.1 b₀.2
        (uCells ⟨b₀.1, (mem_boundaryMeshFacets_iff.mp (hpart.subset_neumann hb₀)).1⟩) =ᵐ[
      (μHE[d - 1]).restrict (simplexFace b₀.1 b₀.2)] data.gN := by
  let T₀ : {S // S ∈ mesh} := ⟨b₀.1, (mem_boundaryMeshFacets_iff.mp (hpart.subset_neumann hb₀)).1⟩
  have hmem_flux : MemLp (cellNormalFluxTrace (data.cellK b₀.1) b₀.1 b₀.2 (uCells T₀)) 2
      ((μHE[d - 1]).restrict (simplexFace b₀.1 b₀.2)) := cellNormalFluxTrace_memLp _ _ _ _
  have hmem_gN : MemLp data.gN 2 ((μHE[d - 1]).restrict (simplexFace b₀.1 b₀.2)) :=
    data.hgN b₀ hb₀
  suffices h : (fun x ↦ cellNormalFluxTrace (data.cellK b₀.1) b₀.1 b₀.2 (uCells T₀) x -
        data.gN x) =ᵐ[(μHE[d - 1]).restrict (simplexFace b₀.1 b₀.2)] 0 by
    filter_upwards [h] with x hx; exact sub_eq_zero.mp hx
  refine ae_eq_zero_simplexFace_of_local_integral_eq_zero b₀.1 b₀.2 (hmem_flux.sub hmem_gN)
    fun x₀ hx₀ ↦ ?_
  exact neumann_flux_local_integral_eq_zero data hmesh hface hpart hu uCells huCells hb₀
    hmem_flux hmem_gN hx₀

end WeakSolutionConsistency

end Papers.arxiv_2611_13588

end



