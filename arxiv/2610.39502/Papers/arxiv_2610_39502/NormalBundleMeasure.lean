module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pratyay Datta, Aniruddha Deshmukh, Ashisha
   Kumar, "On certain mapping properties of a weighted totally geodesic $k$-plane transform on
   the real hyperbolic space", arXiv:2610.39502, https://arxiv.org/abs/2610.39502v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_39502.HyperbolicGeometry

/-!
# Grassmannian Normal Bundle Identification on `Ξ_k(ℍ^{m+1})`

This module continues the Section 2 preliminaries of Datta, Deshmukh, and Kumar
(`arXiv:2610.39502v1`), constructing in Lean with standard axioms the Grassmannian normal bundle
identification `XiKNormalBundle`, `xiKNormalBundleEquiv` between `Ξ_k(ℍ^{m+1})` (`XiK m k`) and
`{(P, u) ∈ Gr_k(ℝ^{m+1}) × ℝ^{m+1} | P u = 0}`, equipping `XiK m k` with its canonical
second-countable Hausdorff Borel structure so that `‖u‖ = distOriginXiK ξ`, `O(m + 1)` acts via
`(Q • P, Q u)`, and `LorentzGroup m` acts continuously and Borel measurably.

## Main declarations

* `Papers.arxiv_2610_39502.XiKNormalBundle`, `Papers.arxiv_2610_39502.xiKNormalVec`,
  `Papers.arxiv_2610_39502.xiKNormalBundleEquiv`,
  `Papers.arxiv_2610_39502.xiKNormalBundleHomeomorph`,
  `Papers.arxiv_2610_39502.xiKNormalBundleMeasurableEquiv`.
* `Papers.arxiv_2610_39502.instTopologicalSpaceXiK`,
  `Papers.arxiv_2610_39502.instSecondCountableTopologyXiK`,
  `Papers.arxiv_2610_39502.instT2SpaceXiK`,
  `Papers.arxiv_2610_39502.instMeasurableSpaceXiK`,
  `Papers.arxiv_2610_39502.instBorelSpaceXiK`.
* `Papers.arxiv_2610_39502.continuous_orthActXiK`,
  `Papers.arxiv_2610_39502.measurable_orthActXiK`,
  `Papers.arxiv_2610_39502.continuous_distOriginXiK`,
  `Papers.arxiv_2610_39502.measurable_distOriginXiK`,
  `Papers.arxiv_2610_39502.continuous_lorentzActXiK`,
  `Papers.arxiv_2610_39502.measurable_lorentzActXiK`.

## Source correspondence

* Section 2 (`\label{HyperbolicSpacePreliminariesSection}`, lines 162–188):
  * Proposition 2.7: `XiKNormalBundle`, `xiKNormalBundleEquiv`,
    `instTopologicalSpaceXiK`, `instMeasurableSpaceXiK`, `continuous_orthActXiK`.

## Formalization Notes

None in this module.
-/

public section

noncomputable section

open Bundle Manifold MeasureTheory Metric Set Filter Topology
open TauCeti TauCeti.Manifold TauCeti.Mostow
open scoped ENNReal InnerProductSpace Manifold Matrix Real

namespace Papers.arxiv_2610_39502

/-! ### 1. Grassmannian Normal Bundle `{(P, u) ∈ Gr_k(ℝ^{m+1}) × ℝ^{m+1} | P u = 0}` -/

/-- The Grassmannian normal bundle `{(P, u) ∈ Gr_k(ℝ^{m+1}) × ℝ^{m+1} | P u = 0}` modeling
`Ξ_k(ℍ^{m+1})` via orthogonal `k`-plane projections `P` and normal tangent vectors
`u ∈ (range P)ᗮ`. -/
abbrev XiKNormalBundle (m k : ℕ) : Type :=
  {p : projectionGrassmannian (EuclideanSpace ℝ (Fin (m + 1))) k ×
      EuclideanSpace ℝ (Fin (m + 1)) // p.1.1 p.2 = 0}

private lemma mem_orthogonal_range_iff_proj_eq_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {W : Submodule ℝ E} {u : E} :
    u ∈ Wᗮ ↔ W.starProjection u = 0 := by
  constructor
  · intro hu
    refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero (Submodule.zero_mem W) ?_
    intro w hw
    rw [sub_zero]
    exact (Submodule.mem_orthogonal' W u).mp hu w hw
  · intro hu
    rw [Submodule.mem_orthogonal']
    intro w hw
    have hmem : u - W.starProjection u ∈ Wᗮ := Submodule.sub_starProjection_mem_orthogonal u
    rw [hu, sub_zero] at hmem
    exact (Submodule.mem_orthogonal' W u).mp hmem w hw

/-- Normal tangent vector `u_ξ ∈ (xiKSlice ξ)ᗮ` at `hypOrigin m` pointing toward `originFoot ξ`
with `‖u_ξ‖ = distOriginXiK ξ`. -/
def xiKNormalVec {m k : ℕ} (ξ : XiK m k) : EuclideanSpace ℝ (Fin (m + 1)) :=
  let y := (originFoot ξ).ofWithMetric
  if y = 0 then 0 else (Real.arsinh ‖y‖ / ‖y‖) • y

theorem xiKNormalVec_mem_slice_orth {m k : ℕ} (ξ : XiK m k) :
    xiKNormalVec ξ ∈ (xiKSlice ξ)ᗮ := by
  dsimp only [xiKNormalVec]
  split_ifs with h0
  · exact Submodule.zero_mem _
  · exact (xiKSlice ξ)ᗮ.smul_mem _ (originFoot_ofWithMetric_mem_slice_orth ξ)

@[simp]
theorem norm_xiKNormalVec {m k : ℕ} (ξ : XiK m k) :
    ‖xiKNormalVec ξ‖ = distOriginXiK ξ := by
  dsimp only [xiKNormalVec]
  rw [distOriginXiK_def, hypDist_hypOrigin]
  set y := (originFoot ξ).ofWithMetric
  by_cases hy : y = 0
  · simp [hy]
  · simp only [hy, ↓reduceIte, norm_smul, Real.norm_eq_abs]
    have hyn : 0 < ‖y‖ := norm_pos_iff.mpr hy
    have hars : 0 < Real.arsinh ‖y‖ := Real.arsinh_pos_iff.mpr hyn
    rw [abs_of_pos (div_pos hars hyn), div_mul_cancel₀ _ hyn.ne']

theorem sinh_smul_xiKNormalVec {m k : ℕ} (ξ : XiK m k) :
    (if xiKNormalVec ξ = 0 then 0
      else (Real.sinh ‖xiKNormalVec ξ‖ / ‖xiKNormalVec ξ‖) • xiKNormalVec ξ) =
      (originFoot ξ).ofWithMetric := by
  set y := (originFoot ξ).ofWithMetric
  by_cases hy : y = 0
  · have hu0 : xiKNormalVec ξ = 0 := by
      dsimp only [xiKNormalVec]
      exact ite_eq_left hy
    rw [ite_eq_left hu0]
    exact hy.symm
  · have hyn : 0 < ‖y‖ := norm_pos_iff.mpr hy
    have hars : 0 < Real.arsinh ‖y‖ := Real.arsinh_pos_iff.mpr hyn
    have hu : xiKNormalVec ξ = (Real.arsinh ‖y‖ / ‖y‖) • y := by
      change (if y = 0 then 0 else (Real.arsinh ‖y‖ / ‖y‖) • y) = _
      rw [ite_eq_right hy]
    have hu_ne : xiKNormalVec ξ ≠ 0 := by
      rw [hu]; exact smul_ne_zero (div_pos hars hyn).ne' hy
    rw [ite_eq_right hu_ne, norm_xiKNormalVec, distOriginXiK_def, hypDist_hypOrigin,
      Real.sinh_arsinh, hu, smul_smul]
    rw [show ‖y‖ / Real.arsinh ‖y‖ * (Real.arsinh ‖y‖ / ‖y‖) = 1 by
      field_simp [hyn.ne', hars.ne'], one_smul]

private def normalBundleToXiK {m k : ℕ} (p : XiKNormalBundle m k) : XiK m k :=
  let P := p.1.1
  let u := p.1.2
  let V := LinearMap.range P.1.toLinearMap
  let y : EuclideanSpace ℝ (Fin (m + 1)) :=
    if u = 0 then 0 else (Real.sinh ‖u‖ / ‖u‖) • u
  let W : Submodule ℝ (ℝ × EuclideanSpace ℝ (Fin (m + 1))) :=
    (ℝ ∙ hypLift y) ⊔ V.map (LinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin (m + 1))))
  have hdisj : Disjoint (ℝ ∙ hypLift y)
      (V.map (LinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin (m + 1))))) := by
    refine Submodule.disjoint_def.mpr fun w hw1 hw2 ↦ ?_
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hw1
    obtain ⟨v, _, hv⟩ := hw2
    have hfst : a * hypTime y = 0 := by
      have h1 := congrArg Prod.fst hv
      simpa [hypLift_fst] using h1.symm
    rcases mul_eq_zero.mp hfst with rfl | ht0
    · simp
    · exact absurd ht0 (hypTime_pos y).ne'
  have hdim : Module.finrank ℝ W = k + 1 := by
    have hV : Module.finrank ℝ V = k := finrank_range_of_mem_projectionGrassmannian P.2
    have hVmap : Module.finrank ℝ
        (V.map (LinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin (m + 1))))) = k := by
      rw [← (Submodule.equivMapOfInjective
        (LinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin (m + 1))))
        (LinearMap.inr_injective (R := ℝ) (M := ℝ)
          (M₂ := EuclideanSpace ℝ (Fin (m + 1)))) V).finrank_eq, hV]
    have hfin := Submodule.finrank_sup_add_finrank_inf_eq
      (ℝ ∙ hypLift y) (V.map (LinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin (m + 1)))))
    have hne : hypLift y ≠ 0 := by
      intro h0
      have h1 := congrArg Prod.fst h0
      rw [hypLift_fst] at h1
      exact (hypTime_pos y).ne' h1
    rw [hdisj.eq_bot, finrank_bot, add_zero, finrank_span_singleton hne, hVmap] at hfin
    exact hfin.trans (Nat.add_comm 1 k)
  have htime : TauCeti.Hyperboloid.IsTimelikeSubspace W := by
    rw [TauCeti.Hyperboloid.isTimelikeSubspace_iff]
    refine ⟨hypLift y, Submodule.mem_sup_left (Submodule.mem_span_singleton_self _), ?_⟩
    rw [lorentzForm_hypLift_self]
    norm_num
  ⟨W, hdim, htime⟩

private lemma xiKSlice_normalBundleToXiK {m k : ℕ} (p : XiKNormalBundle m k) :
    xiKSlice (normalBundleToXiK p) = LinearMap.range p.1.1.1.toLinearMap := by
  let P := p.1.1
  let u := p.1.2
  let V := LinearMap.range P.1.toLinearMap
  let y : EuclideanSpace ℝ (Fin (m + 1)) :=
    if u = 0 then 0 else (Real.sinh ‖u‖ / ‖u‖) • u
  ext v
  rw [mem_xiKSlice_iff]
  change ((0 : ℝ), v) ∈ (ℝ ∙ hypLift y) ⊔
      V.map (LinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin (m + 1)))) ↔ v ∈ V
  constructor
  · intro hv
    obtain ⟨w₁, hw₁, w₂, hw₂, hsum⟩ := Submodule.mem_sup.mp hv
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hw₁
    obtain ⟨v', hv', rfl⟩ := hw₂
    have hfst : a * hypTime y = 0 := by
      have h := congrArg Prod.fst hsum
      simpa [hypLift_fst] using h
    rcases mul_eq_zero.mp hfst with rfl | ht0
    · have hsnd : v' = v := by
        have h := congrArg Prod.snd hsum
        simpa using h
      exact hsnd ▸ hv'
    · exact absurd ht0 (hypTime_pos y).ne'
  · intro hv
    exact Submodule.mem_sup_right ⟨v, hv, rfl⟩

private lemma originFoot_normalBundleToXiK {m k : ℕ} (p : XiKNormalBundle m k) :
    (originFoot (normalBundleToXiK p)).ofWithMetric =
      (if p.1.2 = 0 then 0 else (Real.sinh ‖p.1.2‖ / ‖p.1.2‖) • p.1.2) := by
  let P := p.1.1
  let u := p.1.2
  let V := LinearMap.range P.1.toLinearMap
  let y : EuclideanSpace ℝ (Fin (m + 1)) :=
    if u = 0 then 0 else (Real.sinh ‖u‖ / ‖u‖) • u
  have huV : u ∈ Vᗮ := by
    rw [mem_orthogonal_range_iff_proj_eq_zero,
      starProjection_range_eq_self_of_mem_projectionGrassmannian P.2]
    exact p.2
  have hyV : y ∈ Vᗮ := by
    dsimp only [y]
    split_ifs with h0
    · exact Submodule.zero_mem _
    · exact Vᗮ.smul_mem _ huV
  have hfoot_mem : hypLift (originFoot (normalBundleToXiK p)).ofWithMetric ∈
      (normalBundleToXiK p).1 :=
    mem_xiKSet_iff.mp (originFoot_mem_xiKSet (normalBundleToXiK p))
  have hfoot_orth : (originFoot (normalBundleToXiK p)).ofWithMetric ∈ Vᗮ := by
    change (originFoot (normalBundleToXiK p)).ofWithMetric ∈ (LinearMap.range P.1.toLinearMap)ᗮ
    rw [← xiKSlice_normalBundleToXiK p]
    exact originFoot_ofWithMetric_mem_slice_orth (normalBundleToXiK p)
  have hfoot : hypLift (originFoot (normalBundleToXiK p)).ofWithMetric = hypLift y := by
    obtain ⟨w₁, hw₁, w₂, hw₂, hsum⟩ := Submodule.mem_sup.mp hfoot_mem
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hw₁
    obtain ⟨v, hvV, rfl⟩ := hw₂
    have hsnd' : a • y + v = (originFoot (normalBundleToXiK p)).ofWithMetric := by
      have h := congrArg Prod.snd hsum
      simpa [y, u, hypLift_snd] using h
    have hv_orth : v ∈ Vᗮ := by
      have hv_eq : v = (originFoot (normalBundleToXiK p)).ofWithMetric - a • y := by
        rw [← hsnd']; abel
      rw [hv_eq]
      exact Vᗮ.sub_mem hfoot_orth (Vᗮ.smul_mem a hyV)
    have hv0 : v = 0 := Submodule.mem_bot ℝ |>.mp (by
      rw [← Submodule.inf_orthogonal_eq_bot V]; exact ⟨hvV, hv_orth⟩)
    subst hv0
    rw [map_zero, add_zero] at hsum
    have hsum' : a • hypLift y = hypLift (originFoot (normalBundleToXiK p)).ofWithMetric := hsum
    have hfst : hypTime (originFoot (normalBundleToXiK p)).ofWithMetric = a * hypTime y := by
      have h := congrArg Prod.fst hsum'
      simpa [hypLift_fst] using h.symm
    have ha_sq : a ^ 2 = 1 := by
      have h1 := lorentzForm_hypLift_self (originFoot (normalBundleToXiK p)).ofWithMetric
      have h2 := lorentzForm_hypLift_self y
      rw [← hsum', map_smul, map_smul] at h1
      change a * (a * lorentzForm (hypLift y) (hypLift y)) = -1 at h1
      rw [h2] at h1
      linarith
    have ha_pos : 0 < a := by
      have h1 := hypTime_pos (originFoot (normalBundleToXiK p)).ofWithMetric
      have h2 := hypTime_pos y
      rw [hfst] at h1
      nlinarith
    have ha1 : a = 1 := by nlinarith
    subst ha1
    simpa [one_smul] using hsum'.symm
  have h := congrArg Prod.snd hfoot
  simpa [y, u, hypLift_snd] using h

/-- Explicit bijection `XiK m k ≃ XiKNormalBundle m k` (`Ξ_k(ℍ^{m+1}) ≃ {(P, u) | P u = 0}`). -/
def xiKNormalBundleEquiv (m k : ℕ) : XiK m k ≃ XiKNormalBundle m k where
  toFun ξ :=
    ⟨(⟨(xiKSlice ξ).starProjection,
        starProjection_mem_projectionGrassmannian_iff.mpr (finrank_xiKSlice ξ)⟩,
      xiKNormalVec ξ),
     mem_orthogonal_range_iff_proj_eq_zero.mp (xiKNormalVec_mem_slice_orth ξ)⟩
  invFun := normalBundleToXiK
  left_inv ξ := by
    apply eq_of_xiKSlice_eq_of_originFoot_eq
    · rw [xiKSlice_normalBundleToXiK, Submodule.range_starProjection]
    · apply WithMetric.ofWithMetric_injective
      rw [originFoot_normalBundleToXiK]
      exact sinh_smul_xiKNormalVec ξ
  right_inv p := by
    apply Subtype.ext; apply Prod.ext
    · apply Subtype.ext
      dsimp only
      rw [xiKSlice_normalBundleToXiK,
        starProjection_range_eq_self_of_mem_projectionGrassmannian p.1.1.2]
    · dsimp only [xiKNormalVec]
      rw [originFoot_normalBundleToXiK]
      set u := p.1.2
      by_cases hu : u = 0
      · simp [hu]
      · have hun : 0 < ‖u‖ := norm_pos_iff.mpr hu
        have hsh : 0 < Real.sinh ‖u‖ := Real.sinh_pos_iff.mpr hun
        have hne : (Real.sinh ‖u‖ / ‖u‖) • u ≠ 0 := smul_ne_zero (div_pos hsh hun).ne' hu
        rw [ite_eq_right hu, ite_eq_right hne, norm_smul, Real.norm_eq_abs,
          abs_of_pos (div_pos hsh hun), div_mul_cancel₀ _ hun.ne', Real.arsinh_sinh, smul_smul]
        rw [show ‖u‖ / Real.sinh ‖u‖ * (Real.sinh ‖u‖ / ‖u‖) = 1 by
          field_simp [hun.ne', hsh.ne'], one_smul]

theorem xiKNormalBundleEquiv_apply_fst {m k : ℕ} (ξ : XiK m k) :
    (xiKNormalBundleEquiv m k ξ).1.1 =
      ⟨(xiKSlice ξ).starProjection,
        starProjection_mem_projectionGrassmannian_iff.mpr (finrank_xiKSlice ξ)⟩ := by rfl

theorem xiKNormalBundleEquiv_apply_snd {m k : ℕ} (ξ : XiK m k) :
    (xiKNormalBundleEquiv m k ξ).1.2 = xiKNormalVec ξ := by rfl

/-- Canonical topology on `XiK m k`, induced from `XiKNormalBundle m k ⊆ Gr_k(ℝ^{m+1}) × ℝ^{m+1}`.
-/
instance instTopologicalSpaceXiK (m k : ℕ) : TopologicalSpace (XiK m k) :=
  TopologicalSpace.induced (xiKNormalBundleEquiv m k) inferInstance

/-- `XiK m k` is second-countable (and metrizable). -/
instance instSecondCountableTopologyXiK (m k : ℕ) : SecondCountableTopology (XiK m k) :=
  TopologicalSpace.secondCountableTopology_induced _ _ (xiKNormalBundleEquiv m k)

/-- `XiK m k` is `T2` (Hausdorff). -/
instance instT2SpaceXiK (m k : ℕ) : T2Space (XiK m k) :=
  IsEmbedding.t2Space (f := xiKNormalBundleEquiv m k) ⟨⟨rfl⟩, (xiKNormalBundleEquiv m k).injective⟩

/-- Canonical Borel measurable space on `XiK m k`. -/
instance instMeasurableSpaceXiK (m k : ℕ) : MeasurableSpace (XiK m k) := borel (XiK m k)

/-- `XiK m k` carries its Borel `σ`-algebra. -/
instance instBorelSpaceXiK (m k : ℕ) : BorelSpace (XiK m k) := ⟨rfl⟩

/-- Homeomorphism identifying `XiK m k` with `XiKNormalBundle m k`. -/
def xiKNormalBundleHomeomorph (m k : ℕ) : XiK m k ≃ₜ XiKNormalBundle m k where
  toEquiv := xiKNormalBundleEquiv m k
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.2
    (continuous_id.congr fun p ↦ ((xiKNormalBundleEquiv m k).apply_symm_apply p).symm)

@[simp]
theorem coe_xiKNormalBundleHomeomorph {m k : ℕ} (ξ : XiK m k) :
    xiKNormalBundleHomeomorph m k ξ = xiKNormalBundleEquiv m k ξ := by rfl

/-- Borel measurable equivalence identifying `XiK m k` with `XiKNormalBundle m k`. -/
def xiKNormalBundleMeasurableEquiv (m k : ℕ) : XiK m k ≃ᵐ XiKNormalBundle m k :=
  (xiKNormalBundleHomeomorph m k).toMeasurableEquiv

@[simp]
theorem xiKNormalBundleEquiv_orthActXiK {m k : ℕ}
    (Q : Matrix.orthogonalGroup (Fin (m + 1)) ℝ) (ξ : XiK m k) :
    ((xiKNormalBundleEquiv m k (orthActXiK Q ξ)).1) =
      (orthConjProj Q (xiKNormalBundleEquiv m k ξ).1.1,
        orthToLinearIsometryEquiv Q (xiKNormalBundleEquiv m k ξ).1.2) := by
  let U := orthToLinearIsometryEquiv Q
  apply Prod.ext
  · apply Subtype.ext
    rw [xiKNormalBundleEquiv_apply_fst, xiKNormalBundleEquiv_apply_fst, coe_orthConjProj]
    refine ContinuousLinearMap.ext fun x ↦ ?_
    change (xiKSlice (orthActXiK Q ξ)).starProjection x =
      U ((xiKSlice ξ).starProjection (U.symm x))
    rw [xiKSlice_orthActXiK]
    have hmem' : U ((xiKSlice ξ).starProjection (U.symm x)) ∈
        (xiKSlice ξ).map (orthToLinearIsometryEquiv Q).toLinearMap :=
      ⟨(xiKSlice ξ).starProjection (U.symm x),
        Submodule.starProjection_apply_mem (xiKSlice ξ) (U.symm x), rfl⟩
    refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
      (K := (xiKSlice ξ).map (orthToLinearIsometryEquiv Q).toLinearMap)
      (u := x) hmem' ?_
    rintro _ ⟨w, hw, rfl⟩
    change ⟪x - U ((xiKSlice ξ).starProjection (U.symm x)), U w⟫_ℝ = 0
    nth_rw 1 [← U.apply_symm_apply x]
    rw [← map_sub, U.inner_map_map]
    have hmem : U.symm x - (xiKSlice ξ).starProjection (U.symm x) ∈ (xiKSlice ξ)ᗮ :=
      Submodule.sub_starProjection_mem_orthogonal (U.symm x)
    exact (Submodule.mem_orthogonal' (xiKSlice ξ) _).mp hmem w hw
  · rw [xiKNormalBundleEquiv_apply_snd, xiKNormalBundleEquiv_apply_snd]
    dsimp only [xiKNormalVec]
    rw [originFoot_orthActXiK, LorentzGroup.ofOrthogonal_smul]
    set y := (originFoot ξ).ofWithMetric
    rw [U.norm_map]
    by_cases hy : y = 0
    · simp [hy]
    · have hUy : U y ≠ 0 := fun h ↦ hy (U.injective (by simpa using h))
      rw [ite_eq_right hUy, ite_eq_right hy, map_smul]

/-- Joint continuity of the orthogonal group action `(Q, ξ) ↦ orthActXiK Q ξ` on `XiK m k`. -/
@[continuity, fun_prop]
theorem continuous_orthActXiK (m k : ℕ) :
    Continuous (fun p : Matrix.orthogonalGroup (Fin (m + 1)) ℝ × XiK m k ↦
      orthActXiK p.1 p.2) := by
  rw [continuous_induced_rng]
  have h1 : Continuous (fun p : Matrix.orthogonalGroup (Fin (m + 1)) ℝ × XiK m k ↦
      orthConjProj p.1 (xiKNormalBundleEquiv m k p.2).1.1) :=
    (continuous_orthConjProj (m + 1) k).comp
      (continuous_fst.prodMk (continuous_fst.comp (continuous_subtype_val.comp
        ((xiKNormalBundleHomeomorph m k).continuous.comp continuous_snd))))
  have h2 : Continuous (fun p : Matrix.orthogonalGroup (Fin (m + 1)) ℝ × XiK m k ↦
      orthToLinearIsometryEquiv p.1 (xiKNormalBundleEquiv m k p.2).1.2) :=
    ((continuous_orthToLinearIsometryEquiv (m + 1)).comp continuous_fst).clm_apply
      (continuous_snd.comp (continuous_subtype_val.comp
        ((xiKNormalBundleHomeomorph m k).continuous.comp continuous_snd)))
  have hprod : Continuous (fun p : Matrix.orthogonalGroup (Fin (m + 1)) ℝ × XiK m k ↦
      ((xiKNormalBundleEquiv m k (orthActXiK p.1 p.2)).1)) :=
    (h1.prodMk h2).congr fun p ↦ (xiKNormalBundleEquiv_orthActXiK p.1 p.2).symm
  exact hprod.subtype_mk _

/-- Continuity of `ξ ↦ orthActXiK Q ξ` for fixed `Q ∈ O(m + 1)`. -/
@[continuity, fun_prop]
theorem continuous_orthActXiK_right {m k : ℕ}
    (Q : Matrix.orthogonalGroup (Fin (m + 1)) ℝ) :
    Continuous (orthActXiK (k := k) Q) :=
  (continuous_orthActXiK m k).comp (continuous_const.prodMk continuous_id)

/-- Joint Borel measurability of `(Q, ξ) ↦ orthActXiK Q ξ`. -/
@[fun_prop]
theorem measurable_orthActXiK (m k : ℕ) :
    Measurable (fun p : Matrix.orthogonalGroup (Fin (m + 1)) ℝ × XiK m k ↦
      orthActXiK p.1 p.2) :=
  (continuous_orthActXiK m k).measurable

/-- Continuity of `ξ ↦ distOriginXiK ξ` on `XiK m k`. -/
@[continuity, fun_prop]
theorem continuous_distOriginXiK (m k : ℕ) :
    Continuous (distOriginXiK (m := m) (k := k)) := by
  have heq : (distOriginXiK (m := m) (k := k)) =
      fun ξ ↦ ‖(xiKNormalBundleEquiv m k ξ).1.2‖ := by
    funext ξ; simp [xiKNormalBundleEquiv_apply_snd]
  rw [heq]
  exact (continuous_snd.comp (continuous_subtype_val.comp
    (xiKNormalBundleHomeomorph m k).continuous)).norm

/-- Borel measurability of `ξ ↦ distOriginXiK ξ` on `XiK m k`. -/
@[fun_prop]
theorem measurable_distOriginXiK (m k : ℕ) :
    Measurable (distOriginXiK (m := m) (k := k)) :=
  (continuous_distOriginXiK m k).measurable

private def hypAmbientEquiv (m : ℕ) :
    (ℝ × EuclideanSpace ℝ (Fin (m + 1))) ≃L[ℝ] EuclideanSpace ℝ (Fin (m + 2)) :=
  { toLinearEquiv :=
      { toFun := fun p ↦ hypConsCLM (m + 1) p
        invFun := fun z ↦ (z 0, hypTailCLM (m + 1) z)
        map_add' := fun a b ↦ (hypConsCLM (m + 1)).map_add a b
        map_smul' := fun c a ↦ (hypConsCLM (m + 1)).map_smul c a
        left_inv := fun _ ↦ Prod.ext (hypConsCLM_zero _ _) (hypTailCLM_hypConsCLM _ _)
        right_inv := fun z ↦ hypConsCLM_apply_self z }
    continuous_toFun := (hypConsCLM (m + 1)).continuous
    continuous_invFun :=
      (EuclideanSpace.proj (0 : Fin (m + 2)) :
        EuclideanSpace ℝ (Fin (m + 2)) →L[ℝ] ℝ).continuous.prodMk
        (hypTailCLM (m + 1)).continuous }

private lemma hypAmbientEquiv_inner (m : ℕ)
    (a b : ℝ × EuclideanSpace ℝ (Fin (m + 1))) :
    ⟪hypAmbientEquiv m a, hypAmbientEquiv m b⟫_ℝ = a.1 * b.1 + ⟪a.2, b.2⟫_ℝ := by
  change ⟪hypConsCLM (m + 1) (a.1, a.2), hypConsCLM (m + 1) (b.1, b.2)⟫_ℝ = _
  exact inner_hypConsCLM a.1 b.1 a.2 b.2

private def hypAmbientInr (m : ℕ) :
    EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 2)) :=
  (hypAmbientEquiv m).toContinuousLinearMap.comp
    (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin (m + 1))))

private def hypAmbientSnd (m : ℕ) :
    EuclideanSpace ℝ (Fin (m + 2)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) :=
  (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin (m + 1)))).comp
    (hypAmbientEquiv m).symm.toContinuousLinearMap

private lemma continuous_hypProj {m k : ℕ} :
    Continuous (fun ξ : XiK m k ↦
      ((ξ.1).map (hypAmbientEquiv m).toLinearEquiv.toLinearMap).starProjection) := by
  let F := ℝ × EuclideanSpace ℝ (Fin (m + 1))
  let E₂ := EuclideanSpace ℝ (Fin (m + 2))
  let e : F ≃L[ℝ] E₂ := hypAmbientEquiv m
  have he_inner : ∀ a b : F, ⟪e a, e b⟫_ℝ = a.1 * b.1 + ⟪a.2, b.2⟫_ℝ :=
    hypAmbientEquiv_inner m
  let yOf : XiK m k → EuclideanSpace ℝ (Fin (m + 1)) := fun ξ ↦
    let u := (xiKNormalBundleEquiv m k ξ).1.2
    if u = 0 then 0 else (Real.sinh ‖u‖ / ‖u‖) • u
  have hyOf_eq : ∀ ξ : XiK m k, yOf ξ = (originFoot ξ).ofWithMetric := fun ξ ↦ by
    simpa [yOf, xiKNormalBundleEquiv_apply_snd] using sinh_smul_xiKNormalVec ξ
  have hyOf_cont : Continuous yOf := by
    have hu_cont : Continuous (fun ξ : XiK m k ↦ (xiKNormalBundleEquiv m k ξ).1.2) :=
      continuous_snd.comp (continuous_subtype_val.comp (xiKNormalBundleHomeomorph m k).continuous)
    have hcoeff : Continuous (fun u : EuclideanSpace ℝ (Fin (m + 1)) ↦
        if u = 0 then 0 else (Real.sinh ‖u‖ / ‖u‖) • u) := by
      have hcomp := (WithMetric.continuous_ofWithMetric).comp
        (hypExpOriginDiffeo m).continuous
      have heq : (fun u : EuclideanSpace ℝ (Fin (m + 1)) ↦
          if u = 0 then 0 else (Real.sinh ‖u‖ / ‖u‖) • u) =
          fun u ↦ ((hypExpOriginDiffeo m)
            ((tangentSpaceCastModel (𝓡 (m + 1)) (hypOrigin m)).symm u)).ofWithMetric := by
        funext u
        rw [coe_hypExpOriginDiffeo, riemannianExp_hypOrigin,
          ContinuousLinearEquiv.apply_symm_apply, WithMetric.ofWithMetric_toWithMetric]
      rw [heq]
      exact hcomp.comp (tangentSpaceCastModel (𝓡 (m + 1)) (hypOrigin m)).symm.continuous
    exact hcoeff.comp hu_cont
  let qOf : XiK m k → E₂ := fun ξ ↦ e (hypLift (yOf ξ))
  have hqOf_cont : Continuous qOf := by
    have heq : (fun ξ : XiK m k ↦ hypLift (yOf ξ)) = fun ξ ↦ (hypTime (yOf ξ), yOf ξ) :=
      funext fun ξ ↦ Prod.ext (hypLift_fst _) (hypLift_snd _)
    refine e.continuous.comp ?_
    rw [heq]
    exact (contDiff_hypTime.continuous.comp hyOf_cont).prodMk hyOf_cont
  let embSub : XiK m k → Submodule ℝ E₂ := fun ξ ↦ (ξ.1).map e.toLinearEquiv.toLinearMap
  let inrE : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] E₂ := hypAmbientInr m
  let sndE : E₂ →L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) := hypAmbientSnd m
  let G : XiK m k → E₂ →L[ℝ] E₂ := fun ξ ↦
    (‖qOf ξ‖ ^ 2)⁻¹ • (ContinuousLinearMap.smulRight (innerSL ℝ (qOf ξ)) (qOf ξ)) +
      (inrE.comp ((xiKNormalBundleEquiv m k ξ).1.1.1.comp sndE))
  have hG_eq : ∀ ξ : XiK m k, (embSub ξ).starProjection = G ξ := fun ξ ↦ by
    refine ContinuousLinearMap.ext fun z ↦ ?_
    have hq_ne : qOf ξ ≠ 0 := by
      intro h0
      have h1 : hypLift (yOf ξ) = 0 := e.injective (by simpa [qOf] using h0)
      have h2 := congrArg Prod.fst h1
      rw [hypLift_fst] at h2
      exact (hypTime_pos (yOf ξ)).ne' h2
    have hq_norm2 : ‖qOf ξ‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hq_ne)
    have hy_orth : yOf ξ ∈ (xiKSlice ξ)ᗮ := by
      rw [hyOf_eq]; exact originFoot_ofWithMetric_mem_slice_orth ξ
    have hmem_G : G ξ z ∈ embSub ξ := by
      have h1 : ((‖qOf ξ‖ ^ 2)⁻¹ • (⟪qOf ξ, z⟫_ℝ • qOf ξ)) ∈ embSub ξ :=
        (embSub ξ).smul_mem _ ((embSub ξ).smul_mem _ ⟨hypLift (yOf ξ), by
          rw [hyOf_eq]; exact mem_xiKSet_iff.mp (originFoot_mem_xiKSet ξ), rfl⟩)
      have h2 : inrE ((xiKSlice ξ).starProjection (sndE z)) ∈ embSub ξ := by
        refine ⟨((0 : ℝ), (xiKSlice ξ).starProjection (sndE z)), ?_, rfl⟩
        change (0, (xiKSlice ξ).starProjection (sndE z)) ∈ ξ.1
        rw [← mem_xiKSlice_iff]
        exact Submodule.starProjection_apply_mem (xiKSlice ξ) (sndE z)
      simpa only [G, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
        innerSL_apply_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
        xiKNormalBundleEquiv_apply_fst] using (embSub ξ).add_mem h1 h2
    have horth_G : ∀ w ∈ embSub ξ, ⟪z - G ξ z, w⟫_ℝ = 0 := by
      rintro _ ⟨w, hw, rfl⟩
      have hht : 0 < hypTime (yOf ξ) := hypTime_pos (yOf ξ)
      have hdecomp : w = (w.1 / hypTime (yOf ξ)) • hypLift (yOf ξ) +
          ((0 : ℝ), w.2 - (w.1 / hypTime (yOf ξ)) • yOf ξ) := by
        ext1
        · simp [div_mul_cancel₀ _ hht.ne']
        · simp
      have hw_slice : w.2 - (w.1 / hypTime (yOf ξ)) • yOf ξ ∈ xiKSlice ξ := by
        rw [mem_xiKSlice_iff]
        have hsub : ((0 : ℝ), w.2 - (w.1 / hypTime (yOf ξ)) • yOf ξ) =
            w - (w.1 / hypTime (yOf ξ)) • hypLift (yOf ξ) := by
          refine Prod.ext ?_ ?_
          · change (0 : ℝ) = w.1 - (w.1 / hypTime (yOf ξ)) * (hypLift (yOf ξ)).1
            rw [hypLift_fst, div_mul_cancel₀ _ hht.ne', sub_self]
          · change w.2 - (w.1 / hypTime (yOf ξ)) • yOf ξ =
              w.2 - (w.1 / hypTime (yOf ξ)) • (hypLift (yOf ξ)).2
            rw [hypLift_snd]
        rw [hsub]
        refine ξ.1.sub_mem hw (ξ.1.smul_mem _ ?_)
        rw [hyOf_eq]; exact mem_xiKSet_iff.mp (originFoot_mem_xiKSet ξ)
      have he_decomp : e w = (w.1 / hypTime (yOf ξ)) • qOf ξ +
          inrE (w.2 - (w.1 / hypTime (yOf ξ)) • yOf ξ) := by
        conv_lhs => rw [hdecomp]
        simp [map_add, map_smul, qOf, inrE, hypAmbientInr, e]
      have h_orth_q_slice : ∀ v ∈ xiKSlice ξ, ⟪qOf ξ, inrE v⟫_ℝ = 0 := fun v hv ↦ by
        change ⟪e (hypLift (yOf ξ)), e ((0 : ℝ), v)⟫_ℝ = 0
        rw [he_inner, hypLift_fst, hypLift_snd, mul_zero, zero_add]
        exact (Submodule.mem_orthogonal' (xiKSlice ξ) _).mp hy_orth v hv
      change ⟪z - G ξ z, e w⟫_ℝ = 0
      rw [he_decomp, inner_add_right, inner_smul_right, inner_sub_left, inner_sub_left]
      have hpart1 : ⟪z, qOf ξ⟫_ℝ - ⟪G ξ z, qOf ξ⟫_ℝ = 0 := by
        have hP_orth : ⟪inrE ((xiKSlice ξ).starProjection (sndE z)), qOf ξ⟫_ℝ = 0 := by
          rw [real_inner_comm]
          exact h_orth_q_slice _ (Submodule.starProjection_apply_mem (xiKSlice ξ) (sndE z))
        simp only [G, ContinuousLinearMap.coe_comp,
          Function.comp_apply, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
          innerSL_apply_apply, xiKNormalBundleEquiv_apply_fst, inner_add_left,
          inner_smul_left, conj_trivial]
        rw [hP_orth, add_zero, real_inner_self_eq_norm_sq, mul_left_comm,
          inv_mul_cancel₀ hq_norm2, mul_one, real_inner_comm, sub_self]
      have hpart2 : ⟪z, inrE (w.2 - (w.1 / hypTime (yOf ξ)) • yOf ξ)⟫_ℝ -
          ⟪G ξ z, inrE (w.2 - (w.1 / hypTime (yOf ξ)) • yOf ξ)⟫_ℝ = 0 := by
        set v := w.2 - (w.1 / hypTime (yOf ξ)) • yOf ξ
        have hq_perp : ⟪qOf ξ, inrE v⟫_ℝ = 0 := h_orth_q_slice v hw_slice
        have hz_eq : ⟪z, inrE v⟫_ℝ = ⟪sndE z, v⟫_ℝ := by
          have hz' : z = e (e.symm z) := (e.apply_symm_apply z).symm
          conv_lhs => rw [hz']
          change ⟪e (e.symm z), e ((0 : ℝ), v)⟫_ℝ = _
          rw [he_inner, mul_zero, zero_add]
          rfl
        have hG_eq' : ⟪G ξ z, inrE v⟫_ℝ = ⟪(xiKSlice ξ).starProjection (sndE z), v⟫_ℝ := by
          simp only [G, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
            innerSL_apply_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
            xiKNormalBundleEquiv_apply_fst, inner_add_left, inner_smul_left, conj_trivial,
            hq_perp, mul_zero, zero_add]
          change ⟪e ((0 : ℝ), (xiKSlice ξ).starProjection (sndE z)), e ((0 : ℝ), v)⟫_ℝ = _
          rw [he_inner, mul_zero, zero_add]
        rw [hz_eq, hG_eq', ← inner_sub_left]
        have hmem_orth : sndE z - (xiKSlice ξ).starProjection (sndE z) ∈ (xiKSlice ξ)ᗮ :=
          Submodule.sub_starProjection_mem_orthogonal (sndE z)
        exact (Submodule.mem_orthogonal' (xiKSlice ξ) _).mp hmem_orth v hw_slice
      rw [hpart1, mul_zero, hpart2, add_zero]
    exact Submodule.eq_starProjection_of_mem_of_inner_eq_zero hmem_G horth_G
  have hG_cont : Continuous G := by
    have hterm1 : Continuous (fun ξ : XiK m k ↦
        (‖qOf ξ‖ ^ 2)⁻¹ • ContinuousLinearMap.smulRight (innerSL ℝ (qOf ξ)) (qOf ξ)) := by
      have hden : Continuous (fun ξ : XiK m k ↦ (‖qOf ξ‖ ^ 2)⁻¹) :=
        (hqOf_cont.norm.pow 2).inv₀ fun ξ h0 ↦ by
          have hq0 : qOf ξ = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp h0)
          have h1 : hypLift (yOf ξ) = 0 := e.injective (by simpa [qOf] using hq0)
          have h2 := congrArg Prod.fst h1
          rw [hypLift_fst] at h2
          exact (hypTime_pos (yOf ξ)).ne' h2
      have hin : Continuous (fun ξ : XiK m k ↦ innerSL ℝ (qOf ξ)) :=
        (innerSL ℝ : E₂ →L[ℝ] E₂ →L[ℝ] ℝ).continuous.comp hqOf_cont
      have hsr : Continuous (fun p : (E₂ →L[ℝ] ℝ) × E₂ ↦ p.1.smulRight p.2) :=
        ContinuousLinearMap.smulRightL ℝ E₂ E₂ |>.continuous₂
      exact hden.smul (hsr.comp (hin.prodMk hqOf_cont))
    have hterm2 : Continuous (fun ξ : XiK m k ↦
        inrE.comp ((xiKNormalBundleEquiv m k ξ).1.1.1.comp sndE)) := by
      have hP : Continuous (fun ξ : XiK m k ↦ (xiKNormalBundleEquiv m k ξ).1.1.1) :=
        continuous_subtype_val.comp (continuous_fst.comp (continuous_subtype_val.comp
          (xiKNormalBundleHomeomorph m k).continuous))
      exact continuous_const.clm_comp (hP.clm_comp continuous_const)
    exact hterm1.add hterm2
  exact hG_cont.congr fun ξ ↦ (hG_eq ξ).symm

private lemma continuous_hypProj_lorentz {m k : ℕ} (A : LorentzGroup m) :
    Continuous (fun ξ : XiK m k ↦
      (((lorentzActXiK A ξ).1).map
        (hypAmbientEquiv m).toLinearEquiv.toLinearMap).starProjection) := by
  let F := ℝ × EuclideanSpace ℝ (Fin (m + 1))
  let E₂ := EuclideanSpace ℝ (Fin (m + 2))
  let e : F ≃L[ℝ] E₂ := hypAmbientEquiv m
  let embSub : XiK m k → Submodule ℝ E₂ := fun ξ ↦ (ξ.1).map e.toLinearEquiv.toLinearMap
  have hPW_cont : Continuous (fun ξ : XiK m k ↦ (embSub ξ).starProjection) :=
    continuous_hypProj
  let T : E₂ →L[ℝ] E₂ :=
    e.toContinuousLinearMap.comp
      (A.toContinuousLinearEquiv.toContinuousLinearMap.comp e.symm.toContinuousLinearMap)
  have hT_inj : Function.Injective T :=
    e.injective.comp (A.toContinuousLinearEquiv.injective.comp e.symm.injective)
  let M : XiK m k → E₂ →L[ℝ] E₂ := fun ξ ↦ T.comp (embSub ξ).starProjection
  let L : XiK m k → E₂ →L[ℝ] E₂ := fun ξ ↦
    (M ξ).adjoint.comp (M ξ) + (embSub ξ).starProjection.orthCompl
  have hM_cont : Continuous M := continuous_const.clm_comp hPW_cont
  have hadj_cont : Continuous (fun ξ : XiK m k ↦ (M ξ).adjoint) :=
    ContinuousLinearMap.adjoint.continuous.comp hM_cont
  have hL_cont : Continuous L :=
    (hadj_cont.clm_comp hM_cont).add (continuous_const.sub hPW_cont)
  have hL_inv : ∀ ξ : XiK m k, IsUnit (L ξ) := fun ξ ↦ by
    rw [ContinuousLinearMap.isUnit_iff_bijective]
    have hinj : Function.Injective (L ξ) := by
      rw [injective_iff_map_eq_zero]
      intro x hx
      have h0 : ⟪L ξ x, x⟫_ℝ = 0 := by rw [hx, inner_zero_left]
      have hinner : ⟪L ξ x, x⟫_ℝ =
          ‖M ξ x‖ ^ 2 + ‖(embSub ξ).starProjection.orthCompl x‖ ^ 2 := by
        simp only [L, add_apply, ContinuousLinearMap.comp_apply,
          inner_add_left, ContinuousLinearMap.adjoint_inner_left,
          real_inner_self_eq_norm_sq]
        congr 1
        have hP2 : ((embSub ξ).starProjection.orthCompl).comp
            ((embSub ξ).starProjection.orthCompl) = (embSub ξ).starProjection.orthCompl := by
          refine ContinuousLinearMap.ext fun z ↦ ?_
          rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.orthCompl_apply,
            ContinuousLinearMap.orthCompl_apply, map_sub]
          have hsub : (embSub ξ).starProjection z ∈ embSub ξ :=
            Submodule.starProjection_apply_mem (embSub ξ) z
          rw [Submodule.starProjection_eq_self_iff.mpr hsub, sub_self, sub_zero]
        have hsa : IsSelfAdjoint ((embSub ξ).starProjection.orthCompl) := by
          change IsSelfAdjoint (1 - (embSub ξ).starProjection)
          exact IsSelfAdjoint.sub
            (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr fun _ _ ↦ rfl)
            (isSelfAdjoint_starProjection (embSub ξ))
        calc ⟪(embSub ξ).starProjection.orthCompl x, x⟫_ℝ
            = ⟪(embSub ξ).starProjection.orthCompl
                ((embSub ξ).starProjection.orthCompl x), x⟫_ℝ := by
                rw [show (embSub ξ).starProjection.orthCompl
                  ((embSub ξ).starProjection.orthCompl x) =
                  (embSub ξ).starProjection.orthCompl x from by
                    have := congrArg (· x) hP2; simpa using this]
          _ = ⟪(embSub ξ).starProjection.orthCompl x,
                (embSub ξ).starProjection.orthCompl x⟫_ℝ :=
              (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hsa) _ _
          _ = ‖(embSub ξ).starProjection.orthCompl x‖ ^ 2 := real_inner_self_eq_norm_sq _
      rw [hinner] at h0
      have hMx0 : M ξ x = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (by
        nlinarith [sq_nonneg ‖M ξ x‖, sq_nonneg ‖(embSub ξ).starProjection.orthCompl x‖]))
      have hOc0 : (embSub ξ).starProjection.orthCompl x = 0 :=
        norm_eq_zero.mp (sq_eq_zero_iff.mp (by
          nlinarith [sq_nonneg ‖M ξ x‖, sq_nonneg ‖(embSub ξ).starProjection.orthCompl x‖]))
      have hPx : (embSub ξ).starProjection x = x := by
        rw [ContinuousLinearMap.orthCompl_apply, sub_eq_zero] at hOc0; exact hOc0.symm
      have hTx : T x = 0 := by simpa [M, hPx] using hMx0
      exact hT_inj (by simpa using hTx)
    exact ⟨hinj, LinearMap.surjective_of_injective hinj⟩
  have hLinv_cont : Continuous (fun ξ : XiK m k ↦ Ring.inverse (L ξ)) :=
    continuous_iff_continuousAt.mpr fun ξ ↦ by
      have hat := NormedRing.inverse_continuousAt (hL_inv ξ).unit
      have hsub : ContinuousAt (fun x : XiK m k ↦ L x) ξ := hL_cont.continuousAt
      have hcomp : ContinuousAt (fun u : E₂ →L[ℝ] E₂ ↦ Ring.inverse u) (L ξ) := by
        rw [← (hL_inv ξ).unit_spec]
        exact hat
      exact hcomp.comp hsub
  have hPAW_eq : ∀ ξ : XiK m k, (embSub (lorentzActXiK A ξ)).starProjection =
      (M ξ).comp ((Ring.inverse (L ξ)).comp (M ξ).adjoint) := fun ξ ↦ by
    refine ContinuousLinearMap.ext fun y ↦ ?_
    have hT_mem : ∀ z ∈ embSub ξ, T z ∈ embSub (lorentzActXiK A ξ) := by
      rintro _ ⟨w, hw, rfl⟩
      refine ⟨A.toLinearEquiv w, ?_, ?_⟩
      · rw [coe_lorentzActXiK]; exact ⟨w, hw, rfl⟩
      · simp [T]
    have hmem : (M ξ) ((Ring.inverse (L ξ)) ((M ξ).adjoint y)) ∈
        embSub (lorentzActXiK A ξ) :=
      hT_mem _ (Submodule.starProjection_apply_mem (embSub ξ) _)
    have horth : ∀ w ∈ embSub (lorentzActXiK A ξ),
        ⟪y - (M ξ) ((Ring.inverse (L ξ)) ((M ξ).adjoint y)), w⟫_ℝ = 0 := by
      intro w hw
      let W' := embSub (lorentzActXiK A ξ)
      have hy_split : y = W'.starProjection y + (y - W'.starProjection y) := by abel
      have hy1_mem : W'.starProjection y ∈ W' := Submodule.starProjection_apply_mem W' y
      obtain ⟨u, hu, hu_eq⟩ := hy1_mem
      rw [coe_lorentzActXiK] at hu
      obtain ⟨w₁, hw₁, hw₁_eq⟩ := hu
      have hw₁_emb : e w₁ ∈ embSub ξ := ⟨w₁, hw₁, rfl⟩
      have hT_w₁ : T (e w₁) = W'.starProjection y := by
        dsimp only [T]
        rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
        change e (A.toContinuousLinearEquiv (e.symm (e w₁))) = W'.starProjection y
        rw [e.symm_apply_apply, LorentzGroup.coe_toContinuousLinearEquiv]
        have hAw : A w₁ = u := hw₁_eq
        rw [hAw]
        exact hu_eq
      have hLw1 : L ξ (e w₁) = (M ξ).adjoint (W'.starProjection y) := by
        have hPw1 : (embSub ξ).starProjection (e w₁) = e w₁ :=
          Submodule.starProjection_eq_self_iff.mpr hw₁_emb
        simp only [L, add_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.orthCompl_apply, hPw1, sub_self, add_zero]
        change (M ξ).adjoint (T ((embSub ξ).starProjection (e w₁))) =
          (M ξ).adjoint (W'.starProjection y)
        rw [hPw1, hT_w₁]
      have hinv1 : (Ring.inverse (L ξ)) ((M ξ).adjoint (W'.starProjection y)) = e w₁ := by
        rw [← hLw1, ← (hL_inv ξ).unit_spec, Ring.inverse_unit]
        exact ContinuousLinearMap.ext_iff.mp (hL_inv ξ).unit.inv_mul (e w₁)
      have hMy1 :
          (M ξ) ((Ring.inverse (L ξ)) ((M ξ).adjoint (W'.starProjection y))) =
          W'.starProjection y := by
        rw [hinv1]
        change T ((embSub ξ).starProjection (e w₁)) = W'.starProjection y
        rw [Submodule.starProjection_eq_self_iff.mpr hw₁_emb, hT_w₁]
      have hMy2 : (M ξ).adjoint (y - W'.starProjection y) = 0 := by
        refine (inner_self_eq_zero (𝕜 := ℝ)).mp ?_
        rw [ContinuousLinearMap.adjoint_inner_right]
        have hMz_mem : M ξ ((M ξ).adjoint (y - W'.starProjection y)) ∈ W' :=
          hT_mem _ (Submodule.starProjection_apply_mem (embSub ξ) _)
        have hperp : y - W'.starProjection y ∈ W'ᗮ :=
          Submodule.sub_starProjection_mem_orthogonal y
        rw [real_inner_comm]
        exact (Submodule.mem_orthogonal' W' _).mp hperp _ hMz_mem
      have htot : (M ξ) ((Ring.inverse (L ξ)) ((M ξ).adjoint y)) =
          W'.starProjection y := by
        conv_lhs => rw [hy_split, map_add, hMy2, add_zero]
        exact hMy1
      rw [htot]
      exact (Submodule.mem_orthogonal' W' _).mp
        (Submodule.sub_starProjection_mem_orthogonal y) w hw
    exact Submodule.eq_starProjection_of_mem_of_inner_eq_zero hmem horth
  have hcomp_cont : Continuous (fun ξ : XiK m k ↦
      (M ξ).comp ((Ring.inverse (L ξ)).comp (M ξ).adjoint)) :=
    hM_cont.clm_comp (hLinv_cont.clm_comp hadj_cont)
  exact hcomp_cont.congr fun ξ ↦ (hPAW_eq ξ).symm

private lemma continuous_hypExpInv (m : ℕ) :
    Continuous (fun y : EuclideanSpace ℝ (Fin (m + 1)) ↦
      if y = 0 then 0 else (Real.arsinh ‖y‖ / ‖y‖) • y) := by
  have hcomp := (tangentSpaceCastModel (𝓡 (m + 1)) (hypOrigin m)).continuous.comp
    ((hypExpOriginDiffeo m).symm.continuous.comp WithMetric.continuous_toWithMetric)
  have heq : (fun y : EuclideanSpace ℝ (Fin (m + 1)) ↦
      if y = 0 then 0 else (Real.arsinh ‖y‖ / ‖y‖) • y) =
      fun y ↦ tangentSpaceCastModel (𝓡 (m + 1)) (hypOrigin m)
        ((hypExpOriginDiffeo m).symm
          (WithMetric.toWithMetric (hypMetric m) y)) := by
    funext y
    let u := tangentSpaceCastModel (𝓡 (m + 1)) (hypOrigin m)
      ((hypExpOriginDiffeo m).symm (WithMetric.toWithMetric (hypMetric m) y))
    have hu_exp : (hypExpOriginDiffeo m)
        ((tangentSpaceCastModel (𝓡 (m + 1)) (hypOrigin m)).symm u) =
        WithMetric.toWithMetric (hypMetric m) y := by
      simp [u]
    rw [coe_hypExpOriginDiffeo, riemannianExp_hypOrigin,
      ContinuousLinearEquiv.apply_symm_apply] at hu_exp
    have hy_eq : (if u = 0 then 0 else (Real.sinh ‖u‖ / ‖u‖) • u) = y :=
      congrArg WithMetric.ofWithMetric hu_exp
    by_cases hu0 : u = 0
    · rw [hu0, ite_eq_left rfl] at hy_eq
      rw [ite_eq_left hy_eq.symm]
      exact hu0.symm
    · rw [ite_eq_right hu0] at hy_eq
      have hun : 0 < ‖u‖ := norm_pos_iff.mpr hu0
      have hsh : 0 < Real.sinh ‖u‖ := Real.sinh_pos_iff.mpr hun
      have hy_ne : y ≠ 0 := by
        rw [← hy_eq]; exact smul_ne_zero (div_pos hsh hun).ne' hu0
      rw [ite_eq_right hy_ne]
      conv_lhs => rw [← hy_eq]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hsh hun),
        div_mul_cancel₀ _ hun.ne', Real.arsinh_sinh, smul_smul,
        show ‖u‖ / Real.sinh ‖u‖ * (Real.sinh ‖u‖ / ‖u‖) = 1 by
          field_simp [hun.ne', hsh.ne'], one_smul]
  rw [heq]; exact hcomp

/-- Continuity of `lorentzActXiK A` on `XiK m k`, proved via continuous orthogonal projections
in `EuclideanSpace ℝ (Fin (m + 2))`. -/
@[continuity, fun_prop]
theorem continuous_lorentzActXiK {m k : ℕ} (A : LorentzGroup m) :
    Continuous (lorentzActXiK (k := k) A) := by
  let F := ℝ × EuclideanSpace ℝ (Fin (m + 1))
  let E₂ := EuclideanSpace ℝ (Fin (m + 2))
  let e : F ≃L[ℝ] E₂ := hypAmbientEquiv m
  have he_inner : ∀ a b : F, ⟪e a, e b⟫_ℝ = a.1 * b.1 + ⟪a.2, b.2⟫_ℝ :=
    hypAmbientEquiv_inner m
  let embSub : XiK m k → Submodule ℝ E₂ := fun ξ ↦ (ξ.1).map e.toLinearEquiv.toLinearMap
  let inrE : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] E₂ := hypAmbientInr m
  let sndE : E₂ →L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) := hypAmbientSnd m
  have hPAW_cont :
      Continuous (fun ξ : XiK m k ↦ (embSub (lorentzActXiK A ξ)).starProjection) :=
    continuous_hypProj_lorentz A
  rw [continuous_induced_rng]
  let qA : XiK m k → E₂ := fun ξ ↦
    (embSub (lorentzActXiK A ξ)).starProjection (e ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin (m + 1)))))
  have hqA_cont : Continuous qA :=
    hPAW_cont.clm_apply continuous_const
  have hqA_eq : ∀ ξ : XiK m k,
      qA ξ = ((hypTime (originFoot (lorentzActXiK A ξ)).ofWithMetric) /
        ‖e (hypLift (originFoot (lorentzActXiK A ξ)).ofWithMetric)‖ ^ 2) •
          e (hypLift (originFoot (lorentzActXiK A ξ)).ofWithMetric) := fun ξ ↦ by
    set η := lorentzActXiK A ξ
    let p₀ := hypLift (originFoot η).ofWithMetric
    let q₀ := e p₀
    have hp₀_ne : p₀ ≠ 0 := by
      intro h0
      have h1 := congrArg Prod.fst h0
      rw [hypLift_fst] at h1
      exact (hypTime_pos (originFoot η).ofWithMetric).ne' h1
    have hq₀_ne : q₀ ≠ 0 := fun h0 ↦ hp₀_ne (e.injective (by simpa [q₀] using h0))
    have hq₀_n2 : ‖q₀‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hq₀_ne)
    let rhs := (hypTime (originFoot η).ofWithMetric / ‖q₀‖ ^ 2) • q₀
    have hrhs_mem : rhs ∈ embSub η :=
      (embSub η).smul_mem _ ⟨p₀, mem_xiKSet_iff.mp (originFoot_mem_xiKSet η), rfl⟩
    have hrhs_orth :
        ∀ w ∈ embSub η,
          ⟪e ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin (m + 1)))) - rhs, w⟫_ℝ = 0 := by
      rintro _ ⟨w, hw, rfl⟩
      have hht : 0 < hypTime (originFoot η).ofWithMetric :=
        hypTime_pos (originFoot η).ofWithMetric
      have hdecomp : w = (w.1 / hypTime (originFoot η).ofWithMetric) • p₀ +
          ((0 : ℝ), w.2 -
            (w.1 / hypTime (originFoot η).ofWithMetric) • (originFoot η).ofWithMetric) := by
        refine Prod.ext ?_ ?_
        · change w.1 = (w.1 / hypTime (originFoot η).ofWithMetric) * p₀.1 + 0
          dsimp only [p₀]
          rw [hypLift_fst, div_mul_cancel₀ _ hht.ne', add_zero]
        · change w.2 = (w.1 / hypTime (originFoot η).ofWithMetric) • p₀.2 +
            (w.2 - (w.1 / hypTime (originFoot η).ofWithMetric) • (originFoot η).ofWithMetric)
          dsimp only [p₀]
          rw [hypLift_snd, add_sub_cancel]
      have hv_slice : w.2 - (w.1 / hypTime (originFoot η).ofWithMetric) •
          (originFoot η).ofWithMetric ∈ xiKSlice η := by
        rw [mem_xiKSlice_iff]
        have hsub : ((0 : ℝ), w.2 - (w.1 / hypTime (originFoot η).ofWithMetric) •
            (originFoot η).ofWithMetric) =
            w - (w.1 / hypTime (originFoot η).ofWithMetric) • p₀ := by
          refine Prod.ext ?_ ?_
          · change (0 : ℝ) = w.1 - (w.1 / hypTime (originFoot η).ofWithMetric) * p₀.1
            dsimp only [p₀]
            rw [hypLift_fst, div_mul_cancel₀ _ hht.ne', sub_self]
          · change w.2 - (w.1 / hypTime (originFoot η).ofWithMetric) •
                (originFoot η).ofWithMetric =
              w.2 - (w.1 / hypTime (originFoot η).ofWithMetric) • p₀.2
            dsimp only [p₀]
            rw [hypLift_snd]
        rw [hsub]
        exact η.1.sub_mem hw (η.1.smul_mem _ (mem_xiKSet_iff.mp (originFoot_mem_xiKSet η)))
      set v := w.2 - (w.1 / hypTime (originFoot η).ofWithMetric) • (originFoot η).ofWithMetric
      have he_decomp : e w = (w.1 / hypTime (originFoot η).ofWithMetric) • q₀ + e ((0 : ℝ), v) := by
        conv_lhs => rw [hdecomp]
        simp [map_add, map_smul, q₀]
      have horth_q0_v : ⟪q₀, e ((0 : ℝ), v)⟫_ℝ = 0 := by
        change ⟪e p₀, e ((0 : ℝ), v)⟫_ℝ = 0
        rw [he_inner, mul_zero, zero_add, hypLift_snd]
        exact (Submodule.mem_orthogonal' (xiKSlice η) _).mp
          (originFoot_ofWithMetric_mem_slice_orth η) v hv_slice
      change ⟪e ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin (m + 1)))) - rhs, e w⟫_ℝ = 0
      rw [he_decomp, inner_add_right, inner_smul_right]
      have h1 : ⟪e ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin (m + 1)))) - rhs, q₀⟫_ℝ = 0 := by
        rw [inner_sub_left]
        have hfst0 : ⟪e ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin (m + 1)))), q₀⟫_ℝ = p₀.1 := by
          change ⟪e ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin (m + 1)))), e p₀⟫_ℝ = _
          rw [he_inner, inner_zero_left, add_zero, one_mul]
        rw [hfst0]
        simp only [rhs, inner_smul_left, conj_trivial, real_inner_self_eq_norm_sq,
          div_mul_cancel₀ _ hq₀_n2]
        dsimp only [p₀]
        rw [hypLift_fst, sub_self]
      have h2 :
          ⟪e ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin (m + 1)))) - rhs, e ((0 : ℝ), v)⟫_ℝ = 0 := by
        rw [inner_sub_left]
        have ha : ⟪e ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin (m + 1)))), e ((0 : ℝ), v)⟫_ℝ = 0 := by
          rw [he_inner, mul_zero, zero_add, inner_zero_left]
        have hb : ⟪rhs, e ((0 : ℝ), v)⟫_ℝ = 0 := by
          simp only [rhs, inner_smul_left, conj_trivial, horth_q0_v, mul_zero]
        rw [ha, hb, sub_zero]
      rw [h1, mul_zero, h2, add_zero]
    exact Submodule.eq_starProjection_of_mem_of_inner_eq_zero hrhs_mem hrhs_orth
  let qAF : XiK m k → F := fun ξ ↦ e.symm (qA ξ)
  have hqAF_cont : Continuous qAF := e.symm.continuous.comp hqA_cont
  have hqAF_eq : ∀ ξ : XiK m k,
      qAF ξ = ((hypTime (originFoot (lorentzActXiK A ξ)).ofWithMetric) /
        ‖e (hypLift (originFoot (lorentzActXiK A ξ)).ofWithMetric)‖ ^ 2) •
          hypLift (originFoot (lorentzActXiK A ξ)).ofWithMetric := fun ξ ↦ by
    dsimp only [qAF]
    rw [hqA_eq ξ, map_smul, e.symm_apply_apply]
  have hqAF_fst_pos : ∀ ξ : XiK m k, 0 < (qAF ξ).1 := fun ξ ↦ by
    rw [hqAF_eq ξ, Prod.smul_fst, smul_eq_mul, hypLift_fst]
    have ht := hypTime_pos (originFoot (lorentzActXiK A ξ)).ofWithMetric
    have hp0_ne : e (hypLift (originFoot (lorentzActXiK A ξ)).ofWithMetric) ≠ 0 := by
      intro h0
      have h1 : hypLift (originFoot (lorentzActXiK A ξ)).ofWithMetric = 0 :=
        e.injective (by simpa using h0)
      have h2 := congrArg Prod.fst h1
      rw [hypLift_fst] at h2
      exact ht.ne' h2
    positivity
  have hP_cont :
      Continuous (fun ξ : XiK m k ↦ (xiKNormalBundleEquiv m k (lorentzActXiK A ξ)).1.1) := by
    refine continuous_induced_rng.2 ?_
    let P_op : XiK m k → EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) :=
      fun ξ ↦
        sndE.comp
          ((((embSub (lorentzActXiK A ξ)).starProjection -
            (‖qA ξ‖ ^ 2)⁻¹ • ContinuousLinearMap.smulRight (innerSL ℝ (qA ξ)) (qA ξ)).comp inrE))
    have hP_eq : ∀ ξ : XiK m k,
        (xiKNormalBundleEquiv m k (lorentzActXiK A ξ)).1.1.1 = P_op ξ := fun ξ ↦ by
      set η := lorentzActXiK A ξ
      let p₀ := hypLift (originFoot η).ofWithMetric
      let q₀ := e p₀
      have hq₀_ne : q₀ ≠ 0 := by
        intro h0
        have h1 : p₀ = 0 := e.injective (by simpa [q₀] using h0)
        have h2 := congrArg Prod.fst h1
        rw [hypLift_fst] at h2
        exact (hypTime_pos (originFoot η).ofWithMetric).ne' h2
      have hq₀_n2 : ‖q₀‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hq₀_ne)
      have hqA_cancel : ∀ z : E₂,
          ((‖qA ξ‖ ^ 2)⁻¹ • ContinuousLinearMap.smulRight (innerSL ℝ (qA ξ)) (qA ξ)) z =
            ((‖q₀‖ ^ 2)⁻¹ * ⟪q₀, z⟫_ℝ) • q₀ := fun z ↦ by
        have ht := hypTime_pos (originFoot η).ofWithMetric
        let r : ℝ := hypTime (originFoot η).ofWithMetric / ‖q₀‖ ^ 2
        have hr_ne : r ≠ 0 := div_ne_zero ht.ne' hq₀_n2
        have hq_eq' : qA ξ = r • q₀ := hqA_eq ξ
        rw [smul_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, hq_eq',
          norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, mul_inv, inner_smul_left, conj_trivial,
          smul_smul, smul_smul]
        congr 1
        field_simp [hr_ne, hq₀_n2]
      refine ContinuousLinearMap.ext fun v ↦ ?_
      rw [xiKNormalBundleEquiv_apply_fst]
      change (xiKSlice η).starProjection v = P_op ξ v
      have hproj_formula :
          (embSub η).starProjection (inrE v) =
            ((‖q₀‖ ^ 2)⁻¹ * ⟪q₀, inrE v⟫_ℝ) • q₀ + inrE ((xiKSlice η).starProjection v) := by
        have hmem_sum :
            ((‖q₀‖ ^ 2)⁻¹ * ⟪q₀, inrE v⟫_ℝ) • q₀ + inrE ((xiKSlice η).starProjection v) ∈
              embSub η := by
          refine (embSub η).add_mem
            ((embSub η).smul_mem _ ⟨p₀, mem_xiKSet_iff.mp (originFoot_mem_xiKSet η), rfl⟩)
            ⟨((0 : ℝ), (xiKSlice η).starProjection v), ?_, rfl⟩
          change (0, (xiKSlice η).starProjection v) ∈ η.1
          rw [← mem_xiKSlice_iff]
          exact Submodule.starProjection_apply_mem (xiKSlice η) v
        refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
          (K := embSub η) (u := inrE v) hmem_sum ?_
        · rintro _ ⟨w, hw, rfl⟩
          have hht : 0 < hypTime (originFoot η).ofWithMetric :=
            hypTime_pos (originFoot η).ofWithMetric
          let c := w.1 / hypTime (originFoot η).ofWithMetric
          let u := w.2 - c • (originFoot η).ofWithMetric
          have hu_slice : u ∈ xiKSlice η := by
            rw [mem_xiKSlice_iff]
            have hsub : ((0 : ℝ), u) = w - c • p₀ := by
              refine Prod.ext ?_ ?_
              · change (0 : ℝ) = w.1 - c * p₀.1
                dsimp only [c, p₀]; rw [hypLift_fst, div_mul_cancel₀ _ hht.ne', sub_self]
              · change u = w.2 - c • p₀.2
                dsimp only [u, p₀]; rw [hypLift_snd]
            rw [hsub]
            exact η.1.sub_mem hw (η.1.smul_mem _ (mem_xiKSet_iff.mp (originFoot_mem_xiKSet η)))
          have he_w : e w = c • q₀ + inrE u := by
            have hw_eq : w = c • p₀ + ((0 : ℝ), u) := by
              refine Prod.ext ?_ ?_
              · change w.1 = c * p₀.1 + 0
                dsimp only [c, p₀]; rw [hypLift_fst, div_mul_cancel₀ _ hht.ne', add_zero]
              · change w.2 = c • p₀.2 + u
                dsimp only [u, p₀]; rw [hypLift_snd, add_sub_cancel]
            conv_lhs => rw [hw_eq]
            simp [map_add, map_smul, q₀, inrE, hypAmbientInr, e]
          have horth_qu : ∀ x ∈ xiKSlice η, ⟪q₀, inrE x⟫_ℝ = 0 := fun x hx ↦ by
            change ⟪e p₀, e ((0 : ℝ), x)⟫_ℝ = 0
            rw [he_inner, mul_zero, zero_add, hypLift_snd]
            exact (Submodule.mem_orthogonal' (xiKSlice η) _).mp
              (originFoot_ofWithMetric_mem_slice_orth η) x hx
          have hP_mem_slice : (xiKSlice η).starProjection v ∈ xiKSlice η :=
            Submodule.starProjection_apply_mem (xiKSlice η) v
          change ⟪inrE v - (((‖q₀‖ ^ 2)⁻¹ * ⟪q₀, inrE v⟫_ℝ) • q₀ +
              inrE ((xiKSlice η).starProjection v)), e w⟫_ℝ = 0
          rw [he_w, inner_add_right, inner_smul_right]
          have hq_term : ⟪inrE v - (((‖q₀‖ ^ 2)⁻¹ * ⟪q₀, inrE v⟫_ℝ) • q₀ +
              inrE ((xiKSlice η).starProjection v)), q₀⟫_ℝ = 0 := by
            have hP0 : ⟪inrE ((xiKSlice η).starProjection v), q₀⟫_ℝ = 0 := by
              rw [real_inner_comm]
              exact horth_qu _ hP_mem_slice
            rw [inner_sub_left, inner_add_left, inner_smul_left, conj_trivial,
              real_inner_self_eq_norm_sq, mul_right_comm, inv_mul_cancel₀ hq₀_n2, one_mul,
              hP0, add_zero, real_inner_comm _ q₀, sub_self]
          have hu_term : ⟪inrE v - (((‖q₀‖ ^ 2)⁻¹ * ⟪q₀, inrE v⟫_ℝ) • q₀ +
              inrE ((xiKSlice η).starProjection v)), inrE u⟫_ℝ = 0 := by
            rw [inner_sub_left, inner_add_left, inner_smul_left, conj_trivial,
              horth_qu u hu_slice, mul_zero, zero_add]
            have h1 : ⟪inrE v, inrE u⟫_ℝ = ⟪v, u⟫_ℝ := by
              change ⟪e ((0 : ℝ), v), e ((0 : ℝ), u)⟫_ℝ = _
              rw [he_inner, mul_zero, zero_add]
            have h2 : ⟪inrE ((xiKSlice η).starProjection v), inrE u⟫_ℝ =
                ⟪(xiKSlice η).starProjection v, u⟫_ℝ := by
              change ⟪e ((0 : ℝ), (xiKSlice η).starProjection v), e ((0 : ℝ), u)⟫_ℝ = _
              rw [he_inner, mul_zero, zero_add]
            rw [h1, h2, ← inner_sub_left]
            exact (Submodule.mem_orthogonal' (xiKSlice η) _).mp
              (Submodule.sub_starProjection_mem_orthogonal v) u hu_slice
          rw [hq_term, mul_zero, hu_term, add_zero]
      dsimp only [P_op]
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
        sub_apply, hqA_cancel (inrE v), hproj_formula, add_sub_cancel_left]
      dsimp only [sndE, hypAmbientSnd, inrE, hypAmbientInr]
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.coe_coe,
        ContinuousLinearEquiv.symm_apply_apply, ContinuousLinearMap.inr_apply]
      rfl
    have hP_op_cont : Continuous P_op := by
      have hterm : Continuous (fun ξ : XiK m k ↦
          (‖qA ξ‖ ^ 2)⁻¹ • ContinuousLinearMap.smulRight (innerSL ℝ (qA ξ)) (qA ξ)) := by
        have hden : Continuous (fun ξ : XiK m k ↦ (‖qA ξ‖ ^ 2)⁻¹) :=
          (hqA_cont.norm.pow 2).inv₀ fun ξ h0 ↦ by
            have hq0 : qA ξ = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp h0)
            have h1 : (qAF ξ).1 = 0 := by dsimp only [qAF]; rw [hq0, map_zero, Prod.fst_zero]
            exact (hqAF_fst_pos ξ).ne' h1
        have hin := (innerSL ℝ : E₂ →L[ℝ] E₂ →L[ℝ] ℝ).continuous.comp hqA_cont
        have hsr := (ContinuousLinearMap.smulRightL ℝ E₂ E₂).continuous₂
        exact hden.smul (hsr.comp (hin.prodMk hqA_cont))
      have hsub := hPAW_cont.sub hterm
      exact continuous_const.clm_comp (hsub.clm_comp continuous_const)
    exact hP_op_cont.congr fun ξ ↦ (hP_eq ξ).symm
  have hu_cont :
      Continuous (fun ξ : XiK m k ↦ (xiKNormalBundleEquiv m k (lorentzActXiK A ξ)).1.2) := by
    let zOf : XiK m k → EuclideanSpace ℝ (Fin (m + 1)) := fun ξ ↦ ((qAF ξ).1)⁻¹ • (qAF ξ).2
    have hzOf_cont : Continuous zOf :=
      ((continuous_fst.comp hqAF_cont).inv₀ fun ξ ↦ (hqAF_fst_pos ξ).ne').smul
        (continuous_snd.comp hqAF_cont)
    have hz_eq : ∀ ξ : XiK m k,
        (originFoot (lorentzActXiK A ξ)).ofWithMetric =
          (Real.sqrt (1 - ‖zOf ξ‖ ^ 2))⁻¹ • zOf ξ := fun ξ ↦ by
      set η := lorentzActXiK A ξ
      have hq := hqAF_eq ξ
      have ht := hypTime_pos (originFoot η).ofWithMetric
      have hq_norm_ne : ‖e (hypLift (originFoot η).ofWithMetric)‖ ≠ 0 :=
        norm_ne_zero_iff.mpr fun h0 ↦ ht.ne' (by
          have h1 := e.injective (by simpa using h0)
          simpa [hypLift_fst] using congrArg Prod.fst h1)
      have hz_eq' :
          zOf ξ = (hypTime (originFoot η).ofWithMetric)⁻¹ • (originFoot η).ofWithMetric := by
        dsimp only [zOf]
        rw [hq, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, hypLift_fst, hypLift_snd, smul_smul]
        have h1 : (hypTime (originFoot η).ofWithMetric /
            ‖e (hypLift (originFoot η).ofWithMetric)‖ ^ 2 *
            hypTime (originFoot η).ofWithMetric)⁻¹ *
            (hypTime (originFoot η).ofWithMetric /
            ‖e (hypLift (originFoot η).ofWithMetric)‖ ^ 2) =
            (hypTime (originFoot η).ofWithMetric)⁻¹ := by
          field_simp [ht.ne', hq_norm_ne]
        rw [h1]
      have htsq : hypTime (originFoot η).ofWithMetric ^ 2 =
          1 + ‖(originFoot η).ofWithMetric‖ ^ 2 :=
        hypTime_sq (originFoot η).ofWithMetric
      have hz_norm : 1 - ‖zOf ξ‖ ^ 2 = (hypTime (originFoot η).ofWithMetric ^ 2)⁻¹ := by
        rw [hz_eq', norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht), mul_pow, inv_pow]
        field_simp [ht.ne']; linarith
      rw [hz_norm, Real.sqrt_inv, Real.sqrt_sq ht.le, inv_inv, hz_eq', smul_smul,
        mul_inv_cancel₀ ht.ne', one_smul]
    have hnorm_lt : ∀ ξ : XiK m k, ‖zOf ξ‖ < 1 := fun ξ ↦ by
      set η := lorentzActXiK A ξ
      have ht := hypTime_pos (originFoot η).ofWithMetric
      have hq := hqAF_eq ξ
      have hq_norm_ne : ‖e (hypLift (originFoot η).ofWithMetric)‖ ≠ 0 :=
        norm_ne_zero_iff.mpr fun h0 ↦ ht.ne' (by
          have h1 := e.injective (by simpa using h0)
          simpa [hypLift_fst] using congrArg Prod.fst h1)
      have hz_eq' :
          zOf ξ = (hypTime (originFoot η).ofWithMetric)⁻¹ • (originFoot η).ofWithMetric := by
        dsimp only [zOf]
        rw [hq, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, hypLift_fst, hypLift_snd, smul_smul]
        have h1 : (hypTime (originFoot η).ofWithMetric /
            ‖e (hypLift (originFoot η).ofWithMetric)‖ ^ 2 *
            hypTime (originFoot η).ofWithMetric)⁻¹ *
            (hypTime (originFoot η).ofWithMetric /
            ‖e (hypLift (originFoot η).ofWithMetric)‖ ^ 2) =
            (hypTime (originFoot η).ofWithMetric)⁻¹ := by
          field_simp [ht.ne', hq_norm_ne]
        rw [h1]
      rw [hz_eq', norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht), ← div_eq_inv_mul,
        div_lt_one ht]
      exact norm_lt_hypTime _
    have hy_cont :
        Continuous (fun ξ : XiK m k ↦ (originFoot (lorentzActXiK A ξ)).ofWithMetric) := by
      have hsc := (((continuous_const (y := (1 : ℝ))).sub (hzOf_cont.norm.pow 2)).sqrt.inv₀
        fun ξ ↦ Real.sqrt_ne_zero'.mpr (by
          change 0 < (1 : ℝ) - ‖zOf ξ‖ ^ 2
          have h := hnorm_lt ξ
          nlinarith [norm_nonneg (zOf ξ)])).smul hzOf_cont
      exact hsc.congr fun ξ ↦ (hz_eq ξ).symm
    have hinv_exp : Continuous (fun y : EuclideanSpace ℝ (Fin (m + 1)) ↦
        if y = 0 then 0 else (Real.arsinh ‖y‖ / ‖y‖) • y) :=
      continuous_hypExpInv m
    have heq_snd : (fun ξ : XiK m k ↦ (xiKNormalBundleEquiv m k (lorentzActXiK A ξ)).1.2) =
        fun ξ ↦ (fun y : EuclideanSpace ℝ (Fin (m + 1)) ↦
          if y = 0 then 0 else (Real.arsinh ‖y‖ / ‖y‖) • y)
          ((originFoot (lorentzActXiK A ξ)).ofWithMetric) :=
      funext fun _ ↦ rfl
    rw [heq_snd]
    exact hinv_exp.comp hy_cont
  exact (hP_cont.prodMk hu_cont).subtype_mk _

/-- Borel measurability of `ξ ↦ lorentzActXiK A ξ` on `XiK m k`. -/
@[fun_prop]
theorem measurable_lorentzActXiK {m k : ℕ} (A : LorentzGroup m) :
    Measurable (lorentzActXiK (k := k) A) :=
  (continuous_lorentzActXiK A).measurable

end Papers.arxiv_2610_39502
