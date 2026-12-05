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

public import Papers.arxiv_2610_39502.WeightedMeasures

import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Function.Jacobian
import TauCeti.Analysis.Normed.Module.Normalize.Measurable
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Bispherical Integration, Lorentz-Boost Foot Geometry, and Continuity of Plane Pencils

This module develops the spherical, bispherical, and hyperbolic perpendicular-foot geometric
machinery needed for the weighted totally geodesic `k`-plane transform, its dual, and formal
duality in Section 3 of Datta, Deshmukh, and Kumar (`arXiv:2610.39502v1`), in Lean with standard
axioms:

1. **Sphere Haar pushforward and orthogonal splitting**: `orthSphereAct`, `lintegral_orthSphereAct`,
   and the isometric splitting `splitEquiv : ℝ^{m+1} ≃ₗᵢ[ℝ] ℝ^k ×₂ ℝ^{m+1-k}`.
2. **Bispherical integration on `S^m`**: `bisphericalMap` and `lintegral_toSphere_bispherical`
   (`1 ≤ k ≤ m`), decomposing `(volume : Measure ℝ^{m+1}).toSphere` over
   `S^{k-1} × S^{m-k} × (0, π / 2)` with density `sin^{m - k} θ cos^{k - 1} θ`.
3. **Standard `k`-plane foot-of-perpendicular and boost-conjugation identities**:
   `originFoot_lorentzActXiK`, `footOfPerp_stdXiK_ofWithMetric`,
   `sinh_hypDist_footOfPerp_stdXiK`, `sinh_distOriginXiK_lorentzActXiK_stdXiK`, and joint
   continuity of the pencil map `(x, Q) ↦ lorentzActXiK (boostTo x) (orthActXiK Q (stdXiK))`.

## Main declarations

* `Papers.arxiv_2610_39502.orthSphereAct`, `Papers.arxiv_2610_39502.lintegral_orthSphereAct`.
* `Papers.arxiv_2610_39502.splitEquiv`, `Papers.arxiv_2610_39502.bisphericalMap`,
  `Papers.arxiv_2610_39502.lintegral_toSphere_bispherical`.
* `Papers.arxiv_2610_39502.footOfPerp_lorentzActXiK`,
  `Papers.arxiv_2610_39502.originFoot_lorentzActXiK`,
  `Papers.arxiv_2610_39502.sinh_hypDist_footOfPerp_stdXiK`,
  `Papers.arxiv_2610_39502.sinh_distOriginXiK_lorentzActXiK_stdXiK`,
  `Papers.arxiv_2610_39502.continuous_throughParam`.

## Source correspondence

* Section 3 (`\label{TransfosmPreliminariesSection}`, lines 250–402): spherical averaging,
  bispherical coordinates, and perpendicular-distance identities along cosets `g K • ℍ^k`.

## Formalization Notes

None in this module.
-/

public section

noncomputable section

open Bundle Manifold MeasureTheory Metric Set Filter Topology
open TauCeti TauCeti.Manifold TauCeti.Mostow
open scoped ENNReal InnerProductSpace Manifold Matrix Real

namespace Papers.arxiv_2610_39502

/-! ### 1. Sphere Haar Pushforward -/

/-- Orthogonal group action of `Matrix.orthogonalGroup (Fin d) ℝ` on the unit sphere `S^{d-1}`. -/
def orthSphereAct {d : ℕ} (Q : Matrix.orthogonalGroup (Fin d) ℝ)
    (u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    sphere (0 : EuclideanSpace ℝ (Fin d)) 1 :=
  ⟨MeasureTheory.orthToLinearIsometryEquiv Q u, by
    have hx := mem_sphere_zero_iff_norm.mp u.2
    rw [mem_sphere_zero_iff_norm, (MeasureTheory.orthToLinearIsometryEquiv Q).norm_map, hx]⟩

@[simp]
theorem coe_orthSphereAct {d : ℕ} (Q : Matrix.orthogonalGroup (Fin d) ℝ)
    (u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    (orthSphereAct Q u : EuclideanSpace ℝ (Fin d)) =
      MeasureTheory.orthToLinearIsometryEquiv Q u := by rfl

theorem orthSphereAct_mul {d : ℕ} (Q R : Matrix.orthogonalGroup (Fin d) ℝ)
    (u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    orthSphereAct (Q * R) u = orthSphereAct Q (orthSphereAct R u) := by
  apply Subtype.ext
  simp [coe_orthSphereAct, map_mul]

@[continuity, fun_prop]
theorem continuous_orthSphereAct (d : ℕ) :
    Continuous (fun p : Matrix.orthogonalGroup (Fin d) ℝ ×
      sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦ orthSphereAct p.1 p.2) := by
  refine Continuous.subtype_mk ?_ _
  exact ((MeasureTheory.continuous_orthToLinearIsometryEquiv d).comp continuous_fst).clm_apply
    (continuous_subtype_val.comp continuous_snd)

theorem exists_orthSphereAct_eq {d : ℕ}
    (u v : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    ∃ Q : Matrix.orthogonalGroup (Fin d) ℝ, orthSphereAct Q u = v := by
  rcases d with _ | m
  · have hu : ‖(u : EuclideanSpace ℝ (Fin 0))‖ = 1 := norm_eq_of_mem_sphere u
    rw [Subsingleton.elim (u : EuclideanSpace ℝ (Fin 0)) 0, norm_zero] at hu
    norm_num at hu
  · have hu : ‖(u : EuclideanSpace ℝ (Fin (m + 1)))‖ = 1 := norm_eq_of_mem_sphere u
    have hv : ‖(v : EuclideanSpace ℝ (Fin (m + 1)))‖ = 1 := norm_eq_of_mem_sphere v
    obtain ⟨U₁, hU₁⟩ := LorentzGroup.exists_linearIsometryEquiv_single_zero hu
    obtain ⟨U₂, hU₂⟩ := LorentzGroup.exists_linearIsometryEquiv_single_zero hv
    obtain ⟨Q, hQ⟩ := MeasureTheory.orthToLinearIsometryEquiv_surjective (m + 1) (U₂ * U₁.symm)
    refine ⟨Q, Subtype.ext ?_⟩
    rw [coe_orthSphereAct, hQ]
    change U₂ (U₁.symm u) = v
    rw [← hU₁, U₁.symm_apply_apply, hU₂]

private lemma map_orthSphereAct_toSphere {d : ℕ} (Q : Matrix.orthogonalGroup (Fin d) ℝ) :
    ((volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere).map (orthSphereAct Q) =
      (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere := by
  let U := MeasureTheory.orthToLinearIsometryEquiv Q
  change ((volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere).map
      (Subtype.map U fun x hx ↦ by
        rw [mem_sphere_zero_iff_norm] at hx ⊢; rwa [U.norm_map]) = _
  rw [U.map_toSphere, U.measurePreserving.map_eq]

private lemma smul_map_orthSphereAct_eq_toSphere {d : ℕ}
    (u₀ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    ENNReal.ofReal (sphereArea d) •
        (MeasureTheory.orthogonalHaarProbMeasure d).map (fun Q ↦ orthSphereAct Q u₀) =
      (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere := by
  let γ := MeasureTheory.orthogonalHaarProbMeasure d
  let σ := (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere
  have hmeas_left : Measurable (fun Q : Matrix.orthogonalGroup (Fin d) ℝ ↦ orthSphereAct Q u₀) :=
    ((continuous_orthSphereAct d).comp (continuous_id.prodMk continuous_const)).measurable
  ext s hs
  let g : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ≥0∞ := s.indicator 1
  have hg : Measurable g := measurable_one.indicator hs
  let f : Matrix.orthogonalGroup (Fin d) ℝ × sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ≥0∞ :=
    fun p ↦ g (orthSphereAct p.1 p.2)
  have hf : Measurable f := hg.comp (continuous_orthSphereAct d).measurable
  have h1 : ∫⁻ Q, ∫⁻ ω, f (Q, ω) ∂σ ∂γ = σ s := by
    have hin : ∀ Q, ∫⁻ ω, f (Q, ω) ∂σ = σ s := fun Q ↦ by
      have hmQ : Measurable (orthSphereAct Q) :=
        ((continuous_orthSphereAct d).comp (continuous_const.prodMk continuous_id)).measurable
      change ∫⁻ ω, g (orthSphereAct Q ω) ∂σ = σ s
      rw [← lintegral_map hg hmQ, map_orthSphereAct_toSphere Q]
      exact lintegral_indicator_one hs
    simp_rw [hin]
    simp [γ]
  have h2 : ∫⁻ ω, ∫⁻ Q, f (Q, ω) ∂γ ∂σ =
      ENNReal.ofReal (sphereArea d) * (γ.map (fun Q ↦ orthSphereAct Q u₀) s) := by
    have hin : ∀ ω, ∫⁻ Q, f (Q, ω) ∂γ = γ.map (fun Q ↦ orthSphereAct Q u₀) s := fun ω ↦ by
      obtain ⟨R, rfl⟩ := exists_orthSphereAct_eq u₀ ω
      change ∫⁻ Q, g (orthSphereAct Q (orthSphereAct R u₀)) ∂γ = _
      simp_rw [← orthSphereAct_mul]
      rw [lintegral_mul_right_eq_self (fun Q ↦ g (orthSphereAct Q u₀)) R,
        ← lintegral_map hg hmeas_left]
      exact lintegral_indicator_one hs
    simp_rw [hin]
    rw [lintegral_const, ofReal_sphereArea, mul_comm]
  have hfub := (lintegral_prod (μ := γ) (ν := σ) f hf.aemeasurable).symm.trans
    (lintegral_prod_symm (μ := γ) (ν := σ) f hf.aemeasurable)
  rw [h1, h2] at hfub
  simpa [ENNReal.smul_def, smul_eq_mul] using hfub.symm

/-- Normalized Haar integral over `O(d)` of a function evaluated along an orbit `Q • u₀` equals
the normalized spherical integral over `S^{d-1}` (`1 ≤ d`). -/
theorem lintegral_orthSphereAct {d : ℕ} (hd : 1 ≤ d)
    (u₀ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    {g : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ Q, g (orthSphereAct Q u₀) ∂MeasureTheory.orthogonalHaarProbMeasure d =
      (ENNReal.ofReal (sphereArea d))⁻¹ *
        ∫⁻ ω, g ω ∂(volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere := by
  have hpos : 0 < ENNReal.ofReal (sphereArea d) := ENNReal.ofReal_pos.mpr (sphereArea_pos hd)
  have htop : ENNReal.ofReal (sphereArea d) ≠ ⊤ := ENNReal.ofReal_ne_top
  have hm : Measurable (fun Q : Matrix.orthogonalGroup (Fin d) ℝ ↦ orthSphereAct Q u₀) :=
    ((continuous_orthSphereAct d).comp (continuous_id.prodMk continuous_const)).measurable
  have h := congrArg (fun μ : Measure (sphere (0 : EuclideanSpace ℝ (Fin d)) 1) ↦ ∫⁻ ω, g ω ∂μ)
    (smul_map_orthSphereAct_eq_toSphere u₀)
  rw [lintegral_smul_measure, lintegral_map hg hm, smul_eq_mul] at h
  rw [← h, ← mul_assoc, ENNReal.inv_mul_cancel hpos.ne' htop, one_mul]

/-! ### 2. Orthogonal Splitting and Bispherical Coordinates on `S^m` -/

/-- Orthogonal coordinate splitting `ℝ^{m+1} ≃ₗᵢ[ℝ] ℝ^k ×₂ ℝ^{m+1-k}`. -/
def splitEquiv (m k : ℕ) (hk : k ≤ m) :
    EuclideanSpace ℝ (Fin (m + 1)) ≃ₗᵢ[ℝ]
      WithLp 2 (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (m + 1 - k))) where
  toFun v := WithLp.toLp 2
    (WithLp.toLp 2 (fun i : Fin k ↦ v.ofLp ⟨i.1, by omega⟩),
      WithLp.toLp 2 (fun j : Fin (m + 1 - k) ↦ v.ofLp ⟨k + j.1, by omega⟩))
  invFun p := WithLp.toLp 2 (fun idx : Fin (m + 1) ↦
    if h : idx.1 < k then p.fst.ofLp ⟨idx.1, h⟩
    else p.snd.ofLp ⟨idx.1 - k, by omega⟩)
  map_add' x y := by
    apply WithLp.ofLp_injective 2
    apply Prod.ext <;> ext i <;> rfl
  map_smul' c x := by
    apply WithLp.ofLp_injective 2
    apply Prod.ext <;> ext i <;> rfl
  left_inv v := by
    apply WithLp.ofLp_injective 2
    funext idx
    change (if h : idx.1 < k then v.ofLp ⟨idx.1, by omega⟩
      else v.ofLp ⟨k + (idx.1 - k), by omega⟩) = v.ofLp idx
    split_ifs with h
    · rfl
    · exact congrArg v.ofLp (Fin.ext (by dsimp only; omega))
  right_inv p := by
    apply WithLp.ofLp_injective 2
    apply Prod.ext
    · apply WithLp.ofLp_injective 2
      funext i
      change (if h : i.1 < k then p.fst.ofLp ⟨i.1, h⟩
        else p.snd.ofLp ⟨i.1 - k, by omega⟩) = p.fst.ofLp i
      exact dite_eq_left i.2
    · apply WithLp.ofLp_injective 2
      funext j
      have hnot : ¬ (k + j.1 < k) := by omega
      change (if h : k + j.1 < k then p.fst.ofLp ⟨k + j.1, h⟩
        else p.snd.ofLp ⟨k + j.1 - k, by omega⟩) = p.snd.ofLp j
      rw [dite_eq_right hnot]
      exact congrArg p.snd.ofLp (Fin.ext (by dsimp only; omega))
  norm_map' v := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2]
    change ‖WithLp.toLp 2 (fun i : Fin k ↦ v.ofLp ⟨i.1, by omega⟩)‖ ^ 2 +
        ‖WithLp.toLp 2 (fun j : Fin (m + 1 - k) ↦ v.ofLp ⟨k + j.1, by omega⟩)‖ ^ 2 = ‖v‖ ^ 2
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    let e : Fin (k + (m + 1 - k)) ≃ Fin (m + 1) := finCongr (by omega)
    rw [← e.sum_comp (fun idx ↦ ‖v.ofLp idx‖ ^ 2), Fin.sum_univ_add]
    congr 1

theorem splitEquiv_snd_eq_zero_iff {m k : ℕ} (hk : k ≤ m)
    (v : EuclideanSpace ℝ (Fin (m + 1))) :
    (splitEquiv m k hk v).snd = 0 ↔ v ∈ stdSubspace m k hk := by
  have hproj : v ∈ stdSubspace m k hk ↔
      (MeasureTheory.stdCoordProj (m + 1) k (Nat.le_succ_of_le hk)).1 v = v := by
    rw [MeasureTheory.coe_stdCoordProj, Submodule.starProjection_eq_self_iff]
  rw [hproj]
  constructor
  · intro hsnd
    ext idx
    rw [MeasureTheory.stdCoordProj_apply_ofLp]
    split_ifs with hlt
    · rfl
    · have h0 := congrArg (fun w : EuclideanSpace ℝ (Fin (m + 1 - k)) ↦
        w.ofLp ⟨idx.1 - k, by omega⟩) hsnd
      change v.ofLp ⟨k + (idx.1 - k), by omega⟩ = 0 at h0
      have hidx : (⟨k + (idx.1 - k), by omega⟩ : Fin (m + 1)) = idx := by
        ext; dsimp only; omega
      rw [hidx] at h0
      exact h0.symm
  · intro hv
    ext j
    have h0 := congrArg (fun w : EuclideanSpace ℝ (Fin (m + 1)) ↦
      w.ofLp ⟨k + j.1, by omega⟩) hv
    rw [MeasureTheory.stdCoordProj_apply_ofLp] at h0
    have hnot : ¬ ((⟨k + j.1, by omega⟩ : Fin (m + 1)).1 < k) := by
      change ¬ (k + j.1 < k); omega
    rw [ite_eq_right hnot] at h0
    exact h0.symm

theorem splitEquiv_fst_eq_zero_iff {m k : ℕ} (hk : k ≤ m)
    (v : EuclideanSpace ℝ (Fin (m + 1))) :
    (splitEquiv m k hk v).fst = 0 ↔ v ∈ (stdSubspace m k hk)ᗮ := by
  have horth : v ∈ (stdSubspace m k hk)ᗮ ↔
      (MeasureTheory.stdCoordProj (m + 1) k (Nat.le_succ_of_le hk)).1 v = 0 := by
    rw [MeasureTheory.coe_stdCoordProj]
    constructor
    · intro hv
      refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero (Submodule.zero_mem _)
        fun w hw ↦ ?_
      rw [sub_zero]
      exact (Submodule.mem_orthogonal' _ v).mp hv w hw
    · intro hv
      rw [Submodule.mem_orthogonal']
      intro w hw
      have hm := Submodule.sub_starProjection_mem_orthogonal (K := stdSubspace m k hk) v
      rw [hv, sub_zero] at hm
      exact (Submodule.mem_orthogonal' _ v).mp hm w hw
  rw [horth]
  constructor
  · intro hfst
    ext idx
    rw [MeasureTheory.stdCoordProj_apply_ofLp]
    split_ifs with hlt
    · exact congrArg (fun w : EuclideanSpace ℝ (Fin k) ↦ w.ofLp ⟨idx.1, hlt⟩) hfst
    · rfl
  · intro hv
    ext i
    have h0 := congrArg (fun w : EuclideanSpace ℝ (Fin (m + 1)) ↦
      w.ofLp ⟨i.1, by omega⟩) hv
    rw [MeasureTheory.stdCoordProj_apply_ofLp] at h0
    have hlt : (⟨i.1, by omega⟩ : Fin (m + 1)).1 < k := i.2
    rwa [ite_eq_left hlt] at h0

/-- Bispherical parametrization `S^{k-1} × S^{m-k} × ℝ → S^m` sending `(ζ, η, θ)` to
`(splitEquiv m k hk)⁻¹ (cos θ • ζ, sin θ • η)`. -/
def bisphericalMap (m k : ℕ) (hk : k ≤ m)
    (ζ : sphere (0 : EuclideanSpace ℝ (Fin k)) 1)
    (η : sphere (0 : EuclideanSpace ℝ (Fin (m + 1 - k))) 1) (θ : ℝ) :
    sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 :=
  ⟨(splitEquiv m k hk).symm (WithLp.toLp 2 (Real.cos θ • (ζ : EuclideanSpace ℝ (Fin k)),
      Real.sin θ • (η : EuclideanSpace ℝ (Fin (m + 1 - k))))), by
    rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map,
      ← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero, WithLp.prod_norm_sq_eq_of_L2]
    change ‖Real.cos θ • (ζ : EuclideanSpace ℝ (Fin k))‖ ^ 2 +
      ‖Real.sin θ • (η : EuclideanSpace ℝ (Fin (m + 1 - k)))‖ ^ 2 = 1
    simp only [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_eq_abs, sq_abs]
    exact Real.cos_sq_add_sin_sq θ⟩

@[simp]
theorem coe_bisphericalMap (m k : ℕ) (hk : k ≤ m)
    (ζ : sphere (0 : EuclideanSpace ℝ (Fin k)) 1)
    (η : sphere (0 : EuclideanSpace ℝ (Fin (m + 1 - k))) 1) (θ : ℝ) :
    (bisphericalMap m k hk ζ η θ : EuclideanSpace ℝ (Fin (m + 1))) =
      (splitEquiv m k hk).symm (WithLp.toLp 2 (Real.cos θ • (ζ : EuclideanSpace ℝ (Fin k)),
        Real.sin θ • (η : EuclideanSpace ℝ (Fin (m + 1 - k))))) := by rfl

@[continuity, fun_prop]
theorem continuous_bisphericalMap (m k : ℕ) (hk : k ≤ m) :
    Continuous (fun p : (sphere (0 : EuclideanSpace ℝ (Fin k)) 1 ×
        sphere (0 : EuclideanSpace ℝ (Fin (m + 1 - k))) 1) × ℝ ↦
      bisphericalMap m k hk p.1.1 p.1.2 p.2) := by
  refine Continuous.subtype_mk ((splitEquiv m k hk).symm.continuous.comp
    ((WithLp.prod_continuous_toLp 2 _ _).comp ?_)) _
  exact ((Real.continuous_cos.comp continuous_snd).smul
    (continuous_subtype_val.comp (continuous_fst.comp continuous_fst))).prodMk
    ((Real.continuous_sin.comp continuous_snd).smul
      (continuous_subtype_val.comp (continuous_snd.comp continuous_fst)))

private lemma image_polarCoord_symm_firstQuadrant :
    polarCoord.symm '' (Ioi (0 : ℝ) ×ˢ Ioo 0 (Real.pi / 2)) =
      Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ) := by
  ext ⟨r₁, r₂⟩
  simp only [mem_image, mem_prod, mem_Ioi, mem_Ioo]
  constructor
  · rintro ⟨⟨r, θ⟩, ⟨hr, hθ1, hθ2⟩, hEq⟩
    have hr1 : r * Real.cos θ = r₁ := congrArg Prod.fst hEq
    have hr2 : r * Real.sin θ = r₂ := congrArg Prod.snd hEq
    rw [← hr1, ← hr2]
    exact ⟨mul_pos hr (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθ2⟩),
      mul_pos hr (Real.sin_pos_of_pos_of_lt_pi hθ1 (by linarith [Real.pi_pos]))⟩
  · rintro ⟨hr₁, hr₂⟩
    let r := Real.sqrt (r₁ ^ 2 + r₂ ^ 2)
    let θ := Real.arctan (r₂ / r₁)
    have hr : 0 < r := Real.sqrt_pos.mpr (by positivity)
    have hθ1 : 0 < θ := Real.arctan_pos.mpr (div_pos hr₂ hr₁)
    have hθ2 : θ < Real.pi / 2 := Real.arctan_lt_pi_div_two _
    have hsq : Real.sqrt (1 + (r₂ / r₁) ^ 2) = r / r₁ := by
      have hid : 1 + (r₂ / r₁) ^ 2 = (r / r₁) ^ 2 := by
        dsimp only [r]; rw [div_pow, div_pow, Real.sq_sqrt (by positivity)]; field_simp [hr₁.ne']
      rw [hid, Real.sqrt_sq (by positivity)]
    refine ⟨⟨r, θ⟩, ⟨hr, hθ1, hθ2⟩, Prod.ext ?_ ?_⟩
    · change r * Real.cos θ = r₁
      dsimp only [θ]; rw [Real.cos_arctan, hsq]; field_simp [hr₁.ne', hr.ne']
    · change r * Real.sin θ = r₂
      dsimp only [θ]; rw [Real.sin_arctan, hsq]; field_simp [hr₁.ne', hr.ne']

private lemma setLIntegral_firstQuadrant_polarCoord (h : ℝ × ℝ → ℝ≥0∞) :
    ∫⁻ z in Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ), h z =
      ∫⁻ p in Ioi (0 : ℝ) ×ˢ Ioo 0 (Real.pi / 2),
        ENNReal.ofReal p.1 * h (p.1 * Real.cos p.2, p.1 * Real.sin p.2) := by
  have hsub : Ioi (0 : ℝ) ×ˢ Ioo 0 (Real.pi / 2) ⊆ polarCoord.target := by
    rintro ⟨r, θ⟩ ⟨hr, h1, h2⟩
    exact ⟨hr, by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hmeas : MeasurableSet (Ioi (0 : ℝ) ×ˢ Ioo 0 (Real.pi / 2)) :=
    measurableSet_Ioi.prod measurableSet_Ioo
  rw [← image_polarCoord_symm_firstQuadrant,
    lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hmeas
      (fun p _ ↦ (hasFDerivAt_polarCoord_symm p).hasFDerivWithinAt)
      (polarCoord.symm.injOn.mono hsub)]
  refine setLIntegral_congr_fun hmeas fun p hp ↦ ?_
  rw [det_fderivPolarCoordSymm, abs_of_pos hp.1]
  rfl

private lemma gaussianMoment_pos_and_lt_top (d : ℕ) :
    0 < ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ d * Real.exp (-r ^ 2)) ∧
      (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ d * Real.exp (-r ^ 2))) < ⊤ := by
  have hint : IntegrableOn (fun r : ℝ ↦ r ^ d * Real.exp (-r ^ 2)) (Ioi 0) := by
    simpa only [Real.rpow_natCast, neg_one_mul] using
      integrableOn_rpow_mul_exp_neg_mul_sq (b := 1) one_pos (s := (d : ℝ))
        (by linarith [Nat.cast_nonneg (α := ℝ) d])
  have hfin : (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ d * Real.exp (-r ^ 2))) < ⊤ := by
    refine (setLIntegral_mono' measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_).trans_lt
      hint.hasFiniteIntegral
    rw [← ofReal_norm, Real.norm_of_nonneg (mul_nonneg (pow_nonneg hr.le d) (Real.exp_pos _).le)]
  have hpos : 0 < ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ d * Real.exp (-r ^ 2)) := by
    have hsub : Ioo (1 : ℝ) 2 ⊆ Ioi (0 : ℝ) := fun r hr ↦ mem_Ioi.mpr (by linarith [hr.1])
    calc (0 : ℝ≥0∞) < ∫⁻ _ in Ioo (1 : ℝ) 2, ENNReal.ofReal (Real.exp (-4)) := by
          simp [Real.volume_Ioo, Real.exp_pos]
      _ ≤ ∫⁻ r in Ioo (1 : ℝ) 2, ENNReal.ofReal (r ^ d * Real.exp (-r ^ 2)) := by
          refine setLIntegral_mono' measurableSet_Ioo fun r hr ↦ ENNReal.ofReal_le_ofReal ?_
          have h1 : (1 : ℝ) ≤ r ^ d := one_le_pow₀ hr.1.le
          have h2 : Real.exp (-4) ≤ Real.exp (-r ^ 2) :=
            Real.exp_le_exp.mpr (by nlinarith [hr.1, hr.2])
          nlinarith [Real.exp_pos (-4)]
      _ ≤ ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ d * Real.exp (-r ^ 2)) :=
          lintegral_mono_set hsub
  exact ⟨hpos, hfin⟩

private lemma measurable_bisphericalMap_left {m k : ℕ} (hk : k ≤ m)
    (ζ : sphere (0 : EuclideanSpace ℝ (Fin k)) 1)
    (η : sphere (0 : EuclideanSpace ℝ (Fin (m + 1 - k))) 1) :
    Measurable (fun θ : ℝ ↦ bisphericalMap m k hk ζ η θ) :=
  ((continuous_bisphericalMap m k hk).comp
    ((continuous_const (y := (ζ, η))).prodMk continuous_id)).measurable

private lemma lintegral_bispherical_radial_slice {m k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ m)
    {g : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 → ℝ≥0∞} (hg : Measurable g)
    (e₀ : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)
    (ζ : sphere (0 : EuclideanSpace ℝ (Fin k)) 1)
    (η : sphere (0 : EuclideanSpace ℝ (Fin (m + 1 - k))) 1) :
    (∫⁻ r₁ in Ioi (0 : ℝ), ENNReal.ofReal (r₁ ^ (k - 1)) *
        ∫⁻ r₂ in Ioi (0 : ℝ), ENNReal.ofReal (r₂ ^ (m - k)) *
          (ENNReal.ofReal (Real.exp (-‖(splitEquiv m k hk).symm
              (WithLp.toLp 2 (r₁ • (ζ : EuclideanSpace ℝ (Fin k)),
                r₂ • (η : EuclideanSpace ℝ (Fin (m + 1 - k)))))‖ ^ 2)) *
            g (TauCeti.sphereDirection e₀ ((splitEquiv m k hk).symm
              (WithLp.toLp 2 (r₁ • (ζ : EuclideanSpace ℝ (Fin k)),
                r₂ • (η : EuclideanSpace ℝ (Fin (m + 1 - k))))))))) =
      (∫⁻ θ in Ioo (0 : ℝ) (Real.pi / 2),
          ENNReal.ofReal (Real.sin θ ^ (m - k) * Real.cos θ ^ (k - 1)) *
            g (bisphericalMap m k hk ζ η θ)) *
        ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ m * Real.exp (-r ^ 2)) := by
  let E := EuclideanSpace ℝ (Fin (m + 1))
  let E₁ := EuclideanSpace ℝ (Fin k)
  let E₂ := EuclideanSpace ℝ (Fin (m + 1 - k))
  let GP : E₁ × E₂ → ℝ≥0∞ := fun p ↦
    ENNReal.ofReal (Real.exp (-‖(splitEquiv m k hk).symm (WithLp.toLp 2 p)‖ ^ 2)) *
      g (TauCeti.sphereDirection e₀ ((splitEquiv m k hk).symm (WithLp.toLp 2 p)))
  have hGP : Measurable GP := by
    have h1 : Measurable (fun x : E ↦
        ENNReal.ofReal (Real.exp (-‖x‖ ^ 2)) * g (TauCeti.sphereDirection e₀ x)) :=
      (Real.continuous_exp.comp (continuous_norm.pow 2).neg).measurable.ennreal_ofReal.mul
        (hg.comp (TauCeti.measurable_sphereDirection e₀))
    have h2 : Continuous (fun p : E₁ × E₂ ↦ (splitEquiv m k hk).symm (WithLp.toLp 2 p)) :=
      (splitEquiv m k hk).symm.continuous.comp
        (WithLp.prodContinuousLinearEquiv 2 ℝ E₁ E₂).symm.continuous
    exact h1.comp h2.measurable
  let H : ℝ × ℝ → ℝ≥0∞ := fun z ↦
    ENNReal.ofReal (z.1 ^ (k - 1)) *
      (ENNReal.ofReal (z.2 ^ (m - k)) * GP (z.1 • (ζ : E₁), z.2 • (η : E₂)))
  have hH : Measurable H := by
    have hsm : Continuous (fun z : ℝ × ℝ ↦ (z.1 • (ζ : E₁), z.2 • (η : E₂))) :=
      (continuous_fst.smul continuous_const).prodMk (continuous_snd.smul continuous_const)
    exact ((measurable_fst.pow_const _).ennreal_ofReal).mul
      (((measurable_snd.pow_const _).ennreal_ofReal).mul (hGP.comp hsm.measurable))
  have hprod_eq : (∫⁻ r₁ in Ioi (0 : ℝ), ENNReal.ofReal (r₁ ^ (k - 1)) *
      ∫⁻ r₂ in Ioi (0 : ℝ), ENNReal.ofReal (r₂ ^ (m - k)) * GP (r₁ • (ζ : E₁), r₂ • (η : E₂))) =
      ∫⁻ z in Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ), H z := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod H hH.aemeasurable]
    refine setLIntegral_congr_fun measurableSet_Ioi fun r₁ _ ↦ ?_
    have hsm2 : Continuous (fun r₂ : ℝ ↦ (r₁ • (ζ : E₁), r₂ • (η : E₂))) :=
      continuous_const.prodMk (continuous_id.smul continuous_const)
    exact (lintegral_const_mul _ (((measurable_id.pow_const _).ennreal_ofReal).mul
      (hGP.comp hsm2.measurable))).symm
  change (∫⁻ r₁ in Ioi (0 : ℝ), ENNReal.ofReal (r₁ ^ (k - 1)) *
      ∫⁻ r₂ in Ioi (0 : ℝ), ENNReal.ofReal (r₂ ^ (m - k)) * GP (r₁ • (ζ : E₁), r₂ • (η : E₂))) = _
  rw [hprod_eq, setLIntegral_firstQuadrant_polarCoord H]
  have hcongr : ∫⁻ p in Ioi (0 : ℝ) ×ˢ Ioo 0 (Real.pi / 2),
        ENNReal.ofReal p.1 * H (p.1 * Real.cos p.2, p.1 * Real.sin p.2) =
      ∫⁻ p in Ioi (0 : ℝ) ×ˢ Ioo 0 (Real.pi / 2),
        ENNReal.ofReal (p.1 ^ m * Real.exp (-p.1 ^ 2)) *
          (ENNReal.ofReal (Real.sin p.2 ^ (m - k) * Real.cos p.2 ^ (k - 1)) *
            g (bisphericalMap m k hk ζ η p.2)) := by
    refine setLIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo)
      fun ⟨r, θ⟩ ⟨hr, hθ1, hθ2⟩ ↦ ?_
    have hr_pos : 0 < r := hr
    have hc_pos : 0 < Real.cos θ :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθ2⟩
    have hs_pos : 0 < Real.sin θ :=
      Real.sin_pos_of_pos_of_lt_pi hθ1 (by linarith [Real.pi_pos])
    have hsmul : (splitEquiv m k hk).symm
        (WithLp.toLp 2 ((r * Real.cos θ) • (ζ : E₁), (r * Real.sin θ) • (η : E₂))) =
        r • (bisphericalMap m k hk ζ η θ : E) := by
      change (splitEquiv m k hk).symm _ = r • (splitEquiv m k hk).symm _
      rw [← map_smul]
      congr 1
      apply WithLp.ofLp_injective 2
      apply Prod.ext
      · change (r * Real.cos θ) • (ζ : E₁) = r • (Real.cos θ • (ζ : E₁))
        rw [mul_smul]
      · change (r * Real.sin θ) • (η : E₂) = r • (Real.sin θ • (η : E₂))
        rw [mul_smul]
    dsimp only [H, GP]
    rw [hsmul, TauCeti.sphereDirection_smul_of_pos e₀ hr_pos,
      norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg hr_pos.le]
    have hpow : r * (r * Real.cos θ) ^ (k - 1) * (r * Real.sin θ) ^ (m - k) *
          Real.exp (-r ^ 2) =
        (r ^ m * Real.exp (-r ^ 2)) *
          (Real.sin θ ^ (m - k) * Real.cos θ ^ (k - 1)) := by
      rw [mul_pow, mul_pow]
      have hr_exp : r * r ^ (k - 1) * r ^ (m - k) = r ^ m := by
        calc r * r ^ (k - 1) * r ^ (m - k)
            = r ^ ((k - 1) + 1) * r ^ (m - k) := by rw [pow_succ']
          _ = r ^ (k + (m - k)) := by rw [Nat.sub_add_cancel hk1, ← pow_add]
          _ = r ^ m := by rw [Nat.add_sub_of_le hk]
      linear_combination (Real.cos θ ^ (k - 1) * Real.sin θ ^ (m - k) *
        Real.exp (-r ^ 2)) * hr_exp
    have hc_nn : 0 ≤ (r * Real.cos θ) ^ (k - 1) := pow_nonneg (mul_pos hr_pos hc_pos).le _
    have hs_nn : 0 ≤ (r * Real.sin θ) ^ (m - k) := pow_nonneg (mul_pos hr_pos hs_pos).le _
    have he_nn : 0 ≤ Real.exp (-r ^ 2) := (Real.exp_pos _).le
    rw [← mul_assoc, ← mul_assoc, ← mul_assoc]
    have hprod1 : ENNReal.ofReal r * ENNReal.ofReal ((r * Real.cos θ) ^ (k - 1)) =
        ENNReal.ofReal (r * (r * Real.cos θ) ^ (k - 1)) :=
      (ENNReal.ofReal_mul hr_pos.le).symm
    have hprod2 : ENNReal.ofReal (r * (r * Real.cos θ) ^ (k - 1)) *
          ENNReal.ofReal ((r * Real.sin θ) ^ (m - k)) =
        ENNReal.ofReal (r * (r * Real.cos θ) ^ (k - 1) * (r * Real.sin θ) ^ (m - k)) :=
      (ENNReal.ofReal_mul (mul_nonneg hr_pos.le hc_nn)).symm
    have hprod3 :
        ENNReal.ofReal (r * (r * Real.cos θ) ^ (k - 1) * (r * Real.sin θ) ^ (m - k)) *
          ENNReal.ofReal (Real.exp (-r ^ 2)) =
        ENNReal.ofReal (r * (r * Real.cos θ) ^ (k - 1) * (r * Real.sin θ) ^ (m - k) *
          Real.exp (-r ^ 2)) :=
      (ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hr_pos.le hc_nn) hs_nn)).symm
    rw [hprod1, hprod2, hprod3, hpow,
      ENNReal.ofReal_mul (mul_nonneg (pow_nonneg hr_pos.le _) he_nn), mul_assoc]
  rw [hcongr, Measure.volume_eq_prod, ← Measure.prod_restrict]
  let f₁ : ℝ → ℝ≥0∞ := fun r ↦ ENNReal.ofReal (r ^ m * Real.exp (-r ^ 2))
  let f₂ : ℝ → ℝ≥0∞ := fun θ ↦
    ENNReal.ofReal (Real.sin θ ^ (m - k) * Real.cos θ ^ (k - 1)) * g (bisphericalMap m k hk ζ η θ)
  have hf1 : Measurable f₁ :=
    ((measurable_id.pow_const m).mul (Real.continuous_exp.comp (continuous_neg.comp
      (continuous_pow 2))).measurable).ennreal_ofReal
  have hf2 : Measurable f₂ := by
    have hw : Measurable (fun θ : ℝ ↦
        ENNReal.ofReal (Real.sin θ ^ (m - k) * Real.cos θ ^ (k - 1))) :=
      ((Real.continuous_sin.pow _).mul (Real.continuous_cos.pow _)).measurable.ennreal_ofReal
    exact hw.mul (hg.comp (measurable_bisphericalMap_left hk ζ η))
  exact (lintegral_prod_mul (f := f₁) (g := f₂) hf1.aemeasurable hf2.aemeasurable).trans
    (mul_comm _ _)

private lemma lintegral_toSphere_bispherical_swap {m k : ℕ} (hk : k ≤ m)
    {g : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ ζ : sphere (0 : EuclideanSpace ℝ (Fin k)) 1,
      (∫⁻ η : sphere (0 : EuclideanSpace ℝ (Fin (m + 1 - k))) 1,
        (∫⁻ θ in Set.Ioo (0 : ℝ) (Real.pi / 2),
          ENNReal.ofReal (Real.sin θ ^ (m - k) * Real.cos θ ^ (k - 1)) *
            g (bisphericalMap m k hk ζ η θ))
        ∂(volume : Measure (EuclideanSpace ℝ (Fin (m + 1 - k)))).toSphere)
      ∂(volume : Measure (EuclideanSpace ℝ (Fin k))).toSphere) =
      ∫⁻ θ in Set.Ioo (0 : ℝ) (Real.pi / 2),
        ENNReal.ofReal (Real.sin θ ^ (m - k) * Real.cos θ ^ (k - 1)) *
          ∫⁻ ζ : sphere (0 : EuclideanSpace ℝ (Fin k)) 1,
            (∫⁻ η : sphere (0 : EuclideanSpace ℝ (Fin (m + 1 - k))) 1,
              g (bisphericalMap m k hk ζ η θ)
              ∂(volume : Measure (EuclideanSpace ℝ (Fin (m + 1 - k)))).toSphere)
            ∂(volume : Measure (EuclideanSpace ℝ (Fin k))).toSphere := by
  let S₁ := sphere (0 : EuclideanSpace ℝ (Fin k)) 1
  let S₂ := sphere (0 : EuclideanSpace ℝ (Fin (m + 1 - k))) 1
  let μ₁ := (volume : Measure (EuclideanSpace ℝ (Fin k))).toSphere
  let μ₂ := (volume : Measure (EuclideanSpace ℝ (Fin (m + 1 - k)))).toSphere
  let μθ := (volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) (Real.pi / 2))
  let w : ℝ → ℝ≥0∞ := fun θ ↦ ENNReal.ofReal (Real.sin θ ^ (m - k) * Real.cos θ ^ (k - 1))
  have hw : Measurable w :=
    ((Real.continuous_sin.pow (m - k)).mul
      (Real.continuous_cos.pow (k - 1))).measurable.ennreal_ofReal
  have hbm : Continuous (fun p : (S₁ × S₂) × ℝ ↦ bisphericalMap m k hk p.1.1 p.1.2 p.2) :=
    continuous_bisphericalMap m k hk
  have hcm1 : ∀ ζ : S₁,
      Measurable (fun q : S₂ × ℝ ↦ w q.2 * g (bisphericalMap m k hk ζ q.1 q.2)) :=
    fun ζ ↦ (hw.comp measurable_snd).mul
      (hg.comp (hbm.comp
        ((continuous_const.prodMk continuous_fst).prodMk continuous_snd)).measurable)
  have hswap1 :
      (∫⁻ ζ : S₁, (∫⁻ η : S₂, (∫⁻ θ, w θ * g (bisphericalMap m k hk ζ η θ) ∂μθ) ∂μ₂) ∂μ₁) =
      ∫⁻ ζ : S₁, (∫⁻ θ, w θ * ∫⁻ η : S₂, g (bisphericalMap m k hk ζ η θ) ∂μ₂ ∂μθ) ∂μ₁ := by
    refine lintegral_congr fun ζ ↦ ?_
    rw [lintegral_lintegral_swap (f := fun η θ ↦ w θ * g (bisphericalMap m k hk ζ η θ))
      (hcm1 ζ).aemeasurable]
    refine lintegral_congr fun θ ↦ ?_
    exact lintegral_const_mul _ (hg.comp (hbm.comp
      ((continuous_const.prodMk continuous_id).prodMk continuous_const)).measurable)
  change (∫⁻ ζ : S₁, (∫⁻ η : S₂,
      (∫⁻ θ, w θ * g (bisphericalMap m k hk ζ η θ) ∂μθ) ∂μ₂) ∂μ₁) =
    ∫⁻ θ, w θ * ∫⁻ ζ : S₁, (∫⁻ η : S₂, g (bisphericalMap m k hk ζ η θ) ∂μ₂) ∂μ₁ ∂μθ
  rw [hswap1]
  let F : S₁ → ℝ → ℝ≥0∞ := fun ζ θ ↦ w θ * ∫⁻ η : S₂, g (bisphericalMap m k hk ζ η θ) ∂μ₂
  have hF_meas : Measurable (Function.uncurry F) := by
    have hm_g : Measurable (fun p : (S₁ × ℝ) × S₂ ↦ g (bisphericalMap m k hk p.1.1 p.2 p.1.2)) :=
      hg.comp (hbm.comp (((continuous_fst.comp continuous_fst).prodMk continuous_snd).prodMk
        (continuous_snd.comp continuous_fst))).measurable
    exact (hw.comp measurable_snd).mul hm_g.lintegral_prod_right'
  have hswap2 := lintegral_lintegral_swap (μ := μ₁) (ν := μθ) hF_meas.aemeasurable
  refine hswap2.trans (lintegral_congr fun θ ↦ ?_)
  have hm_inner : Measurable (fun ζ : S₁ ↦ ∫⁻ η : S₂, g (bisphericalMap m k hk ζ η θ) ∂μ₂) := by
    have hm_g2 : Measurable (fun p : S₁ × S₂ ↦ g (bisphericalMap m k hk p.1 p.2 θ)) :=
      hg.comp (hbm.comp (continuous_id.prodMk continuous_const)).measurable
    exact hm_g2.lintegral_prod_right'
  exact lintegral_const_mul _ hm_inner

/-- **Bispherical integration on `S^m`** (`1 ≤ k ≤ m`):
decomposes `(volume : Measure ℝ^{m+1}).toSphere` over
`(ζ, η, θ) ∈ S^{k-1} × S^{m-k} × (0, π / 2)` with Jacobian `sin^{m - k} θ cos^{k - 1} θ`. -/
theorem lintegral_toSphere_bispherical {m k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ m)
    {g : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ ω, g ω ∂(volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))).toSphere =
      ∫⁻ θ in Set.Ioo (0 : ℝ) (Real.pi / 2),
        ENNReal.ofReal (Real.sin θ ^ (m - k) * Real.cos θ ^ (k - 1)) *
          ∫⁻ ζ : sphere (0 : EuclideanSpace ℝ (Fin k)) 1,
            (∫⁻ η : sphere (0 : EuclideanSpace ℝ (Fin (m + 1 - k))) 1,
              g (bisphericalMap m k hk ζ η θ)
              ∂(volume : Measure (EuclideanSpace ℝ (Fin (m + 1 - k)))).toSphere)
            ∂(volume : Measure (EuclideanSpace ℝ (Fin k))).toSphere := by
  let E := EuclideanSpace ℝ (Fin (m + 1))
  let E₁ := EuclideanSpace ℝ (Fin k)
  let E₂ := EuclideanSpace ℝ (Fin (m + 1 - k))
  have : Nontrivial E₁ := Module.nontrivial_of_finrank_pos (R := ℝ) (by
    rw [finrank_euclideanSpace_fin]; omega)
  have : Nontrivial E₂ := Module.nontrivial_of_finrank_pos (R := ℝ) (by
    rw [finrank_euclideanSpace_fin]; omega)
  let e₀ : sphere (0 : E) 1 :=
    ⟨EuclideanSpace.single 0 (1 : ℝ), by
      rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow,
        EuclideanSpace.norm_sq_eq]
      simp [EuclideanSpace.single]⟩
  obtain ⟨hI_pos, hI_top⟩ := gaussianMoment_pos_and_lt_top m
  let G : E → ℝ≥0∞ := fun x ↦
    ENNReal.ofReal (Real.exp (-‖x‖ ^ 2)) * g (TauCeti.sphereDirection e₀ x)
  have hG_meas : Measurable G :=
    (Real.continuous_exp.comp (continuous_norm.pow 2).neg).measurable.ennreal_ofReal.mul
      (hg.comp (TauCeti.measurable_sphereDirection e₀))
  have hWay1 : ∫⁻ x, G x =
      (∫⁻ ω, g ω ∂(volume : Measure E).toSphere) *
        ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ m * Real.exp (-r ^ 2)) := by
    rw [TauCeti.lintegral_eq_lintegral_toSphere_lintegral_Ioi hG_meas]
    have hdim : Module.finrank ℝ E - 1 = m := by simp [E]
    rw [hdim]
    have hray : ∀ ω : sphere (0 : E) 1,
        (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ m) * G (r • (ω : E))) =
          g ω * ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ m * Real.exp (-r ^ 2)) := fun ω ↦ by
      rw [← lintegral_const_mul _ (by fun_prop)]
      refine setLIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
      dsimp only [G]
      rw [TauCeti.sphereDirection_smul_of_pos e₀ hr ω, norm_smul, norm_eq_of_mem_sphere ω,
        mul_one, Real.norm_of_nonneg hr.le, ← mul_assoc,
        ← ENNReal.ofReal_mul (pow_nonneg hr.le m), mul_comm (g ω)]
    simp_rw [hray]
    exact lintegral_mul_const _ hg
  have hWay2 : ∫⁻ x, G x =
      (∫⁻ θ in Set.Ioo (0 : ℝ) (Real.pi / 2),
        ENNReal.ofReal (Real.sin θ ^ (m - k) * Real.cos θ ^ (k - 1)) *
          ∫⁻ ζ : sphere (0 : E₁) 1,
            (∫⁻ η : sphere (0 : E₂) 1, g (bisphericalMap m k hk ζ η θ)
              ∂(volume : Measure E₂).toSphere)
            ∂(volume : Measure E₁).toSphere) *
        ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ m * Real.exp (-r ^ 2)) := by
    have hmp1 := (splitEquiv m k hk).symm.measurePreserving
    rw [← hmp1.lintegral_comp_emb (splitEquiv m k hk).symm.toHomeomorph.measurableEmbedding,
      ← (WithLp.volume_preserving_toLp E₁ E₂).lintegral_comp_emb
        (MeasurableEquiv.toLp 2 (E₁ × E₂)).measurableEmbedding]
    let GP : E₁ × E₂ → ℝ≥0∞ := fun p ↦ G ((splitEquiv m k hk).symm (WithLp.toLp 2 p))
    have hGP : Measurable GP := hG_meas.comp ((splitEquiv m k hk).symm.continuous.measurable.comp
      (MeasurableEquiv.toLp 2 (E₁ × E₂)).measurable)
    change ∫⁻ p : E₁ × E₂, GP p = _
    rw [Measure.volume_eq_prod, lintegral_prod GP hGP.aemeasurable]
    have hinner2 : ∀ u : E₁, ∫⁻ v : E₂, GP (u, v) =
        ∫⁻ η : sphere (0 : E₂) 1,
          (∫⁻ r₂ in Ioi (0 : ℝ), ENNReal.ofReal (r₂ ^ (m - k)) * GP (u, r₂ • (η : E₂)))
          ∂(volume : Measure E₂).toSphere := fun u ↦ by
      have hm2 : Measurable (fun v : E₂ ↦ GP (u, v)) :=
        hGP.comp (measurable_const.prodMk measurable_id)
      have hd2 : Module.finrank ℝ E₂ - 1 = m - k := by
        rw [finrank_euclideanSpace_fin]; omega
      simpa only [hd2] using TauCeti.lintegral_eq_lintegral_toSphere_lintegral_Ioi hm2
    simp_rw [hinner2]
    have hd1 : Module.finrank ℝ E₁ - 1 = k - 1 := by simp [E₁]
    have hm_outer : Measurable (fun u : E₁ ↦
        ∫⁻ η : sphere (0 : E₂) 1,
          (∫⁻ r₂ in Ioi (0 : ℝ), ENNReal.ofReal (r₂ ^ (m - k)) * GP (u, r₂ • (η : E₂)))
          ∂(volume : Measure E₂).toSphere) := by
      have hm3 : Measurable (fun p : (E₁ × sphere (0 : E₂) 1) × ℝ ↦
          (Ioi (0 : ℝ)).indicator (fun r₂ ↦ ENNReal.ofReal (r₂ ^ (m - k)) *
            GP (p.1.1, r₂ • (p.1.2 : E₂))) p.2) := by
        refine Measurable.indicator ?_ (measurableSet_Ioi.preimage measurable_snd)
        exact ((measurable_snd.pow_const _).ennreal_ofReal).mul
          (hGP.comp ((measurable_fst.comp measurable_fst).prodMk
            (measurable_snd.smul (measurable_subtype_coe.comp
              (measurable_snd.comp measurable_fst)))))
      have hm4 : Measurable (fun p : E₁ × sphere (0 : E₂) 1 ↦
          ∫⁻ r₂ in Ioi (0 : ℝ), ENNReal.ofReal (r₂ ^ (m - k)) * GP (p.1, r₂ • (p.2 : E₂))) := by
        simpa only [lintegral_indicator measurableSet_Ioi] using hm3.lintegral_prod_right'
      exact hm4.lintegral_prod_right'
    rw [TauCeti.lintegral_eq_lintegral_toSphere_lintegral_Ioi hm_outer, hd1]
    have hζ_eval : ∀ ζ : sphere (0 : E₁) 1,
        (∫⁻ r₁ in Ioi (0 : ℝ), ENNReal.ofReal (r₁ ^ (k - 1)) *
          ∫⁻ η : sphere (0 : E₂) 1,
            (∫⁻ r₂ in Ioi (0 : ℝ), ENNReal.ofReal (r₂ ^ (m - k)) *
              GP (r₁ • (ζ : E₁), r₂ • (η : E₂)))
            ∂(volume : Measure E₂).toSphere) =
        ∫⁻ η : sphere (0 : E₂) 1,
          ((∫⁻ θ in Ioo (0 : ℝ) (Real.pi / 2),
              ENNReal.ofReal (Real.sin θ ^ (m - k) * Real.cos θ ^ (k - 1)) *
                g (bisphericalMap m k hk ζ η θ)) *
            ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ m * Real.exp (-r ^ 2)))
          ∂(volume : Measure E₂).toSphere := fun ζ ↦ by
      have hm_in : Measurable (fun q : (ℝ × sphere (0 : E₂) 1) × ℝ ↦
          (Ioi (0 : ℝ)).indicator (fun r₂ ↦ ENNReal.ofReal (r₂ ^ (m - k)) *
            GP (q.1.1 • (ζ : E₁), r₂ • (q.1.2 : E₂))) q.2) := by
        refine Measurable.indicator ?_ (measurableSet_Ioi.preimage measurable_snd)
        exact ((measurable_snd.pow_const _).ennreal_ofReal).mul
          (hGP.comp (((measurable_fst.comp measurable_fst).smul measurable_const).prodMk
            (measurable_snd.smul (measurable_subtype_coe.comp
              (measurable_snd.comp measurable_fst)))))
      have hm_cur : Measurable (fun p : ℝ × sphere (0 : E₂) 1 ↦
          ∫⁻ r₂ in Ioi (0 : ℝ), ENNReal.ofReal (r₂ ^ (m - k)) *
            GP (p.1 • (ζ : E₁), r₂ • (p.2 : E₂))) := by
        simpa only [lintegral_indicator measurableSet_Ioi] using hm_in.lintegral_prod_right'
      have hm_r1_η : Measurable (fun p : ℝ × sphere (0 : E₂) 1 ↦
          ENNReal.ofReal (p.1 ^ (k - 1)) *
            ∫⁻ r₂ in Ioi (0 : ℝ), ENNReal.ofReal (r₂ ^ (m - k)) *
              GP (p.1 • (ζ : E₁), r₂ • (p.2 : E₂))) :=
        ((measurable_fst.pow_const _).ennreal_ofReal).mul hm_cur
      calc (∫⁻ r₁ in Ioi (0 : ℝ), ENNReal.ofReal (r₁ ^ (k - 1)) *
            ∫⁻ η : sphere (0 : E₂) 1,
              (∫⁻ r₂ in Ioi (0 : ℝ), ENNReal.ofReal (r₂ ^ (m - k)) *
                GP (r₁ • (ζ : E₁), r₂ • (η : E₂)))
              ∂(volume : Measure E₂).toSphere)
          = ∫⁻ r₁ in Ioi (0 : ℝ), ∫⁻ η : sphere (0 : E₂) 1,
              (ENNReal.ofReal (r₁ ^ (k - 1)) *
                ∫⁻ r₂ in Ioi (0 : ℝ), ENNReal.ofReal (r₂ ^ (m - k)) *
                  GP (r₁ • (ζ : E₁), r₂ • (η : E₂)))
              ∂(volume : Measure E₂).toSphere := by
            refine setLIntegral_congr_fun measurableSet_Ioi fun r₁ _ ↦ ?_
            exact (lintegral_const_mul _ (hm_cur.comp (measurable_const.prodMk measurable_id))).symm
        _ = ∫⁻ η : sphere (0 : E₂) 1,
              (∫⁻ r₁ in Ioi (0 : ℝ), ENNReal.ofReal (r₁ ^ (k - 1)) *
                ∫⁻ r₂ in Ioi (0 : ℝ), ENNReal.ofReal (r₂ ^ (m - k)) *
                  GP (r₁ • (ζ : E₁), r₂ • (η : E₂)))
              ∂(volume : Measure E₂).toSphere :=
            lintegral_lintegral_swap hm_r1_η.aemeasurable
        _ = _ := lintegral_congr fun η ↦ lintegral_bispherical_radial_slice hk1 hk hg e₀ ζ η
    simp_rw [hζ_eval]
    have hm_all : Measurable (fun p : (sphere (0 : E₁) 1 × sphere (0 : E₂) 1) × ℝ ↦
        ENNReal.ofReal (Real.sin p.2 ^ (m - k) * Real.cos p.2 ^ (k - 1)) *
          g (bisphericalMap m k hk p.1.1 p.1.2 p.2)) :=
      (((Real.continuous_sin.comp continuous_snd).pow (m - k)).mul
        ((Real.continuous_cos.comp continuous_snd).pow (k - 1))).measurable.ennreal_ofReal.mul
        (hg.comp (continuous_bisphericalMap m k hk).measurable)
    have hm_int_θ : Measurable (fun p : sphere (0 : E₁) 1 × sphere (0 : E₂) 1 ↦
        ∫⁻ θ in Ioo (0 : ℝ) (Real.pi / 2),
          ENNReal.ofReal (Real.sin θ ^ (m - k) * Real.cos θ ^ (k - 1)) *
            g (bisphericalMap m k hk p.1 p.2 θ)) := by
      have hm_ind : Measurable (fun p : (sphere (0 : E₁) 1 × sphere (0 : E₂) 1) × ℝ ↦
          (Ioo (0 : ℝ) (Real.pi / 2)).indicator (fun θ ↦
            ENNReal.ofReal (Real.sin θ ^ (m - k) * Real.cos θ ^ (k - 1)) *
              g (bisphericalMap m k hk p.1.1 p.1.2 θ)) p.2) :=
        hm_all.indicator (measurableSet_Ioo.preimage measurable_snd)
      simpa only [lintegral_indicator measurableSet_Ioo] using hm_ind.lintegral_prod_right'
    have pull_I : ∀ ζ : sphere (0 : E₁) 1,
        (∫⁻ η : sphere (0 : E₂) 1,
          ((∫⁻ θ in Ioo (0 : ℝ) (Real.pi / 2),
              ENNReal.ofReal (Real.sin θ ^ (m - k) * Real.cos θ ^ (k - 1)) *
                g (bisphericalMap m k hk ζ η θ)) *
            ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ m * Real.exp (-r ^ 2)))
          ∂(volume : Measure E₂).toSphere) =
        (∫⁻ η : sphere (0 : E₂) 1,
          (∫⁻ θ in Ioo (0 : ℝ) (Real.pi / 2),
            ENNReal.ofReal (Real.sin θ ^ (m - k) * Real.cos θ ^ (k - 1)) *
              g (bisphericalMap m k hk ζ η θ))
          ∂(volume : Measure E₂).toSphere) *
          ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ m * Real.exp (-r ^ 2)) := fun ζ ↦
      lintegral_mul_const _ (hm_int_θ.comp (measurable_const.prodMk measurable_id))
    simp_rw [pull_I]
    rw [lintegral_mul_const _ hm_int_θ.lintegral_prod_right',
      lintegral_toSphere_bispherical_swap hk hg]
  exact (ENNReal.mul_left_inj hI_pos.ne' hI_top.ne).mp (hWay1.symm.trans hWay2)

/-! ### 3. Standard `k`-Plane, Lorentz Boosts, and Joint Pencil Continuity -/

theorem ofOrthogonal_inv {m : ℕ}
    (U : EuclideanSpace ℝ (Fin (m + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (m + 1))) :
    (LorentzGroup.ofOrthogonal U)⁻¹ = LorentzGroup.ofOrthogonal U.symm := by
  apply inv_eq_of_mul_eq_one_left
  apply LorentzGroup.ext
  refine LinearEquiv.ext fun ⟨t, v⟩ ↦ ?_
  change LorentzGroup.ofOrthogonal U.symm (LorentzGroup.ofOrthogonal U (t, v)) = (t, v)
  simp [LorentzGroup.ofOrthogonal_apply]

theorem ofOrthogonal_mul {m : ℕ}
    (U V : EuclideanSpace ℝ (Fin (m + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (m + 1))) :
    LorentzGroup.ofOrthogonal (U * V) =
      LorentzGroup.ofOrthogonal U * LorentzGroup.ofOrthogonal V := by
  apply LorentzGroup.ext
  refine LinearEquiv.ext fun ⟨t, v⟩ ↦ ?_
  change LorentzGroup.ofOrthogonal (U * V) (t, v) =
    LorentzGroup.ofOrthogonal U (LorentzGroup.ofOrthogonal V (t, v))
  simp [LorentzGroup.ofOrthogonal_apply]

theorem boostTo_conj_ofOrthogonal {m : ℕ}
    (U : EuclideanSpace ℝ (Fin (m + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (m + 1)))
    (z : EuclideanSpace ℝ (Fin (m + 1))) :
    LorentzGroup.ofOrthogonal U * LorentzGroup.boostTo z =
      LorentzGroup.boostTo (U z) * LorentzGroup.ofOrthogonal U := by
  apply LorentzGroup.ext
  refine LinearEquiv.ext fun ⟨s, u⟩ ↦ ?_
  change LorentzGroup.ofOrthogonal U (LorentzGroup.boostTo z (s, u)) =
    LorentzGroup.boostTo (U z) (LorentzGroup.ofOrthogonal U (s, u))
  have ht : hypTime (U z) = hypTime z := by simp [hypTime_def]
  rw [LorentzGroup.boostTo_apply, LorentzGroup.ofOrthogonal_apply,
    LorentzGroup.ofOrthogonal_apply, LorentzGroup.boostTo_apply, ht, U.inner_map_map,
    map_add, map_smul]

theorem xiKSlice_stdXiKAt (m k : ℕ) (hk : k ≤ m) (θ : ℝ) :
    xiKSlice (stdXiKAt m k hk θ) = stdSubspace m k hk := by
  have heq := congrArg Prod.fst (xiKNormalBundleEquiv_stdXiKAt m k hk θ)
  rw [xiKNormalBundleEquiv_apply_fst] at heq
  have hproj := congrArg (fun p : projectionGrassmannian (EuclideanSpace ℝ (Fin (m + 1))) k ↦
    LinearMap.range p.1.toLinearMap) heq
  dsimp only at hproj
  rwa [Submodule.range_starProjection, MeasureTheory.range_stdCoordProj] at hproj

theorem xiKSlice_stdXiK (m k : ℕ) (hk : k ≤ m) :
    xiKSlice (stdXiK m k hk) = stdSubspace m k hk := by
  rw [← stdXiKAt_zero, xiKSlice_stdXiKAt]

theorem originFoot_stdXiKAt_ofWithMetric (m k : ℕ) (hk : k ≤ m) (θ : ℝ) :
    (originFoot (stdXiKAt m k hk θ)).ofWithMetric = Real.sinh θ • stdNormalDir m k hk := by
  have heq := congrArg Prod.snd (xiKNormalBundleEquiv_stdXiKAt m k hk θ)
  rw [xiKNormalBundleEquiv_apply_snd] at heq
  have hsh := sinh_smul_xiKNormalVec (stdXiKAt m k hk θ)
  rw [heq] at hsh
  rw [← hsh]
  by_cases hθ : θ = 0
  · subst hθ; simp
  · have hne : θ • stdNormalDir m k hk ≠ 0 :=
      smul_ne_zero hθ (norm_ne_zero_iff.mp (by rw [stdNormalDir_norm]; exact one_ne_zero))
    rw [ite_eq_right hne, norm_smul, stdNormalDir_norm, mul_one, Real.norm_eq_abs, smul_smul]
    congr 1
    rcases lt_or_gt_of_ne hθ with hneg | hpos
    · rw [abs_of_neg hneg, Real.sinh_neg]; field_simp [hθ]
    · rw [abs_of_pos hpos]; field_simp [hθ]

theorem originFoot_stdXiK (m k : ℕ) (hk : k ≤ m) :
    originFoot (stdXiK m k hk) = hypOrigin m := by
  apply WithMetric.ofWithMetric_injective
  rw [← stdXiKAt_zero, originFoot_stdXiKAt_ofWithMetric, Real.sinh_zero, zero_smul,
    ofWithMetric_hypOrigin]

theorem hypOrigin_mem_stdXiK (m k : ℕ) (hk : k ≤ m) :
    hypOrigin m ∈ xiKSet (stdXiK m k hk) := by
  rw [← originFoot_stdXiK m k hk]
  exact originFoot_mem_xiKSet _

theorem mem_xiKSet_stdXiK_iff {m k : ℕ} (hk : k ≤ m) (x : HypSpace m) :
    x ∈ xiKSet (stdXiK m k hk) ↔ x.ofWithMetric ∈ stdSubspace m k hk := by
  rw [mem_xiKSet_iff, xiK_eq_span_originFoot_sup_slice, originFoot_stdXiK,
    ofWithMetric_hypOrigin, hypLift_zero, xiKSlice_stdXiK]
  constructor
  · intro h
    obtain ⟨w₁, hw₁, w₂, hw₂, hsum⟩ := Submodule.mem_sup.mp h
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hw₁
    obtain ⟨v, hv, rfl⟩ := hw₂
    have hsnd := congrArg Prod.snd hsum
    have hv_eq : v = x.ofWithMetric := by
      simpa only [hypLift_snd, LinearMap.inr_apply, Prod.snd_add, Prod.smul_snd, smul_zero,
        zero_add] using hsnd
    exact hv_eq ▸ hv
  · intro hx
    have hsplit : hypLift x.ofWithMetric =
        hypTime x.ofWithMetric • ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin (m + 1)))) +
          ((0 : ℝ), x.ofWithMetric) :=
      Prod.ext (by simp [hypLift_fst]) (by simp [hypLift_snd])
    rw [hsplit]
    exact Submodule.add_mem _
      (Submodule.mem_sup_left (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)))
      (Submodule.mem_sup_right ⟨x.ofWithMetric, hx, rfl⟩)

theorem footOfPerp_lorentzActXiK {m k : ℕ} (g : LorentzGroup m) (ξ : XiK m k)
    (p : HypSpace m) :
    footOfPerp (lorentzActXiK g ξ) (g • p) = g • footOfPerp ξ p := by
  symm
  refine (existsUnique_dist_eq_infDist_xiK (lorentzActXiK g ξ) (g • p)).unique ?_ ?_
  · refine ⟨?_, fun y hy ↦ ?_⟩
    · rw [mem_xiKSet_lorentzActXiK, inv_smul_smul]
      exact footOfPerp_mem_xiKSet ξ p
    · rw [mem_xiKSet_lorentzActXiK] at hy
      rw [hypDist_smul, ← hypDist_smul g⁻¹ (g • p) y, inv_smul_smul]
      have h1 := cosh_hypDist_eq_cosh_footOfPerp_mul ξ p hy
      have hge : Real.cosh (hypDist p (footOfPerp ξ p)) ≤ Real.cosh (hypDist p (g⁻¹ • y)) := by
        rw [h1]; exact le_mul_of_one_le_right (Real.cosh_pos _).le (Real.one_le_cosh _)
      exact (Real.cosh_strictMonoOn.le_iff_le (hypDist_nonneg _ _) (hypDist_nonneg _ _)).mp hge
  · refine ⟨footOfPerp_mem_xiKSet _ _, fun y hy ↦ ?_⟩
    have h1 := cosh_hypDist_eq_cosh_footOfPerp_mul (lorentzActXiK g ξ) (g • p) hy
    have hge : Real.cosh (hypDist (g • p) (footOfPerp (lorentzActXiK g ξ) (g • p))) ≤
        Real.cosh (hypDist (g • p) y) := by
      rw [h1]; exact le_mul_of_one_le_right (Real.cosh_pos _).le (Real.one_le_cosh _)
    exact (Real.cosh_strictMonoOn.le_iff_le (hypDist_nonneg _ _) (hypDist_nonneg _ _)).mp hge

theorem originFoot_lorentzActXiK {m k : ℕ} (g : LorentzGroup m) (ξ : XiK m k) :
    originFoot (lorentzActXiK g ξ) = g • footOfPerp ξ (g⁻¹ • hypOrigin m) := by
  rw [← footOfPerp_hypOrigin, ← smul_inv_smul g (hypOrigin m), footOfPerp_lorentzActXiK,
    smul_inv_smul]

theorem footOfPerp_stdXiK_ofWithMetric {m k : ℕ} (hk : k ≤ m) (p : HypSpace m) :
    (footOfPerp (stdXiK m k hk) p).ofWithMetric =
      (Real.sqrt (1 + ‖(splitEquiv m k hk p.ofWithMetric).snd‖ ^ 2))⁻¹ •
        (stdSubspace m k hk).starProjection p.ofWithMetric := by
  set v := p.ofWithMetric
  set v_par := (stdSubspace m k hk).starProjection v
  set v_perp := v - v_par
  have hv_par_mem : v_par ∈ stdSubspace m k hk := Submodule.starProjection_apply_mem _ v
  have hv_perp_orth : v_perp ∈ (stdSubspace m k hk)ᗮ :=
    Submodule.sub_starProjection_mem_orthogonal v
  have hnorm_perp : ‖v_perp‖ = ‖(splitEquiv m k hk v).snd‖ := by
    have h1 : (splitEquiv m k hk v_par).snd = 0 :=
      (splitEquiv_snd_eq_zero_iff hk v_par).mpr hv_par_mem
    have h2 : (splitEquiv m k hk v_perp).fst = 0 :=
      (splitEquiv_fst_eq_zero_iff hk v_perp).mpr hv_perp_orth
    have hv_eq : v = v_par + v_perp := by simp [v_perp]
    rw [← (splitEquiv m k hk).norm_map v_perp,
      ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2, h2, norm_zero,
      sq, zero_mul, zero_add]
    have hsnd : (splitEquiv m k hk v).snd = (splitEquiv m k hk v_perp).snd := by
      conv_lhs => rw [hv_eq, map_add]
      change (splitEquiv m k hk v_par).snd + (splitEquiv m k hk v_perp).snd = _
      rw [h1, zero_add]
    rw [hsnd]
  set s := Real.sqrt (1 + ‖(splitEquiv m k hk v).snd‖ ^ 2)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hs_sq : s ^ 2 = 1 + ‖v_perp‖ ^ 2 := by
    dsimp only [s]; rw [Real.sq_sqrt (by positivity), hnorm_perp]
  let q : HypSpace m := WithMetric.toWithMetric (hypMetric m) (s⁻¹ • v_par)
  have hq_mem : q ∈ xiKSet (stdXiK m k hk) := by
    rw [mem_xiKSet_stdXiK_iff hk, WithMetric.ofWithMetric_toWithMetric]
    exact (stdSubspace m k hk).smul_mem _ hv_par_mem
  have hv_norm_sq : ‖v‖ ^ 2 = ‖v_par‖ ^ 2 + ‖v_perp‖ ^ 2 := by
    have horth : ⟪v_par, v_perp⟫_ℝ = 0 := by
      rw [real_inner_comm]
      exact (Submodule.mem_orthogonal' _ _).mp hv_perp_orth _ hv_par_mem
    have horth' : ⟪v_perp, v_par⟫_ℝ = 0 := by rw [real_inner_comm, horth]
    have hv_eq : v = v_par + v_perp := by simp [v_perp]
    conv_lhs => rw [hv_eq, ← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right,
      inner_add_right, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, horth, horth']
    ring
  have htime_q : hypTime q.ofWithMetric = hypTime v / s := by
    rw [WithMetric.ofWithMetric_toWithMetric, hypTime_def, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hs_pos), mul_pow, inv_pow]
    have hid : 1 + (s ^ 2)⁻¹ * ‖v_par‖ ^ 2 = (hypTime v / s) ^ 2 := by
      rw [div_pow, hypTime_sq, hv_norm_sq, hs_sq]
      field_simp [hs_pos.ne']; ring
    rw [hid, Real.sqrt_sq (div_pos (hypTime_pos v) hs_pos).le]
  have hpyth : ∀ y ∈ xiKSet (stdXiK m k hk),
      Real.cosh (hypDist p y) = s * Real.cosh (hypDist q y) := fun y hy ↦ by
    have hyV : y.ofWithMetric ∈ stdSubspace m k hk := (mem_xiKSet_stdXiK_iff hk y).mp hy
    have hinner_vy : ⟪v, y.ofWithMetric⟫_ℝ = ⟪v_par, y.ofWithMetric⟫_ℝ := by
      have hv_eq : v = v_par + v_perp := by simp [v_perp]
      conv_lhs => rw [hv_eq, inner_add_left]
      rw [(Submodule.mem_orthogonal' _ _).mp hv_perp_orth _ hyV, add_zero]
    rw [cosh_hypDist_eq, cosh_hypDist_eq, htime_q]
    change hypTime v * hypTime y.ofWithMetric - ⟪v, y.ofWithMetric⟫_ℝ =
      s * (hypTime v / s * hypTime y.ofWithMetric - ⟪s⁻¹ • v_par, y.ofWithMetric⟫_ℝ)
    rw [hinner_vy, inner_smul_left, conj_trivial]
    field_simp [hs_pos.ne']
  have hcosh_pq : Real.cosh (hypDist p q) = s := by
    simpa [hypDist_self] using hpyth q hq_mem
  have hq_eq : q = footOfPerp (stdXiK m k hk) p := by
    refine (existsUnique_dist_eq_infDist_xiK (stdXiK m k hk) p).unique ⟨hq_mem, fun y hy ↦ ?_⟩
      ⟨footOfPerp_mem_xiKSet _ _, fun y hy ↦ by
        have h1 := cosh_hypDist_eq_cosh_footOfPerp_mul (stdXiK m k hk) p hy
        exact (Real.cosh_strictMonoOn.le_iff_le (hypDist_nonneg _ _) (hypDist_nonneg _ _)).mp
          (h1 ▸ le_mul_of_one_le_right (Real.cosh_pos _).le (Real.one_le_cosh _))⟩
    refine (Real.cosh_strictMonoOn.le_iff_le (hypDist_nonneg _ _) (hypDist_nonneg _ _)).mp ?_
    rw [hpyth y hy, hcosh_pq]
    exact le_mul_of_one_le_right hs_pos.le (Real.one_le_cosh _)
  rw [← hq_eq, WithMetric.ofWithMetric_toWithMetric]

theorem cosh_hypDist_footOfPerp_stdXiK {m k : ℕ} (hk : k ≤ m) (p : HypSpace m) :
    Real.cosh (hypDist p (footOfPerp (stdXiK m k hk) p)) =
      Real.sqrt (1 + ‖(splitEquiv m k hk p.ofWithMetric).snd‖ ^ 2) := by
  set v := p.ofWithMetric
  set v_par := (stdSubspace m k hk).starProjection v
  set v_perp := v - v_par
  have hv_par_mem : v_par ∈ stdSubspace m k hk := Submodule.starProjection_apply_mem _ v
  have hv_perp_orth : v_perp ∈ (stdSubspace m k hk)ᗮ :=
    Submodule.sub_starProjection_mem_orthogonal v
  have hnorm_perp : ‖v_perp‖ = ‖(splitEquiv m k hk v).snd‖ := by
    have h1 : (splitEquiv m k hk v_par).snd = 0 :=
      (splitEquiv_snd_eq_zero_iff hk v_par).mpr hv_par_mem
    have h2 : (splitEquiv m k hk v_perp).fst = 0 :=
      (splitEquiv_fst_eq_zero_iff hk v_perp).mpr hv_perp_orth
    have hv_eq : v = v_par + v_perp := by simp [v_perp]
    rw [← (splitEquiv m k hk).norm_map v_perp,
      ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2, h2, norm_zero,
      sq, zero_mul, zero_add]
    have hsnd : (splitEquiv m k hk v).snd = (splitEquiv m k hk v_perp).snd := by
      conv_lhs => rw [hv_eq, map_add]
      change (splitEquiv m k hk v_par).snd + (splitEquiv m k hk v_perp).snd = _
      rw [h1, zero_add]
    rw [hsnd]
  set s := Real.sqrt (1 + ‖(splitEquiv m k hk v).snd‖ ^ 2)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hs_sq : s ^ 2 = 1 + ‖v_perp‖ ^ 2 := by
    dsimp only [s]; rw [Real.sq_sqrt (by positivity), hnorm_perp]
  have hv_norm_sq : ‖v‖ ^ 2 = ‖v_par‖ ^ 2 + ‖v_perp‖ ^ 2 := by
    have horth : ⟪v_par, v_perp⟫_ℝ = 0 := by
      rw [real_inner_comm]
      exact (Submodule.mem_orthogonal' _ _).mp hv_perp_orth _ hv_par_mem
    have horth' : ⟪v_perp, v_par⟫_ℝ = 0 := by rw [real_inner_comm, horth]
    have hv_eq : v = v_par + v_perp := by simp [v_perp]
    conv_lhs => rw [hv_eq, ← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right,
      inner_add_right, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, horth, horth']
    ring
  rw [cosh_hypDist_eq, footOfPerp_stdXiK_ofWithMetric hk p]
  have htime_q : hypTime (s⁻¹ • v_par) = hypTime v / s := by
    rw [hypTime_def, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs_pos), mul_pow,
      inv_pow]
    have hid : 1 + (s ^ 2)⁻¹ * ‖v_par‖ ^ 2 = (hypTime v / s) ^ 2 := by
      rw [div_pow, hypTime_sq, hv_norm_sq, hs_sq]; field_simp [hs_pos.ne']; ring
    rw [hid, Real.sqrt_sq (div_pos (hypTime_pos v) hs_pos).le]
  have hinner : ⟪v, s⁻¹ • v_par⟫_ℝ = s⁻¹ * ‖v_par‖ ^ 2 := by
    have hv_eq : v = v_par + v_perp := by simp [v_perp]
    conv_lhs => rw [hv_eq, inner_add_left]
    rw [inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq,
      (Submodule.mem_orthogonal' _ _).mp hv_perp_orth _ hv_par_mem, mul_zero, add_zero]
  rw [htime_q, hinner]
  have htsq : hypTime v ^ 2 = s ^ 2 + ‖v_par‖ ^ 2 := by rw [hypTime_sq, hv_norm_sq, hs_sq]; ring
  field_simp [hs_pos.ne']
  linarith

theorem sinh_hypDist_footOfPerp_stdXiK {m k : ℕ} (hk : k ≤ m) (p : HypSpace m) :
    Real.sinh (hypDist p (footOfPerp (stdXiK m k hk) p)) =
      ‖(splitEquiv m k hk p.ofWithMetric).snd‖ := by
  have hsh_nn : 0 ≤ Real.sinh (hypDist p (footOfPerp (stdXiK m k hk) p)) :=
    Real.sinh_nonneg_iff.mpr (hypDist_nonneg _ _)
  rw [← sq_eq_sq₀ hsh_nn (norm_nonneg _)]
  have hcs := Real.cosh_sq_sub_sinh_sq (hypDist p (footOfPerp (stdXiK m k hk) p))
  rw [cosh_hypDist_footOfPerp_stdXiK hk p, Real.sq_sqrt (by positivity)] at hcs
  linarith

theorem sinh_distOriginXiK_lorentzActXiK_stdXiK {m k : ℕ} (hk : k ≤ m)
    (g : LorentzGroup m) :
    Real.sinh (distOriginXiK (lorentzActXiK g (stdXiK m k hk))) =
      ‖(splitEquiv m k hk (g⁻¹ • hypOrigin m).ofWithMetric).snd‖ := by
  rw [distOriginXiK_def, originFoot_lorentzActXiK,
    ← hypDist_smul g⁻¹ (hypOrigin m) (g • footOfPerp (stdXiK m k hk) (g⁻¹ • hypOrigin m)),
    inv_smul_smul]
  exact sinh_hypDist_footOfPerp_stdXiK hk (g⁻¹ • hypOrigin m)

@[continuity, fun_prop]
theorem continuous_originFoot_ofWithMetric (m k : ℕ) :
    Continuous (fun ξ : XiK m k ↦ (originFoot ξ).ofWithMetric) := by
  have hu : Continuous (fun ξ : XiK m k ↦ xiKNormalVec ξ) := by
    have hc : Continuous (fun ξ : XiK m k ↦ (xiKNormalBundleEquiv m k ξ).1.2) :=
      continuous_snd.comp (continuous_subtype_val.comp continuous_induced_dom)
    exact hc.congr fun ξ ↦ xiKNormalBundleEquiv_apply_snd ξ
  have hfun : Continuous (fun u : EuclideanSpace ℝ (Fin (m + 1)) ↦
      if u = 0 then 0 else (Real.sinh ‖u‖ / ‖u‖) • u) := by
    have hcomp := WithMetric.continuous_ofWithMetric.comp (hypExpOriginDiffeo m).continuous
    have heq : (fun u : EuclideanSpace ℝ (Fin (m + 1)) ↦
        if u = 0 then 0 else (Real.sinh ‖u‖ / ‖u‖) • u) =
        fun u ↦ ((hypExpOriginDiffeo m)
          ((tangentSpaceCastModel (𝓡 (m + 1)) (hypOrigin m)).symm u)).ofWithMetric := by
      funext u
      rw [coe_hypExpOriginDiffeo, riemannianExp_hypOrigin,
        ContinuousLinearEquiv.apply_symm_apply, WithMetric.ofWithMetric_toWithMetric]
    rw [heq]
    exact hcomp.comp (tangentSpaceCastModel (𝓡 (m + 1)) (hypOrigin m)).symm.continuous
  exact (hfun.comp hu).congr fun ξ ↦ sinh_smul_xiKNormalVec ξ

@[continuity, fun_prop]
theorem continuous_originFoot (m k : ℕ) :
    Continuous (originFoot (m := m) (k := k)) := by
  have heq : (originFoot (m := m) (k := k)) =
      fun ξ ↦ WithMetric.toWithMetric (hypMetric m) (originFoot ξ).ofWithMetric :=
    funext fun ξ ↦ rfl
  rw [heq]
  exact WithMetric.continuous_toWithMetric.comp (continuous_originFoot_ofWithMetric m k)

private def stdSubspaceEmbed (m k : ℕ) (hk : k ≤ m) :
    EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) :=
  (splitEquiv m k hk).symm.toLinearIsometry.toContinuousLinearMap.comp
    ((WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin k))
      (EuclideanSpace ℝ (Fin (m + 1 - k)))).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin k))
        (EuclideanSpace ℝ (Fin (m + 1 - k)))))

private lemma stdSubspaceEmbed_mem {m k : ℕ} (hk : k ≤ m) (c : EuclideanSpace ℝ (Fin k)) :
    stdSubspaceEmbed m k hk c ∈ stdSubspace m k hk := by
  rw [← splitEquiv_snd_eq_zero_iff hk]
  dsimp only [stdSubspaceEmbed, ContinuousLinearMap.comp_apply]
  change (splitEquiv m k hk ((splitEquiv m k hk).symm (WithLp.toLp 2 (c, 0)))).snd = 0
  rw [(splitEquiv m k hk).apply_symm_apply]
  rfl

private lemma norm_stdSubspaceEmbed {m k : ℕ} (hk : k ≤ m) (c : EuclideanSpace ℝ (Fin k)) :
    ‖stdSubspaceEmbed m k hk c‖ = ‖c‖ := by
  dsimp only [stdSubspaceEmbed, ContinuousLinearMap.comp_apply]
  change ‖(splitEquiv m k hk).symm (WithLp.toLp 2 (c, 0))‖ = ‖c‖
  rw [(splitEquiv m k hk).symm.norm_map,
    ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2]
  change ‖c‖ ^ 2 + ‖(0 : EuclideanSpace ℝ (Fin (m + 1 - k)))‖ ^ 2 = ‖c‖ ^ 2
  simp

private lemma continuous_boostTo_stdXiK (m k : ℕ) (hk : k ≤ m) :
    Continuous (fun z : EuclideanSpace ℝ (Fin (m + 1)) ↦
      lorentzActXiK (LorentzGroup.boostTo z) (stdXiK m k hk)) := by
  rw [continuous_induced_rng]
  let E := EuclideanSpace ℝ (Fin (m + 1))
  let Ek := EuclideanSpace ℝ (Fin k)
  let emb := stdSubspaceEmbed m k hk
  let LOf : E → Ek →L[ℝ] E := fun z ↦
    emb - (hypTime z * (1 + hypTime z))⁻¹ •
      ContinuousLinearMap.smulRight ((innerSL ℝ z).comp emb) z
  have hL_cont : Continuous LOf := by
    have hden : Continuous (fun z : E ↦ (hypTime z * (1 + hypTime z))⁻¹) :=
      (contDiff_hypTime.continuous.mul
        (continuous_const.add contDiff_hypTime.continuous)).inv₀ fun z ↦ by
        change hypTime z * (1 + hypTime z) ≠ 0
        exact (mul_pos (hypTime_pos z) (by linarith [hypTime_pos z])).ne'
    have hin : Continuous (fun z : E ↦ (innerSL ℝ z).comp emb) :=
      ((innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).continuous.comp continuous_id).clm_comp continuous_const
    exact continuous_const.sub (hden.smul
      ((ContinuousLinearMap.smulRightL ℝ Ek E).continuous₂.comp (hin.prodMk continuous_id)))
  have hL_inj : ∀ z : E, Function.Injective (LOf z) := fun z ↦ by
    rw [injective_iff_map_eq_zero]
    intro c hc
    set a := (hypTime z * (1 + hypTime z))⁻¹ * ⟪z, emb c⟫_ℝ
    have hc' : emb c - a • z = 0 := by
      simpa only [LOf, sub_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
        ContinuousLinearMap.comp_apply, innerSL_apply_apply, smul_smul] using hc
    have hemb_eq : emb c = a • z := sub_eq_zero.mp hc'
    have hinner : ⟪z, emb c⟫_ℝ = a * ‖z‖ ^ 2 := by
      rw [hemb_eq, inner_smul_right, real_inner_self_eq_norm_sq]
    have hsq : ‖z‖ ^ 2 = hypTime z ^ 2 - 1 := by linarith [hypTime_sq z]
    have ht : 0 < hypTime z := hypTime_pos z
    have ht1 : 0 < 1 + hypTime z := by linarith
    have hzero_in : ⟪z, emb c⟫_ℝ = 0 := by
      have hid : ⟪z, emb c⟫_ℝ * (hypTime z * (1 + hypTime z)) =
          ⟪z, emb c⟫_ℝ * (hypTime z ^ 2 - 1) := by
        calc ⟪z, emb c⟫_ℝ * (hypTime z * (1 + hypTime z))
            = (a * ‖z‖ ^ 2) * (hypTime z * (1 + hypTime z)) := by rw [← hinner]
          _ = ⟪z, emb c⟫_ℝ * (hypTime z ^ 2 - 1) := by
            dsimp only [a]; rw [hsq]; field_simp [ht.ne', ht1.ne']
      have : ⟪z, emb c⟫_ℝ * (hypTime z + 1) = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_right (by linarith)
    have ha0 : a = 0 := by dsimp only [a]; rw [hzero_in, mul_zero]
    rw [ha0, zero_smul] at hemb_eq
    exact norm_eq_zero.mp (by rw [← norm_stdSubspaceEmbed hk c, hemb_eq, norm_zero])
  let GOf : E → Ek →L[ℝ] Ek := fun z ↦ (LOf z).adjoint.comp (LOf z)
  have hG_cont : Continuous GOf :=
    (ContinuousLinearMap.adjoint.continuous.comp hL_cont).clm_comp hL_cont
  have hG_unit : ∀ z : E, IsUnit (GOf z) := fun z ↦ by
    rw [ContinuousLinearMap.isUnit_iff_bijective]
    have hinj : Function.Injective (GOf z) := by
      rw [injective_iff_map_eq_zero]
      intro c hc
      have h0 : ⟪GOf z c, c⟫_ℝ = 0 := by rw [hc, inner_zero_left]
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left,
        real_inner_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero] at h0
      exact hL_inj z (h0.trans (map_zero (LOf z)).symm)
    exact ⟨hinj, LinearMap.surjective_of_injective hinj⟩
  have hGinv_cont : Continuous (fun z : E ↦ Ring.inverse (GOf z)) :=
    continuous_iff_continuousAt.mpr fun z ↦ by
      have hat := NormedRing.inverse_continuousAt (hG_unit z).unit
      have hcomp : ContinuousAt (fun u : Ek →L[ℝ] Ek ↦ Ring.inverse u) (GOf z) := by
        rw [← (hG_unit z).unit_spec]; exact hat
      exact hcomp.comp hG_cont.continuousAt
  let POf : E → E →L[ℝ] E := fun z ↦
    (LOf z).comp ((Ring.inverse (GOf z)).comp (LOf z).adjoint)
  have hP_cont : Continuous POf :=
    hL_cont.clm_comp (hGinv_cont.clm_comp (ContinuousLinearMap.adjoint.continuous.comp hL_cont))
  have hP_eq : ∀ z : E,
      (xiKNormalBundleEquiv m k (lorentzActXiK (LorentzGroup.boostTo z) (stdXiK m k hk))).1.1.1 =
        POf z := fun z ↦ by
    set η := lorentzActXiK (LorentzGroup.boostTo z) (stdXiK m k hk)
    have hrange : LinearMap.range (LOf z).toLinearMap = xiKSlice η := by
      refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
      · rintro _ ⟨c, rfl⟩
        rw [mem_xiKSlice_iff]
        have h1 : LorentzGroup.boostTo z (1, 0) ∈ η.1 := by
          rw [coe_lorentzActXiK]
          refine ⟨(1, 0), ?_, rfl⟩
          simpa [ofWithMetric_hypOrigin, hypLift_zero] using
            mem_xiKSet_iff.mp (hypOrigin_mem_stdXiK m k hk)
        have h2 : LorentzGroup.boostTo z (0, emb c) ∈ η.1 := by
          rw [coe_lorentzActXiK]
          refine ⟨(0, emb c), ?_, rfl⟩
          change ((0 : ℝ), emb c) ∈ (stdXiK m k hk).1
          rw [← mem_xiKSlice_iff, xiKSlice_stdXiK]
          exact stdSubspaceEmbed_mem hk c
        have hdiff : ((0 : ℝ), LOf z c) = LorentzGroup.boostTo z (0, emb c) -
            (⟪z, emb c⟫_ℝ / hypTime z) • LorentzGroup.boostTo z (1, 0) := by
          have ht : 0 < hypTime z := hypTime_pos z
          have ht1 : 0 < 1 + hypTime z := by linarith
          rw [LorentzGroup.boostTo_apply, LorentzGroup.boostTo_apply]
          apply Prod.ext
          · simp [div_mul_cancel₀ _ ht.ne']
          · dsimp only [LOf, emb]
            simp only [sub_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
              ContinuousLinearMap.comp_apply, innerSL_apply_apply, Prod.snd_sub, Prod.smul_snd,
              inner_zero_right, add_zero, zero_add, zero_div, one_smul]
            have hc_eq : ⟪z, stdSubspaceEmbed m k hk c⟫_ℝ / (1 + hypTime z) -
                ⟪z, stdSubspaceEmbed m k hk c⟫_ℝ / hypTime z =
                -((hypTime z * (1 + hypTime z))⁻¹ * ⟪z, stdSubspaceEmbed m k hk c⟫_ℝ) := by
              field_simp [ht.ne', ht1.ne']; ring
            rw [add_sub_assoc, ← sub_smul, hc_eq, neg_smul, sub_eq_add_neg, smul_smul]
        change ((0 : ℝ), LOf z c) ∈ η.1
        rw [hdiff]
        exact η.1.sub_mem h2 (η.1.smul_mem _ h1)
      · rw [LinearMap.finrank_range_of_inj (hL_inj z), finrank_euclideanSpace_fin,
          finrank_xiKSlice]
    rw [xiKNormalBundleEquiv_apply_fst]
    change (xiKSlice η).starProjection = POf z
    rw [← hrange]
    refine ContinuousLinearMap.ext fun y ↦ ?_
    have hmem : POf z y ∈ LinearMap.range (LOf z).toLinearMap :=
      ⟨(Ring.inverse (GOf z)) ((LOf z).adjoint y), rfl⟩
    refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero hmem ?_
    rintro _ ⟨c, rfl⟩
    change ⟪y - (LOf z) ((Ring.inverse (GOf z)) ((LOf z).adjoint y)), LOf z c⟫_ℝ = 0
    rw [inner_sub_left, ← ContinuousLinearMap.adjoint_inner_left,
      ← ContinuousLinearMap.adjoint_inner_left]
    have hid : (LOf z).adjoint ((LOf z) ((Ring.inverse (GOf z)) ((LOf z).adjoint y))) =
        (LOf z).adjoint y := by
      change (GOf z) ((Ring.inverse (GOf z)) ((LOf z).adjoint y)) = (LOf z).adjoint y
      rw [← (hG_unit z).unit_spec, Ring.inverse_unit]
      exact ContinuousLinearMap.ext_iff.mp (hG_unit z).unit.mul_inv ((LOf z).adjoint y)
    rw [hid, sub_self]
  have hy_cont : Continuous (fun z : E ↦
      (originFoot (lorentzActXiK (LorentzGroup.boostTo z) (stdXiK m k hk))).ofWithMetric) := by
    let P0 := (stdSubspace m k hk).starProjection
    let sOf : E → ℝ := fun z ↦ Real.sqrt (1 + ‖(splitEquiv m k hk (-z)).snd‖ ^ 2)
    have hs_cont : Continuous sOf :=
      (continuous_const.add ((((WithLp.prod_continuous_ofLp 2 _ _).snd.comp
        ((splitEquiv m k hk).continuous.comp continuous_neg)).norm).pow 2)).sqrt
    let wOf : E → E := fun z ↦ -(sOf z)⁻¹ • P0 z
    have hw_cont : Continuous wOf :=
      ((hs_cont.inv₀ fun z ↦ (Real.sqrt_pos.mpr (by positivity)).ne').neg).smul P0.continuous
    have heq_foot : ∀ z : E,
        (originFoot (lorentzActXiK (LorentzGroup.boostTo z) (stdXiK m k hk))).ofWithMetric =
        wOf z + (hypTime (wOf z) + ⟪z, wOf z⟫_ℝ / (1 + hypTime z)) • z := fun z ↦ by
      rw [originFoot_lorentzActXiK, LorentzGroup.boostTo_inv, LorentzGroup.boostTo_smul_hypOrigin]
      have hfp : footOfPerp (stdXiK m k hk) (WithMetric.toWithMetric (hypMetric m) (-z)) =
          WithMetric.toWithMetric (hypMetric m) (wOf z) := by
        apply WithMetric.ofWithMetric_injective
        rw [WithMetric.ofWithMetric_toWithMetric, footOfPerp_stdXiK_ofWithMetric hk,
          WithMetric.ofWithMetric_toWithMetric]
        dsimp only [wOf, P0, sOf]
        rw [ContinuousLinearMap.map_neg, smul_neg, neg_smul]
      rw [hfp, LorentzGroup.ofWithMetric_boostTo_smul]
    refine (hw_cont.add (((contDiff_hypTime.continuous.comp hw_cont).add
      ((continuous_id.inner hw_cont).div (continuous_const.add contDiff_hypTime.continuous)
        fun z ↦ (by linarith [hypTime_pos z] : 0 < 1 + hypTime z).ne')).smul
      continuous_id)).congr fun z ↦ (heq_foot z).symm
  have hu_cont : Continuous (fun z : E ↦
      (xiKNormalBundleEquiv m k (lorentzActXiK (LorentzGroup.boostTo z) (stdXiK m k hk))).1.2) := by
    have hinv_exp : Continuous (fun y : E ↦
        if y = 0 then 0 else (Real.arsinh ‖y‖ / ‖y‖) • y) := by
      have hcomp := (tangentSpaceCastModel (𝓡 (m + 1)) (hypOrigin m)).continuous.comp
        ((hypExpOriginDiffeo m).symm.continuous.comp WithMetric.continuous_toWithMetric)
      refine hcomp.congr fun y ↦ ?_
      let u := tangentSpaceCastModel (𝓡 (m + 1)) (hypOrigin m)
        ((hypExpOriginDiffeo m).symm (WithMetric.toWithMetric (hypMetric m) y))
      have hu_exp : (hypExpOriginDiffeo m)
          ((tangentSpaceCastModel (𝓡 (m + 1)) (hypOrigin m)).symm u) =
          WithMetric.toWithMetric (hypMetric m) y := by simp [u]
      rw [coe_hypExpOriginDiffeo, riemannianExp_hypOrigin,
        ContinuousLinearEquiv.apply_symm_apply] at hu_exp
      have hy_eq : (if u = 0 then 0 else (Real.sinh ‖u‖ / ‖u‖) • u) = y :=
        congrArg WithMetric.ofWithMetric hu_exp
      by_cases hu0 : u = 0
      · rw [hu0, ite_eq_left rfl] at hy_eq
        change u = _
        rw [ite_eq_left hy_eq.symm, hu0]
      · rw [ite_eq_right hu0] at hy_eq
        have hun : 0 < ‖u‖ := norm_pos_iff.mpr hu0
        have hsh : 0 < Real.sinh ‖u‖ := Real.sinh_pos_iff.mpr hun
        have hy_ne : y ≠ 0 := by rw [← hy_eq]; exact smul_ne_zero (div_pos hsh hun).ne' hu0
        change u = _
        rw [ite_eq_right hy_ne, ← hy_eq, norm_smul, Real.norm_eq_abs,
          abs_of_pos (div_pos hsh hun), div_mul_cancel₀ _ hun.ne', Real.arsinh_sinh, smul_smul,
          show ‖u‖ / Real.sinh ‖u‖ * (Real.sinh ‖u‖ / ‖u‖) = 1 by
            field_simp [hun.ne', hsh.ne'], one_smul]
    exact (hinv_exp.comp hy_cont).congr fun z ↦ by
      dsimp only [Function.comp_apply]
      set η := lorentzActXiK (LorentzGroup.boostTo z) (stdXiK m k hk)
      have h1 : (xiKNormalBundleEquiv m k η).1.2 = xiKNormalVec η :=
        xiKNormalBundleEquiv_apply_snd η
      rw [h1, ← sinh_smul_xiKNormalVec η]
      set u := xiKNormalVec η
      by_cases hu0 : u = 0
      · simp [hu0]
      · have hun : 0 < ‖u‖ := norm_pos_iff.mpr hu0
        have hsh : 0 < Real.sinh ‖u‖ := Real.sinh_pos_iff.mpr hun
        have hy_ne : (Real.sinh ‖u‖ / ‖u‖) • u ≠ 0 :=
          smul_ne_zero (div_pos hsh hun).ne' hu0
        simp only [hu0, ↓reduceIte, hy_ne, norm_smul, Real.norm_eq_abs,
          abs_of_pos (div_pos hsh hun), div_mul_cancel₀ _ hun.ne', Real.arsinh_sinh, smul_smul]
        rw [show ‖u‖ / Real.sinh ‖u‖ * (Real.sinh ‖u‖ / ‖u‖) = 1 by
          field_simp [hun.ne', hsh.ne'], one_smul]
  have hP_gr : Continuous (fun z : E ↦
      (xiKNormalBundleEquiv m k (lorentzActXiK (LorentzGroup.boostTo z) (stdXiK m k hk))).1.1) :=
    continuous_induced_rng.mpr (hP_cont.congr fun z ↦ (hP_eq z).symm)
  exact (hP_gr.prodMk hu_cont).subtype_mk _

/-- Joint continuity of `(x, Q) ↦ lorentzActXiK (boostTo x.ofWithMetric) (orthActXiK Q stdXiK)`
on `HypSpace m × O(m + 1)`. -/
@[continuity, fun_prop]
theorem continuous_throughParam (m k : ℕ) (hk : k ≤ m) :
    Continuous (fun p : HypSpace m × Matrix.orthogonalGroup (Fin (m + 1)) ℝ ↦
      lorentzActXiK (LorentzGroup.boostTo p.1.ofWithMetric)
        (orthActXiK p.2 (stdXiK m k hk))) := by
  have heq : (fun p : HypSpace m × Matrix.orthogonalGroup (Fin (m + 1)) ℝ ↦
      lorentzActXiK (LorentzGroup.boostTo p.1.ofWithMetric)
        (orthActXiK p.2 (stdXiK m k hk))) =
      fun p ↦ orthActXiK p.2
        (lorentzActXiK (LorentzGroup.boostTo
          ((MeasureTheory.orthToLinearIsometryEquiv p.2⁻¹) p.1.ofWithMetric))
          (stdXiK m k hk)) := by
    funext ⟨x, Q⟩
    rw [orthActXiK_def, orthActXiK_def, ← lorentzActXiK_mul, ← lorentzActXiK_mul]
    congr 1
    have hconj := boostTo_conj_ofOrthogonal (MeasureTheory.orthToLinearIsometryEquiv Q⁻¹)
      x.ofWithMetric
    have hinv : LorentzGroup.ofOrthogonal (MeasureTheory.orthToLinearIsometryEquiv Q⁻¹) =
        (LorentzGroup.ofOrthogonal (MeasureTheory.orthToLinearIsometryEquiv Q))⁻¹ := by
      rw [map_inv]
      exact (ofOrthogonal_inv (MeasureTheory.orthToLinearIsometryEquiv Q)).symm
    rw [hinv] at hconj
    calc LorentzGroup.boostTo x.ofWithMetric *
          LorentzGroup.ofOrthogonal (MeasureTheory.orthToLinearIsometryEquiv Q)
        = LorentzGroup.ofOrthogonal (MeasureTheory.orthToLinearIsometryEquiv Q) *
            ((LorentzGroup.ofOrthogonal (MeasureTheory.orthToLinearIsometryEquiv Q))⁻¹ *
              LorentzGroup.boostTo x.ofWithMetric *
              LorentzGroup.ofOrthogonal (MeasureTheory.orthToLinearIsometryEquiv Q)) := by
          group
      _ = _ := by rw [hconj, mul_assoc, inv_mul_cancel, mul_one]
  rw [heq]
  have hz : Continuous (fun p : HypSpace m × Matrix.orthogonalGroup (Fin (m + 1)) ℝ ↦
      (MeasureTheory.orthToLinearIsometryEquiv p.2⁻¹) p.1.ofWithMetric) :=
    ((MeasureTheory.continuous_orthToLinearIsometryEquiv (m + 1)).comp
      (continuous_inv.comp continuous_snd)).clm_apply
      (WithMetric.continuous_ofWithMetric.comp continuous_fst)
  exact (continuous_orthActXiK m k).comp
    (continuous_snd.prodMk ((continuous_boostTo_stdXiK m k hk).comp hz))

end Papers.arxiv_2610_39502
