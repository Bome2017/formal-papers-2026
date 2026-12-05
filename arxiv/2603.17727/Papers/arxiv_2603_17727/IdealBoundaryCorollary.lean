module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shintaro Akamine, Wonjoo Lee, Seong-Deog
   Yang, "Bernstein-type Theorems for constant mean curvature surfaces in the three-dimensional
   light cone", arXiv:2603.17727, https://arxiv.org/abs/2603.17727. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_17727.ChartReparametrization


/-!
# Ideal Boundary Characterization of Spheres in $\mathbb{Q}^3_+$ (Corollary 1.1)

This module formalizes Corollary 1.1 (`\label{Coro:202603071137AM}`) of Akamine–Lee–Yang
(`arXiv:2603.17727v1`), together with the two supporting assertions in its proof:

1. No horosphere in `ℚ³₊` projects surjectively (hence bijectively) onto `IdealBoundary`
   (`not_bijective_idealProj_of_isLightConeHorosphere`).
2. Every `C³` spacelike CMC `H` surface `S ⊆ ℚ³₊` whose ideal-boundary projection `π|_S` is a
   bijection onto `IdealBoundary` satisfies `H < 0` and is a sphere of `ℚ³₊`
   (`coro_idealBoundary_bijective_cmc`).
3. Conversely, every sphere `S` of `ℚ³₊` is a `C³` spacelike CMC `H` surface (`H < 0`) whose
   ideal-boundary projection `π|_S` is bijective
   (`isSpacelikeCMCSurface_and_idealProj_bijective_of_isLightConeSphere`).

## Main declarations

* `not_bijective_idealProj_of_isLightConeHorosphere`: no horosphere maps bijectively onto
  `∂^∞ ℚ³₊`.
* `coro_idealBoundary_bijective_cmc`: **Corollary 1.1 (`\label{Coro:202603071137AM}`)** — if
  `IsSpacelikeCMCSurface S H` and `π|_S : S → IdealBoundary` is bijective, then `H < 0` and
  `IsLightConeSphere S`.
* `isSpacelikeCMCSurface_and_idealProj_bijective_of_isLightConeSphere`: converse direction —
  every sphere of `ℚ³₊` is a spacelike CMC `H` surface (`H < 0`) with bijective `π|_S`.
* `coro_idealBoundary_bijective_cmc_nonvacuous`: non-vacuity witness on the unit sphere and
  standard horosphere.

## Source correspondence

* `BernsteinTypeTheoremsInLightCone.tex` (`arXiv:2603.17727v1`),
  Introduction & Section 4.2: Corollary 1.1 (`\label{Coro:202603071137AM}`) and its proof.

-/

public noncomputable section

open Complex Filter Function Metric Set Topology
open scoped ComplexConjugate Matrix Matrix.Norms.Elementwise MatrixGroups

namespace Papers.arxiv_2603_17727

/-! ### 1. Corollary 1.1 (`\label{Coro:202603071137AM}`) and Converse -/

section IdealBoundaryCorollary

/-- No horosphere of `ℚ³₊` projects surjectively (hence bijectively) onto the ideal boundary
`∂^∞ ℚ³₊`. -/
theorem not_bijective_idealProj_of_isLightConeHorosphere
    {S : Set (Matrix (Fin 2) (Fin 2) ℂ)} (hS : IsLightConeHorosphere S) :
    ∀ hS_sub : S ⊆ lightConePos,
      ¬ Function.Bijective (fun p : S ↦ idealProj ⟨p.1, hS_sub p.2⟩) := by
  intro hS_sub hbij
  obtain ⟨⟨p₀, hp₀⟩, n, k, hnH, -, hnn, hk_ne, hS_eq⟩ := isLightConeHorosphere_iff.mp hS
  have hp₀_eq : p₀ ∈ lorentzHyperplane n k ∧ p₀ ∈ lightConePos := by
    rwa [hS_eq, Set.mem_inter_iff] at hp₀
  let n₁ : Matrix (Fin 2) (Fin 2) ℂ := k⁻¹ • n
  have hn₁H : n₁.IsHermitian := hnH.smul (IsSelfAdjoint.all _)
  have hn₁_null : hermInner n₁ n₁ = 0 := by
    rw [hermInner_smul_left, hermInner_smul_right, hnn, mul_zero, mul_zero]
  have hn₁_pos : 0 < hermInner n₁ p₀ := by
    rw [hermInner_smul_left, hermInner_comm n p₀,
      (mem_lorentzHyperplane_iff.mp hp₀_eq.1).2, inv_mul_cancel₀ hk_ne]
    exact zero_lt_one
  have hn₁_neg : n₁ ∈ lightConeNeg :=
    mem_lightConeNeg_of_hermInner_pos hp₀_eq.2 hn₁H hn₁_null hn₁_pos
  have hneg_pos : -n₁ ∈ lightConePos :=
    neg_mem_lightConeNeg_iff.mp (by rwa [neg_neg])
  obtain ⟨⟨q, hqS⟩, hq_proj⟩ := hbij.2 (idealProj ⟨-n₁, hneg_pos⟩)
  obtain ⟨c, hc, hqc⟩ := idealProj_eq_iff.mp hq_proj
  dsimp only at hqc
  have hq_mem : q ∈ lorentzHyperplane n k := by
    have := hqS; rw [hS_eq, Set.mem_inter_iff] at this; exact this.1
  have hin1 : hermInner q (-n₁) = -1 := by
    rw [hermInner_neg_right, hermInner_smul_right, (mem_lorentzHyperplane_iff.mp hq_mem).2,
      inv_mul_cancel₀ hk_ne]
  have hin2 : hermInner q (-n₁) = 0 := by
    rw [hqc, hermInner_smul_left, hermInner_neg_left, hermInner_neg_right, neg_neg, hn₁_null,
      mul_zero]
  linarith

private def sl2J : Matrix.SpecialLinearGroup (Fin 2) ℂ :=
  ⟨Matrix.of ![![(0 : ℂ), -1], ![1, 0]], by rw [Matrix.det_fin_two]; norm_num⟩

private lemma sl2Action_J_northRayMatrix : sl2Action sl2J northRayMatrix = halfSpaceBase 0 := by
  rw [sl2Action_def]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, sl2J, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      northRayMatrix_zero_zero, northRayMatrix_zero_one, northRayMatrix_one_zero,
      northRayMatrix_one_one, halfSpaceBase_zero_zero, halfSpaceBase_zero_one,
      halfSpaceBase_one_zero, halfSpaceBase_one_one] <;>
    norm_num

private lemma sl2Action_J_halfSpaceBase_neg_inv {w : ℂ} (hw : w ≠ 0) :
    sl2Action sl2J (halfSpaceBase (-w⁻¹)) = ((‖w‖ ^ 2)⁻¹ : ℝ) • halfSpaceBase w := by
  rw [sl2Action_def]
  have hnorm : ((‖w‖ ^ 2)⁻¹ : ℝ) • halfSpaceBase w =
      ((‖-w⁻¹‖ ^ 2 : ℝ) • halfSpaceBase w) := by
    rw [norm_neg, norm_inv, inv_pow]
  rw [hnorm]
  have hns : ((‖-w⁻¹‖ ^ 2 : ℝ) : ℂ) = (-w⁻¹) * star (-w⁻¹) := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hns_w : ((‖w‖ ^ 2 : ℝ) : ℂ) = w * star w := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, sl2J, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      halfSpaceBase_zero_zero, halfSpaceBase_zero_one, halfSpaceBase_one_zero,
      halfSpaceBase_one_one, Matrix.smul_apply, Complex.real_smul, hns, hns_w,
      star_neg, star_inv₀, star_zero, star_one] <;>
    field_simp [hw, star_ne_zero.mpr hw] <;> ring

private lemma bijective_idealProj_sl2Action (A : Matrix.SpecialLinearGroup (Fin 2) ℂ)
    {S : Set (Matrix (Fin 2) (Fin 2) ℂ)} (hS_sub : S ⊆ lightConePos)
    (hbij : Function.Bijective (fun p : S ↦ idealProj ⟨p.1, hS_sub p.2⟩)) :
    ∀ hS'_sub : sl2Action A '' S ⊆ lightConePos,
      Function.Bijective (fun p : (sl2Action A '' S) ↦ idealProj ⟨p.1, hS'_sub p.2⟩) := by
  intro hS'_sub
  constructor
  · rintro ⟨_, ⟨p, hp, rfl⟩⟩ ⟨_, ⟨q, hq, rfl⟩⟩ hEq
    obtain ⟨c, hc, hcpq⟩ := idealProj_eq_iff.mp hEq
    dsimp only at hcpq
    have hpq_ray : (fun x : S ↦ idealProj ⟨x.1, hS_sub x.2⟩) ⟨p, hp⟩ =
        (fun x : S ↦ idealProj ⟨x.1, hS_sub x.2⟩) ⟨q, hq⟩ := by
      rw [idealProj_eq_iff]
      refine ⟨c, hc, ?_⟩
      have h1 := congrArg (sl2Action A⁻¹) hcpq
      have hsm : sl2Action A⁻¹ (c • sl2Action A q) = c • sl2Action A⁻¹ (sl2Action A q) := by
        ext i j; simp [sl2Action_def, Matrix.mul_apply, Complex.real_smul]; ring
      rwa [sl2Action_inv_sl2Action, hsm, sl2Action_inv_sl2Action] at h1
    have hpq : p = q := congrArg Subtype.val (hbij.1 hpq_ray)
    exact Subtype.ext (by dsimp only; rw [hpq])
  · intro r
    obtain ⟨⟨u, hu⟩, rfl⟩ := idealProj_surjective r
    have hAu : sl2Action A⁻¹ u ∈ lightConePos := (sl2Action_mem_lightConePos_iff A⁻¹).mpr hu
    obtain ⟨⟨p, hpS⟩, hp_proj⟩ := hbij.2 (idealProj ⟨sl2Action A⁻¹ u, hAu⟩)
    obtain ⟨c, hc, hcp⟩ := idealProj_eq_iff.mp hp_proj
    dsimp only at hcp
    refine ⟨⟨sl2Action A p, p, hpS, rfl⟩, idealProj_eq_iff.mpr ⟨c, hc, ?_⟩⟩
    calc sl2Action A p = sl2Action A (c • sl2Action A⁻¹ u) := by rw [hcp]
      _ = c • sl2Action A (sl2Action A⁻¹ u) := by
          ext i j; simp [sl2Action_def, Matrix.mul_apply, Complex.real_smul]; ring
      _ = c • u := by rw [sl2Action_sl2Action_inv]

private lemma halfSpaceBase_mem_lcPos (z : ℂ) : halfSpaceBase z ∈ lightConePos := by
  have h1 := (halfSpaceEquiv (z.re, z.im, ⟨1, zero_lt_one⟩)).2
  have hz_eq : (z.re : ℂ) + Complex.I * (z.im : ℂ) = z := by
    rw [mul_comm Complex.I]; exact Complex.re_add_im z
  have h2 : halfSpaceBase z =
      (halfSpaceEquiv (z.re, z.im, ⟨1, zero_lt_one⟩) : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [halfSpaceEquiv_apply_coe, halfSpaceMap_def, halfSpaceMapC_def, inv_one, one_smul, hz_eq]
  rw [h2]
  exact (mem_puncturedLightConePos_iff.mp h1).1

private lemma graphHeight_from_bijective {S : Set (Matrix (Fin 2) (Fin 2) ℂ)}
    (hS_sub : S ⊆ lightConePos)
    (hbij : Function.Bijective (fun p : S ↦ idealProj ⟨p.1, hS_sub p.2⟩)) :
    ∃ (c₀ : ℝ) (τ : ℂ → ℝ), 0 < c₀ ∧ (∀ z : ℂ, 0 < τ z) ∧
      (c₀ • northRayMatrix ∈ S) ∧
      (∀ z : ℂ, horosphereGraph τ z ∈ S) ∧
      (S \ {c₀ • northRayMatrix} = Set.range (horosphereGraph τ)) ∧
      (∀ p ∈ S, ∀ (z : ℂ), (hp : p ∈ lightConePos) →
        idealProj ⟨p, hp⟩ = idealProj ⟨halfSpaceBase z, halfSpaceBase_mem_lcPos z⟩ →
        p = horosphereGraph τ z) := by
  obtain ⟨⟨p₀, hp₀S⟩, hp₀_proj⟩ :=
    hbij.2 (idealProj ⟨northRayMatrix, northRayMatrix_mem_lightConePos⟩)
  obtain ⟨c₀, hc₀, hp₀_eq⟩ := idealProj_eq_iff.mp hp₀_proj
  dsimp only at hp₀_eq
  choose qS hqS_proj using fun z : ℂ ↦
    hbij.2 (idealProj ⟨halfSpaceBase z, halfSpaceBase_mem_lcPos z⟩)
  let q : ℂ → Matrix (Fin 2) (Fin 2) ℂ := fun z ↦ (qS z).1
  have hqS (z : ℂ) : q z ∈ S := (qS z).2
  have hq_proj (z : ℂ) : (fun x : S ↦ idealProj ⟨x.1, hS_sub x.2⟩) ⟨q z, hqS z⟩ =
      idealProj ⟨halfSpaceBase z, halfSpaceBase_mem_lcPos z⟩ := hqS_proj z
  let τ : ℂ → ℝ := fun z ↦ ((q z 1 1).re)⁻¹
  have hq_eq (z : ℂ) : 0 < τ z ∧ q z = horosphereGraph τ z := by
    obtain ⟨c, hc, hcq⟩ := idealProj_eq_iff.mp (hq_proj z)
    dsimp only at hcq
    have h11 : (q z 1 1).re = c := by
      rw [hcq]; simp [Complex.real_smul, halfSpaceBase_one_one]
    have hc_inv : τ z = c⁻¹ := by dsimp only [τ]; rw [h11]
    refine ⟨by rw [hc_inv]; exact inv_pos.mpr hc, ?_⟩
    rw [hcq, horosphereGraph_apply, hc_inv, inv_inv]
  refine ⟨c₀, τ, hc₀, fun z ↦ (hq_eq z).1, hp₀_eq ▸ hp₀S, fun z ↦ (hq_eq z).2 ▸ hqS z, ?_, ?_⟩
  · ext p
    simp only [Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_range]
    constructor
    · rintro ⟨hpS, hp_ne⟩
      have hp_punc : p ∈ puncturedLightConePos := by
        by_contra hnp
        have hdiff : p ∈ lightConePos \ puncturedLightConePos := ⟨hS_sub hpS, hnp⟩
        rw [lightConePos_diff_puncturedLightConePos, mem_lightlikeRay_iff] at hdiff
        obtain ⟨c, hc, hpc⟩ := hdiff
        have hproj : (fun x : S ↦ idealProj ⟨x.1, hS_sub x.2⟩) ⟨p, hpS⟩ =
            (fun x : S ↦ idealProj ⟨x.1, hS_sub x.2⟩) ⟨p₀, hp₀S⟩ := by
          rw [idealProj_eq_iff]; exact ⟨c * c₀⁻¹, mul_pos hc (inv_pos.mpr hc₀),
            by dsimp only; rw [hpc, hp₀_eq, smul_smul, mul_assoc, inv_mul_cancel₀ hc₀.ne', mul_one]⟩
        exact hp_ne ((congrArg Subtype.val (hbij.1 hproj)).trans hp₀_eq)
      let uv := halfSpaceEquiv.symm ⟨p, hp_punc⟩
      have hp_repr : halfSpaceMap uv.1 uv.2.1 uv.2.2.1 = p :=
        (halfSpaceEquiv_apply_coe uv).symm.trans
          (congrArg Subtype.val (halfSpaceEquiv.apply_symm_apply ⟨p, hp_punc⟩))
      let z : ℂ := (uv.1 : ℂ) + Complex.I * (uv.2.1 : ℂ)
      have hp_z : p = ((uv.2.2.1)⁻¹ : ℝ) • halfSpaceBase z := by
        rw [← hp_repr, halfSpaceMap_def, halfSpaceMapC_def]
      have hproj : (fun x : S ↦ idealProj ⟨x.1, hS_sub x.2⟩) ⟨p, hpS⟩ =
          (fun x : S ↦ idealProj ⟨x.1, hS_sub x.2⟩) ⟨q z, hqS z⟩ := by
        rw [hq_proj z, idealProj_eq_iff]
        exact ⟨(uv.2.2.1)⁻¹, inv_pos.mpr uv.2.2.2, hp_z⟩
      exact ⟨z, (hq_eq z).2.symm.trans (congrArg Subtype.val (hbij.1 hproj)).symm⟩
    · rintro ⟨z, rfl⟩
      refine ⟨(hq_eq z).2 ▸ hqS z, fun hEq ↦ ?_⟩
      have h11 := congrArg Complex.re (congrFun (congrFun hEq 1) 1)
      simp only [horosphereGraph_apply, Matrix.smul_apply, halfSpaceBase_one_one,
        Complex.real_smul, mul_one, Complex.ofReal_re, northRayMatrix_one_one, mul_zero,
        Complex.zero_re] at h11
      have hpos := inv_pos.mpr (hq_eq z).1
      linarith
  · intro p hpS z hp hproj
    have hp_eq := congrArg Subtype.val
      (hbij.1 (show (fun x : S ↦ idealProj ⟨x.1, hS_sub x.2⟩) ⟨p, hpS⟩ =
        (fun x : S ↦ idealProj ⟨x.1, hS_sub x.2⟩) ⟨q z, hqS z⟩ from hproj.trans (hq_proj z).symm))
    exact hp_eq.trans (hq_eq z).2

private lemma continuousOn_realDerivZZ_of_contDiffOn {τ : ℂ → ℝ} {U : Set ℂ}
    (hUo : IsOpen U) (hτ3 : ContDiffOn ℝ 3 τ U) :
    ContinuousOn (realDerivZZ τ) U := by
  let g : ℂ → ℂ := fun w ↦ (τ w : ℂ)
  have hg3 : ContDiffOn ℝ 3 g U := Complex.ofRealCLM.contDiff.comp_contDiffOn hτ3
  refine continuousOn_of_forall_continuousAt fun w hw ↦ ?_
  have hgw3 : ContDiffAt ℝ 3 g w := hg3.contDiffAt (hUo.mem_nhds hw)
  have hgw2 : ContDiffAt ℝ 2 g w := hgw3.of_le (by norm_num)
  have h1 : ContDiffAt ℝ 2 (fderiv ℝ g) w := hgw3.fderiv_right (m := 2) (by norm_num)
  have h2 : ContDiffAt ℝ 1 (fderiv ℝ (fderiv ℝ g)) w := h1.fderiv_right (m := 1) (by norm_num)
  have hcont2 : ContinuousAt (fderiv ℝ (fderiv ℝ g)) w := h2.continuousAt
  have hev : realDerivZZ τ =ᶠ[𝓝 w] fun y ↦
      (4 : ℂ)⁻¹ • (fderiv ℝ (fderiv ℝ g) y 1 1 -
        fderiv ℝ (fderiv ℝ g) y Complex.I Complex.I -
          (2 * Complex.I) • fderiv ℝ (fderiv ℝ g) y 1 Complex.I) := by
    filter_upwards [hgw2.eventually (by norm_num)] with y hy
    rw [realDerivZZ_def]
    exact derivZZ_eq_sndFDeriv hy
  refine ContinuousAt.congr ?_ (hev.mono fun _ h ↦ h.symm)
  exact ((((hcont2.clm_apply continuousAt_const).clm_apply continuousAt_const).sub
    ((hcont2.clm_apply continuousAt_const).clm_apply continuousAt_const)).sub
      (((hcont2.clm_apply continuousAt_const).clm_apply continuousAt_const).const_smul
        (2 * Complex.I))).const_smul (4 : ℂ)⁻¹

/-- **Corollary 1.1 (`\label{Coro:202603071137AM}`)**: Let `S ⊆ ℚ³₊` be a `C³` spacelike CMC `H`
surface (without boundary) such that `idealProj|_S : S → IdealBoundary` is a bijection. Then
`H < 0` and `S` is a sphere of `ℚ³₊`. -/
theorem coro_idealBoundary_bijective_cmc {S : Set (Matrix (Fin 2) (Fin 2) ℂ)} {H : ℝ}
    (hS : IsSpacelikeCMCSurface S H)
    (hbij : Function.Bijective (fun p : S ↦ idealProj ⟨p.1, hS.1 p.2⟩)) :
    H < 0 ∧ IsLightConeSphere S := by
  obtain ⟨c₀, τ, hc₀, hτ_pos, hp₀_mem, hτ_mem, hS_diff, huniq⟩ :=
    graphHeight_from_bijective hS.1 hbij
  let p₀ : Matrix (Fin 2) (Fin 2) ℂ := c₀ • northRayMatrix
  have hτ_prop : ∀ z : ℂ, ContDiffAt ℝ 3 τ z ∧
      meanCurvature (horosphereGraph τ) (graphGaussMap τ) (fun w ↦ -Real.log (τ w)) z = H :=
    fun z ↦ chart_to_graph_local_cmc hS hτ_pos hτ_mem
      (fun p hp q hq _ _ hEq ↦ congrArg Subtype.val
        (hbij.1 (show (fun x : S ↦ idealProj ⟨x.1, hS.1 x.2⟩) ⟨p, hp⟩ =
          (fun x : S ↦ idealProj ⟨x.1, hS.1 x.2⟩) ⟨q, hq⟩ from hEq))) z
  have hτ_cd3 : ContDiff ℝ 3 τ := contDiff_iff_contDiffAt.mpr fun z ↦ (hτ_prop z).1
  have hτ_ent : IsEntireHorosphereGraph τ :=
    isEntireHorosphereGraph_iff.mpr ⟨hτ_cd3.of_le (by norm_num), hτ_pos⟩
  have hτ_cmc : ∀ z : ℂ,
      meanCurvature (horosphereGraph τ) (graphGaussMap τ) (fun w ↦ -Real.log (τ w)) z = H :=
    fun z ↦ (hτ_prop z).2
  -- Invert `S` via `sl2J` so `p₀` maps to `c₀ • halfSpaceBase 0` at `w = 0`.
  let S' : Set (Matrix (Fin 2) (Fin 2) ℂ) := sl2Action sl2J '' S
  have hS' : IsSpacelikeCMCSurface S' H := isSpacelikeCMCSurface_sl2Action sl2J hS
  have hbij' : Function.Bijective (fun p : S' ↦ idealProj ⟨p.1, hS'.1 p.2⟩) :=
    bijective_idealProj_sl2Action sl2J hS.1 hbij hS'.1
  obtain ⟨c₀', τ', hc₀', hτ'_pos, _, hτ'_mem, _, huniq'⟩ :=
    graphHeight_from_bijective hS'.1 hbij'
  have hτ'_0 : τ' 0 = c₀⁻¹ := by
    have hmem0 : c₀ • halfSpaceBase 0 ∈ S' := by
      refine ⟨p₀, hp₀_mem, ?_⟩
      dsimp only [p₀]
      calc sl2Action sl2J (c₀ • northRayMatrix)
          = c₀ • sl2Action sl2J northRayMatrix := by
            ext i j; simp [sl2Action_def, Matrix.mul_apply, Complex.real_smul]; ring
        _ = c₀ • halfSpaceBase 0 := by rw [sl2Action_J_northRayMatrix]
    have hproj : idealProj ⟨c₀ • halfSpaceBase 0, hS'.1 hmem0⟩ =
        idealProj ⟨halfSpaceBase 0, (sl2Action_mem_lightConePos_iff sl2J).mpr
          northRayMatrix_mem_lightConePos |> fun h ↦ by rwa [sl2Action_J_northRayMatrix] at h⟩ :=
      idealProj_eq_iff.mpr ⟨c₀, hc₀, rfl⟩
    have heq := huniq' (c₀ • halfSpaceBase 0) hmem0 0 (hS'.1 hmem0) hproj
    have h11 := congrArg Complex.re (congrFun (congrFun heq 1) 1)
    simp only [horosphereGraph_apply, Matrix.smul_apply, halfSpaceBase_one_one,
      Complex.real_smul, mul_one, Complex.ofReal_re] at h11
    exact (inv_inv (τ' 0)).symm.trans (congrArg Inv.inv h11.symm)
  have hτ'_ne0 : ∀ w : ℂ, w ≠ 0 → τ' w = τ (-w⁻¹) * ‖w‖ ^ 2 := by
    intro w hw
    have hmem : sl2Action sl2J (horosphereGraph τ (-w⁻¹)) ∈ S' := ⟨_, hτ_mem (-w⁻¹), rfl⟩
    have hcalc : sl2Action sl2J (horosphereGraph τ (-w⁻¹)) =
        ((τ (-w⁻¹) * ‖w‖ ^ 2)⁻¹ : ℝ) • halfSpaceBase w := by
      rw [horosphereGraph_apply]
      calc sl2Action sl2J (((τ (-w⁻¹))⁻¹ : ℝ) • halfSpaceBase (-w⁻¹))
          = ((τ (-w⁻¹))⁻¹ : ℝ) • sl2Action sl2J (halfSpaceBase (-w⁻¹)) := by
            ext i j; simp [sl2Action_def, Matrix.mul_apply, Complex.real_smul]; ring
        _ = ((τ (-w⁻¹))⁻¹ : ℝ) • (((‖w‖ ^ 2)⁻¹ : ℝ) • halfSpaceBase w) := by
            rw [sl2Action_J_halfSpaceBase_neg_inv hw]
        _ = ((τ (-w⁻¹) * ‖w‖ ^ 2)⁻¹ : ℝ) • halfSpaceBase w := by
            rw [smul_smul, mul_inv]
    have hmem_lc := hS'.1 hmem
    have hbase_lc : halfSpaceBase w ∈ lightConePos := halfSpaceBase_mem_lcPos w
    have hproj : idealProj ⟨sl2Action sl2J (horosphereGraph τ (-w⁻¹)), hmem_lc⟩ =
        idealProj ⟨halfSpaceBase w, hbase_lc⟩ := by
      rw [idealProj_eq_iff]
      refine ⟨(τ (-w⁻¹) * ‖w‖ ^ 2)⁻¹,
        inv_pos.mpr (mul_pos (hτ_pos (-w⁻¹)) (sq_pos_of_pos (norm_pos_iff.mpr hw))), hcalc⟩
    have heq := huniq' _ hmem w hmem_lc hproj
    rw [hcalc, horosphereGraph_apply] at heq
    have h11 := congrArg Complex.re (congrFun (congrFun heq 1) 1)
    simp only [Matrix.smul_apply, halfSpaceBase_one_one, Complex.real_smul, mul_one,
      Complex.ofReal_re] at h11
    exact inv_inj.mp h11.symm
  have hτ'_prop : ∀ w : ℂ, ContDiffAt ℝ 3 τ' w ∧
      meanCurvature (horosphereGraph τ') (graphGaussMap τ') (fun u ↦ -Real.log (τ' u)) w = H :=
    fun w ↦ chart_to_graph_local_cmc hS' hτ'_pos hτ'_mem
      (fun p hp q hq _ _ hEq ↦ congrArg Subtype.val
        (hbij'.1 (show (fun x : S' ↦ idealProj ⟨x.1, hS'.1 x.2⟩) ⟨p, hp⟩ =
          (fun x : S' ↦ idealProj ⟨x.1, hS'.1 x.2⟩) ⟨q, hq⟩ from hEq))) w
  obtain ⟨r, hr_pos, hr_cd⟩ : ∃ r > 0, ContDiffOn ℝ 3 τ' (ball 0 r) := by
    have hev : ∀ᶠ w in 𝓝 (0 : ℂ), ContDiffAt ℝ 3 τ' w := (hτ'_prop 0).1.eventually (by norm_num)
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp hev
    exact ⟨r, hr_pos, fun w hw ↦ (hr_sub hw).contDiffWithinAt⟩
  have hτ'_on : IsHorosphereGraphOn τ' (ball 0 r) :=
    isHorosphereGraphOn_iff.mpr ⟨isOpen_ball, hr_cd.of_le (by norm_num), fun w _ ↦ hτ'_pos w⟩
  have hK'_cont : ContinuousOn
      (fun w ↦ gaussianCurvature (horosphereGraph τ') (graphGaussMap τ')
        (fun u ↦ -Real.log (τ' u)) w) (ball 0 r) := by
    have hzz_cont : ContinuousOn (realDerivZZ τ') (ball 0 r) :=
      continuousOn_realDerivZZ_of_contDiffOn isOpen_ball hr_cd
    have hτ'_cont : ContinuousOn τ' (ball 0 r) := hr_cd.continuousOn
    have hfun : ∀ w ∈ ball 0 r, gaussianCurvature (horosphereGraph τ') (graphGaussMap τ')
        (fun u ↦ -Real.log (τ' u)) w = H ^ 2 - 4 * (τ' w) ^ 2 * ‖realDerivZZ τ' w‖ ^ 2 := by
      intro w hw
      have hgc := gaussianCurvature_horosphereGraph hτ'_on hw
      rw [(hτ'_prop w).2] at hgc
      linarith
    refine ContinuousOn.congr ?_ hfun
    exact continuousOn_const.sub ((continuousOn_const.mul (hτ'_cont.pow 2)).mul
      ((hzz_cont.norm).pow 2))
  have hK_cont : ContinuousOn
      (fun z ↦ gaussianCurvature (horosphereGraph τ) (graphGaussMap τ)
        (fun w ↦ -Real.log (τ w)) z) univ := by
    have hτ_on : IsHorosphereGraphOn τ univ := isEntireHorosphereGraph_iff_univ.mp hτ_ent
    have hzz_cont : ContinuousOn (realDerivZZ τ) univ :=
      continuousOn_realDerivZZ_of_contDiffOn isOpen_univ hτ_cd3.contDiffOn
    have hfun : ∀ z ∈ (univ : Set ℂ), gaussianCurvature (horosphereGraph τ) (graphGaussMap τ)
        (fun w ↦ -Real.log (τ w)) z = H ^ 2 - 4 * (τ z) ^ 2 * ‖realDerivZZ τ z‖ ^ 2 := by
      intro z _
      have hgc := gaussianCurvature_horosphereGraph hτ_on (mem_univ z)
      rw [hτ_cmc z] at hgc
      linarith
    refine ContinuousOn.congr ?_ hfun
    exact continuousOn_const.sub ((continuousOn_const.mul
      (hτ_cd3.continuous.continuousOn.pow 2)).mul ((hzz_cont.norm).pow 2))
  -- Bound below on `closedBall 0 (2 / r)` and `closedBall 0 (r / 2)` via `sl2J` & `w ↦ -w⁻¹`.
  have hbdd₁ : BddBelow ((fun z ↦ gaussianCurvature (horosphereGraph τ) (graphGaussMap τ)
      (fun w ↦ -Real.log (τ w)) z) '' closedBall 0 (2 / r)) :=
    (isCompact_closedBall (0 : ℂ) (2 / r)).bddBelow_image (hK_cont.mono (subset_univ _))
  have hbdd₂ : BddBelow ((fun w ↦ gaussianCurvature (horosphereGraph τ') (graphGaussMap τ')
      (fun u ↦ -Real.log (τ' u)) w) '' closedBall 0 (r / 2)) :=
    (isCompact_closedBall (0 : ℂ) (r / 2)).bddBelow_image
      (hK'_cont.mono (closedBall_subset_ball (by linarith)))
  obtain ⟨m₁, hm₁⟩ := hbdd₁
  obtain ⟨m₂, hm₂⟩ := hbdd₂
  have hK_inv : ∀ w ∈ ball 0 r, w ≠ 0 →
      gaussianCurvature (horosphereGraph τ') (graphGaussMap τ') (fun u ↦ -Real.log (τ' u)) w =
        gaussianCurvature (horosphereGraph τ) (graphGaussMap τ)
          (fun u ↦ -Real.log (τ u)) (-w⁻¹) := by
    intro w hw hw0
    let φ : ℂ → ℂ := fun u ↦ -u⁻¹
    have hX_conf : IsConformalLightConeImmersionOn (fun u ↦ sl2Action sl2J (horosphereGraph τ u))
        (fun u ↦ -Real.log (τ u)) univ :=
      isConformalLightConeImmersionOn_sl2Action sl2J
        (isConformalLightConeImmersionOn_horosphereGraph isOpen_univ hτ_cd3.contDiffOn
          fun z _ ↦ hτ_pos z)
    have hG_eq : IsLightlikeGaussMapOn (fun u ↦ sl2Action sl2J (horosphereGraph τ u))
        (fun u ↦ sl2Action sl2J (graphGaussMap τ u)) univ :=
      isLightlikeGaussMapOn_sl2Action sl2J
        (isLightlikeGaussMapOn_graphGaussMap (isEntireHorosphereGraph_iff_univ.mp hτ_ent))
    have hY_conf : IsConformalLightConeImmersionOn (horosphereGraph τ')
        (fun u ↦ -Real.log (τ' u)) (ball 0 r) :=
      isConformalLightConeImmersionOn_horosphereGraph isOpen_ball hr_cd (fun u _ ↦ hτ'_pos u)
    have hY_G : IsLightlikeGaussMapOn (horosphereGraph τ') (graphGaussMap τ') (ball 0 r) :=
      isLightlikeGaussMapOn_graphGaussMap hτ'_on
    have hφ_ev_cd : ∀ᶠ u in 𝓝 w, ContDiffAt ℂ 2 φ u := by
      have hcd : ContDiffAt ℂ 2 φ w := (contDiffAt_id.inv hw0).neg
      exact hcd.eventually (by norm_num)
    have hφcd2 : ContDiffAt ℝ 2 φ w := (hφ_ev_cd.self_of_nhds).restrict_scalars ℝ
    have hφ_hol : ∀ᶠ u in 𝓝 w, derivZbar φ u = 0 :=
      hφ_ev_cd.mono fun u hu ↦
        derivZbar_eq_zero_of_differentiableAt (hu.differentiableAt (by norm_num))
    have hφ_ne : derivZ φ w ≠ 0 := by
      have hd : HasDerivAt (fun u : ℂ ↦ u⁻¹) (-(w ^ 2)⁻¹) w := hasDerivAt_inv hw0
      dsimp only [φ]
      rw [derivZ_neg, derivZ_eq_deriv_of_differentiableAt hd.differentiableAt, hd.deriv, neg_neg]
      exact inv_ne_zero (pow_ne_zero 2 hw0)
    have hYX : horosphereGraph τ' =ᶠ[𝓝 w] (fun u ↦ sl2Action sl2J (horosphereGraph τ u)) ∘ φ := by
      filter_upwards [isOpen_compl_singleton.mem_nhds hw0] with u (hu0 : u ≠ 0)
      change horosphereGraph τ' u = sl2Action sl2J (horosphereGraph τ (-u⁻¹))
      rw [horosphereGraph_apply, hτ'_ne0 u hu0, horosphereGraph_apply,
        show sl2Action sl2J (((τ (-u⁻¹))⁻¹ : ℝ) • halfSpaceBase (-u⁻¹)) =
          ((τ (-u⁻¹))⁻¹ : ℝ) • sl2Action sl2J (halfSpaceBase (-u⁻¹)) from by
            ext i j; simp [sl2Action_def, Matrix.mul_apply, Complex.real_smul]; ring,
        sl2Action_J_halfSpaceBase_neg_inv hu0, smul_smul, mul_inv]
    have hgc := (meanCurvature_and_gaussianCurvature_comp_holo hX_conf hG_eq hY_conf hY_G hw
      (mem_univ (-w⁻¹)) hφcd2 hφ_hol hφ_ne hYX).2
    rwa [gaussianCurvature_sl2Action] at hgc
  have hK_bdd : BddBelow (Set.range fun z : ℂ ↦
      gaussianCurvature (horosphereGraph τ) (graphGaussMap τ) (fun w ↦ -Real.log (τ w)) z) := by
    refine ⟨min m₁ m₂, ?_⟩
    rintro _ ⟨z, rfl⟩
    by_cases hz : ‖z‖ ≤ 2 / r
    · exact le_trans (min_le_left _ _) (hm₁ ⟨z, mem_closedBall_zero_iff.mpr hz, rfl⟩)
    · have hz_gt : 2 / r < ‖z‖ := lt_of_not_ge hz
      have hz0 : z ≠ 0 := norm_pos_iff.mp (lt_trans (div_pos (by norm_num) hr_pos) hz_gt)
      let w : ℂ := -z⁻¹
      have hw0 : w ≠ 0 := neg_ne_zero.mpr (inv_ne_zero hz0)
      have hw_norm : ‖w‖ < r / 2 := by
        rw [norm_neg, norm_inv]
        calc ‖z‖⁻¹ < (2 / r)⁻¹ := inv_strictAnti₀ (div_pos (by norm_num) hr_pos) hz_gt
          _ = r / 2 := by rw [inv_div]
      have hw_cb : w ∈ closedBall 0 (r / 2) := mem_closedBall_zero_iff.mpr hw_norm.le
      have hw_b : w ∈ ball 0 r := mem_ball_zero_iff.mpr (by linarith)
      have hinv_z : -w⁻¹ = z := by dsimp only [w]; rw [inv_neg, neg_neg, inv_inv]
      have hK_eq := hK_inv w hw_b hw0
      rw [hinv_z] at hK_eq
      exact le_trans (min_le_right _ _) ((hm₂ ⟨w, hw_cb, rfl⟩).trans_eq hK_eq)
  -- Apply Main Theorem (`bernstein_cmc_graph_theorem`) to rule out `H > 0` and `H = 0`.
  rcases lt_trichotomy H 0 with hH_neg | rfl | hH_pos
  · refine ⟨hH_neg, ?_⟩
    obtain ⟨_, ⟨S₀, hS₀_sph, q₀, hq₀S₀, hrange_eq⟩⟩ :=
      (bernstein_cmc_graph_theorem.2.1 hH_neg hτ_ent hτ_cd3 hτ_cmc).mp hK_bdd
    have hdiff_eq : S \ {p₀} = S₀ \ {q₀} := hS_diff.trans hrange_eq
    have hp₀_S₀ : p₀ ∈ S₀ := by
      obtain ⟨_, n_hyp, k_hyp, -, -, -, hS₀_eq⟩ := isLightConeSphere_iff.mp hS₀_sph
      obtain ⟨U, w₀, X, G, ω, hw₀, hXw₀, hmaps, _, hX, _, _⟩ := hS.2 p₀ hp₀_mem
      let X' : ℂ → Matrix (Fin 2) (Fin 2) ℂ := fun w ↦ sl2Action sl2J (X w)
      have hX' : IsConformalLightConeImmersionOn X' ω U :=
        isConformalLightConeImmersionOn_sl2Action sl2J hX
      have hpunc_X' : X' w₀ ∈ puncturedLightConePos := by
        dsimp only [X']
        rw [hXw₀, show sl2Action sl2J p₀ = c₀ • halfSpaceBase 0 from by
          dsimp only [p₀]
          calc sl2Action sl2J (c₀ • northRayMatrix)
              = c₀ • sl2Action sl2J northRayMatrix := by
                ext i j; simp [sl2Action_def, Matrix.mul_apply, Complex.real_smul]; ring
            _ = c₀ • halfSpaceBase 0 := by rw [sl2Action_J_northRayMatrix]]
        rw [mem_puncturedLightConePos_iff]
        refine ⟨smul_mem_lightConePos hc₀
          (by rw [← sl2Action_J_northRayMatrix]
              exact (sl2Action_mem_lightConePos_iff sl2J).mpr northRayMatrix_mem_lightConePos), ?_⟩
        simp [Complex.real_smul, hc₀]
      obtain ⟨δ, hδ_pos, hδ_sub, hinj_X'⟩ := chart_local_injOn_of_punctured hX' hw₀ hpunc_X'
      let seq : ℕ → ℂ := fun n ↦ w₀ + ((δ / ((n : ℝ) + 2) : ℝ) : ℂ)
      have hseq_ne : ∀ n : ℕ, seq n ≠ w₀ := fun n h ↦ by
        have hpos : (0 : ℝ) < δ / ((n : ℝ) + 2) := div_pos hδ_pos (by positivity)
        have hre := congrArg Complex.re h
        simp only [seq, Complex.add_re, add_eq_left, Complex.ofReal_re] at hre
        linarith
      have hseq_mem : ∀ n : ℕ, seq n ∈ ball w₀ δ := fun n ↦ by
        rw [mem_ball_iff_norm]
        dsimp only [seq]
        rw [add_sub_cancel_left, Complex.norm_real,
          Real.norm_of_nonneg (div_nonneg hδ_pos.le (by positivity))]
        exact div_lt_self hδ_pos (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
      have hseq_tend : Tendsto seq atTop (𝓝 w₀) := by
        have hdiv : Tendsto (fun n : ℕ ↦ ((δ / ((n : ℝ) + 2) : ℝ) : ℂ)) atTop (𝓝 0) := by
          have h1 : Tendsto (fun n : ℕ ↦ δ / ((n : ℝ) + 2)) atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop
              (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
          exact (Complex.continuous_ofReal.continuousAt.tendsto.comp h1).congr fun _ ↦ rfl
        simpa [seq] using tendsto_const_nhds.add hdiv
      have hX_seq_mem : ∀ n : ℕ, X (seq n) ∈ lorentzHyperplane n_hyp k_hyp := fun n ↦ by
        have hmemS : X (seq n) ∈ S := hmaps (hδ_sub (hseq_mem n))
        have hne : X (seq n) ≠ p₀ := fun hEq ↦ by
          have hX'eq : X' (seq n) = X' w₀ := by dsimp only [X']; rw [hEq, hXw₀]
          exact hseq_ne n (hinj_X' (hseq_mem n) (mem_ball_self hδ_pos) hX'eq)
        have hmemS₀ : X (seq n) ∈ S₀ := by
          have h1 : X (seq n) ∈ S \ {p₀} := ⟨hmemS, hne⟩
          rw [hdiff_eq] at h1
          exact h1.1
        rw [hS₀_eq, Set.mem_inter_iff] at hmemS₀
        exact hmemS₀.1
      have hinner_const : ∀ n : ℕ, hermInner (X (seq n)) n_hyp = k_hyp := fun n ↦
        (mem_lorentzHyperplane_iff.mp (hX_seq_mem n)).2
      have hX_cont : ContinuousAt X w₀ :=
        (hX.2.1.continuousOn).continuousAt (hX.1.mem_nhds hw₀)
      have hinner_cont : Continuous (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ hermInner M n_hyp) := by
        have heq : (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ hermInner M n_hyp) =
            fun M ↦ (-(1 / 2 : ℂ) * (M 0 0 * n_hyp 1 1 + M 1 1 * n_hyp 0 0 -
              M 0 1 * n_hyp 1 0 - M 1 0 * n_hyp 0 1)).re := funext fun M ↦ by
          rw [hermInner_def, hermInnerC_eq_entries]
        rw [heq]
        refine Complex.continuous_re.comp (continuous_const.mul ?_)
        have hent (i j : Fin 2) : Continuous fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M i j :=
          (continuous_apply j).comp (continuous_apply i)
        exact ((((hent 0 0).mul continuous_const).add ((hent 1 1).mul continuous_const)).sub
          ((hent 0 1).mul continuous_const)).sub ((hent 1 0).mul continuous_const)
      have htend_inner : Tendsto (fun n : ℕ ↦ hermInner (X (seq n)) n_hyp) atTop
          (𝓝 (hermInner p₀ n_hyp)) := by
        rw [← hXw₀]
        exact (hinner_cont.continuousAt.comp hX_cont).tendsto.comp hseq_tend
      have hp₀_eq_k : hermInner p₀ n_hyp = k_hyp :=
        tendsto_nhds_unique htend_inner (by simp only [hinner_const]; exact tendsto_const_nhds)
      rw [hS₀_eq]
      exact ⟨mem_lorentzHyperplane_iff.mpr ⟨(mem_lightConePos_iff.mp (hS.1 hp₀_mem)).1, hp₀_eq_k⟩,
        hS.1 hp₀_mem⟩
    have hp₀_q₀ : p₀ = q₀ := by
      by_contra hne
      have h1 : p₀ ∈ S₀ \ {q₀} := ⟨hp₀_S₀, hne⟩
      rw [← hdiff_eq] at h1
      exact h1.2 rfl
    have hS_eq_S₀ : S = S₀ := by
      ext M; constructor
      · intro hMS
        by_cases hMp : M = p₀
        · rwa [hMp, hp₀_q₀]
        · have h1 : M ∈ S \ {p₀} := ⟨hMS, hMp⟩
          rw [hdiff_eq] at h1
          exact h1.1
      · intro hMS₀
        by_cases hMq : M = q₀
        · rwa [hMq, ← hp₀_q₀]
        · have h1 : M ∈ S₀ \ {q₀} := ⟨hMS₀, hMq⟩
          rw [← hdiff_eq] at h1
          exact h1.1
    rwa [hS_eq_S₀]
  · exfalso
    obtain ⟨⟨t₀, ht₀, hconst⟩, _⟩ := (bernstein_cmc_graph_theorem.1 hτ_ent hτ_cd3 hτ_cmc).mp hK_bdd
    let seq : ℕ → ℂ := fun n ↦ ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)
    have hseq_ne : ∀ n : ℕ, seq n ≠ 0 := fun n h ↦ by
      have hre := congrArg Complex.re h
      simp only [seq, Complex.ofReal_re, Complex.zero_re, one_div, inv_eq_zero] at hre
      linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    have hseq_tend : Tendsto seq atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      exact (Complex.continuous_ofReal.continuousAt.tendsto.comp h1).congr fun _ ↦ rfl
    have hτ'_tend : Tendsto (fun n : ℕ ↦ τ' (seq n)) atTop (𝓝 c₀⁻¹) := by
      rw [← hτ'_0]
      exact ((hτ'_prop 0).1.continuousAt).tendsto.comp hseq_tend
    have hτ'_eq : ∀ n : ℕ, τ' (seq n) = t₀ * (1 / ((n : ℝ) + 1)) ^ 2 := fun n ↦ by
      rw [hτ'_ne0 (seq n) (hseq_ne n), hconst (- (seq n)⁻¹)]
      dsimp only [seq]
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hτ'_zero : Tendsto (fun n : ℕ ↦ τ' (seq n)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ ↦ t₀ * (1 / ((n : ℝ) + 1)) ^ 2) atTop (𝓝 (t₀ * 0 ^ 2)) :=
        tendsto_const_nhds.mul ((tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).pow 2)
      simp only [zero_pow two_ne_zero, mul_zero] at h1
      exact h1.congr fun n ↦ (hτ'_eq n).symm
    have hc_eq : c₀⁻¹ = 0 := tendsto_nhds_unique hτ'_tend hτ'_zero
    linarith [inv_pos.mpr hc₀]
  · exfalso
    exact bernstein_cmc_graph_theorem.2.2 hH_pos ⟨τ, hτ_ent, hτ_cd3, hτ_cmc⟩

private lemma hermInner_pos_of_sphere_normal {n : Matrix (Fin 2) (Fin 2) ℂ}
    (hnH : n.IsHermitian) (hnn : hermInner n n < 0)
    {p₀ : Matrix (Fin 2) (Fin 2) ℂ} (hp₀ : p₀ ∈ lightConePos) (hp₀n : hermInner p₀ n = 1) :
    ∀ u ∈ lightConePos, 0 < hermInner u n := by
  let x := hermCoords n
  let z := hermCoords p₀
  have hnx : hermMatrix x = n := hermMatrix_hermCoords hnH
  have hp₀z : hermMatrix z = p₀ := hermMatrix_hermCoords (mem_lightConePos_iff.mp hp₀).1
  have hxx : -x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 < 0 := by
    rw [← hnx, hermInner_hermMatrix, PseudoEuclidean.minkowskiInner_apply] at hnn
    linarith
  have hzp := hermMatrix_mem_lightConePos_iff.mp (hp₀z.symm ▸ hp₀)
  rw [PseudoEuclidean.minkowskiInner_apply] at hzp
  have hzp1 : hermInner p₀ n = -z 0 * x 0 + z 1 * x 1 + z 2 * x 2 + z 3 * x 3 := by
    rw [← hp₀z, ← hnx, hermInner_hermMatrix, PseudoEuclidean.minkowskiInner_apply]
  rw [hp₀n] at hzp1
  have hcs_z : (z 1 * x 1 + z 2 * x 2 + z 3 * x 3) ^ 2 ≤
      (z 1 ^ 2 + z 2 ^ 2 + z 3 ^ 2) * (x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) := by
    nlinarith [sq_nonneg (z 1 * x 2 - z 2 * x 1), sq_nonneg (z 1 * x 3 - z 3 * x 1),
      sq_nonneg (z 2 * x 3 - z 3 * x 2)]
  have hx0_neg : x 0 < 0 := by
    by_contra hx0
    have hx0_nn : 0 ≤ x 0 := le_of_not_gt hx0
    have hprod_lt : (z 1 ^ 2 + z 2 ^ 2 + z 3 ^ 2) * (x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) <
        z 0 ^ 2 * x 0 ^ 2 := by
      have hz_eq : z 1 ^ 2 + z 2 ^ 2 + z 3 ^ 2 = z 0 ^ 2 := by linarith
      rw [hz_eq]
      nlinarith [sq_pos_of_pos hzp.2]
    have hzx_lt : z 1 * x 1 + z 2 * x 2 + z 3 * x 3 < z 0 * x 0 := by
      nlinarith [sq_nonneg (z 0 * x 0), mul_nonneg hzp.2.le hx0_nn]
    linarith
  intro u hu
  let y := hermCoords u
  have huy : hermMatrix y = u := hermMatrix_hermCoords (mem_lightConePos_iff.mp hu).1
  have hyp := hermMatrix_mem_lightConePos_iff.mp (huy.symm ▸ hu)
  rw [PseudoEuclidean.minkowskiInner_apply] at hyp
  have hcs_y : (y 1 * x 1 + y 2 * x 2 + y 3 * x 3) ^ 2 ≤
      (y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2) * (x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) := by
    nlinarith [sq_nonneg (y 1 * x 2 - y 2 * x 1), sq_nonneg (y 1 * x 3 - y 3 * x 1),
      sq_nonneg (y 2 * x 3 - y 3 * x 2)]
  have hprod_lt : (y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2) * (x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) <
      y 0 ^ 2 * (-x 0) ^ 2 := by
    have hy_eq : y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2 = y 0 ^ 2 := by linarith
    rw [hy_eq]
    nlinarith [sq_pos_of_pos hyp.2]
  have hyx_abs : -(y 0 * (-x 0)) < y 1 * x 1 + y 2 * x 2 + y 3 * x 3 := by
    nlinarith [mul_pos hyp.2 (neg_pos.mpr hx0_neg)]
  rw [← huy, ← hnx, hermInner_hermMatrix, PseudoEuclidean.minkowskiInner_apply]
  linarith

private lemma sphere_punctured_chart {m : Matrix (Fin 2) (Fin 2) ℂ} {H : ℝ}
    (hmH : m.IsHermitian) (hmm : hermInner m m = 2 * H)
    (hm_pos : ∀ u ∈ lightConePos, 0 < hermInner u m) :
    ∃ (τ : ℂ → ℝ), IsEntireHorosphereGraph τ ∧ ContDiff ℝ 3 τ ∧
      (∀ z : ℂ, meanCurvature (horosphereGraph τ) (graphGaussMap τ)
        (fun w ↦ -Real.log (τ w)) z = H) ∧
      (lorentzHyperplane m 1 ∩ puncturedLightConePos = Set.range (horosphereGraph τ)) := by
  let c := hermCoords m
  let α : ℝ := -(c 0 - c 3) / 2
  let β : ℝ := -(c 0 + c 3) / 2
  have hm_eq : m = hyperplaneNormal α β (c 1) (c 2) := by
    rw [← hermMatrix_hermCoords hmH, hyperplaneNormal_def]
    congr 1; ext i; fin_cases i <;> simp [α, β, c] <;> ring
  let τ : ℂ → ℝ := hyperplaneHeight α β (c 1) (c 2)
  have hτ_pos : ∀ z : ℂ, 0 < τ z := by
    intro z
    have hz_eq : (z.re : ℂ) + Complex.I * (z.im : ℂ) = z := by
      rw [mul_comm Complex.I]; exact Complex.re_add_im z
    have hz_lc : halfSpaceMapC z 1 ∈ lightConePos := by
      have h1 := (halfSpaceEquiv (z.re, z.im, ⟨1, zero_lt_one⟩)).2
      have h2 : halfSpaceMapC z 1 = (halfSpaceEquiv (z.re, z.im, ⟨1, zero_lt_one⟩) :
          Matrix (Fin 2) (Fin 2) ℂ) := by
        rw [halfSpaceEquiv_apply_coe, halfSpaceMap_def, halfSpaceMapC_def, inv_one, one_smul,
          hz_eq, halfSpaceMapC_def, inv_one, one_smul]
      rw [h2]; exact (mem_puncturedLightConePos_iff.mp h1).1
    have hinner := hm_pos (halfSpaceMapC z 1) hz_lc
    have hτ_inner : τ z = hermInner (halfSpaceMapC z 1) m := by
      dsimp only [τ]
      rw [hm_eq, halfSpaceMapC_def, inv_one, one_smul, hyperplaneHeight_def, hyperplaneNormal_def,
        hermInner_def, hermInnerC_eq_entries]
      simp [halfSpaceBase_zero_zero, halfSpaceBase_zero_one, halfSpaceBase_one_zero,
        halfSpaceBase_one_one, hermMatrix_zero_zero, hermMatrix_zero_one, hermMatrix_one_zero,
        hermMatrix_one_one, Complex.sq_norm, Complex.normSq_apply]
      ring
    rwa [hτ_inner]
  have hτ_cd3 : ContDiff ℝ 3 τ := (contDiff_hyperplaneHeight α β (c 1) (c 2)).of_le le_top
  have hτ_ent : IsEntireHorosphereGraph τ :=
    isEntireHorosphereGraph_iff.mpr ⟨hτ_cd3.of_le (by norm_num), hτ_pos⟩
  have hcurv : -4 * α * β + c 1 ^ 2 + c 2 ^ 2 = 2 * H := by
    rw [← hermInner_hyperplaneNormal_self α β (c 1) (c 2), ← hm_eq]; exact hmm
  have hcmc : ∀ z : ℂ, meanCurvature (horosphereGraph τ) (graphGaussMap τ)
      (fun w ↦ -Real.log (τ w)) z = H := fun z ↦ by
    rw [meanCurvature_hyperplaneHeight α β (c 1) (c 2) (hτ_pos z), hcurv]; ring
  refine ⟨τ, hτ_ent, hτ_cd3, hcmc, ?_⟩
  ext X
  simp only [Set.mem_inter_iff, mem_lorentzHyperplane_iff, mem_puncturedLightConePos_iff,
    Set.mem_range]
  constructor
  · rintro ⟨⟨_, hXm⟩, hXlc, h11⟩
    have hpunc : X ∈ puncturedLightConePos := mem_puncturedLightConePos_iff.mpr ⟨hXlc, h11⟩
    let uv := halfSpaceEquiv.symm ⟨X, hpunc⟩
    have hX_eq : halfSpaceMap uv.1 uv.2.1 uv.2.2.1 = X :=
      (halfSpaceEquiv_apply_coe uv).symm.trans
        (congrArg Subtype.val (halfSpaceEquiv.apply_symm_apply ⟨X, hpunc⟩))
    let z : ℂ := (uv.1 : ℂ) + Complex.I * (uv.2.1 : ℂ)
    have hXc : halfSpaceMapC z uv.2.2.1 = X := by rw [← halfSpaceMap_def, hX_eq]
    have ht_eq : uv.2.2.1 = τ z := by
      rw [hm_eq] at hXm
      have hmem : halfSpaceMapC z uv.2.2.1 ∈
          lorentzHyperplane (hyperplaneNormal α β (c 1) (c 2)) 1 :=
        mem_lorentzHyperplane_iff.mpr ⟨by rw [hXc]; exact (mem_lightConePos_iff.mp hXlc).1,
          hXc.symm ▸ hXm⟩
      exact (halfSpaceMapC_mem_lorentzHyperplane_iff uv.2.2.2 z).mp hmem
    exact ⟨z, by rw [horosphereGraph_def, ← ht_eq, hXc]⟩
  · rintro ⟨z, rfl⟩
    have hz_pos : 0 < τ z := hτ_pos z
    have hz_eq : (z.re : ℂ) + Complex.I * (z.im : ℂ) = z := by
      rw [mul_comm Complex.I]; exact Complex.re_add_im z
    have hmem_p : horosphereGraph τ z ∈ puncturedLightConePos := by
      have h1 := (halfSpaceEquiv (z.re, z.im, ⟨τ z, hz_pos⟩)).2
      have h2 : horosphereGraph τ z = (halfSpaceEquiv (z.re, z.im, ⟨τ z, hz_pos⟩) :
          Matrix (Fin 2) (Fin 2) ℂ) := by
        rw [halfSpaceEquiv_apply_coe, halfSpaceMap_def, hz_eq, horosphereGraph_def]
      rw [h2]; exact h1
    have hmem_lc := (mem_puncturedLightConePos_iff.mp hmem_p).1
    have h11 := (mem_puncturedLightConePos_iff.mp hmem_p).2
    have hXm : hermInner (horosphereGraph τ z) m = 1 := by
      rw [hm_eq, horosphereGraph_def]
      exact (mem_lorentzHyperplane_iff.mp
        ((halfSpaceMapC_mem_lorentzHyperplane_iff hz_pos z).mpr rfl)).2
    exact ⟨⟨(mem_lightConePos_iff.mp hmem_lc).1, hXm⟩, hmem_lc, h11⟩

/-- **Converse to Corollary 1.1**: Every sphere `S` of `ℚ³₊` is a `C³` spacelike CMC `H` surface
(with `H < 0`) whose ideal-boundary projection `idealProj|_S : S → IdealBoundary` is bijective. -/
theorem isSpacelikeCMCSurface_and_idealProj_bijective_of_isLightConeSphere
    {S : Set (Matrix (Fin 2) (Fin 2) ℂ)} (hS : IsLightConeSphere S) :
    ∃ H : ℝ, H < 0 ∧ IsSpacelikeCMCSurface S H ∧
      ∀ hS_sub : S ⊆ lightConePos,
        Function.Bijective (fun p : S ↦ idealProj ⟨p.1, hS_sub p.2⟩) := by
  obtain ⟨⟨p₀, hp₀⟩, n, k, hnH, hnn, hk_ne, hS_eq⟩ := isLightConeSphere_iff.mp hS
  let n₁ : Matrix (Fin 2) (Fin 2) ℂ := k⁻¹ • n
  have hn₁H : n₁.IsHermitian := hnH.smul (IsSelfAdjoint.all _)
  have hn₁_neg : hermInner n₁ n₁ < 0 := by
    rw [hermInner_smul_left, hermInner_smul_right, ← mul_assoc]
    exact mul_neg_of_pos_of_neg (mul_self_pos.mpr (inv_ne_zero hk_ne)) hnn
  let H : ℝ := hermInner n₁ n₁ / 2
  have hH_neg : H < 0 := div_neg_of_neg_of_pos hn₁_neg (by norm_num)
  have hS_n₁ : S = lorentzHyperplane n₁ 1 ∩ lightConePos := by
    rw [hS_eq]
    ext X; simp only [Set.mem_inter_iff, mem_lorentzHyperplane_iff, n₁]
    constructor
    · rintro ⟨⟨hXH, hXn⟩, hXl⟩
      exact ⟨⟨hXH, by rw [hermInner_smul_right, hXn, inv_mul_cancel₀ hk_ne]⟩, hXl⟩
    · rintro ⟨⟨hXH, hXn₁⟩, hXl⟩
      refine ⟨⟨hXH, ?_⟩, hXl⟩
      rw [hermInner_smul_right] at hXn₁
      calc hermInner X n = k * (k⁻¹ * hermInner X n) := by field_simp [hk_ne]
        _ = k := by rw [hXn₁, mul_one]
  have hp₀_mem : p₀ ∈ lorentzHyperplane n₁ 1 ∩ lightConePos := by rwa [← hS_n₁]
  have hm_pos : ∀ u ∈ lightConePos, 0 < hermInner u n₁ :=
    hermInner_pos_of_sphere_normal hn₁H hn₁_neg hp₀_mem.2
      (mem_lorentzHyperplane_iff.mp hp₀_mem.1).2
  have hbij : ∀ hS_sub : S ⊆ lightConePos,
      Function.Bijective (fun p : S ↦ idealProj ⟨p.1, hS_sub p.2⟩) := by
    intro hS_sub
    constructor
    · rintro ⟨p, hp⟩ ⟨q, hq⟩ hEq
      obtain ⟨c, hc, hpq⟩ := idealProj_eq_iff.mp hEq
      dsimp only at hpq
      have hpn : hermInner p n₁ = 1 := by
        rw [hS_n₁] at hp; exact (mem_lorentzHyperplane_iff.mp hp.1).2
      have hqn : hermInner q n₁ = 1 := by
        rw [hS_n₁] at hq; exact (mem_lorentzHyperplane_iff.mp hq.1).2
      have hc1 : c = 1 := by
        rw [hpq, hermInner_smul_left, hqn, mul_one] at hpn
        exact hpn
      exact Subtype.ext (by dsimp only; rw [hpq, hc1, one_smul])
    · intro r
      obtain ⟨⟨u, hu⟩, rfl⟩ := idealProj_surjective r
      have hu_pos : 0 < hermInner u n₁ := hm_pos u hu
      let q : Matrix (Fin 2) (Fin 2) ℂ := (hermInner u n₁)⁻¹ • u
      have hq_lc : q ∈ lightConePos := smul_mem_lightConePos (inv_pos.mpr hu_pos) hu
      have hq_S : q ∈ S := by
        rw [hS_n₁]
        refine ⟨mem_lorentzHyperplane_iff.mpr ⟨(mem_lightConePos_iff.mp hq_lc).1, ?_⟩, hq_lc⟩
        dsimp only [q]; rw [hermInner_smul_left, inv_mul_cancel₀ hu_pos.ne']
      refine ⟨⟨q, hq_S⟩, idealProj_eq_iff.mpr ⟨(hermInner u n₁)⁻¹, inv_pos.mpr hu_pos, rfl⟩⟩
  -- Build two conformal charts covering `S ∩ ℚ³₊ \ {ray}` and `S ∩ {ray}`.
  obtain ⟨τ₁, hτ₁_ent, hτ₁_cd3, hτ₁_cmc, hτ₁_range⟩ :=
    sphere_punctured_chart (H := H) hn₁H (by dsimp only [H]; ring) hm_pos
  let n₂ : Matrix (Fin 2) (Fin 2) ℂ := sl2Action sl2J n₁
  have hn₂H : n₂.IsHermitian := isHermitian_sl2Action sl2J hn₁H
  have hn₂_self : hermInner n₂ n₂ = 2 * H := by
    dsimp only [n₂, H]; rw [hermInner_sl2Action]; ring
  have hm₂_pos : ∀ u ∈ lightConePos, 0 < hermInner u n₂ := by
    intro u hu
    dsimp only [n₂]
    rw [← hermInner_sl2Action sl2J⁻¹, sl2Action_inv_sl2Action]
    exact hm_pos _ ((sl2Action_mem_lightConePos_iff sl2J⁻¹).mpr hu)
  obtain ⟨τ₂, hτ₂_ent, hτ₂_cd3, hτ₂_cmc, hτ₂_range⟩ :=
    sphere_punctured_chart (H := H) hn₂H hn₂_self hm₂_pos
  have hS_sub : S ⊆ lightConePos := by rw [hS_n₁]; exact Set.inter_subset_right
  refine ⟨H, hH_neg, ⟨hS_sub, ?_⟩, hbij⟩
  intro p hp
  by_cases hp_punc : p ∈ puncturedLightConePos
  · let V : Set (Matrix (Fin 2) (Fin 2) ℂ) := { M | 0 < (M 1 1).re }
    have hV_open : IsOpen V := isOpen_Ioi.preimage
      (Complex.continuous_re.comp ((continuous_apply 1).comp (continuous_apply 1)))
    have hpV : p ∈ V := (mem_puncturedLightConePos_iff.mp hp_punc).2
    have hSV : S ∩ V ⊆ Set.range (horosphereGraph τ₁) := by
      rintro M ⟨hMS, hMV⟩
      rw [← hτ₁_range]
      have hM_mem : M ∈ lorentzHyperplane n₁ 1 ∩ puncturedLightConePos := by
        rw [hS_n₁] at hMS
        exact ⟨hMS.1, mem_puncturedLightConePos_iff.mpr ⟨hMS.2, hMV⟩⟩
      exact hM_mem
    have hp_range : p ∈ Set.range (horosphereGraph τ₁) := hSV ⟨hp, hpV⟩
    obtain ⟨w₀, hw₀⟩ := hp_range
    refine ⟨univ, w₀, horosphereGraph τ₁, graphGaussMap τ₁, fun w ↦ -Real.log (τ₁ w),
      mem_univ w₀, hw₀, fun w _ ↦ ?_, ⟨V, hV_open, hpV, by rwa [Set.image_univ]⟩,
      isConformalLightConeImmersionOn_horosphereGraph isOpen_univ hτ₁_cd3.contDiffOn
        fun z _ ↦ (isEntireHorosphereGraph_iff.mp hτ₁_ent).2 z,
      isLightlikeGaussMapOn_graphGaussMap (isEntireHorosphereGraph_iff_univ.mp hτ₁_ent),
      fun z _ ↦ hτ₁_cmc z⟩
    have hmem : horosphereGraph τ₁ w ∈ lorentzHyperplane n₁ 1 ∩ puncturedLightConePos := by
      rw [hτ₁_range]; exact ⟨w, rfl⟩
    rw [hS_n₁]
    exact ⟨hmem.1, (mem_puncturedLightConePos_iff.mp hmem.2).1⟩
  · have hdiff : p ∈ lightConePos \ puncturedLightConePos := ⟨hS_sub hp, hp_punc⟩
    rw [lightConePos_diff_puncturedLightConePos, mem_lightlikeRay_iff] at hdiff
    obtain ⟨c, hc, hpc⟩ := hdiff
    have hJp_eq : sl2Action sl2J p = c • halfSpaceBase 0 := by
      rw [hpc]
      calc sl2Action sl2J (c • northRayMatrix)
          = c • sl2Action sl2J northRayMatrix := by
            ext i j; simp [sl2Action_def, Matrix.mul_apply, Complex.real_smul]; ring
        _ = c • halfSpaceBase 0 := by rw [sl2Action_J_northRayMatrix]
    have hJp_punc : sl2Action sl2J p ∈ puncturedLightConePos := by
      rw [mem_puncturedLightConePos_iff]
      refine ⟨(sl2Action_mem_lightConePos_iff sl2J).mpr (hS_sub hp), ?_⟩
      rw [hJp_eq]
      simp [Complex.real_smul, hc]
    let V : Set (Matrix (Fin 2) (Fin 2) ℂ) := sl2Action sl2J ⁻¹' { M | 0 < (M 1 1).re }
    have hV_open : IsOpen V := (isOpen_Ioi.preimage (Complex.continuous_re.comp
      ((continuous_apply 1).comp (continuous_apply 1)))).preimage (sl2Action_continuous sl2J)
    have hpV : p ∈ V := (mem_puncturedLightConePos_iff.mp hJp_punc).2
    have hSV : S ∩ V ⊆ (fun w ↦ sl2Action sl2J⁻¹ (horosphereGraph τ₂ w)) '' univ := by
      rintro M ⟨hMS, hMV⟩
      have hJM_lc : sl2Action sl2J M ∈ lightConePos :=
        (sl2Action_mem_lightConePos_iff sl2J).mpr (hS_sub hMS)
      have hJM_mem : sl2Action sl2J M ∈ lorentzHyperplane n₂ 1 ∩ puncturedLightConePos := by
        rw [hS_n₁] at hMS
        refine ⟨mem_lorentzHyperplane_iff.mpr ⟨(mem_lightConePos_iff.mp hJM_lc).1, ?_⟩,
          mem_puncturedLightConePos_iff.mpr ⟨hJM_lc, hMV⟩⟩
        dsimp only [n₂]
        rw [hermInner_sl2Action]
        exact (mem_lorentzHyperplane_iff.mp hMS.1).2
      rw [hτ₂_range] at hJM_mem
      rcases hJM_mem with ⟨w, hw⟩
      refine ⟨w, mem_univ w, ?_⟩
      dsimp only
      rw [hw, sl2Action_inv_sl2Action]
    obtain ⟨w₀, _, hw₀⟩ := hSV ⟨hp, hpV⟩
    refine ⟨univ, w₀, fun w ↦ sl2Action sl2J⁻¹ (horosphereGraph τ₂ w),
      fun w ↦ sl2Action sl2J⁻¹ (graphGaussMap τ₂ w), fun w ↦ -Real.log (τ₂ w),
      mem_univ w₀, hw₀, fun w _ ↦ ?_, ⟨V, hV_open, hpV, hSV⟩,
      isConformalLightConeImmersionOn_sl2Action sl2J⁻¹
        (isConformalLightConeImmersionOn_horosphereGraph isOpen_univ hτ₂_cd3.contDiffOn
          fun z _ ↦ (isEntireHorosphereGraph_iff.mp hτ₂_ent).2 z),
      isLightlikeGaussMapOn_sl2Action sl2J⁻¹
        (isLightlikeGaussMapOn_graphGaussMap (isEntireHorosphereGraph_iff_univ.mp hτ₂_ent)),
      fun z _ ↦ by rw [meanCurvature_sl2Action]; exact hτ₂_cmc z⟩
    have hmem : horosphereGraph τ₂ w ∈ lorentzHyperplane n₂ 1 ∩ puncturedLightConePos := by
      rw [hτ₂_range]; exact ⟨w, rfl⟩
    have hlc : sl2Action sl2J⁻¹ (horosphereGraph τ₂ w) ∈ lightConePos :=
      (sl2Action_mem_lightConePos_iff sl2J⁻¹).mpr (mem_puncturedLightConePos_iff.mp hmem.2).1
    rw [hS_n₁]
    refine ⟨mem_lorentzHyperplane_iff.mpr ⟨(mem_lightConePos_iff.mp hlc).1, ?_⟩, hlc⟩
    have h1 := (mem_lorentzHyperplane_iff.mp hmem.1).2
    dsimp only [n₂] at h1
    rwa [← hermInner_sl2Action sl2J (sl2Action sl2J⁻¹ (horosphereGraph τ₂ w)) n₁,
      sl2Action_sl2Action_inv]

/-- Non-vacuity witness for `coro_idealBoundary_bijective_cmc` and
`not_bijective_idealProj_of_isLightConeHorosphere`: the unit sphere
`S = lorentzHyperplane (hyperplaneNormal 1 1 0 0) 1 ∩ lightConePos` (`H = -2 < 0`) satisfies all
hypotheses and conclusions of `coro_idealBoundary_bijective_cmc`, while `standardHorosphere` is a
horosphere of `ℚ³₊` whose ideal-boundary projection is not bijective. -/
theorem coro_idealBoundary_bijective_cmc_nonvacuous :
    (∃ (S : Set (Matrix (Fin 2) (Fin 2) ℂ)) (H : ℝ) (hS_sub : S ⊆ lightConePos),
      IsSpacelikeCMCSurface S H ∧
        Function.Bijective (fun p : S ↦ idealProj ⟨p.1, hS_sub p.2⟩) ∧
        H < 0 ∧ IsLightConeSphere S) ∧
    (∃ (S_hor : Set (Matrix (Fin 2) (Fin 2) ℂ)) (hS_sub : S_hor ⊆ lightConePos),
      IsLightConeHorosphere S_hor ∧
        ¬ Function.Bijective (fun p : S_hor ↦ idealProj ⟨p.1, hS_sub p.2⟩)) := by
  have hS_sph :
      IsLightConeSphere (lorentzHyperplane (hyperplaneNormal 1 1 0 0) 1 ∩ lightConePos) := by
    have h1 := isLightConeSphere_modelSphereSection (H₀ := -2) (by norm_num)
    simpa [show Real.sqrt (-(-2 : ℝ) / 2) = 1 by norm_num] using h1
  obtain ⟨H, hH, hS, hbij⟩ :=
    isSpacelikeCMCSurface_and_idealProj_bijective_of_isLightConeSphere hS_sph
  have hS_sub :
      (lorentzHyperplane (hyperplaneNormal 1 1 0 0) 1 ∩ lightConePos) ⊆ lightConePos :=
    Set.inter_subset_right
  have hhor : IsLightConeHorosphere standardHorosphere :=
    isLightConeHorosphere_standardHorosphere
  have hhor_sub : standardHorosphere ⊆ lightConePos := fun _ hx ↦
    (mem_standardHorosphere_iff.mp hx).1
  exact ⟨⟨_, H, hS_sub, hS, hbij hS_sub, hH, hS_sph⟩,
    ⟨standardHorosphere, hhor_sub, hhor,
      not_bijective_idealProj_of_isLightConeHorosphere hhor hhor_sub⟩⟩

end IdealBoundaryCorollary

end Papers.arxiv_2603_17727
