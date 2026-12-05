module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Nguyen Huy Chieu, Nguyen Thi Quynh Trang, and Nguyen Thi Hai Yen, "Revisiting the Constant-Rank
Constraint Qualification for Second-Order Cone Programs", arXiv:2604.00365 (v1),
https://arxiv.org/abs/2604.00365. Original paper copyright (c) 2026 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2604_00365.CRCQ
public import Papers.arxiv_2604_00365.VariationalBridges

/-!
# Equivalence of CRCQ and MSCQ for Affine SOCP Constraints (`arXiv:2604.00365`, Section 5)

Equivalence between the constant rank constraint qualification (CRCQ) and the metric subregularity
constraint qualification (MSCQ) for affine second-order cone constraints
$g(x) := A x + b \in \mathcal{Q}(E)$, together with unconditional and variational corollaries and
intended-domain benchmarks, formalizing Section 5 of Chieu, Trang, and Yen, *"Revisiting the
Constant-Rank Constraint Qualification for Second-Order Cone Programs"* (`arXiv:2604.00365`).

## Main declarations

- **Directional implications and main equivalence**:
  `Papers.«arxiv-2604.00365».socHasCRCQ.socMSCQ_affine`,
  `Papers.«arxiv-2604.00365».socMSCQ.socHasCRCQ_affine`,
  `Papers.«arxiv-2604.00365».socHasCRCQ_affine_iff_socMSCQ`,
  `Papers.«arxiv-2604.00365».socHasCRCQ_affine_iff_socMSCQ_unconditional`.
- **Variational tangent and normal cone corollaries under CRCQ and FCR**:
  `Papers.«arxiv-2604.00365».posTangentConeAt_socFeasibleSet_eq_of_socHasCRCQ_affine`,
  `Papers.«arxiv-2604.00365».innerLimitingNormalCone_socFeasibleSet_eq_of_socHasCRCQ_affine`,
  `Papers.«arxiv-2604.00365».posTangentConeAt_socFeasibleSet_eq_of_socHasFCR_affine`.
- **Intended-domain benchmarks**:
  `Papers.«arxiv-2604.00365».degBoundaryMap`,
  `Papers.«arxiv-2604.00365».degBoundaryMap_benchmark`,
  `Papers.«arxiv-2604.00365».ce1Map_not_socMSCQ`,
  `Papers.«arxiv-2604.00365».ex1Map_fcr_not_socMSCQ`,
  `Papers.«arxiv-2604.00365».ex4Map_socMSCQ_not_socRCQ`.

## Source correspondence

- `2CTY_2026Mar29_Submision.tex` Section 2 (L314) & Section 5:
  - Theorem `\ref{cy1511}` (including `\eqref{cy811}` and `\eqref{cy811a}`):
    `Papers.«arxiv-2604.00365».socHasCRCQ.socMSCQ_affine`,
    `Papers.«arxiv-2604.00365».socMSCQ.socHasCRCQ_affine`,
    `Papers.«arxiv-2604.00365».socHasCRCQ_affine_iff_socMSCQ`.
  - Section 2 FCR tangent-cone equality $T_\Omega(\bar x) = L_\Omega(\bar x)$ (L314):
    `Papers.«arxiv-2604.00365».posTangentConeAt_socFeasibleSet_eq_of_socHasFCR_affine`.
-/

@[expose] public section

open Filter Set
open scoped Topology InnerProductSpace

namespace Papers.arxiv_2604_00365

/-! ### 1. Private Helpers for CRCQ $\implies$ MSCQ -/

section ForwardHelpers

private lemma socMSCQ_affine_of_eigenMin_eventually_zero
    {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : X →L[ℝ] WithLp 2 (ℝ × E)} {b : WithLp 2 (ℝ × E)} {xBar : X}
    (hx : xBar ∈ socFeasibleSet fun x ↦ A x + b)
    (hvan : ∃ V ∈ 𝓝 xBar, ∀ x ∈ V, ProperCone.socEigenMin (A x + b) = 0) :
    socMSCQ (fun x ↦ A x + b) xBar := by
  obtain ⟨V, hV, hzero⟩ := hvan
  obtain ⟨R, hR, hball⟩ := Metric.mem_nhds_iff.mp hV
  refine socMSCQ_iff.mpr ⟨hx, 1, zero_lt_one, R / 2, half_pos hR, fun x hx_cb ↦ ?_⟩
  have hxV : x ∈ V := hball (Metric.closedBall_subset_ball (half_lt_self hR) hx_cb)
  have hx_feas : x ∈ socFeasibleSet fun y ↦ A y + b := by
    rw [mem_socFeasibleSet_iff, ProperCone.mem_secondOrderCone_iff_socEigenMin_nonneg, hzero x hxV]
  rw [Metric.infDist_zero_of_mem hx_feas]
  exact mul_nonneg zero_le_one Metric.infDist_nonneg

private lemma socMSCQ_affine_of_zero_of_range_inter_interior
    {X E : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {A : X →L[ℝ] WithLp 2 (ℝ × E)} {b : WithLp 2 (ℝ × E)} {xBar : X}
    (hx : xBar ∈ socFeasibleSet fun x ↦ A x + b)
    (h0 : A xBar + b = 0)
    (hne : ((LinearMap.range A.toLinearMap : Set (WithLp 2 (ℝ × E))) ∩
      interior (ProperCone.secondOrderCone E : Set (WithLp 2 (ℝ × E)))).Nonempty) :
    socMSCQ (fun x ↦ A x + b) xBar := by
  obtain ⟨y, ⟨d, hd⟩, hy_int⟩ := hne
  change A d = y at hd
  refine socRCQ_affine_imp_socMSCQ hx ?_
  rw [socRCQ_iff, ((A.hasFDerivAt (x := xBar)).add_const b).fderiv, h0,
    mem_interior_iff_mem_nhds]
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hy_int)
  refine Filter.mem_of_superset (Metric.ball_mem_nhds 0 hr) fun z hz ↦ ?_
  rw [Metric.mem_ball, dist_zero_right] at hz
  have hmem : y - z ∈ ProperCone.secondOrderCone E :=
    hball (by rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg]; exact hz)
  exact ⟨d, y - z, hmem, by rw [hd, zero_add, sub_sub_cancel]⟩

private lemma exists_pos_cone_dist_lb_of_range_inter_eq_zero
    {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {A : X →L[ℝ] WithLp 2 (ℝ × E)} (hA : A ≠ 0)
    (hzero : (LinearMap.range A.toLinearMap : Set (WithLp 2 (ℝ × E))) ∩
      (ProperCone.secondOrderCone E : Set (WithLp 2 (ℝ × E))) = {0}) :
    ∃ η > (0 : ℝ), ∀ y ∈ LinearMap.range A.toLinearMap,
      η * ‖y‖ ≤ Metric.infDist y (ProperCone.secondOrderCone E : Set (WithLp 2 (ℝ × E))) := by
  let R : Submodule ℝ (WithLp 2 (ℝ × E)) := LinearMap.range A.toLinearMap
  let S : Set (WithLp 2 (ℝ × E)) := (R : Set (WithLp 2 (ℝ × E))) ∩ Metric.sphere 0 1
  obtain ⟨x₀, hx₀⟩ := DFunLike.ne_iff.mp hA
  have hx₀_norm : ‖A x₀‖ ≠ 0 := norm_ne_zero_iff.mpr hx₀
  have hS_ne : S.Nonempty := by
    refine ⟨‖A x₀‖⁻¹ • A x₀, R.smul_mem ‖A x₀‖⁻¹ (LinearMap.mem_range_self _ x₀), ?_⟩
    rw [Metric.mem_sphere, dist_zero_right, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ hx₀_norm]
  have hS_compact : IsCompact S :=
    (isCompact_sphere (0 : WithLp 2 (ℝ × E)) 1).inter_left R.isClosed_of_finiteDimensional
  let f : WithLp 2 (ℝ × E) → ℝ :=
    fun y ↦ Metric.infDist y (ProperCone.secondOrderCone E : Set (WithLp 2 (ℝ × E)))
  have hf_cont : Continuous f := Metric.continuous_infDist_pt _
  obtain ⟨y₀, hy₀S, hy₀_min⟩ := hS_compact.exists_isMinOn hS_ne hf_cont.continuousOn
  have hy₀_pos : 0 < f y₀ := by
    refine lt_of_le_of_ne Metric.infDist_nonneg fun h0 ↦ ?_
    have hnorm0 : ‖y₀ - (ProperCone.secondOrderCone E).proj y₀‖ = 0 :=
      (infDist_secondOrderCone_eq_norm_sub_proj y₀).symm.trans h0.symm
    have hy₀_eq : y₀ = (ProperCone.secondOrderCone E).proj y₀ :=
      sub_eq_zero.mp (norm_eq_zero.mp hnorm0)
    have hy₀_inter : y₀ ∈ (R : Set (WithLp 2 (ℝ × E))) ∩
        (ProperCone.secondOrderCone E : Set (WithLp 2 (ℝ × E))) :=
      ⟨hy₀S.1, hy₀_eq ▸ ProperCone.proj_mem _ _⟩
    rw [hzero, Set.mem_singleton_iff] at hy₀_inter
    have h1 : ‖y₀‖ = 1 := by simpa using hy₀S.2
    rw [hy₀_inter, norm_zero] at h1
    exact zero_ne_one h1
  refine ⟨f y₀, hy₀_pos, fun y hyR ↦ ?_⟩
  by_cases hy0 : y = 0
  · rw [hy0, norm_zero, mul_zero]
    exact Metric.infDist_nonneg
  · have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
    have huS : ‖y‖⁻¹ • y ∈ S := by
      refine ⟨R.smul_mem ‖y‖⁻¹ hyR, ?_⟩
      rw [Metric.mem_sphere, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hy_pos.le), inv_mul_cancel₀ hy_pos.ne']
    refine (Metric.le_infDist ⟨0, (ProperCone.secondOrderCone E).zero_mem⟩).mpr fun q hq ↦ ?_
    have hq' : ‖y‖⁻¹ • q ∈ ProperCone.secondOrderCone E :=
      (ProperCone.secondOrderCone E).smul_mem hq (inv_nonneg.mpr hy_pos.le)
    have h1 : f y₀ ≤ dist (‖y‖⁻¹ • y) (‖y‖⁻¹ • q) :=
      (hy₀_min huS).trans (Metric.infDist_le_dist_of_mem hq')
    rw [dist_eq_norm, ← smul_sub, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hy_pos.le), ← dist_eq_norm] at h1
    calc f y₀ * ‖y‖ ≤ (‖y‖⁻¹ * dist y q) * ‖y‖ :=
          mul_le_mul_of_nonneg_right h1 hy_pos.le
      _ = dist y q := by field_simp [hy_pos.ne']

private lemma socMSCQ_affine_of_zero_of_range_inter_eq_zero
    {X E : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {A : X →L[ℝ] WithLp 2 (ℝ × E)} {b : WithLp 2 (ℝ × E)} {xBar : X}
    (hx : xBar ∈ socFeasibleSet fun x ↦ A x + b)
    (h0 : A xBar + b = 0)
    (hzero : (LinearMap.range A.toLinearMap : Set (WithLp 2 (ℝ × E))) ∩
      (ProperCone.secondOrderCone E : Set (WithLp 2 (ℝ × E))) = {0}) :
    socMSCQ (fun x ↦ A x + b) xBar := by
  let g : X → WithLp 2 (ℝ × E) := fun x ↦ A x + b
  have hgx : ∀ x : X, g x = A (x - xBar) := fun x ↦ by
    have hb : b = -A xBar := eq_neg_of_add_eq_zero_right h0
    dsimp [g]
    rw [hb, map_sub]
    abel
  by_cases hA : A = 0
  · refine socMSCQ_iff.mpr ⟨hx, 1, zero_lt_one, 1, zero_lt_one, fun x _ ↦ ?_⟩
    have hx_feas : x ∈ socFeasibleSet g := by
      rw [mem_socFeasibleSet_iff, hgx x, hA, zero_apply]
      exact (ProperCone.secondOrderCone E).zero_mem
    rw [Metric.infDist_zero_of_mem hx_feas]
    exact mul_nonneg zero_le_one Metric.infDist_nonneg
  · obtain ⟨η, hη_pos, hη_lb⟩ := exists_pos_cone_dist_lb_of_range_inter_eq_zero hA hzero
    let K : Submodule ℝ X := LinearMap.ker A.toLinearMap
    let R : Submodule ℝ (WithLp 2 (ℝ × E)) := LinearMap.range A.toLinearMap
    let hLin : Kᗮ →ₗ[ℝ] R :=
      { toFun := fun v ↦ ⟨A v.1, LinearMap.mem_range_self A.toLinearMap v.1⟩
        map_add' := fun u v ↦ Subtype.ext (A.map_add u.1 v.1)
        map_smul' := fun c v ↦ Subtype.ext (A.map_smul c v.1) }
    have hbij : Function.Bijective hLin := by
      refine ⟨?_, fun y ↦ ?_⟩
      · rw [← LinearMap.ker_eq_bot, eq_bot_iff]
        intro v hv
        rw [LinearMap.mem_ker] at hv
        have hAv : A v.1 = 0 := congrArg Subtype.val hv
        have hvK : v.1 ∈ K := hAv
        have hv0 : ⟪v.1, v.1⟫_ℝ = 0 := (Submodule.mem_orthogonal' K v.1).mp v.2 v.1 hvK
        exact Subtype.ext (inner_self_eq_zero.mp hv0)
      · obtain ⟨x, hx_eq⟩ := y.2
        change A x = y.1 at hx_eq
        let k : X := K.starProjection x
        have hkK : k ∈ K := Submodule.starProjection_apply_mem K x
        have hv_orth : x - k ∈ Kᗮ := Submodule.sub_starProjection_mem_orthogonal x
        refine ⟨⟨x - k, hv_orth⟩, Subtype.ext ?_⟩
        have hAk : A k = 0 := hkK
        change A (x - k) = y.1
        rw [map_sub, hx_eq, hAk, sub_zero]
    let e : Kᗮ ≃ₗ[ℝ] R := LinearEquiv.ofBijective hLin hbij
    let eInv : R →L[ℝ] Kᗮ := e.symm.toLinearMap.toContinuousLinearMap
    let M : ℝ := ‖eInv‖ + 1
    have hM_pos : 0 < M := by positivity
    refine socMSCQ_iff.mpr ⟨hx, M / η, div_pos hM_pos hη_pos, 1, zero_lt_one, fun x _ ↦ ?_⟩
    let k : X := K.starProjection (x - xBar)
    let v : X := (x - xBar) - k
    have hkK : k ∈ K := Submodule.starProjection_apply_mem K (x - xBar)
    have hv_orth : v ∈ Kᗮ := Submodule.sub_starProjection_mem_orthogonal (x - xBar)
    have hAk : A k = 0 := hkK
    have hxΩ_feas : xBar + k ∈ socFeasibleSet g := by
      rw [mem_socFeasibleSet_iff, hgx (xBar + k), add_sub_cancel_left, hAk]
      exact (ProperCone.secondOrderCone E).zero_mem
    have hAv_eq : A v = g x := by
      rw [hgx x]
      dsimp [v]
      rw [map_sub, hAk, sub_zero]
    let z : R := e ⟨v, hv_orth⟩
    have hz_val : (z : WithLp 2 (ℝ × E)) = g x := hAv_eq
    have hv_norm : ‖v‖ ≤ M * ‖g x‖ := by
      have hsymm : eInv z = ⟨v, hv_orth⟩ := e.symm_apply_apply ⟨v, hv_orth⟩
      have h1 : ‖(⟨v, hv_orth⟩ : Kᗮ)‖ ≤ ‖eInv‖ * ‖z‖ := by
        rw [← hsymm]
        exact eInv.le_opNorm z
      calc ‖v‖ = ‖(⟨v, hv_orth⟩ : Kᗮ)‖ := rfl
        _ ≤ ‖eInv‖ * ‖z‖ := h1
        _ ≤ M * ‖z‖ := mul_le_mul_of_nonneg_right (by dsimp [M]; linarith) (norm_nonneg z)
        _ = M * ‖g x‖ := by rw [← hz_val]; rfl
    have hgx_range : g x ∈ R := hz_val ▸ z.2
    have hdist_cone : η * ‖g x‖ ≤
        Metric.infDist (g x) (ProperCone.secondOrderCone E : Set (WithLp 2 (ℝ × E))) :=
      hη_lb (g x) hgx_range
    have hdist_x : Metric.infDist x (socFeasibleSet g) ≤ ‖v‖ := by
      refine (Metric.infDist_le_dist_of_mem hxΩ_feas).trans ?_
      rw [dist_eq_norm]
      have hsub : x - (xBar + k) = v := by dsimp [v]; abel
      rw [hsub]
    calc Metric.infDist x (socFeasibleSet g)
        ≤ M * ‖g x‖ := hdist_x.trans hv_norm
      _ = (M / η) * (η * ‖g x‖) := by field_simp [hη_pos.ne']
      _ ≤ (M / η) *
          Metric.infDist (g x) (ProperCone.secondOrderCone E : Set (WithLp 2 (ℝ × E))) :=
        mul_le_mul_of_nonneg_left hdist_cone (div_pos hM_pos hη_pos).le

private lemma socMSCQ_affine_of_zero_of_range_eq_span_boundary
    {X E : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {A : X →L[ℝ] WithLp 2 (ℝ × E)} {b : WithLp 2 (ℝ × E)} {xBar : X}
    (hx : xBar ∈ socFeasibleSet fun x ↦ A x + b)
    (h0 : A xBar + b = 0) {v : WithLp 2 (ℝ × E)} (hv_bd : v ∈ socNonzeroBoundary E)
    (hspan : LinearMap.range A.toLinearMap = Submodule.span ℝ {v}) :
    socMSCQ (fun x ↦ A x + b) xBar := by
  let g : X → WithLp 2 (ℝ × E) := fun x ↦ A x + b
  have hv_ne : v ≠ 0 := (mem_socNonzeroBoundary_iff.mp hv_bd).1
  have hv_norm_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
  have hv_sq_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos hv_norm_pos
  let α : X →L[ℝ] ℝ := (‖v‖ ^ 2)⁻¹ • (innerSL ℝ v).comp A
  have hA_eq : ∀ x : X, A x = α x • v := fun x ↦ by
    have hmem : A x ∈ Submodule.span ℝ {v} := hspan ▸ LinearMap.mem_range_self A.toLinearMap x
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
    dsimp [α]
    rw [smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
      ← hc, inner_smul_right, real_inner_self_eq_norm_sq, smul_eq_mul]
    congr 1
    field_simp [hv_sq_pos.ne']
  have hα_ne : α ≠ 0 := by
    have hv_range : v ∈ LinearMap.range A.toLinearMap :=
      hspan.symm ▸ Submodule.mem_span_singleton_self v
    obtain ⟨d₀, hd₀⟩ := hv_range
    change A d₀ = v at hd₀
    intro hα0
    have h := hA_eq d₀
    rw [hd₀, hα0, zero_apply, zero_smul] at h
    exact hv_ne h
  let a : X := (InnerProductSpace.toDual ℝ X).symm α
  have ha_ne : a ≠ 0 := by
    intro ha0
    apply hα_ne
    simpa [a] using congrArg (InnerProductSpace.toDual ℝ X) ha0
  have ha_norm_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha_ne
  have ha_sq_pos : 0 < ‖a‖ ^ 2 := sq_pos_of_pos ha_norm_pos
  let t : X → ℝ := fun x ↦ ⟪a, x - xBar⟫_ℝ
  have hgx_eq : ∀ x : X, g x = t x • v := fun x ↦ by
    have hb : b = -A xBar := eq_neg_of_add_eq_zero_right h0
    have hsub : g x = A (x - xBar) := by
      dsimp [g]
      rw [hb, map_sub]
      abel
    rw [hsub, hA_eq (x - xBar)]
    congr 1
    exact (InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (x := x - xBar)).symm
  have hfeas_of_nonneg : ∀ y : X, 0 ≤ t y → y ∈ socFeasibleSet g := fun y hty ↦ by
    rw [mem_socFeasibleSet_iff, hgx_eq y]
    exact (ProperCone.secondOrderCone E).smul_mem (socNonzeroBoundary_subset hv_bd) hty
  let κ : ℝ := (‖a‖ * ‖v‖)⁻¹
  have hκ_pos : 0 < κ := inv_pos.mpr (mul_pos ha_norm_pos hv_norm_pos)
  refine socMSCQ_iff.mpr ⟨hx, κ, hκ_pos, 1, zero_lt_one, fun x _ ↦ ?_⟩
  rcases le_or_gt 0 (t x) with htx | htx
  · rw [Metric.infDist_zero_of_mem (hfeas_of_nonneg x htx)]
    exact mul_nonneg hκ_pos.le Metric.infDist_nonneg
  · let p : X := x - (t x / ‖a‖ ^ 2) • a
    have htp : t p = 0 := by
      dsimp [t, p]
      rw [sub_right_comm, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq,
        div_mul_cancel₀ _ ha_sq_pos.ne', sub_self]
    have hp_feas : p ∈ socFeasibleSet g := hfeas_of_nonneg p htp.ge
    have hdist_x : Metric.infDist x (socFeasibleSet g) ≤ |t x| / ‖a‖ := by
      refine (Metric.infDist_le_dist_of_mem hp_feas).trans ?_
      have hxp : x - p = (t x / ‖a‖ ^ 2) • a := by dsimp [p]; abel
      rw [dist_eq_norm, hxp, norm_smul, Real.norm_eq_abs, abs_div,
        abs_of_pos ha_sq_pos]
      exact le_of_eq (by field_simp [ha_norm_pos.ne'])
    have hneg_mem : -g x ∈ ProperCone.secondOrderCone E := by
      rw [hgx_eq x, ← neg_smul]
      exact (ProperCone.secondOrderCone E).smul_mem (socNonzeroBoundary_subset hv_bd)
        (neg_nonneg.mpr htx.le)
    have hdist_gx :
        Metric.infDist (g x) (ProperCone.secondOrderCone E : Set (WithLp 2 (ℝ × E))) =
          |t x| * ‖v‖ := by
      rw [infDist_secondOrderCone_of_neg_mem hneg_mem, hgx_eq x, norm_smul, Real.norm_eq_abs]
    rw [hdist_gx]
    refine hdist_x.trans (le_of_eq ?_)
    dsimp [κ]
    field_simp [ha_norm_pos.ne', hv_norm_pos.ne']

end ForwardHelpers

/-! ### 2. Private Helper for MSCQ $\implies$ CRCQ -/

section ConverseHelpers

private lemma eigenMin_eventually_zero_of_socMSCQ_boundary_degenerate
    {X E : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {A : X →L[ℝ] WithLp 2 (ℝ × E)} {b : WithLp 2 (ℝ × E)} {xBar : X}
    (hmscq : socMSCQ (fun x ↦ A x + b) xBar)
    (hbd : A xBar + b ∈ socNonzeroBoundary E)
    (hnd : ¬ socNonDegenerate (fun x ↦ A x + b) xBar) :
    ∃ V ∈ 𝓝 xBar, ∀ x ∈ V, ProperCone.socEigenMin (A x + b) = 0 := by
  let g : X → WithLp 2 (ℝ × E) := fun x ↦ A x + b
  let Ω : Set X := socFeasibleSet g
  have hx : xBar ∈ Ω := (socMSCQ_iff.mp hmscq).1
  have hg_diff : DifferentiableAt ℝ g xBar := A.differentiableAt.add_const b
  have hfd0 : fderiv ℝ (fun x ↦ ProperCone.socEigenMin (g x)) xBar = 0 := by
    by_contra hne
    exact hnd ((socNonDegenerate_boundary_iff hg_diff hbd).mpr hne)
  set r₀ : ℝ := (g xBar).fst with hr₀_def
  have hr₀_pos : 0 < r₀ := fst_pos_of_mem_socNonzeroBoundary hbd
  have hy_snd : (g xBar).snd ≠ 0 := snd_ne_zero_of_mem_socNonzeroBoundary hbd
  have hy_norm : ‖(g xBar).snd‖ = r₀ := (mem_socNonzeroBoundary_iff.mp hbd).2
  have hadj_ref : A.adjoint (socReflected (g xBar)) = 0 := by
    have hcomp : (fderiv ℝ (ProperCone.socEigenMin (E := E)) (g xBar)).comp A = 0 := by
      rwa [← fderiv_socEigenMin_affine hy_snd]
    have hadj1 := congrArg (fun L : X →L[ℝ] ℝ ↦ L.adjoint 1) hcomp
    rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.comp_apply,
      fderiv_socEigenMin_adjoint_one_of_mem_socNonzeroBoundary hbd, ← hr₀_def, map_smul,
      map_zero, zero_apply] at hadj1
    have hinv_ne : -r₀⁻¹ ≠ 0 := neg_ne_zero.mpr (inv_ne_zero hr₀_pos.ne')
    exact (smul_eq_zero.mp hadj1).resolve_left hinv_ne
  have hH_zero : socNormalConeImage g xBar = {0} := by
    rw [socNormalConeImage_def, ((A.hasFDerivAt (x := xBar)).add_const b).fderiv,
      innerLimitingNormalCone_secondOrderCone_boundary hbd]
    ext z
    simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    refine ⟨?_, fun hz ↦ ⟨0, ⟨0, le_rfl, (zero_smul _ _).symm⟩, by rw [map_zero, hz]⟩⟩
    rintro ⟨w, ⟨t, _, rfl⟩, rfl⟩
    rw [map_smul, hadj_ref, smul_zero]
  have hN_zero : VariationalAnalysis.innerLimitingNormalCone Ω xBar = {0} :=
    (innerLimitingNormalCone_socFeasibleSet_eq_of_socMSCQ hmscq).trans hH_zero
  have hxBar_int : xBar ∈ interior Ω :=
    mem_interior_of_innerLimitingNormalCone_eq_singleton_zero
      (convex_socFeasibleSet_affine A b) hx hN_zero
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hxBar_int)
  set u : E := r₀⁻¹ • (g xBar).snd with hu_def
  have hu_norm : ‖u‖ = 1 := by
    rw [hu_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr₀_pos.le), hy_norm,
      inv_mul_cancel₀ hr₀_pos.ne']
  have hgsnd_eq : (g xBar).snd = r₀ • u := by
    rw [hu_def, smul_inv_smul₀ hr₀_pos.ne' (g xBar).snd]
  have hAfst_eq : ∀ d : X, (A d).fst = ⟪u, (A d).snd⟫_ℝ := fun d ↦ by
    have h0 : ⟪socReflected (g xBar), A d⟫_ℝ = 0 := by
      rw [← ContinuousLinearMap.adjoint_inner_left, hadj_ref, inner_zero_left]
    simp only [WithLp.prod_inner_apply, WithLp.ofLp_fst, WithLp.ofLp_snd, socReflected_fst,
      socReflected_snd, RCLike.inner_apply, RCLike.conj_to_real] at h0
    rw [← hr₀_def, hgsnd_eq, inner_smul_left, RCLike.conj_to_real] at h0
    have hmul : r₀ * ((A d).fst - ⟪u, (A d).snd⟫_ℝ) = 0 := by linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hr₀_pos.ne')
  have hAsnd_eq : ∀ d : X, (A d).snd = (A d).fst • u := fun d ↦ by
    set t : ℝ := δ / (2 * (‖d‖ + 1)) with ht_def
    have ht_pos : 0 < t := div_pos hδ_pos (by positivity)
    have hmem_ball : xBar + t • d ∈ Metric.ball xBar δ := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg ht_pos.le]
      have h1 : t * ‖d‖ ≤ t * (‖d‖ + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) ht_pos.le
      have h2 : t * (‖d‖ + 1) = δ / 2 := by
        rw [ht_def]
        field_simp [(by positivity : ‖d‖ + 1 ≠ 0)]
      linarith
    have hmem_Q : g (xBar + t • d) ∈ ProperCone.secondOrderCone E :=
      mem_socFeasibleSet_iff.mp (hball hmem_ball)
    have hg_step : g (xBar + t • d) = g xBar + t • A d := by
      dsimp [g]
      rw [map_add, map_smul]
      abel
    rw [hg_step, ProperCone.mem_secondOrderCone_iff] at hmem_Q
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hmem_Q 2
    rw [WithLp.add_snd, WithLp.smul_snd, WithLp.add_fst, WithLp.smul_fst, smul_eq_mul,
      ← hr₀_def, hgsnd_eq, norm_add_sq_real, norm_smul r₀ u, norm_smul t (A d).snd,
      Real.norm_of_nonneg hr₀_pos.le, Real.norm_of_nonneg ht_pos.le, hu_norm, mul_one,
      inner_smul_left, inner_smul_right, RCLike.conj_to_real, hAfst_eq d] at hsq
    have ht_sq_le : t ^ 2 * ‖(A d).snd‖ ^ 2 ≤ t ^ 2 * ⟪u, (A d).snd⟫_ℝ ^ 2 := by nlinarith
    have hnorm_sq_le : ‖(A d).snd‖ ^ 2 ≤ ⟪u, (A d).snd⟫_ℝ ^ 2 :=
      le_of_mul_le_mul_left ht_sq_le (sq_pos_of_pos ht_pos)
    have hdiff_sq : ‖(A d).snd - ⟪u, (A d).snd⟫_ℝ • u‖ ^ 2 ≤ 0 := by
      rw [norm_sub_sq_real, norm_smul ⟪u, (A d).snd⟫_ℝ u, Real.norm_eq_abs, mul_pow, sq_abs,
        hu_norm, one_pow, mul_one, inner_smul_right, real_inner_comm u (A d).snd]
      nlinarith
    have hdiff0 : ‖(A d).snd - ⟪u, (A d).snd⟫_ℝ • u‖ = 0 :=
      sq_eq_zero_iff.mp (le_antisymm hdiff_sq (sq_nonneg _))
    rw [hAfst_eq d]
    exact sub_eq_zero.mp (norm_eq_zero.mp hdiff0)
  let V : Set X := {x | 0 < (g x).fst}
  have hV_open : IsOpen V :=
    isOpen_lt continuous_const
      ((WithLp.fstL 2 ℝ ℝ E).continuous.comp (A.continuous.add continuous_const))
  refine ⟨V, hV_open.mem_nhds hr₀_pos, fun x hxV ↦ ?_⟩
  have hgx_decomp : g x = g xBar + A (x - xBar) := by
    dsimp [g]
    rw [map_sub]
    abel
  have hgsnd_x : (g x).snd = (g x).fst • u := by
    rw [hgx_decomp, WithLp.add_snd, WithLp.add_fst, ← hr₀_def, hgsnd_eq, hAsnd_eq (x - xBar),
      ← add_smul]
  rw [ProperCone.socEigenMin_apply, hgsnd_x, norm_smul, Real.norm_of_nonneg (le_of_lt hxV),
    hu_norm, mul_one, sub_self]

end ConverseHelpers

/-! ### 3. Main Equivalence and Variational Corollaries -/

section MainTheorem

/-- For an affine second-order cone constraint $g(x) = A x + b \in \mathcal{Q}(E)$ in finite
dimensions, CRCQ at a feasible point `xBar` implies MSCQ at `xBar`. -/
theorem socHasCRCQ.socMSCQ_affine
    {X E : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {A : X →L[ℝ] WithLp 2 (ℝ × E)} {b : WithLp 2 (ℝ × E)} {xBar : X}
    (hcrcq : socHasCRCQ (fun x ↦ A x + b) xBar)
    (hx : xBar ∈ socFeasibleSet fun x ↦ A x + b) :
    socMSCQ (fun x ↦ A x + b) xBar := by
  rcases (socHasCRCQ_affine_iff hx).mp hcrcq with
    hint | ⟨_, hnd⟩ | ⟨_, hvan⟩ | ⟨h0, hne⟩ | ⟨h0, hzero⟩ | ⟨h0, v, hv_bd, hspan⟩
  · exact socRCQ_affine_imp_socMSCQ hx
      ((socNonDegenerate_of_mem_interior (fun x ↦ A x + b) hint).socRCQ hx
        (A.differentiableAt.add_const b))
  · exact socRCQ_affine_imp_socMSCQ hx (hnd.socRCQ hx (A.differentiableAt.add_const b))
  · exact socMSCQ_affine_of_eigenMin_eventually_zero hx hvan
  · exact socMSCQ_affine_of_zero_of_range_inter_interior hx h0 hne
  · exact socMSCQ_affine_of_zero_of_range_inter_eq_zero hx h0 hzero
  · exact socMSCQ_affine_of_zero_of_range_eq_span_boundary hx h0 hv_bd hspan

/-- For an affine second-order cone constraint $g(x) = A x + b \in \mathcal{Q}(E)$ in finite
dimensions, MSCQ at `xBar` implies CRCQ at `xBar`. -/
theorem socMSCQ.socHasCRCQ_affine
    {X E : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {A : X →L[ℝ] WithLp 2 (ℝ × E)} {b : WithLp 2 (ℝ × E)} {xBar : X}
    (hmscq : socMSCQ (fun x ↦ A x + b) xBar) :
    socHasCRCQ (fun x ↦ A x + b) xBar := by
  have hx : xBar ∈ socFeasibleSet fun x ↦ A x + b := (socMSCQ_iff.mp hmscq).1
  rcases mem_secondOrderCone_trichotomy (mem_socFeasibleSet_iff.mp hx) with h0 | hint | hbd
  · refine socHasCRCQ_iff.mpr ⟨(socHasFCR_affine_iff hx).mpr (Or.inl h0), ?_⟩
    rw [← innerLimitingNormalCone_socFeasibleSet_eq_of_socMSCQ hmscq]
    exact VariationalAnalysis.isClosed_innerLimitingNormalCone _ xBar
  · exact (socHasCRCQ_affine_iff hx).mpr (Or.inl hint)
  · by_cases hnd : socNonDegenerate (fun x ↦ A x + b) xBar
    · exact (socHasCRCQ_affine_iff hx).mpr (Or.inr (Or.inl ⟨hbd, hnd⟩))
    · exact (socHasCRCQ_affine_iff hx).mpr (Or.inr (Or.inr (Or.inl
        ⟨hbd, eigenMin_eventually_zero_of_socMSCQ_boundary_degenerate hmscq hbd hnd⟩)))

/-- At any feasible point `xBar` of an affine second-order cone constraint
$g(x) = A x + b \in \mathcal{Q}(E)$ in finite dimensions, the constant rank constraint
qualification (CRCQ) holds if and only if the metric subregularity constraint qualification (MSCQ)
holds. -/
theorem socHasCRCQ_affine_iff_socMSCQ
    {X E : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {A : X →L[ℝ] WithLp 2 (ℝ × E)} {b : WithLp 2 (ℝ × E)} {xBar : X}
    (hx : xBar ∈ socFeasibleSet fun x ↦ A x + b) :
    socHasCRCQ (fun x ↦ A x + b) xBar ↔ socMSCQ (fun x ↦ A x + b) xBar :=
  ⟨fun h ↦ h.socMSCQ_affine hx, fun h ↦ h.socHasCRCQ_affine⟩

/-- Unconditional equivalence between CRCQ and MSCQ for an affine second-order cone constraint
$g(x) = A x + b \in \mathcal{Q}(E)$ at any point `xBar` (feasible or infeasible). -/
theorem socHasCRCQ_affine_iff_socMSCQ_unconditional
    {X E : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {A : X →L[ℝ] WithLp 2 (ℝ × E)} {b : WithLp 2 (ℝ × E)} {xBar : X} :
    socHasCRCQ (fun x ↦ A x + b) xBar ↔ socMSCQ (fun x ↦ A x + b) xBar := by
  by_cases hx : xBar ∈ socFeasibleSet fun x ↦ A x + b
  · exact socHasCRCQ_affine_iff_socMSCQ hx
  · exact ⟨fun hcrcq ↦ absurd (socHasCRCQ_iff.mp hcrcq).1 (socHasFCR_of_notMem hx),
      fun hmscq ↦ absurd (socMSCQ_iff.mp hmscq).1 hx⟩

/-- Under `socHasCRCQ` for an affine second-order cone constraint $g(x) = A x + b$, the Bouligand
tangent cone to the feasible set at `xBar` equals the linearized tangent cone
$L_\Omega(\bar x)$. -/
theorem posTangentConeAt_socFeasibleSet_eq_of_socHasCRCQ_affine
    {X E : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {A : X →L[ℝ] WithLp 2 (ℝ × E)} {b : WithLp 2 (ℝ × E)} {xBar : X}
    (hcrcq : socHasCRCQ (fun x ↦ A x + b) xBar) :
    posTangentConeAt (socFeasibleSet fun x ↦ A x + b) xBar =
      socLinearizedCone (fun x ↦ A x + b) xBar :=
  posTangentConeAt_socFeasibleSet_eq_of_socMSCQ
    (socHasCRCQ_affine_iff_socMSCQ_unconditional.mp hcrcq)

/-- Under `socHasCRCQ` for an affine second-order cone constraint $g(x) = A x + b$, the limiting
normal cone to the feasible set at `xBar` equals the normal-cone image
$H(\bar x) = A^* [N_{\mathcal{Q}(E)}(g(\bar x))]$. -/
theorem innerLimitingNormalCone_socFeasibleSet_eq_of_socHasCRCQ_affine
    {X E : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {A : X →L[ℝ] WithLp 2 (ℝ × E)} {b : WithLp 2 (ℝ × E)} {xBar : X}
    (hcrcq : socHasCRCQ (fun x ↦ A x + b) xBar) :
    VariationalAnalysis.innerLimitingNormalCone (socFeasibleSet fun x ↦ A x + b) xBar =
      socNormalConeImage (fun x ↦ A x + b) xBar :=
  innerLimitingNormalCone_socFeasibleSet_eq_of_socMSCQ
    (socHasCRCQ_affine_iff_socMSCQ_unconditional.mp hcrcq)

/-- Under `socHasFCR` for an affine second-order cone constraint $g(x) = A x + b$, the Bouligand
tangent cone to the feasible set at `xBar` equals the linearized tangent cone
$L_\Omega(\bar x)$ (even when $H(\bar x)$ is not closed). -/
theorem posTangentConeAt_socFeasibleSet_eq_of_socHasFCR_affine
    {X E : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {A : X →L[ℝ] WithLp 2 (ℝ × E)} {b : WithLp 2 (ℝ × E)} {xBar : X}
    (hfcr : socHasFCR (fun x ↦ A x + b) xBar) :
    posTangentConeAt (socFeasibleSet fun x ↦ A x + b) xBar =
      socLinearizedCone (fun x ↦ A x + b) xBar := by
  have hx : xBar ∈ socFeasibleSet fun x ↦ A x + b := by
    by_contra hnot
    exact socHasFCR_of_notMem hnot hfcr
  rcases (socHasFCR_affine_iff hx).mp hfcr with h0 | hint | ⟨hbd, hnd⟩ | ⟨hbd, hvan⟩
  · let C : Set X := {d | A d ∈ ProperCone.secondOrderCone E}
    have hC_closed : IsClosed C := (ProperCone.secondOrderCone E).isClosed.preimage A.continuous
    have hC_cone : ∀ c : ℝ, 0 ≤ c → ∀ d ∈ C, c • d ∈ C := fun c hc d hd ↦ by
      change A (c • d) ∈ ProperCone.secondOrderCone E
      rw [map_smul]
      exact (ProperCone.secondOrderCone E).smul_mem hd hc
    have hΩ_eq : socFeasibleSet (fun x ↦ A x + b) = (xBar + ·) '' C := by
      have hb : b = -A xBar := eq_neg_of_add_eq_zero_right h0
      ext x
      simp only [mem_socFeasibleSet_iff, Set.mem_image]
      refine ⟨fun hxQ ↦ ⟨x - xBar, ?_, add_sub_cancel xBar x⟩, ?_⟩
      · change A (x - xBar) ∈ ProperCone.secondOrderCone E
        rwa [map_sub, ← neg_eq_iff_eq_neg.mpr hb, sub_neg_eq_add]
      · rintro ⟨d, hd, rfl⟩
        rwa [map_add, hb, add_right_comm, add_neg_cancel, zero_add]
    have hfg : fderiv ℝ (fun x ↦ A x + b) xBar = A :=
      ((A.hasFDerivAt (x := xBar)).add_const b).fderiv
    rw [hΩ_eq, VariationalAnalysis.posTangentConeAt_cone_eq hC_closed hC_cone xBar,
      socLinearizedCone_zero (g := fun x ↦ A x + b) h0, hfg]
  · exact posTangentConeAt_socFeasibleSet_eq_of_socHasCRCQ_affine
      ((socHasCRCQ_affine_iff hx).mpr (Or.inl hint))
  · exact posTangentConeAt_socFeasibleSet_eq_of_socHasCRCQ_affine
      ((socHasCRCQ_affine_iff hx).mpr (Or.inr (Or.inl ⟨hbd, hnd⟩)))
  · exact posTangentConeAt_socFeasibleSet_eq_of_socHasCRCQ_affine
      ((socHasCRCQ_affine_iff hx).mpr (Or.inr (Or.inr (Or.inl ⟨hbd, hvan⟩))))

end MainTheorem

/-! ### 4. Intended-Domain Benchmarks -/

section Benchmarks

/-- Continuous linear map $A : \mathbb{R}^3 \to \mathbb{R} \times \mathbb{R}^2$ sending
$(x_1, x_2, x_3) \mapsto (x_1, (x_1, 0))$, witnessing the degenerate nonzero-boundary vanishing
regime when shifted by $(1, (1, 0))$. -/
noncomputable def degBoundaryMap :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 (x 0, !₂[x 0, 0])
      map_add' := fun x y ↦
        (WithLp.equiv 2 (ℝ × EuclideanSpace ℝ (Fin 2))).injective
          (Prod.ext rfl (by ext i; fin_cases i <;> simp))
      map_smul' := fun c x ↦
        (WithLp.equiv 2 (ℝ × EuclideanSpace ℝ (Fin 2))).injective
          (Prod.ext rfl (by ext i; fin_cases i <;> simp)) }

lemma degBoundaryMap_def (x : EuclideanSpace ℝ (Fin 3)) :
    degBoundaryMap x = WithLp.toLp 2 (x 0, !₂[x 0, 0]) := rfl

@[simp, grind =] lemma degBoundaryMap_apply (x : EuclideanSpace ℝ (Fin 3)) :
    degBoundaryMap x = WithLp.toLp 2 (x 0, !₂[x 0, 0]) := rfl

private lemma norm_fin_two_first (a : ℝ) :
    ‖(!₂[a, 0] : EuclideanSpace ℝ (Fin 2))‖ = |a| := by
  rw [← Real.sqrt_sq (norm_nonneg _), PiLp.norm_sq_eq_of_L2]
  simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]

/-- For $g(x) = (x_1 + 1, (x_1 + 1, 0))$ on $\mathbb{R}^3$ at $\bar x = 0$, $\bar x$ is feasible
with $g(\bar x) \in \mathrm{bd}^+(\mathcal{Q}_3)$, nondegeneracy fails at $\bar x$, yet both CRCQ
and MSCQ hold at $\bar x$. -/
theorem degBoundaryMap_benchmark :
    let b : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)) := WithLp.toLp 2 (1, !₂[1, 0])
    let g : EuclideanSpace ℝ (Fin 3) → WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)) :=
      fun x ↦ degBoundaryMap x + b
    let xBar : EuclideanSpace ℝ (Fin 3) := 0
    xBar ∈ socFeasibleSet g ∧
      g xBar ∈ socNonzeroBoundary (EuclideanSpace ℝ (Fin 2)) ∧
      ¬ socNonDegenerate g xBar ∧
      socHasCRCQ g xBar ∧
      socMSCQ g xBar := by
  intro b g xBar
  have hgxBar : g xBar = b := by
    change degBoundaryMap 0 + b = b
    rw [map_zero, zero_add]
  have hfeas : xBar ∈ socFeasibleSet g := by
    rw [mem_socFeasibleSet_iff, hgxBar, ProperCone.mem_secondOrderCone_iff]
    simp [b, norm_fin_two_first]
  have hbd : g xBar ∈ socNonzeroBoundary (EuclideanSpace ℝ (Fin 2)) := by
    rw [mem_socNonzeroBoundary_iff, hgxBar]
    refine ⟨?_, ?_⟩
    · intro h0
      have hf := congrArg (fun w : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)) ↦ w.fst) h0
      simp [b] at hf
    · simp [b, norm_fin_two_first]
  let V : Set (EuclideanSpace ℝ (Fin 3)) := {x | -1 < x 0}
  have hV_open : IsOpen V := isOpen_lt continuous_const (EuclideanSpace.proj 0).continuous
  have hxBar_V : xBar ∈ V := by simp [V, xBar]
  have hV_nhds : V ∈ 𝓝 xBar := hV_open.mem_nhds hxBar_V
  have hvan : ∀ x ∈ V, ProperCone.socEigenMin (g x) = 0 := fun x hxV ↦ by
    have hpos : 0 < x 0 + 1 := by
      change -1 < x 0 at hxV
      linarith
    have hsnd : (g x).snd = !₂[x 0 + 1, 0] := by
      ext i
      fin_cases i <;> simp [g, b]
    have hfst : (g x).fst = x 0 + 1 := by simp [g, b]
    rw [ProperCone.socEigenMin_apply, hfst, hsnd, norm_fin_two_first, abs_of_pos hpos, sub_self]
  have hnd : ¬ socNonDegenerate g xBar := by
    rw [socNonDegenerate_boundary_iff (degBoundaryMap.differentiableAt.add_const b) hbd, not_not]
    have hev : (fun x ↦ ProperCone.socEigenMin (g x)) =ᶠ[𝓝 xBar] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hV_nhds] with x hxV
      exact hvan x hxV
    rw [hev.fderiv_eq, fderiv_const_apply]
  have hcrcq : socHasCRCQ g xBar :=
    (socHasCRCQ_affine_iff hfeas).mpr (Or.inr (Or.inr (Or.inl ⟨hbd, V, hV_nhds, hvan⟩)))
  exact ⟨hfeas, hbd, hnd, hcrcq, (socHasCRCQ_affine_iff_socMSCQ hfeas).mp hcrcq⟩

/-- For $g(x) = (x_1, (x_1, x_3))$ on $\mathbb{R}^3$ at $\bar x = (1, 0, 0)$, $\bar x$ is feasible
and both CRCQ and MSCQ fail at $\bar x$. -/
theorem ce1Map_not_socMSCQ :
    let g : EuclideanSpace ℝ (Fin 3) → WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)) :=
      fun x ↦ ce1Map x + 0
    let xBar : EuclideanSpace ℝ (Fin 3) := !₂[1, 0, 0]
    xBar ∈ socFeasibleSet g ∧ ¬ socHasCRCQ g xBar ∧ ¬ socMSCQ g xBar := by
  intro g xBar
  obtain ⟨hfeas, _, _, _, _, hnfcr⟩ := counterexample_ce1
  have hncrcq : ¬ socHasCRCQ g xBar := fun hcrcq ↦ hnfcr (socHasCRCQ_iff.mp hcrcq).1
  exact ⟨hfeas, hncrcq, mt (socHasCRCQ_affine_iff_socMSCQ hfeas).mpr hncrcq⟩

/-- For $g(x) = (x_1, (x_1, x_2))$ on $\mathbb{R}^2$ at $\bar x = 0$, $\bar x$ is feasible and
satisfies the facial constant rank property, yet both CRCQ and MSCQ fail at $\bar x$ due to
non-closedness of $H(0)$. -/
theorem ex1Map_fcr_not_socMSCQ :
    let g : EuclideanSpace ℝ (Fin 2) → WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)) :=
      fun x ↦ ex1Map x + 0
    let xBar : EuclideanSpace ℝ (Fin 2) := 0
    xBar ∈ socFeasibleSet g ∧ socHasFCR g xBar ∧ ¬ socHasCRCQ g xBar ∧ ¬ socMSCQ g xBar := by
  intro g xBar
  obtain ⟨hfeas, hncl⟩ := example_after_cy1610
  have hfcr : socHasFCR g xBar :=
    (socHasFCR_affine_iff hfeas).mpr (Or.inl (by simp))
  have hncrcq : ¬ socHasCRCQ g xBar := fun hcrcq ↦ hncl (socHasCRCQ_iff.mp hcrcq).2
  exact ⟨hfeas, hfcr, hncrcq, mt (socHasCRCQ_affine_iff_socMSCQ hfeas).mpr hncrcq⟩

/-- For $g(x) = (x, (-x, 0))$ on $\mathbb{R}$ at $\bar x = 0$, $\bar x$ is feasible and both CRCQ
and MSCQ hold at $\bar x$, whereas Robinson's constraint qualification fails at $\bar x$. -/
theorem ex4Map_socMSCQ_not_socRCQ :
    let g : EuclideanSpace ℝ (Fin 1) → WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)) :=
      fun x ↦ ex4Map x + 0
    let xBar : EuclideanSpace ℝ (Fin 1) := 0
    xBar ∈ socFeasibleSet g ∧ socHasCRCQ g xBar ∧ socMSCQ g xBar ∧ ¬ socRCQ g xBar := by
  intro g xBar
  obtain ⟨hfeas, hcrcq⟩ := example_after_cy2010
  have hmscq : socMSCQ g xBar := (socHasCRCQ_affine_iff_socMSCQ hfeas).mp hcrcq
  refine ⟨hfeas, hcrcq, hmscq, fun hrcq ↦ ?_⟩
  rw [socRCQ_iff, ((ex4Map.hasFDerivAt (x := xBar)).add_const 0).fderiv,
    mem_interior_iff_mem_nhds] at hrcq
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hrcq
  let w : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)) :=
    WithLp.toLp 2 (r / 2, (0 : EuclideanSpace ℝ (Fin 2)))
  have hw_ball : w ∈ Metric.ball (0 : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2))) r := by
    rw [Metric.mem_ball, dist_zero_right]
    have hsq : ‖w‖ ^ 2 = (r / 2) ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]
      simp [w, Real.norm_eq_abs, abs_of_pos hr]
    have hnorm : ‖w‖ = r / 2 := by
      rw [← Real.sqrt_sq (norm_nonneg w), hsq, Real.sqrt_sq (half_pos hr).le]
    rw [hnorm]
    exact half_lt_self hr
  obtain ⟨x, q, hq, hw_eq⟩ := hball hw_ball
  have hgx0 : g xBar = 0 := by simp [g, xBar]
  rw [hgx0, zero_add] at hw_eq
  have hwfst : w.fst = x 0 - q.fst := by
    simpa [w] using congrArg (fun z : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)) ↦ z.fst) hw_eq
  have hwsnd0 : w.snd 0 = -x 0 - q.snd 0 := by
    simpa [w] using congrArg (fun z : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)) ↦ z.snd 0) hw_eq
  have hsum : w.fst + w.snd 0 = -(q.fst + q.snd 0) := by linarith
  have hq_le : ‖q.snd‖ ≤ q.fst := ProperCone.mem_secondOrderCone_iff.mp hq
  have hq0_le : -q.snd 0 ≤ ‖q.snd‖ := by
    calc -q.snd 0 ≤ |q.snd 0| := neg_le_abs _
      _ = ‖q.snd 0‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖q.snd‖ := PiLp.norm_apply_le q.snd 0
  have hq_nonneg : 0 ≤ q.fst + q.snd 0 := by linarith
  have hw_pos : w.fst + w.snd 0 = r / 2 := by simp [w]
  linarith

end Benchmarks

end Papers.arxiv_2604_00365
