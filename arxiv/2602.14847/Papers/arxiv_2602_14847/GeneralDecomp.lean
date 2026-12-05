module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florian Grundbacher, Tomasz Kobos,
   "John-type decompositions for affinely-optimal positions of convex bodies", arXiv:2602.14847
   (v1), https://arxiv.org/abs/2602.14847. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_14847.Defs

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Papers.arxiv_2602_14847.SubspaceSeparation
import TauCeti.Analysis.Convex.Gauge.Basic

/-!
# General John-Type and Ader-Type Decompositions for Affinely-Optimal Chains

Formalization of the general optimality conditions and affine-transformation equivariance of Ader
decompositions from *John-type decompositions for affinely-optimal positions of convex bodies*
(`arXiv:2602.14847v1`), proved under standard Lean axioms.

## Main declarations
- `thm_generaldecomp_first_order`: first-order variational contact-pair inequality.
- `thm_generaldecomp_ader`: existence of an Ader decomposition with cardinality `≤ (dim E + 1) ^ 2`.
- `thm_generaldecomp`: combined general decomposition theorem.
- `exists_isAderDecompAt_of_isAffinelyOptimal`: existence of an operator realizing `IsAderDecompAt`.
- `isAderDecompAt_image_affineEquiv_iff`: affine-equivariance of `IsAderDecompAt`.
- `lem_aff_decomp`: conjugation law `B ∘ₗ A ∘ₗ B.symm` under `T x = B x + v`.

## Source correspondence
Compiled source (`arXiv:2602.14847v1`),
`John-TypeDecompositionsForAffinely-OptimalPositionsOfConvexBodies.tex`:
- `thm:generaldecomp` (L297–330; proof L632–846): `thm_generaldecomp_first_order`,
  `thm_generaldecomp_ader`, `thm_generaldecomp`, `exists_isAderDecompAt_of_isAffinelyOptimal`.
- `lem:aff_decomp` (L858–871; proof L872–916): `isAderDecompAt_image_affineEquiv_iff`,
  `lem_aff_decomp`.
-/

public section

open Filter InnerProductSpace Metric Module Set Topology
open scoped InnerProductSpace Pointwise RealInnerProductSpace

namespace Papers.arxiv_2602_14847

section PolarGaugeHelpers

variable {E : Type*} [NormedAddCommGroup E]

private lemma homeomorph_addLeft_image (v : E) (A : Set E) :
    (Homeomorph.addLeft v) '' A = v +ᵥ A := by
  ext; exact ⟨fun ⟨w, hw, h⟩ ↦ ⟨w, hw, h⟩, fun ⟨w, hw, h⟩ ↦ ⟨w, hw, h⟩⟩

private lemma interior_vadd_eq (v : E) (S : Set E) : interior (v +ᵥ S) = v +ᵥ interior S := by
  rw [← homeomorph_addLeft_image v S, ← homeomorph_addLeft_image v (interior S),
    (Homeomorph.addLeft v).image_interior S]

private lemma frontier_vadd_eq' (v : E) (S : Set E) : frontier (v +ᵥ S) = v +ᵥ frontier S := by
  rw [← homeomorph_addLeft_image v S, ← homeomorph_addLeft_image v (frontier S),
    (Homeomorph.addLeft v).image_frontier S]

private lemma isCompact_frontier_of_isCompact {S : Set E} (hS : IsCompact S) :
    IsCompact (frontier S) :=
  hS.of_isClosed_subset isClosed_frontier (frontier_subset_closure.trans hS.isClosed.closure_eq.le)

variable [InnerProductSpace ℝ E]

private lemma frontier_smul_pos_eq' {r : ℝ} (hr : 0 < r) (S : Set E) :
    frontier (r • S) = r • frontier S := by
  simpa [Set.image_smul] using ((Homeomorph.smulOfNeZero r hr.ne').image_frontier S).symm

private lemma isCompact_polar_of_body {C : Set E} (hC : Convex.IsConvexBody C)
    (h0C : (0 : E) ∈ interior C) : IsCompact (InnerProductSpace.oneSidedPolar C) :=
  hC.coe_toConvexBody ▸ hC.toConvexBody.isCompact_oneSidedPolar (hC.coe_toConvexBody.symm ▸ h0C)

private lemma gauge_pos_of_body {C : Set E} (hC : Convex.IsConvexBody C)
    (h0C : (0 : E) ∈ interior C) {x : E} (hx : x ≠ 0) : 0 < gauge C x :=
  hC.coe_toConvexBody ▸ (hC.toConvexBody.gauge_pos_iff (hC.coe_toConvexBody.symm ▸ h0C)).mpr hx

private lemma gauge_le_iff_of_body {C : Set E} (hC : Convex.IsConvexBody C)
    (h0C : (0 : E) ∈ interior C) {t : ℝ} (ht : 0 < t) {x : E} : gauge C x ≤ t ↔ x ∈ t • C := by
  have hcoe : (hC.toConvexBody : Set E) = C := hC.coe_toConvexBody
  simpa [hcoe] using hC.toConvexBody.gauge_le_iff_mem_smul (hcoe.symm ▸ h0C) ht (x := x)

private lemma zero_mem_interior_neg_vadd_of_vadd_smul_subset {K L₁ : Set E} {c : E} {r : ℝ}
    (hr : 0 < r) (h0L₁ : (0 : E) ∈ interior L₁) (hsub : c +ᵥ (r • L₁) ⊆ K) :
    (0 : E) ∈ interior ((-c) +ᵥ K) := by
  rw [interior_vadd_eq]; refine ⟨c, interior_mono hsub ?_, by simp⟩
  rw [interior_vadd_eq, interior_smul₀ hr.ne']
  exact ⟨0, by simpa using Set.smul_mem_smul_set (a := r) h0L₁, by simp⟩

private lemma exists_mem_frontier_oneSidedPolar_inner_eq_gauge {C : Set E}
    (hC : Convex.IsConvexBody C) (h0C : (0 : E) ∈ interior C) {x : E} (hx : x ≠ 0) :
    ∃ a ∈ frontier (InnerProductSpace.oneSidedPolar C), ⟪a, x⟫_ℝ = gauge C x := by
  let CB : ConvexBody E := hC.toConvexBody
  have hCB_coe : (CB : Set E) = C := hC.coe_toConvexBody
  have h0CB : (0 : E) ∈ interior (CB : Set E) := hCB_coe.symm ▸ h0C
  let P : ConvexBody E := CB.polarBody h0CB
  have hP_coe : (P : Set E) = InnerProductSpace.oneSidedPolar C :=
    (CB.coe_polarBody h0CB).trans (congrArg InnerProductSpace.oneSidedPolar hCB_coe)
  obtain ⟨a, haP, hax⟩ := P.exists_mem_inner_eq_innerSupportFun x
  have hgx_eq : gauge C x = P.innerSupportFun x :=
    hCB_coe ▸ CB.gauge_eq_innerSupportFun_polarBody h0CB x
  have hgx_pos : 0 < gauge C x := gauge_pos_of_body hC h0C hx
  have h0P : (0 : E) ∈ interior (InnerProductSpace.oneSidedPolar C) :=
    hP_coe ▸ CB.zero_mem_interior_polarBody h0CB
  have hgP_le : gauge (InnerProductSpace.oneSidedPolar C) a ≤ 1 := hP_coe ▸
    (P.gauge_le_iff_mem_smul (CB.zero_mem_interior_polarBody h0CB) zero_lt_one).mpr
      (by simpa [one_smul] using haP)
  have hgP_ge : 1 ≤ gauge (InnerProductSpace.oneSidedPolar C) a := by
    have hle : gauge C ((gauge C x)⁻¹ • x) ≤ 1 := by
      rw [gauge_smul_of_nonneg (inv_nonneg.mpr hgx_pos.le), smul_eq_mul,
        inv_mul_cancel₀ hgx_pos.ne']
    have hx₀ : (gauge C x)⁻¹ • x ∈ CB := hC.mem_toConvexBody_iff.mpr <| by
      simpa [one_smul] using (gauge_le_iff_of_body hC h0C zero_lt_one).mp hle
    have hsup := CB.inner_le_innerSupportFun a hx₀
    rw [real_inner_smul_left, real_inner_comm a x, hax, ← hgx_eq,
      inv_mul_cancel₀ hgx_pos.ne'] at hsup
    rwa [← CB.gauge_polarBody_eq_innerSupportFun h0CB a, hP_coe] at hsup
  exact ⟨a, (gauge_eq_one_iff_mem_frontier (InnerProductSpace.convex_oneSidedPolar C)
    (mem_interior_iff_mem_nhds.mp h0P)).mp (le_antisymm hgP_le hgP_ge), hax.trans hgx_eq.symm⟩

private lemma isContactPair_inner_of_polar {K L₁ : Set E} {c : E} {r : ℝ}
    (hsub : c +ᵥ (r • L₁) ⊆ K) {y a : E} (hy : y ∈ frontier K ∩ frontier (c +ᵥ (r • L₁)))
    (ha : a ∈ frontier (InnerProductSpace.oneSidedPolar ((-c) +ᵥ K))) (hay : ⟪a, y - c⟫_ℝ = 1) :
    IsContactPair K (c +ᵥ (r • L₁)) y a := by
  have ha_pol : a ∈ InnerProductSpace.oneSidedPolar ((-c) +ᵥ K) :=
    (InnerProductSpace.isClosed_oneSidedPolar ((-c) +ᵥ K)).closure_eq ▸ frontier_subset_closure ha
  refine isContactPair_iff.mpr ⟨hy, fun ha0 ↦ by simp [ha0] at hay, fun x hx ↦ ?_⟩
  have hle : ⟪a, x - c⟫_ℝ ≤ 1 := real_inner_comm (x - c) a ▸
    InnerProductSpace.mem_oneSidedPolar.mp ha_pol (x - c)
      ⟨x, hx.elim id (fun hxL ↦ hsub hxL), by simp [vadd_eq_add, sub_eq_add_neg, add_comm]⟩
  rw [inner_sub_right] at hle hay; linarith

private lemma isContactPair_outer_of_polar {K L₂ : Set E} {d : E} {R : ℝ} (hR : 0 < R)
    (hsub : K ⊆ d +ᵥ (R • L₂)) {z b : E} (hz : z ∈ frontier K ∩ frontier (d +ᵥ (R • L₂)))
    (hb : b ∈ frontier (R⁻¹ • InnerProductSpace.oneSidedPolar L₂)) (hbz : ⟪b, z - d⟫_ℝ = 1) :
    IsContactPair K (d +ᵥ (R • L₂)) z b := by
  rw [frontier_smul_pos_eq' (inv_pos.mpr hR)] at hb; obtain ⟨b₀, hb₀_fr, rfl⟩ := hb
  have hb₀ : b₀ ∈ InnerProductSpace.oneSidedPolar L₂ :=
    (InnerProductSpace.isClosed_oneSidedPolar L₂).closure_eq ▸ frontier_subset_closure hb₀_fr
  refine isContactPair_iff.mpr ⟨hz, fun hb0 ↦ by simp [hb0] at hbz, fun x hx ↦ ?_⟩
  obtain ⟨_, ⟨u, huL₂, rfl⟩, rfl⟩ := hx.elim (fun hxK ↦ hsub hxK) id; dsimp only at hbz ⊢
  have hle : ⟪R⁻¹ • b₀, (d +ᵥ (R • u)) - d⟫_ℝ ≤ 1 := by
    rw [show (d +ᵥ (R • u)) - d = R • u by simp [vadd_eq_add], real_inner_smul_left,
      real_inner_smul_right, ← mul_assoc, inv_mul_cancel₀ hR.ne', one_mul, real_inner_comm u b₀]
    exact InnerProductSpace.mem_oneSidedPolar.mp hb₀ u huL₂
  rw [inner_sub_right] at hle hbz; linarith

/-! ### Perturbed Extremal Radii and First-Order Condition -/

private lemma exists_perturbed_linearEquiv [FiniteDimensional ℝ E] (A : E →ₗ[ℝ] E) (c v : E)
    {K : Set E} (hc : c ∈ interior K) :
    ∃ δ₀ > (0 : ℝ), ∀ {ε : ℝ}, 0 < ε → ε ≤ δ₀ → ∃ Te : E ≃ₗ[ℝ] E,
      (Te : E →ₗ[ℝ] E) = (LinearMap.id : E →ₗ[ℝ] E) + ε • A ∧ c - ε • v ∈ interior (Te '' K) := by
  let L : E →L[ℝ] E := A.toContinuousLinearMap
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp isOpen_interior c hc
  let M : ℝ := max (2 * ‖L‖) (2 * (‖v‖ + ‖L c‖ + 1) / δ) + 1
  have hM_pos : 0 < M := by positivity
  refine ⟨M⁻¹, inv_pos.mpr hM_pos, fun {ε} hε hε_le ↦ ?_⟩
  have hεM : ε * M ≤ 1 :=
    (mul_le_mul_of_nonneg_right hε_le hM_pos.le).trans_eq (inv_mul_cancel₀ hM_pos.ne')
  have hεL : ε * ‖L‖ ≤ 1 / 2 := by
    have h2L : 2 * ‖L‖ < M := by
      dsimp [M]; linarith [le_max_left (2 * ‖L‖) (2 * (‖v‖ + ‖L c‖ + 1) / δ)]
    linarith [mul_lt_mul_of_pos_left h2L hε]
  let Tlin : E →ₗ[ℝ] E := (LinearMap.id : E →ₗ[ℝ] E) + ε • A
  have hinj : Function.Injective Tlin := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro x hx
    rw [LinearMap.mem_ker, LinearMap.add_apply, LinearMap.id_apply, LinearMap.smul_apply] at hx
    have hnorm : ‖x‖ ≤ (1 / 2) * ‖x‖ := calc
      ‖x‖ = ‖-(ε • L x)‖ := congrArg norm (eq_neg_of_add_eq_zero_left hx)
      _ = ε * ‖L x‖ := by rw [norm_neg, norm_smul, Real.norm_of_nonneg hε.le]
      _ ≤ ε * (‖L‖ * ‖x‖) := mul_le_mul_of_nonneg_left (L.le_opNorm x) hε.le
      _ = (ε * ‖L‖) * ‖x‖ := (mul_assoc _ _ _).symm
      _ ≤ (1 / 2) * ‖x‖ := mul_le_mul_of_nonneg_right hεL (norm_nonneg x)
    exact norm_le_zero_iff.mp (by linarith)
  let Te : E ≃ₗ[ℝ] E :=
    LinearEquiv.ofBijective Tlin ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  have hTe_coe : (Te : E →ₗ[ℝ] E) = Tlin := rfl
  let x₀ : E := Te.symm (c - ε • v)
  have hTe_x₀ : Te x₀ = c - ε • v := Te.apply_symm_apply _
  have hx₀_eq : x₀ - c = -(ε • v) - ε • L (x₀ - c) - ε • L c := by
    have h1 : x₀ + ε • L x₀ = c - ε • v := by change Tlin x₀ = _; rw [← hTe_coe]; exact hTe_x₀
    rw [show L x₀ = L (x₀ - c) + L c by rw [← map_add, sub_add_cancel], smul_add] at h1
    calc x₀ - c = (x₀ + (ε • L (x₀ - c) + ε • L c)) - c - ε • L (x₀ - c) - ε • L c := by abel
      _ = -(ε • v) - ε • L (x₀ - c) - ε • L c := by rw [h1]; abel
  have h_diff_norm : ‖x₀ - c‖ ≤ ε * ‖v‖ + (1 / 2) * ‖x₀ - c‖ + ε * ‖L c‖ := calc
    ‖x₀ - c‖ = ‖-(ε • v) - ε • L (x₀ - c) - ε • L c‖ := congrArg norm hx₀_eq
    _ ≤ ‖-(ε • v) - ε • L (x₀ - c)‖ + ‖ε • L c‖ := norm_sub_le _ _
    _ ≤ ‖-(ε • v)‖ + ‖ε • L (x₀ - c)‖ + ‖ε • L c‖ := by gcongr; exact norm_sub_le _ _
    _ = ε * ‖v‖ + ε * ‖L (x₀ - c)‖ + ε * ‖L c‖ := by simp [norm_smul, Real.norm_of_nonneg hε.le]
    _ ≤ ε * ‖v‖ + ε * (‖L‖ * ‖x₀ - c‖) + ε * ‖L c‖ := by gcongr; exact L.le_opNorm _
    _ = ε * ‖v‖ + (ε * ‖L‖) * ‖x₀ - c‖ + ε * ‖L c‖ := by ring
    _ ≤ ε * ‖v‖ + (1 / 2) * ‖x₀ - c‖ + ε * ‖L c‖ := by gcongr
  have hε_bound : 2 * ε * (‖v‖ + ‖L c‖) < δ := by
    have h2v : 2 * (‖v‖ + ‖L c‖ + 1) / δ < M := by
      dsimp [M]; linarith [le_max_right (2 * ‖L‖) (2 * (‖v‖ + ‖L c‖ + 1) / δ)]
    have hmul : ε * (2 * (‖v‖ + ‖L c‖ + 1)) / δ < 1 := by
      rw [mul_div_assoc]; exact (mul_lt_mul_of_pos_left h2v hε).trans_le hεM
    nlinarith [(div_lt_iff₀ hδ).mp hmul]
  refine ⟨Te, hTe_coe, ?_⟩
  change c - ε • v ∈ interior (Te.toContinuousLinearEquiv.toHomeomorph '' K)
  rw [← Te.toContinuousLinearEquiv.toHomeomorph.image_interior K]
  exact ⟨x₀, hball (by rw [mem_ball, dist_eq_norm]; linarith), hTe_x₀⟩

private lemma step_in_interior {K : Set E} {p₀ : E} (hp₀ : p₀ ∈ interior K) {u : E} (hu : u ≠ 0) :
    ∃ t > (0 : ℝ), p₀ + t • u ∈ K := by
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp isOpen_interior p₀ hp₀
  have ht : 0 < δ / (2 * ‖u‖) := div_pos hδ (mul_pos two_pos (norm_pos_iff.mpr hu))
  refine ⟨δ / (2 * ‖u‖), ht, interior_subset <| hball ?_⟩
  rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le]
  have hcalc : δ / (2 * ‖u‖) * ‖u‖ = δ / 2 := by field_simp [(norm_pos_iff.mpr hu).ne']
  linarith

private lemma exists_outer_contact_radius [FiniteDimensional ℝ E] [Nontrivial E] {K L₂ : Set E}
    (hK : Convex.IsConvexBody K) (hL₂ : Convex.IsConvexBody L₂) (h0L₂ : (0 : E) ∈ interior L₂)
    (Te : E ≃ₗ[ℝ] E) (d' : E) :
    ∃ (R_ε : ℝ) (z_ε : E), 0 < R_ε ∧ Te '' K ⊆ d' +ᵥ (R_ε • L₂) ∧ z_ε ∈ frontier K ∧
      gauge L₂ (Te z_ε - d') = R_ε ∧ R_ε⁻¹ • (Te z_ε - d') ∈ frontier L₂ := by
  have hg_cont : Continuous (fun z : E ↦ gauge L₂ (Te z - d')) :=
    (continuous_gauge hL₂.convex (mem_interior_iff_mem_nhds.mp h0L₂)).comp
      (Te.toContinuousLinearEquiv.continuous.sub continuous_const)
  obtain ⟨z_ε, hzK, hz_max⟩ := hK.isCompact.exists_isMaxOn hK.nonempty hg_cont.continuousOn
  let R_ε : ℝ := gauge L₂ (Te z_ε - d')
  have hR_pos : 0 < R_ε := by
    obtain ⟨p₀, hp₀⟩ := hK.nonempty_interior; obtain ⟨u, hu⟩ := exists_ne (0 : E)
    have hne : ∃ q ∈ K, Te q ≠ d' := by
      by_cases hp : Te p₀ = d'
      · obtain ⟨t, ht, hpu⟩ := step_in_interior hp₀ hu
        refine ⟨p₀ + t • u, hpu, fun hEq ↦ hu (Te.map_eq_zero_iff.mp ?_)⟩
        rw [map_add, hp, map_smul] at hEq
        exact (smul_eq_zero.mp (add_eq_left.mp hEq)).resolve_left ht.ne'
      · exact ⟨p₀, interior_subset hp₀, hp⟩
    obtain ⟨q, hqK, hq_ne⟩ := hne
    exact (gauge_pos_of_body hL₂ h0L₂ (sub_ne_zero.mpr hq_ne)).trans_le (hz_max hqK)
  have hsub : Te '' K ⊆ d' +ᵥ (R_ε • L₂) := fun _ ⟨x, hxK, hEq⟩ ↦ hEq ▸
    ⟨Te x - d', (gauge_le_iff_of_body hL₂ h0L₂ hR_pos).mp (hz_max hxK), by simp [vadd_eq_add]⟩
  have hz_not_int : z_ε ∉ interior K := fun hz_int ↦ by
    let w : E := Te.symm (Te z_ε - d')
    have hw_ne : w ≠ 0 := fun hw0 ↦ by
      have h0 : Te z_ε - d' = 0 := by simpa [w] using congrArg Te hw0
      linarith [show R_ε = 0 by simp [R_ε, h0]]
    obtain ⟨t, ht, hzw_K⟩ := step_in_interior hz_int hw_ne
    have hle : gauge L₂ (Te (z_ε + t • w) - d') ≤ R_ε := hz_max hzw_K
    rw [show Te (z_ε + t • w) - d' = (1 + t) • (Te z_ε - d') by
        rw [map_add, map_smul, Te.apply_symm_apply, add_smul, one_smul]; abel,
      gauge_smul_of_nonneg (by positivity), smul_eq_mul] at hle
    nlinarith
  refine ⟨R_ε, z_ε, hR_pos, hsub, ⟨subset_closure hzK, hz_not_int⟩, rfl, ?_⟩
  rw [← gauge_eq_one_iff_mem_frontier hL₂.convex (mem_interior_iff_mem_nhds.mp h0L₂),
    gauge_smul_of_nonneg (inv_nonneg.mpr hR_pos.le), smul_eq_mul, inv_mul_cancel₀ hR_pos.ne']

private lemma exists_inner_contact_radius [FiniteDimensional ℝ E] [Nontrivial E] {K L₁ : Set E}
    (hK : Convex.IsConvexBody K) (hL₁ : Convex.IsConvexBody L₁) (h0L₁ : (0 : E) ∈ interior L₁)
    (Te : E ≃ₗ[ℝ] E) {c' : E} (hc' : c' ∈ interior (Te '' K)) :
    ∃ (r_ε : ℝ) (y_ε : E), 0 < r_ε ∧ c' +ᵥ (r_ε • L₁) ⊆ Te '' K ∧ y_ε ∈ frontier K ∧
      gauge L₁ (Te y_ε - c') = r_ε ∧ r_ε⁻¹ • (Te y_ε - c') ∈ frontier L₁ := by
  let K' : Set E := (-c') +ᵥ (Te '' K)
  have hK'_body : Convex.IsConvexBody K' := (hK.image_affineEquiv Te.toAffineEquiv).vadd (-c')
  have h0K' : (0 : E) ∈ interior K' := by
    rw [show K' = (-c') +ᵥ (Te '' K) from rfl, interior_vadd_eq]; exact ⟨c', hc', by simp⟩
  let hHomeo : E ≃ₜ E := Te.toContinuousLinearEquiv.toHomeomorph
  have hcoe : (hHomeo : E → E) = Te := rfl
  have hfr_K' : frontier K' = (-c') +ᵥ (Te '' frontier K) := by
    rw [show K' = (-c') +ᵥ (Te '' K) from rfl, frontier_vadd_eq', ← hcoe, ← hHomeo.image_frontier K]
  have hfr_K_ne : (frontier K).Nonempty := by
    obtain ⟨u, hu⟩ := exists_ne (0 : E)
    have hgu_pos : 0 < gauge K' u := gauge_pos_of_body hK'_body h0K' hu
    have hmem_fr : (gauge K' u)⁻¹ • u ∈ frontier K' := by
      rw [← gauge_eq_one_iff_mem_frontier hK'_body.convex (mem_interior_iff_mem_nhds.mp h0K'),
        gauge_smul_of_nonneg (inv_nonneg.mpr hgu_pos.le), smul_eq_mul, inv_mul_cancel₀ hgu_pos.ne']
    rw [hfr_K'] at hmem_fr; obtain ⟨_, ⟨y, hy, rfl⟩, _⟩ := hmem_fr; exact ⟨y, hy⟩
  have hg_cont : Continuous (fun y : E ↦ gauge L₁ (Te y - c')) :=
    (continuous_gauge hL₁.convex (mem_interior_iff_mem_nhds.mp h0L₁)).comp
      (Te.toContinuousLinearEquiv.continuous.sub continuous_const)
  obtain ⟨y_ε, hy_fr, hy_min⟩ :=
    (isCompact_frontier_of_isCompact hK.isCompact).exists_isMinOn hfr_K_ne hg_cont.continuousOn
  let r_ε : ℝ := gauge L₁ (Te y_ε - c')
  have hy_K' : Te y_ε - c' ∈ frontier K' := hfr_K' ▸
    ⟨Te y_ε, ⟨y_ε, hy_fr, rfl⟩, by simp [vadd_eq_add, sub_eq_add_neg, add_comm]⟩
  have hr_pos : 0 < r_ε := gauge_pos_of_body hL₁ h0L₁ (fun h0 ↦ hy_K'.2 (h0 ▸ h0K'))
  have hsub : c' +ᵥ (r_ε • L₁) ⊆ Te '' K := by
    rintro _ ⟨_, ⟨u, huL₁, rfl⟩, rfl⟩; dsimp only
    have hg_u : gauge L₁ (r_ε • u) ≤ r_ε :=
      (gauge_le_iff_of_body hL₁ h0L₁ hr_pos).mpr (Set.smul_mem_smul_set huL₁)
    have hgK'_le : gauge K' (r_ε • u) ≤ 1 := by
      by_contra! hgt
      have hgu_pos : 0 < gauge K' (r_ε • u) := zero_lt_one.trans hgt
      let s : ℝ := (gauge K' (r_ε • u))⁻¹
      have hs_pos : 0 < s := inv_pos.mpr hgu_pos
      have hs_fr : s • (r_ε • u) ∈ frontier K' := by
        rw [← gauge_eq_one_iff_mem_frontier hK'_body.convex (mem_interior_iff_mem_nhds.mp h0K'),
          gauge_smul_of_nonneg hs_pos.le, smul_eq_mul, inv_mul_cancel₀ hgu_pos.ne']
      rw [hfr_K'] at hs_fr; obtain ⟨_, ⟨y₁, hy₁_fr, rfl⟩, hEq⟩ := hs_fr; dsimp only at hEq
      have hmin₁ : r_ε ≤ gauge L₁ (Te y₁ - c') := hy_min hy₁_fr
      rw [show Te y₁ - c' = s • (r_ε • u) by rw [← hEq, vadd_eq_add]; abel,
        gauge_smul_of_nonneg hs_pos.le, smul_eq_mul] at hmin₁
      linarith [(mul_le_mul_of_nonneg_left hg_u hs_pos.le).trans_lt
        (mul_lt_mul_of_pos_right (inv_lt_one_of_one_lt₀ hgt) hr_pos)]
    obtain ⟨w, hw, hw_eq⟩ := (by
      simpa [one_smul] using (gauge_le_iff_of_body hK'_body h0K' zero_lt_one).mp hgK'_le :
      r_ε • u ∈ K')
    dsimp only at hw_eq; rwa [← hw_eq, vadd_vadd, add_neg_cancel, zero_vadd]
  refine ⟨r_ε, y_ε, hr_pos, hsub, hy_fr, rfl, ?_⟩
  rw [← gauge_eq_one_iff_mem_frontier hL₁.convex (mem_interior_iff_mem_nhds.mp h0L₁),
    gauge_smul_of_nonneg (inv_nonneg.mpr hr_pos.le), smul_eq_mul, inv_mul_cancel₀ hr_pos.ne']

private lemma thm_generaldecomp_first_order_polar [FiniteDimensional ℝ E] [Nontrivial E]
    {K L₁ L₂ : Set E} (hK : Convex.IsConvexBody K) (hL₁ : Convex.IsConvexBody L₁)
    (hL₂ : Convex.IsConvexBody L₂) (h0L₁ : (0 : E) ∈ interior L₁)
    (h0L₂ : (0 : E) ∈ interior L₂) {c d : E} {r R : ℝ}
    (hopt : IsAffinelyOptimal K L₁ L₂ c d r R) (A : E →ₗ[ℝ] E) (v w : E) :
    ∃ y a z b : E,
      y ∈ frontier K ∩ frontier (c +ᵥ (r • L₁)) ∧
      a ∈ frontier (InnerProductSpace.oneSidedPolar ((-c) +ᵥ K)) ∧ ⟪a, y - c⟫_ℝ = 1 ∧
      z ∈ frontier K ∩ frontier (d +ᵥ (R • L₂)) ∧
      b ∈ frontier (R⁻¹ • InnerProductSpace.oneSidedPolar L₂) ∧ ⟪b, z - d⟫_ℝ = 1 ∧
      ⟪a, A y + v⟫_ℝ ≤ ⟪b, A z + w⟫_ℝ := by
  obtain ⟨hr, hR, hsub₁, hsub₂, hopt_all⟩ := isAffinelyOptimal_iff.mp hopt
  have h0Kc : (0 : E) ∈ interior ((-c) +ᵥ K) :=
    zero_mem_interior_neg_vadd_of_vadd_smul_subset hr h0L₁ hsub₁
  have hc_int : c ∈ interior K := by
    rw [show K = c +ᵥ ((-c) +ᵥ K) by rw [vadd_vadd, add_neg_cancel, zero_vadd], interior_vadd_eq]
    exact ⟨0, h0Kc, by simp⟩
  have hKc_body : Convex.IsConvexBody ((-c) +ᵥ K) := hK.vadd (-c)
  obtain ⟨δ₀, hδ₀, hpert⟩ := exists_perturbed_linearEquiv A c v hc_int
  have hstep : ∀ k : ℕ, ∃ (y_k z_k a_k b_k : E) (r_k R_k : ℝ),
      let ε := δ₀ / ((k : ℝ) + 2)
      0 < r_k ∧ 0 < R_k ∧ y_k ∈ frontier K ∧ z_k ∈ frontier K ∧
      a_k ∈ frontier (InnerProductSpace.oneSidedPolar ((-c) +ᵥ K)) ∧
      b_k ∈ frontier (R⁻¹ • InnerProductSpace.oneSidedPolar L₂) ∧
      r_k⁻¹ • (y_k + ε • A y_k + ε • v - c) ∈ frontier L₁ ∧
      R_k⁻¹ • (z_k + ε • A z_k + ε • w - d) ∈ frontier L₂ ∧
      ⟪a_k, y_k - c⟫_ℝ = 1 ∧ ⟪b_k, z_k + ε • A z_k + ε • w - d⟫_ℝ = R_k / R ∧
      1 + ε * ⟪a_k, A y_k + v⟫_ℝ ≤ r_k / r ∧ r_k / r ≤ R_k / R ∧
      R_k / R ≤ 1 + ε * ⟪b_k, A z_k + w⟫_ℝ ∧ ⟪a_k, A y_k + v⟫_ℝ ≤ ⟪b_k, A z_k + w⟫_ℝ := by
    intro k
    let ε : ℝ := δ₀ / ((k : ℝ) + 2)
    have hε_pos : 0 < ε := div_pos hδ₀ (by positivity)
    obtain ⟨Te, hTe_coe, hc'_int⟩ :=
      hpert hε_pos (div_le_self hδ₀.le (by linarith [Nat.cast_nonneg (α := ℝ) k]))
    have hTe_apply (x : E) : Te x = x + ε • A x := by
      change (Te : E →ₗ[ℝ] E) x = _; rw [hTe_coe]; rfl
    obtain ⟨r_k, y_k, hr_k, hsub_in, hy_fr, hgy_eq, hy_frL₁⟩ :=
      exists_inner_contact_radius hK hL₁ h0L₁ Te hc'_int
    obtain ⟨R_k, z_k, hR_k, hsub_out, hz_fr, hgz_eq, hz_frL₂⟩ :=
      exists_outer_contact_radius hK hL₂ h0L₂ Te (d - ε • w)
    have hratio' : r_k / r ≤ R_k / R := by
      rw [div_le_div_iff₀ hr hR]
      linarith [(div_le_div_iff₀ hr hr_k).mp
        (hopt_all (Te : E →ₗ[ℝ] E) (c - ε • v) (d - ε • w) r_k R_k hr_k hR_k hsub_in hsub_out)]
    have hyc_gauge : gauge ((-c) +ᵥ K) (y_k - c) = 1 :=
      (gauge_eq_one_iff_mem_frontier hKc_body.convex (mem_interior_iff_mem_nhds.mp h0Kc)).mpr
        (frontier_vadd_eq' (-c) K ▸ ⟨y_k, hy_fr, by simp [vadd_eq_add, sub_eq_add_neg, add_comm]⟩)
    obtain ⟨a_k, ha_fr, hay_eq⟩ := exists_mem_frontier_oneSidedPolar_inner_eq_gauge hKc_body h0Kc
      (x := y_k - c) (fun h0 ↦ by rw [h0, gauge_zero] at hyc_gauge; linarith)
    rw [hyc_gauge] at hay_eq
    obtain ⟨b₀, hb₀_fr, hbz₀_eq⟩ := exists_mem_frontier_oneSidedPolar_inner_eq_gauge hL₂ h0L₂
      (x := Te z_k - (d - ε • w)) (fun h0 ↦ by rw [h0, gauge_zero] at hgz_eq; linarith)
    rw [hgz_eq] at hbz₀_eq
    let b_k : E := R⁻¹ • b₀
    have hb_fr : b_k ∈ frontier (R⁻¹ • InnerProductSpace.oneSidedPolar L₂) := by
      rw [frontier_smul_pos_eq' (inv_pos.mpr hR)]; exact Set.smul_mem_smul_set hb₀_fr
    have ha_L₁ : r • a_k ∈ InnerProductSpace.oneSidedPolar L₁ := by
      have hpol_sub : InnerProductSpace.oneSidedPolar ((-c) +ᵥ K) ⊆
          r⁻¹ • InnerProductSpace.oneSidedPolar L₁ := by
        rw [← InnerProductSpace.oneSidedPolar_smul hr L₁]
        refine InnerProductSpace.oneSidedPolar_antitone ?_; rintro _ ⟨u, hu, rfl⟩
        exact ⟨c +ᵥ r • u, hsub₁ ⟨r • u, Set.smul_mem_smul_set hu, rfl⟩, by simp [vadd_eq_add]⟩
      obtain ⟨p, hp, hp_eq⟩ := hpol_sub
        ((InnerProductSpace.isClosed_oneSidedPolar ((-c) +ᵥ K)).closure_eq ▸
          frontier_subset_closure ha_fr)
      rwa [show r • a_k = p by rw [← hp_eq, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]]
    have hlow : 1 + ε * ⟪a_k, A y_k + v⟫_ℝ ≤ r_k / r := by
      let L₁B : ConvexBody E := hL₁.toConvexBody
      have hL₁B_coe : (L₁B : Set E) = L₁ := hL₁.coe_toConvexBody
      have h0L₁B : (0 : E) ∈ interior (L₁B : Set E) := hL₁B_coe.symm ▸ h0L₁
      have hle_g : ⟪r • a_k, Te y_k - (c - ε • v)⟫_ℝ ≤ r_k := by
        rw [← hgy_eq, ← hL₁B_coe, L₁B.gauge_eq_innerSupportFun_polarBody h0L₁B]
        exact ConvexBody.inner_le_innerSupportFun _ (ConvexBody.mem_polarBody.mpr fun x hx ↦
          InnerProductSpace.mem_oneSidedPolar.mp ha_L₁ x (hL₁.mem_toConvexBody_iff.mp hx))
      rw [show Te y_k - (c - ε • v) = (y_k - c) + ε • (A y_k + v) by rw [hTe_apply, smul_add]; abel,
        real_inner_smul_left, inner_add_right, real_inner_smul_right, hay_eq] at hle_g
      rw [le_div_iff₀ hr]; linarith
    have hhigh : R_k / R ≤ 1 + ε * ⟪b_k, A z_k + w⟫_ℝ := by
      obtain ⟨_, ⟨u, huL₂, rfl⟩, hz_eq⟩ :=
        hsub₂ (hK.isClosed.closure_eq ▸ frontier_subset_closure hz_fr)
      have hb₀_pol : b₀ ∈ InnerProductSpace.oneSidedPolar L₂ :=
        (InnerProductSpace.isClosed_oneSidedPolar L₂).closure_eq ▸ frontier_subset_closure hb₀_fr
      have hb₀_zd : ⟪b₀, z_k - d⟫_ℝ ≤ R := by
        have hzd : z_k - d = R • u := by
          dsimp only at hz_eq; rw [← hz_eq, vadd_eq_add, add_sub_cancel_left]
        rw [hzd, real_inner_smul_right, real_inner_comm u b₀]
        nlinarith [InnerProductSpace.mem_oneSidedPolar.mp hb₀_pol u huL₂]
      rw [show Te z_k - (d - ε • w) = (z_k - d) + ε • (A z_k + w) by rw [hTe_apply, smul_add]; abel,
        inner_add_right, real_inner_smul_right,
        show ⟪b₀, A z_k + w⟫_ℝ = R * ⟪b_k, A z_k + w⟫_ℝ by
          simp [b_k, real_inner_smul_left, ← mul_assoc, mul_inv_cancel₀ hR.ne']] at hbz₀_eq
      rw [div_le_iff₀ hR]; nlinarith
    have hy_shift : Te y_k - (c - ε • v) = y_k + ε • A y_k + ε • v - c := by rw [hTe_apply]; abel
    have hz_shift : Te z_k - (d - ε • w) = z_k + ε • A z_k + ε • w - d := by rw [hTe_apply]; abel
    refine ⟨y_k, z_k, a_k, b_k, r_k, R_k, hr_k, hR_k, hy_fr, hz_fr, ha_fr, hb_fr,
      by rwa [← hy_shift], by rwa [← hz_shift], hay_eq, ?_, hlow, hratio', hhigh,
      le_of_mul_le_mul_left (by linarith [hlow.trans (hratio'.trans hhigh)]) hε_pos⟩
    rw [← hz_shift]; simp [b_k, real_inner_smul_left, hbz₀_eq, div_eq_inv_mul]
  choose y_seq z_seq a_seq b_seq r_seq R_seq hseq using hstep
  have hcomp_K : IsCompact (frontier K) := isCompact_frontier_of_isCompact hK.isCompact
  have hcomp_P₁ := isCompact_frontier_of_isCompact (isCompact_polar_of_body hKc_body h0Kc)
  have hcomp_P₂ := isCompact_frontier_of_isCompact ((isCompact_polar_of_body hL₂ h0L₂).smul R⁻¹)
  obtain ⟨⟨⟨y, z⟩, ⟨a, b⟩⟩, ⟨⟨hy_K, hz_K⟩, ⟨ha_P₁, hb_P₂⟩⟩, φ, hφ_mono, hφ_lim⟩ :=
    ((hcomp_K.prod hcomp_K).prod (hcomp_P₁.prod hcomp_P₂)).tendsto_subseq
      (x := fun k ↦ ((y_seq k, z_seq k), (a_seq k, b_seq k))) fun k ↦
        ⟨⟨(hseq k).2.2.1, (hseq k).2.2.2.1⟩, ⟨(hseq k).2.2.2.2.1, (hseq k).2.2.2.2.2.1⟩⟩
  let ε_sub : ℕ → ℝ := fun k ↦ δ₀ / ((φ k : ℝ) + 2)
  have hε_lim : Tendsto ε_sub atTop (𝓝 0) :=
    (tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).comp hφ_mono.tendsto_atTop
  have hy_lim : Tendsto (y_seq ∘ φ) atTop (𝓝 y) :=
    (continuous_fst.comp continuous_fst).tendsto _ |>.comp hφ_lim
  have hz_lim : Tendsto (z_seq ∘ φ) atTop (𝓝 z) :=
    (continuous_snd.comp continuous_fst).tendsto _ |>.comp hφ_lim
  have ha_lim : Tendsto (a_seq ∘ φ) atTop (𝓝 a) :=
    (continuous_fst.comp continuous_snd).tendsto _ |>.comp hφ_lim
  have hb_lim : Tendsto (b_seq ∘ φ) atTop (𝓝 b) :=
    (continuous_snd.comp continuous_snd).tendsto _ |>.comp hφ_lim
  have hA_cont : Continuous A := A.toContinuousLinearMap.continuous
  have hlow_lim : Tendsto (fun k ↦ 1 + ε_sub k * ⟪a_seq (φ k), A (y_seq (φ k)) + v⟫_ℝ)
      atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add
      (hε_lim.mul (ha_lim.inner ((hA_cont.tendsto _ |>.comp hy_lim).add tendsto_const_nhds)))
  have hhigh_lim : Tendsto (fun k ↦ 1 + ε_sub k * ⟪b_seq (φ k), A (z_seq (φ k)) + w⟫_ℝ)
      atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add
      (hε_lim.mul (hb_lim.inner ((hA_cont.tendsto _ |>.comp hz_lim).add tendsto_const_nhds)))
  have hr_div_lim : Tendsto (fun k ↦ r_seq (φ k) / r) atTop (𝓝 1) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le hlow_lim hhigh_lim
      (fun k ↦ (hseq (φ k)).2.2.2.2.2.2.2.2.2.2.1)
      (fun k ↦ (hseq (φ k)).2.2.2.2.2.2.2.2.2.2.2.1.trans (hseq (φ k)).2.2.2.2.2.2.2.2.2.2.2.2.1)
  have hR_div_lim : Tendsto (fun k ↦ R_seq (φ k) / R) atTop (𝓝 1) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le hlow_lim hhigh_lim
      (fun k ↦ (hseq (φ k)).2.2.2.2.2.2.2.2.2.2.1.trans (hseq (φ k)).2.2.2.2.2.2.2.2.2.2.2.1)
      (fun k ↦ (hseq (φ k)).2.2.2.2.2.2.2.2.2.2.2.2.1)
  have hr_lim : Tendsto (r_seq ∘ φ) atTop (𝓝 r) := by
    simpa [Function.comp_def, div_mul_cancel₀ _ hr.ne'] using hr_div_lim.mul_const r
  have hR_lim : Tendsto (R_seq ∘ φ) atTop (𝓝 R) := by
    simpa [Function.comp_def, div_mul_cancel₀ _ hR.ne'] using hR_div_lim.mul_const R
  have hshift_lim (s_seq : ℕ → E) (pt q u : E) (hs : Tendsto (s_seq ∘ φ) atTop (𝓝 pt)) :
      Tendsto (fun k ↦ s_seq (φ k) + ε_sub k • A (s_seq (φ k)) + ε_sub k • u - q)
        atTop (𝓝 (pt - q)) := by
    have h1 : Tendsto (fun k ↦ ε_sub k • A (s_seq (φ k))) atTop (𝓝 0) := by
      simpa using hε_lim.smul (hA_cont.tendsto _ |>.comp hs)
    rw [show pt - q = pt + 0 + (0 : ℝ) • u - q by simp]
    exact ((hs.add h1).add (hε_lim.smul_const u)).sub_const q
  have hy_shift_lim := hshift_lim y_seq y c v hy_lim
  have hz_shift_lim := hshift_lim z_seq z d w hz_lim
  have hfr_scale {s : ℝ} (hs : 0 < s) (p q : E) {L : Set E}
      (hmem : s⁻¹ • (p - q) ∈ frontier L) : p ∈ frontier (q +ᵥ (s • L)) := by
    rw [frontier_vadd_eq', frontier_smul_pos_eq' hs]
    exact ⟨s • (s⁻¹ • (p - q)), Set.smul_mem_smul_set hmem,
      by dsimp only; rw [smul_inv_smul₀ hs.ne', vadd_eq_add, add_sub_cancel]⟩
  have hy_fr_L₁ : y ∈ frontier (c +ᵥ (r • L₁)) := hfr_scale hr y c <|
    isClosed_frontier.mem_of_tendsto ((hr_lim.inv₀ hr.ne').smul hy_shift_lim)
      (Filter.Eventually.of_forall fun k ↦ (hseq (φ k)).2.2.2.2.2.2.1)
  have hz_fr_L₂ : z ∈ frontier (d +ᵥ (R • L₂)) := hfr_scale hR z d <|
    isClosed_frontier.mem_of_tendsto ((hR_lim.inv₀ hR.ne').smul hz_shift_lim)
      (Filter.Eventually.of_forall fun k ↦ (hseq (φ k)).2.2.2.2.2.2.2.1)
  have hay_eq : ⟪a, y - c⟫_ℝ = 1 := tendsto_nhds_unique
    (ha_lim.inner (hy_lim.sub tendsto_const_nhds)) (by simp [(hseq _).2.2.2.2.2.2.2.2.1])
  have hbz_eq : ⟪b, z - d⟫_ℝ = 1 := tendsto_nhds_unique (hb_lim.inner hz_shift_lim)
    (hR_div_lim.congr fun k ↦ ((hseq (φ k)).2.2.2.2.2.2.2.2.2.1).symm)
  have hineq : ⟪a, A y + v⟫_ℝ ≤ ⟪b, A z + w⟫_ℝ := le_of_tendsto_of_tendsto
    (ha_lim.inner ((hA_cont.tendsto _ |>.comp hy_lim).add tendsto_const_nhds))
    (hb_lim.inner ((hA_cont.tendsto _ |>.comp hz_lim).add tendsto_const_nhds))
    (Filter.Eventually.of_forall fun k ↦ (hseq (φ k)).2.2.2.2.2.2.2.2.2.2.2.2.2)
  exact ⟨y, a, z, b, ⟨hy_K, hy_fr_L₁⟩, ha_P₁, hay_eq, ⟨hz_K, hz_fr_L₂⟩, hb_P₂, hbz_eq, hineq⟩

end PolarGaugeHelpers

private abbrev MatSpace (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] : Type _ :=
  PiLp 2 (fun _ : Fin (Module.finrank ℝ E) ↦ E)

private abbrev FrobSpace (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] : Type _ :=
  WithLp 2 (MatSpace E × E)

section FrobHelpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private noncomputable def rankOneFrob (u a : E) : FrobSpace E :=
  WithLp.toLp 2 (WithLp.toLp 2 (fun k ↦ ⟪stdOrthonormalBasis ℝ E k, a⟫_ℝ • u), a)

private lemma continuous_rankOneFrob : Continuous (fun p : E × E ↦ rankOneFrob p.1 p.2) :=
  (WithLp.prod_continuous_toLp 2 _ _).comp <| ((PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun _ ↦ (continuous_const.inner continuous_snd).smul continuous_fst)).prodMk
    continuous_snd

private noncomputable def matToOp (m : MatSpace E) : E →ₗ[ℝ] E :=
  (stdOrthonormalBasis ℝ E).toBasis.constr ℝ (WithLp.ofLp m)

private lemma inner_frob_rankOne (m : MatSpace E) (v u a : E) :
    ⟪WithLp.toLp 2 (m, v), rankOneFrob u a⟫_ℝ = ⟪a, LinearMap.adjoint (matToOp m) u + v⟫_ℝ := by
  let B := stdOrthonormalBasis ℝ E
  rw [rankOneFrob, WithLp.prod_inner_apply, PiLp.inner_apply]; dsimp only
  have hsum : ∑ k : Fin (Module.finrank ℝ E), ⟪(WithLp.ofLp m) k, ⟪B k, a⟫_ℝ • u⟫_ℝ =
      ⟪a, LinearMap.adjoint (matToOp m) u⟫_ℝ :=
    (Finset.sum_congr rfl fun k _ ↦ by
      rw [← Basis.constr_basis B.toBasis ℝ (WithLp.ofLp m) k, real_inner_smul_right,
        real_inner_comm (B k) a, ← LinearMap.adjoint_inner_right]; rfl).trans
      (B.sum_inner_mul_inner a (LinearMap.adjoint (matToOp m) u))
  rw [hsum, real_inner_comm a v, ← inner_add_right]

variable (E) in
private noncomputable def idFrobVec : FrobSpace E :=
  WithLp.toLp 2 (WithLp.toLp 2 (fun k ↦ stdOrthonormalBasis ℝ E k), 0)

private lemma inner_idFrobVec_rankOne (u a : E) : ⟪idFrobVec E, rankOneFrob u a⟫_ℝ = ⟪a, u⟫_ℝ := by
  let B := stdOrthonormalBasis ℝ E
  rw [idFrobVec, rankOneFrob, WithLp.prod_inner_apply, PiLp.inner_apply]; dsimp only
  rw [inner_zero_left, add_zero]; exact (Finset.sum_congr rfl fun k _ ↦ by
    rw [real_inner_smul_right, real_inner_comm (B k) a]).trans (B.sum_inner_mul_inner a u)

variable (E) in
private lemma inner_idFrobVec_self : ⟪idFrobVec E, idFrobVec E⟫_ℝ = (Module.finrank ℝ E : ℝ) := by
  rw [idFrobVec, WithLp.prod_inner_apply, PiLp.inner_apply]; dsimp only; simp

variable (E) in
private lemma finrank_frobSpace :
    Module.finrank ℝ (MatSpace E) = Module.finrank ℝ E * Module.finrank ℝ E ∧
      Module.finrank ℝ (FrobSpace E) =
        Module.finrank ℝ E * Module.finrank ℝ E + Module.finrank ℝ E := by
  have hMat : Module.finrank ℝ (MatSpace E) = Module.finrank ℝ E * Module.finrank ℝ E := by
    rw [(WithLp.linearEquiv 2 ℝ (Fin (Module.finrank ℝ E) → E)).finrank_eq,
      Module.finrank_pi_fintype]; simp
  exact ⟨hMat, by rw [(WithLp.linearEquiv 2 ℝ (MatSpace E × E)).finrank_eq, Module.finrank_prod,
    hMat]⟩
end FrobHelpers
section GeneralDecomp

private lemma extract_pos_convex_comb {V : Type*} [AddCommGroup V] [Module ℝ V]
    {S : Finset V} {w₀ : V} (hw₀ : w₀ ∈ convexHull ℝ (S : Set V)) :
    ∃ (N : ℕ) (pts : Fin N → V) (wt : Fin N → ℝ),
      0 < N ∧ N ≤ S.card ∧ (∀ i, pts i ∈ S) ∧ (∀ i, 0 < wt i) ∧ ∑ i, wt i • pts i = w₀ := by
  classical
  rw [Finset.convexHull_eq] at hw₀; obtain ⟨w, hw_nn, hw_sum, hw_comb⟩ := hw₀
  let S' : Finset V := S.filter (fun q ↦ 0 < w q)
  have hw_zero : ∀ q ∈ S, q ∉ S' → w q = 0 := fun q hq hnot ↦
    le_antisymm (not_lt.mp fun hpos ↦ hnot (Finset.mem_filter.mpr ⟨hq, hpos⟩)) (hw_nn q hq)
  have hw'_sum : ∑ q ∈ S', w q = 1 :=
    (Finset.sum_subset (Finset.filter_subset _ _) hw_zero).trans hw_sum
  have hw'_comb : ∑ q ∈ S', w q • q = w₀ := by
    rw [← hw_comb, Finset.centerMass_eq_of_sum_1 _ _ hw_sum]
    exact Finset.sum_subset (Finset.filter_subset _ _) fun q hq hnot ↦ by simp [hw_zero q hq hnot]
  have hN_pos : 0 < S'.card := Finset.card_pos.mpr <| by
    by_contra hne; rw [Finset.not_nonempty_iff_eq_empty] at hne; simp [hne] at hw'_sum
  let e : Fin S'.card ≃ S' := S'.equivFin.symm
  refine ⟨S'.card, fun i ↦ (e i : V), fun i ↦ w (e i), hN_pos, Finset.card_filter_le _ _,
    fun i ↦ Finset.filter_subset _ _ (e i).2, fun i ↦ (Finset.mem_filter.mp (e i).2).2,
    (Equiv.sum_comp e (fun q ↦ w q • (q : V))).trans
      ((Finset.sum_coe_sort S' (fun q ↦ w q • q)).trans hw'_comb)⟩

private lemma sum_mul_inner_eq_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {L : ℕ} {u : Fin L → E} {wt : Fin L → ℝ} (hsum : ∑ i, wt i • u i = 0) (x : E) :
    ∑ i, wt i * ⟪x, u i⟫_ℝ = 0 :=
  (Finset.sum_congr rfl fun i _ ↦ (real_inner_smul_right _ _ _).symm).trans <|
    (inner_sum _ _ _).symm.trans (by rw [hsum, inner_zero_right])

private lemma sum_rankOne_sub_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {L : ℕ} (y a : Fin L → E) (wt : Fin L → ℝ) (c x : E) (hsum : ∑ i, wt i • a i = 0) :
    ∑ i, (wt i * ⟪x, a i⟫_ℝ) • (y i - c) = ∑ i, (wt i * ⟪x, a i⟫_ℝ) • y i := by
  simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, sum_mul_inner_eq_zero hsum x,
    zero_smul, sub_zero]

/-- First-order variational characterization for affinely-optimal containment chains: for any
linear operator `A : E →ₗ[ℝ] E` and vectors `v, w : E`, there exist a contact pair `(y, a)` of `K`
and `c +ᵥ r • L₁` and a contact pair `(z, b)` of `K` and `d +ᵥ R • L₂` satisfying
`⟪a, A y + v⟫ ≤ ⟪b, A z + w⟫` and `⟪a, y - c⟫ = ⟪b, z - d⟫ = 1`. -/
theorem thm_generaldecomp_first_order {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    {K L₁ L₂ : Set E} (hK : Convex.IsConvexBody K) (hL₁ : Convex.IsConvexBody L₁)
    (hL₂ : Convex.IsConvexBody L₂) (h0L₁ : (0 : E) ∈ interior L₁)
    (h0L₂ : (0 : E) ∈ interior L₂) {c d : E} {r R : ℝ}
    (hopt : IsAffinelyOptimal K L₁ L₂ c d r R) (A : E →ₗ[ℝ] E) (v w : E) :
    ∃ y a z b : E,
      IsContactPair K (c +ᵥ (r • L₁)) y a ∧ IsContactPair K (d +ᵥ (R • L₂)) z b ∧
      ⟪a, A y + v⟫_ℝ ≤ ⟪b, A z + w⟫_ℝ ∧ ⟪a, y - c⟫_ℝ = 1 ∧ ⟪b, z - d⟫_ℝ = 1 := by
  obtain ⟨_, hR, hsub₁, hsub₂, _⟩ := isAffinelyOptimal_iff.mp hopt
  obtain ⟨y, a, z, b, hy, ha, hay, hz, hb, hbz, hineq⟩ :=
    thm_generaldecomp_first_order_polar hK hL₁ hL₂ h0L₁ h0L₂ hopt A v w
  exact ⟨y, a, z, b, isContactPair_inner_of_polar hsub₁ hy ha hay,
    isContactPair_outer_of_polar hR hsub₂ hz hb hbz, hineq, hay, hbz⟩

/-- Ader-type decomposition for affinely-optimal containment chains: there exist `N, M ≥ 1` with
`N + M ≤ (Module.finrank ℝ E + 1) ^ 2`, contact pairs `(y i, a i)` of `K` and `c +ᵥ r • L₁`,
contact pairs `(z j, b j)` of `K` and `d +ᵥ R • L₂`, and positive weights `lam i, mu j > 0`
such that the rank-one operators coincide, both weighted normal sums vanish, and the weighted inner
products satisfy `∑ i, lam i * ⟪y i, a i⟫ = ∑ j, mu j * ⟪z j, b j⟫`. -/
theorem thm_generaldecomp_ader {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    {K L₁ L₂ : Set E} (hK : Convex.IsConvexBody K) (hL₁ : Convex.IsConvexBody L₁)
    (hL₂ : Convex.IsConvexBody L₂) (h0L₁ : (0 : E) ∈ interior L₁)
    (h0L₂ : (0 : E) ∈ interior L₂) {c d : E} {r R : ℝ}
    (hopt : IsAffinelyOptimal K L₁ L₂ c d r R) :
    ∃ (N M : ℕ) (y a : Fin N → E) (z b : Fin M → E) (lam : Fin N → ℝ) (mu : Fin M → ℝ),
      0 < N ∧ 0 < M ∧ N + M ≤ (Module.finrank ℝ E + 1) ^ 2 ∧
      (∀ i, IsContactPair K (c +ᵥ (r • L₁)) (y i) (a i)) ∧
      (∀ j, IsContactPair K (d +ᵥ (R • L₂)) (z j) (b j)) ∧
      (∀ i, 0 < lam i) ∧ (∀ j, 0 < mu j) ∧
      (∀ x : E, ∑ i, (lam i * ⟪x, a i⟫_ℝ) • y i = ∑ j, (mu j * ⟪x, b j⟫_ℝ) • z j) ∧
      ∑ i, lam i • a i = 0 ∧ ∑ j, mu j • b j = 0 ∧
      ∑ i, lam i * ⟪y i, a i⟫_ℝ = ∑ j, mu j * ⟪z j, b j⟫_ℝ := by
  classical
  let n := Module.finrank ℝ E
  have hn_pos : 0 < n := Module.finrank_pos
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
  obtain ⟨hr, hR, hsub₁, hsub₂, _⟩ := isAffinelyOptimal_iff.mp hopt
  have h0Kc : (0 : E) ∈ interior ((-c) +ᵥ K) :=
    zero_mem_interior_neg_vadd_of_vadd_smul_subset hr h0L₁ hsub₁
  let mkPairs (S P : Set E) (q : E) : Set (E × E) :=
    ((frontier K ∩ frontier S) ×ˢ frontier P) ∩ {p : E × E | ⟪p.2, p.1 - q⟫_ℝ = 1}
  let SY := mkPairs (c +ᵥ (r • L₁)) (InnerProductSpace.oneSidedPolar ((-c) +ᵥ K)) c
  let SZ := mkPairs (d +ᵥ (R • L₂)) (R⁻¹ • InnerProductSpace.oneSidedPolar L₂) d
  let φY : E × E → FrobSpace E := fun p ↦ rankOneFrob (p.1 - c) p.2
  let φZ : E × E → FrobSpace E := fun p ↦ rankOneFrob (p.1 - d) p.2
  let Yset : Set (FrobSpace E) := φY '' SY
  let Zset : Set (FrobSpace E) := φZ '' SZ
  have hImg_comp (S P : Set E) (hP : IsCompact P) (q : E) :
      IsCompact ((fun p : E × E ↦ rankOneFrob (p.1 - q) p.2) '' mkPairs S P q) :=
    ((((isCompact_frontier_of_isCompact hK.isCompact).inter_right isClosed_frontier).prod
      (isCompact_frontier_of_isCompact hP)).inter_right
      (isClosed_eq (continuous_snd.inner (continuous_fst.sub continuous_const))
        continuous_const)).image
      (continuous_rankOneFrob.comp ((continuous_fst.sub continuous_const).prodMk continuous_snd))
  have hY_comp : IsCompact Yset :=
    hImg_comp _ _ (isCompact_polar_of_body (hK.vadd (-c)) h0Kc) c
  have hZ_comp : IsCompact Zset :=
    hImg_comp _ _ ((isCompact_polar_of_body hL₂ h0L₂).smul R⁻¹) d
  let sndLin : FrobSpace E →ₗ[ℝ] E :=
    { toFun := fun w ↦ (WithLp.ofLp w).snd, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let U : Submodule ℝ (FrobSpace E) := LinearMap.ker sndLin
  have hnot_disj_U : ¬ Disjoint (convexHull ℝ Yset ∩ convexHull ℝ Zset)
      (U : Set (FrobSpace E)) := by
    rw [lem_separation_one_iff_two hY_comp hZ_comp U]
    rintro ⟨u, huU, v₁, hv₁, v₂, hv₂, hsep⟩
    have hu_snd : (WithLp.ofLp u).snd = 0 := huU
    have hv_fst : ∀ v ∈ Uᗮ, (WithLp.ofLp v).fst = 0 := fun v hv ↦ by
      have h0 := (U.mem_orthogonal' v).mp hv (WithLp.toLp 2 ((WithLp.ofLp v).fst, 0)) rfl
      rw [WithLp.prod_inner_apply] at h0; dsimp only at h0
      rwa [inner_zero_right, add_zero, real_inner_self_eq_norm_sq, sq_eq_zero_iff,
        norm_eq_zero] at h0
    let m : MatSpace E := -(WithLp.ofLp u).fst
    let q₁ : E := -(WithLp.ofLp v₁).snd; let q₂ : E := -(WithLp.ofLp v₂).snd
    let A' : E →ₗ[ℝ] E := LinearMap.adjoint (matToOp m)
    obtain ⟨y, a, z, b, hy, ha, hay, hz, hb, hbz, hineq⟩ :=
      thm_generaldecomp_first_order_polar hK hL₁ hL₂ h0L₁ h0L₂ hopt A' (q₁ - A' c) (q₂ - A' d)
    have huv (v : FrobSpace E) (hv : v ∈ Uᗮ) :
        -(u + v) = WithLp.toLp 2 (m, -(WithLp.ofLp v).snd) := WithLp.ofLp_injective _ <| Prod.ext
      (by change -((WithLp.ofLp u).fst + (WithLp.ofLp v).fst) = _; rw [hv_fst v hv, add_zero])
      (by change -((WithLp.ofLp u).snd + (WithLp.ofLp v).snd) = _; rw [hu_snd, zero_add])
    have hlt := hsep (φY (y, a)) ⟨(y, a), ⟨⟨hy, ha⟩, hay⟩, rfl⟩
      (φZ (z, b)) ⟨(z, b), ⟨⟨hz, hb⟩, hbz⟩, rfl⟩
    have hle : ⟪-(u + v₁), φY (y, a)⟫_ℝ ≤ ⟪-(u + v₂), φZ (z, b)⟫_ℝ := by
      rw [huv v₁ hv₁, huv v₂ hv₂, inner_frob_rankOne, inner_frob_rankOne]
      change ⟪a, A' (y - c) + q₁⟫_ℝ ≤ ⟪b, A' (z - d) + q₂⟫_ℝ
      rwa [show A' (y - c) + q₁ = A' y + (q₁ - A' c) by rw [map_sub]; abel,
        show A' (z - d) + q₂ = A' z + (q₂ - A' d) by rw [map_sub]; abel]
    rw [inner_neg_left, inner_neg_left, neg_le_neg_iff] at hle
    exact lt_irrefl _ (hlt.trans_le hle)
  let idV : FrobSpace E := idFrobVec E
  have hidV_norm : ⟪idV, idV⟫_ℝ = (n : ℝ) := inner_idFrobVec_self E
  have hidV_ne : idV ≠ 0 := fun h0 ↦
    hn_ne (by rw [h0, inner_zero_left] at hidV_norm; exact hidV_norm.symm)
  have hidV_U : idV ∈ U := rfl
  let p₀ : FrobSpace E := (n : ℝ)⁻¹ • idV
  have hp₀_U : p₀ ∈ U := U.smul_mem _ hidV_U
  have hp₀_id : ⟪idV, p₀⟫_ℝ = 1 := by rw [real_inner_smul_right, hidV_norm, inv_mul_cancel₀ hn_ne]
  let VH : Submodule ℝ (FrobSpace E) := (Submodule.span ℝ {idV})ᗮ
  let H : AffineSubspace ℝ (FrobSpace E) := AffineSubspace.mk' p₀ VH
  let Asub : AffineSubspace ℝ (FrobSpace E) := AffineSubspace.mk' p₀ (VH ⊓ U)
  have hA_le_H : Asub ≤ H := fun _ hw ↦ AffineSubspace.mem_mk'.mpr (AffineSubspace.mem_mk'.mp hw).1
  have hA_ne : (Asub : Set (FrobSpace E)).Nonempty := ⟨p₀, AffineSubspace.self_mem_mk' _ _⟩
  have hmem_H_iff (w : FrobSpace E) : w ∈ H ↔ ⟪idV, w⟫_ℝ = 1 := by
    rw [AffineSubspace.mem_mk', Submodule.mem_orthogonal_singleton_iff_inner_right, vsub_eq_sub,
      inner_sub_right, hp₀_id, sub_eq_zero]
  have hY_H : Yset ⊆ (H : Set (FrobSpace E)) := by
    rintro _ ⟨⟨y, a⟩, ⟨_, hay⟩, rfl⟩; rwa [SetLike.mem_coe, hmem_H_iff, inner_idFrobVec_rankOne]
  have hZ_H : Zset ⊆ (H : Set (FrobSpace E)) := by
    rintro _ ⟨⟨z, b⟩, ⟨_, hbz⟩, rfl⟩; rwa [SetLike.mem_coe, hmem_H_iff, inner_idFrobVec_rankOne]
  have hnot_disj_A : ¬ Disjoint (convexHull ℝ Yset ∩ convexHull ℝ Zset)
      (Asub : Set (FrobSpace E)) := fun hdisjA ↦ hnot_disj_U <| Set.disjoint_left.mpr
    fun w ⟨hwY, hwZ⟩ hwU ↦ Set.disjoint_left.mp hdisjA ⟨hwY, hwZ⟩ <| AffineSubspace.mem_mk'.mpr
      ⟨AffineSubspace.mem_mk'.mp (convexHull_min hY_H H.convex hwY),
        by simpa [vsub_eq_sub] using U.sub_mem hwU hp₀_U⟩
  obtain ⟨hfin_Mat, hfin_Frob⟩ := finrank_frobSpace E
  have hfin_U : Module.finrank ℝ U = n * n := by
    let eU : MatSpace E ≃ₗ[ℝ] U :=
      { toFun := fun m ↦ ⟨WithLp.toLp 2 (m, 0), rfl⟩
        map_add' := fun _ _ ↦ Subtype.ext (WithLp.ofLp_injective _ (Prod.ext rfl (add_zero 0).symm))
        map_smul' := fun c _ ↦
          Subtype.ext (WithLp.ofLp_injective _ (Prod.ext rfl (smul_zero c).symm))
        invFun := fun u ↦ (WithLp.ofLp u.1).fst, left_inv := fun _ ↦ rfl
        right_inv := fun u ↦ Subtype.ext (WithLp.ofLp_injective _ (Prod.ext rfl u.2.symm)) }
    rw [← eU.finrank_eq, hfin_Mat]
  have hsum_VH : 1 + Module.finrank ℝ VH = n * n + n := by
    have hsum := (Submodule.span ℝ {idV}).finrank_add_finrank_orthogonal
    rwa [finrank_span_singleton hidV_ne, hfin_Frob] at hsum
  have hsum_VAU : (n * n + n) + Module.finrank ℝ (VH ⊓ U : Submodule ℝ (FrobSpace E)) =
      Module.finrank ℝ VH + n * n := by
    have hsup_top : VH ⊔ U = ⊤ := eq_top_iff.mpr fun w _ ↦ by
      let α : ℝ := ⟪idV, w⟫_ℝ / (n : ℝ)
      have hw_VH : w - α • idV ∈ VH := by
        rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right,
          real_inner_smul_right, hidV_norm, div_mul_cancel₀ _ hn_ne, sub_self]
      exact (sub_add_cancel w (α • idV)) ▸ Submodule.add_mem_sup hw_VH (U.smul_mem α hidV_U)
    have hsup_inf := Submodule.finrank_sup_add_finrank_inf_eq VH U
    rwa [hsup_top, finrank_top, hfin_Frob, hfin_U] at hsup_inf
  have hdim_bound : 2 * (Module.finrank ℝ H.direction + 1) - Module.finrank ℝ Asub.direction =
      (n + 1) ^ 2 := by
    rw [AffineSubspace.direction_mk' p₀ VH, AffineSubspace.direction_mk' p₀ (VH ⊓ U)]
    have : 1 ≤ n * n := Nat.mul_pos hn_pos hn_pos
    have : (n + 1) ^ 2 = n * n + 2 * n + 1 := by ring
    omega
  have hhelly :=
    mt (lem_separation_affine_helly_relative hY_comp hZ_comp hA_le_H hA_ne hY_H hZ_H).mpr
      hnot_disj_A
  push Not at hhelly
  obtain ⟨Y', Z', hY'_sub, hZ'_sub, hcard_YZ, hnot_disj_fin⟩ := hhelly
  rw [hdim_bound] at hcard_YZ
  obtain ⟨w₀, ⟨hw₀Y, hw₀Z⟩, hw₀A⟩ := Set.not_disjoint_iff.mp hnot_disj_fin
  have hw₀U : (WithLp.ofLp w₀).snd = 0 := by
    change w₀ ∈ U; simpa using U.add_mem (AffineSubspace.mem_mk'.mp hw₀A).2 hp₀_U
  obtain ⟨N, qY, lam, hN_pos, hN_le, hqY_mem, hlam_pos, hqY_sum⟩ := extract_pos_convex_comb hw₀Y
  obtain ⟨M, qZ, mu, hM_pos, hM_le, hqZ_mem, hmu_pos, hqZ_sum⟩ := extract_pos_convex_comb hw₀Z
  have hpY_spec (i : Fin N) := (hY'_sub (hqY_mem i)).choose_spec
  have hpZ_spec (j : Fin M) := (hZ'_sub (hqZ_mem j)).choose_spec
  let y : Fin N → E := fun i ↦ (hY'_sub (hqY_mem i)).choose.1
  let a : Fin N → E := fun i ↦ (hY'_sub (hqY_mem i)).choose.2
  let z : Fin M → E := fun j ↦ (hZ'_sub (hqZ_mem j)).choose.1
  let b : Fin M → E := fun j ↦ (hZ'_sub (hqZ_mem j)).choose.2
  have hsum_Y_eq : ∑ i : Fin N, lam i • rankOneFrob (y i - c) (a i) = w₀ :=
    (Finset.sum_congr rfl fun i _ ↦ congrArg (lam i • ·) (hpY_spec i).2).trans hqY_sum
  have hsum_Z_eq : ∑ j : Fin M, mu j • rankOneFrob (z j - d) (b j) = w₀ :=
    (Finset.sum_congr rfl fun j _ ↦ congrArg (mu j • ·) (hpZ_spec j).2).trans hqZ_sum
  have hsum_a : ∑ i : Fin N, lam i • a i = 0 := by
    have h1 := congrArg sndLin hsum_Y_eq; simp only [map_sum, map_smul] at h1; exact h1.trans hw₀U
  have hsum_b : ∑ j : Fin M, mu j • b j = 0 := by
    have h1 := congrArg sndLin hsum_Z_eq; simp only [map_sum, map_smul] at h1; exact h1.trans hw₀U
  have h_op_eq : ∀ x : E, ∑ i, (lam i * ⟪x, a i⟫_ℝ) • y i = ∑ j, (mu j * ⟪x, b j⟫_ℝ) • z j := by
    let B := stdOrthonormalBasis ℝ E
    have hB_eq (k : Fin n) : ∑ i, (lam i * ⟪B k, a i⟫_ℝ) • (y i - c) =
        ∑ j, (mu j * ⟪B k, b j⟫_ℝ) • (z j - d) := by
      let evalK : FrobSpace E →ₗ[ℝ] E :=
        { toFun := fun w ↦ (WithLp.ofLp (WithLp.ofLp w).fst) k
          map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      have hEqK := congrArg evalK (hsum_Y_eq.trans hsum_Z_eq.symm)
      simp only [map_sum, map_smul] at hEqK; simpa [evalK, rankOneFrob, B, smul_smul] using hEqK
    intro x
    rw [← sum_rankOne_sub_eq y a lam c x hsum_a, ← sum_rankOne_sub_eq z b mu d x hsum_b,
      ← B.sum_repr' x]
    have hexp (L : ℕ) (w u : Fin L → E) (wt : Fin L → ℝ) :
        ∑ i, (wt i * ⟪∑ k : Fin n, ⟪B k, x⟫_ℝ • B k, u i⟫_ℝ) • w i =
          ∑ k : Fin n, ⟪B k, x⟫_ℝ • ∑ i, (wt i * ⟪B k, u i⟫_ℝ) • w i := by
      simp only [sum_inner, real_inner_smul_left, Finset.mul_sum, Finset.sum_smul, Finset.smul_sum,
        smul_smul]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring_nf
    rw [hexp N (fun i ↦ y i - c) a lam, hexp M (fun j ↦ z j - d) b mu]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [hB_eq k]
  exact ⟨N, M, y, a, z, b, lam, mu, hN_pos, hM_pos, (add_le_add hN_le hM_le).trans hcard_YZ,
    fun i ↦ isContactPair_inner_of_polar hsub₁ (hpY_spec i).1.1.1 (hpY_spec i).1.1.2
      (hpY_spec i).1.2,
    fun j ↦ isContactPair_outer_of_polar hR hsub₂ (hpZ_spec j).1.1.1 (hpZ_spec j).1.1.2
      (hpZ_spec j).1.2,
    hlam_pos, hmu_pos, h_op_eq, hsum_a, hsum_b, sum_mul_inner_eq_of_sum_rankOne_eq h_op_eq⟩

/-- General John-type / Ader-type optimality theorem for affinely-optimal containment chains
`c +ᵥ r • L₁ ⊆ K ⊆ d +ᵥ R • L₂` of convex bodies with `0 ∈ interior L₁ ∩ interior L₂`:
combines the first-order contact-pair inequality for arbitrary `(A, v, w)` with the existence of an
Ader decomposition with zero-barycenter normals, equal trace sums, and at most `(dim E + 1) ^ 2`
total contact pairs. -/
theorem thm_generaldecomp {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    {K L₁ L₂ : Set E} (hK : Convex.IsConvexBody K) (hL₁ : Convex.IsConvexBody L₁)
    (hL₂ : Convex.IsConvexBody L₂) (h0L₁ : (0 : E) ∈ interior L₁)
    (h0L₂ : (0 : E) ∈ interior L₂) {c d : E} {r R : ℝ}
    (hopt : IsAffinelyOptimal K L₁ L₂ c d r R) :
    (∀ (A : E →ₗ[ℝ] E) (v w : E), ∃ y a z b : E,
      IsContactPair K (c +ᵥ (r • L₁)) y a ∧ IsContactPair K (d +ᵥ (R • L₂)) z b ∧
      ⟪a, A y + v⟫_ℝ ≤ ⟪b, A z + w⟫_ℝ ∧ ⟪a, y - c⟫_ℝ = 1 ∧ ⟪b, z - d⟫_ℝ = 1) ∧
    (∃ (N M : ℕ) (y a : Fin N → E) (z b : Fin M → E) (lam : Fin N → ℝ) (mu : Fin M → ℝ),
      0 < N ∧ 0 < M ∧ N + M ≤ (Module.finrank ℝ E + 1) ^ 2 ∧
      (∀ i, IsContactPair K (c +ᵥ (r • L₁)) (y i) (a i)) ∧
      (∀ j, IsContactPair K (d +ᵥ (R • L₂)) (z j) (b j)) ∧
      (∀ i, 0 < lam i) ∧ (∀ j, 0 < mu j) ∧
      (∀ x : E, ∑ i, (lam i * ⟪x, a i⟫_ℝ) • y i = ∑ j, (mu j * ⟪x, b j⟫_ℝ) • z j) ∧
      ∑ i, lam i • a i = 0 ∧ ∑ j, mu j • b j = 0 ∧
      ∑ i, lam i * ⟪y i, a i⟫_ℝ = ∑ j, mu j * ⟪z j, b j⟫_ℝ) :=
  ⟨thm_generaldecomp_first_order hK hL₁ hL₂ h0L₁ h0L₂ hopt,
    thm_generaldecomp_ader hK hL₁ hL₂ h0L₁ h0L₂ hopt⟩

/-- Every affinely-optimal containment chain `c +ᵥ r • L₁ ⊆ K ⊆ d +ᵥ R • L₂` of convex bodies
with `0 ∈ interior L₁ ∩ interior L₂` admits an Ader decomposition `IsAderDecompAt` for some linear
operator `M : E →ₗ[ℝ] E`. -/
theorem exists_isAderDecompAt_of_isAffinelyOptimal {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    {K L₁ L₂ : Set E} (hK : Convex.IsConvexBody K) (hL₁ : Convex.IsConvexBody L₁)
    (hL₂ : Convex.IsConvexBody L₂) (h0L₁ : (0 : E) ∈ interior L₁)
    (h0L₂ : (0 : E) ∈ interior L₂) {c d : E} {r R : ℝ}
    (hopt : IsAffinelyOptimal K L₁ L₂ c d r R) :
    ∃ M : E →ₗ[ℝ] E, IsAderDecompAt (c +ᵥ (r • L₁)) K (d +ᵥ (R • L₂)) M := by
  obtain ⟨N, K', y, a, z, b, lam, mu, hN, hK', _, hcp₁, hcp₂, hlam, hmu, hop, hsa, hsb, _⟩ :=
    thm_generaldecomp_ader hK hL₁ hL₂ h0L₁ h0L₂ hopt
  let M_op : E →ₗ[ℝ] E :=
    { toFun := fun x ↦ ∑ i, (lam i * ⟪x, a i⟫_ℝ) • y i
      map_add' := fun _ _ ↦ by simp only [inner_add_left, mul_add, add_smul, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by
        simp only [real_inner_smul_left, RingHom.id_apply, Finset.smul_sum, smul_smul]
        exact Finset.sum_congr rfl fun i _ ↦ congrArg (· • y i) (by ring) }
  exact ⟨M_op, isAderDecompAt_iff.mpr ⟨N, K', y, a, z, b, lam, mu, hN, hK', hcp₁, hcp₂,
    hlam, hmu, fun _ ↦ rfl, fun x ↦ (hop x).symm, hsa, hsb⟩⟩

end GeneralDecomp

section AffineDecomp

private lemma isAderDecompAt_image_affineEquiv {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (e : E ≃ᵃ[ℝ] E)
    {S₁ K S₂ : Set E} {M : E →ₗ[ℝ] E} (h : IsAderDecompAt S₁ K S₂ M) :
    IsAderDecompAt (e '' S₁) (e '' K) (e '' S₂)
      ((e.linear : E →ₗ[ℝ] E) ∘ₗ M ∘ₗ (e.linear.symm : E →ₗ[ℝ] E)) := by
  rw [isAderDecompAt_iff] at h ⊢
  obtain ⟨N, K', y, a, z, b, lam, mu, hN, hK', hcp₁, hcp₂, hlam, hmu, hM₁, hM₂, hsa, hsb⟩ := h
  let adj : E →ₗ[ℝ] E := LinearMap.adjoint (e.linear.symm : E →ₗ[ℝ] E)
  have he_apply (u : E) : e u = e.linear u + e 0 := by simpa [vadd_eq_add] using e.map_vadd 0 u
  have hop_img (L : ℕ) (w u : Fin L → E) (wt : Fin L → ℝ) (hwt_u : ∑ i, wt i • u i = 0)
      (hM : ∀ x : E, ∑ i, (wt i * ⟪x, u i⟫_ℝ) • w i = M x) (x : E) :
      ∑ i, (wt i * ⟪x, adj (u i)⟫_ℝ) • e (w i) =
        ((e.linear : E →ₗ[ℝ] E) ∘ₗ M ∘ₗ (e.linear.symm : E →ₗ[ℝ] E)) x := by
    have hterm (i : Fin L) : (wt i * ⟪x, adj (u i)⟫_ℝ) • e (w i) =
        (wt i * ⟪e.linear.symm x, u i⟫_ℝ) • e.linear (w i) +
          (wt i * ⟪e.linear.symm x, u i⟫_ℝ) • e 0 := by
      rw [LinearMap.adjoint_inner_right _ x (u i), LinearEquiv.coe_coe, he_apply (w i), smul_add]
    simp_rw [hterm]
    simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply]
    rw [Finset.sum_add_distrib, ← Finset.sum_smul, sum_mul_inner_eq_zero hwt_u (e.linear.symm x),
      zero_smul, add_zero, ← hM (e.linear.symm x), map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ (map_smul e.linear _ (w i)).symm
  refine ⟨N, K', fun i ↦ e (y i), fun i ↦ adj (a i), fun j ↦ e (z j), fun j ↦ adj (b j),
    lam, mu, hN, hK',
    fun i ↦ (isContactPair_image_affineEquiv_iff e K S₁ (y i) (a i)).mpr (hcp₁ i),
    fun j ↦ (isContactPair_image_affineEquiv_iff e K S₂ (z j) (b j)).mpr (hcp₂ j),
    hlam, hmu, hop_img N y a lam hsa hM₁, hop_img K' z b mu hsb hM₂,
    by simp only [← map_smul, ← map_sum, hsa, map_zero],
    by simp only [← map_smul, ← map_sum, hsb, map_zero]⟩

/-- Affine equivariance of `IsAderDecompAt`: an affine equivalence `e : E ≃ᵃ[ℝ] E` transforms an
Ader decomposition of `S₁ ⊆ K ⊆ S₂` with operator `M` into an Ader decomposition of
`e '' S₁ ⊆ e '' K ⊆ e '' S₂` with conjugated operator `e.linear ∘ₗ M ∘ₗ e.linear.symm`, and
conversely. -/
theorem isAderDecompAt_image_affineEquiv_iff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (e : E ≃ᵃ[ℝ] E)
    (S₁ K S₂ : Set E) (M : E →ₗ[ℝ] E) :
    IsAderDecompAt (e '' S₁) (e '' K) (e '' S₂)
        ((e.linear : E →ₗ[ℝ] E) ∘ₗ M ∘ₗ (e.linear.symm : E →ₗ[ℝ] E)) ↔
      IsAderDecompAt S₁ K S₂ M := by
  refine ⟨fun h ↦ ?_, isAderDecompAt_image_affineEquiv e⟩
  have h' := isAderDecompAt_image_affineEquiv e.symm h
  have himg (S : Set E) : e.symm '' (e '' S) = S := by ext; simp
  rwa [himg S₁, himg K, himg S₂, show (e.symm.linear : E →ₗ[ℝ] E) ∘ₗ
      ((e.linear : E →ₗ[ℝ] E) ∘ₗ M ∘ₗ (e.linear.symm : E →ₗ[ℝ] E)) ∘ₗ
      (e.symm.linear.symm : E →ₗ[ℝ] E) = M by ext; simp] at h'

/-- Behavior of Ader decompositions of containment chains `c +ᵥ r • L₁ ⊆ K ⊆ d +ᵥ R • L₂` under
invertible affine operators `T x = B x + v`: an Ader decomposition with operator `A` exists for the
original chain if and only if an Ader decomposition with conjugated operator `B ∘ₗ A ∘ₗ B.symm`
exists for `T '' (c +ᵥ r • L₁) ⊆ T '' K ⊆ T '' (d +ᵥ R • L₂)` (valid for arbitrary sets `K, L₁, L₂`
and scalars `r, R`, and in particular for convex-body containment chains with `r, R > 0`). -/
theorem lem_aff_decomp {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (K L₁ L₂ : Set E) (c d : E) (r R : ℝ)
    (B : E ≃ₗ[ℝ] E) (v : E) (A : E →ₗ[ℝ] E) :
    let T : E ≃ᵃ[ℝ] E := B.toAffineEquiv.trans (AffineEquiv.constVAdd ℝ E v)
    IsAderDecompAt (c +ᵥ (r • L₁)) K (d +ᵥ (R • L₂)) A ↔
      IsAderDecompAt (T '' (c +ᵥ (r • L₁))) (T '' K) (T '' (d +ᵥ (R • L₂)))
        ((B : E →ₗ[ℝ] E) ∘ₗ A ∘ₗ (B.symm : E →ₗ[ℝ] E)) := by
  intro T
  have hT_lin : T.linear = B := by
    ext x; have h1 : T x = T.linear x + T 0 := by simpa [vadd_eq_add] using T.map_vadd 0 x
    rw [show T x = v + B x by simp [T, vadd_eq_add], show T 0 = v by simp [T]] at h1
    exact add_right_cancel (by rw [add_comm v (B x)] at h1; exact h1.symm)
  exact hT_lin ▸ (isAderDecompAt_image_affineEquiv_iff T (c +ᵥ (r • L₁)) K (d +ᵥ (R • L₂)) A).symm

end AffineDecomp
end Papers.arxiv_2602_14847
