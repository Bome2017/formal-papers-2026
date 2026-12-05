module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eugenio Clerico, "Sequential testing of
   conditionally constrained hypotheses", arXiv:2606.06769 (v2),
   https://arxiv.org/abs/2606.06769v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_06769.MainTheorem
public import Papers.arxiv_2606_06769.MinimalCompleteDefs

import PaperLib.SetTheory.Descriptive.ArseninKunugui.Corollaries
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Semicontinuity.Basic
import TauCeti.Analysis.Convex.Intrinsic

/-!
# Minimal Complete Classes of E-Variables and E-Processes (`sec:minimal`)

Formalization of Section 5 (`sec:minimal`) and Appendix E (`app:proof_mcc`) of
`arXiv:2606.06769v2`: Borel measurability of `Λ_{Φ, S}^⋆`, existence of a Borel maximal selector
`J : Λ_{Φ, S} → Λ_{Φ, S}^⋆` (`lem:mcc`), minimal completeness of `ℰ_{Λ_{Φ, S}^⋆}` and
`ℰ_{Λ_{Φ, S}^⋆}^∞` (`prop:mcc`), and equality-constraint collapse (`cor:mcc`).

## Main declarations

- `Papers.arxiv_2606_06769.isClosed_affineParamSet`,
  `Papers.arxiv_2606_06769.measurableSet_affineParamSet`
- `Papers.arxiv_2606_06769.measurableSet_maxAffineParamSet`,
  `Papers.arxiv_2606_06769.exists_borel_selector_maxAffineParamSet`,
  `Papers.arxiv_2606_06769.exists_borel_selector_maxAffineParamSet_subtype` (`lem:mcc`)
- `Papers.arxiv_2606_06769.isMinimalCompleteEVarClass_maxSingleAffineEVarClass`,
  `Papers.arxiv_2606_06769.isMaximalSeqEProcess_seqAffineProcess_of_isMaxSeqAffineParam`,
  `Papers.arxiv_2606_06769.isMinimalCompleteEProcClass_maxSeqAffineEProcessClass`,
  `Papers.arxiv_2606_06769.mem_maxSingleAffineEVarClass_iff_isMaximal`,
  `Papers.arxiv_2606_06769.mem_maxSeqAffineEProcessClass_iff_isMaximal` (`prop:mcc`)
- `Papers.arxiv_2606_06769.maxAffineParamSet_eq_affineParamSet_of_singleton`,
  `Papers.arxiv_2606_06769.isMinimalCompleteEVarClass_singleAffineEVarClass_of_singleton`,
  `Papers.arxiv_2606_06769.isMinimalCompleteEProcClass_seqAffineEProcessClass_of_singleton`
  (`cor:mcc`)
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal RealInnerProductSpace

namespace Papers.arxiv_2606_06769

section AffineParamTopology

private lemma continuous_dotProduct_left {m : ℕ} (y : Fin m → ℝ) :
    Continuous fun lam : Fin m → ℝ ↦ lam ⬝ᵥ y := by
  simp only [dotProduct]
  fun_prop

private lemma continuous_dotProduct_right {m : ℕ} (lam : Fin m → ℝ) :
    Continuous fun y : Fin m → ℝ ↦ lam ⬝ᵥ y := by
  simp only [dotProduct]
  fun_prop

/-- The affine parameter set `Λ_{Φ, S}` is closed in `ℝ^m`. -/
theorem isClosed_affineParamSet {X : Type*} [MeasurableSpace X] {m : ℕ}
    (Phi : X → Fin m → ℝ) (S : Set (Fin m → ℝ)) : IsClosed (affineParamSet Phi S) := by
  let A : Set (Fin m → ℝ) := S ∩ (affineSpan ℝ (Phi '' effDomain Phi S) : Set (Fin m → ℝ))
  have heq : affineParamSet Phi S =
      ⋂ x ∈ effDomain Phi S, ⋂ y ∈ A, {lam : Fin m → ℝ | lam ⬝ᵥ y ≤ 1 + lam ⬝ᵥ Phi x} := by
    ext lam
    simp only [mem_affineParamSet_iff, Set.mem_iInter, Set.mem_ofPred_eq, supportFun_apply, A]
    exact ⟨fun h x hx y hy ↦ EReal.coe_le_coe_iff.mp
        ((le_biSup (fun z ↦ ((lam ⬝ᵥ z : ℝ) : EReal)) hy).trans (h x hx)),
      fun h x hx ↦ iSup₂_le fun y hy ↦ EReal.coe_le_coe_iff.mpr (h x hx y hy)⟩
  rw [heq]
  refine isClosed_biInter fun x _ ↦ isClosed_biInter fun y _ ↦
    isClosed_le (continuous_dotProduct_left y) (continuous_const.add (continuous_dotProduct_left _))

/-- The affine parameter set `Λ_{Φ, S}` is Borel measurable in `ℝ^m`. -/
theorem measurableSet_affineParamSet {X : Type*} [MeasurableSpace X] {m : ℕ}
    (Phi : X → Fin m → ℝ) (S : Set (Fin m → ℝ)) : MeasurableSet (affineParamSet Phi S) :=
  (isClosed_affineParamSet Phi S).measurableSet

end AffineParamTopology

section MccHelpers

private noncomputable def norm2 {m : ℕ} (v : Fin m → ℝ) : ℝ := Real.sqrt (v ⬝ᵥ v)

private lemma dotProduct_self_nonneg {m : ℕ} (v : Fin m → ℝ) : 0 ≤ v ⬝ᵥ v := by
  rw [dotProduct]; exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (v i)

private lemma norm2_eq_zero_iff {m : ℕ} {v : Fin m → ℝ} : norm2 v = 0 ↔ v = 0 := by
  rw [norm2, Real.sqrt_eq_zero (dotProduct_self_nonneg v)]
  simp only [dotProduct, Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ mul_self_nonneg (v i)]
  exact ⟨fun h ↦ funext fun i ↦ mul_self_eq_zero.mp (h i (Finset.mem_univ i)),
    fun h i _ ↦ by rw [h, Pi.zero_apply, mul_zero]⟩

private lemma norm2_smul {m : ℕ} (c : ℝ) (v : Fin m → ℝ) : norm2 (c • v) = |c| * norm2 v := by
  have hdot : (c • v) ⬝ᵥ (c • v) = c ^ 2 * (v ⬝ᵥ v) := by
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← sq]
  rw [norm2, hdot, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs, norm2]

private lemma norm_le_norm2 {m : ℕ} (v : Fin m → ℝ) : ‖v‖ ≤ norm2 v := by
  rw [norm2, pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
  intro i
  rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
  refine Real.sqrt_le_sqrt ?_
  rw [sq]; exact Finset.single_le_sum (fun j _ ↦ mul_self_nonneg (v j)) (Finset.mem_univ i)

private lemma supportFun_ne_bot_of_nonempty {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    {m : ℕ} {Phi : X → Fin m → ℝ} (hPhi : Measurable Phi) {S : Set (Fin m → ℝ)}
    (hS_conv : Convex ℝ S) (hne : (singleHyp Phi S).Nonempty) (lam : Fin m → ℝ) :
    supportFun Phi S lam ≠ ⊥ := by
  obtain ⟨P, hP⟩ := hne
  have hP_compl := measure_effDomain_compl_eq_zero hPhi hS_conv hP
  obtain ⟨_, hP_int, hP_S⟩ := mem_singleHyp_iff.mp hP
  have hmean_aff :
      (∫ x, Phi x ∂P) ∈ (affineSpan ℝ (Phi '' effDomain Phi S) : Set (Fin m → ℝ)) :=
    convexHull_min (subset_affineSpan ℝ _) (affineSpan ℝ _).convex
      (integral_mem_convexHull_image hPhi (measurableSet_effDomain hPhi hS_conv) hP_int hP_compl)
  have hle_sup : ((lam ⬝ᵥ ∫ x, Phi x ∂P : ℝ) : EReal) ≤ supportFun Phi S lam :=
    supportFun_apply Phi S lam ▸ le_biSup (fun w ↦ ((lam ⬝ᵥ w : ℝ) : EReal)) ⟨hP_S, hmean_aff⟩
  intro h; rw [h] at hle_sup; exact EReal.coe_ne_bot _ (le_bot_iff.mp hle_sup)

private lemma supportFun_ne_bot_and_ne_top {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    {m : ℕ} {Phi : X → Fin m → ℝ} (hPhi : Measurable Phi) {S : Set (Fin m → ℝ)}
    (hS_conv : Convex ℝ S) (hne : (singleHyp Phi S).Nonempty) {lam : Fin m → ℝ}
    (hlam : lam ∈ affineParamSet Phi S) :
    supportFun Phi S lam ≠ ⊥ ∧ supportFun Phi S lam ≠ ⊤ := by
  refine ⟨supportFun_ne_bot_of_nonempty hPhi hS_conv hne lam, fun h ↦ ?_⟩
  obtain ⟨x₀, hx₀⟩ := nonempty_effDomain_of_singleHyp_nonempty hPhi hne
  have hsup_le := mem_affineParamSet_iff.mp hlam x₀ hx₀
  rw [h] at hsup_le; exact EReal.coe_ne_top _ (top_le_iff.mp hsup_le)

private lemma singleAffineEVar_ne_top_of_mem {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    {m : ℕ} {Phi : X → Fin m → ℝ} (hPhi : Measurable Phi) {S : Set (Fin m → ℝ)}
    (hS_conv : Convex ℝ S) {lam : Fin m → ℝ} (hlam : lam ∈ affineParamSet Phi S)
    {x : X} (hx : x ∈ effDomain Phi S) : singleAffineEVar Phi S lam x ≠ ⊤ := by
  obtain ⟨P, hP, _⟩ := mem_effDomain_iff.mp hx
  obtain ⟨hbot, htop⟩ := supportFun_ne_bot_and_ne_top hPhi hS_conv ⟨P, hP⟩ hlam
  rw [singleAffineEVar_of_mem_of_ne hx hbot htop]; exact ENNReal.ofReal_ne_top

private lemma singleAffineEVar_le_iff_of_mem {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    {m : ℕ} {Phi : X → Fin m → ℝ} (hPhi : Measurable Phi) {S : Set (Fin m → ℝ)}
    (hS_conv : Convex ℝ S) (hne : (singleHyp Phi S).Nonempty) {lam eta : Fin m → ℝ}
    (hlam : lam ∈ affineParamSet Phi S) (heta : eta ∈ affineParamSet Phi S) :
    (∀ x : X, singleAffineEVar Phi S lam x ≤ singleAffineEVar Phi S eta x) ↔
      ∀ x ∈ effDomain Phi S,
        (supportFun Phi S eta).toReal - (supportFun Phi S lam).toReal ≤ (eta - lam) ⬝ᵥ Phi x := by
  obtain ⟨hbot_l, htop_l⟩ := supportFun_ne_bot_and_ne_top hPhi hS_conv hne hlam
  obtain ⟨hbot_e, htop_e⟩ := supportFun_ne_bot_and_ne_top hPhi hS_conv hne heta
  have hcoe_e := EReal.coe_toReal htop_e hbot_e
  refine ⟨fun hle x hx ↦ ?_, fun hle x ↦ ?_⟩
  · have h1 := hle x
    rw [singleAffineEVar_of_mem_of_ne hx hbot_l htop_l,
      singleAffineEVar_of_mem_of_ne hx hbot_e htop_e] at h1
    have hnonneg : 0 ≤ 1 + eta ⬝ᵥ Phi x - (supportFun Phi S eta).toReal := by
      have hmem := mem_affineParamSet_iff.mp heta x hx
      rw [← hcoe_e, EReal.coe_le_coe_iff] at hmem; exact sub_nonneg.mpr hmem
    have hreal := (ENNReal.ofReal_le_ofReal_iff hnonneg).mp h1
    rw [sub_dotProduct]
    have h2 := le_sub_iff_add_le.mp hreal
    rw [sub_add_eq_add_sub, add_assoc 1, add_sub_assoc, add_sub_assoc] at h2
    have h3 := le_of_add_le_add_left h2
    rw [add_comm] at h3
    exact le_sub_iff_add_le.mpr h3
  · by_cases hx : x ∈ effDomain Phi S
    · rw [singleAffineEVar_of_mem_of_ne hx hbot_l htop_l,
        singleAffineEVar_of_mem_of_ne hx hbot_e htop_e]
      refine ENNReal.ofReal_le_ofReal ?_
      have hx_le := hle x hx; rw [sub_dotProduct] at hx_le
      rw [le_sub_iff_add_le, sub_add_eq_add_sub, sub_le_iff_le_add] at hx_le
      rw [le_sub_iff_add_le, sub_add_eq_add_sub, sub_le_iff_le_add,
        add_assoc 1, add_assoc 1, add_comm (lam ⬝ᵥ Phi x)]
      exact add_le_add le_rfl hx_le
    · rw [singleAffineEVar_of_notMem hx, singleAffineEVar_of_notMem hx]

private lemma exists_center_intrinsicInterior {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    {m : ℕ} {Phi : X → Fin m → ℝ} (hPhi : Measurable Phi) {S : Set (Fin m → ℝ)}
    (hS_conv : Convex ℝ S) (hne : (singleHyp Phi S).Nonempty) :
    ∃ (zStar : Fin m → ℝ) (r : ℝ),
      zStar ∈ S ∧ zStar ∈ convexHull ℝ (Phi '' effDomain Phi S) ∧
      zStar ∈ (affineSpan ℝ (Phi '' effDomain Phi S) : Set (Fin m → ℝ)) ∧ 0 < r ∧
      ∀ v ∈ vectorSpan ℝ (Phi '' effDomain Phi S), norm2 v ≤ r →
        zStar + v ∈ convexHull ℝ (Phi '' effDomain Phi S) := by
  obtain ⟨_, F, _, _, ⟨zStar, hzS, hz_Fint⟩, hF_hull, hXP⟩ :=
    exists_face_effDomain_eq hPhi hS_conv hne
  have hC_eq : convexHull ℝ (Phi '' effDomain Phi S) = F := by
    rw [hXP, Set.image_preimage_eq_inter_range, Set.inter_comm, ← hF_hull]
  have hz_Cint : zStar ∈ intrinsicInterior ℝ (convexHull ℝ (Phi '' effDomain Phi S)) := by
    rwa [hC_eq]
  have hz_C := intrinsicInterior_subset hz_Cint
  have hz_aff : zStar ∈ (affineSpan ℝ (Phi '' effDomain Phi S) : Set (Fin m → ℝ)) := by
    rw [← affineSpan_convexHull (𝕜 := ℝ) (Phi '' effDomain Phi S)]
    exact subset_affineSpan ℝ _ hz_C
  obtain ⟨r₀, hr₀_pos, hr₀_ball⟩ := Metric.mem_nhds_iff.mp
    (TauCeti.setOf_add_mem_mem_nhds_of_mem_intrinsicInterior hz_Cint)
  refine ⟨zStar, r₀ / 2, hzS, hz_C, hz_aff, half_pos hr₀_pos, fun v hv hnorm ↦ ?_⟩
  have hv_dir : v ∈ (affineSpan ℝ (convexHull ℝ (Phi '' effDomain Phi S))).direction := by
    rw [affineSpan_convexHull (𝕜 := ℝ) (Phi '' effDomain Phi S), direction_affineSpan]
    exact hv
  let vDir : (affineSpan ℝ (convexHull ℝ (Phi '' effDomain Phi S))).direction := ⟨v, hv_dir⟩
  exact hr₀_ball (by
    change vDir ∈ Metric.ball 0 r₀
    rw [Metric.mem_ball, dist_zero_right]
    exact (norm_le_norm2 v).trans_lt (hnorm.trans_lt (half_lt_self hr₀_pos)))

private lemma exists_orth_proj_affineParamSet {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    {m : ℕ} {Phi : X → Fin m → ℝ} (hPhi : Measurable Phi) {S : Set (Fin m → ℝ)}
    (hS_conv : Convex ℝ S) (hne : (singleHyp Phi S).Nonempty) {zStar : Fin m → ℝ}
    (hz_aff : zStar ∈ (affineSpan ℝ (Phi '' effDomain Phi S) : Set (Fin m → ℝ)))
    (lam eta' : Fin m → ℝ) (heta' : eta' ∈ affineParamSet Phi S) :
    ∃ eta ∈ affineParamSet Phi S, eta - lam ∈ vectorSpan ℝ (Phi '' effDomain Phi S) ∧
      singleAffineEVar Phi S eta = singleAffineEVar Phi S eta' := by
  let e := EuclideanSpace.equiv (Fin m) ℝ
  let V : Submodule ℝ (Fin m → ℝ) := vectorSpan ℝ (Phi '' effDomain Phi S)
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin m)) := V.comap e.toLinearMap
  have : CompleteSpace W := completeSpace_coe_iff_isComplete.mpr
    (Submodule.isClosed_of_finiteDimensional W).isComplete
  let dE := e.symm (eta' - lam); let dV := W.starProjection dE
  let eta : Fin m → ℝ := lam + e dV; let xi : Fin m → ℝ := eta' - eta
  have heta_V : eta - lam ∈ V := by
    rw [show eta - lam = e dV by dsimp only [eta]; rw [add_sub_cancel_left]]
    exact W.starProjection_apply_mem dE
  have hxi_orth : ∀ v ∈ V, xi ⬝ᵥ v = 0 := fun v hv ↦ by
    have hinner : ⟪dE - dV, e.symm v⟫ = 0 :=
      Submodule.inner_left_of_mem_orthogonal
        (by change e (e.symm v) ∈ V; rwa [e.apply_symm_apply])
        (W.sub_starProjection_mem_orthogonal dE)
    have hxi_eq : e (dE - dV) = xi := by
      rw [map_sub, e.apply_symm_apply]
      exact (sub_add_eq_sub_sub eta' lam (e dV)).symm
    have hdot : ⟪dE - dV, e.symm v⟫ = xi ⬝ᵥ v := by
      rw [PiLp.inner_apply]; simp only [dotProduct, RCLike.inner_apply', conj_trivial]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change (dE - dV) i * (e.symm v) i = xi i * v i
      rw [show (dE - dV) i = (e (dE - dV)) i from rfl, hxi_eq,
        show (e.symm v) i = (e (e.symm v)) i from rfl, e.apply_symm_apply]
    rwa [hdot] at hinner
  have heta'_eq (z : Fin m → ℝ)
      (hz : z ∈ (affineSpan ℝ (Phi '' effDomain Phi S) : Set (Fin m → ℝ))) :
      eta' ⬝ᵥ z = eta ⬝ᵥ z + xi ⬝ᵥ zStar := by
    have hz_dir : z - zStar ∈ V := by
      dsimp only [V]
      rw [← direction_affineSpan ℝ]
      exact AffineSubspace.vsub_mem_direction hz hz_aff
    have h0 := hxi_orth (z - zStar) hz_dir
    rw [dotProduct_sub] at h0
    rw [show eta' = eta + xi by dsimp only [xi]; rw [add_comm, sub_add_cancel], add_dotProduct,
      sub_eq_zero.mp h0]
  obtain ⟨hbot', htop'⟩ := supportFun_ne_bot_and_ne_top hPhi hS_conv hne heta'
  let σ' := (supportFun Phi S eta').toReal
  have hσ'_coe : (σ' : EReal) = supportFun Phi S eta' := EReal.coe_toReal htop' hbot'
  have hsup_le : supportFun Phi S eta ≤ ((σ' - xi ⬝ᵥ zStar : ℝ) : EReal) := by
    refine supportFun_apply Phi S eta ▸ iSup₂_le fun y hy ↦ EReal.coe_le_coe_iff.mpr ?_
    have hy_le : ((eta' ⬝ᵥ y : ℝ) : EReal) ≤ (σ' : EReal) :=
      hσ'_coe ▸ (supportFun_apply Phi S eta' ▸ le_biSup (fun w ↦ ((eta' ⬝ᵥ w : ℝ) : EReal)) hy)
    rw [EReal.coe_le_coe_iff, heta'_eq y hy.2] at hy_le; exact le_sub_iff_add_le.mpr hy_le
  have hbot_e := supportFun_ne_bot_of_nonempty hPhi hS_conv hne eta
  have htop_e : supportFun Phi S eta ≠ ⊤ := fun h ↦ EReal.coe_ne_top _ (top_le_iff.mp (h ▸ hsup_le))
  let σ := (supportFun Phi S eta).toReal
  have hσ_coe : (σ : EReal) = supportFun Phi S eta := EReal.coe_toReal htop_e hbot_e
  have hσ_ge : σ' - xi ⬝ᵥ zStar ≤ σ := by
    have hsup' : supportFun Phi S eta' ≤ ((σ + xi ⬝ᵥ zStar : ℝ) : EReal) := by
      refine supportFun_apply Phi S eta' ▸ iSup₂_le fun y hy ↦ EReal.coe_le_coe_iff.mpr ?_
      have hy_le : ((eta ⬝ᵥ y : ℝ) : EReal) ≤ (σ : EReal) :=
        hσ_coe ▸ (supportFun_apply Phi S eta ▸ le_biSup (fun w ↦ ((eta ⬝ᵥ w : ℝ) : EReal)) hy)
      rw [EReal.coe_le_coe_iff] at hy_le; rw [heta'_eq y hy.2]; exact add_le_add hy_le le_rfl
    rw [← hσ'_coe, EReal.coe_le_coe_iff] at hsup'; exact sub_le_iff_le_add.mpr hsup'
  have hσ_eq : σ = σ' - xi ⬝ᵥ zStar :=
    le_antisymm (by rwa [← hσ_coe, EReal.coe_le_coe_iff] at hsup_le) hσ_ge
  have heta_mem : eta ∈ affineParamSet Phi S := mem_affineParamSet_iff.mpr fun x hx ↦ by
    have hmem := mem_affineParamSet_iff.mp heta' x hx
    have hphi := heta'_eq (Phi x) (subset_affineSpan ℝ (Phi '' effDomain Phi S) ⟨x, hx, rfl⟩)
    rw [← hσ'_coe, EReal.coe_le_coe_iff, hphi, ← add_assoc] at hmem
    rw [← hσ_coe, EReal.coe_le_coe_iff, hσ_eq]; exact sub_le_iff_le_add.mpr hmem
  refine ⟨eta, heta_mem, heta_V, funext fun x ↦ ?_⟩
  by_cases hx : x ∈ effDomain Phi S
  · rw [singleAffineEVar_of_mem_of_ne hx hbot_e htop_e,
      singleAffineEVar_of_mem_of_ne hx hbot' htop']
    have hphi := heta'_eq (Phi x) (subset_affineSpan ℝ (Phi '' effDomain Phi S) ⟨x, hx, rfl⟩)
    congr 1; change 1 + eta ⬝ᵥ Phi x - σ = 1 + eta' ⬝ᵥ Phi x - σ'
    rw [hσ_eq, hphi, ← add_assoc, sub_eq_iff_eq_add, sub_add_sub_cancel, add_sub_cancel_right]
  · rw [singleAffineEVar_of_notMem hx, singleAffineEVar_of_notMem hx]

end MccHelpers

section MccLemma

private noncomputable def objFun {X : Type*} [MeasurableSpace X] {m : ℕ}
    (Phi : X → Fin m → ℝ) (S : Set (Fin m → ℝ)) (zStar eta : Fin m → ℝ) : ℝ :=
  1 + eta ⬝ᵥ zStar - (supportFun Phi S eta).toReal

private lemma measurable_objFun {X : Type*} [MeasurableSpace X] {m : ℕ}
    (Phi : X → Fin m → ℝ) (S : Set (Fin m → ℝ)) (zStar : Fin m → ℝ) :
    Measurable (objFun Phi S zStar) := by
  have hdot : Measurable fun eta : Fin m → ℝ ↦ 1 + eta ⬝ᵥ zStar :=
    measurable_const.add (by
      simp only [dotProduct]
      exact Finset.measurable_sum _ fun i _ ↦ (measurable_pi_apply i).mul measurable_const)
  exact hdot.sub (measurable_ereal_toReal.comp (measurable_supportFun Phi S))

private lemma objFun_mem_Icc {X : Type*} [MeasurableSpace X] [StandardBorelSpace X] {m : ℕ}
    {Phi : X → Fin m → ℝ} (hPhi : Measurable Phi) {S : Set (Fin m → ℝ)} (hS_conv : Convex ℝ S)
    (hne : (singleHyp Phi S).Nonempty) {zStar : Fin m → ℝ} (hzS : zStar ∈ S)
    (hz_C : zStar ∈ convexHull ℝ (Phi '' effDomain Phi S))
    (hz_aff : zStar ∈ (affineSpan ℝ (Phi '' effDomain Phi S) : Set (Fin m → ℝ)))
    {eta : Fin m → ℝ} (heta : eta ∈ affineParamSet Phi S) :
    0 ≤ objFun Phi S zStar eta ∧ objFun Phi S zStar eta ≤ 1 := by
  obtain ⟨hbot, htop⟩ := supportFun_ne_bot_and_ne_top hPhi hS_conv hne heta
  have hcoe := EReal.coe_toReal htop hbot
  refine ⟨?_, ?_⟩
  · have hconv : Convex ℝ {z : Fin m → ℝ | 0 ≤ 1 + eta ⬝ᵥ z - (supportFun Phi S eta).toReal} := by
      rw [convex_iff_add_mem]
      intro z₁ hz₁ z₂ hz₂ a b ha hb hab
      change 0 ≤ 1 + eta ⬝ᵥ z₁ - (supportFun Phi S eta).toReal at hz₁
      change 0 ≤ 1 + eta ⬝ᵥ z₂ - (supportFun Phi S eta).toReal at hz₂
      change 0 ≤ 1 + eta ⬝ᵥ (a • z₁ + b • z₂) - (supportFun Phi S eta).toReal
      rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      have hsum : 0 ≤ a * (1 + eta ⬝ᵥ z₁ - (supportFun Phi S eta).toReal) +
          b * (1 + eta ⬝ᵥ z₂ - (supportFun Phi S eta).toReal) :=
        add_nonneg (mul_nonneg ha hz₁) (mul_nonneg hb hz₂)
      have hid : a * (1 + eta ⬝ᵥ z₁ - (supportFun Phi S eta).toReal) +
            b * (1 + eta ⬝ᵥ z₂ - (supportFun Phi S eta).toReal) =
          (a + b) + (a * (eta ⬝ᵥ z₁) + b * (eta ⬝ᵥ z₂)) -
            (a + b) * (supportFun Phi S eta).toReal := by ring
      rw [hid, hab, one_mul] at hsum
      exact hsum
    refine convexHull_min ?_ hconv hz_C
    rintro _ ⟨x, hx, rfl⟩
    have hmem := mem_affineParamSet_iff.mp heta x hx
    rw [← hcoe, EReal.coe_le_coe_iff] at hmem
    exact sub_nonneg.mpr hmem
  · have hle_sup : ((eta ⬝ᵥ zStar : ℝ) : EReal) ≤ supportFun Phi S eta :=
      supportFun_apply Phi S eta ▸ le_biSup (fun w ↦ ((eta ⬝ᵥ w : ℝ) : EReal)) ⟨hzS, hz_aff⟩
    rw [← hcoe, EReal.coe_le_coe_iff] at hle_sup
    dsimp only [objFun]
    exact sub_le_iff_le_add.mpr (add_le_add le_rfl hle_sup)

private lemma objFun_ineq_mcc {X : Type*} [MeasurableSpace X] [StandardBorelSpace X] {m : ℕ}
    {Phi : X → Fin m → ℝ} (hPhi : Measurable Phi) {S : Set (Fin m → ℝ)} (hS_conv : Convex ℝ S)
    (hne : (singleHyp Phi S).Nonempty) {zStar : Fin m → ℝ} {r : ℝ} (hr : 0 < r)
    (hr_ball : ∀ v ∈ vectorSpan ℝ (Phi '' effDomain Phi S), norm2 v ≤ r →
      zStar + v ∈ convexHull ℝ (Phi '' effDomain Phi S))
    {lam eta : Fin m → ℝ} (hlam : lam ∈ affineParamSet Phi S) (heta : eta ∈ affineParamSet Phi S)
    (hV : eta - lam ∈ vectorSpan ℝ (Phi '' effDomain Phi S))
    (hle : ∀ x : X, singleAffineEVar Phi S lam x ≤ singleAffineEVar Phi S eta x) :
    r * norm2 (eta - lam) ≤ objFun Phi S zStar eta - objFun Phi S zStar lam := by
  by_cases hEq : eta = lam
  · have hnorm0 : norm2 (eta - lam) = 0 := norm2_eq_zero_iff.mpr (sub_eq_zero.mpr hEq)
    rw [hnorm0, hEq, mul_zero, sub_self]
  · let v : Fin m → ℝ := eta - lam
    have hv_pos : 0 < norm2 v :=
      (Real.sqrt_nonneg _).lt_of_ne' (mt norm2_eq_zero_iff.mp (sub_ne_zero.mpr hEq))
    let w : Fin m → ℝ := -(r / norm2 v) • v
    have hw_norm : norm2 w ≤ r := by
      dsimp only [w]
      rw [norm2_smul, abs_neg, abs_of_pos (div_pos hr hv_pos), div_mul_cancel₀ r hv_pos.ne']
    let cDiff : ℝ := (supportFun Phi S eta).toReal - (supportFun Phi S lam).toReal
    have hconv : Convex ℝ {u : Fin m → ℝ | 0 ≤ v ⬝ᵥ u - cDiff} := by
      rw [convex_iff_add_mem]
      intro u₁ hu₁ u₂ hu₂ a b ha hb hab
      change 0 ≤ v ⬝ᵥ u₁ - cDiff at hu₁
      change 0 ≤ v ⬝ᵥ u₂ - cDiff at hu₂
      change 0 ≤ v ⬝ᵥ (a • u₁ + b • u₂) - cDiff
      rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      have hsum : 0 ≤ a * (v ⬝ᵥ u₁ - cDiff) + b * (v ⬝ᵥ u₂ - cDiff) :=
        add_nonneg (mul_nonneg ha hu₁) (mul_nonneg hb hu₂)
      have hid : a * (v ⬝ᵥ u₁ - cDiff) + b * (v ⬝ᵥ u₂ - cDiff) =
          a * (v ⬝ᵥ u₁) + b * (v ⬝ᵥ u₂) - (a + b) * cDiff := by ring
      rw [hid, hab, one_mul] at hsum
      exact hsum
    have hsub_hull : Phi '' effDomain Phi S ⊆ {u : Fin m → ℝ | 0 ≤ v ⬝ᵥ u - cDiff} := by
      rintro _ ⟨x, hx, rfl⟩
      have hle' := (singleAffineEVar_le_iff_of_mem hPhi hS_conv hne hlam heta).mp hle x hx
      exact sub_nonneg.mpr hle'
    have hmem_z : 0 ≤ v ⬝ᵥ (zStar + w) - cDiff :=
      convexHull_min hsub_hull hconv (hr_ball w (Submodule.smul_mem _ _ hV) hw_norm)
    have hdot_w : v ⬝ᵥ w = -(r * norm2 v) := by
      dsimp only [w]
      rw [dotProduct_smul, smul_eq_mul, show v ⬝ᵥ v = norm2 v ^ 2 from
        (Real.sq_sqrt (dotProduct_self_nonneg v)).symm, sq, neg_mul, ← mul_assoc,
        div_mul_cancel₀ r hv_pos.ne']
    have hobj_diff : objFun Phi S zStar eta - objFun Phi S zStar lam = v ⬝ᵥ zStar - cDiff := by
      dsimp only [objFun, v, cDiff]
      rw [sub_dotProduct, sub_sub_sub_comm, add_sub_add_left_eq_sub]
    rw [dotProduct_add, hdot_w, add_sub_right_comm, ← sub_eq_add_neg, sub_nonneg] at hmem_z
    rw [hobj_diff]
    exact hmem_z

private lemma upperSemicontinuousOn_objFun {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    {m : ℕ} {Phi : X → Fin m → ℝ} (hPhi : Measurable Phi) {S : Set (Fin m → ℝ)}
    (hS_conv : Convex ℝ S) (hne : (singleHyp Phi S).Nonempty) (zStar : Fin m → ℝ) :
    UpperSemicontinuousOn (objFun Phi S zStar) (affineParamSet Phi S) := by
  intro eta heta a ha
  obtain ⟨hbot, htop⟩ := supportFun_ne_bot_and_ne_top hPhi hS_conv hne heta
  have hlt_sup : ((1 + eta ⬝ᵥ zStar - a : ℝ) : EReal) < supportFun Phi S eta := by
    rw [← EReal.coe_toReal htop hbot, EReal.coe_lt_coe_iff]
    dsimp only [objFun] at ha; exact sub_lt_comm.mp ha
  rw [supportFun_apply] at hlt_sup
  obtain ⟨y, hy⟩ := lt_iSup_iff.mp hlt_sup; obtain ⟨hy_mem, hy_lt⟩ := lt_iSup_iff.mp hy
  rw [EReal.coe_lt_coe_iff] at hy_lt
  let g : (Fin m → ℝ) → ℝ := fun w ↦ (1 + w ⬝ᵥ zStar - a) - w ⬝ᵥ y
  have hg_cont : Continuous g :=
    ((continuous_const.add (continuous_dotProduct_left zStar)).sub continuous_const).sub
      (continuous_dotProduct_left y)
  have heta_U : eta ∈ g ⁻¹' Iio 0 := by
    simp only [g, Set.mem_preimage, Set.mem_Iio]; exact sub_neg.mpr hy_lt
  filter_upwards [mem_nhdsWithin_of_mem_nhds ((isOpen_Iio.preimage hg_cont).mem_nhds heta_U),
    self_mem_nhdsWithin] with w hwU hw_mem
  obtain ⟨hbot_w, htop_w⟩ := supportFun_ne_bot_and_ne_top hPhi hS_conv hne hw_mem
  have hw_le : ((w ⬝ᵥ y : ℝ) : EReal) ≤ supportFun Phi S w :=
    supportFun_apply Phi S w ▸ le_biSup (fun z ↦ ((w ⬝ᵥ z : ℝ) : EReal)) hy_mem
  rw [← EReal.coe_toReal htop_w hbot_w, EReal.coe_le_coe_iff] at hw_le
  have hgw : (1 + w ⬝ᵥ zStar - a) - w ⬝ᵥ y < 0 := hwU
  dsimp only [objFun]; exact sub_lt_comm.mp ((sub_neg.mp hgw).trans_le hw_le)

private lemma isClosed_affineParamSet_inter_le_objFun {X : Type*} [MeasurableSpace X]
    [StandardBorelSpace X] {m : ℕ} {Phi : X → Fin m → ℝ} (hPhi : Measurable Phi)
    {S : Set (Fin m → ℝ)} (hS_conv : Convex ℝ S) (hne : (singleHyp Phi S).Nonempty)
    (zStar : Fin m → ℝ) (a : ℝ) :
    IsClosed {eta ∈ affineParamSet Phi S | a ≤ objFun Phi S zStar eta} := by
  let A : Set (Fin m → ℝ) := S ∩ (affineSpan ℝ (Phi '' effDomain Phi S) : Set (Fin m → ℝ))
  have heq : {eta ∈ affineParamSet Phi S | a ≤ objFun Phi S zStar eta} =
      affineParamSet Phi S ∩ ⋂ y ∈ A, {eta : Fin m → ℝ | eta ⬝ᵥ y ≤ 1 + eta ⬝ᵥ zStar - a} := by
    ext eta; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, and_congr_right_iff]
    intro heta
    obtain ⟨hbot, htop⟩ := supportFun_ne_bot_and_ne_top hPhi hS_conv hne heta
    have hcoe := EReal.coe_toReal htop hbot
    refine ⟨fun ha y hy ↦ ?_, fun hall ↦ ?_⟩
    · have hle_sup : ((eta ⬝ᵥ y : ℝ) : EReal) ≤ supportFun Phi S eta :=
        supportFun_apply Phi S eta ▸ le_biSup (fun z ↦ ((eta ⬝ᵥ z : ℝ) : EReal)) hy
      rw [← hcoe, EReal.coe_le_coe_iff] at hle_sup
      dsimp only [objFun] at ha; exact hle_sup.trans (le_sub_comm.mp ha)
    · have hsup_le : supportFun Phi S eta ≤ ((1 + eta ⬝ᵥ zStar - a : ℝ) : EReal) :=
        supportFun_apply Phi S eta ▸ iSup₂_le fun y hy ↦ EReal.coe_le_coe_iff.mpr (hall y hy)
      rw [← hcoe, EReal.coe_le_coe_iff] at hsup_le
      dsimp only [objFun]; exact le_sub_comm.mp hsup_le
  rw [heq]
  refine (isClosed_affineParamSet Phi S).inter (isClosed_biInter fun y _ ↦
    isClosed_le (continuous_dotProduct_left y)
      ((continuous_const.add (continuous_dotProduct_left zStar)).sub continuous_const))

private def domSet {X : Type*} [MeasurableSpace X] {m : ℕ}
    (Phi : X → Fin m → ℝ) (S : Set (Fin m → ℝ)) (lam : Fin m → ℝ) : Set (Fin m → ℝ) :=
  {eta ∈ affineParamSet Phi S | eta - lam ∈ vectorSpan ℝ (Phi '' effDomain Phi S) ∧
    ∀ x : X, singleAffineEVar Phi S lam x ≤ singleAffineEVar Phi S eta x}

private lemma isCompact_domSet {X : Type*} [MeasurableSpace X] [StandardBorelSpace X] {m : ℕ}
    {Phi : X → Fin m → ℝ} (hPhi : Measurable Phi) {S : Set (Fin m → ℝ)} (hS_conv : Convex ℝ S)
    (hne : (singleHyp Phi S).Nonempty) {zStar : Fin m → ℝ} {r : ℝ} (hr : 0 < r)
    (hzS : zStar ∈ S) (hz_C : zStar ∈ convexHull ℝ (Phi '' effDomain Phi S))
    (hz_aff : zStar ∈ (affineSpan ℝ (Phi '' effDomain Phi S) : Set (Fin m → ℝ)))
    (hr_ball : ∀ v ∈ vectorSpan ℝ (Phi '' effDomain Phi S), norm2 v ≤ r →
      zStar + v ∈ convexHull ℝ (Phi '' effDomain Phi S))
    {lam : Fin m → ℝ} (hlam : lam ∈ affineParamSet Phi S) :
    IsCompact (domSet Phi S lam) := by
  let V : Submodule ℝ (Fin m → ℝ) := vectorSpan ℝ (Phi '' effDomain Phi S)
  let A : Set (Fin m → ℝ) := S ∩ (affineSpan ℝ (Phi '' effDomain Phi S) : Set (Fin m → ℝ))
  have hclosed : IsClosed (domSet Phi S lam) := by
    have heq : domSet Phi S lam = affineParamSet Phi S ∩ {eta : Fin m → ℝ | eta - lam ∈ V} ∩
        ⋂ x ∈ effDomain Phi S, ⋂ y ∈ A,
          {eta : Fin m → ℝ | eta ⬝ᵥ y ≤ (supportFun Phi S lam).toReal + (eta - lam) ⬝ᵥ Phi x} := by
      ext eta
      simp only [domSet, V, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, and_assoc]
      refine and_congr_right fun heta ↦ and_congr_right fun _ ↦ ?_
      rw [singleAffineEVar_le_iff_of_mem hPhi hS_conv hne hlam heta]
      obtain ⟨hbot, htop⟩ := supportFun_ne_bot_and_ne_top hPhi hS_conv hne heta
      have hcoe := EReal.coe_toReal htop hbot
      refine ⟨fun h x hx y hy ↦ ?_, fun h x hx ↦ ?_⟩
      · have hsup : ((eta ⬝ᵥ y : ℝ) : EReal) ≤ supportFun Phi S eta :=
          supportFun_apply Phi S eta ▸ le_biSup (fun w ↦ ((eta ⬝ᵥ w : ℝ) : EReal)) hy
        rw [← hcoe, EReal.coe_le_coe_iff] at hsup
        exact hsup.trans (sub_le_iff_le_add'.mp (h x hx))
      · have hsup : supportFun Phi S eta ≤
            (((supportFun Phi S lam).toReal + (eta - lam) ⬝ᵥ Phi x : ℝ) : EReal) :=
          supportFun_apply Phi S eta ▸ iSup₂_le fun y hy ↦ EReal.coe_le_coe_iff.mpr (h x hx y hy)
        rw [← hcoe, EReal.coe_le_coe_iff] at hsup
        exact sub_le_iff_le_add'.mpr hsup
    rw [heq]
    refine ((isClosed_affineParamSet Phi S).inter
      ((Submodule.isClosed_of_finiteDimensional V).preimage
        (continuous_id.sub continuous_const))).inter
      (isClosed_biInter fun x _ ↦ isClosed_biInter fun y _ ↦
        isClosed_le (continuous_dotProduct_left y) (continuous_const.add
          ((continuous_dotProduct_left (Phi x)).comp (continuous_id.sub continuous_const))))
  have hsub : domSet Phi S lam ⊆ Metric.closedBall lam (1 / r) := fun eta ⟨hLP, hV, hle⟩ ↦ by
    have hineq := objFun_ineq_mcc hPhi hS_conv hne hr hr_ball hlam hLP hV hle
    have hF_eta := objFun_mem_Icc hPhi hS_conv hne hzS hz_C hz_aff hLP
    have hF_lam := objFun_mem_Icc hPhi hS_conv hne hzS hz_C hz_aff hlam
    have hnorm2 : norm2 (eta - lam) ≤ 1 / r := by
      rw [le_div_iff₀ hr, mul_comm]
      exact hineq.trans ((sub_le_self _ hF_lam.1).trans hF_eta.2)
    rw [Metric.mem_closedBall, dist_eq_norm]; exact (norm_le_norm2 (eta - lam)).trans hnorm2
  exact Metric.isCompact_of_isClosed_isBounded hclosed (Metric.isBounded_closedBall.subset hsub)

private noncomputable def mccGraph {X : Type*} [MeasurableSpace X] {m : ℕ}
    (Phi : X → Fin m → ℝ) (S : Set (Fin m → ℝ)) : Set ((Fin m → ℝ) × (Fin m → ℝ)) :=
  {p | p.1 ∈ affineParamSet Phi S ∧ p.2 ∈ affineParamSet Phi S ∧
    p.2 - p.1 ∈ vectorSpan ℝ (Phi '' effDomain Phi S) ∧
    (((supportFun Phi S p.2).toReal - (supportFun Phi S p.1).toReal : ℝ) : EReal) ≤
      ⨅ x : effDomain Phi S, (((p.2 - p.1) ⬝ᵥ Phi x.1 : ℝ) : EReal)}

private lemma measurableSet_mccGraph {X : Type*} [MeasurableSpace X] {m : ℕ}
    (Phi : X → Fin m → ℝ) (S : Set (Fin m → ℝ)) : MeasurableSet (mccGraph Phi S) := by
  have hLP := measurableSet_affineParamSet Phi S
  have hV : MeasurableSet {p : (Fin m → ℝ) × (Fin m → ℝ) |
      p.2 - p.1 ∈ vectorSpan ℝ (Phi '' effDomain Phi S)} :=
    (Submodule.isClosed_of_finiteDimensional _).measurableSet.preimage
      (measurable_snd.sub measurable_fst)
  have hhInf : UpperSemicontinuous fun p : (Fin m → ℝ) × (Fin m → ℝ) ↦
      ⨅ x : effDomain Phi S, (((p.2 - p.1) ⬝ᵥ Phi x.1 : ℝ) : EReal) :=
    upperSemicontinuous_iInf fun x ↦ Continuous.upperSemicontinuous
      (continuous_coe_real_ereal.comp
        ((continuous_dotProduct_left (Phi x.1)).comp (continuous_snd.sub continuous_fst)))
  have hlhs : Measurable fun p : (Fin m → ℝ) × (Fin m → ℝ) ↦
      (((supportFun Phi S p.2).toReal - (supportFun Phi S p.1).toReal : ℝ) : EReal) :=
    continuous_coe_real_ereal.measurable.comp
      ((measurable_ereal_toReal.comp ((measurable_supportFun Phi S).comp measurable_snd)).sub
        (measurable_ereal_toReal.comp ((measurable_supportFun Phi S).comp measurable_fst)))
  have heq : mccGraph Phi S =
      (Prod.fst ⁻¹' affineParamSet Phi S ∩ Prod.snd ⁻¹' affineParamSet Phi S) ∩
        {p : (Fin m → ℝ) × (Fin m → ℝ) | p.2 - p.1 ∈ vectorSpan ℝ (Phi '' effDomain Phi S)} ∩
        {p : (Fin m → ℝ) × (Fin m → ℝ) |
          (((supportFun Phi S p.2).toReal - (supportFun Phi S p.1).toReal : ℝ) : EReal) ≤
            ⨅ x : effDomain Phi S, (((p.2 - p.1) ⬝ᵥ Phi x.1 : ℝ) : EReal)} := by
    ext p
    simp only [mccGraph, Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, and_assoc]
  rw [heq]
  exact (((hLP.preimage measurable_fst).inter (hLP.preimage measurable_snd)).inter hV).inter
    (measurableSet_le hlhs hhInf.measurable)

private lemma mem_mccGraph_iff {X : Type*} [MeasurableSpace X] [StandardBorelSpace X] {m : ℕ}
    {Phi : X → Fin m → ℝ} (hPhi : Measurable Phi) {S : Set (Fin m → ℝ)} (hS_conv : Convex ℝ S)
    (hne : (singleHyp Phi S).Nonempty) {lam : Fin m → ℝ} (hlam : lam ∈ affineParamSet Phi S)
    (eta : Fin m → ℝ) :
    (lam, eta) ∈ mccGraph Phi S ↔ eta ∈ domSet Phi S lam := by
  simp only [mccGraph, Set.mem_ofPred_eq, domSet, hlam, true_and, and_congr_right_iff]
  intro heta _; rw [singleAffineEVar_le_iff_of_mem hPhi hS_conv hne hlam heta]
  simp only [le_iInf_iff, EReal.coe_le_coe_iff, Subtype.forall]

private noncomputable def maxObjVal {X : Type*} [MeasurableSpace X] {m : ℕ}
    (Phi : X → Fin m → ℝ) (S : Set (Fin m → ℝ)) (zStar lam : Fin m → ℝ) : ℝ :=
  let _ := Classical.propDecidable
  if lam ∈ affineParamSet Phi S then sSup (objFun Phi S zStar '' domSet Phi S lam) else 0

private lemma exists_max_domSet {X : Type*} [MeasurableSpace X] [StandardBorelSpace X] {m : ℕ}
    {Phi : X → Fin m → ℝ} (hPhi : Measurable Phi) {S : Set (Fin m → ℝ)} (hS_conv : Convex ℝ S)
    (hne : (singleHyp Phi S).Nonempty) {zStar : Fin m → ℝ} {r : ℝ} (hr : 0 < r)
    (hzS : zStar ∈ S) (hz_C : zStar ∈ convexHull ℝ (Phi '' effDomain Phi S))
    (hz_aff : zStar ∈ (affineSpan ℝ (Phi '' effDomain Phi S) : Set (Fin m → ℝ)))
    (hr_ball : ∀ v ∈ vectorSpan ℝ (Phi '' effDomain Phi S), norm2 v ≤ r →
      zStar + v ∈ convexHull ℝ (Phi '' effDomain Phi S))
    {lam : Fin m → ℝ} (hlam : lam ∈ affineParamSet Phi S) :
    ∃ eta ∈ domSet Phi S lam, objFun Phi S zStar eta = maxObjVal Phi S zStar lam ∧
      ∀ eta' ∈ domSet Phi S lam, objFun Phi S zStar eta' ≤ maxObjVal Phi S zStar lam := by
  classical
  have hcomp := isCompact_domSet hPhi hS_conv hne hr hzS hz_C hz_aff hr_ball hlam
  have hne_dom : (domSet Phi S lam).Nonempty :=
    ⟨lam, hlam, by rw [sub_self]; exact Submodule.zero_mem _, fun _ ↦ le_rfl⟩
  have husc : UpperSemicontinuousOn (objFun Phi S zStar) (domSet Phi S lam) :=
    (upperSemicontinuousOn_objFun hPhi hS_conv hne zStar).mono fun _ h ↦ h.1
  obtain ⟨eta, heta_mem, heta_max⟩ := husc.exists_isMaxOn hne_dom hcomp
  have hsup : sSup (objFun Phi S zStar '' domSet Phi S lam) = objFun Phi S zStar eta :=
    le_antisymm (csSup_le (hne_dom.image _) (forall_mem_image.mpr fun _ hw ↦ heta_max hw))
      (le_csSup ⟨_, forall_mem_image.mpr fun _ hw ↦ heta_max hw⟩ (mem_image_of_mem _ heta_mem))
  have hj_eq : maxObjVal Phi S zStar lam = objFun Phi S zStar eta := by
    simp only [maxObjVal, hlam, ↓reduceIte, hsup]
  exact ⟨eta, heta_mem, hj_eq.symm, fun _ heta' ↦ hj_eq ▸ heta_max heta'⟩

private lemma measurable_maxObjVal {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    {m : ℕ} {Phi : X → Fin m → ℝ} (hPhi : Measurable Phi) {S : Set (Fin m → ℝ)}
    (hS_conv : Convex ℝ S) (hne : (singleHyp Phi S).Nonempty) {zStar : Fin m → ℝ} {r : ℝ}
    (hr : 0 < r) (hzS : zStar ∈ S) (hz_C : zStar ∈ convexHull ℝ (Phi '' effDomain Phi S))
    (hz_aff : zStar ∈ (affineSpan ℝ (Phi '' effDomain Phi S) : Set (Fin m → ℝ)))
    (hr_ball : ∀ v ∈ vectorSpan ℝ (Phi '' effDomain Phi S), norm2 v ≤ r →
      zStar + v ∈ convexHull ℝ (Phi '' effDomain Phi S)) :
    Measurable (maxObjVal Phi S zStar) := by
  classical
  refine measurable_of_Ici fun a ↦ ?_
  by_cases ha : 0 < a
  · let Ga : Set ((Fin m → ℝ) × (Fin m → ℝ)) := {p ∈ mccGraph Phi S | a ≤ objFun Phi S zStar p.2}
    have hGa_meas : MeasurableSet Ga := (measurableSet_mccGraph Phi S).inter
      (measurableSet_Ici.preimage ((measurable_objFun Phi S zStar).comp measurable_snd))
    have hGa_sec : ∀ lam, IsSigmaCompact {eta : Fin m → ℝ | (lam, eta) ∈ Ga} := fun lam ↦ by
      by_cases hlam : lam ∈ affineParamSet Phi S
      · have heq : {eta : Fin m → ℝ | (lam, eta) ∈ Ga} =
            domSet Phi S lam ∩ {eta ∈ affineParamSet Phi S | a ≤ objFun Phi S zStar eta} := by
          ext eta; simp only [Ga, Set.mem_ofPred_eq, Set.mem_inter_iff,
            mem_mccGraph_iff hPhi hS_conv hne hlam eta]
          exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h1.1, h2⟩, fun ⟨h1, _, h2⟩ ↦ ⟨h1, h2⟩⟩
        rw [heq]
        exact ((isCompact_domSet hPhi hS_conv hne hr hzS hz_C hz_aff hr_ball hlam).inter_right
          (isClosed_affineParamSet_inter_le_objFun hPhi hS_conv hne zStar a)).isSigmaCompact
      · have hemp : {eta : Fin m → ℝ | (lam, eta) ∈ Ga} = ∅ :=
          Set.eq_empty_of_forall_notMem fun _ h ↦ hlam h.1.1
        rw [hemp]; exact isCompact_empty.isSigmaCompact
    have hfst : maxObjVal Phi S zStar ⁻¹' Ici a = Prod.fst '' Ga := by
      ext lam
      simp only [Set.mem_preimage, Set.mem_Ici, Set.mem_image, Prod.exists, exists_and_right,
        exists_eq_right]
      refine ⟨fun hle ↦ ?_, fun ⟨eta, hG_mem, ha_le⟩ ↦ ?_⟩
      · by_cases hlam : lam ∈ affineParamSet Phi S
        · obtain ⟨eta, heta, heta_eq, _⟩ :=
            exists_max_domSet hPhi hS_conv hne hr hzS hz_C hz_aff hr_ball hlam
          exact ⟨eta, (mem_mccGraph_iff hPhi hS_conv hne hlam eta).mpr heta, heta_eq ▸ hle⟩
        · have h0 : maxObjVal Phi S zStar lam = 0 := by simp only [maxObjVal, hlam, ↓reduceIte]
          rw [h0] at hle; exact absurd hle (not_le_of_gt ha)
      · obtain ⟨_, _, _, hmax⟩ :=
          exists_max_domSet hPhi hS_conv hne hr hzS hz_C hz_aff hr_ball hG_mem.1
        exact ha_le.trans (hmax eta ((mem_mccGraph_iff hPhi hS_conv hne hG_mem.1 eta).mp hG_mem))
    rw [hfst]; exact Descriptive.measurableSet_fst_image_of_isSigmaCompact_sections hGa_meas hGa_sec
  · have huniv : maxObjVal Phi S zStar ⁻¹' Ici a = Set.univ := by
      ext lam; simp only [Set.mem_preimage, Set.mem_Ici, Set.mem_univ, iff_true]
      by_cases hlam : lam ∈ affineParamSet Phi S
      · obtain ⟨_, _, _, hmax⟩ :=
          exists_max_domSet hPhi hS_conv hne hr hzS hz_C hz_aff hr_ball hlam
        have hF0 := (objFun_mem_Icc hPhi hS_conv hne hzS hz_C hz_aff hlam).1
        exact (le_of_not_gt ha).trans (hF0.trans (hmax lam
          ⟨hlam, by rw [sub_self]; exact Submodule.zero_mem _, fun _ ↦ le_rfl⟩))
      · simp only [maxObjVal, hlam, ↓reduceIte]; exact le_of_not_gt ha
    rw [huniv]; exact MeasurableSet.univ

/-- **Existence of Borel maximal selector** (`lem:mcc`, part 2): when `ℋ_{Φ, S} ≠ ∅`, there is a
Borel map `J : ℝ^m → ℝ^m` sending every `λ ∈ Λ_{Φ, S}` to `J(λ) ∈ Λ_{Φ, S}^⋆` with
`e_{J(λ)} ≥ e_λ`, and fixing every `λ ∈ Λ_{Φ, S}^⋆`. -/
theorem exists_borel_selector_maxAffineParamSet {X : Type*} [MeasurableSpace X]
    [StandardBorelSpace X] {m : ℕ} {Phi : X → Fin m → ℝ} (hPhi : Measurable Phi)
    {S : Set (Fin m → ℝ)} (hS_conv : Convex ℝ S) (hne : (singleHyp Phi S).Nonempty) :
    ∃ J : (Fin m → ℝ) → (Fin m → ℝ), Measurable J ∧
      (∀ lam ∈ affineParamSet Phi S, J lam ∈ maxAffineParamSet Phi S ∧
        ∀ x : X, singleAffineEVar Phi S lam x ≤ singleAffineEVar Phi S (J lam) x) ∧
      ∀ lam ∈ maxAffineParamSet Phi S, J lam = lam := by
  classical
  obtain ⟨zStar, r, hzS, hz_C, hz_aff, hr_pos, hr_ball⟩ :=
    exists_center_intrinsicInterior hPhi hS_conv hne
  let F := objFun Phi S zStar; let j := maxObjVal Phi S zStar
  have hj_meas := measurable_maxObjVal hPhi hS_conv hne hr_pos hzS hz_C hz_aff hr_ball
  let M : Set ((Fin m → ℝ) × (Fin m → ℝ)) := {p ∈ mccGraph Phi S | F p.2 = j p.1}
  have hM_eq :
      M = mccGraph Phi S ∩ (fun p : (Fin m → ℝ) × (Fin m → ℝ) ↦ F p.2 - j p.1) ⁻¹' {0} := by
    ext p
    simp only [M, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage,
      Set.mem_singleton_iff, sub_eq_zero]
  have hM_meas : MeasurableSet M := by
    rw [hM_eq]
    exact (measurableSet_mccGraph Phi S).inter ((measurableSet_singleton 0).preimage
      (((measurable_objFun Phi S zStar).comp measurable_snd).sub (hj_meas.comp measurable_fst)))
  have hM_sec : ∀ lam, IsSigmaCompact {eta : Fin m → ℝ | (lam, eta) ∈ M} := fun lam ↦ by
    by_cases hlam : lam ∈ affineParamSet Phi S
    · have heq : {eta : Fin m → ℝ | (lam, eta) ∈ M} =
          domSet Phi S lam ∩ {eta ∈ affineParamSet Phi S | j lam ≤ F eta} := by
        ext eta; simp only [M, Set.mem_ofPred_eq, Set.mem_inter_iff,
          mem_mccGraph_iff hPhi hS_conv hne hlam eta]
        refine ⟨fun ⟨hG, hF⟩ ↦ ⟨hG, hG.1, hF.ge⟩, fun ⟨heta, _, hle⟩ ↦ ?_⟩
        obtain ⟨_, _, _, hmax⟩ :=
          exists_max_domSet hPhi hS_conv hne hr_pos hzS hz_C hz_aff hr_ball hlam
        exact ⟨heta, le_antisymm (hmax eta heta) hle⟩
      rw [heq]
      exact ((isCompact_domSet hPhi hS_conv hne hr_pos hzS hz_C hz_aff hr_ball hlam).inter_right
        (isClosed_affineParamSet_inter_le_objFun hPhi hS_conv hne zStar (j lam))).isSigmaCompact
    · have hemp : {eta : Fin m → ℝ | (lam, eta) ∈ M} = ∅ :=
        Set.eq_empty_of_forall_notMem fun _ h ↦ hlam h.1.1
      rw [hemp]; exact isCompact_empty.isSigmaCompact
  obtain ⟨J, hJ_meas, hJ_sel⟩ :=
    Descriptive.exists_global_borel_selector_of_isSigmaCompact_sections hM_meas hM_sec
  have hJ_prop : ∀ lam ∈ affineParamSet Phi S, J lam ∈ domSet Phi S lam ∧ F (J lam) = j lam :=
    fun lam hlam ↦ by
    obtain ⟨eta, heta, heta_eq, _⟩ :=
      exists_max_domSet hPhi hS_conv hne hr_pos hzS hz_C hz_aff hr_ball hlam
    have hmem := hJ_sel lam ⟨(lam, eta),
      ⟨(mem_mccGraph_iff hPhi hS_conv hne hlam eta).mpr heta, heta_eq⟩, rfl⟩
    exact ⟨(mem_mccGraph_iff hPhi hS_conv hne hlam (J lam)).mp hmem.1, hmem.2⟩
  refine ⟨J, hJ_meas, fun lam hlam ↦ ?_, fun lam hlam ↦ ?_⟩
  · obtain ⟨⟨hJ_LP, hJ_V, hJ_le⟩, hJ_val⟩ := hJ_prop lam hlam
    refine ⟨mem_maxAffineParamSet_iff.mpr ⟨hJ_LP, isMaximalSingleEVar_iff.mpr
      ⟨isSingleEVar_singleAffineEVar hPhi hS_conv hJ_LP, fun E' hE' hE'_le ↦ ?_⟩⟩, hJ_le⟩
    obtain ⟨hatE, hhatE, hE'_hat⟩ :=
      (isSingleEVar_iff_exists_singleAffineEVar hPhi hS_conv (isSingleEVar_iff.mp hE').1).mp hE'
    obtain ⟨eta', heta'_LP, rfl⟩ := mem_singleAffineEVarClass_iff.mp hhatE
    obtain ⟨eta, heta_LP, heta_V, heta_eq⟩ :=
      exists_orth_proj_affineParamSet hPhi hS_conv hne hz_aff lam eta' heta'_LP
    have heta_dom : eta ∈ domSet Phi S lam := ⟨heta_LP, heta_V, fun x ↦
      (hJ_le x).trans ((hE'_le x).trans (heta_eq ▸ hE'_hat x))⟩
    have heta_J_V : eta - J lam ∈ vectorSpan ℝ (Phi '' effDomain Phi S) := by
      rw [← sub_sub_sub_cancel_right eta (J lam) lam]
      exact Submodule.sub_mem _ heta_V hJ_V
    have hineq := objFun_ineq_mcc hPhi hS_conv hne hr_pos hr_ball hJ_LP heta_LP heta_J_V
      fun x ↦ (hE'_le x).trans (heta_eq ▸ hE'_hat x)
    obtain ⟨_, _, _, hmax⟩ := exists_max_domSet hPhi hS_conv hne hr_pos hzS hz_C hz_aff hr_ball hlam
    have hle_val : objFun Phi S zStar eta ≤ objFun Phi S zStar (J lam) :=
      (hmax eta heta_dom).trans_eq hJ_val.symm
    have hnorm0 : norm2 (eta - J lam) = 0 := le_antisymm (nonpos_of_mul_nonpos_right
      (hineq.trans (sub_nonpos.mpr hle_val)) hr_pos) (Real.sqrt_nonneg _)
    have hEq_EVar : singleAffineEVar Phi S eta' = singleAffineEVar Phi S (J lam) := by
      rw [← heta_eq, sub_eq_zero.mp (norm2_eq_zero_iff.mp hnorm0)]
    exact funext fun x ↦ le_antisymm (hEq_EVar ▸ hE'_hat x) (hE'_le x)
  · have hlam_LP := maxAffineParamSet_subset_affineParamSet Phi S hlam
    obtain ⟨⟨hJ_LP, hJ_V, hJ_le⟩, _⟩ := hJ_prop lam hlam_LP
    have hEq_EVar :=
      (isMaximalSingleEVar_iff.mp (mem_maxAffineParamSet_iff.mp hlam).2).2
        (isSingleEVar_singleAffineEVar hPhi hS_conv hJ_LP) hJ_le
    have h1 := objFun_ineq_mcc hPhi hS_conv hne hr_pos hr_ball hlam_LP hJ_LP hJ_V hJ_le
    have h2 := objFun_ineq_mcc hPhi hS_conv hne hr_pos hr_ball hJ_LP hlam_LP
      (by rw [← neg_sub (J lam) lam]; exact Submodule.neg_mem _ hJ_V)
      fun x ↦ hEq_EVar.symm ▸ le_rfl
    have hsum := add_le_add h1 h2
    rw [(sub_add_sub_cancel _ _ _).trans (sub_self _)] at hsum
    have hnorm0 : norm2 (J lam - lam) = 0 := le_antisymm (nonpos_of_mul_nonpos_right
      (le_of_add_le_of_nonneg_left hsum (mul_nonneg hr_pos.le (Real.sqrt_nonneg _))) hr_pos)
      (Real.sqrt_nonneg _)
    exact sub_eq_zero.mp (norm2_eq_zero_iff.mp hnorm0)

/-- **Borel measurability of `Λ_{Φ, S}^⋆`** (`lem:mcc`, part 1). -/
theorem measurableSet_maxAffineParamSet {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    {m : ℕ} {Phi : X → Fin m → ℝ} (hPhi : Measurable Phi) {S : Set (Fin m → ℝ)}
    (hS_conv : Convex ℝ S) (hne : (singleHyp Phi S).Nonempty) :
    MeasurableSet (maxAffineParamSet Phi S) := by
  obtain ⟨J, hJ_meas, hJ_mem, hJ_fix⟩ := exists_borel_selector_maxAffineParamSet hPhi hS_conv hne
  have heq : maxAffineParamSet Phi S =
      affineParamSet Phi S ∩ (fun lam : Fin m → ℝ ↦ J lam - lam) ⁻¹' {0} := by
    ext lam; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, sub_eq_zero]
    exact ⟨fun h ↦ ⟨maxAffineParamSet_subset_affineParamSet Phi S h, hJ_fix lam h⟩,
      fun ⟨hlam, hJ⟩ ↦ hJ ▸ (hJ_mem lam hlam).1⟩
  rw [heq]; exact (measurableSet_affineParamSet Phi S).inter
    ((measurableSet_singleton 0).preimage (hJ_meas.sub measurable_id))

/-- **Subtype Borel selector** (`lem:mcc`, subtype form). -/
theorem exists_borel_selector_maxAffineParamSet_subtype {X : Type*} [MeasurableSpace X]
    [StandardBorelSpace X] {m : ℕ} {Phi : X → Fin m → ℝ} (hPhi : Measurable Phi)
    {S : Set (Fin m → ℝ)} (hS_conv : Convex ℝ S) (hne : (singleHyp Phi S).Nonempty) :
    ∃ J : affineParamSet Phi S → maxAffineParamSet Phi S, Measurable J ∧
      (∀ lam : affineParamSet Phi S, ∀ x : X,
        singleAffineEVar Phi S lam.1 x ≤ singleAffineEVar Phi S (J lam).1 x) ∧
      ∀ lam : maxAffineParamSet Phi S,
        J ⟨lam.1, maxAffineParamSet_subset_affineParamSet Phi S lam.2⟩ = lam := by
  obtain ⟨J₀, hJ₀_meas, hJ₀_mem, hJ₀_fix⟩ :=
    exists_borel_selector_maxAffineParamSet hPhi hS_conv hne
  exact ⟨fun lam ↦ ⟨J₀ lam.1, (hJ₀_mem lam.1 lam.2).1⟩,
    (hJ₀_meas.comp measurable_subtype_coe).subtype_mk,
    fun lam x ↦ (hJ₀_mem lam.1 lam.2).2 x, fun lam ↦ Subtype.ext (hJ₀_fix lam.1 lam.2)⟩

end MccLemma

section MinimalCompleteTheorems

/-- **Single-step minimal complete class** (`prop:mcc`, part 1). -/
theorem isMinimalCompleteEVarClass_maxSingleAffineEVarClass {X : Type*} [MeasurableSpace X]
    [StandardBorelSpace X] {m : ℕ} {Phi : X → Fin m → ℝ} (hPhi : Measurable Phi)
    {S : Set (Fin m → ℝ)} (hS_conv : Convex ℝ S) (hne : (singleHyp Phi S).Nonempty) :
    IsMinimalCompleteEVarClass (singleHyp Phi S) (maxSingleAffineEVarClass Phi S) := by
  refine isMinimalCompleteEVarClass_of_forall_isMaximal (isCompleteEVarClass_iff.mpr ⟨?_, ?_⟩) ?_
  · rintro E hE; obtain ⟨lam, hlam, rfl⟩ := mem_maxSingleAffineEVarClass_iff.mp hE
    exact (isMaximalSingleEVar_iff.mp (mem_maxAffineParamSet_iff.mp hlam).2).1
  · intro E hE
    obtain ⟨hatE, hhatE, hdom⟩ :=
      (isSingleEVar_iff_exists_singleAffineEVar hPhi hS_conv (isSingleEVar_iff.mp hE).1).mp hE
    obtain ⟨lam, hlam, rfl⟩ := mem_singleAffineEVarClass_iff.mp hhatE
    obtain ⟨J, _, hJ_mem, _⟩ := exists_borel_selector_maxAffineParamSet hPhi hS_conv hne
    exact ⟨singleAffineEVar Phi S (J lam),
      mem_maxSingleAffineEVarClass_iff.mpr ⟨J lam, (hJ_mem lam hlam).1, rfl⟩,
      fun x ↦ (hdom x).trans ((hJ_mem lam hlam).2 x)⟩
  · rintro E hE; obtain ⟨lam, hlam, rfl⟩ := mem_maxSingleAffineEVarClass_iff.mp hE
    exact (mem_maxAffineParamSet_iff.mp hlam).2

/-- Every predictable affine product process with coefficients in `Λ_{Φ, S}^⋆` is maximal
for `ℋ_{Φ, S}^∞` (`prop:mcc`). -/
theorem isMaximalSeqEProcess_seqAffineProcess_of_isMaxSeqAffineParam {X : Type*}
    [MeasurableSpace X] [StandardBorelSpace X] {m : ℕ} {Phi : X → Fin m → ℝ}
    (hPhi : Measurable Phi) {S : Set (Fin m → ℝ)} (hS_conv : Convex ℝ S)
    {lam : (t : ℕ) → (Fin t → X) → (Fin m → ℝ)} (hlam : IsMaxSeqAffineParam Phi S lam) :
    IsMaximalSeqEProcess (condHyp Phi S) (seqAffineProcess Phi S lam) := by
  refine isMaximalSeqEProcess_iff.mpr
    ⟨isSeqEProcess_seqAffineProcess hPhi hS_conv hlam.isSeqAffineParam, fun E' hE' hle ↦ ?_⟩
  obtain ⟨hatE, hhatE, hE'_hat⟩ :=
    (isSeqEProcess_iff_exists_seqAffineEProcess hPhi hS_conv (isSeqEProcess_iff.mp hE').1).mp hE'
  obtain ⟨eta, heta, rfl⟩ := mem_seqAffineEProcessClass_iff.mp hhatE
  have heq : ∀ (t : ℕ) (x : Fin t → X),
      seqAffineProcess Phi S eta t x = seqAffineProcess Phi S lam t x := by
    intro t; induction t with
    | zero => intro x; simp only [seqAffineProcess_zero]
    | succ t ih =>
      intro x; classical
      let prev : Fin t → X := fun i ↦ x i.castSucc
      rw [seqAffineProcess_succ, seqAffineProcess_succ]
      by_cases hprev : prev ∈ seqDom (effDomain Phi S) t
      · have hprev' : (fun i : Fin t ↦ x i.castSucc) ∈ seqDom (effDomain Phi S) t := hprev
        simp only [hprev', ↓reduceIte]
        rw [ih (fun i ↦ x i.castSucc)]
        let w := seqAffineProcess Phi S lam t prev
        have hl_p := maxAffineParamSet_subset_affineParamSet Phi S
          ((isMaxSeqAffineParam_iff.mp hlam t).2 prev hprev)
        have he_p := (isSeqAffineParam_iff.mp heta t).2 prev hprev
        by_cases hw_top : w = ⊤
        · change mulTop w _ = mulTop w _
          rw [hw_top, mulTop_top_left, mulTop_top_left]
        · by_cases hw0 : w = 0
          · by_cases hx_last : x (Fin.last t) ∈ effDomain Phi S
            · have hl_ne := singleAffineEVar_ne_top_of_mem hPhi hS_conv hl_p hx_last
              have he_ne := singleAffineEVar_ne_top_of_mem hPhi hS_conv he_p hx_last
              change mulTop w (singleAffineEVar Phi S (eta t prev) (x (Fin.last t))) =
                mulTop w (singleAffineEVar Phi S (lam t prev) (x (Fin.last t)))
              rw [mulTop_of_ne_top hw_top he_ne, mulTop_of_ne_top hw_top hl_ne, hw0,
                zero_mul, zero_mul]
            · rw [singleAffineEVar_of_notMem hx_last, singleAffineEVar_of_notMem hx_last]
          · have hfactor_le : ∀ y : X,
                singleAffineEVar Phi S (lam t prev) y ≤ singleAffineEVar Phi S (eta t prev) y := by
              intro y; by_cases hy : y ∈ effDomain Phi S
              · have hl_ne := singleAffineEVar_ne_top_of_mem hPhi hS_conv hl_p hy
                have he_ne := singleAffineEVar_ne_top_of_mem hPhi hS_conv he_p hy
                let xy : Fin (t + 1) → X := @Fin.snoc t (fun _ ↦ X) prev y
                have hxy_le := (hle (t + 1) xy).trans (hE'_hat (t + 1) xy)
                have hprev_xy : (fun i : Fin t ↦ xy i.castSucc) = prev := by
                  ext i; simp only [xy, Fin.snoc_castSucc]
                have hlast_xy : xy (Fin.last t) = y := Fin.snoc_last _ _
                rw [seqAffineProcess_succ, seqAffineProcess_succ] at hxy_le
                dsimp only at hxy_le
                rw [hprev_xy] at hxy_le
                simp only [hprev, ↓reduceIte] at hxy_le
                rw [hlast_xy, ih prev] at hxy_le
                change mulTop w (singleAffineEVar Phi S (lam t prev) y) ≤
                  mulTop w (singleAffineEVar Phi S (eta t prev) y) at hxy_le
                rw [mulTop_of_ne_top hw_top hl_ne, mulTop_of_ne_top hw_top he_ne] at hxy_le
                exact (ENNReal.mul_le_mul_iff_right hw0 hw_top).mp hxy_le
              · rw [singleAffineEVar_of_notMem hy, singleAffineEVar_of_notMem hy]
            have hlam_max := isMaximalSingleEVar_iff.mp
              (mem_maxAffineParamSet_iff.mp ((isMaxSeqAffineParam_iff.mp hlam t).2 prev hprev)).2
            rw [hlam_max.2 (isSingleEVar_singleAffineEVar hPhi hS_conv he_p) hfactor_le]
      · have hprev' : (fun i : Fin t ↦ x i.castSucc) ∉ seqDom (effDomain Phi S) t := hprev
        simp only [hprev', ↓reduceIte]
  exact funext fun t ↦ funext fun x ↦ le_antisymm ((hE'_hat t x).trans_eq (heq t x)) (hle t x)

/-- **Sequential minimal complete class** (`prop:mcc`, part 2). -/
theorem isMinimalCompleteEProcClass_maxSeqAffineEProcessClass {X : Type*} [MeasurableSpace X]
    [StandardBorelSpace X] {m : ℕ} {Phi : X → Fin m → ℝ} (hPhi : Measurable Phi)
    {S : Set (Fin m → ℝ)} (hS_conv : Convex ℝ S) (hne : (singleHyp Phi S).Nonempty) :
    IsMinimalCompleteEProcClass (condHyp Phi S) (maxSeqAffineEProcessClass Phi S) := by
  refine isMinimalCompleteEProcClass_of_forall_isMaximal (isCompleteEProcClass_iff.mpr ⟨?_, ?_⟩) ?_
  · rintro E hE; obtain ⟨lam, hlam, rfl⟩ := mem_maxSeqAffineEProcessClass_iff.mp hE
    exact isSeqEProcess_seqAffineProcess hPhi hS_conv hlam.isSeqAffineParam
  · intro E hE
    obtain ⟨hatE, hhatE, hdom⟩ :=
      (isSeqEProcess_iff_exists_seqAffineEProcess hPhi hS_conv (isSeqEProcess_iff.mp hE).1).mp hE
    obtain ⟨lam, hlam, rfl⟩ := mem_seqAffineEProcessClass_iff.mp hhatE
    obtain ⟨J, hJ_meas, hJ_mem, _⟩ := exists_borel_selector_maxAffineParamSet hPhi hS_conv hne
    let lamStar : (t : ℕ) → (Fin t → X) → (Fin m → ℝ) := fun t x ↦ J (lam t x)
    have hlamStar_param : IsMaxSeqAffineParam Phi S lamStar :=
      isMaxSeqAffineParam_iff.mpr fun t ↦ ⟨hJ_meas.comp ((isSeqAffineParam_iff.mp hlam t).1),
        fun x hx ↦ (hJ_mem (lam t x) ((isSeqAffineParam_iff.mp hlam t).2 x hx)).1⟩
    have hproc_le : ∀ (t : ℕ) (x : Fin t → X),
        seqAffineProcess Phi S lam t x ≤ seqAffineProcess Phi S lamStar t x := by
      intro t; induction t with
      | zero => intro x; simp only [seqAffineProcess_zero, le_rfl]
      | succ t ih =>
        intro x; classical
        let prev : Fin t → X := fun i ↦ x i.castSucc
        rw [seqAffineProcess_succ, seqAffineProcess_succ]
        by_cases hprev : prev ∈ seqDom (effDomain Phi S) t
        · have hprev' : (fun i : Fin t ↦ x i.castSucc) ∈ seqDom (effDomain Phi S) t := hprev
          simp only [hprev', ↓reduceIte]
          exact mulTop_mono (ih prev) ((hJ_mem (lam t prev)
            ((isSeqAffineParam_iff.mp hlam t).2 prev hprev)).2 (x (Fin.last t)))
        · have hprev' : (fun i : Fin t ↦ x i.castSucc) ∉ seqDom (effDomain Phi S) t := hprev
          simp only [hprev', ↓reduceIte]
          exact le_rfl
    exact ⟨seqAffineProcess Phi S lamStar,
      mem_maxSeqAffineEProcessClass_iff.mpr ⟨lamStar, hlamStar_param, rfl⟩,
      fun t x ↦ (hdom t x).trans (hproc_le t x)⟩
  · rintro E hE; obtain ⟨lam, hlam, rfl⟩ := mem_maxSeqAffineEProcessClass_iff.mp hE
    exact isMaximalSeqEProcess_seqAffineProcess_of_isMaxSeqAffineParam hPhi hS_conv hlam

/-- Characterization of `ℰ_{Λ_{Φ, S}^⋆}` as all maximal e-variables (`prop:mcc`). -/
theorem mem_maxSingleAffineEVarClass_iff_isMaximal {X : Type*} [MeasurableSpace X]
    [StandardBorelSpace X] {m : ℕ} {Phi : X → Fin m → ℝ} (hPhi : Measurable Phi)
    {S : Set (Fin m → ℝ)} (hS_conv : Convex ℝ S) (hne : (singleHyp Phi S).Nonempty)
    {E : X → ℝ≥0∞} :
    E ∈ maxSingleAffineEVarClass Phi S ↔ IsMaximalSingleEVar (singleHyp Phi S) E :=
  Set.ext_iff.mp
    (isMinimalCompleteEVarClass_maxSingleAffineEVarClass hPhi hS_conv hne).eq_setOf_isMaximal E

/-- Characterization of `ℰ_{Λ_{Φ, S}^⋆}^∞` as all maximal e-processes (`prop:mcc`). -/
theorem mem_maxSeqAffineEProcessClass_iff_isMaximal {X : Type*} [MeasurableSpace X]
    [StandardBorelSpace X] {m : ℕ} {Phi : X → Fin m → ℝ} (hPhi : Measurable Phi)
    {S : Set (Fin m → ℝ)} (hS_conv : Convex ℝ S) (hne : (singleHyp Phi S).Nonempty)
    {E : (t : ℕ) → (Fin t → X) → ℝ≥0∞} :
    E ∈ maxSeqAffineEProcessClass Phi S ↔ IsMaximalSeqEProcess (condHyp Phi S) E :=
  Set.ext_iff.mp
    (isMinimalCompleteEProcClass_maxSeqAffineEProcessClass hPhi hS_conv hne).eq_setOf_isMaximal E

/-- **Singleton constraint maximality** (`cor:mcc`, part 1): `Λ_{Φ, {μ}}^⋆ = Λ_{Φ, {μ}}`. -/
theorem maxAffineParamSet_eq_affineParamSet_of_singleton {X : Type*} [MeasurableSpace X]
    [StandardBorelSpace X] {m : ℕ} {Phi : X → Fin m → ℝ} (hPhi : Measurable Phi)
    (mu : Fin m → ℝ) (hne : (singleHyp Phi {mu}).Nonempty) :
    maxAffineParamSet Phi {mu} = affineParamSet Phi {mu} := by
  refine subset_antisymm (maxAffineParamSet_subset_affineParamSet Phi {mu}) fun lam hlam ↦ ?_
  have hS_conv : Convex ℝ ({mu} : Set (Fin m → ℝ)) := convex_singleton mu
  have hXP_meas := measurableSet_effDomain hPhi hS_conv
  have hl_evar := isSingleEVar_singleAffineEVar hPhi hS_conv hlam
  obtain ⟨P₀, hP₀⟩ := hne
  have hinter_eq :
      ({mu} : Set (Fin m → ℝ)) ∩ (affineSpan ℝ (Phi '' effDomain Phi {mu}) : Set (Fin m → ℝ)) =
        {mu} := by
    refine Set.inter_eq_left.mpr (Set.singleton_subset_iff.mpr ?_)
    have hP₀_compl := measure_effDomain_compl_eq_zero hPhi hS_conv hP₀
    obtain ⟨_, hP₀_int, hP₀_S⟩ := mem_singleHyp_iff.mp hP₀
    have hmu_eq : ∫ x, Phi x ∂P₀ = mu := Set.mem_singleton_iff.mp hP₀_S
    have hmean_aff :
        (∫ x, Phi x ∂P₀) ∈ (affineSpan ℝ (Phi '' effDomain Phi {mu}) : Set (Fin m → ℝ)) :=
      convexHull_min (subset_affineSpan ℝ _) (affineSpan ℝ _).convex
        (integral_mem_convexHull_image hPhi hXP_meas hP₀_int hP₀_compl)
    rwa [hmu_eq] at hmean_aff
  have hsup_eq : supportFun Phi {mu} lam = ((lam ⬝ᵥ mu : ℝ) : EReal) := by
    rw [supportFun_apply, hinter_eq, iSup_singleton]
  have hbot : supportFun Phi {mu} lam ≠ ⊥ := hsup_eq ▸ EReal.coe_ne_bot _
  have htop : supportFun Phi {mu} lam ≠ ⊤ := hsup_eq ▸ EReal.coe_ne_top _
  have htoReal : (supportFun Phi {mu} lam).toReal = lam ⬝ᵥ mu := by rw [hsup_eq, EReal.toReal_coe]
  have hint_one : ∀ P ∈ singleHyp Phi {mu}, ∫⁻ x, singleAffineEVar Phi {mu} lam x ∂P = 1 := by
    intro P hP
    have hP_compl := measure_effDomain_compl_eq_zero hPhi hS_conv hP
    obtain ⟨hP_prob, hP_int, hP_S⟩ := mem_singleHyp_iff.mp hP
    have hae_E : ∀ᵐ x ∂P, x ∈ effDomain Phi {mu} := ae_iff.mpr hP_compl
    let g : X → ℝ := fun x ↦ 1 + lam ⬝ᵥ Phi x - lam ⬝ᵥ mu
    let dotCLM : (Fin m → ℝ) →L[ℝ] ℝ :=
      { toFun := fun z ↦ lam ⬝ᵥ z, map_add' := dotProduct_add lam,
        map_smul' := fun c z ↦ by simp [dotProduct_smul],
        cont := continuous_dotProduct_right lam }
    have hg_int : Integrable g P :=
      ((integrable_const (1 : ℝ)).add (dotCLM.integrable_comp hP_int)).sub
        (integrable_const (lam ⬝ᵥ mu))
    have hg_nonneg : 0 ≤ᵐ[P] g := hae_E.mono fun x hx ↦ by
      have hmem := mem_affineParamSet_iff.mp hlam x hx
      rw [hsup_eq, EReal.coe_le_coe_iff] at hmem; exact sub_nonneg.mpr hmem
    have hg_mean : ∫ x, g x ∂P = 1 := by
      change ∫ x, (1 + dotCLM (Phi x) - lam ⬝ᵥ mu) ∂P = 1
      rw [integral_sub (f := fun x ↦ 1 + dotCLM (Phi x)) (g := fun _ ↦ lam ⬝ᵥ mu)
          ((integrable_const (1 : ℝ)).add (dotCLM.integrable_comp hP_int))
          (integrable_const (lam ⬝ᵥ mu)),
        integral_add (f := fun _ : X ↦ (1 : ℝ)) (g := fun x ↦ dotCLM (Phi x))
          (integrable_const (1 : ℝ)) (dotCLM.integrable_comp hP_int),
        dotCLM.integral_comp_comm hP_int, integral_const, integral_const,
        measureReal_def, measure_univ, ENNReal.toReal_one, one_smul, one_smul]
      change 1 + lam ⬝ᵥ (∫ x, Phi x ∂P) - lam ⬝ᵥ mu = 1
      rw [Set.mem_singleton_iff.mp hP_S]
      exact add_sub_cancel_right 1 (lam ⬝ᵥ mu)
    rw [lintegral_congr_ae (hae_E.mono fun x hx ↦ by
        rw [singleAffineEVar_of_mem_of_ne hx hbot htop, htoReal]),
      ← ofReal_integral_eq_lintegral_ofReal hg_int hg_nonneg, hg_mean, ENNReal.ofReal_one]
  refine mem_maxAffineParamSet_iff.mpr ⟨hlam, isMaximalSingleEVar_iff.mpr ⟨hl_evar,
    fun E' hE' hle ↦ ?_⟩⟩
  ext x₀
  by_cases hx₀ : x₀ ∈ effDomain Phi {mu}
  · refine le_antisymm ?_ (hle x₀)
    by_contra! hlt
    obtain ⟨P, hP, hP_pos⟩ := mem_effDomain_iff.mp hx₀
    have : IsProbabilityMeasure P := (mem_singleHyp_iff.mp hP).1
    have hs_sing (f : X → ℝ≥0∞) (hf : Measurable f) :
        ∫⁻ x in ({x₀} : Set X), f x ∂P = P {x₀} * f x₀ := by
      rw [Measure.restrict_singleton, lintegral_smul_measure, lintegral_dirac' x₀ hf]; rfl
    have hstrict_sing : ∫⁻ x in ({x₀} : Set X), singleAffineEVar Phi {mu} lam x ∂P <
        ∫⁻ x in ({x₀} : Set X), E' x ∂P := by
      rw [hs_sing _ (measurable_singleAffineEVar hPhi hXP_meas lam),
        hs_sing _ (isSingleEVar_iff.mp hE').1]
      exact ENNReal.mul_lt_mul_right hP_pos.ne' (measure_ne_top P {x₀}) hlt
    have hcompl_ne_top :
        ∫⁻ x in ({x₀} : Set X)ᶜ, singleAffineEVar Phi {mu} lam x ∂P ≠ ⊤ :=
      ((setLIntegral_le_lintegral _ _).trans_eq (hint_one P hP) |>.trans_lt ENNReal.one_lt_top).ne
    have hsum_lt : ∫⁻ x, singleAffineEVar Phi {mu} lam x ∂P < ∫⁻ x, E' x ∂P := by
      rw [← lintegral_add_compl (singleAffineEVar Phi {mu} lam) (measurableSet_singleton x₀),
        ← lintegral_add_compl E' (measurableSet_singleton x₀)]
      exact ENNReal.add_lt_add_of_lt_of_le hcompl_ne_top hstrict_sing
        (setLIntegral_mono_ae' (measurableSet_singleton x₀).compl
          (Eventually.of_forall fun x _ ↦ hle x))
    rw [hint_one P hP] at hsum_lt
    exact not_lt_of_ge ((isSingleEVar_iff.mp hE').2 P hP) hsum_lt
  · rw [singleAffineEVar_of_notMem hx₀]
    exact top_le_iff.mp (by have h := hle x₀; rwa [singleAffineEVar_of_notMem hx₀] at h)

/-- **Singleton single-step minimal complete class** (`cor:mcc`, part 2). -/
theorem isMinimalCompleteEVarClass_singleAffineEVarClass_of_singleton {X : Type*}
    [MeasurableSpace X] [StandardBorelSpace X] {m : ℕ} {Phi : X → Fin m → ℝ}
    (hPhi : Measurable Phi) (mu : Fin m → ℝ) (hne : (singleHyp Phi {mu}).Nonempty) :
    IsMinimalCompleteEVarClass (singleHyp Phi {mu}) (singleAffineEVarClass Phi {mu}) := by
  have hclass : maxSingleAffineEVarClass Phi {mu} = singleAffineEVarClass Phi {mu} := by
    ext E; simp only [mem_maxSingleAffineEVarClass_iff, mem_singleAffineEVarClass_iff,
      maxAffineParamSet_eq_affineParamSet_of_singleton hPhi mu hne]
  rw [← hclass]
  exact isMinimalCompleteEVarClass_maxSingleAffineEVarClass hPhi (convex_singleton mu) hne

/-- **Singleton sequential minimal complete class** (`cor:mcc`, part 3). -/
theorem isMinimalCompleteEProcClass_seqAffineEProcessClass_of_singleton {X : Type*}
    [MeasurableSpace X] [StandardBorelSpace X] {m : ℕ} {Phi : X → Fin m → ℝ}
    (hPhi : Measurable Phi) (mu : Fin m → ℝ) (hne : (singleHyp Phi {mu}).Nonempty) :
    IsMinimalCompleteEProcClass (condHyp Phi {mu}) (seqAffineEProcessClass Phi {mu}) := by
  have hclass : maxSeqAffineEProcessClass Phi {mu} = seqAffineEProcessClass Phi {mu} := by
    ext E; simp only [mem_maxSeqAffineEProcessClass_iff, mem_seqAffineEProcessClass_iff]
    refine ⟨fun ⟨lam, hlam, hE⟩ ↦ ⟨lam, hlam.isSeqAffineParam, hE⟩, fun ⟨lam, hlam, hE⟩ ↦
      ⟨lam, isMaxSeqAffineParam_iff.mpr fun t ↦ ⟨(isSeqAffineParam_iff.mp hlam t).1,
        fun x hx ↦ ?_⟩, hE⟩⟩
    rw [maxAffineParamSet_eq_affineParamSet_of_singleton hPhi mu hne]
    exact (isSeqAffineParam_iff.mp hlam t).2 x hx
  rw [← hclass]
  exact isMinimalCompleteEProcClass_maxSeqAffineEProcessClass hPhi (convex_singleton mu) hne

end MinimalCompleteTheorems

end Papers.arxiv_2606_06769
