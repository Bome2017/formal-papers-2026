module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shankhadeep Mondal, R. N. Mohapatra,
   Jen-Chih Yao, "The structure of optimal dual frames for probabilistic erasures under
   Hilbert--Schmidt norm", arXiv:2606.14002, https://arxiv.org/abs/2606.14002. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shankhadeep Mondal, R. N. Mohapatra, and Jen-Chih Yao, "The structure of optimal dual frames for
probabilistic erasures under Hilbert--Schmidt norm", arXiv:2606.14002 (v1),
https://arxiv.org/abs/2606.14002. Original paper copyright (c) 2026 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv_2606_14002/README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.FiniteFrame
public import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Frobenius

/-!
# Preliminaries and the Probabilistic Erasure Model

Finite-dimensional dual frames, canonical duals, probabilistic erasure distributions and weight
number sequences, probabilistic error operators under the Hilbert--Schmidt (Frobenius) norm,
probabilistic 1- and 2-uniform dual frames, and the 1-erasure characterization and sharp lower
bound from Section 2 of Mondal--Mohapatra--Yao (`arXiv:2606.14002v1`).

## Main declarations

* Dual frames & canonical dual: `Papers.arxiv_2606_14002.IsDualFrame`,
  `Papers.arxiv_2606_14002.canonDual`, `Papers.arxiv_2606_14002.dualFrameSet`,
  `Papers.arxiv_2606_14002.isDualFrame_iff_synthesis_comp_analysis`,
  `Papers.arxiv_2606_14002.isDualFrame_iff_exists_perturbation`,
  `Papers.arxiv_2606_14002.IsDualFrame.sum_inner_eq_finrank`,
  `Papers.arxiv_2606_14002.canonDual_eq_canonicalDual`,
  `Papers.arxiv_2606_14002.IsDualFrame.sum_inner_prod_eq_finrank`.
* Probabilities & weights: `Papers.arxiv_2606_14002.IsProbErasureDist`,
  `Papers.arxiv_2606_14002.probWeightSeq`, `Papers.arxiv_2606_14002.IsWeightSeq`,
  `Papers.arxiv_2606_14002.IsProbErasureDist.isWeightSeq_probWeightSeq`,
  `Papers.arxiv_2606_14002.IsProbErasureDist.one_le_probWeightSeq`.
* Error operator & optimal duals: `Papers.arxiv_2606_14002.probErrorOp`,
  `Papers.arxiv_2606_14002.sq_frobenius_probErrorOp`,
  `Papers.arxiv_2606_14002.frobenius_probErrorOp_singleton`,
  `Papers.arxiv_2606_14002.probErasureError`, `Papers.arxiv_2606_14002.optDualSet`,
  `Papers.arxiv_2606_14002.optProbErasureError`, `Papers.arxiv_2606_14002.IsProbOptDual`,
  `Papers.arxiv_2606_14002.globalInfProbErasureError`.
* Uniform duals & 1-erasure: `Papers.arxiv_2606_14002.IsProbOneUniformDual`,
  `Papers.arxiv_2606_14002.IsProbOneUniformDual.const_eq_one`,
  `Papers.arxiv_2606_14002.IsProbTwoUniformDual`,
  `Papers.arxiv_2606_14002.probErasureError_one_eq_sup'`,
  `Papers.arxiv_2606_14002.one_le_probErasureError_one`,
  `Papers.arxiv_2606_14002.probErasureError_one_eq_one_iff`,
  `Papers.arxiv_2606_14002.isProbOneUniformDual_of_probErasureError_one_eq_one`,
  `Papers.arxiv_2606_14002.eq_smul_of_probErasureError_one_eq_one`.

## Source correspondence

Corresponds to Section 2 of `arXiv:2606.14002v1`:
* Dual frames, canonical dual & trace (lines 119--145): `Papers.arxiv_2606_14002.IsDualFrame`,
  `Papers.arxiv_2606_14002.canonDual`,
  `Papers.arxiv_2606_14002.isDualFrame_iff_exists_perturbation`,
  `Papers.arxiv_2606_14002.IsDualFrame.sum_inner_eq_finrank`.
* Probabilities & weights (lines 150--162): `Papers.arxiv_2606_14002.IsProbErasureDist`,
  `Papers.arxiv_2606_14002.probWeightSeq`, `Papers.arxiv_2606_14002.IsWeightSeq`,
  `Papers.arxiv_2606_14002.IsProbErasureDist.isWeightSeq_probWeightSeq`,
  `Papers.arxiv_2606_14002.IsProbErasureDist.one_le_probWeightSeq`.
* Error operator, optimal & uniform duals (lines 163--217): `Papers.arxiv_2606_14002.probErrorOp`,
  `Papers.arxiv_2606_14002.probErasureError`, `Papers.arxiv_2606_14002.optDualSet`,
  `Papers.arxiv_2606_14002.optProbErasureError`, `Papers.arxiv_2606_14002.IsProbOptDual`,
  `Papers.arxiv_2606_14002.IsProbOneUniformDual`,
  `Papers.arxiv_2606_14002.IsProbOneUniformDual.const_eq_one`,
  `Papers.arxiv_2606_14002.IsProbTwoUniformDual`.
* `\label{prop2point4}`: `Papers.arxiv_2606_14002.probErasureError_one_eq_sup'`,
  `Papers.arxiv_2606_14002.le_probErasureError_one`,
  `Papers.arxiv_2606_14002.probErasureError_one_le`.
* `\label{prop2point5}`: `Papers.arxiv_2606_14002.one_le_probErasureError_one`,
  `Papers.arxiv_2606_14002.probErasureError_one_eq_one_iff`.
* Unlabelled corollary (lines 285--317):
  `Papers.arxiv_2606_14002.isProbOneUniformDual_of_probErasureError_one_eq_one`,
  `Papers.arxiv_2606_14002.inner_eq_inv_weight_of_probErasureError_one_eq_one`,
  `Papers.arxiv_2606_14002.eq_smul_of_probErasureError_one_eq_one`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2606_14002

noncomputable section

open FiniteFrame Module
open scoped InnerProductSpace InnerProduct

/-! ### Dual Frames and Canonical Dual -/

section DualFrames
variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [Fintype ι]
section
variable (𝕜)
/-- `G` is a dual frame of `F` over `𝕜` if both are frames and `∑ i, ⟪F i, x⟫_𝕜 • G i = x`. -/
def IsDualFrame (F G : ι → E) : Prop :=
  IsFrame 𝕜 F ∧ IsFrame 𝕜 G ∧ ∀ x : E, ∑ i, ⟪F i, x⟫_𝕜 • G i = x
theorem isDualFrame_def (F G : ι → E) :
    IsDualFrame 𝕜 F G = (IsFrame 𝕜 F ∧ IsFrame 𝕜 G ∧ ∀ x : E, ∑ i, ⟪F i, x⟫_𝕜 • G i = x) := rfl
end
@[simp, grind =]
theorem isDualFrame_iff {F G : ι → E} :
    IsDualFrame 𝕜 F G ↔ IsFrame 𝕜 F ∧ IsFrame 𝕜 G ∧ ∀ x : E, ∑ i, ⟪F i, x⟫_𝕜 • G i = x := Iff.rfl
/-- The first family in a dual frame pair is a frame. -/
theorem IsDualFrame.isFrame_left {F G : ι → E} (h : IsDualFrame 𝕜 F G) : IsFrame 𝕜 F := h.1
/-- The second family in a dual frame pair is a frame. -/
theorem IsDualFrame.isFrame_right {F G : ι → E} (h : IsDualFrame 𝕜 F G) : IsFrame 𝕜 G := h.2.1
/-- Reconstruction formula `∑ i, ⟪F i, x⟫_𝕜 • G i = x` for a dual frame pair `(F, G)`. -/
theorem IsDualFrame.reconstruction {F G : ι → E} (h : IsDualFrame 𝕜 F G) (x : E) :
    ∑ i, ⟪F i, x⟫_𝕜 • G i = x := h.2.2 x
private theorem inner_sum_inner_smul_eq_conj (A B : ι → E) (x y : E) :
    ⟪∑ i, ⟪A i, x⟫_𝕜 • B i, y⟫_𝕜 = starRingEnd 𝕜 ⟪∑ i, ⟪B i, y⟫_𝕜 • A i, x⟫_𝕜 := by
  rw [sum_inner, sum_inner, map_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_smul_left, inner_smul_left, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply,
    mul_comm]
/-- Swapping `F` and `u` in a vanishing reconstruction sum preserves vanishing. -/
theorem sum_inner_smul_eq_zero_iff_symm {F u : ι → E} :
    (∀ x : E, ∑ i, ⟪F i, x⟫_𝕜 • u i = 0) ↔ (∀ x : E, ∑ i, ⟪u i, x⟫_𝕜 • F i = 0) :=
  let imp (A B : ι → E) (h : ∀ x : E, ∑ i, ⟪A i, x⟫_𝕜 • B i = 0) (x : E) :
      ∑ i, ⟪B i, x⟫_𝕜 • A i = 0 := ext_inner_right 𝕜 fun y ↦ by
    rw [inner_zero_left, inner_sum_inner_smul_eq_conj, h y, inner_zero_left, map_zero]
  ⟨imp F u, imp u F⟩
/-- Symmetric reconstruction formula `∑ i, ⟪G i, x⟫_𝕜 • F i = x` for a dual frame pair `(F, G)`. -/
theorem IsDualFrame.reconstruction_symm {F G : ι → E} (h : IsDualFrame 𝕜 F G) (x : E) :
    ∑ i, ⟪G i, x⟫_𝕜 • F i = x := ext_inner_right 𝕜 fun y ↦ by
  rw [inner_sum_inner_smul_eq_conj, h.reconstruction y, inner_conj_symm]
/-- Symmetry of the dual frame relation. -/
theorem IsDualFrame.symm {F G : ι → E} (h : IsDualFrame 𝕜 F G) : IsDualFrame 𝕜 G F :=
  ⟨h.isFrame_right, h.isFrame_left, h.reconstruction_symm⟩
/-- Operator form of dual frame reconstruction: `T_G^* ∘ T_F = id`. -/
theorem IsDualFrame.synthesis_comp_analysis {F G : ι → E} (h : IsDualFrame 𝕜 F G) :
    TauCeti.synthesisMap 𝕜 G ∘ₗ TauCeti.analysisMap 𝕜 F = LinearMap.id := by
  ext x; simpa [TauCeti.synthesisMap_apply, TauCeti.analysisMap_apply] using h.reconstruction x
/-- Frame preservation under a linear isometric equivalence `U : E ≃ₗᵢ[𝕜] E`. -/
theorem isFrame_map_linearIsometryEquiv_iff (U : E ≃ₗᵢ[𝕜] E) {F : ι → E} :
    IsFrame 𝕜 (U ∘ F) ↔ IsFrame 𝕜 F := by
  have himp : ∀ (V : E ≃ₗᵢ[𝕜] E) (Φ : ι → E), IsFrame 𝕜 Φ → IsFrame 𝕜 (V ∘ Φ) := by
    rintro V Φ ⟨A, B, hA, hAB, hbound⟩; refine ⟨A, B, hA, hAB, fun x ↦ ?_⟩
    rw [show ∑ i, ‖⟪(V ∘ Φ) i, x⟫_𝕜‖ ^ 2 = ∑ i, ‖⟪Φ i, V.symm x⟫_𝕜‖ ^ 2 from
      Finset.sum_congr rfl fun i _ ↦ by
        rw [Function.comp_apply, LinearIsometryEquiv.inner_map_eq_flip], ← V.symm.norm_map x]
    exact hbound (V.symm x)
  exact ⟨fun h ↦ by convert himp U.symm (U ∘ F) h using 1; ext i; simp, himp U F⟩
/-- Dual-frame preservation under a linear isometric equivalence `U : E ≃ₗᵢ[𝕜] E`. -/
theorem isDualFrame_map_linearIsometryEquiv_iff (U : E ≃ₗᵢ[𝕜] E) {F G : ι → E} :
    IsDualFrame 𝕜 (U ∘ F) (U ∘ G) ↔ IsDualFrame 𝕜 F G := by
  have hrec : (∀ x : E, ∑ i, ⟪(U ∘ F) i, x⟫_𝕜 • (U ∘ G) i = x) ↔
      (∀ x : E, ∑ i, ⟪F i, x⟫_𝕜 • G i = x) := ⟨fun h x ↦ by
    simpa only [map_sum, map_smul, Function.comp_apply, LinearIsometryEquiv.inner_map_map,
      LinearIsometryEquiv.symm_apply_apply] using congrArg U.symm (h (U x)), fun h x ↦ by
    have hx := congrArg U (h (U.symm x))
    simp only [map_sum, map_smul, LinearIsometryEquiv.apply_symm_apply] at hx
    conv_rhs => rw [← hx]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [Function.comp_apply, Function.comp_apply, LinearIsometryEquiv.inner_map_eq_flip]⟩
  rw [isDualFrame_iff, isDualFrame_iff, isFrame_map_linearIsometryEquiv_iff,
    isFrame_map_linearIsometryEquiv_iff, hrec]
section
variable (𝕜)
/-- The canonical dual frame `i ↦ S_F⁻¹ (F i)` defined via `Ring.inverse`. -/
def canonDual (F : ι → E) (i : ι) : E := Ring.inverse (TauCeti.frameOperator 𝕜 F) (F i)
theorem canonDual_def (F : ι → E) :
    canonDual 𝕜 F = fun i ↦ Ring.inverse (TauCeti.frameOperator 𝕜 F) (F i) := rfl
/-- The set of all dual frames of `F : ι → E` over `𝕜`. -/
def dualFrameSet (F : ι → E) : Set (ι → E) := {G | IsDualFrame 𝕜 F G}
theorem dualFrameSet_def (F : ι → E) : dualFrameSet 𝕜 F = {G | IsDualFrame 𝕜 F G} := rfl
end
@[simp, grind =]
theorem canonDual_apply (F : ι → E) (i : ι) :
    canonDual 𝕜 F i = Ring.inverse (TauCeti.frameOperator 𝕜 F) (F i) := rfl
@[simp, grind =]
theorem mem_dualFrameSet_iff {F G : ι → E} : G ∈ dualFrameSet 𝕜 F ↔ IsDualFrame 𝕜 F G := Iff.rfl

section FiniteDim
variable [FiniteDimensional 𝕜 E]
private theorem isFrame_of_span_eq_top {Φ : ι → E}
    (hspan : Submodule.span 𝕜 (Set.range Φ) = ⊤) : IsFrame 𝕜 Φ := by
  have hub : ∀ x : E, ∑ i, ‖⟪Φ i, x⟫_𝕜‖ ^ 2 ≤ (∑ i, ‖Φ i‖ ^ 2) * ‖x‖ ^ 2 := fun x ↦ by
    rw [Finset.sum_mul]; exact Finset.sum_le_sum fun i _ ↦
      (pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm (𝕜 := 𝕜) (Φ i) x) 2).trans_eq
        (mul_pow _ _ _)
  rcases subsingleton_or_nontrivial E with _ | _
  · exact ⟨1, 1, zero_lt_one, le_rfl, fun x ↦ by simp [Subsingleton.elim x 0]⟩
  · have : ProperSpace E := FiniteDimensional.proper 𝕜 E
    have hpos_sph : ∀ x ∈ Metric.sphere (0 : E) 1, 0 < ∑ i, ‖⟪Φ i, x⟫_𝕜‖ ^ 2 := fun x hx ↦ by
      refine lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) fun h0 ↦ ?_
      have horth : ∀ i, ⟪Φ i, x⟫_𝕜 = 0 := fun i ↦ norm_eq_zero.mp (sq_eq_zero_iff.mp
        ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp h0.symm i (Finset.mem_univ i)))
      have hxx : ⟪x, x⟫_𝕜 = 0 := Submodule.span_induction (p := fun w _ ↦ ⟪w, x⟫_𝕜 = 0)
        (by rintro _ ⟨i, rfl⟩; exact horth i) (by simp)
        (fun _ _ _ _ ha hc ↦ by rw [inner_add_left, ha, hc, add_zero])
        (fun _ _ _ ha ↦ by rw [inner_smul_left, ha, mul_zero]) (hspan ▸ Submodule.mem_top)
      have hx1 : ‖x‖ = 1 := by simpa using hx
      rw [inner_self_eq_zero.mp hxx, norm_zero] at hx1; exact zero_ne_one hx1
    obtain ⟨v, hv⟩ := exists_ne (0 : E)
    obtain ⟨x₀, hx₀, hmin⟩ := (isCompact_sphere (0 : E) 1).exists_isMinOn
      ⟨(‖v‖⁻¹ : 𝕜) • v, by simp [norm_smul, (norm_pos_iff.mpr hv).ne']⟩
      (by fun_prop : Continuous fun x : E ↦ ∑ i, ‖⟪Φ i, x⟫_𝕜‖ ^ 2).continuousOn
    refine ⟨∑ i, ‖⟪Φ i, x₀⟫_𝕜‖ ^ 2, max (∑ i, ‖⟪Φ i, x₀⟫_𝕜‖ ^ 2) (∑ i, ‖Φ i‖ ^ 2),
      hpos_sph x₀ hx₀, le_max_left _ _, fun x ↦ ⟨?_, (hub x).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))⟩⟩
    by_cases hx : x = 0
    · simp [hx]
    · have hp : 0 < ‖x‖ := norm_pos_iff.mpr hx
      have hle : ∑ i, ‖⟪Φ i, x₀⟫_𝕜‖ ^ 2 ≤ ∑ i, ‖⟪Φ i, ((‖x‖⁻¹ : ℝ) : 𝕜) • x⟫_𝕜‖ ^ 2 :=
        hmin (by simp [norm_smul, hp.ne'])
      have hsc : ∑ i, ‖⟪Φ i, ((‖x‖⁻¹ : ℝ) : 𝕜) • x⟫_𝕜‖ ^ 2 =
          (‖x‖ ^ 2)⁻¹ * ∑ i, ‖⟪Φ i, x⟫_𝕜‖ ^ 2 := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by
          rw [inner_smul_right, norm_mul, RCLike.norm_ofReal,
            abs_of_nonneg (inv_nonneg.mpr (norm_nonneg x)), mul_pow, inv_pow]
      rw [hsc] at hle
      have hmul := mul_le_mul_of_nonneg_right hle (sq_nonneg ‖x‖)
      rwa [mul_comm (‖x‖ ^ 2)⁻¹, mul_assoc, inv_mul_cancel₀ (sq_pos_of_pos hp).ne', mul_one] at
        hmul
/-- In finite dimension, `(F, G)` is a dual frame pair iff `F` is a frame and `T_G^* ∘ T_F = id`.
-/
theorem isDualFrame_iff_synthesis_comp_analysis {F G : ι → E} :
    IsDualFrame 𝕜 F G ↔
      IsFrame 𝕜 F ∧ TauCeti.synthesisMap 𝕜 G ∘ₗ TauCeti.analysisMap 𝕜 F = LinearMap.id := by
  refine ⟨fun h ↦ ⟨h.isFrame_left, h.synthesis_comp_analysis⟩, fun ⟨hF, hid⟩ ↦ ?_⟩
  have hrec : ∀ x : E, ∑ i, ⟪F i, x⟫_𝕜 • G i = x := fun x ↦ by
    simpa [TauCeti.synthesisMap_apply, TauCeti.analysisMap_apply] using LinearMap.congr_fun hid x
  have hG : IsFrame 𝕜 G := isFrame_of_span_eq_top <| eq_top_iff.mpr fun x _ ↦ by
    rw [← hrec x]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  exact ⟨hF, hG, hrec⟩
/-- Trace identity `∑ i, ⟪G i, F i⟫_𝕜 = dim E` for any dual frame pair `(F, G)`. -/
theorem IsDualFrame.sum_inner_eq_finrank {F G : ι → E} (h : IsDualFrame 𝕜 F G) :
    ∑ i, ⟪G i, F i⟫_𝕜 = (finrank 𝕜 E : 𝕜) := by
  set b := stdOrthonormalBasis 𝕜 E
  have htr : LinearMap.trace 𝕜 E (LinearMap.id : E →ₗ[𝕜] E) = (finrank 𝕜 E : 𝕜) := by simp
  rw [← htr, ← h.symm.synthesis_comp_analysis, LinearMap.trace_eq_sum_inner _ b]
  simp only [LinearMap.comp_apply, TauCeti.synthesisMap_apply, TauCeti.analysisMap_apply,
    inner_sum, inner_smul_right]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hdecomp := congrArg (⟪G i, ·⟫_𝕜) (b.sum_repr' (F i))
  rw [inner_sum] at hdecomp; rw [← hdecomp]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [inner_smul_right, mul_comm]
/-- Conjugate trace identity `∑ i, ⟪F i, G i⟫_𝕜 = dim E` for any dual frame pair `(F, G)`. -/
theorem IsDualFrame.sum_inner_eq_finrank_symm {F G : ι → E} (h : IsDualFrame 𝕜 F G) :
    ∑ i, ⟪F i, G i⟫_𝕜 = (finrank 𝕜 E : 𝕜) := h.symm.sum_inner_eq_finrank
/-- Double inner-product trace identity `∑ i, ∑ j, ⟪G i, G j⟫_𝕜 * ⟪F j, F i⟫_𝕜 = dim E`. -/
theorem IsDualFrame.sum_inner_prod_eq_finrank {F G : ι → E} (h : IsDualFrame 𝕜 F G) :
    ∑ i, ∑ j, ⟪G i, G j⟫_𝕜 * ⟪F j, F i⟫_𝕜 = (finrank 𝕜 E : 𝕜) := by
  rw [← h.sum_inner_eq_finrank]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  conv_rhs => rw [← h.reconstruction (F i)]
  rw [inner_sum]; exact Finset.sum_congr rfl fun j _ ↦ by rw [inner_smul_right, mul_comm]
/-- For a finite frame `F`, its algebraic frame operator `TauCeti.frameOperator 𝕜 F` is a unit. -/
theorem isUnit_frameOperator {F : ι → E} (hF : IsFrame 𝕜 F) :
    IsUnit (TauCeti.frameOperator 𝕜 F) := by
  obtain ⟨A, _, hA, _, hbound⟩ := hF
  rw [LinearMap.isUnit_iff_ker_eq_bot, Submodule.eq_bot_iff]; intro x hx
  have hre : ∑ i, ‖⟪F i, x⟫_𝕜‖ ^ 2 = 0 := by
    rw [← TauCeti.re_inner_frameOperator_apply_self, LinearMap.mem_ker.mp hx, inner_zero_left,
      map_zero]
  have hsq : ‖x‖ ^ 2 ≤ 0 := le_of_mul_le_mul_left (by simpa using (hbound x).1.trans_eq hre) hA
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _)))
/-- Right inverse identity `S_F ∘ S_F⁻¹ = id` for the algebraic frame operator of `F`. -/
theorem frameOperator_comp_inverse {F : ι → E} (hF : IsFrame 𝕜 F) :
    TauCeti.frameOperator 𝕜 F ∘ₗ Ring.inverse (TauCeti.frameOperator 𝕜 F) = LinearMap.id :=
  Ring.mul_inverse_cancel _ (isUnit_frameOperator hF)
/-- Left inverse identity `S_F⁻¹ ∘ S_F = id` for the algebraic frame operator of `F`. -/
theorem inverse_comp_frameOperator {F : ι → E} (hF : IsFrame 𝕜 F) :
    Ring.inverse (TauCeti.frameOperator 𝕜 F) ∘ₗ TauCeti.frameOperator 𝕜 F = LinearMap.id :=
  Ring.inverse_mul_cancel _ (isUnit_frameOperator hF)
/-- Symmetry of `S_F⁻¹` for any frame `F`. -/
theorem isSymmetric_inverse_frameOperator {F : ι → E} (hF : IsFrame 𝕜 F) :
    (Ring.inverse (TauCeti.frameOperator 𝕜 F)).IsSymmetric := fun x y ↦ by
  set S := TauCeti.frameOperator 𝕜 F; set T := Ring.inverse S
  have hST : ∀ z, S (T z) = z := fun z ↦ LinearMap.congr_fun (frameOperator_comp_inverse hF) z
  calc ⟪T x, y⟫_𝕜 = ⟪T x, S (T y)⟫_𝕜 := by rw [hST]
    _ = ⟪S (T x), T y⟫_𝕜 := (TauCeti.isSymmetric_frameOperator F (T x) (T y)).symm
    _ = ⟪x, T y⟫_𝕜 := by rw [hST]
/-- The canonical dual `canonDual 𝕜 F` of any frame `F` is a dual frame of `F`. -/
theorem isDualFrame_canonDual {F : ι → E} (hF : IsFrame 𝕜 F) :
    IsDualFrame 𝕜 F (canonDual 𝕜 F) := by
  rw [isDualFrame_iff_synthesis_comp_analysis]; refine ⟨hF, ?_⟩; ext x
  simp only [LinearMap.comp_apply, TauCeti.synthesisMap_apply, TauCeti.analysisMap_apply,
    LinearMap.id_apply, canonDual_apply]
  have hsmul : ∑ i, ⟪F i, x⟫_𝕜 • Ring.inverse (TauCeti.frameOperator 𝕜 F) (F i) =
      Ring.inverse (TauCeti.frameOperator 𝕜 F) (∑ i, ⟪F i, x⟫_𝕜 • F i) := by
    rw [map_sum]; exact Finset.sum_congr rfl fun i _ ↦ (map_smul _ _ _).symm
  rw [hsmul, ← TauCeti.frameOperator_apply]
  exact LinearMap.congr_fun (inverse_comp_frameOperator hF) x
private theorem ringInverse_eq_of_isUnit_mul {R : Type*} [MonoidWithZero R] {a b : R}
    (ha : IsUnit a) (h : a * b = 1) : Ring.inverse a = b := by
  calc Ring.inverse a = Ring.inverse a * (a * b) := by rw [h, mul_one]
    _ = (Ring.inverse a * a) * b := (mul_assoc _ _ _).symm
    _ = b := by rw [Ring.inverse_mul_cancel _ ha, one_mul]
/-- For an `A`-tight frame `F`, `canonDual 𝕜 F i = A⁻¹ • F i`. -/
theorem canonDual_apply_of_isTight {A : ℝ} {F : ι → E} (hF : IsTight 𝕜 A F) (i : ι) :
    canonDual 𝕜 F i = ((A⁻¹ : ℝ) : 𝕜) • F i := by
  have hS : TauCeti.frameOperator 𝕜 F = (A : 𝕜) • LinearMap.id := by
    refine LinearMap.ext fun x ↦ ?_
    have hdiff_sym : (TauCeti.frameOperator 𝕜 F - (A : 𝕜) • LinearMap.id).IsSymmetric := by
      intro u v; simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
        inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, RCLike.conj_ofReal]
      rw [TauCeti.isSymmetric_frameOperator F u v]
    have h0 := hdiff_sym.inner_map_self_eq_zero.mp fun y ↦ by
      have hre : RCLike.re ⟪TauCeti.frameOperator 𝕜 F y, y⟫_𝕜 = A * ‖y‖ ^ 2 := by
        rw [TauCeti.re_inner_frameOperator_apply_self, hF.sum_norm_inner_sq y]
      have him : RCLike.im ⟪TauCeti.frameOperator 𝕜 F y, y⟫_𝕜 = 0 := RCLike.conj_eq_iff_im.mp
        ((inner_conj_symm y (TauCeti.frameOperator 𝕜 F y)).trans
          (TauCeti.isSymmetric_frameOperator (𝕜 := 𝕜) F y y).symm)
      have h1 : ⟪TauCeti.frameOperator 𝕜 F y, y⟫_𝕜 = ((A * ‖y‖ ^ 2 : ℝ) : 𝕜) :=
        RCLike.ext (by simpa using hre) (by simpa using him)
      simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, inner_sub_left, h1,
        inner_smul_left, RCLike.conj_ofReal, inner_self_eq_norm_sq_to_K, RCLike.ofReal_mul,
        RCLike.ofReal_pow, sub_self]
    exact sub_eq_zero.mp (LinearMap.congr_fun h0 x)
  have hinv : Ring.inverse (TauCeti.frameOperator 𝕜 F) = ((A⁻¹ : ℝ) : 𝕜) • LinearMap.id := by
    refine ringInverse_eq_of_isUnit_mul (isUnit_frameOperator hF.isFrame) ?_; rw [hS]; ext x
    change (A : 𝕜) • (((A⁻¹ : ℝ) : 𝕜) • x) = x
    rw [smul_smul, ← RCLike.ofReal_mul, mul_inv_cancel₀ hF.pos.ne', RCLike.ofReal_one, one_smul]
  rw [canonDual_apply, hinv, LinearMap.smul_apply, LinearMap.id_apply]
/-- A Parseval frame coincides with its canonical dual. -/
theorem canonDual_eq_self_of_isParseval {F : ι → E} (hF : IsParseval 𝕜 F) :
    canonDual 𝕜 F = F := by
  funext i; rw [canonDual_apply_of_isTight hF.isTight i]; simp
/-- Bridge between `canonDual 𝕜 F` and `FiniteFrame.canonicalDual 𝕜 F`. -/
theorem canonDual_eq_canonicalDual
    [CompleteSpace E] [Algebra ℝ (E →L[𝕜] E)] [IsScalarTower ℝ 𝕜 (E →L[𝕜] E)] {F : ι → E}
    (hF : IsFrame 𝕜 F) : canonDual 𝕜 F = canonicalDual 𝕜 F := by
  funext i
  have hS : (frameOp 𝕜 F).toLinearMap = TauCeti.frameOperator 𝕜 F := toLinearMap_frameOp F
  have hinv : Ring.inverse (TauCeti.frameOperator 𝕜 F) =
      ((frameOp 𝕜 F).invSqrt ∘L (frameOp 𝕜 F).invSqrt).toLinearMap := by
    refine ringInverse_eq_of_isUnit_mul (isUnit_frameOperator hF) ?_; ext x
    have hsp : IsStrictlyPositive (frameOp 𝕜 F) := isFrame_iff_isStrictlyPositive_frameOp.mp hF
    change TauCeti.frameOperator 𝕜 F (((frameOp 𝕜 F).invSqrt ∘L (frameOp 𝕜 F).invSqrt) x) = x
    rw [← hS]; exact DFunLike.congr_fun (ContinuousLinearMap.self_comp_invSqrt_comp_invSqrt hsp) x
  rw [canonDual_apply, hinv, canonicalDual_apply, ContinuousLinearMap.coe_coe]
/-- Unitary equivariance of the canonical dual: `canonDual 𝕜 (U ∘ F) = U ∘ canonDual 𝕜 F`. -/
theorem canonDual_map_linearIsometryEquiv (U : E ≃ₗᵢ[𝕜] E) {F : ι → E} (hF : IsFrame 𝕜 F) :
    canonDual 𝕜 (U ∘ F) = U ∘ canonDual 𝕜 F := by
  have hS : TauCeti.frameOperator 𝕜 (U ∘ F) =
      (U : E →ₗ[𝕜] E) ∘ₗ TauCeti.frameOperator 𝕜 F ∘ₗ (U.symm : E →ₗ[𝕜] E) := by
    ext x; simp only [TauCeti.frameOperator_apply, LinearMap.comp_apply, map_sum, map_smul,
      Function.comp_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [LinearIsometryEquiv.inner_map_eq_flip]; rfl
  have hUF : IsFrame 𝕜 (U ∘ F) := (isFrame_map_linearIsometryEquiv_iff U).mpr hF
  have hinv : Ring.inverse (TauCeti.frameOperator 𝕜 (U ∘ F)) =
      (U : E →ₗ[𝕜] E) ∘ₗ Ring.inverse (TauCeti.frameOperator 𝕜 F) ∘ₗ (U.symm : E →ₗ[𝕜] E) := by
    refine ringInverse_eq_of_isUnit_mul (isUnit_frameOperator hUF) ?_; rw [hS]; ext x
    simpa [mul_apply_eq_comp, LinearMap.comp_apply] using
      congrArg U (LinearMap.congr_fun (frameOperator_comp_inverse hF) (U.symm x))
  funext i; rw [canonDual_apply, hinv]; simp [Function.comp_apply, canonDual_apply]
/-- The canonical dual of a frame `F` belongs to `dualFrameSet 𝕜 F`. -/
theorem canonDual_mem_dualFrameSet {F : ι → E} (hF : IsFrame 𝕜 F) :
    canonDual 𝕜 F ∈ dualFrameSet 𝕜 F := isDualFrame_canonDual hF
/-- The set of dual frames of any finite frame `F` is nonempty. -/
theorem dualFrameSet_nonempty {F : ι → E} (hF : IsFrame 𝕜 F) :
    (dualFrameSet 𝕜 F).Nonempty := ⟨canonDual 𝕜 F, canonDual_mem_dualFrameSet hF⟩
/-- The set of dual frames of `F` is convex over `ℝ`. -/
theorem convex_dualFrameSet [Module ℝ E] [IsScalarTower ℝ 𝕜 E] (F : ι → E) :
    Convex ℝ (dualFrameSet 𝕜 F) := by
  intro G₁ hG₁ G₂ hG₂ a b _ _ hab
  rw [mem_dualFrameSet_iff, isDualFrame_iff_synthesis_comp_analysis] at hG₁ hG₂ ⊢
  refine ⟨hG₁.1, ?_⟩; ext x
  have h1 := LinearMap.congr_fun hG₁.2 x; have h2 := LinearMap.congr_fun hG₂.2 x
  simp only [LinearMap.comp_apply, TauCeti.synthesisMap_apply, TauCeti.analysisMap_apply,
    LinearMap.id_apply, Pi.add_apply, Pi.smul_apply] at h1 h2 ⊢
  have hterm : ∀ i, ⟪F i, x⟫_𝕜 • (a • G₁ i + b • G₂ i) =
      a • (⟪F i, x⟫_𝕜 • G₁ i) + b • (⟪F i, x⟫_𝕜 • G₂ i) := fun i ↦ by
    rw [smul_add, smul_comm (⟪F i, x⟫_𝕜) a, smul_comm (⟪F i, x⟫_𝕜) b]
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.smul_sum, h1, h2, ← add_smul, hab, one_smul]
/-- The set of dual frames of `F` is closed in `ι → E`. -/
theorem isClosed_dualFrameSet (F : ι → E) : IsClosed (dualFrameSet 𝕜 F) := by
  by_cases hF : IsFrame 𝕜 F
  · have hset : dualFrameSet 𝕜 F = ⋂ x : E, {G : ι → E | ∑ i, ⟪F i, x⟫_𝕜 • G i = x} := by
      ext G
      simp only [mem_dualFrameSet_iff, isDualFrame_iff_synthesis_comp_analysis, Set.mem_iInter,
        Set.mem_ofPred_eq, hF, true_and]
      exact ⟨fun h x ↦ by simpa [TauCeti.synthesisMap_apply, TauCeti.analysisMap_apply] using
          LinearMap.congr_fun h x,
        fun h ↦ by ext x; simpa [TauCeti.synthesisMap_apply, TauCeti.analysisMap_apply] using h x⟩
    rw [hset]; exact isClosed_iInter fun x ↦ isClosed_eq (by fun_prop) continuous_const
  · have hempty : dualFrameSet 𝕜 F = ∅ := Set.eq_empty_of_forall_notMem fun _ h ↦ hF h.1
    rw [hempty]; exact isClosed_empty
/-- Perturbation characterization of dual frames: `G` is a dual frame of `F` iff
`G i = canonDual 𝕜 F i + u i` with `∑ i, ⟪F i, x⟫_𝕜 • u i = 0` for all `x`. -/
theorem isDualFrame_iff_exists_perturbation {F G : ι → E} (hF : IsFrame 𝕜 F) :
    IsDualFrame 𝕜 F G ↔
      ∃ u : ι → E, (∀ i, G i = canonDual 𝕜 F i + u i) ∧
        (∀ x : E, ∑ i, ⟪F i, x⟫_𝕜 • u i = 0) := by
  refine ⟨fun hG ↦ ⟨fun i ↦ G i - canonDual 𝕜 F i, fun i ↦ (add_sub_cancel _ _).symm,
    fun x ↦ by simp_rw [smul_sub, Finset.sum_sub_distrib, hG.reconstruction x,
      (isDualFrame_canonDual hF).reconstruction x, sub_self]⟩, fun ⟨u, hGu, hu⟩ ↦ ?_⟩
  rw [isDualFrame_iff_synthesis_comp_analysis]; refine ⟨hF, ?_⟩; ext x
  simp only [LinearMap.comp_apply, TauCeti.synthesisMap_apply, TauCeti.analysisMap_apply,
    LinearMap.id_apply, hGu, smul_add, Finset.sum_add_distrib,
    (isDualFrame_canonDual hF).reconstruction x, hu x, add_zero]
end FiniteDim

end DualFrames

/-! ### Probability Distributions and Weight Number Sequences -/

section ProbabilityWeights
variable {ι : Type*} [Fintype ι]
/-- A discrete probability distribution `p : ι → ℝ` with `0 ≤ p i < 1` and `∑ i, p i = 1`. -/
def IsProbErasureDist (p : ι → ℝ) : Prop := (∀ i, 0 ≤ p i ∧ p i < 1) ∧ ∑ i, p i = 1
theorem isProbErasureDist_def (p : ι → ℝ) :
    IsProbErasureDist p = ((∀ i, 0 ≤ p i ∧ p i < 1) ∧ ∑ i, p i = 1) := rfl
@[simp, grind =]
theorem isProbErasureDist_iff {p : ι → ℝ} :
    IsProbErasureDist p ↔ (∀ i, 0 ≤ p i ∧ p i < 1) ∧ ∑ i, p i = 1 := Iff.rfl
/-- Any probabilistic erasure distribution requires at least `2` frame indices. -/
theorem IsProbErasureDist.two_le_card {p : ι → ℝ} (hp : IsProbErasureDist p) :
    2 ≤ Fintype.card ι := by
  by_contra hlt; push Not at hlt
  rcases Nat.eq_zero_or_pos (Fintype.card ι) with hc0 | hcpos
  · have : IsEmpty ι := Fintype.card_eq_zero_iff.mp hc0
    have hsum : ∑ i : ι, p i = 0 := by simp
    linarith [hp.2]
  · obtain ⟨i₀⟩ := Fintype.card_pos_iff.mp hcpos
    have huniv : (Finset.univ : Finset ι) = {i₀} := Finset.eq_singleton_iff_unique_mem.mpr
      ⟨Finset.mem_univ i₀, fun j _ ↦ (Fintype.card_le_one_iff.mp (by omega)) j i₀⟩
    have hsum : ∑ i, p i = p i₀ := by rw [huniv, Finset.sum_singleton]
    linarith [hp.1 i₀, hp.2]
/-- The weight sequence `q_i = (1 - p_i)⁻¹ * ((N - 1) / n)` associated with `p` and dimension `n`.
-/
def probWeightSeq (n : ℕ) (p : ι → ℝ) (i : ι) : ℝ :=
  (1 - p i)⁻¹ * ((Fintype.card ι - 1 : ℝ) / (n : ℝ))
theorem probWeightSeq_def (n : ℕ) (p : ι → ℝ) :
    probWeightSeq n p = fun i ↦ (1 - p i)⁻¹ * ((Fintype.card ι - 1 : ℝ) / (n : ℝ)) := rfl
@[simp, grind =]
theorem probWeightSeq_apply (n : ℕ) (p : ι → ℝ) (i : ι) :
    probWeightSeq n p i = (1 - p i)⁻¹ * ((Fintype.card ι - 1 : ℝ) / (n : ℝ)) := rfl
/-- A weight number sequence `q : ι → ℝ` for dimension `n` satisfies `0 < q i` and
`∑ i, (q i)⁻¹ = n`. -/
def IsWeightSeq (n : ℕ) (q : ι → ℝ) : Prop := (∀ i, 0 < q i) ∧ ∑ i, (q i)⁻¹ = (n : ℝ)
theorem isWeightSeq_def (n : ℕ) (q : ι → ℝ) :
    IsWeightSeq n q = ((∀ i, 0 < q i) ∧ ∑ i, (q i)⁻¹ = (n : ℝ)) := rfl
@[simp, grind =]
theorem isWeightSeq_iff {n : ℕ} {q : ι → ℝ} :
    IsWeightSeq n q ↔ (∀ i, 0 < q i) ∧ ∑ i, (q i)⁻¹ = (n : ℝ) := Iff.rfl
/-- Strict positivity of every entry of a weight number sequence. -/
theorem IsWeightSeq.pos {n : ℕ} {q : ι → ℝ} (hq : IsWeightSeq n q) (i : ι) : 0 < q i := hq.1 i
/-- Reciprocal sum identity `∑ i, (q i)⁻¹ = n` for a weight number sequence. -/
theorem IsWeightSeq.sum_inv {n : ℕ} {q : ι → ℝ} (hq : IsWeightSeq n q) :
    ∑ i, (q i)⁻¹ = (n : ℝ) := hq.2
/-- A weight number sequence for positive dimension `n > 0` requires a nonempty index type. -/
theorem IsWeightSeq.nonempty_of_pos {n : ℕ} {q : ι → ℝ} (hq : IsWeightSeq n q) (hn : 0 < n) :
    Nonempty ι := by
  by_contra hempty; rw [not_nonempty_iff] at hempty
  have hsum : ∑ i : ι, (q i)⁻¹ = 0 := by simp
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  linarith [hq.sum_inv]
/-- Positivity of `probWeightSeq n p i` when `0 < n`. -/
theorem IsProbErasureDist.probWeightSeq_pos {n : ℕ} {p : ι → ℝ} (hp : IsProbErasureDist p)
    (hn : 0 < n) (i : ι) : 0 < probWeightSeq n p i := by
  rw [probWeightSeq_apply]
  have hcard : (2 : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast hp.two_le_card
  exact mul_pos (inv_pos.mpr (sub_pos.mpr (hp.1 i).2)) (div_pos (by linarith) (Nat.cast_pos.mpr hn))
/-- `probWeightSeq n p` is a weight number sequence for any positive dimension `n > 0`. -/
theorem IsProbErasureDist.isWeightSeq_probWeightSeq {n : ℕ} {p : ι → ℝ} (hp : IsProbErasureDist p)
    (hn : 0 < n) : IsWeightSeq n (probWeightSeq n p) := by
  refine ⟨hp.probWeightSeq_pos hn, ?_⟩
  have hcard : (2 : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast hp.two_le_card
  have hN1 : (Fintype.card ι : ℝ) - 1 ≠ 0 := by linarith
  have hsum_sub : ∑ i : ι, (1 - p i) = (Fintype.card ι : ℝ) - 1 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, hp.2]
  simp only [probWeightSeq_apply, mul_inv, inv_inv, inv_div]
  rw [← Finset.sum_mul, hsum_sub, mul_div_cancel₀ _ hN1]
/-- Lower bound `1 ≤ probWeightSeq n p i` when `0 < n < Fintype.card ι`. -/
theorem IsProbErasureDist.one_le_probWeightSeq {n : ℕ} {p : ι → ℝ} (hp : IsProbErasureDist p)
    (hn : 0 < n) (hN : n < Fintype.card ι) (i : ι) : 1 ≤ probWeightSeq n p i := by
  rw [probWeightSeq_apply]
  have hinv : 1 ≤ (1 - p i)⁻¹ :=
    (one_le_inv₀ (sub_pos.mpr (hp.1 i).2)).mpr (by linarith [(hp.1 i).1])
  have hdiv : 1 ≤ ((Fintype.card ι : ℝ) - 1) / (n : ℝ) := (one_le_div (Nat.cast_pos.mpr hn)).mpr
    (by have : (n : ℝ) + 1 ≤ (Fintype.card ι : ℝ) := by exact_mod_cast hN
        linarith)
  nlinarith
end ProbabilityWeights

/-! ### Probabilistic Error Operator, Hilbert--Schmidt Norm, and Optimal Dual Hierarchy -/

section ProbErrorOp
variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
section
variable (𝕜)
/-- Probabilistic erasure error operator `x ↦ ∑ i ∈ Λ, (q i * ⟪F i, x⟫_𝕜) • G i`. -/
def probErrorOp (F G : ι → E) (q : ι → ℝ) (Λ : Finset ι) : E →ₗ[𝕜] E :=
  ∑ i ∈ Λ, LinearMap.smulRight (algebraMap ℝ 𝕜 (q i) • (innerSL 𝕜 (F i)).toLinearMap) (G i)
theorem probErrorOp_def (F G : ι → E) (q : ι → ℝ) (Λ : Finset ι) :
    probErrorOp 𝕜 F G q Λ =
      ∑ i ∈ Λ, LinearMap.smulRight (algebraMap ℝ 𝕜 (q i) • (innerSL 𝕜 (F i)).toLinearMap) (G i) :=
  rfl
end
@[simp, grind =]
theorem probErrorOp_apply (F G : ι → E) (q : ι → ℝ) (Λ : Finset ι) (x : E) :
    probErrorOp 𝕜 F G q Λ x = ∑ i ∈ Λ, ((q i : 𝕜) * ⟪F i, x⟫_𝕜) • G i := by
  simp [probErrorOp_def, Algebra.smul_def]
/-- Factorization `probErrorOp 𝕜 F G q Λ = T_G^* ∘ D_{q, Λ} ∘ T_F`. -/
theorem probErrorOp_eq_synthesis_comp_diag_comp_analysis [Fintype ι] [DecidableEq ι]
    (F G : ι → E) (q : ι → ℝ) (Λ : Finset ι) :
    probErrorOp 𝕜 F G q Λ = TauCeti.synthesisMap 𝕜 G ∘ₗ
      Matrix.toEuclideanLin (Matrix.diagonal fun i : ι ↦ if i ∈ Λ then (q i : 𝕜) else 0) ∘ₗ
      TauCeti.analysisMap 𝕜 F := by
  ext x; simp only [probErrorOp_apply, LinearMap.comp_apply, TauCeti.synthesisMap_apply,
    TauCeti.analysisMap_apply, Matrix.toLpLin_apply, Matrix.mulVec_diagonal]
  rw [← Finset.sum_subset (Finset.subset_univ Λ)]
  · exact Finset.sum_congr rfl fun i hi ↦ by simp [hi]
  · intro i _ hi; simp [hi]
theorem probErrorOp_add_dual (F G₁ G₂ : ι → E) (q : ι → ℝ) (Λ : Finset ι) :
    probErrorOp 𝕜 F (G₁ + G₂) q Λ = probErrorOp 𝕜 F G₁ q Λ + probErrorOp 𝕜 F G₂ q Λ := by
  ext x; simp [probErrorOp_apply, smul_add, Finset.sum_add_distrib]
theorem probErrorOp_smul_dual (F G : ι → E) (q : ι → ℝ) (Λ : Finset ι) (c : 𝕜) :
    probErrorOp 𝕜 F (c • G) q Λ = c • probErrorOp 𝕜 F G q Λ := by
  ext x; simp only [probErrorOp_apply, LinearMap.smul_apply, Pi.smul_apply, Finset.smul_sum,
    smul_smul]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [mul_comm]
theorem probErrorOp_singleton (F G : ι → E) (q : ι → ℝ) (i : ι) (x : E) :
    probErrorOp 𝕜 F G q {i} x = ((q i : 𝕜) * ⟪F i, x⟫_𝕜) • G i := by simp [probErrorOp_apply]
/-- Unitary conjugation of `probErrorOp`. -/
theorem probErrorOp_map_linearIsometryEquiv (U : E ≃ₗᵢ[𝕜] E) (F G : ι → E) (q : ι → ℝ)
    (Λ : Finset ι) :
    probErrorOp 𝕜 (U ∘ F) (U ∘ G) q Λ =
      (U : E →ₗ[𝕜] E) ∘ₗ probErrorOp 𝕜 F G q Λ ∘ₗ (U.symm : E →ₗ[𝕜] E) := by
  ext x; simp only [probErrorOp_apply, LinearMap.comp_apply, map_sum, map_smul, Function.comp_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [LinearIsometryEquiv.inner_map_eq_flip]; rfl

section FrobeniusIdentities
variable [FiniteDimensional 𝕜 E]
/-- Squared Hilbert--Schmidt (Frobenius) norm of `probErrorOp 𝕜 F G q Λ`:
`‖probErrorOp 𝕜 F G q Λ‖_F^2 = ∑ i ∈ Λ, ∑ j ∈ Λ, q i * q j * re (⟪G i, G j⟫_𝕜 * ⟪F j, F i⟫_𝕜)`.
-/
theorem sq_frobenius_probErrorOp (F G : ι → E) (q : ι → ℝ) (Λ : Finset ι) :
    TauCeti.UnitarilyInvariantSeminorm.frobenius 𝕜 E E (probErrorOp 𝕜 F G q Λ) ^ 2 =
      ∑ i ∈ Λ, ∑ j ∈ Λ, q i * q j * RCLike.re (⟪G i, G j⟫_𝕜 * ⟪F j, F i⟫_𝕜) := by
  set b := stdOrthonormalBasis 𝕜 E
  rw [TauCeti.UnitarilyInvariantSeminorm.sq_frobenius_apply b]
  have hterm : ∀ k, ‖probErrorOp 𝕜 F G q Λ (b k)‖ ^ 2 = RCLike.re (∑ i ∈ Λ, ∑ j ∈ Λ,
      ((q i * q j : ℝ) : 𝕜) * (⟪G i, G j⟫_𝕜 * (⟪b k, F i⟫_𝕜 * ⟪F j, b k⟫_𝕜))) := fun k ↦ by
    rw [← @inner_self_eq_norm_sq 𝕜, probErrorOp_apply, sum_inner]; congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [inner_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [inner_smul_left, inner_smul_right, map_mul, RCLike.conj_ofReal, RCLike.ofReal_mul,
        inner_conj_symm (b k) (F i)]; ring
  simp_rw [hterm, ← map_sum]; rw [Finset.sum_comm]
  have hswap : ∑ i ∈ Λ, ∑ k, ∑ j ∈ Λ,
      ((q i * q j : ℝ) : 𝕜) * (⟪G i, G j⟫_𝕜 * (⟪b k, F i⟫_𝕜 * ⟪F j, b k⟫_𝕜)) =
      ∑ i ∈ Λ, ∑ j ∈ Λ, ((q i * q j : ℝ) : 𝕜) * (⟪G i, G j⟫_𝕜 * ⟪F j, F i⟫_𝕜) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [← Finset.mul_sum, ← Finset.mul_sum]; congr 2
    have hinner := congrArg (⟪F j, ·⟫_𝕜) (b.sum_repr' (F i))
    rw [inner_sum] at hinner; rw [← hinner]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [inner_smul_right, mul_comm]
  rw [hswap, map_sum]; exact Finset.sum_congr rfl fun i _ ↦ by
    rw [map_sum]; exact Finset.sum_congr rfl fun j _ ↦ RCLike.re_ofReal_mul _ _
/-- Hilbert--Schmidt norm of a singleton probabilistic erasure error operator. -/
theorem frobenius_probErrorOp_singleton (F G : ι → E) (q : ι → ℝ) {i : ι} (hq : 0 ≤ q i) :
    TauCeti.UnitarilyInvariantSeminorm.frobenius 𝕜 E E (probErrorOp 𝕜 F G q {i}) =
      q i * ‖F i‖ * ‖G i‖ := by
  have hsq : TauCeti.UnitarilyInvariantSeminorm.frobenius 𝕜 E E (probErrorOp 𝕜 F G q {i}) ^ 2 =
      (q i * ‖F i‖ * ‖G i‖) ^ 2 := by
    rw [sq_frobenius_probErrorOp]; simp only [Finset.sum_singleton, inner_self_eq_norm_sq_to_K,
      ← RCLike.ofReal_pow, ← RCLike.ofReal_mul, RCLike.ofReal_re]; ring
  nlinarith [apply_nonneg (TauCeti.UnitarilyInvariantSeminorm.frobenius 𝕜 E E)
    (probErrorOp 𝕜 F G q {i}), mul_nonneg (mul_nonneg hq (norm_nonneg (F i))) (norm_nonneg (G i))]
/-- Unitary invariance of the Hilbert--Schmidt norm of `probErrorOp`. -/
theorem frobenius_probErrorOp_map_linearIsometryEquiv (U : E ≃ₗᵢ[𝕜] E) (F G : ι → E) (q : ι → ℝ)
    (Λ : Finset ι) :
    TauCeti.UnitarilyInvariantSeminorm.frobenius 𝕜 E E (probErrorOp 𝕜 (U ∘ F) (U ∘ G) q Λ) =
      TauCeti.UnitarilyInvariantSeminorm.frobenius 𝕜 E E (probErrorOp 𝕜 F G q Λ) := by
  rw [probErrorOp_map_linearIsometryEquiv]
  exact (TauCeti.UnitarilyInvariantSeminorm.frobenius 𝕜 E E).map_linearIsometryEquiv_comp_comp
    U U.symm (probErrorOp 𝕜 F G q Λ)
/-- Continuity of `G ↦ ‖probErrorOp 𝕜 F G q Λ‖_F` on `ι → E`. -/
theorem continuous_frobenius_probErrorOp (F : ι → E) (q : ι → ℝ) (Λ : Finset ι) :
    Continuous fun G : ι → E ↦
      TauCeti.UnitarilyInvariantSeminorm.frobenius 𝕜 E E (probErrorOp 𝕜 F G q Λ) :=
  (by fun_prop : Continuous fun G : ι → E ↦
      Real.sqrt (∑ i ∈ Λ, ∑ j ∈ Λ, q i * q j * RCLike.re (⟪G i, G j⟫_𝕜 * ⟪F j, F i⟫_𝕜))).congr
    fun G ↦ by rw [← sq_frobenius_probErrorOp, Real.sqrt_sq (apply_nonneg _ _)]
/-- Convexity of `G ↦ ‖probErrorOp 𝕜 F G q Λ‖_F` on `Set.univ` over `ℝ`. -/
theorem convexOn_frobenius_probErrorOp [Module ℝ E] [IsScalarTower ℝ 𝕜 E]
    (F : ι → E) (q : ι → ℝ) (Λ : Finset ι) :
    ConvexOn ℝ Set.univ fun G : ι → E ↦
      TauCeti.UnitarilyInvariantSeminorm.frobenius 𝕜 E E (probErrorOp 𝕜 F G q Λ) := by
  refine ⟨convex_univ, fun G₁ _ G₂ _ a b ha hb _ ↦ ?_⟩; dsimp only
  have hsmul : ∀ (r : ℝ) (G : ι → E), r • G = (r : 𝕜) • G := fun r G ↦ by
    ext i; exact RCLike.real_smul_eq_coe_smul (K := 𝕜) r (G i)
  rw [hsmul a G₁, hsmul b G₂, probErrorOp_add_dual, probErrorOp_smul_dual, probErrorOp_smul_dual]
  set N := TauCeti.UnitarilyInvariantSeminorm.frobenius 𝕜 E E
  exact (map_add_le_add N _ _).trans_eq (by
    rw [map_smul_eq_mul N, map_smul_eq_mul N, RCLike.norm_ofReal, RCLike.norm_ofReal,
      abs_of_nonneg ha, abs_of_nonneg hb, smul_eq_mul, smul_eq_mul])
section
variable (𝕜)
/-- Maximum Hilbert--Schmidt probabilistic `k`-erasure error over `k`-element sets `Λ`. -/
def probErasureError (F G : ι → E) (q : ι → ℝ) (k : ℕ) : ℝ :=
  sSup {r : ℝ | ∃ Λ : Finset ι, Λ.card = k ∧
    r = TauCeti.UnitarilyInvariantSeminorm.frobenius 𝕜 E E (probErrorOp 𝕜 F G q Λ)}
theorem probErasureError_def (F G : ι → E) (q : ι → ℝ) (k : ℕ) :
    probErasureError 𝕜 F G q k =
      sSup {r : ℝ | ∃ Λ : Finset ι, Λ.card = k ∧
        r = TauCeti.UnitarilyInvariantSeminorm.frobenius 𝕜 E E (probErrorOp 𝕜 F G q Λ)} := rfl
end
/-- Unitary invariance of `probErasureError`. -/
theorem probErasureError_map_linearIsometryEquiv (U : E ≃ₗᵢ[𝕜] E) (F G : ι → E) (q : ι → ℝ)
    (k : ℕ) : probErasureError 𝕜 (U ∘ F) (U ∘ G) q k = probErasureError 𝕜 F G q k := by
  simp only [probErasureError_def, frobenius_probErrorOp_map_linearIsometryEquiv]
/-- Finite maximum formula for `probErasureError` over `Finset.univ.powersetCard k`. -/
theorem probErasureError_eq_sup' [Fintype ι] (F G : ι → E) (q : ι → ℝ) {k : ℕ}
    (hk : (Finset.univ.powersetCard k : Finset (Finset ι)).Nonempty) :
    probErasureError 𝕜 F G q k =
      (Finset.univ.powersetCard k).sup' hk fun Λ ↦
        TauCeti.UnitarilyInvariantSeminorm.frobenius 𝕜 E E (probErrorOp 𝕜 F G q Λ) := by
  classical
  rw [probErasureError_def]
  set f : Finset ι → ℝ := fun Λ ↦
    TauCeti.UnitarilyInvariantSeminorm.frobenius 𝕜 E E (probErrorOp 𝕜 F G q Λ)
  have hset : {r : ℝ | ∃ Λ : Finset ι, Λ.card = k ∧ r = f Λ} =
      (f '' ((Finset.univ.powersetCard k : Finset (Finset ι)) : Set (Finset ι))) := by
    ext r; simp only [Set.mem_ofPred_eq, Set.mem_image, Finset.mem_coe, Finset.mem_powersetCard,
      Finset.subset_univ, true_and, eq_comm (a := r)]
  rw [hset, ← Finset.sup'_eq_csSup_image _ hk]
/-- Every `k`-element erasure set `Λ` has error at most `probErasureError 𝕜 F G q k`. -/
theorem le_probErasureError [Finite ι] (F G : ι → E) (q : ι → ℝ) {k : ℕ} {Λ : Finset ι}
    (hΛ : Λ.card = k) :
    TauCeti.UnitarilyInvariantSeminorm.frobenius 𝕜 E E (probErrorOp 𝕜 F G q Λ) ≤
      probErasureError 𝕜 F G q k := by
  have := Fintype.ofFinite ι
  rw [probErasureError_eq_sup' F G q ⟨Λ, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hΛ⟩⟩]
  exact Finset.le_sup' (fun s ↦ TauCeti.UnitarilyInvariantSeminorm.frobenius 𝕜 E E
    (probErrorOp 𝕜 F G q s)) (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hΛ⟩)
/-- Upper bound for `probErasureError 𝕜 F G q k` from a uniform bound over `k`-element sets. -/
theorem probErasureError_le [Fintype ι] (F G : ι → E) (q : ι → ℝ) {k : ℕ} {c : ℝ}
    (hk : k ≤ Fintype.card ι)
    (hc : ∀ Λ : Finset ι, Λ.card = k →
      TauCeti.UnitarilyInvariantSeminorm.frobenius 𝕜 E E (probErrorOp 𝕜 F G q Λ) ≤ c) :
    probErasureError 𝕜 F G q k ≤ c := by
  have hne : (Finset.univ.powersetCard k : Finset (Finset ι)).Nonempty :=
    Finset.powersetCard_nonempty.mpr (by simpa using hk)
  rw [probErasureError_eq_sup' F G q hne, Finset.sup'_le_iff]
  exact fun Λ hΛ ↦ hc Λ (Finset.mem_powersetCard.mp hΛ).2
/-- Nonnegativity of `probErasureError 𝕜 F G q k`. -/
theorem probErasureError_nonneg [Finite ι] (F G : ι → E) (q : ι → ℝ) (k : ℕ) :
    0 ≤ probErasureError 𝕜 F G q k := by
  have := Fintype.ofFinite ι
  by_cases hk : k ≤ Fintype.card ι
  · obtain ⟨Λ, hΛ⟩ := Finset.powersetCard_nonempty.mpr (by simpa using hk : k ≤ Finset.univ.card)
    exact (apply_nonneg _ _).trans (le_probErasureError F G q (Finset.mem_powersetCard.mp hΛ).2)
  · have hempty : {r : ℝ | ∃ Λ : Finset ι, Λ.card = k ∧
        r = TauCeti.UnitarilyInvariantSeminorm.frobenius 𝕜 E E (probErrorOp 𝕜 F G q Λ)} = ∅ := by
      ext r; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      intro Λ hΛ _; exact hk (hΛ ▸ Finset.card_le_univ Λ)
    rw [probErasureError_def, hempty, Real.sSup_empty]

section FintypeIndex
variable [Fintype ι]
/-- Continuity of `G ↦ probErasureError 𝕜 F G q k` on `ι → E` for `k ≤ Fintype.card ι`. -/
theorem continuous_probErasureError (F : ι → E) (q : ι → ℝ) {k : ℕ} (hk : k ≤ Fintype.card ι) :
    Continuous fun G : ι → E ↦ probErasureError 𝕜 F G q k := by
  classical
  have hne : (Finset.univ.powersetCard k : Finset (Finset ι)).Nonempty :=
    Finset.powersetCard_nonempty.mpr (by simpa using hk)
  rw [show (fun G : ι → E ↦ probErasureError 𝕜 F G q k) = fun G ↦ (Finset.univ.powersetCard k).sup'
    hne fun Λ ↦ TauCeti.UnitarilyInvariantSeminorm.frobenius 𝕜 E E (probErrorOp 𝕜 F G q Λ) from
    funext fun G ↦ probErasureError_eq_sup' F G q hne]
  exact Continuous.finset_sup'_apply hne fun Λ _ ↦ continuous_frobenius_probErrorOp (𝕜 := 𝕜) F q Λ
/-- Convexity of `G ↦ probErasureError 𝕜 F G q k` on `Set.univ` for `k ≤ Fintype.card ι`. -/
theorem convexOn_probErasureError [Module ℝ E] [IsScalarTower ℝ 𝕜 E]
    (F : ι → E) (q : ι → ℝ) {k : ℕ} (hk : k ≤ Fintype.card ι) :
    ConvexOn ℝ Set.univ fun G : ι → E ↦ probErasureError 𝕜 F G q k := by
  have hne : (Finset.univ.powersetCard k : Finset (Finset ι)).Nonempty :=
    Finset.powersetCard_nonempty.mpr (by simpa using hk)
  refine ⟨convex_univ, fun G₁ _ G₂ _ a b ha hb hab ↦ ?_⟩; dsimp only
  rw [probErasureError_eq_sup' (𝕜 := 𝕜) F (a • G₁ + b • G₂) q hne, Finset.sup'_le_iff]
  intro Λ hΛ
  exact ((convexOn_frobenius_probErrorOp (𝕜 := 𝕜) F q Λ).2 (Set.mem_univ G₁) (Set.mem_univ G₂)
    ha hb hab).trans (add_le_add
      (mul_le_mul_of_nonneg_left (le_probErasureError F G₁ q (Finset.mem_powersetCard.mp hΛ).2) ha)
      (mul_le_mul_of_nonneg_left (le_probErasureError F G₂ q (Finset.mem_powersetCard.mp hΛ).2) hb))
section
variable (𝕜)
/-- Inductively defined set of `k`-erasure probabilistic optimal dual frames of `F`. -/
def optDualSet (F : ι → E) (q : ι → ℝ) : ℕ → Set (ι → E)
  | 0 => dualFrameSet 𝕜 F
  | k + 1 =>
    {G ∈ optDualSet F q k |
      probErasureError 𝕜 F G q (k + 1) =
        sInf ((fun H ↦ probErasureError 𝕜 F H q (k + 1)) '' optDualSet F q k)}
/-- Inductively defined optimal probabilistic `k`-erasure error of `F`. -/
def optProbErasureError (F : ι → E) (q : ι → ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => sInf ((fun H ↦ probErasureError 𝕜 F H q (k + 1)) '' optDualSet 𝕜 F q k)
/-- Predicate stating that `G` is a `k`-erasure probabilistic optimal dual frame of `F`. -/
def IsProbOptDual (F : ι → E) (q : ι → ℝ) (k : ℕ) (G : ι → E) : Prop :=
  G ∈ optDualSet 𝕜 F q k
/-- Global infimum of `probErasureError 𝕜 F G q k` over all dual frames `G` of `F`. -/
def globalInfProbErasureError (F : ι → E) (q : ι → ℝ) (k : ℕ) : ℝ :=
  sInf ((fun H ↦ probErasureError 𝕜 F H q k) '' dualFrameSet 𝕜 F)
theorem globalInfProbErasureError_def (F : ι → E) (q : ι → ℝ) (k : ℕ) :
    globalInfProbErasureError 𝕜 F q k =
      sInf ((fun H ↦ probErasureError 𝕜 F H q k) '' dualFrameSet 𝕜 F) := rfl
theorem isProbOptDual_def (F : ι → E) (q : ι → ℝ) (k : ℕ) (G : ι → E) :
    IsProbOptDual 𝕜 F q k G = (G ∈ optDualSet 𝕜 F q k) := rfl
end
@[simp]
theorem optDualSet_zero (F : ι → E) (q : ι → ℝ) : optDualSet 𝕜 F q 0 = dualFrameSet 𝕜 F := rfl
theorem optDualSet_succ (F : ι → E) (q : ι → ℝ) (k : ℕ) :
    optDualSet 𝕜 F q (k + 1) =
      {G ∈ optDualSet 𝕜 F q k |
        probErasureError 𝕜 F G q (k + 1) = optProbErasureError 𝕜 F q (k + 1)} := rfl
theorem optProbErasureError_succ (F : ι → E) (q : ι → ℝ) (k : ℕ) :
    optProbErasureError 𝕜 F q (k + 1) =
      sInf ((fun H ↦ probErasureError 𝕜 F H q (k + 1)) '' optDualSet 𝕜 F q k) := rfl
@[simp, grind =]
theorem isProbOptDual_iff {F G : ι → E} {q : ι → ℝ} {k : ℕ} :
    IsProbOptDual 𝕜 F q k G ↔ G ∈ optDualSet 𝕜 F q k := Iff.rfl
theorem isProbOptDual_zero_iff {F G : ι → E} {q : ι → ℝ} :
    IsProbOptDual 𝕜 F q 0 G ↔ IsDualFrame 𝕜 F G := Iff.rfl
theorem isProbOptDual_succ_iff {F G : ι → E} {q : ι → ℝ} {k : ℕ} :
    IsProbOptDual 𝕜 F q (k + 1) G ↔
      IsProbOptDual 𝕜 F q k G ∧
        probErasureError 𝕜 F G q (k + 1) = optProbErasureError 𝕜 F q (k + 1) := Iff.rfl
/-- Every `k`-erasure probabilistic optimal dual is a dual frame of `F`. -/
theorem IsProbOptDual.isDualFrame {F G : ι → E} {q : ι → ℝ} {k : ℕ}
    (h : IsProbOptDual 𝕜 F q k G) : IsDualFrame 𝕜 F G := by
  induction k with | zero => exact h | succ k ih => exact ih h.1
/-- Monotonicity in erasure level: `k`-optimality implies `m`-optimality for `m ≤ k`. -/
theorem IsProbOptDual.mono {F G : ι → E} {q : ι → ℝ} {m k : ℕ}
    (h : IsProbOptDual 𝕜 F q k G) (hmk : m ≤ k) : IsProbOptDual 𝕜 F q m G := by
  induction k with
  | zero => rw [Nat.le_zero.mp hmk]; exact h
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le hmk with rfl | hlt
    · exact h
    · exact ih h.1 (Nat.lt_succ_iff.mp hlt)
/-- Upper bound `optProbErasureError 𝕜 F q (k + 1) ≤ probErasureError 𝕜 F G q (k + 1)`. -/
theorem optProbErasureError_le {F G : ι → E} {q : ι → ℝ} {k : ℕ}
    (hG : IsProbOptDual 𝕜 F q k G) :
    optProbErasureError 𝕜 F q (k + 1) ≤ probErasureError 𝕜 F G q (k + 1) := by
  rw [optProbErasureError_succ]; refine csInf_le ⟨0, ?_⟩ ⟨G, hG, rfl⟩
  rintro _ ⟨H, _, rfl⟩; exact probErasureError_nonneg F H q (k + 1)
/-- Lower bound for `optProbErasureError 𝕜 F q (k + 1)` from a uniform bound on `optDualSet`. -/
theorem le_optProbErasureError {F : ι → E} {q : ι → ℝ} {k : ℕ} {c : ℝ}
    (hne : (optDualSet 𝕜 F q k).Nonempty)
    (hc : ∀ G, IsProbOptDual 𝕜 F q k G → c ≤ probErasureError 𝕜 F G q (k + 1)) :
    c ≤ optProbErasureError 𝕜 F q (k + 1) := by
  rw [optProbErasureError_succ]; refine le_csInf (hne.image _) ?_
  rintro _ ⟨G, hG, rfl⟩; exact hc G hG
/-- Variational characterization of `1`-erasure probabilistic optimal duals. -/
theorem isProbOptDual_one_iff {F G : ι → E} {q : ι → ℝ} :
    IsProbOptDual 𝕜 F q 1 G ↔
      IsDualFrame 𝕜 F G ∧ ∀ H, IsDualFrame 𝕜 F H →
        probErasureError 𝕜 F G q 1 ≤ probErasureError 𝕜 F H q 1 := by
  rw [isProbOptDual_succ_iff, isProbOptDual_zero_iff]
  refine ⟨fun ⟨hG, heq⟩ ↦ ⟨hG, fun H hH ↦ heq ▸ optProbErasureError_le (k := 0) hH⟩,
    fun ⟨hG, hmin⟩ ↦ ⟨hG, le_antisymm (le_optProbErasureError (k := 0) ⟨G, hG⟩ hmin)
      (optProbErasureError_le (k := 0) hG)⟩⟩
/-- Variational characterization of `(k + 1)`-erasure probabilistic optimal duals. -/
theorem isProbOptDual_succ_iff_le {F G : ι → E} {q : ι → ℝ} {k : ℕ} :
    IsProbOptDual 𝕜 F q (k + 1) G ↔
      IsProbOptDual 𝕜 F q k G ∧ ∀ H, IsProbOptDual 𝕜 F q k H →
        probErasureError 𝕜 F G q (k + 1) ≤ probErasureError 𝕜 F H q (k + 1) := by
  rw [isProbOptDual_succ_iff]
  refine ⟨fun ⟨hG, heq⟩ ↦ ⟨hG, fun H hH ↦ heq ▸ optProbErasureError_le hH⟩,
    fun ⟨hG, hmin⟩ ↦ ⟨hG, le_antisymm (le_optProbErasureError ⟨G, hG⟩ hmin)
      (optProbErasureError_le hG)⟩⟩
/-- Unique `1`-erasure optimal dual remains the unique `k`-erasure optimal dual for all `k ≥ 1`. -/
theorem optDualSet_eq_singleton_of_one {F G : ι → E} {q : ι → ℝ}
    (h1 : optDualSet 𝕜 F q 1 = {G}) {k : ℕ} (hk : 1 ≤ k) :
    optDualSet 𝕜 F q k = {G} := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  induction m with
  | zero => exact h1
  | succ m ih =>
    have hprev : optDualSet 𝕜 F q (m + 1) = {G} := ih (Nat.succ_le_succ (Nat.zero_le m))
    ext H; simp only [Set.mem_singleton_iff]
    rw [← isProbOptDual_iff, isProbOptDual_succ_iff_le, isProbOptDual_iff, hprev,
      Set.mem_singleton_iff]
    refine ⟨fun h ↦ h.1, ?_⟩; rintro rfl; refine ⟨rfl, fun H' hH' ↦ ?_⟩
    rw [isProbOptDual_iff, hprev, Set.mem_singleton_iff] at hH'; rw [hH']
end FintypeIndex

end FrobeniusIdentities

end ProbErrorOp

/-! ### Probabilistic 1-Uniform and 2-Uniform Dual Frames -/

section UniformDuals
variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [Fintype ι]
section
variable (𝕜)
/-- A dual frame `G` of `F` is a probabilistic 1-uniform dual if `q i * ⟪G i, F i⟫_𝕜 = c`. -/
def IsProbOneUniformDual (F : ι → E) (q : ι → ℝ) (G : ι → E) : Prop :=
  IsDualFrame 𝕜 F G ∧ ∃ c : 𝕜, ∀ i, (q i : 𝕜) * ⟪G i, F i⟫_𝕜 = c
theorem isProbOneUniformDual_def (F : ι → E) (q : ι → ℝ) (G : ι → E) :
    IsProbOneUniformDual 𝕜 F q G =
      (IsDualFrame 𝕜 F G ∧ ∃ c : 𝕜, ∀ i, (q i : 𝕜) * ⟪G i, F i⟫_𝕜 = c) := rfl
/-- A probabilistic 1-uniform dual `G` is probabilistic 2-uniform if
`q i * q j * ⟪G j, F i⟫_𝕜 * ⟪G i, F j⟫_𝕜 = c'` for all `i ≠ j`. -/
def IsProbTwoUniformDual (F : ι → E) (q : ι → ℝ) (G : ι → E) : Prop :=
  IsProbOneUniformDual 𝕜 F q G ∧
    ∃ c' : 𝕜, ∀ i j, i ≠ j → (q i : 𝕜) * (q j : 𝕜) * ⟪G j, F i⟫_𝕜 * ⟪G i, F j⟫_𝕜 = c'
theorem isProbTwoUniformDual_def (F : ι → E) (q : ι → ℝ) (G : ι → E) :
    IsProbTwoUniformDual 𝕜 F q G =
      (IsProbOneUniformDual 𝕜 F q G ∧
        ∃ c' : 𝕜, ∀ i j, i ≠ j → (q i : 𝕜) * (q j : 𝕜) * ⟪G j, F i⟫_𝕜 * ⟪G i, F j⟫_𝕜 = c') := rfl
end
@[simp, grind =]
theorem isProbOneUniformDual_iff {F G : ι → E} {q : ι → ℝ} :
    IsProbOneUniformDual 𝕜 F q G ↔
      IsDualFrame 𝕜 F G ∧ ∃ c : 𝕜, ∀ i, (q i : 𝕜) * ⟪G i, F i⟫_𝕜 = c := Iff.rfl
@[simp, grind =]
theorem isProbTwoUniformDual_iff {F G : ι → E} {q : ι → ℝ} :
    IsProbTwoUniformDual 𝕜 F q G ↔
      IsProbOneUniformDual 𝕜 F q G ∧
        ∃ c' : 𝕜, ∀ i j, i ≠ j → (q i : 𝕜) * (q j : 𝕜) * ⟪G j, F i⟫_𝕜 * ⟪G i, F j⟫_𝕜 = c' :=
  Iff.rfl
/-- For a weight sequence `q` in dimension `n > 0`, any probabilistic 1-uniform dual has `c = 1`.
-/
theorem IsProbOneUniformDual.const_eq_one [FiniteDimensional 𝕜 E] {F G : ι → E} {q : ι → ℝ}
    (hdim : 0 < finrank 𝕜 E) (hq : IsWeightSeq (finrank 𝕜 E) q)
    (hG : IsProbOneUniformDual 𝕜 F q G) (i : ι) : (q i : 𝕜) * ⟪G i, F i⟫_𝕜 = 1 := by
  obtain ⟨hdual, c, hc⟩ := hG
  have hsum : ∑ j, ⟪G j, F j⟫_𝕜 = c * (finrank 𝕜 E : 𝕜) := by
    calc ∑ j, ⟪G j, F j⟫_𝕜
        = ∑ j, c * ((q j)⁻¹ : ℝ) := Finset.sum_congr rfl fun j _ ↦ by
          rw [← hc j, mul_assoc, mul_comm (⟪G j, F j⟫_𝕜), ← mul_assoc,
            ← RCLike.ofReal_mul, mul_inv_cancel₀ (hq.pos j).ne', RCLike.ofReal_one, one_mul]
      _ = c * ∑ j, (((q j)⁻¹ : ℝ) : 𝕜) := (Finset.mul_sum _ _ _).symm
      _ = c * (finrank 𝕜 E : 𝕜) := by rw [← RCLike.ofReal_sum, hq.sum_inv, RCLike.ofReal_natCast]
  have htr : (finrank 𝕜 E : 𝕜) = c * (finrank 𝕜 E : 𝕜) :=
    hdual.sum_inner_eq_finrank.symm.trans hsum
  have hc1 : c = 1 := mul_right_cancel₀ (Nat.cast_ne_zero.mpr hdim.ne') (by simpa using htr.symm)
  rw [hc i, hc1]
end UniformDuals

/-! ### Single-Erasure Formula, Sharp Lower Bound, and Equality Characterization -/

section SingleErasure
variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E]
/-- Single-erasure error formula: `probErasureError 𝕜 F G q 1 = max_i q i * ‖F i‖ * ‖G i‖`. -/
theorem probErasureError_one_eq_sup' [Fintype ι] [Nonempty ι] (F G : ι → E) {q : ι → ℝ}
    (hq : ∀ i, 0 ≤ q i) :
    probErasureError 𝕜 F G q 1 =
      Finset.univ.sup' Finset.univ_nonempty fun i ↦ q i * ‖F i‖ * ‖G i‖ := by
  have hne : (Finset.univ.powersetCard 1 : Finset (Finset ι)).Nonempty :=
    Finset.powersetCard_nonempty.mpr (by simpa using Nat.succ_le_of_lt (Fintype.card_pos (α := ι)))
  rw [probErasureError_eq_sup' F G q hne]
  refine le_antisymm ?_ ?_
  · rw [Finset.sup'_le_iff]; intro Λ hΛ
    obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp (Finset.mem_powersetCard.mp hΛ).2
    rw [frobenius_probErrorOp_singleton F G q (hq i)]
    exact Finset.le_sup' (fun j ↦ q j * ‖F j‖ * ‖G j‖) (Finset.mem_univ i)
  · rw [Finset.sup'_le_iff]; intro i _
    rw [← frobenius_probErrorOp_singleton (𝕜 := 𝕜) F G q (hq i)]
    exact Finset.le_sup'
      (fun Λ ↦ TauCeti.UnitarilyInvariantSeminorm.frobenius 𝕜 E E (probErrorOp 𝕜 F G q Λ))
      (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_singleton i⟩)
/-- Every index `i` satisfies `q i * ‖F i‖ * ‖G i‖ ≤ probErasureError 𝕜 F G q 1`. -/
theorem le_probErasureError_one [Finite ι] (F G : ι → E) {q : ι → ℝ} {i : ι} (hq : 0 ≤ q i) :
    q i * ‖F i‖ * ‖G i‖ ≤ probErasureError 𝕜 F G q 1 := by
  rw [← frobenius_probErrorOp_singleton (𝕜 := 𝕜) F G q hq]
  exact le_probErasureError F G q (Finset.card_singleton i)
/-- Upper bound for `probErasureError 𝕜 F G q 1` from a uniform bound on `q i * ‖F i‖ * ‖G i‖`. -/
theorem probErasureError_one_le [Finite ι] [Nonempty ι] (F G : ι → E) {q : ι → ℝ}
    (hq : ∀ i, 0 ≤ q i) {c : ℝ} (hc : ∀ i, q i * ‖F i‖ * ‖G i‖ ≤ c) :
    probErasureError 𝕜 F G q 1 ≤ c := by
  have := Fintype.ofFinite ι
  rw [probErasureError_one_eq_sup' F G hq, Finset.sup'_le_iff]; exact fun i _ ↦ hc i
variable [Fintype ι]
private theorem finrank_le_sum_norm_mul_norm {F G : ι → E} (hdual : IsDualFrame 𝕜 F G) :
    (finrank 𝕜 E : ℝ) ≤ ∑ i, ‖F i‖ * ‖G i‖ :=
  calc (finrank 𝕜 E : ℝ) = ‖(finrank 𝕜 E : 𝕜)‖ := by simp
    _ = ‖∑ i, ⟪G i, F i⟫_𝕜‖ := by rw [hdual.sum_inner_eq_finrank]
    _ ≤ ∑ i, ‖⟪G i, F i⟫_𝕜‖ := norm_sum_le _ _
    _ ≤ ∑ i, ‖G i‖ * ‖F i‖ := Finset.sum_le_sum fun _ _ ↦ norm_inner_le_norm _ _
    _ = ∑ i, ‖F i‖ * ‖G i‖ := Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
/-- Sharp lower bound `1 ≤ probErasureError 𝕜 F G q 1` for dual frame `(F, G)` and weight `q`. -/
theorem one_le_probErasureError_one {F G : ι → E} {q : ι → ℝ}
    (hdim : 0 < finrank 𝕜 E) (hq : IsWeightSeq (finrank 𝕜 E) q) (hdual : IsDualFrame 𝕜 F G) :
    1 ≤ probErasureError 𝕜 F G q 1 := by
  have : Nonempty ι := hq.nonempty_of_pos hdim
  by_contra hlt; push Not at hlt
  have hlt_i : ∀ i, ‖F i‖ * ‖G i‖ < (q i)⁻¹ := fun i ↦ by
    have hi : q i * (‖F i‖ * ‖G i‖) < 1 := by
      have := (le_probErasureError_one (𝕜 := 𝕜) F G (hq.pos i).le).trans_lt hlt; linarith
    exact lt_of_mul_lt_mul_left (by rwa [mul_inv_cancel₀ (hq.pos i).ne']) (hq.pos i).le
  have hsum_lt := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ hlt_i i
  linarith [finrank_le_sum_norm_mul_norm hdual, hq.sum_inv]
/-- Equality characterization `probErasureError 𝕜 F G q 1 = 1 ↔ ∀ i, ‖F i‖ * ‖G i‖ = (q i)⁻¹`. -/
theorem probErasureError_one_eq_one_iff {F G : ι → E} {q : ι → ℝ}
    (hdim : 0 < finrank 𝕜 E) (hq : IsWeightSeq (finrank 𝕜 E) q) (hdual : IsDualFrame 𝕜 F G) :
    probErasureError 𝕜 F G q 1 = 1 ↔ ∀ i, ‖F i‖ * ‖G i‖ = (q i)⁻¹ := by
  have : Nonempty ι := hq.nonempty_of_pos hdim
  constructor
  · intro heq i
    have hle : ∀ j, ‖F j‖ * ‖G j‖ ≤ (q j)⁻¹ := fun j ↦ by
      have hj : q j * (‖F j‖ * ‖G j‖) ≤ 1 := by
        have := (le_probErasureError_one (𝕜 := 𝕜) F G (hq.pos j).le).trans_eq heq; linarith
      exact le_of_mul_le_mul_left (by rwa [mul_inv_cancel₀ (hq.pos j).ne']) (hq.pos j)
    refine le_antisymm (hle i) ?_; by_contra hlt; push Not at hlt
    have hsum_lt := Finset.sum_lt_sum (fun j _ ↦ hle j) ⟨i, Finset.mem_univ i, hlt⟩
    linarith [finrank_le_sum_norm_mul_norm hdual, hq.sum_inv]
  · intro h; refine le_antisymm ?_ (one_le_probErasureError_one hdim hq hdual)
    refine probErasureError_one_le F G (fun j ↦ (hq.pos j).le) fun j ↦ ?_
    rw [mul_assoc, h j, mul_inv_cancel₀ (hq.pos j).ne']
/-- When `probErasureError 𝕜 F G q 1 = 1`, `⟪G i, F i⟫_𝕜 = (q i)⁻¹` for every `i`. -/
theorem inner_eq_inv_weight_of_probErasureError_one_eq_one {F G : ι → E} {q : ι → ℝ}
    (hdim : 0 < finrank 𝕜 E) (hq : IsWeightSeq (finrank 𝕜 E) q) (hdual : IsDualFrame 𝕜 F G)
    (heq : probErasureError 𝕜 F G q 1 = 1) (i : ι) : ⟪G i, F i⟫_𝕜 = (((q i)⁻¹ : ℝ) : 𝕜) := by
  have hnorm := (probErasureError_one_eq_one_iff hdim hq hdual).mp heq
  have hre_le : ∀ j, RCLike.re ⟪G j, F j⟫_𝕜 ≤ (q j)⁻¹ := fun j ↦
    (RCLike.re_le_norm _).trans ((norm_inner_le_norm _ _).trans_eq ((mul_comm _ _).trans (hnorm j)))
  have hre_eq : RCLike.re ⟪G i, F i⟫_𝕜 = (q i)⁻¹ := by
    have hdiff : ∑ j, ((q j)⁻¹ - RCLike.re ⟪G j, F j⟫_𝕜) = 0 := by
      rw [Finset.sum_sub_distrib, ← map_sum, hdual.sum_inner_eq_finrank, RCLike.natCast_re,
        hq.sum_inv, sub_self]
    linarith [(Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sub_nonneg.mpr (hre_le j)).mp
      hdiff i (Finset.mem_univ i)]
  have hnorm_le : ‖⟪G i, F i⟫_𝕜‖ ≤ (q i)⁻¹ :=
    (norm_inner_le_norm _ _).trans_eq ((mul_comm _ _).trans (hnorm i))
  have him : RCLike.im ⟪G i, F i⟫_𝕜 = 0 := by
    have hsq : RCLike.re ⟪G i, F i⟫_𝕜 ^ 2 + RCLike.im ⟪G i, F i⟫_𝕜 ^ 2 = ‖⟪G i, F i⟫_𝕜‖ ^ 2 := by
      rw [← RCLike.normSq_eq_def', RCLike.normSq_apply, sq, sq]
    have hle_sq := pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2; rw [hre_eq] at hsq
    exact sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _))
  exact RCLike.ext (by rw [RCLike.ofReal_re]; exact hre_eq) (by rw [RCLike.ofReal_im]; exact him)
/-- Any dual frame attaining `probErasureError 𝕜 F G q 1 = 1` is a probabilistic 1-uniform dual. -/
theorem isProbOneUniformDual_of_probErasureError_one_eq_one {F G : ι → E} {q : ι → ℝ}
    (hdim : 0 < finrank 𝕜 E) (hq : IsWeightSeq (finrank 𝕜 E) q) (hdual : IsDualFrame 𝕜 F G)
    (heq : probErasureError 𝕜 F G q 1 = 1) : IsProbOneUniformDual 𝕜 F q G := by
  refine ⟨hdual, 1, fun i ↦ ?_⟩
  rw [inner_eq_inv_weight_of_probErasureError_one_eq_one hdim hq hdual heq i,
    ← RCLike.ofReal_mul, mul_inv_cancel₀ (hq.pos i).ne', RCLike.ofReal_one]
/-- Exact alignment formula at `probErasureError 𝕜 F G q 1 = 1`:
`F i ≠ 0` and `G i = (q i * ‖F i‖ ^ 2)⁻¹ • F i`. -/
theorem eq_smul_of_probErasureError_one_eq_one {F G : ι → E} {q : ι → ℝ}
    (hdim : 0 < finrank 𝕜 E) (hq : IsWeightSeq (finrank 𝕜 E) q) (hdual : IsDualFrame 𝕜 F G)
    (heq : probErasureError 𝕜 F G q 1 = 1) (i : ι) :
    F i ≠ 0 ∧ G i = (((q i * ‖F i‖ ^ 2)⁻¹ : ℝ) : 𝕜) • F i := by
  have hnorm := (probErasureError_one_eq_one_iff hdim hq hdual).mp heq i
  have hFi_ne : F i ≠ 0 := fun h0 ↦ by
    rw [h0, norm_zero, zero_mul] at hnorm; exact (inv_pos.mpr (hq.pos i)).ne' hnorm.symm
  refine ⟨hFi_ne, ?_⟩
  have hinner := inner_eq_inv_weight_of_probErasureError_one_eq_one hdim hq hdual heq i
  have hinner_symm : ⟪F i, G i⟫_𝕜 = (((q i)⁻¹ : ℝ) : 𝕜) := by
    rw [← inner_conj_symm, hinner, RCLike.conj_ofReal]
  set c : ℝ := (q i * ‖F i‖ ^ 2)⁻¹; have hFi_pos : 0 < ‖F i‖ := norm_pos_iff.mpr hFi_ne
  have hGi_norm : ‖G i‖ = (q i * ‖F i‖)⁻¹ := by
    field_simp [hFi_pos.ne', (hq.pos i).ne'] at hnorm ⊢; linarith
  have hdiff_sq : ‖G i - (c : 𝕜) • F i‖ ^ 2 = 0 := by
    rw [← @inner_self_eq_norm_sq 𝕜, inner_sub_left, inner_sub_right, inner_sub_right,
      inner_smul_right, inner_smul_left, inner_smul_right, inner_smul_left, RCLike.conj_ofReal,
      hinner, hinner_symm, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K]
    simp only [map_sub, RCLike.re_ofReal_mul, RCLike.ofReal_re, ← RCLike.ofReal_pow]
    rw [hGi_norm]; dsimp [c]; field_simp [(hq.pos i).ne', hFi_pos.ne']; ring
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff_sq))
end SingleErasure

end

end Papers.arxiv_2606_14002
