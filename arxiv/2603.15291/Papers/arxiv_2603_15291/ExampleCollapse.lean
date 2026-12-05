module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Tian,
   "Classification in Active Dimension 2 for Weighted Residual Dynamics",
   arXiv:2603.15291 (v1), https://arxiv.org/abs/2603.15291v1.
   Original paper copyright (c) 2026 James Tian, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized
   in Lean 4; no endorsement by the original author is implied.
   See README.md. -/

public import Papers.arxiv_2603_15291.ActiveClassification
public import Papers.arxiv_2603_15291.InverseDynamics

/-!
# Three-Dimensional Stabilized-Support Collapse and Codimension-2 Witness

This module formalizes Example 2.4 from Section 2 and a
concrete codimension-`2` non-vacuity witness for Corollary 4.2 on
`EuclideanSpace ℂ (Fin 3)` from James Tian, *Classification in Active Dimension 2 for Weighted
Residual Dynamics*, `arXiv:2603.15291v1`.

Embedding the coupled `2 × 2` matrix `[[1, 1], [1, 2]]` onto `E = span{e₁, e₂} ≤ ℂ³` and taking
the rank-one projection `P = rankOne ℂ u u` with `u = (1 / √2) (e₀ + e₁)` produces a positive
operator iteration `(R_n)` whose range stays equal to `E` for every `n ≥ 0` while `R_n → 0` in
operator norm, demonstrating that the stabilized support `E` need not coincide with the range of
the limit `R_∞ = 0`.

## Main declarations

* `Papers.arxiv_2603_15291.coupledCollapseSubspace`,
  `Papers.arxiv_2603_15291.coupledCollapseUnitVec`,
  `Papers.arxiv_2603_15291.coupledCollapseProj`,
  `Papers.arxiv_2603_15291.coupledCollapseInit`,
  `Papers.arxiv_2603_15291.norm_coupledCollapseUnitVec`,
  `Papers.arxiv_2603_15291.isStarProjection_coupledCollapseProj`,
  `Papers.arxiv_2603_15291.coupledCollapseInit_nonneg`,
  `Papers.arxiv_2603_15291.ker_coupledCollapseInit`,
  `Papers.arxiv_2603_15291.starProjection_coupledCollapseSubspace_unitVec`,
  `Papers.arxiv_2603_15291.range_weightedResidualIter_coupledCollapseInit`,
  `Papers.arxiv_2603_15291.tendsto_weightedResidualIter_coupledCollapseInit_zero`,
  `Papers.arxiv_2603_15291.weightedResidualLimit_coupledCollapseInit_eq_zero`,
  `Papers.arxiv_2603_15291.range_weightedResidualLimit_coupledCollapseInit_ne`:
  three-dimensional stabilized-support collapse construction on `EuclideanSpace ℂ (Fin 3)`.
* `Papers.arxiv_2603_15291.exists_maxReducingOrthogonal_codimTwo_limit_ne_zero_finThree`:
  concrete codimension-`2` non-vacuity witness on `EuclideanSpace ℂ (Fin 3)`.

## Source correspondence

Corresponds to `arXiv:2603.15291v1` (`wr-limit.tex`):
* `\label{exa:2-4}`, `\label{eq:2-2}` (lines 474–621):
  `Papers.arxiv_2603_15291.coupledCollapseSubspace`,
  `Papers.arxiv_2603_15291.coupledCollapseUnitVec`,
  `Papers.arxiv_2603_15291.coupledCollapseProj`,
  `Papers.arxiv_2603_15291.coupledCollapseInit`,
  `Papers.arxiv_2603_15291.norm_coupledCollapseUnitVec`,
  `Papers.arxiv_2603_15291.isStarProjection_coupledCollapseProj`,
  `Papers.arxiv_2603_15291.coupledCollapseInit_nonneg`,
  `Papers.arxiv_2603_15291.ker_coupledCollapseInit`,
  `Papers.arxiv_2603_15291.starProjection_coupledCollapseSubspace_unitVec`,
  `Papers.arxiv_2603_15291.range_weightedResidualIter_coupledCollapseInit`,
  `Papers.arxiv_2603_15291.tendsto_weightedResidualIter_coupledCollapseInit_zero`,
  `Papers.arxiv_2603_15291.weightedResidualLimit_coupledCollapseInit_eq_zero`,
  `Papers.arxiv_2603_15291.range_weightedResidualLimit_coupledCollapseInit_ne`.
* `\label{cor:4-2}` (lines 1077–1114):
  `Papers.arxiv_2603_15291.exists_maxReducingOrthogonal_codimTwo_limit_ne_zero_finThree`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2603_15291

open Filter InnerProductSpace Topology
open ContinuousLinearMap
open scoped InnerProductSpace InnerProduct

/-! ### Section 1: Three-Dimensional Stabilized-Support Collapse Construction -/

section CoupledCollapseFinThree

private noncomputable abbrev e₀Two : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
private noncomputable abbrev e₁Two : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 1

private noncomputable abbrev v₀Three : EuclideanSpace ℂ (Fin 3) := EuclideanSpace.single 0 1
private noncomputable abbrev v₁Three : EuclideanSpace ℂ (Fin 3) := EuclideanSpace.single 1 1
private noncomputable abbrev v₂Three : EuclideanSpace ℂ (Fin 3) := EuclideanSpace.single 2 1

private noncomputable def coupledBlockTwo :
    EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  rankOne ℂ e₀Two e₀Two + (rankOne ℂ e₀Two e₁Two + rankOne ℂ e₁Two e₀Two) +
    (2 : ℝ) • rankOne ℂ e₁Two e₁Two

private lemma coupledBlockTwo_apply_zero (y : EuclideanSpace ℂ (Fin 2)) :
    coupledBlockTwo y 0 = y 0 + y 1 := by
  simp [coupledBlockTwo, rankOne_apply, e₀Two, e₁Two, EuclideanSpace.inner_single_left,
    EuclideanSpace.single, ← Complex.coe_smul]

private lemma coupledBlockTwo_apply_one (y : EuclideanSpace ℂ (Fin 2)) :
    coupledBlockTwo y 1 = y 0 + 2 * y 1 := by
  simp [coupledBlockTwo, rankOne_apply, e₀Two, e₁Two, EuclideanSpace.inner_single_left,
    EuclideanSpace.single, ← Complex.coe_smul]

private lemma isSelfAdjoint_coupledBlockTwo : IsSelfAdjoint coupledBlockTwo := by
  rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint]
  dsimp only [coupledBlockTwo]
  rw [← Complex.coe_smul (2 : ℝ)]
  simp only [map_add, map_smulₛₗ, Complex.conj_ofReal, InnerProductSpace.adjoint_rankOne]
  rw [add_comm (rankOne ℂ e₁Two e₀Two) (rankOne ℂ e₀Two e₁Two)]

private lemma isStrictlyPositive_coupledBlockTwo : IsStrictlyPositive coupledBlockTwo := by
  refine isStrictlyPositive_iff_exists_coercive.mpr
    ⟨isSelfAdjoint_coupledBlockTwo, 1 / 4, by norm_num, fun y ↦ ?_⟩
  have hnorm : ‖y‖ ^ 2 =
      (y 0).re ^ 2 + (y 0).im ^ 2 + (y 1).re ^ 2 + (y 1).im ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Complex.sq_norm, Complex.sq_norm,
      Complex.normSq_apply, Complex.normSq_apply]
    ring
  have hre : RCLike.re ⟪y, coupledBlockTwo y⟫_ℂ =
      ((y 0).re ^ 2 + 2 * (y 0).re * (y 1).re + 2 * (y 1).re ^ 2) +
        ((y 0).im ^ 2 + 2 * (y 0).im * (y 1).im + 2 * (y 1).im ^ 2) := by
    rw [PiLp.inner_apply, Fin.sum_univ_two, coupledBlockTwo_apply_zero,
      coupledBlockTwo_apply_one, RCLike.re_to_complex]
    simp only [RCLike.inner_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.re_ofNat, Complex.im_ofNat]
    ring
  rw [hnorm, hre]
  have hquad : ∀ p q : ℝ, (1 / 4) * (p ^ 2 + q ^ 2) ≤ p ^ 2 + 2 * p * q + 2 * q ^ 2 :=
    fun p q ↦ by
      linarith [show 0 ≤ (3 / 4) * (p + (4 / 3) * q) ^ 2 + (5 / 12) * q ^ 2 by positivity]
  linarith [hquad (y 0).re (y 1).re, hquad (y 0).im (y 1).im]

/-- The two-dimensional active subspace `span{e₁, e₂} ≤ EuclideanSpace ℂ (Fin 3)`. -/
noncomputable def coupledCollapseSubspace : Submodule ℂ (EuclideanSpace ℂ (Fin 3)) :=
  ℂ ∙ EuclideanSpace.single 1 1 ⊔ ℂ ∙ EuclideanSpace.single 2 1

/-- Unfolds `Papers.arxiv_2603_15291.coupledCollapseSubspace`. -/
theorem coupledCollapseSubspace_def :
    coupledCollapseSubspace = (ℂ ∙ (EuclideanSpace.single 1 1 : EuclideanSpace ℂ (Fin 3))) ⊔
      (ℂ ∙ (EuclideanSpace.single 2 1 : EuclideanSpace ℂ (Fin 3))) := rfl

/-- The tilted unit vector `u = (1 / √2) • e₀ + (1 / √2) • e₁` in `EuclideanSpace ℂ (Fin 3)`. -/
noncomputable def coupledCollapseUnitVec : EuclideanSpace ℂ (Fin 3) :=
  ((Real.sqrt 2)⁻¹ : ℝ) • EuclideanSpace.single 0 1 +
    ((Real.sqrt 2)⁻¹ : ℝ) • EuclideanSpace.single 1 1

/-- Unfolds `Papers.arxiv_2603_15291.coupledCollapseUnitVec`. -/
theorem coupledCollapseUnitVec_def :
    coupledCollapseUnitVec =
      ((Real.sqrt 2)⁻¹ : ℝ) • (EuclideanSpace.single 0 1 : EuclideanSpace ℂ (Fin 3)) +
        ((Real.sqrt 2)⁻¹ : ℝ) • (EuclideanSpace.single 1 1 : EuclideanSpace ℂ (Fin 3)) := rfl

/-- The rank-one orthogonal projection `P = rankOne ℂ u u` on `EuclideanSpace ℂ (Fin 3)`. -/
noncomputable def coupledCollapseProj : EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3) :=
  rankOne ℂ coupledCollapseUnitVec coupledCollapseUnitVec

/-- Unfolds `Papers.arxiv_2603_15291.coupledCollapseProj`. -/
theorem coupledCollapseProj_def :
    coupledCollapseProj = rankOne ℂ coupledCollapseUnitVec coupledCollapseUnitVec := rfl

/-- The positive initial operator `0_{ℂ e₀} ⊕ [[1, 1], [1, 2]]` on `EuclideanSpace ℂ (Fin 3)`. -/
noncomputable def coupledCollapseInit : EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3) :=
  rankOne ℂ (EuclideanSpace.single 1 1) (EuclideanSpace.single 1 1) +
    (rankOne ℂ (EuclideanSpace.single 1 1) (EuclideanSpace.single 2 1) +
      rankOne ℂ (EuclideanSpace.single 2 1) (EuclideanSpace.single 1 1)) +
    (2 : ℝ) • rankOne ℂ (EuclideanSpace.single 2 1) (EuclideanSpace.single 2 1)

/-- Unfolds `Papers.arxiv_2603_15291.coupledCollapseInit`. -/
theorem coupledCollapseInit_def :
    coupledCollapseInit = rankOne ℂ (EuclideanSpace.single 1 1) (EuclideanSpace.single 1 1) +
      (rankOne ℂ (EuclideanSpace.single 1 1) (EuclideanSpace.single 2 1) +
        rankOne ℂ (EuclideanSpace.single 2 1) (EuclideanSpace.single 1 1)) +
      (2 : ℝ) • rankOne ℂ (EuclideanSpace.single 2 1) (EuclideanSpace.single 2 1) := rfl

private lemma mem_coupledCollapseSubspace_iff (x : EuclideanSpace ℂ (Fin 3)) :
    x ∈ coupledCollapseSubspace ↔ x 0 = 0 := by
  refine ⟨fun hx ↦ ?_, fun hx0 ↦ ?_⟩
  · rcases Submodule.mem_sup.mp hx with ⟨_, hy, _, hz, rfl⟩
    obtain ⟨cy, rfl⟩ := Submodule.mem_span_singleton.mp hy
    obtain ⟨cz, rfl⟩ := Submodule.mem_span_singleton.mp hz; simp [EuclideanSpace.single]
  · rw [show x = x 1 • v₁Three + x 2 • v₂Three by
      ext i; fin_cases i <;> dsimp only <;> simp [hx0, v₁Three, v₂Three, EuclideanSpace.single],
      coupledCollapseSubspace_def]
    exact Submodule.add_mem_sup (Submodule.mem_span_singleton.mpr ⟨x 1, rfl⟩)
      (Submodule.mem_span_singleton.mpr ⟨x 2, rfl⟩)

private lemma coupledCollapseSubspace_eq_orthogonal :
    coupledCollapseSubspace = (ℂ ∙ v₀Three)ᗮ := by
  ext x; rw [mem_coupledCollapseSubspace_iff, Submodule.mem_orthogonal]
  refine ⟨fun hx0 u hu ↦ ?_, fun horth ↦ ?_⟩
  · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu
    simp [v₀Three, inner_smul_left, EuclideanSpace.inner_single_left, hx0]
  · simpa [v₀Three, EuclideanSpace.inner_single_left] using
      horth v₀Three (Submodule.mem_span_singleton_self v₀Three)

private noncomputable def coupledEmbedCLM :
    EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 3) :=
  rankOne ℂ v₁Three e₀Two + rankOne ℂ v₂Three e₁Two

private lemma coupledEmbedCLM_apply_coords (y : EuclideanSpace ℂ (Fin 2)) :
    coupledEmbedCLM y 0 = 0 ∧ coupledEmbedCLM y 1 = y 0 ∧ coupledEmbedCLM y 2 = y 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [coupledEmbedCLM, rankOne_apply, e₀Two, e₁Two,
    v₁Three, v₂Three, EuclideanSpace.inner_single_left, EuclideanSpace.single]

private lemma adjoint_coupledEmbedCLM_eq :
    coupledEmbedCLM.adjoint = rankOne ℂ e₀Two v₁Three + rankOne ℂ e₁Two v₂Three := by
  dsimp only [coupledEmbedCLM]; rw [map_add, adjoint_rankOne, adjoint_rankOne]

private lemma adjoint_coupledEmbedCLM_zero (x : EuclideanSpace ℂ (Fin 3)) :
    coupledEmbedCLM.adjoint x 0 = x 1 := by
  rw [adjoint_coupledEmbedCLM_eq]
  simp [rankOne_apply, e₀Two, e₁Two, v₁Three, v₂Three, EuclideanSpace.inner_single_left,
    EuclideanSpace.single]

private lemma adjoint_coupledEmbedCLM_one (x : EuclideanSpace ℂ (Fin 3)) :
    coupledEmbedCLM.adjoint x 1 = x 2 := by
  rw [adjoint_coupledEmbedCLM_eq]
  simp [rankOne_apply, e₀Two, e₁Two, v₁Three, v₂Three, EuclideanSpace.inner_single_left,
    EuclideanSpace.single]

private lemma adjoint_coupledEmbedCLM_comp_self :
    coupledEmbedCLM.adjoint ∘L coupledEmbedCLM = 1 := by
  ext y i; have hc := coupledEmbedCLM_apply_coords y; fin_cases i <;> dsimp only
  · simp [adjoint_coupledEmbedCLM_zero, hc.2.1]
  · simp [adjoint_coupledEmbedCLM_one, hc.2.2]

private lemma range_coupledEmbedCLM :
    LinearMap.range coupledEmbedCLM.toLinearMap = coupledCollapseSubspace := by
  ext x; rw [LinearMap.mem_range, mem_coupledCollapseSubspace_iff]
  refine ⟨fun ⟨y, hy⟩ ↦ hy ▸ (coupledEmbedCLM_apply_coords y).1,
    fun hx0 ↦ ⟨coupledEmbedCLM.adjoint x, ?_⟩⟩
  ext i; have hc := coupledEmbedCLM_apply_coords (coupledEmbedCLM.adjoint x)
  fin_cases i <;> dsimp only
  · exact hc.1.trans hx0.symm
  · exact hc.2.1.trans (adjoint_coupledEmbedCLM_zero x)
  · exact hc.2.2.trans (adjoint_coupledEmbedCLM_one x)

private lemma coupledCollapseInit_eq_embed :
    coupledCollapseInit = coupledEmbedCLM ∘L coupledBlockTwo ∘L coupledEmbedCLM.adjoint := by
  ext x i; have hc := coupledEmbedCLM_apply_coords (coupledBlockTwo (coupledEmbedCLM.adjoint x))
  fin_cases i <;> dsimp only <;>
    simp [coupledCollapseInit_def, rankOne_apply, EuclideanSpace.inner_single_left,
      EuclideanSpace.single, ← Complex.coe_smul, hc.1, hc.2.1, hc.2.2,
      coupledBlockTwo_apply_zero, coupledBlockTwo_apply_one,
      adjoint_coupledEmbedCLM_zero, adjoint_coupledEmbedCLM_one]

private lemma embed_comp_nonneg {A : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)}
    (hA : 0 ≤ A) : 0 ≤ coupledEmbedCLM ∘L A ∘L coupledEmbedCLM.adjoint :=
  nonneg_iff_isPositive.mpr ((nonneg_iff_isPositive.mp hA).conj_adjoint coupledEmbedCLM)

private lemma cfcSqrt_embed_comp {S : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)}
    (hS : 0 ≤ S) :
    CFC.sqrt (coupledEmbedCLM ∘L S ∘L coupledEmbedCLM.adjoint) =
      coupledEmbedCLM ∘L CFC.sqrt S ∘L coupledEmbedCLM.adjoint := by
  rw [CFC.sqrt_eq_iff _ _ (embed_comp_nonneg hS) (embed_comp_nonneg (CFC.sqrt_nonneg S))]
  change (coupledEmbedCLM ∘L CFC.sqrt S ∘L coupledEmbedCLM.adjoint) ∘L
      (coupledEmbedCLM ∘L CFC.sqrt S ∘L coupledEmbedCLM.adjoint) = _
  have hsq : CFC.sqrt S ∘L CFC.sqrt S = S := CFC.sqrt_mul_sqrt_self S hS
  calc (coupledEmbedCLM ∘L CFC.sqrt S ∘L coupledEmbedCLM.adjoint) ∘L
          (coupledEmbedCLM ∘L CFC.sqrt S ∘L coupledEmbedCLM.adjoint)
      = coupledEmbedCLM ∘L CFC.sqrt S ∘L (coupledEmbedCLM.adjoint ∘L coupledEmbedCLM) ∘L
          CFC.sqrt S ∘L coupledEmbedCLM.adjoint := by simp only [comp_assoc]
    _ = coupledEmbedCLM ∘L (CFC.sqrt S ∘L CFC.sqrt S) ∘L coupledEmbedCLM.adjoint := by
        rw [adjoint_coupledEmbedCLM_comp_self, one_def, id_comp, comp_assoc]
    _ = coupledEmbedCLM ∘L S ∘L coupledEmbedCLM.adjoint := by rw [hsq]

private lemma adjoint_coupledEmbedCLM_comp_proj_comp :
    coupledEmbedCLM.adjoint ∘L (1 - coupledCollapseProj) ∘L coupledEmbedCLM =
      1 - (1 / 2 : ℝ) • rankOne ℂ e₀Two e₀Two := by
  have hu : coupledEmbedCLM.adjoint coupledCollapseUnitVec = ((Real.sqrt 2)⁻¹ : ℝ) • e₀Two := by
    ext i; fin_cases i <;> dsimp only
    · simp [adjoint_coupledEmbedCLM_zero, coupledCollapseUnitVec_def, e₀Two, EuclideanSpace.single]
    · simp [adjoint_coupledEmbedCLM_one, coupledCollapseUnitVec_def, e₀Two, EuclideanSpace.single]
  have hr1 : coupledEmbedCLM.adjoint ∘L coupledCollapseProj ∘L coupledEmbedCLM =
      (1 / 2 : ℝ) • rankOne ℂ e₀Two e₀Two := by
    ext y i
    simp only [coupledCollapseProj_def, comp_apply, rankOne_apply, map_smul, smul_apply,
      ← adjoint_inner_left coupledEmbedCLM, hu, ← Complex.coe_smul, inner_smul_left,
      Complex.conj_ofReal, smul_smul, e₀Two, EuclideanSpace.inner_single_left]
    have hsq2 : ((Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹) = (1 / 2 : ℂ) := by
      have h : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
        exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
      field_simp; linear_combination -h
    fin_cases i <;> dsimp only
    · simp [EuclideanSpace.single]; linear_combination y 0 * hsq2
    · simp [EuclideanSpace.single]
  rw [sub_comp, comp_sub, one_def, id_comp, adjoint_coupledEmbedCLM_comp_self, hr1]

private lemma weightedResidualIter_coupledCollapseInit_eq_embed (n : ℕ) :
    weightedResidualIter coupledCollapseProj coupledCollapseInit n =
      coupledEmbedCLM ∘L
        weightedResidualIter ((1 / 2 : ℝ) • rankOne ℂ e₀Two e₀Two) coupledBlockTwo n ∘L
        coupledEmbedCLM.adjoint := by
  have hW1 : (1 / 2 : ℝ) • rankOne ℂ e₀Two e₀Two ≤ 1 :=
    smul_rankOne_self_le_one (by simp [e₀Two]) (by norm_num)
  have hT₀_nn : 0 ≤ coupledBlockTwo := isStrictlyPositive_coupledBlockTwo.nonneg
  induction n with
  | zero => exact coupledCollapseInit_eq_embed
  | succ n ih =>
    set Sn := weightedResidualIter ((1 / 2 : ℝ) • rankOne ℂ e₀Two e₀Two) coupledBlockTwo n
    rw [weightedResidualIter_succ, ih, weightedResidual_def,
      cfcSqrt_embed_comp (weightedResidualIter_nonneg hW1 hT₀_nn n)]
    calc (coupledEmbedCLM ∘L CFC.sqrt Sn ∘L coupledEmbedCLM.adjoint) ∘L (1 - coupledCollapseProj) ∘L
            (coupledEmbedCLM ∘L CFC.sqrt Sn ∘L coupledEmbedCLM.adjoint)
        = coupledEmbedCLM ∘L (CFC.sqrt Sn ∘L
            (coupledEmbedCLM.adjoint ∘L (1 - coupledCollapseProj) ∘L coupledEmbedCLM) ∘L
            CFC.sqrt Sn) ∘L coupledEmbedCLM.adjoint := by simp only [comp_assoc]
      _ = coupledEmbedCLM ∘L weightedResidual ((1 / 2 : ℝ) • rankOne ℂ e₀Two e₀Two) Sn ∘L
            coupledEmbedCLM.adjoint := by
          rw [adjoint_coupledEmbedCLM_comp_proj_comp, ← weightedResidual_def]

/-- `coupledCollapseUnitVec` has Euclidean norm `1`. -/
theorem norm_coupledCollapseUnitVec : ‖coupledCollapseUnitVec‖ = 1 := by
  have hsq : ‖coupledCollapseUnitVec‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp [coupledCollapseUnitVec_def, EuclideanSpace.single]
    have h2 : ((Real.sqrt 2)⁻¹) ^ 2 = 1 / 2 := by
      rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; ring
    linarith
  nlinarith [norm_nonneg coupledCollapseUnitVec]

/-- `coupledCollapseProj` is a star projection on `EuclideanSpace ℂ (Fin 3)`. -/
theorem isStarProjection_coupledCollapseProj : IsStarProjection coupledCollapseProj :=
  InnerProductSpace.isStarProjection_rankOne_self norm_coupledCollapseUnitVec

/-- `coupledCollapseInit` is nonnegative in the Loewner order. -/
theorem coupledCollapseInit_nonneg : 0 ≤ coupledCollapseInit :=
  coupledCollapseInit_eq_embed ▸ embed_comp_nonneg isStrictlyPositive_coupledBlockTwo.nonneg

/-- The kernel of `coupledCollapseInit` is `ℂ ∙ EuclideanSpace.single 0 1`. -/
theorem ker_coupledCollapseInit :
    LinearMap.ker coupledCollapseInit.toLinearMap =
      ℂ ∙ (EuclideanSpace.single 0 1 : EuclideanSpace ℂ (Fin 3)) := by
  ext x
  rw [LinearMap.mem_ker, coe_coe, coupledCollapseInit_eq_embed, Submodule.mem_span_singleton]
  refine ⟨fun hx ↦ ?_, ?_⟩
  · have h0 := congrArg coupledEmbedCLM.adjoint hx
    simp only [comp_apply, map_zero,
      show ∀ z, coupledEmbedCLM.adjoint (coupledEmbedCLM z) = z from fun z ↦
        congr($adjoint_coupledEmbedCLM_comp_self z)] at h0
    have h00 := congrArg (· 0) h0; have h01 := congrArg (· 1) h0
    simp only [coupledBlockTwo_apply_zero, coupledBlockTwo_apply_one,
      adjoint_coupledEmbedCLM_zero, adjoint_coupledEmbedCLM_one, PiLp.zero_apply] at h00 h01
    have hx1 : x 1 = 0 := by linear_combination 2 * h00 - h01
    have hx2 : x 2 = 0 := by linear_combination h01 - h00
    exact ⟨x 0, by ext i; fin_cases i <;> dsimp only <;> simp [hx1, hx2, EuclideanSpace.single]⟩
  · rintro ⟨c, rfl⟩
    have hc0 : coupledEmbedCLM.adjoint v₀Three = 0 := by
      ext j; fin_cases j <;> dsimp only <;>
        simp [adjoint_coupledEmbedCLM_zero, adjoint_coupledEmbedCLM_one, v₀Three,
          EuclideanSpace.single]
    rw [map_smul, comp_apply, comp_apply, hc0, map_zero, map_zero, smul_zero]

/-- Orthogonal projection of `coupledCollapseUnitVec` onto `coupledCollapseSubspace` yields the
nonzero vector `(1 / √2) • e₁`. -/
theorem starProjection_coupledCollapseSubspace_unitVec :
    coupledCollapseSubspace.starProjection coupledCollapseUnitVec =
        ((Real.sqrt 2)⁻¹ : ℝ) • (EuclideanSpace.single 1 1 : EuclideanSpace ℂ (Fin 3)) ∧
      coupledCollapseSubspace.starProjection coupledCollapseUnitVec ≠ 0 := by
  have h1 : coupledCollapseSubspace.starProjection (((Real.sqrt 2)⁻¹ : ℝ) • v₀Three) = 0 := by
    rw [coupledCollapseSubspace_eq_orthogonal]
    exact (ℂ ∙ v₀Three).starProjection_orthogonal_apply_eq_zero
      (Submodule.smul_of_tower_mem _ _ (Submodule.mem_span_singleton_self v₀Three))
  have h2 : coupledCollapseSubspace.starProjection (((Real.sqrt 2)⁻¹ : ℝ) • v₁Three) =
      ((Real.sqrt 2)⁻¹ : ℝ) • v₁Three :=
    Submodule.starProjection_eq_self_iff.mpr
      ((mem_coupledCollapseSubspace_iff _).mpr (by simp [v₁Three, EuclideanSpace.single]))
  have heq : coupledCollapseSubspace.starProjection coupledCollapseUnitVec =
      ((Real.sqrt 2)⁻¹ : ℝ) • v₁Three := by
    rw [coupledCollapseUnitVec_def, map_add, h1, h2, zero_add]
  refine ⟨heq, ?_⟩
  rw [heq]; intro h0
  have heval := congrArg (· 1) h0
  simp [v₁Three, EuclideanSpace.single] at heval

/-- Every iterate `weightedResidualIter coupledCollapseProj coupledCollapseInit n` has range equal
to the two-dimensional active subspace `coupledCollapseSubspace`. -/
theorem range_weightedResidualIter_coupledCollapseInit (n : ℕ) :
    LinearMap.range (weightedResidualIter coupledCollapseProj coupledCollapseInit n).toLinearMap =
      coupledCollapseSubspace := by
  rw [weightedResidualIter_coupledCollapseInit_eq_embed n]
  set Sn := weightedResidualIter ((1 / 2 : ℝ) • rankOne ℂ e₀Two e₀Two) coupledBlockTwo n
  have hSn_sp : IsStrictlyPositive Sn :=
    isStrictlyPositive_weightedResidualIter (by simp [e₀Two]) (by norm_num)
      isStrictlyPositive_coupledBlockTwo n
  obtain ⟨uSn, huSn⟩ := hSn_sp.isUnit
  have hSn_surj : Function.Surjective Sn := by
    intro y; refine ⟨uSn.inv y, ?_⟩
    have h1 := congr($(uSn.val_inv) y)
    simpa [huSn] using h1
  refine le_antisymm (fun _ ⟨x, hx⟩ ↦ hx ▸ range_coupledEmbedCLM ▸
      ⟨Sn (coupledEmbedCLM.adjoint x), rfl⟩) ?_
  rw [← range_coupledEmbedCLM]; rintro _ ⟨y, rfl⟩
  obtain ⟨z, rfl⟩ := hSn_surj y
  refine ⟨coupledEmbedCLM z, ?_⟩
  change coupledEmbedCLM (Sn (coupledEmbedCLM.adjoint (coupledEmbedCLM z))) = coupledEmbedCLM (Sn z)
  rw [show coupledEmbedCLM.adjoint (coupledEmbedCLM z) = z from
    congr($adjoint_coupledEmbedCLM_comp_self z)]

/-- **Three-dimensional stabilized-support collapse in operator norm.** The weighted residual
iterates `weightedResidualIter coupledCollapseProj coupledCollapseInit` converge in operator norm
to `0`. -/
theorem tendsto_weightedResidualIter_coupledCollapseInit_zero :
    Tendsto (weightedResidualIter coupledCollapseProj coupledCollapseInit) atTop (𝓝 0) := by
  rw [funext weightedResidualIter_coupledCollapseInit_eq_embed]
  have he₀ : ‖e₀Two‖ = 1 := by simp [e₀Two]
  have he₁ : ‖e₁Two‖ = 1 := by simp [e₁Two]
  have he₁_orth : e₁Two ∈ (ℂ ∙ e₀Two)ᗮ := by
    rw [Submodule.mem_orthogonal]; intro u hu
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu
    simp [e₀Two, e₁Two, inner_smul_left, EuclideanSpace.inner_single_left]
  have hb₀ : ⟪e₀Two, coupledBlockTwo e₁Two⟫_ℂ ≠ 0 := by
    simp [e₀Two, coupledBlockTwo_apply_zero, EuclideanSpace.inner_single_left]
  have hlim2 :
      Tendsto (weightedResidualIter ((1 / 2 : ℝ) • rankOne ℂ e₀Two e₀Two) coupledBlockTwo)
        atTop (𝓝 0) :=
    tendsto_weightedResidualIter_zero_of_finrank_eq_two_of_inner_ne_zero
      (by simp) isStrictlyPositive_coupledBlockTwo he₀ (by norm_num) (by norm_num)
      he₁_orth he₁ hb₀
  have hcont : Continuous (fun S : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) ↦
      coupledEmbedCLM ∘L S ∘L coupledEmbedCLM.adjoint) := by fun_prop
  simpa only [comp_zero, zero_comp, Function.comp_def] using (hcont.tendsto 0).comp hlim2

/-- The limit operator `weightedResidualLimit coupledCollapseProj coupledCollapseInit` is `0`. -/
theorem weightedResidualLimit_coupledCollapseInit_eq_zero :
    weightedResidualLimit coupledCollapseProj coupledCollapseInit = 0 :=
  (eq_weightedResidualLimit_of_tendsto_norm
    tendsto_weightedResidualIter_coupledCollapseInit_zero).symm

/-- Although every iterate has range equal to `coupledCollapseSubspace`, the limit operator has
trivial range `⊥ ≠ coupledCollapseSubspace`. -/
theorem range_weightedResidualLimit_coupledCollapseInit_ne :
    LinearMap.range
        (weightedResidualLimit coupledCollapseProj coupledCollapseInit).toLinearMap = ⊥ ∧
      LinearMap.range
        (weightedResidualLimit coupledCollapseProj coupledCollapseInit).toLinearMap ≠
        coupledCollapseSubspace := by
  rw [weightedResidualLimit_coupledCollapseInit_eq_zero]
  refine ⟨LinearMap.range_zero, fun hbot ↦ ?_⟩
  have hbot' : (⊥ : Submodule ℂ (EuclideanSpace ℂ (Fin 3))) = coupledCollapseSubspace := by
    simpa using hbot
  have hv₁_mem : v₁Three ∈ (⊥ : Submodule ℂ (EuclideanSpace ℂ (Fin 3))) := by
    rw [hbot', mem_coupledCollapseSubspace_iff]; simp [v₁Three, EuclideanSpace.single]
  have h1 := congrArg (· 1) ((Submodule.mem_bot ℂ).mp hv₁_mem)
  simp [v₁Three, EuclideanSpace.single] at h1

end CoupledCollapseFinThree

/-! ### Section 2: Concrete Codimension-`2` Non-Vacuity Witness on `EuclideanSpace ℂ (Fin 3)` -/

section CodimTwoWitness

/-- Concrete witness on `EuclideanSpace ℂ (Fin 3)` for the codimension-`2` maximal reducing
subspace classification: there exist `‖e‖ = 1`, `τ ∈ (0, 1)`, and strictly positive `T₀` whose
maximal reducing subspace `K = maxReducingOrthogonal T₀ e` satisfies `K ≠ ⊥` and
`Module.finrank ℂ ↥Kᗮ = 2`, with `T_∞ = K.starProjection ∘L T₀ ∘L K.starProjection ≠ 0`. -/
theorem exists_maxReducingOrthogonal_codimTwo_limit_ne_zero_finThree :
    ∃ (e : EuclideanSpace ℂ (Fin 3)) (τ : ℝ)
      (T₀ : EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3)),
      ‖e‖ = 1 ∧ 0 < τ ∧ τ < 1 ∧ IsStrictlyPositive T₀ ∧
        maxReducingOrthogonal T₀ e ≠ ⊥ ∧
        Module.finrank ℂ ↥(maxReducingOrthogonal T₀ e)ᗮ = 2 ∧
        weightedResidualLimit ((τ : ℝ) • rankOne ℂ e e) T₀ =
          (maxReducingOrthogonal T₀ e).starProjection ∘L T₀ ∘L
            (maxReducingOrthogonal T₀ e).starProjection ∧
        weightedResidualLimit ((τ : ℝ) • rankOne ℂ e e) T₀ ≠ 0 := by
  let T₀ : EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3) :=
    rankOne ℂ v₀Three v₀Three + coupledCollapseInit
  have hv₁_norm : ‖v₁Three‖ = 1 := by simp [v₁Three]
  have hT₀_coords : ∀ x : EuclideanSpace ℂ (Fin 3),
      T₀ x 0 = x 0 ∧ T₀ x 1 = x 1 + x 2 ∧ T₀ x 2 = x 1 + 2 * x 2 := fun x ↦ by
    refine ⟨?_, ?_, ?_⟩ <;> simp [T₀, coupledCollapseInit_def, v₀Three, rankOne_apply,
      EuclideanSpace.inner_single_left, EuclideanSpace.single, ← Complex.coe_smul]
  have hT₀_sa : IsSelfAdjoint T₀ :=
    (isPositive_rankOne_self v₀Three).isSelfAdjoint.add
      (nonneg_iff_isPositive.mp coupledCollapseInit_nonneg).isSelfAdjoint
  have hT₀_sp : IsStrictlyPositive T₀ := by
    refine isStrictlyPositive_iff_exists_coercive.mpr ⟨hT₀_sa, 1 / 4, by norm_num, fun x ↦ ?_⟩
    have hc := hT₀_coords x
    have hnorm : ‖x‖ ^ 2 = (x 0).re ^ 2 + (x 0).im ^ 2 + (x 1).re ^ 2 + (x 1).im ^ 2 +
        (x 2).re ^ 2 + (x 2).im ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Complex.sq_norm, Complex.sq_norm,
        Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply, Complex.normSq_apply]
      ring
    have hre : RCLike.re ⟪x, T₀ x⟫_ℂ =
        (x 0).re ^ 2 + (x 0).im ^ 2 +
          ((x 1).re ^ 2 + 2 * (x 1).re * (x 2).re + 2 * (x 2).re ^ 2) +
          ((x 1).im ^ 2 + 2 * (x 1).im * (x 2).im + 2 * (x 2).im ^ 2) := by
      rw [PiLp.inner_apply, Fin.sum_univ_three, hc.1, hc.2.1, hc.2.2, RCLike.re_to_complex]
      simp only [RCLike.inner_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
        Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.re_ofNat, Complex.im_ofNat]
      ring
    rw [hnorm, hre]
    have hquad : ∀ p q : ℝ, (1 / 4) * (p ^ 2 + q ^ 2) ≤ p ^ 2 + 2 * p * q + 2 * q ^ 2 :=
      fun p q ↦ by
        linarith [show 0 ≤ (3 / 4) * (p + (4 / 3) * q) ^ 2 + (5 / 12) * q ^ 2 by positivity]
    linarith [hquad (x 1).re (x 2).re, hquad (x 1).im (x 2).im,
      sq_nonneg (x 0).re, sq_nonneg (x 0).im]
  have hTv₀ : T₀ v₀Three = v₀Three := by
    ext i; have hc := hT₀_coords v₀Three
    fin_cases i <;> dsimp only <;> simp [hc.1, hc.2.1, hc.2.2, v₀Three, EuclideanSpace.single]
  have hK_eq : maxReducingOrthogonal T₀ v₁Three = ℂ ∙ v₀Three := by
    refine le_antisymm ?_ ?_
    · intro x hx
      have hx_orth : x ∈ (ℂ ∙ v₁Three)ᗮ := maxReducingOrthogonal_le_orthogonal T₀ v₁Three hx
      have hx1 : x 1 = 0 := by
        simpa [v₁Three, EuclideanSpace.inner_single_left] using
          (Submodule.mem_orthogonal (ℂ ∙ v₁Three) x).mp hx_orth v₁Three
            (Submodule.mem_span_singleton_self v₁Three)
      have hTx_orth : T₀ x ∈ (ℂ ∙ v₁Three)ᗮ :=
        maxReducingOrthogonal_le_orthogonal T₀ v₁Three
          ((Module.End.mem_invtSubmodule_iff_forall_mem_of_mem _).mp
            (isReducing_maxReducingOrthogonal T₀ v₁Three).mem_invtSubmodule x hx)
      have hTx1 : T₀ x 1 = 0 := by
        simpa [v₁Three, EuclideanSpace.inner_single_left] using
          (Submodule.mem_orthogonal (ℂ ∙ v₁Three) (T₀ x)).mp hTx_orth v₁Three
            (Submodule.mem_span_singleton_self v₁Three)
      rw [(hT₀_coords x).2.1, hx1, zero_add] at hTx1
      have hx_span : x = x 0 • v₀Three := by
        ext i; fin_cases i <;> dsimp only <;> simp [hx1, hTx1, v₀Three, EuclideanSpace.single]
      rw [hx_span]; exact Submodule.mem_span_singleton.mpr ⟨x 0, rfl⟩
    · refine le_maxReducingOrthogonal ?_ ?_
      · rw [Submodule.isReducing_iff, Module.End.mem_invtSubmodule_iff_forall_mem_of_mem,
          Module.End.mem_invtSubmodule_iff_forall_mem_of_mem]
        refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
        · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
          rw [map_smul, coe_coe, hTv₀]; exact Submodule.mem_span_singleton.mpr ⟨c, rfl⟩
        · rw [← coupledCollapseSubspace_eq_orthogonal, mem_coupledCollapseSubspace_iff] at hx ⊢
          rw [coe_coe, (hT₀_coords x).1, hx]
      · rw [Submodule.span_singleton_le_iff_mem, Submodule.mem_orthogonal]
        intro u hu; obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu
        simp [v₀Three, v₁Three, inner_smul_left, EuclideanSpace.inner_single_left]
  have hv₀_ne : v₀Three ≠ 0 := fun h0 ↦ by
    have h1 := congrArg (· 0) h0; simp [v₀Three, EuclideanSpace.single] at h1
  have hK_ne_bot : maxReducingOrthogonal T₀ v₁Three ≠ ⊥ := by
    rw [hK_eq]; exact fun hbot ↦
      hv₀_ne ((Submodule.mem_bot ℂ).mp (hbot ▸ Submodule.mem_span_singleton_self v₀Three))
  have hdim_Korth : Module.finrank ℂ ↥(maxReducingOrthogonal T₀ v₁Three)ᗮ = 2 := by
    have hsum := (maxReducingOrthogonal T₀ v₁Three).finrank_add_finrank_orthogonal
    have hdim_K : Module.finrank ℂ ↥(maxReducingOrthogonal T₀ v₁Three) = 1 :=
      hK_eq ▸ finrank_span_singleton hv₀_ne
    have hdim3 : Module.finrank ℂ (EuclideanSpace ℂ (Fin 3)) = 3 := by simp
    omega
  have hlim_eq := weightedResidualLimit_eq_starProjection_comp_of_finrank_orthogonal_eq_two
    hT₀_sp hv₁_norm (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) hdim_Korth
  refine ⟨v₁Three, 1 / 2, T₀, hv₁_norm, by norm_num, by norm_num, hT₀_sp, hK_ne_bot, hdim_Korth,
    hlim_eq, ?_⟩
  rw [hlim_eq]; intro h0; have heval := congr($h0 v₀Three)
  have hv₀_K : v₀Three ∈ maxReducingOrthogonal T₀ v₁Three :=
    hK_eq ▸ Submodule.mem_span_singleton_self v₀Three
  simp only [comp_apply, Submodule.starProjection_eq_self_iff.mpr hv₀_K, hTv₀, zero_apply] at heval
  exact hv₀_ne heval

end CodimTwoWitness

end Papers.arxiv_2603_15291
