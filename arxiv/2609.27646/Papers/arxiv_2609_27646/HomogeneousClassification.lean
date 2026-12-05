module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bang-Yen Chen, Sharief Deshmukh, Nasser Bin
   Turki, Alina-Daniela Vîlcu, Gabriel-Eduard Vîlcu, "A Rigidity Theorem for Flat Graph
   Hypersurfaces of Variable-Returns-to-Scale Cobb--Douglas Production Functions",
   arXiv:2609.27646, https://arxiv.org/abs/2609.27646. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_27646.GraphFlatness
public import Papers.arxiv_2609_27646.VariableReturnsModel

import Papers.arxiv_2609_27646.HomogeneousEuler
import Papers.arxiv_2609_27646.HomogeneousPowerClass
import TauCeti.Analysis.Calculus.ConstantRank
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Higher-Dimensional Homogeneous Classification of Flat Graph Hypersurfaces

Formalization of Theorem 6.1 of
Bang-Yen Chen, Sharief Deshmukh, Nasser Bin Turki, Alina-Daniela Vîlcu, and Gabriel-Eduard Vîlcu,
*A Rigidity Theorem for Flat Graph Hypersurfaces of Variable-Returns-to-Scale Cobb--Douglas
Production Functions* (`arXiv:2609.27646`):

1. **Degree-one rank-one locus (`Papers.arxiv_2609_27646.rankOneSet`)**: openness
   (`isOpen_rankOneSet`), local regular-curve envelope representation via the Constant Rank Theorem
   (`rankOneSet_envelope_rep`), and linearity on connected open Hessian-zero regions
   (`linear_on_hessian_zero`).
2. **Local envelope and linear converses**:
   `Papers.arxiv_2609_27646.isFlatGraphOn_of_envelope_rep` and
   `Papers.arxiv_2609_27646.isFlatGraphOn_inner_const`.
3. **Corrected homogeneous classification**:
   `Papers.arxiv_2609_27646.homogeneous_flat_classification`.

## Main declarations

- `Papers.arxiv_2609_27646.rankOneSet`, `Papers.arxiv_2609_27646.rankOneSet_def`,
  `Papers.arxiv_2609_27646.mem_rankOneSet_iff`,
  `Papers.arxiv_2609_27646.isOpen_rankOneSet`,
  `Papers.arxiv_2609_27646.rankOneSet_envelope_rep`,
  `Papers.arxiv_2609_27646.linear_on_hessian_zero`,
  `Papers.arxiv_2609_27646.isFlatGraphOn_of_envelope_rep`,
  `Papers.arxiv_2609_27646.isFlatGraphOn_inner_const`,
  `Papers.arxiv_2609_27646.homogeneous_flat_classification`.

## Source correspondence

From `A_Rigidity_Theorem_for_Flat_Graph_Hypersurfaces.tex`
(Section 6, lines 1450–1556):
- `\label{thm:corrected-homogeneous-classification}`:
  `Papers.arxiv_2609_27646.rankOneSet`, `Papers.arxiv_2609_27646.isOpen_rankOneSet`,
  `Papers.arxiv_2609_27646.rankOneSet_envelope_rep`,
  `Papers.arxiv_2609_27646.linear_on_hessian_zero`,
  `Papers.arxiv_2609_27646.isFlatGraphOn_of_envelope_rep`,
  `Papers.arxiv_2609_27646.isFlatGraphOn_inner_const`,
  `Papers.arxiv_2609_27646.homogeneous_flat_classification`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_27646

noncomputable section

open Filter Matrix Module Set Topology
open TauCeti.PDE (hessianMatrix hessianMatrix_apply)
open scoped ContDiff Gradient InnerProductSpace RealInnerProductSpace

/-- The open rank-one Hessian locus `U₁ = {x ∈ U | (hessianMatrix F x).rank = 1}` of `F`. -/
def rankOneSet {n : ℕ} (U : Set (EuclideanSpace ℝ (Fin n)))
    (F : EuclideanSpace ℝ (Fin n) → ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x ∈ U | (hessianMatrix F x).rank = 1}

/-- Unfolding identity for `Papers.arxiv_2609_27646.rankOneSet`. -/
theorem rankOneSet_def {n : ℕ} (U : Set (EuclideanSpace ℝ (Fin n)))
    (F : EuclideanSpace ℝ (Fin n) → ℝ) :
    rankOneSet U F = {x ∈ U | (hessianMatrix F x).rank = 1} :=
  rfl

/-- Membership characterization for `Papers.arxiv_2609_27646.rankOneSet`. -/
@[simp]
theorem mem_rankOneSet_iff {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
    {F : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ rankOneSet U F ↔ x ∈ U ∧ (hessianMatrix F x).rank = 1 :=
  Iff.rfl

private lemma isOpen_rank_ge_one_hessian {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {F : EuclideanSpace ℝ (Fin n) → ℝ} (hF : ContDiffOn ℝ 2 F U) :
    IsOpen {x ∈ U | 1 ≤ (hessianMatrix F x).rank} := by
  have hContEntry : ∀ i j : Fin n, ContinuousOn (fun x ↦ hessianMatrix F x i j) U := by
    intro i j x hx
    have hF_at : ContDiffAt ℝ 2 F x := hF.contDiffAt (hU.mem_nhds hx)
    have hSndCont : ContinuousAt (fderiv ℝ (fderiv ℝ F)) x :=
      (hF_at.fderiv_right (m := 1) (by norm_num)).continuousAt_fderiv one_ne_zero
    have hEval1 : ContinuousAt (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ]
        EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ ↦ L (EuclideanSpace.single i 1))
        (fderiv ℝ (fderiv ℝ F) x) :=
      (ContinuousLinearMap.apply ℝ _ (EuclideanSpace.single i 1)).continuous.continuousAt
    have hComp1 : ContinuousAt (fun y ↦ fderiv ℝ (fderiv ℝ F) y (EuclideanSpace.single i 1)) x :=
      hEval1.comp hSndCont
    have hComp2 : ContinuousAt
        (fun y ↦ fderiv ℝ (fderiv ℝ F) y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))
        x :=
      hComp1.clm_apply
        (continuousAt_const : ContinuousAt (fun _ ↦ EuclideanSpace.single j (1 : ℝ)) x)
    exact hComp2.continuousWithinAt.congr
      (fun _ _ ↦ hessianMatrix_apply F _ i j)
      (hessianMatrix_apply F x i j)
  have hEq : {x ∈ U | 1 ≤ (hessianMatrix F x).rank} =
      ⋃ (i : Fin n) (j : Fin n), U ∩ {x | hessianMatrix F x i j ≠ 0} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
    constructor
    · rintro ⟨hx, hrank⟩
      rw [Matrix.le_rank_iff_exists_det_submatrix_ne_zero] at hrank
      obtain ⟨r, c, hdet⟩ := hrank
      refine ⟨r default, c default, hx, ?_⟩
      simpa [Matrix.det_unique] using hdet
    · rintro ⟨i, j, hx, hne⟩
      refine ⟨hx, ?_⟩
      rw [Matrix.le_rank_iff_exists_det_submatrix_ne_zero]
      let r : Fin 1 ↪ Fin n := ⟨fun _ ↦ i, fun a b _ ↦ Subsingleton.elim a b⟩
      let c : Fin 1 ↪ Fin n := ⟨fun _ ↦ j, fun a b _ ↦ Subsingleton.elim a b⟩
      refine ⟨r, c, ?_⟩
      change ((hessianMatrix F x).submatrix r c).det ≠ 0
      rw [Matrix.det_unique]
      exact hne
  rw [hEq]
  refine isOpen_iUnion fun i ↦ isOpen_iUnion fun j ↦ ?_
  exact (hContEntry i j).isOpen_inter_preimage hU isOpen_ne

/-- On an open set `U` where `F ∈ C²(U)` has a flat graph hypersurface (`rank D²F ≤ 1`), the
rank-one locus `rankOneSet U F` is open. -/
theorem isOpen_rankOneSet {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {F : EuclideanSpace ℝ (Fin n) → ℝ} (hF : ContDiffOn ℝ 2 F U) (hFlat : IsFlatGraphOn U F) :
    IsOpen (rankOneSet U F) := by
  have hRankLe := (isFlatGraphOn_iff_rank_hessianMatrix_le_one hU hF).mp hFlat
  have hEq : rankOneSet U F = {x ∈ U | 1 ≤ (hessianMatrix F x).rank} := by
    ext x
    simp only [mem_rankOneSet_iff, Set.mem_ofPred_eq]
    constructor
    · intro ⟨hx, hr⟩
      exact ⟨hx, hr.ge⟩
    · intro ⟨hx, hle⟩
      exact ⟨hx, le_antisymm (hRankLe x hx) hle⟩
  rw [hEq]
  exact isOpen_rank_ge_one_hessian hU hF

/-- **Local regular-curve envelope representation on `rankOneSet U F`**: if `F ∈ C²(U)` is
relatively homogeneous of degree `1` with flat graph on `U`, then every `p ∈ rankOneSet U F` has
an open neighborhood `V ⊆ rankOneSet U F`, an open interval `Ioo a₀ b₀`, a `C¹` regular curve
`a : ℝ → ℝⁿ` (`deriv a t ≠ 0` on `Ioo a₀ b₀`), and a `C¹` map `τ : ℝⁿ → ℝ` mapping `V` into
`Ioo a₀ b₀` such that `F x = ⟪a (τ x), x⟫_ℝ` and `⟪deriv a (τ x), x⟫_ℝ = 0` for all `x ∈ V`. -/
theorem rankOneSet_envelope_rep {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {F : EuclideanSpace ℝ (Fin n) → ℝ} (hF : ContDiffOn ℝ 2 F U)
    (hHom : IsHomogeneousOn U 1 F) (hFlat : IsFlatGraphOn U F)
    {p : EuclideanSpace ℝ (Fin n)} (hp : p ∈ rankOneSet U F) :
    ∃ (V : Set (EuclideanSpace ℝ (Fin n))) (a₀ b₀ : ℝ)
      (a : ℝ → EuclideanSpace ℝ (Fin n)) (τ : EuclideanSpace ℝ (Fin n) → ℝ),
      IsOpen V ∧ p ∈ V ∧ V ⊆ rankOneSet U F ∧ a₀ < b₀ ∧
      ContDiffOn ℝ 1 a (Ioo a₀ b₀) ∧ (∀ t ∈ Ioo a₀ b₀, deriv a t ≠ 0) ∧
      ContDiffOn ℝ 1 τ V ∧ Set.MapsTo τ V (Ioo a₀ b₀) ∧
      (∀ x ∈ V, F x = ⟪a (τ x), x⟫_ℝ) ∧
      ∀ x ∈ V, ⟪deriv a (τ x), x⟫_ℝ = 0 := by
  have hOpenU1 : IsOpen (rankOneSet U F) := isOpen_rankOneSet hU hF hFlat
  have hSubU1 : rankOneSet U F ⊆ U := fun _ hx ↦ (mem_rankOneSet_iff.mp hx).1
  have hGradCD : ContDiffOn ℝ 1 (∇ F) (rankOneSet U F) := by
    intro x hx
    exact (hF.contDiffAt (hU.mem_nhds (hSubU1 hx))).gradient_right (m := 1) (by norm_num)
      |>.contDiffWithinAt
  have hRankEq : ∀ x ∈ rankOneSet U F,
      Module.finrank ℝ (LinearMap.range (fderiv ℝ (∇ F) x).toLinearMap) = 1 := by
    intro x hx
    rw [rank_fderiv_gradient_eq_rank_hessianMatrix, (mem_rankOneSet_iff.mp hx).2]
  have hRankLe : ∀ x ∈ rankOneSet U F,
      Module.finrank ℝ (LinearMap.range (fderiv ℝ (∇ F) x).toLinearMap) ≤
        Module.finrank ℝ (LinearMap.range (fderiv ℝ (∇ F) p).toLinearMap) := by
    intro x hx
    rw [hRankEq x hx, hRankEq p hp]
  obtain ⟨φ, ψ, hpφ, hφ_sub, hφp, _, hφ_cd, _, hψp, _, hψ_cd, hψsymm_cd,
    hMaps, hEqComp⟩ :=
    hGradCD.exists_openPartialHomeomorph_comp_eq_fderiv_comp hOpenU1 hp le_rfl hRankLe
  let L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) := fderiv ℝ (∇ F) p
  have hL_rank : Module.finrank ℝ (LinearMap.range L.toLinearMap) = 1 := hRankEq p hp
  have hL_ne : L ≠ 0 := by
    intro h0
    have h1 := hL_rank
    rw [h0, ContinuousLinearMap.toLinearMap_zero, LinearMap.range_zero, finrank_bot] at h1
    exact one_ne_zero h1.symm
  obtain ⟨v₀, hv₀⟩ : ∃ v₀ : EuclideanSpace ℝ (Fin n), L v₀ ≠ 0 := by
    by_contra hAll
    push Not at hAll
    exact hL_ne (ContinuousLinearMap.ext hAll)
  let w₀ : EuclideanSpace ℝ (Fin n) := L v₀
  have hRangeL : LinearMap.range L.toLinearMap = Submodule.span ℝ {w₀} :=
    eq_span_singleton_of_mem_of_finrank_eq_one hL_rank ⟨v₀, rfl⟩ hv₀
  let π : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := (‖w₀‖ ^ 2)⁻¹ • (innerSL ℝ w₀)
  have hπ_w₀ : π w₀ = 1 := by
    change (‖w₀‖ ^ 2)⁻¹ * ⟪w₀, w₀⟫_ℝ = 1
    rw [real_inner_self_eq_norm_sq]
    exact inv_mul_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hv₀))
  have hL_eq : ∀ z : EuclideanSpace ℝ (Fin n), L z = π (L z) • w₀ := by
    intro z
    have hMem : L z ∈ Submodule.span ℝ {w₀} := by
      rw [← hRangeL]
      exact LinearMap.mem_range_self _ z
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hMem
    have hπc : π (L z) = c := by
      rw [← hc, map_smul, smul_eq_mul, hπ_w₀, mul_one]
    rw [hπc, hc]
  let τ : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ π (L (φ x))
  let a : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ ψ.symm (t • w₀)
  have hτp : τ p = 0 := by simp [τ, hφp]
  have h0_target : (0 : EuclideanSpace ℝ (Fin n)) ∈ ψ.target :=
    hψp ▸ ψ.map_source (hMaps hpφ)
  have hCont_line : Continuous (fun t : ℝ ↦ t • w₀) := continuous_id.smul continuous_const
  have hPre_open : IsOpen ((fun t : ℝ ↦ t • w₀) ⁻¹' ψ.target) :=
    ψ.open_target.preimage hCont_line
  have h0_mem : (0 : ℝ) ∈ (fun t : ℝ ↦ t • w₀) ⁻¹' ψ.target := by simpa using h0_target
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hPre_open 0 h0_mem
  have hIoo_sub : Ioo (-δ) δ ⊆ (fun t : ℝ ↦ t • w₀) ⁻¹' ψ.target := by
    intro t ht
    apply hδ_sub
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_lt]
    exact ht
  have hτ_cont : ContinuousOn τ φ.source :=
    (π.continuous.comp L.continuous).continuousOn.comp φ.continuousOn (Set.mapsTo_univ _ _)
  let V : Set (EuclideanSpace ℝ (Fin n)) := φ.source ∩ τ ⁻¹' Ioo (-δ) δ
  have hV_open : IsOpen V := hτ_cont.isOpen_inter_preimage φ.open_source isOpen_Ioo
  have hpV : p ∈ V := ⟨hpφ, by simp [hτp, hδ_pos]⟩
  have hV_sub : V ⊆ rankOneSet U F := Set.inter_subset_left.trans hφ_sub
  have ha_cd : ContDiffOn ℝ 1 a (Ioo (-δ) δ) := by
    refine hψsymm_cd.comp ((contDiff_id.smul contDiff_const).contDiffOn) ?_
    exact fun t ht ↦ hIoo_sub ht
  have ha_deriv_ne : ∀ t ∈ Ioo (-δ) δ, deriv a t ≠ 0 := by
    intro t ht hzero
    have ht_targ : t • w₀ ∈ ψ.target := hIoo_sub ht
    have hSymmAt : ContDiffAt ℝ 1 ψ.symm (t • w₀) :=
      hψsymm_cd.contDiffAt (ψ.open_target.mem_nhds ht_targ)
    have hSymmDiff : DifferentiableAt ℝ ψ.symm (t • w₀) := hSymmAt.differentiableAt one_ne_zero
    have hLine : HasDerivAt (fun s : ℝ ↦ s • w₀) w₀ t := by
      simpa using (hasDerivAt_id t).smul_const w₀
    have ha_at : HasDerivAt a (fderiv ℝ ψ.symm (t • w₀) w₀) t :=
      hSymmDiff.hasFDerivAt.comp_hasDerivAt t hLine
    have hFd_eq0 : fderiv ℝ ψ.symm (t • w₀) w₀ = 0 := by
      rw [← ha_at.deriv, hzero]
    have hMapBack : ψ.symm (t • w₀) ∈ ψ.source := ψ.map_target ht_targ
    have hPsiAt : ContDiffAt ℝ 1 ψ (ψ.symm (t • w₀)) :=
      hψ_cd.contDiffAt (ψ.open_source.mem_nhds hMapBack)
    have hPsiDiff : DifferentiableAt ℝ ψ (ψ.symm (t • w₀)) :=
      hPsiAt.differentiableAt one_ne_zero
    have hIdComp : ψ ∘ ψ.symm =ᶠ[𝓝 (t • w₀)] id :=
      Filter.eventually_of_mem (ψ.open_target.mem_nhds ht_targ) fun y hy ↦ ψ.right_inv hy
    have hCompDeriv : fderiv ℝ ψ (ψ.symm (t • w₀)) ∘L fderiv ℝ ψ.symm (t • w₀) =
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) :=
      ((hPsiDiff.hasFDerivAt.comp (t • w₀) hSymmDiff.hasFDerivAt).congr_of_eventuallyEq
        hIdComp.symm).unique (hasFDerivAt_id _)
    have hw0_eq := congrArg (fun M : EuclideanSpace ℝ (Fin n) →L[ℝ]
        EuclideanSpace ℝ (Fin n) ↦ M w₀) hCompDeriv
    simp only [ContinuousLinearMap.comp_apply, hFd_eq0, map_zero,
      ContinuousLinearMap.id_apply] at hw0_eq
    exact hv₀ hw0_eq.symm
  have hτ_cd : ContDiffOn ℝ 1 τ V :=
    (π.contDiff.comp L.contDiff).contDiffOn.comp (hφ_cd.mono Set.inter_subset_left)
      (Set.mapsTo_univ _ _)
  have hMapsV : Set.MapsTo τ V (Ioo (-δ) δ) := fun _ hx ↦ hx.2
  have hGrad_eq : ∀ x ∈ V, ∇ F x = a (τ x) := by
    intro x hx
    have hxφ : x ∈ φ.source := hx.1
    have hxψ : ∇ F x ∈ ψ.source := hMaps hxφ
    have h1 := hEqComp x hxφ
    have h2 : L (φ x) = τ x • w₀ := hL_eq (φ x)
    have h3 : ψ.symm (ψ (∇ F x)) = ψ.symm (τ x • w₀) := congrArg ψ.symm (h1.trans h2)
    rwa [ψ.left_inv hxψ] at h3
  have hF_eq : ∀ x ∈ V, F x = ⟪a (τ x), x⟫_ℝ := by
    intro x hx
    have hxU : x ∈ U := hSubU1 (hV_sub hx)
    have hDiff : DifferentiableAt ℝ F x :=
      (hF.contDiffAt (hU.mem_nhds hxU)).differentiableAt (by decide)
    have hEul := hHom.inner_gradient_eq hU hxU hDiff
    rw [one_mul, real_inner_comm] at hEul
    rw [← hEul, hGrad_eq x hx]
  have hEnv : ∀ x ∈ V, ⟪deriv a (τ x), x⟫_ℝ = 0 := by
    intro x hx
    have hxU : x ∈ U := hSubU1 (hV_sub hx)
    have hDiff : DifferentiableAt ℝ F x :=
      (hF.contDiffAt (hU.mem_nhds hxU)).differentiableAt (by decide)
    have ha_at : HasDerivAt a (deriv a (τ x)) (τ x) :=
      ((ha_cd.contDiffAt (isOpen_Ioo.mem_nhds hx.2)).differentiableAt one_ne_zero).hasDerivAt
    have hτ_at : HasFDerivAt τ (fderiv ℝ τ x) x :=
      ((hτ_cd.contDiffAt (hV_open.mem_nhds hx)).differentiableAt one_ne_zero).hasFDerivAt
    have haτ_at : HasFDerivAt (fun y ↦ a (τ y)) (fderiv ℝ τ x |>.smulRight (deriv a (τ x))) x := by
      refine (ha_at.hasFDerivAt.comp x hτ_at).congr_fderiv ?_
      ext v
      simp [ContinuousLinearMap.smulRight_apply]
    have hRHS_at : HasFDerivAt (fun y ↦ ⟪a (τ y), y⟫_ℝ)
        (fderivInnerCLM ℝ (a (τ x), x) ∘SL
          (((fderiv ℝ τ x).smulRight (deriv a (τ x))).prod (ContinuousLinearMap.id ℝ _))) x :=
      HasFDerivAt.inner ℝ haτ_at (hasFDerivAt_id x)
    have hEv : F =ᶠ[𝓝 x] fun y ↦ ⟪a (τ y), y⟫_ℝ :=
      Filter.eventually_of_mem (hV_open.mem_nhds hx) hF_eq
    have hDerivEq : fderiv ℝ F x =
        fderivInnerCLM ℝ (a (τ x), x) ∘SL
          (((fderiv ℝ τ x).smulRight (deriv a (τ x))).prod (ContinuousLinearMap.id ℝ _)) :=
      (hDiff.hasFDerivAt.congr_of_eventuallyEq hEv.symm).unique hRHS_at
    have hτ_surj : ∃ v : EuclideanSpace ℝ (Fin n), fderiv ℝ τ x v ≠ 0 := by
      have hGradNe0 : fderiv ℝ (∇ F) x ≠ 0 := by
        intro h0
        have hr0 := hRankEq x (hV_sub hx)
        rw [h0, ContinuousLinearMap.toLinearMap_zero, LinearMap.range_zero, finrank_bot] at hr0
        exact one_ne_zero hr0.symm
      obtain ⟨v, hv⟩ : ∃ v, fderiv ℝ (∇ F) x v ≠ 0 := by
        by_contra hAll
        push Not at hAll
        exact hGradNe0 (ContinuousLinearMap.ext hAll)
      refine ⟨v, fun hzv ↦ hv ?_⟩
      have hEvG : (fun y ↦ a (τ y)) =ᶠ[𝓝 x] ∇ F :=
        Filter.eventually_of_mem (hV_open.mem_nhds hx) fun y hy ↦ (hGrad_eq y hy).symm
      have hG_at : HasFDerivAt (∇ F) ((fderiv ℝ τ x).smulRight (deriv a (τ x))) x :=
        haτ_at.congr_of_eventuallyEq hEvG.symm
      rw [hG_at.fderiv]
      simp [hzv]
    obtain ⟨v, hv⟩ := hτ_surj
    have hvEq := congrArg (fun M : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ ↦ M v) hDerivEq
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, fderivInnerCLM_apply]
      at hvEq
    have hLHS_eq : fderiv ℝ F x v = ⟪a (τ x), v⟫_ℝ := by
      rw [← InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin n))]
      change ⟪∇ F x, v⟫_ℝ = ⟪a (τ x), v⟫_ℝ
      rw [hGrad_eq x hx]
    rw [hLHS_eq, real_inner_smul_left] at hvEq
    have hProd0 : fderiv ℝ τ x v * ⟪deriv a (τ x), x⟫_ℝ = 0 := by linarith
    exact (mul_eq_zero.mp hProd0).resolve_left hv
  exact ⟨V, -δ, δ, a, τ, hV_open, hpV, hV_sub, by linarith, ha_cd, ha_deriv_ne, hτ_cd,
    hMapsV, hF_eq, hEnv⟩

/-- **Linearity on flat rank-zero regions**: on any connected open set `V ⊆ ℝⁿ` where `D²F = 0`,
a `C²` degree-one homogeneous function `F` is linear (`F x = ⟪c, x⟫_ℝ`). -/
theorem linear_on_hessian_zero {n : ℕ}
    {V : Set (EuclideanSpace ℝ (Fin n))} (hV : IsOpen V) (hV_conn : IsPreconnected V)
    {F : EuclideanSpace ℝ (Fin n) → ℝ} (hF : ContDiffOn ℝ 2 F V)
    (hHom : IsHomogeneousOn V 1 F) (hHess : ∀ x ∈ V, hessianMatrix F x = 0) :
    ∃ c : EuclideanSpace ℝ (Fin n), ∀ x ∈ V, F x = ⟪c, x⟫_ℝ := by
  have hGradZero : V.EqOn (fderiv ℝ (∇ F)) 0 := by
    intro x hx
    refine ContinuousLinearMap.ext fun v ↦ ?_
    have hF_at : ContDiffAt ℝ 2 F x := hF.contDiffAt (hV.mem_nhds hx)
    have hv : fderiv ℝ (∇ F) x v = 0 := by
      rw [← hessianMatrix_mulVec_eq_zero_iff hF_at, hHess x hx, Matrix.zero_mulVec]
    exact hv
  have hGradCD : ContDiffOn ℝ 1 (∇ F) V := fun x hx ↦
    ((hF.contDiffAt (hV.mem_nhds hx)).gradient_right (m := 1) (by norm_num)).contDiffWithinAt
  obtain ⟨c, hc⟩ := hV.exists_is_const_of_fderiv_eq_zero hV_conn
    (hGradCD.differentiableOn one_ne_zero) hGradZero
  refine ⟨c, fun x hx ↦ ?_⟩
  have hDiff : DifferentiableAt ℝ F x :=
    (hF.contDiffAt (hV.mem_nhds hx)).differentiableAt (by decide)
  have hEul := hHom.inner_gradient_eq hV hx hDiff
  rw [one_mul, hc x hx, real_inner_comm] at hEul
  exact hEul.symm

/-- **Local envelope graph flatness converse**: if `F ∈ C²(V)` admits a local `C¹` representation
`F x = ⟪a (τ x), x⟫_ℝ` with `⟪deriv a (τ x), x⟫_ℝ = 0` over any open subset `I ⊆ ℝ` on an open
set `V`, then the graph of `F` is flat on `V`. -/
theorem isFlatGraphOn_of_envelope_rep {n : ℕ}
    {V : Set (EuclideanSpace ℝ (Fin n))} (hV : IsOpen V)
    {F : EuclideanSpace ℝ (Fin n) → ℝ} (hF : ContDiffOn ℝ 2 F V)
    {I : Set ℝ} (hI : IsOpen I) {a : ℝ → EuclideanSpace ℝ (Fin n)}
    {τ : EuclideanSpace ℝ (Fin n) → ℝ}
    (ha : ContDiffOn ℝ 1 a I) (hτ : ContDiffOn ℝ 1 τ V)
    (hMaps : Set.MapsTo τ V I)
    (hRep : ∀ x ∈ V, F x = ⟪a (τ x), x⟫_ℝ)
    (hEnv : ∀ x ∈ V, ⟪deriv a (τ x), x⟫_ℝ = 0) :
    IsFlatGraphOn V F := by
  rw [isFlatGraphOn_iff_rank_hessianMatrix_le_one hV hF]
  intro x hx
  have hGradEq : V.EqOn (∇ F) (fun y ↦ a (τ y)) := by
    intro y hy
    have hDiff : DifferentiableAt ℝ F y :=
      (hF.contDiffAt (hV.mem_nhds hy)).differentiableAt (by decide)
    have ha_at : HasDerivAt a (deriv a (τ y)) (τ y) :=
      ((ha.contDiffAt (hI.mem_nhds (hMaps hy))).differentiableAt one_ne_zero).hasDerivAt
    have hτ_at : HasFDerivAt τ (fderiv ℝ τ y) y :=
      ((hτ.contDiffAt (hV.mem_nhds hy)).differentiableAt one_ne_zero).hasFDerivAt
    have haτ_at : HasFDerivAt (fun z ↦ a (τ z)) ((fderiv ℝ τ y).smulRight (deriv a (τ y))) y := by
      refine (ha_at.hasFDerivAt.comp y hτ_at).congr_fderiv ?_
      ext v
      simp [ContinuousLinearMap.smulRight_apply]
    have hRHS_at : HasFDerivAt (fun z ↦ ⟪a (τ z), z⟫_ℝ)
        (fderivInnerCLM ℝ (a (τ y), y) ∘SL ((fderiv ℝ τ y).smulRight (deriv a (τ y)) |>.prod
          (ContinuousLinearMap.id ℝ _))) y :=
      HasFDerivAt.inner ℝ haτ_at (hasFDerivAt_id y)
    have hEv : F =ᶠ[𝓝 y] fun z ↦ ⟪a (τ z), z⟫_ℝ :=
      Filter.eventually_of_mem (hV.mem_nhds hy) hRep
    have hFdEq : fderiv ℝ F y =
        fderivInnerCLM ℝ (a (τ y), y) ∘SL ((fderiv ℝ τ y).smulRight (deriv a (τ y)) |>.prod
          (ContinuousLinearMap.id ℝ _)) :=
      (hDiff.hasFDerivAt.congr_of_eventuallyEq hEv.symm).unique hRHS_at
    refine ext_inner_right ℝ fun v ↦ ?_
    rw [gradient, InnerProductSpace.toDual_symm_apply, hFdEq]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, fderivInnerCLM_apply]
    rw [real_inner_smul_left, hEnv y hy, mul_zero, add_zero, real_inner_comm]
  have ha_at : HasDerivAt a (deriv a (τ x)) (τ x) :=
    ((ha.contDiffAt (hI.mem_nhds (hMaps hx))).differentiableAt one_ne_zero).hasDerivAt
  have hτ_at : HasFDerivAt τ (fderiv ℝ τ x) x :=
    ((hτ.contDiffAt (hV.mem_nhds hx)).differentiableAt one_ne_zero).hasFDerivAt
  have haτ_at : HasFDerivAt (fun z ↦ a (τ z)) ((fderiv ℝ τ x).smulRight (deriv a (τ x))) x := by
    refine (ha_at.hasFDerivAt.comp x hτ_at).congr_fderiv ?_
    ext v
    simp [ContinuousLinearMap.smulRight_apply]
  have hEvGrad : ∇ F =ᶠ[𝓝 x] fun y ↦ a (τ y) :=
    Filter.eventually_of_mem (hV.mem_nhds hx) hGradEq
  have hFdGrad : fderiv ℝ (∇ F) x = (fderiv ℝ τ x).smulRight (deriv a (τ x)) :=
    (haτ_at.congr_of_eventuallyEq hEvGrad).fderiv
  rw [← rank_fderiv_gradient_eq_rank_hessianMatrix, hFdGrad]
  have hle : LinearMap.range ((fderiv ℝ τ x).smulRight (deriv a (τ x))).toLinearMap ≤
      Submodule.span ℝ {deriv a (τ x)} := by
    rintro _ ⟨v, rfl⟩
    change fderiv ℝ τ x v • deriv a (τ x) ∈ Submodule.span ℝ {deriv a (τ x)}
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
  exact (Submodule.finrank_mono hle).trans (finrank_span_le_card ({deriv a (τ x)} : Set _))

/-- **Linear homogeneous graph flatness converse**: every linear functional `x ↦ ⟪c, x⟫_ℝ` has a
flat graph on every open set `V`. -/
theorem isFlatGraphOn_inner_const {n : ℕ}
    {V : Set (EuclideanSpace ℝ (Fin n))} (hV : IsOpen V) (c : EuclideanSpace ℝ (Fin n)) :
    IsFlatGraphOn V (fun x ↦ ⟪c, x⟫_ℝ) := by
  let L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := innerSL ℝ c
  change IsFlatGraphOn V L
  rw [isFlatGraphOn_iff_rank_hessianMatrix_le_one hV L.contDiff.contDiffOn]
  intro x _
  have hFd : fderiv ℝ L = fun _ ↦ L := funext fun _ ↦ L.fderiv
  have hSnd : fderiv ℝ (fderiv ℝ L) x = 0 := by
    rw [hFd]
    exact fderiv_const_apply L
  have hZero : hessianMatrix L x = 0 := by
    ext i j
    simp [hessianMatrix_apply, hSnd]
  simp [hZero]

/-- **Corrected higher-dimensional homogeneous classification**: unified statement covering both the
non-degree-one `iff` characterization (`β ≠ 0, 1`) and the degree-one local envelope / linear
characterization (`β = 1`). -/
theorem homogeneous_flat_classification {n : ℕ} (hn : 0 < n)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) (hU_conn : IsPreconnected U)
    {β : ℝ} (hβ0 : β ≠ 0)
    {F : EuclideanSpace ℝ (Fin n) → ℝ} (hF : ContDiffOn ℝ 2 F U)
    (hF_pos : ∀ x ∈ U, 0 < F x) (hHom : IsHomogeneousOn U β F) :
    (β ≠ 1 → (IsFlatGraphOn U F ↔
      ∃ (c : EuclideanSpace ℝ (Fin n)) (C : ℝ),
        c ≠ 0 ∧ 0 < C ∧ (∀ x ∈ U, 0 < ⟪c, x⟫_ℝ) ∧
          ∀ x ∈ U, F x = C * ⟪c, x⟫_ℝ ^ β)) ∧
    (β = 1 →
      (IsFlatGraphOn U F →
        IsOpen (rankOneSet U F) ∧
        (∀ p ∈ rankOneSet U F,
          ∃ (V : Set (EuclideanSpace ℝ (Fin n))) (a₀ b₀ : ℝ)
            (a : ℝ → EuclideanSpace ℝ (Fin n)) (τ : EuclideanSpace ℝ (Fin n) → ℝ),
            IsOpen V ∧ p ∈ V ∧ V ⊆ rankOneSet U F ∧ a₀ < b₀ ∧
            ContDiffOn ℝ 1 a (Ioo a₀ b₀) ∧ (∀ t ∈ Ioo a₀ b₀, deriv a t ≠ 0) ∧
            ContDiffOn ℝ 1 τ V ∧ Set.MapsTo τ V (Ioo a₀ b₀) ∧
            (∀ x ∈ V, F x = ⟪a (τ x), x⟫_ℝ) ∧
            ∀ x ∈ V, ⟪deriv a (τ x), x⟫_ℝ = 0) ∧
        (∀ (V : Set (EuclideanSpace ℝ (Fin n))), IsOpen V → IsPreconnected V → V ⊆ U →
          (∀ x ∈ V, hessianMatrix F x = 0) →
          ∃ c : EuclideanSpace ℝ (Fin n), ∀ x ∈ V, F x = ⟪c, x⟫_ℝ)) ∧
      ((∀ (V : Set (EuclideanSpace ℝ (Fin n))) (I : Set ℝ)
          (a : ℝ → EuclideanSpace ℝ (Fin n)) (τ : EuclideanSpace ℝ (Fin n) → ℝ),
          IsOpen V → V ⊆ U → IsOpen I →
          ContDiffOn ℝ 1 a I → ContDiffOn ℝ 1 τ V → Set.MapsTo τ V I →
          (∀ x ∈ V, F x = ⟪a (τ x), x⟫_ℝ) → (∀ x ∈ V, ⟪deriv a (τ x), x⟫_ℝ = 0) →
          IsFlatGraphOn V F) ∧
        ∀ (V : Set (EuclideanSpace ℝ (Fin n))) (c : EuclideanSpace ℝ (Fin n)),
          IsOpen V → IsFlatGraphOn V (fun x ↦ ⟪c, x⟫_ℝ))) := by
  refine ⟨fun hβ1 ↦ homogeneous_flat_non_degOne_iff hn hU hU_conn hβ0 hβ1 hF hF_pos hHom, ?_⟩
  rintro rfl
  refine ⟨fun hFlat ↦ ⟨isOpen_rankOneSet hU hF hFlat,
      fun p hp ↦ rankOneSet_envelope_rep hU hF hHom hFlat hp,
      fun V hV hV_conn hVU hHess ↦
        linear_on_hessian_zero hV hV_conn (hF.mono hVU) (hHom.mono_set hVU) hHess⟩, ?_⟩
  refine ⟨fun V I a τ hV hVU hI ha hτ hMaps hRep hEnv ↦
      isFlatGraphOn_of_envelope_rep hV (hF.mono hVU) hI ha hτ hMaps hRep hEnv,
    fun V c hV ↦ isFlatGraphOn_inner_const hV c⟩

end

end Papers.arxiv_2609_27646
