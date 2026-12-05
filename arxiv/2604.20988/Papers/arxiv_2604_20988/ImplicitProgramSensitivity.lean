module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiguang Yu, "Optimization Workshop Notes
   for Mathematical Programming with Equilibrium Constraints (MPECs): Verification of MPEC
   Hypotheses", arXiv:2604.20988, https://arxiv.org/abs/2604.20988. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_20988.Basic
public import Mathlib.Analysis.Convex.Extreme
import Papers.arxiv_2604_20988.ImplicitProgram
import Papers.arxiv_2604_20988.PiecewiseSmooth
import Papers.arxiv_2604_20988.PolyhedralProjection
import Papers.arxiv_2604_20988.NormalMapHomeo
import Papers.arxiv_2604_20988.ParametricProjection
import Papers.arxiv_2604_20988.NormalMapOrientation
import PaperLib.Optimization.NonlinearProgramming.AbadieCQ
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas

/-!
# Directional Sensitivity of Implicit Solution Maps

This module proves Theorem 1.11 of `ch4.tex` under standard Lean
axioms, establishing the directional derivative formula for the local implicit solution map via
the linearized affine variational inequality over the critical cone, with uniqueness for extreme
lower-level multipliers.

## Main declarations

- `Papers.arxiv_2604_20988.dirDeriv_isLinearizedAVISol_of_mfcq_crcq_scoc`: Theorem 1.11
  (directional derivative formula via the linearized AVI over the critical cone, with uniqueness
  for extreme multipliers).

## Source correspondence

- `ch4.tex`: Theorem 1.11.

## Formalization notes

None.
-/

public section

open Filter Set Metric
open GameTheory (IsVariationalInequalitySol hilbertProjection hilbertProjection_mem
  isVariationalInequalitySol_iff_hilbertProjection_eq)
open InnerProductSpace (toDual toDual_apply_apply)
open Finset (mem_filter sum_coe_sort sum_sub_distrib sum_add_distrib
  sum_eq_zero sum_nonpos sum_lt_sum mem_univ mem_coe sum_congr)
open ContinuousLinearMap (coe_id' proj_apply)
open Submodule (span)
open FunLike (coe_add coe_sub coe_sum coe_smul)
open scoped Topology BigOperators Gradient InnerProductSpace NNReal

namespace Papers.arxiv_2604_20988

local notation "Euc(" k ")" => EuclideanSpace ℝ (Fin k)
local notation "idL" => ContinuousLinearMap.id ℝ
local notation "eUnit" => EuclideanSpace.single
local notation "gradX(" f ", " x ", " y ")" => ∇ (fun w ↦ f (w, y)) x
local notation "gradY(" f ", " x ", " y ")" => ∇ (fun z ↦ f (x, z)) y
local notation "hessY(" f ", " x ", " y ")" => fderiv ℝ (fun z ↦ ∇ (fun w ↦ f (x, w)) z) y
local notation "projCLM(" J ", " j ")" => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : J ↦ ℝ) j
local notation "LCS(" g ", " x ")" => lowerConstraintSet g x
local notation "SCOC(" F ", " g ", " x ", " y ")" => scocIndexFamilies F g x y
local notation "LMS(" F ", " g ", " x ", " y ")" => lowerMultiplierSet F g x y
local notation "ACS(" g ", " x ", " y ")" => activeConstraintSet g x y
local notation "VI" => IsVariationalInequalitySol
local notation "hProj" => hilbertProjection

/-! ### Theorem 1.11: Directional Derivative Formula and Extreme-Multiplier Uniqueness -/

section Theorem1_11

variable {n m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
  {F : Euc(n) × Euc(m) → Euc(m)} {g : ι → Euc(n) × Euc(m) → ℝ}
  {xBar : Euc(n)} {yBar : Euc(m)}

private lemma linearizedAVI_unique_of_extreme_multiplier
    (hg : ∀ i, ContDiff ℝ 2 (g i)) (hconv : ∀ i x, ConvexOn ℝ univ (fun y ↦ g i (x, y)))
    (hF : ContDiff ℝ 1 F) (hSCOC : HasSCOC F g xBar yBar)
    {dxVec : Euc(n)} {lam : ι → ℝ}
    (hlam_ext : lam ∈ Set.extremePoints ℝ (LMS(F, g, xBar, yBar)))
    {dy₁ dy₂ : Euc(m)}
    (hsol₁ : IsLinearizedAVISol F g xBar yBar lam dxVec dy₁)
    (hsol₂ : IsLinearizedAVISol F g xBar yBar lam dxVec dy₂) :
    dy₁ = dy₂ := by
  classical
  let E_y := Euc(m); have hlam : lam ∈ LMS(F, g, xBar, yBar) := hlam_ext.1
  rcases hSCOC with ⟨s, hs_sign, hs_det⟩
  let gx : ι → Euc(n) := fun i ↦ gradX(g i, xBar, yBar)
  let gy : ι → E_y := fun i ↦ gradY(g i, xBar, yBar)
  let Q : E_y →L[ℝ] E_y := idL E_y + ∑ i : ι, lam i • hessY(g i, xBar, yBar)
  have hQ_eq : Q = idL E_y + ∑ j : (Finset.univ : Finset ι), lam j.1 • hessY(g j.1, xBar, yBar) :=
    by dsimp only [Q]; congr 1; exact (sum_coe_sort Finset.univ _).symm
  have hQ_sp := hQ_eq ▸ kktOperator_isSymmetric_and_pos hg hconv (J := Finset.univ) hlam.1
  rcases symm_sqrt (fun u w ↦ hQ_sp.1 u w) hQ_sp.2 with ⟨S, hS_symm, hSS⟩
  have hSinv_symm : ∀ u w : E_y, ⟪S.symm u, w⟫_ℝ = ⟪u, S.symm w⟫_ℝ := fun u w ↦ by
    calc ⟪S.symm u, w⟫_ℝ = ⟪S.symm u, S (S.symm w)⟫_ℝ := by rw [S.apply_symm_apply]
      _ = ⟪S (S.symm u), S.symm w⟫_ℝ := (hS_symm _ _).symm
      _ = ⟪u, S.symm w⟫_ℝ := by rw [S.apply_symm_apply]
  let N := Fintype.card (ι ⊕ ι); let eι := (Fintype.equivFin (ι ⊕ ι)).symm
  let a : Fin N → E_y := fun k ↦ match eι k with
    | Sum.inl i => if i ∈ ACS(g, xBar, yBar) then S.symm (gy i) else 0
    | Sum.inr i => if 0 < lam i then -S.symm (gy i) else 0
  let c : Fin N → ℝ := fun k ↦ match eι k with
    | Sum.inl i => if i ∈ ACS(g, xBar, yBar) then -⟪gx i, dxVec⟫_ℝ else 0
    | Sum.inr i => if 0 < lam i then ⟪gx i, dxVec⟫_ℝ else 0
  let K_dx : Set E_y := criticalCone g xBar yBar lam dxVec
  let P : Set E_y := {u : E_y | ∀ k : Fin N, ⟪a k, u⟫_ℝ ≤ c k}
  have hP_eq : S '' K_dx = P := by
    ext u; rw [show u ∈ S '' K_dx ↔ S.symm u ∈ K_dx from
      ⟨fun ⟨z, hz, h⟩ ↦ by rwa [← h, S.symm_apply_apply],
        fun h ↦ ⟨S.symm u, h, S.apply_symm_apply u⟩⟩]
    refine ⟨fun ⟨h1, h2⟩ k ↦ ?_, fun ha ↦ ⟨fun i hi _ ↦ ?_, fun i hpos ↦ ?_⟩⟩
    · cases h : eι k with
      | inl i =>
        simp only [a, c, h]; split_ifs with hi
        · rw [hSinv_symm]; by_cases h0 : lam i = 0
          · linarith [h1 i hi h0]
          · linarith [h2 i (lt_of_le_of_ne (hlam.1 i) (Ne.symm h0))]
        · simp
      | inr i =>
        simp only [a, c, h]; split_ifs with hp
        · rw [inner_neg_left, hSinv_symm]; linarith [h2 i hp]
        · simp
    · have := ha (eι.symm (Sum.inl i))
      simp only [a, c, Equiv.apply_symm_apply, hi, ↓reduceIte] at this
      rw [hSinv_symm] at this; linarith
    · have hi : i ∈ ACS(g, xBar, yBar) := (mul_eq_zero.mp (hlam.2.2 i)).resolve_left hpos.ne'
      have hle := ha (eι.symm (Sum.inl i)); have hge := ha (eι.symm (Sum.inr i))
      simp only [a, c, Equiv.apply_symm_apply, hi, hpos, ↓reduceIte, inner_neg_left] at hle hge
      rw [hSinv_symm] at hle hge; linarith
  have hneP : P.Nonempty := hP_eq ▸ ⟨S dy₁, dy₁, hsol₁.1, rfl⟩
  have hcompP : IsComplete P := (isClosed_polyhedral a c).isComplete
  have hcvxP : Convex ℝ P := convex_polyhedral a c
  let L_lam : Euc(n) × E_y → E_y := fun p ↦ F p + ∑ i, lam i • gradY(g i, p.1, p.2)
  let L_y : E_y → E_y := fun y ↦ L_lam (xBar, y)
  let Si := S.symm.toContinuousLinearMap
  let Mtilde : E_y →L[ℝ] E_y := Si.comp ((fderiv ℝ L_y yBar).comp Si)
  let F_P : E_y → E_y := linearNormalMap P hneP hcompP hcvxP Mtilde
  have hcoh_FP : ∀ (ξ₀ : E_y) (L : E_y →L[ℝ] E_y),
      HasFDerivAt F_P L ξ₀ → 0 < s * LinearMap.det L.toLinearMap := by
    intro ξ₀ L hfd
    set p₀ := hProj P hneP hcompP hcvxP ξ₀
    have hp₀_mem : p₀ ∈ P := hilbertProjection_mem P hneP hcompP hcvxP ξ₀
    have hvi_p₀ : VI P (fun z ↦ z - ξ₀) p₀ := ⟨hp₀_mem, fun z hz ↦ by
      have := GameTheory.inner_hilbertProjection_le_zero hneP hcompP hcvxP ξ₀ hz
      rw [show ⟪p₀ - ξ₀, z - p₀⟫_ℝ = -⟪ξ₀ - p₀, z - p₀⟫_ℝ by rw [← inner_neg_left, neg_sub]]
      linarith⟩
    have hacq : (⟨fun _ ↦ 0, (Fin.elim0 : Fin 0 → E_y → ℝ),
        fun k u ↦ -(⟪a k, u⟫_ℝ - c k)⟩ :
        Optimization.NonlinearProgram E_y (Fin 0) (Fin N)).HasACQ p₀ :=
      Optimization.hasACQ_upper_of_affine (fun k u ↦ ⟪a k, u⟫_ℝ - c k) Fin.elim0
        (L₁ := fun k ↦ innerSL ℝ (a k)) (c₁ := fun k ↦ -c k) (L₂ := Fin.elim0) (c₂ := Fin.elim0)
        (fun _ _ ↦ by simp [sub_eq_add_neg]) (fun j ↦ Fin.elim0 j)
        ⟨fun k ↦ sub_nonpos.mpr (hp₀_mem k), fun j ↦ Fin.elim0 j⟩
    have hgrad_aff : ∀ k : Fin N, ∇ (fun u : E_y ↦ ⟪a k, u⟫_ℝ - c k) p₀ = a k := fun k ↦ by
      have h1 : HasFDerivAt (fun u : E_y ↦ ⟪a k, u⟫_ℝ - c k) (toDual ℝ E_y (a k)) p₀ := by
        have h2 := (innerSL ℝ (a k)).hasFDerivAt (x := p₀) |>.sub_const (c k)
        rwa [show innerSL ℝ (a k) = toDual ℝ E_y (a k) from
          ContinuousLinearMap.ext fun _ ↦ rfl] at h2
      exact (hasGradientAt_iff_hasFDerivAt.mpr h1).gradient
    rcases (Optimization.isVariationalInequalitySol_iff_exists_kkt_upper_of_eq_of_hasACQ
        (fun k u ↦ ⟪a k, u⟫_ℝ - c k) (Fin.elim0 : Fin 0 → E_y → ℝ)
        (by ext u; simp [P]) hcvxP hp₀_mem
        (fun k ↦ ((innerSL ℝ (a k)).hasFDerivAt.sub_const (c k)).differentiableAt)
        (fun j ↦ Fin.elim0 j) hacq (G := fun z ↦ z - ξ₀)).mp hvi_p₀ with
      ⟨ν, _, hν_nn, hν_comp, hν_stat⟩
    simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero, hgrad_aff] at hν_stat
    have hξp₀ : ξ₀ - p₀ = ∑ k : Fin N, ν k • a k := by
      calc ξ₀ - p₀ = ((p₀ - ξ₀) + ∑ k, ν k • a k) - (p₀ - ξ₀) := by rw [hν_stat]; abel
        _ = _ := by abel
    let K₀ : Set E_y := {w : E_y |
      (∀ k : Fin N, ⟪a k, p₀⟫_ℝ = c k → ⟪a k, w⟫_ℝ ≤ 0) ∧ ⟪ξ₀ - p₀, w⟫_ℝ = 0}
    let e₂ := (Fintype.equivFin (Fin N ⊕ Fin N)).symm
    let a₀ : Fin (Fintype.card (Fin N ⊕ Fin N)) → E_y := fun r ↦ match e₂ r with
      | Sum.inl k => if ⟪a k, p₀⟫_ℝ = c k then a k else 0
      | Sum.inr k => if 0 < ν k then -a k else 0
    have hK₀_eq : K₀ = {w : E_y | ∀ r, ⟪a₀ r, w⟫_ℝ ≤ 0} := by
      ext w; refine ⟨fun ⟨h1, h2⟩ r ↦ ?_, fun ha₀ ↦ ?_⟩
      · cases h : e₂ r with
        | inl k =>
          simp only [a₀, h]; split_ifs with hk
          · exact h1 k hk
          · simp
        | inr k =>
          simp only [a₀, h]; split_ifs with hνk
          · have hnp : ∀ j : Fin N, ν j * ⟪a j, w⟫_ℝ ≤ 0 := fun j ↦ by
              by_cases hj : ν j = 0; · simp [hj]
              · exact mul_nonpos_of_nonneg_of_nonpos (hν_nn j)
                  (h1 j (sub_eq_zero.mp ((mul_eq_zero.mp (hν_comp j)).resolve_left hj)))
            have hsum0 : ∑ j : Fin N, ν j * ⟪a j, w⟫_ℝ = 0 := by
              rw [hξp₀, sum_inner] at h2; simpa [real_inner_smul_left] using h2
            have hk0 : ν k * ⟪a k, w⟫_ℝ = 0 := by_contra fun hne ↦ by
              have hlt := sum_lt_sum (fun j _ ↦ hnp j)
                ⟨k, mem_univ k, lt_of_le_of_ne (hnp k) hne⟩
              simp only [Finset.sum_const_zero] at hlt; linarith
            rw [inner_neg_left, (mul_eq_zero.mp hk0).resolve_left hνk.ne', neg_zero]
          · simp
      · have h1 : ∀ k : Fin N, ⟪a k, p₀⟫_ℝ = c k → ⟪a k, w⟫_ℝ ≤ 0 := fun k hk ↦ by
          simpa [a₀, hk] using ha₀ (e₂.symm (Sum.inl k))
        refine ⟨h1, ?_⟩; rw [hξp₀, sum_inner]; refine sum_eq_zero fun k _ ↦ ?_
        rw [real_inner_smul_left]; by_cases hν0 : ν k = 0; · simp [hν0]
        · have hνp : 0 < ν k := lt_of_le_of_ne (hν_nn k) (Ne.symm hν0)
          have hle := h1 k (sub_eq_zero.mp ((mul_eq_zero.mp (hν_comp k)).resolve_left hν0))
          have hge := ha₀ (e₂.symm (Sum.inr k))
          simp only [a₀, Equiv.apply_symm_apply, hνp, ↓reduceIte, inner_neg_left] at hge
          rw [show ⟪a k, w⟫_ℝ = 0 by linarith, mul_zero]
    have hneK₀ : K₀.Nonempty := ⟨0, ⟨fun _ _ ↦ by simp, by simp⟩⟩
    have hcompK₀ : IsComplete K₀ := hK₀_eq ▸ (isClosed_polyhedral a₀ (fun _ ↦ 0)).isComplete
    have hcvxK₀ : Convex ℝ K₀ := hK₀_eq ▸ convex_polyhedral a₀ (fun _ ↦ 0)
    rcases hilbertProjection_polyhedral_local_criticalCone a c hneP hcompP hcvxP ξ₀
        hneK₀ hcompK₀ hcvxK₀ with ⟨δ, hδ_pos, hproj_loc⟩
    let F_K₀ : E_y → E_y := linearNormalMap K₀ hneK₀ hcompK₀ hcvxK₀ Mtilde
    have hFK₀_eq_L : ∀ h : E_y, F_K₀ h = L h := fun h ↦ by
      have hsmul : ∀ {t : ℝ}, 0 ≤ t → F_K₀ (t • h) = t • F_K₀ h := fun ht ↦ by
        have heq := linearNormalMap_polyhedralCone_smul a₀ (hK₀_eq ▸ hneK₀) (hK₀_eq ▸ hcompK₀)
          (hK₀_eq ▸ hcvxK₀) Mtilde ht h
        dsimp only [F_K₀]; rw [linearNormalMap_apply, linearNormalMap_apply] at heq ⊢
        rw [hilbertProjection_congr_set hK₀_eq, hilbertProjection_congr_set hK₀_eq]; exact heq
      have hdir := HasFDerivAt.hasDirDerivAt hfd h; rw [hasDirDerivAt_def] at hdir
      refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) hdir
      have h0 : Tendsto (fun t : ℝ ↦ t) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
        (tendsto_id : Tendsto (fun t : ℝ ↦ t) (𝓝 0) (𝓝 0)).mono_left nhdsWithin_le_nhds
      have hsmall : ∀ᶠ t : ℝ in 𝓝[>] 0, t * ‖h‖ < δ :=
        (by simpa using h0.mul (tendsto_const_nhds (x := ‖h‖)) :
          Tendsto (fun t : ℝ ↦ t * ‖h‖) (𝓝[>] 0) (𝓝 0)).eventually (Iio_mem_nhds hδ_pos)
      filter_upwards [hsmall, self_mem_nhdsWithin] with t ht_lt (ht_pos : 0 < t)
      have hloc := hproj_loc (t • h) (by rwa [norm_smul, Real.norm_of_nonneg ht_pos.le])
      have hdiff : F_P (ξ₀ + t • h) - F_P ξ₀ = F_K₀ (t • h) := by
        dsimp only [F_P, F_K₀]
        rw [linearNormalMap_apply, linearNormalMap_apply, linearNormalMap_apply, hloc, map_add]
        abel
      rw [hdiff, hsmul ht_pos.le, inv_smul_smul₀ ht_pos.ne']
    rcases hilbertProjection_polyhedral_exists_finite_affine a₀ (fun _ ↦ 0)
        (hK₀_eq ▸ hneK₀) (hK₀_eq ▸ hcompK₀) (hK₀_eq ▸ hcvxK₀) with
      ⟨r, L_cov, d_cov, hL_cov, hd0, hcovK₀⟩
    have hd0' := hd0 (fun _ ↦ rfl)
    rcases nonempty_interior_of_iUnion_of_closed
        (fun k : Fin r ↦ isClosed_eq
          (GameTheory.continuous_hilbertProjection K₀ hneK₀ hcompK₀ hcvxK₀)
          (L_cov k).continuous)
        (eq_univ_iff_forall.mpr fun h ↦ by
          rcases hcovK₀ h with ⟨k, hk⟩
          exact mem_iUnion.mpr ⟨k, by
            change hProj K₀ hneK₀ hcompK₀ hcvxK₀ h = L_cov k h
            rw [hilbertProjection_congr_set hK₀_eq (hne₂ := hK₀_eq ▸ hneK₀)
              (hcomp₂ := hK₀_eq ▸ hcompK₀) (hconv₂ := hK₀_eq ▸ hcvxK₀), hk, hd0' k, add_zero]⟩) with
      ⟨k, ⟨h₀, hh₀⟩⟩
    rcases isOpen_iff.mp isOpen_interior h₀ hh₀ with ⟨ρ, hρ_pos, hρ_sub⟩
    rcases hL_cov k with ⟨R_k, V_k, hVk_set, _, hLk_eq⟩
    have hL_eq : L = Mtilde.comp V_k.starProjection + idL E_y - V_k.starProjection := by
      apply ContinuousLinearMap.ext; intro v
      set t : ℝ := ρ / (2 * (‖v‖ + 1)); have ht_pos : 0 < t := div_pos hρ_pos (by positivity)
      have hball : ∀ u : E_y, ‖u‖ < ρ →
          L (h₀ + u) = (Mtilde.comp V_k.starProjection + idL E_y - V_k.starProjection) (h₀ + u) :=
        fun u hu ↦ by
          have hp_eq : hProj K₀ hneK₀ hcompK₀ hcvxK₀ (h₀ + u) = V_k.starProjection (h₀ + u) := by
            rw [← hLk_eq]
            exact interior_subset (hρ_sub (by simpa [mem_ball, dist_eq_norm] using hu))
          rw [← hFK₀_eq_L]; simp [F_K₀, linearNormalMap_apply, hp_eq]
      have h0 := hball 0 (by simpa using hρ_pos); rw [add_zero] at h0
      have htv := hball (t • v) (by
        rw [norm_smul, Real.norm_of_nonneg ht_pos.le]
        have : t * (‖v‖ + 1) = ρ / 2 := by dsimp [t]; field_simp
        nlinarith [norm_nonneg v])
      rw [map_add, map_add, map_smul, map_smul, h0] at htv
      exact smul_right_injective E_y ht_pos.ne' (add_left_cancel htv)
    let J₀ : Finset ι := Finset.univ.filter fun i ↦ lam i ≠ 0
    have hJ₀_sub : (J₀ : Set ι) ⊆ ACS(g, xBar, yBar) := fun i hi ↦
      (mul_eq_zero.mp (hlam.2.2 i)).resolve_left (mem_filter.mp hi).2
    have hVk_sub_J₀ : ∀ j ∈ J₀, ∀ w ∈ V_k, ⟪S.symm (gy j), w⟫_ℝ = 0 := fun j hj w hw ↦ by
      have hj_pos : 0 < lam j := lt_of_le_of_ne (hlam.1 j) (Ne.symm (mem_filter.mp hj).2)
      have hj_act : j ∈ ACS(g, xBar, yBar) := hJ₀_sub hj
      have hK₀_orth : ∀ u ∈ K₀, ⟪S.symm (gy j), u⟫_ℝ = 0 := fun u hu ↦ by
        have hp_le := hp₀_mem (eι.symm (Sum.inl j)); have hp_ge := hp₀_mem (eι.symm (Sum.inr j))
        simp only [a, c, Equiv.apply_symm_apply, hj_act, hj_pos, ↓reduceIte, inner_neg_left]
          at hp_le hp_ge
        have hu1 := hu.1 (eι.symm (Sum.inl j)) (by
          simp only [a, c, Equiv.apply_symm_apply, hj_act, ↓reduceIte]; linarith)
        have hu2 := hu.1 (eι.symm (Sum.inr j)) (by
          simp only [a, c, Equiv.apply_symm_apply, hj_pos, ↓reduceIte, inner_neg_left]; linarith)
        simp only [a, Equiv.apply_symm_apply, hj_act, hj_pos, ↓reduceIte, inner_neg_left] at hu1 hu2
        linarith
      set t : ℝ := ρ / (2 * (‖w‖ + 1)); have ht_pos : 0 < t := div_pos hρ_pos (by positivity)
      have hmem0 : V_k.starProjection h₀ ∈ K₀ := by
        rw [← hLk_eq, ← (interior_subset hh₀ : hProj K₀ hneK₀ hcompK₀ hcvxK₀ h₀ = L_cov k h₀)]
        exact hilbertProjection_mem K₀ hneK₀ hcompK₀ hcvxK₀ h₀
      have hmem1 : V_k.starProjection (h₀ + t • w) ∈ K₀ := by
        have hball : h₀ + t • w ∈ ball h₀ ρ := by
          rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
            Real.norm_of_nonneg ht_pos.le]
          have : t * (‖w‖ + 1) = ρ / 2 := by dsimp [t]; field_simp
          nlinarith [norm_nonneg w]
        rw [← hLk_eq, ← (interior_subset (hρ_sub hball) :
          hProj K₀ hneK₀ hcompK₀ hcvxK₀ (h₀ + t • w) = L_cov k (h₀ + t • w))]
        exact hilbertProjection_mem K₀ hneK₀ hcompK₀ hcvxK₀ _
      have h1 := hK₀_orth _ hmem1
      rw [map_add, map_smul, Submodule.starProjection_eq_self_iff.mpr hw, inner_add_right,
        hK₀_orth _ hmem0, zero_add, real_inner_smul_right] at h1
      exact (mul_eq_zero.mp h1).resolve_left ht_pos.ne'
    let I_k : Finset ι := Finset.univ.filter fun i ↦
      i ∈ ACS(g, xBar, yBar) ∧ ∃ r ∈ R_k, a₀ r = S.symm (gy i) ∨ a₀ r = -S.symm (gy i)
    have ha₀_cases : ∀ r : Fin (Fintype.card (Fin N ⊕ Fin N)),
        a₀ r = 0 ∨ ∃ i ∈ ACS(g, xBar, yBar), a₀ r = S.symm (gy i) ∨ a₀ r = -S.symm (gy i) :=
      fun r ↦ by
        cases hr : e₂ r with
        | inl k₀ =>
          simp only [a₀, hr]; split_ifs
          · cases hk₀ : eι k₀ with
            | inl i =>
              simp only [a, hk₀]; split_ifs with hi
              · exact Or.inr ⟨i, hi, Or.inl rfl⟩
              · exact Or.inl rfl
            | inr i =>
              simp only [a, hk₀]; split_ifs with hp
              · exact Or.inr ⟨i, (mul_eq_zero.mp (hlam.2.2 i)).resolve_left hp.ne', Or.inr rfl⟩
              · exact Or.inl rfl
          · exact Or.inl rfl
        | inr k₀ =>
          simp only [a₀, hr]; split_ifs
          · cases hk₀ : eι k₀ with
            | inl i =>
              simp only [a, hk₀]; split_ifs with hi
              · exact Or.inr ⟨i, hi, Or.inr rfl⟩
              · simp
            | inr i =>
              simp only [a, hk₀]; split_ifs with hp
              · exact Or.inr ⟨i, (mul_eq_zero.mp (hlam.2.2 i)).resolve_left hp.ne',
                  Or.inl (neg_neg _)⟩
              · simp
          · exact Or.inl rfl
    have hVk_eq_Ik : (V_k : Set E_y) = {w : E_y | ∀ i ∈ I_k, ⟪S.symm (gy i), w⟫_ℝ = 0} := by
      rw [hVk_set]; ext w; refine ⟨fun hw i hi ↦ ?_, fun hw r hr ↦ ?_⟩
      · rcases (mem_filter.mp hi).2.2 with ⟨r, hr, hpos | hneg⟩
        · exact hpos ▸ hw r hr
        · have := hw r hr; rw [hneg, inner_neg_left, neg_eq_zero] at this; exact this
      · rcases ha₀_cases r with h0 | ⟨i, hi_act, hpos | hneg⟩
        · simp [h0]
        · exact hpos ▸ hw i (mem_filter.mpr ⟨mem_univ _, hi_act, r, hr, Or.inl hpos⟩)
        · rw [hneg, inner_neg_left,
            hw i (mem_filter.mpr ⟨mem_univ _, hi_act, r, hr, Or.inr hneg⟩), neg_zero]
    have hJ₀_li_S : LinearIndependent ℝ (fun j : J₀ ↦ S.symm (gy j.1)) :=
      (linearIndependent_support_of_mem_extremePoints hlam_ext).map' S.symm.toLinearMap S.symm.ker
    rcases exists_finset_basis_extension (fun i ↦ S.symm (gy i)) hJ₀_li_S I_k with
      ⟨J, hJ₀J, hJ_sub_u, hJ_li_S, hJ_span⟩
    have hJ_act : (J : Set ι) ⊆ ACS(g, xBar, yBar) := fun i hi ↦
      (Finset.mem_union.mp (hJ_sub_u hi)).elim (fun h ↦ hJ₀_sub h) fun h ↦ (mem_filter.mp h).2.1
    have hJ_li : LinearIndependent ℝ (fun j : J ↦ gy j.1) := by
      have h1 := hJ_li_S.map' S.toLinearMap S.ker
      rwa [show (S.toLinearMap ∘ fun j : J ↦ S.symm (gy j.1)) = fun j : J ↦ gy j.1 from
        funext fun j ↦ S.apply_symm_apply (gy j.1)] at h1
    have hJ_scoc : J ∈ SCOC(F, g, xBar, yBar) :=
      ⟨hJ_act, ⟨lam, hlam, fun i hi ↦ hJ₀J (mem_filter.mpr ⟨mem_univ _, hi⟩)⟩, hJ_li⟩
    have hVk_eq_VJ : (V_k : Set E_y) = {w : E_y | ∀ j ∈ J, ⟪S.symm (gy j), w⟫_ℝ = 0} := by
      ext w
      have horth_iff : ∀ A : Finset ι, (∀ i ∈ A, ⟪S.symm (gy i), w⟫_ℝ = 0) ↔
          w ∈ (span ℝ ((fun i ↦ S.symm (gy i)) '' (A : Set ι)))ᗮ := fun A ↦ by
        rw [Submodule.mem_orthogonal]
        refine ⟨fun h u hu ↦ Submodule.span_induction (fun _ ⟨i, hi, heq⟩ ↦ heq ▸ h i hi) (by simp)
          (fun _ _ _ _ hx hy ↦ by rw [inner_add_left, hx, hy, add_zero])
          (fun a _ _ hx ↦ by rw [real_inner_smul_left, hx, mul_zero]) hu,
          fun h i hi ↦ h _ (Submodule.subset_span ⟨i, mem_coe.mpr hi, rfl⟩)⟩
      rw [show (w ∈ (V_k : Set E_y)) ↔ ∀ i ∈ J₀ ∪ I_k, ⟪S.symm (gy i), w⟫_ℝ = 0 from
        ⟨fun hw i hi ↦ (Finset.mem_union.mp hi).elim (fun h ↦ hVk_sub_J₀ i h w hw)
          (fun h ↦ (hVk_eq_Ik ▸ hw) i h),
         fun hw ↦ hVk_eq_Ik.symm ▸ fun i hi ↦ hw i (Finset.mem_union_right _ hi)⟩,
        horth_iff (J₀ ∪ I_k), ← hJ_span, ← horth_iff J]
      rfl
    let Dy : E_y →L[ℝ] E_y := Si.comp (V_k.starProjection.comp Si)
    have hSL : S.toContinuousLinearMap.comp (L.comp Si) =
        (fderiv ℝ (fun z ↦ F (xBar, z)) yBar).comp Dy + idL E_y - Dy := by
      have hLy_fd : fderiv ℝ L_y yBar = fderiv ℝ (fun z ↦ F (xBar, z)) yBar - idL E_y + Q := by
        rw [fderiv_lagY_eq hg hF lam]; apply ContinuousLinearMap.ext; intro v
        simp only [Q, coe_add, coe_sub, Pi.add_apply, Pi.sub_apply]; abel
      apply ContinuousLinearMap.ext; intro v
      simp only [hL_eq, Mtilde, Dy, Si, ContinuousLinearMap.comp_apply,
        ContinuousLinearEquiv.coe_coe, coe_add, coe_sub, coe_id', Pi.add_apply, Pi.sub_apply,
        id_eq, map_sub, map_add, S.apply_symm_apply, hLy_fd, ← hSS]; abel
    have hdet_conj : LinearMap.det L.toLinearMap =
        LinearMap.det ((S.toContinuousLinearMap.comp (L.comp Si)).toLinearMap) := by
      change LinearMap.det L.toLinearMap =
        LinearMap.det (S.toLinearMap.comp (L.toLinearMap.comp S.symm.toLinearMap))
      rw [LinearMap.det_comp, LinearMap.det_comp, mul_left_comm, ← LinearMap.det_comp,
        show S.toLinearMap.comp S.symm.toLinearMap = LinearMap.id from
          LinearMap.ext fun u ↦ S.apply_symm_apply u, LinearMap.det_id, mul_one]
    have hVk_orth : V_kᗮ = span ℝ (range fun j : J ↦ S.symm (gy j.1)) := by
      have hsp_eq : V_k = (span ℝ (range fun j : J ↦ S.symm (gy j.1)))ᗮ := by
        ext w; change w ∈ (V_k : Set E_y) ↔ _; rw [hVk_eq_VJ, Submodule.mem_orthogonal]
        refine ⟨fun hw u hu ↦ Submodule.span_induction (fun _ ⟨j, hj⟩ ↦ hj ▸ hw j.1 j.2) (by simp)
          (fun _ _ _ _ hx hy ↦ by rw [inner_add_left, hx, hy, add_zero])
          (fun a _ _ hx ↦ by rw [real_inner_smul_left, hx, mul_zero]) hu,
          fun hw j hj ↦ hw _ (Submodule.subset_span ⟨⟨j, hj⟩, rfl⟩)⟩
      rw [hsp_eq, Submodule.orthogonal_orthogonal]
    have hex_u : ∀ b : Fin m, ∃ u : J → ℝ,
        (idL E_y + ∑ j : J, lam j.1 • hessY(g j.1, xBar, yBar)) (Dy (eUnit b 1)) +
          ∑ j : J, u j • gy j.1 = eUnit b 1 := fun b ↦ by
      have hmem_orth : S.symm (eUnit b 1) - V_k.starProjection (S.symm (eUnit b 1)) ∈ V_kᗮ := by
        have hadd := Submodule.starProjection_add_starProjection_orthogonal
          (K := V_k) (S.symm (eUnit b 1))
        rw [(eq_sub_of_add_eq' hadd).symm]
        exact Submodule.coe_mem _
      rw [hVk_orth] at hmem_orth
      rcases Finsupp.mem_span_range_iff_exists_finsupp.mp hmem_orth with ⟨u, hu⟩
      refine ⟨fun j ↦ u j, ?_⟩
      have hS_eq : eUnit b 1 - Q (Dy (eUnit b 1)) = ∑ j : J, u j • gy j.1 := by
        have h1 := congrArg S hu
        rw [Finsupp.sum_fintype u (fun i a ↦ a • S.symm (gy i.1)) (fun _ ↦ zero_smul _ _),
          map_sum] at h1
        simp only [map_smul, S.apply_symm_apply] at h1
        rw [h1, map_sub, S.apply_symm_apply]; congr 1
        dsimp only [Dy, Si]; simp only [ContinuousLinearMap.comp_apply,
          ContinuousLinearEquiv.coe_coe, ← hSS, S.apply_symm_apply]
      have hQ_J : Q = idL E_y + ∑ j : J, lam j.1 • hessY(g j.1, xBar, yBar) := by
        dsimp only [Q]; congr 1
        exact (sum_subtype_eq_univ_of_support J lam (fun i ↦ hessY(g i, xBar, yBar))
          (fun i hi ↦ hJ₀J (mem_filter.mpr ⟨mem_univ _, hi⟩))).symm
      rw [← hQ_J, ← hS_eq]; abel
    choose u_mat hu_mat using hex_u
    rw [hdet_conj, hSL]
    refine det_kkt_schur_factor hg hconv hF hJ_scoc hlam
      (fun i hi ↦ hJ₀J (mem_filter.mpr ⟨mem_univ _, hi⟩)) (U := fun j b ↦ u_mat b j) hu_mat
      (fun j b ↦ ?_) (hs_det J hJ_scoc lam hlam (fun i hi ↦ hJ₀J (mem_filter.mpr ⟨mem_univ _, hi⟩)))
    have hmemV : V_k.starProjection (S.symm (eUnit b 1)) ∈ (V_k : Set E_y) := Submodule.coe_mem _
    rw [hVk_eq_VJ] at hmemV
    simp only [Dy, Si, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
    rw [← hSinv_symm]; exact hmemV j.1 j.2
  have hFP_inj := (normalMap_polyhedral_bijective_of_coherent a c Mtilde s hs_sign hneP hcompP
    hcvxP hcoh_FP).1.1
  let q_dx : E_y := fderiv ℝ (fun u ↦ L_lam (u, yBar)) xBar dxVec; let qtilde : E_y := S.symm q_dx
  have hsol_FP : ∀ dy : E_y, IsLinearizedAVISol F g xBar yBar lam dxVec dy →
      hProj P hneP hcompP hcvxP (S dy - (Mtilde (S dy) + qtilde)) = S dy ∧
        F_P (S dy - (Mtilde (S dy) + qtilde)) = -qtilde := fun dy hsol ↦ by
    have hp_vi : VI P (fun z ↦ Mtilde z + qtilde) (S dy) :=
      ⟨hP_eq ▸ ⟨dy, hsol.1, rfl⟩, fun w' hw' ↦ by
        rw [← hP_eq] at hw'; rcases hw' with ⟨w, hw, rfl⟩
        have h2 : ⟪Mtilde (S dy) + qtilde, S w - S dy⟫_ℝ =
            ⟪q_dx + fderiv ℝ L_y yBar dy, w - dy⟫_ℝ := by
          dsimp only [Mtilde, qtilde, Si]
          rw [← map_sub, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
            ContinuousLinearEquiv.coe_coe, S.symm_apply_apply, ← map_add, hSinv_symm,
            S.symm_apply_apply, add_comm]
        exact h2 ▸ hsol.2 w hw⟩
    have hp := (isVariationalInequalitySol_iff_hilbertProjection_eq hneP hcompP hcvxP
      zero_lt_one).mp hp_vi
    simp only [one_smul] at hp
    refine ⟨hp, ?_⟩; dsimp only [F_P]; rw [linearNormalMap_apply, hp]; abel
  have h1 := hsol_FP dy₁ hsol₁; have h2 := hsol_FP dy₂ hsol₂
  exact S.injective (h1.1.symm.trans ((congrArg _ (hFP_inj (h1.2.trans h2.2.symm))).trans h2.1))

/-- **Theorem 1.11 (Directional derivative formula)**: under the hypotheses of Theorem 1.10, for any
continuous local implicit solution map `y` with `y xBar = yBar`, every upper-level direction
`dx : EuclideanSpace ℝ (Fin n)`, and every critical multiplier
`lam ∈ criticalMultiplierSet F g xBar yBar dx`:
1. `y` has directional derivative `dirDeriv y xBar dx` at `xBar` along `dx`,
2. `dirDeriv y xBar dx` solves the linearized affine variational inequality `IsLinearizedAVISol`
   at `lam` along `dx`, and
3. if `lam` is an extreme point of `lowerMultiplierSet F g xBar yBar`, then `dirDeriv y xBar dx`
   is the unique solution of the linearized AVI. -/
theorem dirDeriv_isLinearizedAVISol_of_mfcq_crcq_scoc
    (hg : ∀ i, ContDiff ℝ 2 (g i))
    (hconv : ∀ i x, ConvexOn ℝ Set.univ (fun y ↦ g i (x, y)))
    (hF : ContDiff ℝ 1 F)
    (hVI : GameTheory.IsVariationalInequalitySol (lowerConstraintSet g xBar)
      (fun y ↦ F (xBar, y)) yBar)
    (hMFCQ : HasLowerMFCQ g xBar yBar)
    (hCRCQ : HasLowerCRCQ g xBar yBar)
    (hSCOC : HasSCOC F g xBar yBar)
    {y : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hy_bar : y xBar = yBar) (hy_cont : ContinuousAt y xBar)
    (hy_vi : ∀ᶠ x in 𝓝 xBar,
      GameTheory.IsVariationalInequalitySol (lowerConstraintSet g x) (fun z ↦ F (x, z)) (y x))
    (dx : EuclideanSpace ℝ (Fin n)) {lam : ι → ℝ}
    (hlam : lam ∈ criticalMultiplierSet F g xBar yBar dx) :
    HasDirDerivAt y (dirDeriv y xBar dx) xBar dx ∧
    IsLinearizedAVISol F g xBar yBar lam dx (dirDeriv y xBar dx) ∧
    (lam ∈ Set.extremePoints ℝ (lowerMultiplierSet F g xBar yBar) →
      ∀ dy, IsLinearizedAVISol F g xBar yBar lam dx dy → dy = dirDeriv y xBar dx) := by
  classical
  let E_y := Euc(m); let vBar : E_y := yBar - F (xBar, yBar)
  rcases exists_pc1_implicitNormalMap_data hg hconv hF hVI hMFCQ hCRCQ hSCOC with
    ⟨U, V_y, W, proj, y_J, μ_J, v, y₀, hU_open, hxBar_U, hVy_open, hyBar_Vy, hW_open, hW_mem,
      hv_pc1, hy₀_pc1, hv_bar, hy₀_bar, hy₀_sol, hsel, hcov⟩
  have hy_ev_eq : y =ᶠ[𝓝 xBar] y₀ := by
    have hV_pre := hy_cont.preimage_mem_nhds (by rw [hy_bar]; exact hVy_open.mem_nhds hyBar_Vy)
    filter_upwards [hU_open.mem_nhds hxBar_U, hV_pre, hy_vi] with x hxU hyV hvi
    exact (hy₀_sol x hxU).2.2.2.2.2 (y x) hyV hvi
  have hy₀_at : IsPC1At y₀ xBar := ⟨U, hU_open, hxBar_U, hy₀_pc1⟩
  have hv_at : IsPC1At v xBar := ⟨U, hU_open, hxBar_U, hv_pc1⟩
  have hdir_y₀ := (hy₀_at.exists_hasDirDerivAt dx).choose_spec.hasDirDerivAt_dirDeriv
  have hdir_y : HasDirDerivAt y (dirDeriv y₀ xBar dx) xBar dx := by
    rw [hasDirDerivAt_def] at hdir_y₀ ⊢
    refine hdir_y₀.congr' ?_
    filter_upwards [(tendsto_ray xBar dx).eventually hy_ev_eq] with t ht
    rw [ht, hy_bar, hy₀_bar]
  rw [hdir_y.eq_dirDeriv]; set dy := dirDeriv y₀ xBar dx
  have hdir_v := (hv_at.exists_hasDirDerivAt dx).choose_spec.hasDirDerivAt_dirDeriv
  set dv := dirDeriv v xBar dx
  have hray_nat : Tendsto (fun r : ℕ ↦ xBar + ((1 : ℝ) / ((r : ℝ) + 1)) • dx) atTop (𝓝 xBar) := by
    simpa using (tendsto_const_nhds (x := xBar)).add
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul (tendsto_const_nhds (x := dx)))
  rcases eventually_atTop.mp (hray_nat.eventually (hU_open.mem_nhds hxBar_U)) with ⟨K₀, hK₀⟩
  let t0 : ℕ → ℝ := fun r ↦ (1 : ℝ) / (((r + K₀ : ℕ) : ℝ) + 1)
  have hx_U : ∀ r : ℕ, xBar + t0 r • dx ∈ U := fun r ↦ hK₀ (r + K₀) (Nat.le_add_left K₀ r)
  choose Jseq hJseq_mem hJseq_y hJseq_H hJseq_nn using fun r ↦
    hcov (xBar + t0 r • dx, v (xBar + t0 r • dx)) (hy₀_sol _ (hx_U r)).2.1
  rcases exists_constant_subseq Jseq with ⟨J, φ, hφ_mono, hφ_mem⟩
  have hJ_mem : J ∈ SCOC(F, g, xBar, yBar) := hφ_mem 0 ▸ hJseq_mem (φ 0)
  rcases hsel J hJ_mem with
    ⟨hyJ_c1, hμJ_c1, hyJ_bar, ⟨lamJ, hlamJ, hlamJ_supp, hμJ_bar⟩, hkktJ⟩
  let tseq : ℕ → ℝ := fun r ↦ t0 (φ r)
  have ht_pos : ∀ r, 0 < tseq r := fun r ↦ by dsimp [tseq, t0]; positivity
  have ht_lim : Tendsto tseq atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨tendsto_one_div_add_atTop_nhds_zero_nat.comp
      (StrictMono.tendsto_atTop fun _ _ h ↦ Nat.add_lt_add_right (hφ_mono h) K₀),
      Eventually.of_forall ht_pos⟩
  have hyJ_fd := ((hyJ_c1.contDiffAt (hW_open.mem_nhds hW_mem)).differentiableAt
    one_ne_zero).hasFDerivAt
  have hμJ_fd := ((hμJ_c1.contDiffAt (hW_open.mem_nhds hW_mem)).differentiableAt
    one_ne_zero).hasFDerivAt
  have hdy_yJ : dy = fderiv ℝ (y_J J) (xBar, vBar) (dx, dv) := by
    have h1 := hasDirDerivAt_comp_prod (hv_bar.symm ▸ hyJ_fd) hdir_v
    rw [hv_bar, hyJ_fd.fderiv] at h1
    refine tendsto_nhds_unique (hdir_y₀.comp ht_lim) ((h1.comp ht_lim).congr fun r ↦ ?_)
    dsimp only [Function.comp_apply, tseq]; have heq := hJseq_y (φ r); rw [hφ_mem r] at heq
    rw [(hy₀_sol _ (hx_U (φ r))).1, heq, hv_bar, hyJ_bar, hy₀_bar]
  set dμ : J → ℝ := fderiv ℝ (μ_J J) (xBar, vBar) (dx, dv)
  have hdμ_dir : HasDirDerivAt (fun x ↦ μ_J J (x, v x)) dμ xBar dx := by
    have h1 := hasDirDerivAt_comp_prod (hv_bar.symm ▸ hμJ_fd) hdir_v
    rwa [hv_bar, hμJ_fd.fderiv] at h1
  let gx : ι → Euc(n) := fun i ↦ gradX(g i, xBar, yBar)
  let gy : ι → E_y := fun i ↦ gradY(g i, xBar, yBar)
  have hgi_dir : ∀ i : ι, HasDirDerivAt (fun x ↦ g i (x, y₀ x))
      (⟪gx i, dx⟫_ℝ + ⟪gy i, dy⟫_ℝ) xBar dx := fun i ↦ by
    have h1 := hasDirDerivAt_comp_prod
      (hy₀_bar.symm ▸ hasFDerivAt_prod_grad (hg i) xBar yBar) hdir_y₀
    simpa only [hy₀_bar, add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', toDual_apply_apply] using h1
  have hgi_le : ∀ i ∈ ACS(g, xBar, yBar), ⟪gx i, dx⟫_ℝ + ⟪gy i, dy⟫_ℝ ≤ 0 := fun i hi ↦ by
    refine le_of_tendsto (hgi_dir i) ?_
    filter_upwards [(tendsto_ray xBar dx).eventually (hU_open.mem_nhds hxBar_U),
      self_mem_nhdsWithin] with t htU (htp : 0 < t)
    simp only [smul_eq_mul, show g i (xBar, y₀ xBar) = 0 by rw [hy₀_bar]; exact hi, sub_zero]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr htp.le)
      ((mem_lowerConstraintSet_iff.mp (hy₀_sol _ htU).2.2.2.2.1.1) i)
  have hgj_eq : ∀ j : J, ⟪gx j.1, dx⟫_ℝ + ⟪gy j.1, dy⟫_ℝ = 0 := fun j ↦ by
    refine tendsto_nhds_unique ((hgi_dir j.1).comp ht_lim) (tendsto_const_nhds.congr fun r ↦ ?_)
    dsimp only [Function.comp_apply, tseq]
    have h1 := hJseq_y (φ r); rw [hφ_mem r] at h1
    have h2 := (hkktJ _ (hy₀_sol _ (hx_U (φ r))).2.1).2 j
    rw [(hy₀_sol _ (hx_U (φ r))).1, h1, h2, show g j.1 (xBar, y₀ xBar) = 0 by
      rw [hy₀_bar]; exact hJ_mem.1 j.2, sub_self, smul_zero]
  have hinner_eq : ∑ i : ι, lam i * ⟪gy i, dy⟫_ℝ = ∑ i : ι, lamJ i * ⟪gy i, dy⟫_ℝ := by
    have h1 := congrArg (fun u ↦ ⟪u, dy⟫_ℝ)
      ((eq_neg_of_add_eq_zero_right hlam.1.2.1).trans (eq_neg_of_add_eq_zero_right hlamJ.2.1).symm)
    simpa [sum_inner, real_inner_smul_left, gy] using h1
  have hlamJ_sum_zero : ∑ i : ι, lamJ i * (⟪gx i, dx⟫_ℝ + ⟪gy i, dy⟫_ℝ) = 0 :=
    sum_eq_zero fun i _ ↦ by
      by_cases hi : lamJ i = 0; · simp [hi]
      · rw [hgj_eq ⟨i, hlamJ_supp i hi⟩, mul_zero]
  have hterm_lam_np : ∀ i : ι, lam i * (⟪gx i, dx⟫_ℝ + ⟪gy i, dy⟫_ℝ) ≤ 0 := fun i ↦ by
    by_cases hi : lam i = 0; · simp [hi]
    · exact mul_nonpos_of_nonneg_of_nonpos (hlam.1.1 i)
        (hgi_le i ((mul_eq_zero.mp (hlam.1.2.2 i)).resolve_left hi))
  have hsum_lam_eq : ∑ i : ι, lam i * (⟪gx i, dx⟫_ℝ + ⟪gy i, dy⟫_ℝ) = 0 := by
    have hle : ∑ i : ι, lam i * (⟪gx i, dx⟫_ℝ + ⟪gy i, dy⟫_ℝ) ≤ 0 :=
      sum_nonpos fun i _ ↦ hterm_lam_np i
    have hmax : ∑ i : ι, lamJ i * ⟪gx i, dx⟫_ℝ ≤ ∑ i : ι, lam i * ⟪gx i, dx⟫_ℝ := hlam.2 lamJ hlamJ
    have h1 := hlamJ_sum_zero; simp only [mul_add, sum_add_distrib] at h1 hle ⊢
    linarith
  have hlam_max_eq : ∑ i : ι, lamJ i * ⟪gx i, dx⟫_ℝ = ∑ i : ι, lam i * ⟪gx i, dx⟫_ℝ := by
    have h1 := hsum_lam_eq; have h2 := hlamJ_sum_zero
    simp only [mul_add, sum_add_distrib] at h1 h2; linarith
  have hdy_in_K : dy ∈ criticalCone g xBar yBar lam dx :=
    ⟨fun i hi _ ↦ hgi_le i hi, fun i hpos ↦ by
      have hi0 : lam i * (⟪gx i, dx⟫_ℝ + ⟪gy i, dy⟫_ℝ) = 0 := by_contra fun hne ↦ by
        have hlt := sum_lt_sum (fun j _ ↦ hterm_lam_np j)
          ⟨i, mem_univ i, lt_of_le_of_ne (hterm_lam_np i) hne⟩
        simp only [Finset.sum_const_zero] at hlt; linarith
      exact (mul_eq_zero.mp hi0).resolve_left hpos.ne'⟩
  let Ψ : Euc(n) × E_y → E_y := fun p ↦
    F (p.1, y_J J p) + ∑ j : J, μ_J J p j • gradY(g j.1, p.1, y_J J p)
  let L_lamJ : Euc(n) × E_y → E_y := fun q ↦ F q + ∑ i : ι, lamJ i • gradY(g i, q.1, q.2)
  have hΨ_fd : HasFDerivAt Ψ
      ((fderiv ℝ L_lamJ (xBar, yBar)).comp
        ((ContinuousLinearMap.fst ℝ Euc(n) E_y).prod (fderiv ℝ (y_J J) (xBar, vBar))) +
        ∑ j : J, ((projCLM(J, j)).comp (fderiv ℝ (μ_J J) (xBar, vBar))).smulRight (gy j.1))
      (xBar, vBar) := by
    have hpair_fd := hasFDerivAt_fst.prodMk (hyJ_fd.fderiv ▸ hyJ_fd)
    have hF_c : HasFDerivAt (fun p : Euc(n) × E_y ↦ F (p.1, y_J J p))
        ((fderiv ℝ F (xBar, yBar)).comp
          ((ContinuousLinearMap.fst ℝ Euc(n) E_y).prod (fderiv ℝ (y_J J) (xBar, vBar))))
        (xBar, vBar) := by
      have hF_pt : HasFDerivAt F (fderiv ℝ F (xBar, yBar))
          ((xBar, vBar).1, y_J J (xBar, vBar)) := by
        dsimp only; rw [hyJ_bar]; exact (hF.differentiable one_ne_zero (xBar, yBar)).hasFDerivAt
      exact hF_pt.comp (xBar, vBar) hpair_fd
    have hS_c : HasFDerivAt (fun p : Euc(n) × E_y ↦
        ∑ j : J, μ_J J p j • gradY(g j.1, p.1, y_J J p))
        (∑ j : J, (lamJ j.1 • ((fderiv ℝ (fun q : Euc(n) × E_y ↦ gradY(g j.1, q.1, q.2))
            (xBar, yBar)).comp
            ((ContinuousLinearMap.fst ℝ Euc(n) E_y).prod (fderiv ℝ (y_J J) (xBar, vBar)))) +
          ((projCLM(J, j)).comp (fderiv ℝ (μ_J J) (xBar, vBar))).smulRight (gy j.1)))
        (xBar, vBar) := HasFDerivAt.fun_sum fun j _ ↦ by
      have hg_c : HasFDerivAt (fun q : Euc(n) × E_y ↦ gradY(g j.1, q.1, q.2))
          (fderiv ℝ (fun q : Euc(n) × E_y ↦ gradY(g j.1, q.1, q.2)) (xBar, yBar))
          (xBar, y_J J (xBar, vBar)) := by
        rw [hyJ_bar]; exact ((contDiff_grad_snd (hg j.1)).differentiable one_ne_zero
          (xBar, yBar)).hasFDerivAt
      have h1 := ((projCLM(J, j)).hasFDerivAt.comp (xBar, vBar) (hμJ_fd.fderiv ▸ hμJ_fd)).fun_smul
        (hg_c.comp (xBar, vBar) hpair_fd)
      simpa only [vBar, Function.comp_apply, proj_apply, hyJ_bar, hμJ_bar j] using h1
    have hsum_fd := hF_c.fun_add hS_c
    have hL_eq : fderiv ℝ L_lamJ (xBar, yBar) = fderiv ℝ F (xBar, yBar) +
        ∑ j : J, lamJ j.1 • fderiv ℝ (fun q : Euc(n) × E_y ↦ gradY(g j.1, q.1, q.2))
          (xBar, yBar) := by
      have hL_fd : HasFDerivAt L_lamJ (fderiv ℝ F (xBar, yBar) +
          ∑ i : ι, lamJ i • fderiv ℝ (fun q : Euc(n) × E_y ↦ gradY(g i, q.1, q.2)) (xBar, yBar))
          (xBar, yBar) :=
        (hF.differentiable one_ne_zero (xBar, yBar)).hasFDerivAt.fun_add
          (HasFDerivAt.fun_sum fun i _ ↦ ((contDiff_grad_snd (hg i)).differentiable one_ne_zero
            (xBar, yBar)).hasFDerivAt.const_smul (lamJ i))
      rw [hL_fd.fderiv]
      congr 1; exact (sum_subtype_eq_univ_of_support J lamJ _ hlamJ_supp).symm
    have hL_tot : fderiv ℝ F (xBar, yBar) ∘L
        (ContinuousLinearMap.fst ℝ Euc(n) E_y).prod (fderiv ℝ (y_J J) (xBar, vBar)) +
        ∑ j : J, (lamJ j.1 • ((fderiv ℝ (fun q : Euc(n) × E_y ↦ gradY(g j.1, q.1, q.2))
            (xBar, yBar)).comp
            ((ContinuousLinearMap.fst ℝ Euc(n) E_y).prod (fderiv ℝ (y_J J) (xBar, vBar)))) +
          ((projCLM(J, j)).comp (fderiv ℝ (μ_J J) (xBar, vBar))).smulRight (gy j.1)) =
        (fderiv ℝ L_lamJ (xBar, yBar)).comp
          ((ContinuousLinearMap.fst ℝ Euc(n) E_y).prod (fderiv ℝ (y_J J) (xBar, vBar))) +
        ∑ j : J, ((projCLM(J, j)).comp (fderiv ℝ (μ_J J) (xBar, vBar))).smulRight (gy j.1) := by
      apply ContinuousLinearMap.ext; intro p
      simp only [hL_eq, ContinuousLinearMap.comp_apply, coe_add, coe_sum, coe_smul,
        Pi.add_apply, Finset.sum_apply, Pi.smul_apply, ContinuousLinearMap.prod_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.smulRight_apply, proj_apply]
      rw [sum_add_distrib, add_assoc]
    rwa [hL_tot] at hsum_fd
  have hΨ_dir : HasDirDerivAt (fun x ↦ Ψ (x, v x))
      (fderiv ℝ L_lamJ (xBar, yBar) (dx, dy) + ∑ j : J, dμ j • gy j.1) xBar dx := by
    have h1 := hasDirDerivAt_comp_prod
      (show HasFDerivAt Ψ _ (xBar, v xBar) by rwa [hv_bar]) hdir_v
    simpa only [add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst', coe_sum, Finset.sum_apply,
      ContinuousLinearMap.smulRight_apply, proj_apply, ← hdy_yJ] using h1
  have hΨ_zero : fderiv ℝ L_lamJ (xBar, yBar) (dx, dy) + ∑ j : J, dμ j • gy j.1 = 0 := by
    refine tendsto_nhds_unique (hΨ_dir.comp ht_lim) (tendsto_const_nhds.congr fun r ↦ ?_)
    dsimp only [Function.comp_apply, tseq, Ψ]
    have hbar0 : F (xBar, y_J J (xBar, v xBar)) +
        ∑ j : J, μ_J J (xBar, v xBar) j • gradY(g j.1, xBar, y_J J (xBar, v xBar)) = 0 := by
      rw [hv_bar, hyJ_bar]; simp only [hμJ_bar]
      rw [sum_subtype_eq_univ_of_support J lamJ (fun i ↦ gradY(g i, xBar, yBar)) hlamJ_supp]
      exact hlamJ.2.1
    have hr0 : F (xBar + t0 (φ r) • dx, y_J J (xBar + t0 (φ r) • dx, v (xBar + t0 (φ r) • dx))) +
        ∑ j : J, μ_J J (xBar + t0 (φ r) • dx, v (xBar + t0 (φ r) • dx)) j •
          gradY(g j.1, xBar + t0 (φ r) • dx,
            y_J J (xBar + t0 (φ r) • dx, v (xBar + t0 (φ r) • dx))) = 0 := by
      have hH_eq := hJseq_H (φ r); rw [hφ_mem r] at hH_eq
      have hH0_r : F (xBar + t0 (φ r) • dx,
            y_J J (xBar + t0 (φ r) • dx, v (xBar + t0 (φ r) • dx))) +
          v (xBar + t0 (φ r) • dx) -
          y_J J (xBar + t0 (φ r) • dx, v (xBar + t0 (φ r) • dx)) = 0 :=
        hH_eq.symm.trans (hy₀_sol _ (hx_U (φ r))).2.2.1
      have hkkt_r := (hkktJ _ (hy₀_sol _ (hx_U (φ r))).2.1).1
      calc _ = (F (xBar + t0 (φ r) • dx, y_J J (xBar + t0 (φ r) • dx, v (xBar + t0 (φ r) • dx))) +
            v (xBar + t0 (φ r) • dx) - y_J J (xBar + t0 (φ r) • dx, v (xBar + t0 (φ r) • dx))) +
            (y_J J (xBar + t0 (φ r) • dx, v (xBar + t0 (φ r) • dx)) - v (xBar + t0 (φ r) • dx) +
            ∑ j : J, μ_J J (xBar + t0 (φ r) • dx, v (xBar + t0 (φ r) • dx)) j •
              gradY(g j.1, xBar + t0 (φ r) • dx,
                y_J J (xBar + t0 (φ r) • dx, v (xBar + t0 (φ r) • dx)))) := by abel
        _ = 0 := by rw [hH0_r, hkkt_r, add_zero]
    rw [hbar0, hr0, sub_self, smul_zero]
  have havi_sol : IsLinearizedAVISol F g xBar yBar lam dx dy := ⟨hdy_in_K, fun w hw ↦ by
    have hw_le_all : ∀ i ∈ ACS(g, xBar, yBar), ⟪gx i, dx⟫_ℝ + ⟪gy i, w⟫_ℝ ≤ 0 := fun i hi ↦ by
      by_cases h0 : lam i = 0; · exact hw.1 i hi h0
      · exact le_of_eq (hw.2 i (lt_of_le_of_ne (hlam.1.1 i) (Ne.symm h0)))
    have hw_lamJ_eq : ∀ i : ι, 0 < lamJ i → ⟪gx i, dx⟫_ℝ + ⟪gy i, w⟫_ℝ = 0 := fun i hpos ↦ by
      have hnp : ∀ j : ι, lamJ j * (⟪gx j, dx⟫_ℝ + ⟪gy j, w⟫_ℝ) ≤ 0 := fun j ↦ by
        by_cases hj : lamJ j = 0; · simp [hj]
        · exact mul_nonpos_of_nonneg_of_nonpos (hlamJ.1 j)
            (hw_le_all j ((mul_eq_zero.mp (hlamJ.2.2 j)).resolve_left hj))
      have hsum_w0 : ∑ j : ι, lamJ j * (⟪gx j, dx⟫_ℝ + ⟪gy j, w⟫_ℝ) = 0 := by
        have hin : ∑ j : ι, lamJ j * ⟪gy j, w⟫_ℝ = ∑ j : ι, lam j * ⟪gy j, w⟫_ℝ := by
          have h1 := congrArg (fun u ↦ ⟪u, w⟫_ℝ)
            ((eq_neg_of_add_eq_zero_right hlamJ.2.1).trans
              (eq_neg_of_add_eq_zero_right hlam.1.2.1).symm)
          simpa [sum_inner, real_inner_smul_left, gy] using h1
        have hlam_w0 : ∑ j : ι, lam j * (⟪gx j, dx⟫_ℝ + ⟪gy j, w⟫_ℝ) = 0 :=
          sum_eq_zero fun j _ ↦ by
            by_cases hj : lam j = 0; · simp [hj]
            · rw [hw.2 j (lt_of_le_of_ne (hlam.1.1 j) (Ne.symm hj)), mul_zero]
        simp only [mul_add, sum_add_distrib] at hlam_w0 ⊢; rw [hlam_max_eq, hin]; exact hlam_w0
      have hi0 : lamJ i * (⟪gx i, dx⟫_ℝ + ⟪gy i, w⟫_ℝ) = 0 := by_contra fun hne ↦ by
        have hlt := sum_lt_sum (fun j _ ↦ hnp j) ⟨i, mem_univ i, lt_of_le_of_ne (hnp i) hne⟩
        simp only [Finset.sum_const_zero] at hlt; linarith
      exact (mul_eq_zero.mp hi0).resolve_left hpos.ne'
    let L_lam : Euc(n) × E_y → E_y := fun q ↦ F q + ∑ i : ι, lam i • gradY(g i, q.1, q.2)
    have hL_split : fderiv ℝ (fun u ↦ L_lam (u, yBar)) xBar dx +
        fderiv ℝ (fun z ↦ L_lam (xBar, z)) yBar dy = fderiv ℝ L_lam (xBar, yBar) (dx, dy) := by
      have hfd : HasFDerivAt L_lam (fderiv ℝ L_lam (xBar, yBar)) (xBar, yBar) :=
        ((hF.differentiable one_ne_zero (xBar, yBar)).add (DifferentiableAt.fun_sum fun i _ ↦
          ((contDiff_grad_snd (hg i)).differentiable one_ne_zero (xBar, yBar)).const_smul
            (lam i))).hasFDerivAt
      have h1 := hfd.comp xBar
        (show HasFDerivAt (fun u ↦ (u, yBar)) ((idL Euc(n)).prod 0) xBar from
          (hasFDerivAt_id xBar).prodMk (hasFDerivAt_const yBar xBar))
      have h2 := hfd.comp yBar
        (show HasFDerivAt (fun z ↦ (xBar, z)) ((0 : E_y →L[ℝ] Euc(n)).prod (idL E_y)) yBar from
          (hasFDerivAt_const xBar yBar).prodMk (hasFDerivAt_id yBar))
      change fderiv ℝ (L_lam ∘ fun u ↦ (u, yBar)) xBar dx +
        fderiv ℝ (L_lam ∘ fun z ↦ (xBar, z)) yBar dy = _
      rw [h1.fderiv, h2.fderiv]
      change fderiv ℝ L_lam (xBar, yBar) (dx, 0) + fderiv ℝ L_lam (xBar, yBar) (0, dy) = _
      rw [← map_add]; congr 1; ext <;> simp
    have hdiff_crcq : ⟪fderiv ℝ L_lam (xBar, yBar) (dx, dy) -
        fderiv ℝ L_lamJ (xBar, yBar) (dx, dy), w - dy⟫_ℝ = 0 := by
      have hfd_eq : ∀ μ : ι → ℝ,
          fderiv ℝ (fun q : Euc(n) × E_y ↦ F q + ∑ i : ι, μ i • gradY(g i, q.1, q.2))
            (xBar, yBar) (dx, dy) = fderiv ℝ F (xBar, yBar) (dx, dy) +
            ∑ i : ι, μ i • fderiv ℝ (fun p : Euc(n) × E_y ↦ gradY(g i, p.1, p.2))
              (xBar, yBar) (dx, dy) := fun μ ↦ by
        have hfdμ : HasFDerivAt
            (fun q : Euc(n) × E_y ↦ F q + ∑ i : ι, μ i • gradY(g i, q.1, q.2))
            (fderiv ℝ F (xBar, yBar) +
              ∑ i : ι, μ i • fderiv ℝ (fun p : Euc(n) × E_y ↦ gradY(g i, p.1, p.2)) (xBar, yBar))
            (xBar, yBar) :=
          (hF.differentiable one_ne_zero (xBar, yBar)).hasFDerivAt.fun_add
            (HasFDerivAt.fun_sum fun i _ ↦ ((contDiff_grad_snd (hg i)).differentiable
              one_ne_zero (xBar, yBar)).hasFDerivAt.const_smul (μ i))
        rw [hfdμ.fderiv]
        simp only [coe_add, coe_sum, coe_smul, Pi.add_apply, Finset.sum_apply, Pi.smul_apply]
      rw [show fderiv ℝ L_lam (xBar, yBar) (dx, dy) - fderiv ℝ L_lamJ (xBar, yBar) (dx, dy) =
        ∑ i : ι, (lam i - lamJ i) • fderiv ℝ (fun p : Euc(n) × E_y ↦ gradY(g i, p.1, p.2))
          (xBar, yBar) (dx, dy) by
        rw [hfd_eq lam, hfd_eq lamJ, add_sub_add_left_eq_sub, ← sum_sub_distrib]
        exact sum_congr rfl fun i _ ↦ by rw [← sub_smul]]
      refine inner_sub_lagrangian_fderiv_eq_zero_of_crcq hg hCRCQ hlam.1 hlamJ (dx, dy) (w - dy)
        fun j hj ↦ ?_
      rw [inner_sub_right]
      rcases hj with h1 | h2
      · have hp := lt_of_le_of_ne (hlam.1.1 j) (Ne.symm h1); linarith [hw.2 j hp, hdy_in_K.2 j hp]
      · have hp := lt_of_le_of_ne (hlamJ.1 j) (Ne.symm h2)
        linarith [hw_lamJ_eq j hp, hgj_eq ⟨j, hlamJ_supp j h2⟩]
    change 0 ≤ ⟪fderiv ℝ (fun u ↦ L_lam (u, yBar)) xBar dx +
      fderiv ℝ (fun z ↦ L_lam (xBar, z)) yBar dy, w - dy⟫_ℝ
    rw [hL_split, show ⟪fderiv ℝ L_lam (xBar, yBar) (dx, dy), w - dy⟫_ℝ =
      ⟪fderiv ℝ L_lamJ (xBar, yBar) (dx, dy), w - dy⟫_ℝ by
        have := hdiff_crcq; rw [inner_sub_left] at this; linarith]
    rw [eq_neg_of_add_eq_zero_left hΨ_zero, inner_neg_left, sum_inner, neg_nonneg]
    refine sum_nonpos fun j _ ↦ ?_
    rw [real_inner_smul_left, inner_sub_right]
    by_cases hlj : lamJ j.1 = 0
    · have hdμ_nn : 0 ≤ dμ j := ge_of_tendsto
        (((projCLM(J, j)).continuous.continuousAt.tendsto.comp hdμ_dir).comp ht_lim)
        (Eventually.of_forall fun r ↦ by
          have hnn := hJseq_nn (φ r); rw [hφ_mem r] at hnn
          dsimp only [Function.comp_apply, proj_apply, tseq]
          simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, hv_bar, hμJ_bar j, hlj, sub_zero]
          exact mul_nonneg (inv_nonneg.mpr (ht_pos r).le) (hnn j))
      exact mul_nonpos_of_nonneg_of_nonpos hdμ_nn
        (by linarith [hw_le_all j.1 (hJ_mem.1 j.2), hgj_eq j])
    · have hp := lt_of_le_of_ne (hlamJ.1 j.1) (Ne.symm hlj)
      rw [show ⟪gy j.1, w⟫_ℝ - ⟪gy j.1, dy⟫_ℝ = 0 by linarith [hw_lamJ_eq j.1 hp, hgj_eq j],
        mul_zero]⟩
  exact ⟨hdir_y, havi_sol, fun hlam_ext dy' hdy' ↦
    linearizedAVI_unique_of_extreme_multiplier hg hconv hF hSCOC hlam_ext hdy' havi_sol⟩

end Theorem1_11

end Papers.arxiv_2604_20988
