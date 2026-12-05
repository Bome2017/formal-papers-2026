module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philipp Bartmann, Matthias Keller, "The
   complex property of the boundary operator on simplicial complexes", arXiv:2605.21069,
   https://arxiv.org/abs/2605.21069v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_21069.ComplexProperty
public import Mathlib.Analysis.InnerProductSpace.LinearPMap

/-!
# Action of Hodge Laplacians on Simplicial Complexes

This module formalizes Section 5.1 of Bartmann and Keller, *The complex property of the boundary
operator on simplicial complexes* (`arXiv:2605.21069`):

- **Hodge quadratic forms (`HodgeFormLaplacian`)**: Any closed quadratic form
  `Qᴴ_D ⊆ Qᴴ ⊆ Qᴴ_N` determines a self-adjoint operator `Δᴴ` on `D(Δᴴ) ⊆ D(Qᴴ)` acting
  pointwise as `(δ + ∂)²` (`[BK, Theorem 3.4]`).
- **Remark 5.2 (`[BK, Proposition 3.18]`)**: Characterization of `∂ δ C_c(Σ) ⊆ ℓ²(Σ, m)` in
  terms of summability of `∂ δ 1_τ`, and the resulting domain inclusion `ℓ² ⊆ D(∂ δ)`
  (`mem_boundaryDom_coboundary_of_l2`).
- **Theorem 5.1 (`hodgeLaplacian_apply_eq_anticommutator`)**: Assume that for all `ρ ∈ Σ`, all
  connected components of the link graph `b_ρ` are recurrent, and `∂ δ C_c(Σ) ⊆ ℓ²`. Then on
  `D(Δᴴ)`, `Δᴴ = ∂ δ + δ ∂`.

## Main declarations

- `Papers.arxiv_2605_21069.HodgeFormLaplacian`,
  `Papers.arxiv_2605_21069.HodgeFormLaplacian.apply_eq_dirac_sq`.
- `Papers.arxiv_2605_21069.BoundaryCoboundaryFinsuppL2`,
  `Papers.arxiv_2605_21069.boundaryCoboundaryFinsuppL2_iff_summable_weight_ratio`,
  `Papers.arxiv_2605_21069.mem_boundaryDom_coboundary_of_l2`.
- `Papers.arxiv_2605_21069.hodgeLaplacian_apply_eq_anticommutator` (Theorem 5.1).

## Source correspondence

- `Recurrence_26_05_19.tex`, Section 5.1 (lines 343–364), Theorem 5.1 and Remark 5.2.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory Topology
open scoped ENNReal InnerProductSpace ComplexConjugate LinearPMap

namespace Papers.arxiv_2605_21069

open scoped Papers.arxiv_2605_21069

section Helpers

variable {X : Type*} {K : PreAbstractSimplicialComplex X}
  (W : WeightedSimplicialComplex K) (δ : CoboundaryOperator W)

private theorem apply_finsupp_single (τ σ : W.Simplex) :
    δ.toLinearMap (Finsupp.single τ (1 : ℂ)) σ = (δ.sign τ σ : ℂ) := by
  classical
  have hfn : (Finsupp.single τ (1 : ℂ) : W.Simplex → ℂ) = Pi.single τ (1 : ℂ) := by
    ext ρ
    simp [Finsupp.single_apply, Pi.single_apply, eq_comm]
  rw [hfn, CoboundaryOperator.apply_single]

private theorem abs_sign_of_isFace {τ σ : W.Simplex} (hf : IsFace τ.1 σ.1) :
    |δ.sign τ σ| = 1 := by
  rcases δ.sign_mem τ σ with h1 | h0 | h2
  · rw [h1]; norm_num
  · exact absurd h0 ((δ.sign_ne_zero_iff τ σ).mpr hf)
  · rw [h2, abs_one]

private noncomputable def basisVec (ρ : W.Simplex) : L2Form W :=
  finsuppToL2 W (Finsupp.single ρ 1)

private theorem basisVec_apply [DecidableEq W.Simplex] (ρ τ : W.Simplex) :
    (basisVec W ρ : W.Simplex → ℂ) τ = if ρ = τ then 1 else 0 := by
  change (finsuppToL2 W (Finsupp.single ρ 1) : W.Simplex → ℂ) τ = _
  rw [finsuppToL2_apply, Finsupp.single_apply]

private theorem inner_basisVec_left (ρ : W.Simplex) (g : L2Form W) :
    ⟪basisVec W ρ, g⟫_ℂ = (W.weight ρ.1 : ℂ) * (g : W.Simplex → ℂ) ρ := by
  classical
  rw [inner_l2Form_eq_tsum, tsum_eq_single ρ]
  · simp [basisVec_apply]
  · intro τ hτ
    simp [basisVec_apply, Ne.symm hτ]

private theorem inner_left_basisVec (g : L2Form W) (ρ : W.Simplex) :
    ⟪g, basisVec W ρ⟫_ℂ = (W.weight ρ.1 : ℂ) * starRingEnd ℂ ((g : W.Simplex → ℂ) ρ) := by
  rw [← inner_conj_symm, inner_basisVec_left, map_mul, Complex.conj_ofReal]

private theorem inner_deltaN_basisVec (f : L2Form W) (ρ : W.Simplex) :
    ⟪f, deltaN W δ ⟨basisVec W ρ, finsupp_mem_domPlusN W δ _⟩⟫_ℂ =
      (W.weight ρ.1 : ℂ) * starRingEnd ℂ (boundary W δ (f : W.Simplex → ℂ) ρ) := by
  classical
  have hstokes := stokes_theorem W δ (l2Form_mem_boundaryDom W f) (Finsupp.single ρ 1)
  have hstokes_conj := congrArg (starRingEnd ℂ) hstokes
  have hlhs : starRingEnd ℂ (∑' τ : W.Simplex,
      (W.weight τ.1 : ℂ) * boundary W δ (f : W.Simplex → ℂ) τ *
        (Finsupp.single ρ (1 : ℂ)) τ) =
      (W.weight ρ.1 : ℂ) * starRingEnd ℂ (boundary W δ (f : W.Simplex → ℂ) ρ) := by
    rw [tsum_eq_single ρ]
    · simp [Complex.conj_ofReal]
    · intro τ hτ
      simp [Finsupp.single_eq_of_ne hτ]
  have hrhs : starRingEnd ℂ (∑' σ : W.Simplex,
      (W.weight σ.1 : ℂ) * (f : W.Simplex → ℂ) σ *
        δ.toLinearMap (Finsupp.single ρ (1 : ℂ)) σ) =
      ⟪f, deltaN W δ ⟨basisVec W ρ, finsupp_mem_domPlusN W δ _⟩⟫_ℂ := by
    rw [inner_l2Form_eq_tsum, Complex.conj_tsum]
    refine tsum_congr fun σ ↦ ?_
    have hδ_apply :
        ((deltaN W δ ⟨basisVec W ρ, finsupp_mem_domPlusN W δ _⟩ : L2Form W) : W.Simplex → ℂ) σ =
          δ.toLinearMap (Finsupp.single ρ (1 : ℂ)) σ := by
      have hs := (energyPlus_lt_top_iff W δ _).mp
        (finsupp_mem_domPlusN W δ (Finsupp.single ρ (1 : ℂ)))
      change toL2Form W (δ.toLinearMap ((finsuppToL2 W (Finsupp.single ρ 1) :
        L2Form W) : W.Simplex → ℂ)) hs σ = _
      rw [toL2Form_apply]
      have hfn : ((finsuppToL2 W (Finsupp.single ρ 1) : L2Form W) : W.Simplex → ℂ) =
          (Finsupp.single ρ (1 : ℂ) : W.Simplex → ℂ) :=
        funext (finsuppToL2_apply W _)
      rw [hfn]
    rw [hδ_apply, map_mul, map_mul, Complex.conj_ofReal]
    have hreal : starRingEnd ℂ (δ.toLinearMap (Finsupp.single ρ (1 : ℂ)) σ) =
        δ.toLinearMap (Finsupp.single ρ (1 : ℂ)) σ := by
      rw [δ.apply_eq_tsum, Complex.conj_tsum]
      refine tsum_congr fun τ ↦ ?_
      by_cases hτρ : τ = ρ
      · subst hτρ; simp [Complex.conj_ofReal]
      · simp [Finsupp.single_eq_of_ne hτρ]
    rw [hreal]
  exact hrhs.symm.trans (hstokes_conj.symm.trans hlhs)

private theorem inner_boundaryN_basisVec (f : L2Form W) (ρ : W.Simplex) :
    ⟪f, boundaryN W δ ⟨basisVec W ρ, finsupp_mem_domMinusN W δ _⟩⟫_ℂ =
      (W.weight ρ.1 : ℂ) * starRingEnd ℂ (δ.toLinearMap (f : W.Simplex → ℂ) ρ) := by
  classical
  rw [inner_l2Form_eq_tsum]
  have hb_apply :
      ((boundaryN W δ ⟨basisVec W ρ, finsupp_mem_domMinusN W δ _⟩ : L2Form W) :
        W.Simplex → ℂ) =
        boundary W δ (Finsupp.single ρ (1 : ℂ)) := by
    ext τ
    have hs := (energyMinus_lt_top_iff W δ _).mp
      (finsupp_mem_domMinusN W δ (Finsupp.single ρ (1 : ℂ)))
    dsimp [basisVec]
    change toL2Form W (boundary W δ ((finsuppToL2 W (Finsupp.single ρ 1) :
      L2Form W) : W.Simplex → ℂ)) hs τ = _
    rw [toL2Form_apply]
    have hfn : ((finsuppToL2 W (Finsupp.single ρ 1) : L2Form W) : W.Simplex → ℂ) =
        (Finsupp.single ρ (1 : ℂ) : W.Simplex → ℂ) :=
      funext (finsuppToL2_apply W _)
    rw [hfn]
  rw [hb_apply]
  have hterm : ∀ τ : W.Simplex,
      (W.weight τ.1 : ℂ) * starRingEnd ℂ ((f : W.Simplex → ℂ) τ) *
        boundary W δ (Finsupp.single ρ (1 : ℂ)) τ =
      (W.weight ρ.1 : ℂ) * (δ.sign τ ρ : ℂ) * starRingEnd ℂ ((f : W.Simplex → ℂ) τ) := by
    intro τ
    have hbτ : boundary W δ (Finsupp.single ρ (1 : ℂ)) τ =
        ((W.weight τ.1 : ℂ))⁻¹ * ((W.weight ρ.1 : ℂ) * (δ.sign τ ρ : ℂ)) := by
      rw [boundary_def]
      congr 1
      rw [tsum_eq_single ρ]
      · simp
      · intro σ hσ
        simp [Finsupp.single_eq_of_ne hσ]
    rw [hbτ]
    have hwτ : (W.weight τ.1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (W.weight_ne_zero τ)
    calc
      (W.weight τ.1 : ℂ) * starRingEnd ℂ ((f : W.Simplex → ℂ) τ) *
          (((W.weight τ.1 : ℂ))⁻¹ * ((W.weight ρ.1 : ℂ) * (δ.sign τ ρ : ℂ)))
        = ((W.weight τ.1 : ℂ) * ((W.weight τ.1 : ℂ))⁻¹) *
            ((W.weight ρ.1 : ℂ) * (δ.sign τ ρ : ℂ) * starRingEnd ℂ ((f : W.Simplex → ℂ) τ)) := by
          ring
      _ = (W.weight ρ.1 : ℂ) * (δ.sign τ ρ : ℂ) * starRingEnd ℂ ((f : W.Simplex → ℂ) τ) := by
          rw [mul_inv_cancel₀ hwτ, one_mul]
  simp_rw [hterm]
  rw [δ.apply_eq_tsum, Complex.conj_tsum, ← tsum_mul_left]
  refine tsum_congr fun τ ↦ ?_
  rw [map_mul, Complex.conj_ofReal]
  ring

end Helpers

/-! ### Section 5.1: Action of Hodge Laplacians (Theorem 5.1 & Remark 5.2) -/

section HodgeLaplacianAction

variable {X : Type*} {K : PreAbstractSimplicialComplex X}
  (W : WeightedSimplicialComplex K) (δ : CoboundaryOperator W)

/-- A Hodge Laplacian `Δᴴ` associated to a closed quadratic form `Qᴴ_D ⊆ Qᴴ ⊆ Qᴴ_N`
(Section 5.1 of Bartmann–Keller): `formDom` lies between `domHodgeD W δ` and `domHodgeN W δ`, and
`op` represents `Qᴴ(ω, η) = ⟪op ω, η⟫` on `op.domain ≤ formDom`. -/
structure HodgeFormLaplacian where
  /-- Intermediate form domain `D(Qᴴ)` with `D(Qᴴ_D) ⊆ D(Qᴴ) ⊆ D(Qᴴ_N)`. -/
  formDom : Submodule ℂ (L2Form W)
  /-- `D(Qᴴ_D) ⊆ D(Qᴴ)`. -/
  domHodgeD_le : domHodgeD W δ ≤ formDom
  /-- `D(Qᴴ) ⊆ D(Qᴴ_N)`. -/
  le_domHodgeN : formDom ≤ domHodgeN W δ
  /-- Associated self-adjoint Hodge Laplacian `Δᴴ : D(Δᴴ) ⊆ ℓ² → ℓ²`. -/
  op : L2Form W →ₗ.[ℂ] L2Form W
  /-- `D(Δᴴ) ⊆ D(Qᴴ)`. -/
  op_domain_le : op.domain ≤ formDom
  /-- Form representation `Qᴴ(ω, η) = ⟪Δᴴ ω, η⟫` for all `ω ∈ D(Δᴴ)` and `η ∈ D(Qᴴ)`. -/
  form_eq_inner : ∀ (ω : op.domain) (η : formDom),
    ⟪diracN W δ ⟨ω.1, le_domHodgeN (op_domain_le ω.2)⟩,
      diracN W δ ⟨η.1, le_domHodgeN η.2⟩⟫_ℂ = ⟪op ω, η.1⟫_ℂ

/-- `[BK, Theorem 3.4]`: on `D(Δᴴ)`, the Hodge Laplacian acts pointwise as `(δ + ∂)²`. -/
theorem HodgeFormLaplacian.apply_eq_dirac_sq (H : HodgeFormLaplacian W δ)
    (ω : H.op.domain) (ρ : W.Simplex) :
    (H.op ω : W.Simplex → ℂ) ρ =
      δ.toLinearMap
        (δ.toLinearMap (ω.1 : W.Simplex → ℂ) + boundary W δ (ω.1 : W.Simplex → ℂ)) ρ +
      boundary W δ
        (δ.toLinearMap (ω.1 : W.Simplex → ℂ) + boundary W δ (ω.1 : W.Simplex → ℂ)) ρ := by
  classical
  let e_ρ : H.formDom := ⟨basisVec W ρ, H.domHodgeD_le (finsupp_mem_domHodgeD W δ _)⟩
  have hinner := congrArg (starRingEnd ℂ) (H.form_eq_inner ω e_ρ)
  have hrhs : starRingEnd ℂ ⟪H.op ω, e_ρ.1⟫_ℂ =
      (W.weight ρ.1 : ℂ) * (H.op ω : W.Simplex → ℂ) ρ := by
    rw [inner_left_basisVec, map_mul, Complex.conj_ofReal, starRingEnd_self_apply]
  let Dω : L2Form W := diracN W δ ⟨ω.1, H.le_domHodgeN (H.op_domain_le ω.2)⟩
  have hDω_fn : (Dω : W.Simplex → ℂ) =
      δ.toLinearMap (ω.1 : W.Simplex → ℂ) + boundary W δ (ω.1 : W.Simplex → ℂ) := by
    ext τ
    have hs := (energyHodge_lt_top_iff W δ _).mp (H.le_domHodgeN (H.op_domain_le ω.2))
    change toL2Form W (δ.toLinearMap (ω.1 : W.Simplex → ℂ) +
      boundary W δ (ω.1 : W.Simplex → ℂ)) hs τ = _
    rw [toL2Form_apply]
  have hDe_fn :
      ((diracN W δ ⟨e_ρ.1, H.le_domHodgeN e_ρ.2⟩ : L2Form W) : W.Simplex → ℂ) =
        ((deltaN W δ ⟨basisVec W ρ, finsupp_mem_domPlusN W δ _⟩ : L2Form W) : W.Simplex → ℂ) +
        ((boundaryN W δ ⟨basisVec W ρ, finsupp_mem_domMinusN W δ _⟩ : L2Form W) :
          W.Simplex → ℂ) := by
    ext τ
    have hsH := (energyHodge_lt_top_iff W δ _).mp (H.le_domHodgeN e_ρ.2)
    have hsP := (energyPlus_lt_top_iff W δ _).mp (finsupp_mem_domPlusN W δ (Finsupp.single ρ 1))
    have hsM := (energyMinus_lt_top_iff W δ _).mp (finsupp_mem_domMinusN W δ (Finsupp.single ρ 1))
    change toL2Form W (δ.toLinearMap (e_ρ.1 : W.Simplex → ℂ) +
      boundary W δ (e_ρ.1 : W.Simplex → ℂ)) hsH τ =
      (toL2Form W (δ.toLinearMap ((finsuppToL2 W (Finsupp.single ρ 1) :
        L2Form W) : W.Simplex → ℂ)) hsP τ +
       toL2Form W (boundary W δ ((finsuppToL2 W (Finsupp.single ρ 1) :
        L2Form W) : W.Simplex → ℂ)) hsM τ)
    rw [toL2Form_apply, toL2Form_apply, toL2Form_apply, Pi.add_apply]
    rfl
  have hDe_eq : diracN W δ ⟨e_ρ.1, H.le_domHodgeN e_ρ.2⟩ =
      deltaN W δ ⟨basisVec W ρ, finsupp_mem_domPlusN W δ _⟩ +
      boundaryN W δ ⟨basisVec W ρ, finsupp_mem_domMinusN W δ _⟩ := by
    rw [lpForm_ext_iff]
    intro τ
    rw [lpForm_add_apply]
    exact congrFun hDe_fn τ
  have hlhs : starRingEnd ℂ ⟪Dω, diracN W δ ⟨e_ρ.1, H.le_domHodgeN e_ρ.2⟩⟫_ℂ =
      (W.weight ρ.1 : ℂ) *
        (δ.toLinearMap
          (δ.toLinearMap (ω.1 : W.Simplex → ℂ) + boundary W δ (ω.1 : W.Simplex → ℂ)) ρ +
        boundary W δ
          (δ.toLinearMap (ω.1 : W.Simplex → ℂ) + boundary W δ (ω.1 : W.Simplex → ℂ)) ρ) := by
    rw [hDe_eq, inner_add_right, map_add, inner_deltaN_basisVec, inner_boundaryN_basisVec,
      map_mul, map_mul, Complex.conj_ofReal, starRingEnd_self_apply, starRingEnd_self_apply,
      hDω_fn]
    ring
  have heq : (W.weight ρ.1 : ℂ) * (H.op ω : W.Simplex → ℂ) ρ =
      (W.weight ρ.1 : ℂ) *
        (δ.toLinearMap
          (δ.toLinearMap (ω.1 : W.Simplex → ℂ) + boundary W δ (ω.1 : W.Simplex → ℂ)) ρ +
        boundary W δ
          (δ.toLinearMap (ω.1 : W.Simplex → ℂ) + boundary W δ (ω.1 : W.Simplex → ℂ)) ρ) :=
    hrhs.symm.trans (hinner.symm.trans hlhs)
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (W.weight_ne_zero ρ)) heq

/-- The condition `∂ δ C_c(Σ) ⊆ ℓ²(Σ, m)` from Theorem 5.1 of Bartmann–Keller. -/
def BoundaryCoboundaryFinsuppL2 : Prop :=
  ∀ φ : W.Simplex →₀ ℂ,
    Summable (fun τ : W.Simplex ↦
      W.weight τ.1 * ‖boundary W δ (δ.toLinearMap (φ : W.Simplex → ℂ)) τ‖ ^ 2)

/-- Remark 5.2 (`[BK, Proposition 3.18]`): `∂ δ C_c(Σ) ⊆ ℓ²` holds if and only if for every
`τ ∈ Σ`, `∑_{σ ≻ τ} ∑_{τ' ≺ σ, τ' ≠ τ} m(σ)² / m(τ') < ∞`. -/
theorem boundaryCoboundaryFinsuppL2_iff_summable_weight_ratio [DecidableEq W.Simplex] :
    BoundaryCoboundaryFinsuppL2 W δ ↔
      ∀ τ : W.Simplex,
        Summable (fun τ' : W.Simplex ↦
          if τ' = τ then 0 else
            W.weight τ'.1 *
              ‖boundary W δ (δ.toLinearMap (Finsupp.single τ (1 : ℂ))) τ'‖ ^ 2) := by
  constructor
  · intro h τ
    have hs := h (Finsupp.single τ 1)
    refine Summable.of_nonneg_of_le (fun τ' ↦ by
      split_ifs
      · exact le_rfl
      · have := (W.weight_pos_simplex τ').le; positivity) (fun τ' ↦ ?_) hs
    split_ifs
    · have := (W.weight_pos_simplex τ').le; positivity
    · exact le_rfl
  · intro h φ
    have hφ : (φ : W.Simplex → ℂ) = ∑ τ ∈ φ.support, (φ τ) • (Finsupp.single τ (1 : ℂ) :
        W.Simplex → ℂ) := by
      ext σ
      simp [Finset.sum_apply, Finsupp.single_apply]
    have hsingle : ∀ τ : W.Simplex,
        Summable (fun τ' : W.Simplex ↦
          W.weight τ'.1 * ‖boundary W δ (δ.toLinearMap (Finsupp.single τ (1 : ℂ))) τ'‖ ^ 2) := by
      intro τ
      have hsplit : (fun τ' : W.Simplex ↦
          W.weight τ'.1 * ‖boundary W δ (δ.toLinearMap (Finsupp.single τ (1 : ℂ))) τ'‖ ^ 2) =
          fun τ' ↦ (if τ' = τ then
              W.weight τ.1 * ‖boundary W δ (δ.toLinearMap (Finsupp.single τ (1 : ℂ))) τ‖ ^ 2
            else 0) +
            (if τ' = τ then 0 else
              W.weight τ'.1 *
                ‖boundary W δ (δ.toLinearMap (Finsupp.single τ (1 : ℂ))) τ'‖ ^ 2) := by
        ext τ'; split_ifs with hτ <;> simp [hτ]
      rw [hsplit]
      refine (summable_of_ne_finset_zero (s := {τ}) fun τ' hτ' ↦ ?_).add (h τ)
      simp [Finset.notMem_singleton.mp hτ']
    have hsingle_dom : ∀ τ : W.Simplex,
        δ.toLinearMap (Finsupp.single τ (1 : ℂ)) ∈ boundaryDom W := by
      intro τ ρ'
      refine Summable.of_nonneg_of_le
        (fun σ ↦ by
          split_ifs
          · have := (W.weight_pos_simplex σ).le; positivity
          · exact le_rfl)
        (fun σ ↦ ?_) ((W.summable_cofaces ρ').mul_left 1)
      split_ifs with hf
      · rw [apply_finsupp_single]
        have hsign : |δ.sign τ σ| ≤ 1 := by
          rcases δ.sign_mem τ σ with h1 | h0 | h2 <;> [rw [h1]; rw [h0]; rw [h2]] <;> norm_num
        simp only [Complex.norm_real, Real.norm_eq_abs]
        calc
          W.weight σ.1 * |δ.sign τ σ| ≤ W.weight σ.1 * 1 :=
            mul_le_mul_of_nonneg_left hsign (W.weight_pos_simplex σ).le
          _ = 1 * W.weight σ.1 := mul_comm _ _
      · simp
    have hlin : boundary W δ (δ.toLinearMap (φ : W.Simplex → ℂ)) =
        ∑ τ ∈ φ.support, (φ τ) •
          boundary W δ (δ.toLinearMap (Finsupp.single τ (1 : ℂ))) := by
      conv_lhs => rw [hφ, _root_.map_sum]
      ext ρ
      have hmap := map_sum (boundaryLinearMap W δ)
        (fun τ ↦ (⟨δ.toLinearMap ((φ τ) • (Finsupp.single τ (1 : ℂ) : W.Simplex → ℂ)),
          by rw [_root_.map_smul]; exact Submodule.smul_mem _ _ (hsingle_dom τ)⟩ :
            boundaryDom W)) φ.support
      have hpt := congrFun hmap ρ
      simp only [Finset.sum_apply] at hpt
      have hcoe : ((∑ x ∈ φ.support,
          (⟨δ.toLinearMap ((φ x) • (Finsupp.single x (1 : ℂ) : W.Simplex → ℂ)),
            by rw [_root_.map_smul]; exact Submodule.smul_mem _ _ (hsingle_dom x)⟩ :
              boundaryDom W)).1) =
          ∑ x ∈ φ.support, δ.toLinearMap ((φ x) • (Finsupp.single x (1 : ℂ) : W.Simplex → ℂ)) := by
        simp only [Submodule.coe_sum]
      rw [← hcoe]
      change (boundaryLinearMap W δ) (∑ x ∈ φ.support,
        (⟨δ.toLinearMap ((φ x) • (Finsupp.single x (1 : ℂ) : W.Simplex → ℂ)),
          by rw [_root_.map_smul]; exact Submodule.smul_mem _ _ (hsingle_dom x)⟩ :
            boundaryDom W)) ρ = _
      rw [hpt, Finset.sum_apply]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      have hsm := (boundaryLinearMap W δ).map_smul (φ c)
        (⟨δ.toLinearMap (Finsupp.single c (1 : ℂ)), hsingle_dom c⟩ : boundaryDom W)
      have hsub_eq : (⟨δ.toLinearMap ((φ c) • (Finsupp.single c (1 : ℂ) : W.Simplex → ℂ)),
          by rw [_root_.map_smul]; exact Submodule.smul_mem _ _ (hsingle_dom c)⟩ :
            boundaryDom W) =
          (φ c) • (⟨δ.toLinearMap (Finsupp.single c (1 : ℂ)), hsingle_dom c⟩ : boundaryDom W) :=
        Subtype.ext (_root_.map_smul _ _ _)
      rw [hsub_eq]
      exact congrFun hsm ρ
    rw [hlin]
    have hfin : Summable (fun τ' : W.Simplex ↦
        ∑ τ ∈ φ.support, ‖φ τ‖ ^ 2 * (W.weight τ'.1 *
          ‖boundary W δ (δ.toLinearMap (Finsupp.single τ (1 : ℂ))) τ'‖ ^ 2)) := by
      generalize φ.support = s
      induction s using Finset.induction with
      | empty => simp only [Finset.sum_empty, summable_zero]
      | insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        exact ((hsingle a).mul_left (‖φ a‖ ^ 2)).add ih
    refine Summable.of_nonneg_of_le
      (fun _ ↦ mul_nonneg (W.weight_pos_simplex _).le (sq_nonneg _))
      (fun τ' ↦ ?_) (hfin.mul_left (φ.support.card : ℝ))
    have hcs : ∀ (s : Finset W.Simplex) (a : W.Simplex → ℝ),
        (∑ τ ∈ s, a τ) ^ 2 ≤ (s.card : ℝ) * ∑ τ ∈ s, a τ ^ 2 := by
      intro s a
      induction s using Finset.induction with
      | empty => simp
      | insert x s hx ih =>
        rw [Finset.sum_insert hx, Finset.sum_insert hx, Finset.card_insert_of_notMem hx]
        push_cast
        have hdiff : 0 ≤ ∑ τ ∈ s, (a x - a τ) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
        have hexp : ∑ τ ∈ s, (a x - a τ) ^ 2 =
            (s.card : ℝ) * a x ^ 2 - 2 * a x * (∑ τ ∈ s, a τ) + ∑ τ ∈ s, a τ ^ 2 := by
          simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
            nsmul_eq_mul, Finset.mul_sum]
        nlinarith
    rw [Finset.sum_apply]
    calc
      W.weight τ'.1 * ‖∑ τ ∈ φ.support,
          ((φ τ) • boundary W δ (δ.toLinearMap (Finsupp.single τ (1 : ℂ)))) τ'‖ ^ 2 ≤
          W.weight τ'.1 * ((φ.support.card : ℝ) * ∑ τ ∈ φ.support,
            ‖((φ τ) • boundary W δ (δ.toLinearMap (Finsupp.single τ (1 : ℂ)))) τ'‖ ^ 2) :=
        mul_le_mul_of_nonneg_left
          ((pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans (hcs _ _))
          (W.weight_pos_simplex τ').le
      _ = (φ.support.card : ℝ) * ∑ τ ∈ φ.support,
            ‖φ τ‖ ^ 2 * (W.weight τ'.1 *
              ‖boundary W δ (δ.toLinearMap (Finsupp.single τ (1 : ℂ))) τ'‖ ^ 2) := by
        simp_rw [Finset.mul_sum, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow]
        refine Finset.sum_congr rfl fun τ _ ↦ by ring

/-- `[BK, Proposition 3.18 & Lemma 3.15(b)]`: if `∂ δ C_c(Σ) ⊆ ℓ²`, then `δ ω ∈ D(∂)` for every
`ω ∈ ℓ²(Σ, m)` (i.e., `ℓ² ⊆ D(∂ δ)`). -/
theorem mem_boundaryDom_coboundary_of_l2
    (hcc : BoundaryCoboundaryFinsuppL2 W δ) (ω : L2Form W) :
    δ.toLinearMap (ω : W.Simplex → ℂ) ∈ boundaryDom W := by
  classical
  intro ρ
  have hsingle_l2 : Summable (fun τ' : W.Simplex ↦
      W.weight τ'.1 * ‖boundary W δ (δ.toLinearMap (Finsupp.single ρ (1 : ℂ))) τ'‖ ^ 2) :=
    hcc (Finsupp.single ρ 1)
  have hpair_sum : Summable (fun τ' : W.Simplex ↦
      W.weight τ'.1 * ‖boundary W δ (δ.toLinearMap (Finsupp.single ρ (1 : ℂ))) τ'‖ *
        ‖(ω : W.Simplex → ℂ) τ'‖) := by
    refine Summable.of_nonneg_of_le (fun τ' ↦ by
      have := (W.weight_pos_simplex τ').le; positivity) (fun τ' ↦ ?_)
      ((hsingle_l2.mul_left (1 / 2)).add ((summable_l2Form W ω).mul_left (1 / 2)))
    have hw := (W.weight_pos_simplex τ').le
    have hsq : 0 ≤ (‖boundary W δ (δ.toLinearMap (Finsupp.single ρ (1 : ℂ))) τ'‖ -
        ‖(ω : W.Simplex → ℂ) τ'‖) ^ 2 := sq_nonneg _
    nlinarith
  have hsymm : ∀ τ' : W.Simplex,
      W.weight τ'.1 * ‖boundary W δ (δ.toLinearMap (Finsupp.single ρ (1 : ℂ))) τ'‖ =
      ∑' σ : W.Simplex,
        if IsFace ρ.1 σ.1 ∧ IsFace τ'.1 σ.1 then W.weight σ.1 else 0 := by
    intro τ'
    have hb_eq : (W.weight τ'.1 : ℂ) *
        boundary W δ (δ.toLinearMap (Finsupp.single ρ (1 : ℂ))) τ' =
        ∑' σ : W.Simplex,
          (W.weight σ.1 : ℂ) * (δ.sign τ' σ : ℂ) * (δ.sign ρ σ : ℂ) := by
      rw [weight_mul_boundary]
      refine tsum_congr fun σ ↦ ?_
      rw [apply_finsupp_single]
    by_cases hτ'ρ : τ' = ρ
    · subst hτ'ρ
      have hterm : ∀ σ : W.Simplex,
          (W.weight σ.1 : ℂ) * (δ.sign τ' σ : ℂ) * (δ.sign τ' σ : ℂ) =
            ((if IsFace τ'.1 σ.1 then W.weight σ.1 else 0 : ℝ) : ℂ) := by
        intro σ
        by_cases hf : IsFace τ'.1 σ.1
        · simp only [hf, ↓reduceIte]
          have h1 : δ.sign τ' σ * δ.sign τ' σ = 1 := by
            linarith [sq (δ.sign τ' σ), δ.sign_sq_of_isFace hf]
          calc
            (W.weight σ.1 : ℂ) * (δ.sign τ' σ : ℂ) * (δ.sign τ' σ : ℂ) =
                (W.weight σ.1 : ℂ) * ((δ.sign τ' σ * δ.sign τ' σ : ℝ) : ℂ) := by push_cast; ring
            _ = (W.weight σ.1 : ℂ) := by rw [h1, Complex.ofReal_one, mul_one]
        · simp [δ.sign_eq_zero_of_not_isFace hf, hf]
      simp_rw [hterm] at hb_eq
      rw [← Complex.ofReal_tsum] at hb_eq
      have hnorm := congrArg norm hb_eq
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (W.weight_pos_simplex τ'), Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (tsum_nonneg fun σ ↦ by
          split_ifs <;> [exact (W.weight_pos_simplex σ).le; rfl])] at hnorm
      rw [hnorm]
      refine tsum_congr fun σ ↦ ?_
      by_cases hf : IsFace τ'.1 σ.1 <;> simp [hf]
    · have hunique : ∀ σ₁ σ₂ : W.Simplex,
          (IsFace ρ.1 σ₁.1 ∧ IsFace τ'.1 σ₁.1) →
          (IsFace ρ.1 σ₂.1 ∧ IsFace τ'.1 σ₂.1) → σ₁ = σ₂ := by
        intro σ₁ σ₂ h1 h2
        have hne_set : τ'.1 ≠ ρ.1 := fun heq ↦ hτ'ρ (Subtype.ext heq)
        have h1_eq : ρ.1 ∪ τ'.1 = σ₁.1 := by
          refine Finset.eq_of_subset_of_card_le (Finset.union_subset h1.1.1 h1.2.1) ?_
          have hlt : ρ.1.card < (ρ.1 ∪ τ'.1).card := by
            refine Finset.card_lt_card ⟨Finset.subset_union_left, fun hsub ↦ hne_set ?_⟩
            exact Finset.eq_of_subset_of_card_le (Finset.subset_union_right.trans hsub)
              (by have := h1.1.2; have := h1.2.2; omega)
          have := h1.1.2; omega
        have h2_eq : ρ.1 ∪ τ'.1 = σ₂.1 := by
          refine Finset.eq_of_subset_of_card_le (Finset.union_subset h2.1.1 h2.2.1) ?_
          have hlt : ρ.1.card < (ρ.1 ∪ τ'.1).card := by
            refine Finset.card_lt_card ⟨Finset.subset_union_left, fun hsub ↦ hne_set ?_⟩
            exact Finset.eq_of_subset_of_card_le (Finset.subset_union_right.trans hsub)
              (by have := h2.1.2; have := h2.2.2; omega)
          have := h2.1.2; omega
        exact Subtype.ext (h1_eq.symm.trans h2_eq)
      by_cases hex : ∃ σ₀ : W.Simplex, IsFace ρ.1 σ₀.1 ∧ IsFace τ'.1 σ₀.1
      · obtain ⟨σ₀, hf1, hf2⟩ := hex
        rw [tsum_eq_single σ₀] at hb_eq
        · have hnorm := congrArg norm hb_eq
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos (W.weight_pos_simplex τ'), norm_mul, norm_mul, Complex.norm_real,
            Real.norm_eq_abs, abs_of_pos (W.weight_pos_simplex σ₀), Complex.norm_real,
            Real.norm_eq_abs, abs_sign_of_isFace W δ hf2, Complex.norm_real, Real.norm_eq_abs,
            abs_sign_of_isFace W δ hf1, mul_one, mul_one] at hnorm
          rw [hnorm, tsum_eq_single σ₀]
          · simp [hf1, hf2]
          · intro σ hσ
            have hnot : ¬ (IsFace ρ.1 σ.1 ∧ IsFace τ'.1 σ.1) :=
              fun h ↦ hσ (hunique σ σ₀ h ⟨hf1, hf2⟩)
            simp [hnot]
        · intro σ hσ
          have hnot : ¬ (IsFace ρ.1 σ.1 ∧ IsFace τ'.1 σ.1) :=
            fun h ↦ hσ (hunique σ σ₀ h ⟨hf1, hf2⟩)
          rcases not_and_or.mp hnot with h1 | h2
          · simp [δ.sign_eq_zero_of_not_isFace h1]
          · simp [δ.sign_eq_zero_of_not_isFace h2]
      · push Not at hex
        have hts0 : (∑' σ : W.Simplex,
            (W.weight σ.1 : ℂ) * (δ.sign τ' σ : ℂ) * (δ.sign ρ σ : ℂ)) = 0 := by
          have hzero : ∀ σ : W.Simplex,
              (W.weight σ.1 : ℂ) * (δ.sign τ' σ : ℂ) * (δ.sign ρ σ : ℂ) = 0 := by
            intro σ
            by_cases hf1 : IsFace ρ.1 σ.1
            · simp [δ.sign_eq_zero_of_not_isFace (hex σ hf1)]
            · simp [δ.sign_eq_zero_of_not_isFace hf1]
          simp_rw [hzero, tsum_zero]
        rw [hts0] at hb_eq
        have hnorm := congrArg norm hb_eq
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (W.weight_pos_simplex τ'), norm_zero] at hnorm
        rw [hnorm]
        have hzero2 : ∀ σ : W.Simplex,
            (if IsFace ρ.1 σ.1 ∧ IsFace τ'.1 σ.1 then W.weight σ.1 else 0) = 0 := by
          intro σ
          by_cases hf1 : IsFace ρ.1 σ.1
          · simp [hex σ hf1]
          · simp [hf1]
        simp_rw [hzero2, tsum_zero]
  have hprod_sum : Summable (fun p : W.Simplex × W.Simplex ↦
      if IsFace ρ.1 p.2.1 ∧ IsFace p.1.1 p.2.1 then
        W.weight p.2.1 * ‖(ω : W.Simplex → ℂ) p.1‖
      else 0) := by
    rw [summable_prod_of_nonneg (fun p ↦ by
      split_ifs
      · have := (W.weight_pos_simplex p.2).le; positivity
      · exact le_rfl)]
    constructor
    · intro τ'
      dsimp only
      refine Summable.of_nonneg_of_le (fun σ ↦ by
        split_ifs
        · have := (W.weight_pos_simplex σ).le; positivity
        · exact le_rfl) (fun σ ↦ ?_) ((W.summable_cofaces ρ).mul_right ‖(ω : W.Simplex → ℂ) τ'‖)
      by_cases h1 : IsFace ρ.1 σ.1
      · by_cases h2 : IsFace τ'.1 σ.1
        · simp only [h1, h2, and_self, ↓reduceIte, le_rfl]
        · simp only [h1, h2, and_false, ↓reduceIte]
          have := (W.weight_pos_simplex σ).le
          positivity
      · simp only [h1, false_and, ↓reduceIte, zero_mul, le_rfl]
    · refine hpair_sum.congr fun τ' ↦ ?_
      dsimp only
      rw [hsymm τ', ← tsum_mul_right]
      refine tsum_congr fun σ ↦ ?_
      split_ifs <;> ring
  have hprod_comm : Summable (fun p : W.Simplex × W.Simplex ↦
      if IsFace ρ.1 p.1.1 ∧ IsFace p.2.1 p.1.1 then
        W.weight p.1.1 * ‖(ω : W.Simplex → ℂ) p.2‖
      else 0) :=
    (Equiv.prodComm W.Simplex W.Simplex).summable_iff.mpr hprod_sum
  have hfst : Summable (fun σ : W.Simplex ↦ ∑' τ' : W.Simplex,
      if IsFace ρ.1 σ.1 ∧ IsFace τ'.1 σ.1 then
        W.weight σ.1 * ‖(ω : W.Simplex → ℂ) τ'‖
      else 0) :=
    ((summable_prod_of_nonneg (fun p ↦ by
      split_ifs
      · have := (W.weight_pos_simplex p.1).le; positivity
      · exact le_rfl)).mp hprod_comm).2
  refine Summable.of_nonneg_of_le (fun σ ↦ by
    split_ifs
    · have := (W.weight_pos_simplex σ).le; positivity
    · exact le_rfl) (fun σ ↦ ?_) hfst
  split_ifs with hf
  · rw [δ.apply_eq_sum_powerset]
    calc
      W.weight σ.1 * ‖∑ τ' ∈ σ.1.powerset.subtype (fun s ↦ s ∈ activeSimplices K W.weight),
          (δ.sign τ' σ : ℂ) * (ω : W.Simplex → ℂ) τ'‖ ≤
          W.weight σ.1 * ∑ τ' ∈ σ.1.powerset.subtype (fun s ↦ s ∈ activeSimplices K W.weight),
            ‖(δ.sign τ' σ : ℂ) * (ω : W.Simplex → ℂ) τ'‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (W.weight_pos_simplex σ).le
      _ ≤ ∑' τ' : W.Simplex,
            if IsFace ρ.1 σ.1 ∧ IsFace τ'.1 σ.1 then
              W.weight σ.1 * ‖(ω : W.Simplex → ℂ) τ'‖
            else 0 := by
        rw [tsum_eq_sum (s := σ.1.powerset.subtype (fun s ↦ s ∈ activeSimplices K W.weight))]
        · rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun τ' _ ↦ ?_
          by_cases hf2 : IsFace τ'.1 σ.1
          · simp only [hf, hf2, and_self, ↓reduceIte]
            have hsign : |δ.sign τ' σ| ≤ 1 := by
              rcases δ.sign_mem τ' σ with h1 | h0 | h2 <;> [rw [h1]; rw [h0]; rw [h2]] <;> norm_num
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            calc
              W.weight σ.1 * (|δ.sign τ' σ| * ‖(ω : W.Simplex → ℂ) τ'‖) ≤
                  W.weight σ.1 * (1 * ‖(ω : W.Simplex → ℂ) τ'‖) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_right hsign (norm_nonneg _))
                  (W.weight_pos_simplex σ).le
              _ = W.weight σ.1 * ‖(ω : W.Simplex → ℂ) τ'‖ := by ring
          · simp [δ.sign_eq_zero_of_not_isFace hf2, hf2]
        · intro τ' hτ'
          have hnot : ¬ IsFace τ'.1 σ.1 := fun hf2 ↦ hτ'
            (Finset.mem_subtype.mpr (Finset.mem_powerset.mpr hf2.1))
          simp [hnot]
  · exact tsum_nonneg fun τ' ↦ by
      split_ifs
      · have := (W.weight_pos_simplex σ).le; positivity
      · exact le_rfl

/-- **Theorem 5.1**: Let `Δᴴ` be the Hodge Laplacian associated to a closed quadratic form
`Qᴴ_D ⊆ Qᴴ ⊆ Qᴴ_N`. Assume that for all `ρ ∈ Σ`, all connected components of `b_ρ` are recurrent,
and `∂ δ C_c(Σ) ⊆ ℓ²`. Then on `D(Δᴴ)`, `Δᴴ = ∂ δ + δ ∂`. -/
theorem hodgeLaplacian_apply_eq_anticommutator [DecidableEq X]
    (hrec : ∀ (ρ : W.Simplex) (C : Set (LinkVertex W ρ)),
      (linkGraph W ρ).IsConnectedComponent C → (linkGraph W ρ).IsRecurrentComponent C)
    (hcc : BoundaryCoboundaryFinsuppL2 W δ)
    (H : HodgeFormLaplacian W δ) (ω : H.op.domain) :
    (H.op ω : W.Simplex → ℂ) =
      boundary W δ (δ.toLinearMap (ω.1 : W.Simplex → ℂ)) +
      δ.toLinearMap (boundary W δ (ω.1 : W.Simplex → ℂ)) := by
  have hsum_bd : δ.toLinearMap (ω.1 : W.Simplex → ℂ) +
      boundary W δ (ω.1 : W.Simplex → ℂ) ∈ boundaryDom W := by
    intro ρ
    have hs := (energyHodge_lt_top_iff W δ _).mp (H.le_domHodgeN (H.op_domain_le ω.2))
    exact l2Form_mem_boundaryDom W (toL2Form W _ hs) ρ |>.congr fun τ ↦ by
      simp [toL2Form_apply]
  have hδω_bd : δ.toLinearMap (ω.1 : W.Simplex → ℂ) ∈ boundaryDom W :=
    mem_boundaryDom_coboundary_of_l2 W δ hcc ω.1
  have hbω_bd : boundary W δ (ω.1 : W.Simplex → ℂ) ∈ boundaryDom W := by
    have heq : boundary W δ (ω.1 : W.Simplex → ℂ) =
        (δ.toLinearMap (ω.1 : W.Simplex → ℂ) + boundary W δ (ω.1 : W.Simplex → ℂ)) -
        δ.toLinearMap (ω.1 : W.Simplex → ℂ) := by ring
    rw [heq]
    exact sub_mem hsum_bd hδω_bd
  have hω_dd : (ω.1 : W.Simplex → ℂ) ∈ doubleBoundaryDom W δ :=
    ⟨l2Form_mem_boundaryDom W ω.1, hbω_bd⟩
  have hbb0 : boundary W δ (boundary W δ (ω.1 : W.Simplex → ℂ)) = 0 := by
    ext ρ
    exact (boundary_double_eq_zero_iff_link_recurrent W δ ρ).mpr (hrec ρ) ω.1 hω_dd
  have hdd0 : δ.toLinearMap (δ.toLinearMap (ω.1 : W.Simplex → ℂ)) = 0 :=
    δ.comp_eq_zero (ω.1 : W.Simplex → ℂ)
  have hblin : boundary W δ (δ.toLinearMap (ω.1 : W.Simplex → ℂ) +
      boundary W δ (ω.1 : W.Simplex → ℂ)) =
      boundary W δ (δ.toLinearMap (ω.1 : W.Simplex → ℂ)) +
      boundary W δ (boundary W δ (ω.1 : W.Simplex → ℂ)) :=
    (boundaryLinearMap W δ).map_add
      ⟨δ.toLinearMap (ω.1 : W.Simplex → ℂ), hδω_bd⟩
      ⟨boundary W δ (ω.1 : W.Simplex → ℂ), hbω_bd⟩
  ext ρ
  rw [H.apply_eq_dirac_sq W δ ω ρ, _root_.map_add, Pi.add_apply, hblin, Pi.add_apply,
    hdd0, hbb0]
  simp only [Pi.zero_apply, Pi.add_apply]
  ring

end HodgeLaplacianAction

end Papers.arxiv_2605_21069
