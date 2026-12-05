/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization by Google DeepMind / The Formal Papers
   contributors) from: Miroslav Bulíček, Bjørn Fredrik Nielsen, Zdeněk Strakoš, "A note on
   the convergence of the eigenvalues in a subdomain to the continuous spectrum",
   arXiv:2607.08433v1, https://arxiv.org/abs/2607.08433. Original paper copyright (c) 2026
   Miroslav Bulíček, Bjørn Fredrik Nielsen, Zdeněk Strakoš, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_08433.Operators

import TauCeti.Analysis.Sobolev.W1p.MeasurePreserving

/-!
# Coordinate Swap Conjugation on `W^{1,2}_0(\Omega)`

This module constructs the isometric coordinate reflection `(x, y) \mapsto (y, x)` on
`\mathbb{R}^2`, the induced bounded linear equivalence
`W^{1,2}_0(\mathrm{swap}(\Omega)) \simeq_L W^{1,2}_0(\Omega)`, and the unitary conjugation
identity showing that interchanging `\kappa_1` and `\kappa_2` while reflecting `\Omega` preserves
the spectrum of `\mathcal{L}^{-1}\mathcal{A}`.

## Main declarations

* `Papers.arxiv_2607_08433.swapCoords`: linear isometry equivalence `(x, y) \mapsto (y, x)` on
  `\mathbb{R}^2`.
* `Papers.arxiv_2607_08433.swapOpens`: reflected open domain in `\mathbb{R}^2`.
* `Papers.arxiv_2607_08433.swapW1p0`: continuous linear equivalence
  `W^{1,2}_0(\mathrm{swap}(\Omega)) \simeq_L W^{1,2}_0(\Omega)`.
* `Papers.arxiv_2607_08433.preconditionedOp_swap`: operator conjugation identity relating
  `\mathcal{L}^{-1}\mathcal{A}` on `\mathrm{swap}(\Omega)` and `\Omega`.
* `Papers.arxiv_2607_08433.spectrum_conj_eq`: invariance of `\mathrm{sp}(T)` under
  conjugation by a continuous linear equivalence.

## Source correspondence

* `arxiv_version.tex` (`arXiv:2607.08433v1`):
  Section 3 (`\label{lemma:constant}`, line 274).
-/

public section

noncomputable section

namespace Papers.arxiv_2607_08433

open Bornology Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace Matrix Real Topology

/-- Linear isometry equivalence `(x, y) \mapsto (y, x)` on `\mathbb{R}^2`. -/
@[expose] def swapCoords : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun p := !₂[p 1, p 0]
  invFun p := !₂[p 1, p 0]
  map_add' p q := by ext i; fin_cases i <;> simp
  map_smul' a p := by ext i; fin_cases i <;> simp
  left_inv p := by ext i; fin_cases i <;> simp
  right_inv p := by ext i; fin_cases i <;> simp
  norm_map' p := by
    rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2, Fin.sum_univ_two, Fin.sum_univ_two]
    change √(‖p 1‖ ^ 2 + ‖p 0‖ ^ 2) = √(‖p 0‖ ^ 2 + ‖p 1‖ ^ 2)
    rw [add_comm]

@[simp]
lemma swapCoords_apply_zero (p : EuclideanSpace ℝ (Fin 2)) :
    swapCoords p 0 = p 1 := rfl

@[simp]
lemma swapCoords_apply_one (p : EuclideanSpace ℝ (Fin 2)) :
    swapCoords p 1 = p 0 := rfl

@[simp]
lemma swapCoords_symm_apply_zero (p : EuclideanSpace ℝ (Fin 2)) :
    swapCoords.symm p 0 = p 1 := rfl

@[simp]
lemma swapCoords_symm_apply_one (p : EuclideanSpace ℝ (Fin 2)) :
    swapCoords.symm p 1 = p 0 := rfl

@[simp]
lemma swapCoords_self (p : EuclideanSpace ℝ (Fin 2)) :
    swapCoords (swapCoords p) = p :=
  swapCoords.left_inv p

/-- Image of an open set `U \subset \mathbb{R}^2` under `(x, y) \mapsto (y, x)`. -/
def swapOpens (U : Opens (EuclideanSpace ℝ (Fin 2))) :
    Opens (EuclideanSpace ℝ (Fin 2)) where
  carrier := swapCoords '' (U : Set (EuclideanSpace ℝ (Fin 2)))
  is_open' := swapCoords.toHomeomorph.isOpenMap _ U.isOpen

lemma mem_swapOpens_iff {U : Opens (EuclideanSpace ℝ (Fin 2))}
    {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ (swapOpens U : Set (EuclideanSpace ℝ (Fin 2))) ↔
      swapCoords p ∈ (U : Set (EuclideanSpace ℝ (Fin 2))) := by
  simp only [swapOpens, SetLike.mem_coe]
  constructor
  · rintro ⟨q, hq, rfl⟩; simpa using hq
  · intro hp; exact ⟨swapCoords p, hp, by simp⟩

lemma coe_swapOpens_eq_preimage (U : Opens (EuclideanSpace ℝ (Fin 2))) :
    (swapOpens U : Set (EuclideanSpace ℝ (Fin 2))) =
      swapCoords.toAffineIsometryEquiv ⁻¹' (U : Set (EuclideanSpace ℝ (Fin 2))) := by
  ext p
  exact mem_swapOpens_iff

lemma coe_opens_eq_preimage_symm (U : Opens (EuclideanSpace ℝ (Fin 2))) :
    (U : Set (EuclideanSpace ℝ (Fin 2))) =
      swapCoords.toAffineIsometryEquiv.symm ⁻¹'
        (swapOpens U : Set (EuclideanSpace ℝ (Fin 2))) := by
  ext p
  simp only [mem_preimage, mem_swapOpens_iff]
  have hsymm : swapCoords (swapCoords.toAffineIsometryEquiv.symm p) = p :=
    swapCoords.apply_symm_apply p
  rw [hsymm]

lemma isBounded_swapOpens {U : Opens (EuclideanSpace ℝ (Fin 2))}
    (hU : IsBounded (U : Set (EuclideanSpace ℝ (Fin 2)))) :
    IsBounded (swapOpens U : Set (EuclideanSpace ℝ (Fin 2))) :=
  swapCoords.lipschitzWith.isBounded_image hU

/-- Pullback continuous linear equivalence `W^{1,2}_0(\mathrm{swap}(U)) \simeq_L W^{1,2}_0(U)`. -/
def swapW1p0 (U : Opens (EuclideanSpace ℝ (Fin 2))) :
    TauCeti.W1p0 volume (swapOpens U) 2 ≃L[ℝ] TauCeti.W1p0 volume U 2 where
  toFun u :=
    ⟨TauCeti.W1p.compAffineIsometryEquivL swapCoords.toAffineIsometryEquiv.symm
        (coe_opens_eq_preimage_symm U) u.1,
      TauCeti.W1p.compAffineIsometryEquivL_mem_w1p0Submodule
        swapCoords.toAffineIsometryEquiv.symm (coe_opens_eq_preimage_symm U) u.2⟩
  invFun v :=
    ⟨TauCeti.W1p.compAffineIsometryEquivL swapCoords.toAffineIsometryEquiv
        (coe_swapOpens_eq_preimage U) v.1,
      TauCeti.W1p.compAffineIsometryEquivL_mem_w1p0Submodule
        swapCoords.toAffineIsometryEquiv (coe_swapOpens_eq_preimage U) v.2⟩
  map_add' u₁ u₂ := Subtype.ext (map_add _ u₁.1 u₂.1)
  map_smul' c u := Subtype.ext (map_smul _ c u.1)
  left_inv u := Subtype.ext <|
    TauCeti.W1p.compAffineIsometryEquivL_symm_compAffineIsometryEquivL
      swapCoords.toAffineIsometryEquiv.symm (coe_opens_eq_preimage_symm U)
      (coe_swapOpens_eq_preimage U) u.1
  right_inv v := Subtype.ext <|
    TauCeti.W1p.compAffineIsometryEquivL_symm_compAffineIsometryEquivL
      swapCoords.toAffineIsometryEquiv (coe_swapOpens_eq_preimage U)
      (coe_opens_eq_preimage_symm U) v.1
  continuous_toFun := continuous_induced_rng.mpr
    ((TauCeti.W1p.compAffineIsometryEquivL swapCoords.toAffineIsometryEquiv.symm
      (coe_opens_eq_preimage_symm U)).continuous.comp continuous_subtype_val)
  continuous_invFun := continuous_induced_rng.mpr
    ((TauCeti.W1p.compAffineIsometryEquivL swapCoords.toAffineIsometryEquiv
      (coe_swapOpens_eq_preimage U)).continuous.comp continuous_subtype_val)

private lemma gradient_swapW1p0_ae (U : Opens (EuclideanSpace ℝ (Fin 2)))
    (u : TauCeti.W1p0 volume (swapOpens U) 2) :
    TauCeti.W1p.gradient ((swapW1p0 U u : TauCeti.W1p0 volume U 2) : TauCeti.W1p volume U 2)
      =ᵐ[volume.restrict (U : Set (EuclideanSpace ℝ (Fin 2)))]
      fun x ↦ swapCoords (TauCeti.W1p.gradient
        (u : TauCeti.W1p volume (swapOpens U) 2) (swapCoords.symm x)) := by
  have h := TauCeti.W1p.gradient_compAffineIsometryEquivL_ae
    swapCoords.toAffineIsometryEquiv.symm (coe_opens_eq_preimage_symm U) u.1
  filter_upwards [h] with x hx
  exact hx

private lemma anisotropicOp_swapW1p0
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    {κ₁ κ₂ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hcoeff : MemLp (fun x ↦ TauCeti.PDE.energyIntegrand (diagTensor κ₁ κ₂ x) 0 0) ⊤
      (volume.restrict Ω))
    (hcoeff' : MemLp (fun y ↦ TauCeti.PDE.energyIntegrand
      (diagTensor (fun p ↦ κ₂ (swapCoords p)) (fun p ↦ κ₁ (swapCoords p)) y) 0 0) ⊤
      (volume.restrict (swapOpens Ω)))
    (u v : TauCeti.W1p0 volume (swapOpens Ω) 2) :
    anisotropicOp hcoeff (swapW1p0 Ω u) (swapW1p0 Ω v) =
      anisotropicOp hcoeff' u v := by
  have hlhs := anisotropicOp_apply_eq_setIntegral hcoeff (swapW1p0 Ω u) (swapW1p0 Ω v)
  have hrhs := anisotropicOp_apply_eq_setIntegral hcoeff' u v
  refine hlhs.trans (Eq.trans ?_ hrhs.symm)
  have hae : (fun x : EuclideanSpace ℝ (Fin 2) ↦
      κ₁ x * (TauCeti.W1p.gradient ((swapW1p0 Ω u : TauCeti.W1p0 volume Ω 2) :
          TauCeti.W1p volume Ω 2) x 0 *
        TauCeti.W1p.gradient ((swapW1p0 Ω v : TauCeti.W1p0 volume Ω 2) :
          TauCeti.W1p volume Ω 2) x 0) +
      κ₂ x * (TauCeti.W1p.gradient ((swapW1p0 Ω u : TauCeti.W1p0 volume Ω 2) :
          TauCeti.W1p volume Ω 2) x 1 *
        TauCeti.W1p.gradient ((swapW1p0 Ω v : TauCeti.W1p0 volume Ω 2) :
          TauCeti.W1p volume Ω 2) x 1))
      =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))]
      fun x ↦
        κ₂ x *
          (TauCeti.W1p.gradient (u : TauCeti.W1p volume (swapOpens Ω) 2) (swapCoords.symm x) 0 *
            TauCeti.W1p.gradient (v : TauCeti.W1p volume (swapOpens Ω) 2) (swapCoords.symm x) 0) +
        κ₁ x *
          (TauCeti.W1p.gradient (u : TauCeti.W1p volume (swapOpens Ω) 2) (swapCoords.symm x) 1 *
            TauCeti.W1p.gradient (v : TauCeti.W1p volume (swapOpens Ω) 2)
              (swapCoords.symm x) 1) := by
    filter_upwards [gradient_swapW1p0_ae Ω u, gradient_swapW1p0_ae Ω v] with x hu hv
    have hu0 :
        TauCeti.W1p.gradient ((swapW1p0 Ω u : TauCeti.W1p0 volume Ω 2) :
          TauCeti.W1p volume Ω 2) x 0 =
        TauCeti.W1p.gradient (u : TauCeti.W1p volume (swapOpens Ω) 2) (swapCoords.symm x) 1 :=
      congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) hu
    have hu1 :
        TauCeti.W1p.gradient ((swapW1p0 Ω u : TauCeti.W1p0 volume Ω 2) :
          TauCeti.W1p volume Ω 2) x 1 =
        TauCeti.W1p.gradient (u : TauCeti.W1p volume (swapOpens Ω) 2) (swapCoords.symm x) 0 :=
      congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) hu
    have hv0 :
        TauCeti.W1p.gradient ((swapW1p0 Ω v : TauCeti.W1p0 volume Ω 2) :
          TauCeti.W1p volume Ω 2) x 0 =
        TauCeti.W1p.gradient (v : TauCeti.W1p volume (swapOpens Ω) 2) (swapCoords.symm x) 1 :=
      congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) hv
    have hv1 :
        TauCeti.W1p.gradient ((swapW1p0 Ω v : TauCeti.W1p0 volume Ω 2) :
          TauCeti.W1p volume Ω 2) x 1 =
        TauCeti.W1p.gradient (v : TauCeti.W1p volume (swapOpens Ω) 2) (swapCoords.symm x) 0 :=
      congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) hv
    exact (congrArg₂ (· + ·)
      (congrArg (κ₁ x * ·) (congrArg₂ (· * ·) hu0 hv0))
      (congrArg (κ₂ x * ·) (congrArg₂ (· * ·) hu1 hv1))).trans (by ring)
  have hpre := swapCoords.symm.measurePreserving.setIntegral_preimage_emb
    swapCoords.symm.toHomeomorph.measurableEmbedding
    (fun y ↦
      κ₂ (swapCoords y) *
        (TauCeti.W1p.gradient (u : TauCeti.W1p volume (swapOpens Ω) 2) y 0 *
          TauCeti.W1p.gradient (v : TauCeti.W1p volume (swapOpens Ω) 2) y 0) +
      κ₁ (swapCoords y) *
        (TauCeti.W1p.gradient (u : TauCeti.W1p volume (swapOpens Ω) 2) y 1 *
          TauCeti.W1p.gradient (v : TauCeti.W1p volume (swapOpens Ω) 2) y 1))
    (swapOpens Ω : Set (EuclideanSpace ℝ (Fin 2)))
  have hset :
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))),
        (κ₂ (swapCoords (swapCoords.symm x)) *
          (TauCeti.W1p.gradient (u : TauCeti.W1p volume (swapOpens Ω) 2) (swapCoords.symm x) 0 *
            TauCeti.W1p.gradient (v : TauCeti.W1p volume (swapOpens Ω) 2) (swapCoords.symm x) 0) +
        κ₁ (swapCoords (swapCoords.symm x)) *
          (TauCeti.W1p.gradient (u : TauCeti.W1p volume (swapOpens Ω) 2) (swapCoords.symm x) 1 *
            TauCeti.W1p.gradient (v : TauCeti.W1p volume (swapOpens Ω) 2)
              (swapCoords.symm x) 1)) =
      ∫ x in swapCoords.toAffineIsometryEquiv.symm ⁻¹'
        (swapOpens Ω : Set (EuclideanSpace ℝ (Fin 2))),
        (κ₂ (swapCoords (swapCoords.symm x)) *
          (TauCeti.W1p.gradient (u : TauCeti.W1p volume (swapOpens Ω) 2) (swapCoords.symm x) 0 *
            TauCeti.W1p.gradient (v : TauCeti.W1p volume (swapOpens Ω) 2) (swapCoords.symm x) 0) +
        κ₁ (swapCoords (swapCoords.symm x)) *
          (TauCeti.W1p.gradient (u : TauCeti.W1p volume (swapOpens Ω) 2) (swapCoords.symm x) 1 *
            TauCeti.W1p.gradient (v : TauCeti.W1p volume (swapOpens Ω) 2)
              (swapCoords.symm x) 1)) :=
    congrArg (fun s ↦ ∫ x in s,
      (κ₂ (swapCoords (swapCoords.symm x)) *
        (TauCeti.W1p.gradient (u : TauCeti.W1p volume (swapOpens Ω) 2) (swapCoords.symm x) 0 *
          TauCeti.W1p.gradient (v : TauCeti.W1p volume (swapOpens Ω) 2) (swapCoords.symm x) 0) +
      κ₁ (swapCoords (swapCoords.symm x)) *
        (TauCeti.W1p.gradient (u : TauCeti.W1p volume (swapOpens Ω) 2) (swapCoords.symm x) 1 *
          TauCeti.W1p.gradient (v : TauCeti.W1p volume (swapOpens Ω) 2)
            (swapCoords.symm x) 1))) (coe_opens_eq_preimage_symm Ω)
  have hsymm_int :
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))),
        (κ₂ x *
          (TauCeti.W1p.gradient (u : TauCeti.W1p volume (swapOpens Ω) 2) (swapCoords.symm x) 0 *
            TauCeti.W1p.gradient (v : TauCeti.W1p volume (swapOpens Ω) 2) (swapCoords.symm x) 0) +
        κ₁ x *
          (TauCeti.W1p.gradient (u : TauCeti.W1p volume (swapOpens Ω) 2) (swapCoords.symm x) 1 *
            TauCeti.W1p.gradient (v : TauCeti.W1p volume (swapOpens Ω) 2)
              (swapCoords.symm x) 1)) =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))),
        (κ₂ (swapCoords (swapCoords.symm x)) *
          (TauCeti.W1p.gradient (u : TauCeti.W1p volume (swapOpens Ω) 2) (swapCoords.symm x) 0 *
            TauCeti.W1p.gradient (v : TauCeti.W1p volume (swapOpens Ω) 2) (swapCoords.symm x) 0) +
        κ₁ (swapCoords (swapCoords.symm x)) *
          (TauCeti.W1p.gradient (u : TauCeti.W1p volume (swapOpens Ω) 2) (swapCoords.symm x) 1 *
            TauCeti.W1p.gradient (v : TauCeti.W1p volume (swapOpens Ω) 2)
              (swapCoords.symm x) 1)) :=
    integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
      dsimp only
      rw [swapCoords.apply_symm_apply])
  exact (integral_congr_ae hae).trans (hsymm_int.trans (hset.trans hpre))

private lemma laplacianOp_swapW1p0
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    (hΩ' : IsBounded (swapOpens Ω : Set (EuclideanSpace ℝ (Fin 2))))
    (u v : TauCeti.W1p0 volume (swapOpens Ω) 2) :
    laplacianOp hΩ (swapW1p0 Ω u) (swapW1p0 Ω v) = laplacianOp hΩ' u v := by
  have hlhs := laplacianOp_apply_eq_setIntegral hΩ (swapW1p0 Ω u) (swapW1p0 Ω v)
  have hrhs := laplacianOp_apply_eq_setIntegral hΩ' u v
  refine hlhs.trans (Eq.trans ?_ hrhs.symm)
  have hae : (fun x : EuclideanSpace ℝ (Fin 2) ↦
      ⟪TauCeti.W1p.gradient ((swapW1p0 Ω u : TauCeti.W1p0 volume Ω 2) :
          TauCeti.W1p volume Ω 2) x,
        TauCeti.W1p.gradient ((swapW1p0 Ω v : TauCeti.W1p0 volume Ω 2) :
          TauCeti.W1p volume Ω 2) x⟫_ℝ)
      =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))]
      fun x ↦
        ⟪TauCeti.W1p.gradient (u : TauCeti.W1p volume (swapOpens Ω) 2) (swapCoords.symm x),
          TauCeti.W1p.gradient (v : TauCeti.W1p volume (swapOpens Ω) 2) (swapCoords.symm x)⟫_ℝ := by
    filter_upwards [gradient_swapW1p0_ae Ω u, gradient_swapW1p0_ae Ω v] with x hu hv
    exact (congrArg₂ (inner ℝ) hu hv).trans (swapCoords.inner_map_map _ _)
  have hpre := swapCoords.symm.measurePreserving.setIntegral_preimage_emb
    swapCoords.symm.toHomeomorph.measurableEmbedding
    (fun y ↦
      ⟪TauCeti.W1p.gradient (u : TauCeti.W1p volume (swapOpens Ω) 2) y,
        TauCeti.W1p.gradient (v : TauCeti.W1p volume (swapOpens Ω) 2) y⟫_ℝ)
    (swapOpens Ω : Set (EuclideanSpace ℝ (Fin 2)))
  have hset :
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))),
        ⟪TauCeti.W1p.gradient (u : TauCeti.W1p volume (swapOpens Ω) 2) (swapCoords.symm x),
          TauCeti.W1p.gradient (v : TauCeti.W1p volume (swapOpens Ω) 2) (swapCoords.symm x)⟫_ℝ =
      ∫ x in swapCoords.toAffineIsometryEquiv.symm ⁻¹'
        (swapOpens Ω : Set (EuclideanSpace ℝ (Fin 2))),
        ⟪TauCeti.W1p.gradient (u : TauCeti.W1p volume (swapOpens Ω) 2) (swapCoords.symm x),
          TauCeti.W1p.gradient (v : TauCeti.W1p volume (swapOpens Ω) 2) (swapCoords.symm x)⟫_ℝ :=
    congrArg (fun s ↦ ∫ x in s,
      ⟪TauCeti.W1p.gradient (u : TauCeti.W1p volume (swapOpens Ω) 2) (swapCoords.symm x),
        TauCeti.W1p.gradient (v : TauCeti.W1p volume (swapOpens Ω) 2) (swapCoords.symm x)⟫_ℝ)
      (coe_opens_eq_preimage_symm Ω)
  exact (integral_congr_ae hae).trans (hset.trans hpre)

/-- Conjugation identity for `\mathcal{L}^{-1}\mathcal{A}` under coordinate reflection. -/
theorem preconditionedOp_swap
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    (hΩ' : IsBounded (swapOpens Ω : Set (EuclideanSpace ℝ (Fin 2))))
    {κ₁ κ₂ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hcoeff : MemLp (fun x ↦ TauCeti.PDE.energyIntegrand (diagTensor κ₁ κ₂ x) 0 0) ⊤
      (volume.restrict Ω))
    (hcoeff' : MemLp (fun y ↦ TauCeti.PDE.energyIntegrand
      (diagTensor (fun p ↦ κ₂ (swapCoords p)) (fun p ↦ κ₁ (swapCoords p)) y) 0 0) ⊤
      (volume.restrict (swapOpens Ω))) :
    preconditionedOp hΩ' hcoeff' =
      (swapW1p0 Ω).symm.toContinuousLinearMap.comp
        ((preconditionedOp hΩ hcoeff).comp (swapW1p0 Ω).toContinuousLinearMap) := by
  ext u : 1
  apply (laplacianOp hΩ').injective
  ext v
  simp only [preconditionedOp_apply, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply]
  have h1 := laplacianOp_swapW1p0 hΩ hΩ'
    ((swapW1p0 Ω).symm ((laplacianOp hΩ).symm (anisotropicOp hcoeff (swapW1p0 Ω u)))) v
  simp only [ContinuousLinearEquiv.apply_symm_apply] at h1
  exact (anisotropicOp_swapW1p0 hcoeff hcoeff' u v).symm.trans h1

private lemma isUnit_conj_iff
    {V W : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    [SeminormedAddCommGroup W] [NormedSpace ℝ W]
    (U : V ≃L[ℝ] W) (A : W →L[ℝ] W) :
    IsUnit (U.symm.toContinuousLinearMap.comp (A.comp U.toContinuousLinearMap)) ↔ IsUnit A := by
  constructor
  · rintro ⟨u, hu⟩
    refine ⟨{
      val := A
      inv := U.toContinuousLinearMap.comp
        ((↑u⁻¹ : V →L[ℝ] V).comp U.symm.toContinuousLinearMap)
      val_inv := by
        have hA : A = U.toContinuousLinearMap.comp
            ((u : V →L[ℝ] V).comp U.symm.toContinuousLinearMap) := by
          ext w
          have h := congrArg (fun f : V →L[ℝ] V ↦ U (f (U.symm w))) hu
          simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
            ContinuousLinearEquiv.apply_symm_apply] using h.symm
        rw [hA]
        ext w
        have hmul : U (((u : V →L[ℝ] V) * (↑u⁻¹ : V →L[ℝ] V)) (U.symm w)) =
            U ((1 : V →L[ℝ] V) (U.symm w)) :=
          congrArg (fun f : V →L[ℝ] V ↦ U (f (U.symm w))) u.mul_inv
        change U ((u : V →L[ℝ] V) ((↑u⁻¹ : V →L[ℝ] V) (U.symm w))) = U (U.symm w) at hmul
        change U ((u : V →L[ℝ] V) (U.symm (U ((↑u⁻¹ : V →L[ℝ] V) (U.symm w))))) = w
        rw [U.symm_apply_apply]
        exact hmul.trans (U.apply_symm_apply w)
      inv_val := by
        have hA : A = U.toContinuousLinearMap.comp
            ((u : V →L[ℝ] V).comp U.symm.toContinuousLinearMap) := by
          ext w
          have h := congrArg (fun f : V →L[ℝ] V ↦ U (f (U.symm w))) hu
          simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
            ContinuousLinearEquiv.apply_symm_apply] using h.symm
        rw [hA]
        ext w
        have hmul : U (((↑u⁻¹ : V →L[ℝ] V) * (u : V →L[ℝ] V)) (U.symm w)) =
            U ((1 : V →L[ℝ] V) (U.symm w)) :=
          congrArg (fun f : V →L[ℝ] V ↦ U (f (U.symm w))) u.inv_mul
        change U ((↑u⁻¹ : V →L[ℝ] V) ((u : V →L[ℝ] V) (U.symm w))) = U (U.symm w) at hmul
        change U ((↑u⁻¹ : V →L[ℝ] V) (U.symm (U ((u : V →L[ℝ] V) (U.symm w))))) = w
        rw [U.symm_apply_apply]
        exact hmul.trans (U.apply_symm_apply w)
    }, rfl⟩
  · rintro ⟨u, rfl⟩
    refine ⟨{
      val := U.symm.toContinuousLinearMap.comp
        ((u : W →L[ℝ] W).comp U.toContinuousLinearMap)
      inv := U.symm.toContinuousLinearMap.comp
        ((↑u⁻¹ : W →L[ℝ] W).comp U.toContinuousLinearMap)
      val_inv := by
        ext v
        have hmul : U.symm (((u : W →L[ℝ] W) * (↑u⁻¹ : W →L[ℝ] W)) (U v)) =
            U.symm ((1 : W →L[ℝ] W) (U v)) :=
          congrArg (fun f : W →L[ℝ] W ↦ U.symm (f (U v))) u.mul_inv
        change U.symm ((u : W →L[ℝ] W) ((↑u⁻¹ : W →L[ℝ] W) (U v))) = U.symm (U v) at hmul
        change U.symm ((u : W →L[ℝ] W) (U (U.symm ((↑u⁻¹ : W →L[ℝ] W) (U v))))) = v
        rw [U.apply_symm_apply]
        exact hmul.trans (U.symm_apply_apply v)
      inv_val := by
        ext v
        have hmul : U.symm (((↑u⁻¹ : W →L[ℝ] W) * (u : W →L[ℝ] W)) (U v)) =
            U.symm ((1 : W →L[ℝ] W) (U v)) :=
          congrArg (fun f : W →L[ℝ] W ↦ U.symm (f (U v))) u.inv_mul
        change U.symm ((↑u⁻¹ : W →L[ℝ] W) ((u : W →L[ℝ] W) (U v))) = U.symm (U v) at hmul
        change U.symm ((↑u⁻¹ : W →L[ℝ] W) (U (U.symm ((u : W →L[ℝ] W) (U v))))) = v
        rw [U.apply_symm_apply]
        exact hmul.trans (U.symm_apply_apply v)
    }, rfl⟩

/-- Spectrum invariance under conjugation by a continuous linear equivalence. -/
theorem spectrum_conj_eq
    {V W : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    [SeminormedAddCommGroup W] [NormedSpace ℝ W]
    (U : V ≃L[ℝ] W) (T : W →L[ℝ] W) :
    spectrum ℝ (U.symm.toContinuousLinearMap.comp (T.comp U.toContinuousLinearMap)) =
      spectrum ℝ T := by
  ext lam
  simp only [spectrum.mem_iff]
  have hsub : algebraMap ℝ (V →L[ℝ] V) lam -
      U.symm.toContinuousLinearMap.comp (T.comp U.toContinuousLinearMap) =
      U.symm.toContinuousLinearMap.comp
        ((algebraMap ℝ (W →L[ℝ] W) lam - T).comp U.toContinuousLinearMap) := by
    ext v
    simp [Algebra.algebraMap_eq_smul_one]
  rw [hsub, isUnit_conj_iff]

end Papers.arxiv_2607_08433
