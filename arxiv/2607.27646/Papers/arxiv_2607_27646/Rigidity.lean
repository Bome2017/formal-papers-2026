/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Min-Ruei Lin, "Metric Rigidity in Anchored
   Sobolev Spaces on Intervals", arXiv:2607.27646v1, https://arxiv.org/abs/2607.27646. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2607.27646/README.md.
-/

public import Mathlib.Analysis.Convex.StrictConvexSpace
public import Papers.arxiv_2607_27646.OrderIsoStructure

import PaperLib.Analysis.NormedSpace.FullRotundity
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.Lp.StrictConvex
import TauCeti.MeasureTheory.MeasurableSpace.Embedding

/-!
# Order-Geometric Rigidity of the Differentiability Order

This module formalizes Section 3 (`Theorem 3.1` and `Remark 3.2`) of `arXiv:2607.27646v1`
(*Metric Rigidity in Anchored Sobolev Spaces on Intervals*, Min-Ruei Lin):

1. **Theorem 3.1 `(2) ⇒ (1)` (`eq_of_isComplexLinearIsometricOrderIso`)**: any complex-linear
   isometric order isomorphism between $W^{k_1,p}(\Omega_1)$ and $W^{k_2,p}(\Omega_2)$ forces
   $k_1 = k_2$ by counting positive norm-one lattice atoms.
2. **Theorem 3.1 `(1) ⇒ (2)` (`exists_isComplexLinearIsometricOrderIso_of_eq`)**: whenever
   $k_1 = k_2$, affine interval rescaling induces a complex-linear isometric order isomorphism.
3. **Theorem 3.1 `(2) ⇒ (3), (4), (5)` & Remark 3.2(2)**: restrictions of complex-linear
   isometric order isomorphisms to positive unit spheres yield surjective isometries, surjective
   phase-isometries, and surjective norm-additive maps in arbitrary ordered complex Banach spaces.
4. **Theorem 3.1 `(4) ⇒ (3)` and `(4) ⇒ (5)` (`isometry_and_isNormAdditive_of_isPhaseIsometry`)**:
   extremal circle inequalities at $\alpha = 1$ and $\alpha = -1$ show that every phase-isometry
   between positive unit spheres of anchored Sobolev spaces is both an isometry and norm-additive
   for all $1 \le p \le \infty$.
5. **Theorem 3.1 `(5)` strict convexity (`strictConvexSpace_anchoredSobolev`,
   `injective_of_isNormAdditiveMap`, `bijective_of_surjective_isNormAdditiveMap`)**: for
   $1 < p < \infty$, $W^{k,p}(\Omega)$ is strictly convex and every surjective norm-additive
   map between positive unit spheres is bijective.

## Main declarations

* `Papers.«arxiv-2607.27646».eq_of_isComplexLinearIsometricOrderIso`
* `Papers.«arxiv-2607.27646».affineLpOrderIso`
* `Papers.«arxiv-2607.27646».exists_isComplexLinearIsometricOrderIso_of_eq`
* `Papers.«arxiv-2607.27646».positiveUnitSphereIsometryEquiv_of_isOrderIso`
* `Papers.«arxiv-2607.27646».exists_positiveUnitSpherePhaseIsometry_of_isOrderIso`
* `Papers.«arxiv-2607.27646».exists_positiveUnitSphereNormAdditive_of_isOrderIso`
* `Papers.«arxiv-2607.27646».isometry_and_isNormAdditive_of_isPhaseIsometry`
* `Papers.«arxiv-2607.27646».strictConvexSpace_anchoredSobolev`
* `Papers.«arxiv-2607.27646».injective_of_isNormAdditiveMap`
* `Papers.«arxiv-2607.27646».bijective_of_surjective_isNormAdditiveMap`

## Source correspondence

* `METRIC_RIGIDITY_IN_ANCHORED_SOBOLEV_SPACES_ON_INTERVALS.tex`
  (`arXiv:2607.27646v1`): `\label{thm:2.8}`, `\label{rmk:2.9}`.
-/

public section

open MeasureTheory Set
open scoped ComplexOrder ENNReal

namespace Papers.arxiv_2607_27646

section DifferentiabilityOrderRigidity

variable {k k₁ k₂ : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {a₁ b₁ a₂ b₂ x₁ x₂ : ℝ}
  {hab₁ : a₁ < b₁} {hab₂ : a₂ < b₂} {hx₁ : x₁ ∈ Set.Ioo a₁ b₁} {hx₂ : x₂ ∈ Set.Ioo a₂ b₂}

/-- The existence of a complex-linear isometric order isomorphism between
`AnchoredSobolev k₁ p hab₁ hx₁` and `AnchoredSobolev k₂ p hab₂ hx₂` forces `k₁ = k₂`. -/
theorem eq_of_isComplexLinearIsometricOrderIso
    (Δ : AnchoredSobolev k₁ p hab₁ hx₁ ≃ₗᵢ[ℂ] AnchoredSobolev k₂ p hab₂ hx₂)
    (hΔ : NormedSpace.IsComplexLinearIsometricOrderIso Δ) :
    k₁ = k₂ := by
  let J₁ := anchoredSobolevToLpEquiv k₁ (p := p) hab₁ hx₁
  let J₂ := anchoredSobolevToLpEquiv k₂ (p := p) hab₂ hx₂
  have hJ₁ := anchoredSobolevToLpEquiv_isOrderIso k₁ (p := p) hab₁ hx₁
  have hJ₂ := anchoredSobolevToLpEquiv_isOrderIso k₂ (p := p) hab₂ hx₂
  let Φ : Lp ℂ p (augmentedMeasure k₁ a₁ b₁) ≃ₗᵢ[ℂ] Lp ℂ p (augmentedMeasure k₂ a₂ b₂) :=
    J₁.symm.trans (Δ.trans J₂)
  have hΦ : NormedSpace.IsComplexLinearIsometricOrderIso Φ := hJ₁.symm.trans (hΔ.trans hJ₂)
  have hmap : ∀ i : Fin k₁, ∃ j : Fin k₂,
      Φ (atomCoord k₁ a₁ b₁ p i) = atomCoord k₂ a₂ b₂ p j := fun i ↦ by
    have hi := (isNormOneLatticeAtom_augmentedLp_iff k₁ a₁ b₁ p (atomCoord k₁ a₁ b₁ p i)).mpr
      ⟨i, rfl⟩
    have hΦ_sph : Φ (atomCoord k₁ a₁ b₁ p i) ∈
        NormedSpace.positiveUnitSphere (Lp ℂ p (augmentedMeasure k₂ a₂ b₂)) := by
      rw [NormedSpace.mem_positiveUnitSphere_iff, Φ.norm_map, hΦ]
      exact hi.1
    have hzero : hΦ.orderIso 0 = 0 := by
      change Φ 0 = 0
      exact map_zero Φ
    have hΦ_atom : Order.IsLatticeAtom (Φ (atomCoord k₁ a₁ b₁ p i)) := by
      simpa only [NormedSpace.IsComplexLinearIsometricOrderIso.orderIso_apply] using
        hi.2.map_of_orderIso hΦ.orderIso hzero (fun r x ↦ Φ.map_smul r x)
    exact (isNormOneLatticeAtom_augmentedLp_iff k₂ a₂ b₂ p _).mp ⟨hΦ_sph, hΦ_atom⟩
  let g : Fin k₁ → Fin k₂ := fun i ↦ Classical.choose (hmap i)
  have hg_spec : ∀ i : Fin k₁, Φ (atomCoord k₁ a₁ b₁ p i) = atomCoord k₂ a₂ b₂ p (g i) :=
    fun i ↦ Classical.choose_spec (hmap i)
  have hg_inj : Function.Injective g := fun i₁ i₂ hi ↦ by
    have heq : Φ (atomCoord k₁ a₁ b₁ p i₁) = Φ (atomCoord k₁ a₁ b₁ p i₂) := by
      rw [hg_spec i₁, hg_spec i₂, hi]
    have hat := Φ.injective heq
    have hval := congrArg (fun u : Lp ℂ p (augmentedMeasure k₁ a₁ b₁) ↦ u (Sum.inl i₁)) hat
    rw [atomCoord_apply_inl, atomCoord_apply_inl] at hval
    simp only [↓reduceIte] at hval
    by_contra hne
    simp only [hne, ↓reduceIte, one_ne_zero] at hval
  have hle₁ : k₁ ≤ k₂ := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective g hg_inj
  have hmap_symm : ∀ j : Fin k₂, ∃ i : Fin k₁,
      Φ.symm (atomCoord k₂ a₂ b₂ p j) = atomCoord k₁ a₁ b₁ p i := fun j ↦ by
    have hj := (isNormOneLatticeAtom_augmentedLp_iff k₂ a₂ b₂ p (atomCoord k₂ a₂ b₂ p j)).mpr
      ⟨j, rfl⟩
    have hΦ_sph : Φ.symm (atomCoord k₂ a₂ b₂ p j) ∈
        NormedSpace.positiveUnitSphere (Lp ℂ p (augmentedMeasure k₁ a₁ b₁)) := by
      rw [NormedSpace.mem_positiveUnitSphere_iff, Φ.symm.norm_map, hΦ.symm]
      exact hj.1
    have hzero : hΦ.symm.orderIso 0 = 0 := by
      change Φ.symm 0 = 0
      exact map_zero Φ.symm
    have hΦ_atom : Order.IsLatticeAtom (Φ.symm (atomCoord k₂ a₂ b₂ p j)) := by
      simpa only [NormedSpace.IsComplexLinearIsometricOrderIso.orderIso_apply] using
        hj.2.map_of_orderIso hΦ.symm.orderIso hzero (fun r x ↦ Φ.symm.map_smul r x)
    exact (isNormOneLatticeAtom_augmentedLp_iff k₁ a₁ b₁ p _).mp ⟨hΦ_sph, hΦ_atom⟩
  let g' : Fin k₂ → Fin k₁ := fun j ↦ Classical.choose (hmap_symm j)
  have hg'_spec : ∀ j : Fin k₂, Φ.symm (atomCoord k₂ a₂ b₂ p j) = atomCoord k₁ a₁ b₁ p (g' j) :=
    fun j ↦ Classical.choose_spec (hmap_symm j)
  have hg'_inj : Function.Injective g' := fun j₁ j₂ hj ↦ by
    have heq : Φ.symm (atomCoord k₂ a₂ b₂ p j₁) = Φ.symm (atomCoord k₂ a₂ b₂ p j₂) := by
      rw [hg'_spec j₁, hg'_spec j₂, hj]
    have hat := Φ.symm.injective heq
    have hval := congrArg (fun u : Lp ℂ p (augmentedMeasure k₂ a₂ b₂) ↦ u (Sum.inl j₁)) hat
    rw [atomCoord_apply_inl, atomCoord_apply_inl] at hval
    simp only [↓reduceIte] at hval
    by_contra hne
    simp only [hne, ↓reduceIte, one_ne_zero] at hval
  have hle₂ : k₂ ≤ k₁ := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective g' hg'_inj
  exact le_antisymm hle₁ hle₂

private noncomputable def affineIntervalEquiv (a₁ b₁ a₂ b₂ : ℝ) (hab₁ : a₁ < b₁) (hab₂ : a₂ < b₂) :
    ℝ ≃ᵐ ℝ :=
  let c : ℝ := (b₁ - a₁) / (b₂ - a₂)
  have hc : 0 < c := div_pos (sub_pos.mpr hab₁) (sub_pos.mpr hab₂)
  Homeomorph.toMeasurableEquiv
    { toFun := fun x ↦ a₁ + c * (x - a₂)
      invFun := fun t ↦ a₂ + c⁻¹ * (t - a₁)
      left_inv := fun x ↦ by simp [inv_mul_cancel_left₀ hc.ne']
      right_inv := fun t ↦ by simp [mul_inv_cancel_left₀ hc.ne']
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }

private lemma affineIntervalEquiv_mem_iff (a₁ b₁ a₂ b₂ : ℝ) (hab₁ : a₁ < b₁) (hab₂ : a₂ < b₂)
    (x : ℝ) :
    affineIntervalEquiv a₁ b₁ a₂ b₂ hab₁ hab₂ x ∈ (intervalOpen a₁ b₁ : Set ℝ) ↔
      x ∈ (intervalOpen a₂ b₂ : Set ℝ) := by
  let c : ℝ := (b₁ - a₁) / (b₂ - a₂)
  have hc : 0 < c := div_pos (sub_pos.mpr hab₁) (sub_pos.mpr hab₂)
  have hcb : c * (b₂ - a₂) = b₁ - a₁ := div_mul_cancel₀ _ (sub_pos.mpr hab₂).ne'
  rw [coe_intervalOpen, coe_intervalOpen, Set.mem_Ioo, Set.mem_Ioo]
  change a₁ < a₁ + c * (x - a₂) ∧ a₁ + c * (x - a₂) < b₁ ↔ a₂ < x ∧ x < b₂
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨?_, ?_⟩, fun ⟨h1, h2⟩ ↦ ⟨?_, ?_⟩⟩
  · have hpos : 0 < c * (x - a₂) := by linarith
    have hx : 0 < x - a₂ := pos_of_mul_pos_right hpos hc.le
    linarith
  · have hlt : c * (x - a₂) < c * (b₂ - a₂) := by linarith
    have hx : x - a₂ < b₂ - a₂ := lt_of_mul_lt_mul_left hlt hc.le
    linarith
  · have hpos : 0 < c * (x - a₂) := mul_pos hc (sub_pos.mpr h1)
    linarith
  · have hlt : c * (x - a₂) < c * (b₂ - a₂) := mul_lt_mul_of_pos_left (sub_lt_sub_right h2 a₂) hc
    linarith

private lemma map_volume_restrict_affineIntervalEquiv
    (a₁ b₁ a₂ b₂ : ℝ) (hab₁ : a₁ < b₁) (hab₂ : a₂ < b₂) :
    (volume.restrict (intervalOpen a₂ b₂ : Set ℝ)).map (affineIntervalEquiv a₁ b₁ a₂ b₂ hab₁ hab₂) =
      ENNReal.ofReal (((b₁ - a₁) / (b₂ - a₂))⁻¹) •
        volume.restrict (intervalOpen a₁ b₁ : Set ℝ) := by
  let c : ℝ := (b₁ - a₁) / (b₂ - a₂)
  have hc : 0 < c := div_pos (sub_pos.mpr hab₁) (sub_pos.mpr hab₂)
  let e := affineIntervalEquiv a₁ b₁ a₂ b₂ hab₁ hab₂
  refine Measure.ext fun s hs ↦ ?_
  rw [MeasurableEquiv.map_apply, smul_apply, smul_eq_mul, Measure.restrict_apply hs,
    Measure.restrict_apply (e.measurable hs)]
  have hpre_inter : e ⁻¹' s ∩ (intervalOpen a₂ b₂ : Set ℝ) =
      e ⁻¹' (s ∩ (intervalOpen a₁ b₁ : Set ℝ)) := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_preimage]
    exact and_congr_right fun _ ↦ (affineIntervalEquiv_mem_iff a₁ b₁ a₂ b₂ hab₁ hab₂ x).symm
  rw [hpre_inter]
  have hpre_vol : ∀ t : Set ℝ, volume (e ⁻¹' t) = ENNReal.ofReal c⁻¹ * volume t := fun t ↦ by
    have hdecomp : e ⁻¹' t = (fun x ↦ c * x) ⁻¹' ((fun y ↦ (a₁ - c * a₂) + y) ⁻¹' t) := by
      ext x
      simp only [Set.mem_preimage]
      have hval : e x = (a₁ - c * a₂) + c * x := by
        change a₁ + c * (x - a₂) = (a₁ - c * a₂) + c * x
        ring
      rw [hval]
    rw [hdecomp, Real.volume_preimage_mul_left hc.ne', abs_of_pos (inv_pos.mpr hc),
      measure_preimage_add]
  exact hpre_vol (s ∩ (intervalOpen a₁ b₁ : Set ℝ))

/-- Affine change-of-variables complex-linear isometric isomorphism
`Λ : Lp ℂ p (a₁, b₁) ≃ₗᵢ[ℂ] Lp ℂ p (a₂, b₂)`. -/
noncomputable def affineLpOrderIso (a₁ b₁ a₂ b₂ : ℝ) (hab₁ : a₁ < b₁) (hab₂ : a₂ < b₂) :
    Lp ℂ p (volume.restrict (intervalOpen a₁ b₁ : Set ℝ)) ≃ₗᵢ[ℂ]
      Lp ℂ p (volume.restrict (intervalOpen a₂ b₂ : Set ℝ)) :=
  let c : ℝ := (b₁ - a₁) / (b₂ - a₂)
  have hc : 0 < c := div_pos (sub_pos.mpr hab₁) (sub_pos.mpr hab₂)
  let e := affineIntervalEquiv a₁ b₁ a₂ b₂ hab₁ hab₂
  let r_w : ℝ := if p = ⊤ then 1 else c ^ (1 / p.toReal)
  let r_winv : ℝ := if p = ⊤ then 1 else c⁻¹ ^ (1 / p.toReal)
  have hr_pos : 0 < r_w := by
    dsimp [r_w]
    split_ifs
    · exact zero_lt_one
    · exact Real.rpow_pos_of_pos hc _
  have hr_inv_pos : 0 < r_winv := by
    dsimp [r_winv]
    split_ifs
    · exact zero_lt_one
    · exact Real.rpow_pos_of_pos (inv_pos.mpr hc) _
  have hr_mul : r_w * r_winv = 1 := by
    dsimp [r_w, r_winv]
    split_ifs
    · exact mul_one 1
    · rw [← Real.mul_rpow hc.le (inv_nonneg.mpr hc.le), mul_inv_cancel₀ hc.ne', Real.one_rpow]
  have hmap := map_volume_restrict_affineIntervalEquiv a₁ b₁ a₂ b₂ hab₁ hab₂
  have hnorm_eq : ∀ g : Lp ℂ p (volume.restrict (intervalOpen a₁ b₁ : Set ℝ)),
      eLpNorm (fun x ↦ (r_w : ℂ) * g (e x)) p (volume.restrict (intervalOpen a₂ b₂ : Set ℝ)) =
        eLpNorm g p (volume.restrict (intervalOpen a₁ b₁ : Set ℝ)) := fun g ↦ by
    have hsm : (fun x ↦ (r_w : ℂ) * g (e x)) = (r_w : ℂ) • (⇑g ∘ e) := by
      ext x; simp [smul_eq_mul]
    rw [hsm, eLpNorm_const_smul, ← e.measurableEmbedding.eLpNorm_map_measure, hmap,
      ← ofReal_norm, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr_pos,
      eLpNorm_smul_measure_of_ne_zero (ENNReal.ofReal_ne_zero_iff.mpr (inv_pos.mpr hc))]
    by_cases hp_top : p = ⊤
    · subst hp_top
      simp [r_w]
    · simp only [r_w, hp_top, ↓reduceIte, smul_eq_mul, ENNReal.toReal_div, ENNReal.toReal_one]
      rw [← mul_assoc, ENNReal.ofReal_rpow_of_nonneg (inv_nonneg.mpr hc.le) (by positivity),
        ← ENNReal.ofReal_mul (Real.rpow_nonneg hc.le _),
        ← Real.mul_rpow hc.le (inv_nonneg.mpr hc.le), mul_inv_cancel₀ hc.ne', Real.one_rpow,
        ENNReal.ofReal_one, one_mul]
  have hmem_fwd : ∀ g : Lp ℂ p (volume.restrict (intervalOpen a₁ b₁ : Set ℝ)),
      MemLp (fun x ↦ (r_w : ℂ) * g (e x)) p (volume.restrict (intervalOpen a₂ b₂ : Set ℝ)) :=
    fun g ↦ by
      rw [MemLp, hnorm_eq g]
      exact Lp.eLpNorm_lt_top g
  have hmap_symm := map_volume_restrict_affineIntervalEquiv a₂ b₂ a₁ b₁ hab₂ hab₁
  have hcinv : (b₂ - a₂) / (b₁ - a₁) = c⁻¹ := (inv_div (b₁ - a₁) (b₂ - a₂)).symm
  have he_symm : affineIntervalEquiv a₂ b₂ a₁ b₁ hab₂ hab₁ = e.symm := by
    ext t
    change a₂ + ((b₂ - a₂) / (b₁ - a₁)) * (t - a₁) = a₂ + c⁻¹ * (t - a₁)
    rw [hcinv]
  have hnorm_symm : ∀ h : Lp ℂ p (volume.restrict (intervalOpen a₂ b₂ : Set ℝ)),
      eLpNorm (fun t ↦ (r_winv : ℂ) * h (e.symm t)) p
        (volume.restrict (intervalOpen a₁ b₁ : Set ℝ)) =
        eLpNorm h p (volume.restrict (intervalOpen a₂ b₂ : Set ℝ)) := fun h ↦ by
    have hsm : (fun t ↦ (r_winv : ℂ) * h (e.symm t)) = (r_winv : ℂ) • (⇑h ∘ e.symm) := by
      ext t; simp [smul_eq_mul]
    rw [hsm, eLpNorm_const_smul, ← e.symm.measurableEmbedding.eLpNorm_map_measure, ← he_symm,
      hmap_symm, ← ofReal_norm, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr_inv_pos,
      eLpNorm_smul_measure_of_ne_zero (ENNReal.ofReal_ne_zero_iff.mpr
        (inv_pos.mpr (div_pos (sub_pos.mpr hab₂) (sub_pos.mpr hab₁))))]
    by_cases hp_top : p = ⊤
    · subst hp_top
      simp [r_winv]
    · simp only [r_winv, hp_top, ↓reduceIte, hcinv, inv_inv, smul_eq_mul,
        ENNReal.toReal_div, ENNReal.toReal_one]
      rw [← mul_assoc, ENNReal.ofReal_rpow_of_nonneg hc.le (by positivity),
        ← ENNReal.ofReal_mul (Real.rpow_nonneg (inv_nonneg.mpr hc.le) _),
        ← Real.mul_rpow (inv_nonneg.mpr hc.le) hc.le, inv_mul_cancel₀ hc.ne', Real.one_rpow,
        ENNReal.ofReal_one, one_mul]
  have hmem_bwd : ∀ h : Lp ℂ p (volume.restrict (intervalOpen a₂ b₂ : Set ℝ)),
      MemLp (fun t ↦ (r_winv : ℂ) * h (e.symm t)) p
        (volume.restrict (intervalOpen a₁ b₁ : Set ℝ)) :=
    fun h ↦ by
      rw [MemLp, hnorm_symm h]
      exact Lp.eLpNorm_lt_top h
  { toFun := fun g ↦ (hmem_fwd g).toLp _
    invFun := fun h ↦ (hmem_bwd h).toLp _
    map_add' := fun g₁ g₂ ↦ by
      ext1
      have hcomp :
          (fun x ↦ (r_w : ℂ) * (g₁ + g₂) (e x)) =ᵐ[volume.restrict (intervalOpen a₂ b₂ : Set ℝ)]
            fun x ↦ (r_w : ℂ) * g₁ (e x) + (r_w : ℂ) * g₂ (e x) := by
        have hmap_ae : ∀ᵐ t ∂(volume.restrict (intervalOpen a₂ b₂ : Set ℝ)).map e,
            (g₁ + g₂) t = g₁ t + g₂ t := by
          rw [hmap,
            Measure.ae_ennreal_smul_measure_iff (ENNReal.ofReal_ne_zero_iff.mpr (inv_pos.mpr hc))]
          exact (Lp.coeFn_add g₁ g₂).mono fun _ hx ↦ hx
        have hae := e.measurableEmbedding.ae_map_iff.mp hmap_ae
        filter_upwards [hae] with x hx
        rw [hx, mul_add]
      exact (MemLp.coeFn_toLp (hmem_fwd (g₁ + g₂))).trans (hcomp.trans
        ((Lp.coeFn_add _ _).trans ((MemLp.coeFn_toLp (hmem_fwd g₁)).add
          (MemLp.coeFn_toLp (hmem_fwd g₂)))).symm)
    map_smul' := fun z g ↦ by
      ext1
      have hcomp :
          (fun x ↦ (r_w : ℂ) * (z • g) (e x)) =ᵐ[volume.restrict (intervalOpen a₂ b₂ : Set ℝ)]
            fun x ↦ z • ((r_w : ℂ) * g (e x)) := by
        have hmap_ae : ∀ᵐ t ∂(volume.restrict (intervalOpen a₂ b₂ : Set ℝ)).map e,
            (z • g) t = z • g t := by
          rw [hmap,
            Measure.ae_ennreal_smul_measure_iff (ENNReal.ofReal_ne_zero_iff.mpr (inv_pos.mpr hc))]
          exact (Lp.coeFn_smul z g).mono fun _ hx ↦ hx
        have hae := e.measurableEmbedding.ae_map_iff.mp hmap_ae
        filter_upwards [hae] with x hx
        rw [hx, smul_eq_mul, smul_eq_mul, mul_left_comm]
      exact (MemLp.coeFn_toLp (hmem_fwd (z • g))).trans (hcomp.trans
        ((Lp.coeFn_smul z _).trans
          ((MemLp.coeFn_toLp (hmem_fwd g)).const_smul z)).symm)
    left_inv := fun g ↦ by
      ext1
      have hmap_ae : ∀ᵐ x ∂(volume.restrict (intervalOpen a₁ b₁ : Set ℝ)).map e.symm,
          ((hmem_fwd g).toLp _) x = (r_w : ℂ) * g (e x) := by
        rw [← he_symm, hmap_symm,
          Measure.ae_ennreal_smul_measure_iff (ENNReal.ofReal_ne_zero_iff.mpr
            (inv_pos.mpr (div_pos (sub_pos.mpr hab₂) (sub_pos.mpr hab₁))))]
        exact (MemLp.coeFn_toLp (hmem_fwd g)).mono fun _ hx ↦ hx
      have hae := e.symm.measurableEmbedding.ae_map_iff.mp hmap_ae
      filter_upwards [MemLp.coeFn_toLp (hmem_bwd ((hmem_fwd g).toLp _)), hae] with t h1 h2
      rw [h1, h2, e.apply_symm_apply, ← mul_assoc, ← Complex.ofReal_mul, mul_comm r_winv r_w,
        hr_mul, Complex.ofReal_one, one_mul]
    right_inv := fun h ↦ by
      ext1
      have hmap_ae : ∀ᵐ t ∂(volume.restrict (intervalOpen a₂ b₂ : Set ℝ)).map e,
          ((hmem_bwd h).toLp _) t = (r_winv : ℂ) * h (e.symm t) := by
        rw [hmap,
          Measure.ae_ennreal_smul_measure_iff (ENNReal.ofReal_ne_zero_iff.mpr (inv_pos.mpr hc))]
        exact (MemLp.coeFn_toLp (hmem_bwd h)).mono fun _ hx ↦ hx
      have hae := e.measurableEmbedding.ae_map_iff.mp hmap_ae
      filter_upwards [MemLp.coeFn_toLp (hmem_fwd ((hmem_bwd h).toLp _)), hae] with x h1 h2
      rw [h1, h2, e.symm_apply_apply, ← mul_assoc, ← Complex.ofReal_mul, hr_mul,
        Complex.ofReal_one, one_mul]
    norm_map' := fun g ↦ by
      change ‖(hmem_fwd g).toLp _‖ = ‖g‖
      rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (MemLp.coeFn_toLp (hmem_fwd g)),
        hnorm_eq g] }

theorem affineLpOrderIso_isOrderIso (a₁ b₁ a₂ b₂ : ℝ) (hab₁ : a₁ < b₁) (hab₂ : a₂ < b₂) :
    NormedSpace.IsComplexLinearIsometricOrderIso
      (affineLpOrderIso (p := p) a₁ b₁ a₂ b₂ hab₁ hab₂) := by
  let c : ℝ := (b₁ - a₁) / (b₂ - a₂)
  have hc : 0 < c := div_pos (sub_pos.mpr hab₁) (sub_pos.mpr hab₂)
  let e := affineIntervalEquiv a₁ b₁ a₂ b₂ hab₁ hab₂
  let r_w : ℝ := if p = ⊤ then 1 else c ^ (1 / p.toReal)
  have hr_pos : 0 < r_w := by
    dsimp [r_w]
    split_ifs
    · exact zero_lt_one
    · exact Real.rpow_pos_of_pos hc _
  have hmap := map_volume_restrict_affineIntervalEquiv a₁ b₁ a₂ b₂ hab₁ hab₂
  intro g
  rw [← Lp.coeFn_nonneg, ← Lp.coeFn_nonneg]
  have hcoe : (affineLpOrderIso (p := p) a₁ b₁ a₂ b₂ hab₁ hab₂ g : ℝ → ℂ) =ᵐ[
      volume.restrict (intervalOpen a₂ b₂ : Set ℝ)] fun x ↦ (r_w : ℂ) * g (e x) := by
    dsimp [affineLpOrderIso]
    exact MemLp.coeFn_toLp _
  refine ⟨fun hg ↦ ?_, fun hg ↦ ?_⟩
  · have hpos : ∀ᵐ x ∂volume.restrict (intervalOpen a₂ b₂ : Set ℝ), (0 : ℂ) ≤ g (e x) := by
      filter_upwards [hg, hcoe] with x hx1 hx2
      rw [hx2] at hx1
      have hre : 0 ≤ ((r_w : ℂ) * g (e x)).re := (Complex.nonneg_iff.mp hx1).1
      have him : ((r_w : ℂ) * g (e x)).im = 0 := (Complex.nonneg_iff.mp hx1).2.symm
      rw [Complex.re_ofReal_mul] at hre
      rw [Complex.im_ofReal_mul] at him
      rw [Complex.nonneg_iff]
      exact ⟨nonneg_of_mul_nonneg_right hre hr_pos,
        ((mul_eq_zero.mp him).resolve_left hr_pos.ne').symm⟩
    have hmap_ae : ∀ᵐ t ∂(volume.restrict (intervalOpen a₂ b₂ : Set ℝ)).map e, (0 : ℂ) ≤ g t :=
      (e.measurableEmbedding.ae_map_iff).mpr hpos
    rw [hmap,
      Measure.ae_ennreal_smul_measure_iff (ENNReal.ofReal_ne_zero_iff.mpr (inv_pos.mpr hc))]
      at hmap_ae
    exact hmap_ae
  · have hmap_ae : ∀ᵐ t ∂(volume.restrict (intervalOpen a₂ b₂ : Set ℝ)).map e, (0 : ℂ) ≤ g t := by
      rw [hmap,
        Measure.ae_ennreal_smul_measure_iff (ENNReal.ofReal_ne_zero_iff.mpr (inv_pos.mpr hc))]
      exact hg.mono fun _ hx ↦ hx
    have hae : ∀ᵐ x ∂volume.restrict (intervalOpen a₂ b₂ : Set ℝ), (0 : ℂ) ≤ g (e x) :=
      e.measurableEmbedding.ae_map_iff.mp hmap_ae
    filter_upwards [hae, hcoe] with x hx1 hx2
    change (0 : ℂ) ≤ (affineLpOrderIso (p := p) a₁ b₁ a₂ b₂ hab₁ hab₂ g) x
    rw [hx2]
    rw [Complex.nonneg_iff] at hx1 ⊢
    rw [Complex.re_ofReal_mul, Complex.im_ofReal_mul]
    exact ⟨mul_nonneg hr_pos.le hx1.1, by rw [← hx1.2, mul_zero]⟩

/-- Whenever `k₁ = k₂`, any two anchored Sobolev spaces `AnchoredSobolev k₁ p hab₁ hx₁` and
`AnchoredSobolev k₂ p hab₂ hx₂` are complex-linearly isometric and order isomorphic. -/
theorem exists_isComplexLinearIsometricOrderIso_of_eq
    (hab₁ : a₁ < b₁) (hab₂ : a₂ < b₂) (hx₁ : x₁ ∈ Set.Ioo a₁ b₁) (hx₂ : x₂ ∈ Set.Ioo a₂ b₂)
    (hk : k₁ = k₂) :
    ∃ Δ : AnchoredSobolev k₁ p hab₁ hx₁ ≃ₗᵢ[ℂ] AnchoredSobolev k₂ p hab₂ hx₂,
      NormedSpace.IsComplexLinearIsometricOrderIso Δ := by
  subst hk
  let J₁ := anchoredSobolevToLpEquiv k₁ (p := p) hab₁ hx₁
  let J₂ := anchoredSobolevToLpEquiv k₁ (p := p) hab₂ hx₂
  have hJ₁ := anchoredSobolevToLpEquiv_isOrderIso k₁ (p := p) hab₁ hx₁
  have hJ₂ := anchoredSobolevToLpEquiv_isOrderIso k₁ (p := p) hab₂ hx₂
  let Λ := affineLpOrderIso (p := p) a₁ b₁ a₂ b₂ hab₁ hab₂
  have hΛ := affineLpOrderIso_isOrderIso (p := p) a₁ b₁ a₂ b₂ hab₁ hab₂
  let Φ_fwd : Lp ℂ p (augmentedMeasure k₁ a₁ b₁) →ₗ[ℂ] Lp ℂ p (augmentedMeasure k₁ a₂ b₂) :=
    { toFun := fun u ↦
        ∑ j : Fin k₁, u (Sum.inl j) • atomCoord k₁ a₂ b₂ p j +
          contCoord k₁ a₂ b₂ p (Λ (pullbackInrComplexLp k₁ a₁ b₁ p u))
      map_add' := fun u₁ u₂ ↦ by
        simp only [apply_inl_eq_of_ae_eq (Lp.coeFn_add u₁ u₂), Pi.add_apply, add_smul,
          Finset.sum_add_distrib, pullbackInrComplexLp_add, map_add]
        abel
      map_smul' := fun c u ↦ by
        simp only [apply_inl_eq_of_ae_eq (Lp.coeFn_smul c u), Pi.smul_apply, smul_eq_mul,
          mul_smul, ← Finset.smul_sum, pullbackInrComplexLp_smul, map_smul, RingHom.id_apply,
          smul_add] }
  let Φ_bwd : Lp ℂ p (augmentedMeasure k₁ a₂ b₂) →ₗ[ℂ] Lp ℂ p (augmentedMeasure k₁ a₁ b₁) :=
    { toFun := fun v ↦
        ∑ j : Fin k₁, v (Sum.inl j) • atomCoord k₁ a₁ b₁ p j +
          contCoord k₁ a₁ b₁ p (Λ.symm (pullbackInrComplexLp k₁ a₂ b₂ p v))
      map_add' := fun v₁ v₂ ↦ by
        simp only [apply_inl_eq_of_ae_eq (Lp.coeFn_add v₁ v₂), Pi.add_apply, add_smul,
          Finset.sum_add_distrib, pullbackInrComplexLp_add, map_add]
        abel
      map_smul' := fun c v ↦ by
        simp only [apply_inl_eq_of_ae_eq (Lp.coeFn_smul c v), Pi.smul_apply, smul_eq_mul,
          mul_smul, ← Finset.smul_sum, pullbackInrComplexLp_smul, map_smul, RingHom.id_apply,
          smul_add] }
  have hsum_eval : ∀ (n m : ℕ) (c d : ℝ) (g : Fin n → Lp ℂ p (augmentedMeasure m c d)) (i : Fin m),
      (∑ r : Fin n, g r) (Sum.inl i) = ∑ r : Fin n, g r (Sum.inl i) := by
    intro n m c d g i
    induction n with
    | zero =>
      simp only [Finset.univ_eq_empty, Finset.sum_empty]
      rw [apply_inl_eq_of_ae_eq (Lp.coeFn_zero ℂ p _) i, Pi.zero_apply]
    | succ n ih =>
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ,
        apply_inl_eq_of_ae_eq (Lp.coeFn_add _ _) i, Pi.add_apply, ih]
  have hsum_inr : ∀ (n m : ℕ) (c d : ℝ) (g : Fin n → Lp ℂ p (augmentedMeasure m c d)),
      ∀ᵐ x ∂volume.restrict (intervalOpen c d : Set ℝ),
        (∑ r : Fin n, g r) (Sum.inr x) = ∑ r : Fin n, g r (Sum.inr x) := by
    intro n m c d g
    induction n with
    | zero =>
      simp only [Finset.univ_eq_empty, Finset.sum_empty]
      have hz := (ae_add_measure_iff.mp (Lp.coeFn_zero ℂ p (augmentedMeasure m c d))).2
      rw [MeasurableEmbedding.ae_map_iff MeasurableEmbedding.inr] at hz
      filter_upwards [hz] with x hx
      rw [hx, Pi.zero_apply]
    | succ n ih =>
      rw [Fin.sum_univ_succ]
      have ha := (ae_add_measure_iff.mp
        (Lp.coeFn_add (g 0) (∑ i : Fin n, g i.succ))).2
      rw [MeasurableEmbedding.ae_map_iff MeasurableEmbedding.inr] at ha
      filter_upwards [ha, ih (fun i ↦ g i.succ)] with x h1 h2
      rw [h1, Pi.add_apply, h2, Fin.sum_univ_succ]
  have hΦ_fwd_inl : ∀ (u : Lp ℂ p (augmentedMeasure k₁ a₁ b₁)) (i : Fin k₁),
      (Φ_fwd u) (Sum.inl i) = u (Sum.inl i) := fun u i ↦ by
    dsimp [Φ_fwd]
    change (∑ j : Fin k₁, u (Sum.inl j) • atomCoord k₁ a₂ b₂ p j +
      contCoord k₁ a₂ b₂ p (Λ (pullbackInrComplexLp k₁ a₁ b₁ p u))) (Sum.inl i) = u (Sum.inl i)
    rw [apply_inl_eq_of_ae_eq (Lp.coeFn_add _ _) i, Pi.add_apply, contCoord_apply_inl, add_zero,
      hsum_eval]
    have hterm : ∀ r : Fin k₁,
        (u (Sum.inl r) • atomCoord k₁ a₂ b₂ p r) (Sum.inl i) =
          if r = i then u (Sum.inl i) else 0 := fun r ↦ by
      rw [apply_inl_eq_of_ae_eq (Lp.coeFn_smul _ _) i, Pi.smul_apply, atomCoord_apply_inl,
        smul_eq_mul]
      by_cases hri : r = i
      · subst hri; simp
      · simp [hri, Ne.symm hri]
    simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hΦ_fwd_inr : ∀ u : Lp ℂ p (augmentedMeasure k₁ a₁ b₁),
      pullbackInrComplexLp k₁ a₂ b₂ p (Φ_fwd u) =
        Λ (pullbackInrComplexLp k₁ a₁ b₁ p u) := fun u ↦ by
    ext1
    have hadd := (ae_add_measure_iff.mp (Lp.coeFn_add
      (∑ j : Fin k₁, u (Sum.inl j) • atomCoord k₁ a₂ b₂ p j)
      (contCoord k₁ a₂ b₂ p (Λ (pullbackInrComplexLp k₁ a₁ b₁ p u))))).2
    have hsum_ae := hsum_inr k₁ k₁ a₂ b₂ (fun j : Fin k₁ ↦ u (Sum.inl j) • atomCoord k₁ a₂ b₂ p j)
    have hatoms_zero : ∀ᵐ x ∂volume.restrict (intervalOpen a₂ b₂ : Set ℝ),
        ∀ r : Fin k₁, (u (Sum.inl r) • atomCoord k₁ a₂ b₂ p r) (Sum.inr x) = 0 := by
      rw [Filter.eventually_all]
      intro r
      have hsc := (ae_add_measure_iff.mp
        (Lp.coeFn_smul (u (Sum.inl r)) (atomCoord k₁ a₂ b₂ p r))).2
      have hat := (ae_add_measure_iff.mp (coeFn_atomCoord k₁ a₂ b₂ p r)).2
      rw [MeasurableEmbedding.ae_map_iff MeasurableEmbedding.inr] at hsc hat
      filter_upwards [hsc, hat] with x hx1 hx2
      rw [hx1, Pi.smul_apply, hx2, Set.indicator_of_notMem (by simp), smul_zero]
    rw [MeasurableEmbedding.ae_map_iff MeasurableEmbedding.inr] at hadd
    filter_upwards [coeFn_pullbackInrComplexLp k₁ a₂ b₂ p (Φ_fwd u), hadd,
      contCoord_ae_inr k₁ a₂ b₂ p (Λ (pullbackInrComplexLp k₁ a₁ b₁ p u)), hsum_ae,
      hatoms_zero] with x h1 h2 h3 h4 h5
    rw [h1]
    change (∑ j : Fin k₁, u (Sum.inl j) • atomCoord k₁ a₂ b₂ p j +
      contCoord k₁ a₂ b₂ p (Λ (pullbackInrComplexLp k₁ a₁ b₁ p u))) (Sum.inr x) = _
    rw [h2, Pi.add_apply, h4, h3, Finset.sum_eq_zero (fun r _ ↦ h5 r), zero_add]
  have hΦ_bwd_inl : ∀ (v : Lp ℂ p (augmentedMeasure k₁ a₂ b₂)) (i : Fin k₁),
      (Φ_bwd v) (Sum.inl i) = v (Sum.inl i) := fun v i ↦ by
    dsimp [Φ_bwd]
    change (∑ j : Fin k₁, v (Sum.inl j) • atomCoord k₁ a₁ b₁ p j +
      contCoord k₁ a₁ b₁ p (Λ.symm (pullbackInrComplexLp k₁ a₂ b₂ p v))) (Sum.inl i) = v (Sum.inl i)
    rw [apply_inl_eq_of_ae_eq (Lp.coeFn_add _ _) i, Pi.add_apply, contCoord_apply_inl, add_zero,
      hsum_eval]
    have hterm : ∀ r : Fin k₁,
        (v (Sum.inl r) • atomCoord k₁ a₁ b₁ p r) (Sum.inl i) =
          if r = i then v (Sum.inl i) else 0 := fun r ↦ by
      rw [apply_inl_eq_of_ae_eq (Lp.coeFn_smul _ _) i, Pi.smul_apply, atomCoord_apply_inl,
        smul_eq_mul]
      by_cases hri : r = i
      · subst hri; simp
      · simp [hri, Ne.symm hri]
    simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hΦ_bwd_inr : ∀ v : Lp ℂ p (augmentedMeasure k₁ a₂ b₂),
      pullbackInrComplexLp k₁ a₁ b₁ p (Φ_bwd v) = Λ.symm (pullbackInrComplexLp k₁ a₂ b₂ p v) :=
    fun v ↦ by
      ext1
      have hadd := (ae_add_measure_iff.mp (Lp.coeFn_add
        (∑ j : Fin k₁, v (Sum.inl j) • atomCoord k₁ a₁ b₁ p j)
        (contCoord k₁ a₁ b₁ p (Λ.symm (pullbackInrComplexLp k₁ a₂ b₂ p v))))).2
      have hsum_ae := hsum_inr k₁ k₁ a₁ b₁ (fun j : Fin k₁ ↦ v (Sum.inl j) • atomCoord k₁ a₁ b₁ p j)
      have hatoms_zero : ∀ᵐ x ∂volume.restrict (intervalOpen a₁ b₁ : Set ℝ),
          ∀ r : Fin k₁, (v (Sum.inl r) • atomCoord k₁ a₁ b₁ p r) (Sum.inr x) = 0 := by
        rw [Filter.eventually_all]
        intro r
        have hsc := (ae_add_measure_iff.mp
          (Lp.coeFn_smul (v (Sum.inl r)) (atomCoord k₁ a₁ b₁ p r))).2
        have hat := (ae_add_measure_iff.mp (coeFn_atomCoord k₁ a₁ b₁ p r)).2
        rw [MeasurableEmbedding.ae_map_iff MeasurableEmbedding.inr] at hsc hat
        filter_upwards [hsc, hat] with x hx1 hx2
        rw [hx1, Pi.smul_apply, hx2, Set.indicator_of_notMem (by simp), smul_zero]
      rw [MeasurableEmbedding.ae_map_iff MeasurableEmbedding.inr] at hadd
      filter_upwards [coeFn_pullbackInrComplexLp k₁ a₁ b₁ p (Φ_bwd v), hadd,
        contCoord_ae_inr k₁ a₁ b₁ p (Λ.symm (pullbackInrComplexLp k₁ a₂ b₂ p v)), hsum_ae,
        hatoms_zero] with x h1 h2 h3 h4 h5
      rw [h1]
      change (∑ j : Fin k₁, v (Sum.inl j) • atomCoord k₁ a₁ b₁ p j +
        contCoord k₁ a₁ b₁ p (Λ.symm (pullbackInrComplexLp k₁ a₂ b₂ p v))) (Sum.inr x) = _
      rw [h2, Pi.add_apply, h4, h3, Finset.sum_eq_zero (fun r _ ↦ h5 r), zero_add]
  let Φ : Lp ℂ p (augmentedMeasure k₁ a₁ b₁) ≃ₗᵢ[ℂ] Lp ℂ p (augmentedMeasure k₁ a₂ b₂) :=
    { toFun := Φ_fwd
      invFun := Φ_bwd
      map_add' := Φ_fwd.map_add
      map_smul' := Φ_fwd.map_smul
      left_inv := fun u ↦ by
        dsimp [Φ_bwd]
        simp only [hΦ_fwd_inl, hΦ_fwd_inr, Λ.symm_apply_apply]
        have hdiff_inl : ∀ i : Fin k₁,
            (u - ∑ j : Fin k₁, u (Sum.inl j) • atomCoord k₁ a₁ b₁ p j) (Sum.inl i) = 0 :=
          fun i ↦ by
            rw [apply_inl_eq_of_ae_eq (Lp.coeFn_sub _ _) i, Pi.sub_apply, hsum_eval]
            have hterm : ∀ r : Fin k₁,
                (u (Sum.inl r) • atomCoord k₁ a₁ b₁ p r) (Sum.inl i) =
                  if r = i then u (Sum.inl i) else 0 := fun r ↦ by
              rw [apply_inl_eq_of_ae_eq (Lp.coeFn_smul _ _) i, Pi.smul_apply, atomCoord_apply_inl,
                smul_eq_mul]
              by_cases hri : r = i
              · subst hri; simp
              · simp [hri, Ne.symm hri]
            simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, sub_self]
        have hdiff_inr : pullbackInrComplexLp k₁ a₁ b₁ p
            (u - ∑ j : Fin k₁, u (Sum.inl j) • atomCoord k₁ a₁ b₁ p j) =
            pullbackInrComplexLp k₁ a₁ b₁ p u := by
          ext1
          have hsub := (ae_add_measure_iff.mp (Lp.coeFn_sub u
            (∑ j : Fin k₁, u (Sum.inl j) • atomCoord k₁ a₁ b₁ p j))).2
          have hsum_ae := hsum_inr k₁ k₁ a₁ b₁
            (fun j : Fin k₁ ↦ u (Sum.inl j) • atomCoord k₁ a₁ b₁ p j)
          have hatoms_zero : ∀ᵐ x ∂volume.restrict (intervalOpen a₁ b₁ : Set ℝ),
              ∀ r : Fin k₁, (u (Sum.inl r) • atomCoord k₁ a₁ b₁ p r) (Sum.inr x) = 0 := by
            rw [Filter.eventually_all]
            intro r
            have hsc := (ae_add_measure_iff.mp
              (Lp.coeFn_smul (u (Sum.inl r)) (atomCoord k₁ a₁ b₁ p r))).2
            have hat := (ae_add_measure_iff.mp (coeFn_atomCoord k₁ a₁ b₁ p r)).2
            rw [MeasurableEmbedding.ae_map_iff MeasurableEmbedding.inr] at hsc hat
            filter_upwards [hsc, hat] with x hx1 hx2
            rw [hx1, Pi.smul_apply, hx2, Set.indicator_of_notMem (by simp), smul_zero]
          rw [MeasurableEmbedding.ae_map_iff MeasurableEmbedding.inr] at hsub
          filter_upwards [coeFn_pullbackInrComplexLp k₁ a₁ b₁ p _,
            coeFn_pullbackInrComplexLp k₁ a₁ b₁ p u, hsub, hsum_ae, hatoms_zero]
            with x h1 h2 h3 h4 h5
          rw [h1, h2, h3, Pi.sub_apply, h4, Finset.sum_eq_zero (fun r _ ↦ h5 r), sub_zero]
        have hcont := contCoord_pullbackInrComplexLp_of_apply_inl_eq_zero k₁ a₁ b₁ p hdiff_inl
        rw [hdiff_inr] at hcont
        rw [hcont, add_sub_cancel]
      right_inv := fun v ↦ by
        dsimp [Φ_fwd]
        simp only [hΦ_bwd_inl, hΦ_bwd_inr, Λ.apply_symm_apply]
        have hdiff_inl : ∀ i : Fin k₁,
            (v - ∑ j : Fin k₁, v (Sum.inl j) • atomCoord k₁ a₂ b₂ p j) (Sum.inl i) = 0 :=
          fun i ↦ by
            rw [apply_inl_eq_of_ae_eq (Lp.coeFn_sub _ _) i, Pi.sub_apply, hsum_eval]
            have hterm : ∀ r : Fin k₁,
                (v (Sum.inl r) • atomCoord k₁ a₂ b₂ p r) (Sum.inl i) =
                  if r = i then v (Sum.inl i) else 0 := fun r ↦ by
              rw [apply_inl_eq_of_ae_eq (Lp.coeFn_smul _ _) i, Pi.smul_apply, atomCoord_apply_inl,
                smul_eq_mul]
              by_cases hri : r = i
              · subst hri; simp
              · simp [hri, Ne.symm hri]
            simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, sub_self]
        have hdiff_inr : pullbackInrComplexLp k₁ a₂ b₂ p
            (v - ∑ j : Fin k₁, v (Sum.inl j) • atomCoord k₁ a₂ b₂ p j) =
            pullbackInrComplexLp k₁ a₂ b₂ p v := by
          ext1
          have hsub := (ae_add_measure_iff.mp (Lp.coeFn_sub v
            (∑ j : Fin k₁, v (Sum.inl j) • atomCoord k₁ a₂ b₂ p j))).2
          have hsum_ae := hsum_inr k₁ k₁ a₂ b₂
            (fun j : Fin k₁ ↦ v (Sum.inl j) • atomCoord k₁ a₂ b₂ p j)
          have hatoms_zero : ∀ᵐ x ∂volume.restrict (intervalOpen a₂ b₂ : Set ℝ),
              ∀ r : Fin k₁, (v (Sum.inl r) • atomCoord k₁ a₂ b₂ p r) (Sum.inr x) = 0 := by
            rw [Filter.eventually_all]
            intro r
            have hsc := (ae_add_measure_iff.mp
              (Lp.coeFn_smul (v (Sum.inl r)) (atomCoord k₁ a₂ b₂ p r))).2
            have hat := (ae_add_measure_iff.mp (coeFn_atomCoord k₁ a₂ b₂ p r)).2
            rw [MeasurableEmbedding.ae_map_iff MeasurableEmbedding.inr] at hsc hat
            filter_upwards [hsc, hat] with x hx1 hx2
            rw [hx1, Pi.smul_apply, hx2, Set.indicator_of_notMem (by simp), smul_zero]
          rw [MeasurableEmbedding.ae_map_iff MeasurableEmbedding.inr] at hsub
          filter_upwards [coeFn_pullbackInrComplexLp k₁ a₂ b₂ p _,
            coeFn_pullbackInrComplexLp k₁ a₂ b₂ p v, hsub, hsum_ae, hatoms_zero]
            with x h1 h2 h3 h4 h5
          rw [h1, h2, h3, Pi.sub_apply, h4, Finset.sum_eq_zero (fun r _ ↦ h5 r), sub_zero]
        have hcont := contCoord_pullbackInrComplexLp_of_apply_inl_eq_zero k₁ a₂ b₂ p hdiff_inl
        rw [hdiff_inr] at hcont
        rw [hcont, add_sub_cancel]
      norm_map' := fun u ↦ by
        let f₁ : AnchoredSobolev k₁ p hab₁ hx₁ := J₁.symm u
        let f₂ : AnchoredSobolev k₁ p hab₂ hx₂ := J₂.symm (Φ_fwd u)
        have hf₁_eq : J₁ f₁ = u := J₁.apply_symm_apply u
        have hf₂_eq : J₂ f₂ = Φ_fwd u := J₂.apply_symm_apply (Φ_fwd u)
        have hpts_eq : ∀ j : Fin k₁, f₂.derivAt j = f₁.derivAt j := fun j ↦ by
          rw [← toLpLinear_apply_inl k₁ hab₂ hx₂ f₂ j, ← anchoredSobolevToLpEquiv_apply, hf₂_eq,
            hΦ_fwd_inl, ← hf₁_eq, anchoredSobolevToLpEquiv_apply, toLpLinear_apply_inl]
        have htop_eq : f₂.topDeriv = Λ f₁.topDeriv := by
          have h1 : pullbackInrComplexLp k₁ a₂ b₂ p (J₂ f₂) = f₂.topDeriv := by
            rw [anchoredSobolevToLpEquiv_apply, toLpLinear_apply]
            ext1
            have hadd := (ae_add_measure_iff.mp (Lp.coeFn_add
              (∑ j : Fin k₁, f₂.derivAt j • atomCoord k₁ a₂ b₂ p j)
              (contCoord k₁ a₂ b₂ p f₂.topDeriv))).2
            have hsum_ae := hsum_inr k₁ k₁ a₂ b₂
              (fun j : Fin k₁ ↦ f₂.derivAt j • atomCoord k₁ a₂ b₂ p j)
            have hatoms_zero : ∀ᵐ x ∂volume.restrict (intervalOpen a₂ b₂ : Set ℝ),
                ∀ r : Fin k₁, (f₂.derivAt r • atomCoord k₁ a₂ b₂ p r) (Sum.inr x) = 0 := by
              rw [Filter.eventually_all]
              intro r
              have hsc := (ae_add_measure_iff.mp
                (Lp.coeFn_smul (f₂.derivAt r) (atomCoord k₁ a₂ b₂ p r))).2
              have hat := (ae_add_measure_iff.mp (coeFn_atomCoord k₁ a₂ b₂ p r)).2
              rw [MeasurableEmbedding.ae_map_iff MeasurableEmbedding.inr] at hsc hat
              filter_upwards [hsc, hat] with x hx1 hx2
              rw [hx1, Pi.smul_apply, hx2, Set.indicator_of_notMem (by simp), smul_zero]
            rw [MeasurableEmbedding.ae_map_iff MeasurableEmbedding.inr] at hadd
            filter_upwards [coeFn_pullbackInrComplexLp k₁ a₂ b₂ p
              (∑ j : Fin k₁, f₂.derivAt j • atomCoord k₁ a₂ b₂ p j +
                contCoord k₁ a₂ b₂ p f₂.topDeriv), hadd,
              contCoord_ae_inr k₁ a₂ b₂ p f₂.topDeriv, hsum_ae, hatoms_zero]
              with x hx1 hx2 hx3 hx4 hx5
            rw [hx1]
            rw [hx2, Pi.add_apply, hx4, hx3, Finset.sum_eq_zero (fun r _ ↦ hx5 r), zero_add]
          have h2 : pullbackInrComplexLp k₁ a₁ b₁ p (J₁ f₁) = f₁.topDeriv := by
            rw [anchoredSobolevToLpEquiv_apply, toLpLinear_apply]
            ext1
            have hadd := (ae_add_measure_iff.mp (Lp.coeFn_add
              (∑ j : Fin k₁, f₁.derivAt j • atomCoord k₁ a₁ b₁ p j)
              (contCoord k₁ a₁ b₁ p f₁.topDeriv))).2
            have hsum_ae := hsum_inr k₁ k₁ a₁ b₁
              (fun j : Fin k₁ ↦ f₁.derivAt j • atomCoord k₁ a₁ b₁ p j)
            have hatoms_zero : ∀ᵐ x ∂volume.restrict (intervalOpen a₁ b₁ : Set ℝ),
                ∀ r : Fin k₁, (f₁.derivAt r • atomCoord k₁ a₁ b₁ p r) (Sum.inr x) = 0 := by
              rw [Filter.eventually_all]
              intro r
              have hsc := (ae_add_measure_iff.mp
                (Lp.coeFn_smul (f₁.derivAt r) (atomCoord k₁ a₁ b₁ p r))).2
              have hat := (ae_add_measure_iff.mp (coeFn_atomCoord k₁ a₁ b₁ p r)).2
              rw [MeasurableEmbedding.ae_map_iff MeasurableEmbedding.inr] at hsc hat
              filter_upwards [hsc, hat] with x hx1 hx2
              rw [hx1, Pi.smul_apply, hx2, Set.indicator_of_notMem (by simp), smul_zero]
            rw [MeasurableEmbedding.ae_map_iff MeasurableEmbedding.inr] at hadd
            filter_upwards [coeFn_pullbackInrComplexLp k₁ a₁ b₁ p
              (∑ j : Fin k₁, f₁.derivAt j • atomCoord k₁ a₁ b₁ p j +
                contCoord k₁ a₁ b₁ p f₁.topDeriv), hadd,
              contCoord_ae_inr k₁ a₁ b₁ p f₁.topDeriv, hsum_ae, hatoms_zero]
              with x hx1 hx2 hx3 hx4 hx5
            rw [hx1]
            rw [hx2, Pi.add_apply, hx4, hx3, Finset.sum_eq_zero (fun r _ ↦ hx5 r), zero_add]
          rw [← h1, hf₂_eq, hΦ_fwd_inr, ← hf₁_eq, h2]
        have hnorm_f : ‖f₂‖ = ‖f₁‖ := by
          by_cases hp_top : p = ⊤
          · rw [AnchoredSobolev.norm_eq_top k₁ hab₂ hx₂ hp_top f₂,
              AnchoredSobolev.norm_eq_top k₁ hab₁ hx₁ hp_top f₁]
            simp only [hpts_eq, htop_eq, Λ.norm_map]
          · rw [AnchoredSobolev.norm_eq_of_ne_top k₁ hab₂ hx₂ hp_top f₂,
              AnchoredSobolev.norm_eq_of_ne_top k₁ hab₁ hx₁ hp_top f₁]
            simp only [hpts_eq, htop_eq, Λ.norm_map]
        calc ‖Φ_fwd u‖ = ‖J₂ f₂‖ := by rw [hf₂_eq]
          _ = ‖f₂‖ := J₂.norm_map f₂
          _ = ‖f₁‖ := hnorm_f
          _ = ‖J₁ f₁‖ := (J₁.norm_map f₁).symm
          _ = ‖u‖ := by rw [hf₁_eq] }
  have hΦ_order : NormedSpace.IsComplexLinearIsometricOrderIso Φ := fun u ↦ by
    have h1 : 0 ≤ Φ u ↔ (∀ j : Fin k₁, (0 : ℂ) ≤ (Φ u) (Sum.inl j)) ∧
        0 ≤ pullbackInrComplexLp k₁ a₂ b₂ p (Φ u) := by
      rw [← Lp.coeFn_nonneg]
      let φ₁ : Fin k₁ ⊕ ℝ → ℂ := ⇑(Φ u)
      change (∀ᵐ x ∂augmentedMeasure k₁ a₂ b₂, (0 : ℂ) ≤ φ₁ x) ↔ _
      conv_lhs => rw [augmentedMeasure_def]
      rw [ae_add_measure_iff,
        MeasurableEmbedding.ae_map_iff (MeasurableEmbedding.inl (α := Fin k₁) (β := ℝ)),
        Measure.ae_count_iff,
        MeasurableEmbedding.ae_map_iff (MeasurableEmbedding.inr (α := Fin k₁) (β := ℝ))]
      refine ⟨fun ⟨hl, hr⟩ ↦ ⟨fun j ↦ hl j, ?_⟩, fun ⟨hl, hr⟩ ↦ ⟨fun j ↦ hl j, ?_⟩⟩
      · rw [← Lp.coeFn_nonneg]
        filter_upwards [hr, coeFn_pullbackInrComplexLp k₁ a₂ b₂ p (Φ u)] with x hx1 hx2
        change (0 : ℂ) ≤ (pullbackInrComplexLp k₁ a₂ b₂ p (Φ u)) x
        rw [hx2]
        exact hx1
      · rw [← Lp.coeFn_nonneg] at hr
        filter_upwards [hr, coeFn_pullbackInrComplexLp k₁ a₂ b₂ p (Φ u)] with x hx1 hx2
        change (0 : ℂ) ≤ (Φ u) (Sum.inr x)
        rw [← hx2]
        exact hx1
    have h2 : 0 ≤ u ↔ (∀ j : Fin k₁, (0 : ℂ) ≤ u (Sum.inl j)) ∧
        0 ≤ pullbackInrComplexLp k₁ a₁ b₁ p u := by
      rw [← Lp.coeFn_nonneg]
      let φ₁ : Fin k₁ ⊕ ℝ → ℂ := ⇑u
      change (∀ᵐ x ∂augmentedMeasure k₁ a₁ b₁, (0 : ℂ) ≤ φ₁ x) ↔ _
      conv_lhs => rw [augmentedMeasure_def]
      rw [ae_add_measure_iff,
        MeasurableEmbedding.ae_map_iff (MeasurableEmbedding.inl (α := Fin k₁) (β := ℝ)),
        Measure.ae_count_iff,
        MeasurableEmbedding.ae_map_iff (MeasurableEmbedding.inr (α := Fin k₁) (β := ℝ))]
      refine ⟨fun ⟨hl, hr⟩ ↦ ⟨fun j ↦ hl j, ?_⟩, fun ⟨hl, hr⟩ ↦ ⟨fun j ↦ hl j, ?_⟩⟩
      · rw [← Lp.coeFn_nonneg]
        filter_upwards [hr, coeFn_pullbackInrComplexLp k₁ a₁ b₁ p u] with x hx1 hx2
        change (0 : ℂ) ≤ (pullbackInrComplexLp k₁ a₁ b₁ p u) x
        rw [hx2]
        exact hx1
      · rw [← Lp.coeFn_nonneg] at hr
        filter_upwards [hr, coeFn_pullbackInrComplexLp k₁ a₁ b₁ p u] with x hx1 hx2
        change (0 : ℂ) ≤ u (Sum.inr x)
        rw [← hx2]
        exact hx1
    rw [h1, h2]
    change (∀ j : Fin k₁, (0 : ℂ) ≤ (Φ_fwd u) (Sum.inl j)) ∧
        0 ≤ pullbackInrComplexLp k₁ a₂ b₂ p (Φ_fwd u) ↔ _
    simp only [hΦ_fwd_inl, hΦ_fwd_inr]
    dsimp only [Λ]
    exact and_congr_right fun _ ↦ hΛ (pullbackInrComplexLp k₁ a₁ b₁ p u)
  refine ⟨J₁.trans (Φ.trans J₂.symm), hJ₁.trans (hΦ_order.trans hJ₂.symm)⟩

/-- Any complex-linear isometric order isomorphism restricts to a surjective isometry between
positive unit spheres. -/
def positiveUnitSphereIsometryEquiv_of_isOrderIso
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [PartialOrder E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [PartialOrder F]
    {Φ : E ≃ₗᵢ[ℂ] F} (hΦ : NormedSpace.IsComplexLinearIsometricOrderIso Φ) :
    NormedSpace.positiveUnitSphere E ≃ᵢ NormedSpace.positiveUnitSphere F :=
  hΦ.positiveUnitSphereIsometryEquiv

/-- Any complex-linear isometric order isomorphism restricts to a surjective phase-isometry between
positive unit spheres. -/
theorem exists_positiveUnitSpherePhaseIsometry_of_isOrderIso
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [PartialOrder E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [PartialOrder F]
    {Φ : E ≃ₗᵢ[ℂ] F} (hΦ : NormedSpace.IsComplexLinearIsometricOrderIso Φ) :
    ∃ T : NormedSpace.positiveUnitSphere E → NormedSpace.positiveUnitSphere F,
      Function.Surjective T ∧ NormedSpace.IsPhaseIsometry T :=
  ⟨hΦ.restrictPositiveUnitSphere, hΦ.surjective_restrictPositiveUnitSphere,
    hΦ.isPhaseIsometry_restrictPositiveUnitSphere⟩

/-- Any complex-linear isometric order isomorphism restricts to a surjective norm-additive map
between positive unit spheres. -/
theorem exists_positiveUnitSphereNormAdditive_of_isOrderIso
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [PartialOrder E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [PartialOrder F]
    {Φ : E ≃ₗᵢ[ℂ] F} (hΦ : NormedSpace.IsComplexLinearIsometricOrderIso Φ) :
    ∃ φ : NormedSpace.positiveUnitSphere E → NormedSpace.positiveUnitSphere F,
      Function.Surjective φ ∧ NormedSpace.IsNormAdditiveMap φ :=
  ⟨hΦ.restrictPositiveUnitSphere, hΦ.surjective_restrictPositiveUnitSphere,
    hΦ.isNormAdditiveMap_restrictPositiveUnitSphere⟩

private lemma norm_sub_le_norm_sub_circle_mul {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (α : Circle) :
    ‖(a : ℂ) - (b : ℂ)‖ ≤ ‖(a : ℂ) - (α : ℂ) * (b : ℂ)‖ := by
  have hα_norm : ‖(α : ℂ)‖ = 1 := mem_sphere_zero_iff_norm.mp α.2
  have hα_sq : (α : ℂ).re ^ 2 + (α : ℂ).im ^ 2 = 1 := by
    have hc := Complex.sq_norm (α : ℂ)
    rw [Complex.normSq_apply, hα_norm, one_pow, ← sq, ← sq] at hc
    exact hc.symm
  have hα_re_le : (α : ℂ).re ≤ 1 := by
    nlinarith [sq_nonneg ((α : ℂ).re - 1), sq_nonneg (α : ℂ).im]
  have h1 : ‖(a : ℂ) - (b : ℂ)‖ ^ 2 = (a - b) ^ 2 := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have h2 : ‖(a : ℂ) - (α : ℂ) * (b : ℂ)‖ ^ 2 =
      (a - (α : ℂ).re * b) ^ 2 + ((α : ℂ).im * b) ^ 2 := by
    have hc := Complex.sq_norm ((a : ℂ) - (α : ℂ) * (b : ℂ))
    rw [Complex.normSq_apply] at hc
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, mul_zero,
      sub_zero, Complex.sub_im, Complex.mul_im, zero_add, zero_sub, neg_sq, ← sq] at hc
    exact hc
  have hid : (a - (α : ℂ).re * b) ^ 2 + ((α : ℂ).im * b) ^ 2 =
      (a - b) ^ 2 + 2 * (a * b * (1 - (α : ℂ).re)) := by
    linear_combination b ^ 2 * hα_sq
  have hsq : ‖(a : ℂ) - (b : ℂ)‖ ^ 2 ≤ ‖(a : ℂ) - (α : ℂ) * (b : ℂ)‖ ^ 2 := by
    rw [h1, h2, hid]
    linarith [mul_nonneg (mul_nonneg ha hb) (sub_nonneg.mpr hα_re_le)]
  exact le_of_sq_le_sq hsq (norm_nonneg _)

private lemma norm_sub_circle_mul_le_norm_add {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (α : Circle) :
    ‖(a : ℂ) - (α : ℂ) * (b : ℂ)‖ ≤ ‖(a : ℂ) + (b : ℂ)‖ := by
  have hα_norm : ‖(α : ℂ)‖ = 1 := mem_sphere_zero_iff_norm.mp α.2
  have hα_sq : (α : ℂ).re ^ 2 + (α : ℂ).im ^ 2 = 1 := by
    have hc := Complex.sq_norm (α : ℂ)
    rw [Complex.normSq_apply, hα_norm, one_pow, ← sq, ← sq] at hc
    exact hc.symm
  have hα_re_ge : -1 ≤ (α : ℂ).re := by
    nlinarith [sq_nonneg ((α : ℂ).re + 1), sq_nonneg (α : ℂ).im]
  have h1 : ‖(a : ℂ) + (b : ℂ)‖ ^ 2 = (a + b) ^ 2 := by
    rw [← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have h2 : ‖(a : ℂ) - (α : ℂ) * (b : ℂ)‖ ^ 2 =
      (a - (α : ℂ).re * b) ^ 2 + ((α : ℂ).im * b) ^ 2 := by
    have hc := Complex.sq_norm ((a : ℂ) - (α : ℂ) * (b : ℂ))
    rw [Complex.normSq_apply] at hc
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, mul_zero,
      sub_zero, Complex.sub_im, Complex.mul_im, zero_add, zero_sub, neg_sq, ← sq] at hc
    exact hc
  have hid : (a - (α : ℂ).re * b) ^ 2 + ((α : ℂ).im * b) ^ 2 =
      (a + b) ^ 2 - 2 * (a * b * (1 + (α : ℂ).re)) := by
    linear_combination b ^ 2 * hα_sq
  have hsq : ‖(a : ℂ) - (α : ℂ) * (b : ℂ)‖ ^ 2 ≤ ‖(a : ℂ) + (b : ℂ)‖ ^ 2 := by
    rw [h1, h2, hid]
    have hnonneg : 0 ≤ 1 + (α : ℂ).re := by linarith
    linarith [mul_nonneg (mul_nonneg ha hb) hnonneg]
  exact le_of_sq_le_sq hsq (norm_nonneg _)

private lemma norm_sub_le_norm_sub_circle_anchoredSobolev
    {f g : AnchoredSobolev k p hab₁ hx₁} (hf : 0 ≤ f) (hg : 0 ≤ g) (α : Circle) :
    ‖f - g‖ ≤ ‖f - (α : ℂ) • g‖ ∧ ‖f - (α : ℂ) • g‖ ≤ ‖f + g‖ := by
  have hpts_le : ∀ j : Fin k,
      ‖(f - g).derivAt j‖ ≤ ‖(f - (α : ℂ) • g).derivAt j‖ ∧
        ‖(f - (α : ℂ) • g).derivAt j‖ ≤ ‖(f + g).derivAt j‖ := fun j ↦ by
    have hfj := ((AnchoredSobolev.nonneg_iff).mp hf).1 j
    have hgj := ((AnchoredSobolev.nonneg_iff).mp hg).1 j
    have hfeq : f.derivAt j = ((f.derivAt j).re : ℂ) := by
      apply Complex.ext
      · simp
      · simp [(Complex.nonneg_iff.mp hfj).2]
    have hgeq : g.derivAt j = ((g.derivAt j).re : ℂ) := by
      apply Complex.ext
      · simp
      · simp [(Complex.nonneg_iff.mp hgj).2]
    have hsub1 : (f - g).derivAt j = f.derivAt j - g.derivAt j := by
      rw [sub_eq_add_neg, AnchoredSobolev.derivAt_add, ← neg_one_smul ℂ g,
        AnchoredSobolev.derivAt_smul]
      ring
    have hsub2 : (f - (α : ℂ) • g).derivAt j = f.derivAt j - (α : ℂ) • g.derivAt j := by
      rw [sub_eq_add_neg, AnchoredSobolev.derivAt_add, ← neg_one_smul ℂ ((α : ℂ) • g),
        AnchoredSobolev.derivAt_smul, AnchoredSobolev.derivAt_smul]
      simp only [smul_eq_mul]
      ring
    rw [hsub1, hsub2, AnchoredSobolev.derivAt_add, hfeq, hgeq, smul_eq_mul]
    exact ⟨norm_sub_le_norm_sub_circle_mul (Complex.nonneg_iff.mp hfj).1
        (Complex.nonneg_iff.mp hgj).1 α,
      norm_sub_circle_mul_le_norm_add (Complex.nonneg_iff.mp hfj).1
        (Complex.nonneg_iff.mp hgj).1 α⟩
  have htop_le :
      ‖(f - g).topDeriv‖ ≤ ‖(f - (α : ℂ) • g).topDeriv‖ ∧
        ‖(f - (α : ℂ) • g).topDeriv‖ ≤ ‖(f + g).topDeriv‖ := by
    have hftop := ((AnchoredSobolev.nonneg_iff).mp hf).2
    have hgtop := ((AnchoredSobolev.nonneg_iff).mp hg).2
    rw [← Lp.coeFn_nonneg] at hftop hgtop
    have hsub1 : (f - g).topDeriv = f.topDeriv - g.topDeriv := by
      rw [sub_eq_add_neg, AnchoredSobolev.topDeriv_add, ← neg_one_smul ℂ g,
        AnchoredSobolev.topDeriv_smul, neg_one_smul, ← sub_eq_add_neg]
    have hsub2 : (f - (α : ℂ) • g).topDeriv = f.topDeriv - (α : ℂ) • g.topDeriv := by
      rw [sub_eq_add_neg, AnchoredSobolev.topDeriv_add, ← neg_one_smul ℂ ((α : ℂ) • g),
        AnchoredSobolev.topDeriv_smul, AnchoredSobolev.topDeriv_smul, neg_one_smul,
        ← sub_eq_add_neg]
    rw [hsub1, hsub2, AnchoredSobolev.topDeriv_add]
    have hae1 : ∀ᵐ x ∂volume.restrict (intervalOpen a₁ b₁ : Set ℝ),
        ‖(f.topDeriv - g.topDeriv) x‖ ≤ ‖(f.topDeriv - (α : ℂ) • g.topDeriv) x‖ := by
      filter_upwards [hftop, hgtop, Lp.coeFn_sub f.topDeriv g.topDeriv,
        Lp.coeFn_sub f.topDeriv ((α : ℂ) • g.topDeriv),
        Lp.coeFn_smul (α : ℂ) g.topDeriv] with x hfx hgx h1 h2 h3
      rw [h1, Pi.sub_apply, h2, Pi.sub_apply, h3, Pi.smul_apply, smul_eq_mul]
      have hfeq : f.topDeriv x = ((f.topDeriv x).re : ℂ) := by
        apply Complex.ext <;> simp [(Complex.nonneg_iff.mp hfx).2]
      have hgeq : g.topDeriv x = ((g.topDeriv x).re : ℂ) := by
        apply Complex.ext <;> simp [(Complex.nonneg_iff.mp hgx).2]
      rw [hfeq, hgeq]
      exact norm_sub_le_norm_sub_circle_mul (Complex.nonneg_iff.mp hfx).1
        (Complex.nonneg_iff.mp hgx).1 α
    have hae2 : ∀ᵐ x ∂volume.restrict (intervalOpen a₁ b₁ : Set ℝ),
        ‖(f.topDeriv - (α : ℂ) • g.topDeriv) x‖ ≤ ‖(f.topDeriv + g.topDeriv) x‖ := by
      filter_upwards [hftop, hgtop, Lp.coeFn_sub f.topDeriv ((α : ℂ) • g.topDeriv),
        Lp.coeFn_add f.topDeriv g.topDeriv, Lp.coeFn_smul (α : ℂ) g.topDeriv]
        with x hfx hgx h1 h2 h3
      rw [h1, Pi.sub_apply, h2, Pi.add_apply, h3, Pi.smul_apply, smul_eq_mul]
      have hfeq : f.topDeriv x = ((f.topDeriv x).re : ℂ) := by
        apply Complex.ext <;> simp [(Complex.nonneg_iff.mp hfx).2]
      have hgeq : g.topDeriv x = ((g.topDeriv x).re : ℂ) := by
        apply Complex.ext <;> simp [(Complex.nonneg_iff.mp hgx).2]
      rw [hfeq, hgeq]
      exact norm_sub_circle_mul_le_norm_add (Complex.nonneg_iff.mp hfx).1
        (Complex.nonneg_iff.mp hgx).1 α
    have hnorm_le : ∀ {u v : Lp ℂ p (volume.restrict (intervalOpen a₁ b₁ : Set ℝ))},
        (∀ᵐ x ∂volume.restrict (intervalOpen a₁ b₁ : Set ℝ), ‖u x‖ ≤ ‖v x‖) → ‖u‖ ≤ ‖v‖ := by
      intro u v huv
      rw [Lp.norm_def, Lp.norm_def]
      exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top v)
        (eLpNorm_mono_ae (Lp.aestronglyMeasurable u) huv)
    exact ⟨hnorm_le hae1, hnorm_le hae2⟩
  by_cases hp_top : p = ⊤
  · rw [AnchoredSobolev.norm_eq_top k hab₁ hx₁ hp_top (f - g),
      AnchoredSobolev.norm_eq_top k hab₁ hx₁ hp_top (f - (α : ℂ) • g),
      AnchoredSobolev.norm_eq_top k hab₁ hx₁ hp_top (f + g)]
    refine ⟨max_le_max (NNReal.coe_le_coe.mpr (Finset.sup_le fun j _ ↦ ?_)) htop_le.1,
      max_le_max (NNReal.coe_le_coe.mpr (Finset.sup_le fun j _ ↦ ?_)) htop_le.2⟩
    · exact le_trans (hpts_le j).1
        (Finset.le_sup (f := fun i : Fin k ↦ ‖(f - (α : ℂ) • g).derivAt i‖₊) (Finset.mem_univ j))
    · exact le_trans (hpts_le j).2
        (Finset.le_sup (f := fun i : Fin k ↦ ‖(f + g).derivAt i‖₊) (Finset.mem_univ j))
  · have hp_pos : 0 < p.toReal :=
      ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp_top
    rw [AnchoredSobolev.norm_eq_of_ne_top k hab₁ hx₁ hp_top (f - g),
      AnchoredSobolev.norm_eq_of_ne_top k hab₁ hx₁ hp_top (f - (α : ℂ) • g),
      AnchoredSobolev.norm_eq_of_ne_top k hab₁ hx₁ hp_top (f + g)]
    refine ⟨Real.rpow_le_rpow (by positivity) ?_ (by positivity),
      Real.rpow_le_rpow (by positivity) ?_ (by positivity)⟩
    · exact add_le_add
        (Finset.sum_le_sum fun j _ ↦
          Real.rpow_le_rpow (norm_nonneg _) (hpts_le j).1 hp_pos.le)
        (Real.rpow_le_rpow (norm_nonneg _) htop_le.1 hp_pos.le)
    · exact add_le_add
        (Finset.sum_le_sum fun j _ ↦
          Real.rpow_le_rpow (norm_nonneg _) (hpts_le j).2 hp_pos.le)
        (Real.rpow_le_rpow (norm_nonneg _) htop_le.2 hp_pos.le)

/-- Every phase-isometry `T` between positive unit spheres of anchored Sobolev spaces is both an
isometry and a norm-additive map (`1 ≤ p ≤ ∞`). -/
theorem isometry_and_isNormAdditive_of_isPhaseIsometry
    {T : NormedSpace.positiveUnitSphere (AnchoredSobolev k₁ p hab₁ hx₁) →
      NormedSpace.positiveUnitSphere (AnchoredSobolev k₂ p hab₂ hx₂)}
    (hT : NormedSpace.IsPhaseIsometry T) :
    Isometry T ∧ NormedSpace.IsNormAdditiveMap T := by
  have hboth : ∀ f g : NormedSpace.positiveUnitSphere (AnchoredSobolev k₁ p hab₁ hx₁),
      ‖(T f : AnchoredSobolev k₂ p hab₂ hx₂) - (T g : AnchoredSobolev k₂ p hab₂ hx₂)‖ =
        ‖(f : AnchoredSobolev k₁ p hab₁ hx₁) - (g : AnchoredSobolev k₁ p hab₁ hx₁)‖ ∧
      ‖(T f : AnchoredSobolev k₂ p hab₂ hx₂) + (T g : AnchoredSobolev k₂ p hab₂ hx₂)‖ =
        ‖(f : AnchoredSobolev k₁ p hab₁ hx₁) + (g : AnchoredSobolev k₁ p hab₁ hx₁)‖ := by
    intro f g
    have hset := hT f g
    have hmem_sub_T :
        ‖(T f : AnchoredSobolev k₂ p hab₂ hx₂) - (T g : AnchoredSobolev k₂ p hab₂ hx₂)‖ ∈
          {r : ℝ | ∃ α : Circle, ‖(T f : AnchoredSobolev k₂ p hab₂ hx₂) -
            (α : ℂ) • (T g : AnchoredSobolev k₂ p hab₂ hx₂)‖ = r} :=
      ⟨1, by simp⟩
    rw [hset] at hmem_sub_T
    obtain ⟨α₁, hα₁⟩ := hmem_sub_T
    have hle1 : ‖(f : AnchoredSobolev k₁ p hab₁ hx₁) - (g : AnchoredSobolev k₁ p hab₁ hx₁)‖ ≤
        ‖(T f : AnchoredSobolev k₂ p hab₂ hx₂) - (T g : AnchoredSobolev k₂ p hab₂ hx₂)‖ := by
      rw [← hα₁]
      exact (norm_sub_le_norm_sub_circle_anchoredSobolev f.2.2 g.2.2 α₁).1
    have hmem_sub_fg : ‖(f : AnchoredSobolev k₁ p hab₁ hx₁) - (g : AnchoredSobolev k₁ p hab₁ hx₁)‖ ∈
        {r : ℝ | ∃ α : Circle, ‖(f : AnchoredSobolev k₁ p hab₁ hx₁) -
          (α : ℂ) • (g : AnchoredSobolev k₁ p hab₁ hx₁)‖ = r} :=
      ⟨1, by simp⟩
    rw [← hset] at hmem_sub_fg
    obtain ⟨α₂, hα₂⟩ := hmem_sub_fg
    have hle2 : ‖(T f : AnchoredSobolev k₂ p hab₂ hx₂) - (T g : AnchoredSobolev k₂ p hab₂ hx₂)‖ ≤
        ‖(f : AnchoredSobolev k₁ p hab₁ hx₁) - (g : AnchoredSobolev k₁ p hab₁ hx₁)‖ := by
      rw [← hα₂]
      exact (norm_sub_le_norm_sub_circle_anchoredSobolev (T f).2.2 (T g).2.2 α₂).1
    have hmem_add_T :
        ‖(T f : AnchoredSobolev k₂ p hab₂ hx₂) + (T g : AnchoredSobolev k₂ p hab₂ hx₂)‖ ∈
          {r : ℝ | ∃ α : Circle, ‖(T f : AnchoredSobolev k₂ p hab₂ hx₂) -
            (α : ℂ) • (T g : AnchoredSobolev k₂ p hab₂ hx₂)‖ = r} :=
      ⟨-1, by simp [sub_neg_eq_add]⟩
    rw [hset] at hmem_add_T
    obtain ⟨β₁, hβ₁⟩ := hmem_add_T
    have hle3 : ‖(T f : AnchoredSobolev k₂ p hab₂ hx₂) + (T g : AnchoredSobolev k₂ p hab₂ hx₂)‖ ≤
        ‖(f : AnchoredSobolev k₁ p hab₁ hx₁) + (g : AnchoredSobolev k₁ p hab₁ hx₁)‖ := by
      rw [← hβ₁]
      exact (norm_sub_le_norm_sub_circle_anchoredSobolev f.2.2 g.2.2 β₁).2
    have hmem_add_fg : ‖(f : AnchoredSobolev k₁ p hab₁ hx₁) + (g : AnchoredSobolev k₁ p hab₁ hx₁)‖ ∈
        {r : ℝ | ∃ α : Circle, ‖(f : AnchoredSobolev k₁ p hab₁ hx₁) -
          (α : ℂ) • (g : AnchoredSobolev k₁ p hab₁ hx₁)‖ = r} :=
      ⟨-1, by simp [sub_neg_eq_add]⟩
    rw [← hset] at hmem_add_fg
    obtain ⟨β₂, hβ₂⟩ := hmem_add_fg
    have hle4 : ‖(f : AnchoredSobolev k₁ p hab₁ hx₁) + (g : AnchoredSobolev k₁ p hab₁ hx₁)‖ ≤
        ‖(T f : AnchoredSobolev k₂ p hab₂ hx₂) + (T g : AnchoredSobolev k₂ p hab₂ hx₂)‖ := by
      rw [← hβ₂]
      exact (norm_sub_le_norm_sub_circle_anchoredSobolev (T f).2.2 (T g).2.2 β₂).2
    exact ⟨le_antisymm hle2 hle1, le_antisymm hle3 hle4⟩
  refine ⟨isometry_iff_dist_eq.mpr fun f g ↦ ?_, fun f g ↦ (hboth f g).2⟩
  change dist (T f : AnchoredSobolev k₂ p hab₂ hx₂) (T g : AnchoredSobolev k₂ p hab₂ hx₂) =
    dist (f : AnchoredSobolev k₁ p hab₁ hx₁) (g : AnchoredSobolev k₁ p hab₁ hx₁)
  rw [dist_eq_norm, dist_eq_norm]
  exact (hboth f g).1

/-- Strict convexity of `AnchoredSobolev k p hab₁ hx₁` for `1 < p < ∞`. -/
theorem strictConvexSpace_anchoredSobolev (hp1 : 1 < p) (hp_top : p ≠ ⊤) :
    StrictConvexSpace ℝ (AnchoredSobolev k p hab₁ hx₁) := by
  have : StrictConvexSpace ℝ ℂ := StrictConvexSpace.of_norm_add_ne_two fun x y hx hy hne heq ↦ by
    apply hne
    have h1 : x.re ^ 2 + x.im ^ 2 = 1 := by
      have h := Complex.sq_norm x
      rw [Complex.normSq_apply, hx, one_pow, ← sq, ← sq] at h
      exact h.symm
    have h2 : y.re ^ 2 + y.im ^ 2 = 1 := by
      have h := Complex.sq_norm y
      rw [Complex.normSq_apply, hy, one_pow, ← sq, ← sq] at h
      exact h.symm
    have h12 : (x.re + y.re) ^ 2 + (x.im + y.im) ^ 2 = 4 := by
      have h := Complex.sq_norm (x + y)
      rw [Complex.normSq_apply, Complex.add_re, Complex.add_im, heq, ← sq, ← sq] at h
      linarith
    have hre : x.re = y.re := by nlinarith [sq_nonneg (x.re - y.re), sq_nonneg (x.im - y.im)]
    have him : x.im = y.im := by nlinarith [sq_nonneg (x.re - y.re), sq_nonneg (x.im - y.im)]
    exact Complex.ext hre him
  have : StrictConvexSpace ℝ (Lp ℂ p (augmentedMeasure k a₁ b₁)) :=
    MeasureTheory.Lp.strictConvexSpace hp1 hp_top
  let J := anchoredSobolevToLpEquiv k (p := p) hab₁ hx₁
  refine StrictConvexSpace.of_norm_add_ne_two fun f g hf hg hne heq ↦ ?_
  apply hne
  apply J.injective
  have hJ_add : ‖J f + J g‖ = 2 := by
    rw [← map_add, J.norm_map, heq]
  exact (NormedSpace.strictConvexSpace_iff_forall_norm_add_eq_two.mp inferInstance)
    (by rw [J.norm_map, hf]) (by rw [J.norm_map, hg]) hJ_add

/-- For `1 < p < ∞`, every norm-additive map between positive unit spheres of anchored Sobolev
spaces is injective. -/
theorem injective_of_isNormAdditiveMap (hp1 : 1 < p) (hp_top : p ≠ ⊤)
    {φ : NormedSpace.positiveUnitSphere (AnchoredSobolev k₁ p hab₁ hx₁) →
      NormedSpace.positiveUnitSphere (AnchoredSobolev k₂ p hab₂ hx₂)}
    (hφ : NormedSpace.IsNormAdditiveMap φ) :
    Function.Injective φ := by
  have : StrictConvexSpace ℝ (AnchoredSobolev k₁ p hab₁ hx₁) :=
    strictConvexSpace_anchoredSobolev (k := k₁) (hab₁ := hab₁) (hx₁ := hx₁) hp1 hp_top
  intro f g hfg
  have hnorm_sum :
      ‖(f : AnchoredSobolev k₁ p hab₁ hx₁) + (g : AnchoredSobolev k₁ p hab₁ hx₁)‖ = 2 := by
    rw [← hφ f g, hfg, ← two_smul ℂ (φ g : AnchoredSobolev k₂ p hab₂ hx₂), norm_smul,
      Complex.norm_ofNat, (φ g).2.1, mul_one]
  have heq_val : (f : AnchoredSobolev k₁ p hab₁ hx₁) = (g : AnchoredSobolev k₁ p hab₁ hx₁) :=
    (NormedSpace.strictConvexSpace_iff_forall_norm_add_eq_two.mp inferInstance)
      f.2.1.le g.2.1.le hnorm_sum
  exact Subtype.ext heq_val

/-- For `1 < p < ∞`, every surjective norm-additive map between positive unit spheres of anchored
Sobolev spaces is bijective. -/
theorem bijective_of_surjective_isNormAdditiveMap (hp1 : 1 < p) (hp_top : p ≠ ⊤)
    {φ : NormedSpace.positiveUnitSphere (AnchoredSobolev k₁ p hab₁ hx₁) →
      NormedSpace.positiveUnitSphere (AnchoredSobolev k₂ p hab₂ hx₂)}
    (hsurj : Function.Surjective φ) (hφ : NormedSpace.IsNormAdditiveMap φ) :
    Function.Bijective φ :=
  ⟨injective_of_isNormAdditiveMap hp1 hp_top hφ, hsurj⟩

end DifferentiabilityOrderRigidity

end Papers.arxiv_2607_27646
