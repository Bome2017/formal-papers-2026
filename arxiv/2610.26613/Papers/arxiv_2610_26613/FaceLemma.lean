module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Grigorian, "The two-step spectral
   locus of the octonionic structure operator", arXiv:2610.26613,
   https://arxiv.org/abs/2610.26613v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_26613.RealSpectrum
public import Papers.arxiv_2610_26613.SU3Decomposition
public import Papers.arxiv_2610_26613.SectorInvariants

import Mathlib.Analysis.InnerProductSpace.Orthogonal
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# $\mathrm{SU}(3)_n \to \mathrm{SU}(2)$ Branching and the One-Step Face Lemma

Explicit $\mathrm{SU}(3)_n \to K$ branching rules on the isotypic summands
$\mathbf{1}, \mathbf{6}, \mathbf{8}, \mathbf{12}$ (`lem:su3-to-su2-branching`) and the one-step
face lemma (`lem:face-lemma`) on the hyperplane $a_3 = 0$, proved elementarily via $Q_8$-averaging
and finite $\mathrm{SU}(3)$-orbit generation under standard Lean axioms.

## Source correspondence

* `sections/A-branching-and-conventions.tex` (`arXiv:2610.26613v1`):
  - `lem:su3-to-su2-branching`: `stabPair_le_stabUnit_of_mem_subA`,
    `exists_aut_stabUnit_stabPair_block`, `su3Comp1_le_sectorW1`, `finrank_su3Comp6_7Real_sectors`,
    `finrank_su3Comp8Skew_sectors`, `finrank_su3Comp12_sectors`, `su3_modules_inf_sectorW1_ne_bot`.
* `sections/04-determinant-and-locus.tex` (`arXiv:2610.26613v1`):
  - `lem:face-lemma`: `faceUnitHat`, `faceUnit`, `twoStepPencil_eq_slicePencil_sub`,
    `stabUnit_twoStepPencil_of_a3_zero`, `su3_invariant_inf_sectorW1_ne_bot`,
    `ker_twoStepPencil_inf_sectorW1_ne_bot`, `ker_pencilW1_ne_bot_iff_of_a3_zero`.

## Formalization Notes
None.
-/

public section
open scoped InnerProductSpace Matrix Quaternion TensorProduct
open DivisionOctonionReal TauCeti
open TauCeti.DivisionOctonionReal (IsOrthonormalImagPair exists_cdTriple_of_orthonormal_pair
  frameEquiv frameEquiv_stdI frameEquiv_stdJ imaginaryIsometry imaginaryIsometry_apply
  imaginaryIsometry_inv isCayleyDicksonTriple_def isCayleyDicksonTriple_std
  isOrthonormalImagPair_def map_imaginary map_inner map_norm map_smul_real quatEmbed
  quatEmbed_apply quatLinearIsometry quatLinearIsometry_apply stdI stdI_def stdJ stdJ_def stdL)
namespace Papers.arxiv_2610_26613
local notation "𝕆" => DivisionOctonionReal
local notation "Im𝕆" => Subtype (fun x : 𝕆 ↦ x ∈ (CayleyDickson.imaginary ℝ : Submodule ℝ 𝕆))
/-! ### 1. Standard-frame $Q_8$-averaging and $G_2$-transport -/

section Q8Averaging

private def qBasisUnitaryLocal (c : Fin 4) : unitary ℍ[ℝ] :=
  ⟨qBasis c, by rw [Unitary.mem_iff]; fin_cases c <;>
    exact ⟨by ext <;> simp [qBasis_def, qi_def, qj_def, qk_def],
      by ext <;> simp [qBasis_def, qi_def, qj_def, qk_def]⟩⟩

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (ι : V ≃ₗᵢ[ℝ] Im𝕆)
local notation "W" => 𝕆 ⊗[ℝ] V

private lemma g2Act_toLinearMap_apply (g : RingAut 𝕆) (w : W) :
    (g2Act ι g).toLinearMap w = g2Act ι g w := rfl
private noncomputable def projEvenStd : Module.End ℝ W :=
  (1 / 2 : ℝ) • (LinearMap.id + (g2Act ι (sp1ToStabPair (-1 : unitary ℍ[ℝ])).1).toLinearMap)
private noncomputable def projQ8Std : Module.End ℝ W :=
  ((1 / 4 : ℝ) • ∑ c : Fin 4,
    (g2Act ι (sp1ToStabPair (qBasisUnitaryLocal c)).1).toLinearMap) ∘ₗ projEvenStd ι
private lemma projEvenStd_mem {U : Submodule ℝ W}
    (hU : ∀ k ∈ stabPair stdI stdJ, ∀ w ∈ U, g2Act ι k w ∈ U) {w : W} (hw : w ∈ U) :
    projEvenStd ι w ∈ U :=
  Submodule.smul_mem _ _ (Submodule.add_mem _ hw (hU _ (sp1ToStabPair (-1)).2 w hw))
private lemma projQ8Std_mem {U : Submodule ℝ W}
    (hU : ∀ k ∈ stabPair stdI stdJ, ∀ w ∈ U, g2Act ι k w ∈ U) {w : W} (hw : w ∈ U) :
    projQ8Std ι w ∈ U := by
  simp only [projQ8Std, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.sum_apply,
    g2Act_toLinearMap_apply]
  exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun c _ ↦
    hU _ (sp1ToStabPair (qBasisUnitaryLocal c)).2 _ (projEvenStd_mem ι hU hw))

private lemma g2Act_k0_actions_std :
    let k₀ := sp1ToStabPair (-1 : unitary ℍ[ℝ])
    (∀ w ∈ sectorW1 ι stdI stdJ, g2Act ι k₀.1 w = w) ∧
    (∀ w ∈ sectorW3 ι stdI stdJ, g2Act ι k₀.1 w = w) ∧
    (∀ w ∈ sectorW4 ι stdI stdJ, g2Act ι k₀.1 w = -w) := by
  intro k₀; have huv := isCayleyDicksonTriple_std.isOrthonormalImagPair
  have hkB (ξ : 𝕆) (hξ : ξ ∈ hatB stdI stdJ) : k₀.1 ξ = -ξ := by
    have hq (p : 𝕆) (hp : p ∈ ({1, stdI, stdJ, stdI * stdJ} : Set 𝕆)) : ⟪p, ξ⟫_ℝ = 0 :=
      (Submodule.mem_orthogonal (quatH stdI stdJ) ξ).mp (hatB_def stdI stdJ ▸ hξ) p
        (quatH_eq_span stdI stdJ ▸ Submodule.subset_span hp)
    have h1 := hq 1 (by simp); have hI := hq stdI (by simp)
    have hJ := hq stdJ (by simp); have hIJ := hq (stdI * stdJ) (by simp)
    rw [CayleyDickson.inner_def, Quaternion.inner_def, Quaternion.inner_def] at h1 hI hJ hIJ
    have hfst : ξ.fst = 0 := by ext <;> simp [stdI_def, stdJ_def] at h1 hI hJ hIJ ⊢ <;> linarith
    rw [sp1ToStabPair_apply]
    exact CayleyDickson.ext (by simp [hfst]) (by change (-1 : ℍ[ℝ]) * ξ.snd = -ξ.snd; simp)
  have hksubB (x : V) (hx : x ∈ subB ι stdI stdJ) : g2ActV ι k₀.1 x = -x :=
    ι.injective <| Subtype.ext <| by
      rw [coe_apply_g2ActV, map_neg, Submodule.coe_neg]; exact hkB _ ((mem_subB_iff ι).mp hx)
  have hksubA (x : V) (hx : x ∈ subA ι stdI stdJ) : g2ActV ι k₀.1 x = x :=
    ι.injective <| Subtype.ext <| by
      rw [coe_apply_g2ActV]
      exact stabPair_fix_quatH k₀.2 (hatA_eq_quatH_inf_imaginary huv ▸ (mem_subA_iff ι).mp hx).1
  refine ⟨fun w hw ↦ (mem_sectorW1_iff ι).mp hw k₀.1 k₀.2, fun w hw ↦ ?_, fun w hw ↦ ?_⟩
  · obtain ⟨z, rfl⟩ := subBB_def ι stdI stdJ ▸ sectorW3_le_subBB ι huv hw; clear hw
    induction z using TensorProduct.inductionOn with
    | tmul p x => simp [TensorProduct.map_tmul, hkB p.1 p.2, hksubB x.1 x.2,
        TensorProduct.neg_tmul, TensorProduct.tmul_neg]
    | add _ _ h₁ h₂ => rw [map_add, map_add, h₁, h₂]
  · rw [sectorW4_def, subHB_def, subBA_def] at hw
    obtain ⟨_, ⟨z₁, rfl⟩, _, ⟨z₂, rfl⟩, rfl⟩ := Submodule.mem_sup.mp hw; clear hw
    rw [map_add, neg_add]; congr 1
    · induction z₁ using TensorProduct.inductionOn with
      | tmul p x => simp [TensorProduct.map_tmul, stabPair_fix_quatH k₀.2 p.2, hksubB x.1 x.2,
          TensorProduct.tmul_neg]
      | add _ _ h₁ h₂ => rw [map_add, map_add, h₁, h₂, neg_add]
    · induction z₂ using TensorProduct.inductionOn with
      | tmul p x => simp [TensorProduct.map_tmul, hkB p.1 p.2, hksubA x.1 x.2,
          TensorProduct.neg_tmul]
      | add _ _ h₁ h₂ => rw [map_add, map_add, h₁, h₂, neg_add]

private lemma projQ8Std_sector_actions :
    (∀ w ∈ sectorW1 ι stdI stdJ, projEvenStd ι w = w ∧ projQ8Std ι w = w) ∧
    (∀ w ∈ sectorW3 ι stdI stdJ, projEvenStd ι w = w ∧ projQ8Std ι w = 0) ∧
    (∀ w ∈ sectorW4 ι stdI stdJ, projEvenStd ι w = 0 ∧ projQ8Std ι w = 0) := by
  have huv := isCayleyDicksonTriple_std.isOrthonormalImagPair
  obtain ⟨h1, h3, h4⟩ := g2Act_k0_actions_std ι
  have he (w : W) (h : g2Act ι (sp1ToStabPair (-1 : unitary ℍ[ℝ])).1 w = w) :
      projEvenStd ι w = w := by
    simp only [projEvenStd, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.id_apply,
      g2Act_toLinearMap_apply, h]; module
  have he4 (w : W) (hw : w ∈ sectorW4 ι stdI stdJ) : projEvenStd ι w = 0 := by
    simp only [projEvenStd, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.id_apply,
      g2Act_toLinearMap_apply, h4 w hw, add_neg_cancel, smul_zero]
  refine ⟨fun w hw ↦ ⟨he w (h1 w hw), ?_⟩, fun w hw ↦ ⟨he w (h3 w hw), ?_⟩,
    fun w hw ↦ ⟨he4 w hw, by simp [projQ8Std, he4 w hw]⟩⟩
  · simp only [projQ8Std, LinearMap.comp_apply, he w (h1 w hw), LinearMap.smul_apply,
      LinearMap.sum_apply, g2Act_toLinearMap_apply]
    have hfix (c : Fin 4) := (mem_sectorW1_iff ι).mp hw _ (sp1ToStabPair (qBasisUnitaryLocal c)).2
    simp only [hfix, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]; norm_num
  · simp only [projQ8Std, LinearMap.comp_apply, he w (h3 w hw), LinearMap.smul_apply,
      LinearMap.sum_apply, g2Act_toLinearMap_apply]
    suffices hsum : ∑ c : Fin 4, g2Act ι (sp1ToStabPair (qBasisUnitaryLocal c)).1 w = 0 by
      rw [hsum, smul_zero]
    obtain ⟨z, rfl⟩ := sectorW3_def ι stdI stdJ ▸ hw; clear hw
    induction z using TensorProduct.inductionOn with
    | tmul X γ =>
      set x := imQuatToDer.symm X
      have hX : X = imQuatToDer x := (imQuatToDer.apply_symm_apply X).symm
      rw [TensorProduct.lift.tmul, wElemBilin_apply]
      let f : Fin 4 → imQuat := fun c ↦
        ⟨(qBasisUnitaryLocal c).1 * x.1 * star (qBasisUnitaryLocal c).1, by
          rw [mem_imQuat_iff]; simp [mem_imQuat_iff.mp x.2]; ring⟩
      have had (c : Fin 4) :
          pairStabAd (sp1ToStabPair (qBasisUnitaryLocal c)) (imQuatToDer x) = imQuatToDer (f c) :=
        Subtype.ext <| LinearMap.ext fun p ↦ by
          simpa [pairStabAd_apply, f] using
            LinearMap.congr_fun (imQuatToDer_ad_equivariant (qBasisUnitaryLocal c) x) p
      have h0 : ∑ c : Fin 4, f c = 0 := Subtype.ext <| by
        rw [Submodule.coe_sum, ZeroMemClass.coe_zero]
        change ∑ c : Fin 4, qBasis c * x.1 * star (qBasis c) = 0
        rw [sum_qBasis_mul_mul_star]; simp [mem_imQuat_iff.mp x.2]
      simp_rw [g2Act_wElem ι huv, hX, had]
      calc ∑ c : Fin 4, wElem ι stdI stdJ (imQuatToDer (f c)) γ
        _ = (wElemBilin ι stdI stdJ).flip γ (imQuatToDer (∑ c : Fin 4, f c)) := by simp [map_sum]
        _ = 0 := by rw [h0, map_zero, map_zero]
    | add _ _ h₁ h₂ => simp only [map_add, Finset.sum_add_distrib, h₁, h₂, add_zero]
private lemma proj_sectorsEquiv (w₁ : sectorW1 ι stdI stdJ) (w₃ : sectorW3 ι stdI stdJ)
    (w₄ : sectorW4 ι stdI stdJ) :
    projEvenStd ι (sectorsEquiv ι isCayleyDicksonTriple_std.isOrthonormalImagPair (w₁, w₃, w₄)) =
      w₁.1 + w₃.1 ∧
    projQ8Std ι (sectorsEquiv ι isCayleyDicksonTriple_std.isOrthonormalImagPair (w₁, w₃, w₄)) =
      w₁.1 := by
  obtain ⟨h1, h3, h4⟩ := projQ8Std_sector_actions ι
  simp only [sectorsEquiv_apply, map_add, (h1 w₁.1 w₁.2).1, (h3 w₃.1 w₃.2).1, (h4 w₄.1 w₄.2).1,
    (h1 w₁.1 w₁.2).2, (h3 w₃.1 w₃.2).2, (h4 w₄.1 w₄.2).2, add_zero, and_self]
private lemma projQ8Std_eq_starProjection [FiniteDimensional ℝ V] :
    projQ8Std ι = (sectorW1 ι stdI stdJ).starProjection.toLinearMap := by
  have huv := isCayleyDicksonTriple_std.isOrthonormalImagPair
  refine LinearMap.ext fun w ↦ ?_
  obtain ⟨⟨w₁, w₃, w₄⟩, rfl⟩ := (sectorsEquiv ι huv).surjective w
  rw [(proj_sectorsEquiv ι w₁ w₃ w₄).2, sectorsEquiv_apply]
  refine (Submodule.eq_starProjection_of_mem_orthogonal (K := sectorW1 ι stdI stdJ) w₁.2 ?_).symm
  rw [show w₁.1 + w₃.1 + w₄.1 - w₁.1 = w₃.1 + w₄.1 by abel, Submodule.mem_orthogonal]
  intro y hy; rw [inner_add_right, real_inner_comm w₃.1 y, real_inner_comm w₄.1 y,
    (Submodule.mem_orthogonal _ y).mp (sectorW1_le_orthogonal_sectorW3 ι huv hy) w₃.1 w₃.2,
    (Submodule.mem_orthogonal _ y).mp (sectorW1_le_orthogonal_sectorW4 ι huv hy) w₄.1 w₄.2,
    add_zero]
private lemma finrank_eq_sum_sectors_std [FiniteDimensional ℝ V] {M : Submodule ℝ W}
    (hM : ∀ k ∈ stabPair stdI stdJ, ∀ w ∈ M, g2Act ι k w ∈ M) :
    Module.finrank ℝ M = Module.finrank ℝ ↥(M ⊓ sectorW1 ι stdI stdJ) +
      Module.finrank ℝ ↥(M ⊓ sectorW3 ι stdI stdJ) +
      Module.finrank ℝ ↥(M ⊓ sectorW4 ι stdI stdJ) := by
  have huv := isCayleyDicksonTriple_std.isOrthonormalImagPair
  have hsup : M = (M ⊓ sectorW1 ι stdI stdJ) ⊔ (M ⊓ sectorW3 ι stdI stdJ) ⊔
      (M ⊓ sectorW4 ι stdI stdJ) :=
    le_antisymm (fun w hw ↦ by
      obtain ⟨⟨w₁, w₃, w₄⟩, rfl⟩ := (sectorsEquiv ι huv).surjective w
      have hw1 : w₁.1 ∈ M := (proj_sectorsEquiv ι w₁ w₃ w₄).2 ▸ projQ8Std_mem ι hM hw
      have hw13 : w₁.1 + w₃.1 ∈ M := (proj_sectorsEquiv ι w₁ w₃ w₄).1 ▸ projEvenStd_mem ι hM hw
      rw [sectorsEquiv_apply] at hw ⊢
      exact Submodule.add_mem_sup (Submodule.add_mem_sup ⟨hw1, w₁.2⟩
        ⟨by simpa using Submodule.sub_mem M hw13 hw1, w₃.2⟩)
        ⟨by simpa using Submodule.sub_mem M hw hw13, w₄.2⟩)
      (sup_le (sup_le inf_le_left inf_le_left) inf_le_left)
  have hdisj13 : (M ⊓ sectorW1 ι stdI stdJ) ⊓ (M ⊓ sectorW3 ι stdI stdJ) = ⊥ :=
    (Submodule.eq_bot_iff _).mpr fun x ⟨hx1, hx3⟩ ↦ inner_self_eq_zero (𝕜 := ℝ).mp <|
      (Submodule.mem_orthogonal _ x).mp (sectorW1_le_orthogonal_sectorW3 ι huv hx1.2) x hx3.2
  have hdisj134 : ((M ⊓ sectorW1 ι stdI stdJ) ⊔ (M ⊓ sectorW3 ι stdI stdJ)) ⊓
      (M ⊓ sectorW4 ι stdI stdJ) = ⊥ :=
    (Submodule.eq_bot_iff _).mpr fun x ⟨hx13, hx4⟩ ↦ inner_self_eq_zero (𝕜 := ℝ).mp <| by
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hx13
      rw [inner_add_left, real_inner_comm (a + b) a, real_inner_comm (a + b) b,
        (Submodule.mem_orthogonal _ a).mp (sectorW1_le_orthogonal_sectorW4 ι huv ha.2) _ hx4.2,
        (Submodule.mem_orthogonal _ b).mp (sectorW3_le_orthogonal_sectorW4 ι huv hb.2) _ hx4.2,
        add_zero]
  conv_lhs => rw [hsup]
  have hA := Submodule.finrank_sup_add_finrank_inf_eq
    ((M ⊓ sectorW1 ι stdI stdJ) ⊔ (M ⊓ sectorW3 ι stdI stdJ)) (M ⊓ sectorW4 ι stdI stdJ)
  have hB := Submodule.finrank_sup_add_finrank_inf_eq
    (M ⊓ sectorW1 ι stdI stdJ) (M ⊓ sectorW3 ι stdI stdJ)
  rw [hdisj134, finrank_bot, add_zero] at hA; rw [hdisj13, finrank_bot, add_zero] at hB; omega
private lemma mem_sectorW4_std_of_k0_neg {w : W}
    (hw : g2Act ι (sp1ToStabPair (-1 : unitary ℍ[ℝ])).1 w = -w) : w ∈ sectorW4 ι stdI stdJ := by
  obtain ⟨⟨w₁, w₃, w₄⟩, rfl⟩ :=
    (sectorsEquiv ι isCayleyDicksonTriple_std.isOrthonormalImagPair).surjective w
  have he : w₁.1 + w₃.1 = 0 := by
    rw [← (proj_sectorsEquiv ι w₁ w₃ w₄).1]
    simp only [projEvenStd, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.id_apply,
      g2Act_toLinearMap_apply, hw, add_neg_cancel, smul_zero]
  rw [sectorsEquiv_apply, he, zero_add]; exact w₄.2
private lemma mem_sectorW3_std_of_k0_fix_and_avg_zero {w : W}
    (hfix : g2Act ι (sp1ToStabPair (-1 : unitary ℍ[ℝ])).1 w = w)
    (havg : ∑ c : Fin 4, g2Act ι (sp1ToStabPair (qBasisUnitaryLocal c)).1 w = 0) :
    w ∈ sectorW3 ι stdI stdJ := by
  have huv := isCayleyDicksonTriple_std.isOrthonormalImagPair
  obtain ⟨⟨w₁, w₃, w₄⟩, rfl⟩ := (sectorsEquiv ι huv).surjective w
  have he : projEvenStd ι (sectorsEquiv ι huv (w₁, w₃, w₄)) = sectorsEquiv ι huv (w₁, w₃, w₄) := by
    simp only [projEvenStd, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.id_apply,
      g2Act_toLinearMap_apply, hfix]; module
  have hq : w₁.1 = 0 := by
    rw [← (proj_sectorsEquiv ι w₁ w₃ w₄).2]
    simp only [projQ8Std, LinearMap.comp_apply, he, LinearMap.smul_apply, LinearMap.sum_apply,
      g2Act_toLinearMap_apply, havg, smul_zero]
  rw [← he, (proj_sectorsEquiv ι w₁ w₃ w₄).1, hq, zero_add]; exact w₃.2

/-! #### Frame replacement inside $\hat{A}$ and $G_2$-transport -/

private lemma exists_orthonormal_pair_same_quatH {u v nHat : 𝕆} (huv : IsOrthonormalImagPair u v)
    (hnA : nHat ∈ hatA u v) (hnorm : ‖nHat‖ = 1) :
    ∃ v' : 𝕆, IsOrthonormalImagPair nHat v' ∧ quatH nHat v' = quatH u v ∧
      stabPair nHat v' = stabPair u v := by
  obtain ⟨hnH, hnIm⟩ := hatA_eq_quatH_inf_imaginary huv ▸ hnA
  have hne : ∃ w ∈ hatA u v, ⟪nHat, w⟫_ℝ = 0 ∧ w ≠ 0 := by
    by_contra hall; push Not at hall
    have hfin := Submodule.finrank_mono (show hatA u v ≤ Submodule.span ℝ {nHat} from fun x hx ↦ by
      have hw0 := hall (x - ⟪nHat, x⟫_ℝ • nHat)
        (Submodule.sub_mem _ hx (Submodule.smul_mem _ _ hnA))
        (by rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hnorm]; ring)
      rw [sub_eq_zero.mp hw0]; exact Submodule.smul_mem _ _ (Submodule.subset_span rfl))
    have hn0 : nHat ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hnorm; norm_num at hnorm
    rw [finrank_hatA huv, finrank_span_singleton hn0] at hfin; omega
  obtain ⟨w, hwA, hnw, hw0⟩ := hne; let v' : 𝕆 := ‖w‖⁻¹ • w
  obtain ⟨hv'H, hv'Im⟩ := hatA_eq_quatH_inf_imaginary huv ▸ Submodule.smul_mem (hatA u v) ‖w‖⁻¹ hwA
  have hpair : IsOrthonormalImagPair nHat v' := (isOrthonormalImagPair_def nHat v').mpr
    ⟨hnIm, hv'Im, hnorm, by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (norm_pos_iff.mpr hw0),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw0)],
      by rw [real_inner_smul_right, hnw, mul_zero]⟩
  have hmulH : nHat * v' ∈ quatH u v := by
    have hqH (p : 𝕆) (hp : p ∈ quatH u v) : ∃ q : ℍ[ℝ], quatEmbed huv q = p := by
      have hle : quatH u v ≤ LinearMap.range (quatLinearIsometry huv).toLinearMap := by
        rw [quatH_eq_span, Submodule.span_le]; rintro x (rfl | rfl | rfl | rfl)
        exacts [⟨1, by simp [quatEmbed_apply]⟩, ⟨qi, by simp [quatEmbed_apply, qi_def]⟩,
          ⟨qj, by simp [quatEmbed_apply, qj_def]⟩, ⟨qk, by simp [quatEmbed_apply, qk_def]⟩]
      obtain ⟨q, hq⟩ := hle hp; exact ⟨q, (quatLinearIsometry_apply huv q).symm.trans hq⟩
    obtain ⟨q₁, hq₁⟩ := hqH nHat hnH; obtain ⟨q₂, hq₂⟩ := hqH v' hv'H
    rw [← hq₁, ← hq₂, ← map_mul]; exact quatEmbed_mem_quatH huv _
  have hqeq : quatH nHat v' = quatH u v := Submodule.eq_of_le_of_finrank_eq
    (by rw [quatH_eq_span, Submodule.span_le]; rintro x (rfl | rfl | rfl | rfl)
        exacts [quatH_eq_span u v ▸ Submodule.subset_span (by simp), hnH, hv'H, hmulH])
    (by rw [finrank_quatH hpair, finrank_quatH huv])
  refine ⟨v', hpair, hqeq, ?_⟩
  ext k; rw [mem_stabPair_iff, mem_stabPair_iff]
  exact ⟨fun hk ↦ ⟨stabPair_fix_quatH (mem_stabPair_iff.mpr hk)
      (hqeq.symm ▸ quatH_eq_span u v ▸ Submodule.subset_span (by simp)),
      stabPair_fix_quatH (mem_stabPair_iff.mpr hk)
        (hqeq.symm ▸ quatH_eq_span u v ▸ Submodule.subset_span (by simp))⟩,
    fun hk ↦ ⟨stabPair_fix_quatH (mem_stabPair_iff.mpr hk) hnH,
      stabPair_fix_quatH (mem_stabPair_iff.mpr hk) hv'H⟩⟩

private lemma sectors_eq_of_quatH_eq {u v u' v' : 𝕆} (huv : IsOrthonormalImagPair u v)
    (huv' : IsOrthonormalImagPair u' v') (hq : quatH u' v' = quatH u v)
    (hs : stabPair u' v' = stabPair u v) :
    sectorW1 ι u' v' = sectorW1 ι u v ∧ sectorW3 ι u' v' = sectorW3 ι u v ∧
      sectorW4 ι u' v' = sectorW4 ι u v := by
  have hW1 : sectorW1 ι u' v' = sectorW1 ι u v := by ext w; simp [mem_sectorW1_iff, hs]
  have hhatA : hatA u' v' = hatA u v := by
    rw [hatA_eq_quatH_inf_imaginary huv', hatA_eq_quatH_inf_imaginary huv, hq]
  have hhatB : hatB u' v' = hatB u v := by rw [hatB_def, hatB_def, hq]
  have hsubA : subA ι u' v' = subA ι u v := by ext x; simp [hhatA]
  have hsubB : subB ι u' v' = subB ι u v := by ext x; simp [hhatB]
  exact ⟨hW1,
    by rw [sectorW3_eq_subBB_inf_orthogonal_sectorW1 ι huv',
        sectorW3_eq_subBB_inf_orthogonal_sectorW1 ι huv, subBB_def, subBB_def, hhatB, hsubB, hW1],
    by rw [sectorW4_def, sectorW4_def, subHB_def, subHB_def, subBA_def, subBA_def,
        hq, hhatB, hsubA, hsubB]⟩

private lemma map_orthogonal_g2Act (g : RingAut 𝕆) (S : Submodule ℝ W) :
    Submodule.map (g2Act ι g).toLinearMap Sᗮ = (Submodule.map (g2Act ι g).toLinearMap S)ᗮ := by
  ext w; simp only [Submodule.mem_map, g2Act_toLinearMap_apply, Submodule.mem_orthogonal]
  refine ⟨by rintro ⟨x, hx, rfl⟩ _ ⟨z, hz, rfl⟩; rw [(g2Act ι g).inner_map_map]; exact hx z hz,
    fun hw ↦ ⟨g2Act ι g⁻¹ w, fun z hz ↦ ?_, by simp [g2Act_inv]⟩⟩
  have h := hw (g2Act ι g z) ⟨z, hz, rfl⟩
  rwa [← (g2Act ι g).inner_map_map, show g2Act ι g (g2Act ι g⁻¹ w) = w by simp [g2Act_inv]]

private lemma map_sectors_g2Act (g : RingAut 𝕆) {u v : 𝕆} (huv : IsOrthonormalImagPair u v) :
    Submodule.map (g2Act ι g).toLinearMap (sectorW1 ι u v) = sectorW1 ι (g u) (g v) ∧
    Submodule.map (g2Act ι g).toLinearMap (sectorW3 ι u v) = sectorW3 ι (g u) (g v) ∧
    Submodule.map (g2Act ι g).toLinearMap (sectorW4 ι u v) = sectorW4 ι (g u) (g v) := by
  have huv' : IsOrthonormalImagPair (g u) (g v) := (isOrthonormalImagPair_def (g u) (g v)).mpr
    (let ⟨hu, hv, hnu, hnv, hi⟩ := (isOrthonormalImagPair_def u v).mp huv
     ⟨(map_imaginary g u).mp hu, (map_imaginary g v).mp hv,
      by rw [map_norm, hnu], by rw [map_norm, hnv], by rw [map_inner, hi]⟩)
  have hstab (k : RingAut 𝕆) : k ∈ stabPair (g u) (g v) ↔ g⁻¹ * k * g ∈ stabPair u v := by
    simp only [mem_stabPair_iff]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by change g⁻¹ (k (g u)) = u; rw [h1]; exact g.symm_apply_apply u,
        by change g⁻¹ (k (g v)) = v; rw [h2]; exact g.symm_apply_apply v⟩,
      fun ⟨h1, h2⟩ ↦ ⟨by simpa [RingAut.mul_apply] using congrArg g h1,
        by simpa [RingAut.mul_apply] using congrArg g h2⟩⟩
  have hconj (a b : RingAut 𝕆) (x : W) :
      g2Act ι a (g2Act ι b x) = g2Act ι b (g2Act ι (b⁻¹ * a * b) x) := by
    have h1 := LinearIsometryEquiv.congr_fun (g2Act_mul ι a b) x
    have h2 := LinearIsometryEquiv.congr_fun (g2Act_mul ι b (b⁻¹ * a * b)) x
    rw [show a * b = b * (b⁻¹ * a * b) by group] at h1; exact h1.symm.trans h2
  have hW1 : Submodule.map (g2Act ι g).toLinearMap (sectorW1 ι u v) = sectorW1 ι (g u) (g v) := by
    ext w; simp only [Submodule.mem_map, g2Act_toLinearMap_apply, mem_sectorW1_iff]
    exact ⟨by rintro ⟨x, hx, rfl⟩ k hk; rw [hconj, hx _ ((hstab k).mp hk)], fun hw ↦
      ⟨g2Act ι g⁻¹ w, fun k hk ↦ by
        rw [hconj, inv_inv, hw _ ((hstab _).mpr (by simpa [mul_assoc] using hk))],
        by simp [g2Act_inv]⟩⟩
  have hmapH (p : 𝕆) : p ∈ quatH u v ↔ g p ∈ quatH (g u) (g v) := by
    have hdir (a b : 𝕆) (γ : RingAut 𝕆) (x : 𝕆) (hx : x ∈ quatH a b) : γ x ∈ quatH (γ a) (γ b) := by
      rw [quatH_eq_span] at hx ⊢
      refine Submodule.span_induction (p := fun z _ ↦ γ z ∈ _) ?_ (by simp)
        (fun _ _ _ _ ha hb ↦ by rw [map_add]; exact Submodule.add_mem _ ha hb)
        (fun _ _ _ ha ↦ by rw [map_smul_real]; exact Submodule.smul_mem _ _ ha) hx
      rintro y (rfl | rfl | rfl | rfl)
      exacts [by rw [map_one]; exact Submodule.subset_span (by simp),
        Submodule.subset_span (by simp), Submodule.subset_span (by simp),
        by rw [map_mul]; exact Submodule.subset_span (by simp)]
    exact ⟨hdir u v g p, fun h ↦ by simpa using hdir (g u) (g v) g⁻¹ (g p) h⟩
  have hmapB (p : 𝕆) : p ∈ hatB u v ↔ g p ∈ hatB (g u) (g v) := by
    rw [hatB_def, hatB_def, Submodule.mem_orthogonal, Submodule.mem_orthogonal]
    exact ⟨fun h q hq ↦ by
        rw [← map_inner g⁻¹, show g⁻¹ (g p) = p from g.symm_apply_apply p]
        exact h (g⁻¹ q) ((hmapH (g⁻¹ q)).mpr (by simpa using hq)),
      fun h q hq ↦ by rw [← map_inner g]; exact h (g q) ((hmapH q).mp hq)⟩
  have hmapBlock (S₁ S₂ : Submodule ℝ 𝕆) (T₁ T₂ : Submodule ℝ V)
      (hS : ∀ p, p ∈ S₁ ↔ g p ∈ S₂) (hT : ∀ x, x ∈ T₁ ↔ g2ActV ι g x ∈ T₂) :
      Submodule.map (g2Act ι g).toLinearMap
        (LinearMap.range (TensorProduct.map S₁.subtype T₁.subtype)) =
        LinearMap.range (TensorProduct.map S₂.subtype T₂.subtype) := by
    have hle (γ : RingAut 𝕆) (A₁ A₂ : Submodule ℝ 𝕆) (B₁ B₂ : Submodule ℝ V)
        (hA : ∀ p ∈ A₁, γ p ∈ A₂) (hB : ∀ x ∈ B₁, g2ActV ι γ x ∈ B₂) :
        Submodule.map (g2Act ι γ).toLinearMap
          (LinearMap.range (TensorProduct.map A₁.subtype B₁.subtype)) ≤
          LinearMap.range (TensorProduct.map A₂.subtype B₂.subtype) := by
      rintro _ ⟨_, ⟨z, rfl⟩, rfl⟩
      induction z using TensorProduct.inductionOn with
      | tmul p x => exact ⟨⟨γ p.1, hA p.1 p.2⟩ ⊗ₜ[ℝ] ⟨g2ActV ι γ x.1, hB x.1 x.2⟩,
          by simp [g2Act_toLinearMap_apply]⟩
      | add _ _ h₁ h₂ => simp only [map_add]; exact Submodule.add_mem _ h₁ h₂
    exact le_antisymm (hle g S₁ S₂ T₁ T₂ (fun p hp ↦ (hS p).mp hp) (fun x hx ↦ (hT x).mp hx))
      fun w hw ↦ ⟨g2Act ι g⁻¹ w, hle g⁻¹ S₂ S₁ T₂ T₁ (fun p hp ↦ (hS _).mpr (by simpa using hp))
        (fun x hx ↦ (hT _).mpr (by rw [g2ActV_inv]; simpa using hx)) ⟨w, hw, rfl⟩,
        by rw [g2Act_toLinearMap_apply]; simp [g2Act_inv]⟩
  have hSubA (x : V) : x ∈ subA ι u v ↔ g2ActV ι g x ∈ subA ι (g u) (g v) := by
    rw [mem_subA_iff, mem_subA_iff, coe_apply_g2ActV, hatA_eq_quatH_inf_imaginary huv,
      hatA_eq_quatH_inf_imaginary huv']; exact and_congr (hmapH _) (map_imaginary g _)
  have hSubB (x : V) : x ∈ subB ι u v ↔ g2ActV ι g x ∈ subB ι (g u) (g v) := by
    rw [mem_subB_iff, mem_subB_iff, coe_apply_g2ActV]; exact hmapB _
  exact ⟨hW1,
    by rw [sectorW3_eq_subBB_inf_orthogonal_sectorW1 ι huv,
        sectorW3_eq_subBB_inf_orthogonal_sectorW1 ι huv', Submodule.map_inf _ (g2Act ι g).injective,
        subBB_def, subBB_def, hmapBlock _ _ _ _ hmapB hSubB, map_orthogonal_g2Act, hW1],
    by rw [sectorW4_def, sectorW4_def, Submodule.map_sup, subHB_def, subHB_def, subBA_def,
        subBA_def, hmapBlock _ _ _ _ hmapH hSubB, hmapBlock _ _ _ _ hmapB hSubA]⟩

private lemma su3Comp8Skew_eq_g2Comp14_inf_orth {n : V} (hn : ‖n‖ = 1) :
    su3Comp8Skew ι n = g2Comp14 ι ⊓ (su3Comp6_14 ι n)ᗮ := by
  refine le_antisymm (le_inf (su3Comp8Skew_le_g2Comp14 ι n) fun w hw ↦
    (Submodule.mem_orthogonal _ _).mpr fun x hx ↦
      su3Isotypic_pairwise_orth ι hn (i := 1) (j := 2) (by decide)
        (su3Comp6_def ι n ▸ Submodule.mem_sup_left (Submodule.mem_sup_right hx))
        (su3Comp8_def ι n ▸ Submodule.mem_sup_left hw)) fun w ⟨hw14, hworth⟩ ↦ ?_
  obtain ⟨w₈, hw₈, w₆, hw₆, rfl⟩ := Submodule.mem_sup.mp (g2Comp14_eq_sup ι hn ▸ hw14)
  have hw₈o : ⟪w₆, w₈⟫_ℝ = 0 := su3Isotypic_pairwise_orth ι hn (i := 1) (j := 2) (by decide)
    (su3Comp6_def ι n ▸ Submodule.mem_sup_left (Submodule.mem_sup_right hw₆))
    (su3Comp8_def ι n ▸ Submodule.mem_sup_left hw₈)
  have h0 : ⟪w₆, w₆⟫_ℝ = 0 := by
    have h := (Submodule.mem_orthogonal _ _).mp hworth w₆ hw₆
    rwa [inner_add_right, hw₈o, zero_add] at h
  have hw6 : w₆ = 0 := inner_self_eq_zero (𝕜 := ℝ).mp h0
  rw [hw6, add_zero]; exact hw₈

private lemma map_su3Comp8Skew_12_g2Act (g : RingAut 𝕆) {n : V} (hn : ‖n‖ = 1) :
    Submodule.map (g2Act ι g).toLinearMap (su3Comp8Skew ι n) = su3Comp8Skew ι (g2ActV ι g n) ∧
    Submodule.map (g2Act ι g).toLinearMap (su3Comp12 ι n) = su3Comp12 ι (g2ActV ι g n) := by
  have hn' : ‖g2ActV ι g n‖ = 1 := by simp [hn]
  have hperp (u : V) : u ∈ su3PerpV n ↔ g2ActV ι g u ∈ su3PerpV (g2ActV ι g n) := by
    simp [mem_su3PerpV_iff, (g2ActV ι g).inner_map_map]
  have h6Der : Submodule.map (g2Act ι g).toLinearMap (su3Comp6_14 ι n) =
      su3Comp6_14 ι (g2ActV ι g n) := by
    rw [su3Comp6_14_def, su3Comp6_14_def]; ext w
    simp only [Submodule.mem_map, g2Act_toLinearMap_apply]
    exact ⟨by rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
              exact ⟨g2ActV ι g u, (hperp u).mp hu, by
                simp [su3Embed6Der_apply, g2Act_lambda27Embed, g2ActV_su3ComplexJ]⟩,
      by rintro ⟨v, hv, rfl⟩
         refine ⟨su3Embed6Der ι n (g2ActV ι g⁻¹ v), ⟨g2ActV ι g⁻¹ v,
           (hperp _).mpr (by rw [g2ActV_inv]; simpa using hv), rfl⟩, ?_⟩
         have hgv : g (ι ((g2ActV ι g).symm v)).1 = (ι v).1 := by
           rw [← g2ActV_inv, coe_apply_g2ActV]; exact g.apply_symm_apply _
         simp [su3Embed6Der_apply, g2Act_lambda27Embed, g2ActV_su3ComplexJ, g2ActV_inv, hgv]⟩
  have h8Skew : Submodule.map (g2Act ι g).toLinearMap (su3Comp8Skew ι n) =
      su3Comp8Skew ι (g2ActV ι g n) := by
    rw [su3Comp8Skew_eq_g2Comp14_inf_orth ι hn, su3Comp8Skew_eq_g2Comp14_inf_orth ι hn',
      Submodule.map_inf _ (g2Act ι g).injective, map_orthogonal_g2Act, h6Der]
    congr 1; exact le_antisymm (by rintro _ ⟨w, hw, rfl⟩; exact g2Act_mem_g2Comp14 ι g hw)
      fun w hw ↦ ⟨g2Act ι g⁻¹ w, g2Act_mem_g2Comp14 ι g⁻¹ hw, by
        rw [g2Act_toLinearMap_apply]; simp [g2Act_inv]⟩
  have h12_le (γ : RingAut 𝕆) (m : V) :
      Submodule.map (g2Act ι γ).toLinearMap (su3Comp12 ι m) ≤ su3Comp12 ι (g2ActV ι γ m) := by
    rintro _ ⟨w, hw, rfl⟩; rw [g2Act_toLinearMap_apply, mem_su3Comp12_iff]
    obtain ⟨S, hSym, hSm, hAnti, rfl⟩ := (mem_su3Comp12_iff ι).mp hw; rw [g2Act_tensorOfEnd]
    have hinv_m : imaginaryIsometry γ⁻¹ (ι (g2ActV ι γ m)) = ι m := Subtype.ext <| by
      rw [imaginaryIsometry_apply, coe_apply_g2ActV]; exact γ.symm_apply_apply _
    have hfwd_m : imaginaryIsometry γ (ι m) = ι (g2ActV ι γ m) := Subtype.ext <| by
      rw [imaginaryIsometry_apply, coe_apply_g2ActV]
    refine ⟨_, fun x y ↦ ?_, ?_, fun x ↦ ?_, rfl⟩
    · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearIsometryEquiv.coe_toLinearEquiv]
      rw [← (imaginaryIsometry γ⁻¹).inner_map_map, imaginaryIsometry_inv,
        (imaginaryIsometry γ).symm_apply_apply, hSym, ← (imaginaryIsometry γ).inner_map_map,
        (imaginaryIsometry γ).apply_symm_apply]
    · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearIsometryEquiv.coe_toLinearEquiv,
        hinv_m, hSm, map_zero]
    · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearIsometryEquiv.coe_toLinearEquiv]
      rw [imaginaryIsometry_crossLeftEnd, hinv_m, hAnti, map_neg, imaginaryIsometry_crossLeftEnd,
        hfwd_m]
  exact ⟨h8Skew, le_antisymm (h12_le g n) fun w hw ↦ by
    have hback := h12_le g⁻¹ (g2ActV ι g n) ⟨w, hw, rfl⟩
    rw [show g2ActV ι g⁻¹ (g2ActV ι g n) = n by simp [g2ActV_inv]] at hback
    exact ⟨g2Act ι g⁻¹ w, hback, by rw [g2Act_toLinearMap_apply]; simp [g2Act_inv]⟩⟩

end Q8Averaging

/-! ### 2. Explicit $\mathrm{SU}(3)$ coordinates on $\mathbf{8}, \mathbf{12}$ and branching
(`lem:su3-to-su2-branching`) -/

section SU3BranchingCoords

private def octToC3 (x : 𝕆) : Fin 3 → ℂ :=
  ![⟨x.fst.imJ, x.fst.imK⟩, ⟨x.snd.re, x.snd.imI⟩, ⟨x.snd.imK, x.snd.imJ⟩]
private lemma octToC3_octOfC1C3 (α : ℂ) (z : Fin 3 → ℂ) : octToC3 (octOfC1C3 α z) = z := by
  ext i; fin_cases i <;> (apply Complex.ext <;> simp [octToC3, octOfC1C3_def])
private lemma octOfC1C3_decomp_local (x : 𝕆) :
    x = octOfC1C3 ⟨x.fst.re, x.fst.imI⟩ (octToC3 x) := by ext <;> simp [octOfC1C3_def, octToC3]
private lemma octOfC1C3_add (a₁ a₂ : ℂ) (v₁ v₂ : Fin 3 → ℂ) :
    octOfC1C3 a₁ v₁ + octOfC1C3 a₂ v₂ = octOfC1C3 (a₁ + a₂) (v₁ + v₂) := by
  ext <;> simp [octOfC1C3_def]
private lemma octOfC1C3_smul_zero (r : ℝ) (v : Fin 3 → ℂ) :
    r • octOfC1C3 0 v = octOfC1C3 0 ((r : ℂ) • v) := by ext <;> simp [octOfC1C3_def]
private lemma octToC3_stdI : octToC3 stdI = 0 := by
  ext i; fin_cases i <;> (apply Complex.ext <;> simp [octToC3, stdI_def])
private lemma octOfC1C3_zero_mem_stdPerp (z : Fin 3 → ℂ) : octOfC1C3 0 z ∈ stdPerp :=
  mem_stdPerp_iff_coords.mpr ⟨by simp [octOfC1C3_def], by simp [octOfC1C3_def]⟩
private lemma octOfC1C3_zero_mem_imag (z : Fin 3 → ℂ) :
    octOfC1C3 0 z ∈ CayleyDickson.imaginary ℝ :=
  (mem_stdPerp_iff.mp (octOfC1C3_zero_mem_stdPerp z)).1
private lemma octToC3_su3ToStabStdI (U : Matrix.specialUnitaryGroup (Fin 3) ℂ) (x : 𝕆) :
    octToC3 ((su3ToStabStdI U : RingAut 𝕆) x) = U.1 *ᵥ octToC3 x := by
  conv_lhs => rw [octOfC1C3_decomp_local x]
  rw [su3ToStabStdI_apply_octOfC1C3, octToC3_octOfC1C3]
private lemma octToC3_add (x y : 𝕆) : octToC3 (x + y) = octToC3 x + octToC3 y := by
  ext i; fin_cases i <;> (apply Complex.ext <;> simp [octToC3])
private lemma octToC3_smul (r : ℝ) (x : 𝕆) : octToC3 (r • x) = (r : ℂ) • octToC3 x := by
  ext i; fin_cases i <;> (apply Complex.ext <;> simp [octToC3])
private lemma real_smul_mulVec (r : ℝ) (A : Matrix (Fin 3) (Fin 3) ℂ) (v : Fin 3 → ℂ) :
    (r • A) *ᵥ v = (r : ℂ) • (A *ᵥ v) := by
  ext i; simp [Matrix.mulVec, dotProduct, Finset.mul_sum, Complex.real_smul, mul_assoc]
private def cCrossLocal (u v : Fin 3 → ℂ) : Fin 3 → ℂ :=
  ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]

private lemma octOfC1C3_mul_local (α β : ℂ) (z w : Fin 3 → ℂ) :
    octOfC1C3 α z * octOfC1C3 β w =
      octOfC1C3 (α * β - ∑ k : Fin 3, z k * star (w k))
        (α • w + star β • z + Complex.I • cCrossLocal (star z) (star w)) := by
  ext <;> simp only [octOfC1C3_def, cCrossLocal, Fin.sum_univ_three,
    CayleyDickson.mul_fst, CayleyDickson.mul_snd,
    Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
    Quaternion.re_sub, Quaternion.imI_sub, Quaternion.imJ_sub, Quaternion.imK_sub,
    Quaternion.re_add, Quaternion.imI_add, Quaternion.imJ_add, Quaternion.imK_add,
    Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star,
    Pi.add_apply, Pi.smul_apply, Pi.star_apply, smul_eq_mul, Complex.sub_re, Complex.sub_im,
    Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.star_def, Complex.conj_re, Complex.conj_im, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Fin.isValue] <;> ring

private def su3DerEnd (A : Matrix (Fin 3) (Fin 3) ℂ) : Module.End ℝ 𝕆 where
  toFun x := octOfC1C3 0 (A *ᵥ octToC3 x)
  map_add' x y := by rw [octToC3_add, Matrix.mulVec_add, octOfC1C3_add, add_zero]
  map_smul' r x := by rw [octToC3_smul, Matrix.mulVec_smul]; exact (octOfC1C3_smul_zero r _).symm

private lemma su3DerEnd_mem_octDerSubmodule {A : Matrix (Fin 3) (Fin 3) ℂ}
    (hskew : Aᴴ = -A) (htr : A.trace = 0) : su3DerEnd A ∈ octDerSubmodule := by
  rw [mem_octDerSubmodule_iff]; intro x y; set z := octToC3 x; set w := octToC3 y
  change octOfC1C3 0 (A *ᵥ octToC3 (x * y)) =
    octOfC1C3 0 (A *ᵥ z) * y + x * octOfC1C3 0 (A *ᵥ w)
  conv_lhs => rw [octOfC1C3_decomp_local x, octOfC1C3_decomp_local y]
  conv_rhs => rw [octOfC1C3_decomp_local x, octOfC1C3_decomp_local y]
  rw [octOfC1C3_mul_local, octOfC1C3_mul_local, octOfC1C3_mul_local, octToC3_octOfC1C3,
    octOfC1C3_add]
  have hA (i j : Fin 3) : star (A j i) = -A i j := by
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hskew i) j
  have htr' : A 0 0 + A 1 1 + A 2 2 = 0 := by
    simpa [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_three] using htr
  congr 1
  · simp only [zero_mul, mul_zero, zero_sub, Fin.sum_univ_three, Matrix.mulVec, dotProduct,
      star_add, star_mul', hA 0 0, hA 0 1, hA 0 2, hA 1 0, hA 1 1, hA 1 2, hA 2 0, hA 2 1, hA 2 2]
    ring
  · have hcc : A *ᵥ cCrossLocal (star z) (star w) =
        cCrossLocal (star (A *ᵥ z)) (star w) + cCrossLocal (star z) (star (A *ᵥ w)) := by
      ext i; fin_cases i <;>
        simp [Matrix.mulVec, dotProduct, cCrossLocal, Fin.sum_univ_three, hA]
      · linear_combination (starRingEnd ℂ (z 1) * starRingEnd ℂ (w 2) -
          starRingEnd ℂ (z 2) * starRingEnd ℂ (w 1)) * htr'
      · linear_combination (starRingEnd ℂ (z 2) * starRingEnd ℂ (w 0) -
          starRingEnd ℂ (z 0) * starRingEnd ℂ (w 2)) * htr'
      · linear_combination (starRingEnd ℂ (z 0) * starRingEnd ℂ (w 1) -
          starRingEnd ℂ (z 1) * starRingEnd ℂ (w 0)) * htr'
    rw [Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
      Matrix.mulVec_smul, hcc, smul_add]
    ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, zero_smul, star_zero, zero_add,
      add_zero]; ring

private def mkMatImEnd (f : (Fin 3 → ℂ) → (Fin 3 → ℂ)) (ha : ∀ u v, f (u + v) = f u + f v)
    (hs : ∀ (r : ℝ) u, f ((r : ℂ) • u) = (r : ℂ) • f u) (A : Matrix (Fin 3) (Fin 3) ℂ) :
    Im𝕆 →ₗ[ℝ] Im𝕆 where
  toFun x := ⟨octOfC1C3 0 (A *ᵥ f (octToC3 x.1)), octOfC1C3_zero_mem_imag _⟩
  map_add' x y := Subtype.ext <| by
    simp only [Submodule.coe_add]
    rw [octToC3_add, ha, Matrix.mulVec_add, octOfC1C3_add, add_zero]
  map_smul' r x := Subtype.ext <| by
    simp only [SetLike.val_smul, RingHom.id_apply]
    rw [octToC3_smul, hs, Matrix.mulVec_smul]; exact (octOfC1C3_smul_zero r _).symm

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (ι : V ≃ₗᵢ[ℝ] Im𝕆)
local notation "W" => 𝕆 ⊗[ℝ] V

private noncomputable def mkMatTensor (f : (Fin 3 → ℂ) → (Fin 3 → ℂ))
    (ha : ∀ u v, f (u + v) = f u + f v) (hs : ∀ (r : ℝ) u, f ((r : ℂ) • u) = (r : ℂ) • f u) :
    Matrix (Fin 3) (Fin 3) ℂ →ₗ[ℝ] W where
  toFun A := tensorOfEnd ι (mkMatImEnd f ha hs A)
  map_add' A B := by
    rw [← map_add]; congr 1; refine LinearMap.ext fun x ↦ Subtype.ext ?_
    change octOfC1C3 0 ((A + B) *ᵥ _) = octOfC1C3 0 (A *ᵥ _) + octOfC1C3 0 (B *ᵥ _)
    rw [Matrix.add_mulVec, octOfC1C3_add, add_zero]
  map_smul' r A := by
    rw [← map_smul]; congr 1; refine LinearMap.ext fun x ↦ Subtype.ext ?_
    change octOfC1C3 0 ((r • A) *ᵥ _) = r • octOfC1C3 0 (A *ᵥ _)
    rw [real_smul_mulVec, octOfC1C3_smul_zero]

private noncomputable def su3DerTensor : Matrix (Fin 3) (Fin 3) ℂ →ₗ[ℝ] W :=
  mkMatTensor ι id (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
private noncomputable def su3SymTensor : Matrix (Fin 3) (Fin 3) ℂ →ₗ[ℝ] W :=
  mkMatTensor ι star star_add fun r u ↦ by rw [star_smul, Complex.star_def, Complex.conj_ofReal]

private lemma mkMatTensor_injective {f : (Fin 3 → ℂ) → (Fin 3 → ℂ)}
    {ha : ∀ u v, f (u + v) = f u + f v} {hs : ∀ (r : ℝ) u, f ((r : ℂ) • u) = (r : ℂ) • f u}
    (hfix : ∀ j : Fin 3, f (Pi.single j 1) = Pi.single j 1) :
    Function.Injective (mkMatTensor ι f ha hs) := fun A B h ↦ by
  have hT := tensorOfEnd_injective ι h; ext i j
  have hx := congrArg (fun v : Im𝕆 ↦ octToC3 v.1 i)
    (LinearMap.congr_fun hT ⟨octOfC1C3 0 (Pi.single j 1), octOfC1C3_zero_mem_imag _⟩)
  fin_cases j <;> simpa [mkMatImEnd, octToC3_octOfC1C3, hfix, Matrix.mulVec, dotProduct,
    Fin.sum_univ_three] using hx

private lemma g2Act_su3DerTensor (U : Matrix.specialUnitaryGroup (Fin 3) ℂ)
    (A : Matrix (Fin 3) (Fin 3) ℂ) :
    g2Act ι (su3ToStabStdI U).1 (su3DerTensor ι A) = su3DerTensor ι (U.1 * A * U.1ᴴ) := by
  rw [su3DerTensor, mkMatTensor, LinearMap.coe_mk, AddHom.coe_mk, g2Act_tensorOfEnd]; congr 1
  refine LinearMap.ext fun x ↦ Subtype.ext ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearIsometryEquiv.coe_toLinearEquiv,
    imaginaryIsometry_apply, mkMatImEnd, LinearMap.coe_mk, AddHom.coe_mk, id_eq]
  have hinv : ((su3ToStabStdI U).1)⁻¹ = (su3ToStabStdI U⁻¹).1 :=
    congrArg Subtype.val (map_inv su3ToStabStdI U).symm
  rw [hinv, su3ToStabStdI_apply_octOfC1C3, octToC3_su3ToStabStdI,
    show (U⁻¹ : Matrix.specialUnitaryGroup (Fin 3) ℂ).1 = U.1ᴴ from rfl,
    Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]

private lemma g2Act_su3SymTensor (U : Matrix.specialUnitaryGroup (Fin 3) ℂ)
    (M : Matrix (Fin 3) (Fin 3) ℂ) :
    g2Act ι (su3ToStabStdI U).1 (su3SymTensor ι M) = su3SymTensor ι (U.1 * M * U.1ᵀ) := by
  rw [su3SymTensor, mkMatTensor, LinearMap.coe_mk, AddHom.coe_mk, g2Act_tensorOfEnd]; congr 1
  refine LinearMap.ext fun x ↦ Subtype.ext ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearIsometryEquiv.coe_toLinearEquiv,
    imaginaryIsometry_apply, mkMatImEnd, LinearMap.coe_mk, AddHom.coe_mk]
  have hinv : ((su3ToStabStdI U).1)⁻¹ = (su3ToStabStdI U⁻¹).1 :=
    congrArg Subtype.val (map_inv su3ToStabStdI U).symm
  have hst : star (U.1ᴴ *ᵥ octToC3 x.1) = U.1ᵀ *ᵥ star (octToC3 x.1) := by
    ext i; simp [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply]
  rw [hinv, su3ToStabStdI_apply_octOfC1C3, octToC3_su3ToStabStdI,
    show (U⁻¹ : Matrix.specialUnitaryGroup (Fin 3) ℂ).1 = U.1ᴴ from rfl,
    hst, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]

private noncomputable def stdN0 : V := ι.symm ⟨stdI, (isCayleyDicksonTriple_def stdI stdJ stdL).mp
  isCayleyDicksonTriple_std |>.1⟩
private lemma apply_stdN0 : (ι (stdN0 ι)).1 = stdI := by simp [stdN0]
private lemma norm_stdN0 : ‖stdN0 ι‖ = 1 := by
  rw [← ι.norm_map]; change ‖(ι (stdN0 ι)).1‖ = 1; rw [apply_stdN0]
  exact ((isCayleyDicksonTriple_def stdI stdJ stdL).mp isCayleyDicksonTriple_std).2.2.2.1

private lemma su3DerTensor_mem_su3Comp8Skew {A : Matrix (Fin 3) (Fin 3) ℂ}
    (hskew : Aᴴ = -A) (htr : A.trace = 0) : su3DerTensor ι A ∈ su3Comp8Skew ι (stdN0 ι) := by
  have _ : FiniteDimensional ℝ V := finiteDimensional_of_iso ι
  have hD := su3DerEnd_mem_octDerSubmodule hskew htr
  have hDn : su3DerEnd A stdI = 0 := by
    change octOfC1C3 0 (A *ᵥ octToC3 stdI) = 0
    rw [octToC3_stdI, Matrix.mulVec_zero]; ext <;> simp [octOfC1C3_def]
  have heq : su3DerTensor ι A = tensorOfEnd ι (octDerRestrict (su3DerEnd A) hD) := congrArg _ <|
    LinearMap.ext fun z ↦ Subtype.ext (by simp [mkMatImEnd, octDerRestrict_apply_coe, su3DerEnd])
  rw [su3Comp8Skew_eq_g2Comp14_inf_orth ι (norm_stdN0 ι), heq]
  have h14 := octDer_tensorOfEnd_mem_g2Comp14 ι hD
  refine ⟨h14, (Submodule.mem_orthogonal _ _).mpr ?_⟩
  rw [su3Comp6_14_def]; rintro _ ⟨u, _, rfl⟩
  simp only [su3Embed6Der_apply, inner_sub_left, real_inner_smul_left]
  rw [g2Isotypic_pairwise_orth ι (i := 2) (j := 3) (by decide)
      (g2Comp7Imag_eq_range ι ▸ ⟨_, rfl⟩) h14,
    real_inner_comm _ ((ι (stdN0 ι)).1 ⊗ₜ[ℝ] u), inner_tensorOfEnd_tmul, octDerRestrict_apply_coe,
    octDer_inner_skew hD (ι u).2 (ι (stdN0 ι)).2, apply_stdN0, hDn, inner_zero_right, neg_zero,
    real_inner_comm _ ((ι u).1 ⊗ₜ[ℝ] stdN0 ι), inner_tensorOfEnd_tmul, octDerRestrict_apply_coe,
    apply_stdN0, hDn, inner_zero_left]; ring

private lemma su3SymTensor_mem_su3Comp12 {M : Matrix (Fin 3) (Fin 3) ℂ} (hsym : Mᵀ = M) :
    su3SymTensor ι M ∈ su3Comp12 ι (stdN0 ι) := by
  rw [mem_su3Comp12_iff]
  refine ⟨mkMatImEnd star star_add
    (fun r u ↦ by rw [star_smul, Complex.star_def, Complex.conj_ofReal]) M,
    fun x y ↦ ?_, ?_, fun x ↦ ?_, rfl⟩
  · have hinner (a : 𝕆) (b : stdPerp) (ha : a ∈ CayleyDickson.imaginary ℝ) :
        ⟪a, b.1⟫_ℝ = ∑ k : Fin 3, (octToC3 a k * star (octToC3 b.1 k)).re := by
      obtain ⟨hb0, hb1⟩ := mem_stdPerp_iff_coords.mp b.2
      rw [CayleyDickson.inner_def, Quaternion.inner_def, Quaternion.inner_def, Fin.sum_univ_three]
      simp [octToC3, CayleyDickson.mem_imaginary_iff_re.mp ha, hb0, hb1]; ring
    have hM (i j : Fin 3) : M j i = M i j := congrFun (congrFun hsym i) j
    change ⟪octOfC1C3 0 (M *ᵥ star (octToC3 x.1)), y.1⟫_ℝ =
      ⟪x.1, octOfC1C3 0 (M *ᵥ star (octToC3 y.1))⟫_ℝ
    rw [real_inner_comm y.1, hinner y.1 ⟨_, octOfC1C3_zero_mem_stdPerp _⟩ y.2,
      hinner x.1 ⟨_, octOfC1C3_zero_mem_stdPerp _⟩ x.2]
    simp [octToC3_octOfC1C3, Fin.sum_univ_three, Matrix.mulVec, dotProduct,
      hM 0 1, hM 0 2, hM 1 2]; ring
  · apply Subtype.ext; change octOfC1C3 0 (M *ᵥ star (octToC3 (ι (stdN0 ι)).1)) = 0
    rw [apply_stdN0, octToC3_stdI, star_zero, Matrix.mulVec_zero]; ext <;> simp [octOfC1C3_def]
  · apply Subtype.ext
    have hcross (z : Im𝕆) : octToC3 (crossLeftEnd (ι (stdN0 ι)) z).1 = Complex.I • octToC3 z.1 := by
      ext i; fin_cases i <;> (apply Complex.ext <;> simp [octToC3, crossLeftEnd_apply_coe,
        apply_stdN0, CayleyDickson.cross_apply, stdI_def, CayleyDickson.mem_imaginary_iff_re.mp z.2]
        <;> ring)
    have hcross0 (v : Fin 3 → ℂ) :
        (crossLeftEnd (ι (stdN0 ι)) ⟨octOfC1C3 0 v, octOfC1C3_zero_mem_imag v⟩).1 =
          octOfC1C3 0 (Complex.I • v) := by
      have h2 := congrArg (fun z : Fin 3 → ℂ ↦ (stdPerpEquivC3.symm z).1)
        (stdPerpEquivC3_cross_stdI ⟨octOfC1C3 0 v, octOfC1C3_zero_mem_stdPerp v⟩)
      have h3 : stdPerpEquivC3 ⟨octOfC1C3 0 v, octOfC1C3_zero_mem_stdPerp v⟩ = v := by
        have := congrArg (fun p : stdPerp ↦ octToC3 p.1)
          (stdPerpEquivC3.symm_apply_apply ⟨octOfC1C3 0 v, octOfC1C3_zero_mem_stdPerp v⟩)
        rw [stdPerpEquivC3_symm_apply, octToC3_octOfC1C3, octToC3_octOfC1C3] at this; exact this
      rw [stdPerpEquivC3.symm_apply_apply, stdPerpEquivC3_symm_apply, h3] at h2
      simpa [crossLeftEnd_apply_coe, apply_stdN0] using h2
    change octOfC1C3 0 (M *ᵥ star (octToC3 (crossLeftEnd (ι (stdN0 ι)) x).1)) =
      -(crossLeftEnd (ι (stdN0 ι)) ⟨octOfC1C3 0 (M *ᵥ star (octToC3 x.1)), _⟩).1
    rw [hcross, star_smul, Complex.star_def, Complex.conj_I, neg_smul, Matrix.mulVec_neg,
      Matrix.mulVec_smul, hcross0]; ext <;> simp [octOfC1C3_def]

/-! #### Explicit $Q_8 \subset \mathrm{SU}(2)$ matrices and $\mathrm{SU}(3) \to K$ branching -/

private def mkSU2 (M : Matrix (Fin 2) (Fin 2) ℂ) (hu : Mᴴ * M = 1) (hd : M.det = 1) :
    Matrix.specialUnitaryGroup (Fin 2) ℂ :=
  ⟨M, Matrix.mem_specialUnitaryGroup_iff.mpr ⟨Matrix.mem_unitaryGroup_iff'.mpr hu, hd⟩⟩
private def su2Q8 (c : Fin 4) : Matrix.specialUnitaryGroup (Fin 2) ℂ :=
  let I : ℂ := Complex.I
  match c with
  | 0 => 1
  | 1 => mkSU2 (Matrix.of ![![I, 0], ![0, -I]])
      (by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, I])
      (by rw [Matrix.det_fin_two]; simp [I])
  | 2 => mkSU2 (Matrix.of ![![0, I], ![I, 0]])
      (by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, I])
      (by rw [Matrix.det_fin_two]; simp [I])
  | 3 => mkSU2 (Matrix.of ![![0, -1], ![1, 0]])
      (by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two])
      (by rw [Matrix.det_fin_two]; simp)
private def su2NegOne : Matrix.specialUnitaryGroup (Fin 2) ℂ :=
  mkSU2 (Matrix.of ![![(-1 : ℂ), 0], ![0, -1]])
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two])
    (by rw [Matrix.det_fin_two]; simp)
private lemma sp1_neg_one_eq :
    (sp1ToStabPair (-1 : unitary ℍ[ℝ])).1 = (su3ToStabStdI (su2BlockDiag su2NegOne)).1 := by
  ext1 x; conv_rhs => rw [octOfC1C3_decomp_local x]
  rw [sp1ToStabPair_apply, su3ToStabStdI_apply_octOfC1C3,
    show ((-1 : unitary ℍ[ℝ]) : ℍ[ℝ]) = -1 from rfl]
  ext <;> simp [octOfC1C3_def, octToC3, su2BlockDiag_coe, su2NegOne, mkSU2]
private lemma sp1_qBasis_eq (c : Fin 4) :
    (sp1ToStabPair (qBasisUnitaryLocal c)).1 = (su3ToStabStdI (su2BlockDiag (su2Q8 c))).1 := by
  ext1 x; conv_rhs => rw [octOfC1C3_decomp_local x]
  rw [sp1ToStabPair_apply, su3ToStabStdI_apply_octOfC1C3]
  fin_cases c <;> (ext <;> simp [octOfC1C3_def, octToC3, su2BlockDiag_coe, su2Q8, mkSU2,
    qBasisUnitaryLocal, qBasis_def, qi_def, qj_def, qk_def])

private lemma su2_block_der_W3 {A : Matrix (Fin 3) (Fin 3) ℂ}
    (h0r : ∀ j, A 0 j = 0) (hc0 : ∀ i, A i 0 = 0) (htr : A 1 1 + A 2 2 = 0) :
    su3DerTensor ι A ∈ sectorW3 ι stdI stdJ := by
  refine mem_sectorW3_std_of_k0_fix_and_avg_zero ι ?_ ?_
  · rw [sp1_neg_one_eq, g2Act_su3DerTensor]; congr 1
    ext r s; fin_cases r <;> fin_cases s <;> simp [su2BlockDiag_coe, su2NegOne, mkSU2,
      Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_three, h0r, hc0]
  · simp_rw [sp1_qBasis_eq, g2Act_su3DerTensor, ← map_sum]
    rw [show ∑ c : Fin 4, (su2BlockDiag (su2Q8 c)).1 * A * (su2BlockDiag (su2Q8 c)).1ᴴ = 0 by
      ext r s; fin_cases r <;> fin_cases s <;>
        simp [Fin.sum_univ_four, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_three,
          su2BlockDiag_coe, su2Q8, mkSU2, h0r, hc0]
      · ring_nf; simp [Complex.I_sq]; linear_combination 2 * htr
      · ring_nf; simp [Complex.I_sq]
      · ring_nf; simp [Complex.I_sq]
      · ring_nf; simp [Complex.I_sq]; linear_combination 2 * htr, map_zero]

private lemma su2_block_sym_W3 {M : Matrix (Fin 3) (Fin 3) ℂ}
    (h0r : ∀ j, M 0 j = 0) (hc0 : ∀ i, M i 0 = 0) (h12 : M 2 1 = M 1 2) :
    su3SymTensor ι M ∈ sectorW3 ι stdI stdJ := by
  refine mem_sectorW3_std_of_k0_fix_and_avg_zero ι ?_ ?_
  · rw [sp1_neg_one_eq, g2Act_su3SymTensor]; congr 1
    ext r s; fin_cases r <;> fin_cases s <;> simp [su2BlockDiag_coe, su2NegOne, mkSU2,
      Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_three, h0r, hc0]
  · simp_rw [sp1_qBasis_eq, g2Act_su3SymTensor, ← map_sum]
    rw [show ∑ c : Fin 4, (su2BlockDiag (su2Q8 c)).1 * M * (su2BlockDiag (su2Q8 c)).1ᵀ = 0 by
      ext r s; fin_cases r <;> fin_cases s <;>
        simp [Fin.sum_univ_four, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_three,
          su2BlockDiag_coe, su2Q8, mkSU2, h0r, hc0, h12]
      · ring_nf; simp [Complex.I_sq]
      · ring_nf; simp [Complex.I_sq], map_zero]

private lemma su2_block_W4_eq_neg {A : Matrix (Fin 3) (Fin 3) ℂ}
    (hblk : A 0 0 = 0 ∧ A 1 1 = 0 ∧ A 1 2 = 0 ∧ A 2 1 = 0 ∧ A 2 2 = 0) :
    (su2BlockDiag su2NegOne).1 * A * (su2BlockDiag su2NegOne).1ᴴ = -A ∧
    (su2BlockDiag su2NegOne).1 * A * (su2BlockDiag su2NegOne).1ᵀ = -A := by
  obtain ⟨h00, h11, h12, h21, h22⟩ := hblk
  have h1 : (su2BlockDiag su2NegOne).1 * A * (su2BlockDiag su2NegOne).1ᴴ = -A := by
    ext r s; fin_cases r <;> fin_cases s <;> simp [su2BlockDiag_coe, su2NegOne, mkSU2,
      Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_three, h00, h11, h12, h21, h22]
  have hht : (su2BlockDiag su2NegOne).1ᴴ = (su2BlockDiag su2NegOne).1ᵀ := by
    ext r s; fin_cases r <;> fin_cases s <;> simp [su2BlockDiag_coe, su2NegOne, mkSU2]
  exact ⟨h1, hht ▸ h1⟩

/-- For unit $n \in A \subset V$, $K = \mathrm{Stab}_{G_2}(u, v) \le \mathrm{SU}(3)_n$
(`lem:su3-to-su2-branching`). -/
theorem stabPair_le_stabUnit_of_mem_subA {u v : 𝕆} (huv : IsOrthonormalImagPair u v) {n : V}
    (hnA : n ∈ subA ι u v) : stabPair u v ≤ stabUnit (ι n).1 := fun _ hk ↦
  mem_stabUnit_iff.mpr <|
    stabPair_fix_quatH hk (hatA_eq_quatH_inf_imaginary huv ▸ (mem_subA_iff ι).mp hnA).1

/-- For unit $n \in A \subset V$, $K \le \mathrm{SU}(3)_n$ is conjugate in $G_2$ to the standard
block-diagonal embedding $\mathrm{diag}(1, \mathrm{SU}(2)) \hookrightarrow \mathrm{SU}(3)$
(`lem:su3-to-su2-branching`). -/
theorem exists_aut_stabUnit_stabPair_block {u v : 𝕆} (huv : IsOrthonormalImagPair u v) {n : V}
    (hn : ‖n‖ = 1) (hnA : n ∈ subA ι u v) :
    ∃ g : RingAut 𝕆, g stdI = (ι n).1 ∧
      (∀ h : RingAut 𝕆, h ∈ stabUnit (ι n).1 ↔
        ∃ U : Matrix.specialUnitaryGroup (Fin 3) ℂ, h = g * (su3ToStabStdI U).1 * g⁻¹) ∧
      (∀ k : RingAut 𝕆, k ∈ stabPair u v ↔
        ∃ B : Matrix.specialUnitaryGroup (Fin 2) ℂ,
          k = g * (su3ToStabStdI (su2BlockDiag B)).1 * g⁻¹) := by
  obtain ⟨v', hpair, _, hstab⟩ := exists_orthonormal_pair_same_quatH huv
    ((mem_subA_iff ι).mp hnA) (by simpa using ι.norm_map n ▸ hn)
  obtain ⟨l, ht⟩ := exists_cdTriple_of_orthonormal_pair hpair; let g := frameEquiv ht
  have hgi : g⁻¹ (ι n).1 = stdI := by rw [← frameEquiv_stdI ht]; exact g.symm_apply_apply stdI
  have hgj : g⁻¹ v' = stdJ := by rw [← frameEquiv_stdJ ht]; exact g.symm_apply_apply stdJ
  refine ⟨g, frameEquiv_stdI ht, fun h ↦ ⟨fun hh ↦ ?_, fun ⟨U, hU⟩ ↦ ?_⟩, fun k ↦ ?_⟩
  · let h₀ : stabUnit stdI := ⟨g⁻¹ * h * g, mem_stabUnit_iff.mpr (by
      change g⁻¹ (h (g stdI)) = stdI; rw [frameEquiv_stdI ht, mem_stabUnit_iff.mp hh, hgi])⟩
    exact ⟨su3ToStabStdI.symm h₀, by
      rw [show (su3ToStabStdI (su3ToStabStdI.symm h₀) : RingAut 𝕆) = h₀.1 from
        congrArg Subtype.val (su3ToStabStdI.apply_symm_apply h₀)]; simp [h₀, mul_assoc]⟩
  · rw [hU, mem_stabUnit_iff]; change g ((su3ToStabStdI U).1 (g⁻¹ (ι n).1)) = (ι n).1
    rw [hgi, mem_stabUnit_iff.mp (su3ToStabStdI U).2, frameEquiv_stdI ht]
  · rw [← hstab]; refine ⟨fun hk ↦ ?_, fun ⟨B, hB⟩ ↦ ?_⟩
    · let k₀ : stabPair stdI stdJ := ⟨g⁻¹ * k * g, mem_stabPair_iff.mpr <|
        let ⟨h1, h2⟩ := mem_stabPair_iff.mp hk
        ⟨by change g⁻¹ (k (g stdI)) = stdI; rw [frameEquiv_stdI ht, h1, hgi],
         by change g⁻¹ (k (g stdJ)) = stdJ; rw [frameEquiv_stdJ ht, h2, hgj]⟩⟩
      let U := su3ToStabStdI.symm ⟨k₀.1, stabPair_le_stabUnit_left stdI stdJ k₀.2⟩
      have hUeq : (su3ToStabStdI U : RingAut 𝕆) = k₀.1 :=
        congrArg Subtype.val (su3ToStabStdI.apply_symm_apply _)
      obtain ⟨B, hB⟩ := (mem_stabPair_iff_mem_range_su2BlockDiag U).mp (hUeq.symm ▸ k₀.2)
      exact ⟨B, by rw [hB, hUeq]; simp [k₀, mul_assoc]⟩
    · obtain ⟨h1, h2⟩ := mem_stabPair_iff.mp
        ((mem_stabPair_iff_mem_range_su2BlockDiag (su2BlockDiag B)).mpr ⟨B, rfl⟩)
      rw [hB, mem_stabPair_iff]
      exact ⟨by change g ((su3ToStabStdI (su2BlockDiag B)).1 (g⁻¹ (ι n).1)) = (ι n).1
                rw [hgi, h1, frameEquiv_stdI ht],
        by change g ((su3ToStabStdI (su2BlockDiag B)).1 (g⁻¹ v')) = v'
           rw [hgj, h2, frameEquiv_stdJ ht]⟩

private lemma finrank_le_of_li [FiniteDimensional ℝ V] {d : ℕ} {S : Submodule ℝ W} (f : Fin d → W)
    (hmem : ∀ i, f i ∈ S) (hli : LinearIndependent ℝ f) : d ≤ Module.finrank ℝ S := by
  have hfin := Submodule.finrank_mono
    (Submodule.span_le.mpr (Set.range_subset_iff.mpr hmem) : Submodule.span ℝ (Set.range f) ≤ S)
  rwa [finrank_span_eq_card hli, Fintype.card_fin] at hfin
private lemma finrank_le_of_li_slice [FiniteDimensional ℝ V] {n m off : ℕ} {S : Submodule ℝ W}
    {f : Fin n → W} (hli : LinearIndependent ℝ f) (hb : off + m ≤ n)
    (hmem : ∀ i : Fin m, f ⟨i.1 + off, by omega⟩ ∈ S) : m ≤ Module.finrank ℝ S :=
  finrank_le_of_li (fun i : Fin m ↦ f ⟨i.1 + off, by omega⟩) hmem
    (hli.comp _ fun _ _ h ↦ Fin.ext (by have := Fin.mk.inj h; omega))
private def stdBasis8 : Fin 8 → Matrix (Fin 3) (Fin 3) ℂ :=
  let I : ℂ := Complex.I
  ![Matrix.of ![![-2 * I, 0, 0], ![0, I, 0], ![0, 0, I]],
    Matrix.of ![![0, 0, 0], ![0, I, 0], ![0, 0, -I]],
    Matrix.of ![![0, 0, 0], ![0, 0, -1], ![0, 1, 0]],
    Matrix.of ![![0, 0, 0], ![0, 0, I], ![0, I, 0]],
    Matrix.of ![![0, -1, 0], ![1, 0, 0], ![0, 0, 0]],
    Matrix.of ![![0, I, 0], ![I, 0, 0], ![0, 0, 0]],
    Matrix.of ![![0, 0, -1], ![0, 0, 0], ![1, 0, 0]],
    Matrix.of ![![0, 0, I], ![0, 0, 0], ![I, 0, 0]]]
private def symE (r c : Fin 3) (v : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j ↦ if (i = r ∧ j = c) ∨ (i = c ∧ j = r) then v else 0
private def stdBasis12 : Fin 12 → Matrix (Fin 3) (Fin 3) ℂ :=
  let I : ℂ := Complex.I
  ![symE 0 0 1, symE 0 0 I, symE 1 1 1, symE 1 1 I, symE 2 2 1, symE 2 2 I,
    symE 1 2 1, symE 1 2 I, symE 0 1 1, symE 0 1 I, symE 0 2 1, symE 0 2 I]
private lemma stdBasis8_mem (k : Fin 8) :
    su3DerTensor ι (stdBasis8 k) ∈ su3Comp8Skew ι (stdN0 ι) :=
  su3DerTensor_mem_su3Comp8Skew ι
    (by fin_cases k <;> (ext r s; fin_cases r <;> fin_cases s <;> simp [stdBasis8]))
    (by fin_cases k <;> simp [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_three, stdBasis8]; ring)
private lemma stdBasis8_li :
    LinearIndependent ℝ (fun k : Fin 8 ↦ su3DerTensor ι (stdBasis8 k)) := by
  rw [Fintype.linearIndependent_iff]; intro c hc; simp_rw [← map_smul, ← map_sum] at hc
  have he (i j : Fin 3) := congrFun (congrFun (mkMatTensor_injective ι (fun _ ↦ rfl)
    (hc.trans (map_zero (su3DerTensor ι)).symm)) i) j
  have h00 := congrArg Complex.im (he 0 0); have h11 := congrArg Complex.im (he 1 1)
  have h12r := congrArg Complex.re (he 1 2); have h12i := congrArg Complex.im (he 1 2)
  have h01r := congrArg Complex.re (he 0 1); have h01i := congrArg Complex.im (he 0 1)
  have h02r := congrArg Complex.re (he 0 2); have h02i := congrArg Complex.im (he 0 2)
  simp [Fin.sum_univ_eight, stdBasis8] at h00 h11 h12r h12i h01r h01i h02r h02i
  intro k; fin_cases k <;> (dsimp; linarith)
private lemma stdBasis12_mem (k : Fin 12) :
    su3SymTensor ι (stdBasis12 k) ∈ su3Comp12 ι (stdN0 ι) :=
  su3SymTensor_mem_su3Comp12 ι (by
    fin_cases k <;> ext r s <;> fin_cases r <;> fin_cases s <;> simp [stdBasis12, symE])
private lemma stdBasis12_li :
    LinearIndependent ℝ (fun k : Fin 12 ↦ su3SymTensor ι (stdBasis12 k)) := by
  rw [Fintype.linearIndependent_iff]; intro c hc; simp_rw [← map_smul, ← map_sum] at hc
  have he (i j : Fin 3) := congrFun (congrFun (mkMatTensor_injective ι
    (fun j ↦ by ext k; by_cases hk : k = j <;> simp [hk])
    (hc.trans (map_zero (su3SymTensor ι)).symm)) i) j
  have h00r := congrArg Complex.re (he 0 0); have h00i := congrArg Complex.im (he 0 0)
  have h11r := congrArg Complex.re (he 1 1); have h11i := congrArg Complex.im (he 1 1)
  have h22r := congrArg Complex.re (he 2 2); have h22i := congrArg Complex.im (he 2 2)
  have h12r := congrArg Complex.re (he 1 2); have h12i := congrArg Complex.im (he 1 2)
  have h01r := congrArg Complex.re (he 0 1); have h01i := congrArg Complex.im (he 0 1)
  have h02r := congrArg Complex.re (he 0 2); have h02i := congrArg Complex.im (he 0 2)
  simp [Fin.sum_univ_def, List.finRange_succ, List.finRange_zero, stdBasis12, symE]
    at h00r h00i h11r h11i h22r h22i h12r h12i h01r h01i h02r h02i
  intro k; fin_cases k <;> (dsimp; linarith)

private lemma su3DerTensor_stdBasis8_0_mem_sectorW1 :
    su3DerTensor ι (stdBasis8 0) ∈ sectorW1 ι stdI stdJ := by
  rw [mem_sectorW1_iff]; intro k hk; obtain ⟨q, hq⟩ := sp1ToStabPair.surjective ⟨k, hk⟩
  rw [show k = (su3ToStabStdI (su2BlockDiag (sp1ToSu2 q))).1 by
    rw [su3ToStabStdI_su2BlockDiag_sp1ToSu2, hq], g2Act_su3DerTensor]; congr 1
  have hU := Matrix.mem_unitaryGroup_iff.mp
    (Matrix.specialUnitaryGroup_le_unitaryGroup (sp1ToSu2 q).2)
  have h00 := congrFun (congrFun hU 0) 0; have h01 := congrFun (congrFun hU 0) 1
  have h10 := congrFun (congrFun hU 1) 0; have h11 := congrFun (congrFun hU 1) 1
  simp only [Matrix.mul_apply, Matrix.star_apply, Complex.star_def, Matrix.one_apply,
    Fin.sum_univ_two, Fin.isValue, ite_true, Fin.reduceEq, ite_false] at h00 h01 h10 h11
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [stdBasis8, su2BlockDiag_coe, Matrix.mul_apply, Fin.sum_univ_three]
  · linear_combination Complex.I * h00
  · linear_combination Complex.I * h01
  · linear_combination Complex.I * h10
  · linear_combination Complex.I * h11

private lemma su3SymTensor_stdBasis12_W1 {k : Fin 12} (hk : k = 0 ∨ k = 1) :
    su3SymTensor ι (stdBasis12 k) ∈ sectorW1 ι stdI stdJ := by
  rw [mem_sectorW1_iff]; intro g hg; obtain ⟨q, hq⟩ := sp1ToStabPair.surjective ⟨g, hg⟩
  rw [show g = (su3ToStabStdI (su2BlockDiag (sp1ToSu2 q))).1 by
    rw [su3ToStabStdI_su2BlockDiag_sp1ToSu2, hq], g2Act_su3SymTensor]; congr 1
  rcases hk with rfl | rfl <;> (ext i j; fin_cases i <;> fin_cases j <;>
    simp [stdBasis12, symE, Matrix.vecHead, Matrix.vecTail, su2BlockDiag_coe, Matrix.mul_apply])
private lemma finrank_su3Comp8Skew_sectors_std :
    Module.finrank ℝ ↥(su3Comp8Skew ι (stdN0 ι) ⊓ sectorW1 ι stdI stdJ) = 1 ∧
    Module.finrank ℝ ↥(su3Comp8Skew ι (stdN0 ι) ⊓ sectorW3 ι stdI stdJ) = 3 ∧
    Module.finrank ℝ ↥(su3Comp8Skew ι (stdN0 ι) ⊓ sectorW4 ι stdI stdJ) = 4 := by
  have _ : FiniteDimensional ℝ V := finiteDimensional_of_iso ι
  have h1 := finrank_le_of_li_slice (S := su3Comp8Skew ι (stdN0 ι) ⊓ sectorW1 ι stdI stdJ)
    (stdBasis8_li ι) (m := 1) (off := 0) (by omega) fun i ↦
      ⟨stdBasis8_mem ι _, by fin_cases i; exact su3DerTensor_stdBasis8_0_mem_sectorW1 ι⟩
  have h3 := finrank_le_of_li_slice (S := su3Comp8Skew ι (stdN0 ι) ⊓ sectorW3 ι stdI stdJ)
    (stdBasis8_li ι) (m := 3) (off := 1) (by omega) fun i ↦ ⟨stdBasis8_mem ι _,
      su2_block_der_W3 ι (fun j ↦ by fin_cases i <;> fin_cases j <;> simp [stdBasis8])
        (fun j ↦ by fin_cases i <;> fin_cases j <;> simp [stdBasis8])
        (by fin_cases i <;> simp [stdBasis8])⟩
  have h4 := finrank_le_of_li_slice (S := su3Comp8Skew ι (stdN0 ι) ⊓ sectorW4 ι stdI stdJ)
    (stdBasis8_li ι) (m := 4) (off := 4) (by omega) fun i ↦ ⟨stdBasis8_mem ι _,
      mem_sectorW4_std_of_k0_neg ι <| by
        rw [sp1_neg_one_eq, g2Act_su3DerTensor, ← map_neg]
        exact congrArg _ (su2_block_W4_eq_neg (by fin_cases i <;> simp [stdBasis8])).1⟩
  have hsum := finrank_eq_sum_sectors_std ι (M := su3Comp8Skew ι (stdN0 ι)) fun _ hk _ hw ↦
    stabUnit_mem_su3Comp8Skew ι (apply_stdN0 ι ▸ stabPair_le_stabUnit_left _ _ hk) hw
  rw [finrank_su3Comp8Skew ι (norm_stdN0 ι)] at hsum; omega
private lemma finrank_su3Comp12_sectors_std :
    Module.finrank ℝ ↥(su3Comp12 ι (stdN0 ι) ⊓ sectorW1 ι stdI stdJ) = 2 ∧
    Module.finrank ℝ ↥(su3Comp12 ι (stdN0 ι) ⊓ sectorW3 ι stdI stdJ) = 6 ∧
    Module.finrank ℝ ↥(su3Comp12 ι (stdN0 ι) ⊓ sectorW4 ι stdI stdJ) = 4 := by
  have _ : FiniteDimensional ℝ V := finiteDimensional_of_iso ι
  have h1 := finrank_le_of_li_slice (S := su3Comp12 ι (stdN0 ι) ⊓ sectorW1 ι stdI stdJ)
    (stdBasis12_li ι) (m := 2) (off := 0) (by omega) fun i ↦
      ⟨stdBasis12_mem ι _, su3SymTensor_stdBasis12_W1 ι (by fin_cases i <;> simp)⟩
  have h3 := finrank_le_of_li_slice (S := su3Comp12 ι (stdN0 ι) ⊓ sectorW3 ι stdI stdJ)
    (stdBasis12_li ι) (m := 6) (off := 2) (by omega) fun i ↦ ⟨stdBasis12_mem ι _,
      su2_block_sym_W3 ι (fun j ↦ by fin_cases i <;> fin_cases j <;> simp [stdBasis12, symE])
        (fun j ↦ by fin_cases i <;> fin_cases j <;> simp [stdBasis12, symE])
        (by fin_cases i <;> simp [stdBasis12, symE])⟩
  have h4 := finrank_le_of_li_slice (S := su3Comp12 ι (stdN0 ι) ⊓ sectorW4 ι stdI stdJ)
    (stdBasis12_li ι) (m := 4) (off := 8) (by omega) fun i ↦ ⟨stdBasis12_mem ι _,
      mem_sectorW4_std_of_k0_neg ι <| by
        rw [sp1_neg_one_eq, g2Act_su3SymTensor, ← map_neg]
        exact congrArg _ (su2_block_W4_eq_neg (by fin_cases i <;> simp [stdBasis12, symE])).2⟩
  have hsum := finrank_eq_sum_sectors_std ι (M := su3Comp12 ι (stdN0 ι)) fun _ hk _ hw ↦
    stabUnit_mem_su3Comp12 ι (apply_stdN0 ι ▸ stabPair_le_stabUnit_left _ _ hk) hw
  rw [finrank_su3Comp12 ι (norm_stdN0 ι)] at hsum; omega
private lemma exists_frameEquiv_std {u v : 𝕆} (huv : IsOrthonormalImagPair u v) {n : V}
    (hn : ‖n‖ = 1) (hnA : n ∈ subA ι u v) :
    ∃ g : RingAut 𝕆, g stdI = (ι n).1 ∧ g2ActV ι g (stdN0 ι) = n ∧
      Submodule.map (g2Act ι g).toLinearMap (sectorW1 ι stdI stdJ) = sectorW1 ι u v ∧
      Submodule.map (g2Act ι g).toLinearMap (sectorW3 ι stdI stdJ) = sectorW3 ι u v ∧
      Submodule.map (g2Act ι g).toLinearMap (sectorW4 ι stdI stdJ) = sectorW4 ι u v := by
  obtain ⟨v', hpair, hq, hs⟩ := exists_orthonormal_pair_same_quatH huv
    ((mem_subA_iff ι).mp hnA) (by simpa using ι.norm_map n ▸ hn)
  obtain ⟨hW1, hW3, hW4⟩ := sectors_eq_of_quatH_eq ι huv hpair hq hs
  obtain ⟨l, ht⟩ := exists_cdTriple_of_orthonormal_pair hpair; let g := frameEquiv ht
  have hsec := map_sectors_g2Act ι g isCayleyDicksonTriple_std.isOrthonormalImagPair
  rw [frameEquiv_stdI ht, frameEquiv_stdJ ht, hW1, hW3, hW4] at hsec
  exact ⟨g, frameEquiv_stdI ht, ι.injective <| Subtype.ext <| by
    rw [coe_apply_g2ActV, apply_stdN0]; exact frameEquiv_stdI ht, hsec.1, hsec.2.1, hsec.2.2⟩
private lemma finrank_map_inf_map_g2Act (g : RingAut 𝕆) (S T : Submodule ℝ W) :
    Module.finrank ℝ ↥(Submodule.map (g2Act ι g).toLinearMap S ⊓
      Submodule.map (g2Act ι g).toLinearMap T) = Module.finrank ℝ ↥(S ⊓ T) := by
  rw [← Submodule.map_inf _ (g2Act ι g).injective]
  exact LinearEquiv.finrank_map_eq (g2Act ι g).toLinearEquiv (S ⊓ T)

/-- Branching $\mathbf{1} \downarrow_K = \mathbf{1}$ (`lem:su3-to-su2-branching`). -/
theorem su3Comp1_le_sectorW1 {u v : 𝕆} (huv : IsOrthonormalImagPair u v) {n : V}
    (hnA : n ∈ subA ι u v) : su3Comp1 ι n ≤ sectorW1 ι u v := fun _ hw ↦
  (mem_sectorW1_iff ι).mpr fun _ hk ↦
    stabUnit_fix_su3Comp1 ι (stabPair_le_stabUnit_of_mem_subA ι huv hnA hk) hw

/-- Branching $\mathbf{6} \downarrow_K = 2 \cdot \mathbf{1} \oplus \mathbf{4}$ on
`su3Comp6_7Real n` (`lem:su3-to-su2-branching`). -/
theorem finrank_su3Comp6_7Real_sectors {u v : 𝕆} (huv : IsOrthonormalImagPair u v) {n : V}
    (hn : ‖n‖ = 1) (hnA : n ∈ subA ι u v) :
    Module.finrank ℝ ↥(su3Comp6_7Real n ⊓ sectorW1 ι u v) = 2 ∧
    su3Comp6_7Real n ⊓ sectorW3 ι u v = ⊥ ∧
    Module.finrank ℝ ↥(su3Comp6_7Real n ⊓ sectorW4 ι u v) = 4 := by
  have _ : FiniteDimensional ℝ V := finiteDimensional_of_iso ι
  have h1H : (1 : 𝕆) ∈ quatH u v := quatH_eq_span u v ▸ Submodule.subset_span (by simp)
  have h3bot : su3Comp6_7Real n ⊓ sectorW3 ι u v = ⊥ :=
    (Submodule.eq_bot_iff _).mpr fun w ⟨hw6, hw3⟩ ↦ by
      obtain ⟨x, _, rfl⟩ := su3Comp6_7Real_def n ▸ hw6
      exact Submodule.disjoint_def.mp (isCompl_halfPlus_halfMinus (V := V) u v).disjoint _
        (by rw [halfPlus_def, su3Embed6A_apply]; exact ⟨⟨1, h1H⟩ ⊗ₜ[ℝ] x, rfl⟩)
        (sectorW3_le_halfMinus ι huv hw3)
  have hA1 : Module.finrank ℝ ↥(subA ι u v ⊓ su3PerpV n) = 2 := by
    have hsup : Submodule.span ℝ {n} ⊔ (subA ι u v ⊓ su3PerpV n) = subA ι u v :=
      le_antisymm (sup_le (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hnA)) inf_le_left)
        fun x hx ↦ by
          rw [show x = ⟪n, x⟫_ℝ • n + (x - ⟪n, x⟫_ℝ • n) by abel]
          exact Submodule.add_mem_sup (Submodule.smul_mem _ _ (Submodule.subset_span rfl))
            ⟨Submodule.sub_mem _ hx (Submodule.smul_mem _ _ hnA), mem_su3PerpV_iff.mpr (by
              rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hn]; ring)⟩
    have hinf : Submodule.span ℝ {n} ⊓ (subA ι u v ⊓ su3PerpV n) = ⊥ :=
      (Submodule.eq_bot_iff _).mpr fun x ⟨h1, _, h2⟩ ↦ by
        obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp h1; have h2' := mem_su3PerpV_iff.mp h2
        rw [real_inner_smul_right, real_inner_self_eq_norm_sq, hn, one_pow, mul_one] at h2'
        simp [h2']
    have h := Submodule.finrank_sup_add_finrank_inf_eq (Submodule.span ℝ {n})
      (subA ι u v ⊓ su3PerpV n)
    have hn0 : n ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hn; norm_num at hn
    rw [hsup, hinf, finrank_bot, add_zero, finrank_subA ι huv, finrank_span_singleton hn0] at h
    omega
  have hinj6 : Function.Injective (su3Embed6A (V := V)) := fun x y h ↦ by
    have h0 := congrArg (⟪(1 : 𝕆) ⊗ₜ[ℝ] (x - y), ·⟫_ℝ) (sub_eq_zero.mpr h)
    rw [su3Embed6A_apply, su3Embed6A_apply, ← TensorProduct.tmul_sub, TensorProduct.inner_tmul,
      inner_zero_right, real_inner_self_eq_norm_sq, norm_one, one_pow, one_mul] at h0
    exact sub_eq_zero.mp (inner_self_eq_zero (𝕜 := ℝ).mp h0)
  have h1ge : 2 ≤ Module.finrank ℝ ↥(su3Comp6_7Real n ⊓ sectorW1 ι u v) := by
    have hf := Submodule.finrank_mono (show Submodule.map su3Embed6A (subA ι u v ⊓ su3PerpV n) ≤
      su3Comp6_7Real n ⊓ sectorW1 ι u v by
        rintro _ ⟨x, ⟨hxA, hxp⟩, rfl⟩
        exact ⟨su3Comp6_7Real_def n ▸ ⟨x, hxp, rfl⟩,
          su3Embed6A_apply x ▸ sectorW1_eq_subHA_sup_range_epsilonElem ι huv ▸
            Submodule.mem_sup_left (tmul_mem_subHA ι h1H hxA)⟩)
    rwa [(Submodule.equivMapOfInjective _ hinj6 _).finrank_eq.symm, hA1] at hf
  have h4ge : 4 ≤ Module.finrank ℝ ↥(su3Comp6_7Real n ⊓ sectorW4 ι u v) := by
    have hf := Submodule.finrank_mono (show Submodule.map su3Embed6A (subB ι u v) ≤
      su3Comp6_7Real n ⊓ sectorW4 ι u v by
        rintro _ ⟨x, hxB, rfl⟩
        exact ⟨su3Comp6_7Real_def n ▸ ⟨x, mem_su3PerpV_iff.mpr ((Submodule.mem_orthogonal _ _).mp
            (subB_eq_orthogonal_subA ι huv ▸ hxB) n hnA), rfl⟩,
          su3Embed6A_apply x ▸ sectorW4_def ι u v ▸
            Submodule.mem_sup_left (tmul_mem_subHB ι h1H hxB)⟩)
    rwa [(Submodule.equivMapOfInjective _ hinj6 _).finrank_eq.symm, finrank_subB ι huv] at hf
  have hdisj : (su3Comp6_7Real n ⊓ sectorW1 ι u v) ⊓ (su3Comp6_7Real n ⊓ sectorW4 ι u v) = ⊥ :=
    (Submodule.eq_bot_iff _).mpr fun x ⟨hx1, hx4⟩ ↦ inner_self_eq_zero (𝕜 := ℝ).mp <|
      (Submodule.mem_orthogonal _ x).mp (sectorW1_le_orthogonal_sectorW4 ι huv hx1.2) x hx4.2
  have hadd := Submodule.finrank_sup_add_finrank_inf_eq
    (su3Comp6_7Real n ⊓ sectorW1 ι u v) (su3Comp6_7Real n ⊓ sectorW4 ι u v)
  have hle := Submodule.finrank_mono (sup_le (inf_le_left : su3Comp6_7Real n ⊓ sectorW1 ι u v ≤ _)
    (inf_le_left : su3Comp6_7Real n ⊓ sectorW4 ι u v ≤ _))
  have h6 : Module.finrank ℝ (su3Comp6_7Real n) = 6 := by
    rw [su3Comp6_7Real_def, (Submodule.equivMapOfInjective _ hinj6 _).finrank_eq.symm,
      finrank_su3PerpV ι hn]
  rw [hdisj, finrank_bot, add_zero] at hadd; rw [h6] at hle; exact ⟨by omega, h3bot, by omega⟩

/-- Branching $\mathbf{8} \downarrow_K = \mathbf{1} \oplus \mathbf{3} \oplus \mathbf{4}$ on
`su3Comp8Skew ι n` (`lem:su3-to-su2-branching`). -/
theorem finrank_su3Comp8Skew_sectors {u v : 𝕆} (huv : IsOrthonormalImagPair u v) {n : V}
    (hn : ‖n‖ = 1) (hnA : n ∈ subA ι u v) :
    Module.finrank ℝ ↥(su3Comp8Skew ι n ⊓ sectorW1 ι u v) = 1 ∧
    Module.finrank ℝ ↥(su3Comp8Skew ι n ⊓ sectorW3 ι u v) = 3 ∧
    Module.finrank ℝ ↥(su3Comp8Skew ι n ⊓ sectorW4 ι u v) = 4 := by
  obtain ⟨g, _, hgn, hW1, hW3, hW4⟩ := exists_frameEquiv_std ι huv hn hnA
  have hc := (map_su3Comp8Skew_12_g2Act ι g (norm_stdN0 ι)).1; rw [hgn] at hc
  rw [← hc, ← hW1, ← hW3, ← hW4, finrank_map_inf_map_g2Act, finrank_map_inf_map_g2Act,
    finrank_map_inf_map_g2Act]; exact finrank_su3Comp8Skew_sectors_std ι

/-- Branching $\mathbf{12} \downarrow_K = 2 \cdot \mathbf{1} \oplus 2 \cdot \mathbf{3} \oplus
\mathbf{4}$ on `su3Comp12 ι n` (`lem:su3-to-su2-branching`). -/
theorem finrank_su3Comp12_sectors {u v : 𝕆} (huv : IsOrthonormalImagPair u v) {n : V}
    (hn : ‖n‖ = 1) (hnA : n ∈ subA ι u v) :
    Module.finrank ℝ ↥(su3Comp12 ι n ⊓ sectorW1 ι u v) = 2 ∧
    Module.finrank ℝ ↥(su3Comp12 ι n ⊓ sectorW3 ι u v) = 6 ∧
    Module.finrank ℝ ↥(su3Comp12 ι n ⊓ sectorW4 ι u v) = 4 := by
  obtain ⟨g, _, hgn, hW1, hW3, hW4⟩ := exists_frameEquiv_std ι huv hn hnA
  have hc := (map_su3Comp8Skew_12_g2Act ι g (norm_stdN0 ι)).2; rw [hgn] at hc
  rw [← hc, ← hW1, ← hW3, ← hW4, finrank_map_inf_map_g2Act, finrank_map_inf_map_g2Act,
    finrank_map_inf_map_g2Act]; exact finrank_su3Comp12_sectors_std ι

/-- Each of the four $\mathrm{SU}(3)_n$-modules $\mathbf{1}, \mathbf{6}, \mathbf{8}, \mathbf{12}$
contains a nonzero $K$-fixed vector (`lem:su3-to-su2-branching`). -/
theorem su3_modules_inf_sectorW1_ne_bot {u v : 𝕆} (huv : IsOrthonormalImagPair u v) {n : V}
    (hn : ‖n‖ = 1) (hnA : n ∈ subA ι u v) :
    su3Comp1 ι n ⊓ sectorW1 ι u v ≠ ⊥ ∧
    su3Comp6_7Real n ⊓ sectorW1 ι u v ≠ ⊥ ∧
    su3Comp8Skew ι n ⊓ sectorW1 ι u v ≠ ⊥ ∧
    su3Comp12 ι n ⊓ sectorW1 ι u v ≠ ⊥ := by
  have hne (S : Submodule ℝ W) (h : 0 < Module.finrank ℝ S) : S ≠ ⊥ := fun hb ↦ by
    rw [hb, finrank_bot] at h; exact lt_irrefl 0 h
  exact ⟨hne _ (by rw [inf_eq_left.mpr (su3Comp1_le_sectorW1 ι huv hnA),
      finrank_su3Comp1 ι hn]; norm_num),
    hne _ (by rw [(finrank_su3Comp6_7Real_sectors ι huv hn hnA).1]; norm_num),
    hne _ (by rw [(finrank_su3Comp8Skew_sectors ι huv hn hnA).1]; norm_num),
    hne _ (by rw [(finrank_su3Comp12_sectors ι huv hn hnA).1]; norm_num)⟩

end SU3BranchingCoords

/-! ### 3. $\mathrm{SU}(3)_n$-orbit generation of $W$ and the face lemma (`lem:face-lemma`) -/

section FaceLemma

private def mkSU3 (M : Matrix (Fin 3) (Fin 3) ℂ) (hu : Mᴴ * M = 1) (hd : M.det = 1) :
    Matrix.specialUnitaryGroup (Fin 3) ℂ :=
  ⟨M, Matrix.mem_specialUnitaryGroup_iff.mpr ⟨Matrix.mem_unitaryGroup_iff'.mpr hu, hd⟩⟩
private def su3Swap01 : Matrix.specialUnitaryGroup (Fin 3) ℂ :=
  mkSU3 (Matrix.of ![![0, -1, 0], ![1, 0, 0], ![0, 0, 1]])
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three])
    (by rw [Matrix.det_fin_three]; simp)
private def su3Swap12 : Matrix.specialUnitaryGroup (Fin 3) ℂ :=
  mkSU3 (Matrix.of ![![1, 0, 0], ![0, 0, -1], ![0, 1, 0]])
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three])
    (by rw [Matrix.det_fin_three]; simp)
private def su3DiagI : Matrix.specialUnitaryGroup (Fin 3) ℂ :=
  mkSU3 (Matrix.of ![![Complex.I, 0, 0], ![0, -Complex.I, 0], ![0, 0, 1]])
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three])
    (by rw [Matrix.det_fin_three]; simp)
private lemma inv_sqrt_two_sq_complex : ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 = (2 : ℂ)⁻¹ := by
  rw [sq]; norm_cast; rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]; push_cast; rfl

private noncomputable def su3RotRe : Matrix.specialUnitaryGroup (Fin 3) ℂ :=
  let s : ℂ := (Real.sqrt 2 : ℂ)⁻¹
  have hs : s * s = (2 : ℂ)⁻¹ := by rw [← sq]; exact inv_sqrt_two_sq_complex
  have hst : starRingEnd ℂ s = s := by simp [s]
  mkSU3 (Matrix.of ![![s, -s, 0], ![s, s, 0], ![0, 0, 1]])
    (by ext i j; fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_three, hst] <;> linear_combination 2 * hs)
    (by rw [Matrix.det_fin_three]; simp only [Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val]; linear_combination 2 * hs)

private noncomputable def su3RotIm : Matrix.specialUnitaryGroup (Fin 3) ℂ :=
  let s : ℂ := (Real.sqrt 2 : ℂ)⁻¹; let I : ℂ := Complex.I
  have hs : s * s = (2 : ℂ)⁻¹ := by rw [← sq]; exact inv_sqrt_two_sq_complex
  have hst : starRingEnd ℂ s = s := by simp [s]
  mkSU3 (Matrix.of ![![s, I * s, 0], ![I * s, s, 0], ![0, 0, 1]])
    (by ext i j; fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_three, hst, I]
        · linear_combination 2 * hs - s ^ 2 * Complex.I_sq
        · ring
        · ring
        · linear_combination 2 * hs - s ^ 2 * Complex.I_sq)
    (by rw [Matrix.det_fin_three]; simp only [Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, I]
        linear_combination 2 * hs - s ^ 2 * Complex.I_sq)

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (ι : V ≃ₗᵢ[ℝ] Im𝕆)
local notation "W" => 𝕆 ⊗[ℝ] V

private lemma su3_orbit_span_su3Comp6_le {S : Submodule ℝ W} (hW1_le : sectorW1 ι stdI stdJ ≤ S)
    (hS_U : ∀ U : Matrix.specialUnitaryGroup (Fin 3) ℂ, ∀ {w}, w ∈ S →
      g2Act ι (su3ToStabStdI U).1 w ∈ S) : su3Comp6 ι (stdN0 ι) ≤ S := by
  let j0 : V := ι.symm ⟨stdJ, (isCayleyDicksonTriple_def stdI stdJ stdL).mp
    isCayleyDicksonTriple_std |>.2.1⟩
  have hj0 : (ι j0).1 = stdJ := by simp [j0]
  have h6_of (f : V →ₗ[ℝ] W) (hcomm : ∀ g ∈ stabUnit stdI, ∀ u, g2Act ι g (f u) = f (g2ActV ι g u))
      (hfix : f j0 ∈ sectorW1 ι stdI stdJ) : Submodule.map f (su3PerpV (stdN0 ι)) ≤ S := by
    have hU (U : Matrix.specialUnitaryGroup (Fin 3) ℂ) :
        f (ι.symm ⟨octOfC1C3 0 (U.1 *ᵥ ![1, 0, 0]), octOfC1C3_zero_mem_imag _⟩) ∈ S := by
      have hmem : f (g2ActV ι (su3ToStabStdI U).1 j0) ∈ S := by
        rw [← hcomm _ (su3ToStabStdI U).2 j0]; exact hS_U U (hW1_le hfix)
      convert hmem using 2; apply ι.injective; apply Subtype.ext
      rw [coe_apply_g2ActV, ι.apply_symm_apply, hj0,
        show stdJ = octOfC1C3 0 ![1, 0, 0] by ext <;> simp [stdJ_def, octOfC1C3_def],
        su3ToStabStdI_apply_octOfC1C3]
    let Us : Fin 6 → Matrix.specialUnitaryGroup (Fin 3) ℂ :=
      ![1, su3DiagI, su3Swap01, su3Swap01 * su3DiagI, su3Swap12 * su3Swap01,
        su3Swap12 * su3Swap01 * su3DiagI]
    let eC : Fin 6 → Fin 3 → ℂ :=
      ![![1, 0, 0], ![Complex.I, 0, 0], ![0, 1, 0], ![0, Complex.I, 0],
        ![0, 0, 1], ![0, 0, Complex.I]]
    have hcol (k : Fin 6) : f (ι.symm ⟨octOfC1C3 0 (eC k), octOfC1C3_zero_mem_imag _⟩) ∈ S := by
      have heq : eC k = (Us k).1 *ᵥ ![1, 0, 0] := by fin_cases k <;> (ext i; fin_cases i <;>
        simp [Us, eC, su3DiagI, su3Swap01, su3Swap12, mkSU3, Matrix.mulVec, dotProduct,
          Fin.sum_univ_three])
      simpa only [heq] using hU (Us k)
    rintro _ ⟨u, hu, rfl⟩
    have huP : (ι u).1 ∈ stdPerp := mem_stdPerp_iff.mpr ⟨(ι u).2, by
      rw [real_inner_comm, ← apply_stdN0 ι]; change ⟪ι (stdN0 ι), ι u⟫_ℝ = 0
      rw [ι.inner_map_map]; exact mem_su3PerpV_iff.mp hu⟩
    set z := octToC3 (ι u).1
    let cs : Fin 6 → ℝ := ![(z 0).re, (z 0).im, (z 1).re, (z 1).im, (z 2).re, (z 2).im]
    have hu_eq : u = ∑ k : Fin 6, cs k •
        ι.symm ⟨octOfC1C3 0 (eC k), octOfC1C3_zero_mem_imag _⟩ := by
      apply ι.injective; apply Subtype.ext; obtain ⟨hre, him⟩ := mem_stdPerp_iff_coords.mp huP
      simp only [Fin.sum_univ_six]; ext <;> simp [octOfC1C3_def, cs, eC, z, octToC3, hre, him]
    rw [hu_eq, map_sum]
    exact Submodule.sum_mem S fun k _ ↦ by rw [map_smul]; exact Submodule.smul_mem S _ (hcol k)
  have hfix_j0 (k : RingAut 𝕆) (hk : k ∈ stabPair stdI stdJ) : g2ActV ι k j0 = j0 :=
    ι.injective <| Subtype.ext <| by rw [coe_apply_g2ActV, hj0]; exact (mem_stabPair_iff.mp hk).2
  have hfix_n0 (g : RingAut 𝕆) (hg : g ∈ stabUnit stdI) : g2ActV ι g (stdN0 ι) = stdN0 ι :=
    ι.injective <| Subtype.ext <| by
      rw [coe_apply_g2ActV, apply_stdN0]; exact mem_stabUnit_iff.mp hg
  rw [su3Comp6_def, su3Comp6_7Real_def, su3Comp6_7Imag_def, su3Comp6_14_def, su3Comp6_27_def]
  exact sup_le (sup_le (sup_le
    (h6_of su3Embed6A (fun _ _ _ ↦ by simp [su3Embed6A_apply, map_one])
      ((mem_sectorW1_iff ι).mpr fun k hk ↦ by simp [su3Embed6A_apply, map_one, hfix_j0 k hk]))
    (h6_of (su3Embed6D ι) (fun _ _ _ ↦ by simp [su3Embed6D_apply, g2Act_lambda27Embed])
      ((mem_sectorW1_iff ι).mpr fun k hk ↦ by
        simp [su3Embed6D_apply, g2Act_lambda27Embed, hfix_j0 k hk])))
    (h6_of (su3Embed6Der ι (stdN0 ι))
      (fun g hg u ↦ by simp [su3Embed6Der_apply, g2Act_lambda27Embed, g2ActV_su3ComplexJ,
        hfix_n0 g hg, apply_stdN0, mem_stabUnit_iff.mp hg])
      ((mem_sectorW1_iff ι).mpr fun k hk ↦ by
        have hkI := stabPair_le_stabUnit_left stdI stdJ hk
        simp [su3Embed6Der_apply, g2Act_lambda27Embed, g2ActV_su3ComplexJ, hfix_n0 k hkI,
          hfix_j0 k hk, apply_stdN0, hj0, mem_stabUnit_iff.mp hkI, (mem_stabPair_iff.mp hk).2])))
    (h6_of (su3Embed6Sym ι (stdN0 ι))
      (fun g hg u ↦ by simp [su3Embed6Sym_apply, hfix_n0 g hg, apply_stdN0, mem_stabUnit_iff.mp hg])
      ((mem_sectorW1_iff ι).mpr fun k hk ↦ by
        have hkI := stabPair_le_stabUnit_left stdI stdJ hk
        simp [su3Embed6Sym_apply, hfix_n0 k hkI, hfix_j0 k hk, apply_stdN0, hj0,
          mem_stabUnit_iff.mp hkI, (mem_stabPair_iff.mp hk).2]))

private lemma su3_orbit_span_su3Comp8Skew_le {S : Submodule ℝ W} (hW1_le : sectorW1 ι stdI stdJ ≤ S)
    (hS_U : ∀ U : Matrix.specialUnitaryGroup (Fin 3) ℂ, ∀ {w}, w ∈ S →
      g2Act ι (su3ToStabStdI U).1 w ∈ S) : su3Comp8Skew ι (stdN0 ι) ≤ S := by
  have _ : FiniteDimensional ℝ V := finiteDimensional_of_iso ι
  let I : ℂ := Complex.I; have hs2 := inv_sqrt_two_sq_complex
  have hst : starRingEnd ℂ (Real.sqrt 2 : ℂ)⁻¹ = (Real.sqrt 2 : ℂ)⁻¹ := by simp
  have hconj (U : Matrix.specialUnitaryGroup (Fin 3) ℂ) {A B : Matrix (Fin 3) (Fin 3) ℂ}
      (hA : su3DerTensor ι A ∈ S) (hEq : U.1 * A * U.1ᴴ = B) : su3DerTensor ι B ∈ S := by
    rw [← hEq, ← g2Act_su3DerTensor]; exact hS_U U hA
  have h0 : su3DerTensor ι (stdBasis8 0) ∈ S := hW1_le (su3DerTensor_stdBasis8_0_mem_sectorW1 ι)
  have hP1D := hconj su3Swap01 h0 (B := Matrix.of ![![I, 0, 0], ![0, -2 * I, 0], ![0, 0, I]])
    (by ext i j; fin_cases i <;> fin_cases j <;>
      simp [su3Swap01, mkSU3, stdBasis8, Matrix.mul_apply, Fin.sum_univ_three, I])
  have hcomb (c₁ c₂ c₃ : ℝ) {X Y : Matrix (Fin 3) (Fin 3) ℂ} (hX : su3DerTensor ι X ∈ S)
      (hY : Y = c₁ • X + c₂ • stdBasis8 0 + c₃ • Matrix.of ![![I, 0, 0], ![0, -2 * I, 0],
        ![0, 0, I]]) : su3DerTensor ι Y ∈ S := by
    rw [hY, map_add, map_add, map_smul, map_smul, map_smul]
    exact Submodule.add_mem S (Submodule.add_mem S (Submodule.smul_mem S _ hX)
      (Submodule.smul_mem S _ h0)) (Submodule.smul_mem S _ hP1D)
  have h1 : su3DerTensor ι (stdBasis8 1) ∈ S := hcomb 0 (-1 / 3) (-2 / 3) h0 (by
    ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [stdBasis8, I] <;> ring)
  have hR := hconj su3RotRe h0
    (B := Matrix.of ![![-I / 2, -3 * I / 2, 0], ![-3 * I / 2, -I / 2, 0], ![0, 0, I]]) (by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [su3RotRe, mkSU3, stdBasis8, Matrix.mul_apply, Fin.sum_univ_three, hst, I]
    · linear_combination -I * hs2
    · linear_combination -3 * I * hs2
    · linear_combination -3 * I * hs2
    · linear_combination -I * hs2)
  have hQ := hconj su3RotIm h0
    (B := Matrix.of ![![-I / 2, -3 / 2, 0], ![3 / 2, -I / 2, 0], ![0, 0, I]]) (by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [su3RotIm, mkSU3, stdBasis8, Matrix.mul_apply, Fin.sum_univ_three, hst, I]
    · linear_combination -I * hs2 - I * (Real.sqrt 2 : ℂ)⁻¹ ^ 2 * Complex.I_sq
    · linear_combination -3 * hs2 + 3 * (Real.sqrt 2 : ℂ)⁻¹ ^ 2 * Complex.I_sq
    · linear_combination 3 * hs2 - 3 * (Real.sqrt 2 : ℂ)⁻¹ ^ 2 * Complex.I_sq
    · linear_combination -I * hs2 + 2 * I * (Real.sqrt 2 : ℂ)⁻¹ ^ 2 * Complex.I_sq)
  have h5 : su3DerTensor ι (stdBasis8 5) ∈ S := hcomb (-2 / 3) (1 / 3) (1 / 3) hR (by
    ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [stdBasis8, I] <;> ring)
  have h4 : su3DerTensor ι (stdBasis8 4) ∈ S := hcomb (2 / 3) (-1 / 3) (-1 / 3) hQ (by
    ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [stdBasis8, I] <;> ring)
  have h7 := hconj su3Swap12 h5 (B := stdBasis8 7) (by ext i j; fin_cases i <;> fin_cases j <;>
    simp [su3Swap12, mkSU3, stdBasis8, Matrix.mul_apply, Fin.sum_univ_three])
  have h6 := hconj su3Swap12 h4 (B := stdBasis8 6) (by ext i j; fin_cases i <;> fin_cases j <;>
    simp [su3Swap12, mkSU3, stdBasis8, Matrix.mul_apply, Fin.sum_univ_three])
  have h3 := hconj su3Swap01 h7 (B := stdBasis8 3) (by ext i j; fin_cases i <;> fin_cases j <;>
    simp [su3Swap01, mkSU3, stdBasis8, Matrix.mul_apply, Fin.sum_univ_three])
  have h2 := hconj su3Swap01 h6 (B := stdBasis8 2) (by ext i j; fin_cases i <;> fin_cases j <;>
    simp [su3Swap01, mkSU3, stdBasis8, Matrix.mul_apply, Fin.sum_univ_three])
  have hfin := finrank_le_of_li (S := su3Comp8Skew ι (stdN0 ι) ⊓ S)
    (fun k : Fin 8 ↦ su3DerTensor ι (stdBasis8 k))
    (fun k ↦ ⟨stdBasis8_mem ι k, by fin_cases k; exacts [h0, h1, h2, h3, h4, h5, h6, h7]⟩)
    (stdBasis8_li ι)
  exact inf_eq_left.mp <| Submodule.eq_of_le_of_finrank_eq inf_le_left
    (le_antisymm (Submodule.finrank_mono inf_le_left)
      (by rw [finrank_su3Comp8Skew ι (norm_stdN0 ι)]; exact hfin))

private lemma su3_orbit_span_su3Comp12_le {S : Submodule ℝ W} (hW1_le : sectorW1 ι stdI stdJ ≤ S)
    (hS_U : ∀ U : Matrix.specialUnitaryGroup (Fin 3) ℂ, ∀ {w}, w ∈ S →
      g2Act ι (su3ToStabStdI U).1 w ∈ S) : su3Comp12 ι (stdN0 ι) ≤ S := by
  have _ : FiniteDimensional ℝ V := finiteDimensional_of_iso ι
  have hs2 := inv_sqrt_two_sq_complex
  have hconj (U : Matrix.specialUnitaryGroup (Fin 3) ℂ) {M N : Matrix (Fin 3) (Fin 3) ℂ}
      (hM : su3SymTensor ι M ∈ S) (hEq : U.1 * M * U.1ᵀ = N) : su3SymTensor ι N ∈ S := by
    rw [← hEq, ← g2Act_su3SymTensor]; exact hS_U U hM
  have hsym6 (c0 : ℂ) (hc0 : su3SymTensor ι (symE 0 0 c0) ∈ S) :
      su3SymTensor ι (symE 1 1 c0) ∈ S ∧ su3SymTensor ι (symE 2 2 c0) ∈ S ∧
      su3SymTensor ι (symE 0 1 c0) ∈ S ∧ su3SymTensor ι (symE 0 2 c0) ∈ S ∧
      su3SymTensor ι (symE 1 2 c0) ∈ S := by
    have h11 := hconj su3Swap01 hc0 (N := symE 1 1 c0) (by ext i j; fin_cases i <;> fin_cases j <;>
      simp [su3Swap01, mkSU3, symE, Matrix.vecHead, Matrix.vecTail, Matrix.mul_apply])
    have h22 := hconj su3Swap12 h11 (N := symE 2 2 c0) (by ext i j; fin_cases i <;> fin_cases j <;>
      simp [su3Swap12, mkSU3, symE, Matrix.vecHead, Matrix.vecTail, Matrix.mul_apply])
    have hR := hconj su3RotRe hc0
      (N := Matrix.of ![![c0 / 2, c0 / 2, 0], ![c0 / 2, c0 / 2, 0], ![0, 0, 0]]) (by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [su3RotRe, mkSU3, symE, Matrix.vecHead, Matrix.vecTail, Matrix.mul_apply] <;>
        linear_combination c0 * hs2)
    have h01 : su3SymTensor ι (symE 0 1 c0) ∈ S := by
      convert Submodule.smul_mem S (2 : ℝ) (Submodule.sub_mem S hR
        (Submodule.smul_mem S (1 / 2 : ℝ) (Submodule.add_mem S hc0 h11))) using 1
      rw [← map_add, ← map_smul, ← map_sub, ← map_smul]; congr 1
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [symE, Matrix.vecHead, Matrix.vecTail] <;> ring
    have h02 := hconj su3Swap12 h01 (N := symE 0 2 c0) (by ext i j; fin_cases i <;> fin_cases j <;>
      simp [su3Swap12, mkSU3, symE, Matrix.vecHead, Matrix.vecTail, Matrix.mul_apply])
    have h12 := hconj su3Swap01 h02 (N := symE 1 2 c0) (by ext i j; fin_cases i <;> fin_cases j <;>
      simp [su3Swap01, mkSU3, symE, Matrix.vecHead, Matrix.vecTail, Matrix.mul_apply])
    exact ⟨h11, h22, h01, h02, h12⟩
  have h0 : su3SymTensor ι (stdBasis12 0) ∈ S := hW1_le (su3SymTensor_stdBasis12_W1 ι (Or.inl rfl))
  have h1 : su3SymTensor ι (stdBasis12 1) ∈ S := hW1_le (su3SymTensor_stdBasis12_W1 ι (Or.inr rfl))
  obtain ⟨h2, h4, h8, h10, h6⟩ := hsym6 1 h0; obtain ⟨h3, h5, h9, h11, h7⟩ := hsym6 Complex.I h1
  have hfin := finrank_le_of_li (S := su3Comp12 ι (stdN0 ι) ⊓ S)
    (fun k : Fin 12 ↦ su3SymTensor ι (stdBasis12 k))
    (fun k ↦ ⟨stdBasis12_mem ι k,
      by fin_cases k; exacts [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]⟩) (stdBasis12_li ι)
  exact inf_eq_left.mp <| Submodule.eq_of_le_of_finrank_eq inf_le_left
    (le_antisymm (Submodule.finrank_mono inf_le_left)
      (by rw [finrank_su3Comp12 ι (norm_stdN0 ι)]; exact hfin))

private lemma su3_orbit_span_sectorW1_std_eq_top :
    Submodule.span ℝ {w : W | ∃ g ∈ stabUnit stdI, ∃ w₁ ∈ sectorW1 ι stdI stdJ,
      w = g2Act ι g w₁} = ⊤ := by
  let S := Submodule.span ℝ {w : W | ∃ g ∈ stabUnit stdI, ∃ w₁ ∈ sectorW1 ι stdI stdJ,
    w = g2Act ι g w₁}
  have hW1_le : sectorW1 ι stdI stdJ ≤ S := fun w hw ↦
    Submodule.subset_span ⟨1, (stabUnit stdI).one_mem, w, hw, by simp⟩
  have hS_U (U : Matrix.specialUnitaryGroup (Fin 3) ℂ) {w : W} (hw : w ∈ S) :
      g2Act ι (su3ToStabStdI U).1 w ∈ S :=
    Submodule.span_induction (p := fun z _ ↦ g2Act ι (su3ToStabStdI U).1 z ∈ S)
      (by rintro _ ⟨h, hh, w₁, hw₁, rfl⟩
          exact Submodule.subset_span ⟨_, (stabUnit stdI).mul_mem (su3ToStabStdI U).2 hh, w₁, hw₁,
            (LinearIsometryEquiv.congr_fun (g2Act_mul ι _ h) w₁).symm⟩)
      (by simp) (fun _ _ _ _ ha hb ↦ by rw [map_add]; exact Submodule.add_mem _ ha hb)
      (fun _ _ _ ha ↦ by rw [map_smul]; exact Submodule.smul_mem _ _ ha) hw
  have h1_le : su3Comp1 ι (stdN0 ι) ≤ S :=
    (su3Comp1_le_sectorW1 ι isCayleyDicksonTriple_std.isOrthonormalImagPair
      (by rw [mem_subA_iff, apply_stdN0, hatA_def]; exact Submodule.subset_span (by simp))).trans
      hW1_le
  have h8Skew_le := su3_orbit_span_su3Comp8Skew_le ι hW1_le hS_U
  have h8_le : su3Comp8 ι (stdN0 ι) ≤ S := by
    rw [su3Comp8_def, su3Comp8Sym_def]; refine sup_le h8Skew_le ?_
    rintro _ ⟨w, hw, rfl⟩; rw [apply_stdN0]
    exact Submodule.span_induction (p := fun y _ ↦ octRightMul V stdI y ∈ S)
      (by rintro _ ⟨g, hg, w₁, hw₁, rfl⟩
          rw [show octRightMul V stdI (g2Act ι g w₁) = g2Act ι g (octRightMul V stdI w₁) by
            rw [g2Act_octRightMul, mem_stabUnit_iff.mp hg]]
          exact Submodule.subset_span ⟨g, hg, octRightMul V stdI w₁,
            octRightMul_mapsTo_sectorW1 ι
              (by rw [quatH_eq_span]; exact Submodule.subset_span (by simp)) w₁ hw₁, rfl⟩)
      (by simp) (fun _ _ _ _ ha hb ↦ by rw [map_add]; exact Submodule.add_mem _ ha hb)
      (fun _ _ _ ha ↦ by rw [map_smul]; exact Submodule.smul_mem _ _ ha) (h8Skew_le hw)
  exact top_unique <| su3Isotypic_sup_eq_top ι (norm_stdN0 ι) ▸
    sup_le (sup_le (sup_le h1_le (su3_orbit_span_su3Comp6_le ι hW1_le hS_U)) h8_le)
      (su3_orbit_span_su3Comp12_le ι hW1_le hS_U)

/-- **$\mathrm{SU}(3)_n$-invariant subspace kernel lemma (`lem:face-lemma`, key step)**:
for any unit $n \in A \subset V$, every nonzero $\mathrm{SU}(3)_n$-invariant subspace $U \le W$
contains a nonzero $K$-fixed vector ($U \sqcap W_{\mathbf{1}} \ne \bot$). -/
theorem su3_invariant_inf_sectorW1_ne_bot {u v : 𝕆} (huv : IsOrthonormalImagPair u v) {n : V}
    (hn : ‖n‖ = 1) (hnA : n ∈ subA ι u v) {U : Submodule ℝ W} (hU_ne : U ≠ ⊥)
    (hU_inv : ∀ g ∈ stabUnit (ι n).1, ∀ w ∈ U, g2Act ι g w ∈ U) : U ⊓ sectorW1 ι u v ≠ ⊥ := by
  have _ : FiniteDimensional ℝ V := finiteDimensional_of_iso ι
  obtain ⟨g₀, hg₀I, _, hsec, _, _⟩ := exists_frameEquiv_std ι huv hn hnA
  let U₀ : Submodule ℝ W := Submodule.map (g2Act ι g₀⁻¹).toLinearMap U
  have hU₀_ne : U₀ ≠ ⊥ := fun hb ↦ hU_ne <| (Submodule.eq_bot_iff U).mpr fun w hw ↦
    (g2Act ι g₀⁻¹).injective (((Submodule.eq_bot_iff U₀).mp hb _ ⟨w, hw, rfl⟩).trans
      (map_zero _).symm)
  have hU₀_inv : ∀ g ∈ stabUnit stdI, ∀ w ∈ U₀, g2Act ι g w ∈ U₀ := by
    rintro g hg _ ⟨w, hw, rfl⟩
    refine ⟨g2Act ι (g₀ * g * g₀⁻¹) w, hU_inv _ (mem_stabUnit_iff.mpr <| by
      change g₀ (g (g₀⁻¹ (ι n).1)) = (ι n).1
      rw [← hg₀I, show g₀⁻¹ (g₀ stdI) = stdI from g₀.symm_apply_apply stdI,
        mem_stabUnit_iff.mp hg]) w hw, ?_⟩
    have h1 := LinearIsometryEquiv.congr_fun (g2Act_mul ι g₀⁻¹ (g₀ * g * g₀⁻¹)) w
    have h2 := LinearIsometryEquiv.congr_fun (g2Act_mul ι g g₀⁻¹) w
    rw [show g₀⁻¹ * (g₀ * g * g₀⁻¹) = g * g₀⁻¹ by group] at h1; exact h1.symm.trans h2
  have hU₀_inter : U₀ ⊓ sectorW1 ι stdI stdJ ≠ ⊥ := fun hbot ↦ by
    have hU₀_orth_W1 : U₀ ≤ (sectorW1 ι stdI stdJ)ᗮ := fun w hw ↦ by
      have hp : projQ8Std ι w ∈ U₀ ⊓ sectorW1 ι stdI stdJ :=
        ⟨projQ8Std_mem ι (fun k hk ↦ hU₀_inv k (stabPair_le_stabUnit_left stdI stdJ hk)) hw,
          projQ8Std_eq_starProjection ι ▸ Submodule.starProjection_apply_mem _ w⟩
      rw [hbot, Submodule.mem_bot, projQ8Std_eq_starProjection ι] at hp
      exact (Submodule.starProjection_apply_eq_zero_iff (sectorW1 ι stdI stdJ)).mp hp
    refine hU₀_ne ((Submodule.eq_bot_iff U₀).mpr fun w hw ↦
      inner_self_eq_zero (𝕜 := ℝ).mp <| (Submodule.mem_orthogonal ⊤ w).mp ?_ w Submodule.mem_top)
    rw [← su3_orbit_span_sectorW1_std_eq_top ι, Submodule.mem_orthogonal]; intro z hz
    refine Submodule.span_induction (p := fun y _ ↦ ⟪y, w⟫_ℝ = 0) ?_ (inner_zero_left _)
      (fun _ _ _ _ h₁ h₂ ↦ by rw [inner_add_left, h₁, h₂, add_zero])
      (fun _ _ _ h ↦ by rw [real_inner_smul_left, h, mul_zero]) hz
    rintro _ ⟨g, hg, w₁, hw₁, rfl⟩
    rw [← (g2Act ι g⁻¹).inner_map_map, show g2Act ι g⁻¹ (g2Act ι g w₁) = w₁ by simp [g2Act_inv]]
    exact (Submodule.mem_orthogonal _ _).mp
      (hU₀_orth_W1 (hU₀_inv g⁻¹ ((stabUnit stdI).inv_mem hg) w hw)) w₁ hw₁
  intro hbot; apply hU₀_inter; rw [Submodule.eq_bot_iff]; rintro w ⟨⟨u₀, hu₀, rfl⟩, hw1⟩
  have hu0 : u₀ = 0 := (Submodule.eq_bot_iff _).mp hbot u₀
    ⟨hu₀, hsec ▸ ⟨g2Act ι g₀⁻¹ u₀, hw1, by rw [g2Act_toLinearMap_apply]; simp [g2Act_inv]⟩⟩
  rw [hu0, map_zero]

/-! #### Face unit vector and one-step kernel lemma (`lem:face-lemma`) -/

/-- Unit imaginary octonion $\hat{n}(\mathbf{a}) \in \hat{A}$ on the hyperplane $a_3 = 0$:
$(a_1 u + a_2 v) / \sqrt{a_1^2 + a_2^2}$ if $a_1^2 + a_2^2 \ne 0$, else $u$. -/
noncomputable def faceUnitHat (u v : 𝕆) (a : Fin 4 → ℝ) : 𝕆 :=
  if Real.sqrt (invX a) = 0 then u else (Real.sqrt (invX a))⁻¹ • (a 1 • u + a 2 • v)
/-- Defining formula for `faceUnitHat`. -/
theorem faceUnitHat_def (u v : 𝕆) (a : Fin 4 → ℝ) :
    faceUnitHat u v a =
      if Real.sqrt (invX a) = 0 then u else (Real.sqrt (invX a))⁻¹ • (a 1 • u + a 2 • v) := (rfl)
/-- `faceUnitHat u v a` belongs to $\hat{A} = \mathrm{span}\{u, v, uv\}$. -/
theorem faceUnitHat_mem_hatA (u v : 𝕆) (a : Fin 4 → ℝ) : faceUnitHat u v a ∈ hatA u v := by
  rw [faceUnitHat_def, hatA_def]; split_ifs
  · exact Submodule.subset_span (by simp)
  · exact Submodule.smul_mem _ _ (Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))))
/-- `faceUnitHat u v a` is purely imaginary. -/
theorem faceUnitHat_mem_imaginary {u v : 𝕆} (huv : IsOrthonormalImagPair u v) (a : Fin 4 → ℝ) :
    faceUnitHat u v a ∈ CayleyDickson.imaginary ℝ :=
  (hatA_eq_quatH_inf_imaginary huv ▸ faceUnitHat_mem_hatA u v a).2
/-- `faceUnitHat u v a` has unit norm. -/
theorem norm_faceUnitHat {u v : 𝕆} (huv : IsOrthonormalImagPair u v) (a : Fin 4 → ℝ) :
    ‖faceUnitHat u v a‖ = 1 := by
  obtain ⟨_, _, hnu, hnv, hi⟩ := (isOrthonormalImagPair_def u v).mp huv
  rw [faceUnitHat_def]; split_ifs with hQ
  · exact hnu
  · have hQpos : 0 < Real.sqrt (invX a) := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hQ)
    have hsq : ‖a 1 • u + a 2 • v‖ ^ 2 = Real.sqrt (invX a) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
        real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
        real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hnu, hnv, hi, real_inner_comm u v,
        hi, Real.sq_sqrt (by rw [invX_def]; positivity), invX_def]; ring
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hQpos,
      (sq_eq_sq₀ (norm_nonneg _) hQpos.le).mp hsq, inv_mul_cancel₀ hQ]
/-- Scaling identity $\sqrt{x(\mathbf{a})} \cdot \hat{n}(\mathbf{a}) = a_1 u + a_2 v$. -/
theorem sqrt_invX_smul_faceUnitHat (u v : 𝕆) (a : Fin 4 → ℝ) :
    Real.sqrt (invX a) • faceUnitHat u v a = a 1 • u + a 2 • v := by
  rw [faceUnitHat_def]; split_ifs with hQ
  · have hX0 : invX a = 0 := by
      have := Real.sq_sqrt (show 0 ≤ invX a by rw [invX_def]; positivity); rw [hQ] at this; linarith
    have ha1 : a 1 = 0 := sq_eq_zero_iff.mp (by rw [invX_def] at hX0; nlinarith [sq_nonneg (a 2)])
    have ha2 : a 2 = 0 := sq_eq_zero_iff.mp (by rw [invX_def] at hX0; nlinarith [sq_nonneg (a 1)])
    simp [hQ, ha1, ha2]
  · rw [smul_smul, mul_inv_cancel₀ hQ, one_smul]
/-- Unit vector $n(\mathbf{a}) \in A \subset V$ corresponding to `faceUnitHat u v a`. -/
noncomputable def faceUnit {u v : 𝕆} (huv : IsOrthonormalImagPair u v) (a : Fin 4 → ℝ) : V :=
  ι.symm ⟨faceUnitHat u v a, faceUnitHat_mem_imaginary huv a⟩
/-- Evaluation of `ι` on `faceUnit`. -/
@[simp, grind =] theorem apply_faceUnit {u v : 𝕆} (huv : IsOrthonormalImagPair u v)
    (a : Fin 4 → ℝ) : (ι (faceUnit ι huv a)).1 = faceUnitHat u v a := by simp [faceUnit]
/-- `faceUnit ι huv a` has unit norm. -/
theorem norm_faceUnit {u v : 𝕆} (huv : IsOrthonormalImagPair u v) (a : Fin 4 → ℝ) :
    ‖faceUnit ι huv a‖ = 1 := by
  rw [← ι.norm_map]; change ‖(ι (faceUnit ι huv a)).1‖ = 1
  rw [apply_faceUnit]; exact norm_faceUnitHat huv a
/-- `faceUnit ι huv a` belongs to $A \subset V$. -/
theorem faceUnit_mem_subA {u v : 𝕆} (huv : IsOrthonormalImagPair u v) (a : Fin 4 → ℝ) :
    faceUnit ι huv a ∈ subA ι u v := by
  rw [mem_subA_iff, apply_faceUnit]; exact faceUnitHat_mem_hatA u v a
/-- On the hyperplane $a_3 = 0$, the two-step pencil reduces to the shifted level-$1$ slice pencil
$P_{\mathbf{a}} = H_{n,Q} - a_0 I$ (`lem:face-lemma`). -/
theorem twoStepPencil_eq_slicePencil_sub {u v : 𝕆} (huv : IsOrthonormalImagPair u v)
    {a : Fin 4 → ℝ} (ha3 : a 3 = 0) :
    twoStepPencil ι u v a =
      slicePencil ι (faceUnit ι huv a) (Real.sqrt (invX a)) - a 0 • LinearMap.id := by
  rw [twoStepPencil_def, slicePencil_def, ha3, zero_smul, apply_faceUnit,
    ← octRightMul_smul (V := V) (Real.sqrt (invX a)), sqrt_invX_smul_faceUnitHat,
    octRightMul_add, octRightMul_smul, octRightMul_smul]; abel
/-- On $a_3 = 0$, $P_{\mathbf{a}}$ commutes with $\mathrm{SU}(3)_n = \mathrm{Stab}_{G_2}(\hat{n})$
(`lem:face-lemma`). -/
theorem stabUnit_twoStepPencil_of_a3_zero {u v : 𝕆} (huv : IsOrthonormalImagPair u v)
    {a : Fin 4 → ℝ} (ha3 : a 3 = 0) {g : RingAut 𝕆} (hg : g ∈ stabUnit (faceUnitHat u v a))
    (w : W) :
    g2Act ι g (twoStepPencil ι u v a w) = twoStepPencil ι u v a (g2Act ι g w) := by
  rw [twoStepPencil_eq_slicePencil_sub ι huv ha3]
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, map_sub, map_smul]
  rw [stabUnit_slicePencil ι (by rwa [apply_faceUnit])]
/-- **One-step kernel lemma (`lem:face-lemma`)**: on $a_3 = 0$, any nontrivial kernel of
$P_{\mathbf{a}}$ meets the fixed sector $W_{\mathbf{1}}$ nontrivially. -/
theorem ker_twoStepPencil_inf_sectorW1_ne_bot {u v : 𝕆} (huv : IsOrthonormalImagPair u v)
    {a : Fin 4 → ℝ} (ha3 : a 3 = 0) (hker : LinearMap.ker (twoStepPencil ι u v a) ≠ ⊥) :
    LinearMap.ker (twoStepPencil ι u v a) ⊓ sectorW1 ι u v ≠ ⊥ := by
  refine su3_invariant_inf_sectorW1_ne_bot ι huv (norm_faceUnit ι huv a)
    (faceUnit_mem_subA ι huv a) hker fun g hg w hw ↦ ?_
  rw [LinearMap.mem_ker] at hw ⊢
  rw [← stabUnit_twoStepPencil_of_a3_zero ι huv ha3 (apply_faceUnit ι huv a ▸ hg), hw, map_zero]
/-- Equivalent form of `lem:face-lemma`: on $a_3 = 0$, $\ker P_{\mathbf{a}} \ne 0$ if and only if
$\ker(P_{\mathbf{a}}|_{W_{\mathbf{1}}}) \ne 0$. -/
theorem ker_pencilW1_ne_bot_iff_of_a3_zero {u v : 𝕆} (huv : IsOrthonormalImagPair u v)
    {a : Fin 4 → ℝ} (ha3 : a 3 = 0) :
    LinearMap.ker (pencilW1 ι u v a) ≠ ⊥ ↔ LinearMap.ker (twoStepPencil ι u v a) ≠ ⊥ := by
  refine ⟨fun h1 hbot ↦ h1 <| (Submodule.eq_bot_iff _).mpr fun w hw ↦ Subtype.ext <|
      (Submodule.eq_bot_iff _).mp hbot w.1 (by
        simpa [pencilW1_apply_coe] using congrArg Subtype.val (LinearMap.mem_ker.mp hw)),
    fun hker h1bot ↦ ker_twoStepPencil_inf_sectorW1_ne_bot ι huv ha3 hker <|
      (Submodule.eq_bot_iff _).mpr fun w ⟨hwk, hw1⟩ ↦
        congrArg Subtype.val ((Submodule.eq_bot_iff _).mp h1bot ⟨w, hw1⟩
          (LinearMap.mem_ker.mpr <| Subtype.ext (by
            simpa [pencilW1_apply_coe] using LinearMap.mem_ker.mp hwk)))⟩

end FaceLemma

end Papers.arxiv_2610_26613
