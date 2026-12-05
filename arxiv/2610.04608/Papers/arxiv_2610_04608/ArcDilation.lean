module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samya Kumar Ray, "Unique operator space
   structures on a family of two dimensional Banach spaces", arXiv:2610.04608,
   https://arxiv.org/abs/2610.04608. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_04608.OperatorSpaceStructure
public import Papers.arxiv_2610_04608.NonIsometry
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap

import Papers.arxiv_2610_04608.ConstrainedDilation
import Papers.arxiv_2610_04608.OperatorCompletion
import PaperLib.Analysis.InnerProductSpace.BlockOperator
import PaperLib.Analysis.InnerProductSpace.DouglasFactorization
import PaperLib.Analysis.OperatorSpace.CStarAlgebra
import PaperLib.Analysis.OperatorSpace.CompletelyPositive
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.RealImaginaryPart
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Unital
import Mathlib.Analysis.CStarAlgebra.Spectrum
import Mathlib.Analysis.Real.Cardinality

/-!
# Constrained Arc Dilation, Unique Operator Space Structure on $E_\theta$, and Pisier's Question

This module completes Section 2, Section 3 (`sec:arc`), and the main conclusion of
`arXiv:2610.04608` under standard Lean axioms:
1. Section 2 equivalence (`unique_operatorSpace_tfae`): uniqueness of the operator space structure
   on `X`, equality `minQuantization ℂ X = maxQuantization ℂ X`, complete contractivity of
   `id : MIN(X) → MAX(X)`, and complete contractivity of every contractive linear map
   `MIN(X) → B(H)`.
2. Theorem `thm:arc` (`arc_dilation_tfae`): equivalence between contractivity of a linear map
   `u : E_θ → B(H)`, the scalar test inequality `‖u(1) - t u(z)‖^2 ≤ 1 + t^2 - 2 (cos θ) t` for
   all `t ≥ 0`, and factorization `u(a + b z) = R ∘ (a • 1 + b • U) ∘ V` through a unitary
   operator `U` with `spectrum ℂ U ⊆ K_θ`.
3. Theorem `thm:unique-oss` (`isCompleteContraction_arcComplexSubspace_of_opNorm_le_one`,
   `subsingleton_operatorSpace_arcComplexSubspace`,
   `minQuantization_eq_maxQuantization_arcComplexSubspace`): every contractive map `E_θ → B(H)` is
   completely contractive, so `E_θ` carries a unique operator space structure.
4. Negative answer to Pisier's question (`negative_answer_pisier_question`): combining
   `thm:unique-oss` with Section 4 (`NonIsometry`) and uncountability of `(0, π)` exhibits
   uncountably many mutually non-isometric two-dimensional complex Banach spaces with unique
   operator space structure, none isometric to `ℓ₁²` or `ℓ_∞²`.

## Main declarations

- `Papers.arxiv_2610_04608.forall_isCompleteContraction_of_minQuantization_eq_maxQuantization`,
  `Papers.arxiv_2610_04608.unique_operatorSpace_tfae`: full equivalence characterizing unique
  operator space structure in Section 2.
- `Papers.arxiv_2610_04608.arc_dilation_tfae`: constrained unitary dilation theorem (`thm:arc`,
  `\eqref{eq:factor}`, `\eqref{eq:spectrum}`, `\eqref{eq:matrix}`).
- `Papers.arxiv_2610_04608.isCompleteContraction_arcComplexSubspace_of_opNorm_le_one`,
  `Papers.arxiv_2610_04608.isCompleteContraction_minOpSpace_arcComplexSubspace_of_opNorm_le_one`,
  `Papers.arxiv_2610_04608.subsingleton_operatorSpace_arcComplexSubspace`,
  `Papers.arxiv_2610_04608.minQuantization_eq_maxQuantization_arcComplexSubspace`:
  Theorem `thm:unique-oss`.
- `Papers.arxiv_2610_04608.negative_answer_pisier_question`: negative answer to Pisier's
  question (`[Pisier, Chapter 3, Problem 1, p. 79]`).

## Source correspondence

Cites `circular_arcs_revised__2_.tex` (`arXiv:2610.04608`):
- Section 2 (`sec:operator-spaces`), lines 363–368: `unique_operatorSpace_tfae`.
- Section 3.1 (`sec:arc`), `thm:arc` (`\eqref{eq:scalar-test}`, `\eqref{eq:spectrum}`,
  `\eqref{eq:factor}`, `\eqref{eq:matrix}`): `arc_dilation_tfae`.
- Section 1 & Section 3.1, `thm:unique-oss`:
  `isCompleteContraction_arcComplexSubspace_of_opNorm_le_one`,
  `subsingleton_operatorSpace_arcComplexSubspace`,
  `minQuantization_eq_maxQuantization_arcComplexSubspace`.
- Abstract & Section 1 (`sec:introduction`) + Section 4 (`sec:nonisometry`):
  `negative_answer_pisier_question`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2610_04608

open ContinuousLinearMap PaperLib
open scoped CStarAlgebra ComplexOrder ComplexStarModule InnerProductSpace

universe u v

/-! ### 1. Equivalence Characterizing Unique Operator Space Structure (Section 2) -/

/-- If `minQuantization ℂ X = maxQuantization ℂ X`, then every contractive linear map from
`MinOpSpace X` into `B(H)` (for any complex Hilbert space `H : Type v`) is completely
contractive. -/
theorem forall_isCompleteContraction_of_minQuantization_eq_maxQuantization
    (X : Type u) [NormedAddCommGroup X] [NormedSpace ℂ X]
    (hminmax : OperatorSpace.minQuantization ℂ X = OperatorSpace.maxQuantization ℂ X) :
    ∀ (H : Type v) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (u : MinOpSpace X →L[ℂ] (H →L[ℂ] H)), ‖u‖ ≤ 1 → u.IsCompleteContraction ℂ := by
  intro H _ _ _ u hu
  rw [ContinuousLinearMap.isCompleteContraction_iff_forall_matrixNorm_le]
  intro m n x
  let v : X →L[ℂ] (H →L[ℂ] H) := u.comp (MinOpSpace.toMinCLM (𝕜 := ℂ) (E := X))
  have hv_norm : ‖v‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound v zero_le_one fun z ↦ ?_
    calc ‖v z‖ = ‖u (MinOpSpace.toMin (𝕜 := ℂ) z)‖ := rfl
      _ ≤ ‖u‖ * ‖MinOpSpace.toMin (𝕜 := ℂ) z‖ := u.le_opNorm _
      _ ≤ 1 * ‖MinOpSpace.toMin (𝕜 := ℂ) z‖ :=
          mul_le_mul_of_nonneg_right hu (norm_nonneg _)
      _ = ‖z‖ := by
          rw [one_mul, ← MinOpSpace.norm_ofMin, MinOpSpace.ofMin_toMin]
      _ = 1 * ‖z‖ := (one_mul _).symm
  let w : MaxOpSpace X →L[ℂ] (H →L[ℂ] H) := v.comp (MaxOpSpace.ofMaxCLM (𝕜 := ℂ) (E := X))
  let y : Matrix (Fin m) (Fin n) (MaxOpSpace X) :=
    (x.map MinOpSpace.ofMin).map (MaxOpSpace.toMax (𝕜 := ℂ))
  have hy_map : y.map w = x.map u := by
    ext i j
    rfl
  have hy_ofMax : y.map MaxOpSpace.ofMax = x.map MinOpSpace.ofMin := by
    ext i j
    rfl
  have hamp : ‖w.opAmplify m n‖ ≤ ‖v‖ :=
    MaxOpSpace.norm_opAmplify_comp_ofMax_le m n v
  have hy_norm : OperatorSpace.matrixNorm ℂ m n y = OperatorSpace.matrixNorm ℂ m n x := by
    rw [MaxOpSpace.matrixNorm_apply, hy_ofMax, ← hminmax, MinOpSpace.matrixNorm_apply]
  calc OperatorSpace.matrixNorm ℂ m n (x.map u)
      = OperatorSpace.matrixNorm ℂ m n (y.map w) := by rw [hy_map]
    _ ≤ ‖w.opAmplify m n‖ * OperatorSpace.matrixNorm ℂ m n y :=
        w.matrixNorm_map_le_opAmplify m n y
    _ ≤ 1 * OperatorSpace.matrixNorm ℂ m n x := by
        rw [hy_norm]
        exact mul_le_mul_of_nonneg_right (hamp.trans hv_norm)
          (OperatorSpace.matrixNorm_nonneg x)
    _ = OperatorSpace.matrixNorm ℂ m n x := one_mul _

/-- Section 2 uniqueness characterization: for a complex normed space `X : Type u`, the following
are equivalent:
1. `X` has a unique compatible operator space structure (`Subsingleton (OperatorSpace ℂ X)`).
2. `minQuantization ℂ X = maxQuantization ℂ X`.
3. The identity map `MIN(X) → MAX(X)` is completely contractive.
4. Every contractive linear map `u : MIN(X) → B(H)` into a complex Hilbert space `H : Type u`
   is completely contractive. -/
theorem unique_operatorSpace_tfae (X : Type u) [NormedAddCommGroup X] [NormedSpace ℂ X] :
    [Subsingleton (OperatorSpace ℂ X),
      OperatorSpace.minQuantization ℂ X = OperatorSpace.maxQuantization ℂ X,
      ((MaxOpSpace.toMaxCLM (𝕜 := ℂ) (E := X)).comp
        (MinOpSpace.ofMinCLM (𝕜 := ℂ) (E := X))).IsCompleteContraction ℂ,
      ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        (u : MinOpSpace X →L[ℂ] (H →L[ℂ] H)), ‖u‖ ≤ 1 → u.IsCompleteContraction ℂ].TFAE := by
  let idMM : MinOpSpace X →L[ℂ] MaxOpSpace X :=
    (MaxOpSpace.toMaxCLM (𝕜 := ℂ) (E := X)).comp (MinOpSpace.ofMinCLM (𝕜 := ℂ) (E := X))
  tfae_have 1 → 2 := fun _ ↦ Subsingleton.elim _ _
  tfae_have 2 → 3 := by
    intro hminmax
    rw [ContinuousLinearMap.isCompleteContraction_iff_forall_matrixNorm_le]
    intro m n x
    have hx : (x.map idMM).map MaxOpSpace.ofMax = x.map MinOpSpace.ofMin := by
      ext i j; rfl
    rw [MaxOpSpace.matrixNorm_apply, hx, ← hminmax, MinOpSpace.matrixNorm_apply]
  tfae_have 3 → 4 := by
    intro hid H _ _ _ u hu
    rw [ContinuousLinearMap.isCompleteContraction_iff_forall_matrixNorm_le]
    intro m n x
    let v : X →L[ℂ] (H →L[ℂ] H) := u.comp (MinOpSpace.toMinCLM (𝕜 := ℂ) (E := X))
    have hv_norm : ‖v‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound v zero_le_one fun z ↦ ?_
      calc ‖v z‖ = ‖u (MinOpSpace.toMin (𝕜 := ℂ) z)‖ := rfl
        _ ≤ ‖u‖ * ‖MinOpSpace.toMin (𝕜 := ℂ) z‖ := u.le_opNorm _
        _ ≤ 1 * ‖MinOpSpace.toMin (𝕜 := ℂ) z‖ :=
            mul_le_mul_of_nonneg_right hu (norm_nonneg _)
        _ = 1 * ‖z‖ := by rw [← MinOpSpace.norm_ofMin, MinOpSpace.ofMin_toMin]
    let w : MaxOpSpace X →L[ℂ] (H →L[ℂ] H) := v.comp (MaxOpSpace.ofMaxCLM (𝕜 := ℂ) (E := X))
    have hamp : ‖w.opAmplify m n‖ ≤ 1 :=
      (MaxOpSpace.norm_opAmplify_comp_ofMax_le m n v).trans hv_norm
    have hid_le :=
      (ContinuousLinearMap.isCompleteContraction_iff_forall_matrixNorm_le idMM).mp hid m n x
    have hmap : (x.map idMM).map w = x.map u := by
      ext i j; rfl
    calc OperatorSpace.matrixNorm ℂ m n (x.map u)
        = OperatorSpace.matrixNorm ℂ m n ((x.map idMM).map w) := by rw [hmap]
      _ ≤ ‖w.opAmplify m n‖ * OperatorSpace.matrixNorm ℂ m n (x.map idMM) :=
          w.matrixNorm_map_le_opAmplify m n (x.map idMM)
      _ ≤ 1 * OperatorSpace.matrixNorm ℂ m n x := by
          exact mul_le_mul hamp hid_le (OperatorSpace.matrixNorm_nonneg _) zero_le_one
      _ = OperatorSpace.matrixNorm ℂ m n x := one_mul _
  tfae_have 4 → 1 := fun hcc ↦ subsingleton_operatorSpace_of_forall_isCompleteContraction X hcc
  tfae_finish

/-! ### 2. Constrained Arc Unitary Dilation (`thm:arc`) -/

private lemma spectrum_subset_arcSet_of_unitary_re_ge {θ : ℝ} (hθ0 : 0 < θ) (hθπ : θ < Real.pi)
    {L : Type*} [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
    {U : L →L[ℂ] L} (hU_unit : U ∈ unitary (L →L[ℂ] L))
    (hU_re : (Real.cos θ : ℂ) • (1 : L →L[ℂ] L) ≤ (1 / 2 : ℝ) • (U + U.adjoint)) :
    spectrum ℂ U ⊆ arcSet θ := by
  have hU_norm : IsStarNormal U := isStarNormal_of_mem_unitary hU_unit
  intro ζ hζ
  have hζ_norm : ‖ζ‖ = 1 := by
    have hs := spectrum.subset_circle_of_unitary (𝕜 := ℂ) hU_unit hζ
    simpa [Metric.mem_sphere, dist_zero_right] using hs
  have hre_part : (ℜ U : L →L[ℂ] L) = (1 / 2 : ℝ) • (U + U.adjoint) := by
    rw [realPart_apply_coe, star_eq_adjoint]
    congr 1
    norm_num
  have hU_le : algebraMap ℝ (L →L[ℂ] L) (Real.cos θ) ≤ (ℜ U : L →L[ℂ] L) := by
    rw [hre_part, Algebra.algebraMap_eq_smul_one]
    change (Real.cos θ : ℝ) • (1 : L →L[ℂ] L) ≤ (1 / 2 : ℝ) • (U + U.adjoint)
    rwa [← Complex.coe_smul]
  have hspec_le :=
    (algebraMap_le_iff_le_spectrum (a := (ℜ U : L →L[ℂ] L)) (ha := (ℜ U).2)).mp hU_le
  have hre_mem : ζ.re ∈ spectrum ℝ (ℜ U : L →L[ℂ] L) := by
    rw [spectrum_realPart' U]
    exact ⟨ζ, hζ, rfl⟩
  have hζ_re : Real.cos θ ≤ ζ.re := hspec_le ζ.re hre_mem
  exact (mem_arcSet_iff_norm_eq_one_and_cos_le_re hθ0 hθπ ζ).mpr ⟨hζ_norm, hζ_re⟩

/-- **Arc Dilation Theorem (`thm:arc`)**: for `0 < θ < π`, a complex Hilbert space `H`, and a
linear map `u : arcComplexSubspace θ →ₗ[ℂ] (H →L[ℂ] H)`, the following are equivalent:
1. `u` is contractive (`‖u x‖ ≤ ‖x‖` for all `x`).
2. `‖u(1) - t • u(z)‖ ^ 2 ≤ 1 + t ^ 2 - 2 * cos θ * t` for all `t ≥ 0`.
3. There exist a complex Hilbert space `L`, an isometry `V : H →L[ℂ] L`, a contraction
   `R : L →L[ℂ] H`, and a unitary `U : L →L[ℂ] L` with `spectrum ℂ U ⊆ arcSet θ` such that
   `u (a • 1 + b • z) = R ∘L (a • 1 + b • U) ∘L V` for all `a, b ∈ ℂ`. -/
theorem arc_dilation_tfae {θ : ℝ} (hθ0 : 0 < θ) (hθπ : θ < Real.pi)
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (u : arcComplexSubspace θ →ₗ[ℂ] (H →L[ℂ] H)) :
    [∀ x : arcComplexSubspace θ, ‖u x‖ ≤ ‖x‖,
      ∀ t : ℝ, 0 ≤ t → ‖u (arcOne θ) - (t : ℂ) • u (arcZ θ)‖ ^ 2 ≤
        1 + t ^ 2 - 2 * Real.cos θ * t,
      ∃ (L : Type u) (_ : NormedAddCommGroup L) (_ : InnerProductSpace ℂ L) (_ : CompleteSpace L)
        (V : H →L[ℂ] L) (R : L →L[ℂ] H) (U : L →L[ℂ] L),
        Isometry V ∧ ‖R‖ ≤ 1 ∧ U ∈ unitary (L →L[ℂ] L) ∧ spectrum ℂ U ⊆ arcSet θ ∧
        ∀ a b : ℂ, u (a • arcOne θ + b • arcZ θ) =
          R ∘L (a • (1 : L →L[ℂ] L) + b • U) ∘L V].TFAE := by
  tfae_have 1 → 2 := by
    intro hu t ht
    have hsub : u (arcOne θ) - (t : ℂ) • u (arcZ θ) = u (arcOne θ - (t : ℂ) • arcZ θ) := by
      rw [map_sub, map_smul]
    rw [hsub]
    calc ‖u (arcOne θ - (t : ℂ) • arcZ θ)‖ ^ 2
        ≤ ‖arcOne θ - (t : ℂ) • arcZ θ‖ ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (hu _) 2
      _ = 1 + t ^ 2 - 2 * Real.cos θ * t := norm_one_sub_smul_arcZ_sq hθ0 hθπ ht
  tfae_have 2 → 3 := by
    intro htest
    let A : H →L[ℂ] H := u (arcOne θ)
    let B : H →L[ℂ] H := u (arcZ θ)
    obtain ⟨T, hT, hReT, hgram⟩ :=
      exists_contraction_re_ge_and_blockOp_ge_gram A B (Real.cos θ) htest
    obtain ⟨U, hU_unit, hU_re, hU_dil⟩ := exists_unitary_dilation_re_ge T hT
      (Real.neg_one_le_cos θ) (Real.cos_le_one θ) hReT
    let L := WithLp 2 (H × H)
    let V : H →L[ℂ] L := WithLp.inlL 2 ℂ H H
    change V.adjoint ∘L U ∘L V = T at hU_dil
    have hV_iso : Isometry V := (WithLp.inlLi 2 ℂ H H).isometry
    have hU_spec : spectrum ℂ U ⊆ arcSet θ :=
      spectrum_subset_arcSet_of_unitary_re_ge hθ0 hθπ hU_unit hU_re
    let W : L →L[ℂ] L :=
      V ∘L WithLp.fstL 2 ℂ H H + (U ∘L V) ∘L WithLp.sndL 2 ℂ H H
    let F : L →L[ℂ] H :=
      A ∘L WithLp.fstL 2 ℂ H H + B ∘L WithLp.sndL 2 ℂ H H
    have hW_inl : W ∘L WithLp.inlL 2 ℂ H H = V := by
      dsimp [W]
      rw [add_comp, comp_assoc, comp_assoc, WithLp.fstL_comp_inlL, WithLp.sndL_comp_inlL,
        comp_id, comp_zero, add_zero]
    have hW_inr : W ∘L WithLp.inrL 2 ℂ H H = U ∘L V := by
      dsimp [W]
      rw [add_comp, comp_assoc, comp_assoc, WithLp.fstL_comp_inrL, WithLp.sndL_comp_inrL,
        comp_zero, comp_id, zero_add]
    have hF_inl : F ∘L WithLp.inlL 2 ℂ H H = A := by
      dsimp [F]
      rw [add_comp, comp_assoc, comp_assoc, WithLp.fstL_comp_inlL, WithLp.sndL_comp_inlL,
        comp_id, comp_zero, add_zero]
    have hF_inr : F ∘L WithLp.inrL 2 ℂ H H = B := by
      dsimp [F]
      rw [add_comp, comp_assoc, comp_assoc, WithLp.fstL_comp_inrL, WithLp.sndL_comp_inrL,
        comp_zero, comp_id, zero_add]
    have hV_adj_V : V.adjoint ∘L V = 1 := by
      dsimp [V]
      rw [WithLp.adjoint_inlL, one_def]
      exact WithLp.fstL_comp_inlL 2 ℂ H H
    have hU_adj_U : U.adjoint ∘L U = 1 := by
      rw [← star_eq_adjoint, ← mul_def]
      exact (Unitary.mem_iff.mp hU_unit).1
    have hWW : W.adjoint ∘L W = ContinuousLinearMap.blockOp 1 T T.adjoint 1 := by
      rw [← blockOp_blockEntries (W.adjoint ∘L W)]
      refine blockOp_eq_iff.mpr ⟨?_, ?_, ?_, ?_⟩
      · rw [blockEntry11_def, ← WithLp.adjoint_inlL, ← comp_assoc, ← comp_assoc,
          ← adjoint_comp, comp_assoc (W ∘L WithLp.inlL 2 ℂ H H).adjoint, hW_inl]
        exact hV_adj_V
      · rw [blockEntry12_def, ← WithLp.adjoint_inlL, ← comp_assoc, ← comp_assoc,
          ← adjoint_comp, comp_assoc (W ∘L WithLp.inlL 2 ℂ H H).adjoint, hW_inl, hW_inr,
          ← comp_assoc]
        exact hU_dil
      · rw [blockEntry21_def, ← WithLp.adjoint_inrL, ← comp_assoc, ← comp_assoc,
          ← adjoint_comp, comp_assoc (W ∘L WithLp.inrL 2 ℂ H H).adjoint, hW_inr, hW_inl,
          adjoint_comp, comp_assoc, ← hU_dil, adjoint_comp, adjoint_comp, adjoint_adjoint,
          comp_assoc]
      · rw [blockEntry22_def, ← WithLp.adjoint_inrL, ← comp_assoc, ← comp_assoc,
          ← adjoint_comp, comp_assoc (W ∘L WithLp.inrL 2 ℂ H H).adjoint, hW_inr,
          adjoint_comp, comp_assoc, ← comp_assoc U.adjoint U V, hU_adj_U,
          one_def, id_comp, hV_adj_V]
    have hFF : F.adjoint ∘L F =
        ContinuousLinearMap.blockOp
          (A.adjoint ∘L A) (A.adjoint ∘L B) (B.adjoint ∘L A) (B.adjoint ∘L B) := by
      rw [← blockOp_blockEntries (F.adjoint ∘L F)]
      refine blockOp_eq_iff.mpr ⟨?_, ?_, ?_, ?_⟩
      · rw [blockEntry11_def, ← WithLp.adjoint_inlL, ← comp_assoc, ← comp_assoc,
          ← adjoint_comp, comp_assoc (F ∘L WithLp.inlL 2 ℂ H H).adjoint, hF_inl]
      · rw [blockEntry12_def, ← WithLp.adjoint_inlL, ← comp_assoc, ← comp_assoc,
          ← adjoint_comp, comp_assoc (F ∘L WithLp.inlL 2 ℂ H H).adjoint, hF_inl, hF_inr]
      · rw [blockEntry21_def, ← WithLp.adjoint_inrL, ← comp_assoc, ← comp_assoc,
          ← adjoint_comp, comp_assoc (F ∘L WithLp.inrL 2 ℂ H H).adjoint, hF_inr, hF_inl]
      · rw [blockEntry22_def, ← WithLp.adjoint_inrL, ← comp_assoc, ← comp_assoc,
          ← adjoint_comp, comp_assoc (F ∘L WithLp.inrL 2 ℂ H H).adjoint, hF_inr]
    have hdoug : F.adjoint ∘L F ≤ ((1 ^ 2 : ℝ) : ℂ) • (W.adjoint ∘L W) := by
      simpa only [one_pow, Complex.ofReal_one, one_smul, hFF, hWW] using hgram
    obtain ⟨R, hRW, hR_norm⟩ :=
      ((ContinuousLinearMap.douglas_domain_tfae F W zero_le_one).out 3 4).mp hdoug
    have hRV : R ∘L V = A := by
      calc R ∘L V = R ∘L (W ∘L WithLp.inlL 2 ℂ H H) := by rw [hW_inl]
        _ = (R ∘L W) ∘L WithLp.inlL 2 ℂ H H := (comp_assoc _ _ _).symm
        _ = F ∘L WithLp.inlL 2 ℂ H H := by rw [hRW]
        _ = A := hF_inl
    have hRUV : R ∘L U ∘L V = B := by
      calc R ∘L U ∘L V = R ∘L (W ∘L WithLp.inrL 2 ℂ H H) := by rw [hW_inr]
        _ = (R ∘L W) ∘L WithLp.inrL 2 ℂ H H := (comp_assoc _ _ _).symm
        _ = F ∘L WithLp.inrL 2 ℂ H H := by rw [hRW]
        _ = B := hF_inr
    refine ⟨L, inferInstance, inferInstance, inferInstance, V, R, U, hV_iso, hR_norm, hU_unit,
      hU_spec, fun a b ↦ ?_⟩
    rw [map_add, map_smul, map_smul]
    change a • A + b • B = R ∘L (a • (1 : L →L[ℂ] L) + b • U) ∘L V
    rw [add_comp, comp_add, smul_comp, smul_comp, comp_smul, comp_smul, one_def, id_comp,
      hRV, hRUV]
  tfae_have 3 → 1 := by
    rintro ⟨L, _, _, _, V, R, U, hV_iso, hR_norm, hU_unit, hU_spec, hfac⟩ x
    obtain ⟨a, b, rfl⟩ := exists_eq_smul_arcOne_add_smul_arcZ x
    have hU_norm : IsStarNormal U := isStarNormal_of_mem_unitary hU_unit
    let π : C(arcSet θ, ℂ) →⋆ₐ[ℂ] (L →L[ℂ] L) := cfcHomSuperset hU_norm hU_spec
    have hπ_coord : π (arcCoord θ) = U := by
      have hid_eq : arcCoord θ = ContinuousMap.restrict (arcSet θ) (ContinuousMap.id ℂ) := rfl
      rw [hid_eq]
      exact cfcHomSuperset_id hU_norm hU_spec
    have hπ_elem :
        π ((a • arcOne θ + b • arcZ θ : arcComplexSubspace θ) : C(arcSet θ, ℂ)) =
          a • (1 : L →L[ℂ] L) + b • U := by
      have hcoe :
          ((a • arcOne θ + b • arcZ θ : arcComplexSubspace θ) : C(arcSet θ, ℂ)) =
            a • (1 : C(arcSet θ, ℂ)) + b • arcCoord θ := rfl
      rw [hcoe, map_add, map_smul, map_smul, map_one, hπ_coord]
    have hV_norm : ‖V‖ ≤ 1 := V.opNorm_le_bound zero_le_one fun z ↦ by
      have hz := hV_iso.dist_eq z 0
      rw [map_zero, dist_zero_right, dist_zero_right] at hz
      rw [hz, one_mul]
    rw [hfac a b, ← hπ_elem]
    calc ‖R ∘L π ((a • arcOne θ + b • arcZ θ : arcComplexSubspace θ) : C(arcSet θ, ℂ)) ∘L V‖
        ≤ ‖R‖ *
            ‖π ((a • arcOne θ + b • arcZ θ : arcComplexSubspace θ) : C(arcSet θ, ℂ)) ∘L V‖ :=
          opNorm_comp_le _ _
      _ ≤ ‖R‖ *
            (‖π ((a • arcOne θ + b • arcZ θ : arcComplexSubspace θ) : C(arcSet θ, ℂ))‖ * ‖V‖) :=
          mul_le_mul_of_nonneg_left (opNorm_comp_le _ _) (norm_nonneg R)
      _ ≤ 1 * (‖((a • arcOne θ + b • arcZ θ : arcComplexSubspace θ) : C(arcSet θ, ℂ))‖ * 1) := by
          gcongr
          exact NonUnitalStarAlgHom.norm_apply_le π.toNonUnitalStarAlgHom _
      _ = ‖a • arcOne θ + b • arcZ θ‖ := by rw [mul_one, one_mul]; rfl
  tfae_finish

/-! ### 3. Complete Contractivity and Unique Operator Space Structure (`thm:unique-oss`) -/

private def diagPiLpCLM (k : ℕ) {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂]
    (S : E₁ →L[ℂ] E₂) :
    PiLp 2 (fun _ : Fin k ↦ E₁) →L[ℂ] PiLp 2 (fun _ : Fin k ↦ E₂) :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin k ↦ E₂)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i ↦ S.comp (PiLp.proj 2 (fun _ : Fin k ↦ E₁) i))

@[simp] private lemma diagPiLpCLM_apply (k : ℕ) {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂]
    (S : E₁ →L[ℂ] E₂) (ξ : PiLp 2 (fun _ : Fin k ↦ E₁)) (i : Fin k) :
    diagPiLpCLM k S ξ i = S (ξ i) := by
  simp [diagPiLpCLM]

private lemma norm_diagPiLpCLM_le (k : ℕ) {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂]
    (S : E₁ →L[ℂ] E₂) :
    ‖diagPiLpCLM k S‖ ≤ ‖S‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg S) fun ξ ↦ ?_
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg S) (norm_nonneg ξ))).mp ?_
  rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [diagPiLpCLM_apply, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (S.le_opNorm (ξ i)) 2

private lemma isCompleteContraction_sandwich {H L : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
    (R : L →L[ℂ] H) (V : H →L[ℂ] L) (hR : ‖R‖ ≤ 1) (hV : ‖V‖ ≤ 1) :
    ((compL ℂ H L H R).comp ((compL ℂ H L L).flip V)).IsCompleteContraction ℂ := by
  let conjRV : (L →L[ℂ] L) →L[ℂ] (H →L[ℂ] H) :=
    (compL ℂ H L H R).comp ((compL ℂ H L L).flip V)
  rw [ContinuousLinearMap.isCompleteContraction_iff_forall_matrixNorm_le]
  intro m n X
  rw [ContinuousLinearMap.matrixNorm_apply, ContinuousLinearMap.matrixNorm_apply]
  have hfac : blockCLM (X.map conjRV) =
      (diagPiLpCLM m R).comp ((blockCLM X).comp (diagPiLpCLM n V)) := by
    ext ξ i
    simp [conjRV, map_sum]
  rw [hfac]
  calc ‖(diagPiLpCLM m R).comp ((blockCLM X).comp (diagPiLpCLM n V))‖
      ≤ ‖diagPiLpCLM m R‖ * ‖(blockCLM X).comp (diagPiLpCLM n V)‖ := opNorm_comp_le _ _
    _ ≤ ‖diagPiLpCLM m R‖ * (‖blockCLM X‖ * ‖diagPiLpCLM n V‖) :=
        mul_le_mul_of_nonneg_left (opNorm_comp_le _ _) (norm_nonneg _)
    _ ≤ 1 * (‖blockCLM X‖ * 1) := by
        gcongr
        · exact (norm_diagPiLpCLM_le m R).trans hR
        · exact (norm_diagPiLpCLM_le n V).trans hV
    _ = ‖blockCLM X‖ := by rw [one_mul, mul_one]

/-- **Theorem `thm:unique-oss` (Part 1)**: for `0 < θ < π`, equipping `arcComplexSubspace θ`
with the operator space structure inherited from `C(K_θ, ℂ)`, every contractive continuous
linear map `u : E_θ →L[ℂ] B(H)` into any complex Hilbert space `H : Type u` is completely
contractive. -/
theorem isCompleteContraction_arcComplexSubspace_of_opNorm_le_one
    {θ : ℝ} (hθ0 : 0 < θ) (hθπ : θ < Real.pi)
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (u : arcComplexSubspace θ →L[ℂ] (H →L[ℂ] H)) (hu : ‖u‖ ≤ 1) :
    u.IsCompleteContraction ℂ := by
  have hu_contr : ∀ x : arcComplexSubspace θ, ‖u x‖ ≤ ‖x‖ := fun x ↦
    (u.le_opNorm x).trans (by simpa using mul_le_mul_of_nonneg_right hu (norm_nonneg x))
  obtain ⟨L, _, _, _, V, R, U, hV_iso, hR_norm, hU_unit, hU_spec, hfac⟩ :=
    ((arc_dilation_tfae hθ0 hθπ (u : arcComplexSubspace θ →ₗ[ℂ] (H →L[ℂ] H))).out 1 3).mp
      hu_contr
  have hU_norm : IsStarNormal U := isStarNormal_of_mem_unitary hU_unit
  let π : C(arcSet θ, ℂ) →⋆ₐ[ℂ] (L →L[ℂ] L) := cfcHomSuperset hU_norm hU_spec
  have hπ_coord : π (arcCoord θ) = U := by
    have hid_eq : arcCoord θ = ContinuousMap.restrict (arcSet θ) (ContinuousMap.id ℂ) := rfl
    rw [hid_eq]
    exact cfcHomSuperset_id hU_norm hU_spec
  have hV_norm : ‖V‖ ≤ 1 := V.opNorm_le_bound zero_le_one fun z ↦ by
    have hz := hV_iso.dist_eq z 0
    rw [map_zero, dist_zero_right, dist_zero_right] at hz
    rw [hz, one_mul]
  let conjRV : (L →L[ℂ] L) →L[ℂ] (H →L[ℂ] H) :=
    (compL ℂ H L H R).comp ((compL ℂ H L L).flip V)
  let πCLM : C(arcSet θ, ℂ) →L[ℂ] (L →L[ℂ] L) := π.toNonUnitalStarAlgHom.toContinuousLinearMap
  have hπ_cc : πCLM.IsCompleteContraction ℂ :=
    NonUnitalStarAlgHom.isCompleteContraction_toContinuousLinearMap π.toNonUnitalStarAlgHom
  have hconj_cc : conjRV.IsCompleteContraction ℂ :=
    isCompleteContraction_sandwich R V hR_norm hV_norm
  have hu_eq : u = conjRV.comp (πCLM.comp (arcComplexSubspace θ).subtypeL) := by
    refine ContinuousLinearMap.ext fun x ↦ ?_
    obtain ⟨a, b, rfl⟩ := exists_eq_smul_arcOne_add_smul_arcZ x
    have hπ_elem :
        π ((a • arcOne θ + b • arcZ θ : arcComplexSubspace θ) : C(arcSet θ, ℂ)) =
          a • (1 : L →L[ℂ] L) + b • U := by
      have hcoe :
          ((a • arcOne θ + b • arcZ θ : arcComplexSubspace θ) : C(arcSet θ, ℂ)) =
            a • (1 : C(arcSet θ, ℂ)) + b • arcCoord θ := rfl
      rw [hcoe, map_add, map_smul, map_smul, map_one, hπ_coord]
    change (u : arcComplexSubspace θ →ₗ[ℂ] (H →L[ℂ] H)) (a • arcOne θ + b • arcZ θ) =
      R ∘L π ((a • arcOne θ + b • arcZ θ : arcComplexSubspace θ) : C(arcSet θ, ℂ)) ∘L V
    rw [hπ_elem]
    exact hfac a b
  rw [hu_eq, ContinuousLinearMap.isCompleteContraction_iff_forall_matrixNorm_le]
  intro m n x
  have hmap1 : x.map (conjRV.comp (πCLM.comp (arcComplexSubspace θ).subtypeL)) =
      (x.map (πCLM.comp (arcComplexSubspace θ).subtypeL)).map conjRV := by
    ext i j; rfl
  have hmap3 : x.map (πCLM.comp (arcComplexSubspace θ).subtypeL) =
      (x.map (arcComplexSubspace θ).subtypeL).map πCLM := by
    ext i j; rfl
  have h1 : OperatorSpace.matrixNorm ℂ m n
      (x.map (conjRV.comp (πCLM.comp (arcComplexSubspace θ).subtypeL))) =
      OperatorSpace.matrixNorm ℂ m n
        ((x.map (πCLM.comp (arcComplexSubspace θ).subtypeL)).map conjRV) := by
    rw [hmap1]
  have h2 : OperatorSpace.matrixNorm ℂ m n
      ((x.map (πCLM.comp (arcComplexSubspace θ).subtypeL)).map conjRV) ≤
      OperatorSpace.matrixNorm ℂ m n
        (x.map (πCLM.comp (arcComplexSubspace θ).subtypeL)) :=
    (ContinuousLinearMap.isCompleteContraction_iff_forall_matrixNorm_le conjRV).mp hconj_cc m n _
  have h3 : OperatorSpace.matrixNorm ℂ m n (x.map (πCLM.comp (arcComplexSubspace θ).subtypeL)) =
      OperatorSpace.matrixNorm ℂ m n
        ((x.map (arcComplexSubspace θ).subtypeL).map πCLM) := by
    rw [hmap3]
  have h4 : OperatorSpace.matrixNorm ℂ m n ((x.map (arcComplexSubspace θ).subtypeL).map πCLM) ≤
      OperatorSpace.matrixNorm ℂ m n (x.map (arcComplexSubspace θ).subtypeL) :=
    (ContinuousLinearMap.isCompleteContraction_iff_forall_matrixNorm_le πCLM).mp hπ_cc m n _
  have h5 : OperatorSpace.matrixNorm ℂ m n (x.map (arcComplexSubspace θ).subtypeL) =
      OperatorSpace.matrixNorm ℂ m n x := by
    rw [Submodule.matrixNorm_apply]
    rfl
  exact h1.trans_le (h2.trans (h3.trans_le (h4.trans_eq h5)))

/-- Variant of `thm:unique-oss` stated on `MinOpSpace (arcComplexSubspace θ)`: every contractive
linear map `u : MIN(E_θ) →L[ℂ] B(H)` is completely contractive. -/
theorem isCompleteContraction_minOpSpace_arcComplexSubspace_of_opNorm_le_one
    {θ : ℝ} (hθ0 : 0 < θ) (hθπ : θ < Real.pi)
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (u : MinOpSpace (arcComplexSubspace θ) →L[ℂ] (H →L[ℂ] H)) (hu : ‖u‖ ≤ 1) :
    u.IsCompleteContraction ℂ := by
  let u₀ : arcComplexSubspace θ →L[ℂ] (H →L[ℂ] H) :=
    u.comp (MinOpSpace.toMinCLM (𝕜 := ℂ) (E := arcComplexSubspace θ))
  have hu₀ : ‖u₀‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound u₀ zero_le_one fun z ↦ ?_
    calc ‖u₀ z‖ = ‖u (MinOpSpace.toMin (𝕜 := ℂ) z)‖ := rfl
      _ ≤ ‖u‖ * ‖MinOpSpace.toMin (𝕜 := ℂ) z‖ := u.le_opNorm _
      _ ≤ 1 * ‖MinOpSpace.toMin (𝕜 := ℂ) z‖ :=
          mul_le_mul_of_nonneg_right hu (norm_nonneg _)
      _ = 1 * ‖z‖ := by rw [← MinOpSpace.norm_ofMin, MinOpSpace.ofMin_toMin]
  have hu₀_cc := isCompleteContraction_arcComplexSubspace_of_opNorm_le_one hθ0 hθπ u₀ hu₀
  rw [ContinuousLinearMap.isCompleteContraction_iff_forall_matrixNorm_le]
  intro m n x
  have hx_map : (x.map MinOpSpace.ofMin).map u₀ = x.map u := by
    ext i j; rfl
  have hle :=
    (ContinuousLinearMap.isCompleteContraction_iff_forall_matrixNorm_le u₀).mp hu₀_cc m n
      (x.map MinOpSpace.ofMin)
  rw [hx_map, arcComplexSubspace_operatorSpace_eq_minQuantization θ] at hle
  rwa [MinOpSpace.matrixNorm_apply]

/-- **Theorem `thm:unique-oss` (Part 2)**: for every `0 < θ < π`, the two-dimensional complex
Banach space `E_θ = arcComplexSubspace θ` admits a unique compatible operator space structure. -/
theorem subsingleton_operatorSpace_arcComplexSubspace
    {θ : ℝ} (hθ0 : 0 < θ) (hθπ : θ < Real.pi) :
    Subsingleton (OperatorSpace ℂ (arcComplexSubspace θ)) :=
  subsingleton_operatorSpace_of_forall_isCompleteContraction (arcComplexSubspace θ)
    fun _ _ _ _ u hu ↦
      isCompleteContraction_minOpSpace_arcComplexSubspace_of_opNorm_le_one hθ0 hθπ u hu

/-- For every `0 < θ < π`, the minimal and maximal quantizations on `E_θ` coincide. -/
theorem minQuantization_eq_maxQuantization_arcComplexSubspace
    {θ : ℝ} (hθ0 : 0 < θ) (hθπ : θ < Real.pi) :
    OperatorSpace.minQuantization ℂ (arcComplexSubspace θ) =
      OperatorSpace.maxQuantization ℂ (arcComplexSubspace θ) :=
  have : Subsingleton (OperatorSpace ℂ (arcComplexSubspace θ)) :=
    subsingleton_operatorSpace_arcComplexSubspace hθ0 hθπ
  Subsingleton.elim _ _

/-! ### 4. Negative Answer to Pisier's Question -/

/-- **Negative answer to Pisier's question (`[Pisier, Chapter 3, Problem 1, p. 79]`)**:
the interval `(0, π)` is uncountable, and the family `{E_θ : θ ∈ (0, π)}` consists of
two-dimensional complex Banach spaces that:
1. each admit a unique operator space structure (`Subsingleton (OperatorSpace ℂ E_θ)` and
   `MIN(E_θ) = MAX(E_θ)`),
2. are never complex-linearly isometrically isomorphic to `ℓ₁²(ℂ)` or `ℓ_∞²(ℂ)`, and
3. are pairwise non-isometric (`E_θ ≃ₗᵢ[ℂ] E_φ` iff `θ = φ`). -/
theorem negative_answer_pisier_question :
    ¬ (Set.Ioo (0 : ℝ) Real.pi).Countable ∧
      (∀ θ ∈ Set.Ioo (0 : ℝ) Real.pi,
        Module.finrank ℂ (arcComplexSubspace θ) = 2 ∧
        Subsingleton (OperatorSpace ℂ (arcComplexSubspace θ)) ∧
        OperatorSpace.minQuantization ℂ (arcComplexSubspace θ) =
          OperatorSpace.maxQuantization ℂ (arcComplexSubspace θ) ∧
        IsEmpty (arcComplexSubspace θ ≃ₗᵢ[ℂ] PiLp 1 (fun _ : Fin 2 ↦ ℂ)) ∧
        IsEmpty (arcComplexSubspace θ ≃ₗᵢ[ℂ] PiLp ⊤ (fun _ : Fin 2 ↦ ℂ))) ∧
      (∀ θ ∈ Set.Ioo (0 : ℝ) Real.pi, ∀ φ ∈ Set.Ioo (0 : ℝ) Real.pi,
        Nonempty (arcComplexSubspace θ ≃ₗᵢ[ℂ] arcComplexSubspace φ) ↔ θ = φ) := by
  refine ⟨?_, fun θ hθ ↦ ?_, fun θ hθ φ hφ ↦ ?_⟩
  · exact mt Cardinal.Real.Ioo_countable_iff.mp (not_le_of_gt Real.pi_pos)
  · exact ⟨finrank_arcComplexSubspace hθ.1,
      subsingleton_operatorSpace_arcComplexSubspace hθ.1 hθ.2,
      minQuantization_eq_maxQuantization_arcComplexSubspace hθ.1 hθ.2,
      isEmpty_arcComplexSubspace_linearIsometryEquiv_ellOne hθ.1 hθ.2,
      isEmpty_arcComplexSubspace_linearIsometryEquiv_ellInfty hθ.1 hθ.2⟩
  · exact nonempty_arcComplexSubspace_linearIsometryEquiv_iff hθ.1 hθ.2 hφ.1 hφ.2

end Papers.arxiv_2610_04608
