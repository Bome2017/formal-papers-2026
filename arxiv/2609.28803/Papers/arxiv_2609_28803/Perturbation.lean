module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Shahsavand, M. Abolghasemi, "New
   Generalized Dual Banach Frames", arXiv:2609.28803, https://arxiv.org/abs/2609.28803. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: S. Shahsavand and M. Abolghasemi,
"New Generalized Dual Banach Frames", arXiv:2609.28803,
https://arxiv.org/abs/2609.28803.
Original paper copyright (c) 2026 S. Shahsavand and M. Abolghasemi, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv-2609.28803/README.md.
-/

public import Papers.arxiv_2609_28803.Defs

import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Duality Hierarchy and Perturbation Stability of g-Dual Banach Frames

This module formalizes Section 3 (*Duality and Perturbation Results for g-Dual Banach Frames*) of
S. Shahsavand and M. Abolghasemi, *New Generalized Dual Banach Frames* (`arXiv:2609.28803`).

## Main declarations

* **Theorem 3.4 (duality hierarchy and equivalences)**:
  - `IsDualBanachFrame.isApproxDualBanachFrame` (Part 1): every dual Banach frame is an
    approximately dual Banach frame.
  - `IsApproxDualBanachFrame.isPseudoDualBanachFrame` (Part 2): over a Banach space `X`, every
    approximately dual Banach frame is a pseudo-dual Banach frame via Neumann series.
  - `IsPseudoDualBanachFrame.conj` (Part 3): similarity invariance under an invertible bounded
    operator `G : X ≃L[𝕜] X`, sending `(f, x)` to `((dualMap G).symm ∘ f, G ∘ x)`.
  - `IsPseudoDualBanachFrame.isGDualBanachFrameWith` and
    `IsPseudoDualBanachFrame.isGDualBanachFrame` (Part 4): every pseudo-dual Banach frame is a
    `g`-dual Banach frame associated with `(V ∘ U)⁻¹`.
  - `IsPseudoDualBanachFrame.isDualBanachFrame_inv` (Part 5): for a pseudo-dual Banach frame
    `(f, x)`, `f` is a classical dual Banach frame for `i ↦ (V ∘ U)⁻¹ (x i)`.
  - `isDualSpaceGDualBanachFrame_iff_isDualSpacePseudoDualBanachFrame` (Part 6): over an
    RCB-space `(X_a, ι)`, `g`-duality and pseudo-duality in `StrongDual 𝕜 X` coincide.
* **Theorem 3.7 (perturbation stability of Banach frames)**:
  - `isAnalysisBessel_of_analysis_perturbation`,
    `opNorm_analysisCLM_sub_le_of_analysis_perturbation`:
    Bessel regularity and operator-norm bound on `U_g - U` under small analysis perturbations.
  - `isBanachFrame_of_analysis_perturbation`, `exists_isBanachFrame_of_analysis_perturbation`:
    existence of the perturbed reconstruction operator `S_g = (I_X + S_l E)⁻¹ S_l` and explicit
    frame bounds `(1 / (2 * ‖S_l‖)) * ‖x‖ ≤ ‖U_g x‖ ≤ ((1 + λ) * ‖U‖ + μ) * ‖x‖`.
* **Theorem 3.8 (perturbation stability of `g`-dual Banach frames)**:
  - `isSynthesisBessel_of_synthesis_perturbation`, `synthesisCLM_sub_le_of_synthesis_perturbation`:
    synthesis Bessel regularity and difference norm estimate via Banach–Steinhaus.
  - `isGDualBanachFrameWith_of_synthesis_perturbation_sharp` and
    `isGDualBanachFrameWith_of_synthesis_perturbation_proof_bound`: preservation of `g`-duality
    with operator `A_y = A (V_y U A)⁻¹` under both the sharp bound `λ + μ B ‖A‖ < 1` and the
    source proof's bound `(λ B + μ) B ‖A‖ < 1`.
-/

public section

namespace Papers.arxiv_2609_28803

open Filter Function Set Topology
open SequenceSpace NormedSpace ContinuousLinearMap

/-! ### Section 3.1: Duality Hierarchy and Equivalences (Theorem 3.4) -/

section DualityHierarchy

variable {𝕜 X X_a : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup X_a] [NormedSpace 𝕜 X_a]

/-- **Theorem 3.4 (1)**: Every dual Banach frame `f` for `x` is an approximately dual Banach
frame for `x`, since `V ∘ U = id_X` implies `‖id_X - V ∘ U‖ = 0 < 1`. -/
theorem IsDualBanachFrame.isApproxDualBanachFrame {ι : X_a →ₗ[𝕜] (ℕ → 𝕜)}
    {f : ℕ → StrongDual 𝕜 X} {x : ℕ → X} (h : IsDualBanachFrame ι f x) :
    IsApproxDualBanachFrame ι f x := by
  have hf := h.isAnalysisBessel
  have hx := h.isSynthesisBessel
  refine (isApproxDualBanachFrame_iff_of_bessel hf hx).2 ?_
  rw [(isDualBanachFrame_iff_of_bessel hf hx).1 h, sub_self, norm_zero]
  exact zero_lt_one

/-- **Theorem 3.4 (2)**: Over a Banach space `X`, every approximately dual Banach frame `f` for
`x` is a pseudo-dual Banach frame for `x` via the Neumann series `(V ∘ U)⁻¹ = ∑' n, (I - V ∘ U)^n`.
-/
theorem IsApproxDualBanachFrame.isPseudoDualBanachFrame [CompleteSpace X]
    {ι : X_a →ₗ[𝕜] (ℕ → 𝕜)} {f : ℕ → StrongDual 𝕜 X} {x : ℕ → X}
    (h : IsApproxDualBanachFrame ι f x) : IsPseudoDualBanachFrame ι f x := by
  obtain ⟨hf, hx, hlt⟩ := (isApproxDualBanachFrame_iff ι f x).1 h
  refine (isPseudoDualBanachFrame_iff_of_bessel hf hx).2 ?_
  exact ⟨Units.oneSub (ContinuousLinearMap.id 𝕜 X - (synthesisCLM hx).comp (analysisCLM hf)) hlt,
    sub_sub_cancel _ _⟩

private theorem isAnalysisBessel_dualMap_symm {ι : X_a →ₗ[𝕜] (ℕ → 𝕜)}
    {f : ℕ → StrongDual 𝕜 X} (hf : IsAnalysisBessel ι f) (G : X ≃L[𝕜] X) :
    IsAnalysisBessel ι (fun i ↦ (dualMap G).symm (f i)) := by
  have hcomp : (fun i ↦ (dualMap G).symm (f i)) = fun i ↦ (f i).comp G.symm.toContinuousLinearMap :=
    funext fun i ↦ by rw [dualMap_symm, dualMap_eq_comp]
  rw [hcomp]
  exact hf.comp G.symm.toContinuousLinearMap

private theorem iota_analysisCLM_dualMap_symm {ι : X_a →ₗ[𝕜] (ℕ → 𝕜)}
    {f : ℕ → StrongDual 𝕜 X} (hf : IsAnalysisBessel ι f) (G : X ≃L[𝕜] X) (v : X) :
    ι (analysisCLM (isAnalysisBessel_dualMap_symm hf G) v) =
      ι (analysisCLM hf (G.symm v)) := by
  rw [iota_analysisCLM, iota_analysisCLM]
  ext i
  simp

/-- **Theorem 3.4 (3)**: If `f` is a pseudo-dual Banach frame for `x` and `G : X ≃L[𝕜] X` is an
invertible bounded operator, then `i ↦ (G*)⁻¹ (f i)` is a pseudo-dual Banach frame for
`i ↦ G (x i)`, with `Ṽ ∘ Ũ = G ∘ (V ∘ U) ∘ G⁻¹`. -/
theorem IsPseudoDualBanachFrame.conj {ι : X_a →ₗ[𝕜] (ℕ → 𝕜)}
    {f : ℕ → StrongDual 𝕜 X} {x : ℕ → X} (h : IsPseudoDualBanachFrame ι f x) (G : X ≃L[𝕜] X) :
    IsPseudoDualBanachFrame ι (fun i ↦ (dualMap G).symm (f i)) (fun i ↦ G (x i)) := by
  obtain ⟨hf, hx, hu⟩ := (isPseudoDualBanachFrame_iff ι f x).1 h
  let hf_tilde := isAnalysisBessel_dualMap_symm hf G
  let hx_tilde := hx.map G.toContinuousLinearMap
  refine (isPseudoDualBanachFrame_iff_of_bessel hf_tilde hx_tilde).2 ?_
  have hV_tilde : synthesisCLM hx_tilde = G.toContinuousLinearMap.comp (synthesisCLM hx) :=
    synthesisCLM_map hx G.toContinuousLinearMap
  have hVU_tilde : (synthesisCLM hx_tilde).comp (analysisCLM hf_tilde) =
      G.toContinuousLinearMap.comp
        (((synthesisCLM hx).comp (analysisCLM hf)).comp G.symm.toContinuousLinearMap) := by
    ext v
    have h1 : (synthesisCLM hx) (analysisCLM hf_tilde v) =
        (synthesisCLM hx) (analysisCLM hf (G.symm v)) := by
      refine synthesisCLM_apply_eq_of_tendsto hx ?_
      have ht := tendsto_sum_synthesisCLM hx (analysisCLM hf (G.symm v))
      rwa [← iota_analysisCLM_dualMap_symm hf G v] at ht
    calc
      ((synthesisCLM hx_tilde).comp (analysisCLM hf_tilde)) v
        = G ((synthesisCLM hx) (analysisCLM hf_tilde v)) :=
            DFunLike.congr_fun hV_tilde (analysisCLM hf_tilde v)
      _ = G ((synthesisCLM hx) (analysisCLM hf (G.symm v))) := by rw [h1]
  rw [hVU_tilde]
  let u : (X →L[𝕜] X)ˣ := hu.unit
  let w : (X →L[𝕜] X)ˣ :=
    { val := G.toContinuousLinearMap.comp ((u : X →L[𝕜] X).comp G.symm.toContinuousLinearMap)
      inv := G.toContinuousLinearMap.comp ((↑u⁻¹ : X →L[𝕜] X).comp G.symm.toContinuousLinearMap)
      val_inv := by
        ext v
        have huv : (u : X →L[𝕜] X) ((↑u⁻¹ : X →L[𝕜] X) (G.symm v)) = G.symm v :=
          DFunLike.congr_fun u.mul_inv (G.symm v)
        simp [ContinuousLinearMap.comp_apply, huv]
      inv_val := by
        ext v
        have hvu : (↑u⁻¹ : X →L[𝕜] X) ((u : X →L[𝕜] X) (G.symm v)) = G.symm v :=
          DFunLike.congr_fun u.inv_mul (G.symm v)
        simp [ContinuousLinearMap.comp_apply, hvu] }
  exact ⟨w, by simp [w, u]⟩

/-- **Theorem 3.4 (4), explicit operator form**: If `f` and `x` are `X_a`-Bessel and `V ∘ U` is
invertible, then `f` is a `g`-dual Banach frame for `x` associated with `(V ∘ U)⁻¹`. -/
theorem IsPseudoDualBanachFrame.isGDualBanachFrameWith {ι : X_a →ₗ[𝕜] (ℕ → 𝕜)}
    {f : ℕ → StrongDual 𝕜 X} {x : ℕ → X}
    (hf : IsAnalysisBessel ι f) (hx : IsSynthesisBessel ι x)
    (hu : IsUnit ((synthesisCLM hx).comp (analysisCLM hf))) :
    IsGDualBanachFrameWith ι f x (toContinuousLinearEquivOfIsUnit hu).symm := by
  refine (isGDualBanachFrameWith_iff_of_bessel hf hx _).2 ?_
  ext v
  exact apply_toContinuousLinearEquivOfIsUnit_symm hu v

/-- **Theorem 3.4 (4)**: Every pseudo-dual Banach frame `f` for `x` is a `g`-dual Banach frame
for `x`. -/
theorem IsPseudoDualBanachFrame.isGDualBanachFrame {ι : X_a →ₗ[𝕜] (ℕ → 𝕜)}
    {f : ℕ → StrongDual 𝕜 X} {x : ℕ → X} (h : IsPseudoDualBanachFrame ι f x) :
    IsGDualBanachFrame ι f x := by
  obtain ⟨hf, hx, hu⟩ := (isPseudoDualBanachFrame_iff ι f x).1 h
  exact (IsPseudoDualBanachFrame.isGDualBanachFrameWith hf hx hu).isGDualBanachFrame

/-- **Theorem 3.4 (5)**: If `f` and `x` are `X_a`-Bessel and `V ∘ U` is invertible, then `f` is a
classical dual Banach frame for `i ↦ (V ∘ U)⁻¹ (x i)`. -/
theorem IsPseudoDualBanachFrame.isDualBanachFrame_inv {ι : X_a →ₗ[𝕜] (ℕ → 𝕜)}
    {f : ℕ → StrongDual 𝕜 X} {x : ℕ → X}
    (hf : IsAnalysisBessel ι f) (hx : IsSynthesisBessel ι x)
    (hu : IsUnit ((synthesisCLM hx).comp (analysisCLM hf))) :
    IsDualBanachFrame ι f (fun i ↦ (toContinuousLinearEquivOfIsUnit hu).symm (x i)) := by
  let A := (toContinuousLinearEquivOfIsUnit hu).symm
  let hx_inv := hx.map A.toContinuousLinearMap
  refine (isDualBanachFrame_iff_of_bessel hf hx_inv).2 ?_
  ext v
  calc
    (synthesisCLM hx_inv) (analysisCLM hf v)
      = A ((synthesisCLM hx) (analysisCLM hf v)) :=
          DFunLike.congr_fun (synthesisCLM_map hx A.toContinuousLinearMap) (analysisCLM hf v)
    _ = v := toContinuousLinearEquivOfIsUnit_symm_apply hu v

end DualityHierarchy

section DualSpaceEquivalence

variable {𝕜 X X_a : Type*} [RCLike 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup X_a] [NormedSpace 𝕜 X_a] [CompleteSpace X_a]

/-- **Theorem 3.4 (6), explicit operator form**: Over an RCB-space `(X_a, ι)`, if `f` and `x` are
`X_a`-Bessel and `U* ∘ V*` is invertible on `StrongDual 𝕜 X`, then `x` is a dual-space `g`-dual
Banach frame for `f` associated with `(U* ∘ V*)⁻¹`. -/
theorem IsDualSpacePseudoDualBanachFrame.isDualSpaceGDualBanachFrameWith
    {ι : X_a →ₗ[𝕜] (ℕ → 𝕜)} (hRCB : IsRCBSpace ι)
    {x : ℕ → X} {f : ℕ → StrongDual 𝕜 X}
    (hf : IsAnalysisBessel ι f) (hx : IsSynthesisBessel ι x)
    (hu : IsUnit ((ContinuousLinearMap.precomp 𝕜 (analysisCLM hf) :
        StrongDual 𝕜 X_a →L[𝕜] StrongDual 𝕜 X).comp
      (ContinuousLinearMap.precomp 𝕜 (synthesisCLM hx) :
        StrongDual 𝕜 X →L[𝕜] StrongDual 𝕜 X_a))) :
    IsDualSpaceGDualBanachFrameWith ι x f (toContinuousLinearEquivOfIsUnit hu).symm :=
  (isDualSpaceGDualBanachFrameWith_iff_comp_eq_symm_of_isRCBSpace hRCB x f _).2
    ⟨hf, hx, by rw [ContinuousLinearEquiv.symm_symm, coe_toContinuousLinearEquivOfIsUnit]⟩

/-- **Theorem 3.4 (6)**: Over an RCB-space `(X_a, ι)`, a sequence `x` is a `g`-dual Banach frame
for `f` in `StrongDual 𝕜 X` if and only if `x` is a pseudo-dual Banach frame for `f` in
`StrongDual 𝕜 X`. -/
theorem isDualSpaceGDualBanachFrame_iff_isDualSpacePseudoDualBanachFrame
    {ι : X_a →ₗ[𝕜] (ℕ → 𝕜)} (hRCB : IsRCBSpace ι)
    (x : ℕ → X) (f : ℕ → StrongDual 𝕜 X) :
    IsDualSpaceGDualBanachFrame ι x f ↔ IsDualSpacePseudoDualBanachFrame ι x f := by
  rw [isDualSpaceGDualBanachFrame_iff]
  constructor
  · rintro ⟨B, hB⟩
    obtain ⟨hf, hx, hcomp⟩ :=
      (isDualSpaceGDualBanachFrameWith_iff_comp_eq_symm_of_isRCBSpace hRCB x f B).1 hB
    refine (isDualSpacePseudoDualBanachFrame_iff_of_bessel hf hx).2 ?_
    let u : (StrongDual 𝕜 X →L[𝕜] StrongDual 𝕜 X)ˣ :=
      { val := B.symm.toContinuousLinearMap
        inv := B.toContinuousLinearMap
        val_inv := by ext φ; simp
        inv_val := by ext φ; simp }
    exact ⟨u, hcomp.symm⟩
  · rintro h
    obtain ⟨hf, hx, hu⟩ := (isDualSpacePseudoDualBanachFrame_iff ι x f).1 h
    exact ⟨_, IsDualSpacePseudoDualBanachFrame.isDualSpaceGDualBanachFrameWith hRCB hf hx hu⟩

end DualSpaceEquivalence

/-! ### Section 3.2: Perturbation Stability of Banach Frames (Theorem 3.7) -/

section AnalysisPerturbation

variable {𝕜 X X_a : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup X_a] [NormedSpace 𝕜 X_a]

/-- Under a linear-plus-analysis perturbation bound `‖{f_i(x) - g_i(x)}‖ ≤ λ ‖U x‖ + μ ‖x‖` over a
BK-space `(X_a, ι)`, the perturbed sequence `g` satisfies `IsAnalysisBessel ι g`. -/
theorem isAnalysisBessel_of_analysis_perturbation {ι : X_a →ₗ[𝕜] (ℕ → 𝕜)}
    (hBK : SequenceSpace.IsBKSpace ι) {f g : ℕ → StrongDual 𝕜 X} {S_l : X_a →L[𝕜] X}
    (hf : IsBanachFrame ι f S_l) {lam mu : ℝ} (hlam : 0 ≤ lam)
    (hg_diff : ∀ x : X, ∃ d : X_a, ι d = (fun i ↦ f i x - g i x) ∧
      ‖d‖ ≤ lam * ‖banachFrameAnalysisCLM hBK hf x‖ + mu * ‖x‖) :
    IsAnalysisBessel ι g := by
  let U := banachFrameAnalysisCLM hBK hf
  let B' : ℝ := max ((1 + lam) * ‖U‖ + mu) 1
  have hB' : 0 < B' := by positivity
  refine (isAnalysisBessel_iff_exists_bound hBK g).2 ⟨B', hB', fun x ↦ ?_⟩
  obtain ⟨d, hd_eq, hd_norm⟩ := hg_diff x
  refine ⟨U x - d, ?_, ?_⟩
  · rw [map_sub, iota_banachFrameAnalysisCLM, hd_eq]
    ext i
    simp
  · calc
      ‖U x - d‖ ≤ ‖U x‖ + ‖d‖ := norm_sub_le (U x) d
      _ ≤ ‖U‖ * ‖x‖ + (lam * ‖U x‖ + mu * ‖x‖) :=
        add_le_add (U.le_opNorm x) hd_norm
      _ ≤ ‖U‖ * ‖x‖ + (lam * (‖U‖ * ‖x‖) + mu * ‖x‖) := by
        gcongr
        exact U.le_opNorm x
      _ = ((1 + lam) * ‖U‖ + mu) * ‖x‖ := by ring
      _ ≤ B' * ‖x‖ :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg x)

/-- Operator-norm estimate `‖U_g - U‖ ≤ λ ‖U‖ + μ` for the perturbed analysis operator. -/
theorem opNorm_analysisCLM_sub_le_of_analysis_perturbation {ι : X_a →ₗ[𝕜] (ℕ → 𝕜)}
    (hBK : SequenceSpace.IsBKSpace ι) {f g : ℕ → StrongDual 𝕜 X} {S_l : X_a →L[𝕜] X}
    (hf : IsBanachFrame ι f S_l) {lam mu : ℝ} (hlam : 0 ≤ lam) (hmu : 0 ≤ mu)
    (hg_diff : ∀ x : X, ∃ d : X_a, ι d = (fun i ↦ f i x - g i x) ∧
      ‖d‖ ≤ lam * ‖banachFrameAnalysisCLM hBK hf x‖ + mu * ‖x‖)
    (hg : IsAnalysisBessel ι g) :
    ‖analysisCLM hg - banachFrameAnalysisCLM hBK hf‖ ≤
      lam * ‖banachFrameAnalysisCLM hBK hf‖ + mu := by
  let U := banachFrameAnalysisCLM hBK hf
  let E := analysisCLM hg - U
  refine E.opNorm_le_bound (by positivity) fun x ↦ ?_
  obtain ⟨d, hd_eq, hd_norm⟩ := hg_diff x
  have hEx : E x = -d := hBK.injective <| by
    rw [sub_apply, map_sub, map_neg, iota_analysisCLM,
      iota_banachFrameAnalysisCLM, hd_eq]
    ext i
    simp
  calc
    ‖E x‖ = ‖d‖ := by rw [hEx, norm_neg]
    _ ≤ lam * ‖U x‖ + mu * ‖x‖ := hd_norm
    _ ≤ lam * (‖U‖ * ‖x‖) + mu * ‖x‖ := by
      gcongr
      exact U.le_opNorm x
    _ = (lam * ‖U‖ + mu) * ‖x‖ := by ring

/-- When `X` is nontrivial, both explicit frame constants `1 / (2 * ‖S_l‖)` and
`(1 + λ) * ‖U‖ + μ` in Theorem 3.7 are strictly positive. -/
theorem analysis_perturbation_bounds_pos [Nontrivial X] {ι : X_a →ₗ[𝕜] (ℕ → 𝕜)}
    (hBK : SequenceSpace.IsBKSpace ι) {f : ℕ → StrongDual 𝕜 X} {S_l : X_a →L[𝕜] X}
    (hf : IsBanachFrame ι f S_l) {lam mu : ℝ} (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) :
    0 < 1 / (2 * ‖S_l‖) ∧ 0 < (1 + lam) * ‖banachFrameAnalysisCLM hBK hf‖ + mu := by
  have hSl : 0 < ‖S_l‖ := opNorm_reconstruction_pos hBK hf
  have hU_pos : 0 < ‖banachFrameAnalysisCLM hBK hf‖ := by
    by_contra! hU0
    have hU_eq : banachFrameAnalysisCLM hBK hf = 0 :=
      norm_le_zero_iff.1 hU0
    obtain ⟨x, hx⟩ := exists_ne (0 : X)
    have h1 := apply_banachFrameAnalysisCLM hBK hf x
    rw [hU_eq, zero_apply, map_zero] at h1
    exact hx h1.symm
  exact ⟨by positivity, by positivity⟩

/-- **Theorem 3.7 (explicit reconstruction operator and frame bounds)**: If `(f, S_l)` is a Banach
frame for `X` over a BK-space `(X_a, ι)`, `2 (λ ‖U‖ + μ) ‖S_l‖ ≤ 1`, and
`‖{f_i(x) - g_i(x)}‖ ≤ λ ‖U x‖ + μ ‖x‖`, then `I_X + S_l (U_g - U)` is invertible,
`S_g = (I_X + S_l (U_g - U))⁻¹ S_l` satisfies `IsBanachFrame ι g S_g`, and for every `x : X`,
`(1 / (2 * ‖S_l‖)) * ‖x‖ ≤ ‖U_g x‖ ≤ ((1 + λ) * ‖U‖ + μ) * ‖x‖`. -/
theorem isBanachFrame_of_analysis_perturbation [CompleteSpace X] {ι : X_a →ₗ[𝕜] (ℕ → 𝕜)}
    (hBK : SequenceSpace.IsBKSpace ι) {f g : ℕ → StrongDual 𝕜 X} {S_l : X_a →L[𝕜] X}
    (hf : IsBanachFrame ι f S_l) {lam mu : ℝ} (hlam : 0 ≤ lam) (hmu : 0 ≤ mu)
    (hsmall : 2 * (lam * ‖banachFrameAnalysisCLM hBK hf‖ + mu) * ‖S_l‖ ≤ 1)
    (hg_diff : ∀ x : X, ∃ d : X_a, ι d = (fun i ↦ f i x - g i x) ∧
      ‖d‖ ≤ lam * ‖banachFrameAnalysisCLM hBK hf x‖ + mu * ‖x‖) :
    ∃ (hg : IsAnalysisBessel ι g)
      (hu : IsUnit (ContinuousLinearMap.id 𝕜 X +
        S_l.comp (analysisCLM hg - banachFrameAnalysisCLM hBK hf))),
      IsBanachFrame ι g ((toContinuousLinearEquivOfIsUnit hu).symm.toContinuousLinearMap.comp S_l) ∧
        (∀ x : X,
          (1 / (2 * ‖S_l‖)) * ‖x‖ ≤ ‖analysisCLM hg x‖ ∧
            ‖analysisCLM hg x‖ ≤ ((1 + lam) * ‖banachFrameAnalysisCLM hBK hf‖ + mu) * ‖x‖) := by
  let U := banachFrameAnalysisCLM hBK hf
  have hg : IsAnalysisBessel ι g :=
    isAnalysisBessel_of_analysis_perturbation hBK hf hlam hg_diff
  let U_g := analysisCLM hg
  let E := U_g - U
  have hE_norm : ‖E‖ ≤ lam * ‖U‖ + mu :=
    opNorm_analysisCLM_sub_le_of_analysis_perturbation hBK hf hlam hmu hg_diff hg
  have hSE_le : ‖S_l.comp E‖ ≤ 1 / 2 := by
    calc
      ‖S_l.comp E‖ ≤ ‖S_l‖ * ‖E‖ := ContinuousLinearMap.opNorm_comp_le S_l E
      _ ≤ ‖S_l‖ * (lam * ‖U‖ + mu) :=
        mul_le_mul_of_nonneg_left hE_norm (norm_nonneg S_l)
      _ = (lam * ‖U‖ + mu) * ‖S_l‖ := mul_comm _ _
      _ ≤ 1 / 2 := by linarith
  have hSE_lt : ‖-S_l.comp E‖ < 1 := by
    rw [norm_neg]
    linarith
  have hu : IsUnit (ContinuousLinearMap.id 𝕜 X + S_l.comp E) :=
    ⟨Units.oneSub (-S_l.comp E) hSE_lt, by simp [ContinuousLinearMap.one_def, sub_neg_eq_add]⟩
  let S_g : X_a →L[𝕜] X :=
    (toContinuousLinearEquivOfIsUnit hu).symm.toContinuousLinearMap.comp S_l
  have hbounds : ∀ x : X,
      (1 / (2 * ‖S_l‖)) * ‖x‖ ≤ ‖U_g x‖ ∧ ‖U_g x‖ ≤ ((1 + lam) * ‖U‖ + mu) * ‖x‖ := by
    intro x
    have hUg_eq : U_g x = U x + E x := by simp [E]
    have hupper : ‖U_g x‖ ≤ ((1 + lam) * ‖U‖ + mu) * ‖x‖ := by
      calc
        ‖U_g x‖ = ‖U x + E x‖ := by rw [hUg_eq]
        _ ≤ ‖U x‖ + ‖E x‖ := norm_add_le (U x) (E x)
        _ ≤ ‖U‖ * ‖x‖ + ‖E‖ * ‖x‖ := add_le_add (U.le_opNorm x) (E.le_opNorm x)
        _ ≤ ‖U‖ * ‖x‖ + (lam * ‖U‖ + mu) * ‖x‖ := by gcongr
        _ = ((1 + lam) * ‖U‖ + mu) * ‖x‖ := by ring
    have hhalf : (1 / 2 : ℝ) * ‖x‖ ≤ ‖S_l‖ * ‖U_g x‖ := by
      have hx_eq : x = S_l (U_g x) - S_l (E x) := by
        have h1 : U x = U_g x - E x := by simp [E]
        calc
          x = S_l (U x) := (apply_banachFrameAnalysisCLM hBK hf x).symm
          _ = S_l (U_g x - E x) := by rw [h1]
          _ = S_l (U_g x) - S_l (E x) := map_sub S_l (U_g x) (E x)
      have hx_le : ‖x‖ ≤ ‖S_l‖ * ‖U_g x‖ + (1 / 2 : ℝ) * ‖x‖ := by
        calc
          ‖x‖ = ‖S_l (U_g x) - S_l (E x)‖ := by conv_lhs => rw [hx_eq]
          _ ≤ ‖S_l (U_g x)‖ + ‖S_l (E x)‖ := norm_sub_le _ _
          _ ≤ ‖S_l‖ * ‖U_g x‖ + ‖S_l‖ * ‖E x‖ :=
            add_le_add (S_l.le_opNorm (U_g x)) (S_l.le_opNorm (E x))
          _ ≤ ‖S_l‖ * ‖U_g x‖ + ‖S_l‖ * (‖E‖ * ‖x‖) := by
            gcongr
            exact E.le_opNorm x
          _ ≤ ‖S_l‖ * ‖U_g x‖ + ‖S_l‖ * ((lam * ‖U‖ + mu) * ‖x‖) := by gcongr
          _ = ‖S_l‖ * ‖U_g x‖ + ((lam * ‖U‖ + mu) * ‖S_l‖) * ‖x‖ := by ring
          _ ≤ ‖S_l‖ * ‖U_g x‖ + (1 / 2 : ℝ) * ‖x‖ := by gcongr; linarith
      linarith
    have hlower : (1 / (2 * ‖S_l‖)) * ‖x‖ ≤ ‖U_g x‖ := by
      rcases (norm_nonneg S_l).eq_or_lt with hSl0 | hSl_pos
      · simp [← hSl0]
      · rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        linarith
    exact ⟨hlower, hupper⟩
  have h_frame_bounds : ∃ A > (0 : ℝ), ∃ B > (0 : ℝ),
      ∀ x : X, ∀ c : X_a, ι c = (fun i ↦ g i x) → A * ‖x‖ ≤ ‖c‖ ∧ ‖c‖ ≤ B * ‖x‖ := by
    rcases subsingleton_or_nontrivial X with hsub | hnontriv
    · refine ⟨1, zero_lt_one, 1, zero_lt_one, fun x c hc ↦ ?_⟩
      have hx0 : x = 0 := Subsingleton.elim x 0
      have hc0 : c = 0 := hBK.injective (by ext i; simp [hc, hx0])
      simp [hx0, hc0]
    · obtain ⟨hA_pos, hB_pos⟩ := analysis_perturbation_bounds_pos hBK hf hlam hmu
      refine ⟨1 / (2 * ‖S_l‖), hA_pos, (1 + lam) * ‖U‖ + mu, hB_pos, fun x c hc ↦ ?_⟩
      have hc_eq : c = U_g x := hBK.injective (by rw [hc, iota_analysisCLM])
      rw [hc_eq]
      exact hbounds x
  refine ⟨hg, hu, ?_, hbounds⟩
  rw [isBanachFrame_iff]
  refine ⟨fun x ↦ ⟨U_g x, iota_analysisCLM hg x⟩, h_frame_bounds, fun x c hc ↦ ?_⟩
  have hc_eq : c = U_g x := hBK.injective (by rw [hc, iota_analysisCLM])
  have hSl_Ug : S_l (U_g x) = (ContinuousLinearMap.id 𝕜 X + S_l.comp E) x := by
    have hUg_eq : U_g x = U x + E x := by simp [E]
    calc
      S_l (U_g x) = S_l (U x + E x) := by rw [hUg_eq]
      _ = S_l (U x) + S_l (E x) := map_add S_l (U x) (E x)
      _ = x + (S_l.comp E) x := by rw [apply_banachFrameAnalysisCLM]; rfl
      _ = (ContinuousLinearMap.id 𝕜 X + S_l.comp E) x := rfl
  rw [hc_eq]
  simp only [ContinuousLinearMap.comp_apply, hSl_Ug]
  exact toContinuousLinearEquivOfIsUnit_symm_apply hu x

/-- **Theorem 3.7 (existential Banach-frame conclusion)**: Under the small analysis perturbation
assumptions of `isBanachFrame_of_analysis_perturbation`, `g` is a Banach frame for `X` with
respect to `(X_a, ι)`. -/
theorem exists_isBanachFrame_of_analysis_perturbation [CompleteSpace X] {ι : X_a →ₗ[𝕜] (ℕ → 𝕜)}
    (hBK : SequenceSpace.IsBKSpace ι) {f g : ℕ → StrongDual 𝕜 X} {S_l : X_a →L[𝕜] X}
    (hf : IsBanachFrame ι f S_l) {lam mu : ℝ} (hlam : 0 ≤ lam) (hmu : 0 ≤ mu)
    (hsmall : 2 * (lam * ‖banachFrameAnalysisCLM hBK hf‖ + mu) * ‖S_l‖ ≤ 1)
    (hg_diff : ∀ x : X, ∃ d : X_a, ι d = (fun i ↦ f i x - g i x) ∧
      ‖d‖ ≤ lam * ‖banachFrameAnalysisCLM hBK hf x‖ + mu * ‖x‖) :
    ∃ S_g : X_a →L[𝕜] X, IsBanachFrame ι g S_g := by
  obtain ⟨_, _, hframe, _⟩ :=
    isBanachFrame_of_analysis_perturbation hBK hf hlam hmu hsmall hg_diff
  exact ⟨_, hframe⟩

end AnalysisPerturbation

/-! ### Section 3.3: Perturbation Stability of `g`-Dual Banach Frames (Theorem 3.8) -/

section SynthesisPerturbation

variable {𝕜 X X_a : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup X_a] [NormedSpace 𝕜 X_a]

/-- Over a Banach BK-space `(X_a, ι)`, if `x` satisfies `IsSynthesisBessel ι x` and the difference
series `∑ i, c_i (x_i - y_i)` converges for every `c : X_a`, then `y` satisfies
`IsSynthesisBessel ι y` by Banach–Steinhaus. -/
theorem isSynthesisBessel_of_synthesis_perturbation [CompleteSpace X_a]
    {ι : X_a →ₗ[𝕜] (ℕ → 𝕜)} (hBK : SequenceSpace.IsBKSpace ι) {x y : ℕ → X}
    (hx : IsSynthesisBessel ι x)
    (hy_diff : ∀ c : X_a, ∃ w : X,
      Tendsto (fun n ↦ ∑ i ∈ Finset.range n, (ι c i) • (x i - y i)) atTop (𝓝 w)) :
    IsSynthesisBessel ι y := by
  refine (isSynthesisBessel_iff_forall_tendsto hBK y).2 fun c ↦ ?_
  obtain ⟨w, hw⟩ := hy_diff c
  refine ⟨synthesisCLM hx c - w, ?_⟩
  have hsum : (fun n ↦ ∑ i ∈ Finset.range n, (ι c i) • y i) =
      fun n ↦ (∑ i ∈ Finset.range n, (ι c i) • x i) -
        (∑ i ∈ Finset.range n, (ι c i) • (x i - y i)) := by
    ext n
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_sub, sub_sub_cancel]
  rw [hsum]
  exact (tendsto_sum_synthesisCLM hx c).sub hw

/-- Synthesis difference norm estimate `‖V_y c - V_x c‖ ≤ λ ‖V_x c‖ + μ ‖c‖`. -/
theorem synthesisCLM_sub_le_of_synthesis_perturbation {ι : X_a →ₗ[𝕜] (ℕ → 𝕜)}
    {x y : ℕ → X} (hx : IsSynthesisBessel ι x) (hy : IsSynthesisBessel ι y) {lam mu : ℝ}
    (hy_pert : ∀ c : X_a, ∃ w : X,
      Tendsto (fun n ↦ ∑ i ∈ Finset.range n, (ι c i) • (x i - y i)) atTop (𝓝 w) ∧
        ‖w‖ ≤ lam * ‖synthesisCLM hx c‖ + mu * ‖c‖)
    (c : X_a) :
    ‖synthesisCLM hy c - synthesisCLM hx c‖ ≤ lam * ‖synthesisCLM hx c‖ + mu * ‖c‖ := by
  obtain ⟨w, hw, hw_norm⟩ := hy_pert c
  have hsub_tendsto :
      Tendsto (fun n ↦ ∑ i ∈ Finset.range n, (ι c i) • (x i - y i)) atTop
        (𝓝 (synthesisCLM hx c - synthesisCLM hy c)) := by
    have hsum : (fun n ↦ ∑ i ∈ Finset.range n, (ι c i) • (x i - y i)) =
        fun n ↦ (∑ i ∈ Finset.range n, (ι c i) • x i) -
          (∑ i ∈ Finset.range n, (ι c i) • y i) := by
      ext n
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ smul_sub (ι c i) (x i) (y i)
    rw [hsum]
    exact (tendsto_sum_synthesisCLM hx c).sub (tendsto_sum_synthesisCLM hy c)
  have hw_eq : synthesisCLM hx c - synthesisCLM hy c = w :=
    tendsto_nhds_unique hsub_tendsto hw
  rw [← norm_neg, neg_sub, hw_eq]
  exact hw_norm

private theorem isGDualBanachFrameWith_of_synthesis_perturbation_of_norm_lt
    [CompleteSpace X] {ι : X_a →ₗ[𝕜] (ℕ → 𝕜)}
    {f : ℕ → StrongDual 𝕜 X} {x y : ℕ → X} {A : X ≃L[𝕜] X}
    (hg : IsGDualBanachFrameWith ι f x A) (hy : IsSynthesisBessel ι y)
    (hlt : ‖(synthesisCLM hy).comp
      ((analysisCLM hg.isAnalysisBessel).comp A.toContinuousLinearMap) -
      ContinuousLinearMap.id 𝕜 X‖ < 1) :
    ∃ hu : IsUnit ((synthesisCLM hy).comp
      ((analysisCLM hg.isAnalysisBessel).comp A.toContinuousLinearMap)),
      IsGDualBanachFrameWith ι f y ((toContinuousLinearEquivOfIsUnit hu).symm.trans A) := by
  let V_y := synthesisCLM hy
  let U := analysisCLM hg.isAnalysisBessel
  let T := V_y.comp (U.comp A.toContinuousLinearMap)
  have h1T : ‖ContinuousLinearMap.id 𝕜 X - T‖ < 1 := by
    rw [norm_sub_rev]
    exact hlt
  have hu : IsUnit T :=
    ⟨Units.oneSub (ContinuousLinearMap.id 𝕜 X - T) h1T, sub_sub_cancel _ _⟩
  refine ⟨hu, (isGDualBanachFrameWith_iff_of_bessel hg.isAnalysisBessel hy _).2 ?_⟩
  ext v
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.trans_apply, ContinuousLinearMap.id_apply]
  exact apply_toContinuousLinearEquivOfIsUnit_symm hu v

/-- **Theorem 3.8 (sharp perturbation bound)**: Let `f` be a `g`-dual Banach frame for `x` with
operator `A : X ≃L[𝕜] X`, `‖U v‖ ≤ B ‖v‖` (`B > 0`), and suppose `y` satisfies
`‖∑ i, c_i (x_i - y_i)‖ ≤ λ ‖∑ i, c_i x_i‖ + μ ‖c‖` with `λ + μ B ‖A‖ < 1`. Then `y` is
`X_a`-Bessel, `V_y U A` is invertible, and `f` is a `g`-dual Banach frame for `y` associated
with `A_y = A (V_y U A)⁻¹`. -/
theorem isGDualBanachFrameWith_of_synthesis_perturbation_sharp
    [CompleteSpace X] [CompleteSpace X_a] {ι : X_a →ₗ[𝕜] (ℕ → 𝕜)}
    (hBK : SequenceSpace.IsBKSpace ι) {f : ℕ → StrongDual 𝕜 X} {x y : ℕ → X} {A : X ≃L[𝕜] X}
    (hg : IsGDualBanachFrameWith ι f x A) {B lam mu : ℝ} (hB : 0 < B)
    (hU : ∀ v : X, ‖analysisCLM hg.isAnalysisBessel v‖ ≤ B * ‖v‖)
    (hlam : 0 ≤ lam) (hmu : 0 ≤ mu)
    (hsmall : lam + mu * B * ‖(A : X →L[𝕜] X)‖ < 1)
    (hy_pert : ∀ c : X_a, ∃ w : X,
      Tendsto (fun n ↦ ∑ i ∈ Finset.range n, (ι c i) • (x i - y i)) atTop (𝓝 w) ∧
        ‖w‖ ≤ lam * ‖synthesisCLM hg.isSynthesisBessel c‖ + mu * ‖c‖) :
    ∃ (hy : IsSynthesisBessel ι y)
      (hu : IsUnit ((synthesisCLM hy).comp
        ((analysisCLM hg.isAnalysisBessel).comp A.toContinuousLinearMap))),
      IsGDualBanachFrameWith ι f y ((toContinuousLinearEquivOfIsUnit hu).symm.trans A) := by
  have hy : IsSynthesisBessel ι y :=
    isSynthesisBessel_of_synthesis_perturbation hBK hg.isSynthesisBessel
      fun c ↦ ⟨(hy_pert c).choose, (hy_pert c).choose_spec.1⟩
  let V_x := synthesisCLM hg.isSynthesisBessel
  let V_y := synthesisCLM hy
  let U := analysisCLM hg.isAnalysisBessel
  let A_clm : X →L[𝕜] X := A.toContinuousLinearMap
  have hVUA : V_x.comp (U.comp A_clm) = ContinuousLinearMap.id 𝕜 X :=
    (isGDualBanachFrameWith_iff_of_bessel hg.isAnalysisBessel hg.isSynthesisBessel A).1 hg
  let D : X →L[𝕜] X := V_y.comp (U.comp A_clm) - ContinuousLinearMap.id 𝕜 X
  have hD_norm : ‖D‖ ≤ lam + mu * B * ‖A_clm‖ := by
    refine D.opNorm_le_bound (by positivity) fun v ↦ ?_
    have hv_id : V_x (U (A v)) = v := DFunLike.congr_fun hVUA v
    have hDv : D v = V_y (U (A v)) - V_x (U (A v)) := by
      simp [D, A_clm, hv_id]
    calc
      ‖D v‖ = ‖V_y (U (A v)) - V_x (U (A v))‖ := by rw [hDv]
      _ ≤ lam * ‖V_x (U (A v))‖ + mu * ‖U (A v)‖ :=
        synthesisCLM_sub_le_of_synthesis_perturbation hg.isSynthesisBessel hy hy_pert (U (A v))
      _ = lam * ‖v‖ + mu * ‖U (A v)‖ := by rw [hv_id]
      _ ≤ lam * ‖v‖ + mu * (B * ‖A v‖) := by gcongr; exact hU (A v)
      _ ≤ lam * ‖v‖ + mu * (B * (‖A_clm‖ * ‖v‖)) := by
        gcongr
        exact A_clm.le_opNorm v
      _ = (lam + mu * B * ‖A_clm‖) * ‖v‖ := by ring
  obtain ⟨hu, hframe⟩ :=
    isGDualBanachFrameWith_of_synthesis_perturbation_of_norm_lt hg hy (hD_norm.trans_lt hsmall)
  exact ⟨hy, hu, hframe⟩

/-- **Theorem 3.8 (source proof's bound `(λ B + μ) B ‖A‖ < 1`)**: Corollary under the
common upper bound `‖V_x c‖ ≤ B ‖c‖` and `‖U v‖ ≤ B ‖v‖` used in the source proof. -/
theorem isGDualBanachFrameWith_of_synthesis_perturbation_proof_bound
    [CompleteSpace X] [CompleteSpace X_a] {ι : X_a →ₗ[𝕜] (ℕ → 𝕜)}
    (hBK : SequenceSpace.IsBKSpace ι) {f : ℕ → StrongDual 𝕜 X} {x y : ℕ → X} {A : X ≃L[𝕜] X}
    (hg : IsGDualBanachFrameWith ι f x A) {B lam mu : ℝ} (hB : 0 < B)
    (hV : ∀ c : X_a, ‖synthesisCLM hg.isSynthesisBessel c‖ ≤ B * ‖c‖)
    (hU : ∀ v : X, ‖analysisCLM hg.isAnalysisBessel v‖ ≤ B * ‖v‖)
    (hlam : 0 ≤ lam) (hmu : 0 ≤ mu)
    (hsmall : (lam * B + mu) * B * ‖(A : X →L[𝕜] X)‖ < 1)
    (hy_pert : ∀ c : X_a, ∃ w : X,
      Tendsto (fun n ↦ ∑ i ∈ Finset.range n, (ι c i) • (x i - y i)) atTop (𝓝 w) ∧
        ‖w‖ ≤ lam * ‖synthesisCLM hg.isSynthesisBessel c‖ + mu * ‖c‖) :
    ∃ (hy : IsSynthesisBessel ι y)
      (hu : IsUnit ((synthesisCLM hy).comp
        ((analysisCLM hg.isAnalysisBessel).comp A.toContinuousLinearMap))),
      IsGDualBanachFrameWith ι f y ((toContinuousLinearEquivOfIsUnit hu).symm.trans A) := by
  have hy : IsSynthesisBessel ι y :=
    isSynthesisBessel_of_synthesis_perturbation hBK hg.isSynthesisBessel
      fun c ↦ ⟨(hy_pert c).choose, (hy_pert c).choose_spec.1⟩
  let V_x := synthesisCLM hg.isSynthesisBessel
  let V_y := synthesisCLM hy
  let U := analysisCLM hg.isAnalysisBessel
  let A_clm : X →L[𝕜] X := A.toContinuousLinearMap
  have hVUA : V_x.comp (U.comp A_clm) = ContinuousLinearMap.id 𝕜 X :=
    (isGDualBanachFrameWith_iff_of_bessel hg.isAnalysisBessel hg.isSynthesisBessel A).1 hg
  let D : X →L[𝕜] X := V_y.comp (U.comp A_clm) - ContinuousLinearMap.id 𝕜 X
  have hD_norm : ‖D‖ ≤ (lam * B + mu) * B * ‖A_clm‖ := by
    refine D.opNorm_le_bound (by positivity) fun v ↦ ?_
    have hv_id : V_x (U (A v)) = v := DFunLike.congr_fun hVUA v
    have hDv : D v = V_y (U (A v)) - V_x (U (A v)) := by
      simp [D, A_clm, hv_id]
    calc
      ‖D v‖ = ‖V_y (U (A v)) - V_x (U (A v))‖ := by rw [hDv]
      _ ≤ lam * ‖V_x (U (A v))‖ + mu * ‖U (A v)‖ :=
        synthesisCLM_sub_le_of_synthesis_perturbation hg.isSynthesisBessel hy hy_pert (U (A v))
      _ ≤ lam * (B * ‖U (A v)‖) + mu * ‖U (A v)‖ := by gcongr; exact hV (U (A v))
      _ = (lam * B + mu) * ‖U (A v)‖ := by ring
      _ ≤ (lam * B + mu) * (B * ‖A v‖) := by gcongr; exact hU (A v)
      _ ≤ (lam * B + mu) * (B * (‖A_clm‖ * ‖v‖)) := by
        gcongr
        exact A_clm.le_opNorm v
      _ = (lam * B + mu) * B * ‖A_clm‖ * ‖v‖ := by ring
  obtain ⟨hu, hframe⟩ :=
    isGDualBanachFrameWith_of_synthesis_perturbation_of_norm_lt hg hy (hD_norm.trans_lt hsmall)
  exact ⟨hy, hu, hframe⟩

/-- **Theorem 3.8 (existential `g`-dual conclusion under sharp bound)**: Under the sharp
perturbation bound `λ + μ B ‖A‖ < 1`, `f` is a `g`-dual Banach frame for `y`. -/
theorem isGDualBanachFrame_of_synthesis_perturbation_sharp
    [CompleteSpace X] [CompleteSpace X_a] {ι : X_a →ₗ[𝕜] (ℕ → 𝕜)}
    (hBK : SequenceSpace.IsBKSpace ι) {f : ℕ → StrongDual 𝕜 X} {x y : ℕ → X} {A : X ≃L[𝕜] X}
    (hg : IsGDualBanachFrameWith ι f x A) {B lam mu : ℝ} (hB : 0 < B)
    (hU : ∀ v : X, ‖analysisCLM hg.isAnalysisBessel v‖ ≤ B * ‖v‖)
    (hlam : 0 ≤ lam) (hmu : 0 ≤ mu)
    (hsmall : lam + mu * B * ‖(A : X →L[𝕜] X)‖ < 1)
    (hy_pert : ∀ c : X_a, ∃ w : X,
      Tendsto (fun n ↦ ∑ i ∈ Finset.range n, (ι c i) • (x i - y i)) atTop (𝓝 w) ∧
        ‖w‖ ≤ lam * ‖synthesisCLM hg.isSynthesisBessel c‖ + mu * ‖c‖) :
    IsGDualBanachFrame ι f y := by
  obtain ⟨_, _, hframe⟩ :=
    isGDualBanachFrameWith_of_synthesis_perturbation_sharp
      hBK hg hB hU hlam hmu hsmall hy_pert
  exact hframe.isGDualBanachFrame

/-- **Theorem 3.8 (existential `g`-dual conclusion under proof's bound)**: Under the source
proof's bound `(λ B + μ) B ‖A‖ < 1`, `f` is a `g`-dual Banach frame for `y`. -/
theorem isGDualBanachFrame_of_synthesis_perturbation_proof_bound
    [CompleteSpace X] [CompleteSpace X_a] {ι : X_a →ₗ[𝕜] (ℕ → 𝕜)}
    (hBK : SequenceSpace.IsBKSpace ι) {f : ℕ → StrongDual 𝕜 X} {x y : ℕ → X} {A : X ≃L[𝕜] X}
    (hg : IsGDualBanachFrameWith ι f x A) {B lam mu : ℝ} (hB : 0 < B)
    (hV : ∀ c : X_a, ‖synthesisCLM hg.isSynthesisBessel c‖ ≤ B * ‖c‖)
    (hU : ∀ v : X, ‖analysisCLM hg.isAnalysisBessel v‖ ≤ B * ‖v‖)
    (hlam : 0 ≤ lam) (hmu : 0 ≤ mu)
    (hsmall : (lam * B + mu) * B * ‖(A : X →L[𝕜] X)‖ < 1)
    (hy_pert : ∀ c : X_a, ∃ w : X,
      Tendsto (fun n ↦ ∑ i ∈ Finset.range n, (ι c i) • (x i - y i)) atTop (𝓝 w) ∧
        ‖w‖ ≤ lam * ‖synthesisCLM hg.isSynthesisBessel c‖ + mu * ‖c‖) :
    IsGDualBanachFrame ι f y := by
  obtain ⟨_, _, hframe⟩ :=
    isGDualBanachFrameWith_of_synthesis_perturbation_proof_bound
      hBK hg hB hV hU hlam hmu hsmall hy_pert
  exact hframe.isGDualBanachFrame

end SynthesisPerturbation

end Papers.arxiv_2609_28803
