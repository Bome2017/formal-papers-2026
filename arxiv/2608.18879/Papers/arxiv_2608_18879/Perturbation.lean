module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Jahangir Cheshmavar,
"Adaptive resolution frames: A multilevel framework in Hilbert spaces",
arXiv:2608.18879 (v1), https://arxiv.org/abs/2608.18879.
Original paper copyright (c) 2026 Jahangir Cheshmavar, licensed under Creative Commons
Attribution 4.0 International (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See Papers/arxiv_2608_18879/README.md.
-/

public import Papers.arxiv_2608_18879.Operators

import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Perturbation Stability and Neumann-Series Reconstruction for `AR`-Frames

Vector-wise and operator-norm perturbation stability of adaptive resolution frames (`AR`-frames)
and operator-norm Neumann-series representation of perturbed canonical reconstruction operators,
inside `namespace Papers.«arxiv-2608.18879»`.

## Main declarations

- **Vector perturbation stability**:
  `Papers.«arxiv-2608.18879».isWeightedBessel_of_iterated_norm_sub_sq_le`,
  `Papers.«arxiv-2608.18879».norm_arAnalysisCLM_sub_le_of_iterated_norm_sub_sq_le`,
  `Papers.«arxiv-2608.18879».isARFrameWithBounds_of_iterated_norm_sub_sq_le`.
- **Operator perturbation stability and Neumann reconstruction**:
  `Papers.«arxiv-2608.18879».isARFrameWithBounds_of_norm_arAnalysisCLM_sub_lt`,
  `Papers.«arxiv-2608.18879».norm_arAnalysisCLM_sub_lt_sqrt`,
  `Papers.«arxiv-2608.18879».arFrameCLM_sub_eq`,
  `Papers.«arxiv-2608.18879».norm_arFrameEquiv_symm_comp_delta_le`,
  `Papers.«arxiv-2608.18879».norm_arFrameEquiv_symm_comp_delta_lt_one`,
  `Papers.«arxiv-2608.18879».arCanonicalReconstruct_eq`,
  `Papers.«arxiv-2608.18879».hasSum_arCanonicalReconstruct_neumann`,
  `Papers.«arxiv-2608.18879».hasSum_arCanonicalReconstruct_neumann_of_isARFrame`.

## Source correspondence

Corresponds to Propositions 2.5 and 2.6 (`\label{Prop.2}` and `\label{Prop.3}`,
lines 670--883) of `AR-Frames.tex` (`arXiv:2608.18879v1`):
- Proposition 2.5 (`\label{Prop.2}`, lines 673--756):
  `isARFrameWithBounds_of_iterated_norm_sub_sq_le`, with `0 ≤ δ < √A` generalizing `0 < δ < √A`.
- Proposition 2.6(i) (`\label{Prop.3}`, lines 762--811):
  `isARFrameWithBounds_of_norm_arAnalysisCLM_sub_lt`.
- Proposition 2.6(ii) (`\label{Prop.3}`, lines 779--883):
  `norm_arFrameEquiv_symm_comp_delta_le`, `norm_arFrameEquiv_symm_comp_delta_lt_one`,
  `hasSum_arCanonicalReconstruct_neumann`, `hasSum_arCanonicalReconstruct_neumann_of_isARFrame`.
-/

public noncomputable section

namespace Papers.arxiv_2608_18879

open Function Filter Set Topology ContinuousLinearMap InnerProductSpace
open scoped InnerProductSpace ENNReal NNReal lp

section PerturbationStability

variable {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  {f g : ι → H} {w : ι → ℝ} {I_part : ℕ → Set ι} {A B : ℝ}

/-- If `f` is an `(A, B)`-`AR`-frame, `g` is weighted Bessel with the same weights, and
`‖T₁ - T₂‖ < √A`, then `(g, w, I_part)` is an `AR`-frame with bounds
`(√A - ‖T₁ - T₂‖) ^ 2` and `(√B + ‖T₁ - T₂‖) ^ 2`. -/
theorem isARFrameWithBounds_of_norm_arAnalysisCLM_sub_lt
    (hf : IsARFrameWithBounds 𝕜 f w I_part A B) (hg : IsWeightedBessel 𝕜 g w)
    (hE : ‖arAnalysisCLM hf.isWeightedBessel - arAnalysisCLM hg‖ < Real.sqrt A) :
    IsARFrameWithBounds 𝕜 g w I_part
      ((Real.sqrt A - ‖arAnalysisCLM hf.isWeightedBessel - arAnalysisCLM hg‖) ^ 2)
      ((Real.sqrt B + ‖arAnalysisCLM hf.isWeightedBessel - arAnalysisCLM hg‖) ^ 2) := by
  let T₁ := arAnalysisCLM hf.isWeightedBessel
  let T₂ := arAnalysisCLM hg
  let E := T₁ - T₂
  have hlow_pos : 0 < Real.sqrt A - ‖E‖ := sub_pos.mpr hE
  have hup_pos : 0 < Real.sqrt B + ‖E‖ :=
    add_pos_of_pos_of_nonneg (Real.sqrt_pos.mpr hf.upper_pos) (norm_nonneg E)
  refine isARFrameWithBounds_iff.mpr ⟨hg.pos_weight, hf.isIndexPartition, sq_pos_of_pos hlow_pos,
    sq_pos_of_pos hup_pos, fun x ↦ ?_⟩
  have hsum : Summable (fun i : ι ↦ w i * ‖⟪g i, x⟫_𝕜‖ ^ 2) := hg.summable x
  have hiter := (hf.isIndexPartition.summable_iff_iterated
    (fun i ↦ mul_nonneg (hg.pos_weight i).le (sq_nonneg _))).mp hsum
  have hnorm_low : (Real.sqrt A - ‖E‖) * ‖x‖ ≤ ‖T₂ x‖ := by
    have hsub : T₂ x = T₁ x - E x := by simp [E]
    have htri : ‖T₁ x‖ - ‖E x‖ ≤ ‖T₂ x‖ := by
      rw [hsub]
      exact norm_sub_norm_le (T₁ x) (E x)
    have hT₁ := sqrt_mul_norm_le_norm_arAnalysisCLM hf x
    have hEx : ‖E x‖ ≤ ‖E‖ * ‖x‖ := E.le_opNorm x
    linarith
  have hnorm_up : ‖T₂ x‖ ≤ (Real.sqrt B + ‖E‖) * ‖x‖ := by
    have hsub : T₂ x = T₁ x - E x := by simp [E]
    have htri : ‖T₂ x‖ ≤ ‖T₁ x‖ + ‖E x‖ := by
      rw [hsub]
      exact norm_sub_le (T₁ x) (E x)
    have hT₁ : ‖T₁ x‖ ≤ Real.sqrt B * ‖x‖ :=
      T₁.le_of_opNorm_le (norm_arAnalysisCLM_le hf.isWeightedBesselWithBound) x
    have hEx : ‖E x‖ ≤ ‖E‖ * ‖x‖ := E.le_opNorm x
    linarith
  have hsq_low : (Real.sqrt A - ‖E‖) ^ 2 * ‖x‖ ^ 2 ≤ ‖T₂ x‖ ^ 2 := by
    simpa only [mul_pow] using pow_le_pow_left₀ (mul_nonneg hlow_pos.le (norm_nonneg x)) hnorm_low 2
  have hsq_up : ‖T₂ x‖ ^ 2 ≤ (Real.sqrt B + ‖E‖) ^ 2 * ‖x‖ ^ 2 := by
    simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg (T₂ x)) hnorm_up 2
  rw [hf.isIndexPartition.tsum_eq_iterated hsum, ← norm_arAnalysisCLM_apply_sq hg x]
  exact ⟨hiter.1, hiter.2, hsq_low, hsq_up⟩

private lemma isWeightedBesselWithBound_sub_of_iterated (hI : IsIndexPartition I_part)
    (hw : ∀ i, 0 < w i) {δ : ℝ}
    (hs_lvl : ∀ k : ℕ, Summable (fun i : ↥(I_part k) ↦ w i * ‖f i - g i‖ ^ 2))
    (hs_tot : Summable (fun k : ℕ ↦ ∑' i : ↥(I_part k), w i * ‖f i - g i‖ ^ 2))
    (hδ_le : (∑' k : ℕ, ∑' i : ↥(I_part k), w i * ‖f i - g i‖ ^ 2) ≤ δ ^ 2) :
    IsWeightedBesselWithBound 𝕜 (fun i ↦ f i - g i) w (δ ^ 2) := by
  have hs_all : Summable (fun i : ι ↦ w i * ‖f i - g i‖ ^ 2) :=
    (hI.summable_iff_iterated (fun i ↦ mul_nonneg (hw i).le (sq_nonneg _))).mpr
      ⟨hs_lvl, hs_tot⟩
  have htsum_all : (∑' i : ι, w i * ‖f i - g i‖ ^ 2) ≤ δ ^ 2 := by
    rw [← hI.tsum_eq_iterated hs_all]
    exact hδ_le
  refine isWeightedBesselWithBound_iff.mpr ⟨hw, sq_nonneg δ, fun x ↦ ?_⟩
  have hpt : ∀ i : ι, w i * ‖⟪f i - g i, x⟫_𝕜‖ ^ 2 ≤ (w i * ‖f i - g i‖ ^ 2) * ‖x‖ ^ 2 := by
    intro i
    have hcs : ‖⟪f i - g i, x⟫_𝕜‖ ^ 2 ≤ ‖f i - g i‖ ^ 2 * ‖x‖ ^ 2 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm (f i - g i) x) 2
    calc w i * ‖⟪f i - g i, x⟫_𝕜‖ ^ 2
        ≤ w i * (‖f i - g i‖ ^ 2 * ‖x‖ ^ 2) := mul_le_mul_of_nonneg_left hcs (hw i).le
      _ = (w i * ‖f i - g i‖ ^ 2) * ‖x‖ ^ 2 := by ring
  have hsum_x : Summable (fun i : ι ↦ w i * ‖⟪f i - g i, x⟫_𝕜‖ ^ 2) :=
    Summable.of_nonneg_of_le (fun i ↦ mul_nonneg (hw i).le (sq_nonneg _)) hpt
      (hs_all.mul_right (‖x‖ ^ 2))
  have htsum_x : (∑' i : ι, w i * ‖⟪f i - g i, x⟫_𝕜‖ ^ 2) ≤ δ ^ 2 * ‖x‖ ^ 2 := by
    calc (∑' i : ι, w i * ‖⟪f i - g i, x⟫_𝕜‖ ^ 2)
        ≤ ∑' i : ι, (w i * ‖f i - g i‖ ^ 2) * ‖x‖ ^ 2 :=
          hsum_x.tsum_le_tsum hpt (hs_all.mul_right (‖x‖ ^ 2))
      _ = (∑' i : ι, w i * ‖f i - g i‖ ^ 2) * ‖x‖ ^ 2 := tsum_mul_right
      _ ≤ δ ^ 2 * ‖x‖ ^ 2 := mul_le_mul_of_nonneg_right htsum_all (sq_nonneg _)
  exact ⟨hsum_x, htsum_x⟩

/-- If `(f, w, I_part)` is an `(A, B)`-`AR`-frame and the iterated weighted perturbation energy
`∑' k, ∑' i : I_part k, w i * ‖f i - g i‖ ^ 2` is bounded by `δ ^ 2`, then `g` is weighted
Bessel with the same weights `w`. -/
theorem isWeightedBessel_of_iterated_norm_sub_sq_le
    (hf : IsARFrameWithBounds 𝕜 f w I_part A B) {δ : ℝ}
    (hs_lvl : ∀ k : ℕ, Summable (fun i : ↥(I_part k) ↦ w i * ‖f i - g i‖ ^ 2))
    (hs_tot : Summable (fun k : ℕ ↦ ∑' i : ↥(I_part k), w i * ‖f i - g i‖ ^ 2))
    (hδ_le : (∑' k : ℕ, ∑' i : ↥(I_part k), w i * ‖f i - g i‖ ^ 2) ≤ δ ^ 2) :
    IsWeightedBessel 𝕜 g w := by
  have hdiff : IsWeightedBesselWithBound 𝕜 (fun i ↦ f i - g i) w (δ ^ 2) :=
    isWeightedBesselWithBound_sub_of_iterated hf.isIndexPartition hf.pos_weight
      hs_lvl hs_tot hδ_le
  have hB0 : 0 ≤ 2 * B + 2 * δ ^ 2 := by have := hf.upper_pos; positivity
  refine (isWeightedBessel_iff (𝕜 := 𝕜)).mpr ⟨2 * B + 2 * δ ^ 2, isWeightedBesselWithBound_iff.mpr
    ⟨hf.pos_weight, hB0, fun x ↦ ?_⟩⟩
  have hpt : ∀ i : ι, w i * ‖⟪g i, x⟫_𝕜‖ ^ 2 ≤
      2 * (w i * ‖⟪f i, x⟫_𝕜‖ ^ 2) + 2 * (w i * ‖⟪f i - g i, x⟫_𝕜‖ ^ 2) := by
    intro i
    have htri : ‖⟪g i, x⟫_𝕜‖ ≤ ‖⟪f i, x⟫_𝕜‖ + ‖⟪f i - g i, x⟫_𝕜‖ := by
      have heq : ⟪g i, x⟫_𝕜 = ⟪f i, x⟫_𝕜 - ⟪f i - g i, x⟫_𝕜 := by
        rw [inner_sub_left, sub_sub_cancel]
      rw [heq]
      exact norm_sub_le _ _
    have hsq : ‖⟪g i, x⟫_𝕜‖ ^ 2 ≤ 2 * ‖⟪f i, x⟫_𝕜‖ ^ 2 + 2 * ‖⟪f i - g i, x⟫_𝕜‖ ^ 2 := by
      nlinarith [norm_nonneg ⟪g i, x⟫_𝕜, norm_nonneg ⟪f i, x⟫_𝕜, norm_nonneg ⟪f i - g i, x⟫_𝕜,
        sq_nonneg (‖⟪f i, x⟫_𝕜‖ - ‖⟪f i - g i, x⟫_𝕜‖)]
    calc w i * ‖⟪g i, x⟫_𝕜‖ ^ 2
        ≤ w i * (2 * ‖⟪f i, x⟫_𝕜‖ ^ 2 + 2 * ‖⟪f i - g i, x⟫_𝕜‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hsq (hf.pos_weight i).le
      _ = 2 * (w i * ‖⟪f i, x⟫_𝕜‖ ^ 2) + 2 * (w i * ‖⟪f i - g i, x⟫_𝕜‖ ^ 2) := by ring
  have hrhs : Summable (fun i : ι ↦
      2 * (w i * ‖⟪f i, x⟫_𝕜‖ ^ 2) + 2 * (w i * ‖⟪f i - g i, x⟫_𝕜‖ ^ 2)) :=
    ((hf.summable_total x).mul_left 2).add ((hdiff.summable x).mul_left 2)
  have hsum : Summable (fun i : ι ↦ w i * ‖⟪g i, x⟫_𝕜‖ ^ 2) :=
    Summable.of_nonneg_of_le (fun i ↦ mul_nonneg (hf.pos_weight i).le (sq_nonneg _)) hpt hrhs
  have hle : (∑' i : ι, w i * ‖⟪g i, x⟫_𝕜‖ ^ 2) ≤ (2 * B + 2 * δ ^ 2) * ‖x‖ ^ 2 := by
    calc (∑' i : ι, w i * ‖⟪g i, x⟫_𝕜‖ ^ 2)
        ≤ ∑' i : ι, (2 * (w i * ‖⟪f i, x⟫_𝕜‖ ^ 2) + 2 * (w i * ‖⟪f i - g i, x⟫_𝕜‖ ^ 2)) :=
          hsum.tsum_le_tsum hpt hrhs
      _ = 2 * (∑' i : ι, w i * ‖⟪f i, x⟫_𝕜‖ ^ 2) +
            2 * (∑' i : ι, w i * ‖⟪f i - g i, x⟫_𝕜‖ ^ 2) := by
          rw [Summable.tsum_add ((hf.summable_total x).mul_left 2)
            ((hdiff.summable x).mul_left 2), tsum_mul_left, tsum_mul_left]
      _ ≤ 2 * (B * ‖x‖ ^ 2) + 2 * (δ ^ 2 * ‖x‖ ^ 2) :=
          add_le_add (mul_le_mul_of_nonneg_left (hf.tsum_le_upper x) (by norm_num))
            (mul_le_mul_of_nonneg_left (hdiff.tsum_le x) (by norm_num))
      _ = (2 * B + 2 * δ ^ 2) * ‖x‖ ^ 2 := by ring
  exact ⟨hsum, hle⟩

/-- Under an iterated weighted perturbation bound `δ ^ 2`, the weighted analysis operators satisfy
`‖arAnalysisCLM hf.isWeightedBessel - arAnalysisCLM hg‖ ≤ δ`. -/
theorem norm_arAnalysisCLM_sub_le_of_iterated_norm_sub_sq_le
    (hf : IsARFrameWithBounds 𝕜 f w I_part A B) {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hs_lvl : ∀ k : ℕ, Summable (fun i : ↥(I_part k) ↦ w i * ‖f i - g i‖ ^ 2))
    (hs_tot : Summable (fun k : ℕ ↦ ∑' i : ↥(I_part k), w i * ‖f i - g i‖ ^ 2))
    (hδ_le : (∑' k : ℕ, ∑' i : ↥(I_part k), w i * ‖f i - g i‖ ^ 2) ≤ δ ^ 2)
    (hg : IsWeightedBessel 𝕜 g w) :
    ‖arAnalysisCLM hf.isWeightedBessel - arAnalysisCLM hg‖ ≤ δ := by
  have hdiff : IsWeightedBesselWithBound 𝕜 (fun i ↦ f i - g i) w (δ ^ 2) :=
    isWeightedBesselWithBound_sub_of_iterated hf.isIndexPartition hf.pos_weight
      hs_lvl hs_tot hδ_le
  have heq : arAnalysisCLM hf.isWeightedBessel - arAnalysisCLM hg =
      arAnalysisCLM hdiff.isWeightedBessel := by
    ext x i
    rw [sub_apply, lp.coeFn_sub, Pi.sub_apply, arAnalysisCLM_apply, arAnalysisCLM_apply,
      arAnalysisCLM_apply, inner_sub_left, mul_sub]
  rw [heq]
  exact (norm_arAnalysisCLM_le hdiff).trans_eq (Real.sqrt_sq hδ0)

/-- Perturbing an `(A, B)`-`AR`-frame `(f, w, I_part)` by `{g_i}` with total weighted squared
distance `≤ δ ^ 2` (`0 ≤ δ < √A`) yields an `AR`-frame `(g, w, I_part)` with bounds
`(√A - δ) ^ 2` and `(√B + δ) ^ 2`. -/
theorem isARFrameWithBounds_of_iterated_norm_sub_sq_le
    (hf : IsARFrameWithBounds 𝕜 f w I_part A B) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ < Real.sqrt A)
    (hs_lvl : ∀ k : ℕ, Summable (fun i : ↥(I_part k) ↦ w i * ‖f i - g i‖ ^ 2))
    (hs_tot : Summable (fun k : ℕ ↦ ∑' i : ↥(I_part k), w i * ‖f i - g i‖ ^ 2))
    (hδ_le : (∑' k : ℕ, ∑' i : ↥(I_part k), w i * ‖f i - g i‖ ^ 2) ≤ δ ^ 2) :
    IsARFrameWithBounds 𝕜 g w I_part ((Real.sqrt A - δ) ^ 2) ((Real.sqrt B + δ) ^ 2) := by
  have hg := isWeightedBessel_of_iterated_norm_sub_sq_le hf hs_lvl hs_tot hδ_le
  have hE_le : ‖arAnalysisCLM hf.isWeightedBessel - arAnalysisCLM hg‖ ≤ δ :=
    norm_arAnalysisCLM_sub_le_of_iterated_norm_sub_sq_le hf hδ0 hs_lvl hs_tot hδ_le hg
  have hg_raw := isARFrameWithBounds_of_norm_arAnalysisCLM_sub_lt hf hg (hE_le.trans_lt hδ)
  have hlow_le : (Real.sqrt A - δ) ^ 2 ≤
      (Real.sqrt A - ‖arAnalysisCLM hf.isWeightedBessel - arAnalysisCLM hg‖) ^ 2 :=
    pow_le_pow_left₀ (sub_nonneg.mpr hδ.le) (sub_le_sub_left hE_le _) 2
  have hup_le : (Real.sqrt B + ‖arAnalysisCLM hf.isWeightedBessel - arAnalysisCLM hg‖) ^ 2 ≤
      (Real.sqrt B + δ) ^ 2 :=
    pow_le_pow_left₀ (add_nonneg (Real.sqrt_nonneg B) (norm_nonneg _))
      (add_le_add_right hE_le _) 2
  refine isARFrameWithBounds_iff.mpr ⟨hg_raw.pos_weight, hg_raw.isIndexPartition,
    sq_pos_of_pos (sub_pos.mpr hδ),
    sq_pos_of_pos (add_pos_of_pos_of_nonneg (Real.sqrt_pos.mpr hf.upper_pos) hδ0), fun x ↦ ?_⟩
  have hx := (isARFrameWithBounds_iff.mp hg_raw).2.2.2.2 x
  exact ⟨hx.1, hx.2.1,
    (mul_le_mul_of_nonneg_right hlow_le (sq_nonneg _)).trans hx.2.2.1,
    hx.2.2.2.trans (mul_le_mul_of_nonneg_right hup_le (sq_nonneg _))⟩

/-- The smallness condition `‖E‖ < √(B + A) - √B` implies `‖E‖ < √A`. -/
theorem norm_arAnalysisCLM_sub_lt_sqrt (hf : IsARFrameWithBounds 𝕜 f w I_part A B)
    (hg : IsWeightedBessel 𝕜 g w)
    (hE2 : ‖arAnalysisCLM hf.isWeightedBessel - arAnalysisCLM hg‖ <
      Real.sqrt (B + A) - Real.sqrt B) :
    ‖arAnalysisCLM hf.isWeightedBessel - arAnalysisCLM hg‖ < Real.sqrt A := by
  have hlt : Real.sqrt (B + A) < Real.sqrt B + Real.sqrt A := by
    rw [Real.sqrt_lt' (add_pos (Real.sqrt_pos.mpr hf.upper_pos) (Real.sqrt_pos.mpr hf.lower_pos))]
    have hprod : 0 < Real.sqrt B * Real.sqrt A :=
      mul_pos (Real.sqrt_pos.mpr hf.upper_pos) (Real.sqrt_pos.mpr hf.lower_pos)
    nlinarith [Real.sq_sqrt hf.upper_pos.le, Real.sq_sqrt hf.lower_pos.le]
  linarith

section CompletePerturbation

variable [CompleteSpace H]

/-- Perturbation identity `S_g - S_f = -(T₁^* ∘L E) - (E^* ∘L T₁) + E^* ∘L E` where
`E = T₁ - T₂`. -/
theorem arFrameCLM_sub_eq (hf : IsWeightedBessel 𝕜 f w) (hg : IsWeightedBessel 𝕜 g w) :
    let T₁ := arAnalysisCLM hf
    let E := T₁ - arAnalysisCLM hg
    arFrameCLM hg - arFrameCLM hf =
      -(T₁.adjoint.comp E) - E.adjoint.comp T₁ + E.adjoint.comp E := by
  intro T₁ E
  have hT₂ : arAnalysisCLM hg = T₁ - E := by simp [E]
  ext x
  rw [arFrameCLM_def, arFrameCLM_def, hT₂]
  simp only [sub_apply, add_apply, neg_apply, ContinuousLinearMap.comp_apply, map_sub]
  abel

/-- Operator-norm bound `‖S_f⁻¹ ∘L (S_g - S_f)‖ ≤ (2 √B / A) ‖E‖ + (1 / A) ‖E‖ ^ 2`. -/
theorem norm_arFrameEquiv_symm_comp_delta_le (hf : IsARFrameWithBounds 𝕜 f w I_part A B)
    (hg : IsWeightedBessel 𝕜 g w) :
    let T₁ := arAnalysisCLM hf.isWeightedBessel
    let E := T₁ - arAnalysisCLM hg
    ‖((arFrameEquiv hf).symm : H →L[𝕜] H) ∘L (arFrameCLM hg - arFrameCLM hf.isWeightedBessel)‖ ≤
      2 * Real.sqrt B / A * ‖E‖ + 1 / A * ‖E‖ ^ 2 := by
  intro T₁ E
  let Sinv : H →L[𝕜] H := (arFrameEquiv hf).symm
  have hSinv : ‖Sinv‖ ≤ A⁻¹ := norm_arFrameEquiv_symm_le hf
  have hT₁ : ‖T₁‖ ≤ Real.sqrt B := norm_arAnalysisCLM_le hf.isWeightedBesselWithBound
  have hT₁adj : ‖T₁.adjoint‖ ≤ Real.sqrt B :=
    (ContinuousLinearMap.adjoint.norm_map T₁).trans_le hT₁
  have hEadj : ‖E.adjoint‖ = ‖E‖ := ContinuousLinearMap.adjoint.norm_map E
  rw [arFrameCLM_sub_eq hf.isWeightedBessel hg, ContinuousLinearMap.comp_add,
    ContinuousLinearMap.comp_sub, ContinuousLinearMap.comp_neg]
  calc ‖-(Sinv ∘L (T₁.adjoint ∘L E)) - Sinv ∘L (E.adjoint ∘L T₁) + Sinv ∘L (E.adjoint ∘L E)‖
      ≤ ‖-(Sinv ∘L (T₁.adjoint ∘L E)) - Sinv ∘L (E.adjoint ∘L T₁)‖ +
          ‖Sinv ∘L (E.adjoint ∘L E)‖ := norm_add_le _ _
    _ ≤ ‖Sinv ∘L (T₁.adjoint ∘L E)‖ + ‖Sinv ∘L (E.adjoint ∘L T₁)‖ +
          ‖Sinv ∘L (E.adjoint ∘L E)‖ := by
        gcongr; simpa only [norm_neg] using norm_sub_le (-(Sinv ∘L (T₁.adjoint ∘L E))) _
    _ ≤ ‖Sinv‖ * (‖T₁.adjoint‖ * ‖E‖) + ‖Sinv‖ * (‖E.adjoint‖ * ‖T₁‖) +
          ‖Sinv‖ * (‖E.adjoint‖ * ‖E‖) := by
        refine add_le_add (add_le_add ?_ ?_) ?_
        · exact (Sinv.opNorm_comp_le _).trans
            (mul_le_mul_of_nonneg_left (T₁.adjoint.opNorm_comp_le E) (norm_nonneg _))
        · exact (Sinv.opNorm_comp_le _).trans
            (mul_le_mul_of_nonneg_left (E.adjoint.opNorm_comp_le T₁) (norm_nonneg _))
        · exact (Sinv.opNorm_comp_le _).trans
            (mul_le_mul_of_nonneg_left (E.adjoint.opNorm_comp_le E) (norm_nonneg _))
    _ ≤ A⁻¹ * (Real.sqrt B * ‖E‖) + A⁻¹ * (‖E‖ * Real.sqrt B) + A⁻¹ * (‖E‖ * ‖E‖) := by
        rw [hEadj]
        refine add_le_add (add_le_add ?_ ?_) ?_
        · exact mul_le_mul hSinv (mul_le_mul_of_nonneg_right hT₁adj (norm_nonneg _))
            (by positivity) (inv_nonneg.mpr hf.lower_pos.le)
        · exact mul_le_mul hSinv (mul_le_mul_of_nonneg_left hT₁ (norm_nonneg _))
            (by positivity) (inv_nonneg.mpr hf.lower_pos.le)
        · exact mul_le_mul_of_nonneg_right hSinv (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ = 2 * Real.sqrt B / A * ‖E‖ + 1 / A * ‖E‖ ^ 2 := by ring

/-- Under `‖E‖ < √(B + A) - √B`, the Neumann iteration operator satisfies
`‖S_f⁻¹ ∘L (S_g - S_f)‖ < 1`. -/
theorem norm_arFrameEquiv_symm_comp_delta_lt_one (hf : IsARFrameWithBounds 𝕜 f w I_part A B)
    (hg : IsWeightedBessel 𝕜 g w)
    (hE2 : ‖arAnalysisCLM hf.isWeightedBessel - arAnalysisCLM hg‖ <
      Real.sqrt (B + A) - Real.sqrt B) :
    ‖((arFrameEquiv hf).symm : H →L[𝕜] H) ∘L (arFrameCLM hg - arFrameCLM hf.isWeightedBessel)‖ <
      1 := by
  let E := arAnalysisCLM hf.isWeightedBessel - arAnalysisCLM hg
  have hlt : ‖E‖ + Real.sqrt B < Real.sqrt (B + A) := by linarith
  have hsq : (‖E‖ + Real.sqrt B) ^ 2 < B + A := by
    calc (‖E‖ + Real.sqrt B) ^ 2
        < Real.sqrt (B + A) ^ 2 :=
          pow_lt_pow_left₀ hlt (add_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)) two_ne_zero
      _ = B + A := Real.sq_sqrt (add_pos hf.upper_pos hf.lower_pos).le
  have hnum : 2 * Real.sqrt B * ‖E‖ + ‖E‖ ^ 2 < A := by
    nlinarith [Real.sq_sqrt hf.upper_pos.le]
  have hdiv : 2 * Real.sqrt B / A * ‖E‖ + 1 / A * ‖E‖ ^ 2 < 1 := by
    rw [show 2 * Real.sqrt B / A * ‖E‖ + 1 / A * ‖E‖ ^ 2 =
      (2 * Real.sqrt B * ‖E‖ + ‖E‖ ^ 2) / A by ring]
    exact (div_lt_one hf.lower_pos).mpr hnum
  exact (norm_arFrameEquiv_symm_comp_delta_le hf hg).trans_lt hdiv

/-- `arCanonicalReconstruct` depends only on `f, w`, not on the frame-bound witness `A, B`. -/
theorem arCanonicalReconstruct_eq {A₁ B₁ A₂ B₂ : ℝ}
    (hf₁ : IsARFrameWithBounds 𝕜 f w I_part A₁ B₁)
    (hf₂ : IsARFrameWithBounds 𝕜 f w I_part A₂ B₂) :
    arCanonicalReconstruct hf₁ = arCanonicalReconstruct hf₂ := by
  have heq : (arFrameEquiv hf₁ : H →L[𝕜] H) = (arFrameEquiv hf₂ : H →L[𝕜] H) := by
    rw [coe_arFrameEquiv, coe_arFrameEquiv]
  have hsymm : ((arFrameEquiv hf₁).symm : H →L[𝕜] H) = ((arFrameEquiv hf₂).symm : H →L[𝕜] H) := by
    ext x
    refine (arFrameEquiv hf₂).injective ?_
    calc arFrameEquiv hf₂ ((arFrameEquiv hf₁).symm x)
        = (arFrameEquiv hf₂ : H →L[𝕜] H) ((arFrameEquiv hf₁).symm x) := rfl
      _ = (arFrameEquiv hf₁ : H →L[𝕜] H) ((arFrameEquiv hf₁).symm x) := by rw [heq]
      _ = x := (arFrameEquiv hf₁).apply_symm_apply x
      _ = arFrameEquiv hf₂ ((arFrameEquiv hf₂).symm x) :=
          ((arFrameEquiv hf₂).apply_symm_apply x).symm
  rw [arCanonicalReconstruct_def, arCanonicalReconstruct_def, hsymm]

/-- Operator-norm convergent Neumann series representation of the perturbed canonical
reconstruction operator `R_g = ∑' n, (-S_f⁻¹ ∘L ΔS)^n ∘L (R_f - S_f⁻¹ ∘L E^*)` when
`‖E‖ < √(B + A) - √B`. -/
theorem hasSum_arCanonicalReconstruct_neumann_of_isARFrame
    (hf : IsARFrameWithBounds 𝕜 f w I_part A B)
    {A' B' : ℝ} (hg : IsARFrameWithBounds 𝕜 g w I_part A' B')
    (hE2 : ‖arAnalysisCLM hf.isWeightedBessel - arAnalysisCLM hg.isWeightedBessel‖ <
      Real.sqrt (B + A) - Real.sqrt B) :
    let T₁ := arAnalysisCLM hf.isWeightedBessel
    let T₂ := arAnalysisCLM hg.isWeightedBessel
    let E := T₁ - T₂
    let Sinv : H →L[𝕜] H := (arFrameEquiv hf).symm
    let ΔS := arFrameCLM hg.isWeightedBessel - arFrameCLM hf.isWeightedBessel
    HasSum (fun n : ℕ ↦ ((-(Sinv ∘L ΔS)) ^ n) ∘L (arCanonicalReconstruct hf - Sinv ∘L E.adjoint))
      (arCanonicalReconstruct hg) := by
  intro T₁ T₂ E Sinv ΔS
  let Q : H →L[𝕜] H := -(Sinv ∘L ΔS)
  have hQ : ‖Q‖ < 1 := by
    simpa only [Q, norm_neg] using
      norm_arFrameEquiv_symm_comp_delta_lt_one hf hg.isWeightedBessel hE2
  have hgeom : HasSum (fun n : ℕ ↦ Q ^ n) (Ring.inverse (1 - Q)) :=
    hasSum_geom_series_inverse Q hQ
  have hunit : IsUnit (1 - Q) := isUnit_one_sub_of_norm_lt_one hQ
  let C : lp (fun _ : ι ↦ 𝕜) 2 →L[𝕜] H := arCanonicalReconstruct hf - Sinv ∘L E.adjoint
  have hEq : (1 - Q) ∘L arCanonicalReconstruct hg = C := by
    have hSg : arFrameCLM hg.isWeightedBessel = arFrameCLM hf.isWeightedBessel + ΔS := by
      simp [ΔS]
    have hSgRg : arFrameCLM hg.isWeightedBessel ∘L arCanonicalReconstruct hg = T₂.adjoint := by
      rw [arCanonicalReconstruct_def, ← ContinuousLinearMap.comp_assoc,
        arFrameCLM_comp_arFrameEquiv_symm, ContinuousLinearMap.id_comp]
    have hT₂adj : T₂.adjoint = T₁.adjoint - E.adjoint := by
      rw [show T₂ = T₁ - E by simp [E], map_sub]
    calc (1 - Q) ∘L arCanonicalReconstruct hg
        = (1 + Sinv ∘L ΔS) ∘L arCanonicalReconstruct hg := by simp [Q, sub_neg_eq_add]
      _ = (Sinv ∘L arFrameCLM hf.isWeightedBessel) ∘L arCanonicalReconstruct hg +
            (Sinv ∘L ΔS) ∘L arCanonicalReconstruct hg := by
          rw [ContinuousLinearMap.add_comp, ContinuousLinearMap.one_def,
            ← arFrameEquiv_symm_comp_arFrameCLM hf]
      _ = Sinv ∘L ((arFrameCLM hf.isWeightedBessel + ΔS) ∘L arCanonicalReconstruct hg) := by
          rw [ContinuousLinearMap.comp_assoc, ContinuousLinearMap.comp_assoc,
            ← ContinuousLinearMap.comp_add, ContinuousLinearMap.add_comp]
      _ = Sinv ∘L T₂.adjoint := by rw [← hSg, hSgRg]
      _ = Sinv ∘L (T₁.adjoint - E.adjoint) := by rw [hT₂adj]
      _ = arCanonicalReconstruct hf - Sinv ∘L E.adjoint := by
          rw [ContinuousLinearMap.comp_sub, arCanonicalReconstruct_def]
  have hinv_eq : Ring.inverse (1 - Q) ∘L C = arCanonicalReconstruct hg := by
    rw [← hEq, ← ContinuousLinearMap.comp_assoc]
    change (Ring.inverse (1 - Q) * (1 - Q)) ∘L arCanonicalReconstruct hg =
      arCanonicalReconstruct hg
    rw [Ring.inverse_mul_cancel _ hunit, ContinuousLinearMap.one_def,
      ContinuousLinearMap.id_comp]
  let rightComp : (H →L[𝕜] H) →L[𝕜] (lp (fun _ : ι ↦ 𝕜) 2 →L[𝕜] H) :=
    (ContinuousLinearMap.compL 𝕜 (lp (fun _ : ι ↦ 𝕜) 2) H H).flip C
  simpa only [rightComp, ContinuousLinearMap.flip_apply, ContinuousLinearMap.compL_apply, hinv_eq]
    using rightComp.hasSum hgeom

/-- Operator-norm convergent Neumann series representation of `R_g` derived directly from a
weighted Bessel family `hg : IsWeightedBessel 𝕜 g w` satisfying `‖E‖ < √(B + A) - √B`. -/
theorem hasSum_arCanonicalReconstruct_neumann
    (hf : IsARFrameWithBounds 𝕜 f w I_part A B) (hg : IsWeightedBessel 𝕜 g w)
    (hE2 : ‖arAnalysisCLM hf.isWeightedBessel - arAnalysisCLM hg‖ <
      Real.sqrt (B + A) - Real.sqrt B) :
    let T₁ := arAnalysisCLM hf.isWeightedBessel
    let T₂ := arAnalysisCLM hg
    let E := T₁ - T₂
    let Sinv : H →L[𝕜] H := (arFrameEquiv hf).symm
    let ΔS := arFrameCLM hg - arFrameCLM hf.isWeightedBessel
    HasSum (fun n : ℕ ↦ ((-(Sinv ∘L ΔS)) ^ n) ∘L (arCanonicalReconstruct hf - Sinv ∘L E.adjoint))
      (arCanonicalReconstruct
        (isARFrameWithBounds_of_norm_arAnalysisCLM_sub_lt hf hg
          (norm_arAnalysisCLM_sub_lt_sqrt hf hg hE2))) :=
  hasSum_arCanonicalReconstruct_neumann_of_isARFrame hf
    (isARFrameWithBounds_of_norm_arAnalysisCLM_sub_lt hf hg
      (norm_arAnalysisCLM_sub_lt_sqrt hf hg hE2)) hE2

end CompletePerturbation

end PerturbationStability

end Papers.arxiv_2608_18879
