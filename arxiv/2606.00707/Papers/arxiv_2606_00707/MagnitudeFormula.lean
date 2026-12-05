module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tsubasa Kamiyama, "Small-Scale Magnitude
   Below One for Cyclic Two-Chunk Finite Metric Spaces", arXiv:2606.00707,
   https://arxiv.org/abs/2606.00707. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_00707.Defs

import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Closed Magnitude Formula and Balanced Small-Scale Limit for Two-Chunk Spaces

This module formalizes Sections 3 and 4 of Tsubasa Kamiyama, *Small-Scale Magnitude Below One for
Cyclic Two-Chunk Finite Metric Spaces* (`arXiv:2606.00707v1`):

1. **Block-constant weighting and closed magnitude formula (Proposition 3.2)**:
   `twoChunkBlockWeighting`, `isWeightingVector_twoChunkBlockWeighting`,
   `finiteMagAt_twoChunkSpace`, and `metricMagnitude_twoChunkSpace`, establishing
   $\mathrm{Mag}(tX) = N(t) / D(t)$ whenever $D(t) \neq 0$.
2. **Vanishing at the collapsed scale (Proposition 3.4)**:
   `twoChunkNum_zero`, `twoChunkDen_zero`, `tendsto_twoChunkNum_nhdsGT_zero`, and
   `tendsto_twoChunkDen_nhdsGT_zero`.
3. **First derivatives under the balanced condition (Proposition 4.2)**:
   `twoChunkNumDeriv`, `twoChunkDenDeriv`, `twoChunkNumDeriv_zero_of_isBalanced`, and
   `twoChunkDenDeriv_zero_of_isBalanced`.
4. **Two applications of L'Hôpital's rule and explicit balanced small-scale formula
   (Proposition 4.3 and Corollary 4.4)**:
   `twoChunkNumSecondDeriv`, `twoChunkDenSecondDeriv`,
   `hasSmallScaleMagnitudeLimit_twoChunkSpace_of_secondDeriv_ne_zero`, and
   `hasSmallScaleMagnitudeLimit_twoChunkSpace_of_omega_ne_zero`.

## Main declarations

* `Papers.arxiv_2606_00707.twoChunkBlockWeighting`,
  `Papers.arxiv_2606_00707.isWeightingVector_twoChunkBlockWeighting`: explicit block-constant
  weighting for $t X_{n,k}(\alpha, \beta, \gamma, \delta)$.
* `Papers.arxiv_2606_00707.finiteMagAt_twoChunkSpace`,
  `Papers.arxiv_2606_00707.metricMagnitude_twoChunkSpace`,
  `Papers.arxiv_2606_00707.eventually_metricMagnitude_twoChunkSpace_eq`: closed formula
  $\mathrm{Mag}(tX) = N(t) / D(t)$ (Proposition 3.2).
* `Papers.arxiv_2606_00707.tendsto_twoChunkNum_nhdsGT_zero`,
  `Papers.arxiv_2606_00707.tendsto_twoChunkDen_nhdsGT_zero`: vanishing of $N(t)$ and $D(t)$
  as $t \to 0^+$ (Proposition 3.4).
* `Papers.arxiv_2606_00707.twoChunkNumDeriv_zero_of_isBalanced`,
  `Papers.arxiv_2606_00707.twoChunkDenDeriv_zero_of_isBalanced`: vanishing of $N'(0)$ and $D'(0)$
  under the balanced condition (Proposition 4.2).
* `Papers.arxiv_2606_00707.hasSmallScaleMagnitudeLimit_twoChunkSpace_of_secondDeriv_ne_zero`:
  small-scale limit $\lim_{t \to 0^+} \mathrm{Mag}(tX) = N''(0) / D''(0)$ (Proposition 4.3).
* `Papers.arxiv_2606_00707.hasSmallScaleMagnitudeLimit_twoChunkSpace_of_omega_ne_zero`:
  explicit balanced small-scale limit
  $1 + (n - 1)^2 (\alpha - \beta)^2 / \Omega_{n,k}(\alpha, \beta, \gamma, \delta)$
  (Corollary 4.4).

## Source correspondence

* Source preprint: `small_scale_magnitude_v1.tex`
  (`arXiv:2606.00707v1`).
* `\label{prop:magnitude-formula}`: `twoChunkBlockWeighting`,
  `isWeightingVector_twoChunkBlockWeighting`, `finiteMagAt_twoChunkSpace`,
  `metricMagnitude_twoChunkSpace`, `eventually_metricMagnitude_twoChunkSpace_eq`.
* `\label{prop:N-D-vanish}`: `twoChunkNum_zero`, `twoChunkDen_zero`,
  `tendsto_twoChunkNum_nhdsGT_zero`, `tendsto_twoChunkDen_nhdsGT_zero`.
* `\label{prop:first-derivatives-balanced}`: `twoChunkNumDeriv`, `twoChunkDenDeriv`,
  `twoChunkNumDeriv_zero_of_isBalanced`, `twoChunkDenDeriv_zero_of_isBalanced`.
* `\label{prop:lhopital}`: `twoChunkNumSecondDeriv`, `twoChunkDenSecondDeriv`,
  `tendsto_twoChunkNum_div_twoChunkDen`,
  `hasSmallScaleMagnitudeLimit_twoChunkSpace_of_secondDeriv_ne_zero`,
  `tendsto_finiteMagAt_twoChunkSpace_of_secondDeriv_ne_zero`.
* `\label{cor:one-plus-formula}`: `twoChunkDenSecondDeriv_zero_of_isBalanced`,
  `twoChunkNumSecondDeriv_zero_of_isBalanced`,
  `hasSmallScaleMagnitudeLimit_twoChunkSpace_of_omega_ne_zero`,
  `tendsto_finiteMagAt_twoChunkSpace_of_omega_ne_zero`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set PaperLib
open scoped Topology

namespace Papers.arxiv_2606_00707

/-! ### 1. Block-constant weighting and closed magnitude formula (Proposition 3.2) -/

/-- Block-constant weighting vector `w(a_i) = (B(t) - C(t)) / D(t)`,
`w(b_i) = (A(t) - C(t)) / D(t)` for `TwoChunkSpace n k α β γ δ hD`
(Proposition 3.2, `\label{eq:w-A}`–`\label{eq:w-B}`). -/
noncomputable def twoChunkBlockWeighting (n k : ℕ) (α β γ δ t : ℝ)
    (hD : IsDistanceMatrix (twoChunkMatrix n k α β γ δ))
    (x : TwoChunkSpace n k α β γ δ hD) : ℝ :=
  match x.idx with
  | Sum.inl _ => (twoChunkB n β t - twoChunkC n k γ δ t) / twoChunkDen n k α β γ δ t
  | Sum.inr _ => (twoChunkA n α t - twoChunkC n k γ δ t) / twoChunkDen n k α β γ δ t

private lemma sum_same_block_exp {n : ℕ} (i : Fin n) (c t : ℝ) :
    ∑ j : Fin n, Real.exp (-t) ^ (if i = j then (0 : ℝ) else c) =
      1 + ((n : ℝ) - 1) * Real.exp (-t * c) := by
  have hn1 : 1 ≤ n := Nat.succ_le_of_lt i.pos
  change ∑ j ∈ Finset.univ, Real.exp (-t) ^ (if i = j then (0 : ℝ) else c) = _
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
  have hdiag : Real.exp (-t) ^ (if i = i then (0 : ℝ) else c) = 1 := by simp
  have hoff : ∑ j ∈ Finset.univ.erase i, Real.exp (-t) ^ (if i = j then (0 : ℝ) else c) =
      ((n : ℝ) - 1) * Real.exp (-t * c) := by
    have hcongr : ∀ j ∈ Finset.univ.erase i,
        Real.exp (-t) ^ (if i = j then (0 : ℝ) else c) = Real.exp (-t * c) := by
      intro j hj
      have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
      simp only [hij, ↓reduceIte, ← Real.exp_mul]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_sub hn1, Nat.cast_one]
  rw [hdiag, hoff]

private lemma sum_cross_block_exp_right {n k : ℕ} (hk : k ≤ n) (i : Fin n) (γ δ t : ℝ) :
    ∑ j : Fin n, Real.exp (-t) ^ (if cyclicOffset n i j < k then γ else δ) =
      twoChunkC n k γ δ t := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin n ↦ cyclicOffset n i j < k)]
  have h1 : ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ cyclicOffset n i j < k),
      Real.exp (-t) ^ (if cyclicOffset n i j < k then γ else δ) =
      (k : ℝ) * Real.exp (-t * γ) := by
    have hcongr : ∀ j ∈ Finset.univ.filter (fun j : Fin n ↦ cyclicOffset n i j < k),
        Real.exp (-t) ^ (if cyclicOffset n i j < k then γ else δ) = Real.exp (-t * γ) := by
      intro j hj
      have hc : cyclicOffset n i j < k := (Finset.mem_filter.mp hj).2
      simp only [hc, ↓reduceIte, ← Real.exp_mul]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, card_filter_cyclicOffset_right hk i,
      nsmul_eq_mul]
  have h2 : ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ ¬ cyclicOffset n i j < k),
      Real.exp (-t) ^ (if cyclicOffset n i j < k then γ else δ) =
      ((n : ℝ) - (k : ℝ)) * Real.exp (-t * δ) := by
    have hcongr : ∀ j ∈ Finset.univ.filter (fun j : Fin n ↦ ¬ cyclicOffset n i j < k),
        Real.exp (-t) ^ (if cyclicOffset n i j < k then γ else δ) = Real.exp (-t * δ) := by
      intro j hj
      have hc : ¬ cyclicOffset n i j < k := (Finset.mem_filter.mp hj).2
      simp only [hc, ↓reduceIte, ← Real.exp_mul]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, card_filter_not_cyclicOffset_right hk i,
      nsmul_eq_mul, Nat.cast_sub hk]
  rw [h1, h2]; rfl

private lemma sum_cross_block_exp_left {n k : ℕ} (hk : k ≤ n) (j : Fin n) (γ δ t : ℝ) :
    ∑ i : Fin n, Real.exp (-t) ^ (if cyclicOffset n i j < k then γ else δ) =
      twoChunkC n k γ δ t := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n ↦ cyclicOffset n i j < k)]
  have h1 : ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ cyclicOffset n i j < k),
      Real.exp (-t) ^ (if cyclicOffset n i j < k then γ else δ) =
      (k : ℝ) * Real.exp (-t * γ) := by
    have hcongr : ∀ i ∈ Finset.univ.filter (fun i : Fin n ↦ cyclicOffset n i j < k),
        Real.exp (-t) ^ (if cyclicOffset n i j < k then γ else δ) = Real.exp (-t * γ) := by
      intro i hi
      have hc : cyclicOffset n i j < k := (Finset.mem_filter.mp hi).2
      simp only [hc, ↓reduceIte, ← Real.exp_mul]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, card_filter_cyclicOffset_left hk j,
      nsmul_eq_mul]
  have h2 : ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ ¬ cyclicOffset n i j < k),
      Real.exp (-t) ^ (if cyclicOffset n i j < k then γ else δ) =
      ((n : ℝ) - (k : ℝ)) * Real.exp (-t * δ) := by
    have hcongr : ∀ i ∈ Finset.univ.filter (fun i : Fin n ↦ ¬ cyclicOffset n i j < k),
        Real.exp (-t) ^ (if cyclicOffset n i j < k then γ else δ) = Real.exp (-t * δ) := by
      intro i hi
      have hc : ¬ cyclicOffset n i j < k := (Finset.mem_filter.mp hi).2
      simp only [hc, ↓reduceIte, ← Real.exp_mul]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, card_filter_not_cyclicOffset_left hk j,
      nsmul_eq_mul, Nat.cast_sub hk]
  rw [h1, h2]; rfl

/-- When `k ≤ n` and `D(t) ≠ 0`, `twoChunkBlockWeighting` is a weighting vector on
`TwoChunkSpace n k α β γ δ hD` at scale `e^{-t}` (Proposition 3.2). -/
theorem isWeightingVector_twoChunkBlockWeighting {n k : ℕ} (hk : k ≤ n) {α β γ δ : ℝ}
    (hD : IsDistanceMatrix (twoChunkMatrix n k α β γ δ)) {t : ℝ}
    (hden : twoChunkDen n k α β γ δ t ≠ 0) :
    MagnitudeHomology.IsWeightingVector (X := TwoChunkSpace n k α β γ δ hD)
      (Real.exp (-t)) (twoChunkBlockWeighting n k α β γ δ t hD) := by
  rw [MagnitudeHomology.isWeightingVector_iff_sum]
  intro x
  rw [← GeneratedMetricSpace.equivIdx.symm.sum_comp, Fintype.sum_sum_type]
  rcases x with ⟨i | j⟩
  · have hA : ∑ i' : Fin n,
        Real.exp (-t) ^ dist (⟨Sum.inl i⟩ : TwoChunkSpace n k α β γ δ hD) ⟨Sum.inl i'⟩ *
          twoChunkBlockWeighting n k α β γ δ t hD ⟨Sum.inl i'⟩ =
        twoChunkA n α t *
          ((twoChunkB n β t - twoChunkC n k γ δ t) / twoChunkDen n k α β γ δ t) := by
      simp only [GeneratedMetricSpace.dist_eq, twoChunkMatrix_inl_inl, twoChunkBlockWeighting,
        ← Finset.sum_mul, sum_same_block_exp]
      rfl
    have hC : ∑ j' : Fin n,
        Real.exp (-t) ^ dist (⟨Sum.inl i⟩ : TwoChunkSpace n k α β γ δ hD) ⟨Sum.inr j'⟩ *
          twoChunkBlockWeighting n k α β γ δ t hD ⟨Sum.inr j'⟩ =
        twoChunkC n k γ δ t *
          ((twoChunkA n α t - twoChunkC n k γ δ t) / twoChunkDen n k α β γ δ t) := by
      simp only [GeneratedMetricSpace.dist_eq, twoChunkMatrix_inl_inr, twoChunkBlockWeighting,
        ← Finset.sum_mul, sum_cross_block_exp_right hk]
    change (∑ i' : Fin n, Real.exp (-t) ^ dist (⟨Sum.inl i⟩ : TwoChunkSpace n k α β γ δ hD)
        ⟨Sum.inl i'⟩ * twoChunkBlockWeighting n k α β γ δ t hD ⟨Sum.inl i'⟩) +
      (∑ j' : Fin n, Real.exp (-t) ^ dist (⟨Sum.inl i⟩ : TwoChunkSpace n k α β γ δ hD)
        ⟨Sum.inr j'⟩ * twoChunkBlockWeighting n k α β γ δ t hD ⟨Sum.inr j'⟩) = 1
    rw [hA, hC]
    rw [twoChunkDen_def] at hden ⊢
    field_simp [hden]
    ring
  · have hC : ∑ i' : Fin n,
        Real.exp (-t) ^ dist (⟨Sum.inr j⟩ : TwoChunkSpace n k α β γ δ hD) ⟨Sum.inl i'⟩ *
          twoChunkBlockWeighting n k α β γ δ t hD ⟨Sum.inl i'⟩ =
        twoChunkC n k γ δ t *
          ((twoChunkB n β t - twoChunkC n k γ δ t) / twoChunkDen n k α β γ δ t) := by
      simp only [GeneratedMetricSpace.dist_eq, twoChunkMatrix_inr_inl, twoChunkBlockWeighting,
        ← Finset.sum_mul, sum_cross_block_exp_left hk]
    have hB : ∑ j' : Fin n,
        Real.exp (-t) ^ dist (⟨Sum.inr j⟩ : TwoChunkSpace n k α β γ δ hD) ⟨Sum.inr j'⟩ *
          twoChunkBlockWeighting n k α β γ δ t hD ⟨Sum.inr j'⟩ =
        twoChunkB n β t *
          ((twoChunkA n α t - twoChunkC n k γ δ t) / twoChunkDen n k α β γ δ t) := by
      simp only [GeneratedMetricSpace.dist_eq, twoChunkMatrix_inr_inr, twoChunkBlockWeighting,
        ← Finset.sum_mul, sum_same_block_exp]
      rfl
    change (∑ i' : Fin n, Real.exp (-t) ^ dist (⟨Sum.inr j⟩ : TwoChunkSpace n k α β γ δ hD)
        ⟨Sum.inl i'⟩ * twoChunkBlockWeighting n k α β γ δ t hD ⟨Sum.inl i'⟩) +
      (∑ j' : Fin n, Real.exp (-t) ^ dist (⟨Sum.inr j⟩ : TwoChunkSpace n k α β γ δ hD)
        ⟨Sum.inr j'⟩ * twoChunkBlockWeighting n k α β γ δ t hD ⟨Sum.inr j'⟩) = 1
    rw [hC, hB]
    rw [twoChunkDen_def] at hden ⊢
    have hden' : twoChunkB n β t * twoChunkA n α t - twoChunkC n k γ δ t ^ 2 ≠ 0 := by
      rwa [mul_comm]
    field_simp [hden, hden']
    ring

private lemma sum_twoChunkBlockWeighting {n k : ℕ} {α β γ δ : ℝ}
    (hD : IsDistanceMatrix (twoChunkMatrix n k α β γ δ)) (t : ℝ) :
    ∑ x : TwoChunkSpace n k α β γ δ hD, twoChunkBlockWeighting n k α β γ δ t hD x =
      twoChunkNum n k α β γ δ t / twoChunkDen n k α β γ δ t := by
  rw [← GeneratedMetricSpace.equivIdx.symm.sum_comp, Fintype.sum_sum_type]
  simp only [GeneratedMetricSpace.equivIdx_symm_idx, twoChunkBlockWeighting,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, twoChunkNum_def]
  ring

/-- **Proposition 3.2** (`\label{prop:magnitude-formula}`, `Metric.finiteMagAt` form):
Whenever `D(t) ≠ 0`, the scale-`t` metric magnitude of `TwoChunkSpace n k α β γ δ hD` equals
`N(t) / D(t)`. -/
theorem finiteMagAt_twoChunkSpace {n k : ℕ} (hk : k ≤ n) {α β γ δ : ℝ}
    (hD : IsDistanceMatrix (twoChunkMatrix n k α β γ δ)) {t : ℝ}
    (hden : twoChunkDen n k α β γ δ t ≠ 0) :
    Metric.finiteMagAt (Finset.univ : Finset (TwoChunkSpace n k α β γ δ hD)) t =
      twoChunkNum n k α β γ δ t / twoChunkDen n k α β γ δ t := by
  let X := TwoChunkSpace n k α β γ δ hD
  let e : ↥(Finset.univ : Finset X) ≃ X := Equiv.subtypeUnivEquiv Finset.mem_univ
  let wSub : ↥(Finset.univ : Finset X) → ℝ := fun x ↦ twoChunkBlockWeighting n k α β γ δ t hD (e x)
  have hw : MagnitudeHomology.IsWeightingVector (Real.exp (-t)) wSub := by
    rw [MagnitudeHomology.isWeightingVector_iff_sum]
    intro x
    have hx := (MagnitudeHomology.isWeightingVector_iff_sum.mp
      (isWeightingVector_twoChunkBlockWeighting hk hD hden)) (e x)
    rw [← e.sum_comp] at hx
    exact hx
  rw [Metric.finiteMagAt_eq_sum_of_isWeightingVector hw, e.sum_comp, sum_twoChunkBlockWeighting]

/-- **Proposition 3.2** (`\label{prop:magnitude-formula}`,
`MagnitudeHomology.metricMagnitude` form):
Whenever `D(t) ≠ 0` and `Z_{tX}` is invertible,
`metricMagnitude X (Real.exp (-t)) = N(t) / D(t)`. -/
theorem metricMagnitude_twoChunkSpace {n k : ℕ} (hk : k ≤ n) {α β γ δ : ℝ}
    (hD : IsDistanceMatrix (twoChunkMatrix n k α β γ δ)) {t : ℝ}
    (hden : twoChunkDen n k α β γ δ t ≠ 0)
    (hu : IsUnit (MagnitudeHomology.similarityMatrix (TwoChunkSpace n k α β γ δ hD)
      (Real.exp (-t)))) :
    MagnitudeHomology.metricMagnitude (TwoChunkSpace n k α β γ δ hD) (Real.exp (-t)) =
      twoChunkNum n k α β γ δ t / twoChunkDen n k α β γ δ t := by
  rw [MagnitudeHomology.metricMagnitude_eq_sum_of_isWeightingVector hu
    (isWeightingVector_twoChunkBlockWeighting hk hD hden), sum_twoChunkBlockWeighting]

/-- Whenever `D(t) ≠ 0` eventually as `t → 0+`, `metricMagnitude X (Real.exp (-t))` eventually
coincides with `N(t) / D(t)` on `𝓝[>] 0`. -/
theorem eventually_metricMagnitude_twoChunkSpace_eq {n k : ℕ} (hk : k ≤ n) {α β γ δ : ℝ}
    (hD : IsDistanceMatrix (twoChunkMatrix n k α β γ δ))
    (hden : ∀ᶠ t in 𝓝[>] 0, twoChunkDen n k α β γ δ t ≠ 0) :
    (fun t ↦ MagnitudeHomology.metricMagnitude (TwoChunkSpace n k α β γ δ hD) (Real.exp (-t)))
      =ᶠ[𝓝[>] 0] fun t ↦ twoChunkNum n k α β γ δ t / twoChunkDen n k α β γ δ t := by
  obtain ⟨t₀, ht₀, hu⟩ := MagnitudeHomology.exists_pos_isUnit_similarityMatrix_exp
    (TwoChunkSpace n k α β γ δ hD)
  filter_upwards [hden, Ioo_mem_nhdsGT ht₀] with t hdt ht
  exact metricMagnitude_twoChunkSpace hk hD hdt (hu t ht.1 ht.2)

/-! ### 2. Vanishing at the collapsed scale (Proposition 3.4) -/

@[simp] lemma twoChunkA_zero (n : ℕ) (α : ℝ) : twoChunkA n α 0 = n := by
  simp [twoChunkA_def]

@[simp] lemma twoChunkB_zero (n : ℕ) (β : ℝ) : twoChunkB n β 0 = n := by
  simp [twoChunkB_def]

@[simp] lemma twoChunkC_zero (n k : ℕ) (γ δ : ℝ) : twoChunkC n k γ δ 0 = n := by
  simp [twoChunkC_def]

/-- **Proposition 3.4** (`\label{prop:N-D-vanish}`, value at `0`): `N(0) = 0`. -/
@[simp] theorem twoChunkNum_zero (n k : ℕ) (α β γ δ : ℝ) :
    twoChunkNum n k α β γ δ 0 = 0 := by
  simp only [twoChunkNum_def, twoChunkA_zero, twoChunkB_zero, twoChunkC_zero]; ring

/-- **Proposition 3.4** (`\label{prop:N-D-vanish}`, value at `0`): `D(0) = 0`. -/
@[simp] theorem twoChunkDen_zero (n k : ℕ) (α β γ δ : ℝ) :
    twoChunkDen n k α β γ δ 0 = 0 := by
  simp only [twoChunkDen_def, twoChunkA_zero, twoChunkB_zero, twoChunkC_zero]; ring

private lemma continuous_twoChunkA (n : ℕ) (α : ℝ) : Continuous (twoChunkA n α) := by
  rw [show twoChunkA n α = fun t ↦ 1 + ((n : ℝ) - 1) * Real.exp (-t * α) from
    funext (twoChunkA_def n α)]
  fun_prop

private lemma continuous_twoChunkB (n : ℕ) (β : ℝ) : Continuous (twoChunkB n β) := by
  rw [show twoChunkB n β = fun t ↦ 1 + ((n : ℝ) - 1) * Real.exp (-t * β) from
    funext (twoChunkB_def n β)]
  fun_prop

private lemma continuous_twoChunkC (n k : ℕ) (γ δ : ℝ) : Continuous (twoChunkC n k γ δ) := by
  rw [show twoChunkC n k γ δ =
    fun t ↦ (k : ℝ) * Real.exp (-t * γ) + ((n : ℝ) - (k : ℝ)) * Real.exp (-t * δ) from
      funext (twoChunkC_def n k γ δ)]
  fun_prop

/-- Continuity of `twoChunkNum n k α β γ δ`. -/
theorem continuous_twoChunkNum (n k : ℕ) (α β γ δ : ℝ) :
    Continuous (twoChunkNum n k α β γ δ) := by
  rw [show twoChunkNum n k α β γ δ =
    fun t ↦ (n : ℝ) * (twoChunkA n α t + twoChunkB n β t - 2 * twoChunkC n k γ δ t) from
      funext (twoChunkNum_def n k α β γ δ)]
  have hA := continuous_twoChunkA n α
  have hB := continuous_twoChunkB n β
  have hC := continuous_twoChunkC n k γ δ
  fun_prop

/-- Continuity of `twoChunkDen n k α β γ δ`. -/
theorem continuous_twoChunkDen (n k : ℕ) (α β γ δ : ℝ) :
    Continuous (twoChunkDen n k α β γ δ) := by
  rw [show twoChunkDen n k α β γ δ =
    fun t ↦ twoChunkA n α t * twoChunkB n β t - (twoChunkC n k γ δ t) ^ 2 from
      funext (twoChunkDen_def n k α β γ δ)]
  have hA := continuous_twoChunkA n α
  have hB := continuous_twoChunkB n β
  have hC := continuous_twoChunkC n k γ δ
  fun_prop

/-- **Proposition 3.4**: `\lim_{t \to 0^+} N(t) = 0`. -/
theorem tendsto_twoChunkNum_nhdsGT_zero (n k : ℕ) (α β γ δ : ℝ) :
    Tendsto (twoChunkNum n k α β γ δ) (𝓝[>] 0) (𝓝 0) := by
  have h0 := (continuous_twoChunkNum n k α β γ δ).tendsto 0
  rw [twoChunkNum_zero] at h0
  exact h0.mono_left nhdsWithin_le_nhds

/-- **Proposition 3.4**: `\lim_{t \to 0^+} D(t) = 0`. -/
theorem tendsto_twoChunkDen_nhdsGT_zero (n k : ℕ) (α β γ δ : ℝ) :
    Tendsto (twoChunkDen n k α β γ δ) (𝓝[>] 0) (𝓝 0) := by
  have h0 := (continuous_twoChunkDen n k α β γ δ).tendsto 0
  rw [twoChunkDen_zero] at h0
  exact h0.mono_left nhdsWithin_le_nhds

/-! ### 3. First and second derivatives and L'Hôpital's rule (Propositions 4.2, 4.3, Cor. 4.4) -/

/-- First derivative `A'(t) = -α (n - 1) e^{-t α}`. -/
noncomputable def twoChunkADeriv (n : ℕ) (α t : ℝ) : ℝ :=
  -α * ((n : ℝ) - 1) * Real.exp (-t * α)

/-- Definitional unfolding of `twoChunkADeriv`. -/
lemma twoChunkADeriv_def (n : ℕ) (α t : ℝ) :
    twoChunkADeriv n α t = -α * ((n : ℝ) - 1) * Real.exp (-t * α) := rfl

/-- First derivative `B'(t) = -β (n - 1) e^{-t β}`. -/
noncomputable def twoChunkBDeriv (n : ℕ) (β t : ℝ) : ℝ :=
  -β * ((n : ℝ) - 1) * Real.exp (-t * β)

/-- First derivative `C'(t) = -γ k e^{-t γ} - δ (n - k) e^{-t δ}`. -/
noncomputable def twoChunkCDeriv (n k : ℕ) (γ δ t : ℝ) : ℝ :=
  -γ * (k : ℝ) * Real.exp (-t * γ) - δ * ((n : ℝ) - (k : ℝ)) * Real.exp (-t * δ)

/-- Definitional unfolding of `twoChunkCDeriv`. -/
lemma twoChunkCDeriv_def (n k : ℕ) (γ δ t : ℝ) :
    twoChunkCDeriv n k γ δ t =
      -γ * (k : ℝ) * Real.exp (-t * γ) - δ * ((n : ℝ) - (k : ℝ)) * Real.exp (-t * δ) := rfl

/-- First derivative `N'(t) = n (A'(t) + B'(t) - 2 C'(t))` of `twoChunkNum`. -/
noncomputable def twoChunkNumDeriv (n k : ℕ) (α β γ δ t : ℝ) : ℝ :=
  (n : ℝ) * (twoChunkADeriv n α t + twoChunkBDeriv n β t - 2 * twoChunkCDeriv n k γ δ t)

/-- First derivative `D'(t) = A'(t) B(t) + A(t) B'(t) - 2 C(t) C'(t)` of `twoChunkDen`. -/
noncomputable def twoChunkDenDeriv (n k : ℕ) (α β γ δ t : ℝ) : ℝ :=
  twoChunkADeriv n α t * twoChunkB n β t + twoChunkA n α t * twoChunkBDeriv n β t -
    2 * twoChunkC n k γ δ t * twoChunkCDeriv n k γ δ t

/-- Second derivative `A''(t) = α^2 (n - 1) e^{-t α}`. -/
noncomputable def twoChunkASecondDeriv (n : ℕ) (α t : ℝ) : ℝ :=
  α ^ 2 * ((n : ℝ) - 1) * Real.exp (-t * α)

/-- Definitional unfolding of `twoChunkASecondDeriv`. -/
lemma twoChunkASecondDeriv_def (n : ℕ) (α t : ℝ) :
    twoChunkASecondDeriv n α t = α ^ 2 * ((n : ℝ) - 1) * Real.exp (-t * α) := rfl

/-- Second derivative `B''(t) = β^2 (n - 1) e^{-t β}`. -/
noncomputable def twoChunkBSecondDeriv (n : ℕ) (β t : ℝ) : ℝ :=
  β ^ 2 * ((n : ℝ) - 1) * Real.exp (-t * β)

/-- Second derivative `C''(t) = γ^2 k e^{-t γ} + δ^2 (n - k) e^{-t δ}`. -/
noncomputable def twoChunkCSecondDeriv (n k : ℕ) (γ δ t : ℝ) : ℝ :=
  γ ^ 2 * (k : ℝ) * Real.exp (-t * γ) + δ ^ 2 * ((n : ℝ) - (k : ℝ)) * Real.exp (-t * δ)

/-- Definitional unfolding of `twoChunkCSecondDeriv`. -/
lemma twoChunkCSecondDeriv_def (n k : ℕ) (γ δ t : ℝ) :
    twoChunkCSecondDeriv n k γ δ t =
      γ ^ 2 * (k : ℝ) * Real.exp (-t * γ) + δ ^ 2 * ((n : ℝ) - (k : ℝ)) * Real.exp (-t * δ) := rfl

/-- Second derivative `N''(t) = n (A''(t) + B''(t) - 2 C''(t))` of `twoChunkNum`. -/
noncomputable def twoChunkNumSecondDeriv (n k : ℕ) (α β γ δ t : ℝ) : ℝ :=
  (n : ℝ) *
    (twoChunkASecondDeriv n α t + twoChunkBSecondDeriv n β t - 2 * twoChunkCSecondDeriv n k γ δ t)

/-- Second derivative `D''(t)` of `twoChunkDen`. -/
noncomputable def twoChunkDenSecondDeriv (n k : ℕ) (α β γ δ t : ℝ) : ℝ :=
  twoChunkASecondDeriv n α t * twoChunkB n β t +
    2 * twoChunkADeriv n α t * twoChunkBDeriv n β t +
    twoChunkA n α t * twoChunkBSecondDeriv n β t -
    2 * (twoChunkCDeriv n k γ δ t) ^ 2 -
    2 * twoChunkC n k γ δ t * twoChunkCSecondDeriv n k γ δ t

private lemma hasDerivAt_exp_neg_mul (c t : ℝ) :
    HasDerivAt (fun s ↦ Real.exp (-s * c)) (-c * Real.exp (-t * c)) t := by
  have h1 : HasDerivAt (fun s ↦ -s * c) (-c) t := by
    simpa using ((hasDerivAt_id t).neg.mul_const c)
  simpa [mul_comm] using h1.exp

private lemma hasDerivAt_twoChunkA (n : ℕ) (α t : ℝ) :
    HasDerivAt (twoChunkA n α) (twoChunkADeriv n α t) t := by
  rw [show twoChunkA n α = fun s ↦ 1 + ((n : ℝ) - 1) * Real.exp (-s * α) from
    funext (twoChunkA_def n α), twoChunkADeriv_def]
  have h := ((hasDerivAt_exp_neg_mul α t).const_mul ((n : ℝ) - 1)).const_add 1
  convert h using 1
  ring

private lemma hasDerivAt_twoChunkB (n : ℕ) (β t : ℝ) :
    HasDerivAt (twoChunkB n β) (twoChunkBDeriv n β t) t := by
  rw [show twoChunkB n β = fun s ↦ 1 + ((n : ℝ) - 1) * Real.exp (-s * β) from
    funext (twoChunkB_def n β)]
  unfold twoChunkBDeriv
  have h := ((hasDerivAt_exp_neg_mul β t).const_mul ((n : ℝ) - 1)).const_add 1
  convert h using 1
  ring

private lemma hasDerivAt_twoChunkC (n k : ℕ) (γ δ t : ℝ) :
    HasDerivAt (twoChunkC n k γ δ) (twoChunkCDeriv n k γ δ t) t := by
  rw [show twoChunkC n k γ δ =
    fun s ↦ (k : ℝ) * Real.exp (-s * γ) + ((n : ℝ) - (k : ℝ)) * Real.exp (-s * δ) from
      funext (twoChunkC_def n k γ δ), twoChunkCDeriv_def]
  have h1 := (hasDerivAt_exp_neg_mul γ t).const_mul (k : ℝ)
  have h2 := (hasDerivAt_exp_neg_mul δ t).const_mul ((n : ℝ) - (k : ℝ))
  convert h1.add h2 using 1
  ring

private lemma hasDerivAt_twoChunkADeriv (n : ℕ) (α t : ℝ) :
    HasDerivAt (twoChunkADeriv n α) (twoChunkASecondDeriv n α t) t := by
  unfold twoChunkADeriv twoChunkASecondDeriv
  have h := (hasDerivAt_exp_neg_mul α t).const_mul (-α * ((n : ℝ) - 1))
  convert h using 1
  ring

private lemma hasDerivAt_twoChunkBDeriv (n : ℕ) (β t : ℝ) :
    HasDerivAt (twoChunkBDeriv n β) (twoChunkBSecondDeriv n β t) t := by
  unfold twoChunkBDeriv twoChunkBSecondDeriv
  have h := (hasDerivAt_exp_neg_mul β t).const_mul (-β * ((n : ℝ) - 1))
  convert h using 1
  ring

private lemma hasDerivAt_twoChunkCDeriv (n k : ℕ) (γ δ t : ℝ) :
    HasDerivAt (twoChunkCDeriv n k γ δ) (twoChunkCSecondDeriv n k γ δ t) t := by
  unfold twoChunkCDeriv twoChunkCSecondDeriv
  have h1 := (hasDerivAt_exp_neg_mul γ t).const_mul (-γ * (k : ℝ))
  have h2 := (hasDerivAt_exp_neg_mul δ t).const_mul (-δ * ((n : ℝ) - (k : ℝ)))
  convert h1.add h2 using 1
  · ext s; dsimp; ring
  · ring

/-- `twoChunkNumDeriv` is the derivative of `twoChunkNum` at every `t : ℝ`. -/
theorem hasDerivAt_twoChunkNum (n k : ℕ) (α β γ δ t : ℝ) :
    HasDerivAt (twoChunkNum n k α β γ δ) (twoChunkNumDeriv n k α β γ δ t) t := by
  rw [show twoChunkNum n k α β γ δ =
    fun s ↦ (n : ℝ) * (twoChunkA n α s + twoChunkB n β s - 2 * twoChunkC n k γ δ s) from
      funext (twoChunkNum_def n k α β γ δ)]
  unfold twoChunkNumDeriv
  have h := ((hasDerivAt_twoChunkA n α t).add (hasDerivAt_twoChunkB n β t)).sub
    ((hasDerivAt_twoChunkC n k γ δ t).const_mul 2)
  exact h.const_mul (n : ℝ)

/-- `twoChunkDenDeriv` is the derivative of `twoChunkDen` at every `t : ℝ`. -/
theorem hasDerivAt_twoChunkDen (n k : ℕ) (α β γ δ t : ℝ) :
    HasDerivAt (twoChunkDen n k α β γ δ) (twoChunkDenDeriv n k α β γ δ t) t := by
  rw [show twoChunkDen n k α β γ δ =
    fun s ↦ twoChunkA n α s * twoChunkB n β s - (twoChunkC n k γ δ s) ^ 2 from
      funext (twoChunkDen_def n k α β γ δ)]
  unfold twoChunkDenDeriv
  have hAB := (hasDerivAt_twoChunkA n α t).mul (hasDerivAt_twoChunkB n β t)
  have hC2 := (hasDerivAt_twoChunkC n k γ δ t).pow 2
  convert hAB.sub hC2 using 1
  ring

/-- `twoChunkNumSecondDeriv` is the derivative of `twoChunkNumDeriv` at every `t : ℝ`. -/
theorem hasDerivAt_twoChunkNumDeriv (n k : ℕ) (α β γ δ t : ℝ) :
    HasDerivAt (twoChunkNumDeriv n k α β γ δ) (twoChunkNumSecondDeriv n k α β γ δ t) t := by
  unfold twoChunkNumDeriv twoChunkNumSecondDeriv
  have h := ((hasDerivAt_twoChunkADeriv n α t).add (hasDerivAt_twoChunkBDeriv n β t)).sub
    ((hasDerivAt_twoChunkCDeriv n k γ δ t).const_mul 2)
  exact h.const_mul (n : ℝ)

/-- `twoChunkDenSecondDeriv` is the derivative of `twoChunkDenDeriv` at every `t : ℝ`. -/
theorem hasDerivAt_twoChunkDenDeriv (n k : ℕ) (α β γ δ t : ℝ) :
    HasDerivAt (twoChunkDenDeriv n k α β γ δ) (twoChunkDenSecondDeriv n k α β γ δ t) t := by
  unfold twoChunkDenDeriv twoChunkDenSecondDeriv
  have h1 := (hasDerivAt_twoChunkADeriv n α t).mul (hasDerivAt_twoChunkB n β t)
  have h2 := (hasDerivAt_twoChunkA n α t).mul (hasDerivAt_twoChunkBDeriv n β t)
  have h3 :=
    ((hasDerivAt_twoChunkC n k γ δ t).const_mul 2).mul (hasDerivAt_twoChunkCDeriv n k γ δ t)
  convert (h1.add h2).sub h3 using 1
  ring

/-- Continuity of `twoChunkNumSecondDeriv n k α β γ δ`. -/
theorem continuous_twoChunkNumSecondDeriv (n k : ℕ) (α β γ δ : ℝ) :
    Continuous (twoChunkNumSecondDeriv n k α β γ δ) := by
  unfold twoChunkNumSecondDeriv twoChunkASecondDeriv twoChunkBSecondDeriv twoChunkCSecondDeriv
  fun_prop

/-- Continuity of `twoChunkDenSecondDeriv n k α β γ δ`. -/
theorem continuous_twoChunkDenSecondDeriv (n k : ℕ) (α β γ δ : ℝ) :
    Continuous (twoChunkDenSecondDeriv n k α β γ δ) := by
  unfold twoChunkDenSecondDeriv twoChunkASecondDeriv twoChunkBSecondDeriv twoChunkCSecondDeriv
    twoChunkADeriv twoChunkBDeriv twoChunkCDeriv
  simp only [twoChunkA_def, twoChunkB_def, twoChunkC_def]
  fun_prop

/-- **Proposition 4.2** (`\label{prop:first-derivatives-balanced}`, numerator):
Under the balanced condition, `N'(0) = 0`. -/
theorem twoChunkNumDeriv_zero_of_isBalanced {n k : ℕ} {α β γ δ : ℝ}
    (hbal : IsBalanced n k α β γ δ) :
    twoChunkNumDeriv n k α β γ δ 0 = 0 := by
  rw [isBalanced_def] at hbal
  simp only [twoChunkNumDeriv, twoChunkADeriv, twoChunkBDeriv, twoChunkCDeriv, neg_zero, zero_mul,
    Real.exp_zero, mul_one]
  linear_combination (n : ℝ) * hbal

/-- **Proposition 4.2** (`\label{prop:first-derivatives-balanced}`, denominator):
Under the balanced condition, `D'(0) = 0`. -/
theorem twoChunkDenDeriv_zero_of_isBalanced {n k : ℕ} {α β γ δ : ℝ}
    (hbal : IsBalanced n k α β γ δ) :
    twoChunkDenDeriv n k α β γ δ 0 = 0 := by
  rw [isBalanced_def] at hbal
  simp only [twoChunkDenDeriv, twoChunkADeriv, twoChunkBDeriv, twoChunkCDeriv, twoChunkA_zero,
    twoChunkB_zero, twoChunkC_zero, neg_zero, zero_mul, Real.exp_zero, mul_one]
  linear_combination (n : ℝ) * hbal

private lemma eventually_ne_zero_of_hasDerivAt_eventually_ne {f f' : ℝ → ℝ}
    (hf0 : f 0 = 0) (hff' : ∀ t : ℝ, HasDerivAt f (f' t) t)
    (hf'ne : ∀ᶠ t in 𝓝[>] 0, f' t ≠ 0) :
    ∀ᶠ t in 𝓝[>] 0, f t ≠ 0 := by
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hf'ne ⊢
  obtain ⟨ε, hε, hne⟩ := hf'ne
  refine ⟨ε, hε, fun t ht_dist ht0 hft ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_pos ht0] at ht_dist
  have hcont : ContinuousOn f (Icc 0 t) :=
    fun x _ ↦ (hff' x).continuousAt.continuousWithinAt
  obtain ⟨c, hc, hfc⟩ := exists_hasDerivAt_eq_zero ht0 hcont (hf0.trans hft.symm)
    (fun x _ ↦ hff' x)
  have hc_dist : dist c 0 < ε := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hc.1]
    exact lt_trans hc.2 ht_dist
  exact hne hc_dist hc.1 hfc

/-- Two applications of L'Hôpital's rule on `N(t) / D(t)` at `t → 0+` under the balanced condition
when `D''(0) ≠ 0` (Proposition 4.3). -/
theorem tendsto_twoChunkNum_div_twoChunkDen {n k : ℕ} {α β γ δ : ℝ}
    (hbal : IsBalanced n k α β γ δ) (hD2 : twoChunkDenSecondDeriv n k α β γ δ 0 ≠ 0) :
    (∀ᶠ t in 𝓝[>] 0, twoChunkDen n k α β γ δ t ≠ 0) ∧
      Tendsto (fun t ↦ twoChunkNum n k α β γ δ t / twoChunkDen n k α β γ δ t) (𝓝[>] 0)
        (𝓝 (twoChunkNumSecondDeriv n k α β γ δ 0 / twoChunkDenSecondDeriv n k α β γ δ 0)) := by
  have hcontD2 : ContinuousAt (twoChunkDenSecondDeriv n k α β γ δ) 0 :=
    (continuous_twoChunkDenSecondDeriv n k α β γ δ).continuousAt
  have hcontN2 : ContinuousAt (twoChunkNumSecondDeriv n k α β γ δ) 0 :=
    (continuous_twoChunkNumSecondDeriv n k α β γ δ).continuousAt
  have hD2_ev : ∀ᶠ t in 𝓝[>] 0, twoChunkDenSecondDeriv n k α β γ δ t ≠ 0 :=
    (hcontD2.eventually_ne hD2).filter_mono nhdsWithin_le_nhds
  have hD1_ev : ∀ᶠ t in 𝓝[>] 0, twoChunkDenDeriv n k α β γ δ t ≠ 0 :=
    eventually_ne_zero_of_hasDerivAt_eventually_ne
      (twoChunkDenDeriv_zero_of_isBalanced hbal)
      (hasDerivAt_twoChunkDenDeriv n k α β γ δ) hD2_ev
  have hD0_ev : ∀ᶠ t in 𝓝[>] 0, twoChunkDen n k α β γ δ t ≠ 0 :=
    eventually_ne_zero_of_hasDerivAt_eventually_ne
      (twoChunkDen_zero n k α β γ δ)
      (hasDerivAt_twoChunkDen n k α β γ δ) hD1_ev
  have hlim2 : Tendsto
      (fun t ↦ twoChunkNumSecondDeriv n k α β γ δ t / twoChunkDenSecondDeriv n k α β γ δ t)
      (𝓝[>] 0)
      (𝓝 (twoChunkNumSecondDeriv n k α β γ δ 0 / twoChunkDenSecondDeriv n k α β γ δ 0)) :=
    ((hcontN2.div hcontD2 hD2).tendsto).mono_left nhdsWithin_le_nhds
  have htN1 : Tendsto (twoChunkNumDeriv n k α β γ δ) (𝓝[>] 0) (𝓝 0) := by
    have h0 := (hasDerivAt_twoChunkNumDeriv n k α β γ δ 0).continuousAt.tendsto
    rw [twoChunkNumDeriv_zero_of_isBalanced hbal] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  have htD1 : Tendsto (twoChunkDenDeriv n k α β γ δ) (𝓝[>] 0) (𝓝 0) := by
    have h0 := (hasDerivAt_twoChunkDenDeriv n k α β γ δ 0).continuousAt.tendsto
    rw [twoChunkDenDeriv_zero_of_isBalanced hbal] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  have hlim1 : Tendsto
      (fun t ↦ twoChunkNumDeriv n k α β γ δ t / twoChunkDenDeriv n k α β γ δ t)
      (𝓝[>] 0)
      (𝓝 (twoChunkNumSecondDeriv n k α β γ δ 0 / twoChunkDenSecondDeriv n k α β γ δ 0)) :=
    HasDerivAt.lhopital_zero_nhdsGT
      (Eventually.of_forall (hasDerivAt_twoChunkNumDeriv n k α β γ δ))
      (Eventually.of_forall (hasDerivAt_twoChunkDenDeriv n k α β γ δ))
      hD2_ev htN1 htD1 hlim2
  have hlim0 : Tendsto
      (fun t ↦ twoChunkNum n k α β γ δ t / twoChunkDen n k α β γ δ t)
      (𝓝[>] 0)
      (𝓝 (twoChunkNumSecondDeriv n k α β γ δ 0 / twoChunkDenSecondDeriv n k α β γ δ 0)) :=
    HasDerivAt.lhopital_zero_nhdsGT
      (Eventually.of_forall (hasDerivAt_twoChunkNum n k α β γ δ))
      (Eventually.of_forall (hasDerivAt_twoChunkDen n k α β γ δ))
      hD1_ev
      (tendsto_twoChunkNum_nhdsGT_zero n k α β γ δ)
      (tendsto_twoChunkDen_nhdsGT_zero n k α β γ δ)
      hlim1
  exact ⟨hD0_ev, hlim0⟩

/-- **Proposition 4.3** (`\label{prop:lhopital}`, `HasSmallScaleMagnitudeLimit` form):
For a balanced two-chunk cyclic metric space with `D''(0) ≠ 0`,
`\lim_{t \to 0^+} \mathrm{Mag}(tX) = N''(0) / D''(0)`. -/
theorem hasSmallScaleMagnitudeLimit_twoChunkSpace_of_secondDeriv_ne_zero {n k : ℕ} (hk : k ≤ n)
    {α β γ δ : ℝ} (hD : IsDistanceMatrix (twoChunkMatrix n k α β γ δ))
    (hbal : IsBalanced n k α β γ δ) (hD2 : twoChunkDenSecondDeriv n k α β γ δ 0 ≠ 0) :
    MagnitudeHomology.HasSmallScaleMagnitudeLimit (TwoChunkSpace n k α β γ δ hD)
      (twoChunkNumSecondDeriv n k α β γ δ 0 / twoChunkDenSecondDeriv n k α β γ δ 0) := by
  obtain ⟨hD0_ev, hlim0⟩ := tendsto_twoChunkNum_div_twoChunkDen hbal hD2
  rw [MagnitudeHomology.hasSmallScaleMagnitudeLimit_iff]
  exact hlim0.congr' (eventually_metricMagnitude_twoChunkSpace_eq hk hD hD0_ev).symm

/-- **Proposition 4.3** (`\label{prop:lhopital}`, `Metric.finiteMagAt` form):
For a balanced two-chunk cyclic metric space with `D''(0) ≠ 0`,
`Metric.finiteMagAt Finset.univ t → N''(0) / D''(0)` as `t → 0+`. -/
theorem tendsto_finiteMagAt_twoChunkSpace_of_secondDeriv_ne_zero {n k : ℕ} (hk : k ≤ n)
    {α β γ δ : ℝ} (hD : IsDistanceMatrix (twoChunkMatrix n k α β γ δ))
    (hbal : IsBalanced n k α β γ δ) (hD2 : twoChunkDenSecondDeriv n k α β γ δ 0 ≠ 0) :
    Tendsto
      (fun t ↦ Metric.finiteMagAt (Finset.univ : Finset (TwoChunkSpace n k α β γ δ hD)) t)
      (𝓝[>] 0)
      (𝓝 (twoChunkNumSecondDeriv n k α β γ δ 0 / twoChunkDenSecondDeriv n k α β γ δ 0)) := by
  obtain ⟨hD0_ev, hlim0⟩ := tendsto_twoChunkNum_div_twoChunkDen hbal hD2
  refine hlim0.congr' ?_
  filter_upwards [hD0_ev] with t hdt
  exact (finiteMagAt_twoChunkSpace hk hD hdt).symm

/-! ### 4. Explicit balanced small-scale formula (Corollary 4.4) -/

/-- Under the balanced condition, `D''(0) = Ω_{n,k}(α, β, γ, δ) / 2`. -/
theorem twoChunkDenSecondDeriv_zero_of_isBalanced {n k : ℕ} {α β γ δ : ℝ}
    (hbal : IsBalanced n k α β γ δ) :
    twoChunkDenSecondDeriv n k α β γ δ 0 = twoChunkOmega n k α β γ δ / 2 := by
  rw [isBalanced_def] at hbal
  simp only [twoChunkDenSecondDeriv, twoChunkASecondDeriv, twoChunkBSecondDeriv,
    twoChunkCSecondDeriv, twoChunkADeriv, twoChunkBDeriv, twoChunkCDeriv, twoChunkA_zero,
    twoChunkB_zero, twoChunkC_zero, twoChunkOmega_def, neg_zero, zero_mul, Real.exp_zero, mul_one]
  linear_combination
    -((2 * ((k : ℝ) * γ + ((n : ℝ) - (k : ℝ)) * δ) + ((n : ℝ) - 1) * (α + β)) * hbal)

/-- Under the balanced condition, `N''(0) = D''(0) + (n - 1)^2 (α - β)^2 / 2`. -/
theorem twoChunkNumSecondDeriv_zero_of_isBalanced {n k : ℕ} {α β γ δ : ℝ}
    (hbal : IsBalanced n k α β γ δ) :
    twoChunkNumSecondDeriv n k α β γ δ 0 =
      twoChunkDenSecondDeriv n k α β γ δ 0 + ((n : ℝ) - 1) ^ 2 * (α - β) ^ 2 / 2 := by
  rw [twoChunkDenSecondDeriv_zero_of_isBalanced hbal]
  rw [isBalanced_def] at hbal
  simp only [twoChunkNumSecondDeriv, twoChunkASecondDeriv, twoChunkBSecondDeriv,
    twoChunkCSecondDeriv, twoChunkOmega_def, neg_zero, zero_mul, Real.exp_zero, mul_one]
  linear_combination
    -(((2 * ((k : ℝ) * γ + ((n : ℝ) - (k : ℝ)) * δ) + ((n : ℝ) - 1) * (α + β)) / 2) * hbal)

/-- **Corollary 4.4** (`\label{cor:one-plus-formula}`, `HasSmallScaleMagnitudeLimit` form):
For a balanced two-chunk cyclic metric space with `Ω_{n,k}(α, β, γ, δ) ≠ 0`,
`\lim_{t \to 0^+} \mathrm{Mag}(tX) = 1 + (n - 1)^2 (α - β)^2 / Ω_{n,k}(α, β, γ, δ)`. -/
theorem hasSmallScaleMagnitudeLimit_twoChunkSpace_of_omega_ne_zero {n k : ℕ} (hk : k ≤ n)
    {α β γ δ : ℝ} (hD : IsDistanceMatrix (twoChunkMatrix n k α β γ δ))
    (hbal : IsBalanced n k α β γ δ) (hΩ : twoChunkOmega n k α β γ δ ≠ 0) :
    MagnitudeHomology.HasSmallScaleMagnitudeLimit (TwoChunkSpace n k α β γ δ hD)
      (1 + ((n : ℝ) - 1) ^ 2 * (α - β) ^ 2 / twoChunkOmega n k α β γ δ) := by
  have hD2 : twoChunkDenSecondDeriv n k α β γ δ 0 ≠ 0 := by
    rw [twoChunkDenSecondDeriv_zero_of_isBalanced hbal]
    exact div_ne_zero hΩ two_ne_zero
  have hlim := hasSmallScaleMagnitudeLimit_twoChunkSpace_of_secondDeriv_ne_zero hk hD hbal hD2
  have heq : twoChunkNumSecondDeriv n k α β γ δ 0 / twoChunkDenSecondDeriv n k α β γ δ 0 =
      1 + ((n : ℝ) - 1) ^ 2 * (α - β) ^ 2 / twoChunkOmega n k α β γ δ := by
    rw [twoChunkNumSecondDeriv_zero_of_isBalanced hbal,
      twoChunkDenSecondDeriv_zero_of_isBalanced hbal]
    field_simp [hΩ]
  rwa [heq] at hlim

/-- **Corollary 4.4** (`\label{cor:one-plus-formula}`, `Metric.finiteMagAt` form):
For a balanced two-chunk cyclic metric space with `Ω_{n,k}(α, β, γ, δ) ≠ 0`,
`Metric.finiteMagAt Finset.univ t → 1 + (n - 1)^2 (α - β)^2 / Ω_{n,k}(α, β, γ, δ)` as
`t → 0+`. -/
theorem tendsto_finiteMagAt_twoChunkSpace_of_omega_ne_zero {n k : ℕ} (hk : k ≤ n)
    {α β γ δ : ℝ} (hD : IsDistanceMatrix (twoChunkMatrix n k α β γ δ))
    (hbal : IsBalanced n k α β γ δ) (hΩ : twoChunkOmega n k α β γ δ ≠ 0) :
    Tendsto
      (fun t ↦ Metric.finiteMagAt (Finset.univ : Finset (TwoChunkSpace n k α β γ δ hD)) t)
      (𝓝[>] 0)
      (𝓝 (1 + ((n : ℝ) - 1) ^ 2 * (α - β) ^ 2 / twoChunkOmega n k α β γ δ)) := by
  have hD2 : twoChunkDenSecondDeriv n k α β γ δ 0 ≠ 0 := by
    rw [twoChunkDenSecondDeriv_zero_of_isBalanced hbal]
    exact div_ne_zero hΩ two_ne_zero
  have hlim := tendsto_finiteMagAt_twoChunkSpace_of_secondDeriv_ne_zero hk hD hbal hD2
  have heq : twoChunkNumSecondDeriv n k α β γ δ 0 / twoChunkDenSecondDeriv n k α β γ δ 0 =
      1 + ((n : ℝ) - 1) ^ 2 * (α - β) ^ 2 / twoChunkOmega n k α β γ δ := by
    rw [twoChunkNumSecondDeriv_zero_of_isBalanced hbal,
      twoChunkDenSecondDeriv_zero_of_isBalanced hbal]
    field_simp [hΩ]
  rwa [heq] at hlim

end Papers.arxiv_2606_00707
