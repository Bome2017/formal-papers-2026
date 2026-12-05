module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ferdi, Edy Tri Baskoro, Aditya Purwa
   Santika, "Further Results on the Quadratic Embedding Constants of Corona Graphs",
   arXiv:2603.14962, https://arxiv.org/abs/2603.14962. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_14962.CoronaAnalytic

import Mathlib.Topology.Algebra.GroupWithZero
import Mathlib.Topology.Order.IntermediateValue

/-!
# Corona Spectral Inverse and Regular-Graph Formulas

This module constructs the greatest-solution inverse `coronaPsiInv H` (`ψ_H⁻¹`) of the corona
spectral rational function `coronaPsi H` above its greatest pole `coronaPsiPole H`, together with
the closed-form quadratic formula and threshold equivalences for `κ`-regular graphs, in Lean with
standard axioms.

## Main declarations

- **Greatest pole and strict monotonicity of `ψ_H`**:
  `adjSpectralRadius_mem_mainEigenvalueFinset`, `coronaPsiMaxZero`, `coronaPsiMaxZero_nonneg`,
  `neg_two_sub_le_coronaPsiMaxZero`, `coronaPsiPole`, `coronaPsiPole_lt_maxZero`,
  `coronaPsiDenomPoly_coronaPsiPole`, `coronaPsiDenomPoly_ne_zero_of_gt_pole_ne_maxZero`,
  `coronaPsiDenomPoly_pos_of_gt_maxZero`, `coronaPsiDenomPoly_pos_of_gt_pole`,
  `coronaPsi_maxZero`, `coronaPsi_neg_between`, `coronaPsi_pos_above`,
  `continuousOn_coronaPsi_Ioi_pole`, `strictMonoOn_coronaPsi_Ioi_pole`.
- **Greatest-solution inverse `ψ_H⁻¹`**:
  `coronaPsiInv`, `coronaPsiPole_lt_coronaPsiInv`, `coronaPsi_coronaPsiInv`,
  `isGreatest_coronaPsi_eq`, `coronaPsiInv_coronaPsi`, `strictMono_coronaPsiInv`,
  `coronaPsiInv_le_iff`, `lt_coronaPsiInv_iff`, `coronaPsiInv_zero_eq_maxZero`,
  `coronaPsiInv_zero_nonneg`, `coronaPsiDenomPoly_coronaPsiInv_ne_zero`,
  `coronaPsiDenomPoly_coronaPsiInv_pos`.
- **Explicit formulas and thresholds for `κ`-regular graphs**:
  `mainEigenvalues_eq_singleton_of_isRegularOfDegree`,
  `mainEigenvalueFinset_eq_singleton_of_isRegularOfDegree`,
  `mainEigenvalueWeight_of_isRegularOfDegree`,
  `neg_two_not_mem_mainEigenvalueFinset_of_isRegularOfDegree`,
  `coronaPsiMaxZero_of_isRegularOfDegree`, `coronaPsi_of_isRegularOfDegree`,
  `coronaPsiPole_of_isRegularOfDegree`, `neg_one_le_coronaPsiPole_of_isRegularOfDegree`,
  `coronaPsiInv_of_isRegularOfDegree`, `coronaPsiInv_zero_of_isRegularOfDegree`,
  `coronaPsiInv_pos_iff_of_isRegularOfDegree`, `coronaPsiInv_neg_iff_of_isRegularOfDegree`,
  `coronaPsiInv_nonpos_iff_of_isRegularOfDegree`, `coronaPsiInv_le_iff_of_isRegularOfDegree`,
  `lt_coronaPsiInv_iff_of_isRegularOfDegree`, `neg_two_lt_coronaPsiInv_of_card_eq_one`.

## Source correspondence

Corresponds to `FBS-Mathematical_Sciences.tex`:
- Section 3 (lines 610--625): `coronaPsiPole`, `coronaPsiInv`, `isGreatest_coronaPsi_eq`.
- Section 4 (lines 855--965, 1080--1190): `coronaPsi_of_isRegularOfDegree`,
  `coronaPsiInv_of_isRegularOfDegree`, `coronaPsiInv_le_iff_of_isRegularOfDegree`,
  `lt_coronaPsiInv_iff_of_isRegularOfDegree`.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2603_14962

section CoronaPsiInv

variable {V₂ : Type*} [Fintype V₂] [Nonempty V₂]

/-- On a nonempty finite vertex type, the adjacency spectral radius `H.adjSpectralRadius` is a main
eigenvalue of `H`. -/
theorem adjSpectralRadius_mem_mainEigenvalueFinset (H : SimpleGraph V₂) [DecidableRel H.Adj] :
    H.adjSpectralRadius ∈ mainEigenvalueFinset H := by
  obtain ⟨v, hv_nn, hv1, heig⟩ := H.exists_unit_nonneg_eigenvector_adjSpectralRadius
  have hv_ne : v ≠ 0 := fun h0 ↦ by simp [h0] at hv1
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hv_ne
  have hi_pos : 0 < v i := (hv_nn i).lt_of_ne' hi
  have hsum_pos : 0 < ∑ j : V₂, v j :=
    lt_of_lt_of_le hi_pos (Finset.single_le_sum (fun j _ ↦ hv_nn j) (Finset.mem_univ i))
  rw [mem_mainEigenvalueFinset_iff, SimpleGraph.mem_mainEigenvalues_iff,
    SimpleGraph.isMainEigenvalue_iff]
  exact ⟨v, heig, hsum_pos.ne'⟩

/-- The largest zero `s_max = max 0 (max_{θ ∈ M} (-2 - θ))` of `lam * P_H(lam)`. -/
noncomputable def coronaPsiMaxZero (H : SimpleGraph V₂) : ℝ :=
  max 0 ((mainEigenvalueFinset H).sup' (nonempty_mainEigenvalueFinset H) fun θ ↦ -2 - θ)

theorem coronaPsiMaxZero_nonneg (H : SimpleGraph V₂) : 0 ≤ coronaPsiMaxZero H :=
  le_max_left _ _

theorem neg_two_sub_le_coronaPsiMaxZero (H : SimpleGraph V₂) {θ : ℝ}
    (hθ : θ ∈ mainEigenvalueFinset H) :
    -2 - θ ≤ coronaPsiMaxZero H :=
  (Finset.le_sup' (fun η ↦ -2 - η) hθ).trans (le_max_right _ _)

/-- Finite set `{0} ∪ {-2 - θ | θ ∈ mainEigenvalueFinset H}` of zeros of `lam * P_H(lam)`. -/
noncomputable def coronaZeroFinset (H : SimpleGraph V₂) : Finset ℝ := by
  classical
  exact insert 0 ((mainEigenvalueFinset H).image fun θ ↦ -2 - θ)

omit [Nonempty V₂] in
private lemma mem_coronaZeroFinset_iff (H : SimpleGraph V₂) (s : ℝ) :
    s ∈ coronaZeroFinset H ↔ s = 0 ∨ ∃ θ ∈ mainEigenvalueFinset H, -2 - θ = s := by
  classical
  simp [coronaZeroFinset]

private lemma coronaPsiMaxZero_mem_coronaZeroFinset (H : SimpleGraph V₂) :
    coronaPsiMaxZero H ∈ coronaZeroFinset H := by
  classical
  unfold coronaPsiMaxZero
  rcases max_choice 0 ((mainEigenvalueFinset H).sup' (nonempty_mainEigenvalueFinset H)
      fun θ ↦ -2 - θ) with h0 | hsup
  · rw [h0, mem_coronaZeroFinset_iff]; exact Or.inl rfl
  · rw [hsup, mem_coronaZeroFinset_iff]
    obtain ⟨θ, hθ, hθ_eq⟩ := Finset.exists_mem_eq_sup' (nonempty_mainEigenvalueFinset H)
      (fun η ↦ -2 - η)
    exact Or.inr ⟨θ, hθ, hθ_eq.symm⟩

private lemma le_coronaPsiMaxZero_of_mem_coronaZeroFinset (H : SimpleGraph V₂) {s : ℝ}
    (hs : s ∈ coronaZeroFinset H) :
    s ≤ coronaPsiMaxZero H := by
  rcases (mem_coronaZeroFinset_iff H s).mp hs with rfl | ⟨θ, hθ, rfl⟩
  · exact coronaPsiMaxZero_nonneg H
  · exact neg_two_sub_le_coronaPsiMaxZero H hθ

/-- Erasing the largest zero `coronaPsiMaxZero H` from `coronaZeroFinset H` leaves a nonempty
set because `-2 - ρ < 0 ≤ coronaPsiMaxZero H` (or `0 < coronaPsiMaxZero H`). -/
lemma nonempty_erase_coronaZeroFinset (H : SimpleGraph V₂) :
    let _ : DecidableEq ℝ := Classical.decEq ℝ
    ((coronaZeroFinset H).erase (coronaPsiMaxZero H)).Nonempty := by
  classical
  let ρ := H.adjSpectralRadius
  have hρ_mem : ρ ∈ mainEigenvalueFinset H := adjSpectralRadius_mem_mainEigenvalueFinset H
  have hρ_nn : 0 ≤ ρ := H.adjSpectralRadius_nonneg
  have hs0 : (0 : ℝ) ∈ coronaZeroFinset H := (mem_coronaZeroFinset_iff H 0).mpr (Or.inl rfl)
  have hsρ : -2 - ρ ∈ coronaZeroFinset H :=
    (mem_coronaZeroFinset_iff H _).mpr (Or.inr ⟨ρ, hρ_mem, rfl⟩)
  by_cases hmax : coronaPsiMaxZero H = 0
  · exact ⟨-2 - ρ, Finset.mem_erase.mpr ⟨by linarith, hsρ⟩⟩
  · have hpos : 0 < coronaPsiMaxZero H := (coronaPsiMaxZero_nonneg H).lt_of_ne' hmax
    exact ⟨0, Finset.mem_erase.mpr ⟨hpos.ne, hs0⟩⟩

/-- Second-largest point `s_prev < s_max` of `{0} ∪ {-2 - θ | θ ∈ M}`. -/
noncomputable def coronaPsiSecondZero (H : SimpleGraph V₂) : ℝ :=
  let _ : DecidableEq ℝ := Classical.decEq ℝ
  ((coronaZeroFinset H).erase (coronaPsiMaxZero H)).sup'
    (nonempty_erase_coronaZeroFinset H) id

private lemma coronaPsiSecondZero_lt_maxZero (H : SimpleGraph V₂) :
    coronaPsiSecondZero H < coronaPsiMaxZero H := by
  let _ : DecidableEq ℝ := Classical.decEq ℝ
  unfold coronaPsiSecondZero
  rw [Finset.sup'_lt_iff]
  intro s hs
  obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hs
  exact (le_coronaPsiMaxZero_of_mem_coronaZeroFinset H hmem).lt_of_ne hne

private lemma lt_of_mem_coronaZeroFinset_of_gt_secondZero (H : SimpleGraph V₂) {s lam : ℝ}
    (hs : s ∈ coronaZeroFinset H) (hs_ne : s ≠ coronaPsiMaxZero H)
    (hlam : coronaPsiSecondZero H < lam) :
    s < lam := by
  let _ : DecidableEq ℝ := Classical.decEq ℝ
  have hmem : s ∈ (coronaZeroFinset H).erase (coronaPsiMaxZero H) :=
    Finset.mem_erase.mpr ⟨hs_ne, hs⟩
  have hle : s ≤ coronaPsiSecondZero H := by
    unfold coronaPsiSecondZero
    exact Finset.le_sup' (f := id) hmem
  exact hle.trans_lt hlam

/-- Partial-fraction reciprocal sum `1 / lam + ∑_{θ ∈ M} w_θ / (lam + 2 + θ)` representing
`1 / coronaPsi H lam` away from `coronaZeroFinset H`. -/
noncomputable def coronaRecipSum (H : SimpleGraph V₂) (lam : ℝ) : ℝ :=
  1 / lam + ∑ θ ∈ mainEigenvalueFinset H, mainEigenvalueWeight H θ / (lam + 2 + θ)

omit [Nonempty V₂] in
private lemma coronaPsiDenomPoly_eq_mul_coronaRecipSum (H : SimpleGraph V₂) {lam : ℝ}
    (h0 : lam ≠ 0) (hm : -2 - lam ∉ mainEigenvalueFinset H) :
    coronaPsiDenomPoly H lam =
      (lam * coronaPsiNumerPoly H lam) * coronaRecipSum H lam := by
  rw [coronaPsiDenomPoly_eq_mul_sum H hm, coronaRecipSum]
  field_simp [h0]

private lemma coronaRecipSum_strictAntiOn_between (H : SimpleGraph V₂) :
    StrictAntiOn (coronaRecipSum H) (Set.Ioo (coronaPsiSecondZero H) (coronaPsiMaxZero H)) := by
  rintro a ⟨ha1, ha2⟩ b ⟨hb1, hb2⟩ hab
  unfold coronaRecipSum
  have h1 : 1 / b ≤ 1 / a := by
    by_cases hmax0 : coronaPsiMaxZero H = 0
    · have ha_neg : a < 0 := ha2.trans_eq hmax0
      have hb_neg : b < 0 := hb2.trans_eq hmax0
      have hsub : 1 / b - 1 / a < 0 := by
        rw [div_sub_div _ _ hb_neg.ne ha_neg.ne]
        exact div_neg_of_neg_of_pos (by linarith) (mul_pos_of_neg_of_neg hb_neg ha_neg)
      linarith
    · have h0_mem : (0 : ℝ) ∈ coronaZeroFinset H := (mem_coronaZeroFinset_iff H 0).mpr (Or.inl rfl)
      have ha_pos : 0 < a := lt_of_mem_coronaZeroFinset_of_gt_secondZero H h0_mem
        (Ne.symm hmax0) ha1
      exact ((one_div_lt_one_div (ha_pos.trans hab) ha_pos).mpr hab).le
  have hsum : ∑ θ ∈ mainEigenvalueFinset H, mainEigenvalueWeight H θ / (b + 2 + θ) <
      ∑ θ ∈ mainEigenvalueFinset H, mainEigenvalueWeight H θ / (a + 2 + θ) := by
    refine Finset.sum_lt_sum (fun θ hθ ↦ ?_) ?_
    · have hw := (mainEigenvalueWeight_pos H hθ).le
      by_cases hθ_max : -2 - θ = coronaPsiMaxZero H
      · have ha_neg : a + 2 + θ < 0 := by linarith
        have hb_neg : b + 2 + θ < 0 := by linarith
        have hsub : 1 / (b + 2 + θ) - 1 / (a + 2 + θ) < 0 := by
          rw [div_sub_div _ _ hb_neg.ne ha_neg.ne]
          exact div_neg_of_neg_of_pos (by linarith) (mul_pos_of_neg_of_neg hb_neg ha_neg)
        have hdiff : 1 / (b + 2 + θ) ≤ 1 / (a + 2 + θ) := by linarith
        have hmul := mul_le_mul_of_nonneg_left hdiff hw
        rwa [mul_one_div, mul_one_div] at hmul
      · have hs_mem : -2 - θ ∈ coronaZeroFinset H :=
          (mem_coronaZeroFinset_iff H _).mpr (Or.inr ⟨θ, hθ, rfl⟩)
        have ha_pos : 0 < a + 2 + θ := by
          have := lt_of_mem_coronaZeroFinset_of_gt_secondZero H hs_mem hθ_max ha1
          linarith
        have hb_pos : 0 < b + 2 + θ := by linarith
        have hdiff : 1 / (b + 2 + θ) ≤ 1 / (a + 2 + θ) :=
          ((one_div_lt_one_div hb_pos ha_pos).mpr (by linarith)).le
        have hmul := mul_le_mul_of_nonneg_left hdiff hw
        rwa [mul_one_div, mul_one_div] at hmul
    · obtain ⟨θ₀, hθ₀⟩ := nonempty_mainEigenvalueFinset H
      refine ⟨θ₀, hθ₀, ?_⟩
      have hw := mainEigenvalueWeight_pos H hθ₀
      by_cases hθ_max : -2 - θ₀ = coronaPsiMaxZero H
      · have ha_neg : a + 2 + θ₀ < 0 := by linarith
        have hb_neg : b + 2 + θ₀ < 0 := by linarith
        have hsub : 1 / (b + 2 + θ₀) - 1 / (a + 2 + θ₀) < 0 := by
          rw [div_sub_div _ _ hb_neg.ne ha_neg.ne]
          exact div_neg_of_neg_of_pos (by linarith) (mul_pos_of_neg_of_neg hb_neg ha_neg)
        have hlt : 1 / (b + 2 + θ₀) < 1 / (a + 2 + θ₀) := by linarith
        have hmul := mul_lt_mul_of_pos_left hlt hw
        rwa [mul_one_div, mul_one_div] at hmul
      · have hs_mem : -2 - θ₀ ∈ coronaZeroFinset H :=
          (mem_coronaZeroFinset_iff H _).mpr (Or.inr ⟨θ₀, hθ₀, rfl⟩)
        have ha_pos : 0 < a + 2 + θ₀ := by
          have := lt_of_mem_coronaZeroFinset_of_gt_secondZero H hs_mem hθ_max ha1
          linarith
        have hb_pos : 0 < b + 2 + θ₀ := by linarith
        have hlt : 1 / (b + 2 + θ₀) < 1 / (a + 2 + θ₀) :=
          (one_div_lt_one_div hb_pos ha_pos).mpr (by linarith)
        have hmul := mul_lt_mul_of_pos_left hlt hw
        rwa [mul_one_div, mul_one_div] at hmul
  linarith

private lemma coronaRecipSum_strictAntiOn_above (H : SimpleGraph V₂) :
    StrictAntiOn (coronaRecipSum H) (Set.Ioi (coronaPsiMaxZero H)) := by
  rintro a (ha : coronaPsiMaxZero H < a) b (hb : coronaPsiMaxZero H < b) hab
  unfold coronaRecipSum
  have ha0 : 0 < a := (coronaPsiMaxZero_nonneg H).trans_lt ha
  have hb0 : 0 < b := ha0.trans hab
  have h1 : 1 / b < 1 / a := (one_div_lt_one_div hb0 ha0).mpr hab
  have hsum : ∑ θ ∈ mainEigenvalueFinset H, mainEigenvalueWeight H θ / (b + 2 + θ) ≤
      ∑ θ ∈ mainEigenvalueFinset H, mainEigenvalueWeight H θ / (a + 2 + θ) := by
    refine Finset.sum_le_sum fun θ hθ ↦ ?_
    have hθ_le := neg_two_sub_le_coronaPsiMaxZero H hθ
    have ha_pos : 0 < a + 2 + θ := by linarith
    have hb_pos : 0 < b + 2 + θ := by linarith
    have hlt := ((one_div_lt_one_div hb_pos ha_pos).mpr (by linarith)).le
    have hmul := mul_le_mul_of_nonneg_left hlt (mainEigenvalueWeight_pos H hθ).le
    rwa [mul_one_div, mul_one_div] at hmul
  linarith

private lemma coronaRecipSum_pos_above (H : SimpleGraph V₂) {lam : ℝ}
    (hlam : coronaPsiMaxZero H < lam) :
    0 < coronaRecipSum H lam := by
  unfold coronaRecipSum
  have h0 : 0 < lam := (coronaPsiMaxZero_nonneg H).trans_lt hlam
  refine add_pos_of_pos_of_nonneg (one_div_pos.mpr h0) (Finset.sum_nonneg fun θ hθ ↦ ?_)
  have hθ_le := neg_two_sub_le_coronaPsiMaxZero H hθ
  exact div_nonneg (mainEigenvalueWeight_pos H hθ).le (by linarith)

private lemma lam_ne_zero_of_between (H : SimpleGraph V₂) {lam : ℝ}
    (h1 : coronaPsiSecondZero H < lam) (h2 : lam < coronaPsiMaxZero H) :
    lam ≠ 0 := by
  by_cases hmax0 : coronaPsiMaxZero H = 0
  · exact (h2.trans_eq hmax0).ne
  · have h0_mem : (0 : ℝ) ∈ coronaZeroFinset H := (mem_coronaZeroFinset_iff H 0).mpr (Or.inl rfl)
    exact (lt_of_mem_coronaZeroFinset_of_gt_secondZero H h0_mem (Ne.symm hmax0) h1).ne'

private lemma not_mem_main_of_between (H : SimpleGraph V₂) {lam : ℝ}
    (h1 : coronaPsiSecondZero H < lam) (h2 : lam < coronaPsiMaxZero H) :
    -2 - lam ∉ mainEigenvalueFinset H := by
  intro hm
  have hs_mem : -2 - (-2 - lam) ∈ coronaZeroFinset H :=
    (mem_coronaZeroFinset_iff H _).mpr (Or.inr ⟨-2 - lam, hm, rfl⟩)
  have hlam_mem : lam ∈ coronaZeroFinset H := by convert hs_mem using 1; ring
  exact (lt_of_mem_coronaZeroFinset_of_gt_secondZero H hlam_mem h2.ne h1).false

private lemma continuousOn_coronaRecipSum_between (H : SimpleGraph V₂) :
    ContinuousOn (coronaRecipSum H) (Set.Ioo (coronaPsiSecondZero H) (coronaPsiMaxZero H)) := by
  unfold coronaRecipSum
  refine ContinuousOn.add (ContinuousOn.div continuousOn_const continuousOn_id
    fun x hx ↦ lam_ne_zero_of_between H hx.1 hx.2) ?_
  have hsum : ∀ s : Finset ℝ,
      (∀ θ ∈ s, θ ∈ mainEigenvalueFinset H) →
      ContinuousOn (fun x : ℝ ↦ ∑ θ ∈ s, mainEigenvalueWeight H θ / (x + 2 + θ))
        (Set.Ioo (coronaPsiSecondZero H) (coronaPsiMaxZero H)) := by
    intro s hs
    classical
    induction s using Finset.induction_on with
    | empty =>
      simpa using continuousOn_const
    | @insert θ s hθ ih =>
      simp_rw [Finset.sum_insert hθ]
      refine ContinuousOn.add ?_ (ih fun η hη ↦ hs η (Finset.mem_insert_of_mem hη))
      refine ContinuousOn.div continuousOn_const
        ((continuousOn_id.add continuousOn_const).add continuousOn_const) fun x hx h0 ↦ ?_
      exact not_mem_main_of_between H hx.1 hx.2
        (by convert hs θ (Finset.mem_insert_self θ s) using 1; linarith)
  exact hsum (mainEigenvalueFinset H) fun _ hθ ↦ hθ

theorem existsUnique_root_coronaRecipSum_between (H : SimpleGraph V₂) :
    ∃! z : ℝ, z ∈ Set.Ioo (coronaPsiSecondZero H) (coronaPsiMaxZero H) ∧
      coronaRecipSum H z = 0 := by
  let _ : DecidableEq ℝ := Classical.decEq ℝ
  let s₁ := coronaPsiSecondZero H
  let s₂ := coronaPsiMaxZero H
  have hs₁₂ : s₁ < s₂ := coronaPsiSecondZero_lt_maxZero H
  have hgap : 0 < s₂ - s₁ := sub_pos.mpr hs₁₂
  let mid := (s₁ + s₂) / 2
  have hs₁_mid : s₁ < mid := by dsimp [mid]; linarith
  have hmid_s₂ : mid < s₂ := by dsimp [mid]; linarith
  let W : ℝ := 1 + ∑ θ ∈ mainEigenvalueFinset H, mainEigenvalueWeight H θ
  have hW_pos : 0 < W := add_pos_of_pos_of_nonneg zero_lt_one
    (Finset.sum_nonneg fun θ _ ↦ mainEigenvalueWeight_nonneg H θ)
  have hterm_lower_left : ∀ {x p w : ℝ}, 0 ≤ w → s₁ < x → x ≤ mid →
      (p = s₂ ∨ p ≤ s₁) → -(w * (2 / (s₂ - s₁))) ≤ w / (x - p) := by
    intro x p w hw hx1 hx2 hp
    rcases hp with rfl | hp_le
    · have hx_sub : s₂ - x ≥ (s₂ - s₁) / 2 := by dsimp [mid] at hx2; linarith
      have hx_pos : 0 < s₂ - x := by linarith
      have hinv : 1 / (s₂ - x) ≤ 2 / (s₂ - s₁) := by
        rw [div_le_div_iff₀ hx_pos hgap]; linarith
      have hmul := mul_le_mul_of_nonneg_left hinv hw
      have hdiv_eq : w / (x - s₂) = -(w * (1 / (s₂ - x))) := by
        have hne : x - s₂ ≠ 0 := by linarith
        have hne' : s₂ - x ≠ 0 := hx_pos.ne'
        field_simp; ring
      rw [hdiv_eq]
      linarith
    · have hpos : 0 ≤ w / (x - p) := div_nonneg hw (by linarith)
      have hneg : -(w * (2 / (s₂ - s₁))) ≤ 0 :=
        neg_nonpos.mpr (mul_nonneg hw (div_nonneg zero_le_two hgap.le))
      exact hneg.trans hpos
  have hpole_dich : ∀ θ ∈ mainEigenvalueFinset H, -2 - θ = s₂ ∨ -2 - θ ≤ s₁ := fun θ hθ ↦ by
    by_cases heq : -2 - θ = s₂
    · exact Or.inl heq
    · right
      have hm : -2 - θ ∈ (coronaZeroFinset H).erase s₂ :=
        Finset.mem_erase.mpr ⟨heq, (mem_coronaZeroFinset_iff H _).mpr (Or.inr ⟨θ, hθ, rfl⟩)⟩
      change -2 - θ ≤ coronaPsiSecondZero H
      unfold coronaPsiSecondZero
      exact Finset.le_sup' (f := id) hm
  have h0_dich : (0 : ℝ) = s₂ ∨ (0 : ℝ) ≤ s₁ := by
    by_cases heq : (0 : ℝ) = s₂
    · exact Or.inl heq
    · right
      have hm : (0 : ℝ) ∈ (coronaZeroFinset H).erase s₂ :=
        Finset.mem_erase.mpr ⟨heq, (mem_coronaZeroFinset_iff H 0).mpr (Or.inl rfl)⟩
      change 0 ≤ coronaPsiSecondZero H
      unfold coronaPsiSecondZero
      exact Finset.le_sup' (f := id) hm
  have hex_pos : ∃ a ∈ Set.Ioo s₁ s₂, 0 < coronaRecipSum H a := by
    have hs₁_mem : s₁ ∈ (coronaZeroFinset H).erase s₂ := by
      obtain ⟨p, hp, hp_eq⟩ := Finset.exists_mem_eq_sup' (nonempty_erase_coronaZeroFinset H) id
      have hp' : id p = s₁ := hp_eq.symm
      rw [← hp']
      exact hp
    have hs₁_zero : s₁ ∈ coronaZeroFinset H := Finset.mem_of_mem_erase hs₁_mem
    rcases (mem_coronaZeroFinset_iff H s₁).mp hs₁_zero with hs₁0 | ⟨θ₁, hθ₁, hθ₁_eq⟩
    · let K := W * (2 / (s₂ - s₁)) + 1
      have hK_pos : 0 < K := by positivity
      let δ := min ((s₂ - s₁) / 2) (1 / K)
      have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
      let a := s₁ + δ
      have ha_mid : a ≤ mid := by
        have : δ ≤ (s₂ - s₁) / 2 := min_le_left _ _
        dsimp [a, mid]; linarith
      refine ⟨a, ⟨by dsimp [a]; linarith, ha_mid.trans_lt hmid_s₂⟩, ?_⟩
      have ha_eq : a = δ := by dsimp [a]; linarith
      have h1_big : K ≤ 1 / a := by
        rw [ha_eq, le_div_iff₀ hδ_pos]
        have hle : δ ≤ 1 / K := min_le_right _ _
        exact (mul_le_mul_of_nonneg_left hle hK_pos.le).trans_eq (mul_one_div_cancel hK_pos.ne')
      have hsum_lb : -(∑ θ ∈ mainEigenvalueFinset H, mainEigenvalueWeight H θ *
          (2 / (s₂ - s₁))) ≤
          ∑ θ ∈ mainEigenvalueFinset H, mainEigenvalueWeight H θ / (a + 2 + θ) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_le_sum fun θ hθ ↦ ?_
        have hconv : a + 2 + θ = a - (-2 - θ) := by ring
        rw [hconv]
        exact hterm_lower_left (mainEigenvalueWeight_nonneg H θ)
          (by dsimp [a]; linarith) ha_mid (hpole_dich θ hθ)
      unfold coronaRecipSum
      have hW_bound : ∑ θ ∈ mainEigenvalueFinset H, mainEigenvalueWeight H θ * (2 / (s₂ - s₁)) ≤
          W * (2 / (s₂ - s₁)) := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (by dsimp [W]; linarith) (by positivity)
      linarith
    · have hw₁ : 0 < mainEigenvalueWeight H θ₁ := mainEigenvalueWeight_pos H hθ₁
      let K := W * (2 / (s₂ - s₁)) + 1
      have hK_pos : 0 < K := by positivity
      let δ := min ((s₂ - s₁) / 2) (mainEigenvalueWeight H θ₁ / K)
      have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
      let a := s₁ + δ
      have ha_mid : a ≤ mid := by
        have : δ ≤ (s₂ - s₁) / 2 := min_le_left _ _
        dsimp [a, mid]; linarith
      refine ⟨a, ⟨by dsimp [a]; linarith, ha_mid.trans_lt hmid_s₂⟩, ?_⟩
      have hθ₁_big : K ≤ mainEigenvalueWeight H θ₁ / (a + 2 + θ₁) := by
        have hden : a + 2 + θ₁ = δ := by dsimp [a]; linarith
        rw [hden, le_div_iff₀ hδ_pos]
        have hle : δ ≤ mainEigenvalueWeight H θ₁ / K := min_le_right _ _
        exact (mul_le_mul_of_nonneg_left hle hK_pos.le).trans_eq (mul_div_cancel₀ _ hK_pos.ne')
      have h0_lb : -(1 * (2 / (s₂ - s₁))) ≤ 1 / a := by
        simpa using hterm_lower_left zero_le_one (by dsimp [a]; linarith) ha_mid h0_dich
      have herase_lb : -(∑ θ ∈ (mainEigenvalueFinset H).erase θ₁,
          mainEigenvalueWeight H θ * (2 / (s₂ - s₁))) ≤
          ∑ θ ∈ (mainEigenvalueFinset H).erase θ₁, mainEigenvalueWeight H θ / (a + 2 + θ) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_le_sum fun θ hθ ↦ ?_
        have hconv : a + 2 + θ = a - (-2 - θ) := by ring
        rw [hconv]
        exact hterm_lower_left (mainEigenvalueWeight_nonneg H θ)
          (by dsimp [a]; linarith) ha_mid (hpole_dich θ (Finset.mem_of_mem_erase hθ))
      have hsplit := (Finset.add_sum_erase (mainEigenvalueFinset H)
        (fun θ ↦ mainEigenvalueWeight H θ / (a + 2 + θ)) hθ₁).symm
      have herase_le : ∑ θ ∈ (mainEigenvalueFinset H).erase θ₁,
          mainEigenvalueWeight H θ * (2 / (s₂ - s₁)) ≤
          (∑ θ ∈ mainEigenvalueFinset H, mainEigenvalueWeight H θ) * (2 / (s₂ - s₁)) := by
        rw [Finset.sum_mul]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
          fun _ _ _ ↦ mul_nonneg (mainEigenvalueWeight_nonneg H _) (by positivity)
      unfold coronaRecipSum
      rw [hsplit]
      dsimp [K, W] at hθ₁_big
      linarith
  obtain ⟨a, ⟨ha1, ha2⟩, ha_pos⟩ := hex_pos
  have hex_neg : ∃ b ∈ Set.Ioo a s₂, coronaRecipSum H b < 0 := by
    let mid' := max a mid
    have hmid'_lt : mid' < s₂ := max_lt ha2 hmid_s₂
    have ha_le_mid' : a ≤ mid' := le_max_left _ _
    have hmid_le_mid' : mid ≤ mid' := le_max_right _ _
    have hterm_upper_right : ∀ {x p w : ℝ}, 0 ≤ w → mid ≤ x → x < s₂ →
        (p = s₂ ∨ p ≤ s₁) → w / (x - p) ≤ w * (2 / (s₂ - s₁)) := by
      intro x p w hw hx1 hx2 hp
      rcases hp with rfl | hp_le
      · have hneg : w / (x - s₂) ≤ 0 := div_nonpos_of_nonneg_of_nonpos hw (by linarith)
        exact hneg.trans (mul_nonneg hw (by positivity))
      · have hx_sub : x - p ≥ (s₂ - s₁) / 2 := by dsimp [mid] at hx1; linarith
        have hx_pos : 0 < x - p := by linarith
        have hinv : 1 / (x - p) ≤ 2 / (s₂ - s₁) := by
          rw [div_le_div_iff₀ hx_pos hgap]; linarith
        have hmul := mul_le_mul_of_nonneg_left hinv hw
        rwa [mul_one_div] at hmul
    have hs₂_mem : s₂ ∈ coronaZeroFinset H := coronaPsiMaxZero_mem_coronaZeroFinset H
    rcases (mem_coronaZeroFinset_iff H s₂).mp hs₂_mem with hs₂0 | ⟨θ₂, hθ₂, hθ₂_eq⟩
    · let K := W * (2 / (s₂ - s₁)) + 1
      have hK_pos : 0 < K := by positivity
      let δ := min ((s₂ - mid') / 2) (1 / K)
      have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
      let b := s₂ - δ
      have hb_ge_mid' : mid' < b := by
        have : δ ≤ (s₂ - mid') / 2 := min_le_left _ _
        dsimp [b]; linarith
      refine ⟨b, ⟨ha_le_mid'.trans_lt hb_ge_mid', by dsimp [b]; linarith⟩, ?_⟩
      have hb_eq : b = -δ := by dsimp [b]; linarith
      have h1_neg : 1 / b ≤ -K := by
        have hpos_div : K ≤ 1 / δ := by
          rw [le_div_iff₀ hδ_pos]
          have hle : δ ≤ 1 / K := min_le_right _ _
          exact (mul_le_mul_of_nonneg_left hle hK_pos.le).trans_eq (mul_one_div_cancel hK_pos.ne')
        have hneg_eq : 1 / b = -(1 / δ) := by rw [hb_eq, div_neg]
        linarith
      have hsum_ub : ∑ θ ∈ mainEigenvalueFinset H, mainEigenvalueWeight H θ / (b + 2 + θ) ≤
          (∑ θ ∈ mainEigenvalueFinset H, mainEigenvalueWeight H θ) * (2 / (s₂ - s₁)) := by
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun θ hθ ↦ ?_
        have hconv : b + 2 + θ = b - (-2 - θ) := by ring
        rw [hconv]
        exact hterm_upper_right (mainEigenvalueWeight_nonneg H θ)
          (hmid_le_mid'.trans hb_ge_mid'.le) (by dsimp [b]; linarith) (hpole_dich θ hθ)
      unfold coronaRecipSum
      have hW_eq : K = (1 + ∑ θ ∈ mainEigenvalueFinset H, mainEigenvalueWeight H θ) *
          (2 / (s₂ - s₁)) + 1 := rfl
      have hring : ((1 + ∑ θ ∈ mainEigenvalueFinset H, mainEigenvalueWeight H θ) *
          (2 / (s₂ - s₁)) + 1) =
          (∑ θ ∈ mainEigenvalueFinset H, mainEigenvalueWeight H θ) * (2 / (s₂ - s₁)) +
            (2 / (s₂ - s₁) + 1) := by ring
      have hpos2 : 0 < 2 / (s₂ - s₁) + 1 := by positivity
      rw [hW_eq, hring] at h1_neg
      linarith
    · have hw₂ : 0 < mainEigenvalueWeight H θ₂ := mainEigenvalueWeight_pos H hθ₂
      let K := W * (2 / (s₂ - s₁)) + 1
      have hK_pos : 0 < K := by positivity
      let δ := min ((s₂ - mid') / 2) (mainEigenvalueWeight H θ₂ / K)
      have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
      let b := s₂ - δ
      have hb_ge_mid' : mid' < b := by
        have : δ ≤ (s₂ - mid') / 2 := min_le_left _ _
        dsimp [b]; linarith
      refine ⟨b, ⟨ha_le_mid'.trans_lt hb_ge_mid', by dsimp [b]; linarith⟩, ?_⟩
      have hθ₂_neg : mainEigenvalueWeight H θ₂ / (b + 2 + θ₂) ≤ -K := by
        have hden : b + 2 + θ₂ = -δ := by dsimp [b]; linarith
        have hpos_div : K ≤ mainEigenvalueWeight H θ₂ / δ := by
          rw [le_div_iff₀ hδ_pos]
          have hle : δ ≤ mainEigenvalueWeight H θ₂ / K := min_le_right _ _
          exact (mul_le_mul_of_nonneg_left hle hK_pos.le).trans_eq (mul_div_cancel₀ _ hK_pos.ne')
        rw [hden, div_neg]
        linarith
      have h0_ub : 1 / b ≤ 1 * (2 / (s₂ - s₁)) := by
        simpa using hterm_upper_right zero_le_one (hmid_le_mid'.trans hb_ge_mid'.le)
          (by dsimp [b]; linarith) h0_dich
      have herase_ub : ∑ θ ∈ (mainEigenvalueFinset H).erase θ₂,
          mainEigenvalueWeight H θ / (b + 2 + θ) ≤
          (∑ θ ∈ mainEigenvalueFinset H, mainEigenvalueWeight H θ) * (2 / (s₂ - s₁)) := by
        calc
          ∑ θ ∈ (mainEigenvalueFinset H).erase θ₂, mainEigenvalueWeight H θ / (b + 2 + θ)
            ≤ ∑ θ ∈ (mainEigenvalueFinset H).erase θ₂,
                mainEigenvalueWeight H θ * (2 / (s₂ - s₁)) := by
              refine Finset.sum_le_sum fun θ hθ ↦ ?_
              have hconv : b + 2 + θ = b - (-2 - θ) := by ring
              rw [hconv]
              exact hterm_upper_right (mainEigenvalueWeight_nonneg H θ)
                (hmid_le_mid'.trans hb_ge_mid'.le) (by dsimp [b]; linarith)
                (hpole_dich θ (Finset.mem_of_mem_erase hθ))
          _ ≤ (∑ θ ∈ mainEigenvalueFinset H, mainEigenvalueWeight H θ) * (2 / (s₂ - s₁)) := by
              rw [Finset.sum_mul]
              exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
                fun _ _ _ ↦ mul_nonneg (mainEigenvalueWeight_nonneg H _) (by positivity)
      have hsplit := (Finset.add_sum_erase (mainEigenvalueFinset H)
        (fun θ ↦ mainEigenvalueWeight H θ / (b + 2 + θ)) hθ₂).symm
      unfold coronaRecipSum
      rw [hsplit]
      have hW_eq : K = (1 + ∑ θ ∈ mainEigenvalueFinset H, mainEigenvalueWeight H θ) *
          (2 / (s₂ - s₁)) + 1 := rfl
      rw [hW_eq] at hθ₂_neg
      linarith
  obtain ⟨b, ⟨hab, hb2⟩, hb_neg⟩ := hex_neg
  have hIcc_sub : Set.Icc a b ⊆ Set.Ioo s₁ s₂ := fun x hx ↦
    ⟨ha1.trans_le hx.1, hx.2.trans_lt hb2⟩
  have hcont : ContinuousOn (coronaRecipSum H) (Set.Icc a b) :=
    (continuousOn_coronaRecipSum_between H).mono hIcc_sub
  have h0_mem : (0 : ℝ) ∈ Set.Icc (coronaRecipSum H b) (coronaRecipSum H a) :=
    ⟨hb_neg.le, ha_pos.le⟩
  obtain ⟨z, hz_Icc, hz_eq⟩ := intermediate_value_Icc' hab.le hcont h0_mem
  refine ⟨z, ⟨hIcc_sub hz_Icc, hz_eq⟩, fun z' ⟨hz'_Ioo, hz'_eq⟩ ↦ ?_⟩
  have hanti := coronaRecipSum_strictAntiOn_between H
  rcases lt_trichotomy z' z with hlt | rfl | hgt
  · have := hanti hz'_Ioo (hIcc_sub hz_Icc) hlt
    linarith
  · rfl
  · have := hanti (hIcc_sub hz_Icc) hz'_Ioo hgt
    linarith

/-- The largest pole `z_max < s_max` of the rational function `coronaPsi H`, defined as the unique
zero of `coronaRecipSum H` in `(s_prev, s_max)` (which is also the largest root of
`Q_H(lam) = 0`). -/
noncomputable def coronaPsiPole (H : SimpleGraph V₂) : ℝ :=
  (existsUnique_root_coronaRecipSum_between H).choose

private lemma coronaPsiPole_spec (H : SimpleGraph V₂) :
    coronaPsiPole H ∈ Set.Ioo (coronaPsiSecondZero H) (coronaPsiMaxZero H) ∧
      coronaRecipSum H (coronaPsiPole H) = 0 :=
  (existsUnique_root_coronaRecipSum_between H).choose_spec.1

theorem coronaPsiSecondZero_lt_pole (H : SimpleGraph V₂) :
    coronaPsiSecondZero H < coronaPsiPole H :=
  (coronaPsiPole_spec H).1.1

/-- The greatest pole `coronaPsiPole H` lies strictly below `coronaPsiMaxZero H`. -/
theorem coronaPsiPole_lt_maxZero (H : SimpleGraph V₂) :
    coronaPsiPole H < coronaPsiMaxZero H :=
  (coronaPsiPole_spec H).1.2

private lemma coronaRecipSum_neg_between_pole_and_maxZero (H : SimpleGraph V₂) {lam : ℝ}
    (h1 : coronaPsiPole H < lam) (h2 : lam < coronaPsiMaxZero H) :
    coronaRecipSum H lam < 0 := by
  have hp := coronaPsiPole_spec H
  have hlt := coronaRecipSum_strictAntiOn_between H hp.1
    ⟨(coronaPsiSecondZero_lt_pole H).trans h1, h2⟩ h1
  linarith [hp.2]

/-- `Q_H(coronaPsiPole H) = 0`. -/
theorem coronaPsiDenomPoly_coronaPsiPole (H : SimpleGraph V₂) :
    coronaPsiDenomPoly H (coronaPsiPole H) = 0 := by
  have hp := coronaPsiPole_spec H
  rw [coronaPsiDenomPoly_eq_mul_coronaRecipSum H
    (lam_ne_zero_of_between H hp.1.1 hp.1.2) (not_mem_main_of_between H hp.1.1 hp.1.2),
    hp.2, mul_zero]

private lemma lam_ne_zero_and_not_mem_main_of_gt_pole (H : SimpleGraph V₂) {lam : ℝ}
    (hpole : coronaPsiPole H < lam) (hne : lam ≠ coronaPsiMaxZero H) :
    lam ≠ 0 ∧ -2 - lam ∉ mainEigenvalueFinset H := by
  have hprev : coronaPsiSecondZero H < lam := (coronaPsiSecondZero_lt_pole H).trans hpole
  constructor
  · intro h0
    have hmem : (0 : ℝ) ∈ coronaZeroFinset H := (mem_coronaZeroFinset_iff H 0).mpr (Or.inl rfl)
    have hne' : (0 : ℝ) ≠ coronaPsiMaxZero H := h0 ▸ hne
    have hlt := lt_of_mem_coronaZeroFinset_of_gt_secondZero H hmem hne' hprev
    linarith
  · intro hm
    have hmem : lam ∈ coronaZeroFinset H :=
      (mem_coronaZeroFinset_iff H lam).mpr (Or.inr ⟨-2 - lam, hm, by ring⟩)
    have hlt := lt_of_mem_coronaZeroFinset_of_gt_secondZero H hmem hne hprev
    exact lt_irrefl lam hlt

private lemma coronaPsi_eq_inv_coronaRecipSum (H : SimpleGraph V₂) {lam : ℝ}
    (hpole : coronaPsiPole H < lam) (hne : lam ≠ coronaPsiMaxZero H) :
    coronaPsi H lam = (coronaRecipSum H lam)⁻¹ := by
  obtain ⟨h0, hm⟩ := lam_ne_zero_and_not_mem_main_of_gt_pole H hpole hne
  have hp_ne : coronaPsiNumerPoly H lam ≠ 0 := coronaPsiNumerPoly_ne_zero_of_not_mem_main H hm
  have hlamp_ne : lam * coronaPsiNumerPoly H lam ≠ 0 := mul_ne_zero h0 hp_ne
  rw [coronaPsi_def, coronaPsiDenomPoly_eq_mul_coronaRecipSum H h0 hm, div_mul_eq_div_div,
    div_self hlamp_ne, one_div]

private lemma coronaRecipSum_ne_zero_of_gt_pole (H : SimpleGraph V₂) {lam : ℝ}
    (hpole : coronaPsiPole H < lam) (hne : lam ≠ coronaPsiMaxZero H) :
    coronaRecipSum H lam ≠ 0 := by
  rcases hne.lt_or_gt with hlt | hgt
  · exact (coronaRecipSum_neg_between_pole_and_maxZero H hpole hlt).ne
  · exact (coronaRecipSum_pos_above H hgt).ne'

/-- For all `lam > coronaPsiPole H` with `lam ≠ coronaPsiMaxZero H`, `Q_H(lam) ≠ 0`. -/
theorem coronaPsiDenomPoly_ne_zero_of_gt_pole_ne_maxZero (H : SimpleGraph V₂) {lam : ℝ}
    (hpole : coronaPsiPole H < lam) (hne : lam ≠ coronaPsiMaxZero H) :
    coronaPsiDenomPoly H lam ≠ 0 := by
  obtain ⟨h0, hm⟩ := lam_ne_zero_and_not_mem_main_of_gt_pole H hpole hne
  rw [coronaPsiDenomPoly_eq_mul_coronaRecipSum H h0 hm]
  exact mul_ne_zero (mul_ne_zero h0 (coronaPsiNumerPoly_ne_zero_of_not_mem_main H hm))
    (coronaRecipSum_ne_zero_of_gt_pole H hpole hne)

/-- For all `lam > coronaPsiMaxZero H`, `0 < Q_H(lam)`. -/
theorem coronaPsiDenomPoly_pos_of_gt_maxZero (H : SimpleGraph V₂) {lam : ℝ}
    (hgt : coronaPsiMaxZero H < lam) :
    0 < coronaPsiDenomPoly H lam := by
  have hpole : coronaPsiPole H < lam := (coronaPsiPole_lt_maxZero H).trans hgt
  obtain ⟨h0, hm⟩ := lam_ne_zero_and_not_mem_main_of_gt_pole H hpole hgt.ne'
  rw [coronaPsiDenomPoly_eq_mul_coronaRecipSum H h0 hm]
  have hlam_pos : 0 < lam := (coronaPsiMaxZero_nonneg H).trans_lt hgt
  have hP_pos : 0 < coronaPsiNumerPoly H lam := by
    refine Finset.prod_pos fun θ hθ ↦ ?_
    have := neg_two_sub_le_coronaPsiMaxZero H hθ
    linarith
  exact mul_pos (mul_pos hlam_pos hP_pos) (coronaRecipSum_pos_above H hgt)

private lemma coronaPsiDenomPoly_pos_at_maxZero_of_pos (H : SimpleGraph V₂)
    (hs₂_pos : 0 < coronaPsiMaxZero H) :
    0 < coronaPsiDenomPoly H (coronaPsiMaxZero H) := by
  classical
  let s₂ := coronaPsiMaxZero H
  obtain ⟨θ₂, hθ₂, hθ₂_eq⟩ : ∃ θ ∈ mainEigenvalueFinset H, -2 - θ = s₂ := by
    rcases (mem_coronaZeroFinset_iff H s₂).mp (coronaPsiMaxZero_mem_coronaZeroFinset H)
        with h0 | hex
    · linarith
    · exact hex
  have hP0 : coronaPsiNumerPoly H s₂ = 0 := by
    rw [coronaPsiNumerPoly_def]
    exact Finset.prod_eq_zero hθ₂ (by linarith)
  rw [coronaPsiDenomPoly_def]
  change 0 < coronaPsiNumerPoly H s₂ + s₂ * ∑ θ ∈ mainEigenvalueFinset H,
    mainEigenvalueWeight H θ * ∏ η ∈ (mainEigenvalueFinset H).erase θ, (s₂ + 2 + η)
  rw [hP0, zero_add]
  refine mul_pos hs₂_pos ?_
  have hnonneg : ∀ θ ∈ mainEigenvalueFinset H,
      0 ≤ mainEigenvalueWeight H θ *
        ∏ η ∈ (mainEigenvalueFinset H).erase θ, (s₂ + 2 + η) := by
    intro θ _
    refine mul_nonneg (mainEigenvalueWeight_nonneg H θ) (Finset.prod_nonneg fun η hη ↦ ?_)
    have := neg_two_sub_le_coronaPsiMaxZero H (Finset.mem_of_mem_erase hη)
    linarith [show s₂ = coronaPsiMaxZero H from rfl]
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum hnonneg hθ₂)
  refine mul_pos (mainEigenvalueWeight_pos H hθ₂) (Finset.prod_pos fun η hη ↦ ?_)
  obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hη
  have hle := neg_two_sub_le_coronaPsiMaxZero H hmem
  have hne' : -2 - η ≠ s₂ := fun heq ↦ hne (by linarith)
  have hlt' : -2 - η < s₂ := lt_of_le_of_ne hle hne'
  linarith

/-- When `s_max > 0` or `-2 ∉ mainEigenvalueFinset H`, `0 < Q_H(lam)` on the entire ray
`(coronaPsiPole H, +∞)`. -/
theorem coronaPsiDenomPoly_pos_of_gt_pole (H : SimpleGraph V₂)
    (hreg : 0 < coronaPsiMaxZero H ∨ -2 ∉ mainEigenvalueFinset H) {lam : ℝ}
    (hpole : coronaPsiPole H < lam) :
    0 < coronaPsiDenomPoly H lam := by
  classical
  have hsmax_pos : 0 < coronaPsiDenomPoly H (coronaPsiMaxZero H) := by
    rcases hreg with hs₂_pos | hm2
    · exact coronaPsiDenomPoly_pos_at_maxZero_of_pos H hs₂_pos
    · rcases (coronaPsiMaxZero_nonneg H).eq_or_lt with hs₂0 | hs₂_pos
      · rw [coronaPsiDenomPoly_def, coronaPsiNumerPoly_def, ← hs₂0, zero_mul, add_zero]
        refine Finset.prod_pos fun θ hθ ↦ ?_
        have hle := neg_two_sub_le_coronaPsiMaxZero H hθ
        have hne : θ ≠ -2 := fun heq ↦ hm2 (heq ▸ hθ)
        have hlt' : -2 - θ < 0 := lt_of_le_of_ne (by linarith [hs₂0]) fun heq ↦ hne (by linarith)
        linarith
      · exact coronaPsiDenomPoly_pos_at_maxZero_of_pos H hs₂_pos
  rcases lt_trichotomy lam (coronaPsiMaxZero H) with hlt | rfl | hgt
  · have hcont : Continuous (coronaPsiDenomPoly H) := continuous_coronaPsiDenomPoly H
    by_contra hle
    push Not at hle
    have h0_mem : (0 : ℝ) ∈ Set.Icc (coronaPsiDenomPoly H lam)
        (coronaPsiDenomPoly H (coronaPsiMaxZero H)) := ⟨hle, hsmax_pos.le⟩
    obtain ⟨c, hc_Icc, hc_eq⟩ := intermediate_value_Icc hlt.le hcont.continuousOn h0_mem
    rcases eq_or_lt_of_le hc_Icc.2 with rfl | hc_lt
    · linarith [hsmax_pos]
    · exact coronaPsiDenomPoly_ne_zero_of_gt_pole_ne_maxZero H (hpole.trans_le hc_Icc.1) hc_lt.ne
        hc_eq
  · exact hsmax_pos
  · exact coronaPsiDenomPoly_pos_of_gt_maxZero H hgt

@[simp]
theorem coronaPsi_maxZero (H : SimpleGraph V₂) :
    coronaPsi H (coronaPsiMaxZero H) = 0 := by
  rcases (mem_coronaZeroFinset_iff H (coronaPsiMaxZero H)).mp
      (coronaPsiMaxZero_mem_coronaZeroFinset H) with h0 | ⟨θ, hθ, hθ_eq⟩
  · simp [coronaPsi_def, h0]
  · have hP0 : coronaPsiNumerPoly H (coronaPsiMaxZero H) = 0 := by
      rw [coronaPsiNumerPoly_def]
      exact Finset.prod_eq_zero hθ (by linarith)
    simp [coronaPsi_def, hP0]

theorem coronaPsi_neg_between (H : SimpleGraph V₂) {lam : ℝ}
    (h1 : coronaPsiPole H < lam) (h2 : lam < coronaPsiMaxZero H) :
    coronaPsi H lam < 0 := by
  rw [coronaPsi_eq_inv_coronaRecipSum H h1 h2.ne, inv_lt_zero]
  exact coronaRecipSum_neg_between_pole_and_maxZero H h1 h2

theorem coronaPsi_pos_above (H : SimpleGraph V₂) {lam : ℝ}
    (h : coronaPsiMaxZero H < lam) :
    0 < coronaPsi H lam := by
  rw [coronaPsi_eq_inv_coronaRecipSum H ((coronaPsiPole_lt_maxZero H).trans h) h.ne', inv_pos]
  exact coronaRecipSum_pos_above H h

private lemma continuousWithinAt_coronaPsi_zero_of_neg_two_mem (H : SimpleGraph V₂)
    (hs₂0 : coronaPsiMaxZero H = 0) (hm2 : (-2 : ℝ) ∈ mainEigenvalueFinset H) :
    ContinuousWithinAt (coronaPsi H) (Set.Ioi (coronaPsiPole H)) 0 := by
  classical
  let M' := (mainEigenvalueFinset H).erase (-2)
  let P' : ℝ → ℝ := fun x ↦ ∏ θ ∈ M', (x + 2 + θ)
  let Q' : ℝ → ℝ := fun x ↦
    (1 + mainEigenvalueWeight H (-2)) * P' x +
      x * ∑ θ ∈ M', mainEigenvalueWeight H θ * ∏ η ∈ M'.erase θ, (x + 2 + η)
  have hP'0 : 0 < P' 0 := by
    dsimp [P']
    refine Finset.prod_pos fun θ hθ ↦ ?_
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hθ
    have hle := neg_two_sub_le_coronaPsiMaxZero H hmem
    have hlt' : -2 - θ < 0 := lt_of_le_of_ne (by linarith [hs₂0]) fun h0 ↦ hne (by linarith)
    linarith
  have hQ'0 : Q' 0 ≠ 0 := by
    dsimp [Q']
    rw [zero_mul, add_zero]
    exact (mul_pos (by linarith [mainEigenvalueWeight_pos H hm2]) hP'0).ne'
  let g : ℝ → ℝ := fun x ↦ (x * P' x) / Q' x
  have hg_cont : ContinuousAt g 0 := by
    refine ContinuousAt.div ?_ ?_ hQ'0
    · dsimp [P']; fun_prop
    · dsimp [Q', P']; fun_prop
  have hev : ∀ᶠ x in nhdsWithin 0 (Set.Ioi (coronaPsiPole H)), coronaPsi H x = g x := by
    filter_upwards [self_mem_nhdsWithin] with x _
    by_cases hx0 : x = 0
    · simp [hx0, g, coronaPsi_def]
    · have hP_eq : coronaPsiNumerPoly H x = x * P' x := by
        rw [coronaPsiNumerPoly_def,
          ← Finset.mul_prod_erase (mainEigenvalueFinset H) (fun θ ↦ x + 2 + θ) hm2]
        simp [P', M']
      have hQ_eq : coronaPsiDenomPoly H x = x * Q' x := by
        rw [coronaPsiDenomPoly_def, hP_eq]
        have hsum_split := (Finset.add_sum_erase (mainEigenvalueFinset H)
          (fun θ ↦ mainEigenvalueWeight H θ *
            ∏ η ∈ (mainEigenvalueFinset H).erase θ, (x + 2 + η)) hm2).symm
        rw [hsum_split]
        have hinner : ∑ θ ∈ M', mainEigenvalueWeight H θ *
            ∏ η ∈ (mainEigenvalueFinset H).erase θ, (x + 2 + η) =
            x * ∑ θ ∈ M', mainEigenvalueWeight H θ * ∏ η ∈ M'.erase θ, (x + 2 + η) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun θ hθ ↦ ?_
          have hne : (-2 : ℝ) ≠ θ := (Finset.mem_erase.mp hθ).1.symm
          have hm2_mem : (-2 : ℝ) ∈ (mainEigenvalueFinset H).erase θ :=
            Finset.mem_erase.mpr ⟨hne, hm2⟩
          have hprod_split := (Finset.mul_prod_erase ((mainEigenvalueFinset H).erase θ)
            (fun η ↦ x + 2 + η) hm2_mem).symm
          have herase_comm : ((mainEigenvalueFinset H).erase θ).erase (-2) = M'.erase θ := by
            ext η; simp only [Finset.mem_erase, M']; tauto
          rw [hprod_split, herase_comm]
          have hx2 : x + 2 + (-2 : ℝ) = x := by ring
          rw [hx2]
          ring
        dsimp [Q', P']
        rw [hinner]
        ring
      dsimp [g]
      rw [coronaPsi_def, hP_eq, hQ_eq]
      field_simp [hx0]
  exact hg_cont.continuousWithinAt.congr_of_eventuallyEq hev (by simp [g, coronaPsi_def])

private lemma continuousWithinAt_coronaPsi_maxZero (H : SimpleGraph V₂) :
    ContinuousWithinAt (coronaPsi H) (Set.Ioi (coronaPsiPole H)) (coronaPsiMaxZero H) := by
  by_cases hreg : 0 < coronaPsiMaxZero H ∨ -2 ∉ mainEigenvalueFinset H
  · have hQ_pos : 0 < coronaPsiDenomPoly H (coronaPsiMaxZero H) :=
      coronaPsiDenomPoly_pos_of_gt_pole H hreg (coronaPsiPole_lt_maxZero H)
    refine (ContinuousAt.div ?_ ?_ hQ_pos.ne').continuousWithinAt
    · exact (continuous_id.mul (continuous_coronaPsiNumerPoly H)).continuousAt
    · exact (continuous_coronaPsiDenomPoly H).continuousAt
  · push Not at hreg
    have hs₂0 : coronaPsiMaxZero H = 0 := le_antisymm hreg.1 (coronaPsiMaxZero_nonneg H)
    rw [hs₂0]
    exact continuousWithinAt_coronaPsi_zero_of_neg_two_mem H hs₂0 hreg.2

/-- Continuity of `coronaPsi H` on the entire ray `(coronaPsiPole H, +∞)`. -/
theorem continuousOn_coronaPsi_Ioi_pole (H : SimpleGraph V₂) :
    ContinuousOn (coronaPsi H) (Set.Ioi (coronaPsiPole H)) := by
  intro x (hx : coronaPsiPole H < x)
  by_cases hx_eq : x = coronaPsiMaxZero H
  · rw [hx_eq]
    exact continuousWithinAt_coronaPsi_maxZero H
  · refine (ContinuousAt.div ?_ ?_
        (coronaPsiDenomPoly_ne_zero_of_gt_pole_ne_maxZero H hx hx_eq)).continuousWithinAt
    · exact (continuous_id.mul (continuous_coronaPsiNumerPoly H)).continuousAt
    · exact (continuous_coronaPsiDenomPoly H).continuousAt

/-- Strict monotonicity of `coronaPsi H` on `(coronaPsiPole H, +∞)`. -/
theorem strictMonoOn_coronaPsi_Ioi_pole (H : SimpleGraph V₂) :
    StrictMonoOn (coronaPsi H) (Set.Ioi (coronaPsiPole H)) := by
  rintro a (ha : coronaPsiPole H < a) b (hb : coronaPsiPole H < b) hab
  rcases lt_trichotomy a (coronaPsiMaxZero H) with ha_lt | rfl | ha_gt
  · rcases lt_trichotomy b (coronaPsiMaxZero H) with hb_lt | rfl | hb_gt
    · rw [coronaPsi_eq_inv_coronaRecipSum H ha ha_lt.ne,
        coronaPsi_eq_inv_coronaRecipSum H hb hb_lt.ne]
      have har := coronaRecipSum_neg_between_pole_and_maxZero H ha ha_lt
      have hbr := coronaRecipSum_neg_between_pole_and_maxZero H hb hb_lt
      have hanti := coronaRecipSum_strictAntiOn_between H
        ⟨(coronaPsiSecondZero_lt_pole H).trans ha, ha_lt⟩
        ⟨(coronaPsiSecondZero_lt_pole H).trans hb, hb_lt⟩ hab
      exact (inv_lt_inv_of_neg har hbr).mpr hanti
    · rw [coronaPsi_maxZero]
      exact coronaPsi_neg_between H ha ha_lt
    · exact (coronaPsi_neg_between H ha ha_lt).trans (coronaPsi_pos_above H hb_gt)
  · rw [coronaPsi_maxZero]
    exact coronaPsi_pos_above H hab
  · have hb_gt : coronaPsiMaxZero H < b := ha_gt.trans hab
    rw [coronaPsi_eq_inv_coronaRecipSum H ha ha_gt.ne',
      coronaPsi_eq_inv_coronaRecipSum H hb hb_gt.ne']
    have hbr := coronaRecipSum_pos_above H hb_gt
    have hanti := coronaRecipSum_strictAntiOn_above H ha_gt hb_gt hab
    exact (inv_lt_inv₀ (coronaRecipSum_pos_above H ha_gt) hbr).mpr hanti

theorem existsUnique_coronaPsi_eq (H : SimpleGraph V₂) (q : ℝ) :
    ∃! lam : ℝ, coronaPsiPole H < lam ∧ coronaPsi H lam = q ∧
      ∀ lam' : ℝ, coronaPsi H lam' = q → lam' ≤ lam := by
  have hex : ∃ lam : ℝ, coronaPsiPole H < lam ∧ coronaPsi H lam = q := by
    rcases lt_trichotomy q 0 with hq_neg | rfl | hq_pos
    · let s₂ := coronaPsiMaxZero H
      let z := coronaPsiPole H
      have hz_s₂ : z < s₂ := coronaPsiPole_lt_maxZero H
      have ha_ex : ∃ a ∈ Set.Ioo z s₂, coronaPsi H a ≤ q := by
        have hz_cont : ContinuousAt (coronaRecipSum H) z := by
          have hz_Ioo := (coronaPsiPole_spec H).1
          unfold coronaRecipSum
          refine ContinuousAt.add (ContinuousAt.div continuousAt_const continuousAt_id
            (lam_ne_zero_of_between H hz_Ioo.1 hz_Ioo.2)) ?_
          have hsum : ∀ s : Finset ℝ,
              (∀ θ ∈ s, θ ∈ mainEigenvalueFinset H) →
              ContinuousAt (fun x : ℝ ↦ ∑ θ ∈ s, mainEigenvalueWeight H θ / (x + 2 + θ)) z := by
            intro s hs
            classical
            induction s using Finset.induction_on with
            | empty =>
              simpa using continuousAt_const
            | @insert θ s hθ ih =>
              simp_rw [Finset.sum_insert hθ]
              refine ContinuousAt.add ?_ (ih fun η hη ↦ hs η (Finset.mem_insert_of_mem hη))
              refine ContinuousAt.div continuousAt_const
                ((continuousAt_id.add continuousAt_const).add continuousAt_const) fun h0 ↦ ?_
              exact not_mem_main_of_between H hz_Ioo.1 hz_Ioo.2
                (by convert hs θ (Finset.mem_insert_self θ s) using 1; linarith)
          exact hsum (mainEigenvalueFinset H) fun _ hθ ↦ hθ
        have hlt_eps : 0 < (-q)⁻¹ := inv_pos.mpr (neg_pos.mpr hq_neg)
        have hnhds : ∀ᶠ x in nhds z, |coronaRecipSum H x - 0| < (-q)⁻¹ := by
          have h0 : coronaRecipSum H z = 0 := (coronaPsiPole_spec H).2
          rw [← h0]
          exact hz_cont.tendsto.eventually (Metric.ball_mem_nhds _ hlt_eps)
        obtain ⟨δ, hδ_pos, hball⟩ := Metric.eventually_nhds_iff.mp hnhds
        let a := z + min (δ / 2) ((s₂ - z) / 2)
        have ha_gt : z < a := by
          have : 0 < min (δ / 2) ((s₂ - z) / 2) := lt_min (half_pos hδ_pos) (by linarith)
          dsimp [a]; linarith
        have ha_lt : a < s₂ := by
          have : min (δ / 2) ((s₂ - z) / 2) ≤ (s₂ - z) / 2 := min_le_right _ _
          dsimp [a]; linarith
        have ha_dist : dist a z < δ := by
          rw [Real.dist_eq]
          have : min (δ / 2) ((s₂ - z) / 2) ≤ δ / 2 := min_le_left _ _
          have hpos : 0 < min (δ / 2) ((s₂ - z) / 2) := lt_min (half_pos hδ_pos) (by linarith)
          rw [show a - z = min (δ / 2) ((s₂ - z) / 2) by dsimp [a]; ring, abs_of_pos hpos]
          linarith
        have hrec_abs : |coronaRecipSum H a| < (-q)⁻¹ := by simpa using hball ha_dist
        have hrec_neg : coronaRecipSum H a < 0 :=
          coronaRecipSum_neg_between_pole_and_maxZero H ha_gt ha_lt
        have hrec_abs_lt : -coronaRecipSum H a < (-q)⁻¹ := by
          rw [abs_of_neg hrec_neg] at hrec_abs; exact hrec_abs
        refine ⟨a, ⟨ha_gt, ha_lt⟩, ?_⟩
        rw [coronaPsi_eq_inv_coronaRecipSum H ha_gt ha_lt.ne]
        have hq_inv : (coronaRecipSum H a)⁻¹ < q := by
          have h1 : q⁻¹ < coronaRecipSum H a := by
            have h2 : -((-q)⁻¹) < -(-coronaRecipSum H a) := neg_lt_neg hrec_abs_lt
            rwa [neg_neg, ← inv_neg, neg_neg] at h2
          exact (inv_lt_inv_of_neg hrec_neg (inv_lt_zero.mpr hq_neg)).mpr h1 |>.trans_eq (inv_inv q)
        exact hq_inv.le
      obtain ⟨a, ⟨ha1, ha2⟩, ha_le⟩ := ha_ex
      have hsub : Set.Icc a s₂ ⊆ Set.Ioi z := fun x hx ↦ ha1.trans_le hx.1
      have hcont : ContinuousOn (coronaPsi H) (Set.Icc a s₂) :=
        (continuousOn_coronaPsi_Ioi_pole H).mono hsub
      have hq_mem : q ∈ Set.Icc (coronaPsi H a) (coronaPsi H s₂) := by
        rw [coronaPsi_maxZero]; exact ⟨ha_le, hq_neg.le⟩
      obtain ⟨lam, hlam_Icc, hlam_eq⟩ := intermediate_value_Icc ha2.le hcont hq_mem
      exact ⟨lam, hsub hlam_Icc, hlam_eq⟩
    · exact ⟨coronaPsiMaxZero H, coronaPsiPole_lt_maxZero H, coronaPsi_maxZero H⟩
    · let s₂ := coronaPsiMaxZero H
      let W : ℝ := 1 + ∑ θ ∈ mainEigenvalueFinset H, mainEigenvalueWeight H θ
      have hW_pos : 0 < W := add_pos_of_pos_of_nonneg zero_lt_one
        (Finset.sum_nonneg fun θ _ ↦ mainEigenvalueWeight_nonneg H θ)
      let b := max (2 * s₂ + 1) (2 * W * q + 1)
      have hb_2s₂ : 2 * s₂ < b := lt_of_lt_of_le (by linarith) (le_max_left _ _)
      have hb_gt : s₂ < b := by linarith [coronaPsiMaxZero_nonneg H]
      have hb_pos : 0 < b := (coronaPsiMaxZero_nonneg H).trans_lt hb_gt
      have hb_big : 2 * W * q ≤ b := by linarith [le_max_right (2 * s₂ + 1) (2 * W * q + 1)]
      have hrec_le : coronaRecipSum H b ≤ (2 * W) / b := by
        unfold coronaRecipSum
        have hsum_le : ∑ θ ∈ mainEigenvalueFinset H, mainEigenvalueWeight H θ / (b + 2 + θ) ≤
            (2 * ∑ θ ∈ mainEigenvalueFinset H, mainEigenvalueWeight H θ) / b := by
          rw [Finset.mul_sum, Finset.sum_div]
          refine Finset.sum_le_sum fun θ hθ ↦ ?_
          have hw := mainEigenvalueWeight_nonneg H θ
          have hθ_le := neg_two_sub_le_coronaPsiMaxZero H hθ
          have hden : b / 2 ≤ b + 2 + θ := by linarith
          have hdiv_le : 1 / (b + 2 + θ) ≤ 2 / b := by
            rw [div_le_div_iff₀ (by linarith) hb_pos]
            linarith
          have hmul := mul_le_mul_of_nonneg_left hdiv_le hw
          rw [← div_eq_mul_one_div] at hmul
          have hrhs : mainEigenvalueWeight H θ * (2 / b) = 2 * mainEigenvalueWeight H θ / b := by
            ring
          exact hmul.trans_eq hrhs
        have h1_le : 1 / b ≤ 2 / b := by
          rw [div_le_div_iff₀ hb_pos hb_pos]; linarith
        have hadd : (2 * W) / b = 2 / b +
            (2 * ∑ θ ∈ mainEigenvalueFinset H, mainEigenvalueWeight H θ) / b := by
          dsimp [W]; ring
        linarith
      have hq_le : q ≤ coronaPsi H b := by
        have hb_pole : coronaPsiPole H < b := (coronaPsiPole_lt_maxZero H).trans hb_gt
        rw [coronaPsi_eq_inv_coronaRecipSum H hb_pole hb_gt.ne']
        have hrec_pos : 0 < coronaRecipSum H b := coronaRecipSum_pos_above H hb_gt
        have hrec_le' : coronaRecipSum H b ≤ q⁻¹ := by
          refine hrec_le.trans ?_
          rw [div_le_iff₀ hb_pos, inv_mul_eq_div, le_div_iff₀ hq_pos]
          linarith
        exact le_inv_of_le_inv₀ hrec_pos hrec_le'
      have hsub : Set.Icc s₂ b ⊆ Set.Ioi (coronaPsiPole H) := fun x hx ↦
        (coronaPsiPole_lt_maxZero H).trans_le hx.1
      have hcont : ContinuousOn (coronaPsi H) (Set.Icc s₂ b) :=
        (continuousOn_coronaPsi_Ioi_pole H).mono hsub
      have hq_mem : q ∈ Set.Icc (coronaPsi H s₂) (coronaPsi H b) := by
        rw [coronaPsi_maxZero]; exact ⟨hq_pos.le, hq_le⟩
      obtain ⟨lam, hlam_Icc, hlam_eq⟩ := intermediate_value_Icc hb_gt.le hcont hq_mem
      exact ⟨lam, hsub hlam_Icc, hlam_eq⟩
  obtain ⟨lam, hlam_gt, hlam_eq⟩ := hex
  refine ⟨lam, ⟨hlam_gt, hlam_eq, fun lam' hlam' ↦ ?_⟩, fun lam₂ ⟨hlam₂_gt, hlam₂_eq, _⟩ ↦ ?_⟩
  · by_contra hgt
    push Not at hgt
    have hlam'_gt : coronaPsiPole H < lam' := hlam_gt.trans hgt
    have hlt := strictMonoOn_coronaPsi_Ioi_pole H hlam_gt hlam'_gt hgt
    linarith
  · by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := strictMonoOn_coronaPsi_Ioi_pole H hlam₂_gt hlam_gt hlt; linarith
    · have := strictMonoOn_coronaPsi_Ioi_pole H hlam_gt hlam₂_gt hgt; linarith

/-- The inverse corona spectral function `ψ_H⁻¹(q)` returning the unique solution above
`coronaPsiPole H` (equivalently, the greatest real solution) of `coronaPsi H lam = q`. -/
noncomputable def coronaPsiInv (H : SimpleGraph V₂) (q : ℝ) : ℝ :=
  (existsUnique_coronaPsi_eq H q).choose

private lemma coronaPsiInv_spec (H : SimpleGraph V₂) (q : ℝ) :
    coronaPsiPole H < coronaPsiInv H q ∧ coronaPsi H (coronaPsiInv H q) = q ∧
      ∀ lam' : ℝ, coronaPsi H lam' = q → lam' ≤ coronaPsiInv H q :=
  (existsUnique_coronaPsi_eq H q).choose_spec.1

theorem coronaPsiPole_lt_coronaPsiInv (H : SimpleGraph V₂) (q : ℝ) :
    coronaPsiPole H < coronaPsiInv H q :=
  (coronaPsiInv_spec H q).1

@[simp]
theorem coronaPsi_coronaPsiInv (H : SimpleGraph V₂) (q : ℝ) :
    coronaPsi H (coronaPsiInv H q) = q :=
  (coronaPsiInv_spec H q).2.1

/-- Greatest-solution characterization of `coronaPsiInv`: `lam = coronaPsiInv H q` is the greatest
real root of `coronaPsi H lam = q`. -/
theorem isGreatest_coronaPsi_eq (H : SimpleGraph V₂) (q : ℝ) :
    IsGreatest {lam : ℝ | coronaPsi H lam = q} (coronaPsiInv H q) :=
  ⟨coronaPsi_coronaPsiInv H q, (coronaPsiInv_spec H q).2.2⟩

theorem coronaPsiInv_coronaPsi (H : SimpleGraph V₂) {lam : ℝ} (h : coronaPsiPole H < lam) :
    coronaPsiInv H (coronaPsi H lam) = lam := by
  have hs := coronaPsiInv_spec H (coronaPsi H lam)
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := strictMonoOn_coronaPsi_Ioi_pole H hs.1 h hlt
    linarith [hs.2.1]
  · have := strictMonoOn_coronaPsi_Ioi_pole H h hs.1 hgt
    linarith [hs.2.1]

/-- Strict monotonicity of `coronaPsiInv H` on `ℝ`. -/
theorem strictMono_coronaPsiInv (H : SimpleGraph V₂) :
    StrictMono (coronaPsiInv H : ℝ → ℝ) := by
  let _ := ‹Fintype V₂›
  intro a b hab
  by_contra hle
  push Not at hle
  rcases eq_or_lt_of_le hle with heq | hgt
  · have h1 := coronaPsi_coronaPsiInv H a
    have h2 := coronaPsi_coronaPsiInv H b
    rw [heq] at h2
    linarith
  · have hlt := strictMonoOn_coronaPsi_Ioi_pole H (coronaPsiPole_lt_coronaPsiInv H b)
      (coronaPsiPole_lt_coronaPsiInv H a) hgt
    rw [coronaPsi_coronaPsiInv, coronaPsi_coronaPsiInv] at hlt
    linarith

@[simp]
theorem coronaPsiInv_zero_eq_maxZero (H : SimpleGraph V₂) :
    coronaPsiInv H 0 = coronaPsiMaxZero H := by
  rw [← coronaPsi_maxZero H, coronaPsiInv_coronaPsi H (coronaPsiPole_lt_maxZero H)]

theorem coronaPsiInv_zero_nonneg (H : SimpleGraph V₂) :
    0 ≤ coronaPsiInv H 0 := by
  let _ := ‹Fintype V₂›
  rw [coronaPsiInv_zero_eq_maxZero]
  exact coronaPsiMaxZero_nonneg H

theorem coronaPsiDenomPoly_coronaPsiInv_ne_zero (H : SimpleGraph V₂) {q : ℝ} (hq : q ≠ 0) :
    coronaPsiDenomPoly H (coronaPsiInv H q) ≠ 0 := by
  refine coronaPsiDenomPoly_ne_zero_of_gt_pole_ne_maxZero H (coronaPsiPole_lt_coronaPsiInv H q) ?_
  intro heq
  apply hq
  rw [← coronaPsi_coronaPsiInv H q, heq, coronaPsi_maxZero]

theorem coronaPsiDenomPoly_coronaPsiInv_pos (H : SimpleGraph V₂)
    (hreg : 0 < coronaPsiMaxZero H ∨ -2 ∉ mainEigenvalueFinset H) (q : ℝ) :
    0 < coronaPsiDenomPoly H (coronaPsiInv H q) :=
  coronaPsiDenomPoly_pos_of_gt_pole H hreg (coronaPsiPole_lt_coronaPsiInv H q)

end CoronaPsiInv

section RegularCoronaPsi

variable {V₂ : Type*} [Fintype V₂]

/-- For a `κ`-regular graph `H` on a nonempty finite vertex type, the unique main eigenvalue of
`H` is `(κ : ℝ)`. -/
theorem mainEigenvalues_eq_singleton_of_isRegularOfDegree [Nonempty V₂] {H : SimpleGraph V₂}
    [DecidableRel H.Adj] {κ : ℕ} (hH : H.IsRegularOfDegree κ) :
    H.mainEigenvalues = {(κ : ℝ)} := by
  ext θ
  rw [SimpleGraph.mem_mainEigenvalues_iff, SimpleGraph.isMainEigenvalue_def, Set.mem_singleton_iff]
  have hones : (H.adjMatrix ℝ) *ᵥ (1 : V₂ → ℝ) = (κ : ℝ) • (1 : V₂ → ℝ) := by
    ext v
    have hrow : ((H.adjMatrix ℝ) *ᵥ (fun _ : V₂ ↦ (1 : ℝ))) v = (H.degree v : ℝ) * 1 :=
      H.adjMatrix_mulVec_const_apply (v := v) (a := (1 : ℝ))
    change ((H.adjMatrix ℝ) *ᵥ (fun _ : V₂ ↦ (1 : ℝ))) v = (κ : ℝ) * 1
    rw [hrow, hH.degree_eq v]
  constructor
  · rintro ⟨x, hx0, hmul, hsum⟩
    have hsym := (H.isSymm_adjMatrix (α := ℝ)).dotProduct_mulVec_comm (x := 1) (y := x)
    rw [hones, hmul] at hsym
    have hlhs : x ⬝ᵥ ((κ : ℝ) • (1 : V₂ → ℝ)) = (κ : ℝ) * ∑ i, x i := by
      simp [dotProduct, ← Finset.sum_mul, mul_comm]
    have hrhs : (1 : V₂ → ℝ) ⬝ᵥ (θ • x) = θ * ∑ i, x i := by
      simp [dotProduct, ← Finset.mul_sum]
    have hsym' : (κ : ℝ) * ∑ i, x i = θ * ∑ i, x i := by
      rw [← hlhs, ← hrhs]
      exact hsym.symm
    have hmul' : (θ - (κ : ℝ)) * ∑ i, x i = 0 := by linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul').resolve_right hsum)
  · rintro rfl
    obtain ⟨v₀⟩ := ‹Nonempty V₂›
    refine ⟨(1 : V₂ → ℝ), Function.ne_iff.mpr ⟨v₀, one_ne_zero⟩, hones, ?_⟩
    have hc : 0 < (Fintype.card V₂ : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    simp [hc.ne']

theorem mainEigenvalueFinset_eq_singleton_of_isRegularOfDegree [Nonempty V₂]
    {H : SimpleGraph V₂} [DecidableRel H.Adj] {κ : ℕ} (hH : H.IsRegularOfDegree κ) :
    mainEigenvalueFinset H = {(κ : ℝ)} := by
  ext θ
  rw [mem_mainEigenvalueFinset_iff, mainEigenvalues_eq_singleton_of_isRegularOfDegree hH,
    Finset.mem_singleton, Set.mem_singleton_iff]

theorem mainEigenvalueWeight_of_isRegularOfDegree [Nonempty V₂] {H : SimpleGraph V₂}
    [DecidableRel H.Adj] {κ : ℕ} (hH : H.IsRegularOfDegree κ) :
    mainEigenvalueWeight H (κ : ℝ) = (Fintype.card V₂ : ℝ) := by
  have hsum := sum_mainEigenvalueWeight H
  rw [mainEigenvalueFinset_eq_singleton_of_isRegularOfDegree hH, Finset.sum_singleton] at hsum
  exact hsum

/-- For a `κ`-regular graph `H`, `-2 ∉ mainEigenvalueFinset H` since `κ ≥ 0`. -/
theorem neg_two_not_mem_mainEigenvalueFinset_of_isRegularOfDegree [Nonempty V₂]
    {H : SimpleGraph V₂} [DecidableRel H.Adj] {κ : ℕ} (hH : H.IsRegularOfDegree κ) :
    (-2 : ℝ) ∉ mainEigenvalueFinset H := by
  rw [mainEigenvalueFinset_eq_singleton_of_isRegularOfDegree hH, Finset.mem_singleton]
  have hκ : (0 : ℝ) ≤ κ := Nat.cast_nonneg κ
  linarith

/-- For a `κ`-regular graph `H` on `n = |V₂|` vertices, `coronaPsiMaxZero H = 0`. -/
theorem coronaPsiMaxZero_of_isRegularOfDegree [Nonempty V₂] {H : SimpleGraph V₂}
    [DecidableRel H.Adj] {κ : ℕ} (hH : H.IsRegularOfDegree κ) :
    coronaPsiMaxZero H = 0 := by
  unfold coronaPsiMaxZero
  simp only [mainEigenvalueFinset_eq_singleton_of_isRegularOfDegree hH, Finset.sup'_singleton]
  have hκ : (0 : ℝ) ≤ κ := Nat.cast_nonneg κ
  exact max_eq_left (by linarith)

/-- Closed-form polynomial ratio for `ψ_H(λ)` when `H` is `κ`-regular on `n = |V₂|` vertices:
`ψ_H(λ) = λ (λ + 2 + κ) / ((1 + n) λ + 2 + κ)`. -/
theorem coronaPsi_of_isRegularOfDegree [Nonempty V₂] {H : SimpleGraph V₂}
    [DecidableRel H.Adj] {κ : ℕ} (hH : H.IsRegularOfDegree κ) (lam : ℝ) :
    coronaPsi H lam =
      lam * (lam + 2 + (κ : ℝ)) / (((1 : ℝ) + Fintype.card V₂) * lam + 2 + (κ : ℝ)) := by
  classical
  have hM := mainEigenvalueFinset_eq_singleton_of_isRegularOfDegree hH
  have hw := mainEigenvalueWeight_of_isRegularOfDegree hH
  have hP : coronaPsiNumerPoly H lam = lam + 2 + (κ : ℝ) := by
    rw [coronaPsiNumerPoly_def, hM, Finset.prod_singleton]
  have hQ : coronaPsiDenomPoly H lam = ((1 : ℝ) + Fintype.card V₂) * lam + 2 + (κ : ℝ) := by
    rw [coronaPsiDenomPoly_def, hP, hM, Finset.sum_singleton, Finset.erase_singleton,
      Finset.prod_empty, mul_one, hw]
    ring
  rw [coronaPsi_def, hP, hQ]

/-- Exact formula for the greatest pole `coronaPsiPole H = -(2 + κ) / (1 + |V₂|)` when `H` is
`κ`-regular. -/
theorem coronaPsiPole_of_isRegularOfDegree [Nonempty V₂] {H : SimpleGraph V₂}
    [DecidableRel H.Adj] {κ : ℕ} (hH : H.IsRegularOfDegree κ) :
    coronaPsiPole H = -((2 + (κ : ℝ)) / (1 + Fintype.card V₂)) := by
  classical
  let z0 : ℝ := -((2 + (κ : ℝ)) / (1 + Fintype.card V₂))
  have hden_pos : (0 : ℝ) < 1 + Fintype.card V₂ := by
    have : (0 : ℝ) < Fintype.card V₂ := Nat.cast_pos.mpr Fintype.card_pos
    linarith
  have hQ_eq : ∀ x : ℝ, coronaPsiDenomPoly H x = ((1 : ℝ) + Fintype.card V₂) * x + 2 + (κ : ℝ) := by
    intro x
    have hM := mainEigenvalueFinset_eq_singleton_of_isRegularOfDegree hH
    have hw := mainEigenvalueWeight_of_isRegularOfDegree hH
    have hP : coronaPsiNumerPoly H x = x + 2 + (κ : ℝ) := by
      rw [coronaPsiNumerPoly_def, hM, Finset.prod_singleton]
    rw [coronaPsiDenomPoly_def, hP, hM, Finset.sum_singleton, Finset.erase_singleton,
      Finset.prod_empty, mul_one, hw]
    ring
  have hQ0 : coronaPsiDenomPoly H z0 = 0 := by
    rw [hQ_eq]
    dsimp [z0]
    field_simp [hden_pos.ne']
    ring
  have hQ_pole := coronaPsiDenomPoly_coronaPsiPole H
  rw [hQ_eq] at hQ0 hQ_pole
  have hmul : (1 + (Fintype.card V₂ : ℝ)) * (coronaPsiPole H - z0) = 0 := by linarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hden_pos.ne')

/-- For a `κ`-regular graph, the greatest pole satisfies `-1 ≤ coronaPsiPole H`. -/
theorem neg_one_le_coronaPsiPole_of_isRegularOfDegree [Nonempty V₂] {H : SimpleGraph V₂}
    [DecidableRel H.Adj] {κ : ℕ} (hH : H.IsRegularOfDegree κ) :
    -1 ≤ coronaPsiPole H := by
  rw [coronaPsiPole_of_isRegularOfDegree hH]
  obtain ⟨v₀⟩ := ‹Nonempty V₂›
  have hdeg_lt : κ < Fintype.card V₂ := by
    rw [← hH.degree_eq v₀]
    exact H.degree_lt_card_verts v₀
  have hle : (2 : ℝ) + κ ≤ 1 + Fintype.card V₂ := by
    have : (κ : ℝ) + 1 ≤ Fintype.card V₂ := by exact_mod_cast hdeg_lt
    linarith
  have hden_pos : (0 : ℝ) < 1 + Fintype.card V₂ := by
    have : (0 : ℝ) < Fintype.card V₂ := Nat.cast_pos.mpr Fintype.card_pos
    linarith
  have hdiv : (2 + (κ : ℝ)) / (1 + Fintype.card V₂) ≤ 1 := (div_le_one hden_pos).mpr hle
  linarith

/-- Closed-form quadratic root formula for `coronaPsiInv H q` when `H` is `κ`-regular on
`n = |V₂|` vertices:
`ψ_H⁻¹(q) = ((q(n + 1) - κ - 2) + √((q(n + 1) - κ - 2)² + 4 q (κ + 2))) / 2`. -/
theorem coronaPsiInv_of_isRegularOfDegree [Nonempty V₂] {H : SimpleGraph V₂}
    [DecidableRel H.Adj] {κ : ℕ} (hH : H.IsRegularOfDegree κ) (q : ℝ) :
    coronaPsiInv H q =
      ((q * ((Fintype.card V₂ : ℝ) + 1) - (κ : ℝ) - 2) +
        Real.sqrt ((q * ((Fintype.card V₂ : ℝ) + 1) - (κ : ℝ) - 2) ^ 2 +
          4 * q * ((κ : ℝ) + 2))) / 2 := by
  let n : ℝ := Fintype.card V₂
  let k : ℝ := κ
  let b : ℝ := q * (n + 1) - k - 2
  let D : ℝ := b ^ 2 + 4 * q * (k + 2)
  have hD_pos : 0 < D := by
    have hD_sq : D * (n + 1) ^ 2 =
        (q * (n + 1) ^ 2 - (n - 1) * (k + 2)) ^ 2 + 4 * n * (k + 2) ^ 2 := by
      dsimp [D, b]; ring
    have hn_pos : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
    have hk_pos : 0 < k + 2 := by have : 0 ≤ k := Nat.cast_nonneg κ; linarith
    have hn1_pos : 0 < (n + 1) ^ 2 := sq_pos_of_pos (by linarith)
    have hrhs_pos : 0 < (q * (n + 1) ^ 2 - (n - 1) * (k + 2)) ^ 2 + 4 * n * (k + 2) ^ 2 := by
      positivity
    exact pos_of_mul_pos_left (hD_sq ▸ hrhs_pos) hn1_pos.le
  let r : ℝ := (b + Real.sqrt D) / 2
  have hsqrt_sq : Real.sqrt D ^ 2 = D := Real.sq_sqrt hD_pos.le
  have hr_quad : r * (r + 2 + k) = q * (((1 : ℝ) + n) * r + 2 + k) := by
    dsimp [r]
    have h1 : ((b + Real.sqrt D) / 2) * ((b + Real.sqrt D) / 2 + 2 + k) -
        q * ((1 + n) * ((b + Real.sqrt D) / 2) + 2 + k) =
        (Real.sqrt D ^ 2 - D) / 4 := by
      dsimp [D, b]; ring
    rw [hsqrt_sq, sub_self, zero_div] at h1
    linarith
  have hr_pole : coronaPsiPole H < r := by
    rw [coronaPsiPole_of_isRegularOfDegree hH]
    have hFz0 : -(k + 2) / (n + 1) * (-(k + 2) / (n + 1) + 2 + k) -
        q * ((1 + n) * (-(k + 2) / (n + 1)) + 2 + k) =
        -(n * (k + 2) ^ 2) / (n + 1) ^ 2 := by
      have hn1 : n + 1 ≠ 0 := by have : 0 < n := Nat.cast_pos.mpr Fintype.card_pos; linarith
      field_simp [hn1]; ring
    have hn_pos : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
    have hk_pos : 0 < k + 2 := by have : 0 ≤ k := Nat.cast_nonneg κ; linarith
    have hFz0_neg : -(k + 2) / (n + 1) * (-(k + 2) / (n + 1) + 2 + k) -
        q * ((1 + n) * (-(k + 2) / (n + 1)) + 2 + k) < 0 := by
      rw [hFz0]
      exact div_neg_of_neg_of_pos (neg_lt_zero.mpr (by positivity)) (sq_pos_of_pos (by linarith))
    have hcomp : (2 * (-(k + 2) / (n + 1)) - b) ^ 2 - D =
        4 * (-(k + 2) / (n + 1) * (-(k + 2) / (n + 1) + 2 + k) -
          q * ((1 + n) * (-(k + 2) / (n + 1)) + 2 + k)) := by
      dsimp [D, b]; ring
    have hsq_lt : (2 * (-(k + 2) / (n + 1)) - b) ^ 2 < (Real.sqrt D) ^ 2 := by
      rw [hsqrt_sq]
      linarith
    have hlt_abs := sq_lt_sq.mp hsq_lt
    rw [abs_of_pos (Real.sqrt_pos.mpr hD_pos)] at hlt_abs
    have hlt := (abs_lt.mp hlt_abs).2
    have hz_eq : -((2 + (κ : ℝ)) / (1 + Fintype.card V₂)) = -(k + 2) / (n + 1) := by
      dsimp [n, k]; ring
    rw [hz_eq]
    dsimp [r]
    linarith
  have hden_ne : ((1 : ℝ) + n) * r + 2 + k ≠ 0 := by
    have hz_eq : coronaPsiPole H = -(2 + k) / (1 + n) := by
      rw [coronaPsiPole_of_isRegularOfDegree hH]; dsimp [n, k]; ring
    rw [hz_eq] at hr_pole
    have hn1_pos : (0 : ℝ) < 1 + n := by
      have : (0 : ℝ) < n := Nat.cast_pos.mpr Fintype.card_pos; linarith
    have hmul : -(2 + k) < (1 + n) * r := by
      have := (div_lt_iff₀ hn1_pos).mp hr_pole
      linarith
    linarith
  have hpsi_eq : coronaPsi H r = q := by
    rw [coronaPsi_of_isRegularOfDegree hH]
    change r * (r + 2 + k) / (((1 : ℝ) + n) * r + 2 + k) = q
    rw [div_eq_iff hden_ne]
    exact hr_quad
  have hmain : r = ((q * ((Fintype.card V₂ : ℝ) + 1) - (κ : ℝ) - 2) +
      Real.sqrt ((q * ((Fintype.card V₂ : ℝ) + 1) - (κ : ℝ) - 2) ^ 2 +
        4 * q * ((κ : ℝ) + 2))) / 2 := rfl
  rw [← hmain, ← hpsi_eq, coronaPsiInv_coronaPsi H hr_pole]

theorem coronaPsiInv_zero_of_isRegularOfDegree [Nonempty V₂] {H : SimpleGraph V₂}
    [DecidableRel H.Adj] {κ : ℕ} (hH : H.IsRegularOfDegree κ) :
    coronaPsiInv H 0 = 0 := by
  rw [coronaPsiInv_zero_eq_maxZero, coronaPsiMaxZero_of_isRegularOfDegree hH]

theorem coronaPsiInv_pos_iff_of_isRegularOfDegree [Nonempty V₂] {H : SimpleGraph V₂}
    [DecidableRel H.Adj] {κ : ℕ} (hH : H.IsRegularOfDegree κ) {q : ℝ} :
    0 < coronaPsiInv H q ↔ 0 < q := by
  simpa only [coronaPsiInv_zero_of_isRegularOfDegree hH] using
    (strictMono_coronaPsiInv H).lt_iff_lt (a := 0) (b := q)

theorem coronaPsiInv_neg_iff_of_isRegularOfDegree [Nonempty V₂] {H : SimpleGraph V₂}
    [DecidableRel H.Adj] {κ : ℕ} (hH : H.IsRegularOfDegree κ) {q : ℝ} :
    coronaPsiInv H q < 0 ↔ q < 0 := by
  simpa only [coronaPsiInv_zero_of_isRegularOfDegree hH] using
    (strictMono_coronaPsiInv H).lt_iff_lt (a := q) (b := 0)

theorem coronaPsiInv_nonpos_iff_of_isRegularOfDegree [Nonempty V₂] {H : SimpleGraph V₂}
    [DecidableRel H.Adj] {κ : ℕ} (hH : H.IsRegularOfDegree κ) {q : ℝ} :
    coronaPsiInv H q ≤ 0 ↔ q ≤ 0 := by
  simpa only [coronaPsiInv_zero_of_isRegularOfDegree hH] using
    (strictMono_coronaPsiInv H).le_iff_le (a := q) (b := 0)

/-- General threshold characterization `ψ_H⁻¹(q) ≤ γ ↔ q ≤ ψ_H(γ)` above `coronaPsiPole H`. -/
theorem coronaPsiInv_le_iff [Nonempty V₂] (H : SimpleGraph V₂) {q γ : ℝ}
    (hγ : coronaPsiPole H < γ) :
    coronaPsiInv H q ≤ γ ↔ q ≤ coronaPsi H γ := by
  have h1 : coronaPsiInv H q ≤ γ ↔ coronaPsiInv H q ≤ coronaPsiInv H (coronaPsi H γ) := by
    rw [coronaPsiInv_coronaPsi H hγ]
  exact h1.trans (strictMono_coronaPsiInv H).le_iff_le

/-- General threshold characterization `γ < ψ_H⁻¹(q) ↔ ψ_H(γ) < q` above `coronaPsiPole H`. -/
theorem lt_coronaPsiInv_iff [Nonempty V₂] (H : SimpleGraph V₂) {q γ : ℝ}
    (hγ : coronaPsiPole H < γ) :
    γ < coronaPsiInv H q ↔ coronaPsi H γ < q := by
  have h1 : γ < coronaPsiInv H q ↔ coronaPsiInv H (coronaPsi H γ) < coronaPsiInv H q := by
    rw [coronaPsiInv_coronaPsi H hγ]
  exact h1.trans (strictMono_coronaPsiInv H).lt_iff_lt

/-- Explicit rational threshold characterization for `ψ_H⁻¹(q) ≤ γ` when `H` is `κ`-regular. -/
theorem coronaPsiInv_le_iff_of_isRegularOfDegree [Nonempty V₂] {H : SimpleGraph V₂}
    [DecidableRel H.Adj] {κ : ℕ} (hH : H.IsRegularOfDegree κ) {q γ : ℝ} :
    coronaPsiInv H q ≤ γ ↔
      0 < γ * ((Fintype.card V₂ : ℝ) + 1) + ((κ : ℝ) + 2) ∧
        q ≤ (γ ^ 2 + γ * ((κ : ℝ) + 2)) /
          (γ * ((Fintype.card V₂ : ℝ) + 1) + ((κ : ℝ) + 2)) := by
  have hden_pos : (0 : ℝ) < (Fintype.card V₂ : ℝ) + 1 := by positivity
  have hpole_iff : coronaPsiPole H < γ ↔ 0 < γ * ((Fintype.card V₂ : ℝ) + 1) + ((κ : ℝ) + 2) := by
    rw [coronaPsiPole_of_isRegularOfDegree hH, neg_lt_iff_pos_add']
    have hdiv : (2 + (κ : ℝ)) / (1 + (Fintype.card V₂ : ℝ)) + γ =
        (γ * ((Fintype.card V₂ : ℝ) + 1) + ((κ : ℝ) + 2)) / ((Fintype.card V₂ : ℝ) + 1) := by
      field_simp [hden_pos.ne']
      ring
    rw [hdiv, div_pos_iff_of_pos_right hden_pos]
  have hpsi_eq : coronaPsi H γ = (γ ^ 2 + γ * ((κ : ℝ) + 2)) /
      (γ * ((Fintype.card V₂ : ℝ) + 1) + ((κ : ℝ) + 2)) := by
    rw [coronaPsi_of_isRegularOfDegree hH]
    ring_nf
  constructor
  · intro hle
    have hpole : coronaPsiPole H < γ := (coronaPsiPole_lt_coronaPsiInv H q).trans_le hle
    exact ⟨hpole_iff.mp hpole, hpsi_eq ▸ (coronaPsiInv_le_iff H hpole).mp hle⟩
  · rintro ⟨hpos, hq⟩
    have hpole : coronaPsiPole H < γ := hpole_iff.mpr hpos
    exact (coronaPsiInv_le_iff H hpole).mpr (hpsi_eq.symm ▸ hq)

/-- Explicit rational threshold characterization for `γ < ψ_H⁻¹(q)` when `H` is `κ`-regular. -/
theorem lt_coronaPsiInv_iff_of_isRegularOfDegree [Nonempty V₂] {H : SimpleGraph V₂}
    [DecidableRel H.Adj] {κ : ℕ} (hH : H.IsRegularOfDegree κ) {q γ : ℝ} :
    γ < coronaPsiInv H q ↔
      γ * ((Fintype.card V₂ : ℝ) + 1) + ((κ : ℝ) + 2) ≤ 0 ∨
        (0 < γ * ((Fintype.card V₂ : ℝ) + 1) + ((κ : ℝ) + 2) ∧
          (γ ^ 2 + γ * ((κ : ℝ) + 2)) /
            (γ * ((Fintype.card V₂ : ℝ) + 1) + ((κ : ℝ) + 2)) < q) := by
  rw [← not_le, coronaPsiInv_le_iff_of_isRegularOfDegree hH]
  push Not
  constructor
  · intro h
    by_cases hpos : 0 < γ * ((Fintype.card V₂ : ℝ) + 1) + ((κ : ℝ) + 2)
    · exact Or.inr ⟨hpos, h hpos⟩
    · exact Or.inl (le_of_not_gt hpos)
  · rintro (hle | ⟨_, hlt⟩) hpos
    · exact False.elim (not_lt_of_ge hle hpos)
    · exact hlt

/-- When `|V₂| = 1` (`H ≅ K₁`), `-2 < coronaPsiInv H q` for every `q : ℝ`. -/
theorem neg_two_lt_coronaPsiInv_of_card_eq_one [Nonempty V₂] {H : SimpleGraph V₂}
    (hcard : Fintype.card V₂ = 1) (q : ℝ) :
    -2 < coronaPsiInv H q := by
  classical
  have hbot : H.IsRegularOfDegree 0 := by
    intro v
    have hlt : H.degree v < Fintype.card V₂ := H.degree_lt_card_verts v
    omega
  have hpole : coronaPsiPole H = -1 := by
    rw [coronaPsiPole_of_isRegularOfDegree hbot, hcard]
    norm_num
  have hlt := coronaPsiPole_lt_coronaPsiInv H q
  linarith

end RegularCoronaPsi

end Papers.arxiv_2603_14962
