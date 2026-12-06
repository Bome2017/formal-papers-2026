module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Augustine L. Mahu, Benoît F. Sehba,
   Cecilia D. Williams, "Weighted Product Inequalities for the Sine Function: A Gamma-Function
   Approach and Sharp Comparisons", arXiv:2604.13106 (v1), https://arxiv.org/abs/2604.13106.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_13106.GammaSineInequalities

/-!
# General Comparison Criteria for Competing Sine Product Bounds

This module formalizes Section 4 (Introductory lemma and Subsections 4.1–4.2) of Augustine L. Mahu,
Benoît F. Sehba, and Cecilia D. Williams, *"Weighted Product Inequalities for the Sine Function: A
Gamma-Function Approach and Sharp Comparisons"*, `arXiv:2604.13106v1`.

## Main declarations

* `Papers.arxiv_2604_13106.sin_pi_div_ge_iff` and
  `Papers.arxiv_2604_13106.sin_pi_div_eq_iff`: exact comparison and equality criteria for
  `sin(π σ / λ)` versus `sin(π τ / λ)` on `(0, λ)`.
* `Papers.arxiv_2604_13106.cyclicDiscriminant`,
  `Papers.arxiv_2604_13106.cyclicBoundS_ge_cyclicBoundT_iff`, and
  `Papers.arxiv_2604_13106.cyclicBoundS_eq_cyclicBoundT_iff`: exact algebraic comparison and
  equality criteria for the general `n`-angle cyclic bounds `S` and `T`.
* `Papers.arxiv_2604_13106.evenDiscriminantDelta`,
  `Papers.arxiv_2604_13106.evenDiscriminantSigma`,
  `Papers.arxiv_2604_13106.evenBoundP_ge_evenBoundQ_iff`, and
  `Papers.arxiv_2604_13106.evenBoundP_eq_evenBoundQ_iff`: exact algebraic comparison and
  equality criteria for the general `2n`-angle paired bounds `P` and `Q`.

## Source correspondence

* `arXiv:2604.13106v1` Section 4, Lemma 4.1 ->
  `Papers.arxiv_2604_13106.sin_pi_div_ge_iff`,
  `Papers.arxiv_2604_13106.sin_pi_div_eq_iff`.
* `arXiv:2604.13106v1` Section 4.1, Theorem 4.1 ->
  `Papers.arxiv_2604_13106.cyclicBoundS_ge_cyclicBoundT_iff`,
  `Papers.arxiv_2604_13106.cyclicBoundS_eq_cyclicBoundT_iff`.
* `arXiv:2604.13106v1` Section 4.2, Theorem 4.2 ->
  `Papers.arxiv_2604_13106.evenBoundP_ge_evenBoundQ_iff`,
  `Papers.arxiv_2604_13106.evenBoundP_eq_evenBoundQ_iff`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2604_13106

open Finset Set

/-! ### Elementary sine comparison criterion on `(0, π)` -/

private lemma abs_pi_sub_pi_div_two_le_pi {lam x : ℝ} (hlam : 0 < lam)
    (hx : x ∈ Set.Ioo 0 lam) : |Real.pi * x / lam - Real.pi / 2| ≤ Real.pi := by
  rw [abs_le]
  have h1 : 0 < Real.pi * x / lam := div_pos (mul_pos Real.pi_pos hx.1) hlam
  have h2 : Real.pi * x / lam < Real.pi := by
    rw [div_lt_iff₀ hlam]
    exact mul_lt_mul_of_pos_left hx.2 Real.pi_pos
  constructor <;> linarith [Real.pi_pos]

/-- Sine comparison criterion on `(0, λ)`: for `λ > 0` and
`σ, τ ∈ (0, λ)`, `sin(π σ / λ) ≥ sin(π τ / λ) ↔ (σ - τ)(σ + τ - λ) ≤ 0`. -/
theorem sin_pi_div_ge_iff {lam sigma tau : ℝ} (hlam : 0 < lam)
    (hsigma : sigma ∈ Set.Ioo 0 lam) (htau : tau ∈ Set.Ioo 0 lam) :
    Real.sin (Real.pi * tau / lam) ≤ Real.sin (Real.pi * sigma / lam) ↔
      (sigma - tau) * (sigma + tau - lam) ≤ 0 := by
  let u : ℝ := Real.pi * sigma / lam - Real.pi / 2
  let v : ℝ := Real.pi * tau / lam - Real.pi / 2
  have hu_sin : Real.sin (Real.pi * sigma / lam) = Real.cos |u| := by
    rw [Real.cos_abs, Real.cos_sub_pi_div_two]
  have hv_sin : Real.sin (Real.pi * tau / lam) = Real.cos |v| := by
    rw [Real.cos_abs, Real.cos_sub_pi_div_two]
  have hu_mem : |u| ∈ Set.Icc 0 Real.pi := ⟨abs_nonneg u, abs_pi_sub_pi_div_two_le_pi hlam hsigma⟩
  have hv_mem : |v| ∈ Set.Icc 0 Real.pi := ⟨abs_nonneg v, abs_pi_sub_pi_div_two_le_pi hlam htau⟩
  rw [hu_sin, hv_sin, Real.strictAntiOn_cos.le_iff_ge hv_mem hu_mem, ← sq_le_sq]
  have hdiff : u ^ 2 - v ^ 2 = (Real.pi / lam) ^ 2 * ((sigma - tau) * (sigma + tau - lam)) := by
    simp only [u, v]
    field_simp [hlam.ne']
    ring
  have hpos : 0 < (Real.pi / lam) ^ 2 := sq_pos_of_pos (div_pos Real.pi_pos hlam)
  constructor
  · intro huv
    have hle : (Real.pi / lam) ^ 2 * ((sigma - tau) * (sigma + tau - lam)) ≤ 0 := by
      rw [← hdiff]
      linarith
    exact nonpos_of_mul_nonpos_right hle hpos
  · intro hprod
    have hle : u ^ 2 - v ^ 2 ≤ 0 := by
      rw [hdiff]
      exact mul_nonpos_of_nonneg_of_nonpos hpos.le hprod
    linarith

/-- Equality case of `sin_pi_div_ge_iff`: for `λ > 0` and
`σ, τ ∈ (0, λ)`, `sin(π σ / λ) = sin(π τ / λ) ↔ σ = τ ∨ σ + τ = λ`. -/
theorem sin_pi_div_eq_iff {lam sigma tau : ℝ} (hlam : 0 < lam)
    (hsigma : sigma ∈ Set.Ioo 0 lam) (htau : tau ∈ Set.Ioo 0 lam) :
    Real.sin (Real.pi * sigma / lam) = Real.sin (Real.pi * tau / lam) ↔
      sigma = tau ∨ sigma + tau = lam := by
  rw [le_antisymm_iff, sin_pi_div_ge_iff hlam hsigma htau, sin_pi_div_ge_iff hlam htau hsigma]
  have hneg : (tau - sigma) * (tau + sigma - lam) = -((sigma - tau) * (sigma + tau - lam)) := by
    ring
  rw [hneg, neg_nonpos, ← le_antisymm_iff, eq_comm]
  constructor
  · intro heq
    rcases mul_eq_zero.mp heq with h1 | h2
    · exact Or.inl (sub_eq_zero.mp h1)
    · exact Or.inr (sub_eq_zero.mp h2)
  · rintro (rfl | hsum)
    · simp
    · simp [hsum]

/-- Strict inequality variant of `sin_pi_div_ge_iff`: for `λ > 0` and `σ, τ ∈ (0, λ)`,
`sin(π τ / λ) < sin(π σ / λ) ↔ (σ - τ)(σ + τ - λ) < 0`. -/
theorem sin_pi_div_gt_iff {lam sigma tau : ℝ} (hlam : 0 < lam)
    (hsigma : sigma ∈ Set.Ioo 0 lam) (htau : tau ∈ Set.Ioo 0 lam) :
    Real.sin (Real.pi * tau / lam) < Real.sin (Real.pi * sigma / lam) ↔
      (sigma - tau) * (sigma + tau - lam) < 0 := by
  rw [lt_iff_le_and_ne, lt_iff_le_and_ne, sin_pi_div_ge_iff hlam hsigma htau, ne_comm,
    ne_eq, sin_pi_div_eq_iff hlam hsigma htau]
  constructor
  · rintro ⟨hle, hne⟩
    refine ⟨hle, fun h0 ↦ hne ?_⟩
    rcases mul_eq_zero.mp h0 with h1 | h2
    · exact Or.inl (sub_eq_zero.mp h1)
    · exact Or.inr (sub_eq_zero.mp h2)
  · rintro ⟨hle, hne⟩
    refine ⟨hle, ?_⟩
    rintro (rfl | hsum)
    · exact hne (by ring)
    · exact hne (by linear_combination (sigma - tau) * hsum)

/-! ### General `n`-angle cyclic comparison -/

/-- Discriminant `δ_n = ∑_{i=1}^{n-1} λ_{i+1}(1 - 2λ_i)` in Theorem 4.1 (eq. (16),
`BLWilliams.tex:380-395`). -/
@[expose] def cyclicDiscriminant {n : ℕ} (lam : Fin (n + 1) → ℝ) : ℝ :=
  ∑ i : Fin n, lam i.succ * (1 - 2 * lam i.castSucc)

@[simp]
lemma cyclicDiscriminant_def {n : ℕ} (lam : Fin (n + 1) → ℝ) :
    cyclicDiscriminant lam = ∑ i : Fin n, lam i.succ * (1 - 2 * lam i.castSucc) :=
  rfl

/-- Difference identity `σ - τ = δ_n` (eq. (18), `BLWilliams.tex:405-410`). -/
lemma cyclicArgS_sub_cyclicArgT {n : ℕ} (lam : Fin (n + 1) → ℝ) :
    cyclicArgS lam - cyclicArgT lam = cyclicDiscriminant lam := by
  simp only [cyclicArgS_def, cyclicArgT_def, cyclicDiscriminant_def]
  have h1 :
      (∑ i : Fin n, lam i.succ * (1 - lam i.castSucc)) + lam 0 * lam (Fin.last n) -
        ((∑ i : Fin n, lam i.succ * lam i.castSucc) + lam 0 * lam (Fin.last n)) =
          ∑ i : Fin n, (lam i.succ * (1 - lam i.castSucc) - lam i.succ * lam i.castSucc) := by
    rw [add_sub_add_right_eq_sub, Finset.sum_sub_distrib]
  rw [h1]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Sum identity `σ + τ - λ = λ_1 (2λ_n - 1)` (eq. (19), `BLWilliams.tex:422-424`). -/
lemma cyclicArgS_add_cyclicArgT_sub {n : ℕ} (lam : Fin (n + 1) → ℝ) :
    cyclicArgS lam + cyclicArgT lam - cyclicWeightSum lam =
      lam 0 * (2 * lam (Fin.last n) - 1) := by
  simp only [cyclicArgS_def, cyclicArgT_def, cyclicWeightSum_def, Fin.sum_univ_succ]
  have hsum :
      (∑ i : Fin n, lam i.succ * (1 - lam i.castSucc)) +
        (∑ i : Fin n, lam i.succ * lam i.castSucc) = ∑ i : Fin n, lam i.succ := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  linarith

/-- Membership of `cyclicArgS lam` in `(0, cyclicWeightSum lam)` for `lam i ∈ (0, 1)`. -/
lemma cyclicArgS_mem_Ioo {n : ℕ} {lam : Fin (n + 1) → ℝ}
    (hlam : ∀ i, lam i ∈ Set.Ioo 0 1) :
    cyclicArgS lam ∈ Set.Ioo 0 (cyclicWeightSum lam) := by
  simp only [cyclicArgS_def, cyclicWeightSum_def, Fin.sum_univ_succ]
  refine ⟨?_, ?_⟩
  · have hsum_nonneg : 0 ≤ ∑ i : Fin n, lam i.succ * (1 - lam i.castSucc) :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (hlam _).1.le (sub_pos.mpr (hlam _).2).le
    have hlast_pos : 0 < lam 0 * lam (Fin.last n) := mul_pos (hlam 0).1 (hlam _).1
    linarith
  · have hsum_le : (∑ i : Fin n, lam i.succ * (1 - lam i.castSucc)) ≤ ∑ i : Fin n, lam i.succ := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      exact mul_le_of_le_one_right (hlam _).1.le (sub_le_self 1 (hlam _).1.le)
    have hlast_lt : lam 0 * lam (Fin.last n) < lam 0 :=
      mul_lt_of_lt_one_right (hlam 0).1 (hlam _).2
    linarith

/-- Membership of `cyclicArgT lam` in `(0, cyclicWeightSum lam)` for `lam i ∈ (0, 1)`. -/
lemma cyclicArgT_mem_Ioo {n : ℕ} {lam : Fin (n + 1) → ℝ}
    (hlam : ∀ i, lam i ∈ Set.Ioo 0 1) :
    cyclicArgT lam ∈ Set.Ioo 0 (cyclicWeightSum lam) := by
  simp only [cyclicArgT_def, cyclicWeightSum_def, Fin.sum_univ_succ]
  refine ⟨?_, ?_⟩
  · have hsum_nonneg : 0 ≤ ∑ i : Fin n, lam i.succ * lam i.castSucc :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (hlam _).1.le (hlam _).1.le
    have hlast_pos : 0 < lam 0 * lam (Fin.last n) := mul_pos (hlam 0).1 (hlam _).1
    linarith
  · have hsum_le : (∑ i : Fin n, lam i.succ * lam i.castSucc) ≤ ∑ i : Fin n, lam i.succ := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      exact mul_le_of_le_one_right (hlam _).1.le (hlam _).2.le
    have hlast_lt : lam 0 * lam (Fin.last n) < lam 0 :=
      mul_lt_of_lt_one_right (hlam 0).1 (hlam _).2
    linarith

private lemma cyclicBound_sin_pos {n : ℕ} {lam : Fin (n + 1) → ℝ}
    (hlam : ∀ i, lam i ∈ Set.Ioo 0 1) {x : ℝ}
    (hx : x ∈ Set.Ioo 0 (cyclicWeightSum lam)) :
    0 < Real.sin (Real.pi / cyclicWeightSum lam * x) := by
  have hw := cyclicWeightSum_pos hlam
  refine Real.sin_pos_of_pos_of_lt_pi (mul_pos (div_pos Real.pi_pos hw) hx.1) ?_
  calc
    Real.pi / cyclicWeightSum lam * x < Real.pi / cyclicWeightSum lam * cyclicWeightSum lam :=
      mul_lt_mul_of_pos_left hx.2 (div_pos Real.pi_pos hw)
    _ = Real.pi := div_mul_cancel₀ _ hw.ne'

/-- Comparison criterion between the two general `n`-angle cyclic bounds (Theorem 4.1, eq. (17),
`BLWilliams.tex:380-395`): for `lam : Fin (n + 1) → ℝ` with `lam i ∈ (0, 1)`,
`S ≥ T ↔ δ_n (2 λ_n - 1) ≤ 0`. -/
theorem cyclicBoundS_ge_cyclicBoundT_iff {n : ℕ} {lam : Fin (n + 1) → ℝ}
    (hlam : ∀ i, lam i ∈ Set.Ioo 0 1) :
    cyclicBoundT lam ≤ cyclicBoundS lam ↔
      cyclicDiscriminant lam * (2 * lam (Fin.last n) - 1) ≤ 0 := by
  have hw := cyclicWeightSum_pos hlam
  have hS_mem := cyclicArgS_mem_Ioo hlam
  have hT_mem := cyclicArgT_mem_Ioo hlam
  have hsinS := cyclicBound_sin_pos hlam hS_mem
  have hsinT := cyclicBound_sin_pos hlam hT_mem
  simp only [cyclicBoundS_def, cyclicBoundT_def]
  rw [Real.rpow_le_rpow_iff hsinT.le hsinS.le hw]
  have hdivS : Real.pi / cyclicWeightSum lam * cyclicArgS lam =
      Real.pi * cyclicArgS lam / cyclicWeightSum lam := by ring
  have hdivT : Real.pi / cyclicWeightSum lam * cyclicArgT lam =
      Real.pi * cyclicArgT lam / cyclicWeightSum lam := by ring
  rw [hdivS, hdivT, sin_pi_div_ge_iff hw hS_mem hT_mem, cyclicArgS_sub_cyclicArgT,
    cyclicArgS_add_cyclicArgT_sub]
  have hlam0 : 0 < lam 0 := (hlam 0).1
  have hassoc : cyclicDiscriminant lam * (lam 0 * (2 * lam (Fin.last n) - 1)) =
      lam 0 * (cyclicDiscriminant lam * (2 * lam (Fin.last n) - 1)) := by ring
  rw [hassoc]
  constructor <;> intro h <;> nlinarith

/-- Equality case of `cyclicBoundS_ge_cyclicBoundT_iff`:
`S = T ↔ δ_n = 0 ∨ λ_n = 1 / 2`. -/
theorem cyclicBoundS_eq_cyclicBoundT_iff {n : ℕ} {lam : Fin (n + 1) → ℝ}
    (hlam : ∀ i, lam i ∈ Set.Ioo 0 1) :
    cyclicBoundS lam = cyclicBoundT lam ↔
      cyclicDiscriminant lam = 0 ∨ lam (Fin.last n) = 1 / 2 := by
  have hw := cyclicWeightSum_pos hlam
  have hS_mem := cyclicArgS_mem_Ioo hlam
  have hT_mem := cyclicArgT_mem_Ioo hlam
  have hsinS := cyclicBound_sin_pos hlam hS_mem
  have hsinT := cyclicBound_sin_pos hlam hT_mem
  simp only [cyclicBoundS_def, cyclicBoundT_def]
  rw [Real.rpow_left_inj hsinS.le hsinT.le hw.ne']
  have hdivS : Real.pi / cyclicWeightSum lam * cyclicArgS lam =
      Real.pi * cyclicArgS lam / cyclicWeightSum lam := by ring
  have hdivT : Real.pi / cyclicWeightSum lam * cyclicArgT lam =
      Real.pi * cyclicArgT lam / cyclicWeightSum lam := by ring
  have hsub1 : cyclicArgS lam = cyclicArgT lam ↔ cyclicArgS lam - cyclicArgT lam = 0 :=
    sub_eq_zero.symm
  have hsub2 :
      cyclicArgS lam + cyclicArgT lam = cyclicWeightSum lam ↔
        cyclicArgS lam + cyclicArgT lam - cyclicWeightSum lam = 0 :=
    sub_eq_zero.symm
  rw [hdivS, hdivT, sin_pi_div_eq_iff hw hS_mem hT_mem, hsub1, hsub2,
    cyclicArgS_sub_cyclicArgT, cyclicArgS_add_cyclicArgT_sub, mul_eq_zero]
  have hlam0 : lam 0 ≠ 0 := (hlam 0).1.ne'
  simp only [hlam0, false_or]
  constructor
  · rintro (h1 | h2)
    · exact Or.inl h1
    · exact Or.inr (by linarith)
  · rintro (h1 | h2)
    · exact Or.inl h1
    · exact Or.inr (by linarith)

/-! ### General `2n`-angle paired comparison -/

/-- First discriminant `Δ_n = ∑_{i=1}^n λ_{2i-1}(2λ_{2i} - 1)` in Theorem 4.2 (eq. (20),
`BLWilliams.tex:456-472`). -/
@[expose] def evenDiscriminantDelta {n : ℕ} (lam : Fin (2 * n) → ℝ) : ℝ :=
  ∑ i : Fin n, lam ⟨2 * i.1, by omega⟩ * (2 * lam ⟨2 * i.1 + 1, by omega⟩ - 1)

/-- Second discriminant `Σ_n = ∑_{i=1}^n (1 - λ_{2i})(2λ_{2i-1} - 1)` in Theorem 4.2 (eq. (20),
`BLWilliams.tex:456-472`). -/
@[expose] def evenDiscriminantSigma {n : ℕ} (lam : Fin (2 * n) → ℝ) : ℝ :=
  ∑ i : Fin n, (1 - lam ⟨2 * i.1 + 1, by omega⟩) * (2 * lam ⟨2 * i.1, by omega⟩ - 1)

@[simp]
lemma evenDiscriminantDelta_def {n : ℕ} (lam : Fin (2 * n) → ℝ) :
    evenDiscriminantDelta lam =
      ∑ i : Fin n, lam ⟨2 * i.1, by omega⟩ * (2 * lam ⟨2 * i.1 + 1, by omega⟩ - 1) :=
  rfl

@[simp]
lemma evenDiscriminantSigma_def {n : ℕ} (lam : Fin (2 * n) → ℝ) :
    evenDiscriminantSigma lam =
      ∑ i : Fin n, (1 - lam ⟨2 * i.1 + 1, by omega⟩) * (2 * lam ⟨2 * i.1, by omega⟩ - 1) :=
  rfl

/-- Difference identity `σ_P - σ_Q = Δ_n` in the proof of Theorem 4.2. -/
lemma evenArgP_sub_evenArgQ {n : ℕ} (lam : Fin (2 * n) → ℝ) :
    evenArgP lam - evenArgQ lam = evenDiscriminantDelta lam := by
  simp only [evenArgP_def, evenArgQ_def, evenDiscriminantDelta_def, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Sum identity `σ_P + σ_Q - λ = Σ_n` in the proof of Theorem 4.2. -/
lemma evenArgP_add_evenArgQ_sub {n : ℕ} (lam : Fin (2 * n) → ℝ) :
    evenArgP lam + evenArgQ lam - evenWeightSum lam = evenDiscriminantSigma lam := by
  simp only [evenArgP_def, evenArgQ_def, evenWeightSum_def, evenDiscriminantSigma_def,
    Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Membership of `evenArgP lam` in `(0, evenWeightSum lam)` for `n ≥ 1` and `lam j ∈ (0, 1)`. -/
lemma evenArgP_mem_Ioo {n : ℕ} (hn : 1 ≤ n) {lam : Fin (2 * n) → ℝ}
    (hlam : ∀ j, lam j ∈ Set.Ioo 0 1) :
    evenArgP lam ∈ Set.Ioo 0 (evenWeightSum lam) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  simp only [evenArgP_def, evenWeightSum_def]
  refine ⟨Finset.sum_pos (fun i _ ↦ (hlam _).1) Finset.univ_nonempty, ?_⟩
  refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ ?_
  have h1 : 0 < 1 - lam ⟨2 * i.1 + 1, by omega⟩ := sub_pos.mpr (hlam _).2
  linarith

/-- Membership of `evenArgQ lam` in `(0, evenWeightSum lam)` for `n ≥ 1` and `lam j ∈ (0, 1)`. -/
lemma evenArgQ_mem_Ioo {n : ℕ} (hn : 1 ≤ n) {lam : Fin (2 * n) → ℝ}
    (hlam : ∀ j, lam j ∈ Set.Ioo 0 1) :
    evenArgQ lam ∈ Set.Ioo 0 (evenWeightSum lam) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  simp only [evenArgQ_def, evenWeightSum_def, Finset.mul_sum]
  refine ⟨?_, ?_⟩
  · refine Finset.sum_pos (fun i _ ↦ ?_) Finset.univ_nonempty
    exact mul_pos (by norm_num) (mul_pos (hlam _).1 (sub_pos.mpr (hlam _).2))
  · refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ ?_
    set a := lam ⟨2 * i.1, by omega⟩
    set b := 1 - lam ⟨2 * i.1 + 1, by omega⟩
    have ha : a ∈ Set.Ioo 0 1 := hlam _
    have hb : b ∈ Set.Ioo 0 1 := ⟨sub_pos.mpr (hlam _).2, sub_lt_self 1 (hlam _).1⟩
    have hgap : 0 < a * (1 - b) + b * (1 - a) :=
      add_pos (mul_pos ha.1 (sub_pos.mpr hb.2)) (mul_pos hb.1 (sub_pos.mpr ha.2))
    linarith

private lemma evenBound_sin_pos {n : ℕ} (hn : 1 ≤ n) {lam : Fin (2 * n) → ℝ}
    (hlam : ∀ j, lam j ∈ Set.Ioo 0 1) {x : ℝ}
    (hx : x ∈ Set.Ioo 0 (evenWeightSum lam)) :
    0 < Real.sin (Real.pi * (x / evenWeightSum lam)) := by
  have hw := evenWeightSum_pos hn hlam
  refine Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos (div_pos hx.1 hw)) ?_
  calc
    Real.pi * (x / evenWeightSum lam) < Real.pi * 1 :=
      mul_lt_mul_of_pos_left ((div_lt_one hw).mpr hx.2) Real.pi_pos
    _ = Real.pi := mul_one Real.pi

/-- Comparison criterion between the two general `2n`-angle paired bounds (Theorem 4.2, eq. (21),
`BLWilliams.tex:456-472`): for `n ≥ 1` and `lam : Fin (2 * n) → ℝ` with `lam j ∈ (0, 1)`,
`P ≥ Q ↔ Δ_n Σ_n ≤ 0`. -/
theorem evenBoundP_ge_evenBoundQ_iff {n : ℕ} (hn : 1 ≤ n) {lam : Fin (2 * n) → ℝ}
    (hlam : ∀ j, lam j ∈ Set.Ioo 0 1) :
    evenBoundQ lam ≤ evenBoundP lam ↔
      evenDiscriminantDelta lam * evenDiscriminantSigma lam ≤ 0 := by
  have hw := evenWeightSum_pos hn hlam
  have hP_mem := evenArgP_mem_Ioo hn hlam
  have hQ_mem := evenArgQ_mem_Ioo hn hlam
  have hsinP := evenBound_sin_pos hn hlam hP_mem
  have hsinQ := evenBound_sin_pos hn hlam hQ_mem
  simp only [evenBoundP_def, evenBoundQ_def]
  rw [Real.rpow_le_rpow_iff hsinQ.le hsinP.le hw]
  have hdivP : Real.pi * (evenArgP lam / evenWeightSum lam) =
      Real.pi * evenArgP lam / evenWeightSum lam := by ring
  have hdivQ : Real.pi * (evenArgQ lam / evenWeightSum lam) =
      Real.pi * evenArgQ lam / evenWeightSum lam := by ring
  rw [hdivP, hdivQ, sin_pi_div_ge_iff hw hP_mem hQ_mem, evenArgP_sub_evenArgQ,
    evenArgP_add_evenArgQ_sub]

/-- Equality case of `evenBoundP_ge_evenBoundQ_iff`:
`P = Q ↔ Δ_n = 0 ∨ Σ_n = 0`. -/
theorem evenBoundP_eq_evenBoundQ_iff {n : ℕ} (hn : 1 ≤ n) {lam : Fin (2 * n) → ℝ}
    (hlam : ∀ j, lam j ∈ Set.Ioo 0 1) :
    evenBoundP lam = evenBoundQ lam ↔
      evenDiscriminantDelta lam = 0 ∨ evenDiscriminantSigma lam = 0 := by
  have hw := evenWeightSum_pos hn hlam
  have hP_mem := evenArgP_mem_Ioo hn hlam
  have hQ_mem := evenArgQ_mem_Ioo hn hlam
  have hsinP := evenBound_sin_pos hn hlam hP_mem
  have hsinQ := evenBound_sin_pos hn hlam hQ_mem
  simp only [evenBoundP_def, evenBoundQ_def]
  rw [Real.rpow_left_inj hsinP.le hsinQ.le hw.ne']
  have hdivP : Real.pi * (evenArgP lam / evenWeightSum lam) =
      Real.pi * evenArgP lam / evenWeightSum lam := by ring
  have hdivQ : Real.pi * (evenArgQ lam / evenWeightSum lam) =
      Real.pi * evenArgQ lam / evenWeightSum lam := by ring
  have hsub1 : evenArgP lam = evenArgQ lam ↔ evenArgP lam - evenArgQ lam = 0 :=
    sub_eq_zero.symm
  have hsub2 :
      evenArgP lam + evenArgQ lam = evenWeightSum lam ↔
        evenArgP lam + evenArgQ lam - evenWeightSum lam = 0 :=
    sub_eq_zero.symm
  rw [hdivP, hdivQ, sin_pi_div_eq_iff hw hP_mem hQ_mem, hsub1, hsub2, evenArgP_sub_evenArgQ,
    evenArgP_add_evenArgQ_sub]

end Papers.arxiv_2604_13106
