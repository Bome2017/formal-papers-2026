module

/- Source paper attribution (adapted work):
   Title: A geometric proof of Peck's theorem
   Authors: Kavita Dhanda, Josh Flynn, Alan Haynes
   Source: https://arxiv.org/abs/2609.29469 (arXiv:2609.29469, 2026-09-24, math.NT)
   Copyright: Copyright (c) 2026 Kavita Dhanda, Josh Flynn, Alan Haynes
   License: Creative Commons Attribution 4.0 International (CC BY 4.0)
   License URL: https://creativecommons.org/licenses/by/4.0/
   Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
   Disclaimer of warranties: Provided as-is without warranties per Section 5 of CC BY 4.0.
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
   Non-endorsement: Prepared without endorsement by the original authors or arXiv. -/

public import Papers.arxiv_2609_29469.BiquadField
public import Papers.arxiv_2609_29469.ErrorMap

/-!
# Real Biquadratic Dual Basis and Error Map

Formalization of the explicit trace-dual basis formulas `α₀* = 1/4` and `αᵢ* = 1/(4 αᵢ)` for
`ℚ(√a, √b)` and the explicit biquadratic error map `\eqref{eqn.PsiBiquad}` from Section 5 of
Dhanda, Flynn, and Haynes, *A geometric proof of Peck's theorem* (`arXiv:2609.29469`).

## Main declarations

* `Papers.arxiv_2609_29469.fin_three_cases_of_pairwise_ne`,
  `Papers.arxiv_2609_29469.sum_fin_three_of_pairwise_ne`,
  `Papers.arxiv_2609_29469.conjugateSpace_im_eq_zero_of_nrComplexPlaces_zero`,
  `Papers.arxiv_2609_29469.conjugateSpace_apply_eq_re_of_nrComplexPlaces_zero`: totally real
  coordinate and `Fin 3` permutation helpers.
* `Papers.arxiv_2609_29469.biquad_traceDual_eq`,
  `Papers.arxiv_2609_29469.biquad_traceDual_zero`,
  `Papers.arxiv_2609_29469.biquad_traceDual_one`,
  `Papers.arxiv_2609_29469.biquad_traceDual_two`,
  `Papers.arxiv_2609_29469.biquad_traceDual_three`: explicit formulas `α₀* = 1/4` and
  `αᵢ* = 1/(4 αᵢ)`.
* `Papers.arxiv_2609_29469.errorMap_biquad_zero`,
  `Papers.arxiv_2609_29469.errorMap_biquad_one`,
  `Papers.arxiv_2609_29469.errorMap_biquad_two`: explicit biquadratic error map
  `\eqref{eqn.PsiBiquad}`.

## Source correspondence

* `PeckGeomV2.11.tex` (arXiv:2609.29469), Section 5 (lines 513–522, `\eqref{eqn.PsiBiquad}`):
  `biquad_traceDual_*`, `errorMap_biquad_*`.

## Formalization Notes

None.
-/

public section

open Module NumberField NumberField.InfinitePlace

namespace Papers.arxiv_2609_29469

section DualBasisAndErrorMap

/-- Any three pairwise distinct elements of `Fin 3` enumerate `Finset.univ` and cover `Fin 3`. -/
theorem fin_three_cases_of_pairwise_ne {k₁ k₂ k₃ : Fin 3}
    (h₁₂ : k₁ ≠ k₂) (h₁₃ : k₁ ≠ k₃) (h₂₃ : k₂ ≠ k₃) :
    (Finset.univ : Finset (Fin 3)) = {k₁, k₂, k₃} ∧
      ∀ k : Fin 3, k = k₁ ∨ k = k₂ ∨ k = k₃ := by
  have hsub : ({k₁, k₂, k₃} : Finset (Fin 3)) ⊆ Finset.univ := Finset.subset_univ _
  have hcard : ({k₁, k₂, k₃} : Finset (Fin 3)).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [h₁₂, h₁₃]), Finset.card_pair h₂₃]
  have huniv : (Finset.univ : Finset (Fin 3)) = {k₁, k₂, k₃} :=
    (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_univ, Fintype.card_fin, hcard])).symm
  refine ⟨huniv, fun k ↦ ?_⟩
  have hk : k ∈ ({k₁, k₂, k₃} : Finset (Fin 3)) := huniv ▸ Finset.mem_univ k
  simpa using hk

/-- Expansion of a sum over `Fin 3` along three pairwise distinct indices `k₁, k₂, k₃`. -/
theorem sum_fin_three_of_pairwise_ne {M : Type*} [AddCommMonoid M] {k₁ k₂ k₃ : Fin 3}
    (h₁₂ : k₁ ≠ k₂) (h₁₃ : k₁ ≠ k₃) (h₂₃ : k₂ ≠ k₃) (f : Fin 3 → M) :
    ∑ k : Fin 3, f k = f k₁ + f k₂ + f k₃ := by
  obtain ⟨huniv, _⟩ := fin_three_cases_of_pairwise_ne h₁₂ h₁₃ h₂₃
  rw [huniv, Finset.sum_insert (by simp [h₁₂, h₁₃]), Finset.sum_pair h₂₃, add_assoc]

/-- Explicit trace-dual basis elements `α₀* = 1/4` and `αᵢ* = 1/(4 αᵢ)` in `ℚ(√a, √b)`. -/
theorem biquad_traceDual_eq {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hna : ¬ IsSquare a) (hnb : ¬ IsSquare b) (hnab : ¬ IsSquare (a * b)) :
    let hα := isRealNumberFieldBasis_biquad ha hb hna hnb hnab
    have : NumberField (IntermediateField.adjoin ℚ (Set.range (biquadAlpha a b))) := hα.numberField
    hα.basis.traceDual 0 = (4 : IntermediateField.adjoin ℚ (Set.range (biquadAlpha a b)))⁻¹ ∧
      hα.basis.traceDual 1 = (4 * hα.basis 1)⁻¹ ∧
      hα.basis.traceDual 2 = (4 * hα.basis 2)⁻¹ ∧
      hα.basis.traceDual 3 = (4 * hα.basis 3)⁻¹ := by
  intro hα _
  let K := IntermediateField.adjoin ℚ (Set.range (biquadAlpha a b))
  let bas := hα.basis
  have hdim : Module.finrank ℚ K = 3 + 1 := hα.finrank_eq
  obtain ⟨k₁, k₂, k₃, hk₁₂, hk₁₃, hk₂₃, hk₁₂_val, hk₁₃_val, hk₁₁_val,
      hk₂₂_val, hk₂₃_val, hk₂₁_val, hk₃₂_val, hk₃₃_val, hk₃₁_val⟩ :=
    exists_biquad_sigmaConj ha hb hna hnb hnab
  let v : Fin 4 → K := fun j ↦ (4 * bas j)⁻¹
  have hbas_ne : ∀ j : Fin 4, bas j ≠ 0 := bas.ne_zero
  have h1_coe : (bas 1 : ℝ) = Real.sqrt ((a * b : ℕ) : ℝ) :=
    (hα.basis_succ 0).trans (biquadAlpha_zero a b)
  have h2_coe : (bas 2 : ℝ) = Real.sqrt (a : ℝ) :=
    (hα.basis_succ 1).trans (biquadAlpha_one a b)
  have h3_coe : (bas 3 : ℝ) = Real.sqrt (b : ℝ) :=
    (hα.basis_succ 2).trans (biquadAlpha_two a b)
  let s₁ : Fin 4 → ℂ := ![1, -1, -1, 1]
  let s₂ : Fin 4 → ℂ := ![1, -1, 1, -1]
  let s₃ : Fin 4 → ℂ := ![1, 1, -1, -1]
  have hσ_bas₁ (j : Fin 4) : sigmaConj hdim k₁ (bas j) = s₁ j * ((bas j : ℝ) : ℂ) := by
    fin_cases j
    · change sigmaConj hdim k₁ (bas 0) = 1 * ((bas 0 : ℝ) : ℂ)
      rw [show bas 0 = 1 from hα.basis_zero]; simp
    · change sigmaConj hdim k₁ (hα.basis 1) = (-1) * ((bas 1 : ℝ) : ℂ)
      rw [hk₁₁_val, h1_coe]; ring
    · change sigmaConj hdim k₁ (hα.basis 2) = (-1) * ((bas 2 : ℝ) : ℂ)
      rw [hk₁₂_val, h2_coe]; ring
    · change sigmaConj hdim k₁ (hα.basis 3) = 1 * ((bas 3 : ℝ) : ℂ)
      rw [hk₁₃_val, h3_coe]; ring
  have hσ_bas₂ (j : Fin 4) : sigmaConj hdim k₂ (bas j) = s₂ j * ((bas j : ℝ) : ℂ) := by
    fin_cases j
    · change sigmaConj hdim k₂ (bas 0) = 1 * ((bas 0 : ℝ) : ℂ)
      rw [show bas 0 = 1 from hα.basis_zero]; simp
    · change sigmaConj hdim k₂ (hα.basis 1) = (-1) * ((bas 1 : ℝ) : ℂ)
      rw [hk₂₁_val, h1_coe]; ring
    · change sigmaConj hdim k₂ (hα.basis 2) = 1 * ((bas 2 : ℝ) : ℂ)
      rw [hk₂₂_val, h2_coe]; ring
    · change sigmaConj hdim k₂ (hα.basis 3) = (-1) * ((bas 3 : ℝ) : ℂ)
      rw [hk₂₃_val, h3_coe]; ring
  have hσ_bas₃ (j : Fin 4) : sigmaConj hdim k₃ (bas j) = s₃ j * ((bas j : ℝ) : ℂ) := by
    fin_cases j
    · change sigmaConj hdim k₃ (bas 0) = 1 * ((bas 0 : ℝ) : ℂ)
      rw [show bas 0 = 1 from hα.basis_zero]; simp
    · change sigmaConj hdim k₃ (hα.basis 1) = 1 * ((bas 1 : ℝ) : ℂ)
      rw [hk₃₁_val, h1_coe]; ring
    · change sigmaConj hdim k₃ (hα.basis 2) = (-1) * ((bas 2 : ℝ) : ℂ)
      rw [hk₃₂_val, h2_coe]; ring
    · change sigmaConj hdim k₃ (hα.basis 3) = (-1) * ((bas 3 : ℝ) : ℂ)
      rw [hk₃₃_val, h3_coe]; ring
  have hvR (j : Fin 4) : (v j : ℝ) = (4 * (bas j : ℝ))⁻¹ := by
    dsimp [v]
    rfl
  have hcoe_v (j : Fin 4) : ((v j : ℝ) : ℂ) = (((4 * (bas j : ℝ))⁻¹ : ℝ) : ℂ) :=
    congrArg Complex.ofReal (hvR j)
  have hσ_v_of : ∀ (k : Fin 3) (s : Fin 4 → ℂ),
      (∀ j : Fin 4, s j * s j = 1) →
      (∀ j : Fin 4, sigmaConj hdim k (bas j) = s j * ((bas j : ℝ) : ℂ)) →
      ∀ j : Fin 4, sigmaConj hdim k (v j) = s j * ((v j : ℝ) : ℂ) := by
    intro k s hsq hbas_k j
    have hmap_v : sigmaConj hdim k (v j) = (4 * sigmaConj hdim k (bas j))⁻¹ := by
      dsimp [v]
      rw [map_inv₀, map_mul, map_ofNat]
    have h4C : ((4 : ℝ) : ℂ) = 4 := by norm_num
    rw [hmap_v, hbas_k j, hcoe_v, Complex.ofReal_inv, Complex.ofReal_mul, h4C]
    calc (4 * (s j * ((bas j : ℝ) : ℂ)))⁻¹
        = (s j)⁻¹ * (4 * ((bas j : ℝ) : ℂ))⁻¹ := by rw [mul_left_comm, mul_inv]
      _ = s j * (4 * ((bas j : ℝ) : ℂ))⁻¹ := by
          congr 1; exact inv_eq_of_mul_eq_one_left (hsq j)
  have hσ_v₁ := hσ_v_of k₁ s₁ (fun j ↦ by fin_cases j <;> norm_num [s₁]) hσ_bas₁
  have hσ_v₂ := hσ_v_of k₂ s₂ (fun j ↦ by fin_cases j <;> norm_num [s₂]) hσ_bas₂
  have hσ_v₃ := hσ_v_of k₃ s₃ (fun j ↦ by fin_cases j <;> norm_num [s₃]) hσ_bas₃
  have hsum_sgn (i j : Fin 4) :
      (1 + s₁ i * s₁ j + s₂ i * s₂ j + s₃ i * s₃ j : ℂ) = if j = i then 4 else 0 := by
    fin_cases i <;> fin_cases j <;> dsimp [s₁, s₂, s₃] <;> norm_num
  have hdual : ⇑bas.traceDual = v := by
    rw [Module.Basis.traceDual_eq_iff]
    intro i j
    rw [Algebra.traceForm_apply]
    apply Rat.cast_injective (α := ℂ)
    have htr := trace_eq_coe_add_sum_sigmaConj_complex hdim (v i * bas j)
    rw [sum_fin_three_of_pairwise_ne hk₁₂ hk₁₃ hk₂₃] at htr
    rw [htr]
    simp only [IntermediateField.coe_mul, Complex.ofReal_mul, map_mul,
      hσ_v₁, hσ_v₂, hσ_v₃, hσ_bas₁, hσ_bas₂, hσ_bas₃]
    have hrearr : ((v i : ℝ) : ℂ) * ((bas j : ℝ) : ℂ) +
        (s₁ i * ((v i : ℝ) : ℂ) * (s₁ j * ((bas j : ℝ) : ℂ)) +
          s₂ i * ((v i : ℝ) : ℂ) * (s₂ j * ((bas j : ℝ) : ℂ)) +
          s₃ i * ((v i : ℝ) : ℂ) * (s₃ j * ((bas j : ℝ) : ℂ))) =
        (1 + s₁ i * s₁ j + s₂ i * s₂ j + s₃ i * s₃ j) *
          (((v i : ℝ) : ℂ) * ((bas j : ℝ) : ℂ)) := by ring
    rw [hrearr, hsum_sgn]
    by_cases hij : j = i
    · subst hij
      have hprod : ((v j : ℝ) : ℂ) * ((bas j : ℝ) : ℂ) = ((1 / 4 : ℝ) : ℂ) := by
        have hbj_ne : (bas j : ℝ) ≠ 0 := by exact_mod_cast Subtype.coe_ne_coe.mpr (hbas_ne j)
        rw [hcoe_v, ← Complex.ofReal_mul]
        congr 1
        field_simp [hbj_ne]
      simp only [↓reduceIte, hprod, Rat.cast_one]
      norm_num
    · simp [hij]
  refine ⟨?_, congr_fun hdual 1, congr_fun hdual 2, congr_fun hdual 3⟩
  have h0 := congr_fun hdual 0
  dsimp [v] at h0
  rwa [hα.basis_zero, mul_one] at h0

/-- Trace-dual formula `α₀* = 1 / 4` in `ℚ(√a, √b)`. -/
theorem biquad_traceDual_zero {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hna : ¬ IsSquare a) (hnb : ¬ IsSquare b) (hnab : ¬ IsSquare (a * b)) :
    let hα := isRealNumberFieldBasis_biquad ha hb hna hnb hnab
    have : NumberField (IntermediateField.adjoin ℚ (Set.range (biquadAlpha a b))) := hα.numberField
    (hα.basis.traceDual 0 : ℝ) = 1 / 4 := by
  intro hα _
  rw [(biquad_traceDual_eq ha hb hna hnb hnab).1, IntermediateField.coe_inv]
  change (4 : ℝ)⁻¹ = 1 / 4
  norm_num

/-- Trace-dual formula `α₁* = 1 / (4 √(ab))` in `ℚ(√a, √b)`. -/
theorem biquad_traceDual_one {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hna : ¬ IsSquare a) (hnb : ¬ IsSquare b) (hnab : ¬ IsSquare (a * b)) :
    let hα := isRealNumberFieldBasis_biquad ha hb hna hnb hnab
    have : NumberField (IntermediateField.adjoin ℚ (Set.range (biquadAlpha a b))) := hα.numberField
    (hα.basis.traceDual 1 : ℝ) = 1 / (4 * Real.sqrt ((a * b : ℕ) : ℝ)) := by
  intro hα _
  rw [(biquad_traceDual_eq ha hb hna hnb hnab).2.1]
  have h1 : (hα.basis 1 : ℝ) = Real.sqrt ((a * b : ℕ) : ℝ) :=
    (hα.basis_succ 0).trans (biquadAlpha_zero a b)
  rw [IntermediateField.coe_inv, IntermediateField.coe_mul, h1]
  change (4 * Real.sqrt ((a * b : ℕ) : ℝ))⁻¹ = _
  rw [one_div]

/-- Trace-dual formula `α₂* = 1 / (4 √a)` in `ℚ(√a, √b)`. -/
theorem biquad_traceDual_two {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hna : ¬ IsSquare a) (hnb : ¬ IsSquare b) (hnab : ¬ IsSquare (a * b)) :
    let hα := isRealNumberFieldBasis_biquad ha hb hna hnb hnab
    have : NumberField (IntermediateField.adjoin ℚ (Set.range (biquadAlpha a b))) := hα.numberField
    (hα.basis.traceDual 2 : ℝ) = 1 / (4 * Real.sqrt (a : ℝ)) := by
  intro hα _
  rw [(biquad_traceDual_eq ha hb hna hnb hnab).2.2.1]
  have h2 : (hα.basis 2 : ℝ) = Real.sqrt (a : ℝ) :=
    (hα.basis_succ 1).trans (biquadAlpha_one a b)
  rw [IntermediateField.coe_inv, IntermediateField.coe_mul, h2]
  change (4 * Real.sqrt (a : ℝ))⁻¹ = _
  rw [one_div]

/-- Trace-dual formula `α₃* = 1 / (4 √b)` in `ℚ(√a, √b)`. -/
theorem biquad_traceDual_three {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hna : ¬ IsSquare a) (hnb : ¬ IsSquare b) (hnab : ¬ IsSquare (a * b)) :
    let hα := isRealNumberFieldBasis_biquad ha hb hna hnb hnab
    have : NumberField (IntermediateField.adjoin ℚ (Set.range (biquadAlpha a b))) := hα.numberField
    (hα.basis.traceDual 3 : ℝ) = 1 / (4 * Real.sqrt (b : ℝ)) := by
  intro hα _
  rw [(biquad_traceDual_eq ha hb hna hnb hnab).2.2.2]
  have h3 : (hα.basis 3 : ℝ) = Real.sqrt (b : ℝ) :=
    (hα.basis_succ 2).trans (biquadAlpha_two a b)
  rw [IntermediateField.coe_inv, IntermediateField.coe_mul, h3]
  change (4 * Real.sqrt (b : ℝ))⁻¹ = _
  rw [one_div]

/-- When `nrComplexPlaces K = 0` and `[K : ℚ] = 4`, every vector in `conjugateSpace hdim` has
vanishing imaginary part at each coordinate. -/
theorem conjugateSpace_im_eq_zero_of_nrComplexPlaces_zero {K : IntermediateField ℚ ℝ}
    [NumberField K] (hdim : Module.finrank ℚ K = 3 + 1) (hnc : nrComplexPlaces K = 0)
    (ξ : conjugateSpace hdim) (k : Fin 3) :
    ((ξ : Fin 3 → ℂ) k).im = 0 := by
  have hr : nrRealPlaces K - 1 = 3 := by
    have := nrRealPlaces_sub_one_add_two_mul_nrComplexPlaces hdim
    omega
  have hk := ((mem_conjugateSpace hdim).mp ξ.2).1 ⟨k.val, by omega⟩
  have hk_idx : realIdx hdim ⟨k.val, by omega⟩ = k := Fin.ext (realIdx_val hdim _)
  simpa [hk_idx] using hk

/-- When `nrComplexPlaces K = 0` and `[K : ℚ] = 4`, every coordinate of `ξ ∈ conjugateSpace hdim`
equals the complex coercion of its real part. -/
theorem conjugateSpace_apply_eq_re_of_nrComplexPlaces_zero {K : IntermediateField ℚ ℝ}
    [NumberField K] (hdim : Module.finrank ℚ K = 3 + 1) (hnc : nrComplexPlaces K = 0)
    (ξ : conjugateSpace hdim) (k : Fin 3) :
    (ξ : Fin 3 → ℂ) k = (((ξ : Fin 3 → ℂ) k).re : ℂ) :=
  Complex.ext rfl (conjugateSpace_im_eq_zero_of_nrComplexPlaces_zero hdim hnc ξ k)

private lemma biquad_sigmaConj_traceDual_one {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hna : ¬ IsSquare a) (hnb : ¬ IsSquare b) (hnab : ¬ IsSquare (a * b)) :
    let hα := isRealNumberFieldBasis_biquad ha hb hna hnb hnab
    have : NumberField (IntermediateField.adjoin ℚ (Set.range (biquadAlpha a b))) := hα.numberField
    let hdim : Module.finrank ℚ (IntermediateField.adjoin ℚ (Set.range (biquadAlpha a b))) =
        3 + 1 := hα.finrank_eq
    ∀ {k₁ k₂ k₃ : Fin 3},
      sigmaConj hdim k₁ (hα.basis 1) = -(Real.sqrt ((a * b : ℕ) : ℝ) : ℂ) →
      sigmaConj hdim k₂ (hα.basis 1) = -(Real.sqrt ((a * b : ℕ) : ℝ) : ℂ) →
      sigmaConj hdim k₃ (hα.basis 1) = (Real.sqrt ((a * b : ℕ) : ℝ) : ℂ) →
        sigmaConj hdim k₁ (hα.basis.traceDual 1) = -((hα.basis.traceDual 1 : ℝ) : ℂ) ∧
        sigmaConj hdim k₂ (hα.basis.traceDual 1) = -((hα.basis.traceDual 1 : ℝ) : ℂ) ∧
        sigmaConj hdim k₃ (hα.basis.traceDual 1) = ((hα.basis.traceDual 1 : ℝ) : ℂ) := by
  intro hα _ hdim k₁ k₂ k₃ h1 h2 h3
  have htd := (biquad_traceDual_eq ha hb hna hnb hnab).2.1
  have h1_coe : (hα.basis 1 : ℝ) = Real.sqrt ((a * b : ℕ) : ℝ) :=
    (hα.basis_succ 0).trans (biquadAlpha_zero a b)
  rw [htd]
  simp only [map_inv₀, map_mul, map_ofNat, h1, h2, h3, IntermediateField.coe_inv,
    IntermediateField.coe_mul, h1_coe, Complex.ofReal_inv, Complex.ofReal_mul]
  have h4C : (((4 : IntermediateField.adjoin ℚ (Set.range (biquadAlpha a b))) : ℝ) : ℂ) = 4 := by
    change ((4 : ℝ) : ℂ) = 4
    norm_num
  rw [h4C]
  refine ⟨?_, ?_, ?_⟩ <;> ring

private lemma errorMap_biquad_aux {K : IntermediateField ℚ ℝ} [NumberField K]
    (hdim : Module.finrank ℚ K = 3 + 1) (hnc : nrComplexPlaces K = 0)
    (bas : Module.Basis (Fin 4) ℚ K) (hb0 : bas 0 = 1)
    {k₁ k₂ k₃ : Fin 3} (hk₁₂ : k₁ ≠ k₂) (hk₁₃ : k₁ ≠ k₃) (hk₂₃ : k₂ ≠ k₃)
    (hs1 : sigmaConj hdim k₁ (bas.traceDual 1) = -((bas.traceDual 1 : ℝ) : ℂ))
    (hs2 : sigmaConj hdim k₂ (bas.traceDual 1) = -((bas.traceDual 1 : ℝ) : ℂ))
    (hs3 : sigmaConj hdim k₃ (bas.traceDual 1) = ((bas.traceDual 1 : ℝ) : ℂ))
    (j : Fin 3) {c₁ c₂ c₃ : ℝ}
    (hc₁ : sigmaConj hdim k₁ (bas j.succ) = (c₁ : ℂ))
    (hc₂ : sigmaConj hdim k₂ (bas j.succ) = (c₂ : ℂ))
    (hc₃ : sigmaConj hdim k₃ (bas j.succ) = (c₃ : ℂ))
    (ξ : conjugateSpace hdim) :
    errorMap hdim bas (by omega) ξ j =
      (bas.traceDual 1 : ℝ) *
        (-(c₁ - (bas j.succ : ℝ)) * ((ξ : Fin 3 → ℂ) k₁).re -
          (c₂ - (bas j.succ : ℝ)) * ((ξ : Fin 3 → ℂ) k₂).re +
          (c₃ - (bas j.succ : ℝ)) * ((ξ : Fin 3 → ℂ) k₃).re) := by
  rw [errorMap_apply hdim hb0, sum_fin_three_of_pairwise_ne hk₁₂ hk₁₃ hk₂₃]
  change (sigmaConj hdim k₁ (bas.traceDual 1) *
        (sigmaConj hdim k₁ (bas j.succ) - (bas j.succ : ℝ)) * (ξ : Fin 3 → ℂ) k₁).re +
      (sigmaConj hdim k₂ (bas.traceDual 1) *
        (sigmaConj hdim k₂ (bas j.succ) - (bas j.succ : ℝ)) * (ξ : Fin 3 → ℂ) k₂).re +
      (sigmaConj hdim k₃ (bas.traceDual 1) *
        (sigmaConj hdim k₃ (bas j.succ) - (bas j.succ : ℝ)) * (ξ : Fin 3 → ℂ) k₃).re = _
  rw [hs1, hs2, hs3, hc₁, hc₂, hc₃,
    conjugateSpace_apply_eq_re_of_nrComplexPlaces_zero hdim hnc ξ k₁,
    conjugateSpace_apply_eq_re_of_nrComplexPlaces_zero hdim hnc ξ k₂,
    conjugateSpace_apply_eq_re_of_nrComplexPlaces_zero hdim hnc ξ k₃]
  simp only [← Complex.ofReal_sub, ← Complex.ofReal_neg, ← Complex.ofReal_mul, Complex.ofReal_re]
  ring

/-- **Equation `\eqref{eqn.PsiBiquad}` (coordinate `0`)**:
`Ψ₀(ξ) = (1 / 2) * (ξ_{k₁}.re + ξ_{k₂}.re)`. -/
theorem errorMap_biquad_zero {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hna : ¬ IsSquare a) (hnb : ¬ IsSquare b) (hnab : ¬ IsSquare (a * b))
    {k₁ k₂ k₃ : Fin 3} (hk₁₂ : k₁ ≠ k₂) (hk₁₃ : k₁ ≠ k₃) (hk₂₃ : k₂ ≠ k₃) :
    let hα := isRealNumberFieldBasis_biquad ha hb hna hnb hnab
    have : NumberField (IntermediateField.adjoin ℚ (Set.range (biquadAlpha a b))) := hα.numberField
    sigmaConj hα.finrank_eq k₁ (hα.basis 1) = -(Real.sqrt ((a * b : ℕ) : ℝ) : ℂ) →
    sigmaConj hα.finrank_eq k₂ (hα.basis 1) = -(Real.sqrt ((a * b : ℕ) : ℝ) : ℂ) →
    sigmaConj hα.finrank_eq k₃ (hα.basis 1) = (Real.sqrt ((a * b : ℕ) : ℝ) : ℂ) →
    ∀ ξ : conjugateSpace hα.finrank_eq,
      errorMap hα.finrank_eq hα.basis (by omega) ξ 0 =
        (1 / 2 : ℝ) * (((ξ : Fin 3 → ℂ) k₁).re + ((ξ : Fin 3 → ℂ) k₂).re) := by
  intro hα _ hk₁₁ hk₂₁ hk₃₁ ξ
  let hnc := biquad_nrComplexPlaces_eq_zero ha hb hna hnb hnab
  obtain ⟨hs1, hs2, hs3⟩ := biquad_sigmaConj_traceDual_one ha hb hna hnb hnab hk₁₁ hk₂₁ hk₃₁
  have htdR : (hα.basis.traceDual 1 : ℝ) = 1 / (4 * Real.sqrt ((a * b : ℕ) : ℝ)) :=
    biquad_traceDual_one ha hb hna hnb hnab
  have hbas1 : (hα.basis (0 : Fin 3).succ : ℝ) = Real.sqrt ((a * b : ℕ) : ℝ) :=
    (hα.basis_succ 0).trans (biquadAlpha_zero a b)
  have hab_pos : 0 < Real.sqrt ((a * b : ℕ) : ℝ) :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr (mul_pos ha hb))
  rw [errorMap_biquad_aux hα.finrank_eq hnc hα.basis hα.basis_zero hk₁₂ hk₁₃ hk₂₃ hs1 hs2 hs3 0
    (by rw [Complex.ofReal_neg]; exact hk₁₁) (by rw [Complex.ofReal_neg]; exact hk₂₁) hk₃₁ ξ]
  rw [htdR, hbas1]
  field_simp [hab_pos.ne']
  ring

/-- **Equation `\eqref{eqn.PsiBiquad}` (coordinate `1`)**:
`Ψ₁(ξ) = 2 * α₁* * α₂ * (ξ_{k₁}.re - ξ_{k₃}.re)`. -/
theorem errorMap_biquad_one {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hna : ¬ IsSquare a) (hnb : ¬ IsSquare b) (hnab : ¬ IsSquare (a * b))
    {k₁ k₂ k₃ : Fin 3} (hk₁₂ : k₁ ≠ k₂) (hk₁₃ : k₁ ≠ k₃) (hk₂₃ : k₂ ≠ k₃) :
    let hα := isRealNumberFieldBasis_biquad ha hb hna hnb hnab
    have : NumberField (IntermediateField.adjoin ℚ (Set.range (biquadAlpha a b))) := hα.numberField
    sigmaConj hα.finrank_eq k₁ (hα.basis 2) = -(Real.sqrt (a : ℝ) : ℂ) →
    sigmaConj hα.finrank_eq k₂ (hα.basis 2) = (Real.sqrt (a : ℝ) : ℂ) →
    sigmaConj hα.finrank_eq k₃ (hα.basis 2) = -(Real.sqrt (a : ℝ) : ℂ) →
    sigmaConj hα.finrank_eq k₁ (hα.basis 1) = -(Real.sqrt ((a * b : ℕ) : ℝ) : ℂ) →
    sigmaConj hα.finrank_eq k₂ (hα.basis 1) = -(Real.sqrt ((a * b : ℕ) : ℝ) : ℂ) →
    sigmaConj hα.finrank_eq k₃ (hα.basis 1) = (Real.sqrt ((a * b : ℕ) : ℝ) : ℂ) →
    ∀ ξ : conjugateSpace hα.finrank_eq,
      errorMap hα.finrank_eq hα.basis (by omega) ξ 1 =
        2 * (hα.basis.traceDual 1 : ℝ) * (hα.basis 2 : ℝ) *
          (((ξ : Fin 3 → ℂ) k₁).re - ((ξ : Fin 3 → ℂ) k₃).re) := by
  intro hα _ hk₁₂_val hk₂₂_val hk₃₂_val hk₁₁ hk₂₁ hk₃₁ ξ
  let hnc := biquad_nrComplexPlaces_eq_zero ha hb hna hnb hnab
  obtain ⟨hs1, hs2, hs3⟩ := biquad_sigmaConj_traceDual_one ha hb hna hnb hnab hk₁₁ hk₂₁ hk₃₁
  have hbas2 : (hα.basis (1 : Fin 3).succ : ℝ) = Real.sqrt (a : ℝ) :=
    (hα.basis_succ 1).trans (biquadAlpha_one a b)
  have hbas2' : (hα.basis 2 : ℝ) = Real.sqrt (a : ℝ) := hbas2
  rw [errorMap_biquad_aux hα.finrank_eq hnc hα.basis hα.basis_zero hk₁₂ hk₁₃ hk₂₃ hs1 hs2 hs3 1
    (by rw [Complex.ofReal_neg]; exact hk₁₂_val) hk₂₂_val
    (by rw [Complex.ofReal_neg]; exact hk₃₂_val) ξ, hbas2, hbas2']
  ring

/-- **Equation `\eqref{eqn.PsiBiquad}` (coordinate `2`)**:
`Ψ₂(ξ) = 2 * α₁* * α₃ * (ξ_{k₂}.re - ξ_{k₃}.re)`. -/
theorem errorMap_biquad_two {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hna : ¬ IsSquare a) (hnb : ¬ IsSquare b) (hnab : ¬ IsSquare (a * b))
    {k₁ k₂ k₃ : Fin 3} (hk₁₂ : k₁ ≠ k₂) (hk₁₃ : k₁ ≠ k₃) (hk₂₃ : k₂ ≠ k₃) :
    let hα := isRealNumberFieldBasis_biquad ha hb hna hnb hnab
    have : NumberField (IntermediateField.adjoin ℚ (Set.range (biquadAlpha a b))) := hα.numberField
    sigmaConj hα.finrank_eq k₁ (hα.basis 3) = (Real.sqrt (b : ℝ) : ℂ) →
    sigmaConj hα.finrank_eq k₂ (hα.basis 3) = -(Real.sqrt (b : ℝ) : ℂ) →
    sigmaConj hα.finrank_eq k₃ (hα.basis 3) = -(Real.sqrt (b : ℝ) : ℂ) →
    sigmaConj hα.finrank_eq k₁ (hα.basis 1) = -(Real.sqrt ((a * b : ℕ) : ℝ) : ℂ) →
    sigmaConj hα.finrank_eq k₂ (hα.basis 1) = -(Real.sqrt ((a * b : ℕ) : ℝ) : ℂ) →
    sigmaConj hα.finrank_eq k₃ (hα.basis 1) = (Real.sqrt ((a * b : ℕ) : ℝ) : ℂ) →
    ∀ ξ : conjugateSpace hα.finrank_eq,
      errorMap hα.finrank_eq hα.basis (by omega) ξ 2 =
        2 * (hα.basis.traceDual 1 : ℝ) * (hα.basis 3 : ℝ) *
          (((ξ : Fin 3 → ℂ) k₂).re - ((ξ : Fin 3 → ℂ) k₃).re) := by
  intro hα _ hk₁₃_val hk₂₃_val hk₃₃_val hk₁₁ hk₂₁ hk₃₁ ξ
  let hnc := biquad_nrComplexPlaces_eq_zero ha hb hna hnb hnab
  obtain ⟨hs1, hs2, hs3⟩ := biquad_sigmaConj_traceDual_one ha hb hna hnb hnab hk₁₁ hk₂₁ hk₃₁
  have hbas3 : (hα.basis (2 : Fin 3).succ : ℝ) = Real.sqrt (b : ℝ) :=
    (hα.basis_succ 2).trans (biquadAlpha_two a b)
  have hbas3' : (hα.basis 3 : ℝ) = Real.sqrt (b : ℝ) := hbas3
  rw [errorMap_biquad_aux hα.finrank_eq hnc hα.basis hα.basis_zero hk₁₂ hk₁₃ hk₂₃ hs1 hs2 hs3 2
    hk₁₃_val (by rw [Complex.ofReal_neg]; exact hk₂₃_val)
    (by rw [Complex.ofReal_neg]; exact hk₃₃_val) ξ, hbas3, hbas3']
  ring

end DualBasisAndErrorMap

end Papers.arxiv_2609_29469
