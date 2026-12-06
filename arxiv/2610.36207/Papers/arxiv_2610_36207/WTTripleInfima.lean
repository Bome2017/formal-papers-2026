/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Carter, Kevin O'Bryant, Terence Tao,
   "On the diameter and distribution of Sidon sets", arXiv:2610.36207,
   https://arxiv.org/abs/2610.36207. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_36207.LowerBounds
public import Papers.arxiv_2610_36207.StepEnsemble

/-!
# Optimal WT-Triple Infima, Strict Erdős--Turán Improvement, and Open Conjectures

Formalization of the optimal WT-triple sum and product infima, their coincidence via scale-slide
invariance, the unconditional upper bound
`wtTripleInfProd ≤ 8 * √5 / 9 < 2`, the deterministic and symmetric restricted infima, and the open
WT-triple conjectures from Sections 5 and
7 of `main.tex` (`arXiv:2610.36207`).

## Main declarations

* `Papers.arxiv_2610_36207.wtTripleInfProd`,
  `Papers.arxiv_2610_36207.wtTripleInfSum`,
  `Papers.arxiv_2610_36207.sqrt_two_le_wtTripleInfProd`,
  `Papers.arxiv_2610_36207.wtTripleInfProd_le_two`,
  `Papers.arxiv_2610_36207.wtTripleInfProd_le_eight_mul_sqrt_five_div_nine`,
  `Papers.arxiv_2610_36207.wtTripleInfProd_lt_two`,
  `Papers.arxiv_2610_36207.wtTripleInfSum_eq_wtTripleInfProd`: optimal WT-triple product and sum
  infima, their coincidence, and unconditional bounds `√2 ≤ wtTripleInfProd ≤ 8 * √5 / 9 < 2`.
* `Papers.arxiv_2610_36207.detWTTripleInfProd`,
  `Papers.arxiv_2610_36207.symmAtomWTTripleInfProd`,
  `Papers.arxiv_2610_36207.symmExpWTTripleInfProd`,
  `Papers.arxiv_2610_36207.wtTripleInfProd_le_detWTTripleInfProd`,
  `Papers.arxiv_2610_36207.wtTripleInfProd_le_symmAtomWTTripleInfProd`,
  `Papers.arxiv_2610_36207.wtTripleInfProd_le_symmExpWTTripleInfProd`,
  `Papers.arxiv_2610_36207.symmExpWTTripleInfProd_le_symmAtomWTTripleInfProd`: deterministic
  and symmetric WT-triple infima and monotonicity comparisons.
* `Papers.arxiv_2610_36207.WTTripleSumLowerBound`,
  `Papers.arxiv_2610_36207.WTTripleProdLowerBound`,
  `Papers.arxiv_2610_36207.wtTripleSumLowerBound_iff_prod`,
  `Papers.arxiv_2610_36207.RandomBeatsDeterministicWTTripleConjecture`,
  `Papers.arxiv_2610_36207.RandomBeatsSymmAtomWTTripleConjecture`,
  `Papers.arxiv_2610_36207.RandomBeatsSymmExpWTTripleConjecture`: threshold-parameterized
  WT-triple lower-bound predicates (covering `≳ 1.886` without hardcoding exact `1.886`),
  proved equivalence of the sum and product forms, and separate atomwise and expectation-symmetric
  open WT-triple comparison conjectures.

## Source correspondence

Corresponds to the WT-triple infimum equivalence and lower-bound conjectures in Section 5
and the deterministic/symmetric comparison
conjectures in Section 7 of `main.tex`
(`arXiv:2610.36207`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_36207

open MeasureTheory Filter Set

section Infima

private lemma ae_notMem_singleton (a : ℝ) : ∀ᵐ y ∂volume, y ≠ a :=
  ae_iff.mpr (by convert (Set.toFinite ({a} : Set ℝ)).measure_zero volume using 2; ext y; simp)

/-- Infimum of `2 * √(α * β)` over all WT-triples `(υ, α, β)`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def wtTripleInfProd : ℝ :=
  sInf {x : ℝ | ∃ υ α β : ℝ, IsWTTriple υ α β ∧ x = 2 * Real.sqrt (α * β)}

/-- Definitional unfolding of `wtTripleInfProd`. -/
lemma wtTripleInfProd_def :
    wtTripleInfProd =
      sInf {x : ℝ | ∃ υ α β : ℝ, IsWTTriple υ α β ∧ x = 2 * Real.sqrt (α * β)} := rfl

/-- Infimum of `α + β` over all WT-triples `(υ, α, β)`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def wtTripleInfSum : ℝ :=
  sInf {x : ℝ | ∃ υ α β : ℝ, IsWTTriple υ α β ∧ x = α + β}

/-- Definitional unfolding of `wtTripleInfSum`. -/
lemma wtTripleInfSum_def :
    wtTripleInfSum = sInf {x : ℝ | ∃ υ α β : ℝ, IsWTTriple υ α β ∧ x = α + β} := rfl

private lemma bddBelow_wtTripleProdSet :
    BddBelow {x : ℝ | ∃ υ α β : ℝ, IsWTTriple υ α β ∧ x = 2 * Real.sqrt (α * β)} :=
  ⟨Real.sqrt 2, by rintro x ⟨υ, α, β, h, rfl⟩; exact h.one_half_lt_mul.2.le⟩

private lemma nonempty_wtTripleProdSet :
    ({x : ℝ | ∃ υ α β : ℝ, IsWTTriple υ α β ∧ x = 2 * Real.sqrt (α * β)} : Set ℝ).Nonempty :=
  ⟨2, 1, 1, 1, isStrongWTTriple_one_one_one.isWTTriple, by norm_num⟩

private lemma two_mul_sqrt_le_add_of_isWTTriple {υ α β : ℝ} (h : IsWTTriple υ α β) :
    2 * Real.sqrt (α * β) ≤ α + β := by
  have hsq := two_mul_le_add_sq (Real.sqrt α) (Real.sqrt β)
  rw [Real.sq_sqrt h.pos_alpha.le, Real.sq_sqrt h.pos_beta.le,
    mul_assoc, ← Real.sqrt_mul h.pos_alpha.le] at hsq
  linarith

private lemma exists_balanced_isWTTriple {υ α β : ℝ} (h : IsWTTriple υ α β) :
    ∃ υ' α' β' : ℝ, IsWTTriple υ' α' β' ∧ α' + β' = 2 * Real.sqrt (α * β) := by
  have hα := h.pos_alpha
  have hβ := h.pos_beta
  let τ : ℝ := Real.sqrt (α / β)
  have hτ : 0 < τ := Real.sqrt_pos.mpr (div_pos hα hβ)
  refine ⟨υ / τ, α / τ, β * τ, h.rescale hτ, ?_⟩
  have h1 : α / τ = Real.sqrt (α * β) := by
    have hsq : (α / τ) ^ 2 = α * β := by
      rw [div_pow, Real.sq_sqrt (div_pos hα hβ).le]; field_simp [hα.ne', hβ.ne']
    rw [← hsq, Real.sqrt_sq (div_nonneg hα.le hτ.le)]
  have h2 : β * τ = Real.sqrt (α * β) := by
    have hsq : (β * τ) ^ 2 = α * β := by
      rw [mul_pow, Real.sq_sqrt (div_pos hα hβ).le]; field_simp [hβ.ne']
    rw [← hsq, Real.sqrt_sq (mul_nonneg hβ.le hτ.le)]
  rw [h1, h2]; ring

/-- Universal lower bound `Real.sqrt 2 ≤ wtTripleInfProd`. -/
theorem sqrt_two_le_wtTripleInfProd : Real.sqrt 2 ≤ wtTripleInfProd := by
  rw [wtTripleInfProd_def]
  exact le_csInf nonempty_wtTripleProdSet fun x ⟨υ, α, β, h, hx⟩ ↦
    hx ▸ h.one_half_lt_mul.2.le

/-- Upper bound `wtTripleInfProd ≤ 2` witnessed by `(1, 1, 1)`. -/
theorem wtTripleInfProd_le_two : wtTripleInfProd ≤ 2 := by
  rw [wtTripleInfProd_def]
  exact csInf_le bddBelow_wtTripleProdSet ⟨1, 1, 1, isStrongWTTriple_one_one_one.isWTTriple,
    by norm_num⟩

/-- Unconditional upper bound `wtTripleInfProd ≤ 8 * Real.sqrt 5 / 9` witnessed by the explicit
step-function strong WT-triple `(2, 16 / 9, 5 / 9)`. -/
theorem wtTripleInfProd_le_eight_mul_sqrt_five_div_nine :
    wtTripleInfProd ≤ 8 * Real.sqrt 5 / 9 := by
  rw [wtTripleInfProd_def]
  refine csInf_le bddBelow_wtTripleProdSet
    ⟨2, 16 / 9, 5 / 9, isStrongWTTriple_two_sixteen_ninths_five_ninths.isWTTriple, ?_⟩
  rw [show (16 / 9 : ℝ) * (5 / 9) = (4 / 9) ^ 2 * 5 by ring,
    Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
  ring

/-- Unconditional strict inequality `wtTripleInfProd < 2`, strictly beating the Erdős--Turán
value `2`. -/
theorem wtTripleInfProd_lt_two : wtTripleInfProd < 2 := by
  have hle := wtTripleInfProd_le_eight_mul_sqrt_five_div_nine
  have h5 : Real.sqrt 5 < 9 / 4 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  linarith

/-- Coincidence of the optimal WT-triple sum and product infima:
`wtTripleInfSum = wtTripleInfProd`. -/
theorem wtTripleInfSum_eq_wtTripleInfProd : wtTripleInfSum = wtTripleInfProd := by
  rw [wtTripleInfSum_def, wtTripleInfProd_def]
  let Sprod : Set ℝ := {x : ℝ | ∃ υ α β : ℝ, IsWTTriple υ α β ∧ x = 2 * Real.sqrt (α * β)}
  let Ssum : Set ℝ := {x : ℝ | ∃ υ α β : ℝ, IsWTTriple υ α β ∧ x = α + β}
  have hSsum_ne : Ssum.Nonempty :=
    ⟨2, 1, 1, 1, isStrongWTTriple_one_one_one.isWTTriple, by norm_num⟩
  have hprod_le_sum : sInf Sprod ≤ sInf Ssum :=
    le_csInf hSsum_ne fun y ⟨υ, α, β, h, hy⟩ ↦
      (csInf_le bddBelow_wtTripleProdSet ⟨υ, α, β, h, rfl⟩).trans
        (hy ▸ two_mul_sqrt_le_add_of_isWTTriple h)
  have hsub : Sprod ⊆ Ssum := by
    rintro x ⟨υ, α, β, h, rfl⟩
    obtain ⟨υ', α', β', h', heq⟩ := exists_balanced_isWTTriple h
    exact ⟨υ', α', β', h', heq.symm⟩
  have hBdd_sum : BddBelow Ssum :=
    ⟨sInf Sprod, fun y ⟨υ, α, β, h, hy⟩ ↦
      (csInf_le bddBelow_wtTripleProdSet ⟨υ, α, β, h, rfl⟩).trans
        (hy ▸ two_mul_sqrt_le_add_of_isWTTriple h)⟩
  exact le_antisymm (csInf_le_csInf hBdd_sum nonempty_wtTripleProdSet hsub) hprod_le_sum

/-- Infimum of `2 * √(α * β)` over WT-triples admitting a deterministic (`K = 1`) witness. -/
@[expose, nolint defsWithUnderscore]
noncomputable def detWTTripleInfProd : ℝ :=
  sInf {x : ℝ | ∃ (υ α β σ : ℝ) (p : Fin 1 → ℝ) (w t : Fin 1 → ℝ → ℝ),
    IsWTTripleWitness υ α β σ p w t ∧ x = 2 * Real.sqrt (α * β)}

/-- Definitional unfolding of `detWTTripleInfProd`. -/
lemma detWTTripleInfProd_def :
    detWTTripleInfProd =
      sInf {x : ℝ | ∃ (υ α β σ : ℝ) (p : Fin 1 → ℝ) (w t : Fin 1 → ℝ → ℝ),
        IsWTTripleWitness υ α β σ p w t ∧ x = 2 * Real.sqrt (α * β)} := rfl

/-- Infimum of `2 * √(α * β)` over WT-triples admitting an atomwise symmetric witness satisfying
`w i (υ - y) = w i y` and `t i (σ - υ - y) = t i y` for all `i, y`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def symmAtomWTTripleInfProd : ℝ :=
  sInf {x : ℝ | ∃ (υ α β σ : ℝ) (K : ℕ) (p : Fin K → ℝ) (w t : Fin K → ℝ → ℝ),
    IsWTTripleWitness υ α β σ p w t ∧
      (∀ i y, w i (υ - y) = w i y) ∧ (∀ i y, t i (σ - υ - y) = t i y) ∧
      x = 2 * Real.sqrt (α * β)}

/-- Definitional unfolding of `symmAtomWTTripleInfProd`. -/
lemma symmAtomWTTripleInfProd_def :
    symmAtomWTTripleInfProd =
      sInf {x : ℝ | ∃ (υ α β σ : ℝ) (K : ℕ) (p : Fin K → ℝ) (w t : Fin K → ℝ → ℝ),
        IsWTTripleWitness υ α β σ p w t ∧
          (∀ i y, w i (υ - y) = w i y) ∧ (∀ i y, t i (σ - υ - y) = t i y) ∧
          x = 2 * Real.sqrt (α * β)} := rfl

/-- Infimum of `2 * √(α * β)` over WT-triples admitting a witness symmetric in expectation,
satisfying `∑ i, p i * w i (υ - y) = ∑ i, p i * w i y` and
`∑ i, p i * t i (σ - υ - y) = ∑ i, p i * t i y` for all `y`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def symmExpWTTripleInfProd : ℝ :=
  sInf {x : ℝ | ∃ (υ α β σ : ℝ) (K : ℕ) (p : Fin K → ℝ) (w t : Fin K → ℝ → ℝ),
    IsWTTripleWitness υ α β σ p w t ∧
      (∀ y, (∑ i, p i * w i (υ - y)) = ∑ i, p i * w i y) ∧
      (∀ y, (∑ i, p i * t i (σ - υ - y)) = ∑ i, p i * t i y) ∧
      x = 2 * Real.sqrt (α * β)}

/-- Definitional unfolding of `symmExpWTTripleInfProd`. -/
lemma symmExpWTTripleInfProd_def :
    symmExpWTTripleInfProd =
      sInf {x : ℝ | ∃ (υ α β σ : ℝ) (K : ℕ) (p : Fin K → ℝ) (w t : Fin K → ℝ → ℝ),
        IsWTTripleWitness υ α β σ p w t ∧
          (∀ y, (∑ i, p i * w i (υ - y)) = ∑ i, p i * w i y) ∧
          (∀ y, (∑ i, p i * t i (σ - υ - y)) = ∑ i, p i * t i y) ∧
          x = 2 * Real.sqrt (α * β)} := rfl

private lemma indicator_Icc_ae_stepIndicator (a b : ℝ) :
    Set.indicator (Set.Icc a b) (fun _ ↦ (1 : ℝ)) =ᵐ[volume] stepIndicator a b := by
  filter_upwards [ae_notMem_singleton b] with y hyb
  by_cases hy : y ∈ Set.Ico a b
  · have hm : y ∈ Set.Icc a b := ⟨hy.1, hy.2.le⟩
    rw [Set.indicator_of_mem hm (fun _ ↦ (1 : ℝ)), stepIndicator_of_mem hy]
  · have hnot : y ∉ Set.Icc a b := fun hm ↦ hy ⟨hm.1, lt_of_le_of_ne hm.2 hyb⟩
    rw [Set.indicator_of_notMem hnot (fun _ ↦ (1 : ℝ)), stepIndicator_of_notMem hy]

private lemma realConv_congr_ae {f₁ f₂ g₁ g₂ : ℝ → ℝ}
    (hf : f₁ =ᵐ[volume] f₂) (hg : g₁ =ᵐ[volume] g₂) (x : ℝ) :
    Real.realConv f₁ g₁ x = Real.realConv f₂ g₂ x := by
  rw [Real.realConv_def, Real.realConv_def]
  have hg_shift : (fun y : ℝ ↦ g₁ (x - y)) =ᵐ[volume] fun y : ℝ ↦ g₂ (x - y) :=
    (Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving.ae hg
  refine integral_congr_ae ?_
  filter_upwards [hf, hg_shift] with y h1 h2; rw [h1, h2]

private lemma exists_symmAtom_witness_one_one_one :
    ∃ (p : Fin 1 → ℝ) (w t : Fin 1 → ℝ → ℝ),
      IsWTTripleWitness 1 1 1 2 p w t ∧
        (∀ i y, w i (1 - y) = w i y) ∧ (∀ i y, t i (2 - 1 - y) = t i y) := by
  let w₀ : ℝ → ℝ := Set.indicator (Set.Icc (0 : ℝ) 1) (fun _ ↦ (1 : ℝ))
  let t₀ : ℝ → ℝ := Set.indicator (Set.Icc (-1 : ℝ) 2) (fun _ ↦ (1 : ℝ))
  have hw1 := isStrongWTTripleWitness_one_one_one.isWTTripleWitness
  have hw_ae : w₀ =ᵐ[volume] stepIndicator 0 1 := indicator_Icc_ae_stepIndicator 0 1
  have ht_ae : t₀ =ᵐ[volume] stepIndicator (-1) 2 := indicator_Icc_ae_stepIndicator (-1) 2
  have hwt_ae : tilde w₀ =ᵐ[volume] tilde (stepIndicator 0 1) := by
    filter_upwards [(Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae
      hw_ae] with x hx
    simpa [tilde_apply] using hx
  refine ⟨fun _ ↦ 1, fun _ ↦ w₀, fun _ ↦ t₀, ?_, fun _ y ↦ ?_, fun _ y ↦ ?_⟩
  · refine (isWTTripleWitness_def 1 1 1 2 _ _ _).mpr
      ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
        fun _ ↦ zero_le_one, by simp, fun _ ↦ ?_, fun _ ↦ ?_, ?_, ?_, fun x ↦ ?_, fun x hx ↦ ?_⟩
    · exact ⟨(measurable_const.indicator measurableSet_Icc).aestronglyMeasurable,
        (hw1.w_sq_int 0).congr (by filter_upwards [hw_ae] with x hx; simp [hx]),
        fun x hx ↦ Set.indicator_of_notMem hx (fun _ ↦ (1 : ℝ)),
        (integral_congr_ae hw_ae).trans (hw1.w_int1 0)⟩
    · exact ⟨(measurable_const.indicator measurableSet_Icc).aestronglyMeasurable,
        (hw1.t_sq_int 0).congr (by filter_upwards [ht_ae] with x hx; simp [hx]),
        fun x hx ↦ Set.indicator_of_notMem hx (fun _ ↦ (1 : ℝ)), fun x hx ↦
          Set.indicator_of_mem (⟨by linarith [hx.1], by linarith [hx.2]⟩ : x ∈ Set.Icc (-1 : ℝ) 2)
            (fun _ ↦ (1 : ℝ))⟩
    · have hae2 : (fun x : ℝ ↦ t₀ x ^ 2) =ᵐ[volume] fun x : ℝ ↦ stepIndicator (-1) 2 x ^ 2 := by
        filter_upwards [ht_ae] with x hx; simp [hx]
      simpa only [Fin.sum_univ_one, one_mul, integral_congr_ae hae2] using hw1.sum_t_sq_le
    · have hae2 : (fun x : ℝ ↦ w₀ x ^ 2) =ᵐ[volume] fun x : ℝ ↦ stepIndicator 0 1 x ^ 2 := by
        filter_upwards [hw_ae] with x hx; simp [hx]
      simpa only [Fin.sum_univ_one, one_mul, integral_congr_ae hae2] using hw1.sum_w_sq_le
    · simpa [Fin.sum_univ_one, one_mul, realConv_congr_ae hw_ae hwt_ae x] using
        hw1.expected_ww_nonneg x
    · simpa [Fin.sum_univ_one, one_mul, realConv_congr_ae hw_ae ht_ae x] using
        hw1.one_le_expected_wt hx
  · dsimp only [w₀]
    have hiff : 1 - y ∈ Set.Icc (0 : ℝ) 1 ↔ y ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
    by_cases hy : y ∈ Set.Icc (0 : ℝ) 1
    · rw [Set.indicator_of_mem (hiff.mpr hy), Set.indicator_of_mem hy]
    · rw [Set.indicator_of_notMem (mt hiff.mp hy), Set.indicator_of_notMem hy]
  · dsimp only [t₀]
    have hiff : 2 - 1 - y ∈ Set.Icc (-1 : ℝ) 2 ↔ y ∈ Set.Icc (-1 : ℝ) 2 :=
      ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
    by_cases hy : y ∈ Set.Icc (-1 : ℝ) 2
    · rw [Set.indicator_of_mem (hiff.mpr hy), Set.indicator_of_mem hy]
    · rw [Set.indicator_of_notMem (mt hiff.mp hy), Set.indicator_of_notMem hy]

/-- Monotonicity comparison `wtTripleInfProd ≤ detWTTripleInfProd`. -/
theorem wtTripleInfProd_le_detWTTripleInfProd : wtTripleInfProd ≤ detWTTripleInfProd := by
  rw [wtTripleInfProd_def, detWTTripleInfProd_def]
  refine csInf_le_csInf bddBelow_wtTripleProdSet ?_ ?_
  · exact ⟨2, 1, 1, 1, 2, fun _ ↦ 1, fun _ ↦ stepIndicator 0 1, fun _ ↦ stepIndicator (-1) 2,
      isStrongWTTripleWitness_one_one_one.isWTTripleWitness, by norm_num⟩
  · rintro x ⟨υ, α, β, σ, p, w, t, hw, rfl⟩; exact ⟨υ, α, β, ⟨σ, 1, p, w, t, hw⟩, rfl⟩

/-- Monotonicity comparison `wtTripleInfProd ≤ symmAtomWTTripleInfProd`. -/
theorem wtTripleInfProd_le_symmAtomWTTripleInfProd : wtTripleInfProd ≤ symmAtomWTTripleInfProd := by
  rw [wtTripleInfProd_def, symmAtomWTTripleInfProd_def]
  refine csInf_le_csInf bddBelow_wtTripleProdSet ?_ ?_
  · obtain ⟨p, w, t, hw, hsw, hst⟩ := exists_symmAtom_witness_one_one_one
    exact ⟨2, 1, 1, 1, 2, 1, p, w, t, hw, hsw, hst, by norm_num⟩
  · rintro x ⟨υ, α, β, σ, K, p, w, t, hw, _, _, rfl⟩; exact ⟨υ, α, β, ⟨σ, K, p, w, t, hw⟩, rfl⟩

/-- Monotonicity comparison `wtTripleInfProd ≤ symmExpWTTripleInfProd`. -/
theorem wtTripleInfProd_le_symmExpWTTripleInfProd : wtTripleInfProd ≤ symmExpWTTripleInfProd := by
  rw [wtTripleInfProd_def, symmExpWTTripleInfProd_def]
  refine csInf_le_csInf bddBelow_wtTripleProdSet ?_ ?_
  · obtain ⟨p, w, t, hw, hsw, hst⟩ := exists_symmAtom_witness_one_one_one
    exact ⟨2, 1, 1, 1, 2, 1, p, w, t, hw, fun y ↦ by simp_rw [hsw], fun y ↦ by simp_rw [hst],
      by norm_num⟩
  · rintro x ⟨υ, α, β, σ, K, p, w, t, hw, _, _, rfl⟩; exact ⟨υ, α, β, ⟨σ, K, p, w, t, hw⟩, rfl⟩

/-- Monotonicity comparison `symmExpWTTripleInfProd ≤ symmAtomWTTripleInfProd`: every
atomwise-symmetric witness is symmetric in expectation. -/
theorem symmExpWTTripleInfProd_le_symmAtomWTTripleInfProd :
    symmExpWTTripleInfProd ≤ symmAtomWTTripleInfProd := by
  rw [symmExpWTTripleInfProd_def, symmAtomWTTripleInfProd_def]
  have hBdd : BddBelow {x : ℝ | ∃ (υ α β σ : ℝ) (K : ℕ) (p : Fin K → ℝ) (w t : Fin K → ℝ → ℝ),
      IsWTTripleWitness υ α β σ p w t ∧
        (∀ y, (∑ i, p i * w i (υ - y)) = ∑ i, p i * w i y) ∧
        (∀ y, (∑ i, p i * t i (σ - υ - y)) = ∑ i, p i * t i y) ∧
        x = 2 * Real.sqrt (α * β)} :=
    ⟨Real.sqrt 2, fun x ⟨υ, α, β, σ, K, p, w, t, hw, _, _, hx⟩ ↦
      hx ▸ (IsWTTriple.one_half_lt_mul ⟨σ, K, p, w, t, hw⟩).2.le⟩
  refine csInf_le_csInf hBdd ?_ ?_
  · obtain ⟨p, w, t, hw, hsw, hst⟩ := exists_symmAtom_witness_one_one_one
    exact ⟨2, 1, 1, 1, 2, 1, p, w, t, hw, hsw, hst, by norm_num⟩
  · rintro x ⟨υ, α, β, σ, K, p, w, t, hw, hsw, hst, rfl⟩
    exact ⟨υ, α, β, σ, K, p, w, t, hw, fun y ↦ by simp_rw [hsw], fun y ↦ by simp_rw [hst], rfl⟩

/-- Even the deterministic (`K = 1`) WT-triple infimum satisfies
`detWTTripleInfProd ≤ 8 * Real.sqrt 5 / 9`. -/
theorem detWTTripleInfProd_le_eight_mul_sqrt_five_div_nine :
    detWTTripleInfProd ≤ 8 * Real.sqrt 5 / 9 := by
  rw [detWTTripleInfProd_def]
  have hBdd : BddBelow {x : ℝ | ∃ (υ α β σ : ℝ) (p : Fin 1 → ℝ) (w t : Fin 1 → ℝ → ℝ),
      IsWTTripleWitness υ α β σ p w t ∧ x = 2 * Real.sqrt (α * β)} := by
    refine ⟨Real.sqrt 2, ?_⟩
    rintro x ⟨υ, α, β, σ, p, w, t, hw, rfl⟩
    exact (IsWTTriple.one_half_lt_mul ⟨σ, 1, p, w, t, hw⟩).2.le
  refine csInf_le hBdd ⟨2, 16 / 9, 5 / 9, 2 * 2, fun _ ↦ 1, _, _,
    isStrongWTTripleWitness_two_sixteen_ninths_five_ninths.isWTTripleWitness, ?_⟩
  rw [show (16 / 9 : ℝ) * (5 / 9) = (4 / 9) ^ 2 * 5 by ring,
    Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
  ring

end Infima

section Conjectures

/-- Universal WT-triple sum lower-bound predicate at threshold `c : ℝ`: every WT-triple
`(υ, α, β)` satisfies `c ≤ α + β` (parameterizing the heuristic `α + β ≳ 1.886` threshold). -/
@[expose, nolint defsWithUnderscore]
def WTTripleSumLowerBound (c : ℝ) : Prop :=
  ∀ {υ α β : ℝ}, IsWTTriple υ α β → c ≤ α + β

/-- Definitional unfolding of `WTTripleSumLowerBound`. -/
lemma wtTripleSumLowerBound_def (c : ℝ) :
    WTTripleSumLowerBound c = (∀ {υ α β : ℝ}, IsWTTriple υ α β → c ≤ α + β) := rfl

/-- Logical characterization of `WTTripleSumLowerBound`. -/
@[simp]
theorem wtTripleSumLowerBound_iff (c : ℝ) :
    WTTripleSumLowerBound c ↔ ∀ {υ α β : ℝ}, IsWTTriple υ α β → c ≤ α + β := by
  rw [wtTripleSumLowerBound_def]

/-- Universal WT-triple product lower-bound predicate at threshold `c : ℝ`: every WT-triple
`(υ, α, β)` satisfies `c ≤ 2 * Real.sqrt (α * β)` (parameterizing the heuristic
`2 * √(α * β) ≳ 1.886` threshold). -/
@[expose, nolint defsWithUnderscore]
def WTTripleProdLowerBound (c : ℝ) : Prop :=
  ∀ {υ α β : ℝ}, IsWTTriple υ α β → c ≤ 2 * Real.sqrt (α * β)

/-- Definitional unfolding of `WTTripleProdLowerBound`. -/
lemma wtTripleProdLowerBound_def (c : ℝ) :
    WTTripleProdLowerBound c =
      (∀ {υ α β : ℝ}, IsWTTriple υ α β → c ≤ 2 * Real.sqrt (α * β)) := rfl

/-- Logical characterization of `WTTripleProdLowerBound`. -/
@[simp]
theorem wtTripleProdLowerBound_iff (c : ℝ) :
    WTTripleProdLowerBound c ↔ ∀ {υ α β : ℝ}, IsWTTriple υ α β → c ≤ 2 * Real.sqrt (α * β) := by
  rw [wtTripleProdLowerBound_def]

/-- Scale-slide equivalence of universal WT-triple sum and product lower bounds at any threshold
`c : ℝ`: `(∀ υ α β, IsWTTriple υ α β → c ≤ α + β)` holds if and only if
`(∀ υ α β, IsWTTriple υ α β → c ≤ 2 * √(α * β))` holds. -/
theorem forall_isWTTriple_le_add_iff (c : ℝ) :
    (∀ {υ α β : ℝ}, IsWTTriple υ α β → c ≤ α + β) ↔
      (∀ {υ α β : ℝ}, IsWTTriple υ α β → c ≤ 2 * Real.sqrt (α * β)) := by
  constructor
  · intro hsum υ α β h
    obtain ⟨υ', α', β', h', heq⟩ := exists_balanced_isWTTriple h
    exact heq ▸ hsum h'
  · intro hprod υ α β h
    exact (hprod h).trans (two_mul_sqrt_le_add_of_isWTTriple h)

/-- Equivalence of `WTTripleSumLowerBound c` and `WTTripleProdLowerBound c` at every threshold
`c : ℝ` via scale-slide rescaling. -/
theorem wtTripleSumLowerBound_iff_prod (c : ℝ) :
    WTTripleSumLowerBound c ↔ WTTripleProdLowerBound c :=
  forall_isWTTriple_le_add_iff c

/-- Unconditional baseline: `WTTripleProdLowerBound (Real.sqrt 2)` holds for every WT-triple. -/
theorem wtTripleProdLowerBound_sqrt_two : WTTripleProdLowerBound (Real.sqrt 2) := by
  intro υ α β h; exact h.one_half_lt_mul.2.le

/-- Unconditional baseline: `WTTripleSumLowerBound (Real.sqrt 2)` holds for every WT-triple. -/
theorem wtTripleSumLowerBound_sqrt_two : WTTripleSumLowerBound (Real.sqrt 2) :=
  (wtTripleSumLowerBound_iff_prod (Real.sqrt 2)).mpr wtTripleProdLowerBound_sqrt_two

/-- Sharpness baseline: `WTTripleProdLowerBound 2` is false, witnessed by `(2, 16 / 9, 5 / 9)`. -/
theorem not_wtTripleProdLowerBound_two : ¬ WTTripleProdLowerBound 2 := by
  intro h
  obtain ⟨υ, α, β, hw, hlt⟩ := exists_isStrongWTTriple_lt_two
  exact absurd (h hw.isWTTriple) (not_le_of_gt hlt)

/-- Sharpness baseline: `WTTripleSumLowerBound 2` is false by scale-slide equivalence. -/
theorem not_wtTripleSumLowerBound_two : ¬ WTTripleSumLowerBound 2 := by
  rw [wtTripleSumLowerBound_iff_prod]; exact not_wtTripleProdLowerBound_two

/-- Open conjecture that random WT-triple witnesses strictly outperform deterministic (`K = 1`)
witnesses: `wtTripleInfProd < detWTTripleInfProd`. -/
@[expose, nolint defsWithUnderscore]
def RandomBeatsDeterministicWTTripleConjecture : Prop :=
  wtTripleInfProd < detWTTripleInfProd

/-- Definitional unfolding of `RandomBeatsDeterministicWTTripleConjecture`. -/
lemma randomBeatsDeterministicWTTripleConjecture_def :
    RandomBeatsDeterministicWTTripleConjecture = (wtTripleInfProd < detWTTripleInfProd) := rfl

/-- Logical characterization of `RandomBeatsDeterministicWTTripleConjecture`. -/
@[simp]
theorem randomBeatsDeterministicWTTripleConjecture_iff :
    RandomBeatsDeterministicWTTripleConjecture ↔ wtTripleInfProd < detWTTripleInfProd := by
  rw [randomBeatsDeterministicWTTripleConjecture_def]

/-- Open conjecture that asymmetric random WT-triple witnesses strictly outperform
atomwise-symmetric witnesses: `wtTripleInfProd < symmAtomWTTripleInfProd`. -/
@[expose, nolint defsWithUnderscore]
def RandomBeatsSymmAtomWTTripleConjecture : Prop :=
  wtTripleInfProd < symmAtomWTTripleInfProd

/-- Definitional unfolding of `RandomBeatsSymmAtomWTTripleConjecture`. -/
lemma randomBeatsSymmAtomWTTripleConjecture_def :
    RandomBeatsSymmAtomWTTripleConjecture = (wtTripleInfProd < symmAtomWTTripleInfProd) := rfl

/-- Logical characterization of `RandomBeatsSymmAtomWTTripleConjecture`. -/
@[simp]
theorem randomBeatsSymmAtomWTTripleConjecture_iff :
    RandomBeatsSymmAtomWTTripleConjecture ↔ wtTripleInfProd < symmAtomWTTripleInfProd := by
  rw [randomBeatsSymmAtomWTTripleConjecture_def]

/-- Open conjecture that asymmetric random WT-triple witnesses strictly outperform witnesses
symmetric in expectation: `wtTripleInfProd < symmExpWTTripleInfProd`. -/
@[expose, nolint defsWithUnderscore]
def RandomBeatsSymmExpWTTripleConjecture : Prop :=
  wtTripleInfProd < symmExpWTTripleInfProd

/-- Definitional unfolding of `RandomBeatsSymmExpWTTripleConjecture`. -/
lemma randomBeatsSymmExpWTTripleConjecture_def :
    RandomBeatsSymmExpWTTripleConjecture = (wtTripleInfProd < symmExpWTTripleInfProd) := rfl

/-- Logical characterization of `RandomBeatsSymmExpWTTripleConjecture`. -/
@[simp]
theorem randomBeatsSymmExpWTTripleConjecture_iff :
    RandomBeatsSymmExpWTTripleConjecture ↔ wtTripleInfProd < symmExpWTTripleInfProd := by
  rw [randomBeatsSymmExpWTTripleConjecture_def]

/-- The expectation-symmetric conjecture implies the atomwise-symmetric conjecture. -/
theorem randomBeatsSymmExpWTTripleConjecture_imp_symmAtom :
    RandomBeatsSymmExpWTTripleConjecture → RandomBeatsSymmAtomWTTripleConjecture := fun h ↦
  lt_of_lt_of_le h symmExpWTTripleInfProd_le_symmAtomWTTripleInfProd

end Conjectures

end Papers.arxiv_2610_36207
