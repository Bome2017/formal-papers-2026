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

public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
public import Papers.arxiv_2609_29469.MinkowskiEmbedding
public import Papers.arxiv_2609_29469.RealBasis

import TauCeti.FieldTheory.IntermediateField.Quadratic

/-!
# Real Biquadratic Field Structure and Conjugate Classification

Formalization of the real biquadratic field `ℚ(√a, √b)`, its canonical basis `(1, √(ab), √a, √b)`,
its totally real signature `(4, 0)`, and the sign classification of its three non-identity
embeddings from Sections 1 and 5 of Dhanda, Flynn, and Haynes, *A geometric proof of Peck's theorem*
(`arXiv:2609.29469`).

## Main declarations

* `Papers.arxiv_2609_29469.biquadAlpha`,
  `Papers.arxiv_2609_29469.isRealNumberFieldBasis_biquad`: canonical real biquadratic tuple
  `(√(ab), √a, √b)` and proof that `(1, √(ab), √a, √b)` is a `ℚ`-basis of `ℚ(√a, √b)`.
* `Papers.arxiv_2609_29469.isTotallyReal_biquad`,
  `Papers.arxiv_2609_29469.biquad_nrComplexPlaces_eq_zero`,
  `Papers.arxiv_2609_29469.biquad_nrRealPlaces_eq_four`,
  `Papers.arxiv_2609_29469.exists_biquad_sigmaConj`: signature `(4, 0)` and sign classification
  of the three non-identity embeddings `σ_{k₁}, σ_{k₂}, σ_{k₃}`.

## Source correspondence

* `PeckGeomV2.11.tex` (arXiv:2609.29469), Section 1 (`thm.Biquad`, lines 115–118): `biquadAlpha`,
  `isRealNumberFieldBasis_biquad`.
* `PeckGeomV2.11.tex` (arXiv:2609.29469), Section 5 (lines 507–516): `isTotallyReal_biquad`,
  `biquad_nrComplexPlaces_eq_zero`, `biquad_nrRealPlaces_eq_four`, `exists_biquad_sigmaConj`.

## Formalization Notes

None.
-/

public section

open Module NumberField NumberField.InfinitePlace

namespace Papers.arxiv_2609_29469

section BiquadraticBasis

/-- The canonical real biquadratic tuple `(√(ab), √a, √b)` for natural numbers `a, b`. -/
noncomputable def biquadAlpha (a b : ℕ) : Fin 3 → ℝ :=
  ![Real.sqrt ((a * b : ℕ) : ℝ), Real.sqrt (a : ℝ), Real.sqrt (b : ℝ)]

/-- Definitional expansion of `biquadAlpha`. -/
theorem biquadAlpha_def (a b : ℕ) :
    biquadAlpha a b =
      ![Real.sqrt ((a * b : ℕ) : ℝ), Real.sqrt (a : ℝ), Real.sqrt (b : ℝ)] := by
  rw [biquadAlpha]

@[simp, grind =]
theorem biquadAlpha_zero (a b : ℕ) : biquadAlpha a b 0 = Real.sqrt ((a * b : ℕ) : ℝ) := by
  rw [biquadAlpha]; rfl

@[simp, grind =]
theorem biquadAlpha_one (a b : ℕ) : biquadAlpha a b 1 = Real.sqrt (a : ℝ) := by
  rw [biquadAlpha]; rfl

@[simp, grind =]
theorem biquadAlpha_two (a b : ℕ) : biquadAlpha a b 2 = Real.sqrt (b : ℝ) := by
  rw [biquadAlpha]; rfl

private lemma sqrt_ab_eq_mul {a b : ℕ} (ha : 0 < a) :
    Real.sqrt ((a * b : ℕ) : ℝ) = Real.sqrt (a : ℝ) * Real.sqrt (b : ℝ) := by
  rw [Nat.cast_mul, Real.sqrt_mul (Nat.cast_pos.mpr ha).le]

private lemma biquad_adjoin_eq_sup {a b : ℕ} (ha : 0 < a) :
    IntermediateField.adjoin ℚ (Set.range (biquadAlpha a b)) =
      IntermediateField.adjoin ℚ {Real.sqrt (a : ℝ)} ⊔
        IntermediateField.adjoin ℚ {Real.sqrt (b : ℝ)} := by
  apply le_antisymm
  · rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · dsimp
      rw [biquadAlpha_zero, sqrt_ab_eq_mul ha]
      exact IntermediateField.mul_mem _
        (IsConcreteLE.le_iff.mp le_sup_left (IntermediateField.mem_adjoin_simple_self ℚ _))
        (IsConcreteLE.le_iff.mp le_sup_right (IntermediateField.mem_adjoin_simple_self ℚ _))
    · dsimp
      rw [biquadAlpha_one]
      exact IsConcreteLE.le_iff.mp le_sup_left (IntermediateField.mem_adjoin_simple_self ℚ _)
    · dsimp
      rw [biquadAlpha_two]
      exact IsConcreteLE.le_iff.mp le_sup_right (IntermediateField.mem_adjoin_simple_self ℚ _)
  · refine sup_le ?_ ?_
    · exact IntermediateField.adjoin_simple_le_iff.mpr
        (IntermediateField.subset_adjoin ℚ _ ⟨1, by simp⟩)
    · exact IntermediateField.adjoin_simple_le_iff.mpr
        (IntermediateField.subset_adjoin ℚ _ ⟨2, by simp⟩)

private lemma sqrt_b_notMem_adjoin_sqrt_a {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hna : ¬ IsSquare a) (hnb : ¬ IsSquare b) (hnab : ¬ IsSquare (a * b)) :
    Real.sqrt (b : ℝ) ∉ IntermediateField.adjoin ℚ {Real.sqrt (a : ℝ)} := by
  intro hmem
  have hsq : Real.sqrt (a : ℝ) ^ 2 ∈ (⊥ : IntermediateField ℚ ℝ) := by
    rw [Real.sq_sqrt (Nat.cast_pos.mpr ha).le]
    exact IntermediateField.natCast_mem _ a
  have hmem' : Real.sqrt (b : ℝ) ∈ (⊥ : IntermediateField ℚ ℝ) ⊔
      IntermediateField.adjoin ℚ {Real.sqrt (a : ℝ)} := by
    rw [bot_sup_eq]
    exact hmem
  obtain ⟨p, q, hp, hq, heq⟩ := (TauCeti.IntermediateField.mem_sup_adjoin_sq hsq).mp hmem'
  obtain ⟨p₀, hp₀⟩ := IntermediateField.mem_bot.mp hp
  obtain ⟨q₀, hq₀⟩ := IntermediateField.mem_bot.mp hq
  have hpR : p = (p₀ : ℝ) := by simpa using hp₀.symm
  have hqR : q = (q₀ : ℝ) := by simpa using hq₀.symm
  rw [hpR, hqR] at heq
  have hsq_eq : (b : ℝ) = ((p₀ : ℝ) ^ 2 + (q₀ : ℝ) ^ 2 * (a : ℝ)) +
      2 * (p₀ : ℝ) * (q₀ : ℝ) * Real.sqrt (a : ℝ) := by
    have h1 := congrArg (· ^ 2) heq
    rw [Real.sq_sqrt (Nat.cast_pos.mpr hb).le] at h1
    have h2 : ((p₀ : ℝ) + (q₀ : ℝ) * Real.sqrt (a : ℝ)) ^ 2 =
        ((p₀ : ℝ) ^ 2 + (q₀ : ℝ) ^ 2 * Real.sqrt (a : ℝ) ^ 2) +
          2 * (p₀ : ℝ) * (q₀ : ℝ) * Real.sqrt (a : ℝ) := by ring
    rw [h2, Real.sq_sqrt (Nat.cast_pos.mpr ha).le] at h1
    exact h1
  by_cases hpq : p₀ * q₀ = 0
  · rcases mul_eq_zero.mp hpq with rfl | rfl
    · have hprod : Real.sqrt ((a * b : ℕ) : ℝ) = ((q₀ * (a : ℚ) : ℚ) : ℝ) := by
        rw [sqrt_ab_eq_mul ha, heq]
        simp only [Rat.cast_zero, zero_add, Rat.cast_mul, Rat.cast_natCast]
        calc Real.sqrt (a : ℝ) * ((q₀ : ℝ) * Real.sqrt (a : ℝ))
            = (q₀ : ℝ) * (Real.sqrt (a : ℝ) ^ 2) := by ring
          _ = (q₀ : ℝ) * (a : ℝ) := by rw [Real.sq_sqrt (Nat.cast_pos.mpr ha).le]
      exact (irrational_sqrt_natCast_iff.mpr hnab).ne_rat (q₀ * a) hprod
    · have hb_rat : Real.sqrt (b : ℝ) = (p₀ : ℝ) := by simpa using heq
      exact (irrational_sqrt_natCast_iff.mpr hnb).ne_rat p₀ hb_rat
  · have h2pq : (2 * p₀ * q₀ : ℝ) ≠ 0 := by
      exact_mod_cast mul_ne_zero (mul_ne_zero (by norm_num) (left_ne_zero_of_mul hpq))
        (right_ne_zero_of_mul hpq)
    let r : ℚ := ((b : ℚ) - p₀ ^ 2 - q₀ ^ 2 * (a : ℚ)) / (2 * p₀ * q₀)
    have ha_rat : Real.sqrt (a : ℝ) = (r : ℝ) := by
      dsimp [r]
      push_cast
      rw [eq_div_iff h2pq]
      linarith
    exact (irrational_sqrt_natCast_iff.mpr hna).ne_rat r ha_rat

private lemma finrank_adjoin_biquad {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hna : ¬ IsSquare a) (hnb : ¬ IsSquare b) (hnab : ¬ IsSquare (a * b)) :
    Module.finrank ℚ (IntermediateField.adjoin ℚ (Set.range (biquadAlpha a b))) = 4 := by
  let F : IntermediateField ℚ ℝ := IntermediateField.adjoin ℚ {Real.sqrt (a : ℝ)}
  have hF : Module.finrank ℚ F = 2 := by
    refine TauCeti.IntermediateField.finrank_adjoin_simple_eq_two_of_not_isSquare
      (a := (a : ℚ)) (x := Real.sqrt (a : ℝ)) ?_ ?_
    · rw [Real.sq_sqrt (Nat.cast_pos.mpr ha).le]
      simp
    · rwa [Rat.isSquare_natCast_iff]
  have hsqF : Real.sqrt (b : ℝ) ^ 2 ∈ F := by
    rw [Real.sq_sqrt (Nat.cast_pos.mpr hb).le]
    exact F.natCast_mem b
  have hnot : Real.sqrt (b : ℝ) ∉ F := sqrt_b_notMem_adjoin_sqrt_a ha hb hna hnb hnab
  have hsup := F.finrank_sup_adjoin_simple_eq_mul_two hsqF hnot
  rw [biquad_adjoin_eq_sup ha, hsup, hF]

private lemma linearIndependent_biquadAlpha {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hna : ¬ IsSquare a) (hnb : ¬ IsSquare b) (hnab : ¬ IsSquare (a * b)) :
    LinearIndependent ℚ (Fin.cons (1 : ℝ) (biquadAlpha a b) : Fin 4 → ℝ) := by
  let F : IntermediateField ℚ ℝ := IntermediateField.adjoin ℚ {Real.sqrt (a : ℝ)}
  have hnot : Real.sqrt (b : ℝ) ∉ F := sqrt_b_notMem_adjoin_sqrt_a ha hb hna hnb hnab
  have hirr_a : Irrational (Real.sqrt (a : ℝ)) := irrational_sqrt_natCast_iff.mpr hna
  rw [Fintype.linearIndependent_iff]
  intro g hg
  rw [Fin.sum_univ_four] at hg
  simp only [Rat.smul_def] at hg
  change (g 0 : ℝ) * 1 + (g 1 : ℝ) * biquadAlpha a b 0 +
      (g 2 : ℝ) * biquadAlpha a b 1 + (g 3 : ℝ) * biquadAlpha a b 2 = 0 at hg
  rw [mul_one, biquadAlpha_zero, biquadAlpha_one, biquadAlpha_two, sqrt_ab_eq_mul ha] at hg
  have hrat_mem : ∀ q : ℚ, (q : ℝ) ∈ F := fun q ↦ by simp
  let x : ℝ := (g 0 : ℝ) + (g 2 : ℝ) * Real.sqrt (a : ℝ)
  let y : ℝ := (g 1 : ℝ) * Real.sqrt (a : ℝ) + (g 3 : ℝ)
  have hxF : x ∈ F :=
    F.add_mem (hrat_mem _)
      (F.mul_mem (hrat_mem _) (IntermediateField.mem_adjoin_simple_self ℚ _))
  have hyF : y ∈ F :=
    F.add_mem (F.mul_mem (hrat_mem _) (IntermediateField.mem_adjoin_simple_self ℚ _))
      (hrat_mem _)
  have hlin : x + y * Real.sqrt (b : ℝ) = 0 := by
    dsimp [x, y]
    linarith
  have hy0 : y = 0 := by
    by_contra hy_ne
    have hmem_b : Real.sqrt (b : ℝ) ∈ F := by
      have hdiv : Real.sqrt (b : ℝ) = -x / y := by
        rw [eq_div_iff hy_ne]
        linarith
      rw [hdiv]
      exact F.div_mem (F.neg_mem hxF) hyF
    exact hnot hmem_b
  have hx0 : x = 0 := by
    rw [hy0, zero_mul, add_zero] at hlin
    exact hlin
  have hg1 : g 1 = 0 := by
    by_contra h1
    have hrat : Real.sqrt (a : ℝ) = ((-g 3 / g 1 : ℚ) : ℝ) := by
      push_cast
      have h1R : (g 1 : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr h1
      rw [eq_div_iff h1R]
      dsimp [y] at hy0
      linarith
    exact hirr_a.ne_rat (-g 3 / g 1) hrat
  have hg3 : g 3 = 0 := by
    dsimp [y] at hy0
    rw [hg1, Rat.cast_zero, zero_mul, zero_add, Rat.cast_eq_zero] at hy0
    exact hy0
  have hg2 : g 2 = 0 := by
    by_contra h2
    have hrat : Real.sqrt (a : ℝ) = ((-g 0 / g 2 : ℚ) : ℝ) := by
      push_cast
      have h2R : (g 2 : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr h2
      rw [eq_div_iff h2R]
      dsimp [x] at hx0
      linarith
    exact hirr_a.ne_rat (-g 0 / g 2) hrat
  have hg0 : g 0 = 0 := by
    dsimp [x] at hx0
    rw [hg2, Rat.cast_zero, zero_mul, add_zero, Rat.cast_eq_zero] at hx0
    exact hx0
  intro i
  fin_cases i <;> assumption

/-- **Biquadratic field basis**: if `a, b > 0` and none of `a, b, a * b` is a square, then
`(1, √(ab), √a, √b)` is a `ℚ`-basis of the real biquadratic field `ℚ(√a, √b)`. -/
theorem isRealNumberFieldBasis_biquad {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hna : ¬ IsSquare a) (hnb : ¬ IsSquare b) (hnab : ¬ IsSquare (a * b)) :
    IsRealNumberFieldBasis (biquadAlpha a b) := by
  let K := IntermediateField.adjoin ℚ (Set.range (biquadAlpha a b))
  have hli : LinearIndependent ℚ (Fin.cons (1 : ℝ) (biquadAlpha a b) : Fin 4 → ℝ) :=
    linearIndependent_biquadAlpha ha hb hna hnb hnab
  have hfin_eq : Module.finrank ℚ K = 4 := finrank_adjoin_biquad ha hb hna hnb hnab
  have hfin : Module.Finite ℚ K := Module.finite_of_finrank_pos (by omega)
  have hv_mem : ∀ j : Fin 4, (Fin.cons (1 : ℝ) (biquadAlpha a b) : Fin 4 → ℝ) j ∈ K :=
    Fin.cases (motive := fun j : Fin 4 ↦
        (Fin.cons (1 : ℝ) (biquadAlpha a b) : Fin 4 → ℝ) j ∈ K)
      K.one_mem (fun i ↦ IntermediateField.subset_adjoin ℚ _ ⟨i, rfl⟩)
  let v : Fin 4 → K := fun j ↦ ⟨(Fin.cons (1 : ℝ) (biquadAlpha a b) : Fin 4 → ℝ) j, hv_mem j⟩
  have hliK : LinearIndependent ℚ v :=
    LinearIndependent.of_comp K.val.toLinearMap hli
  have hspan_top : Submodule.span ℚ (Set.range v) = (⊤ : Submodule ℚ K) := by
    refine Submodule.eq_top_of_finrank_eq ?_
    rw [finrank_span_eq_card hliK, Fintype.card_fin, hfin_eq]
  rw [isRealNumberFieldBasis_def]
  refine ⟨hli, ?_⟩
  apply le_antisymm
  · intro x hx
    have hx_top : (⟨x, hx⟩ : K) ∈ Submodule.span ℚ (Set.range v) := by
      rw [hspan_top]
      trivial
    have hx_map : x ∈ (Submodule.span ℚ (Set.range v)).map K.val.toLinearMap :=
      ⟨⟨x, hx⟩, hx_top, rfl⟩
    have hmap : (Submodule.span ℚ (Set.range v)).map K.val.toLinearMap =
        Submodule.span ℚ (Set.range (Fin.cons (1 : ℝ) (biquadAlpha a b) : Fin 4 → ℝ)) := by
      rw [Submodule.map_span, ← Set.range_comp]
      rfl
    exact hmap ▸ hx_map
  · rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    exact (v j).2

end BiquadraticBasis

section BiquadraticStructure

private lemma biquad_adjoin_pair_eq_top {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hna : ¬ IsSquare a) (hnb : ¬ IsSquare b) (hnab : ¬ IsSquare (a * b)) :
    let hα := isRealNumberFieldBasis_biquad ha hb hna hnb hnab
    Algebra.adjoin ℚ ({hα.basis 2, hα.basis 3} : Set _) = ⊤ := by
  intro hα
  let K := IntermediateField.adjoin ℚ (Set.range (biquadAlpha a b))
  let bas := hα.basis
  have h1 : (bas 1 : ℝ) = Real.sqrt ((a * b : ℕ) : ℝ) :=
    (hα.basis_succ 0).trans (biquadAlpha_zero a b)
  have h2 : (bas 2 : ℝ) = Real.sqrt (a : ℝ) :=
    (hα.basis_succ 1).trans (biquadAlpha_one a b)
  have h3 : (bas 3 : ℝ) = Real.sqrt (b : ℝ) :=
    (hα.basis_succ 2).trans (biquadAlpha_two a b)
  have hbas1 : bas 1 = bas 2 * bas 3 := by
    apply Subtype.ext
    change (bas 1 : ℝ) = (bas 2 : ℝ) * (bas 3 : ℝ)
    rw [h1, h2, h3, sqrt_ab_eq_mul ha]
  rw [eq_top_iff]
  intro x _
  have hspan : x ∈ Submodule.span ℚ (Set.range bas) := by
    rw [bas.span_eq]; trivial
  have hsub : Submodule.span ℚ (Set.range bas) ≤
      (Algebra.adjoin ℚ ({bas 2, bas 3} : Set K)).toSubmodule := by
    rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    fin_cases j
    · change bas 0 ∈ _; rw [hα.basis_zero]; exact Subalgebra.one_mem _
    · change bas 1 ∈ _; rw [hbas1]
      exact Subalgebra.mul_mem _ (Algebra.subset_adjoin (by simp))
        (Algebra.subset_adjoin (by simp))
    · change bas 2 ∈ _; exact Algebra.subset_adjoin (by simp)
    · change bas 3 ∈ _; exact Algebra.subset_adjoin (by simp)
  exact hsub hspan

private lemma biquad_emb_sq_eq {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hna : ¬ IsSquare a) (hnb : ¬ IsSquare b) (hnab : ¬ IsSquare (a * b))
    (φ : IntermediateField.adjoin ℚ (Set.range (biquadAlpha a b)) →+* ℂ) :
    let hα := isRealNumberFieldBasis_biquad ha hb hna hnb hnab
    (φ (hα.basis 2) = (Real.sqrt (a : ℝ) : ℂ) ∨
        φ (hα.basis 2) = -(Real.sqrt (a : ℝ) : ℂ)) ∧
      (φ (hα.basis 3) = (Real.sqrt (b : ℝ) : ℂ) ∨
        φ (hα.basis 3) = -(Real.sqrt (b : ℝ) : ℂ)) := by
  intro hα
  let K := IntermediateField.adjoin ℚ (Set.range (biquadAlpha a b))
  let bas := hα.basis
  have h2_coe : (bas 2 : ℝ) = Real.sqrt (a : ℝ) :=
    (hα.basis_succ 1).trans (biquadAlpha_one a b)
  have h3_coe : (bas 3 : ℝ) = Real.sqrt (b : ℝ) :=
    (hα.basis_succ 2).trans (biquadAlpha_two a b)
  have hsq2 : bas 2 ^ 2 = (a : K) := by
    apply Subtype.ext
    change (bas 2 : ℝ) ^ 2 = (a : ℝ)
    rw [h2_coe, Real.sq_sqrt (Nat.cast_pos.mpr ha).le]
  have hsq3 : bas 3 ^ 2 = (b : K) := by
    apply Subtype.ext
    change (bas 3 : ℝ) ^ 2 = (b : ℝ)
    rw [h3_coe, Real.sq_sqrt (Nat.cast_pos.mpr hb).le]
  constructor
  · have h2 : φ (bas 2) ^ 2 = ((Real.sqrt (a : ℝ) : ℝ) : ℂ) ^ 2 := by
      rw [← map_pow, hsq2, map_natCast, ← Complex.ofReal_pow,
        Real.sq_sqrt (Nat.cast_pos.mpr ha).le, Complex.ofReal_natCast]
    exact sq_eq_sq_iff_eq_or_eq_neg.mp h2
  · have h3 : φ (bas 3) ^ 2 = ((Real.sqrt (b : ℝ) : ℝ) : ℂ) ^ 2 := by
      rw [← map_pow, hsq3, map_natCast, ← Complex.ofReal_pow,
        Real.sq_sqrt (Nat.cast_pos.mpr hb).le, Complex.ofReal_natCast]
    exact sq_eq_sq_iff_eq_or_eq_neg.mp h3

/-- The real biquadratic field `ℚ(√a, √b)` is totally real. -/
theorem isTotallyReal_biquad {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hna : ¬ IsSquare a) (hnb : ¬ IsSquare b) (hnab : ¬ IsSquare (a * b)) :
    NumberField.IsTotallyReal (IntermediateField.adjoin ℚ (Set.range (biquadAlpha a b))) := by
  rw [NumberField.isTotallyReal_iff]
  intro w
  rw [InfinitePlace.isReal_iff, ComplexEmbedding.isReal_iff]
  apply RingHom.ext
  have halg : (ComplexEmbedding.conjugate w.embedding).toRatAlgHom =
      w.embedding.toRatAlgHom := by
    apply AlgHom.ext_of_adjoin_eq_top (biquad_adjoin_pair_eq_top ha hb hna hnb hnab)
    intro x hx
    obtain ⟨h2, h3⟩ := biquad_emb_sq_eq ha hb hna hnb hnab w.embedding
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · simp only [RingHom.toRatAlgHom_apply, ComplexEmbedding.conjugate_coe_eq]
      rcases h2 with h | h <;> rw [h] <;> simp
    · simp only [RingHom.toRatAlgHom_apply, ComplexEmbedding.conjugate_coe_eq]
      rcases h3 with h | h <;> rw [h] <;> simp
  intro x
  exact AlgHom.congr_fun halg x

/-- The real biquadratic field `ℚ(√a, √b)` has `nrComplexPlaces = 0`. -/
theorem biquad_nrComplexPlaces_eq_zero {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hna : ¬ IsSquare a) (hnb : ¬ IsSquare b) (hnab : ¬ IsSquare (a * b)) :
    have : NumberField (IntermediateField.adjoin ℚ (Set.range (biquadAlpha a b))) :=
      (isRealNumberFieldBasis_biquad ha hb hna hnb hnab).numberField
    nrComplexPlaces (IntermediateField.adjoin ℚ (Set.range (biquadAlpha a b))) = 0 := by
  intro _
  have : NumberField.IsTotallyReal (IntermediateField.adjoin ℚ (Set.range (biquadAlpha a b))) :=
    isTotallyReal_biquad ha hb hna hnb hnab
  exact NumberField.IsTotallyReal.nrComplexPlaces_eq_zero _

/-- The real biquadratic field `ℚ(√a, √b)` has `nrRealPlaces = 4`. -/
theorem biquad_nrRealPlaces_eq_four {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hna : ¬ IsSquare a) (hnb : ¬ IsSquare b) (hnab : ¬ IsSquare (a * b)) :
    have : NumberField (IntermediateField.adjoin ℚ (Set.range (biquadAlpha a b))) :=
      (isRealNumberFieldBasis_biquad ha hb hna hnb hnab).numberField
    nrRealPlaces (IntermediateField.adjoin ℚ (Set.range (biquadAlpha a b))) = 4 := by
  intro _
  have hα := isRealNumberFieldBasis_biquad ha hb hna hnb hnab
  have : NumberField.IsTotallyReal (IntermediateField.adjoin ℚ (Set.range (biquadAlpha a b))) :=
    isTotallyReal_biquad ha hb hna hnb hnab
  rw [← NumberField.IsTotallyReal.finrank, hα.finrank_eq]

/-- **Sign classification of the three non-identity embeddings** `sigmaConj hdim k` (`k : Fin 3`)
of `ℚ(√a, √b)`: there exist pairwise distinct indices `k₁, k₂, k₃ : Fin 3` such that
`σ_{k₁} : (√a, √b) ↦ (-√a, √b)`, `σ_{k₂} : (√a, √b) ↦ (√a, -√b)`, and
`σ_{k₃} : (√a, √b) ↦ (-√a, -√b)`. -/
theorem exists_biquad_sigmaConj {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hna : ¬ IsSquare a) (hnb : ¬ IsSquare b) (hnab : ¬ IsSquare (a * b)) :
    let hα := isRealNumberFieldBasis_biquad ha hb hna hnb hnab
    have : NumberField (IntermediateField.adjoin ℚ (Set.range (biquadAlpha a b))) := hα.numberField
    let hdim : Module.finrank ℚ (IntermediateField.adjoin ℚ (Set.range (biquadAlpha a b))) =
        3 + 1 := hα.finrank_eq
    ∃ k₁ k₂ k₃ : Fin 3, k₁ ≠ k₂ ∧ k₁ ≠ k₃ ∧ k₂ ≠ k₃ ∧
      sigmaConj hdim k₁ (hα.basis 2) = -(Real.sqrt (a : ℝ) : ℂ) ∧
      sigmaConj hdim k₁ (hα.basis 3) = (Real.sqrt (b : ℝ) : ℂ) ∧
      sigmaConj hdim k₁ (hα.basis 1) = -(Real.sqrt ((a * b : ℕ) : ℝ) : ℂ) ∧
      sigmaConj hdim k₂ (hα.basis 2) = (Real.sqrt (a : ℝ) : ℂ) ∧
      sigmaConj hdim k₂ (hα.basis 3) = -(Real.sqrt (b : ℝ) : ℂ) ∧
      sigmaConj hdim k₂ (hα.basis 1) = -(Real.sqrt ((a * b : ℕ) : ℝ) : ℂ) ∧
      sigmaConj hdim k₃ (hα.basis 2) = -(Real.sqrt (a : ℝ) : ℂ) ∧
      sigmaConj hdim k₃ (hα.basis 3) = -(Real.sqrt (b : ℝ) : ℂ) ∧
      sigmaConj hdim k₃ (hα.basis 1) = (Real.sqrt ((a * b : ℕ) : ℝ) : ℂ) := by
  classical
  intro hα _ hdim
  let K := IntermediateField.adjoin ℚ (Set.range (biquadAlpha a b))
  let bas := hα.basis
  have h1_coe : (bas 1 : ℝ) = Real.sqrt ((a * b : ℕ) : ℝ) :=
    (hα.basis_succ 0).trans (biquadAlpha_zero a b)
  have h2_coe : (bas 2 : ℝ) = Real.sqrt (a : ℝ) :=
    (hα.basis_succ 1).trans (biquadAlpha_one a b)
  have h3_coe : (bas 3 : ℝ) = Real.sqrt (b : ℝ) :=
    (hα.basis_succ 2).trans (biquadAlpha_two a b)
  have hbas1 : bas 1 = bas 2 * bas 3 := by
    apply Subtype.ext
    change (bas 1 : ℝ) = (bas 2 : ℝ) * (bas 3 : ℝ)
    rw [h1_coe, h2_coe, h3_coe, sqrt_ab_eq_mul ha]
  let sa : ℂ := (Real.sqrt (a : ℝ) : ℂ)
  let sb : ℂ := (Real.sqrt (b : ℝ) : ℂ)
  have hsa_pos : 0 < Real.sqrt (a : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr ha)
  have hsb_pos : 0 < Real.sqrt (b : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hb)
  have hsa_ne : sa ≠ -sa := by
    intro h
    have hre := congrArg Complex.re h
    simp only [sa, Complex.ofReal_re, Complex.neg_re] at hre
    linarith
  have hsb_ne : sb ≠ -sb := by
    intro h
    have hre := congrArg Complex.re h
    simp only [sb, Complex.ofReal_re, Complex.neg_re] at hre
    linarith
  let g : (K →+* ℂ) → ℂ × ℂ := fun φ ↦ (φ (bas 2), φ (bas 3))
  have hg_inj : Function.Injective g := by
    intro φ₁ φ₂ hφ
    have hpair := Prod.ext_iff.mp hφ
    have halg : φ₁.toRatAlgHom = φ₂.toRatAlgHom := by
      apply AlgHom.ext_of_adjoin_eq_top (biquad_adjoin_pair_eq_top ha hb hna hnb hnab)
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl
      · exact hpair.1
      · exact hpair.2
    exact RingHom.ext fun x ↦ AlgHom.congr_fun halg x
  let S : Finset (ℂ × ℂ) := {(sa, sb), (-sa, sb), (sa, -sb), (-sa, -sb)}
  have hsub : Finset.univ.image g ⊆ S := by
    intro p hp
    obtain ⟨φ, -, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨h2, h3⟩ := biquad_emb_sq_eq ha hb hna hnb hnab φ
    dsimp [g]
    rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3
    · rw [h2, h3]; simp [S, sa, sb]
    · rw [h2, h3]; simp [S, sa, sb]
    · rw [h2, h3]; simp [S, sa, sb]
    · rw [h2, h3]; simp [S, sa, sb]
  have hcard_univ : Fintype.card (K →+* ℂ) = 4 := by
    rw [Fintype.card_congr (embeddingsEquiv hdim).symm, Fintype.card_fin]
  have hcard_S : S.card ≤ 4 := by
    refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
    refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
    refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
    simp
  have himg_eq : Finset.univ.image g = S := by
    refine Finset.eq_of_subset_of_card_le hsub ?_
    rw [Finset.card_image_of_injective _ hg_inj, Finset.card_univ, hcard_univ]
    exact hcard_S
  have hex_sigma : ∀ p ∈ S, p ≠ (sa, sb) →
      ∃ k : Fin 3, sigmaConj hdim k (bas 2) = p.1 ∧ sigmaConj hdim k (bas 3) = p.2 := by
    intro p hp hp0
    rw [← himg_eq] at hp
    obtain ⟨φ, -, hφp⟩ := Finset.mem_image.mp hp
    let j : Fin 4 := (embeddingsEquiv hdim).symm φ
    have hj_eq : embeddingsEquiv hdim j = φ := (embeddingsEquiv hdim).apply_symm_apply φ
    have hj0 : j ≠ 0 := by
      intro hj
      have hφ0 : φ = (realPlace K).embedding := by
        rw [← hj_eq, hj, embeddingsEquiv_zero]
      apply hp0
      rw [← hφp]
      dsimp [g]
      rw [hφ0, embedding_realPlace]
      ext1 <;> simp [sa, sb, h2_coe, h3_coe]
    obtain ⟨k, hk⟩ := Fin.exists_succ_eq.mpr hj0
    refine ⟨k, ?_, ?_⟩
    · rw [sigmaConj_def, hk, hj_eq]
      exact congrArg Prod.fst hφp
    · rw [sigmaConj_def, hk, hj_eq]
      exact congrArg Prod.snd hφp
  obtain ⟨k₁, hk₁a, hk₁b⟩ :=
    hex_sigma (-sa, sb) (by simp [S]) (fun h ↦ hsa_ne (Prod.ext_iff.mp h).1.symm)
  obtain ⟨k₂, hk₂a, hk₂b⟩ :=
    hex_sigma (sa, -sb) (by simp [S]) (fun h ↦ hsb_ne (Prod.ext_iff.mp h).2.symm)
  obtain ⟨k₃, hk₃a, hk₃b⟩ :=
    hex_sigma (-sa, -sb) (by simp [S]) (fun h ↦ hsa_ne (Prod.ext_iff.mp h).1.symm)
  dsimp only at hk₁a hk₁b hk₂a hk₂b hk₃a hk₃b
  have hk₁₂ : k₁ ≠ k₂ := fun h ↦ hsa_ne (hk₂a.symm.trans (by rw [← h, hk₁a]))
  have hk₁₃ : k₁ ≠ k₃ := fun h ↦ hsb_ne (hk₁b.symm.trans (by rw [h, hk₃b]))
  have hk₂₃ : k₂ ≠ k₃ := fun h ↦ hsa_ne (hk₂a.symm.trans (by rw [h, hk₃a]))
  have hmul_ab : sa * sb = (Real.sqrt ((a * b : ℕ) : ℝ) : ℂ) := by
    dsimp [sa, sb]
    rw [← Complex.ofReal_mul, ← sqrt_ab_eq_mul ha]
  refine ⟨k₁, k₂, k₃, hk₁₂, hk₁₃, hk₂₃, hk₁a, hk₁b, ?_, hk₂a, hk₂b, ?_, hk₃a, hk₃b, ?_⟩
  · rw [hbas1, map_mul, hk₁a, hk₁b, neg_mul, hmul_ab]
  · rw [hbas1, map_mul, hk₂a, hk₂b, mul_neg, hmul_ab]
  · rw [hbas1, map_mul, hk₃a, hk₃b, neg_mul_neg, hmul_ab]

end BiquadraticStructure

end Papers.arxiv_2609_29469
