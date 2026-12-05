module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean Peyen, "Oracle-free Boltzmann Sampling
   for Powersets", arXiv:2601.09508 (v3), https://arxiv.org/abs/2601.09508. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_09508.OccupancyMeasures

/-!
# Poisson Occupancy Independence (Proposition 5, Part 1)

This module formalizes Section 3 Proposition 5, part 1 (, item 1) of
Jean C. Peyen, *Oracle-free Boltzmann Sampling for Powersets* (`arXiv:2601.09508v3`):
when the random ball count `M` in an occupancy model `IsOccupancyModel M X f P` follows a Poisson
distribution `poissonMeasure lam`, the finite-subset avoidance and joint Bernoulli cylinder
probabilities factor across boxes, establishing mutual independence `iIndepFun` of the truncated
occupancy indicators `occupancyInd M X ℓ`.

## Main declarations

* `Papers.arxiv_2601_09508.IsOccupancyModel.prob_avoid_finset_of_hasLaw_poisson`,
  `Papers.arxiv_2601_09508.IsOccupancyModel.prob_ind_zero_finset_of_hasLaw_poisson`,
  `Papers.arxiv_2601_09508.IsOccupancyModel.prob_ind_zero_finset_eq_prod_of_hasLaw_poisson`,
  `Papers.arxiv_2601_09508.IsOccupancyModel.prob_occupancyInd_eq_zero_of_hasLaw_poisson`,
  `Papers.arxiv_2601_09508.IsOccupancyModel.prob_occupancyInd_eq_one_of_hasLaw_poisson`,
  `Papers.arxiv_2601_09508.IsOccupancyModel.prob_ind_one_and_zero_finset_of_hasLaw_poisson`,
  `Papers.arxiv_2601_09508.IsOccupancyModel.prob_ind_cylinder_of_hasLaw_poisson`,
  `Papers.arxiv_2601_09508.IsOccupancyModel.iIndepFun_occupancyInd_of_hasLaw_poisson`:
  avoidance, joint Bernoulli cylinder laws, and mutual independence of truncated occupancy
  indicators under a Poisson ball count (Proposition 5, part 1).

## Source correspondence

* Section 3, Proposition 5, part 1 (, item 1, `main.tex`, lines 124,
  130–138) ↔ `IsOccupancyModel.prob_ind_zero_finset_of_hasLaw_poisson`,
  `IsOccupancyModel.prob_ind_cylinder_of_hasLaw_poisson`,
  `IsOccupancyModel.iIndepFun_occupancyInd_of_hasLaw_poisson`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2601_09508

/-! ### Section 3, Proposition 5, Part 1: Poisson occupancy independence -/

section PoissonIndependence

variable {Ω A : Type*} [MeasurableSpace Ω] {M : Ω → ℕ} {X : ℕ → Ω → A} {f : A → ℝ} {P : Measure Ω}

/-- When `M ~ Poisson(lam)` in an occupancy model, the probability that all boxes in a finite set
`E` have zero multiplicity equals `exp (-lam * ∑ ℓ ∈ E, f ℓ)`. -/
theorem IsOccupancyModel.prob_avoid_finset_of_hasLaw_poisson
    (h : IsOccupancyModel M X f P) {lam : ℝ≥0} (hM : HasLaw M (poissonMeasure lam) P)
    (E : Finset A) :
    P.real {ω | ∀ ℓ ∈ E, occupancyMult M X ℓ ω = 0} =
      Real.exp (-(lam : ℝ) * ∑ ℓ ∈ E, f ℓ) := by
  rw [h.prob_avoid_finset E, TauCeti.Probability.HasLaw.pgf_eq hM,
    TauCeti.Probability.pgf_poissonMeasure]
  congr 1
  ring

/-- When `M ~ Poisson(lam)` in an occupancy model, the probability that all truncated occupancy
indicators in a finite set `E` vanish equals `exp (-lam * ∑ ℓ ∈ E, f ℓ)`. -/
theorem IsOccupancyModel.prob_ind_zero_finset_of_hasLaw_poisson
    (h : IsOccupancyModel M X f P) {lam : ℝ≥0} (hM : HasLaw M (poissonMeasure lam) P)
    (E : Finset A) :
    P.real {ω | ∀ ℓ ∈ E, occupancyInd M X ℓ ω = 0} =
      Real.exp (-(lam : ℝ) * ∑ ℓ ∈ E, f ℓ) := by
  simpa only [occupancyInd_eq_zero_iff] using h.prob_avoid_finset_of_hasLaw_poisson hM E

/-- When `M ~ Poisson(lam)` in an occupancy model, the joint avoidance probability over a finite
set `E` factors as `∏ ℓ ∈ E, exp (-lam * f ℓ)`. -/
theorem IsOccupancyModel.prob_ind_zero_finset_eq_prod_of_hasLaw_poisson
    (h : IsOccupancyModel M X f P) {lam : ℝ≥0} (hM : HasLaw M (poissonMeasure lam) P)
    (E : Finset A) :
    P.real {ω | ∀ ℓ ∈ E, occupancyInd M X ℓ ω = 0} =
      ∏ ℓ ∈ E, Real.exp (-(lam : ℝ) * f ℓ) := by
  rw [h.prob_ind_zero_finset_of_hasLaw_poisson hM E, Finset.mul_sum, Real.exp_sum]

/-- When `M ~ Poisson(lam)`, the marginal non-occupancy probability at box `ℓ` is
`exp (-lam * f ℓ)`. -/
theorem IsOccupancyModel.prob_occupancyInd_eq_zero_of_hasLaw_poisson
    (h : IsOccupancyModel M X f P) {lam : ℝ≥0} (hM : HasLaw M (poissonMeasure lam) P)
    (ℓ : A) :
    P.real {ω | occupancyInd M X ℓ ω = 0} = Real.exp (-(lam : ℝ) * f ℓ) := by
  simpa using h.prob_ind_zero_finset_eq_prod_of_hasLaw_poisson hM {ℓ}

/-- When `M ~ Poisson(lam)`, the marginal occupancy probability at box `ℓ` is
`1 - exp (-lam * f ℓ)`. -/
theorem IsOccupancyModel.prob_occupancyInd_eq_one_of_hasLaw_poisson
    (h : IsOccupancyModel M X f P) {lam : ℝ≥0} (hM : HasLaw M (poissonMeasure lam) P)
    (ℓ : A) :
    P.real {ω | occupancyInd M X ℓ ω = 1} = 1 - Real.exp (-(lam : ℝ) * f ℓ) := by
  rw [h.prob_occupancyInd_eq_one, TauCeti.Probability.HasLaw.pgf_eq hM,
    TauCeti.Probability.pgf_poissonMeasure]
  congr 2
  ring

private lemma IsOccupancyModel.measurableSet_ind_eq_one (h : IsOccupancyModel M X f P) (ℓ : A) :
    MeasurableSet {ω | occupancyInd M X ℓ ω = 1} :=
  h.measurable_occupancyInd ℓ (measurableSet_singleton 1)

private lemma IsOccupancyModel.measurableSet_ind_eq_zero (h : IsOccupancyModel M X f P) (ℓ : A) :
    MeasurableSet {ω | occupancyInd M X ℓ ω = 0} :=
  h.measurable_occupancyInd ℓ (measurableSet_singleton 0)

private lemma IsOccupancyModel.measurableSet_ind_one_and_zero
    (h : IsOccupancyModel M X f P) (S T : Finset A) :
    MeasurableSet {ω | (∀ ℓ ∈ S, occupancyInd M X ℓ ω = 1) ∧
      (∀ ℓ ∈ T, occupancyInd M X ℓ ω = 0)} := by
  have hEq : {ω | (∀ ℓ ∈ S, occupancyInd M X ℓ ω = 1) ∧
      (∀ ℓ ∈ T, occupancyInd M X ℓ ω = 0)} =
      (⋂ ℓ ∈ S, {ω | occupancyInd M X ℓ ω = 1}) ∩
        (⋂ ℓ ∈ T, {ω | occupancyInd M X ℓ ω = 0}) := by
    ext ω
    simp
  rw [hEq]
  exact (S.measurableSet_biInter fun ℓ _ ↦ h.measurableSet_ind_eq_one ℓ).inter
    (T.measurableSet_biInter fun ℓ _ ↦ h.measurableSet_ind_eq_zero ℓ)

/-- When `M ~ Poisson(lam)` and `S` and `T` are disjoint finite subsets of `A`, the probability
that all boxes in `S` are occupied and all boxes in `T` are empty equals the product of the
corresponding Bernoulli factors. -/
theorem IsOccupancyModel.prob_ind_one_and_zero_finset_of_hasLaw_poisson
    (h : IsOccupancyModel M X f P) {lam : ℝ≥0} (hM : HasLaw M (poissonMeasure lam) P)
    {S T : Finset A} (hST : Disjoint S T) :
    P.real {ω | (∀ ℓ ∈ S, occupancyInd M X ℓ ω = 1) ∧
        (∀ ℓ ∈ T, occupancyInd M X ℓ ω = 0)} =
      (∏ ℓ ∈ S, (1 - Real.exp (-(lam : ℝ) * f ℓ))) *
        (∏ ℓ ∈ T, Real.exp (-(lam : ℝ) * f ℓ)) := by
  classical
  have hP := h.isProbabilityMeasure
  induction S using Finset.induction_on generalizing T with
  | empty =>
    simpa using h.prob_ind_zero_finset_eq_prod_of_hasLaw_poisson hM T
  | @insert a S ha ih =>
    have hST' : Disjoint S T := hST.mono_left (Finset.subset_insert a S)
    have haT : a ∉ T := Finset.disjoint_left.mp hST (Finset.mem_insert_self a S)
    have hS_insT : Disjoint S (insert a T) := Finset.disjoint_insert_right.mpr ⟨ha, hST'⟩
    let A₁ : Set Ω := {ω | (∀ ℓ ∈ insert a S, occupancyInd M X ℓ ω = 1) ∧
      (∀ ℓ ∈ T, occupancyInd M X ℓ ω = 0)}
    let A₀ : Set Ω := {ω | (∀ ℓ ∈ S, occupancyInd M X ℓ ω = 1) ∧
      (∀ ℓ ∈ insert a T, occupancyInd M X ℓ ω = 0)}
    let Aall : Set Ω := {ω | (∀ ℓ ∈ S, occupancyInd M X ℓ ω = 1) ∧
      (∀ ℓ ∈ T, occupancyInd M X ℓ ω = 0)}
    have hdisj : Disjoint A₁ A₀ := by
      rw [Set.disjoint_left]
      intro ω h1 h0
      have ha1 : occupancyInd M X a ω = 1 := h1.1 a (Finset.mem_insert_self a S)
      have ha0 : occupancyInd M X a ω = 0 := h0.2 a (Finset.mem_insert_self a T)
      linarith
    have hunion : A₁ ∪ A₀ = Aall := by
      ext ω
      simp only [Set.mem_union, Set.mem_ofPred_eq, Finset.mem_insert, forall_eq_or_imp, A₁, A₀,
        Aall]
      constructor
      · rintro (⟨⟨_, hS⟩, hT⟩ | ⟨hS, ⟨_, hT⟩⟩) <;> exact ⟨hS, hT⟩
      · rintro ⟨hS, hT⟩
        rcases occupancyInd_eq_zero_or_one M X a ω with ha_eq | ha_eq
        · exact Or.inr ⟨hS, ⟨ha_eq, hT⟩⟩
        · exact Or.inl ⟨⟨ha_eq, hS⟩, hT⟩
    have hsum : P.real A₁ + P.real A₀ = P.real Aall := by
      have hm₁ : MeasurableSet A₁ := h.measurableSet_ind_one_and_zero (insert a S) T
      have hm₀ : MeasurableSet A₀ := h.measurableSet_ind_one_and_zero S (insert a T)
      rw [← measureReal_union hdisj hm₀ (measure_ne_top P A₁) (measure_ne_top P A₀), hunion]
    have hAall : P.real Aall =
        (∏ ℓ ∈ S, (1 - Real.exp (-(lam : ℝ) * f ℓ))) *
          (∏ ℓ ∈ T, Real.exp (-(lam : ℝ) * f ℓ)) := ih hST'
    have hA₀ : P.real A₀ =
        (∏ ℓ ∈ S, (1 - Real.exp (-(lam : ℝ) * f ℓ))) *
          (Real.exp (-(lam : ℝ) * f a) * ∏ ℓ ∈ T, Real.exp (-(lam : ℝ) * f ℓ)) := by
      simpa only [Finset.prod_insert haT] using ih hS_insT
    have hA₁ : P.real A₁ = P.real Aall - P.real A₀ := eq_sub_of_add_eq hsum
    rw [show {ω | (∀ ℓ ∈ insert a S, occupancyInd M X ℓ ω = 1) ∧
        (∀ ℓ ∈ T, occupancyInd M X ℓ ω = 0)} = A₁ from rfl,
      hA₁, hAall, hA₀, Finset.prod_insert ha]
    ring

/-- When `M ~ Poisson(lam)`, for any finite sets `E` and `S`, the joint probability that `ν'_ℓ = 1`
on `S` and `ν'_ℓ = 0` on `E \ S` equals
`(∏ ℓ ∈ S, (1 - exp (-lam * f ℓ))) * (∏ ℓ ∈ E \ S, exp (-lam * f ℓ))`. -/
theorem IsOccupancyModel.prob_ind_cylinder_of_hasLaw_poisson [DecidableEq A]
    (h : IsOccupancyModel M X f P) {lam : ℝ≥0} (hM : HasLaw M (poissonMeasure lam) P)
    (E S : Finset A) :
    P.real {ω | (∀ ℓ ∈ S, occupancyInd M X ℓ ω = 1) ∧
        (∀ ℓ ∈ E \ S, occupancyInd M X ℓ ω = 0)} =
      (∏ ℓ ∈ S, (1 - Real.exp (-(lam : ℝ) * f ℓ))) *
        (∏ ℓ ∈ E \ S, Real.exp (-(lam : ℝ) * f ℓ)) :=
  h.prob_ind_one_and_zero_finset_of_hasLaw_poisson hM disjoint_sdiff_self_right

/-- If the random ball count `M` in an occupancy model follows a Poisson distribution, then the
truncated occupancy indicators `occupancyInd M X ℓ` (`ℓ : A`) are mutually independent under `P`. -/
theorem IsOccupancyModel.iIndepFun_occupancyInd_of_hasLaw_poisson
    (h : IsOccupancyModel M X f P) {lam : ℝ≥0} (hM : HasLaw M (poissonMeasure lam) P) :
    iIndepFun (fun ℓ ω ↦ occupancyInd M X ℓ ω) P := by
  classical
  have hP := h.isProbabilityMeasure
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro s sets _
  let p : A → ℝ := fun ℓ ↦
    if 0 ∈ sets ℓ then
      (if 1 ∈ sets ℓ then 1 else Real.exp (-(lam : ℝ) * f ℓ))
    else
      (if 1 ∈ sets ℓ then 1 - Real.exp (-(lam : ℝ) * f ℓ) else 0)
  have hp_single (ℓ : A) :
      P ((fun ω ↦ occupancyInd M X ℓ ω) ⁻¹' sets ℓ) = ENNReal.ofReal (p ℓ) := by
    have hreal : P.real ((fun ω ↦ occupancyInd M X ℓ ω) ⁻¹' sets ℓ) = p ℓ := by
      by_cases h0 : (0 : ℝ) ∈ sets ℓ <;> by_cases h1 : (1 : ℝ) ∈ sets ℓ
      · have hpre : (fun ω ↦ occupancyInd M X ℓ ω) ⁻¹' sets ℓ = Set.univ := by
          ext ω
          simp only [Set.mem_preimage, Set.mem_univ, iff_true]
          rcases occupancyInd_eq_zero_or_one M X ℓ ω with hEq | hEq <;> simp [hEq, h0, h1]
        rw [hpre, probReal_univ]
        simp [p, h0, h1]
      · have hpre : (fun ω ↦ occupancyInd M X ℓ ω) ⁻¹' sets ℓ =
            {ω | occupancyInd M X ℓ ω = 0} := by
          ext ω
          simp only [Set.mem_preimage, Set.mem_ofPred_eq]
          rcases occupancyInd_eq_zero_or_one M X ℓ ω with hEq | hEq <;> simp [hEq, h0, h1]
        rw [hpre, h.prob_occupancyInd_eq_zero_of_hasLaw_poisson hM ℓ]
        simp [p, h0, h1]
      · have hpre : (fun ω ↦ occupancyInd M X ℓ ω) ⁻¹' sets ℓ =
            {ω | occupancyInd M X ℓ ω = 1} := by
          ext ω
          simp only [Set.mem_preimage, Set.mem_ofPred_eq]
          rcases occupancyInd_eq_zero_or_one M X ℓ ω with hEq | hEq <;> simp [hEq, h0, h1]
        rw [hpre, h.prob_occupancyInd_eq_one_of_hasLaw_poisson hM ℓ]
        simp [p, h0, h1]
      · have hpre : (fun ω ↦ occupancyInd M X ℓ ω) ⁻¹' sets ℓ = ∅ := by
          ext ω
          simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
          rcases occupancyInd_eq_zero_or_one M X ℓ ω with hEq | hEq <;> simp [hEq, h0, h1]
        rw [hpre, measureReal_empty]
        simp [p, h0, h1]
    rw [← hreal, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top P _)]
  have hp_nonneg (ℓ : A) : 0 ≤ p ℓ := by
    dsimp [p]
    split_ifs with h0 h1 h1'
    · exact zero_le_one
    · exact (Real.exp_pos _).le
    · exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr lam.coe_nonneg) (h.freq_nonneg ℓ)))
    · exact le_rfl
  have hrhs : (∏ ℓ ∈ s, P ((fun ω ↦ occupancyInd M X ℓ ω) ⁻¹' sets ℓ)) =
      ENNReal.ofReal (∏ ℓ ∈ s, p ℓ) := by
    rw [Finset.prod_congr rfl fun ℓ _ ↦ hp_single ℓ,
      ← ENNReal.ofReal_prod_of_nonneg fun ℓ _ ↦ hp_nonneg ℓ]
  rw [hrhs]
  have hlhs_real : P.real (⋂ ℓ ∈ s, (fun ω ↦ occupancyInd M X ℓ ω) ⁻¹' sets ℓ) =
      ∏ ℓ ∈ s, p ℓ := by
    by_cases h_empty : ∃ ℓ ∈ s, (0 : ℝ) ∉ sets ℓ ∧ (1 : ℝ) ∉ sets ℓ
    · rcases h_empty with ⟨ℓ₀, hℓ₀s, h0, h1⟩
      have hinter : (⋂ ℓ ∈ s, (fun ω ↦ occupancyInd M X ℓ ω) ⁻¹' sets ℓ) = ∅ := by
        ext ω
        simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_empty_iff_false, iff_false, not_forall]
        refine ⟨ℓ₀, hℓ₀s, ?_⟩
        rcases occupancyInd_eq_zero_or_one M X ℓ₀ ω with hEq | hEq <;> simp [hEq, h0, h1]
      rw [hinter, measureReal_empty, eq_comm]
      exact Finset.prod_eq_zero hℓ₀s (by simp [p, h0, h1])
    · push Not at h_empty
      let s₁ : Finset A := s.filter (fun ℓ ↦ (0 : ℝ) ∈ sets ℓ ∧ (1 : ℝ) ∉ sets ℓ)
      let s₂ : Finset A := s.filter (fun ℓ ↦ (0 : ℝ) ∉ sets ℓ ∧ (1 : ℝ) ∈ sets ℓ)
      have hdisj : Disjoint s₂ s₁ := by
        rw [Finset.disjoint_left]
        intro ℓ hℓ₂ hℓ₁
        simp only [s₁, s₂, Finset.mem_filter] at hℓ₁ hℓ₂
        exact hℓ₂.2.1 hℓ₁.2.1
      have hinter : (⋂ ℓ ∈ s, (fun ω ↦ occupancyInd M X ℓ ω) ⁻¹' sets ℓ) =
          {ω | (∀ ℓ ∈ s₂, occupancyInd M X ℓ ω = 1) ∧
            (∀ ℓ ∈ s₁, occupancyInd M X ℓ ω = 0)} := by
        ext ω
        simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_ofPred_eq, s₁, s₂, Finset.mem_filter]
        constructor
        · intro hω
          refine ⟨fun ℓ ⟨hℓs, h0, _⟩ ↦ ?_, fun ℓ ⟨hℓs, _, h1⟩ ↦ ?_⟩
          · rcases occupancyInd_eq_zero_or_one M X ℓ ω with hEq | hEq
            · exact False.elim (h0 (hEq ▸ hω ℓ hℓs))
            · exact hEq
          · rcases occupancyInd_eq_zero_or_one M X ℓ ω with hEq | hEq
            · exact hEq
            · exact False.elim (h1 (hEq ▸ hω ℓ hℓs))
        · rintro ⟨h₂, h₁⟩ ℓ hℓs
          by_cases h0 : (0 : ℝ) ∈ sets ℓ <;> by_cases h1 : (1 : ℝ) ∈ sets ℓ
          · rcases occupancyInd_eq_zero_or_one M X ℓ ω with hEq | hEq <;> simp [hEq, h0, h1]
          · simpa [h₁ ℓ ⟨hℓs, h0, h1⟩] using h0
          · simpa [h₂ ℓ ⟨hℓs, h0, h1⟩] using h1
          · exact False.elim (h1 (h_empty ℓ hℓs h0))
      rw [hinter, h.prob_ind_one_and_zero_finset_of_hasLaw_poisson hM hdisj]
      have hsplit : (∏ ℓ ∈ s, p ℓ) =
          (∏ ℓ ∈ s.filter (fun ℓ ↦ (0 : ℝ) ∉ sets ℓ), p ℓ) *
            (∏ ℓ ∈ s.filter (fun ℓ ↦ (0 : ℝ) ∈ sets ℓ), p ℓ) := by
        simpa [mul_comm] using
          (Finset.prod_filter_mul_prod_filter_not s (fun ℓ ↦ (0 : ℝ) ∈ sets ℓ) p).symm
      have hs₂_eq : s.filter (fun ℓ ↦ (0 : ℝ) ∉ sets ℓ) = s₂ := by
        ext ℓ
        simp only [Finset.mem_filter, s₂]
        exact ⟨fun ⟨hℓs, h0⟩ ↦ ⟨hℓs, h0, h_empty ℓ hℓs h0⟩, fun ⟨hℓs, h0, _⟩ ↦ ⟨hℓs, h0⟩⟩
      have hs₂_prod : (∏ ℓ ∈ s₂, p ℓ) = ∏ ℓ ∈ s₂, (1 - Real.exp (-(lam : ℝ) * f ℓ)) := by
        refine Finset.prod_congr rfl fun ℓ hℓ ↦ ?_
        simp only [s₂, Finset.mem_filter] at hℓ
        simp [p, hℓ.2.1, hℓ.2.2]
      have hs₁_split : (∏ ℓ ∈ s.filter (fun ℓ ↦ (0 : ℝ) ∈ sets ℓ), p ℓ) =
          (∏ ℓ ∈ s₁, p ℓ) *
            (∏ ℓ ∈ (s.filter (fun ℓ ↦ (0 : ℝ) ∈ sets ℓ)).filter
              (fun ℓ ↦ (1 : ℝ) ∈ sets ℓ), p ℓ) := by
        have hpart := (Finset.prod_filter_mul_prod_filter_not
          (s.filter (fun ℓ ↦ (0 : ℝ) ∈ sets ℓ)) (fun ℓ ↦ (1 : ℝ) ∈ sets ℓ) p).symm
        have hs₁_eq : (s.filter (fun ℓ ↦ (0 : ℝ) ∈ sets ℓ)).filter
            (fun ℓ ↦ (1 : ℝ) ∉ sets ℓ) = s₁ := by
          ext ℓ
          simp only [Finset.mem_filter, s₁]
          tauto
        rw [mul_comm, hs₁_eq] at hpart
        exact hpart
      have hs₁_prod : (∏ ℓ ∈ s₁, p ℓ) = ∏ ℓ ∈ s₁, Real.exp (-(lam : ℝ) * f ℓ) := by
        refine Finset.prod_congr rfl fun ℓ hℓ ↦ ?_
        simp only [s₁, Finset.mem_filter] at hℓ
        simp [p, hℓ.2.1, hℓ.2.2]
      have hs₃_prod : (∏ ℓ ∈ (s.filter (fun ℓ ↦ (0 : ℝ) ∈ sets ℓ)).filter
          (fun ℓ ↦ (1 : ℝ) ∈ sets ℓ), p ℓ) = 1 := by
        refine Finset.prod_eq_one fun ℓ hℓ ↦ ?_
        simp only [Finset.mem_filter] at hℓ
        simp [p, hℓ.1.2, hℓ.2]
      rw [hsplit, hs₂_eq, hs₂_prod, hs₁_split, hs₁_prod, hs₃_prod, mul_one]
  rw [← hlhs_real, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top P _)]

/-- Under the canonical product measure
`occupancyModelMeasure (poissonMeasure lam) f hf_nonneg hf_sum` on `OccupancySpace A`, the
truncated occupancy indicators are mutually independent. -/
theorem iIndepFun_occupancyInd_occupancyModelMeasure {A : Type*} (lam : ℝ≥0) (f : A → ℝ)
    (hf_nonneg : ∀ ℓ : A, 0 ≤ f ℓ) (hf_sum : HasSum f 1) :
    iIndepFun (fun ℓ (ω : OccupancySpace A) ↦
      occupancyInd Prod.fst (fun k ω' ↦ (ω'.2 k).val) ℓ ω)
      (occupancyModelMeasure (poissonMeasure lam) f hf_nonneg hf_sum) :=
  (isOccupancyModel_occupancyModelMeasure (poissonMeasure lam) f hf_nonneg hf_sum)
    |>.iIndepFun_occupancyInd_of_hasLaw_poisson
      (hasLaw_fst_occupancyModelMeasure (poissonMeasure lam) f hf_nonneg hf_sum)

end PoissonIndependence

end Papers.arxiv_2601_09508
