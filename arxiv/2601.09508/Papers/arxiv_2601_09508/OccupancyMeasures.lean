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

public import Papers.arxiv_2601_09508.Defs
import Mathlib.Probability.Independence.InfinitePi

/-!
# Occupancy Model Product Measures and Marginal Moments (Proposition 4)

This module constructs the canonical product probability measure `occupancyModelMeasure` on
`OccupancySpace A` and formalizes Section 3 Proposition 4 (,
Equations (7)–(8)) of Jean C. Peyen, *Oracle-free Boltzmann Sampling for Powersets*
(`arXiv:2601.09508v3`).

## Main declarations

* `Papers.arxiv_2601_09508.occupancyDrawMeasure`,
  `Papers.arxiv_2601_09508.occupancyModelMeasure`,
  `Papers.arxiv_2601_09508.isOccupancyModel_occupancyModelMeasure`:
  canonical product probability space realizing `IsOccupancyModel`.
* `Papers.arxiv_2601_09508.IsOccupancyModel.prob_avoid_finset`,
  `Papers.arxiv_2601_09508.IsOccupancyModel.prob_ind_zero_finset`,
  `Papers.arxiv_2601_09508.IsOccupancyModel.prob_subset_finset`,
  `Papers.arxiv_2601_09508.IsOccupancyModel.prob_occupancyFinset_eq`:
  exact probability-generating-function formulas for finite-set avoidance, subset containment,
  and inclusion-exclusion powerset probabilities.
* `Papers.arxiv_2601_09508.IsOccupancyModel.prob_occupancyInd_eq_one`,
  `Papers.arxiv_2601_09508.IsOccupancyModel.integral_occupancyInd`,
  `Papers.arxiv_2601_09508.IsOccupancyModel.covariance_occupancyInd_of_ne`,
  `Papers.arxiv_2601_09508.IsOccupancyModel.covariance_occupancyInd_self`,
  `Papers.arxiv_2601_09508.IsOccupancyModel.variance_occupancyInd`,
  `Papers.arxiv_2601_09508.exists_occupancyModel_covariance_self_ne_pgf_formula`:
  marginal inclusion probability and off-diagonal covariance via the probability-generating
  function of `M` (Proposition 4, Equations (7)–(8)), diagonal variance formula, and
  concrete Poisson counterexample to the unguarded diagonal case of Equation (8).

## Source correspondence

* Section 2, Definition 2, Equations (4)–(5) (`main.tex`, lines 82–91) ↔
  `occupancyModelMeasure`, `isOccupancyModel_occupancyModelMeasure`.
* Section 2, Definition 3, Equation (6) (`main.tex`, lines 93–98) ↔
  `IsOccupancyModel.prob_occupancyInd_eq_one_sub_zero`.
* Section 3, Proposition 4 (, Equations (7)–(8), ,
  , `main.tex`, lines 102–120) ↔
  `IsOccupancyModel.prob_occupancyInd_eq_one`, `IsOccupancyModel.covariance_occupancyInd_of_ne`.

## Formalization notes

* In Section 3, Proposition 4, Equation (8) (,
  `main.tex`, line 105) states
  `cov(ν'_ℓ, ν'_{ℓ'}) = G_M(1 - (f_ℓ + f_{ℓ'})) - G_M(1 - f_ℓ) G_M(1 - f_{ℓ'})`
  without restricting to distinct indices `ℓ ≠ ℓ'`. In the proof (`main.tex`, line 117),
  the probability `ℙ((ν_ℓ, ν_{ℓ'}) = (0, 0))` is evaluated as `G_M(1 - (f_ℓ + f_{ℓ'}))`,
  which holds when `ℓ ≠ ℓ'` (additivity over two disjoint boxes) but equals `G_M(1 - f_ℓ)`
  when `ℓ = ℓ'`. Consequently, `IsOccupancyModel.covariance_occupancyInd_of_ne`
  includes the explicit hypothesis `ℓ ≠ ℓ'`, `IsOccupancyModel.covariance_occupancyInd_self`
  gives the true diagonal covariance `G_M(1 - f_ℓ) * (1 - G_M(1 - f_ℓ))`, and
  `exists_occupancyModel_covariance_self_ne_pgf_formula` demonstrates on a concrete Poisson
  occupancy model over `ℕ` with geometric frequencies `f n = (1 / 2) ^ (n + 1)` that the
  unguarded Equation (8) formula fails at `ℓ = ℓ' = 0`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2601_09508

/-! ### Canonical product probability space for `IsOccupancyModel` -/

section CanonicalMeasure

private instance (A : Type*) : MeasurableSingletonClass (DiscreteBox A) :=
  ⟨fun _ ↦ trivial⟩

private instance (A : Type*) : DiscreteMeasurableSpace (DiscreteBox A) :=
  ⟨fun _ ↦ trivial⟩

private def discreteBoxEquiv (A : Type*) : A ≃ DiscreteBox A where
  toFun := DiscreteBox.mk
  invFun := DiscreteBox.val
  left_inv _ := rfl
  right_inv _ := rfl

private def discreteBoxPMF {A : Type*} (f : A → ℝ) (hf_nonneg : ∀ ℓ : A, 0 ≤ f ℓ)
    (hf_sum : HasSum f 1) : PMF (DiscreteBox A) :=
  ⟨fun b ↦ ENNReal.ofReal (f b.val), by
    have hsum : HasSum (fun a : A ↦ ENNReal.ofReal (f a)) 1 := by
      have htsum : (∑' ℓ : A, ENNReal.ofReal (f ℓ)) = 1 := by
        rw [← ENNReal.ofReal_tsum_of_nonneg hf_nonneg hf_sum.summable, hf_sum.tsum_eq,
          ENNReal.ofReal_one]
      exact htsum ▸ CompleteLattice.summable.hasSum
    exact ((discreteBoxEquiv A).symm.hasSum_iff).mpr hsum⟩

private def discreteBoxMeasure {A : Type*} (f : A → ℝ) (hf_nonneg : ∀ ℓ : A, 0 ≤ f ℓ)
    (hf_sum : HasSum f 1) : Measure (DiscreteBox A) :=
  (discreteBoxPMF f hf_nonneg hf_sum).toMeasure

private instance {A : Type*} (f : A → ℝ) (hf_nonneg : ∀ ℓ : A, 0 ≤ f ℓ)
    (hf_sum : HasSum f 1) :
    IsProbabilityMeasure (discreteBoxMeasure f hf_nonneg hf_sum) := by
  dsimp [discreteBoxMeasure]
  infer_instance

private lemma discreteBoxMeasure_real_singleton {A : Type*} (f : A → ℝ)
    (hf_nonneg : ∀ ℓ : A, 0 ≤ f ℓ) (hf_sum : HasSum f 1) (ℓ : A) :
    (discreteBoxMeasure f hf_nonneg hf_sum).real {DiscreteBox.mk ℓ} = f ℓ := by
  rw [measureReal_def, discreteBoxMeasure,
    PMF.toMeasure_apply_singleton (discreteBoxPMF f hf_nonneg hf_sum) (DiscreteBox.mk ℓ)
      (measurableSet_singleton _)]
  exact ENNReal.toReal_ofReal (hf_nonneg ℓ)

private lemma discreteBoxMeasure_real_finset {A : Type*} (f : A → ℝ)
    (hf_nonneg : ∀ ℓ : A, 0 ≤ f ℓ) (hf_sum : HasSum f 1) (S : Finset A) :
    (discreteBoxMeasure f hf_nonneg hf_sum).real {x : DiscreteBox A | x.val ∈ S} =
      ∑ ℓ ∈ S, f ℓ := by
  classical
  let S' : Finset (DiscreteBox A) := S.image DiscreteBox.mk
  have hset : {x : DiscreteBox A | x.val ∈ S} = (S' : Set (DiscreteBox A)) := by
    ext ⟨a⟩
    simp [S']
  rw [hset, measureReal_def, discreteBoxMeasure,
    PMF.toMeasure_apply_finset (discreteBoxPMF f hf_nonneg hf_sum) S']
  have hsum_eq : (∑ b ∈ S', discreteBoxPMF f hf_nonneg hf_sum b) =
      ∑ ℓ ∈ S, ENNReal.ofReal (f ℓ) := by
    refine Finset.sum_image (f := fun b ↦ discreteBoxPMF f hf_nonneg hf_sum b)
      (g := DiscreteBox.mk) (fun a _ b _ hab ↦ congrArg DiscreteBox.val hab)
  rw [hsum_eq, ← ENNReal.ofReal_sum_of_nonneg (fun ℓ _ ↦ hf_nonneg ℓ),
    ENNReal.toReal_ofReal (Finset.sum_nonneg fun ℓ _ ↦ hf_nonneg ℓ)]

private lemma discreteBoxMeasure_real_compl_finset {A : Type*} (f : A → ℝ)
    (hf_nonneg : ∀ ℓ : A, 0 ≤ f ℓ) (hf_sum : HasSum f 1) (S : Finset A) :
    (discreteBoxMeasure f hf_nonneg hf_sum).real {x : DiscreteBox A | x.val ∉ S} =
      1 - ∑ ℓ ∈ S, f ℓ := by
  have hcompl : {x : DiscreteBox A | x.val ∉ S} =
      ({x : DiscreteBox A | x.val ∈ S})ᶜ := rfl
  rw [hcompl, measureReal_compl (by trivial), probReal_univ,
    discreteBoxMeasure_real_finset]

/-- The infinite-product measure on `DiscreteDrawSeq A` making the coordinate draws
`k ↦ x k` independent and identically distributed with law `f`. -/
def occupancyDrawMeasure {A : Type*} (f : A → ℝ) (hf_nonneg : ∀ ℓ : A, 0 ≤ f ℓ)
    (hf_sum : HasSum f 1) : Measure (DiscreteDrawSeq A) :=
  Measure.infinitePi (fun _ : ℕ ↦ discreteBoxMeasure f hf_nonneg hf_sum)

instance isProbabilityMeasure_occupancyDrawMeasure {A : Type*} (f : A → ℝ)
    (hf_nonneg : ∀ ℓ : A, 0 ≤ f ℓ) (hf_sum : HasSum f 1) :
    IsProbabilityMeasure (occupancyDrawMeasure f hf_nonneg hf_sum) := by
  dsimp [occupancyDrawMeasure]
  infer_instance

/-- The canonical product probability measure `μM.prod (occupancyDrawMeasure f hf_nonneg hf_sum)`
on `OccupancySpace A = ℕ × DiscreteDrawSeq A`, realizing an occupancy model with ball-count law
`μM` and independent box draws of law `f`. -/
def occupancyModelMeasure {A : Type*} (μM : Measure ℕ) (f : A → ℝ)
    (hf_nonneg : ∀ ℓ : A, 0 ≤ f ℓ) (hf_sum : HasSum f 1) : Measure (OccupancySpace A) :=
  μM.prod (occupancyDrawMeasure f hf_nonneg hf_sum)

theorem occupancyModelMeasure_def {A : Type*} (μM : Measure ℕ) (f : A → ℝ)
    (hf_nonneg : ∀ ℓ : A, 0 ≤ f ℓ) (hf_sum : HasSum f 1) :
    occupancyModelMeasure μM f hf_nonneg hf_sum =
      μM.prod (occupancyDrawMeasure f hf_nonneg hf_sum) := (rfl)

/-- When `μM` is a probability measure on `ℕ`, `occupancyModelMeasure μM f hf_nonneg hf_sum` is
a probability measure on `OccupancySpace A`. -/
instance isProbabilityMeasure_occupancyModelMeasure {A : Type*} (μM : Measure ℕ)
    [IsProbabilityMeasure μM] (f : A → ℝ) (hf_nonneg : ∀ ℓ : A, 0 ≤ f ℓ)
    (hf_sum : HasSum f 1) :
    IsProbabilityMeasure (occupancyModelMeasure μM f hf_nonneg hf_sum) := by
  dsimp [occupancyModelMeasure]
  infer_instance

/-- Under `occupancyModelMeasure μM f hf_nonneg hf_sum`, the first projection `Prod.fst`
(the ball count `M`) has law `μM`. -/
theorem hasLaw_fst_occupancyModelMeasure {A : Type*} (μM : Measure ℕ)
    (f : A → ℝ) (hf_nonneg : ∀ ℓ : A, 0 ≤ f ℓ) (hf_sum : HasSum f 1) :
    HasLaw Prod.fst μM (occupancyModelMeasure μM f hf_nonneg hf_sum) :=
  ⟨measurable_fst.aemeasurable, by simp [occupancyModelMeasure]⟩

private lemma occupancyDrawMeasure_real_cyl {A : Type*} (f : A → ℝ)
    (hf_nonneg : ∀ ℓ : A, 0 ≤ f ℓ) (hf_sum : HasSum f 1) (m : ℕ)
    (B : Fin m → Set (DiscreteBox A)) :
    (occupancyDrawMeasure f hf_nonneg hf_sum).real
      {x : DiscreteDrawSeq A | ∀ k : Fin m, x k.1 ∈ B k} =
      ∏ k : Fin m, (discreteBoxMeasure f hf_nonneg hf_sum).real (B k) := by
  classical
  let s : Finset ℕ := Finset.range m
  let B' : ℕ → Set (DiscreteBox A) := fun k ↦
    if hk : k < m then B ⟨k, hk⟩ else Set.univ
  have hset : {x : DiscreteDrawSeq A | ∀ k : Fin m, x k.1 ∈ B k} =
      (s : Set ℕ).pi B' := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_pi, Finset.mem_coe, Finset.mem_range, s, B']
    refine ⟨fun h k hk ↦ ?_, fun h ⟨k, hk⟩ ↦ ?_⟩
    · simp only [hk, ↓reduceDIte]
      exact h ⟨k, hk⟩
    · have hk' := h k hk
      simpa only [hk, ↓reduceDIte] using hk'
  rw [hset, measureReal_def, occupancyDrawMeasure,
    Measure.infinitePi_pi _ (fun _ _ ↦ by trivial)]
  rw [ENNReal.toReal_prod]
  simp only [s, B', measureReal_def]
  rw [← Fin.prod_univ_eq_prod_range (fun k ↦
    ((discreteBoxMeasure f hf_nonneg hf_sum)
      (if hk : k < m then B ⟨k, hk⟩ else Set.univ)).toReal)]
  refine Finset.prod_congr rfl fun ⟨k, hk⟩ _ ↦ ?_
  simp only [hk, ↓reduceDIte]

/-- The canonical product probability measure `occupancyModelMeasure μM f hf_nonneg hf_sum`
on `OccupancySpace A` satisfies `IsOccupancyModel` with ball count `Prod.fst` and draw sequence
`fun k ω ↦ (ω.2 k).val`. -/
theorem isOccupancyModel_occupancyModelMeasure {A : Type*} (μM : Measure ℕ)
    [IsProbabilityMeasure μM] (f : A → ℝ) (hf_nonneg : ∀ ℓ : A, 0 ≤ f ℓ)
    (hf_sum : HasSum f 1) :
    IsOccupancyModel Prod.fst (fun k (ω : OccupancySpace A) ↦ (ω.2 k).val) f
      (occupancyModelMeasure μM f hf_nonneg hf_sum) where
  isProbabilityMeasure := inferInstance
  measurable_M := measurable_fst
  measurableSet_X_eq k ℓ := by
    have hproj : Measurable (fun ω : OccupancySpace A ↦ ω.2 k) :=
      (measurable_pi_apply k).comp measurable_snd
    have hpre : {ω : OccupancySpace A | (ω.2 k).val = ℓ} =
        (fun ω : OccupancySpace A ↦ ω.2 k) ⁻¹' {DiscreteBox.mk ℓ} := by
      ext ω
      simp [DiscreteBox.ext_iff]
    rw [hpre]
    exact hproj (measurableSet_singleton _)
  freq_nonneg := hf_nonneg
  hasSum_freq := hf_sum
  prob_X_eq k ℓ := by
    have hset : {ω : OccupancySpace A | (ω.2 k).val = ℓ} =
        (Set.univ : Set ℕ) ×ˢ {x : DiscreteDrawSeq A | (x k).val = ℓ} := by
      ext ⟨m, x⟩
      simp
    have hsingle : (occupancyDrawMeasure f hf_nonneg hf_sum).real
        {x : DiscreteDrawSeq A | (x k).val = ℓ} = f ℓ := by
      have hmap : Measure.map (fun x : DiscreteDrawSeq A ↦ x k)
          (occupancyDrawMeasure f hf_nonneg hf_sum) =
          discreteBoxMeasure f hf_nonneg hf_sum :=
        Measure.infinitePi_map_eval _ k
      have hmeas : Measurable (fun x : DiscreteDrawSeq A ↦ x k) :=
        measurable_pi_apply k
      have hpre : {x : DiscreteDrawSeq A | (x k).val = ℓ} =
          (fun x : DiscreteDrawSeq A ↦ x k) ⁻¹' {DiscreteBox.mk ℓ} := by
        ext x
        simp [DiscreteBox.ext_iff]
      have hmap_real : (occupancyDrawMeasure f hf_nonneg hf_sum).real
            ((fun x : DiscreteDrawSeq A ↦ x k) ⁻¹' {DiscreteBox.mk ℓ}) =
          (Measure.map (fun x : DiscreteDrawSeq A ↦ x k)
            (occupancyDrawMeasure f hf_nonneg hf_sum)).real {DiscreteBox.mk ℓ} := by
        simp only [measureReal_def]
        rw [Measure.map_apply hmeas (measurableSet_singleton (DiscreteBox.mk ℓ))]
      rw [hpre, hmap_real, hmap, discreteBoxMeasure_real_singleton]
    rw [hset, occupancyModelMeasure_def, measureReal_prod_prod, probReal_univ, one_mul, hsingle]
  prob_M_and_avoid m S := by
    have hset : ({ω : OccupancySpace A | ω.1 = m} ∩
        {ω : OccupancySpace A | ∀ k : Fin m, (ω.2 k.1).val ∉ S k}) =
        ({m} : Set ℕ) ×ˢ {x : DiscreteDrawSeq A | ∀ k : Fin m, (x k.1).val ∉ S k} := by
      ext ⟨n, x⟩
      simp
    rw [hset, occupancyModelMeasure_def, measureReal_prod_prod]
    have hfst : {ω : OccupancySpace A | ω.1 = m} =
        ({m} : Set ℕ) ×ˢ (Set.univ : Set (DiscreteDrawSeq A)) := by
      ext ⟨n, x⟩
      simp
    rw [hfst, measureReal_prod_prod, probReal_univ, mul_one]
    congr 1
    have hcyl : {x : DiscreteDrawSeq A | ∀ k : Fin m, (x k.1).val ∉ S k} =
        {x : DiscreteDrawSeq A | ∀ k : Fin m, x k.1 ∈ {a : DiscreteBox A | a.val ∉ S k}} :=
      rfl
    rw [hcyl, occupancyDrawMeasure_real_cyl f hf_nonneg hf_sum m
      (fun k ↦ {a : DiscreteBox A | a.val ∉ S k})]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    exact discreteBoxMeasure_real_compl_finset f hf_nonneg hf_sum (S k)
  prob_M_and_mem m S := by
    have hset : ({ω : OccupancySpace A | ω.1 = m} ∩
        {ω : OccupancySpace A | ∀ k : Fin m, (ω.2 k.1).val ∈ S k}) =
        ({m} : Set ℕ) ×ˢ {x : DiscreteDrawSeq A | ∀ k : Fin m, (x k.1).val ∈ S k} := by
      ext ⟨n, x⟩
      simp
    rw [hset, occupancyModelMeasure_def, measureReal_prod_prod]
    have hfst : {ω : OccupancySpace A | ω.1 = m} =
        ({m} : Set ℕ) ×ˢ (Set.univ : Set (DiscreteDrawSeq A)) := by
      ext ⟨n, x⟩
      simp
    rw [hfst, measureReal_prod_prod, probReal_univ, mul_one]
    congr 1
    have hcyl : {x : DiscreteDrawSeq A | ∀ k : Fin m, (x k.1).val ∈ S k} =
        {x : DiscreteDrawSeq A | ∀ k : Fin m, x k.1 ∈ {a : DiscreteBox A | a.val ∈ S k}} :=
      rfl
    rw [hcyl, occupancyDrawMeasure_real_cyl f hf_nonneg hf_sum m
      (fun k ↦ {a : DiscreteBox A | a.val ∈ S k})]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    exact discreteBoxMeasure_real_finset f hf_nonneg hf_sum (S k)

end CanonicalMeasure

/-! ### Master cylinder, measurability, and PGF lemmas for `IsOccupancyModel` -/

section OccupancyMoments

variable {Ω A : Type*} [MeasurableSpace Ω]
  {M : Ω → ℕ} {X : ℕ → Ω → A} {f : A → ℝ} {P : Measure Ω}

/-- In an occupancy model, the sum of frequencies over any finite subset `E : Finset A` is
nonnegative. -/
theorem IsOccupancyModel.sum_freq_nonneg (h : IsOccupancyModel M X f P) (E : Finset A) :
    0 ≤ ∑ ℓ ∈ E, f ℓ :=
  Finset.sum_nonneg fun ℓ _ ↦ h.freq_nonneg ℓ

/-- In an occupancy model, the sum of frequencies over any finite subset `E : Finset A` is at
most `1`. -/
theorem IsOccupancyModel.sum_freq_le_one (h : IsOccupancyModel M X f P) (E : Finset A) :
    ∑ ℓ ∈ E, f ℓ ≤ 1 :=
  sum_le_hasSum E (fun ℓ _ ↦ h.freq_nonneg ℓ) h.hasSum_freq

/-- In an occupancy model, `|∑ ℓ ∈ E, f ℓ| ≤ 1` for every finite subset `E : Finset A`. -/
theorem IsOccupancyModel.abs_sum_freq_le_one (h : IsOccupancyModel M X f P) (E : Finset A) :
    |∑ ℓ ∈ E, f ℓ| ≤ 1 :=
  abs_le.mpr ⟨by linarith [h.sum_freq_nonneg E], h.sum_freq_le_one E⟩

/-- In an occupancy model, `|1 - ∑ ℓ ∈ E, f ℓ| ≤ 1` for every finite subset `E : Finset A`. -/
theorem IsOccupancyModel.abs_one_sub_sum_freq_le_one (h : IsOccupancyModel M X f P)
    (E : Finset A) :
    |1 - ∑ ℓ ∈ E, f ℓ| ≤ 1 :=
  abs_le.mpr ⟨by linarith [h.sum_freq_le_one E], by linarith [h.sum_freq_nonneg E]⟩

/-- In an occupancy model, every single frequency `f ℓ` satisfies `f ℓ ≤ 1`. -/
theorem IsOccupancyModel.freq_le_one (h : IsOccupancyModel M X f P) (ℓ : A) :
    f ℓ ≤ 1 := by
  simpa using h.sum_freq_le_one {ℓ}

/-- In an occupancy model, `{ω | X k ω ∈ E}` is measurable for any finite set `E : Finset A`. -/
theorem IsOccupancyModel.measurableSet_X_mem_finset (h : IsOccupancyModel M X f P)
    (k : ℕ) (E : Finset A) :
    MeasurableSet {ω | X k ω ∈ E} := by
  have hEq : {ω | X k ω ∈ E} = ⋃ ℓ ∈ E, {ω | X k ω = ℓ} := by
    ext ω
    simp
  rw [hEq]
  exact E.measurableSet_biUnion fun ℓ _ ↦ h.measurableSet_X_eq k ℓ

/-- In an occupancy model, `{ω | X k ω ∉ E}` is measurable for any finite set `E : Finset A`. -/
theorem IsOccupancyModel.measurableSet_X_notMem_finset (h : IsOccupancyModel M X f P)
    (k : ℕ) (E : Finset A) :
    MeasurableSet {ω | X k ω ∉ E} :=
  (h.measurableSet_X_mem_finset k E).compl

/-- In an occupancy model, the multiplicity `occupancyMult M X ℓ` is a measurable function
`Ω → ℕ`. -/
theorem IsOccupancyModel.measurable_occupancyMult (h : IsOccupancyModel M X f P) (ℓ : A) :
    Measurable (occupancyMult M X ℓ) := by
  classical
  intro s _
  have hdecomp : occupancyMult M X ℓ ⁻¹' s =
      ⋃ m : ℕ, ({ω | M ω = m} ∩
        ((fun ω ↦ ∑ k ∈ Finset.range m, if X k ω = ℓ then 1 else 0) ⁻¹' s)) := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
    refine ⟨fun hω ↦ ⟨M ω, rfl, ?_⟩, fun ⟨m, hm, hω⟩ ↦ ?_⟩
    · simpa [occupancyMult_def] using hω
    · simpa [occupancyMult_def, hm] using hω
  rw [hdecomp]
  refine MeasurableSet.iUnion fun m ↦ ?_
  refine (h.measurable_M (measurableSet_singleton m)).inter ?_
  have hsum_meas : Measurable (fun ω : Ω ↦ ∑ k ∈ Finset.range m, if X k ω = ℓ then 1 else 0) :=
    Finset.measurable_sum (Finset.range m) fun k _ ↦
      Measurable.ite (h.measurableSet_X_eq k ℓ) measurable_const measurable_const
  exact hsum_meas trivial

/-- In an occupancy model, the truncated indicator `occupancyInd M X ℓ` is measurable. -/
theorem IsOccupancyModel.measurable_occupancyInd (h : IsOccupancyModel M X f P) (ℓ : A) :
    Measurable (occupancyInd M X ℓ) := by
  have hcomp : occupancyInd M X ℓ =
      (fun n : ℕ ↦ if n = 0 then (0 : ℝ) else 1) ∘ occupancyMult M X ℓ :=
    funext fun ω ↦ occupancyInd_def M X ℓ ω
  rw [hcomp]
  exact measurable_from_nat.comp (h.measurable_occupancyMult ℓ)

/-- In an occupancy model, `{ω | ∀ ℓ ∈ E, occupancyMult M X ℓ ω = 0}` is measurable for any
`E : Finset A`. -/
theorem IsOccupancyModel.measurableSet_avoid_finset (h : IsOccupancyModel M X f P)
    (E : Finset A) : MeasurableSet {ω | ∀ ℓ ∈ E, occupancyMult M X ℓ ω = 0} := by
  have hEq : {ω | ∀ ℓ ∈ E, occupancyMult M X ℓ ω = 0} =
      ⋂ ℓ ∈ E, {ω | occupancyMult M X ℓ ω = 0} := by ext ω; simp
  rw [hEq]
  exact E.measurableSet_biInter fun ℓ _ ↦
    h.measurable_occupancyMult ℓ (measurableSet_singleton 0)

/-- In an occupancy model, `{ω | ∀ ℓ ∈ E, occupancyInd M X ℓ ω = 0}` is measurable for any
`E : Finset A`. -/
theorem IsOccupancyModel.measurableSet_ind_zero_finset (h : IsOccupancyModel M X f P)
    (E : Finset A) : MeasurableSet {ω | ∀ ℓ ∈ E, occupancyInd M X ℓ ω = 0} := by
  simpa only [occupancyInd_eq_zero_iff] using h.measurableSet_avoid_finset E

/-- In an occupancy model, `{ω | occupancyFinset M X ω ⊆ T}` is measurable for any
`T : Finset A`. -/
theorem IsOccupancyModel.measurableSet_subset_finset (h : IsOccupancyModel M X f P)
    (T : Finset A) :
    MeasurableSet {ω | occupancyFinset M X ω ⊆ T} := by
  have hEq : {ω | occupancyFinset M X ω ⊆ T} =
      ⋃ m : ℕ, ({ω | M ω = m} ∩ ⋂ k : Fin m, {ω | X k.1 ω ∈ T}) := by
    ext ω
    simp only [Set.mem_ofPred_eq, occupancyFinset_subset_iff, Set.mem_iUnion, Set.mem_inter_iff,
      Set.mem_iInter]
    refine ⟨fun hω ↦ ⟨M ω, rfl, fun k ↦ hω k.1 k.2⟩,
      fun ⟨m, hm, hω⟩ k hk ↦ hω ⟨k, hm ▸ hk⟩⟩
  rw [hEq]
  refine MeasurableSet.iUnion fun m ↦ (h.measurable_M (measurableSet_singleton m)).inter ?_
  exact MeasurableSet.iInter fun k ↦ h.measurableSet_X_mem_finset k.1 T

/-- In an occupancy model, `{ω | occupancyFinset M X ω = γ}` is measurable for any
`γ : Finset A`. -/
theorem IsOccupancyModel.measurableSet_occupancyFinset_eq (h : IsOccupancyModel M X f P)
    (γ : Finset A) :
    MeasurableSet {ω | occupancyFinset M X ω = γ} := by
  have hEq : {ω | occupancyFinset M X ω = γ} =
      {ω | occupancyFinset M X ω ⊆ γ} ∩ ⋂ ℓ ∈ γ, {ω | occupancyMult M X ℓ ω ≠ 0} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Finset.Subset.antisymm_iff, Finset.subset_iff,
      mem_occupancyFinset_iff, Set.mem_inter_iff, Set.mem_iInter]
  rw [hEq]
  refine (h.measurableSet_subset_finset γ).inter ?_
  exact γ.measurableSet_biInter fun ℓ _ ↦
    (h.measurable_occupancyMult ℓ (measurableSet_singleton 0)).compl

/-- On `[-1, 1]`, the probability-generating function `TauCeti.Probability.pgf M P t` expands as
the series `∑' m : ℕ, P.real {ω | M ω = m} * t ^ m`. -/
theorem IsOccupancyModel.hasSum_pgf_M (h : IsOccupancyModel M X f P) {t : ℝ} (ht : |t| ≤ 1) :
    HasSum (fun m : ℕ ↦ P.real {ω | M ω = m} * t ^ m) (TauCeti.Probability.pgf M P t) := by
  have := h.isProbabilityMeasure
  have := P.isFiniteMeasure_map M
  rw [← TauCeti.Probability.pgf_map h.measurable_M.aemeasurable t]
  have hfun : (fun m : ℕ ↦ P.real {ω | M ω = m} * t ^ m) =
      fun m : ℕ ↦ (P.map M).real {m} * t ^ m := by
    funext m
    have hm : (P.map M).real {m} = P.real {ω | M ω = m} := by
      rw [measureReal_def, Measure.map_apply h.measurable_M (measurableSet_singleton m),
        ← measureReal_def]
      rfl
    rw [hm]
  rw [hfun]
  exact TauCeti.Probability.hasSum_pgf (P.map M) ht

/-- On `[-1, 1]`, `TauCeti.Probability.pgf M P t = ∑' m : ℕ, P.real {ω | M ω = m} * t ^ m`. -/
theorem IsOccupancyModel.pgf_M_eq_tsum (h : IsOccupancyModel M X f P) {t : ℝ} (ht : |t| ≤ 1) :
    TauCeti.Probability.pgf M P t = ∑' m : ℕ, P.real {ω | M ω = m} * t ^ m :=
  (h.hasSum_pgf_M ht).tsum_eq.symm

private lemma measureReal_iUnion_disjoint {P : Measure Ω} [IsFiniteMeasure P]
    {A : ℕ → Set Ω} (hmeas : ∀ m, MeasurableSet (A m))
    (hdisj : Pairwise (fun m₁ m₂ ↦ Disjoint (A m₁) (A m₂))) :
    P.real (⋃ m : ℕ, A m) = ∑' m : ℕ, P.real (A m) := by
  rw [measureReal_def, measure_iUnion hdisj hmeas,
    ENNReal.tsum_toReal_eq fun m ↦ measure_ne_top P (A m)]
  rfl

/-- The probability that every box in a finite set `E : Finset A` has zero occupancy multiplicity
equals `G_M(1 - ∑ ℓ ∈ E, f ℓ)`. -/
theorem IsOccupancyModel.prob_avoid_finset (h : IsOccupancyModel M X f P) (E : Finset A) :
    P.real {ω | ∀ ℓ ∈ E, occupancyMult M X ℓ ω = 0} =
      TauCeti.Probability.pgf M P (1 - ∑ ℓ ∈ E, f ℓ) := by
  have := h.isProbabilityMeasure
  let A_m : ℕ → Set Ω := fun m ↦ {ω | M ω = m} ∩ {ω | ∀ k : Fin m, X k.1 ω ∉ E}
  have hdecomp : {ω | ∀ ℓ ∈ E, occupancyMult M X ℓ ω = 0} = ⋃ m : ℕ, A_m m := by
    ext ω
    simp only [Set.mem_ofPred_eq, occupancyMult_eq_zero_iff, Set.mem_iUnion, Set.mem_inter_iff,
      A_m]
    refine ⟨fun hω ↦ ⟨M ω, rfl, fun k hkE ↦ hω (X k.1 ω) hkE k.1 k.2 rfl⟩,
      fun ⟨m, hm, hω⟩ ℓ hℓE k hk hXk ↦ hω ⟨k, hm ▸ hk⟩ (hXk ▸ hℓE)⟩
  have hmeas : ∀ m, MeasurableSet (A_m m) := fun m ↦ by
    refine (h.measurable_M (measurableSet_singleton m)).inter ?_
    have hEq : {ω | ∀ k : Fin m, X k.1 ω ∉ E} = ⋂ k : Fin m, {ω | X k.1 ω ∉ E} := by
      ext ω
      simp
    rw [hEq]
    exact MeasurableSet.iInter fun k ↦ h.measurableSet_X_notMem_finset k.1 E
  have hdisj : Pairwise (fun m₁ m₂ ↦ Disjoint (A_m m₁) (A_m m₂)) := fun m₁ m₂ hne ↦
    Set.disjoint_left.mpr fun ω (h₁ : ω ∈ A_m m₁) (h₂ : ω ∈ A_m m₂) ↦
      hne (h₁.1.symm.trans h₂.1)
  rw [hdecomp, measureReal_iUnion_disjoint hmeas hdisj,
    h.pgf_M_eq_tsum (h.abs_one_sub_sum_freq_le_one E)]
  refine tsum_congr fun m ↦ ?_
  have hAm : P.real (A_m m) =
      P.real ({ω | M ω = m} ∩ {ω | ∀ k : Fin m, X k.1 ω ∉ E}) := rfl
  rw [hAm, h.prob_M_and_avoid m (fun _ ↦ E)]
  simp [Finset.prod_const, Finset.card_univ]

/-- The probability that every truncated occupancy indicator in a finite set `E : Finset A`
vanishes equals `G_M(1 - ∑ ℓ ∈ E, f ℓ)`. -/
theorem IsOccupancyModel.prob_ind_zero_finset (h : IsOccupancyModel M X f P) (E : Finset A) :
    P.real {ω | ∀ ℓ ∈ E, occupancyInd M X ℓ ω = 0} =
      TauCeti.Probability.pgf M P (1 - ∑ ℓ ∈ E, f ℓ) := by
  simpa only [occupancyInd_eq_zero_iff] using h.prob_avoid_finset E

/-- The probability that the realized finite subset `occupancyFinset M X ω` is contained in
`T : Finset A` equals `G_M(∑ ℓ ∈ T, f ℓ)`. -/
theorem IsOccupancyModel.prob_subset_finset (h : IsOccupancyModel M X f P) (T : Finset A) :
    P.real {ω | occupancyFinset M X ω ⊆ T} =
      TauCeti.Probability.pgf M P (∑ ℓ ∈ T, f ℓ) := by
  have := h.isProbabilityMeasure
  let A_m : ℕ → Set Ω := fun m ↦ {ω | M ω = m} ∩ {ω | ∀ k : Fin m, X k.1 ω ∈ T}
  have hdecomp : {ω | occupancyFinset M X ω ⊆ T} = ⋃ m : ℕ, A_m m := by
    ext ω
    simp only [Set.mem_ofPred_eq, occupancyFinset_subset_iff, Set.mem_iUnion, Set.mem_inter_iff,
      A_m]
    refine ⟨fun hω ↦ ⟨M ω, rfl, fun k ↦ hω k.1 k.2⟩,
      fun ⟨m, hm, hω⟩ k hk ↦ hω ⟨k, hm ▸ hk⟩⟩
  have hmeas : ∀ m, MeasurableSet (A_m m) := fun m ↦ by
    refine (h.measurable_M (measurableSet_singleton m)).inter ?_
    have hEq : {ω | ∀ k : Fin m, X k.1 ω ∈ T} = ⋂ k : Fin m, {ω | X k.1 ω ∈ T} := by
      ext ω
      simp
    rw [hEq]
    exact MeasurableSet.iInter fun k ↦ h.measurableSet_X_mem_finset k.1 T
  have hdisj : Pairwise (fun m₁ m₂ ↦ Disjoint (A_m m₁) (A_m m₂)) := fun m₁ m₂ hne ↦
    Set.disjoint_left.mpr fun ω (h₁ : ω ∈ A_m m₁) (h₂ : ω ∈ A_m m₂) ↦
      hne (h₁.1.symm.trans h₂.1)
  rw [hdecomp, measureReal_iUnion_disjoint hmeas hdisj,
    h.pgf_M_eq_tsum (h.abs_sum_freq_le_one T)]
  refine tsum_congr fun m ↦ ?_
  have hAm : P.real (A_m m) =
      P.real ({ω | M ω = m} ∩ {ω | ∀ k : Fin m, X k.1 ω ∈ T}) := rfl
  rw [hAm, h.prob_M_and_mem m (fun _ ↦ T)]
  simp [Finset.prod_const, Finset.card_univ]

/-- Inclusion-exclusion indicator identity expressing `if F = γ then 1 else 0` as an alternating sum
of subset indicators `if F ⊆ T then 1 else 0` over `T ∈ γ.powerset`. -/
theorem ite_finset_eq_sum_powerset_subset {α : Type*} [DecidableEq α] (F γ : Finset α) :
    (if F = γ then (1 : ℝ) else 0) =
      ∑ T ∈ γ.powerset, (-1 : ℝ) ^ (γ.card - T.card) * (if F ⊆ T then 1 else 0) := by
  by_cases hFγ : F ⊆ γ
  · have hprod := Finset.prod_add (fun _ : α ↦ (1 : ℝ))
      (fun ℓ : α ↦ if ℓ ∈ F then (0 : ℝ) else -1) γ
    have hLHS : (∏ ℓ ∈ γ, ((1 : ℝ) + if ℓ ∈ F then (0 : ℝ) else -1)) =
        if F = γ then 1 else 0 := by
      by_cases hEq : F = γ
      · subst hEq
        simp only [↓reduceIte]
        exact Finset.prod_eq_one fun ℓ hℓ ↦ by simp [hℓ]
      · rcases Finset.not_subset.mp (fun hγF ↦ hEq (Finset.Subset.antisymm hFγ hγF)) with
          ⟨ℓ₀, hℓ₀γ, hℓ₀F⟩
        simp only [hEq, ↓reduceIte]
        exact Finset.prod_eq_zero hℓ₀γ (by simp [hℓ₀F])
    rw [← hLHS, hprod]
    refine Finset.sum_congr rfl fun T hT ↦ ?_
    rw [Finset.mem_powerset] at hT
    rw [Finset.prod_const_one, one_mul]
    by_cases hFT : F ⊆ T
    · simp only [hFT, ↓reduceIte, mul_one]
      have hfactor : ∀ ℓ ∈ γ \ T, (if ℓ ∈ F then (0 : ℝ) else -1) = -1 := fun ℓ hℓ ↦ by
        rw [Finset.mem_sdiff] at hℓ
        have hnotF : ℓ ∉ F := fun hℓF ↦ hℓ.2 (hFT hℓF)
        simp [hnotF]
      rw [Finset.prod_congr rfl hfactor, Finset.prod_const, Finset.card_sdiff,
        Finset.inter_eq_left.mpr hT]
    · simp only [hFT, ↓reduceIte, mul_zero]
      rcases Finset.not_subset.mp hFT with ⟨ℓ₀, hℓ₀F, hℓ₀T⟩
      exact Finset.prod_eq_zero (Finset.mem_sdiff.mpr ⟨hFγ hℓ₀F, hℓ₀T⟩) (by simp [hℓ₀F])
  · have hne : F ≠ γ := fun hEq ↦ hFγ (hEq ▸ Finset.Subset.rfl)
    simp only [hne, ↓reduceIte]
    rw [eq_comm]
    refine Finset.sum_eq_zero fun T hT ↦ ?_
    rw [Finset.mem_powerset] at hT
    have hnotFT : ¬ (F ⊆ T) := fun hFT ↦ hFγ (hFT.trans hT)
    simp [hnotFT]

/-- Inclusion-exclusion formula for the exact powerset outcome `occupancyFinset M X ω = γ`
in terms of the probability-generating function of `M`. -/
theorem IsOccupancyModel.prob_occupancyFinset_eq (h : IsOccupancyModel M X f P)
    (γ : Finset A) :
    P.real {ω | occupancyFinset M X ω = γ} =
      ∑ T ∈ γ.powerset, (-1 : ℝ) ^ (γ.card - T.card) *
        TauCeti.Probability.pgf M P (∑ ℓ ∈ T, f ℓ) := by
  classical
  have := h.isProbabilityMeasure
  have hind_eq : P.real {ω | occupancyFinset M X ω = γ} =
      ∫ ω, ({ω' | occupancyFinset M X ω' = γ}.indicator (fun _ ↦ (1 : ℝ)) ω) ∂P :=
    (integral_indicator_one (h.measurableSet_occupancyFinset_eq γ)).symm
  have hind_sub (T : Finset A) : P.real {ω | occupancyFinset M X ω ⊆ T} =
      ∫ ω, ({ω' | occupancyFinset M X ω' ⊆ T}.indicator (fun _ ↦ (1 : ℝ)) ω) ∂P :=
    (integral_indicator_one (h.measurableSet_subset_finset T)).symm
  have hpt (ω : Ω) :
      {ω' | occupancyFinset M X ω' = γ}.indicator (fun _ ↦ (1 : ℝ)) ω =
        ∑ T ∈ γ.powerset, (-1 : ℝ) ^ (γ.card - T.card) *
          ({ω' | occupancyFinset M X ω' ⊆ T}.indicator (fun _ ↦ (1 : ℝ)) ω) := by
    simp only [Set.indicator_apply, Set.mem_ofPred_eq]
    exact ite_finset_eq_sum_powerset_subset (occupancyFinset M X ω) γ
  rw [hind_eq]
  simp_rw [hpt]
  rw [integral_finsetSum γ.powerset fun T _ ↦
    ((integrable_const (1 : ℝ)).indicator (h.measurableSet_subset_finset T)).const_mul _]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  rw [integral_const_mul, ← hind_sub T, h.prob_subset_finset T]

/-- In an occupancy model, `ℙ(ν'_ℓ = 1) = 1 - ℙ(ν_ℓ = 0)`. -/
theorem IsOccupancyModel.prob_occupancyInd_eq_one_sub_zero (h : IsOccupancyModel M X f P)
    (ℓ : A) :
    P.real {ω | occupancyInd M X ℓ ω = 1} = 1 - P.real {ω | occupancyMult M X ℓ ω = 0} := by
  have := h.isProbabilityMeasure
  have hcompl : {ω | occupancyInd M X ℓ ω = 1} = ({ω | occupancyMult M X ℓ ω = 0})ᶜ := by
    ext ω; simp
  have hmeas : MeasurableSet {ω | occupancyMult M X ℓ ω = 0} :=
    h.measurable_occupancyMult ℓ (measurableSet_singleton 0)
  rw [hcompl, measureReal_compl hmeas, probReal_univ]

/-! ### Section 3, Proposition 4: Marginal inclusion probabilities and covariances -/

/-- In an occupancy model, `ℙ(ν_ℓ = 0) = G_M(1 - f_ℓ)`. -/
theorem IsOccupancyModel.prob_occupancyMult_eq_zero (h : IsOccupancyModel M X f P) (ℓ : A) :
    P.real {ω | occupancyMult M X ℓ ω = 0} = TauCeti.Probability.pgf M P (1 - f ℓ) := by
  simpa using h.prob_avoid_finset {ℓ}

/-- In an occupancy model, `ℙ(ν'_ℓ = 0) = G_M(1 - f_ℓ)`. -/
theorem IsOccupancyModel.prob_occupancyInd_eq_zero (h : IsOccupancyModel M X f P) (ℓ : A) :
    P.real {ω | occupancyInd M X ℓ ω = 0} = TauCeti.Probability.pgf M P (1 - f ℓ) := by
  simpa using h.prob_ind_zero_finset {ℓ}

/-- In an occupancy model, the marginal probability that box `ℓ` is occupied equals
`1 - G_M(1 - f_ℓ)`. -/
theorem IsOccupancyModel.prob_occupancyInd_eq_one (h : IsOccupancyModel M X f P) (ℓ : A) :
    P.real {ω | occupancyInd M X ℓ ω = 1} = 1 - TauCeti.Probability.pgf M P (1 - f ℓ) := by
  rw [h.prob_occupancyInd_eq_one_sub_zero, h.prob_occupancyMult_eq_zero]

/-- In an occupancy model, every truncated indicator `occupancyInd M X ℓ` belongs to `L^p(P)`
for all `p : ℝ≥0∞`. -/
theorem IsOccupancyModel.memLp_occupancyInd (h : IsOccupancyModel M X f P) (ℓ : A)
    (p : ℝ≥0∞) :
    MemLp (occupancyInd M X ℓ) p P := by
  have := h.isProbabilityMeasure
  refine MemLp.of_bound (h.measurable_occupancyInd ℓ).aestronglyMeasurable 1 ?_
  filter_upwards with ω
  rw [Real.norm_eq_abs, abs_of_nonneg (occupancyInd_nonneg M X ℓ ω)]
  exact occupancyInd_le_one M X ℓ ω

/-- In an occupancy model, every truncated indicator `occupancyInd M X ℓ` is integrable. -/
theorem IsOccupancyModel.integrable_occupancyInd (h : IsOccupancyModel M X f P) (ℓ : A) :
    Integrable (occupancyInd M X ℓ) P := by
  have := h.isProbabilityMeasure
  exact (h.memLp_occupancyInd ℓ 1).integrable le_rfl

/-- In an occupancy model, the expectation of `occupancyInd M X ℓ` is `1 - G_M(1 - f_ℓ)`. -/
theorem IsOccupancyModel.integral_occupancyInd (h : IsOccupancyModel M X f P) (ℓ : A) :
    ∫ ω, occupancyInd M X ℓ ω ∂P = 1 - TauCeti.Probability.pgf M P (1 - f ℓ) := by
  have hind : occupancyInd M X ℓ =
      {ω | occupancyInd M X ℓ ω = 1}.indicator (1 : Ω → ℝ) := by
    funext ω
    rcases occupancyInd_eq_zero_or_one M X ℓ ω with h0 | h1
    · rw [Set.indicator_of_notMem, h0]
      change occupancyInd M X ℓ ω ≠ 1
      linarith
    · rw [Set.indicator_of_mem h1, h1, Pi.one_apply]
  have hmeas1 : MeasurableSet {ω | occupancyInd M X ℓ ω = 1} :=
    h.measurable_occupancyInd ℓ (measurableSet_singleton 1)
  rw [hind, integral_indicator_one hmeas1, h.prob_occupancyInd_eq_one]

/-- For distinct boxes `ℓ ≠ ℓ'` in an occupancy model, the covariance of the truncated occupancy
indicators `ν'_ℓ` and `ν'_{ℓ'}` equals
`G_M(1 - (f_ℓ + f_{ℓ'})) - G_M(1 - f_ℓ) * G_M(1 - f_{ℓ'})`. -/
theorem IsOccupancyModel.covariance_occupancyInd_of_ne (h : IsOccupancyModel M X f P)
    {ℓ ℓ' : A} (hne : ℓ ≠ ℓ') :
    cov[occupancyInd M X ℓ, occupancyInd M X ℓ'; P] =
      TauCeti.Probability.pgf M P (1 - (f ℓ + f ℓ')) -
        TauCeti.Probability.pgf M P (1 - f ℓ) *
          TauCeti.Probability.pgf M P (1 - f ℓ') := by
  classical
  have := h.isProbabilityMeasure
  rw [covariance_eq_sub (h.memLp_occupancyInd ℓ 2) (h.memLp_occupancyInd ℓ' 2),
    h.integral_occupancyInd ℓ, h.integral_occupancyInd ℓ']
  simp only [Pi.mul_apply]
  let S₀ : Set Ω := {ω | ∀ x ∈ ({ℓ, ℓ'} : Finset A), occupancyInd M X x ω = 0}
  have hS₀_meas : MeasurableSet S₀ := h.measurableSet_ind_zero_finset {ℓ, ℓ'}
  have hS₀_prob : P.real S₀ = TauCeti.Probability.pgf M P (1 - (f ℓ + f ℓ')) := by
    simpa [S₀, Finset.sum_pair hne] using h.prob_ind_zero_finset {ℓ, ℓ'}
  have hpt : (fun ω ↦ occupancyInd M X ℓ ω * occupancyInd M X ℓ' ω) =
      fun ω ↦ (occupancyInd M X ℓ ω + occupancyInd M X ℓ' ω) -
        ((1 : ℝ) - S₀.indicator (1 : Ω → ℝ) ω) := by
    funext ω
    have hmem : ω ∈ S₀ ↔ occupancyInd M X ℓ ω = 0 ∧ occupancyInd M X ℓ' ω = 0 := by simp [S₀]
    by_cases h₁ : occupancyMult M X ℓ ω = 0 <;>
      by_cases h₂ : occupancyMult M X ℓ' ω = 0 <;>
      simp [hmem, occupancyInd_def, h₁, h₂]
  have hint1 : Integrable (fun ω ↦ occupancyInd M X ℓ ω + occupancyInd M X ℓ' ω) P :=
    (h.integrable_occupancyInd ℓ).add (h.integrable_occupancyInd ℓ')
  have hint_ind : Integrable (S₀.indicator (1 : Ω → ℝ)) P :=
    (integrable_const (1 : ℝ)).indicator hS₀_meas
  have hint2 : Integrable (fun ω ↦ (1 : ℝ) - S₀.indicator (1 : Ω → ℝ) ω) P :=
    (integrable_const (1 : ℝ)).sub hint_ind
  rw [hpt, integral_sub hint1 hint2,
    integral_add (h.integrable_occupancyInd ℓ) (h.integrable_occupancyInd ℓ'),
    integral_sub (integrable_const (1 : ℝ)) hint_ind,
    integral_const, probReal_univ, smul_eq_mul, mul_one,
    integral_indicator_one hS₀_meas, hS₀_prob,
    h.integral_occupancyInd ℓ, h.integral_occupancyInd ℓ']
  ring

/-- On the diagonal `ℓ = ℓ'`, the covariance of a truncated occupancy indicator `ν'_ℓ` with
itself is the Bernoulli variance `G_M(1 - f_ℓ) * (1 - G_M(1 - f_ℓ))`. -/
theorem IsOccupancyModel.covariance_occupancyInd_self (h : IsOccupancyModel M X f P) (ℓ : A) :
    cov[occupancyInd M X ℓ, occupancyInd M X ℓ; P] =
      TauCeti.Probability.pgf M P (1 - f ℓ) *
        (1 - TauCeti.Probability.pgf M P (1 - f ℓ)) := by
  have := h.isProbabilityMeasure
  rw [covariance_eq_sub (h.memLp_occupancyInd ℓ 2) (h.memLp_occupancyInd ℓ 2)]
  simp only [Pi.mul_apply, occupancyInd_mul_self, h.integral_occupancyInd ℓ]
  ring

/-- The variance of a truncated occupancy indicator `ν'_ℓ` is
`G_M(1 - f_ℓ) * (1 - G_M(1 - f_ℓ))`. -/
theorem IsOccupancyModel.variance_occupancyInd (h : IsOccupancyModel M X f P) (ℓ : A) :
    variance (occupancyInd M X ℓ) P =
      TauCeti.Probability.pgf M P (1 - f ℓ) *
        (1 - TauCeti.Probability.pgf M P (1 - f ℓ)) := by
  rw [← covariance_self (h.measurable_occupancyInd ℓ).aemeasurable,
    h.covariance_occupancyInd_self]

/-- On the canonical occupancy model over `ℕ` with geometric frequencies `f n = (1 / 2) ^ (n + 1)`
(strictly positive everywhere and summing to `1`) and Poisson ball count `M ~ Poiss(1)`, the
diagonal covariance `cov[ν'_0, ν'_0]` is strictly positive whereas the off-diagonal generating
function expression `G_M(1 - (f_0 + f_0)) - G_M(1 - f_0) * G_M(1 - f_0)` vanishes. -/
theorem exists_occupancyModel_covariance_self_ne_pgf_formula :
    ∃ (f : ℕ → ℝ) (hf_nonneg : ∀ n : ℕ, 0 ≤ f n) (hf_sum : HasSum f 1),
      (∀ n : ℕ, 0 < f n) ∧
      let P := occupancyModelMeasure (poissonMeasure 1) f hf_nonneg hf_sum
      let M : OccupancySpace ℕ → ℕ := Prod.fst
      let X : ℕ → OccupancySpace ℕ → ℕ := fun k ω ↦ (ω.2 k).val
      IsOccupancyModel M X f P ∧
      cov[occupancyInd M X 0, occupancyInd M X 0; P] ≠
        TauCeti.Probability.pgf M P (1 - (f 0 + f 0)) -
          TauCeti.Probability.pgf M P (1 - f 0) *
            TauCeti.Probability.pgf M P (1 - f 0) := by
  let f : ℕ → ℝ := fun n ↦ (1 / 2 : ℝ) ^ (n + 1)
  have hf_pos : ∀ n : ℕ, 0 < f n := fun n ↦ by dsimp [f]; positivity
  have hf_nonneg : ∀ n : ℕ, 0 ≤ f n := fun n ↦ (hf_pos n).le
  have hf_sum : HasSum f 1 := by
    convert hasSum_geometric_two.mul_left (1 / 2 : ℝ) using 1
    · funext n; dsimp [f]; ring
    · norm_num
  refine ⟨f, hf_nonneg, hf_sum, hf_pos, ?_⟩
  let P := occupancyModelMeasure (poissonMeasure 1) f hf_nonneg hf_sum
  let M : OccupancySpace ℕ → ℕ := Prod.fst
  let X : ℕ → OccupancySpace ℕ → ℕ := fun k ω ↦ (ω.2 k).val
  have hModel : IsOccupancyModel M X f P :=
    isOccupancyModel_occupancyModelMeasure (poissonMeasure 1) f hf_nonneg hf_sum
  have hLaw : HasLaw M (poissonMeasure 1) P :=
    hasLaw_fst_occupancyModelMeasure (poissonMeasure 1) f hf_nonneg hf_sum
  have hpgf (t : ℝ) : TauCeti.Probability.pgf M P t = Real.exp (t - 1) := by
    rw [TauCeti.Probability.HasLaw.pgf_eq hLaw t, TauCeti.Probability.pgf_poissonMeasure]
    simp
  refine ⟨hModel, ?_⟩
  change cov[occupancyInd M X 0, occupancyInd M X 0; P] ≠
    TauCeti.Probability.pgf M P (1 - (f 0 + f 0)) -
      TauCeti.Probability.pgf M P (1 - f 0) * TauCeti.Probability.pgf M P (1 - f 0)
  rw [hModel.covariance_occupancyInd_self 0]
  simp only [hpgf]
  have hrhs : Real.exp (1 - (f 0 + f 0) - 1) -
      Real.exp (1 - f 0 - 1) * Real.exp (1 - f 0 - 1) = 0 := by
    rw [← Real.exp_add]; ring_nf
  have hf0 : 1 - f 0 - 1 = -(1 / 2 : ℝ) := by dsimp [f]; norm_num
  rw [hrhs, hf0]
  exact (mul_pos (Real.exp_pos _) (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num)))).ne'

end OccupancyMoments

end Papers.arxiv_2601_09508
