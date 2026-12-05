module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gleb Smirnov, "MaxCut for $\mathrm{MTP}_2$
   Covariances", arXiv:2609.10474, https://arxiv.org/abs/2609.10474. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Coupling.HolleyInequality
public import PaperLib.Probability.Moments.ConditionalCovariance
public import Mathlib.LinearAlgebra.Matrix.Symmetric

import Mathlib.Combinatorics.SetFamily.FourFunctions

/-!
# $\mathrm{MTP}_2$ Boolean Laws, Marginalization, and Conditional Covariance Matrices

For a Boolean random vector $X = (X_i)_{i \in \iota}$ taking values in $\{0, 1\}^\iota$ on a
probability space $(\Omega, \mu)$, this module develops the classical probabilistic foundations for
multivariate totally positive of order two ($\mathrm{MTP}_2$) and signed $\mathrm{MTP}_2$ laws and
their conditional covariance matrices:

1. **Boolean $\{0, 1\}$ valuation, coordinate restriction, and coordinate flips**:
   real $\{0, 1\}$ embedding `bitVal`, finite coordinate projection `coordRestrict`, and bitwise
   XOR coordinate flips `coordFlip`.
2. **$\mathrm{MTP}_2$ and signed $\mathrm{MTP}_2$ laws and Karlin–Rinott marginalization**:
   pushforward log-supermodularity `HasMtp2Law`, coordinate-flip closure `HasSignedMtp2Law`,
   closure under coordinate projection `isLogSupermodularMeasure_map_coordRestrict` via the
   Ahlswede–Daykin four-functions inequality, and reindexing invariance along embeddings.
3. **Conditional covariances given $X_J$, full-conditioning matrix $C(X)$, discrete fiber expansion,
   and coordinate-flip invariance**:
   conditional covariance `condCovCoords`, expected absolute conditional covariance
   `avgAbsCondCovGiven`, symmetric off-diagonal matrix `fullCondCovMatrix`, explicit $2 \times 2$
   conditional joint-table expansion `fiberCondCovVal` (`a_z d_z - b_z c_z`), $\mathrm{MTP}_2$
   face inequality `a_z d_z ≥ b_z c_z`, pushforward/embedding invariance, and invariance of
   $|C_{ij}|$ and $C(X)$ under arbitrary coordinate flips.

## Main declarations

* `Papers.arxiv_2609_10474.bitVal`, `Papers.arxiv_2609_10474.coordRestrict`,
  `Papers.arxiv_2609_10474.coordFlip`: $\{0, 1\}$ valuation, coordinate restriction to
  `J : Finset ι`, and coordinate flips by `ε : ι → Bool`.
* `Papers.arxiv_2609_10474.HasMtp2Law`, `Papers.arxiv_2609_10474.HasSignedMtp2Law`:
  $\mathrm{MTP}_2$ and signed $\mathrm{MTP}_2$ laws of Boolean random vectors.
* `Papers.arxiv_2609_10474.isLogSupermodularMeasure_map_coordRestrict`,
  `Papers.arxiv_2609_10474.isLogSupermodularMeasure_map_comp_embedding`,
  `Papers.arxiv_2609_10474.HasMtp2Law.comp_embedding`,
  `Papers.arxiv_2609_10474.HasSignedMtp2Law.comp_embedding`: Karlin–Rinott marginalization and
  coordinate injection closure.
* `Papers.arxiv_2609_10474.condCovCoords`, `Papers.arxiv_2609_10474.avgAbsCondCovGiven`,
  `Papers.arxiv_2609_10474.fullCondCovMatrix`: conditional covariance
  $\mathrm{Cov}(X_i, X_j \mid X_J)$, expected absolute conditional covariance
  $\mathbb{E}[|\mathrm{Cov}(X_i, X_j \mid X_J)|]$, and symmetric matrix $C(X)$.
* `Papers.arxiv_2609_10474.fiberMarginalProb`, `Papers.arxiv_2609_10474.fiberJointProb`,
  `Papers.arxiv_2609_10474.fiberCondCovVal`,
  `Papers.arxiv_2609_10474.condCovCoords_ae_eq_fiberCondCovVal`,
  `Papers.arxiv_2609_10474.avgAbsCondCovGiven_eq_sum_fiberCondCovVal`,
  `Papers.arxiv_2609_10474.fiberJointProb_mul_le_of_isLogSupermodularMeasure`,
  `Papers.arxiv_2609_10474.fiberCondCovVal_nonneg_of_isLogSupermodularMeasure`: discrete
  $2 \times 2$ fiber joint-probability representation and $\mathrm{MTP}_2$ face nonnegativity.
* `Papers.arxiv_2609_10474.avgAbsCondCovGiven_eq_map`,
  `Papers.arxiv_2609_10474.fullCondCovMatrix_eq_map`,
  `Papers.arxiv_2609_10474.avgAbsCondCovGiven_comp_embedding`,
  `Papers.arxiv_2609_10474.abs_condCovCoords_coordFlip_ae_eq`,
  `Papers.arxiv_2609_10474.avgAbsCondCovGiven_coordFlip`,
  `Papers.arxiv_2609_10474.fullCondCovMatrix_coordFlip`: law invariance, coordinate-embedding
  invariance, and coordinate-flip invariance.

## Source correspondence

* Section 1, `main.tex` (lines 114–154):
  `bitVal`, `coordRestrict`, `HasMtp2Law`, `condCovCoords`, `avgAbsCondCovGiven`,
  `fullCondCovMatrix`, `isSymm_fullCondCovMatrix`, `fullCondCovMatrix_nonneg`.
* Section 1, `main.tex` (lines 189–220):
  `coordFlip`, `HasSignedMtp2Law`, `HasMtp2Law.hasSignedMtp2Law`, `HasSignedMtp2Law.coordFlip`,
  `abs_condCovCoords_coordFlip_ae_eq`, `avgAbsCondCovGiven_coordFlip`,
  `fullCondCovMatrix_coordFlip`.
* Section 1 and Section 4,
  `main.tex` (lines 269, 757–778):
  `isLogSupermodularMeasure_map_coordRestrict`, `isLogSupermodularMeasure_map_comp_embedding`,
  `HasMtp2Law.comp_embedding`, `HasSignedMtp2Law.comp_embedding`,
  `avgAbsCondCovGiven_comp_embedding`.
* Section 3, `main.tex` (lines 658–677,
  688–695): `fiberMarginalProb`, `fiberJointProb`, `fiberCondCovVal`,
  `fiberMarginalProb_eq_sum_four`, `condCovCoords_ae_eq_fiberCondCovVal`,
  `avgAbsCondCovGiven_eq_sum_fiberCondCovVal`, `avgAbsCondCovGiven_eq_map`,
  `fullCondCovMatrix_eq_map`, `fiberJointProb_mul_le_of_isLogSupermodularMeasure`,
  `fiberCondCovVal_nonneg_of_isLogSupermodularMeasure`, `HasMtp2Law.condCovCoords_nonneg_ae`.

## Formalization Notes

None.
-/

public section
noncomputable section

open MeasureTheory Finset Set Filter Function
open scoped ENNReal BigOperators

namespace Papers.arxiv_2609_10474

/-! ### 1. Boolean `{0, 1}` Valuation, Coordinate Restriction, and Coordinate Flips -/

section BooleanCoords

/-- Real `{0, 1}` valuation of a Boolean coordinate, sending `false` to `0` and `true` to `1`. -/
def bitVal (b : Bool) : ℝ :=
  if b then 1 else 0

/-- Definitional unfolding of `bitVal`. -/
theorem bitVal_def (b : Bool) : bitVal b = if b then 1 else 0 := by rfl

@[simp, grind =]
theorem bitVal_false : bitVal false = 0 := by simp [bitVal_def]

@[simp, grind =]
theorem bitVal_true : bitVal true = 1 := by simp [bitVal_def]

/-- Negating a Boolean flips its `{0, 1}` real value via `x ↦ 1 - x`. -/
@[simp]
theorem bitVal_not (b : Bool) : bitVal (!b) = 1 - bitVal b := by cases b <;> simp

/-- Every Boolean valuation is nonnegative. -/
theorem bitVal_nonneg (b : Bool) : 0 ≤ bitVal b := by cases b <;> simp

/-- Every Boolean valuation is bounded above by `1`. -/
theorem bitVal_le_one (b : Bool) : bitVal b ≤ 1 := by cases b <;> simp

/-- Idempotence `x * x = x` of `{0, 1}` Boolean valuations. -/
@[simp]
theorem bitVal_mul_self (b : Bool) : bitVal b * bitVal b = bitVal b := by cases b <;> simp

/-- `bitVal b` takes values in `{0, 1}`. -/
theorem bitVal_eq_zero_or_one (b : Bool) : bitVal b = 0 ∨ bitVal b = 1 := by cases b <;> simp

/-- `bitVal` is monotone with respect to the standard order `false ≤ true` on `Bool`. -/
theorem monotone_bitVal : Monotone bitVal := by
  intro a b hab
  cases a <;> cases b
  · exact le_rfl
  · simp
  · exact absurd hab (by decide)
  · exact le_rfl

/-- `bitVal` is measurable from `Bool` to `ℝ`. -/
theorem measurable_bitVal : Measurable bitVal :=
  Measurable.of_discrete

/-- Restriction of a configuration `x : ι → α` to a finite subset of coordinates `J : Finset ι`. -/
def coordRestrict {ι α : Type*} (J : Finset ι) (x : ι → α) : J → α :=
  fun k ↦ x k

/-- Definitional unfolding of `coordRestrict`. -/
theorem coordRestrict_def {ι α : Type*} (J : Finset ι) (x : ι → α) :
    coordRestrict J x = fun k : J ↦ x k := by rfl

@[simp, grind =]
theorem coordRestrict_apply {ι α : Type*} (J : Finset ι) (x : ι → α) (k : J) :
    coordRestrict J x k = x k := by rfl

/-- Coordinate restriction to `J : Finset ι` is measurable for the product σ-algebras. -/
theorem measurable_coordRestrict {ι α : Type*} [MeasurableSpace α] (J : Finset ι) :
    Measurable (coordRestrict J : (ι → α) → J → α) :=
  Measurable.of_eval fun k ↦ measurable_pi_apply k.1

/-- Coordinatewise XOR flip of `x : ι → Bool` along a sign pattern `ε : ι → Bool`, fixing `x i`
when `ε i = false` and negating `x i` when `ε i = true`. -/
def coordFlip {ι : Type*} (ε x : ι → Bool) : ι → Bool :=
  fun i ↦ bne (ε i) (x i)

/-- Definitional unfolding of `coordFlip`. -/
theorem coordFlip_def {ι : Type*} (ε x : ι → Bool) :
    coordFlip ε x = fun i ↦ bne (ε i) (x i) := by rfl

@[simp, grind =]
theorem coordFlip_apply {ι : Type*} (ε x : ι → Bool) (i : ι) :
    coordFlip ε x i = bne (ε i) (x i) := by rfl

@[simp]
theorem coordFlip_false {ι : Type*} (x : ι → Bool) :
    coordFlip (fun _ ↦ false) x = x := by ext i; simp

@[simp]
theorem coordFlip_coordFlip {ι : Type*} (ε x : ι → Bool) :
    coordFlip ε (coordFlip ε x) = x := by
  ext i
  simp only [coordFlip_apply]
  cases ε i <;> cases x i <;> rfl

/-- Coordinate flipping by a fixed mask `ε` is an involution on `ι → Bool`. -/
theorem coordFlip_involutive {ι : Type*} (ε : ι → Bool) :
    Function.Involutive (coordFlip ε) :=
  coordFlip_coordFlip ε

/-- Coordinate flipping by `ε : ι → Bool` is measurable for the product σ-algebra. -/
theorem measurable_coordFlip {ι : Type*} (ε : ι → Bool) :
    Measurable (coordFlip ε) :=
  Measurable.of_eval fun i ↦
    (Measurable.of_discrete (f := bne (ε i))).comp (measurable_pi_apply i)

/-- When `ε i = false`, flipping by `ε` leaves the `{0, 1}` value at coordinate `i` unchanged. -/
theorem bitVal_coordFlip_of_false {ι : Type*} {ε : ι → Bool} (x : ι → Bool) {i : ι}
    (h : ε i = false) :
    bitVal (coordFlip ε x i) = bitVal (x i) := by
  simp [h]

/-- When `ε i = true`, flipping by `ε` sends the `{0, 1}` value at coordinate `i` to
`1 - bitVal (x i)`. -/
theorem bitVal_coordFlip_of_true {ι : Type*} {ε : ι → Bool} (x : ι → Bool) {i : ι}
    (h : ε i = true) :
    bitVal (coordFlip ε x i) = 1 - bitVal (x i) := by simp [h]

end BooleanCoords

/-! ### 2. $\mathrm{MTP}_2$ Laws, Signed $\mathrm{MTP}_2$ Laws, and Marginalization -/

section Mtp2Laws

/-- A Boolean random vector `X : Ω → ι → Bool` under `μ : Measure Ω` has an **$\mathrm{MTP}_2$ law**
if its pushforward law `μ.map X` on the Boolean lattice `ι → Bool` is log-supermodular. -/
def HasMtp2Law {Ω ι : Type*} [MeasurableSpace Ω] (X : Ω → ι → Bool) (μ : Measure Ω) : Prop :=
  ProbabilityTheory.IsLogSupermodularMeasure (μ.map X)

/-- Definitional unfolding of `HasMtp2Law`. -/
theorem hasMtp2Law_def {Ω ι : Type*} [MeasurableSpace Ω] (X : Ω → ι → Bool) (μ : Measure Ω) :
    HasMtp2Law X μ = ProbabilityTheory.IsLogSupermodularMeasure (μ.map X) := by rfl

@[simp, grind =]
theorem hasMtp2Law_iff {Ω ι : Type*} [MeasurableSpace Ω] {X : Ω → ι → Bool} {μ : Measure Ω} :
    HasMtp2Law X μ ↔ ProbabilityTheory.IsLogSupermodularMeasure (μ.map X) := by rfl

/-- The canonical coordinate process `id` on `ι → Bool` has an $\mathrm{MTP}_2$ law under `μ` if and
only if `μ` is log-supermodular. -/
theorem hasMtp2Law_id_iff {ι : Type*} {μ : Measure (ι → Bool)} :
    HasMtp2Law id μ ↔ ProbabilityTheory.IsLogSupermodularMeasure μ := by
  rw [hasMtp2Law_iff, Measure.map_id]

/-- A Boolean random vector `X : Ω → ι → Bool` under `μ : Measure Ω` has a **signed $\mathrm{MTP}_2$
law** if some coordinatewise XOR flip `ω ↦ coordFlip ε (X ω)` has an $\mathrm{MTP}_2$ law. -/
def HasSignedMtp2Law {Ω ι : Type*} [MeasurableSpace Ω] (X : Ω → ι → Bool) (μ : Measure Ω) : Prop :=
  ∃ ε : ι → Bool, HasMtp2Law (fun ω ↦ coordFlip ε (X ω)) μ

/-- Definitional unfolding of `HasSignedMtp2Law`. -/
theorem hasSignedMtp2Law_def {Ω ι : Type*} [MeasurableSpace Ω]
    (X : Ω → ι → Bool) (μ : Measure Ω) :
    HasSignedMtp2Law X μ = ∃ ε : ι → Bool, HasMtp2Law (fun ω ↦ coordFlip ε (X ω)) μ := by rfl

@[simp, grind =]
theorem hasSignedMtp2Law_iff {Ω ι : Type*} [MeasurableSpace Ω]
    {X : Ω → ι → Bool} {μ : Measure Ω} :
    HasSignedMtp2Law X μ ↔ ∃ ε : ι → Bool, HasMtp2Law (fun ω ↦ coordFlip ε (X ω)) μ := by rfl

/-- Every $\mathrm{MTP}_2$ law is a signed $\mathrm{MTP}_2$ law (via the trivial flip `false`). -/
theorem HasMtp2Law.hasSignedMtp2Law {Ω ι : Type*} [MeasurableSpace Ω]
    {X : Ω → ι → Bool} {μ : Measure Ω} (h : HasMtp2Law X μ) :
    HasSignedMtp2Law X μ :=
  ⟨fun _ ↦ false, by simpa using h⟩

/-- Signed $\mathrm{MTP}_2$ laws are closed under arbitrary coordinate flips `ε : ι → Bool`. -/
theorem HasSignedMtp2Law.coordFlip {Ω ι : Type*} [MeasurableSpace Ω]
    {X : Ω → ι → Bool} {μ : Measure Ω} (h : HasSignedMtp2Law X μ) (ε : ι → Bool) :
    HasSignedMtp2Law (fun ω ↦ Papers.arxiv_2609_10474.coordFlip ε (X ω)) μ := by
  obtain ⟨ε₀, hε₀⟩ := h
  refine ⟨Papers.arxiv_2609_10474.coordFlip ε₀ ε, ?_⟩
  have hfun :
      (fun ω ↦ Papers.arxiv_2609_10474.coordFlip
        (Papers.arxiv_2609_10474.coordFlip ε₀ ε)
        (Papers.arxiv_2609_10474.coordFlip ε (X ω))) =
        fun ω ↦ Papers.arxiv_2609_10474.coordFlip ε₀ (X ω) := by
    ext ω i
    simp only [coordFlip_apply]
    cases ε₀ i <;> cases ε i <;> cases X ω i <;> rfl
  rwa [hfun]

private lemma sum_ite_measureReal_singleton {α : Type*} [Fintype α] [MeasurableSpace α]
    [DiscreteMeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ] (P : α → Prop)
    [DecidablePred P] :
    (∑ x : α, if P x then μ.real {x} else 0) = μ.real {x | P x} := by
  have h1 := integral_fintype (μ := μ)
    (f := {x : α | P x}.indicator fun _ ↦ (1 : ℝ)) Integrable.of_finite
  rw [integral_indicator MeasurableSet.of_discrete, setIntegral_const, smul_eq_mul, mul_one] at h1
  refine (Finset.sum_congr rfl fun x _ ↦ ?_).trans h1.symm
  by_cases hx : P x <;> simp [hx]

private lemma isLogSupermodularMeasure_map_of_preserve_inf_sup {L₁ L₂ : Type*}
    [DistribLattice L₁] [Finite L₁] [MeasurableSpace L₁] [DiscreteMeasurableSpace L₁]
    [Lattice L₂] [MeasurableSpace L₂] [MeasurableSingletonClass L₂]
    {μ : Measure L₁} [IsFiniteMeasure μ] (hμ : ProbabilityTheory.IsLogSupermodularMeasure μ)
    {Φ : L₁ → L₂} (hΦ : Measurable Φ)
    (h_inf : ∀ u v : L₁, Φ (u ⊓ v) = Φ u ⊓ Φ v)
    (h_sup : ∀ u v : L₁, Φ (u ⊔ v) = Φ u ⊔ Φ v) :
    ProbabilityTheory.IsLogSupermodularMeasure (μ.map Φ) := by
  classical
  let _ : Fintype L₁ := Fintype.ofFinite L₁
  have hμ_real := ProbabilityTheory.isLogSupermodularMeasure_iff_measureReal.mp hμ
  rw [ProbabilityTheory.isLogSupermodularMeasure_iff_measureReal]
  intro x y
  let f₁ : L₁ → ℝ := fun u ↦ if Φ u = x then μ.real {u} else 0
  let f₂ : L₁ → ℝ := fun v ↦ if Φ v = y then μ.real {v} else 0
  let f₃ : L₁ → ℝ := fun w ↦ if Φ w = x ⊓ y then μ.real {w} else 0
  let f₄ : L₁ → ℝ := fun w ↦ if Φ w = x ⊔ y then μ.real {w} else 0
  have hf₁ : 0 ≤ f₁ := fun u ↦ by dsimp [f₁]; split_ifs <;> positivity
  have hf₂ : 0 ≤ f₂ := fun v ↦ by dsimp [f₂]; split_ifs <;> positivity
  have hf₃_nn : ∀ w : L₁, 0 ≤ f₃ w := fun w ↦ by dsimp [f₃]; split_ifs <;> positivity
  have hf₄_nn : ∀ w : L₁, 0 ≤ f₄ w := fun w ↦ by dsimp [f₄]; split_ifs <;> positivity
  have hfour := four_functions_theorem_univ f₁ f₂ f₃ f₄ hf₁ hf₂ hf₃_nn hf₄_nn fun u v ↦ by
    by_cases hu : Φ u = x
    · by_cases hv : Φ v = y
      · have h1 : Φ (u ⊓ v) = x ⊓ y := by rw [h_inf, hu, hv]
        have h2 : Φ (u ⊔ v) = x ⊔ y := by rw [h_sup, hu, hv]
        simpa only [f₁, f₂, f₃, f₄, hu, hv, h1, h2, ↓reduceIte] using hμ_real u v
      · simpa only [f₁, f₂, hu, hv, ↓reduceIte, mul_zero] using
          mul_nonneg (hf₃_nn (u ⊓ v)) (hf₄_nn (u ⊔ v))
    · simpa only [f₁, f₂, hu, ↓reduceIte, zero_mul] using
        mul_nonneg (hf₃_nn (u ⊓ v)) (hf₄_nn (u ⊔ v))
  have hmap_eq : ∀ z : L₂, (∑ u : L₁, if Φ u = z then μ.real {u} else 0) = (μ.map Φ).real {z} := by
    intro z
    rw [sum_ite_measureReal_singleton, map_measureReal_apply hΦ (measurableSet_singleton z)]
    rfl
  simpa only [f₁, f₂, f₃, f₄, hmap_eq] using hfour

/-- **Karlin–Rinott marginalization for Boolean $\mathrm{MTP}_2$ measures.** Pushing forward a
finite log-supermodular measure `μ` on `ι → Bool` along coordinate restriction to any `J : Finset ι`
preserves log-supermodularity. -/
theorem isLogSupermodularMeasure_map_coordRestrict {ι : Type*} [Finite ι]
    {μ : Measure (ι → Bool)} [IsFiniteMeasure μ]
    (hμ : ProbabilityTheory.IsLogSupermodularMeasure μ) (J : Finset ι) :
    ProbabilityTheory.IsLogSupermodularMeasure (μ.map (coordRestrict J)) :=
  isLogSupermodularMeasure_map_of_preserve_inf_sup hμ (measurable_coordRestrict J)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Pushing forward a finite log-supermodular measure on `ι → Bool` along coordinate reindexing by
an injection `f : κ ↪ ι` preserves log-supermodularity. -/
theorem isLogSupermodularMeasure_map_comp_embedding {κ ι : Type*} [Finite ι]
    {μ : Measure (ι → Bool)} [IsFiniteMeasure μ]
    (hμ : ProbabilityTheory.IsLogSupermodularMeasure μ) (f : κ ↪ ι) :
    ProbabilityTheory.IsLogSupermodularMeasure (μ.map (fun x k ↦ x (f k))) := by
  let _ : Finite κ := Finite.of_injective f f.injective
  exact isLogSupermodularMeasure_map_of_preserve_inf_sup hμ
    (Measurable.of_eval fun k ↦ measurable_pi_apply (f k))
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Subvector / reindexing closure of `HasMtp2Law` along any coordinate injection `f : κ ↪ ι`. -/
theorem HasMtp2Law.comp_embedding {Ω κ ι : Type*} [MeasurableSpace Ω] [Finite ι]
    {X : Ω → ι → Bool} {μ : Measure Ω} [IsFiniteMeasure μ]
    (h : HasMtp2Law X μ) (hX : Measurable X) (f : κ ↪ ι) :
    HasMtp2Law (fun ω k ↦ X ω (f k)) μ := by
  rw [hasMtp2Law_iff] at h ⊢
  have hf_meas : Measurable (fun (x : ι → Bool) (k : κ) ↦ x (f k)) :=
    Measurable.of_eval fun k ↦ measurable_pi_apply (f k)
  have hmap : μ.map (fun ω k ↦ X ω (f k)) = (μ.map X).map (fun x k ↦ x (f k)) :=
    (Measure.map_map hf_meas hX).symm
  rw [hmap]
  exact isLogSupermodularMeasure_map_comp_embedding h f

/-- Subvector / reindexing closure of `HasSignedMtp2Law` along any coordinate injection
`f : κ ↪ ι`. -/
theorem HasSignedMtp2Law.comp_embedding {Ω κ ι : Type*} [MeasurableSpace Ω] [Finite ι]
    {X : Ω → ι → Bool} {μ : Measure Ω} [IsFiniteMeasure μ]
    (h : HasSignedMtp2Law X μ) (hX : Measurable X) (f : κ ↪ ι) :
    HasSignedMtp2Law (fun ω k ↦ X ω (f k)) μ := by
  obtain ⟨ε, hε⟩ := h
  refine ⟨fun k ↦ ε (f k), ?_⟩
  exact hε.comp_embedding ((measurable_coordFlip ε).comp hX) f

end Mtp2Laws

/-! ### 3. Conditional Covariances Given $X_J$, Matrix $C(X)$, Discrete Fiber Formula, and Flips -/

section CondCovMatrix

/-- Conditional covariance $\mathrm{Cov}(X_i, X_j \mid X_J)$ of the `{0, 1}` coordinates `i` and `j`
given the restricted coordinate subvector `ω ↦ coordRestrict J (X ω)`. -/
def condCovCoords {Ω ι : Type*} [MeasurableSpace Ω] (J : Finset ι) (i j : ι)
    (X : Ω → ι → Bool) (μ : Measure Ω) : Ω → ℝ :=
  ProbabilityTheory.condCovGiven (fun ω ↦ coordRestrict J (X ω))
    (fun ω ↦ bitVal (X ω i)) (fun ω ↦ bitVal (X ω j)) μ

/-- Definitional unfolding of `condCovCoords`. -/
theorem condCovCoords_def {Ω ι : Type*} [MeasurableSpace Ω] (J : Finset ι) (i j : ι)
    (X : Ω → ι → Bool) (μ : Measure Ω) :
    condCovCoords J i j X μ =
      ProbabilityTheory.condCovGiven (fun ω ↦ coordRestrict J (X ω))
        (fun ω ↦ bitVal (X ω i)) (fun ω ↦ bitVal (X ω j)) μ := by
  rfl

/-- `condCovCoords` is symmetric in the pair of coordinate indices `i` and `j`. -/
theorem condCovCoords_comm {Ω ι : Type*} [MeasurableSpace Ω] (J : Finset ι) (i j : ι)
    (X : Ω → ι → Bool) (μ : Measure Ω) :
    condCovCoords J i j X μ = condCovCoords J j i X μ := by
  rw [condCovCoords_def, condCovCoords_def, ProbabilityTheory.condCovGiven_comm]

/-- Expected absolute conditional covariance $\mathbb{E}[|\mathrm{Cov}(X_i, X_j \mid X_J)|]$ under
`μ`. -/
def avgAbsCondCovGiven {Ω ι : Type*} [MeasurableSpace Ω] (J : Finset ι) (i j : ι)
    (X : Ω → ι → Bool) (μ : Measure Ω) : ℝ :=
  ∫ ω, |condCovCoords J i j X μ ω| ∂μ

/-- Definitional unfolding of `avgAbsCondCovGiven`. -/
theorem avgAbsCondCovGiven_def {Ω ι : Type*} [MeasurableSpace Ω] (J : Finset ι) (i j : ι)
    (X : Ω → ι → Bool) (μ : Measure Ω) :
    avgAbsCondCovGiven J i j X μ = ∫ ω, |condCovCoords J i j X μ ω| ∂μ := by
  rfl

/-- `avgAbsCondCovGiven` is symmetric in `i` and `j`. -/
theorem avgAbsCondCovGiven_comm {Ω ι : Type*} [MeasurableSpace Ω] (J : Finset ι) (i j : ι)
    (X : Ω → ι → Bool) (μ : Measure Ω) :
    avgAbsCondCovGiven J i j X μ = avgAbsCondCovGiven J j i X μ := by
  simp only [avgAbsCondCovGiven_def, condCovCoords_comm]

/-- `avgAbsCondCovGiven` is always nonnegative. -/
theorem avgAbsCondCovGiven_nonneg {Ω ι : Type*} [MeasurableSpace Ω] (J : Finset ι) (i j : ι)
    (X : Ω → ι → Bool) (μ : Measure Ω) :
    0 ≤ avgAbsCondCovGiven J i j X μ :=
  integral_nonneg fun _ ↦ abs_nonneg _

/-- The $n \times n$ full-conditioning absolute covariance matrix $C = C(X)$ with zero diagonal
and off-diagonal entries
$C_{ij} = \mathbb{E}[|\mathrm{Cov}(X_i, X_j \mid X_{[n] \setminus \{i, j\}})|]$. -/
def fullCondCovMatrix {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (X : Ω → Fin n → Bool) (μ : Measure Ω) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j ↦ if i = j then 0 else avgAbsCondCovGiven ({i, j}ᶜ) i j X μ

/-- Definitional unfolding of `fullCondCovMatrix`. -/
theorem fullCondCovMatrix_def {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (X : Ω → Fin n → Bool) (μ : Measure Ω) :
    fullCondCovMatrix X μ =
      fun i j ↦ if i = j then 0 else avgAbsCondCovGiven ({i, j}ᶜ) i j X μ := by
  rfl

@[simp]
theorem fullCondCovMatrix_diag {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (X : Ω → Fin n → Bool) (μ : Measure Ω) (i : Fin n) :
    fullCondCovMatrix X μ i i = 0 := by
  simp [fullCondCovMatrix_def]

/-- Off-diagonal entry evaluation of `fullCondCovMatrix`. -/
theorem fullCondCovMatrix_of_ne {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (X : Ω → Fin n → Bool) (μ : Measure Ω) {i j : Fin n} (hij : i ≠ j) :
    fullCondCovMatrix X μ i j = avgAbsCondCovGiven ({i, j}ᶜ) i j X μ := by
  simp [fullCondCovMatrix_def, hij]

/-- The matrix `fullCondCovMatrix X μ` is symmetric. -/
theorem isSymm_fullCondCovMatrix {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (X : Ω → Fin n → Bool) (μ : Measure Ω) :
    (fullCondCovMatrix X μ).IsSymm := by
  refine Matrix.IsSymm.ext fun i j ↦ ?_
  by_cases hij : i = j
  · subst hij
    rfl
  · rw [fullCondCovMatrix_of_ne X μ (Ne.symm hij), fullCondCovMatrix_of_ne X μ hij,
      Finset.pair_comm j i, avgAbsCondCovGiven_comm]

/-- Every entry of `fullCondCovMatrix X μ` is nonnegative. -/
theorem fullCondCovMatrix_nonneg {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (X : Ω → Fin n → Bool) (μ : Measure Ω) (i j : Fin n) :
    0 ≤ fullCondCovMatrix X μ i j := by
  by_cases hij : i = j <;> simp [fullCondCovMatrix_def, hij, avgAbsCondCovGiven_nonneg]

end CondCovMatrix

/-! ### 4. Discrete Fiber Joint Probabilities and Conditional Covariance Formula -/

section DiscreteFibers

/-- Marginal probability $p_z = \nu(\{x : x_J = z\})$ of the conditioning fiber $x_J = z$ under a
measure $\nu$ on $\iota \to \mathrm{Bool}$. -/
def fiberMarginalProb {ι : Type*} (ν : Measure (ι → Bool)) (J : Finset ι) (z : J → Bool) : ℝ :=
  ν.real {x | coordRestrict J x = z}

/-- Definitional unfolding of `fiberMarginalProb`. -/
theorem fiberMarginalProb_def {ι : Type*} (ν : Measure (ι → Bool))
    (J : Finset ι) (z : J → Bool) :
    fiberMarginalProb ν J z = ν.real {x | coordRestrict J x = z} := by
  rfl

/-- `fiberMarginalProb` is nonnegative. -/
theorem fiberMarginalProb_nonneg {ι : Type*} (ν : Measure (ι → Bool))
    (J : Finset ι) (z : J → Bool) :
    0 ≤ fiberMarginalProb ν J z :=
  measureReal_nonneg

/-- Joint probability $\nu(\{x : x_i = a \wedge x_j = b \wedge x_J = z\})$ of $(x_i, x_j) = (a, b)$
on the conditioning fiber $x_J = z$. -/
def fiberJointProb {ι : Type*} (ν : Measure (ι → Bool)) (J : Finset ι) (i j : ι)
    (z : J → Bool) (a b : Bool) : ℝ :=
  ν.real {x | x i = a ∧ x j = b ∧ coordRestrict J x = z}

/-- Definitional unfolding of `fiberJointProb`. -/
theorem fiberJointProb_def {ι : Type*} (ν : Measure (ι → Bool)) (J : Finset ι) (i j : ι)
    (z : J → Bool) (a b : Bool) :
    fiberJointProb ν J i j z a b = ν.real {x | x i = a ∧ x j = b ∧ coordRestrict J x = z} := by
  rfl

/-- `fiberJointProb` is nonnegative. -/
theorem fiberJointProb_nonneg {ι : Type*} (ν : Measure (ι → Bool)) (J : Finset ι) (i j : ι)
    (z : J → Bool) (a b : Bool) :
    0 ≤ fiberJointProb ν J i j z a b :=
  measureReal_nonneg

/-- Conditional covariance $a_z d_z - b_z c_z$ on the fiber $x_J = z$ for a law $\nu$ on
$\iota \to \mathrm{Bool}$, where $a_z, b_z, c_z, d_z$ are the conditional joint probabilities of
$(1, 1), (1, 0), (0, 1), (0, 0)$ given $x_J = z$ (evaluating to `0` on zero-probability fibers). -/
def fiberCondCovVal {ι : Type*} (ν : Measure (ι → Bool)) (J : Finset ι) (i j : ι)
    (z : J → Bool) : ℝ :=
  if fiberMarginalProb ν J z = 0 then 0
  else
    ((fiberMarginalProb ν J z)⁻¹ * fiberJointProb ν J i j z true true) *
        ((fiberMarginalProb ν J z)⁻¹ * fiberJointProb ν J i j z false false) -
      ((fiberMarginalProb ν J z)⁻¹ * fiberJointProb ν J i j z true false) *
        ((fiberMarginalProb ν J z)⁻¹ * fiberJointProb ν J i j z false true)

/-- Definitional unfolding of `fiberCondCovVal`. -/
theorem fiberCondCovVal_def {ι : Type*} (ν : Measure (ι → Bool)) (J : Finset ι) (i j : ι)
    (z : J → Bool) :
    fiberCondCovVal ν J i j z =
      if fiberMarginalProb ν J z = 0 then 0
      else
        ((fiberMarginalProb ν J z)⁻¹ * fiberJointProb ν J i j z true true) *
            ((fiberMarginalProb ν J z)⁻¹ * fiberJointProb ν J i j z false false) -
          ((fiberMarginalProb ν J z)⁻¹ * fiberJointProb ν J i j z true false) *
            ((fiberMarginalProb ν J z)⁻¹ * fiberJointProb ν J i j z false true) := by
  rfl

private lemma measurableSet_fiberMarginal {ι : Type*} (J : Finset ι) (z : J → Bool) :
    MeasurableSet {x : ι → Bool | coordRestrict J x = z} :=
  measurable_coordRestrict J (measurableSet_singleton z)

private lemma measurableSet_fiberJoint {ι : Type*} (J : Finset ι) (i j : ι)
    (z : J → Bool) (a b : Bool) :
    MeasurableSet {x : ι → Bool | x i = a ∧ x j = b ∧ coordRestrict J x = z} := by
  have hset : {x : ι → Bool | x i = a ∧ x j = b ∧ coordRestrict J x = z} =
      (fun x : ι → Bool ↦ x i) ⁻¹' {a} ∩
        ((fun x : ι → Bool ↦ x j) ⁻¹' {b} ∩ {x | coordRestrict J x = z}) := by
    ext x
    simp [Set.mem_inter_iff, Set.mem_preimage]
  rw [hset]
  exact (measurable_pi_apply i (measurableSet_singleton a)).inter
    ((measurable_pi_apply j (measurableSet_singleton b)).inter
      (measurableSet_fiberMarginal J z))

/-- Decomposition of the fiber marginal probability $p_z$ into the four joint probabilities over
$(x_i, x_j) \in \{\mathrm{true}, \mathrm{false}\}^2$. -/
theorem fiberMarginalProb_eq_sum_four {ι : Type*} (ν : Measure (ι → Bool)) [IsFiniteMeasure ν]
    (J : Finset ι) (i j : ι) (z : J → Bool) :
    fiberMarginalProb ν J z =
      fiberJointProb ν J i j z true true + fiberJointProb ν J i j z true false +
        fiberJointProb ν J i j z false true + fiberJointProb ν J i j z false false := by
  let S : Bool × Bool → Set (ι → Bool) :=
    fun p ↦ {x | x i = p.1 ∧ x j = p.2 ∧ coordRestrict J x = z}
  have hunion : (⋃ p : Bool × Bool, S p) = {x | coordRestrict J x = z} := by
    ext x
    simp [S]
  have hdisj : Pairwise (Disjoint on S) := by
    rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ hne
    refine Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ hne ?_
    exact Prod.ext (hx₁.1.symm.trans hx₂.1) (hx₁.2.1.symm.trans hx₂.2.1)
  rw [fiberMarginalProb_def, ← hunion,
    measureReal_iUnion_fintype hdisj fun p ↦ measurableSet_fiberJoint J i j z p.1 p.2]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, S, ← fiberJointProb_def]
  ring

/-- **$\mathrm{MTP}_2$ $2 \times 2$ face inequality ($b_z c_z \le a_z d_z$).** Under any finite
log-supermodular measure $\nu$ on $\iota \to \mathrm{Bool}$, the joint fiber weights satisfy
`fiberJointProb ν J i j z true false * fiberJointProb ν J i j z false true ≤
fiberJointProb ν J i j z true true * fiberJointProb ν J i j z false false`. -/
theorem fiberJointProb_mul_le_of_isLogSupermodularMeasure {ι : Type*} [Finite ι]
    {ν : Measure (ι → Bool)} [IsFiniteMeasure ν]
    (hν : ProbabilityTheory.IsLogSupermodularMeasure ν)
    (J : Finset ι) (i j : ι) (z : J → Bool) :
    fiberJointProb ν J i j z true false * fiberJointProb ν J i j z false true ≤
      fiberJointProb ν J i j z true true * fiberJointProb ν J i j z false false := by
  classical
  let _ : Fintype (ι → Bool) := Fintype.ofFinite (ι → Bool)
  have hν_real := ProbabilityTheory.isLogSupermodularMeasure_iff_measureReal.mp hν
  let P (a b : Bool) (w : ι → Bool) : Prop := w i = a ∧ w j = b ∧ coordRestrict J w = z
  let f₁ : (ι → Bool) → ℝ := fun u ↦ if P true false u then ν.real {u} else 0
  let f₂ : (ι → Bool) → ℝ := fun v ↦ if P false true v then ν.real {v} else 0
  let f₃ : (ι → Bool) → ℝ := fun w ↦ if P false false w then ν.real {w} else 0
  let f₄ : (ι → Bool) → ℝ := fun w ↦ if P true true w then ν.real {w} else 0
  have hf₁ : 0 ≤ f₁ := fun u ↦ by dsimp [f₁]; split_ifs <;> positivity
  have hf₂ : 0 ≤ f₂ := fun v ↦ by dsimp [f₂]; split_ifs <;> positivity
  have hf₃_nn : ∀ w : ι → Bool, 0 ≤ f₃ w := fun w ↦ by dsimp [f₃]; split_ifs <;> positivity
  have hf₄_nn : ∀ w : ι → Bool, 0 ≤ f₄ w := fun w ↦ by dsimp [f₄]; split_ifs <;> positivity
  have hfour := four_functions_theorem_univ f₁ f₂ f₃ f₄ hf₁ hf₂ hf₃_nn hf₄_nn fun u v ↦ by
    by_cases hu : P true false u
    · by_cases hv : P false true v
      · have hinf : P false false (u ⊓ v) := by
          refine ⟨by simp [hu.1, hv.1], by simp [hu.2.1, hv.2.1], ?_⟩
          ext k
          have huk : u k.1 = z k := congrFun hu.2.2 k
          have hvk : v k.1 = z k := congrFun hv.2.2 k
          simp [coordRestrict_apply, Pi.inf_apply, huk, hvk]
        have hsup : P true true (u ⊔ v) := by
          refine ⟨by simp [hu.1, hv.1], by simp [hu.2.1, hv.2.1], ?_⟩
          ext k
          have huk : u k.1 = z k := congrFun hu.2.2 k
          have hvk : v k.1 = z k := congrFun hv.2.2 k
          simp [coordRestrict_apply, Pi.sup_apply, huk, hvk]
        simpa only [f₁, f₂, f₃, f₄, hu, hv, hinf, hsup, ↓reduceIte] using hν_real u v
      · simpa only [f₁, f₂, hu, hv, ↓reduceIte, mul_zero] using
          mul_nonneg (hf₃_nn (u ⊓ v)) (hf₄_nn (u ⊔ v))
    · simpa only [f₁, f₂, hu, ↓reduceIte, zero_mul] using
        mul_nonneg (hf₃_nn (u ⊓ v)) (hf₄_nn (u ⊔ v))
  rw [mul_comm (fiberJointProb ν J i j z true true)]
  simpa only [f₁, f₂, f₃, f₄, P, sum_ite_measureReal_singleton, ← fiberJointProb_def] using hfour

/-- Under any finite log-supermodular measure $\nu$ on $\iota \to \mathrm{Bool}$, every fiber
conditional covariance `fiberCondCovVal ν J i j z` is nonnegative. -/
theorem fiberCondCovVal_nonneg_of_isLogSupermodularMeasure {ι : Type*} [Finite ι]
    {ν : Measure (ι → Bool)} [IsFiniteMeasure ν]
    (hν : ProbabilityTheory.IsLogSupermodularMeasure ν)
    (J : Finset ι) (i j : ι) (z : J → Bool) :
    0 ≤ fiberCondCovVal ν J i j z := by
  rw [fiberCondCovVal_def]
  split_ifs with hp
  · exact le_rfl
  · have hmul := fiberJointProb_mul_le_of_isLogSupermodularMeasure hν J i j z
    have hp_sq : 0 ≤ (fiberMarginalProb ν J z)⁻¹ * (fiberMarginalProb ν J z)⁻¹ :=
      mul_nonneg (inv_nonneg.mpr (fiberMarginalProb_nonneg ν J z))
        (inv_nonneg.mpr (fiberMarginalProb_nonneg ν J z))
    have hscaled := mul_le_mul_of_nonneg_left hmul hp_sq
    linarith

private lemma condExpGiven_fintype_ae_eq {Ω γ : Type*} [m₀ : MeasurableSpace Ω]
    [mγ : MeasurableSpace γ] [Finite γ] [DiscreteMeasurableSpace γ]
    {μ : Measure Ω} [IsFiniteMeasure μ] {W : Ω → γ} (hW : Measurable W)
    {f : Ω → ℝ} (hf : Integrable f μ) :
    ProbabilityTheory.condExpGiven W f μ =ᵐ[μ]
      fun ω ↦ if μ.real (W ⁻¹' {W ω}) = 0 then 0
        else (μ.real (W ⁻¹' {W ω}))⁻¹ * ∫ ω' in W ⁻¹' {W ω}, f ω' ∂μ := by
  classical
  let _ : Fintype γ := Fintype.ofFinite γ
  rw [ProbabilityTheory.condExpGiven_def]
  let g : γ → ℝ := fun z ↦
    if μ.real (W ⁻¹' {z}) = 0 then 0 else (μ.real (W ⁻¹' {z}))⁻¹ * ∫ ω' in W ⁻¹' {z}, f ω' ∂μ
  have hg_meas : Measurable g := Measurable.of_discrete
  have hgW_int : Integrable (g ∘ W) μ := by
    refine MemLp.integrable (q := 1) le_rfl
      (MemLp.of_bound (hg_meas.comp hW).aestronglyMeasurable (∑ z : γ, |g z|)
        (Eventually.of_forall fun ω ↦ ?_))
    simpa only [Function.comp_apply, Real.norm_eq_abs] using
      Finset.single_le_sum (fun z _ ↦ abs_nonneg (g z)) (Finset.mem_univ (W ω))
  refine (ae_eq_condExp_of_forall_setIntegral_eq hW.comap_le hf
    (fun s _ _ ↦ hgW_int.integrableOn) (fun s hs _ ↦ ?_)
    (hg_meas.comp (comap_measurable W)).stronglyMeasurable.aestronglyMeasurable).symm
  obtain ⟨t, _, rfl⟩ := hs
  let T : Finset γ := Finset.univ.filter (· ∈ t)
  have hpre : W ⁻¹' t = ⋃ z ∈ T, W ⁻¹' {z} := by
    ext ω
    simp [T]
  have hdisj : Set.Pairwise (↑T) (Disjoint on fun z : γ ↦ W ⁻¹' {z}) := by
    intro z₁ _ z₂ _ hne
    exact Set.disjoint_left.mpr fun ω h₁ h₂ ↦ hne (h₁.symm.trans h₂)
  rw [hpre,
    integral_biUnion_finset T (fun z _ ↦ hW (measurableSet_singleton z)) hdisj
      (fun z _ ↦ hgW_int.integrableOn),
    integral_biUnion_finset T (fun z _ ↦ hW (measurableSet_singleton z)) hdisj
      (fun z _ ↦ hf.integrableOn)]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  have hcongr : ∫ ω in W ⁻¹' {z}, (g ∘ W) ω ∂μ = ∫ _ in W ⁻¹' {z}, g z ∂μ :=
    setIntegral_congr_fun (hW (measurableSet_singleton z)) fun _ hω ↦ congrArg g hω
  rw [hcongr, setIntegral_const, smul_eq_mul]
  by_cases hz : μ.real (W ⁻¹' {z}) = 0
  · simp only [g, hz, ↓reduceIte, mul_zero]
    have hnull : μ (W ⁻¹' {z}) = 0 :=
      (measureReal_eq_zero_iff (measure_ne_top μ _)).mp hz
    rw [Measure.restrict_eq_zero.mpr hnull, integral_zero_measure]
  · simp only [g, hz, ↓reduceIte, mul_inv_cancel_left₀ hz]

private lemma memLp_bitVal_coord {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {X : Ω → ι → Bool} (hX : Measurable X) (i : ι) :
    MemLp (fun ω ↦ bitVal (X ω i)) 2 μ := by
  refine MemLp.of_bound
    (measurable_bitVal.comp ((measurable_pi_apply i).comp hX)).aestronglyMeasurable 1
    (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (bitVal_nonneg _)]
  exact bitVal_le_one _

private lemma setIntegral_bitVal_mul_fiber {Ω ι : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (J : Finset ι) (i j : ι)
    {X : Ω → ι → Bool} (hX : Measurable X) (z : J → Bool) :
    (∫ ω in {ω | coordRestrict J (X ω) = z}, bitVal (X ω i) * bitVal (X ω j) ∂μ) =
      fiberJointProb (μ.map X) J i j z true true := by
  let A : Set Ω := {ω | X ω i = true ∧ X ω j = true}
  have hA : MeasurableSet A :=
    (((measurable_pi_apply i).comp hX) (measurableSet_singleton true)).inter
      (((measurable_pi_apply j).comp hX) (measurableSet_singleton true))
  have h_ind : (fun ω ↦ bitVal (X ω i) * bitVal (X ω j)) = A.indicator fun _ ↦ (1 : ℝ) := by
    ext ω
    by_cases hi : X ω i = true <;> by_cases hj : X ω j = true <;>
      simp [A, Bool.eq_false_iff.mpr, hi, hj]
  have hFA : {ω | coordRestrict J (X ω) = z} ∩ A =
      X ⁻¹' {x | x i = true ∧ x j = true ∧ coordRestrict J x = z} := by
    ext ω
    exact ⟨fun ⟨h₁, h₂, h₃⟩ ↦ ⟨h₂, h₃, h₁⟩, fun ⟨h₂, h₃, h₁⟩ ↦ ⟨h₁, h₂, h₃⟩⟩
  rw [h_ind, setIntegral_indicator hA, setIntegral_const, smul_eq_mul, mul_one, hFA,
    fiberJointProb_def, map_measureReal_apply hX (measurableSet_fiberJoint J i j z true true)]

private lemma setIntegral_bitVal_fiber_left {Ω ι : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] (J : Finset ι) (i j : ι)
    {X : Ω → ι → Bool} (hX : Measurable X) (z : J → Bool) :
    (∫ ω in {ω | coordRestrict J (X ω) = z}, bitVal (X ω i) ∂μ) =
      fiberJointProb (μ.map X) J i j z true true +
        fiberJointProb (μ.map X) J i j z true false := by
  let A : Set Ω := {ω | X ω i = true}
  have hA : MeasurableSet A := ((measurable_pi_apply i).comp hX) (measurableSet_singleton true)
  have h_ind : (fun ω ↦ bitVal (X ω i)) = A.indicator fun _ ↦ (1 : ℝ) := by
    ext ω
    cases hXi : X ω i <;> simp [A, hXi]
  have hpre : {ω | coordRestrict J (X ω) = z} ∩ A =
      X ⁻¹' ({x | x i = true ∧ x j = true ∧ coordRestrict J x = z} ∪
        {x | x i = true ∧ x j = false ∧ coordRestrict J x = z}) := by
    ext ω
    simp only [A, Set.mem_inter_iff, Set.mem_preimage, Set.mem_union, Set.mem_ofPred_eq]
    cases X ω j <;> simp <;> tauto
  have hdisj : Disjoint {x : ι → Bool | x i = true ∧ x j = true ∧ coordRestrict J x = z}
      {x : ι → Bool | x i = true ∧ x j = false ∧ coordRestrict J x = z} :=
    Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ by simp [hx₁.2.1] at hx₂
  rw [h_ind, setIntegral_indicator hA, setIntegral_const, smul_eq_mul, mul_one, hpre,
    ← map_measureReal_apply hX
      ((measurableSet_fiberJoint J i j z true true).union
        (measurableSet_fiberJoint J i j z true false)),
    measureReal_union₀ (measurableSet_fiberJoint J i j z true false).nullMeasurableSet
      hdisj.aedisjoint,
    ← fiberJointProb_def, ← fiberJointProb_def]

/-- **Discrete $2 \times 2$ fiber formula for conditional covariance.** Almost everywhere under `μ`,
`condCovCoords J i j X μ ω` equals `fiberCondCovVal (μ.map X) J i j (coordRestrict J (X ω))`. -/
theorem condCovCoords_ae_eq_fiberCondCovVal {Ω ι : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] (J : Finset ι) (i j : ι) {X : Ω → ι → Bool}
    (hX : Measurable X) :
    condCovCoords J i j X μ =ᵐ[μ]
      fun ω ↦ fiberCondCovVal (μ.map X) J i j (coordRestrict J (X ω)) := by
  let W : Ω → J → Bool := fun ω ↦ coordRestrict J (X ω)
  let U : Ω → ℝ := fun ω ↦ bitVal (X ω i)
  let V : Ω → ℝ := fun ω ↦ bitVal (X ω j)
  have hW : Measurable W := (measurable_coordRestrict J).comp hX
  have hU : MemLp U 2 μ := memLp_bitVal_coord hX i
  have hV : MemLp V 2 μ := memLp_bitVal_coord hX j
  rw [condCovCoords_def, ProbabilityTheory.condCovGiven_def]
  filter_upwards [ProbabilityTheory.condCov_ae_eq_condExp_mul_sub_mul_condExp hW.comap_le hU hV,
    condExpGiven_fintype_ae_eq hW (hU.integrable_mul hV),
    condExpGiven_fintype_ae_eq hW (hU.integrable one_le_two),
    condExpGiven_fintype_ae_eq hW (hV.integrable one_le_two)] with ω hcov hUV hU_ce hV_ce
  rw [← ProbabilityTheory.condExpGiven_def W (U * V) μ,
    ← ProbabilityTheory.condExpGiven_def W U μ,
    ← ProbabilityTheory.condExpGiven_def W V μ] at hcov
  simp only [Pi.sub_apply, Pi.mul_apply] at hcov
  rw [hcov, hUV, hU_ce, hV_ce]
  change (if μ.real (W ⁻¹' {coordRestrict J (X ω)}) = 0 then 0
      else (μ.real (W ⁻¹' {coordRestrict J (X ω)}))⁻¹ *
        ∫ ω' in W ⁻¹' {coordRestrict J (X ω)}, (U * V) ω' ∂μ) -
    (if μ.real (W ⁻¹' {coordRestrict J (X ω)}) = 0 then 0
      else (μ.real (W ⁻¹' {coordRestrict J (X ω)}))⁻¹ *
        ∫ ω' in W ⁻¹' {coordRestrict J (X ω)}, U ω' ∂μ) *
      (if μ.real (W ⁻¹' {coordRestrict J (X ω)}) = 0 then 0
        else (μ.real (W ⁻¹' {coordRestrict J (X ω)}))⁻¹ *
          ∫ ω' in W ⁻¹' {coordRestrict J (X ω)}, V ω' ∂μ) =
    fiberCondCovVal (μ.map X) J i j (coordRestrict J (X ω))
  set z : J → Bool := coordRestrict J (X ω)
  have hmarg : μ.real (W ⁻¹' {z}) = fiberMarginalProb (μ.map X) J z := by
    rw [fiberMarginalProb_def, map_measureReal_apply hX (measurableSet_fiberMarginal J z)]
    rfl
  have hint_UV : (∫ ω' in W ⁻¹' {z}, (U * V) ω' ∂μ) =
      fiberJointProb (μ.map X) J i j z true true :=
    setIntegral_bitVal_mul_fiber J i j hX z
  have hint_U : (∫ ω' in W ⁻¹' {z}, U ω' ∂μ) =
      fiberJointProb (μ.map X) J i j z true true +
        fiberJointProb (μ.map X) J i j z true false :=
    setIntegral_bitVal_fiber_left J i j hX z
  have hint_V : (∫ ω' in W ⁻¹' {z}, V ω' ∂μ) =
      fiberJointProb (μ.map X) J i j z true true +
        fiberJointProb (μ.map X) J i j z false true :=
    (setIntegral_bitVal_fiber_left J j i hX z).trans <| by
      congr 1 <;> exact congrArg (μ.map X).real (by ext x; simp [and_left_comm])
  rw [hmarg, hint_UV, hint_U, hint_V, fiberCondCovVal_def]
  by_cases hp : fiberMarginalProb (μ.map X) J z = 0
  · simp [hp]
  · simp only [hp, ↓reduceIte]
    have hsum := fiberMarginalProb_eq_sum_four (μ.map X) J i j z
    have hone : (fiberMarginalProb (μ.map X) J z)⁻¹ *
        (fiberJointProb (μ.map X) J i j z true true +
          fiberJointProb (μ.map X) J i j z true false +
          fiberJointProb (μ.map X) J i j z false true +
          fiberJointProb (μ.map X) J i j z false false) = 1 := by
      rw [← hsum, inv_mul_cancel₀ hp]
    calc (fiberMarginalProb (μ.map X) J z)⁻¹ * fiberJointProb (μ.map X) J i j z true true -
          (fiberMarginalProb (μ.map X) J z)⁻¹ *
            (fiberJointProb (μ.map X) J i j z true true +
              fiberJointProb (μ.map X) J i j z true false) *
            ((fiberMarginalProb (μ.map X) J z)⁻¹ *
              (fiberJointProb (μ.map X) J i j z true true +
                fiberJointProb (μ.map X) J i j z false true))
        = ((fiberMarginalProb (μ.map X) J z)⁻¹ * fiberJointProb (μ.map X) J i j z true true) *
            ((fiberMarginalProb (μ.map X) J z)⁻¹ *
              (fiberJointProb (μ.map X) J i j z true true +
                fiberJointProb (μ.map X) J i j z true false +
                fiberJointProb (μ.map X) J i j z false true +
                fiberJointProb (μ.map X) J i j z false false)) -
          (fiberMarginalProb (μ.map X) J z)⁻¹ *
            (fiberJointProb (μ.map X) J i j z true true +
              fiberJointProb (μ.map X) J i j z true false) *
            ((fiberMarginalProb (μ.map X) J z)⁻¹ *
              (fiberJointProb (μ.map X) J i j z true true +
                fiberJointProb (μ.map X) J i j z false true)) := by rw [hone, mul_one]
      _ = (fiberMarginalProb (μ.map X) J z)⁻¹ * fiberJointProb (μ.map X) J i j z true true *
            ((fiberMarginalProb (μ.map X) J z)⁻¹ * fiberJointProb (μ.map X) J i j z false false) -
          (fiberMarginalProb (μ.map X) J z)⁻¹ * fiberJointProb (μ.map X) J i j z true false *
            ((fiberMarginalProb (μ.map X) J z)⁻¹ *
              fiberJointProb (μ.map X) J i j z false true) := by ring

/-- Under an $\mathrm{MTP}_2$ law, conditional covariances given any subset of coordinates $X_J$ are
almost everywhere nonnegative. -/
theorem HasMtp2Law.condCovCoords_nonneg_ae {Ω ι : Type*} [MeasurableSpace Ω] [Finite ι]
    {μ : Measure Ω} [IsFiniteMeasure μ] {X : Ω → ι → Bool}
    (h : HasMtp2Law X μ) (hX : Measurable X) (J : Finset ι) (i j : ι) :
    0 ≤ᵐ[μ] condCovCoords J i j X μ := by
  filter_upwards [condCovCoords_ae_eq_fiberCondCovVal J i j hX] with ω hω
  rw [Pi.zero_apply, hω]
  exact fiberCondCovVal_nonneg_of_isLogSupermodularMeasure (hasMtp2Law_iff.mp h) J i j _

/-- Explicit finite-sum expansion of `avgAbsCondCovGiven` over all conditioning configurations
`z : J → Bool`. -/
theorem avgAbsCondCovGiven_eq_sum_fiberCondCovVal {Ω ι : Type*} [MeasurableSpace Ω]
    [DecidableEq ι] {μ : Measure Ω} [IsFiniteMeasure μ] (J : Finset ι) (i j : ι)
    {X : Ω → ι → Bool} (hX : Measurable X) :
    avgAbsCondCovGiven J i j X μ =
      ∑ z : J → Bool, fiberMarginalProb (μ.map X) J z * |fiberCondCovVal (μ.map X) J i j z| := by
  let W : Ω → J → Bool := fun ω ↦ coordRestrict J (X ω)
  have hW : Measurable W := (measurable_coordRestrict J).comp hX
  rw [avgAbsCondCovGiven_def,
    integral_congr_ae
      ((condCovCoords_ae_eq_fiberCondCovVal J i j hX).mono fun _ hω ↦ congrArg abs hω)]
  have hmap := integral_map (μ := μ) hW.aemeasurable
    (Measurable.of_discrete (f := fun z ↦ |fiberCondCovVal (μ.map X) J i j z|)).aestronglyMeasurable
  rw [← hmap, integral_fintype Integrable.of_finite]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [smul_eq_mul, map_measureReal_apply hW (measurableSet_singleton z),
    fiberMarginalProb_def, map_measureReal_apply hX (measurableSet_fiberMarginal J z)]
  rfl

/-! ### 5. Law Invariance, Coordinate-Embedding Invariance, and Coordinate-Flip Invariance -/

/-- `avgAbsCondCovGiven J i j X μ` depends on `(X, μ)` solely through the pushforward law
`μ.map X`. -/
theorem avgAbsCondCovGiven_eq_map {Ω ι : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] (J : Finset ι) (i j : ι) {X : Ω → ι → Bool}
    (hX : Measurable X) :
    avgAbsCondCovGiven J i j X μ = avgAbsCondCovGiven J i j id (μ.map X) := by
  classical
  rw [avgAbsCondCovGiven_eq_sum_fiberCondCovVal J i j hX,
    avgAbsCondCovGiven_eq_sum_fiberCondCovVal J i j measurable_id, Measure.map_id]

/-- `fullCondCovMatrix X μ` depends on `(X, μ)` solely through the pushforward law `μ.map X`. -/
theorem fullCondCovMatrix_eq_map {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {μ : Measure Ω} [IsFiniteMeasure μ] {X : Ω → Fin n → Bool} (hX : Measurable X) :
    fullCondCovMatrix X μ = fullCondCovMatrix id (μ.map X) := by
  ext i j
  by_cases hij : i = j <;> simp [fullCondCovMatrix_def, hij, avgAbsCondCovGiven_eq_map _ _ _ hX]

/-- Reindexing invariance of `avgAbsCondCovGiven` along any coordinate injection `f : κ ↪ ι`. -/
theorem avgAbsCondCovGiven_comp_embedding {Ω κ ι : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] (J : Finset κ) (i j : κ) {X : Ω → ι → Bool}
    (hX : Measurable X) (f : κ ↪ ι) :
    avgAbsCondCovGiven J i j (fun ω k ↦ X ω (f k)) μ =
      avgAbsCondCovGiven (J.map f) (f i) (f j) X μ := by
  classical
  let Y : Ω → κ → Bool := fun ω k ↦ X ω (f k)
  have hY : Measurable Y := Measurable.of_eval fun k ↦ (measurable_pi_apply (f k)).comp hX
  rw [avgAbsCondCovGiven_eq_sum_fiberCondCovVal J i j hY,
    avgAbsCondCovGiven_eq_sum_fiberCondCovVal (J.map f) (f i) (f j) hX]
  let eJ : J ≃ J.map f :=
    Equiv.ofBijective (fun k : J ↦ ⟨f k.1, Finset.mem_map_of_mem f k.2⟩)
      ⟨fun k₁ k₂ heq ↦ Subtype.ext (f.injective (Subtype.mk.inj heq)), fun m ↦ by
        obtain ⟨k, hk, hfk⟩ := Finset.mem_map.mp m.2
        exact ⟨⟨k, hk⟩, Subtype.ext hfk⟩⟩
  let Φ : (J.map f → Bool) ≃ (J → Bool) :=
    { toFun := fun z' k ↦ z' (eJ k)
      invFun := fun z m ↦ z (eJ.symm m)
      left_inv := fun z' ↦ by ext m; simp
      right_inv := fun z ↦ by ext k; simp }
  rw [← Equiv.sum_comp Φ]
  refine Finset.sum_congr rfl fun z' _ ↦ ?_
  have h_res : ∀ ω : Ω, (coordRestrict J (Y ω) = Φ z') ↔
      coordRestrict (J.map f) (X ω) = z' := fun ω ↦ by
    simp only [funext_iff, coordRestrict_apply, Y, Φ, Equiv.coe_fn_mk]
    refine ⟨fun h m ↦ ?_, fun h k ↦ h (eJ k)⟩
    have hm_val : f (eJ.symm m).1 = m.1 := congrArg Subtype.val (eJ.apply_symm_apply m)
    have h_app := h (eJ.symm m)
    rwa [hm_val, eJ.apply_symm_apply m] at h_app
  have hmarg : fiberMarginalProb (μ.map Y) J (Φ z') =
      fiberMarginalProb (μ.map X) (J.map f) z' := by
    rw [fiberMarginalProb_def, fiberMarginalProb_def,
      map_measureReal_apply hY (measurableSet_fiberMarginal J (Φ z')),
      map_measureReal_apply hX (measurableSet_fiberMarginal (J.map f) z')]
    exact congrArg μ.real (Set.ext h_res)
  have hjoint : ∀ a b : Bool,
      fiberJointProb (μ.map Y) J i j (Φ z') a b =
        fiberJointProb (μ.map X) (J.map f) (f i) (f j) z' a b := fun a b ↦ by
    rw [fiberJointProb_def, fiberJointProb_def,
      map_measureReal_apply hY (measurableSet_fiberJoint J i j (Φ z') a b),
      map_measureReal_apply hX (measurableSet_fiberJoint (J.map f) (f i) (f j) z' a b)]
    refine congrArg μ.real (Set.ext fun ω ↦ ?_)
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Y, h_res ω]
  have hcov : fiberCondCovVal (μ.map Y) J i j (Φ z') =
      fiberCondCovVal (μ.map X) (J.map f) (f i) (f j) z' := by
    simp only [fiberCondCovVal_def, hmarg, hjoint]
  rw [hmarg, hcov]

private lemma comap_coordRestrict_coordFlip {Ω ι : Type*} (J : Finset ι)
    (ε : ι → Bool) (X : Ω → ι → Bool) :
    MeasurableSpace.comap (fun ω ↦ coordRestrict J (coordFlip ε (X ω))) inferInstance =
      MeasurableSpace.comap (fun ω ↦ coordRestrict J (X ω)) inferInstance := by
  let ψ : (J → Bool) → (J → Bool) := coordFlip (coordRestrict J ε)
  have h_eq : (fun ω ↦ coordRestrict J (coordFlip ε (X ω))) =
      ψ ∘ fun ω ↦ coordRestrict J (X ω) := by
    ext ω k
    rfl
  rw [h_eq, ← MeasurableSpace.comap_comp]
  have hψ : MeasurableSpace.comap ψ inferInstance =
      (inferInstance : MeasurableSpace (J → Bool)) := by
    refine le_antisymm (measurable_coordFlip _).comap_le fun s hs ↦ ?_
    refine ⟨ψ ⁻¹' s, measurable_coordFlip _ hs, ?_⟩
    ext z
    simp [ψ, coordFlip_coordFlip]
  rw [hψ]

private lemma condCov_one_sub_left {Ω : Type*} {m₀ m : MeasurableSpace Ω}
    (hm : m ≤ m₀) {μ : Measure[m₀] Ω} [IsFiniteMeasure μ] {U V : Ω → ℝ}
    (hU : MemLp U 2 μ) (hV : MemLp V 2 μ) :
    ProbabilityTheory.condCov m (fun ω ↦ 1 - U ω) V μ =ᵐ[μ]
      -ProbabilityTheory.condCov m U V μ := by
  have hsub : (fun ω ↦ 1 - U ω) = (fun _ ↦ (1 : ℝ)) - U := rfl
  have h0 : ProbabilityTheory.condCov m (fun _ : Ω ↦ (1 : ℝ)) V μ = 0 :=
    ProbabilityTheory.condCov_const_left hm 1 V
  rw [hsub]
  filter_upwards [ProbabilityTheory.condCov_sub_left (m := m) (memLp_const (1 : ℝ)) hU hV] with ω hω
  simp only [Pi.sub_apply, Pi.neg_apply] at hω ⊢
  rw [hω, h0, Pi.zero_apply, zero_sub]

private lemma condCov_one_sub_right {Ω : Type*} {m₀ m : MeasurableSpace Ω}
    (hm : m ≤ m₀) {μ : Measure[m₀] Ω} [IsFiniteMeasure μ] {U V : Ω → ℝ}
    (hU : MemLp U 2 μ) (hV : MemLp V 2 μ) :
    ProbabilityTheory.condCov m U (fun ω ↦ 1 - V ω) μ =ᵐ[μ]
      -ProbabilityTheory.condCov m U V μ := by
  rw [ProbabilityTheory.condCov_comm m U (fun ω ↦ 1 - V ω), ProbabilityTheory.condCov_comm m U V]
  exact condCov_one_sub_left hm hV hU

/-- **Pointwise a.e. coordinate-flip invariance of $|\mathrm{Cov}(X_i, X_j \mid X_J)|$.** Flipping
any subset of coordinates changes the signs of the corresponding conditional covariances without
changing their absolute values. -/
theorem abs_condCovCoords_coordFlip_ae_eq {Ω ι : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] (J : Finset ι) (i j : ι) (ε : ι → Bool)
    {X : Ω → ι → Bool} (hX : Measurable X) :
    (fun ω ↦ |condCovCoords J i j (fun ω' ↦ coordFlip ε (X ω')) μ ω|) =ᵐ[μ]
      fun ω ↦ |condCovCoords J i j X μ ω| := by
  have hm :
      MeasurableSpace.comap (fun ω ↦ coordRestrict J (X ω)) inferInstance ≤ ‹MeasurableSpace Ω› :=
    ((measurable_coordRestrict J).comp hX).comap_le
  let U : Ω → ℝ := fun ω ↦ bitVal (X ω i)
  let V : Ω → ℝ := fun ω ↦ bitVal (X ω j)
  have hU : MemLp U 2 μ := memLp_bitVal_coord hX i
  have hV : MemLp V 2 μ := memLp_bitVal_coord hX j
  simp only [condCovCoords_def, ProbabilityTheory.condCovGiven_def,
    comap_coordRestrict_coordFlip J ε X]
  cases hεi : ε i <;> cases hεj : ε j
  · simp only [bitVal_coordFlip_of_false _ hεi, bitVal_coordFlip_of_false _ hεj]
    exact EventuallyEq.rfl
  · simp only [bitVal_coordFlip_of_false _ hεi, bitVal_coordFlip_of_true _ hεj]
    filter_upwards [condCov_one_sub_right hm hU hV] with ω hω
    simp only [Pi.neg_apply] at hω
    rw [hω, abs_neg]
  · simp only [bitVal_coordFlip_of_true _ hεi, bitVal_coordFlip_of_false _ hεj]
    filter_upwards [condCov_one_sub_left hm hU hV] with ω hω
    simp only [Pi.neg_apply] at hω
    rw [hω, abs_neg]
  · simp only [bitVal_coordFlip_of_true _ hεi, bitVal_coordFlip_of_true _ hεj]
    have h1V : MemLp (fun ω ↦ 1 - V ω) 2 μ := (memLp_const (1 : ℝ)).sub hV
    filter_upwards [condCov_one_sub_left hm hU h1V, condCov_one_sub_right hm hU hV] with ω h₁ h₂
    simp only [Pi.neg_apply] at h₁ h₂
    rw [h₁, h₂, neg_neg]

/-- **Coordinate-flip invariance of `avgAbsCondCovGiven`.** Flipping any subset of coordinates
preserves the expected absolute conditional covariance. -/
theorem avgAbsCondCovGiven_coordFlip {Ω ι : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] (J : Finset ι) (i j : ι) (ε : ι → Bool)
    {X : Ω → ι → Bool} (hX : Measurable X) :
    avgAbsCondCovGiven J i j (fun ω ↦ coordFlip ε (X ω)) μ =
      avgAbsCondCovGiven J i j X μ := by
  rw [avgAbsCondCovGiven_def, avgAbsCondCovGiven_def]
  exact integral_congr_ae (abs_condCovCoords_coordFlip_ae_eq J i j ε hX)

/-- **Coordinate-flip invariance of `fullCondCovMatrix` ($C(Y) = C(X)$).** -/
theorem fullCondCovMatrix_coordFlip {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {μ : Measure Ω} [IsFiniteMeasure μ] (ε : Fin n → Bool)
    {X : Ω → Fin n → Bool} (hX : Measurable X) :
    fullCondCovMatrix (fun ω ↦ coordFlip ε (X ω)) μ = fullCondCovMatrix X μ := by
  ext i j
  by_cases hij : i = j <;>
    simp [fullCondCovMatrix_def, hij, avgAbsCondCovGiven_coordFlip _ _ _ ε hX]

end DiscreteFibers

end Papers.arxiv_2609_10474
