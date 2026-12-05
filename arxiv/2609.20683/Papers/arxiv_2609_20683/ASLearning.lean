module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Ali Khan, Arthur Paul Pedersen, Maxwell
   B. Stinchcombe, "Almost-Uniform Bayesian Convergence to the Truth Is Not Characterized by
   Countable Additivity on Conditional Hitting Times", arXiv:2609.20683,
   https://arxiv.org/abs/2609.20683. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_20683.Construction
public import Papers.arxiv_2609_20683.Necessity
public import Papers.arxiv_2609_20683.Ultrafilter

import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Almost-Sure Learning Does Not Characterize Countable Additivity

Formalizes the conjecture equating countable additivity with almost-sure Bayesian convergence to
the truth on Cantor space `ℕ → Bool`, its countably additive forward direction, and the elementary
merely finitely additive counterexample whose finite-data conditional probabilities match those of
a countably additive companion measure exactly, under standard Lean axioms.

## Main declarations

- `ASLearningIffCountablyAdditiveConjecture`, `asLearningIffCountablyAdditiveConjecture_iff`,
  `convergesAlmostSurely_of_isCountablyAdditive`: the conjecture and its countably additive forward
  direction.
- `asCounterexampleMu`, `asCounterexampleP`, `asCounterexampleR`, `ultrafilterCharge_eq_ulimit`,
  `hasPositiveCylinders_asCounterexampleP`, `not_isCountablyAdditive_asCounterexampleP`,
  `isMerelyFinitelyAdditive_asCounterexampleP`, `asCounterexampleP_cond_wordCylinder_eq_companion`,
  `posterior_asCounterexampleP_eq_companion`: the elementary counterexample and finite-data
  companion identities.
- `convergesAlmostSurely_asCounterexampleP`, `exists_null_tendsto_posterior_asCounterexampleP`,
  `exists_merelyFinitelyAdditive_convergesAlmostSurely`,
  `not_asLearningIffCountablyAdditiveConjecture`: almost-sure convergence and refutation of the
  conjecture.

## Source correspondence

Corresponds to Section 8 (, Subsections 8.1–8.3) of `arXiv:2609.20683`
(`main.tex`), using 0-based `k : ℕ` for the paper's `k + 1 ≥ 1`:
- : `ASLearningIffCountablyAdditiveConjecture`,
  `convergesAlmostSurely_of_isCountablyAdditive`.
- `\eqref{eq:app-mu}`–`\eqref{eq:app-posterior-identity}`: `asCounterexampleMu`,
  `asCounterexampleP`, `asCounterexampleR`, `ultrafilterCharge_eq_ulimit`,
  `hasPositiveCylinders_asCounterexampleP`,
  `asCounterexampleP_distinguishedSet`, `asCounterexampleP_singleton_distinguishedPath`,
  `hasSum_asCounterexampleP_singleton_distinguishedPath`,
  `not_isCountablyAdditive_asCounterexampleP`, `asCounterexampleP_eq_companion_of_isClopen`,
  `asCounterexampleP_inter_isClopen_eq_companion`,
  `asCounterexampleP_cond_wordCylinder_eq_companion`, `posterior_asCounterexampleP_eq_companion`.
- : `convergesAlmostSurely_asCounterexampleP`,
  `exists_null_tendsto_posterior_asCounterexampleP`,
  `exists_merelyFinitelyAdditive_convergesAlmostSurely`,
  `not_asLearningIffCountablyAdditiveConjecture`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set Topology
open PaperLib.MeasureTheory (BoundedCharge)
open scoped ENNReal Function symmDiff

namespace Papers.arxiv_2609_20683

/-! ### 1. The conjecture and the classical forward direction -/

section Conjecture

/-- The conjecture that a finitely additive probability function on Cantor space with positive
cylinders is countably additive if and only if its posteriors converge almost surely to the truth
for every Borel event. -/
def ASLearningIffCountablyAdditiveConjecture : Prop :=
  ∀ P : BoundedCharge (ℕ → Bool),
    IsProbabilityCharge P → HasPositiveCylinders P →
      (P.IsCountablyAdditive ↔ ConvergesAlmostSurely P)

/-- Unfolding lemma for `ASLearningIffCountablyAdditiveConjecture`. -/
theorem asLearningIffCountablyAdditiveConjecture_iff :
    ASLearningIffCountablyAdditiveConjecture ↔
      ∀ P : BoundedCharge (ℕ → Bool),
        IsProbabilityCharge P → HasPositiveCylinders P →
          (P.IsCountablyAdditive ↔ ConvergesAlmostSurely P) := Iff.rfl

/-- Classical forward direction: every countably additive probability charge on Cantor space with
positive cylinders converges almost surely to the truth for every Borel event. -/
theorem convergesAlmostSurely_of_isCountablyAdditive {P : BoundedCharge (ℕ → Bool)}
    (hP : IsProbabilityCharge P) (hpos : HasPositiveCylinders P)
    (hca : P.IsCountablyAdditive) : ConvergesAlmostSurely P := by
  have hP0 : 0 ≤ P := (isProbabilityCharge_iff.1 hP).1
  have hPuniv : P Set.univ = 1 := (isProbabilityCharge_iff.1 hP).2
  let μ : Measure (ℕ → Bool) := P.toMeasure hP0 hca
  have hμ_prob : IsProbabilityMeasure μ :=
    ⟨by rw [BoundedCharge.toMeasure_apply P hP0 hca MeasurableSet.univ, hPuniv,
      ENNReal.ofReal_one]⟩
  have hμ_pos : ∀ (ω : ℕ → Bool) (n : ℕ), 0 < μ (PiNat.cylinder ω n) := fun ω n ↦ by
    rw [BoundedCharge.toMeasure_apply P hP0 hca (measurableSet_cylinder ω n)]
    exact ENNReal.ofReal_pos.2 (hasPositiveCylinders_iff.1 hpos ω n)
  intro A hA
  rw [convergesAlmostSurelyFor_iff_exists_null hP hA]
  have hpost : ∀ (n : ℕ) (ω : ℕ → Bool),
      posterior P A n ω = μ.real (A ∩ PiNat.cylinder ω n) / μ.real (PiNat.cylinder ω n) :=
    fun n ω ↦ by rw [← BoundedCharge.ofMeasure_toMeasure P hP0 hca, posterior_ofMeasure μ hA n ω]
  have hae : ∀ᵐ ω ∂μ, ω ∈ convergenceSet P A := by
    filter_upwards [tendsto_ae_measure_posterior μ hμ_pos hA] with ω hω
    exact mem_convergenceSet_iff.2 (by simpa only [hpost] using hω)
  have hS : MeasurableSet (convergenceSet P A) := measurableSet_convergenceSet P hA
  refine ⟨(convergenceSet P A)ᶜ, hS.compl, ?_, fun ω hω ↦ mem_convergenceSet_iff.1 (not_not.1 hω)⟩
  have hcompl : μ (convergenceSet P A)ᶜ = 0 := ae_iff.1 hae
  rw [← BoundedCharge.toMeasure_real_apply P hP0 hca hS.compl, measureReal_def, hcompl,
    ENNReal.toReal_zero]

end Conjecture

/-! ### 2. The elementary counterexample -/

section ElementaryCounterexample

private theorem half_mem_Ioo : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by
  constructor <;> norm_num

private theorem dirac_eq_ofReal_indicator (x : ℕ → Bool) {A : Set (ℕ → Bool)}
    (hA : MeasurableSet A) :
    Measure.dirac x A = ENNReal.ofReal (A.indicator (1 : (ℕ → Bool) → ℝ) x) := by
  rw [Measure.dirac_apply' _ hA]; by_cases h : x ∈ A <;> simp [h]

private theorem sum_dirac_distinguishedPath_univ :
    Measure.sum (fun k : ℕ ↦
      ENNReal.ofReal (shellWeight k) • Measure.dirac (distinguishedPath k)) Set.univ = 1 := by
  rw [Measure.sum_apply _ MeasurableSet.univ]
  simp only [smul_apply, smul_eq_mul, measure_univ, mul_one]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ (shellWeight_pos k).le)
    hasSum_shellWeight.summable, hasSum_shellWeight.tsum_eq, ENNReal.ofReal_one]

/-- The countably additive Borel probability measure
`(1 / 2) Q + (1 / 2) ∑_k 2^{-(k+1)} δ_{d_k}` combining the fair-coin measure with atoms along
the distinguished paths. -/
noncomputable def asCounterexampleMu : Measure (ℕ → Bool) :=
  (2 : ℝ≥0∞)⁻¹ • MeasureTheory.fairCoinMeasure +
    (2 : ℝ≥0∞)⁻¹ • Measure.sum (fun k : ℕ ↦
      ENNReal.ofReal (shellWeight k) • Measure.dirac (distinguishedPath k))

/-- Definitional expansion of `asCounterexampleMu`. -/
theorem asCounterexampleMu_def :
    asCounterexampleMu =
      (2 : ℝ≥0∞)⁻¹ • MeasureTheory.fairCoinMeasure +
        (2 : ℝ≥0∞)⁻¹ • Measure.sum (fun k : ℕ ↦
          ENNReal.ofReal (shellWeight k) • Measure.dirac (distinguishedPath k)) := by rfl

/-- `asCounterexampleMu` is a Borel probability measure on Cantor space. -/
instance instIsProbabilityMeasureAsCounterexampleMu :
    IsProbabilityMeasure asCounterexampleMu := by
  refine ⟨?_⟩
  rw [asCounterexampleMu_def, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    measure_univ, mul_one, sum_dirac_distinguishedPath_univ, mul_one, ENNReal.inv_two_add_inv_two]

/-- Real-valued evaluation formula for `asCounterexampleMu` on a Borel set. -/
theorem asCounterexampleMu_apply_real {A : Set (ℕ → Bool)} (hA : MeasurableSet A) :
    asCounterexampleMu.real A =
      (1 / 2 : ℝ) * MeasureTheory.fairCoinMeasure.real A +
        (1 / 2 : ℝ) * ∑' k : ℕ,
          shellWeight k * A.indicator (1 : (ℕ → Bool) → ℝ) (distinguishedPath k) := by
  let f : ℕ → ℝ := fun k ↦
    shellWeight k * A.indicator (1 : (ℕ → Bool) → ℝ) (distinguishedPath k)
  have hf0 : ∀ k, 0 ≤ f k := fun k ↦ mul_nonneg (shellWeight_pos k).le
    (by by_cases h : distinguishedPath k ∈ A <;> simp [h])
  have hsum : Summable f := hasSum_shellWeight.summable.of_nonneg_of_le hf0 fun k ↦ by
    have hle : A.indicator (1 : (ℕ → Bool) → ℝ) (distinguishedPath k) ≤ 1 := by
      by_cases h : distinguishedPath k ∈ A <;> simp [h]
    simpa [f] using mul_le_mul_of_nonneg_left hle (shellWeight_pos k).le
  have hterm : ∀ k : ℕ,
      (ENNReal.ofReal (shellWeight k) • Measure.dirac (distinguishedPath k)) A =
        ENNReal.ofReal (f k) := fun k ↦ by
    rw [smul_apply, smul_eq_mul, dirac_eq_ofReal_indicator _ hA,
      ← ENNReal.ofReal_mul (shellWeight_pos k).le]
  have hhalf : (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 2 : ℝ) := by
    rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
  have hQ_eq : MeasureTheory.fairCoinMeasure A =
      ENNReal.ofReal (MeasureTheory.fairCoinMeasure.real A) := by
    rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have h1 : 0 ≤ (1 / 2 : ℝ) * MeasureTheory.fairCoinMeasure.real A :=
    mul_nonneg (by norm_num) measureReal_nonneg
  have h2 : 0 ≤ (1 / 2 : ℝ) * ∑' k : ℕ, f k := mul_nonneg (by norm_num) (tsum_nonneg hf0)
  rw [measureReal_def, asCounterexampleMu_def, add_apply, smul_apply, smul_apply, smul_eq_mul,
    smul_eq_mul, Measure.sum_apply _ hA]
  simp_rw [hterm]
  rw [← ENNReal.ofReal_tsum_of_nonneg hf0 hsum, hhalf, hQ_eq,
    ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_add h1 h2, ENNReal.toReal_ofReal (add_nonneg h1 h2)]

private theorem half_fairCoinMeasure_le_asCounterexampleMu {A : Set (ℕ → Bool)}
    (hA : MeasurableSet A) :
    (1 / 2 : ℝ) * MeasureTheory.fairCoinMeasure.real A ≤ asCounterexampleMu.real A := by
  rw [asCounterexampleMu_apply_real hA]
  have hsum_nn : 0 ≤ ∑' k : ℕ,
      shellWeight k * A.indicator (1 : (ℕ → Bool) → ℝ) (distinguishedPath k) :=
    tsum_nonneg fun k ↦ mul_nonneg (shellWeight_pos k).le
      (by by_cases h : distinguishedPath k ∈ A <;> simp [h])
  linarith

/-- `asCounterexampleMu` assigns measure `0` to `{limitPath}`. -/
theorem asCounterexampleMu_singleton_limitPath : asCounterexampleMu {limitPath} = 0 := by
  have hreal : asCounterexampleMu.real {limitPath} = 0 := by
    rw [asCounterexampleMu_apply_real (measurableSet_singleton limitPath), measureReal_def,
      measure_singleton, ENNReal.toReal_zero, mul_zero, zero_add]
    have hzero : (fun k : ℕ ↦ shellWeight k *
        ({limitPath} : Set (ℕ → Bool)).indicator (1 : (ℕ → Bool) → ℝ) (distinguishedPath k)) =
        fun _ ↦ 0 := funext fun k ↦ by simp [distinguishedPath_ne_limitPath k]
    rw [hzero, tsum_zero, mul_zero]
  exact ((ENNReal.toReal_eq_zero_iff _).1 hreal).resolve_right (measure_ne_top _ _)

/-- `asCounterexampleMu` places an atom of mass `2^(-(k+2))` at `distinguishedPath k`. -/
theorem asCounterexampleMu_singleton_distinguishedPath (k : ℕ) :
    asCounterexampleMu.real {distinguishedPath k} = (2 : ℝ)⁻¹ ^ (k + 2) := by
  rw [asCounterexampleMu_apply_real (measurableSet_singleton (distinguishedPath k)),
    measureReal_def, measure_singleton, ENNReal.toReal_zero, mul_zero, zero_add, tsum_eq_single k]
  · simp only [mem_singleton_iff, indicator_of_mem, Pi.one_apply, mul_one, shellWeight_def k]
    rw [pow_succ']; ring
  · intro j hjk
    simp [show distinguishedPath j ≠ distinguishedPath k from
      fun h ↦ hjk (distinguishedPath_injective h)]

/-- `asCounterexampleMu` assigns mass `1 / 2` to `distinguishedSet`. -/
theorem asCounterexampleMu_distinguishedSet :
    asCounterexampleMu.real distinguishedSet = 1 / 2 := by
  have hD_count : distinguishedSet.Countable := by
    rw [show distinguishedSet = Set.range distinguishedPath by
      ext ω; simp [mem_distinguishedSet_iff]]
    exact Set.countable_range distinguishedPath
  have hQ_zero : MeasureTheory.fairCoinMeasure distinguishedSet = 0 := by
    rw [← Set.biUnion_of_singleton distinguishedSet]
    exact (measure_biUnion_null_iff hD_count).2 fun ω _ ↦ measure_singleton ω
  rw [asCounterexampleMu_apply_real measurableSet_distinguishedSet, measureReal_def, hQ_zero,
    ENNReal.toReal_zero, mul_zero, zero_add]
  have hterm : (fun k : ℕ ↦ shellWeight k *
      distinguishedSet.indicator (1 : (ℕ → Bool) → ℝ) (distinguishedPath k)) = shellWeight :=
    funext fun k ↦ by simp [show distinguishedPath k ∈ distinguishedSet from
      mem_distinguishedSet_iff.2 ⟨k, rfl⟩]
  rw [hterm, hasSum_shellWeight.tsum_eq, mul_one]

/-- The merely finitely additive probability charge `(1 / 2) u_U + (1 / 2) μ` on Cantor space
associated with an ultrafilter `U` on `ℕ`. -/
noncomputable def asCounterexampleP (U : Ultrafilter ℕ) : BoundedCharge (ℕ → Bool) :=
  mixedCharge U asCounterexampleMu (1 / 2)

/-- Definitional expansion of `asCounterexampleP`. -/
theorem asCounterexampleP_def (U : Ultrafilter ℕ) :
    asCounterexampleP U = mixedCharge U asCounterexampleMu (1 / 2) := by rfl

/-- `asCounterexampleP U` is a finitely additive probability charge for every ultrafilter `U`. -/
theorem isProbabilityCharge_asCounterexampleP (U : Ultrafilter ℕ) :
    IsProbabilityCharge (asCounterexampleP U) := by
  rw [asCounterexampleP_def]
  exact isProbabilityCharge_mixedCharge U asCounterexampleMu half_mem_Ioo

/-- The countably additive companion probability measure `(1 / 2) δ_z + (1 / 2) μ` on Cantor
space. -/
noncomputable def asCounterexampleR : Measure (ℕ → Bool) :=
  companionMeasure asCounterexampleMu (1 / 2)

/-- Definitional expansion of `asCounterexampleR`. -/
theorem asCounterexampleR_def :
    asCounterexampleR = companionMeasure asCounterexampleMu (1 / 2) := by rfl

/-- `asCounterexampleR` is a Borel probability measure on Cantor space. -/
instance instIsProbabilityMeasureAsCounterexampleR : IsProbabilityMeasure asCounterexampleR := by
  rw [asCounterexampleR_def]
  exact isProbabilityMeasure_companionMeasure asCounterexampleMu half_mem_Ioo

/-! ### 3. Cylinder positivity, failure of countable additivity, and finite-data agreement -/

/-- Every nonempty cylinder has positive `asCounterexampleP U` probability, bounded below by
`(1 / 4) Q(C) > 0`. -/
theorem hasPositiveCylinders_asCounterexampleP (U : Ultrafilter ℕ) :
    HasPositiveCylinders (asCounterexampleP U) := by
  rw [hasPositiveCylinders_iff_wordCylinder]
  intro w
  have hw : MeasurableSet (PiNat.wordCylinder w) := PiNat.measurableSet_wordCylinder w
  have hQ_pos : 0 < MeasureTheory.fairCoinMeasure.real (PiNat.wordCylinder w) := by
    rw [measureReal_def, fairCoinMeasure_wordCylinder]
    exact ENNReal.toReal_pos (ENNReal.pow_pos (by simp) _).ne' (ENNReal.pow_ne_top (by simp))
  have hμ_ge := half_fairCoinMeasure_le_asCounterexampleMu hw
  have hP_ge : (1 / 2 : ℝ) * asCounterexampleMu.real (PiNat.wordCylinder w) ≤
      asCounterexampleP U (PiNat.wordCylinder w) := by
    rw [asCounterexampleP_def, mixedCharge_apply U asCounterexampleMu (1 / 2) hw]
    have hu_nn : 0 ≤ ultrafilterCharge U (PiNat.wordCylinder w) :=
      (ultrafilterCharge U).nonneg_apply (isProbabilityCharge_ultrafilterCharge U).1 _
    linarith
  linarith

/-- On any Borel event `A`, `ultrafilterCharge U A` equals the `U`-limit `ulimit U` of the sequence
of indicator values `k ↦ 1_A(d_k)` along the distinguished paths. -/
theorem ultrafilterCharge_eq_ulimit (U : Ultrafilter ℕ) {A : Set (ℕ → Bool)}
    (hA : MeasurableSet A) :
    ultrafilterCharge U A =
      ulimit U (fun k : ℕ ↦ A.indicator (1 : (ℕ → Bool) → ℝ) (distinguishedPath k)) := by
  have hset : {k : ℕ | A.indicator (1 : (ℕ → Bool) → ℝ) (distinguishedPath k) = 1} =
      {k : ℕ | distinguishedPath k ∈ A} := by
    ext k; by_cases hk : distinguishedPath k ∈ A <;> simp [hk]
  by_cases hmem : {k : ℕ | distinguishedPath k ∈ A} ∈ U
  · rw [ultrafilterCharge_apply_of_mem U hA hmem,
      (ulimit_eq_one_iff.2 (hset.symm ▸ hmem)).symm]
  · rw [ultrafilterCharge_apply_of_notMem U hmem,
      (ulimit_eq_zero_iff.2 (hset.symm ▸ hmem)).symm]

/-- `asCounterexampleP U` assigns probability `3 / 4` to `distinguishedSet`. -/
theorem asCounterexampleP_distinguishedSet (U : Ultrafilter ℕ) :
    asCounterexampleP U distinguishedSet = 3 / 4 := by
  rw [asCounterexampleP_def,
    mixedCharge_apply U asCounterexampleMu (1 / 2) measurableSet_distinguishedSet,
    ultrafilterCharge_distinguishedSet U, asCounterexampleMu_distinguishedSet]
  norm_num

/-- For a free ultrafilter `U`, `asCounterexampleP U` assigns probability `2^(-(k+3))` to the
singleton `{distinguishedPath k}`. -/
theorem asCounterexampleP_singleton_distinguishedPath {U : Ultrafilter ℕ}
    (hU : U.IsFree) (k : ℕ) :
    asCounterexampleP U {distinguishedPath k} = (2 : ℝ)⁻¹ ^ (k + 3) := by
  rw [asCounterexampleP_def,
    mixedCharge_apply U asCounterexampleMu (1 / 2) (measurableSet_singleton _),
    ultrafilterCharge_singleton_distinguishedPath hU k,
    asCounterexampleMu_singleton_distinguishedPath k, pow_succ']
  ring

/-- For a free ultrafilter `U`, the singleton probabilities along the distinguished paths sum to
`1 / 4`. -/
theorem hasSum_asCounterexampleP_singleton_distinguishedPath {U : Ultrafilter ℕ}
    (hU : U.IsFree) :
    HasSum (fun k : ℕ ↦ asCounterexampleP U {distinguishedPath k}) (1 / 4 : ℝ) := by
  have hmul := hasSum_shellWeight.mul_left (1 / 4 : ℝ)
  rw [mul_one] at hmul
  refine hmul.congr_fun fun k ↦ ?_
  rw [asCounterexampleP_singleton_distinguishedPath hU k, shellWeight_def k,
    show k + 3 = (k + 1) + 2 by omega, pow_add]
  ring

/-- For a free ultrafilter `U`, `asCounterexampleP U` fails countable additivity on the
distinguished paths, where the singleton probabilities sum to `1 / 4` while `distinguishedSet` has
probability `3 / 4`. -/
theorem not_isCountablyAdditive_asCounterexampleP {U : Ultrafilter ℕ}
    (hU : U.IsFree) : ¬ (asCounterexampleP U).IsCountablyAdditive := by
  intro hca
  have hf : ∀ k : ℕ, MeasurableSet ({distinguishedPath k} : Set (ℕ → Bool)) :=
    fun _ ↦ measurableSet_singleton _
  have hdisj : Pairwise (Disjoint on fun k : ℕ ↦ ({distinguishedPath k} : Set (ℕ → Bool))) :=
    fun j k hjk ↦ Set.disjoint_singleton.2 fun h ↦ hjk (distinguishedPath_injective h)
  have hunion : (⋃ k : ℕ, ({distinguishedPath k} : Set (ℕ → Bool))) = distinguishedSet := by
    ext ω; simp [mem_distinguishedSet_iff]
  have hsum1 : HasSum (fun k : ℕ ↦ asCounterexampleP U {distinguishedPath k}) (3 / 4 : ℝ) := by
    simpa only [hunion, asCounterexampleP_distinguishedSet U] using hca.hasSum hf hdisj
  linarith [hsum1.unique (hasSum_asCounterexampleP_singleton_distinguishedPath hU)]

/-- For a free ultrafilter `U`, `asCounterexampleP U` is a merely finitely additive probability
charge. -/
theorem isMerelyFinitelyAdditive_asCounterexampleP {U : Ultrafilter ℕ}
    (hU : U.IsFree) : IsMerelyFinitelyAdditive (asCounterexampleP U) :=
  isMerelyFinitelyAdditive_iff.2
    ⟨isProbabilityCharge_asCounterexampleP U, not_isCountablyAdditive_asCounterexampleP hU⟩

/-- For a free ultrafilter `U`, `asCounterexampleP U` agrees with the countably additive companion
measure `asCounterexampleR` on every clopen event. -/
theorem asCounterexampleP_eq_companion_of_isClopen {U : Ultrafilter ℕ}
    (hU : U.IsFree) {C : Set (ℕ → Bool)} (hC : IsClopen C) :
    asCounterexampleP U C = asCounterexampleR.real C := by
  rw [asCounterexampleP_def, asCounterexampleR_def]
  exact mixedCharge_eq_companion_of_isClopen hU asCounterexampleMu half_mem_Ioo hC

/-- For a free ultrafilter `U`, every Borel event `A`, and every clopen event `C`, the joint
probability `asCounterexampleP U (A ∩ C)` equals `asCounterexampleR.real (sharpEvent U A ∩ C)`. -/
theorem asCounterexampleP_inter_isClopen_eq_companion {U : Ultrafilter ℕ}
    (hU : U.IsFree) {A : Set (ℕ → Bool)} (hA : MeasurableSet A)
    {C : Set (ℕ → Bool)} (hC : IsClopen C) :
    asCounterexampleP U (A ∩ C) = asCounterexampleR.real (sharpEvent U A ∩ C) := by
  rw [asCounterexampleP_def, asCounterexampleR_def]
  exact mixedCharge_inter_isClopen_eq_companion hU asCounterexampleMu
    asCounterexampleMu_singleton_limitPath half_mem_Ioo hA hC

/-- Every finite-data conditional probability under `asCounterexampleP U` coincides with the
corresponding conditional probability under the countably additive companion measure
`asCounterexampleR` for the modified event `sharpEvent U A`. -/
theorem asCounterexampleP_cond_wordCylinder_eq_companion {U : Ultrafilter ℕ}
    (hU : U.IsFree) {A : Set (ℕ → Bool)} (hA : MeasurableSet A) (w : List Bool) :
    asCounterexampleP U (A ∩ PiNat.wordCylinder w) /
        asCounterexampleP U (PiNat.wordCylinder w) =
      asCounterexampleR.real (sharpEvent U A ∩ PiNat.wordCylinder w) /
        asCounterexampleR.real (PiNat.wordCylinder w) := by
  rw [asCounterexampleP_inter_isClopen_eq_companion hU hA (PiNat.isClopen_wordCylinder w),
    asCounterexampleP_eq_companion_of_isClopen hU (PiNat.isClopen_wordCylinder w)]

/-- For a free ultrafilter `U` and every Borel event `A`, every time-`n` posterior of
`asCounterexampleP U` coincides with the elementary time-`n` posterior of `asCounterexampleR` for
`sharpEvent U A`. -/
theorem posterior_asCounterexampleP_eq_companion {U : Ultrafilter ℕ}
    (hU : U.IsFree) {A : Set (ℕ → Bool)} (hA : MeasurableSet A)
    (n : ℕ) (ω : ℕ → Bool) :
    posterior (asCounterexampleP U) A n ω =
      asCounterexampleR.real (sharpEvent U A ∩ PiNat.cylinder ω n) /
        asCounterexampleR.real (PiNat.cylinder ω n) := by
  rw [asCounterexampleP_def, asCounterexampleR_def]
  exact posterior_mixedCharge_eq_companion hU asCounterexampleMu
    asCounterexampleMu_singleton_limitPath half_mem_Ioo hA n ω

/-! ### 4. Almost-sure convergence and refutation of the conjecture -/

/-- Every nonempty cylinder has positive probability under `asCounterexampleR`. -/
theorem asCounterexampleR_cylinder_pos (ω : ℕ → Bool) (n : ℕ) :
    0 < asCounterexampleR (PiNat.cylinder ω n) := by
  have hcyl : MeasurableSet (PiNat.cylinder ω n) := measurableSet_cylinder ω n
  have hreal : 0 < asCounterexampleR.real (PiNat.cylinder ω n) := by
    rw [asCounterexampleR_def, companionMeasure_apply_real asCounterexampleMu half_mem_Ioo hcyl]
    have hz_nn : 0 ≤ (1 / 2 : ℝ) *
        (PiNat.cylinder ω n).indicator (1 : (ℕ → Bool) → ℝ) limitPath :=
      mul_nonneg (by norm_num) (by by_cases h : limitPath ∈ PiNat.cylinder ω n <;> simp [h])
    have hQ_pos : 0 < MeasureTheory.fairCoinMeasure.real (PiNat.cylinder ω n) := by
      rw [← wordCylinder_prefixWord, measureReal_def, fairCoinMeasure_wordCylinder]
      exact ENNReal.toReal_pos (ENNReal.pow_pos (by simp) _).ne' (ENNReal.pow_ne_top (by simp))
    have hμ_ge := half_fairCoinMeasure_le_asCounterexampleMu hcyl
    linarith
  exact (ENNReal.toReal_pos_iff.1 hreal).1

/-- `asCounterexampleP U` assigns probability `0` to `{limitPath}`. -/
theorem asCounterexampleP_singleton_limitPath (U : Ultrafilter ℕ) :
    asCounterexampleP U {limitPath} = 0 := by
  rw [asCounterexampleP_def,
    mixedCharge_apply U asCounterexampleMu (1 / 2) (measurableSet_singleton limitPath),
    ultrafilterCharge_singleton_limitPath U, measureReal_def,
    asCounterexampleMu_singleton_limitPath, ENNReal.toReal_zero]
  norm_num

/-- Every Borel `asCounterexampleR`-null event omits `limitPath` and every distinguished path, and
hence is also `asCounterexampleP U`-null. -/
theorem asCounterexampleP_eq_zero_of_companion_eq_zero (U : Ultrafilter ℕ)
    {N : Set (ℕ → Bool)} (hN : MeasurableSet N) (hRN : asCounterexampleR N = 0) :
    limitPath ∉ N ∧ asCounterexampleP U N = 0 := by
  have hR_real : asCounterexampleR.real N = 0 := by
    rw [measureReal_def, hRN, ENNReal.toReal_zero]
  rw [asCounterexampleR_def, companionMeasure_apply_real asCounterexampleMu half_mem_Ioo hN]
    at hR_real
  have hμ_nn : 0 ≤ asCounterexampleMu.real N := measureReal_nonneg
  have hz_nn : 0 ≤ N.indicator (1 : (ℕ → Bool) → ℝ) limitPath := by
    by_cases h : limitPath ∈ N <;> simp [h]
  have hz_zero : N.indicator (1 : (ℕ → Bool) → ℝ) limitPath = 0 := by linarith
  have hμ_zero : asCounterexampleMu.real N = 0 := by linarith
  have hz_notMem : limitPath ∉ N := fun hmem ↦ by simp [hmem] at hz_zero
  have hd_notMem : ∀ k : ℕ, distinguishedPath k ∉ N := fun k hmem ↦ by
    have hle : asCounterexampleMu.real {distinguishedPath k} ≤ asCounterexampleMu.real N :=
      measureReal_mono (Set.singleton_subset_iff.2 hmem) (measure_ne_top _ _)
    rw [asCounterexampleMu_singleton_distinguishedPath k, hμ_zero] at hle
    linarith [show (0 : ℝ) < (2 : ℝ)⁻¹ ^ (k + 2) by positivity]
  have hu_zero : ultrafilterCharge U N = 0 := by
    refine ultrafilterCharge_apply_of_notMem U ?_
    rw [show {k : ℕ | distinguishedPath k ∈ N} = ∅ by ext k; simp [hd_notMem k]]
    exact U.empty_notMem
  refine ⟨hz_notMem, ?_⟩
  rw [asCounterexampleP_def, mixedCharge_apply U asCounterexampleMu (1 / 2) hN, hu_zero, hμ_zero]
  norm_num

/-- For every free ultrafilter `U`, the posteriors of `asCounterexampleP U` converge almost surely
to the truth for every Borel event. -/
theorem convergesAlmostSurely_asCounterexampleP {U : Ultrafilter ℕ}
    (hU : U.IsFree) : ConvergesAlmostSurely (asCounterexampleP U) := by
  intro A hA
  rw [convergesAlmostSurelyFor_iff_exists_null (isProbabilityCharge_asCounterexampleP U) hA]
  have hAs : MeasurableSet (sharpEvent U A) := measurableSet_sharpEvent U hA
  let convR : Set (ℕ → Bool) :=
    convergenceSet (BoundedCharge.ofMeasure asCounterexampleR) (sharpEvent U A)
  have hNA_meas : MeasurableSet convRᶜ := (measurableSet_convergenceSet _ hAs).compl
  have hae : ∀ᵐ ω ∂asCounterexampleR, ω ∈ convR := by
    filter_upwards [tendsto_ae_measure_posterior asCounterexampleR
      asCounterexampleR_cylinder_pos hAs] with ω hω
    exact mem_convergenceSet_iff.2 (by simpa only [posterior_ofMeasure asCounterexampleR hAs])
  obtain ⟨hz_notMem, hPN⟩ :=
    asCounterexampleP_eq_zero_of_companion_eq_zero U hNA_meas (ae_iff.1 hae)
  refine ⟨convRᶜ ∪ {limitPath}, hNA_meas.union (measurableSet_singleton limitPath), ?_, ?_⟩
  · have hdisj : Disjoint convRᶜ {limitPath} := Set.disjoint_singleton_right.2 hz_notMem
    rw [(asCounterexampleP U).apply_union hNA_meas (measurableSet_singleton limitPath) hdisj,
      hPN, asCounterexampleP_singleton_limitPath U, add_zero]
  · intro ω hω
    have hω_conv : ω ∈ convR := by simpa using fun h ↦ hω (Or.inl h)
    have hωz : ω ≠ limitPath := fun h ↦ hω (Or.inr h)
    have hlimR : Tendsto
        (fun n ↦ asCounterexampleR.real (sharpEvent U A ∩ PiNat.cylinder ω n) /
          asCounterexampleR.real (PiNat.cylinder ω n))
        atTop (𝓝 ((sharpEvent U A).indicator (1 : (ℕ → Bool) → ℝ) ω)) := by
      simpa only [posterior_ofMeasure asCounterexampleR hAs] using
        mem_convergenceSet_iff.1 hω_conv
    have hiff : ω ∈ sharpEvent U A ↔ ω ∈ A :=
      ⟨fun hs ↦ by_contra fun ha ↦ hωz (symmDiff_sharpEvent_subset U A (Or.inr ⟨hs, ha⟩)),
        fun ha ↦ by_contra fun hs ↦ hωz (symmDiff_sharpEvent_subset U A (Or.inl ⟨ha, hs⟩))⟩
    have hind : (sharpEvent U A).indicator (1 : (ℕ → Bool) → ℝ) ω =
        A.indicator (1 : (ℕ → Bool) → ℝ) ω := by
      by_cases ha : ω ∈ A
      · simp [ha, hiff.2 ha]
      · simp [ha, mt hiff.1 ha]
    rw [hind] at hlimR
    exact hlimR.congr fun n ↦ (posterior_asCounterexampleP_eq_companion hU hA n ω).symm

/-- Eventwise null-set formulation of almost-sure learning for `asCounterexampleP U`: for every
Borel event `A`, there exists a Borel `asCounterexampleP U`-null event `N` off which
`posterior (asCounterexampleP U) A n ω → 1_A(ω)`. -/
theorem exists_null_tendsto_posterior_asCounterexampleP {U : Ultrafilter ℕ}
    (hU : U.IsFree) {A : Set (ℕ → Bool)} (hA : MeasurableSet A) :
    ∃ N : Set (ℕ → Bool), MeasurableSet N ∧ asCounterexampleP U N = 0 ∧
      ∀ ω, ω ∉ N → Tendsto (fun n ↦ posterior (asCounterexampleP U) A n ω) atTop
        (𝓝 (A.indicator (1 : (ℕ → Bool) → ℝ) ω)) :=
  (convergesAlmostSurelyFor_iff_exists_null (isProbabilityCharge_asCounterexampleP U) hA).1
    (convergesAlmostSurely_asCounterexampleP hU A hA)

/-- There exists a merely finitely additive probability charge on Cantor space with positive
cylinders whose posteriors converge almost surely to the truth for every Borel event. -/
theorem exists_merelyFinitelyAdditive_convergesAlmostSurely :
    ∃ P : BoundedCharge (ℕ → Bool),
      IsMerelyFinitelyAdditive P ∧ HasPositiveCylinders P ∧ ConvergesAlmostSurely P := by
  let U : Ultrafilter ℕ := Filter.hyperfilter ℕ
  have hU : U.IsFree := Ultrafilter.isFree_hyperfilter ℕ
  exact ⟨asCounterexampleP U,
    isMerelyFinitelyAdditive_asCounterexampleP hU,
    hasPositiveCylinders_asCounterexampleP U,
    convergesAlmostSurely_asCounterexampleP hU⟩

/-- Almost-sure convergence of posteriors to the truth for every Borel event does not characterize
countable additivity: `ASLearningIffCountablyAdditiveConjecture` is false. -/
theorem not_asLearningIffCountablyAdditiveConjecture :
    ¬ ASLearningIffCountablyAdditiveConjecture := by
  intro hconj
  obtain ⟨P, hmfa, hpos, has⟩ := exists_merelyFinitelyAdditive_convergesAlmostSurely
  obtain ⟨hP, hnotca⟩ := isMerelyFinitelyAdditive_iff.1 hmfa
  exact hnotca ((asLearningIffCountablyAdditiveConjecture_iff.1 hconj P hP hpos).2 has)

end ElementaryCounterexample

end Papers.arxiv_2609_20683
