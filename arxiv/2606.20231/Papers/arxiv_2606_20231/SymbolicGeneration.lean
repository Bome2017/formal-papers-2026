module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ishanu Chattopadhyay, "Thermodynamic
   Measure of Intelligence", arXiv:2606.20231 (v1), https://arxiv.org/abs/2606.20231. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_20231.Defs
public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.Statistics.Sequential.InformationBound
public import PaperLib.Computability.KolmogorovComplexity.Invariance
public import PaperLib.Computability.KolmogorovComplexity.LevinCoding

/-!
# Symbolic, Operational, and Algorithmic Rare-Valid Intelligence

This module formalizes the discrete symbolic, validity-weighted operational, temperature
negative-control, set-level log-lift, sentence-scale entropy-rate, and prefix Kolmogorov-complexity
formulations of thermodynamic intelligence in `arXiv:2606.20231v1`, proved under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2606_20231.symbolicLift`,
  `Papers.arxiv_2606_20231.populationSymbolicLift`,
  `Papers.arxiv_2606_20231.symbolic_ofReal_binaryKLDiv_le_klDiv`,
  `Papers.arxiv_2606_20231.validityWeightedLift`, and
  `Papers.arxiv_2606_20231.thresholdSymbolicLift`: discrete symbolic rare-valid amplification,
  binary KL coarse-graining bridge, graded validity-weighted estimator, and exact indicator
  reduction.
* `Papers.arxiv_2606_20231.boltzmannMeasure` and
  `Papers.arxiv_2606_20231.exists_temperature_entropy_lift_divergence`: Boltzmann
  temperature-decoded distributions showing that raising temperature can strictly increase
  Shannon entropy while strictly decreasing validity-weighted rare-valid lift.
* `Papers.arxiv_2606_20231.setLogLift`, `Papers.arxiv_2606_20231.condPointwiseLogLift`,
  `Papers.arxiv_2606_20231.setLogLift_le_condPointwiseLogLift`,
  `Papers.arxiv_2606_20231.structuredBitLift`, and
  `Papers.arxiv_2606_20231.entropyCorrectedAmplification`: set-level log-lift, Jensen gap via
  conditional discrete KL divergence (with equality condition and strict-gap witness),
  per-symbol bit-lift decomposition, and sentence-scale cardinality and entropy-rate scaling.
* `Papers.arxiv_2606_20231.normalizedSemimeasurePrior`,
  `Papers.arxiv_2606_20231.generalAlgorithmicLift`,
  `Papers.arxiv_2606_20231.levin_coding_abs_prefixComplexity_add_logb_le`,
  `Papers.arxiv_2606_20231.univPriorMeasure`,
  `Papers.arxiv_2606_20231.prefixPriorMeasure`, and
  `Papers.arxiv_2606_20231.algorithmicLift`: general finite-alphabet normalized semimeasure prior
  `M_n` and algorithmic binary KL bridge, Levin's coding theorem, universal semimeasure prior
  instantiation, and binary prefix-complexity prior specialization.

## Source correspondence

* Section IV.B.1 (`sec:symbolic`, `main.tex:976-1058`), Eqs. `eq:sym_rare_mass`, `eq:sym_I`,
  `eq:sym_mass_lift`, `eq:sym_population_I`, `eq:sym_binary_kl`, and `eq:sym_kl_I`.
* Section IV.B.2 (`main.tex:1060-1125`), Eqs. `eq:sym_valid_weighted`,
  `eq:sym_operational_mass`, and `eq:sym_operational_I`.
* Section IV.B.3 (`main.tex:1127-1153`), Shannon entropy vs. validity-weighted rare-tail lift
  under temperature decoding.
* Section IV.B.4–IV.B.5 (`main.tex:1155-1317`) and Appendix C.4 (`main.tex:1842-1922`), Eqs.
  `eq:set_lift_identity`, `eq:I_from_set_lift`, `eq:structured_log_lift`, `eq:symbolic_logI`,
  `eq:q_symbolic_lift`, `eq:human_symbolic_I`, `eq:entropy_support_correction`,
  `eq:gpt5_symbolic_I_entropy`, `eq:appendix_symbolic_lift`, and
  `eq:appendix_entropy_ai_lift_slack`.
* Section IV.B.6 (`main.tex:1342-1376`), Eqs. `eq:levin_coding`, `eq:algorithmic_I`, and
  `eq:algorithmic_kl_bridge`.
-/

public section

namespace Papers.arxiv_2606_20231

open MeasureTheory Set
open scoped ENNReal NNReal

section DiscreteMeasureHelpers

private lemma measureReal_coe_finset {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    (μ : Measure X) [IsFiniteMeasure μ] (s : Finset X) :
    μ.real (s : Set X) = ∑ x ∈ s, μ.real {x} := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.coe_insert, ← singleton_union,
      measureReal_union (disjoint_singleton_left.2 ha) s.measurableSet,
      Finset.sum_insert ha, ih]

private lemma measureReal_set_eq_sum_indicator {X : Type*} [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (μ : Measure X) [IsFiniteMeasure μ] (S : Set X) :
    μ.real S = ∑ x : X, S.indicator (fun z ↦ μ.real {z}) x := by
  classical
  calc
    μ.real S = μ.real (S.toFinset : Set X) := by rw [coe_toFinset]
    _ = ∑ x ∈ S.toFinset, μ.real {x} := measureReal_coe_finset μ S.toFinset
    _ = ∑ x : X, if x ∈ S.toFinset then μ.real {x} else 0 := by
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    _ = ∑ x : X, S.indicator (fun z ↦ μ.real {z}) x := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      by_cases hx : x ∈ S <;> simp [hx]

end DiscreteMeasureHelpers

section SymbolicAmplification

/-- Symbolic thermodynamic intelligence `I_{δ,n}(G | y)` of generator `P_G` relative to baseline
`P₀` on rare-valid sequence set `R y ⊆ Alph^n` given context `y`. -/
@[nolint defsWithUnderscore]
noncomputable def symbolicLift {Alph Y : Type*} {n : ℕ} [MeasurableSpace (Fin n → Alph)]
    (P_G P₀ : Y → Measure (Fin n → Alph)) (R : Y → Set (Fin n → Alph)) (y : Y) : ℝ :=
  rareValidLift (P_G y) (P₀ y) (R y)

theorem symbolicLift_def {Alph Y : Type*} {n : ℕ} [MeasurableSpace (Fin n → Alph)]
    (P_G P₀ : Y → Measure (Fin n → Alph)) (R : Y → Set (Fin n → Alph)) (y : Y) :
    symbolicLift P_G P₀ R y = rareValidLift (P_G y) (P₀ y) (R y) := by
  rfl

@[simp]
theorem symbolicLift_self {Alph Y : Type*} {n : ℕ} [MeasurableSpace (Fin n → Alph)]
    (P₀ : Y → Measure (Fin n → Alph)) (R : Y → Set (Fin n → Alph)) (y : Y) :
    symbolicLift P₀ P₀ R y = 0 := by
  rw [symbolicLift_def, rareValidLift_self]

/-- Discrete finite-set baseline mass identity `P₀(R(y) | y) = ∑_{x ∈ R_fin} P₀({x} | y)`. -/
theorem symbolic_measureReal_eq_sum {Alph Y : Type*} {n : ℕ}
    [MeasurableSpace Alph] [DiscreteMeasurableSpace Alph]
    (P₀ : Y → Measure (Fin n → Alph)) (y : Y) [IsFiniteMeasure (P₀ y)]
    (R_fin : Finset (Fin n → Alph)) :
    (P₀ y).real (R_fin : Set (Fin n → Alph)) = ∑ x ∈ R_fin, (P₀ y).real {x} :=
  measureReal_coe_finset (P₀ y) R_fin

/-- Ratio form `I_{δ,n}(G | y) = P_G(R(y) | y) / δ - 1` when `P₀(R(y) | y) = δ ≠ 0`. -/
theorem symbolicLift_eq_div_sub_one {Alph Y : Type*} {n : ℕ} [MeasurableSpace (Fin n → Alph)]
    (P_G P₀ : Y → Measure (Fin n → Alph)) (R : Y → Set (Fin n → Alph)) {y : Y} {δ : ℝ}
    (hP₀ : (P₀ y).real (R y) = δ) (hδ : δ ≠ 0) :
    symbolicLift P_G P₀ R y = (P_G y).real (R y) / δ - 1 := by
  have hne : (P₀ y).real (R y) ≠ 0 := by rw [hP₀]; exact hδ
  rw [symbolicLift_def, rareValidLift_eq_div_sub_one (P_G y) (P₀ y) hne, hP₀]

/-- Induced symbolic rare-valid mass `P_G(R(y) | y) = δ * (1 + I_{δ,n}(G | y))`. -/
theorem symbolic_measureReal_eq_mul_one_add_lift {Alph Y : Type*} {n : ℕ}
    [MeasurableSpace (Fin n → Alph)] (P_G P₀ : Y → Measure (Fin n → Alph))
    (R : Y → Set (Fin n → Alph)) {y : Y} {δ : ℝ}
    (hP₀ : (P₀ y).real (R y) = δ) (hδ : δ ≠ 0) :
    (P_G y).real (R y) = δ * (1 + symbolicLift P_G P₀ R y) := by
  have hne : (P₀ y).real (R y) ≠ 0 := by rw [hP₀]; exact hδ
  rw [symbolicLift_def, measureReal_eq_mul_one_add_rareValidLift (P_G y) (P₀ y) hne, hP₀]

/-- Prompt-averaged symbolic thermodynamic intelligence `E_{y ~ μ}[I_{δ,n}(G | y)]`. -/
@[nolint defsWithUnderscore]
noncomputable def populationSymbolicLift {Alph Y : Type*} {n : ℕ}
    [MeasurableSpace (Fin n → Alph)] [MeasurableSpace Y] (μ : Measure Y)
    (P_G P₀ : Y → Measure (Fin n → Alph)) (R : Y → Set (Fin n → Alph)) : ℝ :=
  ∫ y, symbolicLift P_G P₀ R y ∂μ

theorem populationSymbolicLift_def {Alph Y : Type*} {n : ℕ}
    [MeasurableSpace (Fin n → Alph)] [MeasurableSpace Y] (μ : Measure Y)
    (P_G P₀ : Y → Measure (Fin n → Alph)) (R : Y → Set (Fin n → Alph)) :
    populationSymbolicLift μ P_G P₀ R = ∫ y, symbolicLift P_G P₀ R y ∂μ := by
  rfl

@[simp]
theorem populationSymbolicLift_self {Alph Y : Type*} {n : ℕ}
    [MeasurableSpace (Fin n → Alph)] [MeasurableSpace Y] (μ : Measure Y)
    (P₀ : Y → Measure (Fin n → Alph)) (R : Y → Set (Fin n → Alph)) :
    populationSymbolicLift μ P₀ P₀ R = 0 := by
  simp [populationSymbolicLift_def]

/-- Unconditional `ℝ≥0∞` binary KL coarse-graining lower bound for symbolic rare-valid lift:
`ofReal (d(δ * (1 + I_{δ,n}(G | y)) ‖ δ)) ≤ D_KL(P_G(· | y) ‖ P₀(· | y))`. -/
theorem symbolic_ofReal_binaryKLDiv_le_klDiv {Alph Y : Type*} {n : ℕ}
    [MeasurableSpace (Fin n → Alph)] (P_G P₀ : Y → Measure (Fin n → Alph))
    (R : Y → Set (Fin n → Alph)) {y : Y} {δ : ℝ}
    [IsProbabilityMeasure (P_G y)] [IsProbabilityMeasure (P₀ y)]
    (hR : MeasurableSet (R y)) (hP₀ : (P₀ y).real (R y) = δ) (hδ : δ ∈ Ioo 0 1) :
    ENNReal.ofReal
      (InformationTheory.binaryKLDiv (δ * (1 + symbolicLift P_G P₀ R y)) δ) ≤
      InformationTheory.klDiv (P_G y) (P₀ y) := by
  have hmem : (P₀ y).real (R y) ∈ Ioo 0 1 := hP₀ ▸ hδ
  have h := InformationTheory.ofReal_binaryKLDiv_measureReal_le_klDiv
    (μ := P_G y) (ν := P₀ y) hR hmem
  rwa [symbolic_measureReal_eq_mul_one_add_lift P_G P₀ R hP₀ hδ.1.ne', hP₀] at h

/-- Finite-KL real-valued binary KL coarse-graining lower bound for symbolic rare-valid lift. -/
theorem symbolic_binaryKLDiv_le_toReal_klDiv {Alph Y : Type*} {n : ℕ}
    [MeasurableSpace (Fin n → Alph)] (P_G P₀ : Y → Measure (Fin n → Alph))
    (R : Y → Set (Fin n → Alph)) {y : Y} {δ : ℝ}
    [IsProbabilityMeasure (P_G y)] [IsProbabilityMeasure (P₀ y)]
    (hR : MeasurableSet (R y)) (hP₀ : (P₀ y).real (R y) = δ) (hδ : δ ∈ Ioo 0 1)
    (hkl : InformationTheory.klDiv (P_G y) (P₀ y) ≠ ⊤) :
    InformationTheory.binaryKLDiv (δ * (1 + symbolicLift P_G P₀ R y)) δ ≤
      (InformationTheory.klDiv (P_G y) (P₀ y)).toReal := by
  have hmem : (P₀ y).real (R y) ∈ Ioo 0 1 := hP₀ ▸ hδ
  have h := InformationTheory.binaryKLDiv_measureReal_le_toReal_klDiv
    (μ := P_G y) (ν := P₀ y) hR hmem hkl
  rwa [symbolic_measureReal_eq_mul_one_add_lift P_G P₀ R hP₀ hδ.1.ne', hP₀] at h

/-- Discrete-alphabet binary KL bridge requiring no external measurability hypothesis on `R y`. -/
theorem symbolic_ofReal_binaryKLDiv_le_klDiv_of_finite {Alph Y : Type*} {n : ℕ}
    [Finite Alph] [MeasurableSpace Alph] [DiscreteMeasurableSpace Alph]
    (P_G P₀ : Y → Measure (Fin n → Alph)) (R : Y → Set (Fin n → Alph)) {y : Y} {δ : ℝ}
    [IsProbabilityMeasure (P_G y)] [IsProbabilityMeasure (P₀ y)]
    (hP₀ : (P₀ y).real (R y) = δ) (hδ : δ ∈ Ioo 0 1) :
    ENNReal.ofReal
      (InformationTheory.binaryKLDiv (δ * (1 + symbolicLift P_G P₀ R y)) δ) ≤
      InformationTheory.klDiv (P_G y) (P₀ y) :=
  symbolic_ofReal_binaryKLDiv_le_klDiv P_G P₀ R (R y).toFinite.measurableSet hP₀ hδ

end SymbolicAmplification

/-! ### Validity-weighted operational estimator and classifier threshold reduction -/

section ValidityWeighted

/-- Rare-tail validity weight `w_{δ,n}(x, y) = v(x, y) * 1_{0 < P₀(x | y) ≤ q_δ(y)}`. -/
@[nolint defsWithUnderscore]
noncomputable def validityWeight {Alph Y : Type*} {n : ℕ} [MeasurableSpace (Fin n → Alph)]
    (P₀ : Y → Measure (Fin n → Alph)) (v : (Fin n → Alph) → Y → ℝ) (q_δ : Y → ℝ)
    (x : Fin n → Alph) (y : Y) : ℝ :=
  @ite ℝ (0 < (P₀ y).real {x} ∧ (P₀ y).real {x} ≤ q_δ y) (Classical.propDecidable _) (v x y) 0

theorem validityWeight_def {Alph Y : Type*} {n : ℕ} [MeasurableSpace (Fin n → Alph)]
    (P₀ : Y → Measure (Fin n → Alph)) (v : (Fin n → Alph) → Y → ℝ) (q_δ : Y → ℝ)
    (x : Fin n → Alph) (y : Y) :
    validityWeight P₀ v q_δ x y =
      @ite ℝ (0 < (P₀ y).real {x} ∧ (P₀ y).real {x} ≤ q_δ y)
        (Classical.propDecidable _) (v x y) 0 := by rfl

/-- Baseline rare-tail weighted mass `Z_{0,δ}(y) = ∑_{x ∈ Alph^n} w_{δ,n}(x, y) P₀({x} | y)`. -/
@[nolint defsWithUnderscore]
noncomputable def baselineWeightedMass {Alph Y : Type*} {n : ℕ}
    [Fintype Alph] [MeasurableSpace (Fin n → Alph)]
    (P₀ : Y → Measure (Fin n → Alph)) (v : (Fin n → Alph) → Y → ℝ) (q_δ : Y → ℝ) (y : Y) : ℝ :=
  ∑ x : Fin n → Alph, validityWeight P₀ v q_δ x y * (P₀ y).real {x}

theorem baselineWeightedMass_def {Alph Y : Type*} {n : ℕ}
    [Fintype Alph] [MeasurableSpace (Fin n → Alph)]
    (P₀ : Y → Measure (Fin n → Alph)) (v : (Fin n → Alph) → Y → ℝ) (q_δ : Y → ℝ) (y : Y) :
    baselineWeightedMass P₀ v q_δ y =
      ∑ x : Fin n → Alph, validityWeight P₀ v q_δ x y * (P₀ y).real {x} := by rfl

/-- Validity-weighted symbolic intelligence
`(∑_x w_{δ,n}(x, y) (P_G({x} | y) - P₀({x} | y))) / Z_{0,δ}(y)`. -/
@[nolint defsWithUnderscore]
noncomputable def validityWeightedLift {Alph Y : Type*} {n : ℕ}
    [Fintype Alph] [MeasurableSpace (Fin n → Alph)]
    (P_G P₀ : Y → Measure (Fin n → Alph)) (v : (Fin n → Alph) → Y → ℝ) (q_δ : Y → ℝ)
    (y : Y) : ℝ :=
  (∑ x : Fin n → Alph,
    validityWeight P₀ v q_δ x y * ((P_G y).real {x} - (P₀ y).real {x})) /
    baselineWeightedMass P₀ v q_δ y

theorem validityWeightedLift_def {Alph Y : Type*} {n : ℕ}
    [Fintype Alph] [MeasurableSpace (Fin n → Alph)]
    (P_G P₀ : Y → Measure (Fin n → Alph)) (v : (Fin n → Alph) → Y → ℝ) (q_δ : Y → ℝ)
    (y : Y) :
    validityWeightedLift P_G P₀ v q_δ y =
      (∑ x : Fin n → Alph,
        validityWeight P₀ v q_δ x y * ((P_G y).real {x} - (P₀ y).real {x})) /
        baselineWeightedMass P₀ v q_δ y := by rfl

@[simp]
theorem validityWeightedLift_self {Alph Y : Type*} {n : ℕ}
    [Fintype Alph] [MeasurableSpace (Fin n → Alph)]
    (P₀ : Y → Measure (Fin n → Alph)) (v : (Fin n → Alph) → Y → ℝ) (q_δ : Y → ℝ) (y : Y) :
    validityWeightedLift P₀ P₀ v q_δ y = 0 := by simp [validityWeightedLift_def]

private lemma validityWeight_of_indicator {Alph Y : Type*} {n : ℕ}
    [MeasurableSpace (Fin n → Alph)] (P₀ : Y → Measure (Fin n → Alph))
    (v : (Fin n → Alph) → Y → ℝ) (q_δ : Y → ℝ) {R : Set (Fin n → Alph)} {y : Y}
    (hR : R ⊆ {x : Fin n → Alph | 0 < (P₀ y).real {x} ∧ (P₀ y).real {x} ≤ q_δ y})
    (hv : ∀ x, v x y = @ite ℝ (x ∈ R) (Classical.propDecidable _) 1 0) (x : Fin n → Alph) :
    validityWeight P₀ v q_δ x y = R.indicator 1 x := by
  classical
  rw [validityWeight_def, hv x]
  by_cases hx : x ∈ R
  · have htail := hR hx
    simp [hx, htail.1, htail.2]
  · simp [hx]

/-- When `v(·, y)` is the indicator of a rare-tail subset `R`, the baseline weighted mass equals
`(P₀ y).real R`. -/
theorem baselineWeightedMass_of_indicator {Alph Y : Type*} {n : ℕ}
    [Fintype Alph] [MeasurableSpace Alph] [DiscreteMeasurableSpace Alph]
    (P₀ : Y → Measure (Fin n → Alph)) (v : (Fin n → Alph) → Y → ℝ) (q_δ : Y → ℝ)
    {R : Set (Fin n → Alph)} {y : Y} [IsFiniteMeasure (P₀ y)]
    (hR : R ⊆ {x : Fin n → Alph | 0 < (P₀ y).real {x} ∧ (P₀ y).real {x} ≤ q_δ y})
    (hv : ∀ x, v x y = @ite ℝ (x ∈ R) (Classical.propDecidable _) 1 0) :
    baselineWeightedMass P₀ v q_δ y = (P₀ y).real R := by
  rw [baselineWeightedMass_def, measureReal_set_eq_sum_indicator (P₀ y) R]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [validityWeight_of_indicator P₀ v q_δ hR hv x]
  by_cases hx : x ∈ R <;> simp [hx]

/-- Exact indicator reduction: when `v(·, y)` is the indicator of a rare-tail valid set `R` with
positive baseline mass, `Z_{0,δ}(y) = P₀(R | y) > 0` and `validityWeightedLift` reduces
identically to hard rare-valid `symbolicLift`. -/
theorem validityWeightedLift_indicator_reduction {Alph Y : Type*} {n : ℕ}
    [Fintype Alph] [MeasurableSpace Alph] [DiscreteMeasurableSpace Alph]
    (P_G P₀ : Y → Measure (Fin n → Alph)) (v : (Fin n → Alph) → Y → ℝ) (q_δ : Y → ℝ)
    {R : Set (Fin n → Alph)} {y : Y} [IsFiniteMeasure (P_G y)] [IsFiniteMeasure (P₀ y)]
    (hR : R ⊆ {x : Fin n → Alph | 0 < (P₀ y).real {x} ∧ (P₀ y).real {x} ≤ q_δ y})
    (hR_pos : 0 < (P₀ y).real R)
    (hv : ∀ x, v x y = @ite ℝ (x ∈ R) (Classical.propDecidable _) 1 0) :
    0 < baselineWeightedMass P₀ v q_δ y ∧
      baselineWeightedMass P₀ v q_δ y = (P₀ y).real R ∧
      validityWeightedLift P_G P₀ v q_δ y = symbolicLift P_G P₀ (fun _ ↦ R) y ∧
      validityWeightedLift P_G P₀ v q_δ y = (P_G y).real R / (P₀ y).real R - 1 := by
  have hZ : baselineWeightedMass P₀ v q_δ y = (P₀ y).real R :=
    baselineWeightedMass_of_indicator P₀ v q_δ hR hv
  have hnum : ∑ x : Fin n → Alph,
      validityWeight P₀ v q_δ x y * ((P_G y).real {x} - (P₀ y).real {x}) =
      (P_G y).real R - (P₀ y).real R := by
    rw [measureReal_set_eq_sum_indicator (P_G y) R, measureReal_set_eq_sum_indicator (P₀ y) R,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [validityWeight_of_indicator P₀ v q_δ hR hv x]
    by_cases hx : x ∈ R <;> simp [hx]
  have hval : validityWeightedLift P_G P₀ v q_δ y = symbolicLift P_G P₀ (fun _ ↦ R) y := by
    rw [validityWeightedLift_def, hnum, hZ, symbolicLift_def, rareValidLift_def]
  refine ⟨hZ ▸ hR_pos, hZ, hval, ?_⟩
  rw [hval, symbolicLift_eq_div_sub_one P_G P₀ (fun _ ↦ R) rfl hR_pos.ne']

/-- Hard-threshold valid sequence set `V_{n,τ}(y) = {x | τ ≤ c_θ(x, y)}`. -/
@[nolint defsWithUnderscore]
def thresholdValidSet {Alph Y : Type*} {n : ℕ}
    (c_θ : (Fin n → Alph) → Y → ℝ) (τ : ℝ) (y : Y) : Set (Fin n → Alph) :=
  {x | τ ≤ c_θ x y}

theorem thresholdValidSet_def {Alph Y : Type*} {n : ℕ}
    (c_θ : (Fin n → Alph) → Y → ℝ) (τ : ℝ) (y : Y) :
    thresholdValidSet c_θ τ y = {x | τ ≤ c_θ x y} := by rfl

@[simp]
theorem mem_thresholdValidSet {Alph Y : Type*} {n : ℕ}
    (c_θ : (Fin n → Alph) → Y → ℝ) (τ : ℝ) (y : Y) (x : Fin n → Alph) :
    x ∈ thresholdValidSet c_θ τ y ↔ τ ≤ c_θ x y := by rfl

/-- Hard-threshold rare-valid set
`R_{δ,n,τ}(y) = {x | τ ≤ c_θ(x, y) ∧ 0 < P₀({x} | y) ≤ q_δ(y)}`. -/
@[nolint defsWithUnderscore]
noncomputable def thresholdRareValidSet {Alph Y : Type*} {n : ℕ}
    [MeasurableSpace (Fin n → Alph)] (P₀ : Y → Measure (Fin n → Alph))
    (c_θ : (Fin n → Alph) → Y → ℝ) (τ : ℝ) (q_δ : Y → ℝ) (y : Y) : Set (Fin n → Alph) :=
  {x | τ ≤ c_θ x y ∧ 0 < (P₀ y).real {x} ∧ (P₀ y).real {x} ≤ q_δ y}

theorem thresholdRareValidSet_def {Alph Y : Type*} {n : ℕ}
    [MeasurableSpace (Fin n → Alph)] (P₀ : Y → Measure (Fin n → Alph))
    (c_θ : (Fin n → Alph) → Y → ℝ) (τ : ℝ) (q_δ : Y → ℝ) (y : Y) :
    thresholdRareValidSet P₀ c_θ τ q_δ y =
      {x | τ ≤ c_θ x y ∧ 0 < (P₀ y).real {x} ∧ (P₀ y).real {x} ≤ q_δ y} := by rfl

@[simp]
theorem mem_thresholdRareValidSet {Alph Y : Type*} {n : ℕ}
    [MeasurableSpace (Fin n → Alph)] (P₀ : Y → Measure (Fin n → Alph))
    (c_θ : (Fin n → Alph) → Y → ℝ) (τ : ℝ) (q_δ : Y → ℝ) (y : Y) (x : Fin n → Alph) :
    x ∈ thresholdRareValidSet P₀ c_θ τ q_δ y ↔
      τ ≤ c_θ x y ∧ 0 < (P₀ y).real {x} ∧ (P₀ y).real {x} ≤ q_δ y := by rfl

theorem thresholdRareValidSet_subset_thresholdValidSet {Alph Y : Type*} {n : ℕ}
    [MeasurableSpace (Fin n → Alph)] (P₀ : Y → Measure (Fin n → Alph))
    (c_θ : (Fin n → Alph) → Y → ℝ) (τ : ℝ) (q_δ : Y → ℝ) (y : Y) :
    thresholdRareValidSet P₀ c_θ τ q_δ y ⊆ thresholdValidSet c_θ τ y :=
  fun _ hx ↦ hx.1

/-- Hard-threshold operational symbolic intelligence `I_{δ,n,τ}(G | y)`. -/
@[nolint defsWithUnderscore]
noncomputable def thresholdSymbolicLift {Alph Y : Type*} {n : ℕ}
    [MeasurableSpace (Fin n → Alph)] (P_G P₀ : Y → Measure (Fin n → Alph))
    (c_θ : (Fin n → Alph) → Y → ℝ) (τ : ℝ) (q_δ : Y → ℝ) (y : Y) : ℝ :=
  symbolicLift P_G P₀ (thresholdRareValidSet P₀ c_θ τ q_δ) y

theorem thresholdSymbolicLift_def {Alph Y : Type*} {n : ℕ}
    [MeasurableSpace (Fin n → Alph)] (P_G P₀ : Y → Measure (Fin n → Alph))
    (c_θ : (Fin n → Alph) → Y → ℝ) (τ : ℝ) (q_δ : Y → ℝ) (y : Y) :
    thresholdSymbolicLift P_G P₀ c_θ τ q_δ y =
      symbolicLift P_G P₀ (thresholdRareValidSet P₀ c_θ τ q_δ) y := by rfl

/-- Ratio formula `I_{δ,n,τ}(G | y) = P_G(R_{δ,n,τ}(y) | y) / δ - 1` when baseline mass is `δ`. -/
theorem thresholdSymbolicLift_eq_div_sub_one {Alph Y : Type*} {n : ℕ}
    [MeasurableSpace (Fin n → Alph)] (P_G P₀ : Y → Measure (Fin n → Alph))
    (c_θ : (Fin n → Alph) → Y → ℝ) (τ : ℝ) (q_δ : Y → ℝ) {y : Y} {δ : ℝ}
    (hP₀ : (P₀ y).real (thresholdRareValidSet P₀ c_θ τ q_δ y) = δ) (hδ : δ ≠ 0) :
    thresholdSymbolicLift P_G P₀ c_θ τ q_δ y =
      (P_G y).real (thresholdRareValidSet P₀ c_θ τ q_δ y) / δ - 1 := by
  rw [thresholdSymbolicLift_def,
    symbolicLift_eq_div_sub_one P_G P₀ (thresholdRareValidSet P₀ c_θ τ q_δ) hP₀ hδ]

/-- Thresholded binary validity `v(x, y) = 1_{τ ≤ c_θ(x, y)}` reduces `validityWeightedLift`
directly to `thresholdSymbolicLift`. -/
theorem validityWeightedLift_eq_thresholdSymbolicLift {Alph Y : Type*} {n : ℕ}
    [Fintype Alph] [MeasurableSpace Alph] [DiscreteMeasurableSpace Alph]
    (P_G P₀ : Y → Measure (Fin n → Alph)) (c_θ : (Fin n → Alph) → Y → ℝ) (τ : ℝ)
    (q_δ : Y → ℝ) (y : Y) [IsFiniteMeasure (P_G y)] [IsFiniteMeasure (P₀ y)] :
    validityWeightedLift P_G P₀
      (fun x y' ↦ @ite ℝ (τ ≤ c_θ x y') (Classical.propDecidable _) 1 0) q_δ y =
      thresholdSymbolicLift P_G P₀ c_θ τ q_δ y := by
  classical
  let R := thresholdRareValidSet P₀ c_θ τ q_δ y
  have hw : ∀ x : Fin n → Alph,
      validityWeight P₀
        (fun x y' ↦ @ite ℝ (τ ≤ c_θ x y') (Classical.propDecidable _) 1 0) q_δ x y =
        R.indicator 1 x := by
    intro x
    rw [validityWeight_def]
    by_cases htail : 0 < (P₀ y).real {x} ∧ (P₀ y).real {x} ≤ q_δ y
    · by_cases hτ : τ ≤ c_θ x y <;> simp [R, htail.1, htail.2, hτ]
    · have hxR : x ∉ R := fun hx ↦ htail hx.2
      simp [htail, hxR]
  have hZ : baselineWeightedMass P₀
      (fun x y' ↦ @ite ℝ (τ ≤ c_θ x y') (Classical.propDecidable _) 1 0) q_δ y =
      (P₀ y).real R := by
    rw [baselineWeightedMass_def, measureReal_set_eq_sum_indicator (P₀ y) R]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [hw x]
    by_cases hx : x ∈ R <;> simp [hx]
  have hnum : ∑ x : Fin n → Alph,
      validityWeight P₀
        (fun x y' ↦ @ite ℝ (τ ≤ c_θ x y') (Classical.propDecidable _) 1 0) q_δ x y *
        ((P_G y).real {x} - (P₀ y).real {x}) =
      (P_G y).real R - (P₀ y).real R := by
    rw [measureReal_set_eq_sum_indicator (P_G y) R, measureReal_set_eq_sum_indicator (P₀ y) R,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [hw x]
    by_cases hx : x ∈ R <;> simp [hx]
  rw [validityWeightedLift_def, hnum, hZ, thresholdSymbolicLift_def, symbolicLift_def,
    rareValidLift_def]

end ValidityWeighted

/-! ### Temperature decoding as a negative control -/

section TemperatureNegativeControl

/-- Boltzmann partition function `∑_z exp(-E(z) / T)` over a nonempty finite sequence space. -/
@[nolint defsWithUnderscore]
noncomputable def boltzmannPartition {Alph : Type*} {n : ℕ} [Fintype Alph]
    (E : (Fin n → Alph) → ℝ) (T : ℝ) : ℝ :=
  ∑ z : Fin n → Alph, Real.exp (-E z / T)

theorem boltzmannPartition_def {Alph : Type*} {n : ℕ} [Fintype Alph]
    (E : (Fin n → Alph) → ℝ) (T : ℝ) :
    boltzmannPartition E T = ∑ z : Fin n → Alph, Real.exp (-E z / T) := by
  rfl

theorem boltzmannPartition_pos {Alph : Type*} {n : ℕ} [Fintype Alph] [Nonempty Alph]
    (E : (Fin n → Alph) → ℝ) (T : ℝ) :
    0 < boltzmannPartition E T :=
  Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty

/-- Temperature-decoded Boltzmann PMF `P_T(x) = exp(-E(x) / T) / ∑_z exp(-E(z) / T)`. -/
@[nolint defsWithUnderscore]
noncomputable def boltzmannPMF {Alph : Type*} {n : ℕ} [Fintype Alph] [Nonempty Alph]
    (E : (Fin n → Alph) → ℝ) (T : ℝ) : PMF (Fin n → Alph) :=
  PMF.ofFintype
    (fun x ↦ ENNReal.ofReal (Real.exp (-E x / T) / boltzmannPartition E T))
    (by
      have hZ : 0 < boltzmannPartition E T := boltzmannPartition_pos E T
      rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ div_nonneg (Real.exp_nonneg _) hZ.le),
        ← Finset.sum_div, ← boltzmannPartition_def, div_self hZ.ne', ENNReal.ofReal_one])

/-- Temperature-decoded Boltzmann symbolic probability measure on `Fin n → Alph`. -/
@[nolint defsWithUnderscore]
noncomputable def boltzmannMeasure {Alph : Type*} {n : ℕ} [Fintype Alph] [Nonempty Alph]
    [MeasurableSpace Alph] (E : (Fin n → Alph) → ℝ) (T : ℝ) : Measure (Fin n → Alph) :=
  (boltzmannPMF E T).toMeasure

theorem boltzmannMeasure_def {Alph : Type*} {n : ℕ} [Fintype Alph] [Nonempty Alph]
    [MeasurableSpace Alph] (E : (Fin n → Alph) → ℝ) (T : ℝ) :
    boltzmannMeasure E T = (boltzmannPMF E T).toMeasure := by
  rfl

instance isProbabilityMeasure_boltzmannMeasure {Alph : Type*} {n : ℕ} [Fintype Alph]
    [Nonempty Alph] [MeasurableSpace Alph] (E : (Fin n → Alph) → ℝ) (T : ℝ) :
    IsProbabilityMeasure (boltzmannMeasure E T) := by
  rw [boltzmannMeasure_def]
  infer_instance

theorem boltzmannMeasure_real_singleton {Alph : Type*} {n : ℕ} [Fintype Alph] [Nonempty Alph]
    [MeasurableSpace Alph] [DiscreteMeasurableSpace Alph]
    (E : (Fin n → Alph) → ℝ) (T : ℝ) (x : Fin n → Alph) :
    (boltzmannMeasure E T).real {x} = Real.exp (-E x / T) / boltzmannPartition E T := by
  have hZ : 0 ≤ Real.exp (-E x / T) / boltzmannPartition E T :=
    div_nonneg (Real.exp_nonneg _) (boltzmannPartition_pos E T).le
  rw [boltzmannMeasure_def, measureReal_def,
    PMF.toMeasure_apply_singleton _ x (measurableSet_singleton x), boltzmannPMF,
    PMF.ofFintype_apply, ENNReal.toReal_ofReal hZ]

private lemma sum_fin_one_fun {α M : Type*} [Fintype α] [AddCommMonoid M]
    (f : (Fin 1 → α) → M) :
    ∑ x : Fin 1 → α, f x = ∑ a : α, f (fun _ ↦ a) := by
  refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) α) f (fun a ↦ f (fun _ ↦ a)) fun x ↦ ?_
  congr 1
  ext i
  fin_cases i
  rfl

/-- Temperature negative-control theorem: there exist an energy landscape `E` on three symbolic
outcomes (common valid, rare valid, rare invalid), two positive temperatures `0 < T_low < T_high`,
a baseline probability measure `P₀`, a graded validity score `v ∈ [0, 1]`, and a rare-tail
cutoff `q_δ` with `0 < Z_{0,δ}` such that raising temperature from `T_low` to `T_high` strictly
increases Shannon entropy while strictly decreasing validity-weighted rare-valid lift. -/
theorem exists_temperature_entropy_lift_divergence :
    ∃ (E : (Fin 1 → Fin 3) → ℝ) (T_low T_high : ℝ)
      (P₀ : Unit → Measure (Fin 1 → Fin 3))
      (v : (Fin 1 → Fin 3) → Unit → ℝ) (q_δ : Unit → ℝ),
      0 < T_low ∧ T_low < T_high ∧
      IsProbabilityMeasure (P₀ ()) ∧
      (∀ x, v x () ∈ Icc (0 : ℝ) 1) ∧
      0 < baselineWeightedMass P₀ v q_δ () ∧
      InformationTheory.shannonEntropyReal (boltzmannMeasure E T_low) <
        InformationTheory.shannonEntropyReal (boltzmannMeasure E T_high) ∧
      0 < validityWeightedLift (fun _ ↦ boltzmannMeasure E T_high) P₀ v q_δ () ∧
      validityWeightedLift (fun _ ↦ boltzmannMeasure E T_high) P₀ v q_δ () <
        validityWeightedLift (fun _ ↦ boltzmannMeasure E T_low) P₀ v q_δ () := by
  let E : (Fin 1 → Fin 3) → ℝ := fun x ↦ if x 0 = 1 then 0 else Real.log 2
  let T_low : ℝ := 1
  let T_high : ℝ := Real.log 2 / Real.log (10 / 7)
  let p₀_pmf : PMF (Fin 1 → Fin 3) :=
    PMF.ofFintype
      (fun x ↦ ENNReal.ofReal (if x 0 = 0 then (3 / 4 : ℝ) else (1 / 8 : ℝ)))
      (by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ ↦ by split_ifs <;> positivity),
          sum_fin_one_fun, Fin.sum_univ_three]
        norm_num)
  let P₀ : Unit → Measure (Fin 1 → Fin 3) := fun _ ↦ p₀_pmf.toMeasure
  let v : (Fin 1 → Fin 3) → Unit → ℝ := fun x _ ↦ if x 0 = 2 then 0 else 1
  let q_δ : Unit → ℝ := fun _ ↦ 1 / 4
  have hlog10_7_pos : 0 < Real.log (10 / 7) := Real.log_pos (by norm_num)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_lt : Real.log (10 / 7) < Real.log 2 :=
    Real.log_lt_log (by norm_num) (by norm_num)
  have hT_lt : T_low < T_high := (lt_div_iff₀ hlog10_7_pos).2 (by simpa [T_low] using hlog_lt)
  have hexp_neg_log2 : Real.exp (-Real.log 2) = 1 / 2 := by
    rw [Real.exp_neg, Real.exp_log two_pos]
    norm_num
  have hexp_low_ne : Real.exp (-Real.log 2 / T_low) = 1 / 2 := by
    simpa [T_low] using hexp_neg_log2
  have hexp_high_ne : Real.exp (-Real.log 2 / T_high) = 7 / 10 := by
    have hdiv : -Real.log 2 / T_high = Real.log (7 / 10) := by
      have h710 : Real.log (7 / 10 : ℝ) = -Real.log (10 / 7) := by
        rw [← inv_div, Real.log_inv]
      dsimp [T_high]
      rw [h710]
      field_simp [hlog2_pos.ne', hlog10_7_pos.ne']
    rw [hdiv, Real.exp_log (by norm_num)]
  have hZ_low : boltzmannPartition E T_low = 2 := by
    rw [boltzmannPartition_def, sum_fin_one_fun, Fin.sum_univ_three]
    simp only [E, T_low, div_one]
    norm_num [hexp_neg_log2]
  have hZ_high : boltzmannPartition E T_high = 12 / 5 := by
    rw [boltzmannPartition_def, sum_fin_one_fun, Fin.sum_univ_three]
    simp only [E]
    norm_num [hexp_high_ne]
  have hp_low_val : ∀ x : Fin 1 → Fin 3,
      (boltzmannMeasure E T_low).real {x} = if x 0 = 1 then 1 / 2 else 1 / 4 := by
    intro x
    rw [boltzmannMeasure_real_singleton, hZ_low]
    by_cases hx : x 0 = 1 <;> simp [E, T_low, hx, hexp_neg_log2]; norm_num
  have hp_high_val : ∀ x : Fin 1 → Fin 3,
      (boltzmannMeasure E T_high).real {x} = if x 0 = 1 then 5 / 12 else 7 / 24 := by
    intro x
    rw [boltzmannMeasure_real_singleton, hZ_high]
    by_cases hx : x 0 = 1 <;> simp [E, hx, hexp_high_ne]; norm_num
  have hP₀_val : ∀ x : Fin 1 → Fin 3,
      (P₀ ()).real {x} = if x 0 = 0 then 3 / 4 else 1 / 8 := by
    intro x
    have hnn : 0 ≤ (if x 0 = 0 then (3 / 4 : ℝ) else 1 / 8) := by split_ifs <;> positivity
    rw [measureReal_def, PMF.toMeasure_apply_singleton _ x (measurableSet_singleton x),
      PMF.ofFintype_apply, ENNReal.toReal_ofReal hnn]
  have hw_val : ∀ x : Fin 1 → Fin 3,
      validityWeight P₀ v q_δ x () = if x 0 = 1 then 1 else 0 := by
    intro x
    rw [validityWeight_def, hP₀_val x]
    have hx3 : x 0 = 0 ∨ x 0 = 1 ∨ x 0 = 2 := by omega
    rcases hx3 with hx | hx | hx <;> simp [v, q_δ, hx] <;> norm_num
  have hZ0 : baselineWeightedMass P₀ v q_δ () = 1 / 8 := by
    rw [baselineWeightedMass_def, sum_fin_one_fun, Fin.sum_univ_three]
    simp [hw_val, hP₀_val]
  have hlift_low :
      validityWeightedLift (fun _ ↦ boltzmannMeasure E T_low) P₀ v q_δ () = 3 := by
    rw [validityWeightedLift_def, hZ0, sum_fin_one_fun, Fin.sum_univ_three]
    simp [hw_val, hp_low_val, hP₀_val]
    norm_num
  have hlift_high :
      validityWeightedLift (fun _ ↦ boltzmannMeasure E T_high) P₀ v q_δ () = 7 / 3 := by
    rw [validityWeightedLift_def, hZ0, sum_fin_one_fun, Fin.sum_univ_three]
    simp [hw_val, hp_high_val, hP₀_val]
    norm_num
  have hent : InformationTheory.shannonEntropyReal (boltzmannMeasure E T_low) <
      InformationTheory.shannonEntropyReal (boltzmannMeasure E T_high) := by
    rw [boltzmannMeasure_def, boltzmannMeasure_def,
      InformationTheory.shannonEntropyReal_toMeasure,
      InformationTheory.shannonEntropyReal_toMeasure]
    let p_low := boltzmannPMF E T_low
    let p_high := boltzmannPMF E T_high
    let p_unif := PMF.uniformFintype (Fin 1 → Fin 3)
    have hcard : Fintype.card (Fin 1 → Fin 3) = 3 := by simp
    have hpl_real : ∀ x, (p_low x).toReal = (boltzmannMeasure E T_low).real {x} := fun x ↦ by
      rw [boltzmannMeasure_def, measureReal_def,
        PMF.toMeasure_apply_singleton _ x (measurableSet_singleton x)]
    have hph_real : ∀ x, (p_high x).toReal = (boltzmannMeasure E T_high).real {x} := fun x ↦ by
      rw [boltzmannMeasure_def, measureReal_def,
        PMF.toMeasure_apply_singleton _ x (measurableSet_singleton x)]
    have hpu_real : ∀ x, (p_unif x).toReal = 1 / 3 := fun _ ↦ by
      change ((Fintype.card (Fin 1 → Fin 3) : ℝ≥0∞)⁻¹).toReal = 1 / 3
      rw [hcard]
      norm_num
    have hne_unif : p_low ≠ p_unif := by
      intro heq
      have h1 := congrArg (fun p : PMF (Fin 1 → Fin 3) ↦ (p (fun _ ↦ 1)).toReal) heq
      have hl : (p_low (fun _ ↦ 1)).toReal = 1 / 2 := by
        rw [hpl_real, hp_low_val]
        simp
      have hu : (p_unif (fun _ ↦ 1)).toReal = 1 / 3 := hpu_real (fun _ ↦ 1)
      linarith
    have hlt_log : InformationTheory.pmfShannonEntropyReal p_low <
        InformationTheory.pmfShannonEntropyReal p_unif := by
      have hle := InformationTheory.pmfShannonEntropyReal_le_log_card p_low
      have hne : InformationTheory.pmfShannonEntropyReal p_low ≠
          Real.log (Fintype.card (Fin 1 → Fin 3)) :=
        fun h ↦ hne_unif ((InformationTheory.pmfShannonEntropyReal_eq_log_card_iff p_low).1 h)
      have hunif_H : InformationTheory.pmfShannonEntropyReal p_unif =
          Real.log (Fintype.card (Fin 1 → Fin 3)) :=
        (InformationTheory.pmfShannonEntropyReal_eq_log_card_iff p_unif).2 rfl
      rw [hunif_H]
      exact lt_of_le_of_ne hle hne
    have hab : (2⁻¹ : ℝ≥0) + 2⁻¹ = 1 := by ext; norm_num
    have hcoe : ((2⁻¹ : ℝ≥0) : ℝ) = 1 / 2 := by norm_num
    have hmix_eq : p_high = p_low.mix hab p_unif := by
      ext x
      refine (ENNReal.toReal_eq_toReal_iff' (p_high.apply_ne_top x)
        ((p_low.mix hab p_unif).apply_ne_top x)).1 ?_
      rw [PMF.mix_apply, ENNReal.toReal_add
          (ENNReal.mul_ne_top ENNReal.coe_ne_top (p_low.apply_ne_top x))
          (ENNReal.mul_ne_top ENNReal.coe_ne_top (p_unif.apply_ne_top x)),
        ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.coe_toReal,
        hpl_real x, hpu_real x, hph_real x, hp_low_val x, hp_high_val x, hcoe]
      by_cases hx : x 0 = 1 <;> simp [hx] <;> norm_num
    have hmix_le :=
      InformationTheory.add_mul_pmfShannonEntropyReal_le_mix hab p_low p_unif
    rw [← hmix_eq, hcoe] at hmix_le
    linarith
  refine ⟨E, T_low, T_high, P₀, v, q_δ, zero_lt_one, hT_lt, inferInstance, ?_, ?_, hent, ?_, ?_⟩
  · intro x
    by_cases hx : x 0 = 2 <;> simp [v, hx]
  · linarith [hZ0]
  · linarith [hlift_high]
  · linarith [hlift_high, hlift_low]

end TemperatureNegativeControl

/-! ### Set-level log-lift, Jensen gap, structured bit-lift, and sentence-scale scaling -/

section SetLogLiftAndSentenceScale

/-- Set-level symbolic log-lift `λ_{δ,n}(G | y) = log (P_G(R(y) | y) / P₀(R(y) | y))`. -/
@[nolint defsWithUnderscore]
noncomputable def setLogLift {Alph Y : Type*} {n : ℕ} [MeasurableSpace (Fin n → Alph)]
    (P_G P₀ : Y → Measure (Fin n → Alph)) (R : Y → Set (Fin n → Alph)) (y : Y) : ℝ :=
  Real.log ((P_G y).real (R y) / (P₀ y).real (R y))

theorem setLogLift_def {Alph Y : Type*} {n : ℕ} [MeasurableSpace (Fin n → Alph)]
    (P_G P₀ : Y → Measure (Fin n → Alph)) (R : Y → Set (Fin n → Alph)) (y : Y) :
    setLogLift P_G P₀ R y = Real.log ((P_G y).real (R y) / (P₀ y).real (R y)) := by rfl

/-- Exact set-level identity `λ_{δ,n}(G | y) = log (1 + I_{δ,n}(G | y))` when
`0 < P₀(R(y) | y)`. -/
theorem setLogLift_eq_log_one_add_symbolicLift {Alph Y : Type*} {n : ℕ}
    [MeasurableSpace (Fin n → Alph)] (P_G P₀ : Y → Measure (Fin n → Alph))
    (R : Y → Set (Fin n → Alph)) {y : Y} (hP₀ : 0 < (P₀ y).real (R y)) :
    setLogLift P_G P₀ R y = Real.log (1 + symbolicLift P_G P₀ R y) := by
  rw [setLogLift_def, symbolicLift_def, one_add_rareValidLift (P_G y) (P₀ y) hP₀.ne']

/-- Inverse identity `I_{δ,n}(G | y) = exp (λ_{δ,n}(G | y)) - 1` when both `P₀` and `P_G` assign
positive probability mass to `R(y)`. -/
theorem symbolicLift_eq_exp_setLogLift_sub_one {Alph Y : Type*} {n : ℕ}
    [MeasurableSpace (Fin n → Alph)] (P_G P₀ : Y → Measure (Fin n → Alph))
    (R : Y → Set (Fin n → Alph)) {y : Y}
    (hP₀ : 0 < (P₀ y).real (R y)) (hP_G : 0 < (P_G y).real (R y)) :
    symbolicLift P_G P₀ R y = Real.exp (setLogLift P_G P₀ R y) - 1 := by
  rw [setLogLift_def, Real.exp_log (div_pos hP_G hP₀), symbolicLift_def,
    rareValidLift_eq_div_sub_one (P_G y) (P₀ y) hP₀.ne']

/-- Pointwise log-lift conditionally averaged over `R_fin y` under `P_G(· | R_fin y, y)`. -/
@[nolint defsWithUnderscore]
noncomputable def condPointwiseLogLift {Alph Y : Type*} {n : ℕ}
    [MeasurableSpace (Fin n → Alph)] (P_G P₀ : Y → Measure (Fin n → Alph))
    (R_fin : Y → Finset (Fin n → Alph)) (y : Y) : ℝ :=
  ∑ x ∈ R_fin y,
    ((P_G y).real {x} / (P_G y).real (R_fin y : Set (Fin n → Alph))) *
      Real.log ((P_G y).real {x} / (P₀ y).real {x})

theorem condPointwiseLogLift_def {Alph Y : Type*} {n : ℕ}
    [MeasurableSpace (Fin n → Alph)] (P_G P₀ : Y → Measure (Fin n → Alph))
    (R_fin : Y → Finset (Fin n → Alph)) (y : Y) :
    condPointwiseLogLift P_G P₀ R_fin y =
      ∑ x ∈ R_fin y,
        ((P_G y).real {x} / (P_G y).real (R_fin y : Set (Fin n → Alph))) *
          Real.log ((P_G y).real {x} / (P₀ y).real {x}) := by rfl

/-- Exact Jensen gap decomposition: `condPointwiseLogLift - setLogLift` equals the discrete KL
divergence on `R_fin y` between the conditional generator distribution and the conditional
baseline distribution. -/
theorem condPointwiseLogLift_sub_setLogLift_eq_discreteKLDiv {Alph Y : Type*} {n : ℕ}
    [MeasurableSpace Alph] [DiscreteMeasurableSpace Alph]
    (P_G P₀ : Y → Measure (Fin n → Alph)) (R_fin : Y → Finset (Fin n → Alph)) {y : Y}
    [IsFiniteMeasure (P_G y)]
    (hG_pos : 0 < (P_G y).real (R_fin y : Set (Fin n → Alph)))
    (h0_pos : 0 < (P₀ y).real (R_fin y : Set (Fin n → Alph)))
    (hsupp : ∀ x ∈ R_fin y, (P₀ y).real {x} = 0 → (P_G y).real {x} = 0) :
    condPointwiseLogLift P_G P₀ R_fin y -
      setLogLift P_G P₀ (fun y' ↦ (R_fin y' : Set (Fin n → Alph))) y =
      InformationTheory.discreteKLDiv
        (fun x : R_fin y ↦
          (P_G y).real {x.1} / (P_G y).real (R_fin y : Set (Fin n → Alph)))
        (fun x : R_fin y ↦
          (P₀ y).real {x.1} / (P₀ y).real (R_fin y : Set (Fin n → Alph))) := by
  classical
  let S := R_fin y
  let mG := (P_G y).real (S : Set (Fin n → Alph))
  let m0 := (P₀ y).real (S : Set (Fin n → Alph))
  have hsum_p : ∑ x ∈ S, (P_G y).real {x} / mG = 1 := by
    rw [← Finset.sum_div, ← measureReal_coe_finset (P_G y) S, div_self hG_pos.ne']
  have hset : setLogLift P_G P₀ (fun y' ↦ (R_fin y' : Set (Fin n → Alph))) y =
      ∑ x ∈ S, ((P_G y).real {x} / mG) * Real.log (mG / m0) := by
    rw [← Finset.sum_mul, hsum_p, one_mul, setLogLift_def]
  rw [condPointwiseLogLift_def, hset, ← Finset.sum_sub_distrib,
    InformationTheory.discreteKLDiv_eq_sum, Finset.univ_eq_attach,
    ← Finset.sum_attach S (fun x ↦
      ((P_G y).real {x} / mG) * Real.log ((P_G y).real {x} / (P₀ y).real {x}) -
        ((P_G y).real {x} / mG) * Real.log (mG / m0))]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hp0 : (P_G y).real {x.1} = 0
  · simp [hp0]
  · have hp_pos : 0 < (P_G y).real {x.1} := lt_of_le_of_ne measureReal_nonneg (Ne.symm hp0)
    have hq0 : (P₀ y).real {x.1} ≠ 0 := mt (hsupp x.1 x.2) hp0
    have hq_pos : 0 < (P₀ y).real {x.1} := lt_of_le_of_ne measureReal_nonneg (Ne.symm hq0)
    have hdiv : ((P_G y).real {x.1} / mG) / ((P₀ y).real {x.1} / m0) =
        ((P_G y).real {x.1} / (P₀ y).real {x.1}) / (mG / m0) := by
      field_simp [hG_pos.ne', h0_pos.ne', hq0]
    rw [hdiv, Real.log_div (div_pos hp_pos hq_pos).ne' (div_pos hG_pos h0_pos).ne', mul_sub]

/-- Set-level log-lift never exceeds conditionally averaged pointwise log-lift on `R_fin y`. -/
theorem setLogLift_le_condPointwiseLogLift {Alph Y : Type*} {n : ℕ}
    [MeasurableSpace Alph] [DiscreteMeasurableSpace Alph]
    (P_G P₀ : Y → Measure (Fin n → Alph)) (R_fin : Y → Finset (Fin n → Alph)) {y : Y}
    [IsFiniteMeasure (P_G y)] [IsFiniteMeasure (P₀ y)]
    (hG_pos : 0 < (P_G y).real (R_fin y : Set (Fin n → Alph)))
    (h0_pos : 0 < (P₀ y).real (R_fin y : Set (Fin n → Alph)))
    (hsupp : ∀ x ∈ R_fin y, (P₀ y).real {x} = 0 → (P_G y).real {x} = 0) :
    setLogLift P_G P₀ (fun y' ↦ (R_fin y' : Set (Fin n → Alph))) y ≤
      condPointwiseLogLift P_G P₀ R_fin y := by
  classical
  have hdiff :=
    condPointwiseLogLift_sub_setLogLift_eq_discreteKLDiv P_G P₀ R_fin hG_pos h0_pos hsupp
  have hkl_nn : 0 ≤ InformationTheory.discreteKLDiv
      (fun x : R_fin y ↦
        (P_G y).real {x.1} / (P_G y).real (R_fin y : Set (Fin n → Alph)))
      (fun x : R_fin y ↦
        (P₀ y).real {x.1} / (P₀ y).real (R_fin y : Set (Fin n → Alph))) := by
    refine InformationTheory.discreteKLDiv_nonneg
      (fun x ↦ div_nonneg measureReal_nonneg hG_pos.le)
      (fun x ↦ div_nonneg measureReal_nonneg h0_pos.le) ?_ ?_ ?_
    · rw [Finset.univ_eq_attach,
        Finset.sum_attach (R_fin y) (fun z ↦
          (P_G y).real {z} / (P_G y).real (R_fin y : Set (Fin n → Alph))),
        ← Finset.sum_div, ← measureReal_coe_finset (P_G y) (R_fin y), div_self hG_pos.ne']
    · rw [Finset.univ_eq_attach,
        Finset.sum_attach (R_fin y) (fun z ↦
          (P₀ y).real {z} / (P₀ y).real (R_fin y : Set (Fin n → Alph))),
        ← Finset.sum_div, ← measureReal_coe_finset (P₀ y) (R_fin y), div_self h0_pos.ne']
    · intro x hqx
      rcases div_eq_zero_iff.1 hqx with h0 | hm0
      · simp [hsupp x.1 x.2 h0]
      · exact absurd hm0 h0_pos.ne'
  linarith

/-- When the likelihood ratio `P_G({x} | y) / P₀({x} | y)` is constant (`= c`) across `R_fin y`,
conditionally averaged pointwise log-lift equals `setLogLift`. -/
theorem condPointwiseLogLift_eq_setLogLift_of_const_ratio {Alph Y : Type*} {n : ℕ}
    [MeasurableSpace Alph] [DiscreteMeasurableSpace Alph]
    (P_G P₀ : Y → Measure (Fin n → Alph)) (R_fin : Y → Finset (Fin n → Alph)) {y : Y} {c : ℝ}
    [IsFiniteMeasure (P_G y)] [IsFiniteMeasure (P₀ y)]
    (hG_pos : 0 < (P_G y).real (R_fin y : Set (Fin n → Alph)))
    (h0_pos : 0 < (P₀ y).real (R_fin y : Set (Fin n → Alph)))
    (hratio : ∀ x ∈ R_fin y, (P_G y).real {x} = c * (P₀ y).real {x}) :
    condPointwiseLogLift P_G P₀ R_fin y =
      setLogLift P_G P₀ (fun y' ↦ (R_fin y' : Set (Fin n → Alph))) y := by
  have hmG : (P_G y).real (R_fin y : Set (Fin n → Alph)) =
      c * (P₀ y).real (R_fin y : Set (Fin n → Alph)) := by
    rw [measureReal_coe_finset (P_G y) (R_fin y), measureReal_coe_finset (P₀ y) (R_fin y),
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun x hx ↦ hratio x hx
  have hc_ne : c ≠ 0 := fun hc0 ↦ by
    rw [hc0, zero_mul] at hmG
    exact hG_pos.ne' hmG
  have hsupp : ∀ x ∈ R_fin y, (P₀ y).real {x} = 0 → (P_G y).real {x} = 0 := by
    intro x hx h0
    rw [hratio x hx, h0, mul_zero]
  have hdiff :=
    condPointwiseLogLift_sub_setLogLift_eq_discreteKLDiv P_G P₀ R_fin hG_pos h0_pos hsupp
  have hpq : (fun x : R_fin y ↦
      (P_G y).real {x.1} / (P_G y).real (R_fin y : Set (Fin n → Alph))) =
      (fun x : R_fin y ↦
        (P₀ y).real {x.1} / (P₀ y).real (R_fin y : Set (Fin n → Alph))) := by
    ext x
    rw [hratio x.1 x.2, hmG, mul_div_mul_left _ _ hc_ne]
  rw [hpq, InformationTheory.discreteKLDiv_self] at hdiff
  linarith

/-- Strict Jensen-gap witness: there exist probability measures `P_G` and `P₀` on `Fin 1 → Fin 3`
and a proper rare-valid subset `R_fin` (`0 < P₀(R_fin) < 1`) with non-constant likelihood ratio
such that `setLogLift < condPointwiseLogLift`. -/
theorem exists_setLogLift_lt_condPointwiseLogLift :
    ∃ (P_G P₀ : Unit → Measure (Fin 1 → Fin 3))
      (R_fin : Unit → Finset (Fin 1 → Fin 3)),
      IsProbabilityMeasure (P_G ()) ∧
      IsProbabilityMeasure (P₀ ()) ∧
      (P₀ ()).real (R_fin () : Set (Fin 1 → Fin 3)) ∈ Ioo (0 : ℝ) 1 ∧
      0 < (P_G ()).real (R_fin () : Set (Fin 1 → Fin 3)) ∧
      setLogLift P_G P₀ (fun y ↦ (R_fin y : Set (Fin 1 → Fin 3))) () <
        condPointwiseLogLift P_G P₀ R_fin () := by
  let x₀ : Fin 1 → Fin 3 := fun _ ↦ 0
  let x₁ : Fin 1 → Fin 3 := fun _ ↦ 1
  let pG_pmf : PMF (Fin 1 → Fin 3) :=
    PMF.ofFintype
      (fun x ↦ ENNReal.ofReal
        (if x 0 = 0 then (3 / 8 : ℝ) else if x 0 = 1 then 1 / 8 else 1 / 2))
      (by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ ↦ by split_ifs <;> positivity),
          sum_fin_one_fun, Fin.sum_univ_three]
        norm_num)
  let p0_pmf : PMF (Fin 1 → Fin 3) :=
    PMF.ofFintype
      (fun x ↦ ENNReal.ofReal
        (if x 0 = 0 then (1 / 4 : ℝ) else if x 0 = 1 then 1 / 4 else 1 / 2))
      (by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ ↦ by split_ifs <;> positivity),
          sum_fin_one_fun, Fin.sum_univ_three]
        norm_num)
  let P_G : Unit → Measure (Fin 1 → Fin 3) := fun _ ↦ pG_pmf.toMeasure
  let P₀ : Unit → Measure (Fin 1 → Fin 3) := fun _ ↦ p0_pmf.toMeasure
  let R_fin : Unit → Finset (Fin 1 → Fin 3) := fun _ ↦ {x₀, x₁}
  have hx01 : x₀ ≠ x₁ := by
    intro h
    have := congrFun h 0
    norm_num [x₀, x₁] at this
  have hPG_val : ∀ x : Fin 1 → Fin 3,
      (P_G ()).real {x} = if x 0 = 0 then 3 / 8 else if x 0 = 1 then 1 / 8 else 1 / 2 := by
    intro x
    have hnn : 0 ≤ (if x 0 = 0 then (3 / 8 : ℝ) else if x 0 = 1 then 1 / 8 else 1 / 2) := by
      split_ifs <;> positivity
    rw [measureReal_def, PMF.toMeasure_apply_singleton _ x (measurableSet_singleton x),
      PMF.ofFintype_apply, ENNReal.toReal_ofReal hnn]
  have hP0_val : ∀ x : Fin 1 → Fin 3,
      (P₀ ()).real {x} = if x 0 = 0 then 1 / 4 else if x 0 = 1 then 1 / 4 else 1 / 2 := by
    intro x
    have hnn : 0 ≤ (if x 0 = 0 then (1 / 4 : ℝ) else if x 0 = 1 then 1 / 4 else 1 / 2) := by
      split_ifs <;> positivity
    rw [measureReal_def, PMF.toMeasure_apply_singleton _ x (measurableSet_singleton x),
      PMF.ofFintype_apply, ENNReal.toReal_ofReal hnn]
  have hmG : (P_G ()).real (R_fin () : Set (Fin 1 → Fin 3)) = 1 / 2 := by
    rw [measureReal_coe_finset (P_G ()) (R_fin ()), Finset.sum_pair hx01,
      hPG_val x₀, hPG_val x₁]
    simp [x₀, x₁]
    norm_num
  have hm0 : (P₀ ()).real (R_fin () : Set (Fin 1 → Fin 3)) = 1 / 2 := by
    rw [measureReal_coe_finset (P₀ ()) (R_fin ()), Finset.sum_pair hx01,
      hP0_val x₀, hP0_val x₁]
    simp [x₀, x₁]
    norm_num
  have hset0 : setLogLift P_G P₀ (fun y ↦ (R_fin y : Set (Fin 1 → Fin 3))) () = 0 := by
    rw [setLogLift_def, hmG, hm0]
    norm_num
  have hcond : condPointwiseLogLift P_G P₀ R_fin () = (1 / 4) * Real.log (27 / 16) := by
    rw [condPointwiseLogLift_def, hmG, Finset.sum_pair hx01,
      hPG_val x₀, hPG_val x₁, hP0_val x₀, hP0_val x₁]
    simp only [x₀, x₁, Fin.isValue, ↓reduceIte, one_ne_zero]
    have h1 : (3 / 8 : ℝ) / (1 / 2) = 3 / 4 := by norm_num
    have h2 : (3 / 8 : ℝ) / (1 / 4) = 3 / 2 := by norm_num
    have h3 : (1 / 8 : ℝ) / (1 / 2) = 1 / 4 := by norm_num
    have h4 : (1 / 8 : ℝ) / (1 / 4) = 1 / 2 := by norm_num
    rw [h1, h2, h3, h4]
    calc
      (3 / 4 : ℝ) * Real.log (3 / 2) + (1 / 4) * Real.log (1 / 2)
          = (1 / 4) * ((3 : ℕ) * Real.log (3 / 2) + Real.log (1 / 2)) := by
            push_cast
            ring
      _ = (1 / 4) * (Real.log ((3 / 2 : ℝ) ^ 3) + Real.log (1 / 2)) := by
            rw [← Real.log_pow]
      _ = (1 / 4) * Real.log ((3 / 2 : ℝ) ^ 3 * (1 / 2)) := by
            rw [← Real.log_mul (by norm_num) (by norm_num)]
      _ = (1 / 4) * Real.log (27 / 16) := by norm_num
  refine ⟨P_G, P₀, R_fin, inferInstance, inferInstance, ?_, ?_, ?_⟩
  · rw [hm0]
    exact ⟨by norm_num, by norm_num⟩
  · rw [hmG]
    norm_num
  · rw [hset0, hcond]
    exact mul_pos (by norm_num) (Real.log_pos (by norm_num))

/-- Per-symbol structured set-level log-lift in bits:
`Δℓ_{δ,n}(G | y) = λ_{δ,n}(G | y) / (n * log 2)`. -/
@[nolint defsWithUnderscore]
noncomputable def structuredBitLift {Alph Y : Type*} {n : ℕ} [MeasurableSpace (Fin n → Alph)]
    (P_G P₀ : Y → Measure (Fin n → Alph)) (R : Y → Set (Fin n → Alph)) (y : Y) : ℝ :=
  setLogLift P_G P₀ R y / ((n : ℝ) * Real.log 2)

theorem structuredBitLift_def {Alph Y : Type*} {n : ℕ} [MeasurableSpace (Fin n → Alph)]
    (P_G P₀ : Y → Measure (Fin n → Alph)) (R : Y → Set (Fin n → Alph)) (y : Y) :
    structuredBitLift P_G P₀ R y = setLogLift P_G P₀ R y / ((n : ℝ) * Real.log 2) := by
  rfl

/-- Structured bit-lift decomposition of the single-logarithmic scale:
`logLiftScale (symbolicLift P_G P₀ R y) = n * structuredBitLift P_G P₀ R y * log₁₀ 2` for `0 < n`
and `0 < P₀(R(y) | y)`. -/
theorem logLiftScale_symbolicLift_eq_structuredBitLift {Alph Y : Type*} {n : ℕ}
    [MeasurableSpace (Fin n → Alph)] (P_G P₀ : Y → Measure (Fin n → Alph))
    (R : Y → Set (Fin n → Alph)) {y : Y} (hn : 0 < n) (hP₀ : 0 < (P₀ y).real (R y)) :
    logLiftScale (symbolicLift P_G P₀ R y) =
      (n : ℝ) * structuredBitLift P_G P₀ R y * Real.logb 10 2 := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  rw [logLiftScale_def, symbolicLift_def, rareValidLift_add_one (P_G y) (P₀ y) hP₀.ne',
    structuredBitLift_def, setLogLift_def, Real.logb, Real.logb]
  field_simp [hn_ne, hlog2]

private lemma sentenceScale_div_delta_star (q_G N_G N_V : ℝ) :
    q_G / (N_G / N_V) = q_G * (N_V / N_G) := by
  rw [div_eq_mul_inv, inv_div]

/-- Sentence-scale rare-valid amplification under baseline target fraction `δ_* = N_G / N_V`:
`rareValidLift P P₀ G_star + 1 = q_G / (N_G / N_V)` and equals `q_G * (N_V / N_G)`. -/
theorem sentenceScale_amplification_eq {Ω : Type*} [MeasurableSpace Ω]
    {P P₀ : Measure Ω} {G_star : Set Ω} {q_G N_G N_V : ℝ}
    (hNG : 0 < N_G) (hNV : 0 < N_V)
    (hP₀ : P₀.real G_star = N_G / N_V) (hP : P.real G_star = q_G) :
    rareValidLift P P₀ G_star + 1 = q_G / (N_G / N_V) ∧
      rareValidLift P P₀ G_star + 1 = q_G * (N_V / N_G) := by
  have hne : P₀.real G_star ≠ 0 := by
    rw [hP₀]
    exact (div_pos hNG hNV).ne'
  have h1 : rareValidLift P P₀ G_star + 1 = q_G / (N_G / N_V) := by
    rw [rareValidLift_add_one P P₀ hne, hP, hP₀]
  exact ⟨h1, h1.trans (sentenceScale_div_delta_star q_G N_G N_V)⟩

/-- Unit-target-probability human calibration `rareValidLift P_H P₀ G_star + 1 = N_V / N_G`. -/
theorem sentenceScale_human_amplification {Ω : Type*} [MeasurableSpace Ω]
    {P_H P₀ : Measure Ω} {G_star : Set Ω} {N_G N_V : ℝ}
    (hNG : 0 < N_G) (hNV : 0 < N_V)
    (hP₀ : P₀.real G_star = N_G / N_V) (hPH : P_H.real G_star = 1) :
    rareValidLift P_H P₀ G_star + 1 = N_V / N_G := by
  simpa using (sentenceScale_amplification_eq hNG hNV hP₀ hPH).2

/-- Equivalence between the logarithmic entropy-rate support-ratio ansatz
`log₂ (q_ai / q_H) = n_star * (H_ai - H_H) + ρ` and `q_ai = q_H * 2^(n_star * (H_ai - H_H) + ρ)`
for `0 < q_ai` and `0 < q_H`. -/
theorem entropy_support_ratio_iff {q_ai q_H n_star H_ai H_H ρ : ℝ}
    (hq_ai : 0 < q_ai) (hq_H : 0 < q_H) :
    Real.logb 2 (q_ai / q_H) = n_star * (H_ai - H_H) + ρ ↔
      q_ai = q_H * (2 : ℝ) ^ (n_star * (H_ai - H_H) + ρ) := by
  rw [Real.logb_eq_iff_rpow_eq (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1)
    (div_pos hq_ai hq_H)]
  constructor
  · intro h
    calc
      q_ai = (q_ai / q_H) * q_H := (div_mul_cancel₀ q_ai hq_H.ne').symm
      _ = q_H * (2 : ℝ) ^ (n_star * (H_ai - H_H) + ρ) := by rw [← h, mul_comm]
  · intro h
    rw [h, mul_div_cancel_left₀ _ hq_H.ne']

/-- Entropy-rate-corrected sentence-scale amplification factor
`q_H * (N_V / N_G) * 2^(n_star * (H_ai - H_H) + ρ)`. -/
@[nolint defsWithUnderscore]
noncomputable def entropyCorrectedAmplification
    (N_V N_G q_H n_star H_ai H_H ρ : ℝ) : ℝ :=
  q_H * (N_V / N_G) * (2 : ℝ) ^ (n_star * (H_ai - H_H) + ρ)

theorem entropyCorrectedAmplification_def (N_V N_G q_H n_star H_ai H_H ρ : ℝ) :
    entropyCorrectedAmplification N_V N_G q_H n_star H_ai H_H ρ =
      q_H * (N_V / N_G) * (2 : ℝ) ^ (n_star * (H_ai - H_H) + ρ) := by
  rfl

/-- Combining the cardinality baseline `δ_* = N_G / N_V` with the entropy-rate support-ratio
ansatz yields `rareValidLift P_ai P₀ G_star + 1 = entropyCorrectedAmplification ...`. -/
theorem sentenceScale_ai_amplification_of_entropy_ansatz {Ω : Type*} [MeasurableSpace Ω]
    {P_ai P₀ : Measure Ω} {G_star : Set Ω} {q_ai q_H N_V N_G n_star H_ai H_H ρ : ℝ}
    (hNG : 0 < N_G) (hNV : 0 < N_V) (hq_ai : 0 < q_ai) (hq_H : 0 < q_H)
    (hP₀ : P₀.real G_star = N_G / N_V) (hPai : P_ai.real G_star = q_ai)
    (hansatz : Real.logb 2 (q_ai / q_H) = n_star * (H_ai - H_H) + ρ) :
    rareValidLift P_ai P₀ G_star + 1 =
      entropyCorrectedAmplification N_V N_G q_H n_star H_ai H_H ρ := by
  have hq_eq := (entropy_support_ratio_iff hq_ai hq_H).1 hansatz
  rw [(sentenceScale_amplification_eq hNG hNV hP₀ hPai).2, hq_eq,
    entropyCorrectedAmplification_def]
  ring

/-- When `H_ai < H_H` and `ρ = 0`, increasing the sentence-scale length `n_star` strictly
decreases `entropyCorrectedAmplification`. -/
theorem strictAnti_entropyCorrectedAmplification {N_V N_G q_H H_ai H_H : ℝ}
    (hNV : 0 < N_V) (hNG : 0 < N_G) (hq_H : 0 < q_H) (hH : H_ai < H_H) :
    StrictAnti (fun n_star ↦ entropyCorrectedAmplification N_V N_G q_H n_star H_ai H_H 0) := by
  intro n₁ n₂ hn
  dsimp only
  rw [entropyCorrectedAmplification_def, entropyCorrectedAmplification_def, add_zero, add_zero]
  have hdiff : H_ai - H_H < 0 := sub_neg.2 hH
  have hexp : n₂ * (H_ai - H_H) < n₁ * (H_ai - H_H) := mul_lt_mul_of_neg_right hn hdiff
  have hrpow : (2 : ℝ) ^ (n₂ * (H_ai - H_H)) < (2 : ℝ) ^ (n₁ * (H_ai - H_H)) :=
    Real.rpow_lt_rpow_of_exponent_lt one_lt_two hexp
  exact mul_lt_mul_of_pos_left hrpow (mul_pos hq_H (div_pos hNV hNG))

end SetLogLiftAndSentenceScale

/-! ### Algorithmic-complexity interpretation -/

section AlgorithmicInterpretation

/-- Normalizing partition sum `∑_{z ∈ Alph^n} M(z)` over sequences of length `n` in a finite
alphabet `Alph`. -/
@[nolint defsWithUnderscore]
noncomputable def normalizedSemimeasureSum {Alph : Type*} [Fintype Alph] {n : ℕ}
    (M : (Fin n → Alph) → ℝ) : ℝ :=
  ∑ z : Fin n → Alph, M z

theorem normalizedSemimeasureSum_def {Alph : Type*} [Fintype Alph] {n : ℕ}
    (M : (Fin n → Alph) → ℝ) :
    normalizedSemimeasureSum M = ∑ z : Fin n → Alph, M z := by
  rfl

/-- Normalized finite-alphabet semimeasure PMF `M_n(x) = M(x) / ∑_{z ∈ Alph^n} M(z)` over
`Fin n → Alph` for any nonnegative weight function `M` with positive total mass on `Alph^n`. -/
@[nolint defsWithUnderscore]
noncomputable def normalizedSemimeasurePMF {Alph : Type*} [Fintype Alph] {n : ℕ}
    (M : (Fin n → Alph) → ℝ) (hM_nonneg : ∀ x, 0 ≤ M x)
    (hM_pos : 0 < ∑ z : Fin n → Alph, M z) : PMF (Fin n → Alph) :=
  PMF.ofFintype
    (fun x ↦ ENNReal.ofReal (M x / normalizedSemimeasureSum M))
    (by
      have hZ : 0 < normalizedSemimeasureSum M := hM_pos
      rw [← ENNReal.ofReal_sum_of_nonneg (fun z _ ↦ div_nonneg (hM_nonneg z) hZ.le),
        ← Finset.sum_div, ← normalizedSemimeasureSum_def, div_self hZ.ne', ENNReal.ofReal_one])

theorem normalizedSemimeasurePMF_apply {Alph : Type*} [Fintype Alph] {n : ℕ}
    (M : (Fin n → Alph) → ℝ) (hM_nonneg : ∀ x, 0 ≤ M x)
    (hM_pos : 0 < ∑ z : Fin n → Alph, M z) (x : Fin n → Alph) :
    normalizedSemimeasurePMF M hM_nonneg hM_pos x =
      ENNReal.ofReal (M x / normalizedSemimeasureSum M) := by
  simp [normalizedSemimeasurePMF]

/-- Normalized finite-alphabet semimeasure probability measure
`M_n(x) = M(x) / ∑_{z ∈ Alph^n} M(z)` on `Fin n → Alph`. -/
@[nolint defsWithUnderscore]
noncomputable def normalizedSemimeasurePrior {Alph : Type*} [Fintype Alph] [MeasurableSpace Alph]
    {n : ℕ} (M : (Fin n → Alph) → ℝ) (hM_nonneg : ∀ x, 0 ≤ M x)
    (hM_pos : 0 < ∑ z : Fin n → Alph, M z) : Measure (Fin n → Alph) :=
  (normalizedSemimeasurePMF M hM_nonneg hM_pos).toMeasure

theorem normalizedSemimeasurePrior_def {Alph : Type*} [Fintype Alph] [MeasurableSpace Alph] {n : ℕ}
    (M : (Fin n → Alph) → ℝ) (hM_nonneg : ∀ x, 0 ≤ M x)
    (hM_pos : 0 < ∑ z : Fin n → Alph, M z) :
    normalizedSemimeasurePrior M hM_nonneg hM_pos =
      (normalizedSemimeasurePMF M hM_nonneg hM_pos).toMeasure := by
  rfl

instance isProbabilityMeasure_normalizedSemimeasurePrior {Alph : Type*} [Fintype Alph]
    [MeasurableSpace Alph] {n : ℕ} (M : (Fin n → Alph) → ℝ) (hM_nonneg : ∀ x, 0 ≤ M x)
    (hM_pos : 0 < ∑ z : Fin n → Alph, M z) :
    IsProbabilityMeasure (normalizedSemimeasurePrior M hM_nonneg hM_pos) := by
  rw [normalizedSemimeasurePrior_def]
  infer_instance

/-- Singleton probability formula `M_n({x}) = M(x) / ∑_{z ∈ Alph^n} M(z)`. -/
theorem normalizedSemimeasurePrior_real_singleton {Alph : Type*} [Fintype Alph]
    [MeasurableSpace Alph] [DiscreteMeasurableSpace Alph] {n : ℕ} (M : (Fin n → Alph) → ℝ)
    (hM_nonneg : ∀ x, 0 ≤ M x) (hM_pos : 0 < ∑ z : Fin n → Alph, M z) (x : Fin n → Alph) :
    (normalizedSemimeasurePrior M hM_nonneg hM_pos).real {x} =
      M x / ∑ z : Fin n → Alph, M z := by
  have hnn : 0 ≤ M x / normalizedSemimeasureSum M := div_nonneg (hM_nonneg x) hM_pos.le
  rw [normalizedSemimeasurePrior_def, measureReal_def,
    PMF.toMeasure_apply_singleton _ x (measurableSet_singleton x), normalizedSemimeasurePMF,
    PMF.ofFintype_apply, ENNReal.toReal_ofReal hnn, normalizedSemimeasureSum_def]

/-- General finite-alphabet algorithmic rare-valid intelligence `I_{δ,n}^K(G | y)` relative to
the normalized semimeasure prior `M_n(x) = M(x) / ∑_{z ∈ Alph^n} M(z)` over `Fin n → Alph`. -/
@[nolint defsWithUnderscore]
noncomputable def generalAlgorithmicLift {Alph Y : Type*} [Fintype Alph] [MeasurableSpace Alph]
    {n : ℕ} (M : (Fin n → Alph) → ℝ) (hM_nonneg : ∀ x, 0 ≤ M x)
    (hM_pos : 0 < ∑ z : Fin n → Alph, M z) (P_G : Y → Measure (Fin n → Alph))
    (A : Y → Set (Fin n → Alph)) (y : Y) : ℝ :=
  rareValidLift (P_G y) (normalizedSemimeasurePrior M hM_nonneg hM_pos) (A y)

theorem generalAlgorithmicLift_def {Alph Y : Type*} [Fintype Alph] [MeasurableSpace Alph] {n : ℕ}
    (M : (Fin n → Alph) → ℝ) (hM_nonneg : ∀ x, 0 ≤ M x)
    (hM_pos : 0 < ∑ z : Fin n → Alph, M z) (P_G : Y → Measure (Fin n → Alph))
    (A : Y → Set (Fin n → Alph)) (y : Y) :
    generalAlgorithmicLift M hM_nonneg hM_pos P_G A y =
      rareValidLift (P_G y) (normalizedSemimeasurePrior M hM_nonneg hM_pos) (A y) := by
  rfl

/-- Ratio form `I_{δ,n}^K(G | y) = P_G(A(y) | y) / δ - 1` for an arbitrary finite-alphabet
normalized semimeasure baseline `M_n` when `M_n(A(y)) = δ ≠ 0`. -/
theorem generalAlgorithmicLift_eq_div_sub_one {Alph Y : Type*} [Fintype Alph]
    [MeasurableSpace Alph] {n : ℕ} (M : (Fin n → Alph) → ℝ) (hM_nonneg : ∀ x, 0 ≤ M x)
    (hM_pos : 0 < ∑ z : Fin n → Alph, M z) (P_G : Y → Measure (Fin n → Alph))
    (A : Y → Set (Fin n → Alph)) {y : Y} {δ : ℝ}
    (hM : (normalizedSemimeasurePrior M hM_nonneg hM_pos).real (A y) = δ) (hδ : δ ≠ 0) :
    generalAlgorithmicLift M hM_nonneg hM_pos P_G A y = (P_G y).real (A y) / δ - 1 := by
  have hne : (normalizedSemimeasurePrior M hM_nonneg hM_pos).real (A y) ≠ 0 := hM ▸ hδ
  rw [generalAlgorithmicLift_def,
    rareValidLift_eq_div_sub_one (P_G y) (normalizedSemimeasurePrior M hM_nonneg hM_pos) hne, hM]

/-- General finite-alphabet algorithmic binary KL coarse-graining bridge:
`ofReal (d(δ * (1 + I_{δ,n}^K(G | y)) ‖ δ)) ≤ D_KL(P_G(· | y) ‖ M_n)`. -/
theorem generalAlgorithmic_ofReal_binaryKLDiv_le_klDiv {Alph Y : Type*} [Fintype Alph]
    [MeasurableSpace Alph] [DiscreteMeasurableSpace Alph] {n : ℕ} (M : (Fin n → Alph) → ℝ)
    (hM_nonneg : ∀ x, 0 ≤ M x) (hM_pos : 0 < ∑ z : Fin n → Alph, M z)
    (P_G : Y → Measure (Fin n → Alph)) (A : Y → Set (Fin n → Alph)) {y : Y} {δ : ℝ}
    [IsProbabilityMeasure (P_G y)]
    (hM : (normalizedSemimeasurePrior M hM_nonneg hM_pos).real (A y) = δ) (hδ : δ ∈ Ioo 0 1) :
    ENNReal.ofReal
      (InformationTheory.binaryKLDiv
        (δ * (1 + generalAlgorithmicLift M hM_nonneg hM_pos P_G A y)) δ) ≤
      InformationTheory.klDiv (P_G y) (normalizedSemimeasurePrior M hM_nonneg hM_pos) :=
  symbolic_ofReal_binaryKLDiv_le_klDiv_of_finite P_G
    (fun _ ↦ normalizedSemimeasurePrior M hM_nonneg hM_pos) A hM hδ

/-- Finite-KL real-valued general algorithmic binary KL coarse-graining bridge over an arbitrary
finite alphabet `Alph`. -/
theorem generalAlgorithmic_binaryKLDiv_le_toReal_klDiv {Alph Y : Type*} [Fintype Alph]
    [MeasurableSpace Alph] [DiscreteMeasurableSpace Alph] {n : ℕ} (M : (Fin n → Alph) → ℝ)
    (hM_nonneg : ∀ x, 0 ≤ M x) (hM_pos : 0 < ∑ z : Fin n → Alph, M z)
    (P_G : Y → Measure (Fin n → Alph)) (A : Y → Set (Fin n → Alph)) {y : Y} {δ : ℝ}
    [IsProbabilityMeasure (P_G y)]
    (hM : (normalizedSemimeasurePrior M hM_nonneg hM_pos).real (A y) = δ) (hδ : δ ∈ Ioo 0 1)
    (hkl :
      InformationTheory.klDiv (P_G y) (normalizedSemimeasurePrior M hM_nonneg hM_pos) ≠ ⊤) :
    InformationTheory.binaryKLDiv
      (δ * (1 + generalAlgorithmicLift M hM_nonneg hM_pos P_G A y)) δ ≤
      (InformationTheory.klDiv (P_G y) (normalizedSemimeasurePrior M hM_nonneg hM_pos)).toReal :=
  symbolic_binaryKLDiv_le_toReal_klDiv P_G
    (fun _ ↦ normalizedSemimeasurePrior M hM_nonneg hM_pos) A
    (A y).toFinite.measurableSet hM hδ hkl

/-- Levin's coding theorem: `|K(x) + log₂ m(x)| ≤ C` uniformly across all binary strings `x`,
where `m = Computability.univPriorProb` is the universal a priori semimeasure. -/
theorem levin_coding_abs_prefixComplexity_add_logb_le :
    ∃ C : ℕ, ∀ x : List Bool,
      |(Computability.prefixComplexity x : ℝ) +
        Real.logb 2 (Computability.univPriorProb x).toReal| ≤ C :=
  Computability.abs_prefixComplexity_add_logb_univPriorProb_le

/-- Universal a priori semimeasure weight
`m(x) = (Computability.univPriorProb (List.ofFn x)).toReal` for `x : Fin n → Bool`. -/
@[nolint defsWithUnderscore]
noncomputable def univPriorWeight (n : ℕ) (x : Fin n → Bool) : ℝ :=
  (Computability.univPriorProb (List.ofFn x)).toReal

theorem univPriorWeight_def (n : ℕ) (x : Fin n → Bool) :
    univPriorWeight n x = (Computability.univPriorProb (List.ofFn x)).toReal := by
  rfl

theorem univPriorWeight_pos (n : ℕ) (x : Fin n → Bool) : 0 < univPriorWeight n x :=
  ENNReal.toReal_pos (Computability.univPriorProb_pos _).ne'
    (Computability.univPriorProb_ne_top _)

theorem univPriorWeight_sum_pos (n : ℕ) :
    0 < ∑ z : Fin n → Bool, univPriorWeight n z :=
  Finset.sum_pos (fun z _ ↦ univPriorWeight_pos n z) Finset.univ_nonempty

/-- Normalized universal a priori semimeasure `M_n` on `Fin n → Bool` obtained by normalizing
`Computability.univPriorProb` over `Bool^n`. -/
@[nolint defsWithUnderscore]
noncomputable def univPriorMeasure (n : ℕ) : Measure (Fin n → Bool) :=
  normalizedSemimeasurePrior (univPriorWeight n)
    (fun x ↦ (univPriorWeight_pos n x).le) (univPriorWeight_sum_pos n)

theorem univPriorMeasure_def (n : ℕ) :
    univPriorMeasure n =
      normalizedSemimeasurePrior (univPriorWeight n)
        (fun x ↦ (univPriorWeight_pos n x).le) (univPriorWeight_sum_pos n) := by
  rfl

instance isProbabilityMeasure_univPriorMeasure (n : ℕ) :
    IsProbabilityMeasure (univPriorMeasure n) := by
  rw [univPriorMeasure_def]
  infer_instance

/-- Unnormalized prefix-complexity weight `2^(-K(x))` for a binary sequence `x : Fin n → Bool`. -/
@[nolint defsWithUnderscore]
noncomputable def prefixWeight (n : ℕ) (x : Fin n → Bool) : ℝ :=
  (2 : ℝ)⁻¹ ^ Computability.prefixComplexity (List.ofFn x)

theorem prefixWeight_def (n : ℕ) (x : Fin n → Bool) :
    prefixWeight n x = (2 : ℝ)⁻¹ ^ Computability.prefixComplexity (List.ofFn x) := by
  rfl

theorem prefixWeight_pos (n : ℕ) (x : Fin n → Bool) : 0 < prefixWeight n x := by
  rw [prefixWeight_def]
  positivity

/-- Finite-length normalizing partition sum `∑_{z ∈ Bool^n} 2^(-K(z))`. -/
@[nolint defsWithUnderscore]
noncomputable def prefixPartitionSum (n : ℕ) : ℝ :=
  ∑ z : Fin n → Bool, prefixWeight n z

theorem prefixPartitionSum_def (n : ℕ) :
    prefixPartitionSum n = ∑ z : Fin n → Bool, prefixWeight n z := by
  rfl

theorem prefixPartitionSum_pos (n : ℕ) : 0 < prefixPartitionSum n :=
  Finset.sum_pos (fun z _ ↦ prefixWeight_pos n z) Finset.univ_nonempty

theorem prefixWeight_sum_pos (n : ℕ) : 0 < ∑ z : Fin n → Bool, prefixWeight n z :=
  prefixPartitionSum_pos n

/-- Normalized universal prefix-complexity PMF `M_n(x) = 2^(-K(x)) / ∑_z 2^(-K(z))` on
`Fin n → Bool`. -/
@[nolint defsWithUnderscore]
noncomputable def prefixPriorPMF (n : ℕ) : PMF (Fin n → Bool) :=
  normalizedSemimeasurePMF (prefixWeight n)
    (fun x ↦ (prefixWeight_pos n x).le) (prefixWeight_sum_pos n)

theorem prefixPriorPMF_def (n : ℕ) :
    prefixPriorPMF n =
      normalizedSemimeasurePMF (prefixWeight n)
        (fun x ↦ (prefixWeight_pos n x).le) (prefixWeight_sum_pos n) := by
  rfl

/-- Normalized universal prefix-complexity probability measure `M_n` on `Fin n → Bool`. -/
@[nolint defsWithUnderscore]
noncomputable def prefixPriorMeasure (n : ℕ) : Measure (Fin n → Bool) :=
  (prefixPriorPMF n).toMeasure

theorem prefixPriorMeasure_def (n : ℕ) :
    prefixPriorMeasure n = (prefixPriorPMF n).toMeasure := by
  rfl

theorem prefixPriorMeasure_eq_normalizedSemimeasurePrior (n : ℕ) :
    prefixPriorMeasure n =
      normalizedSemimeasurePrior (prefixWeight n)
        (fun x ↦ (prefixWeight_pos n x).le) (prefixWeight_sum_pos n) := by
  rfl

instance isProbabilityMeasure_prefixPriorMeasure (n : ℕ) :
    IsProbabilityMeasure (prefixPriorMeasure n) := by
  rw [prefixPriorMeasure_def]
  infer_instance

/-- Singleton probability formula `M_n({x}) = 2^(-K(x)) / ∑_z 2^(-K(z))`. -/
theorem prefixPriorMeasure_real_singleton (n : ℕ) (x : Fin n → Bool) :
    (prefixPriorMeasure n).real {x} = prefixWeight n x / prefixPartitionSum n := by
  rw [prefixPriorMeasure_eq_normalizedSemimeasurePrior,
    normalizedSemimeasurePrior_real_singleton, prefixPartitionSum_def]

/-- Finite-length normalized coding identity:
`-log₂ M_n({x}) = K(x) + log₂ (∑_{z ∈ Bool^n} 2^(-K(z)))`. -/
theorem prefixPriorMeasure_neg_logb_two_singleton (n : ℕ) (x : Fin n → Bool) :
    -Real.logb 2 ((prefixPriorMeasure n).real {x}) =
      (Computability.prefixComplexity (List.ofFn x) : ℝ) +
        Real.logb 2 (∑ z : Fin n → Bool,
          (2 : ℝ)⁻¹ ^ Computability.prefixComplexity (List.ofFn z)) := by
  have hw : 0 < prefixWeight n x := prefixWeight_pos n x
  have hZ : 0 < prefixPartitionSum n := prefixPartitionSum_pos n
  rw [prefixPriorMeasure_real_singleton, Real.logb_div hw.ne' hZ.ne']
  have hlog_w : Real.logb 2 (prefixWeight n x) =
      -(Computability.prefixComplexity (List.ofFn x) : ℝ) := by
    rw [prefixWeight_def, inv_pow, Real.logb_inv,
      ← Real.rpow_natCast 2 (Computability.prefixComplexity (List.ofFn x)),
      Real.logb_rpow (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1)]
  rw [hlog_w, prefixPartitionSum_def]
  simp only [prefixWeight_def]
  ring

/-- Algorithmic rare-valid intelligence `I_{δ,n}^K(G | y)` relative to the normalized
prefix-complexity prior `prefixPriorMeasure n`. -/
@[nolint defsWithUnderscore]
noncomputable def algorithmicLift {Y : Type*} (n : ℕ)
    (P_G : Y → Measure (Fin n → Bool)) (A : Y → Set (Fin n → Bool)) (y : Y) : ℝ :=
  rareValidLift (P_G y) (prefixPriorMeasure n) (A y)

theorem algorithmicLift_def {Y : Type*} (n : ℕ)
    (P_G : Y → Measure (Fin n → Bool)) (A : Y → Set (Fin n → Bool)) (y : Y) :
    algorithmicLift n P_G A y = rareValidLift (P_G y) (prefixPriorMeasure n) (A y) := by
  rfl

theorem algorithmicLift_eq_generalAlgorithmicLift {Y : Type*} (n : ℕ)
    (P_G : Y → Measure (Fin n → Bool)) (A : Y → Set (Fin n → Bool)) (y : Y) :
    algorithmicLift n P_G A y =
      generalAlgorithmicLift (prefixWeight n)
        (fun x ↦ (prefixWeight_pos n x).le) (prefixWeight_sum_pos n) P_G A y := by
  rfl

/-- Ratio form `I_{δ,n}^K(G | y) = P_G(A(y) | y) / δ - 1` when `M_n(A(y)) = δ ≠ 0`. -/
theorem algorithmicLift_eq_div_sub_one {Y : Type*} (n : ℕ)
    (P_G : Y → Measure (Fin n → Bool)) (A : Y → Set (Fin n → Bool)) {y : Y} {δ : ℝ}
    (hM : (prefixPriorMeasure n).real (A y) = δ) (hδ : δ ≠ 0) :
    algorithmicLift n P_G A y = (P_G y).real (A y) / δ - 1 := by
  have hne : (prefixPriorMeasure n).real (A y) ≠ 0 := hM ▸ hδ
  rw [algorithmicLift_def, rareValidLift_eq_div_sub_one (P_G y) (prefixPriorMeasure n) hne, hM]

/-- Algorithmic binary KL coarse-graining bridge:
`ofReal (d(δ * (1 + I_{δ,n}^K(G | y)) ‖ δ)) ≤ D_KL(P_G(· | y) ‖ M_n)`. -/
theorem algorithmic_ofReal_binaryKLDiv_le_klDiv {Y : Type*} (n : ℕ)
    (P_G : Y → Measure (Fin n → Bool)) (A : Y → Set (Fin n → Bool)) {y : Y} {δ : ℝ}
    [IsProbabilityMeasure (P_G y)]
    (hM : (prefixPriorMeasure n).real (A y) = δ) (hδ : δ ∈ Ioo 0 1) :
    ENNReal.ofReal
      (InformationTheory.binaryKLDiv (δ * (1 + algorithmicLift n P_G A y)) δ) ≤
      InformationTheory.klDiv (P_G y) (prefixPriorMeasure n) :=
  symbolic_ofReal_binaryKLDiv_le_klDiv_of_finite P_G (fun _ ↦ prefixPriorMeasure n) A hM hδ

/-- Finite-KL real-valued algorithmic binary KL coarse-graining bridge. -/
theorem algorithmic_binaryKLDiv_le_toReal_klDiv {Y : Type*} (n : ℕ)
    (P_G : Y → Measure (Fin n → Bool)) (A : Y → Set (Fin n → Bool)) {y : Y} {δ : ℝ}
    [IsProbabilityMeasure (P_G y)]
    (hM : (prefixPriorMeasure n).real (A y) = δ) (hδ : δ ∈ Ioo 0 1)
    (hkl : InformationTheory.klDiv (P_G y) (prefixPriorMeasure n) ≠ ⊤) :
    InformationTheory.binaryKLDiv (δ * (1 + algorithmicLift n P_G A y)) δ ≤
      (InformationTheory.klDiv (P_G y) (prefixPriorMeasure n)).toReal :=
  symbolic_binaryKLDiv_le_toReal_klDiv P_G (fun _ ↦ prefixPriorMeasure n) A
    (A y).toFinite.measurableSet hM hδ hkl

/-- Non-binary finite-alphabet non-vacuity witness for `generalAlgorithmicLift` and
`generalAlgorithmic_binaryKLDiv_le_toReal_klDiv` on a three-letter alphabet `Fin 3` with a
non-trivial prompt type `Bool`, a genuine sub-unit semimeasure `M` (`∑ z, M z ≤ 1`), and strictly
positive lift and binary KL lower bound. -/
theorem exists_generalAlgorithmicLift_nonvacuity_witness :
    ∃ (M : (Fin 1 → Fin 3) → ℝ) (hM_nonneg : ∀ x, 0 ≤ M x)
      (hM_pos : 0 < ∑ z : Fin 1 → Fin 3, M z)
      (P_G : Bool → Measure (Fin 1 → Fin 3)) (A : Bool → Set (Fin 1 → Fin 3)) (y : Bool) (δ : ℝ),
      (∑ z : Fin 1 → Fin 3, M z ≤ 1) ∧
      IsProbabilityMeasure (P_G y) ∧
      (normalizedSemimeasurePrior M hM_nonneg hM_pos).real (A y) = δ ∧
      δ ∈ Ioo 0 1 ∧
      0 < generalAlgorithmicLift M hM_nonneg hM_pos P_G A y ∧
      0 < InformationTheory.binaryKLDiv
        (δ * (1 + generalAlgorithmicLift M hM_nonneg hM_pos P_G A y)) δ ∧
      InformationTheory.binaryKLDiv
        (δ * (1 + generalAlgorithmicLift M hM_nonneg hM_pos P_G A y)) δ ≤
        (InformationTheory.klDiv (P_G y)
          (normalizedSemimeasurePrior M hM_nonneg hM_pos)).toReal := by
  let M : (Fin 1 → Fin 3) → ℝ := fun x ↦
    if x 0 = 0 then (1 / 2 : ℝ) else if x 0 = 1 then (1 / 4 : ℝ) else (1 / 8 : ℝ)
  have hM_nonneg : ∀ x, 0 ≤ M x := by
    intro x
    dsimp [M]
    split_ifs <;> norm_num
  have hM_sum : ∑ z : Fin 1 → Fin 3, M z = 7 / 8 := by
    rw [sum_fin_one_fun]
    simp only [M, Fin.sum_univ_three]
    norm_num
  have hM_pos : 0 < ∑ z : Fin 1 → Fin 3, M z := by
    rw [hM_sum]
    norm_num
  let G_wt : Bool → (Fin 1 → Fin 3) → ℝ := fun b x ↦
    if b then
      (if x 0 = 0 then (1 / 8 : ℝ) else if x 0 = 1 then (1 / 8 : ℝ) else (3 / 4 : ℝ))
    else
      (if x 0 = 0 then (1 / 4 : ℝ) else if x 0 = 1 then (1 / 2 : ℝ) else (1 / 4 : ℝ))
  have hG_nonneg : ∀ b x, 0 ≤ G_wt b x := by
    intro b x
    dsimp [G_wt]
    cases b <;> dsimp <;> split_ifs <;> norm_num
  have hG_sum : ∑ z : Fin 1 → Fin 3, G_wt true z = 1 := by
    rw [sum_fin_one_fun]
    simp only [G_wt, ↓reduceIte, Fin.sum_univ_three]
    norm_num
  have hG_pos : ∀ b, 0 < ∑ z : Fin 1 → Fin 3, G_wt b z := by
    intro b
    cases b
    · rw [sum_fin_one_fun]
      simp only [G_wt, Bool.false_eq_true, ↓reduceIte, Fin.sum_univ_three]
      norm_num
    · rw [hG_sum]
      norm_num
  let P_G : Bool → Measure (Fin 1 → Fin 3) :=
    fun b ↦ normalizedSemimeasurePrior (G_wt b) (hG_nonneg b) (hG_pos b)
  let x₁ : Fin 1 → Fin 3 := fun _ ↦ 1
  let x₂ : Fin 1 → Fin 3 := fun _ ↦ 2
  let A : Bool → Set (Fin 1 → Fin 3) := fun b ↦ if b then {x₂} else {x₁}
  let δ : ℝ := (1 / 7 : ℝ)
  have hM_A : (normalizedSemimeasurePrior M hM_nonneg hM_pos).real (A true) = δ := by
    dsimp [A, δ]
    rw [normalizedSemimeasurePrior_real_singleton, hM_sum]
    simp [M, x₂]
    norm_num
  have hδ : δ ∈ Ioo 0 1 := by constructor <;> norm_num [δ]
  have hG_A : (P_G true).real (A true) = 3 / 4 := by
    dsimp [P_G, A]
    rw [normalizedSemimeasurePrior_real_singleton, hG_sum]
    simp [G_wt, x₂]
  have h_lift : generalAlgorithmicLift M hM_nonneg hM_pos P_G A true = 17 / 4 := by
    rw [generalAlgorithmicLift_eq_div_sub_one M hM_nonneg hM_pos P_G A hM_A hδ.1.ne', hG_A]
    norm_num [δ]
  have hkl_ne_top :
      InformationTheory.klDiv (P_G true) (normalizedSemimeasurePrior M hM_nonneg hM_pos) ≠ ⊤ := by
    rw [InformationTheory.klDiv_ne_top_iff]
    refine ⟨?_, ?_⟩
    · intro s hs
      have hs_empty : s = ∅ := by
        rw [Set.eq_empty_iff_forall_notMem]
        intro x hx
        have hMx : 0 < M x := by
          dsimp [M]
          split_ifs <;> norm_num
        have hsing : (normalizedSemimeasurePrior M hM_nonneg hM_pos).real {x} =
            M x / ∑ z : Fin 1 → Fin 3, M z :=
          normalizedSemimeasurePrior_real_singleton M hM_nonneg hM_pos x
        have hpos_real : 0 < (normalizedSemimeasurePrior M hM_nonneg hM_pos).real {x} := by
          rw [hsing]
          exact div_pos hMx hM_pos
        have hle_zero : (normalizedSemimeasurePrior M hM_nonneg hM_pos).real {x} ≤ 0 := by
          have hmono := measureReal_mono (μ := normalizedSemimeasurePrior M hM_nonneg hM_pos)
            (Set.singleton_subset_iff.2 hx)
          rw [measureReal_def, measureReal_def, hs, ENNReal.toReal_zero] at hmono
          exact hmono
        linarith
      rw [hs_empty, measure_empty]
    · exact Integrable.of_finite
  refine ⟨M, hM_nonneg, hM_pos, P_G, A, true, δ, ?_, ?_, hM_A, hδ, ?_, ?_, ?_⟩
  · rw [hM_sum]; norm_num
  · dsimp [P_G]; infer_instance
  · rw [h_lift]; norm_num
  · rw [h_lift]
    have hne : (δ * (1 + (17 / 4 : ℝ)) : ℝ) ≠ δ := by norm_num [δ]
    have hmem : δ * (1 + (17 / 4 : ℝ)) ∈ Icc (0 : ℝ) 1 := by
      dsimp [δ]
      constructor <;> norm_num
    exact (InformationTheory.binaryKLDiv_pos_iff hmem hδ).2 hne
  · exact generalAlgorithmic_binaryKLDiv_le_toReal_klDiv M hM_nonneg hM_pos P_G A hM_A hδ
      hkl_ne_top

end AlgorithmicInterpretation

end Papers.arxiv_2606_20231
