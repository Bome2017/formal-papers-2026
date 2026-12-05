module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick Forré, "A Direct Route to Markov
   Chain Convergence via Asymptotic Equivalence with the Target", arXiv:2608.03353 (v2),
   https://arxiv.org/abs/2608.03353v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.MeasurableSpace.CountablyGenerated
public import Papers.arxiv_2608_03353.ConvergenceCriterion
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Martingale.Convergence
import Mathlib.Probability.Process.PartitionFiltration

/-!
# Joint Lebesgue Densities and Asymptotic Equivalence with the Target

This module formalizes the joint Lebesgue density hypothesis `(J)`, the countably generated
sigma-algebra condition `(C)`, the asymptotic target domination hypothesis `(L)`, the
Andersen–Jessen martingale construction of jointly measurable Radon–Nikodym densities for the
absolutely continuous parts of Markov kernel iterates on countably generated measurable spaces,
the equivalence between `(L)` and the eventual minorant-density hypothesis `(P)` under `(J)` or
`(C)`, and the necessary and sufficient characterization of total-variation convergence via
asymptotic equivalence with the target under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2608_03353.HasJointLebesgueDensity`: assumption `(J)` asserting a jointly
  measurable nonnegative density for `acPart ((T ^ n) x) π` at every positive step `n ≥ 1`.
* `Papers.arxiv_2608_03353.countablyGenerated_iff_exists_countable_generateFrom`: bridge
  identifying `MeasurableSpace.CountablyGenerated 𝓧` with assumption `(C)`.
* `Papers.arxiv_2608_03353.HasAsymptoticDomination`: assumption `(L)` asserting that
  `singularMass π ((T ^ n) x) → 0` for `π`-almost every `x : 𝓧`.
* `Papers.arxiv_2608_03353.singularMass_target_pow_eq_real_density_eq_zero`,
  `Papers.arxiv_2608_03353.measurable_singularMass_target_pow_of_hasJointLebesgueDensity`, and
  `Papers.arxiv_2608_03353.hasAsymptoticDomination_iff_tendsto_prod_zero`: reading `(L)` through
  `(J)`, measurability of `x ↦ singularMass π ((T ^ n) x)`, and the integrated `(π ⊗ π)`-null-set
  characterization.
* `Papers.arxiv_2608_03353.singularMass_target_pow_le_real_minorant_eq_zero` and
  `Papers.arxiv_2608_03353.HasMinorantDensity.hasAsymptoticDomination`: proof that `(P)` implies
  `(L)` via Tonelli's theorem, Markov's inequality, monotonicity, and the Borel–Cantelli lemma.
* `Papers.arxiv_2608_03353.andersenJessenApprox`,
  `Papers.arxiv_2608_03353.andersenJessenDensity`,
  `Papers.arxiv_2608_03353.tendsto_ae_andersenJessenApprox`, and
  `Papers.arxiv_2608_03353.hasJointLebesgueDensity_of_countablyGenerated`: Andersen–Jessen
  partition-density construction proving that `(C)` implies `(J)` via Lévy's upward theorem.
* `hasMinorantDensity_of_hasJointLebesgueDensity_and_hasAsymptoticDomination`,
  `hasAsymptoticDomination_iff_hasMinorantDensity_of_hasJointLebesgueDensity`, and
  `hasAsymptoticDomination_iff_hasMinorantDensity_of_countablyGenerated`: proof that `(L)` implies
  `(P)` under `(J)` and equivalence of `(L)` and `(P)`.
* `Papers.arxiv_2608_03353.tfae_asymptotic_equivalence`,
  `Papers.arxiv_2608_03353.tfae_asymptotic_equivalence_of_countablyGenerated`,
  `Papers.arxiv_2608_03353.tendsto_supTVDist_and_unique_iff_asymptotic_equivalence`,
  `Papers.arxiv_2608_03353.forall_tendsto_singularMass_target_of_asymptotic_equivalence`, and
  `Papers.arxiv_2608_03353.ae_asymptotic_equivalence_iff_ae_tendsto_supTVDist`: main equivalence
  theorem, uniqueness of the invariant measure, self-improvement of `(L)` from `π`-almost every `x`
  to every `x`, and the `π`-almost-everywhere convergence variant.

## Source correspondence

* `\label{thm:crit}` — `tendsto_supTVDist_and_unique_iff_asymptotic_equivalence` and
  `tendsto_supTVDist_and_unique_iff_asymptotic_equivalence_of_countablyGenerated`.
* `\label{ssec:L}`, and `\label{rem:PvsJ}` —
  `HasJointLebesgueDensity`, `countablyGenerated_iff_exists_countable_generateFrom`, and
  `hasJointLebesgueDensity_of_forall_mutuallySingular`.
* `\label{ass:L}`, and `\label{rem:whylimit}` —
  `HasAsymptoticDomination`, `singularMass_target_pow_eq_real_density_eq_zero`,
  `measurable_singularMass_target_pow_of_hasJointLebesgueDensity`,
  `hasAsymptoticDomination_iff_tendsto_prod_zero`, and
  `hasAsymptoticDomination_of_ae_exists_ac`.
* `\label{lem:PimpliesL}` and `\label{eq:PtoL}` —
  `singularMass_target_le_real_minorant_eq_zero`,
  `singularMass_target_pow_le_real_minorant_eq_zero`, and
  `HasMinorantDensity.hasAsymptoticDomination`.
* `\label{prop:jointdensity}` and `\label{rem:AJ}` — `andersenJessenApprox`,
  `andersenJessenDensity`, `tendsto_ae_andersenJessenApprox`,
  `exists_jointLebesgueDensity_of_countablyGenerated`, and
  `hasJointLebesgueDensity_of_countablyGenerated`.
* `\label{prop:LimpliesP}` —
  `hasMinorantDensity_of_hasJointLebesgueDensity_and_hasAsymptoticDomination`,
  `hasAsymptoticDomination_iff_hasMinorantDensity_of_hasJointLebesgueDensity`, and
  `hasAsymptoticDomination_iff_hasMinorantDensity_of_countablyGenerated`.
* `\label{ssec:main}`, and
  `\label{rem:onesentence}` — `tfae_asymptotic_equivalence`,
  `tfae_asymptotic_equivalence_of_countablyGenerated`,
  `asymptotic_equivalence_iff_forall_pointwise_tendsto_supTVDist`,
  `asymptotic_equivalence_iff_forall_prob_tendsto_supTVDist`,
  `forall_tendsto_singularMass_target_of_asymptotic_equivalence`,
  `ae_asymptotic_equivalence_iff_ae_tendsto_supTVDist`, and
  `tendsto_supTVDist_comp_of_ae_pointwise_of_ac`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_03353

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal MeasureTheory NNReal ProbabilityTheory Topology

/-! ### Joint Lebesgue Density, Countable Generation, and Asymptotic Domination -/

section JointDensityAndDomination

/-- Bridge confirming that `MeasurableSpace.CountablyGenerated 𝓧` is definitionally equivalent to
the existence of a countable generating family `G : Set (Set 𝓧)` of the ambient sigma-algebra. -/
theorem countablyGenerated_iff_exists_countable_generateFrom (𝓧 : Type*)
    [m : MeasurableSpace 𝓧] :
    MeasurableSpace.CountablyGenerated 𝓧 ↔
      ∃ G : Set (Set 𝓧), G.Countable ∧ m = MeasurableSpace.generateFrom G :=
  ⟨fun h ↦ h.isCountablyGenerated, fun h ↦ ⟨h⟩⟩

/-- Equivalent formulation of `MeasurableSpace.CountablyGenerated 𝓧` explicitly recording that
every member of the countable generating family is measurable. -/
theorem countablyGenerated_iff_exists_countable_measurable_generateFrom (𝓧 : Type*)
    [m : MeasurableSpace 𝓧] :
    MeasurableSpace.CountablyGenerated 𝓧 ↔
      ∃ G : Set (Set 𝓧), G.Countable ∧ (∀ A ∈ G, MeasurableSet A) ∧
        m = MeasurableSpace.generateFrom G := by
  rw [countablyGenerated_iff_exists_countable_generateFrom]
  refine ⟨fun ⟨G, hGc, hGm⟩ ↦
    ⟨G, hGc, fun A hA ↦ hGm ▸ MeasurableSpace.measurableSet_generateFrom hA, hGm⟩,
    fun ⟨G, hGc, _, hGm⟩ ↦ ⟨G, hGc, hGm⟩⟩

variable {𝓧 : Type*} [MeasurableSpace 𝓧]

/-- Jointly measurable Lebesgue density of iterates: for every positive step count `n ≥ 1`, there
exists a jointly measurable nonnegative kernel density `t` such that `t x` is a density of
`acPart ((T ^ n) x) π` with respect to `π` at every starting state `x : 𝓧`. -/
def HasJointLebesgueDensity (T : Kernel 𝓧 𝓧) (π : Measure 𝓧) : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∃ t : 𝓧 → 𝓧 → ℝ≥0, Measurable (Function.uncurry t) ∧
    ∀ x : 𝓧, ∀ A : Set 𝓧, MeasurableSet A →
      acPart ((T ^ n : Kernel 𝓧 𝓧) x) π A = ∫⁻ y in A, (t x y : ℝ≥0∞) ∂π

theorem hasJointLebesgueDensity_def (T : Kernel 𝓧 𝓧) (π : Measure 𝓧) :
    HasJointLebesgueDensity T π = (∀ n : ℕ, 1 ≤ n →
      ∃ t : 𝓧 → 𝓧 → ℝ≥0, Measurable (Function.uncurry t) ∧
        ∀ x : 𝓧, ∀ A : Set 𝓧, MeasurableSet A →
          acPart ((T ^ n : Kernel 𝓧 𝓧) x) π A = ∫⁻ y in A, (t x y : ℝ≥0∞) ∂π) := rfl

theorem hasJointLebesgueDensity_iff {T : Kernel 𝓧 𝓧} {π : Measure 𝓧} :
    HasJointLebesgueDensity T π ↔ ∀ n : ℕ, 1 ≤ n →
      ∃ t : 𝓧 → 𝓧 → ℝ≥0, Measurable (Function.uncurry t) ∧
        ∀ x : 𝓧, ∀ A : Set 𝓧, MeasurableSet A →
          acPart ((T ^ n : Kernel 𝓧 𝓧) x) π A = ∫⁻ y in A, (t x y : ℝ≥0∞) ∂π := Iff.rfl

/-- Any kernel all of whose positive iterates are mutually singular with respect to `π` satisfies
`HasJointLebesgueDensity T π` with identically vanishing densities `t_n ≡ 0`. -/
theorem hasJointLebesgueDensity_of_forall_mutuallySingular {T : Kernel 𝓧 𝓧} [IsMarkovKernel T]
    {π : Measure 𝓧} [IsFiniteMeasure π]
    (hsing : ∀ n : ℕ, 1 ≤ n → ∀ x : 𝓧, (T ^ n : Kernel 𝓧 𝓧) x ⟂ₘ π) :
    HasJointLebesgueDensity T π := by
  intro n hn
  refine ⟨fun _ _ ↦ 0, measurable_const, fun x A _ ↦ ?_⟩
  have h0 : acPart ((T ^ n : Kernel 𝓧 𝓧) x) π = 0 :=
    (Measure.withDensity_rnDeriv_eq_zero _ _).mpr (hsing n hn x)
  simp [h0]

/-- Asymptotic domination of the target: for `π`-almost every starting state `x : 𝓧`, the singular
mass `singularMass π ((T ^ n) x)` of `π` with respect to `(T ^ n) x` vanishes as `n → ∞`. -/
def HasAsymptoticDomination (T : Kernel 𝓧 𝓧) (π : Measure 𝓧) : Prop :=
  ∀ᵐ x ∂π, Tendsto (fun n : ℕ ↦ singularMass π ((T ^ n : Kernel 𝓧 𝓧) x)) atTop (𝓝 0)

theorem hasAsymptoticDomination_def (T : Kernel 𝓧 𝓧) (π : Measure 𝓧) :
    HasAsymptoticDomination T π =
      (∀ᵐ x ∂π, Tendsto (fun n : ℕ ↦ singularMass π ((T ^ n : Kernel 𝓧 𝓧) x)) atTop (𝓝 0)) := rfl

theorem hasAsymptoticDomination_iff {T : Kernel 𝓧 𝓧} {π : Measure 𝓧} :
    HasAsymptoticDomination T π ↔
      ∀ᵐ x ∂π, Tendsto (fun n : ℕ ↦ singularMass π ((T ^ n : Kernel 𝓧 𝓧) x)) atTop (𝓝 0) :=
  Iff.rfl

/-- Characterization of `HasAsymptoticDomination T π` via the shrinking `π`-measure of the zero
locus `{y | acDensity ((T ^ n) x) π y = 0}`. -/
theorem hasAsymptoticDomination_iff_ae_tendsto_acDensity_zero {T : Kernel 𝓧 𝓧} [IsMarkovKernel T]
    {π : Measure 𝓧} [IsProbabilityMeasure π] :
    HasAsymptoticDomination T π ↔ ∀ᵐ x ∂π,
      Tendsto (fun n : ℕ ↦ π.real {y : 𝓧 | acDensity ((T ^ n : Kernel 𝓧 𝓧) x) π y = 0})
        atTop (𝓝 0) := by
  simp_rw [HasAsymptoticDomination, singularMass_eq_real_acDensity_eq_zero]

/-- If from `π`-almost every starting state `x` some iterate `(T ^ n₀) x` dominates `π` (`π ≪
(T ^ n₀) x`), then `HasAsymptoticDomination T π` holds under `T`-invariance of `π`. -/
theorem hasAsymptoticDomination_of_ae_exists_ac {T : Kernel 𝓧 𝓧} [IsMarkovKernel T]
    {π : Measure 𝓧} [IsProbabilityMeasure π] (hπ : T.Invariant π)
    (hac : ∀ᵐ x ∂π, ∃ n₀ : ℕ, π ≪ (T ^ n₀ : Kernel 𝓧 𝓧) x) :
    HasAsymptoticDomination T π := by
  filter_upwards [hac] with x ⟨n₀, hn₀⟩
  have h0 : singularMass π ((T ^ n₀ : Kernel 𝓧 𝓧) x) = 0 :=
    (singularMass_eq_zero_iff _ _).mpr hn₀
  refine tendsto_atTop_of_eventually_const (i₀ := n₀) fun n hn ↦
    le_antisymm ((antitone_singularMass_target_pow_apply T hπ x hn).trans_eq h0)
      (singularMass_nonneg _ _)

/-- Any jointly measurable density `t` of `acPart ((T ^ n) x) π` agrees `π`-almost everywhere with
`acDensity ((T ^ n) x) π` at every state `x : 𝓧`. -/
theorem ae_eq_acDensity_of_acPart_eq_setLIntegral {T : Kernel 𝓧 𝓧} [IsMarkovKernel T]
    {π : Measure 𝓧} [SigmaFinite π] {n : ℕ} {t : 𝓧 → 𝓧 → ℝ≥0}
    (ht : Measurable (Function.uncurry t))
    (hden : ∀ x : 𝓧, ∀ A : Set 𝓧, MeasurableSet A →
      acPart ((T ^ n : Kernel 𝓧 𝓧) x) π A = ∫⁻ y in A, (t x y : ℝ≥0∞) ∂π)
    (x : 𝓧) :
    t x =ᵐ[π] acDensity ((T ^ n : Kernel 𝓧 𝓧) x) π := by
  have hwd : π.withDensity (fun y ↦ (t x y : ℝ≥0∞)) =
      π.withDensity (fun y ↦ (acDensity ((T ^ n : Kernel 𝓧 𝓧) x) π y : ℝ≥0∞)) := by
    rw [withDensity_acDensity_eq_acPart]
    ext A hA; rw [withDensity_apply _ hA, hden x A hA]
  filter_upwards [(withDensity_eq_iff_of_sigmaFinite
    ht.of_uncurry_left.coe_nnreal_ennreal.aemeasurable
    (measurable_acDensity _ _).coe_nnreal_ennreal.aemeasurable).mp hwd] with _ hy
  exact ENNReal.coe_inj.mp hy

/-- Reading reversed singular mass through a jointly measurable density `t_n` of
`acPart ((T ^ n) x) π`: `singularMass π ((T ^ n) x) = π.real {y | t_n x y = 0}` for every `x`. -/
theorem singularMass_target_pow_eq_real_density_eq_zero {T : Kernel 𝓧 𝓧} [IsMarkovKernel T]
    {π : Measure 𝓧} [IsProbabilityMeasure π] {n : ℕ} {t : 𝓧 → 𝓧 → ℝ≥0}
    (ht : Measurable (Function.uncurry t))
    (hden : ∀ x : 𝓧, ∀ A : Set 𝓧, MeasurableSet A →
      acPart ((T ^ n : Kernel 𝓧 𝓧) x) π A = ∫⁻ y in A, (t x y : ℝ≥0∞) ∂π)
    (x : 𝓧) :
    singularMass π ((T ^ n : Kernel 𝓧 𝓧) x) = π.real {y : 𝓧 | t x y = 0} := by
  refine singularMass_eq_real_reversed_nnreal_density_eq_zero ht.of_uncurry_left ?_
  ext A hA; rw [withDensity_apply _ hA, hden x A hA]

/-- If `acPart ((T ^ n) x) π` admits a jointly measurable density `t`, then
`x ↦ singularMass π ((T ^ n) x)` is measurable by Tonelli's theorem. -/
theorem measurable_singularMass_target_pow_of_density {T : Kernel 𝓧 𝓧} [IsMarkovKernel T]
    {π : Measure 𝓧} [IsProbabilityMeasure π] {n : ℕ} {t : 𝓧 → 𝓧 → ℝ≥0}
    (ht : Measurable (Function.uncurry t))
    (hden : ∀ x : 𝓧, ∀ A : Set 𝓧, MeasurableSet A →
      acPart ((T ^ n : Kernel 𝓧 𝓧) x) π A = ∫⁻ y in A, (t x y : ℝ≥0∞) ∂π) :
    Measurable fun x : 𝓧 ↦ singularMass π ((T ^ n : Kernel 𝓧 𝓧) x) := by
  have heq : (fun x : 𝓧 ↦ singularMass π ((T ^ n : Kernel 𝓧 𝓧) x)) =
      fun x : 𝓧 ↦ (π (Prod.mk x ⁻¹' {q : 𝓧 × 𝓧 | t q.1 q.2 = 0})).toReal := by
    ext x; rw [singularMass_target_pow_eq_real_density_eq_zero ht hden x]; rfl
  rw [heq]
  exact (measurable_measure_prodMk_left (ht (measurableSet_singleton 0))).ennreal_toReal

/-- Under `HasJointLebesgueDensity T π`, `x ↦ singularMass π ((T ^ n) x)` is measurable for every
positive step count `n ≥ 1`. -/
theorem measurable_singularMass_target_pow_of_hasJointLebesgueDensity {T : Kernel 𝓧 𝓧}
    [IsMarkovKernel T] {π : Measure 𝓧} [IsProbabilityMeasure π]
    (hJ : HasJointLebesgueDensity T π) {n : ℕ} (hn : 1 ≤ n) :
    Measurable fun x : 𝓧 ↦ singularMass π ((T ^ n : Kernel 𝓧 𝓧) x) := by
  obtain ⟨t, ht, hden⟩ := hJ n hn
  exact measurable_singularMass_target_pow_of_density ht hden

/-- Tonelli identities for the zero locus `Z_n = {(x, y) | t_n x y = 0}` of a jointly measurable
Lebesgue density of `(T ^ n)_x`: `(π ⊗ π)(Z_n)` equals both `∫ x, singularMass π ((T ^ n) x) ∂π`
and `∫ y, π.real {x | t_n x y = 0} ∂π`. -/
theorem prod_real_density_eq_zero_eq_integral_singularMass {T : Kernel 𝓧 𝓧} [IsMarkovKernel T]
    {π : Measure 𝓧} [IsProbabilityMeasure π] {n : ℕ} {t : 𝓧 → 𝓧 → ℝ≥0}
    (ht : Measurable (Function.uncurry t))
    (hden : ∀ x : 𝓧, ∀ A : Set 𝓧, MeasurableSet A →
      acPart ((T ^ n : Kernel 𝓧 𝓧) x) π A = ∫⁻ y in A, (t x y : ℝ≥0∞) ∂π) :
    (π.prod π).real {q : 𝓧 × 𝓧 | t q.1 q.2 = 0} =
        ∫ x, singularMass π ((T ^ n : Kernel 𝓧 𝓧) x) ∂π ∧
      (π.prod π).real {q : 𝓧 × 𝓧 | t q.1 q.2 = 0} =
        ∫ y, π.real {x : 𝓧 | t x y = 0} ∂π := by
  set Z : Set (𝓧 × 𝓧) := {q : 𝓧 × 𝓧 | t q.1 q.2 = 0}
  have hZ : MeasurableSet Z := ht (measurableSet_singleton 0)
  constructor
  · rw [Measure.real, Measure.prod_apply hZ,
      ← integral_toReal (measurable_measure_prodMk_left hZ).aemeasurable
        (Eventually.of_forall fun _ ↦ measure_lt_top π _)]
    exact integral_congr_ae (Eventually.of_forall fun x ↦
      (singularMass_target_pow_eq_real_density_eq_zero ht hden x).symm)
  · rw [Measure.real, Measure.prod_apply_symm hZ,
      ← integral_toReal (measurable_measure_prodMk_right hZ).aemeasurable
        (Eventually.of_forall fun _ ↦ measure_lt_top π _)]
    rfl

/-- Version-independence of `(π ⊗ π)({(x, y) | t_n x y = 0})`: any two jointly measurable densities
`t₁` and `t₂` of `acPart ((T ^ n) x) π` give the same product measure of their zero sets. -/
theorem prod_real_density_eq_zero_congr {T : Kernel 𝓧 𝓧} [IsMarkovKernel T]
    {π : Measure 𝓧} [IsProbabilityMeasure π] {n : ℕ} {t₁ t₂ : 𝓧 → 𝓧 → ℝ≥0}
    (ht₁ : Measurable (Function.uncurry t₁)) (ht₂ : Measurable (Function.uncurry t₂))
    (hden₁ : ∀ x : 𝓧, ∀ A : Set 𝓧, MeasurableSet A →
      acPart ((T ^ n : Kernel 𝓧 𝓧) x) π A = ∫⁻ y in A, (t₁ x y : ℝ≥0∞) ∂π)
    (hden₂ : ∀ x : 𝓧, ∀ A : Set 𝓧, MeasurableSet A →
      acPart ((T ^ n : Kernel 𝓧 𝓧) x) π A = ∫⁻ y in A, (t₂ x y : ℝ≥0∞) ∂π) :
    (π.prod π).real {q : 𝓧 × 𝓧 | t₁ q.1 q.2 = 0} =
      (π.prod π).real {q : 𝓧 × 𝓧 | t₂ q.1 q.2 = 0} :=
  (prod_real_density_eq_zero_eq_integral_singularMass ht₁ hden₁).1.trans
    (prod_real_density_eq_zero_eq_integral_singularMass ht₂ hden₂).1.symm

/-- Forward direction of the integrated `(L)` criterion (requiring bounded convergence only, without
`T`-invariance of `π`): if `HasAsymptoticDomination T π` holds, then `(π ⊗ π)(Z_n) → 0`. -/
theorem HasAsymptoticDomination.tendsto_prod_zero {T : Kernel 𝓧 𝓧} [IsMarkovKernel T]
    {π : Measure 𝓧} [IsProbabilityMeasure π] (hL : HasAsymptoticDomination T π)
    {t : ℕ → 𝓧 → 𝓧 → ℝ≥0}
    (ht : ∀ n : ℕ, 1 ≤ n → Measurable (Function.uncurry (t n)) ∧
      ∀ x : 𝓧, ∀ A : Set 𝓧, MeasurableSet A →
        acPart ((T ^ n : Kernel 𝓧 𝓧) x) π A = ∫⁻ y in A, (t n x y : ℝ≥0∞) ∂π) :
    Tendsto (fun n : ℕ ↦ (π.prod π).real {q : 𝓧 × 𝓧 | t n q.1 q.2 = 0}) atTop (𝓝 0) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  set φ : ℕ → 𝓧 → ℝ := fun k x ↦ singularMass π ((T ^ (k + 1) : Kernel 𝓧 𝓧) x)
  have hφ_meas : ∀ k : ℕ, AEStronglyMeasurable (φ k) π := fun k ↦ by
    obtain ⟨hm, hden⟩ := ht (k + 1) (Nat.succ_le_succ (Nat.zero_le k))
    exact (measurable_singularMass_target_pow_of_density hm hden).aestronglyMeasurable
  have hφ_bound : ∀ k : ℕ, ∀ᵐ x ∂π, ‖φ k x‖ ≤ (1 : ℝ) := fun _ ↦
    Eventually.of_forall fun _ ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (singularMass_nonneg _ _)]; exact singularMass_le_one _ _
  have hφ_lim : ∀ᵐ x ∂π, Tendsto (fun k : ℕ ↦ φ k x) atTop (𝓝 ((0 : 𝓧 → ℝ) x)) := by
    filter_upwards [hL] with x hx
    exact (tendsto_add_atTop_iff_nat 1).mpr hx
  have hint := tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ)) hφ_meas
    (integrable_const (1 : ℝ)) hφ_bound hφ_lim
  simp only [Pi.zero_apply, integral_zero] at hint
  refine hint.congr fun k ↦ ?_
  obtain ⟨hm, hden⟩ := ht (k + 1) (Nat.succ_le_succ (Nat.zero_le k))
  exact (prod_real_density_eq_zero_eq_integral_singularMass hm hden).1.symm

/-- **Integrated characterization of `(L)` under `(J)`**: when `π` is `T`-invariant and `t n`
witnesses `HasJointLebesgueDensity T π` for every `n ≥ 1`, `HasAsymptoticDomination T π` holds if
and only if `(π.prod π).real {(x, y) | t n x y = 0} → 0` as `n → ∞`. -/
theorem hasAsymptoticDomination_iff_tendsto_prod_zero {T : Kernel 𝓧 𝓧} [IsMarkovKernel T]
    {π : Measure 𝓧} [IsProbabilityMeasure π] (hπ : T.Invariant π)
    {t : ℕ → 𝓧 → 𝓧 → ℝ≥0}
    (ht : ∀ n : ℕ, 1 ≤ n → Measurable (Function.uncurry (t n)) ∧
      ∀ x : 𝓧, ∀ A : Set 𝓧, MeasurableSet A →
        acPart ((T ^ n : Kernel 𝓧 𝓧) x) π A = ∫⁻ y in A, (t n x y : ℝ≥0∞) ∂π) :
    HasAsymptoticDomination T π ↔
      Tendsto (fun n : ℕ ↦ (π.prod π).real {q : 𝓧 × 𝓧 | t n q.1 q.2 = 0}) atTop (𝓝 0) := by
  refine ⟨fun hL ↦ hL.tendsto_prod_zero ht, fun hprod ↦ ?_⟩
  set φ : ℕ → 𝓧 → ℝ := fun k x ↦ singularMass π ((T ^ (k + 1) : Kernel 𝓧 𝓧) x)
  have hφ_meas : ∀ k : ℕ, Measurable (φ k) := fun k ↦ by
    obtain ⟨hm, hden⟩ := ht (k + 1) (Nat.succ_le_succ (Nat.zero_le k))
    exact measurable_singularMass_target_pow_of_density hm hden
  have hφ_anti : ∀ x : 𝓧, Antitone (fun k : ℕ ↦ φ k x) := fun x _ _ hij ↦
    antitone_singularMass_target_pow_apply T hπ x (Nat.add_le_add_right hij 1)
  have hφ_bdd : ∀ x : 𝓧, BddBelow (Set.range fun k : ℕ ↦ φ k x) := fun _ ↦
    ⟨0, by rintro _ ⟨_, rfl⟩; exact singularMass_nonneg _ _⟩
  set φInf : 𝓧 → ℝ := fun x ↦ ⨅ k : ℕ, φ k x
  have hφ_pt : ∀ x : 𝓧, Tendsto (fun k : ℕ ↦ φ k x) atTop (𝓝 (φInf x)) := fun x ↦
    tendsto_atTop_ciInf (hφ_anti x) (hφ_bdd x)
  have hφInf_meas : AEStronglyMeasurable φInf π :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun k ↦ (hφ_meas k).aestronglyMeasurable)
      (Eventually.of_forall hφ_pt)
  have hφ_bound : ∀ k : ℕ, ∀ᵐ x ∂π, ‖φ k x‖ ≤ (1 : ℝ) := fun _ ↦
    Eventually.of_forall fun _ ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (singularMass_nonneg _ _)]; exact singularMass_le_one _ _
  have hint_tendsto : Tendsto (fun k : ℕ ↦ ∫ x, φ k x ∂π) atTop (𝓝 (∫ x, φInf x ∂π)) :=
    tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun k ↦ (hφ_meas k).aestronglyMeasurable) (integrable_const (1 : ℝ)) hφ_bound
      (Eventually.of_forall hφ_pt)
  have hprod_shift : Tendsto (fun k : ℕ ↦ ∫ x, φ k x ∂π) atTop (𝓝 0) := by
    refine ((tendsto_add_atTop_iff_nat 1).mpr hprod).congr fun k ↦ ?_
    obtain ⟨hm, hden⟩ := ht (k + 1) (Nat.succ_le_succ (Nat.zero_le k))
    exact (prod_real_density_eq_zero_eq_integral_singularMass hm hden).1
  have hint_zero : ∫ x, φInf x ∂π = 0 := tendsto_nhds_unique hint_tendsto hprod_shift
  have hφInf_nn : ∀ x : 𝓧, 0 ≤ φInf x := fun _ ↦ Real.iInf_nonneg fun _ ↦ singularMass_nonneg _ _
  have hφInf_int : Integrable φInf π :=
    (integrable_const (1 : ℝ)).mono' hφInf_meas
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hφInf_nn x)]
        exact (ciInf_le (hφ_bdd x) 0).trans (singularMass_le_one _ _))
  have hφInf_ae : φInf =ᵐ[π] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall hφInf_nn) hφInf_int).mp hint_zero
  filter_upwards [hφInf_ae] with x hx
  refine (tendsto_add_atTop_iff_nat 1).mp ?_
  simpa only [hx, Pi.zero_apply] using hφ_pt x

end JointDensityAndDomination

/-! ### Eventual Minorant Density `(P)` Implies Asymptotic Domination `(L)` -/

section MinorantImpliesDomination

variable {𝓧 : Type*} [MeasurableSpace 𝓧]

/-- Minorant bound for reversed singular mass: if `g : 𝓧 → ℝ≥0` is measurable and `g • π ≤ α` on
measurable events, then `singularMass π α ≤ π.real {y | g y = 0}`. -/
theorem singularMass_target_le_real_minorant_eq_zero {π α : Measure 𝓧} [IsFiniteMeasure π]
    {g : 𝓧 → ℝ≥0} (hg : Measurable g)
    (hminor : ∀ A : Set 𝓧, MeasurableSet A → ∫⁻ y in A, (g y : ℝ≥0∞) ∂π ≤ α A) :
    singularMass π α ≤ π.real {y : 𝓧 | g y = 0} := by
  set Z : Set 𝓧 := {y : 𝓧 | g y = 0}
  have hZ : MeasurableSet Z := hg (measurableSet_singleton 0)
  set γ : Measure 𝓧 := π.restrict Zᶜ
  have hγ_ac : γ ≪ α := by
    refine Measure.AbsolutelyContinuous.mk fun A hA hαA ↦ ?_
    have h0 : ∫⁻ y in A, (g y : ℝ≥0∞) ∂π = 0 :=
      le_antisymm ((hminor A hA).trans hαA.le) zero_le
    have hnull : (π.restrict A) {y : 𝓧 | (g y : ℝ≥0∞) ≠ 0} = 0 :=
      ae_iff.mp ((lintegral_eq_zero_iff hg.coe_nnreal_ennreal).mp h0)
    have hZeq : {y : 𝓧 | (g y : ℝ≥0∞) ≠ 0} = Zᶜ := by ext y; simp [Z]
    rw [hZeq, Measure.restrict_apply hZ.compl, inter_comm] at hnull
    rwa [Measure.restrict_apply hA]
  have hsup : γ.real Set.univ ≤ sSup (singularMassAdmissible π α) :=
    le_csSup (bddAbove_singularMassAdmissible π α) ⟨γ, ⟨Measure.restrict_le_self, hγ_ac⟩, rfl⟩
  have hpart : π.real Z + π.real Zᶜ = π.real Set.univ := by
    simpa using measureReal_add_measureReal_compl hZ (μ := π)
  have hγ_univ : γ.real Set.univ = π.real Zᶜ := measureReal_restrict_apply_univ Zᶜ
  rw [singularMass_def]
  linarith

/-- Pointwise minorant bound along Markov chain iterates: if `s` is jointly measurable and minorizes
`(T ^ N) x` on `Y`, then `singularMass π ((T ^ N) x) ≤ π.real {y | s x y = 0}` for every `x ∈ Y`.
-/
theorem singularMass_target_pow_le_real_minorant_eq_zero {T : Kernel 𝓧 𝓧}
    {π : Measure 𝓧} [IsProbabilityMeasure π] {Y : Set 𝓧} {N : ℕ} {s : 𝓧 → 𝓧 → ℝ≥0}
    (hs : Measurable (Function.uncurry s))
    (hminor : ∀ x ∈ Y, ∀ A : Set 𝓧, MeasurableSet A →
      ∫⁻ y in A, (s x y : ℝ≥0∞) ∂π ≤ (T ^ N : Kernel 𝓧 𝓧) x A)
    {x : 𝓧} (hx : x ∈ Y) :
    singularMass π ((T ^ N : Kernel 𝓧 𝓧) x) ≤ π.real {y : 𝓧 | s x y = 0} :=
  singularMass_target_le_real_minorant_eq_zero hs.of_uncurry_left (hminor x hx)

/-- **Eventual minorant density implies asymptotic domination**: under `T`-invariance of `π`,
`HasMinorantDensity T π` implies `HasAsymptoticDomination T π`. -/
theorem HasMinorantDensity.hasAsymptoticDomination {T : Kernel 𝓧 𝓧} [IsMarkovKernel T]
    {π : Measure 𝓧} [IsProbabilityMeasure π] (hπ : T.Invariant π)
    (hP : HasMinorantDensity T π) :
    HasAsymptoticDomination T π := by
  classical
  set ε : ℕ → ℝ := fun k ↦ (1 / 4 : ℝ) ^ (k + 1)
  set δ : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) ^ (k + 1)
  have hε_pos : ∀ k : ℕ, 0 < ε k := fun _ ↦ by positivity
  have hε_lt_one : ∀ k : ℕ, ε k < 1 := fun k ↦ by
    have hle : ε k ≤ (1 / 4 : ℝ) ^ 1 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.succ_le_succ (Nat.zero_le k))
    linarith
  have hδ_pos : ∀ k : ℕ, 0 < δ k := fun _ ↦ by positivity
  have hεδ : ∀ k : ℕ, ε k = δ k * δ k := fun k ↦ by dsimp [ε, δ]; rw [← mul_pow]; norm_num
  choose N _ Y Y' hY hY' s hs hYc hY'c hminor hzero using
    fun k ↦ hP (ε k) (hε_pos k) (hε_lt_one k)
  set A : ℕ → Set 𝓧 := fun k ↦ {x ∈ Y k | π.real {y : 𝓧 | s k x y = 0} ≤ δ k}
  have hAc_bound : ∀ k : ℕ, π (A k)ᶜ ≤ ENNReal.ofReal (3 * δ k) := fun k ↦ by
    set Z₀ : Set (𝓧 × 𝓧) := {q : 𝓧 × 𝓧 | s k q.1 q.2 = 0}
    have hZ₀ : MeasurableSet Z₀ := (hs k) (measurableSet_singleton 0)
    set Z : Set (𝓧 × 𝓧) := (Prod.fst ⁻¹' Y k) ∩ Z₀
    have hZ : MeasurableSet Z := ((hY k).preimage measurable_fst).inter hZ₀
    have hprod_le : (π.prod π) Z ≤ ENNReal.ofReal (2 * ε k) := by
      rw [Measure.prod_apply_symm hZ, ← lintegral_add_compl _ (hY' k)]
      have h1 : ∫⁻ y in Y' k, π ((fun x ↦ (x, y)) ⁻¹' Z) ∂π ≤ ENNReal.ofReal (ε k) := by
        calc
          ∫⁻ y in Y' k, π ((fun x ↦ (x, y)) ⁻¹' Z) ∂π
              ≤ ∫⁻ _ in Y' k, ENNReal.ofReal (ε k) ∂π := by
            refine setLIntegral_mono' (hY' k) fun y hy ↦ ?_
            rw [← ofReal_measureReal]
            exact ENNReal.ofReal_le_ofReal (hzero k y hy)
          _ = ENNReal.ofReal (ε k) * π (Y' k) := by rw [setLIntegral_const]
          _ ≤ ENNReal.ofReal (ε k) := (mul_le_mul' le_rfl prob_le_one).trans_eq (mul_one _)
      have h2 : ∫⁻ y in (Y' k)ᶜ, π ((fun x ↦ (x, y)) ⁻¹' Z) ∂π ≤ ENNReal.ofReal (ε k) := by
        calc
          ∫⁻ y in (Y' k)ᶜ, π ((fun x ↦ (x, y)) ⁻¹' Z) ∂π
              ≤ ∫⁻ _ in (Y' k)ᶜ, (1 : ℝ≥0∞) ∂π := lintegral_mono fun _ ↦ prob_le_one
          _ = π (Y' k)ᶜ := by rw [setLIntegral_one]
          _ ≤ ENNReal.ofReal (ε k) := by
            rw [← ofReal_measureReal]
            exact ENNReal.ofReal_le_ofReal (hY'c k)
      rw [show (2 : ℝ) * ε k = ε k + ε k by ring, ENNReal.ofReal_add (hε_pos k).le (hε_pos k).le]
      exact add_le_add h1 h2
    have hB_meas : MeasurableSet (Y k \ A k) :=
      (hY k).diff ((hY k).inter
        (measurableSet_le (measurable_measure_prodMk_left hZ₀).ennreal_toReal measurable_const))
    have hdiff_le : π (Y k \ A k) ≤ ENNReal.ofReal (2 * δ k) := by
      have hmarkov : ENNReal.ofReal (δ k) * π (Y k \ A k) ≤ (π.prod π) Z := by
        calc
          ENNReal.ofReal (δ k) * π (Y k \ A k)
              = ∫⁻ _ in Y k \ A k, ENNReal.ofReal (δ k) ∂π := by rw [setLIntegral_const]
          _ ≤ ∫⁻ x in Y k \ A k, π (Prod.mk x ⁻¹' Z) ∂π := by
            refine setLIntegral_mono' hB_meas fun x hx ↦ ?_
            have hxA : ¬ π.real {y : 𝓧 | s k x y = 0} ≤ δ k := fun hle ↦ hx.2 ⟨hx.1, hle⟩
            have hslice : Prod.mk x ⁻¹' Z = {y : 𝓧 | s k x y = 0} := by ext y; simp [Z, Z₀, hx.1]
            rw [hslice, ← ofReal_measureReal]
            exact ENNReal.ofReal_le_ofReal (not_le.mp hxA).le
          _ ≤ ∫⁻ x, π (Prod.mk x ⁻¹' Z) ∂π := lintegral_mono' Measure.restrict_le_self le_rfl
          _ = (π.prod π) Z := (Measure.prod_apply hZ).symm
      have hmul : ENNReal.ofReal (δ k) * π (Y k \ A k) ≤
          ENNReal.ofReal (δ k) * ENNReal.ofReal (2 * δ k) := by
        refine (hmarkov.trans hprod_le).trans_eq ?_
        rw [← ENNReal.ofReal_mul (hδ_pos k).le, hεδ k]; ring_nf
      exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr (hδ_pos k)).ne'
        ENNReal.ofReal_ne_top).mp hmul
    have hsub : (A k)ᶜ ⊆ (Y k)ᶜ ∪ (Y k \ A k) := fun x hx ↦
      if hxY : x ∈ Y k then Or.inr ⟨hxY, hx⟩ else Or.inl hxY
    have hYc_enn : π (Y k)ᶜ ≤ ENNReal.ofReal (δ k) := by
      rw [← ofReal_measureReal]
      refine ENNReal.ofReal_le_ofReal ((hYc k).trans ?_)
      have hδ_le : δ k ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
      rw [hεδ k]; nlinarith [hδ_pos k]
    calc
      π (A k)ᶜ ≤ π ((Y k)ᶜ ∪ (Y k \ A k)) := measure_mono hsub
      _ ≤ π (Y k)ᶜ + π (Y k \ A k) := measure_union_le _ _
      _ ≤ ENNReal.ofReal (δ k) + ENNReal.ofReal (2 * δ k) := add_le_add hYc_enn hdiff_le
      _ = ENNReal.ofReal (3 * δ k) := by
        rw [← ENNReal.ofReal_add (hδ_pos k).le (by positivity)]; ring_nf
  have hsum_fin : (∑' k : ℕ, π (A k)ᶜ) ≠ ⊤ := by
    have hsum_real : Summable fun k : ℕ ↦ 3 * δ k :=
      ((summable_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).mul_left
        (3 / 2 : ℝ)).congr fun k ↦ by dsimp [δ]; ring
    have htsum_top : (∑' k : ℕ, ENNReal.ofReal (3 * δ k)) ≠ ⊤ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum_real]
      exact ENNReal.ofReal_ne_top
    exact ne_top_of_le_ne_top htsum_top (tsum_le_tsum hAc_bound)
  filter_upwards [ae_eventually_notMem hsum_fin] with x hx
  rw [tendsto_order]
  refine ⟨fun c hc ↦ Eventually.of_forall fun _ ↦ hc.trans_le (singularMass_nonneg _ _),
    fun η hη ↦ ?_⟩
  have hδ_lim : Tendsto δ atTop (𝓝 0) :=
    (tendsto_add_atTop_iff_nat 1).mpr
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
  obtain ⟨k, hxk_not, hδk⟩ := (hx.and ((tendsto_order.mp hδ_lim).2 η hη)).exists
  have hxk : x ∈ A k := not_not.mp hxk_not
  have hNk : singularMass π ((T ^ (N k) : Kernel 𝓧 𝓧) x) ≤ δ k :=
    (singularMass_target_pow_le_real_minorant_eq_zero (hs k) (hminor k) hxk.1).trans hxk.2
  exact eventually_atTop.mpr ⟨N k, fun _ hn ↦
    ((antitone_singularMass_target_pow_apply T hπ x hn).trans hNk).trans_lt hδk⟩

end MinorantImpliesDomination

/-! ### Andersen–Jessen Joint Density Construction (`(C)` Implies `(J)`) -/

section AndersenJessenJointDensity

variable {𝓧 : Type*} [MeasurableSpace 𝓧]

/-- Stage-`k` Andersen–Jessen elementary partition density of a kernel `κ` with respect to `π` on a
countably generated measurable space `𝓧`: on the unique cell `P = countablePartitionSet k y` of
`countablePartition 𝓧 k` containing `y`, this equals `κ x P / π P` when `π P ≠ 0` and `0` when
`π P = 0`. -/
noncomputable def andersenJessenApprox (κ : Kernel 𝓧 𝓧) (π : Measure 𝓧)
    [MeasurableSpace.CountablyGenerated 𝓧] (k : ℕ) (x y : 𝓧) : ℝ≥0∞ :=
  if π (MeasurableSpace.countablePartitionSet k y) = 0 then 0
  else κ x (MeasurableSpace.countablePartitionSet k y) /
    π (MeasurableSpace.countablePartitionSet k y)

theorem andersenJessenApprox_def (κ : Kernel 𝓧 𝓧) (π : Measure 𝓧)
    [MeasurableSpace.CountablyGenerated 𝓧] (k : ℕ) (x y : 𝓧) :
    andersenJessenApprox κ π k x y =
      if π (MeasurableSpace.countablePartitionSet k y) = 0 then 0
      else κ x (MeasurableSpace.countablePartitionSet k y) /
        π (MeasurableSpace.countablePartitionSet k y) := rfl

/-- Explicit finite-sum representation of `andersenJessenApprox κ π k x y` over the atoms of
`countablePartition 𝓧 k`. -/
theorem andersenJessenApprox_eq_sum (κ : Kernel 𝓧 𝓧) (π : Measure 𝓧)
    [MeasurableSpace.CountablyGenerated 𝓧] (k : ℕ) (x y : 𝓧) :
    andersenJessenApprox κ π k x y =
      ∑ P ∈ (MeasurableSpace.finite_countablePartition 𝓧 k).toFinset,
        if π P = 0 then 0 else (κ x P / π P) * P.indicator 1 y := by
  classical
  set P₀ : Set 𝓧 := MeasurableSpace.countablePartitionSet k y
  have hP₀_mem : P₀ ∈ (MeasurableSpace.finite_countablePartition 𝓧 k).toFinset :=
    (Set.Finite.mem_toFinset _).mpr (MeasurableSpace.countablePartitionSet_mem k y)
  have hyP₀ : y ∈ P₀ := MeasurableSpace.mem_countablePartitionSet k y
  rw [Finset.sum_eq_single P₀]
  · simp [andersenJessenApprox, P₀, hyP₀]
  · intro P hP hne
    have hdisj : Disjoint P P₀ := MeasurableSpace.disjoint_countablePartition
      ((Set.Finite.mem_toFinset _).mp hP) (MeasurableSpace.countablePartitionSet_mem k y) hne
    simp [Disjoint.notMem_of_mem_right hdisj hyP₀]
  · exact fun h_abs ↦ absurd hP₀_mem h_abs

/-- Each stage-`k` Andersen–Jessen partition density is jointly measurable on `𝓧 × 𝓧`. -/
@[fun_prop]
theorem measurable_andersenJessenApprox (κ : Kernel 𝓧 𝓧) (π : Measure 𝓧)
    [MeasurableSpace.CountablyGenerated 𝓧] (k : ℕ) :
    Measurable (Function.uncurry (andersenJessenApprox κ π k)) := by
  have heq : Function.uncurry (andersenJessenApprox κ π k) = fun q : 𝓧 × 𝓧 ↦
      ∑ P ∈ (MeasurableSpace.finite_countablePartition 𝓧 k).toFinset,
        if π P = 0 then (0 : ℝ≥0∞) else (κ q.1 P / π P) * P.indicator 1 q.2 := by
    ext ⟨x, y⟩; exact andersenJessenApprox_eq_sum κ π k x y
  rw [heq]
  refine Finset.measurable_sum _ fun P hP ↦ ?_
  have hPm : MeasurableSet P :=
    MeasurableSpace.measurableSet_countablePartition k ((Set.Finite.mem_toFinset _).mp hP)
  split_ifs
  · exact measurable_const
  · exact (((κ.measurable_coe hPm).comp measurable_fst).div measurable_const).mul
      ((measurable_const.indicator hPm).comp measurable_snd)

/-- The Andersen–Jessen jointly measurable density `t(x, y) ∈ ℝ≥0` of `acPart (κ x) π`, obtained as
the finite-valued limit superior of `andersenJessenApprox κ π k x y` as `k → ∞`. -/
noncomputable def andersenJessenDensity (κ : Kernel 𝓧 𝓧) (π : Measure 𝓧)
    [MeasurableSpace.CountablyGenerated 𝓧] (x y : 𝓧) : ℝ≥0 :=
  let raw := limsup (fun k : ℕ ↦ andersenJessenApprox κ π k x y) atTop
  if raw = ⊤ then 0 else raw.toNNReal

theorem andersenJessenDensity_def (κ : Kernel 𝓧 𝓧) (π : Measure 𝓧)
    [MeasurableSpace.CountablyGenerated 𝓧] (x y : 𝓧) :
    andersenJessenDensity κ π x y =
      (let raw := limsup (fun k : ℕ ↦ andersenJessenApprox κ π k x y) atTop
       if raw = ⊤ then 0 else raw.toNNReal) := rfl

/-- The Andersen–Jessen limit density `andersenJessenDensity κ π` is jointly measurable on `𝓧 × 𝓧`.
-/
@[fun_prop]
theorem measurable_andersenJessenDensity (κ : Kernel 𝓧 𝓧) (π : Measure 𝓧)
    [MeasurableSpace.CountablyGenerated 𝓧] :
    Measurable (Function.uncurry (andersenJessenDensity κ π)) := by
  have hraw : Measurable fun q : 𝓧 × 𝓧 ↦
      limsup (fun k : ℕ ↦ andersenJessenApprox κ π k q.1 q.2) atTop :=
    Measurable.limsup fun k ↦ measurable_andersenJessenApprox κ π k
  have heq : Function.uncurry (andersenJessenDensity κ π) = fun q : 𝓧 × 𝓧 ↦
      (limsup (fun k : ℕ ↦ andersenJessenApprox κ π k q.1 q.2) atTop).toNNReal := by
    ext ⟨x, y⟩; dsimp [Function.uncurry, andersenJessenDensity]
    split_ifs with htop <;> simp [htop]
  rw [heq]; exact hraw.ennreal_toNNReal

private noncomputable def partitionCellAvg [MeasurableSpace.CountablyGenerated 𝓧]
    (lam : Measure 𝓧) (g : 𝓧 → ℝ) (k : ℕ) (y : 𝓧) : ℝ :=
  if lam (MeasurableSpace.countablePartitionSet k y) = 0 then 0
  else (∫ z in MeasurableSpace.countablePartitionSet k y, g z ∂lam) /
    lam.real (MeasurableSpace.countablePartitionSet k y)

private theorem measurable_partitionCellAvg [MeasurableSpace.CountablyGenerated 𝓧]
    (lam : Measure 𝓧) (g : 𝓧 → ℝ) (k : ℕ) :
    Measurable[countableFiltration 𝓧 k] (partitionCellAvg lam g k) := by
  let cellVal : MeasurableSpace.countablePartition 𝓧 k → ℝ := fun P ↦
    if lam P.1 = 0 then 0 else (∫ z in P.1, g z ∂lam) / lam.real P.1
  change Measurable[countableFiltration 𝓧 k]
    (cellVal ∘ fun y ↦ ⟨MeasurableSpace.countablePartitionSet k y,
      MeasurableSpace.countablePartitionSet_mem k y⟩)
  exact (show @Measurable _ ℝ ⊤ _ cellVal from fun _ _ ↦ trivial).comp
    (measurable_countablePartitionSet_subtype k ⊤)

private theorem partitionCellAvg_ae_eq_condExp [MeasurableSpace.CountablyGenerated 𝓧]
    (lam : Measure 𝓧) [IsFiniteMeasure lam] {g : 𝓧 → ℝ} (hg : Integrable g lam) (k : ℕ) :
    partitionCellAvg lam g k =ᵐ[lam] lam[g | countableFiltration 𝓧 k] := by
  have hsm := (measurable_partitionCellAvg lam g k).stronglyMeasurable
  have hsm_amb : StronglyMeasurable (partitionCellAvg lam g k) :=
    hsm.mono ((countableFiltration 𝓧).le k)
  classical
  set F := (MeasurableSpace.finite_countablePartition 𝓧 k).toFinset
  let val : Set 𝓧 → ℝ := fun P ↦ if lam P = 0 then 0 else (∫ z in P, g z ∂lam) / lam.real P
  set C : ℝ := ∑ P ∈ F, ‖val P‖
  have hC : ∀ y : 𝓧, ‖partitionCellAvg lam g k y‖ ≤ C := fun y ↦
    Finset.single_le_sum (f := fun P ↦ ‖val P‖) (fun _ _ ↦ norm_nonneg _)
      ((Set.Finite.mem_toFinset _).mpr (MeasurableSpace.countablePartitionSet_mem k y))
  have hint : Integrable (partitionCellAvg lam g k) lam :=
    (integrable_const C).mono' hsm_amb.aestronglyMeasurable (Eventually.of_forall hC)
  have hcell_int : ∀ P ∈ MeasurableSpace.countablePartition 𝓧 k,
      ∫ y in P, partitionCellAvg lam g k y ∂lam = ∫ y in P, g y ∂lam := fun P hP ↦ by
    have hPm : MeasurableSet P := MeasurableSpace.measurableSet_countablePartition k hP
    have hcongr : ∀ y ∈ P, partitionCellAvg lam g k y =
        (if lam P = 0 then 0 else (∫ z in P, g z ∂lam) / lam.real P) := fun y hy ↦ by
      simp [partitionCellAvg, MeasurableSpace.countablePartitionSet_of_mem hP hy]
    rw [setIntegral_congr_fun hPm hcongr, setIntegral_const, smul_eq_mul]
    by_cases h0 : lam P = 0
    · simp [h0, Measure.restrict_eq_zero.mpr h0]
    · rw [ite_eq_right h0]
      have hreal_ne : lam.real P ≠ 0 :=
        ENNReal.toReal_ne_zero.mpr ⟨h0, measure_ne_top lam P⟩
      exact mul_div_cancel₀ _ hreal_ne
  refine ae_eq_condExp_of_forall_setIntegral_eq ((countableFiltration 𝓧).le k) hg
    (fun _ _ _ ↦ hint.integrableOn) (fun s hs _ ↦ ?_) hsm.aestronglyMeasurable
  obtain ⟨S, hS_sub, rfl⟩ :=
    (MeasurableSpace.measurableSet_generateFrom_countablePartition_iff k s).mp hs
  rw [Set.sUnion_eq_biUnion]
  simp only [Finset.mem_coe]
  have hS_meas : ∀ P ∈ S, MeasurableSet P := fun P hP ↦
    MeasurableSpace.measurableSet_countablePartition k (hS_sub hP)
  have hS_disj : Set.PairwiseDisjoint (S : Set (Set 𝓧)) id := fun _ hP₁ _ hP₂ hne ↦
    MeasurableSpace.disjoint_countablePartition (hS_sub hP₁) (hS_sub hP₂) hne
  rw [integral_biUnion_finset S hS_meas hS_disj (fun _ _ ↦ hint.integrableOn),
    integral_biUnion_finset S hS_meas hS_disj (fun _ _ ↦ hg.integrableOn)]
  exact Finset.sum_congr rfl fun P hP ↦ hcell_int P (hS_sub hP)

private theorem ae_countablePartitionSet_measure_ne_zero [MeasurableSpace.CountablyGenerated 𝓧]
    (π : Measure 𝓧) (k : ℕ) :
    ∀ᵐ y ∂π, π (MeasurableSpace.countablePartitionSet k y) ≠ 0 := by
  classical
  set F := (MeasurableSpace.finite_countablePartition 𝓧 k).toFinset.filter fun P ↦ π P = 0
  have hnull : π (⋃ P ∈ F, P) = 0 := le_antisymm
    ((measure_biUnion_finset_le F id).trans_eq
      (Finset.sum_eq_zero fun _ hP ↦ (Finset.mem_filter.mp hP).2)) zero_le
  have hsub : {y : 𝓧 | ¬ π (MeasurableSpace.countablePartitionSet k y) ≠ 0} ⊆ ⋃ P ∈ F, P := by
    intro y hy
    change ¬ π (MeasurableSpace.countablePartitionSet k y) ≠ 0 at hy
    rw [not_not] at hy
    exact Set.mem_biUnion (Finset.mem_filter.mpr ⟨(Set.Finite.mem_toFinset _).mpr
      (MeasurableSpace.countablePartitionSet_mem k y), hy⟩)
      (MeasurableSpace.mem_countablePartitionSet k y)
  rw [ae_iff]; exact measure_mono_null hsub hnull

private theorem andersenJessen_pointwise_core (κ : Kernel 𝓧 𝓧) [IsFiniteKernel κ]
    (π : Measure 𝓧) [IsFiniteMeasure π] [MeasurableSpace.CountablyGenerated 𝓧] (x : 𝓧) :
    (∀ A : Set 𝓧, MeasurableSet A →
      acPart (κ x) π A = ∫⁻ y in A, (andersenJessenDensity κ π x y : ℝ≥0∞) ∂π) ∧
    (∀ᵐ y ∂π, Tendsto (fun k : ℕ ↦ andersenJessenApprox κ π k x y)
      atTop (𝓝 (andersenJessenDensity κ π x y : ℝ≥0∞))) := by
  set α : Measure 𝓧 := κ x
  set lam : Measure 𝓧 := π + α
  have hπ_le : π ≤ lam := Measure.le_add_right le_rfl
  have hα_le : α ≤ lam := Measure.le_add_left le_rfl
  have hπ_ac : π ≪ lam := Measure.absolutelyContinuous_of_le hπ_le
  have hα_ac : α ≪ lam := Measure.absolutelyContinuous_of_le hα_le
  set u : 𝓧 → ℝ := fun y ↦ (π.rnDeriv lam y).toReal
  set v : 𝓧 → ℝ := fun y ↦ (α.rnDeriv lam y).toReal
  have hu_meas : Measurable u := (Measure.measurable_rnDeriv π lam).ennreal_toReal
  have hv_meas : Measurable v := (Measure.measurable_rnDeriv α lam).ennreal_toReal
  have hu_nn : ∀ y : 𝓧, 0 ≤ u y := fun _ ↦ ENNReal.toReal_nonneg
  have hv_nn : ∀ y : 𝓧, 0 ≤ v y := fun _ ↦ ENNReal.toReal_nonneg
  have hu_int : Integrable u lam :=
    integrable_toReal_of_lintegral_ne_top (Measure.measurable_rnDeriv π lam).aemeasurable
      ((Measure.lintegral_rnDeriv_le).trans_lt (measure_lt_top π Set.univ)).ne
  have hv_int : Integrable v lam :=
    integrable_toReal_of_lintegral_ne_top (Measure.measurable_rnDeriv α lam).aemeasurable
      ((Measure.lintegral_rnDeriv_le).trans_lt (measure_lt_top α Set.univ)).ne
  have hu_sm : StronglyMeasurable[⨆ k, countableFiltration 𝓧 k] u := by
    rw [iSup_countableFiltration 𝓧]; exact hu_meas.stronglyMeasurable
  have hv_sm : StronglyMeasurable[⨆ k, countableFiltration 𝓧 k] v := by
    rw [iSup_countableFiltration 𝓧]; exact hv_meas.stronglyMeasurable
  have hu_levy_π := hπ_ac.ae_le (hu_int.tendsto_ae_condExp hu_sm)
  have hv_levy_π := hπ_ac.ae_le (hv_int.tendsto_ae_condExp hv_sm)
  have hu_cell_π := ae_all_iff.mpr fun k ↦ hπ_ac.ae_le (partitionCellAvg_ae_eq_condExp lam hu_int k)
  have hv_cell_π := ae_all_iff.mpr fun k ↦ hπ_ac.ae_le (partitionCellAvg_ae_eq_condExp lam hv_int k)
  have hcell_pos_π := ae_all_iff.mpr fun k ↦ ae_countablePartitionSet_measure_ne_zero π k
  set S : Set 𝓧 := {y : 𝓧 | u y = 0}
  have hS_meas : MeasurableSet S := hu_meas (measurableSet_singleton 0)
  have hπS : π S = 0 := by
    rw [← Measure.setLIntegral_rnDeriv hπ_ac S]
    refine (lintegral_eq_zero_iff (Measure.measurable_rnDeriv π lam)).mpr ?_
    filter_upwards [ae_restrict_of_ae (Measure.rnDeriv_lt_top π lam), ae_restrict_mem hS_meas]
      with y hlt hyS
    have h0 : (π.rnDeriv lam y).toReal = 0 := hyS
    rw [ENNReal.toReal_eq_zero_iff] at h0
    exact h0.resolve_right hlt.ne
  have hu_pos_π : ∀ᵐ y ∂π, 0 < u y := by
    rw [ae_iff]
    exact measure_mono_null (fun y hy ↦ le_antisymm (not_lt.mp hy) (hu_nn y)) hπS
  have hratio_tendsto : ∀ᵐ y ∂π,
      Tendsto (fun k : ℕ ↦ andersenJessenApprox κ π k x y)
        atTop (𝓝 (ENNReal.ofReal (v y / u y))) := by
    filter_upwards [hu_levy_π, hv_levy_π, hu_cell_π, hv_cell_π, hcell_pos_π, hu_pos_π]
      with y hu_lim hv_lim hu_eq hv_eq hP_ne hu_pos
    have hdiv_lim : Tendsto (fun k : ℕ ↦ partitionCellAvg lam v k y / partitionCellAvg lam u k y)
        atTop (𝓝 (v y / u y)) :=
      (hv_lim.congr fun k ↦ (hv_eq k).symm).div (hu_lim.congr fun k ↦ (hu_eq k).symm) hu_pos.ne'
    refine (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hdiv_lim).congr fun k ↦ ?_
    set P := MeasurableSpace.countablePartitionSet k y
    have hπP_ne : π P ≠ 0 := hP_ne k
    have hlamP_ne : lam P ≠ 0 := fun h0 ↦ hπP_ne (le_antisymm ((hπ_le P).trans h0.le) zero_le)
    have hlamP_real_pos : 0 < lam.real P := ENNReal.toReal_pos hlamP_ne (measure_ne_top lam P)
    have hπP_real_pos : 0 < π.real P := ENNReal.toReal_pos hπP_ne (measure_ne_top π P)
    have hu_P : partitionCellAvg lam u k y = π.real P / lam.real P := by
      rw [partitionCellAvg, show MeasurableSpace.countablePartitionSet k y = P from rfl,
        ite_eq_right hlamP_ne, Measure.setIntegral_toReal_rnDeriv hπ_ac P]
    have hv_P : partitionCellAvg lam v k y = α.real P / lam.real P := by
      rw [partitionCellAvg, show MeasurableSpace.countablePartitionSet k y = P from rfl,
        ite_eq_right hlamP_ne, Measure.setIntegral_toReal_rnDeriv hα_ac P]
    dsimp only [Function.comp_apply]
    rw [hu_P, hv_P, div_div_div_cancel_right₀ hlamP_real_pos.ne', andersenJessenApprox,
      show MeasurableSpace.countablePartitionSet k y = P from rfl, ite_eq_right hπP_ne,
      ENNReal.ofReal_div_of_pos hπP_real_pos, ofReal_measureReal, ofReal_measureReal]
  have hden_ae : ∀ᵐ y ∂π,
      (andersenJessenDensity κ π x y : ℝ≥0∞) = ENNReal.ofReal (v y / u y) := by
    filter_upwards [hratio_tendsto] with y hy
    simp [andersenJessenDensity, hy.limsup_eq, ENNReal.ofReal_ne_top,
      ENNReal.coe_toNNReal ENNReal.ofReal_ne_top]
  have hconv_ae : ∀ᵐ y ∂π,
      Tendsto (fun k : ℕ ↦ andersenJessenApprox κ π k x y)
        atTop (𝓝 (andersenJessenDensity κ π x y : ℝ≥0∞)) := by
    filter_upwards [hratio_tendsto, hden_ae] with _ hy hyeq; rwa [hyeq]
  have hac_eq_restrict : acPart α π = α.restrict Sᶜ := by
    have hadd : α = α.restrict Sᶜ + α.restrict S :=
      (Measure.restrict_add_restrict_compl hS_meas).symm.trans (add_comm _ _)
    have hac : α.restrict Sᶜ ≪ π := by
      refine Measure.AbsolutelyContinuous.mk fun A hA hπA ↦ ?_
      have hint0 : ∫⁻ y in A, π.rnDeriv lam y ∂lam = 0 := by
        rwa [Measure.setLIntegral_rnDeriv hπ_ac A]
      have hae0 : π.rnDeriv lam =ᵐ[lam.restrict A] 0 :=
        (lintegral_eq_zero_iff (Measure.measurable_rnDeriv π lam)).mp hint0
      have hlam_diff : lam (A ∩ Sᶜ) = 0 := by
        have hnull : (lam.restrict A) {y : 𝓧 | π.rnDeriv lam y ≠ 0} = 0 := ae_iff.mp hae0
        rw [Measure.restrict_apply' hA] at hnull
        have hsub : A ∩ Sᶜ ⊆ {y : 𝓧 | π.rnDeriv lam y ≠ 0} ∩ A := fun y hy ↦
          ⟨fun h0 ↦ hy.2 (by simp [S, u, h0]), hy.1⟩
        exact measure_mono_null hsub hnull
      rw [Measure.restrict_apply hA]
      exact le_antisymm ((hα_le (A ∩ Sᶜ)).trans hlam_diff.le) zero_le
    have hsg : ∃ E : Set 𝓧, MeasurableSet E ∧ π E = 0 ∧ (α.restrict S) Eᶜ = 0 :=
      ⟨S, hS_meas, hπS, by simp [Measure.restrict_apply hS_meas.compl]⟩
    exact (eq_acPart_and_singPart_of_add hadd hac hsg).1.symm
  refine ⟨fun A hA ↦ ?_, hconv_ae⟩
  have hπ_wd : π = lam.withDensity (fun y ↦ ENNReal.ofReal (u y)) := by
    rw [← Measure.withDensity_rnDeriv_eq π lam hπ_ac]
    refine withDensity_congr_ae ?_
    filter_upwards [Measure.rnDeriv_lt_top π lam] with _ hlt
    exact (ENNReal.ofReal_toReal hlt.ne).symm
  have hα_wd : α = lam.withDensity (fun y ↦ ENNReal.ofReal (v y)) := by
    rw [← Measure.withDensity_rnDeriv_eq α lam hα_ac]
    refine withDensity_congr_ae ?_
    filter_upwards [Measure.rnDeriv_lt_top α lam] with _ hlt
    exact (ENNReal.ofReal_toReal hlt.ne).symm
  have hvu_meas : Measurable fun y : 𝓧 ↦ ENNReal.ofReal (v y / u y) :=
    (hv_meas.div hu_meas).ennreal_ofReal
  calc
    acPart α π A = α (A \ S) := by rw [hac_eq_restrict, Measure.restrict_apply hA, Set.sdiff_eq]
    _ = ∫⁻ y in A \ S, ENNReal.ofReal (v y) ∂lam := by
      conv_lhs => rw [hα_wd]
      rw [withDensity_apply _ (hA.diff hS_meas)]
    _ = ∫⁻ y in A \ S, ENNReal.ofReal (v y / u y) * ENNReal.ofReal (u y) ∂lam := by
      refine setLIntegral_congr_fun (hA.diff hS_meas) fun y hy ↦ ?_
      have hu_pos : 0 < u y := lt_of_le_of_ne (hu_nn y) (Ne.symm hy.2)
      rw [← ENNReal.ofReal_mul (div_nonneg (hv_nn y) hu_pos.le), div_mul_cancel₀ _ hy.2]
    _ = ∫⁻ y in A \ S, ENNReal.ofReal (v y / u y) ∂π := by
      conv_rhs => rw [hπ_wd]
      rw [setLIntegral_withDensity_eq_setLIntegral_mul lam hu_meas.ennreal_ofReal hvu_meas
        (hA.diff hS_meas)]
      exact setLIntegral_congr_fun (hA.diff hS_meas) fun _ _ ↦ mul_comm _ _
    _ = ∫⁻ y in A, ENNReal.ofReal (v y / u y) ∂π := by
      have hsplit := lintegral_inter_add_sdiff (f := fun y ↦ ENNReal.ofReal (v y / u y))
        A hS_meas (μ := π)
      rw [setLIntegral_measure_zero _ _ (measure_mono_null Set.inter_subset_right hπS),
        zero_add] at hsplit
      exact hsplit
    _ = ∫⁻ y in A, (andersenJessenDensity κ π x y : ℝ≥0∞) ∂π :=
      setLIntegral_congr_fun_ae hA (hden_ae.mono fun _ hy _ ↦ hy.symm)

/-- For any finite kernel `κ` and finite measure `π` on a countably generated measurable space `𝓧`,
`andersenJessenDensity κ π x` is a `π`-density of `acPart (κ x) π` at every `x : 𝓧`. -/
theorem acPart_apply_eq_setLIntegral_andersenJessenDensity (κ : Kernel 𝓧 𝓧) [IsFiniteKernel κ]
    (π : Measure 𝓧) [IsFiniteMeasure π] [MeasurableSpace.CountablyGenerated 𝓧]
    (x : 𝓧) {A : Set 𝓧} (hA : MeasurableSet A) :
    acPart (κ x) π A = ∫⁻ y in A, (andersenJessenDensity κ π x y : ℝ≥0∞) ∂π :=
  (andersenJessen_pointwise_core κ π x).1 A hA

/-- For any finite kernel `κ` and finite measure `π` on a countably generated measurable space `𝓧`,
`andersenJessenDensity κ π` minorizes `κ x` on every measurable set `A` at every state `x : 𝓧`. -/
theorem setLIntegral_andersenJessenDensity_le (κ : Kernel 𝓧 𝓧) [IsFiniteKernel κ]
    (π : Measure 𝓧) [IsFiniteMeasure π] [MeasurableSpace.CountablyGenerated 𝓧]
    (x : 𝓧) {A : Set 𝓧} (hA : MeasurableSet A) :
    ∫⁻ y in A, (andersenJessenDensity κ π x y : ℝ≥0∞) ∂π ≤ κ x A :=
  (acPart_apply_eq_setLIntegral_andersenJessenDensity κ π x hA).symm.trans_le (acPart_le (κ x) π A)

/-- For any finite kernel `κ` and finite measure `π` on a countably generated measurable space `𝓧`,
`andersenJessenDensity κ π x =ᵐ[π] acDensity (κ x) π` at every state `x : 𝓧`. -/
theorem andersenJessenDensity_ae_eq_acDensity (κ : Kernel 𝓧 𝓧) [IsFiniteKernel κ]
    (π : Measure 𝓧) [IsFiniteMeasure π] [MeasurableSpace.CountablyGenerated 𝓧] (x : 𝓧) :
    andersenJessenDensity κ π x =ᵐ[π] acDensity (κ x) π := by
  have htx : Measurable (andersenJessenDensity κ π x) :=
    (measurable_andersenJessenDensity κ π).of_uncurry_left
  have hwd : π.withDensity (fun y ↦ (andersenJessenDensity κ π x y : ℝ≥0∞)) =
      π.withDensity (fun y ↦ (acDensity (κ x) π y : ℝ≥0∞)) := by
    rw [withDensity_acDensity_eq_acPart]
    ext A hA
    rw [withDensity_apply _ hA, acPart_apply_eq_setLIntegral_andersenJessenDensity κ π x hA]
  filter_upwards [(withDensity_eq_iff_of_sigmaFinite htx.coe_nnreal_ennreal.aemeasurable
    (measurable_acDensity _ _).coe_nnreal_ennreal.aemeasurable).mp hwd] with _ hy
  exact ENNReal.coe_inj.mp hy

/-- **Andersen–Jessen theorem for kernel partition densities**: at every starting state `x : 𝓧`, the
elementary partition densities `andersenJessenApprox κ π k x y` converge `π`-almost everywhere as
`k → ∞` to `(acDensity (κ x) π y : ℝ≥0∞)`, washing out the singular part of `κ x` in the limit. -/
theorem tendsto_ae_andersenJessenApprox (κ : Kernel 𝓧 𝓧) [IsFiniteKernel κ]
    (π : Measure 𝓧) [IsFiniteMeasure π] [MeasurableSpace.CountablyGenerated 𝓧] (x : 𝓧) :
    ∀ᵐ y ∂π, Tendsto (fun k : ℕ ↦ andersenJessenApprox κ π k x y)
      atTop (𝓝 (acDensity (κ x) π y : ℝ≥0∞)) := by
  filter_upwards [(andersenJessen_pointwise_core κ π x).2,
    andersenJessenDensity_ae_eq_acDensity κ π x] with _ hconv heq
  rwa [← heq]

/-- **Countably generated sigma-algebra implies joint Lebesgue densities (with full properties)**:
on a countably generated measurable space `𝓧`, every iterate `(T ^ n)` of a Markov kernel `T` admits
a jointly measurable density `t` for `acPart ((T ^ n) x) π` satisfying `t x =ᵐ[π] acDensity ((T ^ n)
x) π` and `∫⁻ y in A, t x y ∂π ≤ (T ^ n) x A` for every `x` and measurable `A`. -/
theorem exists_jointLebesgueDensity_of_countablyGenerated (T : Kernel 𝓧 𝓧) [IsMarkovKernel T]
    (π : Measure 𝓧) [IsProbabilityMeasure π] [MeasurableSpace.CountablyGenerated 𝓧] (n : ℕ) :
    ∃ t : 𝓧 → 𝓧 → ℝ≥0, Measurable (Function.uncurry t) ∧
      (∀ x : 𝓧, ∀ A : Set 𝓧, MeasurableSet A →
        acPart ((T ^ n : Kernel 𝓧 𝓧) x) π A = ∫⁻ y in A, (t x y : ℝ≥0∞) ∂π) ∧
      (∀ x : 𝓧, t x =ᵐ[π] acDensity ((T ^ n : Kernel 𝓧 𝓧) x) π) ∧
      (∀ x : 𝓧, ∀ A : Set 𝓧, MeasurableSet A →
        ∫⁻ y in A, (t x y : ℝ≥0∞) ∂π ≤ (T ^ n : Kernel 𝓧 𝓧) x A) :=
  ⟨andersenJessenDensity (T ^ n : Kernel 𝓧 𝓧) π,
    measurable_andersenJessenDensity (T ^ n : Kernel 𝓧 𝓧) π,
    fun x _ hA ↦ acPart_apply_eq_setLIntegral_andersenJessenDensity (T ^ n) π x hA,
    andersenJessenDensity_ae_eq_acDensity (T ^ n) π,
    fun x _ hA ↦ setLIntegral_andersenJessenDensity_le (T ^ n) π x hA⟩

/-- **`(C)` implies `(J)`**: for any Markov kernel `T` and probability measure `π` on a countably
generated measurable space `𝓧`, `HasJointLebesgueDensity T π` holds (without even requiring
`T`-invariance of `π`). -/
theorem hasJointLebesgueDensity_of_countablyGenerated (T : Kernel 𝓧 𝓧) [IsMarkovKernel T]
    (π : Measure 𝓧) [IsProbabilityMeasure π] [MeasurableSpace.CountablyGenerated 𝓧] :
    HasJointLebesgueDensity T π := by
  intro n _
  obtain ⟨t, ht, hden, -, -⟩ := exists_jointLebesgueDensity_of_countablyGenerated T π n
  exact ⟨t, ht, hden⟩

end AndersenJessenJointDensity

/-! ### Asymptotic Domination `(L)` Implies Minorant Density `(P)` under `(J)` -/

section DominationImpliesMinorant

variable {𝓧 : Type*} [MeasurableSpace 𝓧]

/-- **`(L)` implies `(P)` under `(J)`**: if `π` is `T`-invariant and `T` satisfies both
`HasJointLebesgueDensity T π` and `HasAsymptoticDomination T π`, then `HasMinorantDensity T π`
holds. -/
theorem hasMinorantDensity_of_hasJointLebesgueDensity_and_hasAsymptoticDomination
    {T : Kernel 𝓧 𝓧} [IsMarkovKernel T] {π : Measure 𝓧} [IsProbabilityMeasure π]
    (hπ : T.Invariant π) (hJ : HasJointLebesgueDensity T π)
    (hL : HasAsymptoticDomination T π) :
    HasMinorantDensity T π := by
  classical
  intro ε hε₀ _hε₁
  choose t ht hden using fun k : ℕ ↦ hJ (k + 1) (Nat.succ_le_succ (Nat.zero_le k))
  set X : ℕ → Set 𝓧 := fun k ↦ {x : 𝓧 | π.real {y : 𝓧 | t k x y = 0} ≤ ε ^ 2}
  have hX_eq : ∀ k : ℕ,
      X k = {x : 𝓧 | singularMass π ((T ^ (k + 1) : Kernel 𝓧 𝓧) x) ≤ ε ^ 2} := fun k ↦ by
    ext x; simp [X, singularMass_target_pow_eq_real_density_eq_zero (ht k) (hden k) x]
  have hX_meas : ∀ k : ℕ, MeasurableSet (X k) := fun k ↦ by
    rw [hX_eq k]
    exact measurableSet_le (measurable_singularMass_target_pow_of_density (ht k) (hden k))
      measurable_const
  have hX_mono : Monotone X := fun _ _ hij _ hx ↦ by
    rw [hX_eq] at hx ⊢
    exact (antitone_singularMass_target_pow_apply T hπ _ (Nat.add_le_add_right hij 1)).trans hx
  have hX_iUnion_compl : π (⋃ k : ℕ, X k)ᶜ = 0 := by
    have hae_mem : ∀ᵐ x ∂π, x ∈ ⋃ k : ℕ, X k := by
      filter_upwards [hL] with x hx
      obtain ⟨n, hn⟩ := (((tendsto_order.mp hx).2 (ε ^ 2) (sq_pos_of_pos hε₀)).and
        (eventually_ge_atTop 1)).exists
      refine Set.mem_iUnion.mpr ⟨n - 1, ?_⟩
      rw [hX_eq (n - 1), Nat.sub_add_cancel hn.2]; exact hn.1.le
    rwa [ae_iff] at hae_mem
  have hX_iUnion : π (⋃ k : ℕ, X k) = 1 :=
    (prob_compl_eq_zero_iff (MeasurableSet.iUnion hX_meas)).mp hX_iUnion_compl
  have hX_tendsto : Tendsto (fun k : ℕ ↦ π (X k)) atTop (𝓝 1) :=
    hX_iUnion ▸ tendsto_measure_iUnion_atTop (μ := π) hX_mono
  have hX_real_tendsto : Tendsto (fun k : ℕ ↦ π.real (X k)) atTop (𝓝 1) := by
    simpa only [Measure.real, Function.comp_def, ENNReal.toReal_one] using
      (ENNReal.continuousAt_toReal ENNReal.one_ne_top).tendsto.comp hX_tendsto
  have hXc_tendsto : Tendsto (fun k : ℕ ↦ π.real (X k)ᶜ) atTop (𝓝 0) := by
    have hsub : Tendsto (fun k : ℕ ↦ (1 : ℝ) - π.real (X k)) atTop (𝓝 ((1 : ℝ) - 1)) :=
      tendsto_const_nhds.sub hX_real_tendsto
    rw [sub_self] at hsub
    refine hsub.congr fun k ↦ ?_
    have hpart : π.real (X k) + π.real (X k)ᶜ = 1 := by
      simpa using measureReal_add_measureReal_compl (hX_meas k) (μ := π)
    linarith
  obtain ⟨k₀, hk₀⟩ := ((tendsto_order.mp hXc_tendsto).2 ε hε₀).exists
  set N : ℕ := k₀ + 1
  set Y : Set 𝓧 := X k₀
  set s : 𝓧 → 𝓧 → ℝ≥0 := t k₀
  set Z : Set (𝓧 × 𝓧) := (Prod.fst ⁻¹' Y) ∩ {q : 𝓧 × 𝓧 | s q.1 q.2 = 0}
  have hZ : MeasurableSet Z :=
    ((hX_meas k₀).preimage measurable_fst).inter ((ht k₀) (measurableSet_singleton 0))
  have hprod_le : (π.prod π) Z ≤ ENNReal.ofReal (ε ^ 2) := by
    rw [Measure.prod_apply hZ, ← lintegral_add_compl _ (hX_meas k₀)]
    have hcompl0 : ∫⁻ x in Yᶜ, π (Prod.mk x ⁻¹' Z) ∂π = 0 := by
      refine (setLIntegral_congr_fun (hX_meas k₀).compl fun x hx ↦ ?_).trans lintegral_zero
      have hempty : Prod.mk x ⁻¹' Z = ∅ := by ext y; simp [Z, show x ∉ Y from hx]
      simp [hempty]
    rw [hcompl0, add_zero]
    calc
      ∫⁻ x in Y, π (Prod.mk x ⁻¹' Z) ∂π ≤ ∫⁻ _ in Y, ENNReal.ofReal (ε ^ 2) ∂π := by
        refine setLIntegral_mono' (hX_meas k₀) fun x hx ↦ ?_
        have hslice : Prod.mk x ⁻¹' Z = {y : 𝓧 | s x y = 0} := by ext y; simp [Z, hx]
        rw [hslice, ← ofReal_measureReal]; exact ENNReal.ofReal_le_ofReal hx
      _ = ENNReal.ofReal (ε ^ 2) * π Y := by rw [setLIntegral_const]
      _ ≤ ENNReal.ofReal (ε ^ 2) := (mul_le_mul' le_rfl prob_le_one).trans_eq (mul_one _)
  set Y' : Set 𝓧 := {y : 𝓧 | π.real {x ∈ Y | s x y = 0} ≤ ε}
  have hY'_meas : MeasurableSet Y' :=
    measurableSet_le (measurable_measure_prodMk_right hZ).ennreal_toReal measurable_const
  have hY'c_le : π.real Y'ᶜ ≤ ε := by
    have hmarkov : ENNReal.ofReal ε * π Y'ᶜ ≤ ENNReal.ofReal (ε ^ 2) := by
      calc
        ENNReal.ofReal ε * π Y'ᶜ = ∫⁻ _ in Y'ᶜ, ENNReal.ofReal ε ∂π := by rw [setLIntegral_const]
        _ ≤ ∫⁻ y in Y'ᶜ, π ((fun x ↦ (x, y)) ⁻¹' Z) ∂π := by
          refine setLIntegral_mono' hY'_meas.compl fun y hy ↦ ?_
          change ENNReal.ofReal ε ≤ π {x ∈ Y | s x y = 0}
          rw [← ofReal_measureReal]
          exact ENNReal.ofReal_le_ofReal (not_le.mp hy).le
        _ ≤ ∫⁻ y, π ((fun x ↦ (x, y)) ⁻¹' Z) ∂π := lintegral_mono' Measure.restrict_le_self le_rfl
        _ = (π.prod π) Z := (Measure.prod_apply_symm hZ).symm
        _ ≤ ENNReal.ofReal (ε ^ 2) := hprod_le
    rw [sq, ENNReal.ofReal_mul hε₀.le] at hmarkov
    have h_enn : π Y'ᶜ ≤ ENNReal.ofReal ε :=
      (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr hε₀).ne'
        ENNReal.ofReal_ne_top).mp hmarkov
    rw [Measure.real, ← ENNReal.toReal_ofReal hε₀.le]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top h_enn
  refine ⟨N, Nat.succ_le_succ (Nat.zero_le k₀), Y, Y', hX_meas k₀, hY'_meas, s, ht k₀,
    hk₀.le, hY'c_le, fun x _ A hA ↦ ?_, fun _ hy ↦ hy⟩
  exact (hden k₀ x A hA).symm.trans_le (acPart_le ((T ^ N : Kernel 𝓧 𝓧) x) π A)

/-- **Equivalence of `(L)` and `(P)` under `(J)`**: when `π` is `T`-invariant and
`HasJointLebesgueDensity T π` holds, `HasAsymptoticDomination T π` is equivalent to
`HasMinorantDensity T π`. -/
theorem hasAsymptoticDomination_iff_hasMinorantDensity_of_hasJointLebesgueDensity
    {T : Kernel 𝓧 𝓧} [IsMarkovKernel T] {π : Measure 𝓧} [IsProbabilityMeasure π]
    (hπ : T.Invariant π) (hJ : HasJointLebesgueDensity T π) :
    HasAsymptoticDomination T π ↔ HasMinorantDensity T π :=
  ⟨hasMinorantDensity_of_hasJointLebesgueDensity_and_hasAsymptoticDomination hπ hJ,
    HasMinorantDensity.hasAsymptoticDomination hπ⟩

/-- **Equivalence of `(L)` and `(P)` under `(C)`**: on a countably generated measurable space `𝓧`,
when `π` is `T`-invariant, `HasAsymptoticDomination T π` is equivalent to `HasMinorantDensity T π`.
-/
theorem hasAsymptoticDomination_iff_hasMinorantDensity_of_countablyGenerated
    {T : Kernel 𝓧 𝓧} [IsMarkovKernel T] {π : Measure 𝓧} [IsProbabilityMeasure π]
    [MeasurableSpace.CountablyGenerated 𝓧] (hπ : T.Invariant π) :
    HasAsymptoticDomination T π ↔ HasMinorantDensity T π :=
  hasAsymptoticDomination_iff_hasMinorantDensity_of_hasJointLebesgueDensity hπ
    (hasJointLebesgueDensity_of_countablyGenerated T π)

end DominationImpliesMinorant

/-! ### Main Theorem: Asymptotic Equivalence with the Target -/

section AsymptoticEquivalenceMain

variable {𝓧 : Type*} [MeasurableSpace 𝓧]

/-- Necessity of asymptotic equivalence with the target (free of invariance and density
hypotheses): pointwise total-variation convergence `supTVDist ((T ^ n) x) π → 0` for every `x : 𝓧`
implies both `HasAsymptoticAbsCont T π` and `HasAsymptoticDomination T π`. -/
theorem asymptotic_equivalence_of_forall_pointwise_tendsto_supTVDist {T : Kernel 𝓧 𝓧}
    [IsMarkovKernel T] {π : Measure 𝓧} [IsProbabilityMeasure π]
    (hconv : ∀ x : 𝓧, Tendsto (fun n : ℕ ↦ supTVDist ((T ^ n : Kernel 𝓧 𝓧) x) π) atTop (𝓝 0)) :
    HasAsymptoticAbsCont T π ∧ HasAsymptoticDomination T π :=
  ⟨fun x ↦ (tendsto_singularMass_of_tendsto_supTVDist T π x (hconv x)).1,
    Eventually.of_forall fun x ↦ (tendsto_singularMass_of_tendsto_supTVDist T π x (hconv x)).2⟩

/-- Pointwise total-variation convergence from every starting state `x : 𝓧` is equivalent to
total-variation convergence from every initial probability measure `μ` (without requiring
invariance or `(J)`). -/
theorem forall_pointwise_tendsto_supTVDist_iff_forall_prob {T : Kernel 𝓧 𝓧} [IsMarkovKernel T]
    {π : Measure 𝓧} [IsProbabilityMeasure π] :
    (∀ x : 𝓧, Tendsto (fun n : ℕ ↦ supTVDist ((T ^ n : Kernel 𝓧 𝓧) x) π) atTop (𝓝 0)) ↔
      ∀ μ : Measure 𝓧, IsProbabilityMeasure μ →
        Tendsto (fun n : ℕ ↦ supTVDist ((T ^ n : Kernel 𝓧 𝓧) ∘ₘ μ) π) atTop (𝓝 0) := by
  refine ⟨fun hpt μ hμ ↦ @tendsto_supTVDist_of_forall_pointwise _ _ T _ π _ μ hμ hpt,
    fun hprob x ↦ ?_⟩
  simpa only [Measure.dirac_bind (T ^ _ : Kernel 𝓧 𝓧).measurable x] using
    hprob (Measure.dirac x) inferInstance

/-- Pointwise total-variation convergence `supTVDist ((T ^ n) x) π → 0` for every `x : 𝓧` forces
`π` to be the unique `T`-invariant probability measure. -/
theorem unique_invariant_of_forall_pointwise_tendsto_supTVDist {T : Kernel 𝓧 𝓧} [IsMarkovKernel T]
    {π π' : Measure 𝓧} [IsProbabilityMeasure π] [IsProbabilityMeasure π']
    (hconv : ∀ x : 𝓧, Tendsto (fun n : ℕ ↦ supTVDist ((T ^ n : Kernel 𝓧 𝓧) x) π) atTop (𝓝 0))
    (hπ' : T.Invariant π') : π' = π := by
  have hcomp := tendsto_supTVDist_of_forall_pointwise π' hconv
  simp only [hπ'.pow_comp] at hcomp
  exact (supTVDist_eq_zero_iff π' π).mp (tendsto_nhds_unique tendsto_const_nhds hcomp)

/-- **Convergence and uniqueness under asymptotic equivalence**: if `π` is a `T`-invariant
probability measure of a Markov kernel `T` satisfying `HasJointLebesgueDensity T π`,
`HasAsymptoticAbsCont T π`, and `HasAsymptoticDomination T π`, then `(T ^ n) ∘ₘ μ` converges in
supremum total variation distance to `π` for every probability measure `μ`, and `π` is the unique
`T`-invariant probability measure. -/
theorem tendsto_supTVDist_and_unique_of_asymptotic_equivalence {T : Kernel 𝓧 𝓧}
    [IsMarkovKernel T] {π : Measure 𝓧} [IsProbabilityMeasure π]
    (hπ : T.Invariant π) (hJ : HasJointLebesgueDensity T π)
    (hS : HasAsymptoticAbsCont T π) (hL : HasAsymptoticDomination T π) :
    (∀ μ : Measure 𝓧, IsProbabilityMeasure μ →
      Tendsto (fun n : ℕ ↦ supTVDist ((T ^ n : Kernel 𝓧 𝓧) ∘ₘ μ) π) atTop (𝓝 0)) ∧
    (∀ π' : Measure 𝓧, IsProbabilityMeasure π' → T.Invariant π' → π' = π) :=
  tendsto_supTVDist_and_unique_of_PS hπ
    (hasMinorantDensity_of_hasJointLebesgueDensity_and_hasAsymptoticDomination hπ hJ hL) hS

/-- **Characterization of pointwise convergence via asymptotic equivalence**: under `T`-invariance
of `π` and `HasJointLebesgueDensity T π`, `HasAsymptoticAbsCont T π ∧ HasAsymptoticDomination T π`
holds if and only if `supTVDist ((T ^ n) x) π → 0` for every `x : 𝓧`. -/
theorem asymptotic_equivalence_iff_forall_pointwise_tendsto_supTVDist {T : Kernel 𝓧 𝓧}
    [IsMarkovKernel T] {π : Measure 𝓧} [IsProbabilityMeasure π]
    (hπ : T.Invariant π) (hJ : HasJointLebesgueDensity T π) :
    HasAsymptoticAbsCont T π ∧ HasAsymptoticDomination T π ↔
      ∀ x : 𝓧, Tendsto (fun n : ℕ ↦ supTVDist ((T ^ n : Kernel 𝓧 𝓧) x) π) atTop (𝓝 0) :=
  ⟨fun ⟨hS, hL⟩ ↦ forall_pointwise_tendsto_supTVDist_iff_forall_prob.mpr
    (tendsto_supTVDist_and_unique_of_asymptotic_equivalence hπ hJ hS hL).1,
    asymptotic_equivalence_of_forall_pointwise_tendsto_supTVDist⟩

/-- **Characterization of distributional convergence via asymptotic equivalence**: under
`T`-invariance of `π` and `HasJointLebesgueDensity T π`,
`HasAsymptoticAbsCont T π ∧ HasAsymptoticDomination T π` holds if and only if
`supTVDist ((T ^ n) ∘ₘ μ) π → 0` for every initial probability measure `μ`. -/
theorem asymptotic_equivalence_iff_forall_prob_tendsto_supTVDist {T : Kernel 𝓧 𝓧}
    [IsMarkovKernel T] {π : Measure 𝓧} [IsProbabilityMeasure π]
    (hπ : T.Invariant π) (hJ : HasJointLebesgueDensity T π) :
    HasAsymptoticAbsCont T π ∧ HasAsymptoticDomination T π ↔
      ∀ μ : Measure 𝓧, IsProbabilityMeasure μ →
        Tendsto (fun n : ℕ ↦ supTVDist ((T ^ n : Kernel 𝓧 𝓧) ∘ₘ μ) π) atTop (𝓝 0) :=
  (asymptotic_equivalence_iff_forall_pointwise_tendsto_supTVDist hπ hJ).trans
    forall_pointwise_tendsto_supTVDist_iff_forall_prob

/-- **Main theorem (asymptotic equivalence with the target is necessary and sufficient)**: under
`T`-invariance of `π` and `HasJointLebesgueDensity T π`, the following three conditions are
equivalent:
1. `HasAsymptoticAbsCont T π ∧ HasAsymptoticDomination T π`;
2. `∀ x : 𝓧, Tendsto (fun n ↦ supTVDist ((T ^ n) x) π) atTop (𝓝 0)`;
3. `∀ μ : Measure 𝓧, IsProbabilityMeasure μ → Tendsto (fun n ↦ supTVDist ((T ^ n) ∘ₘ μ) π) atTop
   (𝓝 0)`. -/
theorem tfae_asymptotic_equivalence {T : Kernel 𝓧 𝓧} [IsMarkovKernel T]
    {π : Measure 𝓧} [IsProbabilityMeasure π]
    (hπ : T.Invariant π) (hJ : HasJointLebesgueDensity T π) :
    List.TFAE
      [HasAsymptoticAbsCont T π ∧ HasAsymptoticDomination T π,
       ∀ x : 𝓧, Tendsto (fun n : ℕ ↦ supTVDist ((T ^ n : Kernel 𝓧 𝓧) x) π) atTop (𝓝 0),
       ∀ μ : Measure 𝓧, IsProbabilityMeasure μ →
         Tendsto (fun n : ℕ ↦ supTVDist ((T ^ n : Kernel 𝓧 𝓧) ∘ₘ μ) π) atTop (𝓝 0)] := by
  refine List.tfae_of_forall
    (b := HasAsymptoticAbsCont T π ∧ HasAsymptoticDomination T π) ?_
  rintro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact Iff.rfl
  · exact (asymptotic_equivalence_iff_forall_pointwise_tendsto_supTVDist hπ hJ).symm
  · exact (asymptotic_equivalence_iff_forall_prob_tendsto_supTVDist hπ hJ).symm

/-- **Full convergence-and-uniqueness characterization via asymptotic equivalence**: under
`T`-invariance of `π` and `HasJointLebesgueDensity T π`, uniqueness of `π` among `T`-invariant
probability measures together with total-variation convergence from every initial probability
measure `μ` holds if and only if `HasAsymptoticAbsCont T π ∧ HasAsymptoticDomination T π`. -/
theorem tendsto_supTVDist_and_unique_iff_asymptotic_equivalence {T : Kernel 𝓧 𝓧}
    [IsMarkovKernel T] {π : Measure 𝓧} [IsProbabilityMeasure π]
    (hπ : T.Invariant π) (hJ : HasJointLebesgueDensity T π) :
    ((∀ π' : Measure 𝓧, IsProbabilityMeasure π' → T.Invariant π' → π' = π) ∧
      ∀ μ : Measure 𝓧, IsProbabilityMeasure μ →
        Tendsto (fun n : ℕ ↦ supTVDist ((T ^ n : Kernel 𝓧 𝓧) ∘ₘ μ) π) atTop (𝓝 0)) ↔
      HasAsymptoticAbsCont T π ∧ HasAsymptoticDomination T π := by
  refine ⟨fun ⟨_, hconv⟩ ↦
    (asymptotic_equivalence_iff_forall_prob_tendsto_supTVDist hπ hJ).mpr hconv,
    fun ⟨hS, hL⟩ ↦ ?_⟩
  obtain ⟨hconv, huniq⟩ := tendsto_supTVDist_and_unique_of_asymptotic_equivalence hπ hJ hS hL
  exact ⟨huniq, hconv⟩

/-- **Countably generated specialization of `tfae_asymptotic_equivalence`**: on a countably
generated measurable space `𝓧`, for any `T`-invariant probability measure `π`, asymptotic
equivalence `(S) ∧ (L)`, pointwise convergence from every `x : 𝓧`, and distributional convergence
from every initial probability measure `μ` are equivalent. -/
theorem tfae_asymptotic_equivalence_of_countablyGenerated {T : Kernel 𝓧 𝓧} [IsMarkovKernel T]
    {π : Measure 𝓧} [IsProbabilityMeasure π] [MeasurableSpace.CountablyGenerated 𝓧]
    (hπ : T.Invariant π) :
    List.TFAE
      [HasAsymptoticAbsCont T π ∧ HasAsymptoticDomination T π,
       ∀ x : 𝓧, Tendsto (fun n : ℕ ↦ supTVDist ((T ^ n : Kernel 𝓧 𝓧) x) π) atTop (𝓝 0),
       ∀ μ : Measure 𝓧, IsProbabilityMeasure μ →
         Tendsto (fun n : ℕ ↦ supTVDist ((T ^ n : Kernel 𝓧 𝓧) ∘ₘ μ) π) atTop (𝓝 0)] :=
  tfae_asymptotic_equivalence hπ (hasJointLebesgueDensity_of_countablyGenerated T π)

/-- Countably generated specialization of
`asymptotic_equivalence_iff_forall_pointwise_tendsto_supTVDist`. -/
theorem asymptotic_equivalence_iff_forall_pointwise_tendsto_supTVDist_of_countablyGenerated
    {T : Kernel 𝓧 𝓧} [IsMarkovKernel T] {π : Measure 𝓧} [IsProbabilityMeasure π]
    [MeasurableSpace.CountablyGenerated 𝓧] (hπ : T.Invariant π) :
    HasAsymptoticAbsCont T π ∧ HasAsymptoticDomination T π ↔
      ∀ x : 𝓧, Tendsto (fun n : ℕ ↦ supTVDist ((T ^ n : Kernel 𝓧 𝓧) x) π) atTop (𝓝 0) :=
  asymptotic_equivalence_iff_forall_pointwise_tendsto_supTVDist hπ
    (hasJointLebesgueDensity_of_countablyGenerated T π)

/-- Countably generated specialization of
`asymptotic_equivalence_iff_forall_prob_tendsto_supTVDist`. -/
theorem asymptotic_equivalence_iff_forall_prob_tendsto_supTVDist_of_countablyGenerated
    {T : Kernel 𝓧 𝓧} [IsMarkovKernel T] {π : Measure 𝓧} [IsProbabilityMeasure π]
    [MeasurableSpace.CountablyGenerated 𝓧] (hπ : T.Invariant π) :
    HasAsymptoticAbsCont T π ∧ HasAsymptoticDomination T π ↔
      ∀ μ : Measure 𝓧, IsProbabilityMeasure μ →
        Tendsto (fun n : ℕ ↦ supTVDist ((T ^ n : Kernel 𝓧 𝓧) ∘ₘ μ) π) atTop (𝓝 0) :=
  asymptotic_equivalence_iff_forall_prob_tendsto_supTVDist hπ
    (hasJointLebesgueDensity_of_countablyGenerated T π)

/-- Countably generated specialization of
`tendsto_supTVDist_and_unique_of_asymptotic_equivalence`. -/
theorem tendsto_supTVDist_and_unique_of_asymptotic_equivalence_of_countablyGenerated
    {T : Kernel 𝓧 𝓧} [IsMarkovKernel T] {π : Measure 𝓧} [IsProbabilityMeasure π]
    [MeasurableSpace.CountablyGenerated 𝓧] (hπ : T.Invariant π)
    (hS : HasAsymptoticAbsCont T π) (hL : HasAsymptoticDomination T π) :
    (∀ μ : Measure 𝓧, IsProbabilityMeasure μ →
      Tendsto (fun n : ℕ ↦ supTVDist ((T ^ n : Kernel 𝓧 𝓧) ∘ₘ μ) π) atTop (𝓝 0)) ∧
    (∀ π' : Measure 𝓧, IsProbabilityMeasure π' → T.Invariant π' → π' = π) :=
  tendsto_supTVDist_and_unique_of_asymptotic_equivalence hπ
    (hasJointLebesgueDensity_of_countablyGenerated T π) hS hL

/-- Countably generated specialization of
`tendsto_supTVDist_and_unique_iff_asymptotic_equivalence`. -/
theorem tendsto_supTVDist_and_unique_iff_asymptotic_equivalence_of_countablyGenerated
    {T : Kernel 𝓧 𝓧} [IsMarkovKernel T] {π : Measure 𝓧} [IsProbabilityMeasure π]
    [MeasurableSpace.CountablyGenerated 𝓧] (hπ : T.Invariant π) :
    ((∀ π' : Measure 𝓧, IsProbabilityMeasure π' → T.Invariant π' → π' = π) ∧
      ∀ μ : Measure 𝓧, IsProbabilityMeasure μ →
        Tendsto (fun n : ℕ ↦ supTVDist ((T ^ n : Kernel 𝓧 𝓧) ∘ₘ μ) π) atTop (𝓝 0)) ↔
      HasAsymptoticAbsCont T π ∧ HasAsymptoticDomination T π :=
  tendsto_supTVDist_and_unique_iff_asymptotic_equivalence hπ
    (hasJointLebesgueDensity_of_countablyGenerated T π)

/-- **Self-improvement of `(L)` in the presence of `(S)`**: under `T`-invariance of `π`,
`HasJointLebesgueDensity T π`, and `HasAsymptoticAbsCont T π` at every starting state `x : 𝓧`,
`HasAsymptoticDomination T π` (`π`-almost everywhere) upgrades to vanishing of
`singularMass π ((T ^ n) x)` at **every** starting state `x : 𝓧`. -/
theorem forall_tendsto_singularMass_target_of_asymptotic_equivalence {T : Kernel 𝓧 𝓧}
    [IsMarkovKernel T] {π : Measure 𝓧} [IsProbabilityMeasure π]
    (hπ : T.Invariant π) (hJ : HasJointLebesgueDensity T π)
    (hS : HasAsymptoticAbsCont T π) (hL : HasAsymptoticDomination T π) (x : 𝓧) :
    Tendsto (fun n : ℕ ↦ singularMass π ((T ^ n : Kernel 𝓧 𝓧) x)) atTop (𝓝 0) :=
  (tendsto_singularMass_of_tendsto_supTVDist T π x
    ((asymptotic_equivalence_iff_forall_pointwise_tendsto_supTVDist hπ hJ).mp ⟨hS, hL⟩ x)).2

/-- Equivalent self-improved quantifier form of `(L)` under `(A)`, `(J)`, and `(S)`. -/
theorem hasAsymptoticDomination_iff_forall_tendsto_singularMass_target {T : Kernel 𝓧 𝓧}
    [IsMarkovKernel T] {π : Measure 𝓧} [IsProbabilityMeasure π]
    (hπ : T.Invariant π) (hJ : HasJointLebesgueDensity T π) (hS : HasAsymptoticAbsCont T π) :
    HasAsymptoticDomination T π ↔
      ∀ x : 𝓧, Tendsto (fun n : ℕ ↦ singularMass π ((T ^ n : Kernel 𝓧 𝓧) x)) atTop (𝓝 0) :=
  ⟨forall_tendsto_singularMass_target_of_asymptotic_equivalence hπ hJ hS, Eventually.of_forall⟩

/-- Countably generated specialization of the self-improvement of `(L)`. -/
theorem forall_tendsto_singularMass_target_of_asymptotic_equivalence_of_countablyGenerated
    {T : Kernel 𝓧 𝓧} [IsMarkovKernel T] {π : Measure 𝓧} [IsProbabilityMeasure π]
    [MeasurableSpace.CountablyGenerated 𝓧] (hπ : T.Invariant π)
    (hS : HasAsymptoticAbsCont T π) (hL : HasAsymptoticDomination T π) (x : 𝓧) :
    Tendsto (fun n : ℕ ↦ singularMass π ((T ^ n : Kernel 𝓧 𝓧) x)) atTop (𝓝 0) :=
  forall_tendsto_singularMass_target_of_asymptotic_equivalence hπ
    (hasJointLebesgueDensity_of_countablyGenerated T π) hS hL x

end AsymptoticEquivalenceMain

/-! ### Almost-Everywhere Variant and Concrete Instantiations -/

section AlmostEverywhereVariantAndExamples

variable {𝓧 : Type*} [MeasurableSpace 𝓧]

private theorem pow_add_comp_measure_aux (T : Kernel 𝓧 𝓧) (m n : ℕ) (μ : Measure 𝓧) :
    (T ^ (m + n) : Kernel 𝓧 𝓧) ∘ₘ μ = (T ^ m : Kernel 𝓧 𝓧) ∘ₘ ((T ^ n : Kernel 𝓧 𝓧) ∘ₘ μ) := by
  rw [pow_add]; exact Measure.comp_assoc.symm

/-- Pointwise total-variation convergence at a single starting state `x : 𝓧` from uniform overlap
and asymptotic absolute continuity at `Measure.dirac x`. -/
theorem tendsto_supTVDist_of_hasUniformOverlap_of_tendsto_singularMass_at {T : Kernel 𝓧 𝓧}
    [IsMarkovKernel T] {π : Measure 𝓧} [IsProbabilityMeasure π]
    (hπ : T.Invariant π) (hU : HasUniformOverlap T π) {x : 𝓧}
    (hx : Tendsto (fun n : ℕ ↦ singularMass ((T ^ n : Kernel 𝓧 𝓧) x) π) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ supTVDist ((T ^ n : Kernel 𝓧 𝓧) x) π) atTop (𝓝 0) := by
  have hS_at : HasAsymptoticAbsContAt T π (Measure.dirac x) := by
    rw [hasAsymptoticAbsContAt_iff]
    simpa only [Measure.dirac_bind (T ^ _ : Kernel 𝓧 𝓧).measurable x] using hx
  rw [tendsto_order]
  refine ⟨fun c hc ↦ Eventually.of_forall fun _ ↦ hc.trans_le (supTVDist_nonneg _ _),
    fun ε hε ↦ ?_⟩
  set ε' : ℝ := min (ε / 2) (1 / 2)
  obtain ⟨n₁, M, hM, ρ, hρ_prob, hρ_dom, hρ_dist⟩ :=
    hS_at.hasRegularisationAt ε' (lt_min (half_pos hε) (by norm_num))
      ((min_le_right _ _).trans_lt (by norm_num))
  rw [Measure.dirac_bind (T ^ n₁ : Kernel 𝓧 𝓧).measurable x] at hρ_dist
  let _ := hρ_prob
  obtain ⟨n₀, hn₀⟩ := ((tendsto_order.mp
    (tendsto_supTVDist_target_of_dominated hπ hU hM ρ hρ_dom)).2 (ε / 2)
    (half_pos hε)).exists_forall_of_atTop
  refine eventually_atTop.mpr ⟨n₀ + n₁, fun m hm ↦ ?_⟩
  have hx_eq : (T ^ m : Kernel 𝓧 𝓧) x =
      (T ^ (m - n₁) : Kernel 𝓧 𝓧) ∘ₘ ((T ^ n₁ : Kernel 𝓧 𝓧) x) := by
    have hm_eq : m = (m - n₁) + n₁ := (Nat.sub_add_cancel (by omega : n₁ ≤ m)).symm
    calc
      (T ^ m : Kernel 𝓧 𝓧) x = (T ^ m : Kernel 𝓧 𝓧) ∘ₘ Measure.dirac x :=
        (Measure.dirac_bind (T ^ m : Kernel 𝓧 𝓧).measurable x).symm
      _ = (T ^ ((m - n₁) + n₁) : Kernel 𝓧 𝓧) ∘ₘ Measure.dirac x := by rw [← hm_eq]
      _ = (T ^ (m - n₁) : Kernel 𝓧 𝓧) ∘ₘ ((T ^ n₁ : Kernel 𝓧 𝓧) ∘ₘ Measure.dirac x) :=
        pow_add_comp_measure_aux T (m - n₁) n₁ _
      _ = (T ^ (m - n₁) : Kernel 𝓧 𝓧) ∘ₘ ((T ^ n₁ : Kernel 𝓧 𝓧) x) := by
        rw [Measure.dirac_bind (T ^ n₁ : Kernel 𝓧 𝓧).measurable x]
  have h1 : supTVDist ((T ^ m : Kernel 𝓧 𝓧) x) ((T ^ (m - n₁) : Kernel 𝓧 𝓧) ∘ₘ ρ) ≤ ε' :=
    hx_eq ▸ (supTVDist_comp_pow_le T (m - n₁) ((T ^ n₁ : Kernel 𝓧 𝓧) x) ρ).trans hρ_dist
  have h2 : supTVDist ((T ^ (m - n₁) : Kernel 𝓧 𝓧) ∘ₘ ρ) π < ε / 2 :=
    hn₀ (m - n₁) (by omega)
  linarith [min_le_left (ε / 2) (1 / 2),
    supTVDist_triangle ((T ^ m : Kernel 𝓧 𝓧) x) ((T ^ (m - n₁) : Kernel 𝓧 𝓧) ∘ₘ ρ) π]

/-- **Almost-everywhere variant of asymptotic equivalence**: under `T`-invariance of `π` and
`HasJointLebesgueDensity T π`, vanishing of both `singularMass ((T ^ n) x) π` and
`singularMass π ((T ^ n) x)` for `π`-almost every `x` is equivalent to `supTVDist ((T ^ n) x) π → 0`
for `π`-almost every `x`. -/
theorem ae_asymptotic_equivalence_iff_ae_tendsto_supTVDist {T : Kernel 𝓧 𝓧} [IsMarkovKernel T]
    {π : Measure 𝓧} [IsProbabilityMeasure π]
    (hπ : T.Invariant π) (hJ : HasJointLebesgueDensity T π) :
    ((∀ᵐ x ∂π, Tendsto (fun n : ℕ ↦ singularMass ((T ^ n : Kernel 𝓧 𝓧) x) π) atTop (𝓝 0)) ∧
      HasAsymptoticDomination T π) ↔
      ∀ᵐ x ∂π, Tendsto (fun n : ℕ ↦ supTVDist ((T ^ n : Kernel 𝓧 𝓧) x) π) atTop (𝓝 0) := by
  refine ⟨fun ⟨hS_ae, hL⟩ ↦ ?_, fun hconv_ae ↦ ?_⟩
  · have hU : HasUniformOverlap T π :=
      (hasMinorantDensity_of_hasJointLebesgueDensity_and_hasAsymptoticDomination
        hπ hJ hL).hasUniformOverlap
    filter_upwards [hS_ae] with x hx
    exact tendsto_supTVDist_of_hasUniformOverlap_of_tendsto_singularMass_at hπ hU hx
  · exact ⟨by filter_upwards [hconv_ae] with x hx
              exact (tendsto_singularMass_of_tendsto_supTVDist T π x hx).1,
           by filter_upwards [hconv_ae] with x hx
              exact (tendsto_singularMass_of_tendsto_supTVDist T π x hx).2⟩

/-- If `supTVDist ((T ^ n) x) π → 0` for `π`-almost every `x`, then `supTVDist ((T ^ n) ∘ₘ μ) π → 0`
for every `π`-absolutely continuous probability measure `μ ≪ π`. -/
theorem tendsto_supTVDist_comp_of_ae_pointwise_of_ac {T : Kernel 𝓧 𝓧} [IsMarkovKernel T]
    {π : Measure 𝓧} [IsProbabilityMeasure π]
    (hconv_ae : ∀ᵐ x ∂π, Tendsto (fun n : ℕ ↦ supTVDist ((T ^ n : Kernel 𝓧 𝓧) x) π) atTop (𝓝 0))
    (μ : Measure 𝓧) [IsProbabilityMeasure μ] (hμπ : μ ≪ π) :
    Tendsto (fun n : ℕ ↦ supTVDist ((T ^ n : Kernel 𝓧 𝓧) ∘ₘ μ) π) atTop (𝓝 0) := by
  set E : Set 𝓧 := toMeasurable π
    {x : 𝓧 | ¬ Tendsto (fun n : ℕ ↦ supTVDist ((T ^ n : Kernel 𝓧 𝓧) x) π) atTop (𝓝 0)}
  have hE_meas : MeasurableSet E := measurableSet_toMeasurable _ _
  have hμE : μ E = 0 := hμπ ((measure_toMeasurable _).trans (ae_iff.mp hconv_ae))
  have hμEc : μ Eᶜ = 1 :=
    (prob_compl_eq_zero_iff hE_meas.compl).mp (by simpa only [compl_compl] using hμE)
  refine tendsto_supTVDist_of_ae_pointwise μ hE_meas.compl hμEc fun x hxEc ↦ ?_
  by_contra hnot
  exact hxEc (subset_toMeasurable _ _ hnot)

/-- Under `(A)` and `(J)`, the `π`-almost-everywhere asymptotic equivalence hypotheses imply
`supTVDist ((T ^ n) ∘ₘ μ) π → 0` for every probability measure `μ ≪ π`. -/
theorem tendsto_supTVDist_comp_of_ae_asymptotic_equivalence {T : Kernel 𝓧 𝓧} [IsMarkovKernel T]
    {π : Measure 𝓧} [IsProbabilityMeasure π]
    (hπ : T.Invariant π) (hJ : HasJointLebesgueDensity T π)
    (hS_ae : ∀ᵐ x ∂π, Tendsto (fun n : ℕ ↦ singularMass ((T ^ n : Kernel 𝓧 𝓧) x) π) atTop (𝓝 0))
    (hL : HasAsymptoticDomination T π)
    (μ : Measure 𝓧) [IsProbabilityMeasure μ] (hμπ : μ ≪ π) :
    Tendsto (fun n : ℕ ↦ supTVDist ((T ^ n : Kernel 𝓧 𝓧) ∘ₘ μ) π) atTop (𝓝 0) :=
  tendsto_supTVDist_comp_of_ae_pointwise_of_ac
    ((ae_asymptotic_equivalence_iff_ae_tendsto_supTVDist hπ hJ).mp ⟨hS_ae, hL⟩) μ hμπ

/-- Countably generated specialization of `ae_asymptotic_equivalence_iff_ae_tendsto_supTVDist`. -/
theorem ae_asymptotic_equivalence_iff_ae_tendsto_supTVDist_of_countablyGenerated
    {T : Kernel 𝓧 𝓧} [IsMarkovKernel T] {π : Measure 𝓧} [IsProbabilityMeasure π]
    [MeasurableSpace.CountablyGenerated 𝓧] (hπ : T.Invariant π) :
    ((∀ᵐ x ∂π, Tendsto (fun n : ℕ ↦ singularMass ((T ^ n : Kernel 𝓧 𝓧) x) π) atTop (𝓝 0)) ∧
      HasAsymptoticDomination T π) ↔
      ∀ᵐ x ∂π, Tendsto (fun n : ℕ ↦ supTVDist ((T ^ n : Kernel 𝓧 𝓧) x) π) atTop (𝓝 0) :=
  ae_asymptotic_equivalence_iff_ae_tendsto_supTVDist hπ
    (hasJointLebesgueDensity_of_countablyGenerated T π)

/-- Joint-satisfiability witness on `Set.Icc (0 : ℝ) 1`: `Kernel.const _ unitIntervalLebesgue`
jointly satisfies `IsMarkovKernel`, `Invariant`, `HasJointLebesgueDensity`, `HasAsymptoticAbsCont`,
and `HasAsymptoticDomination`. -/
theorem const_unitIntervalLebesgue_joint_witness :
    IsMarkovKernel (Kernel.const (Set.Icc (0 : ℝ) 1) unitIntervalLebesgue) ∧
      (Kernel.const (Set.Icc (0 : ℝ) 1) unitIntervalLebesgue).Invariant unitIntervalLebesgue ∧
      HasJointLebesgueDensity
        (Kernel.const (Set.Icc (0 : ℝ) 1) unitIntervalLebesgue) unitIntervalLebesgue ∧
      HasAsymptoticAbsCont
        (Kernel.const (Set.Icc (0 : ℝ) 1) unitIntervalLebesgue) unitIntervalLebesgue ∧
      HasAsymptoticDomination
        (Kernel.const (Set.Icc (0 : ℝ) 1) unitIntervalLebesgue) unitIntervalLebesgue := by
  set T := Kernel.const (Set.Icc (0 : ℝ) 1) unitIntervalLebesgue
  have hpow : ∀ k : ℕ, (T ^ (k + 1) : Kernel _ _) = T := fun k ↦ by
    induction k with
    | zero => exact pow_one T
    | succ m ih =>
      rw [pow_succ, ih]
      change T ∘ₖ T = T
      simp [T]
  have hJ : HasJointLebesgueDensity T unitIntervalLebesgue := fun n hn ↦
    ⟨fun _ _ ↦ 1, measurable_const, fun x A _ ↦ by
      rw [← Nat.sub_add_cancel hn, hpow (n - 1), Kernel.const_apply, acPart_def,
        Measure.withDensity_rnDeriv_eq _ _ Measure.AbsolutelyContinuous.rfl]
      simp⟩
  have hconv : ∀ x, Tendsto (fun n : ℕ ↦
      supTVDist ((T ^ n : Kernel _ _) x) unitIntervalLebesgue) atTop (𝓝 0) := fun x ↦
    tendsto_atTop_of_eventually_const (i₀ := 1) fun n hn ↦ by
      rw [← Nat.sub_add_cancel hn, hpow (n - 1), Kernel.const_apply, supTVDist_self]
  exact ⟨inferInstance, by simp [Kernel.Invariant, T], hJ,
    asymptotic_equivalence_of_forall_pointwise_tendsto_supTVDist hconv⟩

/-- Separation witness for `(S)` without `(L)` under `(A)` and `(C)`: on `Fin 2` with `uniformFin2`,
`Kernel.id` satisfies `HasJointLebesgueDensity` and `HasAsymptoticAbsCont`, while failing
`HasAsymptoticDomination`. -/
theorem id_uniformFin2_hasJointLebesgueDensity_and_not_domination :
    HasJointLebesgueDensity (Kernel.id : Kernel (Fin 2) (Fin 2)) uniformFin2 ∧
      HasAsymptoticAbsCont (Kernel.id : Kernel (Fin 2) (Fin 2)) uniformFin2 ∧
      ¬ HasAsymptoticDomination (Kernel.id : Kernel (Fin 2) (Fin 2)) uniformFin2 := by
  refine ⟨hasJointLebesgueDensity_of_countablyGenerated _ _, hasAsymptoticAbsCont_id_uniformFin2,
    fun hL ↦ ?_⟩
  have : NeZero uniformFin2 := ⟨IsProbabilityMeasure.ne_zero uniformFin2⟩
  obtain ⟨x, hx⟩ := hL.exists
  exact not_tendsto_singularMass_uniformFin2_id_pow x hx

/-- Separation witness for `(L)` without pointwise `(S)`: on `Set.Icc (0 : ℝ) 1` with
`unitIntervalLebesgue`, `escapeNullKernel escapeXSeq escapeASeq` satisfies `HasAsymptoticDomination`
while failing `HasAsymptoticAbsCont`. -/
theorem escapeNullKernel_hasAsymptoticDomination_and_not_absCont :
    HasAsymptoticDomination (escapeNullKernel escapeXSeq escapeASeq) unitIntervalLebesgue ∧
      ¬ HasAsymptoticAbsCont (escapeNullKernel escapeXSeq escapeASeq) unitIntervalLebesgue :=
  ⟨(hasMinorantDensity_escapeNullKernel escapeXSeq_injective escapeASeq_mem_Ioo
      ).hasAsymptoticDomination (escapeNullKernel_invariant escapeXSeq escapeASeq),
    not_hasAsymptoticAbsCont_escapeNullKernel escapeXSeq_injective escapeASeq_mem_Ioo
      summable_escapeASeq⟩

end AlmostEverywhereVariantAndExamples

end Papers.arxiv_2608_03353
